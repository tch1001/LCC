/- Execution of expanded frame setup and teardown. This word-stack
   semantics uses physical 32-bit offsets within a single stack block.
   Permission and aliasing obligations for a byte memory are separate. -/
import LCC.ARM.Asmexpand
import LCC.ARM.Asmgenproof1

namespace LCC.ARM.Asmexpand
open Asm Instruction Ireg ShiftOp Preg Asmgen

abbrev Words := Int32 → Val

def writeWord (m : Words) (addr : Int32) (v : Val) : Words :=
  fun k => if k = addr then v else m k

def saveWords (rs : Regset) : List Ireg → Int32 → Words → Words
  | [], _, m => m
  | r :: regs, p, m => saveWords rs regs (p+4) (writeWord m p (rs (IR r)))

/-- Execution for a straight-line fragment. CFI directives have no
    machine effect. Push uses a descending full stack and stores the
    registers in increasing order at increasing addresses. -/
inductive FrameStep (cfg : Config) (b : Block) :
    Instruction → Regset → Words → Regset → Words → Prop where
  | data {i r m s} (h : exec_data cfg (fun _ => none) (fun _ _ => false) i r = some s) :
      FrameStep cfg b i r m s m
  | cfi {n r m} : FrameStep cfg b (Pcfi_adjust n) r m r m
  | push {r m p} {regs : List Ireg} (h : r (IR IR13) = Vptr b p) :
      FrameStep cfg b (Ppush regs) r m (nextinstr (set r (IR IR13) (Vptr b (p - BitVec.ofNat 32 (4 * regs.length)))))
        (saveWords r regs (p - BitVec.ofNat 32 (4 * regs.length)) m)
  | store {r m p src n} (h : r (IR IR13) = Vptr b p) :
      FrameStep cfg b (Pstr src IR13 (SOimm n)) r m (nextinstr r)
        (writeWord m (p+n) (r (IR src)))
  | load {r m p dst n} (h : r (IR IR13) = Vptr b p) :
      FrameStep cfg b (Pldr dst IR13 (SOimm n)) r m
        (nextinstr (set r (IR dst) (m (p+n)))) m

inductive FrameRun (cfg : Config) (b : Block) : Code → Regset → Words → Regset → Words → Prop where
  | nil {r m} : FrameRun cfg b [] r m r m
  | cons {i code r m s n t o} (h : FrameStep cfg b i r m s n) (k : FrameRun cfg b code s n t o) :
      FrameRun cfg b (i :: code) r m t o

variable {cfg : Config} {b : Block} {r s t : Regset} {m n o : Words}
  {x y : Code} {p : Int32}

theorem FrameRun.append (h : FrameRun cfg b x r m s n) (k : FrameRun cfg b y s n t o) :
    FrameRun cfg b (x ++ y) r m t o := by
  induction h with
  | nil => exact k
  | cons e _ ih => exact .cons e (ih k)

private theorem from_straight (h : Straight cfg (fun _ => none) (fun _ _ => false) x r [] s) :
    FrameRun cfg b x r m s m := by
  generalize hk : ([] : Code) = k at h
  induction h with
  | one step => cases hk; exact .cons (.data step) .nil
  | cons step _ _ ih => exact .cons (.data step) (ih hk)

def Keeps (r s : Regset) : Prop :=
  ∀ q, q ≠ IR IR13 → if_preg q = true → s q = r q

theorem Keeps.trans (h : Keeps r s) (k : Keeps s t) : Keeps r t :=
  fun q ne ok => (k q ne ok).trans (h q ne ok)

private theorem keepsSP (r : Regset) (v : Val) : Keeps r (nextinstr (set r (IR IR13) v)) := by
  intro q ne ok
  cases q <;> first | contradiction | exact set_other r (IR IR13) v _ ne

private theorem bump (cfg : Config) (m : Words) (inc : Int32) (hp : r (IR IR13) = Vptr b p) :
    ∃ s, FrameRun cfg b (addImmediate cfg IR13 IR13 inc) r m s m ∧
      s (IR IR13) = Vptr b (p+inc) ∧ Keeps r s := by
  unfold addImmediate
  split
  · next h =>
    rw [h.2, show p+0=p from BitVec.add_zero p]
    exact ⟨r,.nil,hp,fun _ _ _ => rfl⟩
  · obtain ⟨s,run,sp,keep⟩ :=
      addimm_correct cfg (fun _ => none) (fun _ _ => false) r [] IR13 IR13 inc
    rw [hp] at sp
    exact ⟨s,from_straight run,sp,keep⟩

private theorem down (cfg : Config) (m : Words) (sz : Int32) (hp : r (IR IR13) = Vptr b p) :
    ∃ s, FrameRun cfg b (addImmediate cfg IR13 IR13 (-sz)) r m s m ∧
      s (IR IR13) = Vptr b (p-sz) ∧ Keeps r s := by
  rw [BitVec.sub_eq_add_neg]
  exact bump cfg m _ hp

def savedArgs (sg : Signature) (rs : Regset) (m : Words) (p : Int32) : Words :=
  if sg.sig_cc.cc_vararg.isSome then saveWords rs [IR0,IR1,IR2,IR3] (p-16) m else m

private theorem save_args (cfg : Config) (sg : Signature) (m : Words)
    (hp : r (IR IR13) = Vptr b p) :
    ∃ s, FrameRun cfg b (if sg.sig_cc.cc_vararg.isSome then
        [Ppush [IR0,IR1,IR2,IR3], Pcfi_adjust 16] else []) r m s (savedArgs sg r m p) ∧
      s (IR IR13) = Vptr b (p-I32.repr (frameExtra sg)) ∧ Keeps r s := by
  unfold savedArgs frameExtra
  split
  · refine ⟨_, .cons (.push hp) (.cons .cfi .nil), ?_, keepsSP r _⟩
    rfl
  · change ∃ s, _ ∧ _ = Vptr b (p-0) ∧ _
    rw [show p-0=p from BitVec.sub_zero p]
    exact ⟨r,.nil,hp,fun _ _ _ => rfl⟩

private theorem push_addr (q sz ofs : Int32) :
    q - (sz - (ofs+4)) - 4 = q - sz + ofs := by
  rw [BitVec.sub_eq_add_neg q, BitVec.neg_sub, ← BitVec.add_assoc, ← BitVec.add_assoc,
    BitVec.add_sub_cancel, BitVec.sub_eq_add_neg]

private theorem allocate_body (cfg : Config) (m : Words) (sz ofs : Int32)
    (hp : r (IR IR13) = Vptr b p) :
    let sub (k : Int32) := addImmediate cfg IR13 IR13 (-k)
    let body := if I32.unsigned ofs ≥ 4096 then
      sub (sz-(ofs+4)) ++ [Ppush [IR12]] ++ sub ofs ++ [Pcfi_adjust sz]
      else sub sz ++ [Pcfi_adjust sz, Pstr IR12 IR13 (SOimm ofs)]
    ∃ s, FrameRun cfg b body r m s (writeWord m (p-sz+ofs) (r (IR IR12))) ∧
      s (IR IR13) = Vptr b (p-sz) ∧ Keeps r s := by
  dsimp only
  split
  · obtain ⟨s,run,sp,keep⟩ := down cfg m (sz-(ofs+4)) hp
    let t := nextinstr (set s (IR IR13) (Vptr b (p-sz+ofs)))
    let n := writeWord m (p-sz+ofs) (r (IR IR12))
    have push : FrameRun cfg b [Ppush [IR12]] s m t n := by
      unfold t n
      rw [← push_addr, ← keep (IR IR12) (by decide) rfl]
      exact .cons (.push sp) .nil
    have ht : t (IR IR13) = Vptr b (p-sz+ofs) := rfl
    obtain ⟨u,rest,hu,ku⟩ := down cfg n ofs ht
    rw [BitVec.add_sub_cancel] at hu
    exact ⟨u,((run.append push).append rest).append (.cons .cfi .nil),hu,
      (keep.trans (keepsSP s _)).trans ku⟩
  · obtain ⟨s,run,sp,keep⟩ := down cfg m sz hp
    rw [← keep (IR IR12) (by decide) rfl]
    refine ⟨_,run.append (.cons .cfi (.cons (.store sp) .nil)),sp,?_⟩
    intro q ne ok
    cases q <;> first | contradiction | exact keep _ ne ok

def frameBase (sg : Signature) (p : Int32) (sz : Int) :=
  p - I32.repr (sz + frameExtra sg)

/-- The expanded entry code spills the old SP at the requested link
    offset, keeps it in R12, and saves the core arguments for variadics. -/
theorem allocate_correct {sg : Signature} {sz : Int} {ofs : Ptrofs}
    (h : allocate cfg sg sz ofs = .ok x) (hp : r (IR IR13) = Vptr b p) (m : Words) :
    ∃ s, FrameRun cfg b x r m s
        (writeWord (savedArgs sg r m p) (frameBase sg p sz + ofs) (Vptr b p)) ∧
      s (IR IR13) = Vptr b (frameBase sg p sz) ∧ s (IR IR12) = Vptr b p ∧
      ∀ q, q ≠ IR IR12 → q ≠ IR IR13 → if_preg q = true → s q = r q := by
  unfold allocate at h
  split at h
  · cases h
    let u := nextinstr_nf (set r (IR IR12) (Vptr b p))
    have step : FrameStep cfg b (Pmov IR12 (SOreg IR13)) r m u m := by
      apply FrameStep.data
      change some (nextinstr_nf (set r (IR IR12) (r (IR IR13)))) = _
      rw [hp]
    have hu : u (IR IR13) = Vptr b p := hp
    obtain ⟨s,run,sp,keep⟩ := save_args cfg sg m hu
    obtain ⟨t,body,ht,kt⟩ := allocate_body cfg (savedArgs sg u m p) (I32.repr sz) ofs sp
    have addr : p - I32.repr (frameExtra sg) - I32.repr sz = frameBase sg p sz := by
      rw [BitVec.sub_sub, frameBase, Int.add_comm sz]
      unfold I32.repr
      rw [BitVec.ofInt_add]
    have hold : s (IR IR12) = Vptr b p := keep _ (by decide) rfl
    have argEq : savedArgs sg u m p = savedArgs sg r m p := by
      unfold savedArgs
      split <;> rfl
    rw [addr, hold] at body
    rw [addr] at ht
    rw [← argEq]
    refine ⟨t,.cons step (run.append body),ht,(kt _ (by decide) rfl).trans hold,?_⟩
    intro q hne hne' hq
    rw [(keep.trans kt) q hne' hq]
    cases q <;> first | contradiction | exact set_other r (IR IR12) (Vptr b p) _ hne
  · cases h

/-- Restore SP from the immediate or saved-link path. The function
    body may have changed the value of R12 and all other registers. -/
theorem release_correct {sg : Signature} {sz : Int} {ofs : Ptrofs}
    (h : release cfg sg sz ofs = .ok x) (hp : r (IR IR13) = Vptr b (frameBase sg p sz))
    (hm : m (frameBase sg p sz + ofs) = Vptr b p) :
    ∃ s, FrameRun cfg b x r m s m ∧ s (IR IR13) = Vptr b p ∧ Keeps r s := by
  unfold release at h
  split at h
  · dsimp only at h
    split at h
    · cases h
      obtain ⟨s,run,sp,keep⟩ := bump cfg m (I32.repr (sz+frameExtra sg)) hp
      rw [frameBase, BitVec.sub_add_cancel] at sp
      exact ⟨s,run,sp,keep⟩
    split at h
    · cases h
      obtain ⟨s,run,sp,keep⟩ := bump cfg m ofs hp
      refine ⟨_,run.append (.cons (.load sp) .nil),?_,keep.trans (keepsSP _ _)⟩
      change m (frameBase sg p sz + ofs + 0) = _
      rw [show frameBase sg p sz + ofs + 0 = frameBase sg p sz + ofs from BitVec.add_zero _]
      exact hm
    · cases h
      exact ⟨_,.cons (.load hp) .nil,hm,keepsSP _ _⟩
  · cases h

theorem frame_roundtrip {sg : Signature} {sz : Int} {ofs : Ptrofs}
    (ha : allocate cfg sg sz ofs = .ok x) (hf : release cfg sg sz ofs = .ok y)
    (hp : r (IR IR13) = Vptr b p) (m : Words) :
    ∃ s n, FrameRun cfg b (x ++ y) r m s n ∧ s (IR IR13) = Vptr b p ∧
      ∀ q, q ≠ IR IR12 → if_preg q = true → s q = r q := by
  obtain ⟨s,run,sp,_,keep⟩ := allocate_correct ha hp m
  obtain ⟨t,rest,ht,kt⟩ := release_correct (m := writeWord (savedArgs sg r m p)
    (frameBase sg p sz + ofs) (Vptr b p)) hf sp (by simp [writeWord])
  refine ⟨t,_,run.append rest,ht,?_⟩
  intro q hq hd
  by_cases e : q = IR IR13
  · subst q; exact ht.trans hp.symm
  · exact (kt q e hd).trans (keep q hq e hd)

end LCC.ARM.Asmexpand
