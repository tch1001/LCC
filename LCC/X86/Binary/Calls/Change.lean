/- A call of an external function which writes memory, seen from both sides:
   it writes only where the program has data, and before it returns, the
   memories correspond again. -/
import LCC.X86.Binary.Calls.Heap

namespace LCC.Binary.Calls

open Asm AsmexpandProof
open AsmexpandProof.Open (Meaning places)
open LCC.Cparser.CSemantics.Objects (Result)

/-! ## Memory without permission for some bytes -/

theorem conceal_byte {b b' : LCC.Block} {lost : Int → Bool} {m : LCC.Mem} {o : Int} {c : Byte}
    (h : Mem.loadbytes (conceal b lost m) b' o 1 = some [.Byte c]) :
    Mem.loadbytes (forget b lost m) b' o 1 = some [.Byte c] := by
  obtain ⟨perms,_,cells⟩ := loadbytes_inv (n := 1) h
  have hp := conceal_perm.mp (perms 0 Nat.one_pos)
  have hc := cells 0 _ rfl
  rw [show o + ((0 : Nat) : Int) = o from Int.add_zero o] at hp hc
  unfold Mem.loadbytes
  rw [if_pos (show Mem.range_perm (forget b lost m) b' o (o+1) .Cur .Readable from fun x hx => by
    rw [show x = o by omega]; exact hp.2)]
  refine congrArg some (congrArg (· :: []) ?_)
  rw [forget_get, if_neg (fun h => hp.1 h)]
  exact hc.symm

theorem Seen.less {visible : Nat → Prop} {mm : Machine.Mem} {vs : List Val} {ws : List Word} {m m' : LCC.Mem}
    (h : Seen visible mm vs ws m) (less : ∀ b o c, Mem.loadbytes m' b o 1 = some [.Byte c] → Mem.loadbytes m b o 1 = some [.Byte c]) :
    Seen visible mm vs ws m' :=
  ⟨h.length,h.numbers,fun b o w hx i c hb => h.bytes b o w hx i c (less _ _ _ hb)⟩

theorem patch_footprint : ∀ {ps : List Patch} {m m' : LCC.Mem}, patch ps m = some m' → footprint m' = footprint m
  | [], _, _, h => by cases h; rfl
  | (b,q,ys) :: ps, m, m', h => by
    obtain ⟨m₁,hs,h⟩ := patch_cons.mp h
    exact (patch_footprint h).trans
      (Prod.ext (Mem.nextblock_storebytes _ _ _ _ _ hs) (Mem.storebytes_access _ _ _ _ _ hs))

/-- Bytes without permission keep their contents. -/
theorem patch_apart {b : LCC.Block} {lost : Int → Bool} {ch : MemoryChunk} {o : Ptrofs} {v : Val}
    (hidden : ∀ x, POfs.unsigned o ≤ x → x < POfs.unsigned o + size_chunk ch → lost x = true) :
    ∀ {ps : List Patch} {m m₀ m' : LCC.Mem}, patch ps (conceal b lost m) = some m₀ → patch ps m = some m' →
      Mem.loadv ch m (.Vptr b o) = some v → Mem.loadv ch m' (.Vptr b o) = some v
  | [], _, _, _, _, h, hl => by cases h; exact hl
  | (b',q,ys) :: ps, m, m₀, m', h₀, h, hl => by
    obtain ⟨m₁,hs₁,h₀⟩ := patch_cons.mp h₀
    obtain ⟨m₂,hs,h⟩ := patch_cons.mp h
    have allowed := (storebytes_put hs₁).allowed
    obtain ⟨m₃,hs₃,rfl⟩ := conceal_storebytes hs₁
    cases hs.symm.trans hs₃
    refine patch_apart hidden h₀ h ?_
    have put := storebytes_put hs
    have := size_chunk_pos ch
    by_cases hy : ys.length = 0
    · exact loadv_same (fun x => put.old _ _ (.inr (by omega))) (fun x k p hp => put.perm.mpr hp) hl
    · refine put.load ?_ hl
      by_cases hb : b = b'
      · refine .inr ?_
        have := fun x h1 h2 => (conceal_perm.mp (allowed x h1 h2)).1
        by_cases h1 : q ≤ POfs.unsigned o
        · by_cases h2 : q + ys.length ≤ POfs.unsigned o
          · exact .inr h2
          · exact absurd ⟨hb.symm,hidden (POfs.unsigned o) (by omega) (by omega)⟩ (this (POfs.unsigned o) (by omega) (by omega))
        · by_cases h2 : POfs.unsigned o + size_chunk ch ≤ q
          · exact .inl h2
          · exact absurd ⟨hb.symm,hidden q (by omega) (by omega)⟩ (this q (by omega) (by omega))
      · exact .inl hb

/-- All places have permission from the start. -/
theorem patches_perm {vs : List Val} : ∀ {writes : Writes} {m : LCC.Mem} {ps}, patches vs writes m = some ps →
    ∀ w ∈ writes, ∃ ys X m₁, w.2.2.Holds vs m₁ ys X ∧ (∀ b x, Mem.perm m₁ b x .Cur .Readable → Mem.perm m b x .Cur .Readable) ∧
      (0 < ys.length → ∃ b d, vs[w.1]? = some (.Vptr b d) ∧
        ∀ k < ys.length, Mem.perm m b (POfs.unsigned (POfs.add d (POfs.repr w.2.1)) + (k : Nat)) .Cur .Readable)
  | [], _, _, _, _, hw => nomatch hw
  | w :: writes, m, ps, h, u, hu => by
    obtain ⟨ys,X,hh,h⟩ := patches_cons.mp h
    rcases h with ⟨rfl,h⟩ | ⟨pos,b,q,m₁,qs,ht,hs,h',rfl⟩
    · rcases List.mem_cons.mp hu with rfl | hu
      · exact ⟨_,X,m,hh,fun _ _ hp => hp,fun h => absurd h (Nat.lt_irrefl _)⟩
      · exact patches_perm h u hu
    · have put := storebytes_put hs
      rcases List.mem_cons.mp hu with rfl | hu
      · obtain ⟨p,hv,_,rfl⟩ := target_aim ht
        exact ⟨_,X,m,hh,fun _ _ hp => hp,fun _ => ⟨b,p,hv,fun k hk =>
          Mem.perm_implies _ _ _ _ _ _ (put.allowed _ (by omega) (by omega)) (.perm_W_R)⟩⟩
      · obtain ⟨zs,Y,m₂,h1,h2,h3⟩ := patches_perm h' u hu
        refine ⟨zs,Y,m₂,h1,fun b x hp => put.perm.mp (h2 b x hp),fun hz => ?_⟩
        obtain ⟨b',d,hv,hp⟩ := h3 hz
        exact ⟨b',d,hv,fun k hk => put.perm.mp (hp k hk)⟩

/-! ## The call -/

section Call
variable {E : Env} {ge : genv} {rs : regset} {m : LCC.Mem} {s : State} {e : Nat} {cs : Bank} {y : Yield}

theorem Entered.scene (h : Entered E rs m s e cs 0 y) : Scene E m s.mem (.entry []) e cs 0 y :=
  ⟨h.mem,h.bounded,h.data,h.outside,h.stack,⟨nofun,nofun,nofun,nofun⟩⟩

theorem Entered.change (h : Entered E rs m s e cs 0 y) {m' : LCC.Mem} {mm : Machine.Mem}
    (new : Scene E m' mm (.entry []) e cs 0 y) : Entered E rs m' { s with mem := mm } e cs 0 y :=
  ⟨h.sp,h.regs,h.floats,new.mem,new.bounded,new.data,new.outside,new.stack,h.low,h.kept⟩

/-- Bytes with permission in the memory that the function sees. -/
theorem Entered.spot (good : E.Good ge) (full : E.w.full = true) (h : Entered E rs m s e cs 0 y) {b d x} {n : Nat}
    (hx : Rel E.w (.Vptr b d) x) (perms : ∀ k < n,
      Mem.perm (conceal E.w.stk (Open.hidden (POfs.unsigned (ofs (e : Int)))) m) b (POfs.unsigned d + (k : Nat)) .Cur .Readable) :
    ∀ k < n, (E.w.top - e + 8 ≤ x.toNat + k ∧ x.toNat + k < E.w.top) ∨
      ∃ b a n, E.w.place b = some (a,n) ∧ a ≤ x.toNat + k ∧ x.toNat + k < a + n := by
  intro k hk
  have := outer_eq
  have limit := good.fits.limit
  have room := good.fits.room
  have low := h.low
  have hmax : stackSize = 8388608 := rfl
  by_cases hs : b = E.w.stk
  · subst hs
    have at_ : ∀ k < n, outer - e + 8 ≤ POfs.unsigned d + (k : Nat) ∧ POfs.unsigned d + (k : Nat) < outer := fun k hk => by
      have := (conceal_perm.mp (perms k hk)).1
      have hf : Open.hidden (POfs.unsigned (ofs (e : Int))) (POfs.unsigned d + (k : Nat)) = false := by
        cases hh : Open.hidden (POfs.unsigned (ofs (e : Int))) (POfs.unsigned d + (k : Nat)) with
        | false => rfl
        | true => exact absurd ⟨rfl,hh⟩ this
      unfold Open.hidden at hf
      have hf := of_decide_eq_false hf
      rw [ofs_unsigned (by omega) (by omega)] at hf
      omega
    have h0 := at_ 0 (by omega)
    have h1 := at_ k hk
    obtain ⟨i,_,hi,_,_,hu,_,hr⟩ := stack_position (j := e) (o := d) good.fits (by omega) (fun _ => low)
      (by rw [ofs_unsigned (by omega) (by omega)]; omega) (by omega)
    rw [hr x hx]
    exact .inl (by omega)
  · have perms := fun k hk => (conceal_perm.mp (perms k hk)).2
    cases hp : E.w.place b with
    | none => exact nomatch h.data.rest full b hp hs _ _ _ (perms k hk)
    | some z =>
      obtain ⟨a,k',hpl,h1,h2,_⟩ := h.data.span good.fits (by omega : 0 < n) (by rw [hp]; rfl) hx perms
      exact .inr ⟨b,a,k',hpl,by omega,by omega⟩

/-- The function writes and copies only what is in use by the program. -/
theorem Entered.covered (good : E.Good ge) (full : E.w.full = true) (h : Entered E rs m s e cs 0 y)
    {vs : List Val} {ws : List Word} (stand : Stand E.w vs ws) {writes ps}
    (hp : patches vs writes (conceal E.w.stk (Open.hidden (POfs.unsigned (ofs (e : Int)))) m) = some ps)
    {visible : Nat → Prop} (seen : ∀ x, (E.w.top - e + 8 ≤ x ∧ x < E.w.top) ∨
      (∃ b a n, E.w.place b = some (a,n) ∧ a ≤ x ∧ x < a + n) → visible x) : Covered visible ws writes := by
  intro w hw
  obtain ⟨ys,X,m₁,hh,less,goal⟩ := patches_perm hp w hw
  have to_ : ∀ k < ys.length, visible ((reach ws w.1 w.2.1).toNat + k) := fun k hk => by
    obtain ⟨b,d,hv,perms⟩ := goal (by omega)
    exact seen _ (h.spot good full ((stand _ _ hv).reach w.2.1) perms k hk)
  generalize w.2.2 = piece at hh
  cases hh with
  | bytes xs =>
    intro k hk
    exact to_ k (by unfold inj_bytes; rw [List.length_map]; exact hk)
  | none => exact fun k hk => absurd hk (Nat.not_lt_zero _)
  | copy ht hl =>
    obtain ⟨p,hv,_,rfl⟩ := target_aim ht
    obtain ⟨perms,hlen,_⟩ := loadbytes_inv hl
    exact fun k hk => ⟨to_ k (by omega),seen _ (h.spot good full ((stand _ _ hv).reach _) (fun k hk =>
      less _ _ (perms k hk)) k hk)⟩

end Call

theorem numeric_ptr {b o t} : LCC.Cparser.CSemantics.Objects.numeric (.Vptr b o) t = false := by
  cases t <;> rfl

/-- The word which is returned stands for the value. Only a pointer result
    may be in the stack. -/
theorem Returns.rel {w : World} {vs : List Val} {ws : List Word} (stand : Stand w vs ws) {r : Result} {t : Xtype} {v : Val}
    {x : Word} (hv : r.get vs t = some v) (h : Returns ws r x) : Rel w v x ∧ (t ≠ .Xptr → Clean w v x) := by
  cases r with
  | number u =>
    unfold Result.get at hv
    dsimp only at hv
    split at hv <;> cases hv
    next hn =>
    have : Clean w v x := by
      cases v with
      | Vptr b o =>
        exfalso
        rw [numeric_ptr, Bool.false_or, show (Val.Vptr b o == Vnullptr) = false from rfl, Bool.false_and] at hn
        exact absurd hn Bool.false_ne_true
      | _ => exact ⟨trivial,h⟩
    exact ⟨this.rel,fun _ => this⟩
  | pointer i o =>
    unfold Result.get at hv
    dsimp only at hv
    split at hv <;> cases hv
    next b p hi => exact ⟨h ▸ (stand _ _ hi).reach o,fun ht => (ht rfl).elim⟩

end LCC.Binary.Calls
