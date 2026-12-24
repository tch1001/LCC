/- String moves. Asm and the machine copy the same elements in the same
   order, each from the memory left by those before it. The certificate does
   not know the two addresses, so these lines are guarded. -/
import LCC.X86.Binary.Calls.Pointer

namespace LCC.Binary.Calls

open Asm AsmexpandProof

theorem TameCell.clean {E : Env} {ge : genv} (good : E.Good ge) {c y} (h : TameCell E.vars c) (hr : MRel E.w c y) :
    CleanCell E.w c y := by
  cases c with
  | Fragment v q k =>
    cases q with
    | Q64 =>
      obtain ⟨hk,x,hx,hy⟩ := hr
      have := Tame.clean good (v := v) h hx
      exact ⟨this.1,hk,x,this.2,hy⟩
    | Q32 => exact hr.elim
  | _ => exact ⟨trivial,hr⟩

theorem loadbytes_inv {m : LCC.Mem} {b : LCC.Block} {o : Int} {n : Nat} {cells : List Memval}
    (h : Mem.loadbytes m b o n = some cells) :
    (∀ i : Nat, i < n → Mem.perm m b (o+i) .Cur .Readable) ∧ cells.length = n ∧
      ∀ (k : Nat) c, cells[k]? = some c → c = cell m b (o+k) := by
  unfold Mem.loadbytes at h
  split at h <;> try contradiction
  next hp =>
  cases h
  rw [Int.toNat_natCast]
  refine ⟨fun i hi => hp _ (by omega),Mem.getN_length ..,fun k c hk => ?_⟩
  have hl := (List.getElem?_eq_some_iff.mp hk).1
  rw [Mem.getN_length] at hl
  rw [getN_get hl] at hk
  exact (Option.some.inj hk).symm

theorem fetch_inv {mm : Machine.Mem} {p n k y} (h : (Machine.fetch mm p n)[k]? = some y) : k < n ∧ y = mm (p+k) := by
  have hk := (List.getElem?_eq_some_iff.mp h).1
  rw [Machine.fetch_length] at hk
  rw [fetch_get hk] at h
  exact ⟨hk,(Option.some.inj h).symm⟩

/-- Corresponding memories, and all stack frames in them. -/
structure Scene (E : Env) (m : LCC.Mem) (mm : Machine.Mem) (A : Abs) (e : Nat) (cs : Bank) (args : Nat)
    (result : Yield) : Prop where
  mem : MemRel E.w m mm
  bounded : Bounded m E.w.stk
  data : Data E.w m mm
  outside : E.Outside mm
  stack : Stack E m mm e cs args result
  frame : Frame E m mm A e cs

/-- A position of an address in the frames above RSP. -/
theorem stack_position {E : Env} {j : Nat} {o : Ptrofs} (hw : E.w.Fits) (hj : j < 2^62)
    (deep : (j : Int) ≤ outer → j ≤ E.w.depth) (h : POfs.unsigned (ofs (j : Int)) ≤ POfs.unsigned o)
    (ho : POfs.unsigned o < outer) : ∃ i : Nat, o = ofs (i : Int) ∧ i ≤ j ∧ i ≤ E.w.depth ∧ 0 < i ∧
      POfs.unsigned o = outer - i ∧ POfs.unsigned (ofs (j : Int)) = outer - (j : Int) ∧
      ∀ x, Rel E.w (.Vptr E.w.stk o) x → x.toNat = E.w.top - i := by
  have := outer_eq
  have hu : 0 ≤ POfs.unsigned o := Int.natCast_nonneg _
  obtain ⟨h1,h2⟩ := ofs_inside (j := j) (by omega) (by omega)
  have hd := deep h1
  have he : o = ofs (((outer - POfs.unsigned o).toNat : Nat) : Int) :=
    (offset_ofs o).trans (congrArg ofs (by omega))
  refine ⟨(outer - POfs.unsigned o).toNat,he,by omega,by omega,by omega,by omega,h2,fun x hx => ?_⟩
  rw [he, Rel.stack, slot_ofs] at hx
  rw [hx, position_toNat hw (by omega)]

/-- One element. -/
theorem Scene.move {E : Env} {ge : genv} (good : E.Good ge) (len : ∀ f ∈ E.table, f.lines.length < 2^64)
    {rs : regset} {m m' : LCC.Mem} {mm : Machine.Mem} {A e cs args result n cells sb so db d} {x y : Word}
    (h : Scene E m mm A e cs args result) (formed : A.Formed)
    (sp : rs (.IR .RSP) = .Vptr E.w.stk (ofs ((e + A.frame : Nat) : Int))) (low : e ≤ E.w.depth)
    (deep : ((e + A.frame : Nat) : Int) ≤ outer → e + A.frame ≤ E.w.depth) (pos : 0 < n)
    (fair : Movable E.table E.vars rs m A n cells (.Vptr sb so) (.Vptr db d))
    (hx : Rel E.w (.Vptr sb so) x) (hy : Rel E.w (.Vptr db d) y)
    (hl : Mem.loadbytes m sb (POfs.unsigned so) n = some cells)
    (hs : Mem.storebytes m db (POfs.unsigned d) cells = some m') :
    Scene E m' (write mm y.toNat (Machine.fetch mm x.toNat n)) A e cs args result := by
  have := outer_eq
  have small := formed.2.2.2.1
  have limit := good.fits.limit
  have room := good.fits.room
  obtain ⟨readable,length,contents⟩ := loadbytes_inv hl
  have hst := storebytes_put hs
  have hu : 0 ≤ POfs.unsigned so := Int.natCast_nonneg _
  -- The bytes read stand for the cells read.
  have source : Matched (MRel E.w) cells (Machine.fetch mm x.toNat n) ∧
      ((∃ x ∈ E.vars, x.block = sb) → Matched (CleanCell E.w) cells (Machine.fetch mm x.toNat n)) := by
    have global : (∃ x ∈ E.vars, x.block = sb) → Matched (CleanCell E.w) cells (Machine.fetch mm x.toNat n) := by
      intro hg
      obtain ⟨a,k,hp,_,_,he,_,_⟩ := h.data.span good.fits pos (good.global hg) hx readable
      refine ⟨by rw [length, Machine.fetch_length],fun i c z hc hz => ?_⟩
      obtain ⟨hi,rfl⟩ := fetch_inv hz
      rw [contents i c hc]
      have := h.data.clean _ _ _ hp ((POfs.unsigned so).toNat + i) (by omega)
      rw [show (((POfs.unsigned so).toNat + i : Nat) : Int) = POfs.unsigned so + i by omega,
        ← Nat.add_assoc, ← he] at this
      exact this
    refine ⟨?_,global⟩
    rcases fair.1 with hg | ⟨p,hp,h1,h2⟩
    · exact ⟨(global hg).1,fun i c z hc hz => ((global hg).2 i c z hc hz).cell⟩
    · rw [sp] at hp
      injection hp with hb hp
      subst hb hp
      obtain ⟨j,_,_,hj,_,ho,_,hr⟩ := stack_position good.fits (by omega) deep h1 (by omega)
      refine ⟨by rw [length, Machine.fetch_length],fun i c z hc hz => ?_⟩
      obtain ⟨hi,rfl⟩ := fetch_inv hz
      rw [contents i c hc, hr x hx]
      refine h.mem.cells _ _ _ ?_
      unfold World.addr
      rw [if_pos rfl, if_pos (by omega)]
      congr 1
      omega
  rcases fair.2 with ⟨hg,tame⟩ | ⟨p,lo,hi,hp,active,h1,h2⟩
  · have writable : ∀ i : Nat, i < n → Mem.perm m db (POfs.unsigned d + i) .Cur .Writable :=
      fun i hi => hst.allowed _ (by omega) (by omega)
    obtain ⟨a,k,hpl,l1,l2,_,hb,hw⟩ := h.data.span good.fits pos (good.global hg) hy writable
    have hj : E.w.joined db = false := by
      cases hj : E.w.joined db with
      | false => rfl
      | true => exact (h.data.frozen db hj _ _ (writable 0 pos)).elim
    have clean : Matched (CleanCell E.w) cells (Machine.fetch mm x.toNat n) := by
      rcases tame with hg | ht
      · exact source.2 hg
      · exact ⟨source.1.1,fun i c z hc hz => (ht c (List.mem_of_getElem? hc)).clean good (source.1.2 i c z hc hz)⟩
    rw [← length] at hw
    obtain ⟨above,fr⟩ := Above.data (mm := mm) (xs := Machine.fetch mm x.toNat n) good.fits hst hb hpl l1 l2 (Machine.fetch_length ..)
    refine ⟨h.mem.put good.fits hj hst source.1 hw,h.bounded.put hst,h.data.put good.fits hj hst source.1.1 hw (.inl clean),
      ?_,h.stack.above good (above e low) low,fr formed h.frame⟩
    intro z hz hf
    have := hf _ _ _ hpl
    refine (write_other ?_).trans (h.outside z hz hf)
    rw [Machine.fetch_length]
    omega
  · rw [sp] at hp
    injection hp with hb hp
    subst hb hp
    have writable : ∀ i : Nat, i < n → Mem.perm m E.w.stk (POfs.unsigned d + i) .Cur .Writable :=
      fun i hi => hst.allowed _ (by omega) (by omega)
    have hlow := active.low
    have hblock := h.bounded _ _ _ (writable 0 pos)
    have hmax : stackSize = 8388608 := rfl
    have hin := ofs_inside (j := e + A.frame) (by omega) (by omega)
    have high := active.high good len hin.2 formed h.stack
    obtain ⟨j,rfl,_,hj,_,ho,_,hr⟩ := stack_position good.fits (by omega) deep (by omega : _ ≤ POfs.unsigned d) (by omega)
    rw [hr y hy]
    obtain ⟨w1,w2,w3,w4,_⟩ := written_put good h.mem h.bounded h.data h.outside (by omega) hj source.1 hst
    obtain ⟨fr,st⟩ := active.write good len (n := n) (xs := Machine.fetch mm x.toNat n)
      h.bounded hst length (Machine.fetch_length ..) hj (by omega) (by omega) hin.2 formed low h.frame h.stack
    exact ⟨w1,w2,w3,w4,st,fr⟩

theorem Rel.advance {w : World} {b o x} (h : Rel w (.Vptr b o) x) (n : Nat) :
    Rel w (.Vptr b (POfs.add o (POfs.repr n))) (x + BitVec.ofNat 64 n) := by
  intro a ha
  rw [h a ha]
  change a + o + _ = a + (o + BitVec.ofInt 64 (n : Int))
  rw [BitVec.ofInt_natCast, BitVec.add_assoc]

/-- All elements. -/
theorem Scene.moves {E : Env} {ge : genv} (good : E.Good ge) (len : ∀ f ∈ E.table, f.lines.length < 2^64)
    {rs : regset} {A e cs args result n} (formed : A.Formed)
    (sp : rs (.IR .RSP) = .Vptr E.w.stk (ofs ((e + A.frame : Nat) : Int))) (low : e ≤ E.w.depth)
    (deep : ((e + A.frame : Nat) : Int) ≤ outer → e + A.frame ≤ E.w.depth) (pos : 0 < n) {count : Nat} :
    ∀ {m m' s u v u' v'} {x y : Word}, Scene E m s.mem A e cs args result → Rel E.w u x → Rel E.w v y →
      Copied E.table E.vars rs A n count u v m → AsmexpandProof.moves n count u v m = some (u',v',m') →
      Scene E m' (transfer n count x y s).mem A e cs args result ∧
        Rel E.w u' (x + BitVec.ofNat 64 (n*count)) ∧ Rel E.w v' (y + BitVec.ofNat 64 (n*count)) := by
  induction count with
  | zero =>
    intro m m' s u v u' v' x y h hu hv _ hm
    have hz : ∀ z : Word, z + BitVec.ofNat 64 (n*0) = z := fun z => BitVec.add_zero z
    cases u <;> cases v <;> cases hm <;> exact ⟨h,(hz x).symm ▸ hu,(hz y).symm ▸ hv⟩
  | succ count ih =>
    intro m m' s u v u' v' x y h hu hv fair hm
    cases u with
    | Vptr sb so =>
      cases v with
      | Vptr db d =>
        rw [AsmexpandProof.moves] at hm
        split at hm <;> try contradiction
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hm
        obtain ⟨cells,hl,m1,hs,hm⟩ := hm
        obtain ⟨f1,f2⟩ := fair cells m1 hl hs
        have := ih (s := { s with mem := write s.mem y.toNat (Machine.fetch s.mem x.toNat n) }) (h.move good len formed sp low deep pos f1 hu hv hl hs) (hu.advance n) (hv.advance n) f2 hm
        rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, show n + n*count = n*(count+1) by rw [Nat.mul_succ]; omega] at this
        exact this
      | _ => exact nomatch hm
    | _ => exact nomatch hm

theorem string_inv {ge fn i rs m rs' m' rep n} (form : strings i = some (rep,n)) (h : exec ge fn i rs m = .Next rs' m') :
    ∃ src dst, AsmexpandProof.moves n.bytes (elements rs rep) (rs (.IR .RSI)) (rs (.IR .RDI)) m = some (src,dst,m') ∧
      (rep = true → ∃ c, rs (.IR .RCX) = .Vint c) ∧
      let moved := Pregmap.set (.IR .RSI) src (Pregmap.set (.IR .RDI) dst rs)
      rs' = nextinstr (if rep then Pregmap.set (.IR .RCX) (.Vint I32.zero) moved else moved) := by
  cases i <;> try (cases form; done)
  case Prep_movsl =>
    cases form
    change repMovsl rs m = _ at h
    unfold repMovsl at h
    split at h <;> try contradiction
    next c hc =>
    unfold stringMove at h
    split at h <;> try contradiction
    next src dst _ hm =>
    cases h
    refine ⟨src,dst,?_,fun _ => ⟨c,hc⟩,rfl⟩
    unfold elements
    rw [if_pos rfl, hc]
    exact hm
  all_goals
    cases form
    change stringMove rs m _ 1 false = _ at h
    unfold stringMove at h
    split at h <;> try contradiction
    next src dst _ hm =>
    cases h
    exact ⟨src,dst,hm,nofun,rfl⟩

theorem moved_mem {rep : Bool} {rs : List Reg} {r : Reg}
    (h : r ∈ (if rep then [(1 : Reg)] else []) ++ rs.filter fun r => decide (r ≠ 1 ∧ r ≠ 6 ∧ r ≠ 7)) :
    (rep = true ∧ r = 1) ∨ (r ∈ rs ∧ r ≠ 1 ∧ r ≠ 6 ∧ r ≠ 7) := by
  rcases List.mem_append.mp h with h | h
  · cases rep
    · exact nomatch h
    · exact .inl ⟨rfl,List.mem_singleton.mp h⟩
  · obtain ⟨h1,h2⟩ := List.mem_filter.mp h
    exact .inr ⟨h1,of_decide_eq_true h2⟩

theorem Facts.string_step {E : Env} {ge : genv} (good : E.Good ge)
    (len : ∀ f ∈ E.table, f.lines.length < 2^64) {rs m s f k A e cs fn}
    {pc size : Nat} {i rep n rs' m'} (h : Facts E rs m s f k pc A e cs) (formed : A.Formed)
    (deep : E.Deep (.State rs m)) (fair : Fair E.table E.vars ge rs m A i)
    (form : strings i = some (rep,n)) (code : f.fetch pc = some ⟨size,.movs rep n⟩)
    (count : rep = true → (1 : Reg) ∈ A.short) (next : f.Reaches (k+1) (A.moved rep) (pc+size))
    (hx : exec ge fn i rs m = .Next rs' m') (choices : Nat → Flags) :
    ∃ t, Steps E.Stop choices s ([pc].map fun p : Nat => E.at f p) t ∧ Match E (.State rs' m') t := by
  obtain ⟨src,dst,hm,hc,rfl⟩ := string_inv form hx
  have fair : Copied E.table E.vars rs A n.bytes (elements rs rep) (rs (.IR .RSI)) (rs (.IR .RDI)) m := by
    unfold Fair at fair
    have : access i = none := by cases i <;> first | rfl | exact nomatch form
    rw [this] at fair
    exact fair.2.2.2.1 rep n form
  have hcount : (if rep then (s.regs 1).toNat else 1) = elements rs rep := by
    cases rep with
    | false => rfl
    | true =>
      obtain ⟨c,hc⟩ := hc rfl
      have hs := h.short 1 (count rfl) (by decide)
      have hr := h.regs .RCX
      rw [hc] at hr
      change Calls.low (s.regs 1) = c at hr
      unfold elements
      rw [if_pos rfl, if_pos rfl, hc]
      dsimp only
      rw [← hr]
      unfold Calls.low
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt hs]
  have hsmall := h.small good formed
  have hdeep : ((e + A.frame : Nat) : Int) ≤ outer → e + A.frame ≤ E.w.depth := fun hj => by
    rcases deep with hd | hd
    · omega
    · exact shallow_ofs (hd _ _ h.sp) (by omega)
  obtain ⟨body,hsrc,hdst⟩ := Scene.moves good len formed h.sp h.low hdeep (by cases n <;> decide)
    ⟨h.mem,h.bounded,h.data,h.outside,h.stack,h.frame⟩ (h.regs .RSI) (h.regs .RDI) fair hm
  have go := run_one (choices := choices) good h.table (show e + A.frame < 2^63 by omega) code h.outside h.rip
    h.rsp_eq rfl
  dsimp only [Op.exec] at go
  rw [hcount] at go
  refine ⟨_,go,Facts.arrive (A := A.moved rep) (e := e) (cs := cs) ?_ next⟩
  -- Other registers are the same on both sides.
  have same : ∀ r : Ireg, num r ≠ 6 → num r ≠ 7 → (num r ≠ 1 ∨ rep = false) → ∀ src dst, (nextinstr (if rep then
      Pregmap.set (.IR .RCX) (.Vint I32.zero) (Pregmap.set (.IR .RSI) src (Pregmap.set (.IR .RDI) dst rs)) else
      Pregmap.set (.IR .RSI) src (Pregmap.set (.IR .RDI) dst rs))) (.IR r) = rs (.IR r) := by
    intro r h1 h2 h3 _ _
    cases r <;> first | (cases rep <;> rfl) | exact absurd rfl h1 | exact absurd rfl h2 |
      (rcases h3 with h3 | rfl; exact absurd rfl h3; rfl)
  have others : ∀ r : Reg, r ≠ 6 → r ≠ 7 → (r ≠ 1 ∨ rep = false) → ∀ x y : Word,
      (if rep then set (set (set s.regs 6 x) 7 y) 1 0 else set (set s.regs 6 x) 7 y) r = s.regs r := by
    intro r h1 h2 h3 x y
    cases rep with
    | false => exact (set_other h2).trans (set_other h1)
    | true => exact (set_other (h3.resolve_right nofun)).trans ((set_other h2).trans (set_other h1))
  have callees : ∀ r ∈ A.kept, r ≠ 6 ∧ r ≠ 7 ∧ (r ≠ 1 ∨ rep = false) := fun r hr => by
    have := formed.2.2.1 r hr
    have key : ∀ r ∈ callee, r ≠ 6 ∧ r ≠ 7 ∧ r ≠ 1 := by decide
    exact ⟨(key r this).1,(key r this).2.1,.inl (key r this).2.2⟩
  refine ⟨h.table,?_,?_,rfl,?_,?_,?_,body.mem,body.bounded,body.data,body.outside,body.stack,h.low,
    ⟨body.frame.saved,body.frame.value,body.frame.slot,body.frame.spill⟩,⟨?_,?_⟩,?_,?_,?_,?_⟩
  · cases rep <;> (change Val.offset_ptr (rs .PC) _ = _; rw [h.pc, next_index])
  · exact (same .RSP (by decide) (by decide) (.inl (by decide)) _ _).trans h.sp
  · intro r
    by_cases h6 : r = .RSI
    · subst h6; cases rep <;> exact hsrc
    by_cases h7 : r = .RDI
    · subst h7; cases rep <;> exact hdst
    by_cases h1 : r = .RCX ∧ rep = true
    · obtain ⟨rfl,rfl⟩ := h1; exact rfl
    have h6 : num r ≠ 6 := fun he => h6 (num_inj (b := .RSI) he)
    have h7 : num r ≠ 7 := fun he => h7 (num_inj (b := .RDI) he)
    have h1 : num r ≠ 1 ∨ rep = false := by
      by_cases hr : num r = 1
      · exact .inr (Bool.eq_false_iff.mpr fun h => h1 ⟨num_inj (b := .RCX) hr,h⟩)
      · exact .inl hr
    dsimp only
    rw [same r h6 h7 h1, others _ h6 h7 h1]
    exact h.regs r
  · intro hs c b hb
    refine h.flags hs c b (Eq.trans ?_ hb)
    cases rep <;> rfl
  · intro r
    have := h.floats r
    cases rep <;> exact this
  · intro r hr
    obtain ⟨h6,h7,h1⟩ := callees r hr
    exact (others r h6 h7 h1 _ _).trans (h.kept.1 r hr)
  · intro r hr
    obtain ⟨h6,h7,h1⟩ := callees _ hr
    exact (same r h6 h7 h1 _ _).trans (h.kept.2 r hr)
  · intro hl
    exact (same .RAX (by decide) (by decide) (.inl (by decide)) _ _).trans (h.link hl)
  · intro r hr
    rcases moved_mem hr with ⟨rfl,he⟩ | ⟨hr,h1,h6,h7⟩
    · obtain rfl := num_inj (b := .RCX) he; exact (fun _ _ he => nomatch he : Scalar (.Vint I32.zero))
    · rw [same r h6 h7 (.inl h1)]; exact h.plain r hr
  · intro r hr
    rcases moved_mem hr with ⟨rfl,he⟩ | ⟨hr,h1,h6,h7⟩
    · obtain rfl := num_inj (b := .RCX) he; exact ⟨trivial,rfl⟩
    · dsimp only
      rw [same r h6 h7 (.inl h1), others _ h6 h7 (.inl h1)]; exact h.clean r hr
  · intro r hr hn
    rcases moved_mem hr with ⟨rfl,rfl⟩ | ⟨hr,h1,h6,h7⟩
    · exact (by decide : (0 : Word).toNat < 2^32)
    · dsimp only
      rw [others _ h6 h7 (.inl h1)]; exact h.short r hr hn

end LCC.Binary.Calls
