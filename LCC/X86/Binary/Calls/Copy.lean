/- String moves. Asm and the machine copy the same elements in the same
   order, each from the memory left by those before it. The certificate does
   not know the two addresses, so these lines are guarded. -/
import LCC.X86.Binary.Calls.Pointer

namespace LCC.Binary.Calls

open Asm AsmexpandProof

theorem TameCell.clean {E : Env} {ge : genv} (good : E.Good ge) {rs : regset} {m mm c y o} (h : TameCell E.vars rs m c)
    (sp : rs (.IR .RSP) = .Vptr E.w.stk o) (hd : Data E.w m mm) (hr : MRel E.w c y) :
    CleanCell E.w c y := by
  cases c with
  | Fragment v q k =>
    cases q with
    | Q64 =>
      obtain ⟨hk,x,hx,hy⟩ := hr
      have := Tame.clean good (v := v) h sp hd hx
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

/-- Positions below the return slot of the program are backed. -/
def Env.Backed (E : Env) (j : Nat) : Prop := ∀ i ≤ j, (i : Int) ≤ outer → i ≤ E.w.depth

theorem Facts.backing {E : Env} {ge : genv} (good : E.Good ge) {rs m s f k pc A e cs}
    (h : Facts E rs m s f k pc A e cs) (formed : A.Formed) (deep : E.Deep (.State rs m)) : E.Backed (e + A.frame) := by
  have := h.small good formed
  intro i hi ho
  rcases deep with hd | hd
  · omega
  · have := shallow_ofs (hd _ _ h.sp) (by omega)
    omega

/-- A position of an address which is not below RSP, when RSP itself need
    not be inside the block. -/
theorem stack_inside {E : Env} {j : Nat} {o : Ptrofs} (hw : E.w.Fits) (deep : E.Backed j)
    (h : outer - (j : Int) ≤ POfs.unsigned o) (ho : POfs.unsigned o < outer) :
    ∃ i : Nat, o = ofs (i : Int) ∧ i ≤ j ∧ i ≤ E.w.depth ∧ 0 < i ∧ POfs.unsigned o = outer - i ∧
      ∀ x, Rel E.w (.Vptr E.w.stk o) x → x.toNat = E.w.top - i := by
  have := outer_eq
  have hu : 0 ≤ POfs.unsigned o := Int.natCast_nonneg _
  have he : o = ofs (((outer - POfs.unsigned o).toNat : Nat) : Int) :=
    (offset_ofs o).trans (congrArg ofs (by omega))
  have hd := deep (outer - POfs.unsigned o).toNat (by omega) (by omega)
  refine ⟨(outer - POfs.unsigned o).toNat,he,by omega,hd,by omega,by omega,fun x hx => ?_⟩
  rw [he, Rel.stack, slot_ofs] at hx
  rw [hx, position_toNat hw (by omega)]

/-- Where n bytes are read: in a variable, or in the frames above position j. -/
def World.Reads (w : World) (j n : Nat) (b : LCC.Block) (o : Ptrofs) : Prop :=
  (w.place b).isSome = true ∨ b = w.stk ∧ ∃ i : Nat, o = ofs (i : Int) ∧ i ≤ j ∧ n ≤ i

theorem From.reads {E : Env} {ge : genv} (good : E.Good ge) {rs : regset} {m mm} {j n : Nat} {b o}
    (h : From E.vars rs m n (.Vptr b o)) (sp : rs (.IR .RSP) = .Vptr E.w.stk (ofs (j : Int))) (hd : Data E.w m mm) (deep : E.Backed j) (hj : j < 2^62) (pos : 0 < n) :
    E.w.Reads j n b o := by
  rcases h with hg | ⟨p,hp,h1,h2⟩
  · exact .inl (hg.placed good sp hd)
  · rw [sp] at hp
    injection hp with hb hp
    subst hb hp
    obtain ⟨i,ho,hi,_,_,hu,_⟩ := stack_position good.fits hj (deep j (Nat.le_refl _)) h1 (by omega)
    exact .inr ⟨rfl,i,ho,hi,by omega⟩

/-- Where n bytes are written, for the target of a copy. -/
theorem Into.goal {E : Env} {ge : genv} (good : E.Good ge) {rs : regset} {m mm A} {j n : Nat} {cells src db d} {ys : Bytes}
    (h : Into E.table E.vars rs m A n cells src (.Vptr db d))
    (sp : rs (.IR .RSP) = .Vptr E.w.stk (ofs (j : Int))) (hd : Data E.w m mm) (hv : Matched (MRel E.w) cells ys)
    (global : ∀ sb so, src = .Vptr sb so → (E.w.place sb).isSome = true → Matched (CleanCell E.w) cells ys) :
    (E.w.place db).isSome = true ∧ Matched (CleanCell E.w) cells ys ∨ db = E.w.stk ∧ ∃ p lo hi,
      (p = POfs.unsigned (ofs (j : Int)) ∨ p = outer - (j : Int)) ∧ Active E.table m E.w.stk A p lo hi ∧
        lo ≤ POfs.unsigned d ∧ POfs.unsigned d + n ≤ hi := by
  rcases h with ⟨hg,tame⟩ | ⟨p,lo,hi,hp,active,h1,h2⟩
  · refine .inl ⟨hg.placed good sp hd,?_⟩
    rcases tame with ⟨c,p,he,hg⟩ | ht
    · exact global _ _ he (hg.placed good sp hd)
    · exact ⟨hv.1,fun i c z hc hz => (ht c (List.mem_of_getElem? hc)).clean good sp hd (hv.2 i c z hc hz)⟩
  · rw [sp] at hp
    injection hp with hb hp
    subst hb hp
    exact .inr ⟨rfl,_,lo,hi,.inl rfl,active,h1,h2⟩

theorem Into.place {E : Env} {ge : genv} (good : E.Good ge) {rs : regset} {m mm A} {j n : Nat} {cells sb so db d} {ys : Bytes}
    (h : Into E.table E.vars rs m A n cells (.Vptr sb so) (.Vptr db d))
    (sp : rs (.IR .RSP) = .Vptr E.w.stk (ofs (j : Int))) (hd : Data E.w m mm) (hv : Matched (MRel E.w) cells ys)
    (global : (E.w.place sb).isSome = true → Matched (CleanCell E.w) cells ys) :
    (E.w.place db).isSome = true ∧ Matched (CleanCell E.w) cells ys ∨ db = E.w.stk ∧ ∃ p lo hi,
      (p = POfs.unsigned (ofs (j : Int)) ∨ p = outer - (j : Int)) ∧ Active E.table m E.w.stk A p lo hi ∧
        lo ≤ POfs.unsigned d ∧ POfs.unsigned d + n ≤ hi :=
  h.goal good sp hd hv fun _ _ e => by cases e; exact global

/-- The bytes read stand for the cells read. -/
theorem Scene.source {E : Env} {ge : genv} (good : E.Good ge) {m : LCC.Mem} {mm : Machine.Mem} {A e cs args result j n cells sb so}
    {x : Word} (h : Scene E m mm A e cs args result) (hj : j < 2^62) (deep : E.Backed j) (pos : 0 < n)
    (place : E.w.Reads j n sb so) (hx : Rel E.w (.Vptr sb so) x) (hl : Mem.loadbytes m sb (POfs.unsigned so) n = some cells) :
    Matched (MRel E.w) cells (Machine.fetch mm x.toNat n) ∧
      ((E.w.place sb).isSome = true → Matched (CleanCell E.w) cells (Machine.fetch mm x.toNat n)) := by
  have := outer_eq
  have limit := good.fits.limit
  obtain ⟨readable,length,contents⟩ := loadbytes_inv hl
  have hu : 0 ≤ POfs.unsigned so := Int.natCast_nonneg _
  have global : (E.w.place sb).isSome = true → Matched (CleanCell E.w) cells (Machine.fetch mm x.toNat n) := by
    intro hg
    obtain ⟨a,k,hp,_,_,he,_,_⟩ := h.data.span good.fits pos hg hx readable
    refine ⟨by rw [length, Machine.fetch_length],fun i c z hc hz => ?_⟩
    obtain ⟨hi,rfl⟩ := fetch_inv hz
    rw [contents i c hc]
    have := h.data.clean _ _ _ hp ((POfs.unsigned so).toNat + i) (by
      rw [show (((POfs.unsigned so).toNat + i : Nat) : Int) = POfs.unsigned so + i by omega]
      exact Mem.perm_implies _ _ _ _ _ _ (readable i hi) (.perm_any_N _))
    rw [show (((POfs.unsigned so).toNat + i : Nat) : Int) = POfs.unsigned so + i by omega,
      ← Nat.add_assoc, ← he] at this
    exact this
  refine ⟨?_,global⟩
  rcases place with hg | ⟨rfl,q,rfl,hq,hn⟩
  · exact ⟨(global hg).1,fun i c z hc hz => ((global hg).2 i c z hc hz).cell⟩
  · have hb := h.bounded _ _ _ (readable 0 pos)
    have hmax : stackSize = 8388608 := rfl
    have hin := ofs_inside (j := q) (by omega) (by omega)
    have hd := deep q hq hin.1
    rw [Rel.stack, slot_ofs] at hx
    have hr : x.toNat = E.w.top - q := by rw [hx, position_toNat good.fits hd]
    have := good.fits.room
    refine ⟨by rw [length, Machine.fetch_length],fun i c z hc hz => ?_⟩
    obtain ⟨hi,rfl⟩ := fetch_inv hz
    rw [contents i c hc, hr]
    refine h.mem.cells _ _ _ ?_ fun hb => (hb rfl).elim
    unfold World.addr
    rw [if_pos rfl, if_pos (by omega)]
    congr 1
    omega

/-- Bytes written to a variable, or to the data of an active function. -/
theorem Scene.target {E : Env} {ge : genv} (good : E.Good ge) (len : ∀ f ∈ E.table, f.lines.length < 2^64)
    {m m' : LCC.Mem} {mm : Machine.Mem} {A e cs args result} {n : Nat} {cells db d} {ys : Bytes} {y : Word}
    (h : Scene E m mm A e cs args result) (formed : A.Formed) (low : e ≤ E.w.depth)
    (deep : E.Backed (e + A.frame)) (pos : 0 < n) (length : cells.length = n) (hy : Rel E.w (.Vptr db d) y)
    (hv : Matched (MRel E.w) cells ys) (hst : Put m db (POfs.unsigned d) cells m')
    (place : (E.w.place db).isSome = true ∧ Matched (CleanCell E.w) cells ys ∨ db = E.w.stk ∧ ∃ p lo hi,
      (p = POfs.unsigned (ofs ((e + A.frame : Nat) : Int)) ∨ p = outer - ((e + A.frame : Nat) : Int)) ∧
      Active E.table m E.w.stk A p lo hi ∧ lo ≤ POfs.unsigned d ∧ POfs.unsigned d + n ≤ hi) :
    Scene E m' (write mm y.toNat ys) A e cs args result := by
  have := outer_eq
  have small := formed.2.2.2.1
  have limit := good.fits.limit
  have room := good.fits.room
  have hz : ys.length = n := hv.1 ▸ length
  have writable : ∀ i : Nat, i < n → Mem.perm m db (POfs.unsigned d + i) .Cur .Writable :=
    fun i hi => hst.allowed _ (by omega) (by omega)
  rcases place with ⟨hg,clean⟩ | ⟨rfl,p,lo,hi,hp,active,h1,h2⟩
  · obtain ⟨a,k,hpl,l1,l2,_,hb,hw⟩ := h.data.span good.fits pos hg hy writable
    have hj : E.w.joined db = false := by
      cases hj : E.w.joined db with
      | false => rfl
      | true => exact (h.data.frozen db hj _ _ (writable 0 pos)).elim
    rw [← length] at hw
    obtain ⟨above,fr⟩ := Above.data (mm := mm) (xs := ys) good.fits hst hb hpl l1 l2 hz
    refine ⟨h.mem.put good.fits h.data.single hj hst hv hw,h.bounded.put hst,h.data.put good.fits hj hst hv.1 hw (.inl clean),
      ?_,h.stack.above good (above e low) low,fr formed h.frame⟩
    intro z hz hf
    have := hf _ _ _ hpl
    exact (write_other (by omega)).trans (h.outside z hz hf)
  · have hlow := active.low
    have hblock := h.bounded _ _ _ (writable 0 pos)
    have hmax : stackSize = 8388608 := rfl
    have hp : p = outer - ((e + A.frame : Nat) : Int) := by
      rcases hp with rfl | rfl
      · exact (ofs_inside (j := e + A.frame) (by omega) (by omega)).2
      · rfl
    subst hp
    have high := active.high good len rfl formed h.stack
    obtain ⟨j,rfl,_,hj,_,ho,hr⟩ := stack_inside good.fits deep (by omega : _ ≤ POfs.unsigned d) (by omega)
    rw [hr y hy]
    obtain ⟨w1,w2,w3,w4,_⟩ := written_put good h.mem h.bounded h.data h.outside (by omega) hj hv hst
    obtain ⟨fr,st⟩ := active.write good len (n := n) (xs := ys)
      h.bounded hst length hz hj (by omega) (by omega) rfl formed low h.frame h.stack
    exact ⟨w1,w2,w3,w4,st,fr⟩

/-- Bytes written to the frame. -/
theorem Scene.own {E : Env} {ge : genv} (good : E.Good ge) {m m' : LCC.Mem} {mm : Machine.Mem}
    {A e cs args result n cells known} {o : Nat} {ys : Bytes} {y : Word}
    (h : Scene E m mm A e cs args result) (formed : A.Formed) (low : e ≤ E.w.depth)
    (deep : E.Backed (e + A.frame)) (pos : 0 < n) (length : cells.length = n) (clear : A.Clear o n)
    (hy : Rel E.w (.Vptr E.w.stk (ofs ((e + A.frame - o : Nat) : Int))) y) (hv : Matched (MRel E.w) cells ys)
    (clean : known = true → Matched (CleanCell E.w) cells ys)
    (hst : Put m E.w.stk (POfs.unsigned (ofs ((e + A.frame - o : Nat) : Int))) cells m') :
    Scene E m' (write mm y.toNat ys) (A.covered n (some o) known) e cs args result ∧
      Above E m m' mm (write mm y.toNat ys) e := by
  have := outer_eq
  have small := formed.2.2.2.1
  have limit := good.fits.limit
  have room := good.fits.room
  have hz : ys.length = n := hv.1 ▸ length
  obtain ⟨inside,csaved,cslot⟩ := clear
  have hblock := h.bounded _ _ _ (hst.allowed (POfs.unsigned (ofs ((e + A.frame - o : Nat) : Int))) (by omega) (by omega))
  have hmax : stackSize = 8388608 := rfl
  have hin := ofs_inside (j := e + A.frame - o) (by omega) (by omega)
  have hd := deep (e + A.frame - o) (by omega) hin.1
  rw [Rel.stack, slot_ofs] at hy
  rw [hy, position_toNat good.fits hd]
  obtain ⟨w1,w2,w3,w4,w5⟩ := written_put good h.mem h.bounded h.data h.outside (by omega) hd hv hst
  have away : ∀ p ∈ A.spill.filter (fun p => decide (o + n ≤ p ∨ p + 8 ≤ o)), p ∈ A.spill ∧ (o + n ≤ p ∨ p + 8 ≤ o) :=
    fun p hp => ⟨(List.mem_filter.mp hp).1,of_decide_eq_true (List.mem_filter.mp hp).2⟩
  have fr : Frame E m' (write mm (E.w.top - (e + A.frame - o)) ys)
      { A with spill := A.spill.filter fun p => decide (o + n ≤ p ∨ p + 8 ≤ o) } e cs := by
    refine Frame.other good.fits h.bounded (n := n)
      ⟨h.frame.saved,h.frame.value,h.frame.slot,fun p hp => h.frame.spill p (away p hp).1⟩ ?_ hst length hz hd low ?_
    · obtain ⟨f1,f2,f3,f4,f5,f6⟩ := formed
      exact ⟨f1,f2,f3,f4,fun p hp => f5 p (away p hp).1,f6.1,f6.2.1,f6.2.2.1,fun p hp => f6.2.2.2 p (away p hp).1⟩
    · intro p hp
      dsimp only at hp ⊢
      rcases hp with ⟨r,hp⟩ | hp | hp
      · have := csaved _ hp
        have := formed.1 _ hp
        dsimp only at *
        omega
      · have := cslot _ hp
        have := formed.2.1 _ hp
        omega
      · have := away _ hp
        have := formed.2.2.2.2.1 _ this.1
        omega
  refine ⟨⟨w1,w2,w3,w4,h.stack.above good (w5 e (by omega)) low,fr.saved,fr.value,fr.slot,fun p hp => ?_⟩,
    w5 e (by omega)⟩
  replace hp : p ∈ (if known = true ∧ n = 8 then [o] else []) ++
    A.spill.filter fun p => decide (o + n ≤ p ∨ p + 8 ≤ o) := hp
  rcases List.mem_append.mp hp with h1 | h1
  · split at h1
    · next hk =>
      obtain ⟨hk,rfl⟩ := hk
      obtain rfl := List.mem_singleton.mp h1
      refine ⟨hd,fun i hi => ?_⟩
      have hc := List.getElem?_eq_getElem (l := cells) (i := i) (by omega)
      have hw := List.getElem?_eq_getElem (l := ys) (i := i) (by omega)
      have := hst.new i _ hc
      rw [hin.2] at this
      have hg := write_get (m := mm) (p := E.w.top - (e + A.frame - p)) (xs := ys) (k := i) (by omega)
      change CleanCell E.w (cell m' E.w.stk (outer - ((e + A.frame - p : Nat) : Int) + i))
        (write mm (E.w.top - (e + A.frame - p)) ys (E.w.top - (e + A.frame - p) + i))
      rw [this, hg]
      exact (clean hk).2 i _ _ hc hw
    · exact nomatch h1
  · exact fr.spill p h1

/-- One element. -/
theorem Scene.move {E : Env} {ge : genv} (good : E.Good ge) (len : ∀ f ∈ E.table, f.lines.length < 2^64)
    {rs : regset} {m m' : LCC.Mem} {mm : Machine.Mem} {A e cs args result n cells sb so db d} {x y : Word}
    (h : Scene E m mm A e cs args result) (formed : A.Formed)
    (sp : rs (.IR .RSP) = .Vptr E.w.stk (ofs ((e + A.frame : Nat) : Int))) (low : e ≤ E.w.depth)
    (deep : E.Backed (e + A.frame)) (pos : 0 < n)
    (readable : From E.vars rs m n (.Vptr sb so)) (writable : Into E.table E.vars rs m A n cells (.Vptr sb so) (.Vptr db d))
    (hx : Rel E.w (.Vptr sb so) x) (hy : Rel E.w (.Vptr db d) y)
    (hl : Mem.loadbytes m sb (POfs.unsigned so) n = some cells)
    (hs : Mem.storebytes m db (POfs.unsigned d) cells = some m') :
    Scene E m' (write mm y.toNat (Machine.fetch mm x.toNat n)) A e cs args result := by
  have := outer_eq
  have small := formed.2.2.2.1
  have limit := good.fits.limit
  obtain ⟨hv,global⟩ := h.source good (by omega) deep pos (readable.reads good sp h.data deep (by omega) pos) hx hl
  exact h.target good len formed low deep pos (loadbytes_inv hl).2.1 hy hv (storebytes_put hs) (writable.place good sp h.data hv global)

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
    (deep : E.Backed (e + A.frame)) (pos : 0 < n) {count : Nat} :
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
        obtain ⟨f0,f1,f2⟩ := fair cells m1 hl hs
        have := ih (s := { s with mem := write s.mem y.toNat (Machine.fetch s.mem x.toNat n) }) (h.move good len formed sp low deep pos f0 f1 hu hv hl hs) (hu.advance n) (hv.advance n) f2 hm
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
  have hdeep := h.backing good formed deep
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

/-! ## Copies by a load and a store -/

theorem MRel.mod {w : World} {c y} (h : MRel w c y) : MRel w c (y % 256) := by
  cases c with
  | Byte b =>
    cases h
    exact Nat.mod_eq_of_lt b.isLt
  | Fragment v q k =>
    cases q with
    | Q64 =>
      obtain ⟨hk,x,hx,rfl⟩ := h
      exact ⟨hk,x,hx,Nat.mod_mod _ _⟩
    | Q32 => exact h
  | _ => exact h

/-- The bytes which reach the target through a register. -/
theorem Matched.digits {R : Memval → Nat → Prop} (mod : ∀ {c y}, R c y → R c (y % 256)) {cells : List Memval}
    {mm : Machine.Mem} {p n y : Nat} (h : Matched R cells (Machine.fetch mm p n))
    (hy : ∀ k < n, byteOf y k = mm (p+k) % 256) : Matched R cells (Binary.digits n y) := by
  refine ⟨by rw [h.1, Machine.fetch_length, digits_length],fun i c z hc hz => ?_⟩
  have hi := (List.getElem?_eq_some_iff.mp hz).1
  rw [digits_length] at hi
  rw [digits_get hi] at hz
  cases hz
  rw [hy i hi]
  exact mod (h.2 i c _ hc (fetch_get hi))

theorem read_lt {m : Machine.Mem} {p n : Nat} : read m p n < 256^n := by
  induction n generalizing p with
  | zero => exact Nat.one_pos
  | succ n ih =>
    have := ih (p := p+1)
    unfold read at this ⊢
    rw [Machine.fetch_succ, List.map_cons, unsigned, Nat.pow_succ]
    omega

/-- The word in the register after the load. -/
theorem take_exec {n : Size} {d : Reg} {p : Word} {s : State} : ∃ y : Word,
    (Move.take n d).exec p s = { s with regs := set s.regs d y } ∧
      (∀ k < n.bytes, byteOf y.toNat k = s.mem (p.toNat+k) % 256) ∧
      (n = .b4 → y.toNat < 2^32) ∧ (n ≠ .b8 → (s.regs d).toNat < 2^32 → y.toNat < 2^32) := by
  have wide : ∀ x k, k < 8 → byteOf (BitVec.ofNat 64 x).toNat k = byteOf x k := fun x k hk => by
    rw [BitVec.toNat_ofNat, show 2^64 = 256^8 by decide, byteOf_word 8 hk]
  have part : ∀ m old, m = 1 ∨ m = 2 → ∀ x, x < 256^m → (∀ k < m,
        byteOf (BitVec.ofNat 64 (x + 256^m * (old / 256^m))).toNat k = byteOf x k) ∧
      (old < 2^32 → (BitVec.ofNat 64 (x + 256^m * (old / 256^m))).toNat < 2^32) := by
    intro m old hm x hx
    constructor
    · intro k hk
      rw [wide _ _ (by omega), ← byteOf_word m hk, Nat.add_mul_mod_self_left, byteOf_word m hk]
    · intro ho
      rw [BitVec.toNat_ofNat]
      refine Nat.lt_of_le_of_lt (Nat.mod_le _ _) ?_
      rcases hm with rfl | rfl <;> dsimp only [Nat.reducePow] at hx ⊢ <;> omega
  cases n with
  | b8 => exact ⟨_,rfl,fun k hk => (wide _ _ hk).trans (read_byte hk),nofun,fun h => absurd rfl h⟩
  | b4 =>
    refine ⟨_,rfl,fun k hk => ?_,fun _ => wide_short _,fun _ _ => wide_short _⟩
    refine Eq.trans ?_ (read_byte (n := 4) hk)
    rw [Size.extend, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (b := 2^64) (by omega),
      show 2^32 = 256^4 by decide]
    exact byteOf_word 4 hk
  | b1 =>
    obtain ⟨h1,h2⟩ := part 1 (s.regs d).toNat (.inl rfl) _ (read_lt (m := s.mem) (p := p.toNat))
    exact ⟨_,rfl,fun k hk => (h1 k hk).trans (read_byte hk),nofun,fun _ => h2⟩
  | b2 =>
    obtain ⟨h1,h2⟩ := part 2 (s.regs d).toNat (.inr rfl) _ (read_lt (m := s.mem) (p := p.toNat))
    exact ⟨_,rfl,fun k hk => (h1 k hk).trans (read_byte hk),nofun,fun _ => h2⟩

theorem Operand.found {E : Env} {ge : genv} (good : E.Good ge) {rs m s f k A e cs} {pc size : Nat} {mv a op}
    (p : Operand E.table E.vars f (pc+size) mv a op) (h : Facts E rs m s f k pc A e cs) (choice : Flags) :
    ∃ x : Word, op.exec (E.at f (pc+size)) choice s = some (mv.exec x { s with rip := E.at f (pc+size) }) ∧
      Rel E.w (eval_addrmode64 ge a rs) x ∧ (A.Known a → Known E.w (eval_addrmode64 ge a rs)) := by
  cases p with
  | direct place =>
    exact ⟨_,Move.at_exec,address_eval ge place h.regs,fun hc => address_known place fun r hr => (h.clean r (hc r hr)).1⟩
  | symbol place =>
    have hcl := symbol_place good place rs
    exact ⟨_,rfl,hcl.rel,fun _ => hcl.1⟩

theorem eval_congr {ge : genv} {a : Addrmode} {rs rs' : regset} (h : ∀ r : Ireg, rs (.IR r) = rs' (.IR r)) :
    eval_addrmode64 ge a rs = eval_addrmode64 ge a rs' := by
  obtain ⟨b,i,c⟩ := a
  cases b <;> cases i <;> cases c <;> simp only [eval_addrmode64, h]

/-- After the load. The register has no value in Asm. -/
theorem Facts.passed {E : Env} {rs m s f k A e cs} {pc : Nat} {pc' : Int} {r : Ireg} {n : Size} {y : Word}
    (h : Facts E rs m s f k pc A e cs) (sp : r ≠ .RSP) (four : n = .b4 → y.toNat < 2^32)
    (less : n ≠ .b8 → (s.regs (num r)).toNat < 2^32 → y.toNat < 2^32) :
    Facts E (nextinstr (Pregmap.set (.IR r) .Vundef rs)) m
      { s with rip := E.at f pc', regs := set s.regs (num r) y } f (k+1) pc' (A.passed r n) e cs := by
  have := h.assign (B := A.passed r n) (pc' := pc') (d := r) (v := .Vundef) (x := y) sp trivial ⟨rfl,rfl,rfl,rfl⟩
    (fun q hq => .inl (other_mem hq))
    (fun hl => .inl (let ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp hl; ⟨of_decide_eq_true h2,h1⟩))
    (fun q hq => (List.mem_cons.mp hq).elim (fun he => .inr ⟨he,nofun⟩) fun hq => .inl (other_mem hq))
    (fun q hq => (List.mem_cons.mp hq).elim (fun he => .inr ⟨he,trivial,trivial⟩) fun hq => .inl (other_mem hq))
    (fun q hq => by
      by_cases hn : q = num r
      · refine .inr ⟨hn,?_⟩
        subst hn
        cases n with
        | b8 => exact absurd rfl (other_mem hq).1
        | b4 => exact four rfl
        | _ => exact less nofun (h.short _ hq fun e => sp (num_inj (b := .RSP) e))
      · refine .inl ⟨hn,?_⟩
        cases n with
        | b8 => exact (other_mem hq).2
        | b4 => exact ((List.mem_cons.mp hq).resolve_left hn |> other_mem).2
        | _ => exact hq)
  exact this.flagged (b := A.stale) fun hs c b hb => h.flags hs c b (Eq.trans rfl hb)

/-- After the store. -/
theorem Facts.landed {E : Env} {rs m s f k A e cs} {pc : Int} (h : Facts E rs m s f k pc A e cs) {S m' mm'} (pc' : Int)
    (scene : Scene E m' mm' { A with spill := S } e cs f.args f.result) :
    Facts E (nextinstr rs) m' { s with rip := E.at f pc', mem := mm' } f (k+1) pc' { A with spill := S } e cs := by
  refine ⟨h.table,?_,h.sp,rfl,?_,?_,?_,scene.mem,scene.bounded,scene.data,scene.outside,scene.stack,h.low,
    scene.frame,⟨h.kept.1,h.kept.2⟩,h.link,h.plain,h.clean,h.short⟩
  · change Val.offset_ptr (rs .PC) _ = _
    rw [h.pc, next_index]
  · exact h.regs
  · exact fun hs c b hb => h.flags hs c b hb
  · exact h.floats

/-- A load and a store of bytes that need not be a value, in one step of
    `Raw.semantics`. -/
theorem Facts.pair_step {E : Env} {ge : genv} (good : E.Good ge)
    (len : ∀ f ∈ E.table, f.lines.length < 2^64) {rs m s f k A e cs}
    {pc m1 m2 : Nat} {i i' r a b op1 op2 st'} {n : Size} (h : Facts E rs m s f k pc A e cs) (formed : A.Formed)
    (deep : E.Deep (.State rs m)) (fair : FairPair E.table E.vars ge rs m A i i')
    (form : Raw.pair i i' = some (r,a,b,n.bytes)) (load : f.fetch pc = some ⟨m1,op1⟩)
    (source : Operand E.table E.vars f (pc+m1) (.take n (num r)) a op1) (store : f.fetch (pc+m1) = some ⟨m2,op2⟩)
    (target : Operand E.table E.vars f (pc+m1+m2) (.store n (num r)) b op2) (sp : r ≠ .RSP) (free : r ∉ parts b)
    (wide : Wide E rs m A e) (next : f.Flows (k+2) (A.through r n a b) (pc+m1+m2))
    (hx : Raw.copy ge r a b n.bytes rs m = some st') (choices : Nat → Flags) :
    ∃ t, Steps E.Stop choices s ([pc,pc+m1].map fun p : Nat => E.at f p) t ∧ Match E st' t := by
  obtain ⟨sb,so,db,d,cells,m',ha,hb,hl,hs,rfl⟩ := Raw.copy_inv hx
  change eval_addrmode64 ge a rs = _ at ha
  change eval_addrmode64 ge b _ = _ at hb
  have pos : 0 < n.bytes := by cases n <;> decide
  have hst := storebytes_put hs
  have hsmall := h.small good formed
  have deep := h.backing good formed deep
  have length := (loadbytes_inv hl).2.1
  obtain ⟨x,go1,hx,kx⟩ := source.found good h (choices 0)
  obtain ⟨y,hy,bytes,four,less⟩ := take_exec (n := n) (d := num r) (p := x) (s := { s with rip := E.at f (pc+m1) })
  rw [hy] at go1
  have h1 := h.passed (pc := pc) (pc' := ((pc+m1 : Nat) : Int)) sp four less
  obtain ⟨z,go2,hz,kz⟩ := target.found good h1 (choices 1)
  rw [eval_congr (rs := nextinstr (Pregmap.set (.IR r) .Vundef rs)) (rs' := Pregmap.set (.IR r) .Vundef rs)
    fun _ => rfl] at hz kz
  have put : ∀ t : State, t.regs (num r) = y → (Move.store n (num r)).exec z t =
      { t with mem := write t.mem z.toNat (Binary.digits n.bytes y.toNat) } := fun t ht => by rw [← ht]; rfl
  rw [put _ (if_pos rfl)] at go2
  have go1 := run_one (choices := choices) good h.table (show e + A.frame < 2^63 by omega) load h.outside h.rip
    h.rsp_eq go1
  have go2 := run_one (choices := fun i => choices (i+1)) good h.table (show e + (A.passed r n).frame < 2^63 from
    (by omega : e + A.frame < 2^63)) store h1.outside h1.rip h1.rsp_eq go2
  -- The bytes, and what is known of them.
  have scene : Scene E m s.mem A e cs f.args f.result := ⟨h.mem,h.bounded,h.data,h.outside,h.stack,h.frame⟩
  obtain ⟨fair1,fair2⟩ := fair r a b _ form
  rw [ha] at fair1 fair2 hx kx
  rw [hb] at fair2 hz kz
  have var : ∀ {c o}, Known E.w (.Vptr c o) → (∀ i : Nat, i < n.bytes → Mem.perm m c (POfs.unsigned o + i) .Cur .Readable) →
      (E.w.place c).isSome = true := by
    intro c o hk hp
    rcases hk with hk | hk
    · exact hk
    · exact nomatch (h.data.inert c hk _ _ _ (hp 0 pos)).2
  have reads : E.w.Reads (e + A.frame) n.bytes sb so := by
    rcases fair1 with (⟨o,ho,hi⟩ | hf | aim) | hf
    · rw [own_inv ho, stack_address ge h.sp] at ha
      injection ha with hb ho
      subst hb ho
      exact .inr ⟨rfl,e + A.frame - o,by congr 1; omega,by omega,by omega⟩
    · exact .inl (var (kx hf) (loadbytes_inv hl).1)
    · obtain ⟨i,_,_,he,_,_,_,h1,h2⟩ := h.aimed good len formed wide pos aim
      rw [he] at ha
      injection ha with hb ho
      subst hb ho
      exact .inr ⟨rfl,i,rfl,h1,h2⟩
    · exact hf.reads good h.sp h.data deep hsmall pos
  obtain ⟨hv,clean⟩ := scene.source good hsmall deep pos reads hx hl
  have hv := hv.digits MRel.mod bytes
  have clean : A.Known a ∨ (E.w.place sb).isSome = true → Matched (CleanCell E.w) cells (Binary.digits n.bytes y.toNat) :=
    fun hk => (clean (hk.elim (fun hk => var (kx hk) (loadbytes_inv hl).1) id)).digits (fun h => ⟨h.1,h.2.mod⟩) bytes
  have known : A.Known b → Known E.w (.Vptr db d) := fun hk => kz fun q hq =>
    .tail _ (List.mem_filter.mpr ⟨hk q hq,decide_eq_true fun he => free (num_inj he ▸ hq)⟩)
  have same : ∀ q : Ireg, q ≠ r →
      nextinstr (nextinstr (Pregmap.set (.IR r) .Vundef rs)) (.IR q) = rs (.IR q) := fun q hq => by
    change Pregmap.set (.IR r) .Vundef rs (.IR q) = _
    exact if_neg fun e => hq (Preg.IR.inj e)
  have : ∃ S W, A.through r n a b = { A.passed r n with spill := S, wide := W } ∧
      Scene E m' (write s.mem z.toNat (Binary.digits n.bytes y.toNat)) { A.passed r n with spill := S } e cs f.args f.result ∧
      Wide E (nextinstr (nextinstr (Pregmap.set (.IR r) .Vundef rs))) m'
        { A.passed r n with spill := S, wide := W } e := by
    unfold Abs.through
    cases ht : A.target n.bytes b with
    | some o =>
      obtain ⟨ho,hc⟩ := Option.filter_eq_some_iff.mp ht
      have hc : A.Clear o n.bytes := of_decide_eq_true hc
      have hin := hc.1
      rw [own_inv ho, stack_address ge ((show Pregmap.set (.IR r) .Vundef rs (.IR .RSP) = rs (.IR .RSP) from
        if_neg fun he => sp (by cases he; rfl)).trans h.sp),
        show ((e + A.frame : Nat) : Int) - (o : Int) = ((e + A.frame - o : Nat) : Int) by omega] at hb
      injection hb with hb hd
      subst hb hd
      obtain ⟨this,above⟩ := scene.own good (known := decide (A.Known a)) formed h.low deep pos length hc hz hv
        (fun hk => clean (.inl (of_decide_eq_true hk))) hst
      refine ⟨_,_,rfl,⟨this.mem,this.bounded,this.data,this.outside,this.stack,this.frame.saved,this.frame.value,
        this.frame.slot,this.frame.spill⟩,?_⟩
      refine wide.above good len h.stack above rfl rfl fun x hx => ?_
      obtain ⟨hx,hn⟩ := List.mem_filter.mp hx
      exact ⟨hx,fun q hq => same q fun e => of_decide_eq_true hn (by rw [← hq, e])⟩
    | none =>
      have := scene.target good len formed h.low deep pos length hz hv hst (by
        rcases fair2 with (hs | ⟨h1,h2⟩ | aim) | hi
        · rw [ht] at hs
          exact nomatch hs
        · exact .inl ⟨var (known h2) fun i hi => Mem.perm_implies _ _ _ _ _ _ (hst.allowed _ (by omega) (by omega)) (by constructor),
            clean (.inl h1)⟩
        · have wide1 : Wide E (Pregmap.set (.IR r) .Vundef rs) m { A with wide := A.wide.filter (·.1 ≠ num r) } e :=
            wide.move rfl rfl fun x hx => ⟨(List.mem_filter.mp hx).1,fun q hq =>
              if_neg fun e => of_decide_eq_true (List.mem_filter.mp hx).2 (by rw [← hq, Preg.IR.inj e])⟩
          have aim1 : ({ A with wide := A.wide.filter (·.1 ≠ num r) } : Abs).Aimed n.bytes b := by
            unfold Abs.Aimed at aim ⊢
            split at aim
            · next q c =>
              obtain ⟨x,hx,hq,hc⟩ := aim
              refine ⟨x,List.mem_filter.mpr ⟨hx,decide_eq_true fun e => free ?_⟩,hq,hc⟩
              rw [show r = q from num_inj (e.symm.trans hq)]
              exact .head _
            · exact aim.elim
          obtain ⟨i,lo,hi,he,act,l1,l2,h3,h4⟩ := wide1.aimed (ge := ge) good len formed h.stack pos aim1
          rw [hb] at he
          injection he with e1 e2
          subst e1 e2
          have hblock := h.bounded _ _ _ (hst.allowed (POfs.unsigned (ofs (i : Int))) (by omega) (by omega))
          have hmax : stackSize = 8388608 := rfl
          have h3 : i ≤ e + A.frame := h3
          have hin := ofs_inside (j := i) (by omega) (by omega)
          exact .inr ⟨rfl,_,lo,hi,.inr rfl,act.congr rfl rfl,by omega,by omega⟩
        · exact (hi sb so cells rfl hl).place good h.sp h.data hv fun hg => clean (.inr hg))
      exact ⟨A.spill,[],rfl,⟨this.mem,this.bounded,this.data,this.outside,this.stack,this.frame.saved,this.frame.value,
        this.frame.slot,this.frame.spill⟩,.none rfl⟩
  obtain ⟨S,W,he,scene,hw⟩ := this
  rw [he] at next
  exact ⟨_,go1.append go2,((h1.landed (((pc+m1 : Nat) : Int) + (m2 : Int)) scene).rewide W).flow hw next⟩

end LCC.Binary.Calls
