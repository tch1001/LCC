/- Effective addresses for all ARM Mach addressing forms. -/
import LCC.ARM.OperationProof

namespace LCC.ARM.Asmgen

open Asm Asm.Preg Asm.Ireg Asm.Instruction Asm.ShiftOp

def Ready (cfg : Config) (te : Genv Asm.Fundef) (fb : Block) (tf : Asm.Function)
    (ext : ExternalCall) (rs : Regset) (m : Mem) (k : Code) (a : Val)
    (P : Asm.Instruction → Regset → Val → Prop) : Prop :=
  ∃ mid i, Quiet cfg te ext ⟨rs,m⟩ ⟨mid,m⟩ ∧ AtCode te fb tf mid (i :: k) ∧
    (∀ t, t ≠ IR RA → if_preg t = true → mid t = rs t) ∧ P i mid a

variable {cfg : Config} {te : Genv Asm.Fundef} {fb : Block} {tf : Asm.Function}
  {rs : Regset} {ms : Mach.regset} {k tc : Code} {m m' : Mem}
  {a v sp : Val} {addr : Addressing} {args : List Mreg} {r : Mreg}
  {P : Asm.Instruction → Regset → Val → Prop}
  {op : Ireg → Int32 → Asm.Instruction} {gen : Option (Ireg → ShiftOp → Asm.Instruction)}
  {imm : Int32 → Int32} {chunk : MemoryChunk}

theorem indexed_ready (ext : ExternalCall) (base : Ireg) (n : Int32)
    (atc : AtCode te fb tf rs (indexed_memory_access cfg op imm base n k))
    (eq : Val.add (rs (IR base)) (Vint n) = a)
    (hi : ∀ b d mid, P (op b d) mid (Val.add (mid (IR b)) (Vint d))) :
    Ready cfg te fb tf ext rs m k a P := by
  obtain ⟨mid, b, d, steps, pc, ad, keep, _⟩ :=
    prepare_address (cfg := cfg) (k := k) base RA op imm n m ext atc
  exact ⟨mid, op b d, steps, pc, keep, (ad.trans eq) ▸ hi b d mid⟩

theorem memory_access_ready (ext : ExternalCall)
    (ag : Agree ms sp rs) (ev : eval_addressing sp addr (Mach.reglist ms args) = some a)
    (defd : a ≠ Vundef)
    (tr : transl_memory_access cfg op gen imm addr args k = .ok tc)
    (atc : AtCode te fb tf rs tc)
    (hi : ∀ b d mid, P (op b d) mid (Val.add (mid (IR b)) (Vint d)))
    (hg : ∀ g, gen = some g → ∀ b so mid,
      P (g b so) mid (Val.add (mid (IR b)) (eval_shift_op so mid))) :
    Ready cfg te fb tf ext rs m k a P := by
  unfold transl_memory_access at tr
  split at tr <;> try contradiction
  next n x =>
    obtain ⟨i, hx, h⟩ := Res.bind_inversion tr
    cases h
    change some (Val.add (ms x) (Vint n)) = _ at ev
    cases ev
    apply indexed_ready ext _ _ atc _ hi
    obtain h|h := ag.integer hx
    · rw [h] at defd; exact (defd rfl).elim
    · rw [h]
  next x y =>
    cases gen with
    | none => contradiction
    | some g =>
      obtain ⟨i, hx, h⟩ := Res.bind_inversion tr
      obtain ⟨j, hy, e⟩ := Res.bind_inversion h
      cases e
      change some (Val.add (ms x) (ms y)) = _ at ev
      cases ev
      obtain h1|h1 := ag.integer hx
      · rw [h1] at defd; exact (defd rfl).elim
      obtain h2|h2 := ag.integer hy
      · rw [h2] at defd; exact (defd (by cases ms x <;> rfl)).elim
      rw [h1,h2]
      exact ⟨rs, _, .refl _, atc, fun _ _ _ => rfl, hg g rfl i (.SOreg j) rs⟩
  next sh x y =>
    cases gen with
    | none => contradiction
    | some g =>
      obtain ⟨i, hx, h⟩ := Res.bind_inversion tr
      obtain ⟨j, hy, e⟩ := Res.bind_inversion h
      cases e
      change some (Val.add (ms x) (eval_shift sh (ms y))) = _ at ev
      cases ev
      obtain h1|h1 := ag.integer hx
      · rw [h1] at defd; exact (defd rfl).elim
      obtain h2|h2 := ag.integer hy
      · rw [h2, show eval_shift sh Vundef = Vundef by cases sh <;> rfl] at defd
        exact (defd (by cases ms x <;> rfl)).elim
      rw [h1,h2, ← transl_shift_correct rs sh j]
      exact ⟨rs, _, .refl _, atc, fun _ _ _ => rfl, hg g rfl i (transl_shift sh j) rs⟩
  next n =>
    cases tr
    change some (Val.offset_ptr sp n) = _ at ev
    cases ev
    apply indexed_ready ext _ _ atc _ hi
    rw [show rs (IR IR13) = sp from ag.stack]
    cases sp <;> first | rfl | exact (defd rfl).elim

theorem memory_access_int_ready {fn : Ireg → Ireg → ShiftOp → Asm.Instruction}
    (ext : ExternalCall)
    (ag : Agree ms sp rs) (ev : eval_addressing sp addr (Mach.reglist ms args) = some a)
    (defd : a ≠ Vundef)
    (tr : transl_memory_access_int cfg fn imm r addr args k = .ok tc)
    (atc : AtCode te fb tf rs tc)
    (hi : ∀ d, preg_of r = IR d → ∀ b so mid,
      P (fn d b so) mid (Val.add (mid (IR b)) (eval_shift_op so mid))) :
    Ready cfg te fb tf ext rs m k a P := by
  unfold transl_memory_access_int at tr
  obtain ⟨d, hd, tr'⟩ := Res.bind_inversion tr
  apply memory_access_ready ext ag ev defd tr' atc
  · exact fun b n mid => hi d (ireg_of_ok hd) b (.SOimm n) mid
  · intro g e
    cases e
    exact hi d (ireg_of_ok hd)

theorem memory_access_float_ready {fn : Freg → Ireg → Int32 → Asm.Instruction}
    (ext : ExternalCall)
    (ag : Agree ms sp rs) (ev : eval_addressing sp addr (Mach.reglist ms args) = some a)
    (defd : a ≠ Vundef)
    (tr : transl_memory_access_float cfg fn r addr args k = .ok tc)
    (atc : AtCode te fb tf rs tc)
    (hi : ∀ d, preg_of r = FR d → ∀ b n mid,
      P (fn d b n) mid (Val.add (mid (IR b)) (Vint n))) :
    Ready cfg te fb tf ext rs m k a P := by
  unfold transl_memory_access_float at tr
  obtain ⟨d, hd, tr'⟩ := Res.bind_inversion tr
  exact memory_access_ready ext ag ev defd tr' atc
    (hi d (freg_of_ok hd)) (by intro g e; contradiction)

def Load (cfg : Config) (te : Genv Asm.Fundef) (tf : Asm.Function) (m : Mem)
    (chunk : MemoryChunk) (r : Mreg) (i : Asm.Instruction) (mid : Regset) (addr : Val) :=
  plain i = true ∧ exec_instr cfg te.symbols tf i mid m = exec_load cfg chunk addr (preg_of r) mid m

def Store (cfg : Config) (te : Genv Asm.Fundef) (tf : Asm.Function) (m : Mem)
    (chunk : MemoryChunk) (r : Mreg) (i : Asm.Instruction) (mid : Regset) (addr : Val) :=
  plain i = true ∧ exec_instr cfg te.symbols tf i mid m = exec_store cfg chunk addr (preg_of r) mid m

theorem transl_load_ready (ext : ExternalCall)
    (ag : Agree ms sp rs) (ev : eval_addressing sp addr (Mach.reglist ms args) = some a)
    (ld : Memory.loadv cfg chunk m a = some v)
    (tr : transl_load cfg chunk addr args r k = .ok tc)
    (atc : AtCode te fb tf rs tc) :
    Ready cfg te fb tf ext rs m k a (Load cfg te tf m chunk r) := by
  have defd : a ≠ Vundef := by intro h; subst a; contradiction
  unfold transl_load at tr
  cases chunk <;> simp only at tr <;> try contradiction
  all_goals
    first | apply memory_access_int_ready ext ag ev defd tr atc |
      apply memory_access_float_ready ext ag ev defd tr atc
    intro d hd b n mid
    rw [Load, hd]; exact ⟨rfl,rfl⟩

theorem transl_store_ready (ext : ExternalCall)
    (ag : Agree ms sp rs) (ev : eval_addressing sp addr (Mach.reglist ms args) = some a)
    (st : Memory.storev cfg chunk m a v = some m')
    (tr : transl_store cfg chunk addr args r k = .ok tc)
    (atc : AtCode te fb tf rs tc) :
    Ready cfg te fb tf ext rs m k a (Store cfg te tf m chunk r) := by
  have defd : a ≠ Vundef := by intro h; subst a; contradiction
  unfold transl_store at tr
  cases chunk <;> simp only at tr <;> try contradiction
  all_goals
    first | apply memory_access_int_ready ext ag ev defd tr atc |
      apply memory_access_float_ready ext ag ev defd tr atc
    intro d hd b n mid
    rw [Store, hd]; exact ⟨rfl,rfl⟩

end LCC.ARM.Asmgen
