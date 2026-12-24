/-
  Mach states and expanded assembly states: programs, return addresses,
  stack frames and the bytes of stack in use.
-/
import LCC.AArch64.ExpandBranch
import LCC.AArch64.ExpandMemory
import LCC.AArch64.AsmReturn
import LCC.AArch64.AsmSimulation
import LCC.AArch64.EvalInject

namespace LCC.AArch64.Expand
open Asm Asmgen Smallstep

/-! ## Programs -/

/-- `xp` is the expansion of the assembly generated for `p`. -/
structure Linked (syms : Symbols) (abi : Archi.AbiKind) (p : Mach.program) (xp : Asm.Program) :
    Prop where
  symbols : ∀ id, LCC.Genv.find_symbol (LCC.Genv.globalenv xp) id =
    LCC.Genv.find_symbol (LCC.Genv.globalenv p) id
  senv : Senv.equiv (LCC.Genv.to_senv (LCC.Genv.globalenv p)) (LCC.Genv.to_senv (LCC.Genv.globalenv xp))
  internal : ∀ b f, LCC.Genv.find_funct_ptr (LCC.Genv.globalenv p) b = some (.Internal f) →
    ∃ tf xf, transf_function syms f = .ok tf ∧ expand_function abi tf = .ok xf ∧
      LCC.Genv.find_funct_ptr (LCC.Genv.globalenv xp) b = some (.Internal xf)
  external : ∀ b ef, LCC.Genv.find_funct_ptr (LCC.Genv.globalenv p) b = some (.External ef) →
    LCC.Genv.find_funct_ptr (LCC.Genv.globalenv xp) b = some (.External ef)
  initial : ∀ m, LCC.Genv.init_mem p = some m → LCC.Genv.init_mem xp = some m
  main : xp.prog_main = p.prog_main

private theorem senv_trans {a b c : Senv.T} (h : Senv.equiv a b) (h' : Senv.equiv b c) :
    Senv.equiv a c :=
  ⟨fun id => (h'.1 id).trans (h.1 id), fun id => (h'.2.1 id).trans (h.2.1 id),
    fun b => (h'.2.2 b).trans (h.2.2 b)⟩

theorem linked {syms : Symbols} {abi : Archi.AbiKind} {p : Mach.program} {tp xp : Asm.Program}
    (gen : transf_program syms p = .ok tp) (exp : expand_program abi tp = .ok xp) :
    Linked syms abi p xp := by
  have mg := transf_program_match gen
  have mx : match_program (fun _ f tf => expand_fundef abi f = .ok tf) (fun v₁ v₂ => v₁ = v₂) tp xp :=
    match_transform_partial_program (expand_fundef abi) tp xp exp
  have find : ∀ {b f}, LCC.Genv.find_funct_ptr (LCC.Genv.globalenv p) b = some f →
      ∃ tf xf, Asmgen.transf_fundef syms f = .ok tf ∧ expand_fundef abi tf = .ok xf ∧
        LCC.Genv.find_funct_ptr (LCC.Genv.globalenv xp) b = some xf := by
    intro b f h
    obtain ⟨tf, h', e⟩ := functions_translated mg h
    obtain ⟨xf, h'', e'⟩ := LCC.Genv.find_funct_ptr_transf_partial (expand_fundef abi) mx h'
    exact ⟨tf, xf, e, e', h''⟩
  refine ⟨fun id => (LCC.Genv.find_symbol_transf_partial (expand_fundef abi) mx id).trans
      (symbols_preserved mg id),
    senv_trans (senv_preserved mg) (LCC.Genv.senv_transf_partial (expand_fundef abi) mx), ?_, ?_,
    fun m h => LCC.Genv.init_mem_transf_partial (expand_fundef abi) mx
      (LCC.Genv.init_mem_transf_partial (Asmgen.transf_fundef syms) mg h),
    (match_program_main mx).trans (match_program_main mg)⟩
  · intro b f h
    obtain ⟨tf, xf, e, e', h'⟩ := find h
    cases ht : transf_function syms f <;>
      simp only [Asmgen.transf_fundef, transf_partial_fundef, ht, Res.bind_def, Res.bind, Res.pure_def] at e <;>
      try contradiction
    cases e
    rename_i tf
    cases hx : expand_function abi tf <;>
      simp only [expand_fundef, transf_partial_fundef, hx, Res.bind_def, Res.bind, Res.pure_def] at e' <;>
      try contradiction
    cases e'
    exact ⟨tf, _, rfl, hx, h'⟩
  · intro b ef h
    obtain ⟨tf, xf, e, e', h'⟩ := find h
    cases e
    cases e'
    exact h'

/-! ## Return addresses -/

/-- The return address of a call that is followed by `c`: the byte offset of
    the replacement of the code generated for `c`. -/
def return_address (syms : Symbols) (abi : Archi.AbiKind) (f : Mach.Function) (c : Mach.code)
    (ofs : Ptrofs) : Prop :=
  ∀ tf xf tc, transf_function syms f = .ok tf → expand_function abi tf = .ok xf →
    transl_code syms f c false = .ok tc →
    ∃ pre suf, groups abi tf = .ok (pre ++ suf) ∧ suf.map Prod.fst = tc ∧
      POfs.unsigned ofs = bytes (flatten pre)

theorem return_address_unique' {syms : Symbols} {abi : Archi.AbiKind} {f : Mach.Function}
    {c : Mach.code} {tf xf : Asm.Function} {tc : Code} {pre suf : List Group} {ra : Ptrofs}
    (h : return_address syms abi f c ra) (hf : transf_function syms f = .ok tf)
    (hx : expand_function abi tf = .ok xf) (hc : transl_code syms f c false = .ok tc)
    (gr : groups abi tf = .ok (pre ++ suf)) (map : suf.map Prod.fst = tc) :
    ra = POfs.repr (bytes (flatten pre)) := by
  obtain ⟨p, s, gr', map', e⟩ := h tf xf tc hf hx hc
  have eq : p ++ s = pre ++ suf := Res.ok.inj (gr'.symm.trans gr)
  have len : s.length = suf.length := by
    have := congrArg List.length (map'.trans map.symm)
    simpa using this
  obtain ⟨rfl, -⟩ := List.append_inj' eq len
  rw [← e]
  exact (I64.repr_unsigned ra).symm

theorem return_address_exists' (syms : Symbols) (abi : Archi.AbiKind) {f : Mach.Function}
    {sg : Signature} {ros : Sum Mreg Ident} {c : Mach.code}
    (htail : .Mcall sg ros :: c <:+ f.fn_code) : ∃ ra, return_address syms abi f c ra := by
  cases htf : transf_function syms f with
  | error err => exact ⟨0, fun tf _ _ hf => by rw [htf] at hf; contradiction⟩
  | ok tf =>
  cases hx : expand_function abi tf with
  | error err =>
    refine ⟨0, fun tf' _ _ hf hx' => ?_⟩
    cases htf.symm.trans hf
    rw [hx] at hx'
    contradiction
  | ok xf =>
    obtain ⟨ac, tr, _, shape, _⟩ := transf_function_inv htf
    obtain ⟨_, tc, hc, sub⟩ := transl_code_tail htail tr
    obtain ⟨k, hk, hi⟩ := transl_cons_inv hc
    change transl_code syms f c false = .ok k at hk
    obtain ⟨body, eq⟩ := (transl_instr_tail hi).trans sub
    obtain ⟨gs, gr, code, _, bound⟩ := expand_function_inv hx
    have map := (groups_shape gr).2
    rw [shape, ← eq] at map
    obtain ⟨pre, suf, rfl, _, map⟩ := divide (a := _ :: _ :: body) map
    refine ⟨POfs.repr (bytes (flatten pre)), ?_⟩
    intro tf' xf' tc' h₁ h₂ h₃
    cases htf.symm.trans h₁
    cases hk.symm.trans h₃
    refine ⟨pre, suf, gr, map, I64.unsigned_repr _ (Int.natCast_nonneg _) ?_⟩
    have bound := bound.2
    rw [code, flatten_append, Expanded.bytes_append] at bound
    change _ ≤ POfs.max_unsigned
    omega

/-- One return address for each call, so that Mach is deterministic. It is that
    of `return_address` in functions that can be translated. -/
def returnSite (syms : Symbols) (abi : Archi.AbiKind) (f : Mach.Function) (c : Mach.code) (ofs : Ptrofs) : Prop :=
  ofs = Classical.epsilon (return_address syms abi f c)

theorem returnSite_spec {syms : Symbols} {abi : Archi.AbiKind} {f : Mach.Function} {c : Mach.code} {ra : Ptrofs}
    (some : ∃ ra, return_address syms abi f c ra) (h : returnSite syms abi f c ra) : return_address syms abi f c ra :=
  h ▸ Classical.epsilon_spec some

/-- The code after a call has a return address. -/
theorem At.site {syms : Symbols} {abi : Archi.AbiKind} {ge : Genv} {f : Mach.Function} {tf : Asm.Function} {b : Block}
    {rs : Regset} {i : Instruction} {k : Code} {c : Mach.code} (loc : At abi ge tf b rs (i :: k))
    (hf : transf_function syms f = .ok tf) (hc : transl_code syms f c false = .ok k) : ∃ ra, return_address syms abi f c ra := by
  obtain ⟨xf, pre, suf, _, ex, gr, map, _⟩ := loc
  obtain ⟨mid, suf, rfl, _, hs⟩ := divide (a := [i]) map
  obtain ⟨gs, gr', code, _, _, bound⟩ := expand_function_inv ex
  cases gr.symm.trans gr'
  refine ⟨POfs.repr (bytes (flatten (pre ++ mid))), fun tf' xf' tc' h₁ h₂ h₃ => ?_⟩
  cases hf.symm.trans h₁
  cases hc.symm.trans h₃
  refine ⟨pre ++ mid, suf, by rw [gr, List.append_assoc], hs, I64.unsigned_repr _ (Int.natCast_nonneg _) ?_⟩
  rw [code, ← List.append_assoc, flatten_append, Expanded.bytes_append] at bound
  change _ ≤ POfs.max_unsigned
  omega

/-- At a call the address of the next instruction is the return address of
    the source, and a jump to it leads to the code after the call. -/
theorem At.returns {syms : Symbols} {abi : Archi.AbiKind} {ge : Genv} {f : Mach.Function}
    {tf : Asm.Function} {b : Block} {rs : Regset} {i : Instruction} {k : Code} {c : Mach.code}
    {ra : Ptrofs} (loc : At abi ge tf b rs (i :: k)) (s : single i = true) (real : Expanded.isCall i = true)
    (hf : transf_function syms f = .ok tf) (hc : transl_code syms f c false = .ok k)
    (h : return_address syms abi f c ra) :
    (∀ xf, LCC.Genv.find_funct_ptr ge b = some (.Internal xf) →
      Expanded.returnAddress xf (rs .PC) = .Vptr b ra) ∧
    ∀ t, t .PC = Expanded.enter ge (.Vptr b ra) → At abi ge tf b t k := by
  obtain ⟨xf, pre, mid, suf, fn, gr, code, bound, hm, hs, pc, _, next⟩ := At.expose (p := [i]) loc
  have gm : flatten mid = [i] := by
    have shape := (groups_shape gr).1.split.2.split.1
    rw [shape.single (fun j hj => by rw [hm] at hj; cases List.mem_singleton.mp hj; exact s), hm]
  obtain ⟨xf', _, _, fn', ex, _, _, _⟩ := loc
  cases fn.symm.trans fn'
  have eq := return_address_unique' h hf ex hc (pre := pre ++ mid) (by rw [gr, List.append_assoc]) hs
  rw [flatten_append, gm] at eq
  obtain ⟨gs, _, _, _, _, small⟩ := expand_function_inv ex
  rw [gm] at code next
  constructor
  · intro xf' fn'
    cases fn.symm.trans fn'
    have bound' : list_length_z (flatten pre) ≤ POfs.max_unsigned := by
      rw [code] at bound
      simp only [list_length_z, List.length_append] at bound ⊢
      omega
    rw [pc, eq, Expanded.returnAddress, position_unsigned bound', code]
    congr 4
    simp only [list_length_z, Int.toNat_natCast]
    rw [← List.append_assoc]
    exact List.take_left' (by simp)
  · intro t ht
    refine next t ?_
    rw [code, ← List.append_assoc, Expanded.bytes_append] at small
    rw [ht, eq, Expanded.enter, fn]
    simp only
    rw [show POfs.unsigned (POfs.repr (bytes (flatten pre ++ [i]))) = bytes (flatten pre ++ [i]) from
        I64.unsigned_repr _ (Int.natCast_nonneg _) (by change _ ≤ POfs.max_unsigned; omega),
      Int.toNat_natCast, code, List.singleton_append, Expanded.position_append _ _ _ (Expanded.isCall_size real)]
    simp only [Expanded.entryPoint_append _ _ _ real, if_true]
    simp [list_length_z]

/-! ## The stack -/

/-- Bytes between the frame that the source allocates and its caller's. -/
def extra (abi : Archi.AbiKind) (sg : Signature) : Int := Env.extra ⟨abi, sg, none⟩

theorem extra_cases (abi : Archi.AbiKind) (sg : Signature) :
    extra abi sg = 0 ∨ extra abi sg = saveArea := by
  unfold extra Env.extra
  split
  · exact .inr rfl
  · exact .inl rfl

/-- The frame of `f`, the block `b` in the source, takes the bytes from `δ`
    to `top` of the stack block. -/
structure Frame (stk : Block) (abi : Archi.AbiKind) (j : Meminj) (m tm : Mem) (f : Mach.Function)
    (b : Block) (δ top : Int) : Prop where
  map : j b = some (stk, δ)
  size : δ + f.fn_stacksize + extra abi f.fn_sig = top
  aligned : δ % 16 = 0
  low : 0 ≤ δ
  pos : 0 ≤ f.fn_stacksize
  gap : ∀ x, δ + f.fn_stacksize ≤ x → x < top → Spare j m tm stk x

section
variable (syms : Symbols) (abi : Archi.AbiKind) (p : Mach.program) (xp : Asm.Program) (stk : Block)
    (N : Int) (j : Meminj) (m tm : Mem)

/-- Suspended callers; the last frame starts at the second index. -/
inductive Stack : List Mach.Stackframe → Int → Prop where
  | nil : Stack [] N
  | push {s fb f tf b c ac ra δ q} (below : Stack s q)
      (fn : LCC.Genv.find_funct_ptr (LCC.Genv.globalenv p) fb = some (.Internal f))
      (trf : transf_function syms f = .ok tf) (frame : Frame stk abi j m tm f b δ q)
      (tr : transl_code syms f c false = .ok ac)
      (resume : ∀ t : Regset, t .PC = Expanded.enter (LCC.Genv.globalenv xp) (.Vptr fb ra) →
        At abi (LCC.Genv.globalenv xp) tf fb t ac) :
      Stack (.Stackframe fb (.Vptr b POfs.zero) (.Vptr fb ra) c :: s) δ
end

variable {syms : Symbols} {abi : Archi.AbiKind} {p : Mach.program} {xp : Asm.Program} {stk : Block}
    {N : Int} {j j' : Meminj} {m m' tm tm' : Mem} {s : List Mach.Stackframe} {q : Int}

theorem Frame.le_top {f : Mach.Function} {b : Block} {δ top : Int}
    (h : Frame stk abi j m tm f b δ top) : δ ≤ top := by
  have size := h.size
  have := h.pos
  rcases extra_cases abi f.fn_sig with e | e <;> rw [e] at size <;> (try simp only [saveArea] at size) <;> omega

theorem Frame.keep {f : Mach.Function} {b : Block} {δ top : Int}
    (h : Frame stk abi j m tm f b δ top) (incr : inject_incr j j')
    (keep : ∀ x, δ ≤ x → Spare j m tm stk x → Spare j' m' tm' stk x) :
    Frame stk abi j' m' tm' f b δ top :=
  ⟨incr _ _ _ h.map, h.size, h.aligned, h.low, h.pos,
    fun x h₁ h₂ => keep x (by have := h.pos; omega) (h.gap x h₁ h₂)⟩

theorem Stack.keep (h : Stack syms abi p xp stk N j m tm s q) (incr : inject_incr j j')
    (keep : ∀ x, q ≤ x → Spare j m tm stk x → Spare j' m' tm' stk x) :
    Stack syms abi p xp stk N j' m' tm' s q := by
  induction h with
  | nil => exact .nil
  | push _ fn trf frame tr resume ih =>
    have := frame.le_top
    exact .push (ih fun x hx => keep x (by omega)) fn trf (frame.keep incr keep) tr resume

theorem Stack.bounds (h : Stack syms abi p xp stk N j m tm s q) (al : N % 16 = 0) (pos : 0 ≤ N) :
    q % 16 = 0 ∧ 0 ≤ q ∧ q ≤ N := by
  induction h with
  | nil => exact ⟨al, pos, Int.le_refl _⟩
  | push _ _ _ frame _ _ ih =>
    have := frame.le_top
    exact ⟨frame.aligned, frame.low, by omega⟩

/-- The caller of `main`: its stack pointer is undefined, and `main` returns to
    `Caller.address`. Not an instance elsewhere, so that other files keep
    CompCert's null pointers. -/
@[reducible] def undefinedOrigin [Caller] : Mach.Origin := ⟨.Vundef, trivial, .Vlong Caller.address, trivial⟩

attribute [local instance] undefinedOrigin

variable [Caller]

omit [Caller] in
theorem inject_base {b : Block} {δ : Int} (h : j b = some (stk, δ)) :
    Val.inject j (.Vptr b POfs.zero) (.Vptr stk (POfs.repr δ)) :=
  .inject_ptr _ _ _ _ _ h (I64.add_zero_l _).symm

theorem Stack.parent_sp (h : Stack syms abi p xp stk N j m tm s q) :
    Val.inject j (Mach.parent_sp s) (.Vptr stk (POfs.repr q)) := by
  cases h with
  | nil => exact .val_inject_undef _
  | push _ _ _ frame _ _ => exact inject_base frame.map

/-- Code addresses do not move, and a return address is never undefined. -/
theorem Stack.parent_ra (h : Stack syms abi p xp stk N j m tm s q)
    (globals : ∀ b, Pos.lt b (LCC.Genv.globalenv p).genv_next → j b = some (b, 0)) :
    Val.inject j (Mach.parent_ra s) (Mach.parent_ra s) ∧
      ∀ v, Val.inject j (Mach.parent_ra s) v → v = Mach.parent_ra s := by
  cases h with
  | nil =>
    refine ⟨.inject_long _, fun v hv => ?_⟩
    cases hv
    rfl
  | push _ fn _ _ _ _ =>
    have hb := globals _ ((LCC.Genv.globalenv p).genv_defs_range (LCC.Genv.find_funct_ptr_iff.mp fn))
    refine ⟨.inject_ptr _ _ _ _ _ hb (I64.add_zero _).symm, fun v hv => ?_⟩
    cases hv with
    | inject_ptr _ _ _ _ _ h e =>
      cases hb.symm.trans h
      rw [e]
      exact congrArg _ (I64.add_zero _)

/-! ## Bytes in use -/

/-- Stack bytes of one activation of the function at `fb`. -/
def frameBytes (abi : Archi.AbiKind) (p : Mach.program) (fb : Block) : Int :=
  match LCC.Genv.find_funct_ptr (LCC.Genv.globalenv p) fb with
  | some (.Internal f) => f.fn_stacksize + extra abi f.fn_sig
  | _ => 0

def stackBytes (abi : Archi.AbiKind) (p : Mach.program) : List Mach.Stackframe → Int
  | [] => 0
  | .Stackframe fb _ _ _ :: s => frameBytes abi p fb + stackBytes abi p s

/-- Stack bytes of all live activations. -/
def usage (abi : Archi.AbiKind) (p : Mach.program) : Mach.State → Int
  | .State s fb _ _ _ _ => frameBytes abi p fb + stackBytes abi p s
  | .Callstate s _ _ _ | .Returnstate s _ _ => stackBytes abi p s

omit [Caller] in
theorem frameBytes_eq {fb : Block} {f : Mach.Function}
    (fn : LCC.Genv.find_funct_ptr (LCC.Genv.globalenv p) fb = some (.Internal f)) :
    frameBytes abi p fb = f.fn_stacksize + extra abi f.fn_sig := by
  simp only [frameBytes, fn]

omit [Caller] in
theorem Stack.usage (h : Stack syms abi p xp stk N j m tm s q) : q = N - stackBytes abi p s := by
  induction h with
  | nil => simp [stackBytes]
  | push _ fn _ frame _ _ ih =>
    have := frame.size
    rw [stackBytes, frameBytes_eq fn]
    omega

end LCC.AArch64.Expand
