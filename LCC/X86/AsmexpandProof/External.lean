/-
  Expanded assembly with calls to external functions. A call runs in one
  step, when control reaches the entry of the function, with the arguments
  that its declared signature puts in registers and on the stack. It gives a
  number and visible events and changes no defined memory. The functions obey the
  calling convention only: the contents of the free stack below RSP are lost,
  and so are all registers which belong to the caller. Conversely the program
  owes them an aligned stack pointer and, if they are variadic, a bound on
  the number of vector registers in RAX. Steps in internal functions are
  those of the closed semantics.
-/
import LCC.X86.AsmexpandProof.Machine

namespace LCC.AsmexpandProof

open Asm

/-- The key of a position in the contents of a block. -/
def position : Pos → Int
  | .xH => 0
  | .xO p => p.toNat
  | .xI p => -(p.toNat : Int)

private theorem ofNat_toNat (n : Nat) : (Pos.ofNat (n+1)).toNat = n+1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Pos.ofNat, Pos.toNat_succ, ih]

theorem position_index (i : Int) : position (ZIndexed.index i) = i := by
  cases i with
  | ofNat n =>
    cases n with
    | zero => rfl
    | succ n => simp only [ZIndexed.index, position, ofNat_toNat]; rfl
  | negSucc n => simp only [ZIndexed.index, position, ofNat_toNat]; rfl

/-- The bytes at offsets of one block which satisfy a test are lost. -/
def forget (b : Block) (lost : Int → Bool) (m : Mem) : Mem where
  mem_contents :=
    let c := PMap.get b m.mem_contents
    PMap.set b (c.1,PTree.map (fun i v => if lost (position i) then .Undef else v) c.2) m.mem_contents
  mem_access := m.mem_access
  nextblock := m.nextblock
  access_max := m.access_max
  nextblock_noaccess := m.nextblock_noaccess
  contents_default := by
    intro b'
    dsimp only
    rw [PMap.gsspec]
    split
    · exact m.contents_default b
    · exact m.contents_default b'

theorem forget_get {b : Block} {lost : Int → Bool} {m : Mem} (b' : Block) (o : Int) :
    ZMap.get o (PMap.get b' (forget b lost m).mem_contents) =
      if b' = b ∧ lost o = true then .Undef else ZMap.get o (PMap.get b' m.mem_contents) := by
  change ZMap.get o (PMap.get b' (PMap.set b _ m.mem_contents)) = _
  rw [PMap.gsspec]
  by_cases hb : b' = b
  · subst hb
    rw [if_pos rfl]
    change ((PTree.get (ZIndexed.index o) (PTree.map _ _)).getD _ : Memval) = _
    rw [PTree.gmap, position_index]
    have hd := m.contents_default b'
    change _ = if _ then _ else ((PTree.get (ZIndexed.index o) _).getD _ : Memval)
    cases PTree.get (ZIndexed.index o) (PMap.get b' m.mem_contents).2 with
    | none =>
      by_cases hl : lost o = true
      · simp [hl, hd]
      · simp [hl]
    | some v =>
      by_cases hl : lost o = true <;> simp [hl]
  · rw [if_neg hb, if_neg fun h => hb h.1]

theorem forget_loadv {b : Block} {lost : Int → Bool} {m : Mem} {b' : Block} {o : Ptrofs} {ch : MemoryChunk} {v : Val}
    (h : Mem.loadv ch m (.Vptr b' o) = some v)
    (keep : ∀ i, POfs.unsigned o ≤ i → i < POfs.unsigned o + size_chunk ch → b' = b → lost i = false) :
    Mem.loadv ch (forget b lost m) (.Vptr b' o) = some v := by
  unfold Mem.loadv Mem.load at h ⊢
  dsimp only at h ⊢
  split at h <;> try contradiction
  next hb =>
  rw [if_pos hb]
  split at h <;> try contradiction
  next ha =>
  rw [if_pos (show Mem.valid_access (forget b lost m) ch b' (POfs.unsigned o) .Readable from ha), ← h]
  congr 2
  refine Mem.getN_exten _ _ _ _ fun i ⟨h1,h2⟩ => ?_
  rw [forget_get, if_neg]
  rintro ⟨hb,hl⟩
  rw [keep i h1 (by rw [size_chunk_conv]; exact h2) hb] at hl
  contradiction

/-- One byte which a function sees. -/
theorem forget_byte {b : Block} {lost : Int → Bool} {m : Mem} {b' : Block} {o : Int} {c : Byte}
    (h : Mem.loadbytes (forget b lost m) b' o 1 = some [.Byte c]) :
    Mem.perm m b' o .Cur .Readable ∧ ZMap.get o (PMap.get b' m.mem_contents) = .Byte c ∧
      (b' = b → lost o = false) := by
  unfold Mem.loadbytes at h
  split at h <;> try contradiction
  next hp =>
  have hp : Mem.range_perm m b' o (o+1) .Cur .Readable := hp
  have h : Mem.getN 1 o (PMap.get b' (forget b lost m).mem_contents) = [.Byte c] := Option.some.inj h
  have h : ZMap.get o (PMap.get b' (forget b lost m).mem_contents) = .Byte c := (List.cons.inj h).1
  rw [forget_get] at h
  split at h
  · contradiction
  · next hn =>
    refine ⟨hp o ⟨Int.le_refl _,by omega⟩,h,fun hb => ?_⟩
    cases hl : lost o with
    | false => rfl
    | true => exact absurd ⟨hb,hl⟩ hn

theorem forget_loadbytes {b : Block} {lost : Int → Bool} {m : Mem} {b' : Block} {o n : Int} {xs : List Memval}
    (h : Mem.loadbytes m b' o n = some xs) (keep : ∀ i, o ≤ i → i < o + n → b' = b → lost i = false) :
    Mem.loadbytes (forget b lost m) b' o n = some xs := by
  unfold Mem.loadbytes at h ⊢
  split at h <;> try contradiction
  next hp =>
  rw [if_pos (show Mem.range_perm (forget b lost m) b' o (o+n) .Cur .Readable from hp), ← h]
  congr 1
  refine Mem.getN_exten _ _ _ _ fun i ⟨h1,h2⟩ => ?_
  rw [forget_get, if_neg]
  rintro ⟨hb,hl⟩
  rw [keep i h1 (by omega) hb] at hl
  contradiction

namespace Open

/-- Meaning of external functions by name and signature: the result and the
    visible events. Undefined calls have none. -/
abbrev Meaning := String → Signature → List Val → Mem → Option (Val × Trace)

/-- The external function whose entry is at the program counter. -/
def entered (ge : genv) (rs : regset) : Option (String × Signature) :=
  match rs .PC with
  | .Vptr b o =>
    if o = POfs.zero then
      match Genv.find_funct_ptr ge b with
      | some (.External (.EF_external name sg)) => some (name,sg)
      | _ => none
    else none
  | _ => none

/-- Where an argument is when the function starts: a register, or a number of
    bytes above the return address. -/
inductive Place where
  | int (r : Ireg)
  | float (r : Freg)
  | stack (k : Nat) (ty : Typ)
  deriving DecidableEq, Repr

/-- Places of the arguments. -/
def places (sg : Signature) : Option (List Place) :=
  (loc_arguments sg).mapM fun
    | .One (.R r) => match preg_of r with
      | .IR i => some (.int i)
      | .FR f => some (.float f)
      | _ => none
    | .One (.S .Outgoing ofs ty) =>
      if 0 ≤ ofs ∧ (ty = .Tint ∨ ty = .Tlong ∨ ty = .Tfloat ∨ ty = .Tsingle) then some (.stack (4*ofs).toNat ty) else none
    | _ => none

/-- An argument on the stack is in the frame of an active function, which is
    below the outermost return address. -/
def Place.read (rs : regset) (m : Mem) (b : Block) (sp : Ptrofs) : Place → Option Val
  | .int r => some (rs (.IR r))
  | .float r => some (rs (.FR r))
  | .stack k ty =>
    if POfs.unsigned sp + 8 + k + size_chunk (chunk_of_type ty) ≤ stackSize - 8 then
      Mem.loadv (chunk_of_type ty) m (.Vptr b (POfs.add sp (POfs.repr (8 + k))))
    else none

/-- The register of the result. A signature without a result counts as an
    integer one. -/
def outcome (sg : Signature) : Preg :=
  match loc_external_result sg with
  | .One r => r
  | .Twolong _ _ => .IR .RAX

theorem outcome_cases (sg : Signature) :
    loc_external_result sg = .One (outcome sg) ∧ (outcome sg = .IR .RAX ∨ outcome sg = .FR .XMM0) := by
  unfold outcome loc_external_result map_rpair loc_result loc_result_64
  rw [if_pos (show Archi.ptr64 = true from rfl)]
  cases proj_sig_res sg <;> first | exact ⟨rfl,.inl rfl⟩ | exact ⟨rfl,.inr rfl⟩

/-- Results are numbers or undefined. -/
def number : Val → Bool
  | .Vptr _ _ => false
  | _ => true

/-- Arguments of the declared types, or undefined. -/
def typed : List Val → List Typ → Bool
  | [], [] => true
  | v :: vs, t :: ts => decide (Val.has_type v t) && typed vs ts
  | _, _ => false

theorem typed_iff {vs : List Val} {ts : List Typ} : typed vs ts = true ↔ Val.has_type_list vs ts := by
  induction vs generalizing ts with
  | nil => cases ts <;> simp [typed, Val.has_type_list]
  | cons v vs ih => cases ts <;> simp [typed, Val.has_type_list, ih]

/-- What the caller owes to a function at this stack offset. RSP points to
    the return address and is a multiple of 16 once that is popped. -/
def Ready (sg : Signature) (rs : regset) (sp : Ptrofs) : Prop :=
  POfs.unsigned sp % 16 = 8 ∧
    (sg.sig_cc.cc_vararg.isSome = true → ∃ n : Fin 9, rs (.IR .RAX) = .Vint (I32.repr n))

instance (sg : Signature) (rs : regset) (sp : Ptrofs) : Decidable (Ready sg rs sp) := by
  unfold Ready; infer_instance

/-- The part of the stack block which belongs to active functions: not the
    free part, nor the return address on top, nor the outermost one. -/
def hidden (sp : Int) (i : Int) : Bool := decide (i < sp + 8 ∨ stackSize - 8 ≤ i)

/-- Registers and memory after the call, with the result in register `d`. -/
def resumed (d : Preg) (v ra : Val) (b : Block) (sp : Ptrofs) (rs : regset) (m : Mem) : Asm.State :=
  .State (Pregmap.set .PC ra (Pregmap.set (.IR .RSP) (.Vptr b (POfs.add sp (POfs.repr 8)))
    (Pregmap.set d v (undef_caller_save_regs rs))))
    (forget b (fun i => decide (i < POfs.unsigned sp)) m)

/-- A call, from the entry of the function to the return address. -/
def answer (F : Meaning) (name : String) (sg : Signature) (rs : regset) (m : Mem) : Option (Asm.State × Trace) :=
  match rs (.IR .RSP) with
  | .Vptr b sp =>
    match (places sg).bind fun ps => ps.mapM (Place.read rs m b sp) with
    | some vs =>
      if Ready sg rs sp ∧ typed vs (proj_sig_args sg) = true then
        match F name sg vs (forget b (hidden (POfs.unsigned sp)) m), Mem.loadv Mptr m (.Vptr b sp) with
        | some (v,t), some ra => if number v then some (resumed (outcome sg) v ra b sp rs m,t) else none
        | _, _ => none
      else none
    | none => none
  | _ => none

def tick (F : Meaning) (ge : genv) : Asm.State → Option (Asm.State × Trace)
  | .State rs m =>
    match entered ge rs with
    | some (name,sg) => answer F name sg rs m
    | none => (AsmexpandProof.tick exec ge (.State rs m)).map fun s => (s,E0)

def Step (F : Meaning) (ge : genv) (s : Asm.State) (t : Trace) (s' : Asm.State) : Prop :=
  tick F ge s = some (s',t)

/-- Startup and termination are those of the closed semantics. -/
def semantics (F : Meaning) (p : Asm.program) : Smallstep.Semantics :=
  Smallstep.Semantics.ofGenv (Step F) (fun s => start p = some s)
    (fun s r => exitResult s = some r) (Genv.globalenv p)

theorem entered_iff {ge : genv} {rs : regset} {name : String} {sg : Signature} :
    entered ge rs = some (name,sg) ↔ ∃ b, rs .PC = .Vptr b POfs.zero ∧
      Genv.find_funct_ptr ge b = some (.External (.EF_external name sg)) := by
  unfold entered
  constructor
  · intro h
    split at h <;> try contradiction
    next b o hp =>
    split at h <;> try contradiction
    next ho =>
    subst ho
    split at h <;> try contradiction
    next hf =>
    cases h
    exact ⟨b,hp,hf⟩
  · rintro ⟨b,hp,hf⟩
    rw [hp]
    dsimp only
    rw [if_pos rfl, hf]

/-- Steps of internal functions are those of the closed semantics. -/
theorem tick_closed {F : Meaning} {ge : genv} {s s' : Asm.State} (h : AsmexpandProof.tick exec ge s = some s') :
    tick F ge s = some (s',E0) := by
  cases s with
  | State rs m =>
  obtain ⟨b,o,f,_,_,_,hp,hf,_⟩ := tick_internal h
  have : entered ge rs = none := by
    cases he : entered ge rs with
    | none => rfl
    | some x =>
      obtain ⟨b',hp',hf'⟩ := entered_iff.mp he
      rw [hp] at hp'
      cases hp'
      rw [hf] at hf'
      exact nomatch hf'
  unfold tick
  dsimp only
  rw [this]
  dsimp only
  rw [h]
  rfl

/-- A step is one of the closed semantics or a call. -/
theorem tick_inv {F : Meaning} {ge : genv} {rs : regset} {m : Mem} {s' : Asm.State} {t : Trace}
    (h : tick F ge (.State rs m) = some (s',t)) :
    (AsmexpandProof.tick exec ge (.State rs m) = some s' ∧ t = E0) ∨
    ∃ name sg, entered ge rs = some (name,sg) ∧ answer F name sg rs m = some (s',t) := by
  unfold tick at h
  dsimp only at h
  split at h
  · next name sg he => exact .inr ⟨name,sg,he,h⟩
  · obtain ⟨u,hu,he⟩ := Option.map_eq_some_iff.mp h
    cases he
    exact .inl ⟨hu,rfl⟩

theorem answer_inv {F : Meaning} {name : String} {sg : Signature} {rs : regset} {m : Mem} {s' : Asm.State}
    {t : Trace} (h : answer F name sg rs m = some (s',t)) :
    ∃ b sp ps vs v ra, rs (.IR .RSP) = .Vptr b sp ∧ places sg = some ps ∧
      ps.mapM (Place.read rs m b sp) = some vs ∧ Ready sg rs sp ∧ number v = true ∧
      Val.has_type_list vs (proj_sig_args sg) ∧
      F name sg vs (forget b (hidden (POfs.unsigned sp)) m) = some (v,t) ∧
      Mem.loadv Mptr m (.Vptr b sp) = some ra ∧ s' = resumed (outcome sg) v ra b sp rs m := by
  unfold answer at h
  split at h
  · next b sp hs =>
    split at h
    · next vs hr =>
      obtain ⟨ps,hp,hr⟩ := Option.bind_eq_some_iff.mp hr
      split at h
      · next ready =>
        split at h
        · next v t' ra hv hl =>
          split at h
          · next hn =>
            cases h
            exact ⟨b,sp,ps,vs,v,ra,hs,hp,hr,ready.1,hn,typed_iff.mp ready.2,hv,hl,rfl⟩
          · cases h
        · cases h
      · cases h
    · cases h
  · cases h

end Open

end LCC.AsmexpandProof
