/- Placement of floating-point and symbol constants, after
   arm/Constantexpand.ml. A constant becomes an immediate, a pair
   `movw`/`movt`, or a load from a pool in the code. The result is checked:
   `Placed` states that without the pools it is the original code, that every
   load has its constant ahead and in range, and that no execution runs into
   a pool. The sizes of instructions are the estimates of CompCert; the
   assembler refuses a displacement that is out of range. -/
import LCC.ARM.Inline
import LCC.Lib.OCamlHashtbl

namespace LCC.ARM.Constants
open Asm Instruction

inductive Item where
  | inst (i : Instruction)
  /-- A pool, with a jump over it to a new label if it can be reached. -/
  | pool (jump : Option Pos) (cs : List CodeConstant)

def Item.code : Item → Code
  | .inst i => [i]
  | .pool none cs => [Pconstants cs]
  | .pool (some l) cs => [Pb l,Pconstants cs,Plabel l]

def code (items : List Item) : Code := items.flatMap Item.code

/-! ## The specification and its check -/

/-- The instruction before the placement of its constant. -/
def original : Instruction → Instruction
  | .Pflid_imm r f | .Pflid_lbl r _ f => Pflid r f
  | .Pflis_imm r f | .Pflis_lbl r _ f => Pflis r f
  | .Ploadsymbol_imm r id ofs | .Ploadsymbol_lbl r _ id ofs => Ploadsymbol r id ofs
  | i => i

def Item.original : Item → Code
  | .inst i => [Constants.original i]
  | .pool .. => []

/-- The constant that an instruction loads from a pool, and the greatest
    distance from the instruction to it. -/
def needs : Instruction → Option (CodeConstant × Nat)
  | .Pflid_lbl _ l f => some (.Float64 l f,1024)
  | .Pflis_lbl _ l f => some (.Float32 l f,1024)
  | .Ploadsymbol_lbl _ l id ofs => some (.Symbol l id ofs,4096)
  | _ => none

def constantLabel : CodeConstant → Pos
  | .Float32 l _ | .Float64 l _ | .Symbol l _ _ => l

def constantSize : CodeConstant → Nat
  | .Float64 .. => 8
  | _ => 4

/-- The number of words that CompCert expects for an instruction. -/
def words : Instruction → Nat
  | .Pflid .. | .Pflis .. => 3
  | .Pfcmpd .. | .Pfcmpzd .. | .Pfsitod .. | .Pfuitod .. | .Pftosizd .. | .Pftouizd ..
  | .Pfcmps .. | .Pfcmpzs .. | .Pfsitos .. | .Pfuitos .. | .Pftosizs .. | .Pftouizs ..
  | .Pmovite .. => 2
  | .Pbuiltin (.EF_inline_asm ..) _ _ => 256
  | .Pbuiltin .. | .Pcfi_adjust .. | .Pcfi_rel_offset .. | .Plabel .. => 0
  | .Pbtbl _ tbl => 2 + tbl.length
  | .Ploadsymbol_imm .. => 2
  | _ => 1

def poolSize (cs : List CodeConstant) : Nat := (cs.map constantSize).sum

def Item.size : Item → Nat
  | .inst i => 4 * words i
  | .pool j cs => (if j.isSome then 4 else 0) + poolSize cs

/-- Control never passes from such an instruction to the next one. -/
def noFallthrough : Instruction → Bool
  | .Pb .. | .Pbsymb .. | .Pbreg .. => true
  | _ => false

def labels (c : Code) : List Pos := c.flatMap fun
  | .Plabel l => [l]
  | .Pconstants cs => cs.map constantLabel
  | _ => []

/-- `after c d items`: the constant `c` is in a pool of `items`, `d` bytes
    after their beginning. -/
def After (c : CodeConstant) (d : Nat) (items : List Item) : Prop :=
  ∃ mid j cs cs' post, items = mid ++ .pool j (cs ++ c :: cs') :: post ∧
    d = (mid.map Item.size).sum + (if j.isSome then 4 else 0) + poolSize cs

structure Placed (c : Code) (items : List Item) : Prop where
  same : items.flatMap Item.original = c
  labels : (labels (code items)).Nodup
  loads : ∀ pre i post k range, items = pre ++ .inst i :: post → needs i = some (k,range) →
    ∃ d, After k d post ∧ 4 * words i + d ≤ range
  skipped : ∀ pre cs post, items = pre ++ .pool none cs :: post →
    post = [] ∨ ∃ pre' i, pre = pre' ++ [.inst i] ∧ noFallthrough i = true

def offset (c : CodeConstant) : List CodeConstant → Option Nat
  | [] => none
  | c' :: cs => if c' = c then some 0 else (offset c cs).map (constantSize c' + ·)

def distance (c : CodeConstant) : List Item → Option Nat
  | [] => none
  | .inst i :: k => (distance c k).map (Item.size (.inst i) + ·)
  | .pool j cs :: k => match offset c cs with
    | some d => some ((if j.isSome then 4 else 0) + d)
    | none => (distance c k).map (Item.size (.pool j cs) + ·)

def loadsOk : List Item → Bool
  | [] => true
  | .inst i :: k => (match needs i with
      | none => true
      | some (c,range) => match distance c k with
        | some d => decide (4 * words i + d ≤ range)
        | none => false) && loadsOk k
  | .pool .. :: k => loadsOk k

def skippedOk : Bool → List Item → Bool
  | _, [] => true
  | _, .inst i :: k => skippedOk (noFallthrough i) k
  | b, .pool none _ :: k => (k.isEmpty || b) && skippedOk false k
  | _, .pool (some _) _ :: k => skippedOk false k

def increasing : List Pos → Bool
  | a :: b :: l => decide (a.toNat < b.toNat) && increasing (b :: l)
  | _ => true

def check (c : Code) (items : List Item) : Bool :=
  decide (items.flatMap Item.original = c) &&
  increasing ((labels (code items)).mergeSort fun a b => decide (a.toNat ≤ b.toNat)) &&
  loadsOk items && skippedOk false items

theorem offset_split {c : CodeConstant} : ∀ {cs : List CodeConstant} {d : Nat},
    offset c cs = some d → ∃ l r, cs = l ++ c :: r ∧ d = poolSize l
  | [], _, h => by cases h
  | c' :: cs, d, h => by
    unfold offset at h
    split at h
    next e => subst e; cases h; exact ⟨[],cs,rfl,rfl⟩
    next =>
      cases ho : offset c cs with
      | none => rw [ho] at h; cases h
      | some d' =>
        rw [ho] at h; cases h
        obtain ⟨l,r,e,hd⟩ := offset_split ho
        exact ⟨c' :: l,r,by rw [e]; rfl,by rw [hd]; simp [poolSize]⟩

theorem After.cons {c : CodeConstant} {d : Nat} {items : List Item} (x : Item) (h : After c d items) :
    After c (x.size + d) (x :: items) := by
  obtain ⟨mid,j,cs,cs',post,e,hd⟩ := h
  exact ⟨x :: mid,j,cs,cs',post,by rw [e]; rfl,by rw [hd]; simp; omega⟩

theorem distance_after {c : CodeConstant} : ∀ {items : List Item} {d : Nat},
    distance c items = some d → After c d items
  | [], _, h => by cases h
  | .inst i :: k, d, h => by
    unfold distance at h
    cases hk : distance c k with
    | none => rw [hk] at h; cases h
    | some d' => rw [hk] at h; cases h; exact (distance_after hk).cons _
  | .pool j cs :: k, d, h => by
    unfold distance at h
    split at h
    next d' ho =>
      cases h
      obtain ⟨l,r,e,hd⟩ := offset_split ho
      exact ⟨[],j,l,r,k,by rw [e]; rfl,by rw [hd]; simp⟩
    next =>
      cases hk : distance c k with
      | none => rw [hk] at h; cases h
      | some d' => rw [hk] at h; cases h; exact (distance_after hk).cons _

theorem loadsOk_spec : ∀ {items : List Item}, loadsOk items = true →
    ∀ pre i post k range, items = pre ++ .inst i :: post → needs i = some (k,range) →
      ∃ d, After k d post ∧ 4 * words i + d ≤ range
  | [], _, pre, _, _, _, _, e, _ => by cases pre <;> cases e
  | .inst i :: _, h, [], _, _, _, _, e, hn => by
    cases e
    unfold loadsOk at h
    rw [hn] at h
    dsimp only at h
    split at h
    next d hd => exact ⟨d,distance_after hd,of_decide_eq_true ((Bool.and_eq_true _ _).mp h).1⟩
    next => cases h
  | .inst _ :: _, h, _ :: pre, i, post, k, range, e, hn => by
    unfold loadsOk at h
    exact loadsOk_spec ((Bool.and_eq_true _ _).mp h).2 pre i post k range (List.cons.inj e).2 hn
  | .pool .. :: _, _, [], _, _, _, _, e, _ => by cases e
  | .pool .. :: _, h, _ :: pre, i, post, k, range, e, hn => by
    unfold loadsOk at h
    exact loadsOk_spec h pre i post k range (List.cons.inj e).2 hn

theorem skippedOk_spec : ∀ {items : List Item} {b : Bool}, skippedOk b items = true →
    ∀ pre cs post, items = pre ++ .pool none cs :: post →
      post = [] ∨ (pre = [] ∧ b = true) ∨ ∃ pre' i, pre = pre' ++ [.inst i] ∧ noFallthrough i = true
  | [], _, _, pre, _, _, e => by cases pre <;> cases e
  | x :: k, b, h, [], cs, post, e => by
    cases e
    unfold skippedOk at h
    rw [Bool.and_eq_true, Bool.or_eq_true] at h
    rcases h.1 with h | h
    · exact .inl (List.isEmpty_iff.mp h)
    · exact .inr (.inl ⟨rfl,h⟩)
  | x :: k, b, h, y :: pre, cs, post, e => by
    obtain ⟨hx,ht⟩ := List.cons.inj e
    subst hx
    have step : ∀ b', skippedOk b' k = true → (b' = true → ∃ i, x = .inst i ∧ noFallthrough i = true) →
        post = [] ∨ (x :: pre = [] ∧ b = true) ∨
          ∃ pre' i, x :: pre = pre' ++ [.inst i] ∧ noFallthrough i = true := by
      intro b' h' hb
      rcases skippedOk_spec h' pre cs post ht with r | ⟨rfl,r⟩ | ⟨pre',i,rfl,r⟩
      · exact .inl r
      · obtain ⟨i,rfl,hi⟩ := hb r
        exact .inr (.inr ⟨[],i,rfl,hi⟩)
      · exact .inr (.inr ⟨x :: pre',i,rfl,r⟩)
    cases x with
    | inst i => exact step _ (by unfold skippedOk at h; exact h) fun hb => ⟨i,rfl,hb⟩
    | pool j cs' =>
      refine step false ?_ (fun hb => by cases hb)
      cases j with
      | none => unfold skippedOk at h; exact ((Bool.and_eq_true _ _).mp h).2
      | some => unfold skippedOk at h; exact h

theorem increasing_above : ∀ {l : List Pos} {a : Pos}, increasing (a :: l) = true →
    ∀ b ∈ l, a.toNat < b.toNat
  | [], _, _, _, hb => by cases hb
  | c :: l, a, h, b, hb => by
    unfold increasing at h
    rw [Bool.and_eq_true] at h
    have hac : a.toNat < c.toNat := by simpa using h.1
    rcases List.mem_cons.mp hb with rfl | hb
    · exact hac
    · exact Nat.lt_trans hac (increasing_above h.2 b hb)

theorem increasing_nodup : ∀ {l : List Pos}, increasing l = true → l.Nodup
  | [], _ => .nil
  | [a], _ => by simp
  | a :: b :: l, h => by
    refine List.nodup_cons.mpr ⟨fun hm => Nat.lt_irrefl _ (increasing_above h a hm),increasing_nodup ?_⟩
    unfold increasing at h
    exact ((Bool.and_eq_true _ _).mp h).2

theorem check_placed {c : Code} {items : List Item} (h : check c items = true) : Placed c items := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨same,lab⟩,loads⟩,skip⟩ := h
  refine ⟨same,(List.mergeSort_perm _ _).nodup_iff.mp (increasing_nodup lab),loadsOk_spec loads,?_⟩
  intro pre cs post e
  rcases skippedOk_spec skip pre cs post e with r | ⟨_,r⟩ | r
  · exact .inl r
  · cases r
  · exact .inr r

def constants (c : Code) : List CodeConstant := c.flatMap fun
  | .Pconstants cs => cs
  | _ => []

/-- The constant that the code has at a label. -/
def constantAt (l : Pos) (c : Code) : Option CodeConstant :=
  (constants c).find? fun k => decide (constantLabel k = l)

theorem constants_labels (c : Code) : ((constants c).map constantLabel).Sublist (labels c) := by
  induction c with
  | nil => exact .slnil
  | cons i c ih =>
    have e₁ : constants (i :: c) = constants [i] ++ constants c := by simp [constants]
    have e₂ : labels (i :: c) = labels [i] ++ labels c := by simp [labels]
    rw [e₁,e₂,List.map_append]
    refine .append ?_ ih
    cases i <;> simp [constants,labels]

theorem find_unique {l : List CodeConstant} (h : (l.map constantLabel).Nodup) {c : CodeConstant} (hc : c ∈ l) :
    (l.find? fun k => decide (constantLabel k = constantLabel c)) = some c := by
  induction l with
  | nil => cases hc
  | cons a l ih =>
    rw [List.map_cons,List.nodup_cons] at h
    rcases List.mem_cons.mp hc with rfl | hc
    · simp
    · have : constantLabel a ≠ constantLabel c := fun e => h.1 (e ▸ List.mem_map_of_mem hc)
      rw [List.find?_cons_of_neg (by simpa using this)]
      exact ih h.2 hc

/-- A load from a pool finds the constant of the instruction before the
    placement at its label. -/
theorem Placed.load {c : Code} {items : List Item} (h : Placed c items) {i : Instruction}
    (hi : Item.inst i ∈ items) {k : CodeConstant} {range : Nat} (hk : needs i = some (k,range)) :
    constantAt (constantLabel k) (code items) = some k := by
  obtain ⟨pre,post,rfl⟩ := List.append_of_mem hi
  obtain ⟨_,⟨mid,j,cs,cs',post',rfl,_⟩,_⟩ := h.loads pre i post k range rfl hk
  refine find_unique (h.labels.sublist (constants_labels _)) ?_
  have : Pconstants (cs ++ k :: cs') ∈ code (pre ++ .inst i :: (mid ++ .pool j (cs ++ k :: cs') :: post')) := by
    refine List.mem_flatMap.mpr ⟨.pool j (cs ++ k :: cs'),by simp,?_⟩
    cases j <;> simp [Item.code]
  exact List.mem_flatMap.mpr ⟨_,this,by simp⟩

/-! ## The placement -/

/-- Keys of the tables of CompCert, hashed as OCaml hashes them: the order of
    the constants in a pool is that of the table. -/
structure FloatKey where
  exponentBits : Nat
  mantissaBits : Nat
  bits : Nat
  deriving DecidableEq

structure SymbolKey where
  id : Ident
  ofs : Ptrofs
  deriving DecidableEq

def positive (n : Nat) : OCamlValue := go n n
where
  go : Nat → Nat → OCamlValue
  | 0, _ => .int 0
  | fuel+1, n => if n ≤ 1 then .int 0 else .block (if n % 2 = 1 then 0 else 1) [go fuel (n / 2)]

def integer (n : Int) : OCamlValue :=
  if n = 0 then .int 0 else .block (if 0 < n then 0 else 1) [positive n.natAbs]

/-- A float is a `Binary.binary_float` in CompCert. -/
def FloatKey.value (k : FloatKey) : OCamlValue :=
  let m := k.bits % 2 ^ k.mantissaBits
  let e := k.bits / 2 ^ k.mantissaBits % 2 ^ k.exponentBits
  let s := OCamlValue.int (k.bits / 2 ^ (k.mantissaBits + k.exponentBits))
  let low : Int := 2 - 2 ^ (k.exponentBits - 1) - k.mantissaBits
  if e = 2 ^ k.exponentBits - 1 then
    if m = 0 then .block 1 [s] else .block 2 [s,positive m]
  else if e = 0 then
    if m = 0 then .block 0 [s] else .block 3 [s,positive m,integer low]
  else .block 3 [s,positive (m + 2 ^ k.mantissaBits),integer (low + e - 1)]

instance : OCamlHashable FloatKey := ⟨FloatKey.value⟩
instance : OCamlHashable SymbolKey := ⟨fun k => .block 0 [positive k.id.toNat,integer (I32.unsigned k.ofs)]⟩

structure State where
  floats : OCamlHashtbl FloatKey CodeConstant := .create 39
  singles : OCamlHashtbl FloatKey CodeConstant := .create 39
  symbols : OCamlHashtbl SymbolKey CodeConstant := .create 39
  position : Nat := 0
  size : Nat := 0
  limit : Option Nat := none
  next : Pos := .xH

/-- Is there no room for `n` more bytes before the constants that wait? -/
def State.full (s : State) (n : Nat) : Bool := match s.limit with
  | none => false
  | some l => decide (l < s.position + s.size + n)

def State.reset (s : State) : State :=
  { s with floats := s.floats.clear, singles := s.singles.clear, symbols := s.symbols.clear, size := 0, limit := none }

def State.grow (s : State) (c : CodeConstant) (reach : Nat) : State :=
  let l := s.position + reach
  { s with size := s.size + constantSize c, limit := some (match s.limit with | none => l | some k => min k l),
           next := s.next.succ }

/-- The constants that wait: singles, doubles, then symbols, which have the
    longest reach. -/
def State.waiting (s : State) : List CodeConstant :=
  s.singles.fold (fun c _ k => k :: c) (s.floats.fold (fun c _ k => k :: c)
    (s.symbols.fold (fun c _ k => k :: c) []))

def flush (jump : Bool) (s : State) : List Item × State :=
  match s.waiting with
  | [] => ([],s.reset)
  | cs => if jump then ([.pool (some s.next) cs],{ s.reset with next := s.next.succ }) else ([.pool none cs],s.reset)

/-- The constants that `vmov` can encode: four bits of fraction and an
    exponent from -3 to 4. -/
def immediate (exponentBits mantissaBits bits : Nat) : Bool :=
  let e := bits / 2 ^ mantissaBits % 2 ^ exponentBits
  let bias := 2 ^ (exponentBits - 1) - 1
  decide (bias ≤ e + 3 ∧ e ≤ bias + 4 ∧ bits % 2 ^ (mantissaBits - 4) = 0)

def vfpv3 (cfg : Config) : Bool := match cfg.model with
  | .armv6 | .armv6t2 => false
  | _ => true

def instruction (cfg : Config) (small : Bool) (s : State) : Instruction → Instruction × State
  | .Pflid r f =>
    let bits := f.to_bits.toNat
    if vfpv3 cfg && immediate 11 52 bits then (Pflid_imm r f,s)
    else match s.floats.find? ⟨11,52,bits⟩ with
      | some (.Float64 l _) => (Pflid_lbl r l f,s)
      | _ => let c := CodeConstant.Float64 s.next f
        (Pflid_lbl r s.next f,{ s.grow c 1024 with floats := s.floats.add ⟨11,52,bits⟩ c })
  | .Pflis r f =>
    let bits := f.to_bits.toNat
    if vfpv3 cfg && immediate 8 23 bits then (Pflis_imm r f,s)
    else match s.singles.find? ⟨8,23,bits⟩ with
      | some (.Float32 l _) => (Pflis_lbl r l f,s)
      | _ => let c := CodeConstant.Float32 s.next f
        (Pflis_lbl r s.next f,{ s.grow c 1024 with singles := s.singles.add ⟨8,23,bits⟩ c })
  | .Ploadsymbol r id ofs =>
    let o := I32.signed ofs
    if -32768 ≤ o ∧ o ≤ 32767 ∧ cfg.thumb2_support = true ∧ small = false then (Ploadsymbol_imm r id ofs,s)
    else match s.symbols.find? ⟨id,ofs⟩ with
      | some (.Symbol l _ _) => (Ploadsymbol_lbl r l id ofs,s)
      | _ => let c := CodeConstant.Symbol s.next id ofs
        (Ploadsymbol_lbl r s.next id ofs,{ s.grow c 4096 with symbols := s.symbols.add ⟨id,ofs⟩ c })
  | i => (i,s)

def instructions (cfg : Config) (small : Bool) : Bool → Code → State → Array Item → Array Item × State
  | _, [], s, out => let (a,s) := flush false s; (out ++ a,s)
  | noFall, i :: k, s, out =>
    let n := 4 * words i
    let (a,s) := if noFall && s.full (n + 256) then flush false s
      else if s.full (n + 16) then flush true s else ([],s)
    let (i',s') := instruction cfg small s i
    instructions cfg small (noFallthrough i) k { s' with position := s'.position + 4 * words i' }
      ((out ++ a).push (.inst i'))

def expandFunction (cfg : Config) (small : Bool) (f : Asm.Function) (s : State) : Res (Asm.Function × State) :=
  let (items,s) := instructions cfg small false f.fn_code { s with next := Asmexpand.fresh f.fn_code } #[]
  if check f.fn_code items.toList then .ok (⟨f.fn_sig,code items.toList⟩,s)
  else .error (msg "ARM constants cannot be placed")

def expandDefs (cfg : Config) (small : Bool) :
    List (Ident × Globdef Asm.Fundef Unit) → State → Res (List (Ident × Globdef Asm.Fundef Unit))
  | [], _ => .ok []
  | (id,.Gfun (.Internal f)) :: k, s => do
    let (f,s) ← expandFunction cfg small f s
    let k ← expandDefs cfg small k s
    return (id,.Gfun (.Internal f)) :: k
  | d :: k, s => do
    let k ← expandDefs cfg small k s
    return d :: k

/-- With `small` symbols are loaded from the pool, which is shorter. -/
def expandProgram (cfg : Config) (small : Bool) (p : Asm.Program) : Res Asm.Program := do
  let defs ← expandDefs cfg small p.prog_defs {}
  return ⟨defs,p.prog_public,p.prog_main⟩

theorem expandFunction_placed {cfg : Config} {small : Bool} {f f' : Asm.Function} {s s' : State}
    (h : expandFunction cfg small f s = .ok (f',s')) :
    f'.fn_sig = f.fn_sig ∧ ∃ items, f'.fn_code = code items ∧ Placed f.fn_code items := by
  unfold expandFunction at h
  split at h
  split at h
  next hc => cases h; exact ⟨rfl,_,rfl,check_placed hc⟩
  next => cases h

/-- A definition and the one that is printed. -/
inductive PlacedDef : Ident × Globdef Asm.Fundef Unit → Ident × Globdef Asm.Fundef Unit → Prop where
  | function (id : Ident) (f f' : Asm.Function) (items : List Item) : f'.fn_sig = f.fn_sig →
      f'.fn_code = code items → Placed f.fn_code items →
      PlacedDef (id,.Gfun (.Internal f)) (id,.Gfun (.Internal f'))
  | other (d) : PlacedDef d d

theorem expandDefs_placed {cfg : Config} {small : Bool} :
    ∀ {defs defs' : List (Ident × Globdef Asm.Fundef Unit)} {s : State},
      expandDefs cfg small defs s = .ok defs' → ListForall2 PlacedDef defs defs'
  | [], _, _, h => by cases h; exact .nil
  | (id,.Gfun (.Internal f)) :: k, _, _, h => by
    unfold expandDefs at h
    obtain ⟨⟨f',s'⟩,hf,h⟩ := Res.bind_inversion h
    obtain ⟨k',hk,h⟩ := Res.bind_inversion h
    cases h
    obtain ⟨hs,items,hc,hp⟩ := expandFunction_placed hf
    exact .cons (.function id f f' items hs hc hp) (expandDefs_placed hk)
  | (id,.Gfun (.External e)) :: k, _, _, h => by
    unfold expandDefs at h
    obtain ⟨k',hk,h⟩ := Res.bind_inversion h
    cases h
    exact .cons (.other _) (expandDefs_placed hk)
  | (id,.Gvar v) :: k, _, _, h => by
    unfold expandDefs at h
    obtain ⟨k',hk,h⟩ := Res.bind_inversion h
    cases h
    exact .cons (.other _) (expandDefs_placed hk)

theorem expandProgram_placed {cfg : Config} {small : Bool} {p p' : Asm.Program}
    (h : expandProgram cfg small p = .ok p') :
    ListForall2 PlacedDef p.prog_defs p'.prog_defs ∧ p'.prog_public = p.prog_public ∧
      p'.prog_main = p.prog_main := by
  obtain ⟨defs,hd,h⟩ := Res.bind_inversion h
  cases h
  exact ⟨expandDefs_placed hd,rfl,rfl⟩

end LCC.ARM.Constants
