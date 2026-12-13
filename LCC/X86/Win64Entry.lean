/-
  LCC — Lean C Compiler
  The Win64 leaf prologue. Execute the actual generated MOVQ and MOVSD
  stores on an incoming register file and a word stack. Caller-supplied
  shadow space can contain arbitrary values, including undefined words.
-/
import LCC.X86.ScalarLeaf

namespace LCC.X86_64.Win64
open X86_32 (Scalar Stack State)

abbrev Registers := Asm.Preg → Int64

/-- Raw register contents, including the unspecified upper half of a
    narrow scalar argument. -/
def bits : Scalar → Int32 → Int64
  | .int x, pad => I64.ofwords pad x
  | .long x, _ => x
  | .single x, pad => I64.ofwords pad (Float32'.to_bits x)
  | .double x, _ => Float.to_bits x

def pair (x : Int64) : Stack := [some (I64.loword x), some (I64.hiword x)]

def words (args : List Scalar) (pads : List Int32) : Stack :=
  (X86_32.pack (padded args pads)).map some

theorem words_cons (v : Scalar) (vs : List Scalar) (pads : List Int32) :
    words (v :: vs) pads = pair (bits v (pads.headD 0)) ++ words vs pads.tail := by
  cases v <;> simp [words, X86_32.pack, padded, X86_32.Scalar.typ, slot_typesize,
    X86_32.Scalar.encode, pair, bits, I64.lo_ofwords, I64.hi_ofwords]

/-- Only the first four positions are used for register arguments. -/
def argReg (n : Nat) (v : Scalar) : Mreg :=
  match v with
  | .int _ | .long _ => match n with
    | 0 => .CX | 1 => .DX | 2 => .R8 | _ => .R9
  | .single _ | .double _ => match n with
    | 0 => .X0 | 1 => .X1 | 2 => .X2 | _ => .X3

/-- Constrain just the register chosen at each argument position. -/
def incoming (regs : Registers) : Nat → Nat → List Scalar → List Int32 → Prop
  | _, 0, _, _ => True
  | _, _+1, [], _ => True
  | n, k+1, v :: vs, pads =>
    regs (Asm.preg_of (argReg n v)) = bits v (pads.headD 0) ∧
      incoming regs (n+1) k vs pads.tail

def argumentAt : List Scalar → List Int32 → Nat → Int64
  | [], _, _ => 0
  | v :: _, pads, 0 => bits v (pads.headD 0)
  | _ :: vs, pads, n+1 => argumentAt vs pads.tail n

def slot : Asm.Preg → Nat
  | .IR .RCX | .FR .XMM0 => 0
  | .IR .RDX | .FR .XMM1 => 1
  | .IR .R8 | .FR .XMM2 => 2
  | .IR .R9 | .FR .XMM3 => 3
  | _ => 4

def registers (args : List Scalar) (pads : List Int32) : Registers :=
  fun r => argumentAt args pads (slot r)

private theorem slot_reg (n : Nat) (h : n < 4) (v : Scalar) :
    slot (Asm.preg_of (argReg n v)) = n := by
  have hh : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
  rcases hh with rfl | rfl | rfl | rfl <;> cases v <;> rfl

private theorem incoming_of_slots (regs : Registers) (n k : Nat) (args : List Scalar)
    (pads : List Int32) (bound : n+k ≤ 4)
    (h : ∀ i v, i < k → regs (Asm.preg_of (argReg (n+i) v)) = argumentAt args pads i) :
    incoming regs n k args pads := by
  induction k generalizing n args pads with
  | zero => trivial
  | succ k ih =>
    cases args with
    | nil => trivial
    | cons v vs =>
      refine ⟨h 0 v (by omega), ih (n+1) vs pads.tail (by omega) ?_⟩
      intro i x hi
      rw [show n+1+i = n+(i+1) by omega]
      exact h (i+1) x (by omega)

/-- Every argument vector has an incoming register file. -/
theorem registers_incoming (args : List Scalar) (pads : List Int32) :
    incoming (registers args pads) 0 4 args pads := by
  apply incoming_of_slots _ _ _ _ _ (by decide)
  intro i v hi
  simp only [registers, Nat.zero_add, slot_reg _ hi]

/-- Only aligned nonnegative RSP-relative accesses are supported. -/
def wordOffset : Asm.Addrmode → Option Nat
  | .Addrmode (some .RSP) none (.inl d) =>
    if 0 ≤ d ∧ d % 4 = 0 then some (d.toNat / 4) else none
  | _ => none

theorem wordOffset_addr (n : Nat) : wordOffset (X86_32.addr n) = some n := by
  simp [wordOffset, X86_32.addr]
  <;> omega

def putPair (x : Int64) : Nat → Stack → Option Stack
  | 0, _ :: _ :: rest => some (pair x ++ rest)
  | n+1, y :: ys => (putPair x n ys).map (y :: ·)
  | _, _ => none

theorem putPair_append (x : Int64) (pre tail : Stack) (a b : Option Int32) :
    putPair x pre.length (pre ++ a :: b :: tail) = some (pre ++ pair x ++ tail) := by
  induction pre with
  | nil => rfl
  | cons y ys ih => simp [putPair, ih]

def store (regs : Registers) (s : Stack) : Asm.Instruction → Option Stack
  | .Pmovq_mr a i => do putPair (regs (.IR i)) (← wordOffset a) s
  | .Pmovsd_mf a f => do putPair (regs (.FR f)) (← wordOffset a) s
  | _ => none

def prologue (regs : Registers) : Asm.code → Stack → Option Stack
  | [], s => some s
  | i :: is, s => (store regs s i).bind (prologue regs is)

private theorem store_correct {i : Asm.Instruction} {r : Mreg} {n : Nat}
    {pre : Stack} (regs : Registers) (a b : Option Int32) (tail : Stack)
    (h : homeMove n (.One (.R r)) = some i) (hp : pre.length = 2 + 2*n) :
    store regs (pre ++ a :: b :: tail) i =
      some (pre ++ pair (regs (Asm.preg_of r)) ++ tail) := by
  simp only [homeMove] at h
  cases hr : Asm.preg_of r <;> rw [hr] at h <;> try contradiction
  all_goals
    obtain rfl := Option.some.inj h
    simp [store, wordOffset_addr, ← hp, putPair_append]

def placements (n k : Nat) (args : List Scalar) : Option Asm.code :=
  (((loc_arguments_win64 (args.map Scalar.typ) n 0).take k).zipIdx n).mapM
    (fun (l, pos) => homeMove pos l)

private theorem locations_cons (v : Scalar) (vs : List Scalar) (n : Nat) (hn : n < 4) :
    loc_arguments_win64 ((v :: vs).map Scalar.typ) n 0 =
      .One (.R (argReg n v)) :: loc_arguments_win64 (vs.map Scalar.typ) (↑(n+1 : Nat)) 0 := by
  have hh : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
  rcases hh with rfl | rfl | rfl | rfl <;> cases v <;> rfl

private theorem placements_cons (v : Scalar) (vs : List Scalar) (n k : Nat) (hn : n < 4) :
    placements n (k+1) (v :: vs) = (do
      let i ← homeMove n (.One (.R (argReg n v)))
      let is ← placements (n+1) k vs
      return i :: is) := by
  unfold placements
  rw [locations_cons _ _ _ hn, List.take_succ_cons, List.zipIdx_cons, List.mapM_cons]

private theorem placements_correct {n k : Nat} {args : List Scalar} {pads : List Int32}
    {code : Asm.code} {regs : Registers} (pre shadow tail : Stack)
    (hn : n+k ≤ 4) (hp : pre.length = 2 + 2*n) (hsh : shadow.length = 2*k)
    (hi : incoming regs n k args pads) (hc : placements n k args = some code) :
    prologue regs code (pre ++ shadow ++ ((words args pads).drop (2*k) ++ tail)) =
      some (pre ++ words args pads ++ (shadow.drop (2*args.length) ++ tail)) := by
  induction k generalizing n args pads code pre shadow with
  | zero =>
    have he : shadow = [] := List.length_eq_zero_iff.mp (by simpa using hsh)
    have hc' : code = [] := by simpa [placements] using hc.symm
    simp [he, hc', prologue]
  | succ k ih =>
    cases args with
    | nil =>
      have hc' : code = [] := by simpa [placements, loc_arguments_win64] using hc.symm
      simp [hc', prologue, words, padded, X86_32.pack]
    | cons v vs =>
      rw [placements_cons _ _ _ _ (by omega)] at hc
      obtain ⟨i, hm, hc⟩ := Option.bind_eq_some_iff.mp hc
      obtain ⟨is, hrest, hc⟩ := Option.bind_eq_some_iff.mp hc
      obtain rfl := Option.some.inj hc
      obtain ⟨hr, hi⟩ := hi
      match shadow with
      | [] | [_] => simp at hsh <;> omega
      | a :: b :: rem =>
        simp only [List.length_cons] at hsh
        have he := ih (pre ++ pair (bits v (pads.headD 0))) rem (by omega)
          (by simp only [List.length_append, hp, show ∀ x, (pair x).length = 2 by intro; rfl]
              omega) (by omega) hi hrest
        rw [words_cons, List.length_cons, Nat.mul_succ, Nat.mul_succ]
        have hdrop (x : Int64) (ys : Stack) :
            (pair x ++ ys).drop (2*k+2) = ys.drop (2*k) := by
          rw [Nat.add_comm, ← List.drop_drop]
          rfl
        rw [hdrop, List.append_assoc, List.cons_append, List.cons_append, prologue,
          store_correct regs a b _ hm hp, hr]
        rw [Nat.add_comm (2 * vs.length), ← List.drop_drop]
        simp only [Option.bind_some, List.append_assoc] at he ⊢
        exact he

/-- Entry stack still contains the caller's untouched 32-byte reservation.
    The fifth and later arguments are already above it. -/
def entryStack (args : List Scalar) (pads : List Int32) (ra : Int64) (shadow tail : Stack) :
    Stack :=
  pair ra ++ shadow ++ ((words args pads).drop 8 ++ tail)

theorem home_correct {sg : Signature} {code : Asm.code} {regs : Registers}
    {args : List Scalar} {pads : List Int32} (ra : Int64) (shadow tail : Stack)
    (ha : args.map Scalar.typ = proj_sig_args sg) (hsh : shadow.length = 8)
    (hi : incoming regs 0 4 args pads) (hc : home sg = some code) :
    prologue regs code (entryStack args pads ra shadow tail) =
      some (homeStack args pads ra (shadow.drop (2*args.length) ++ tail)) := by
  have h : placements 0 4 args = some code := by
    unfold placements
    rw [ha]
    exact hc
  have he := placements_correct (pair ra) shadow tail (by decide) rfl hsh hi h
  simpa [entryStack, homeStack, pair, words, List.append_assoc] using he

/-- Model the shadow stores, scalar body, result transfer and return.
    Unspecified scratch registers at body entry can take arbitrary values. -/
def Function.run (g : Function) (regs : Registers) (s : State) :
    Option (Int64 × Val × Stack) := do
  let stack ← prologue regs g.stores s.stack
  let finished ← X86_32.exec g.body { s with stack }
  let some lo :: some hi :: rest := finished.stack | none
  return (I64.ofwords hi lo, result (proj_sig_res g.signature) finished, rest)

/-- Start at the ABI entry point with arguments in integer/SSE registers
    and the remaining stack slots. Return to the same PC with the Cminor
    result and preserve all memory above the homed argument slots. -/
theorem run_correct [ExternalCalls] {f : Cminor.Function} {g : Function}
    (h : X86.ScalarLeaf.win64 f = some g) (ge : Cminor.genv) (m : Mem) (k : Cminor.Cont)
    (args : List Scalar) (ha : args.map Scalar.typ = proj_sig_args f.fn_sig)
    (regs : Registers) (s : State) (pads : List Int32) (ra : Int64) (shadow tail : Stack)
    (hi : incoming regs 0 4 args pads) (hsh : shadow.length = 8)
    (hs : s.stack = entryStack args pads ra shadow tail) :
    ∃ (v : Val) (m' : Mem),
      Smallstep.Plus Cminor.Step ge (.Callstate (.Internal f) (args.map Scalar.val) k m) E0
        (.Returnstate v (Cminor.call_cont k) m') ∧
      g.run regs s = some (ra, v, words args pads ++ (shadow.drop (2*args.length) ++ tail)) := by
  obtain ⟨e, _, hcompile⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, _, _, _, _, hc, _⟩ := compile_spec hcompile
  change home f.fn_sig = some g.stores at hc
  have hh := home_correct ra shadow tail ha hsh hi hc
  let rest := shadow.drop (2*args.length) ++ tail
  let initial := { s with stack := homeStack args pads ra rest }
  obtain ⟨m', s', hsteps, hex, hstack⟩ :=
    X86.ScalarLeaf.win64_correct h ge m k args ha initial pads ra rest rfl
  refine ⟨_, m', hsteps, ?_⟩
  unfold Function.run
  rw [hs, hh]
  change (X86_32.exec g.body initial).bind _ = _
  rw [hex]
  simp [hstack, initial, homeStack, rest, words, I64.ofwords_recompose]

end LCC.X86_64.Win64
