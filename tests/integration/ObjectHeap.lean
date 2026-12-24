import LCC.Driver.Integration.ObjectHeap

/-!
  Units with `malloc` and `free`, up to the expanded assembly. The typed
  result is the only behaviour of the code in `Heap.semantics`, or the only
  one without an overflow of the stack. Here the code also runs.
-/

namespace LCC.Integration.ObjectHeapTests

open Cparser
open CSemantics.Objects (runLinked heap)
open CSemantics.Objects.Console (printed)
open AsmexpandProof.Static (marks)

private def text (t : Trace) : String := String.ofList ((printed t).map Char.ofNat)

/-- The result of a run of the expanded code. -/
private def follow (H : AsmexpandProof.Raw.Marks) (q : Asm.program) : Nat → Asm.State → Trace → Option (Int × String)
  | 0, _, _ => none
  | n+1, s, t =>
    let ge := Genv.globalenv q
    match AsmexpandProof.exitAt ge.genv_next s with
    | some r => some (I32.signed r, text t)
    | none =>
      match AsmexpandProof.Raw.tick (AsmexpandProof.Open.meaning console) H ge s with
      | some (s', u) => follow H q n s' (t ++ u)
      | none => none

private def head := "typedef unsigned long size_t; void *malloc(size_t); void free(void *); int printf(const char *, ...);
struct cell { struct cell *next; int v; }; "

inductive Outcome where
  /-- The driver does not produce Asm, or C2C is not checked. -/
  | refused
  /-- The checks accept the unit, but it has no typed result. -/
  | undefined
  /-- The typed result. The code has it too, if `true`. `fixed`: with a static bound for the stack. -/
  | result (r : Int) (s : String) (same fixed : Bool)
  deriving DecidableEq

private def outcome (src : String) (steps := 100000) : Outcome := Option.getD (dflt := .refused) do
  let c ← capture {} "heap.c" (head ++ src)
  let fixed := (compileStaticHeap {} "heap.c" c).isSome
  let (p, q, _) ← compileCodeHeap {} "heap.c" c
  match runLinked (heap console.model) 512 c.typed with
  | none => some .undefined
  | some (r, t) =>
    let r := I32.signed r
    let ran := AsmexpandProof.start q |>.bind fun s => follow (marks p) q steps s []
    some (.result r (text t) (ran == some (r, text t)) fixed)

private def gives (src : String) (r : Int) (s := "") : Bool := outcome src = .result r s true true

#guard gives "int main(void){ int *p = malloc(4); *p = 5; int r = *p; free(p); return r; }" 5
#guard gives "int main(void){ free(0); return 3; }" 3
#guard gives "struct cell *cons(int v, struct cell *n){ struct cell *c = malloc(sizeof *c); c->v = v; c->next = n; return c; }
  int main(void){ struct cell *l = 0; int s = 0; for (int i = 0; i < 5; i++) l = cons(i, l);
  while (l) { struct cell *n = l->next; s = 10*s + l->v; free(l); l = n; } printf(\"%d\\n\", s); return 1; }" 1 "43210\n"

/-! ## Calls in one expression

C does not say which one comes first, and blocks from `malloc` have other numbers in other orders. -/

/-- Functions that ask for a block, use it, give it back, or keep it. -/
private def functions := "int *make(int v){ int *p = malloc(sizeof(int)); *p = v; return p; }
int own(int v){ int *p = make(v); int r = *p; free(p); return r; }
int leak(int v){ int *p = make(v); return *p; }
int drop(int *p){ int r = *p; free(p); return r; } "

#guard gives (functions ++ "int main(void){ return own(3) + 10*own(4) + 100*leak(5); }") 543
#guard gives (functions ++ "int sum(int *p, int *q){ return drop(p) * 10 + drop(q); } int main(void){ return sum(make(1), make(2)); }") 12
#guard gives (functions ++ "int main(void){ int *p = make(7), *q = make(2); return drop(p) + 10*drop(q); }") 27
-- A block is created while another operand gives a block back.
#guard gives (functions ++ "int main(void){ int *p = make(7); return drop(p) + 10*leak(2) + 100*own(1); }") 127
-- A pointer into memory, which the other operand does not use.
#guard gives (functions ++ "int main(void){ struct cell c; int *p = make(7); c.v = drop(p) + own(1); return c.v; }") 8

/-! No typed result: some order uses a block that is gone, or looks at a pointer to it. -/

#guard outcome (functions ++ "int main(void){ int *p = make(7); return drop(p) + *p; }") = .undefined
#guard outcome (functions ++ "int main(void){ int *p = make(7); return drop(p) + (p != 0); }") = .undefined
#guard outcome (functions ++ "int main(void){ int *p = make(7); return drop(p) + (p ? 1 : 2); }") = .undefined
#guard outcome (functions ++ "int main(void){ int *p = make(7); return drop(p) + drop(p); }") = .undefined
#guard outcome "int main(void){ int *p = malloc(4); free(p); free(p); return 0; }" = .undefined
#guard outcome "int main(void){ int *p = malloc(4); *p = 1; free(p); return *p; }" = .undefined
#guard outcome "int main(void){ int *p = malloc(8); free(p + 1); return 0; }" = .undefined
#guard outcome "int main(void){ int x; free(&x); return 0; }" = .undefined
#guard outcome "int main(void){ int *p = malloc(4); return *p; }" = .undefined
-- With `,` and `&&` the order is fixed.
#guard gives (functions ++ "int main(void){ int *p = make(7); int r = (p != 0) && drop(p); return r; }") 1
#guard gives (functions ++ "int main(void){ int *p = make(7); int n = 0; return n = (p ? 1 : 2), n + drop(p); }") 8

/-! ## Recursion -/

private def trees := "struct node { struct node *l, *r; int v; };
struct node *tree(int d, int v){ struct node *t = malloc(sizeof *t); t->v = v; t->l = t->r = 0;
  if (d) { t->l = tree(d-1, 2*v); t->r = tree(d-1, 2*v+1); } return t; }
int sum(struct node *t){ return t ? t->v + sum(t->l) + sum(t->r) : 0; }
int drop(struct node *t){ if (!t) return 0; int n = drop(t->l) + drop(t->r); free(t); return n + 1; } "

#guard outcome (trees ++ "int main(void){ struct node *t = tree(3, 1); int s = sum(t); return 100*drop(t) + s; }")
  = .result 1620 "" true false
-- Both trees grow in one expression, and both are given back in one.
#guard outcome (trees ++ "int two(struct node *s, struct node *t){ return drop(s) + 10*drop(t); }
  int main(void){ return two(tree(2, 1), tree(1, 1)); }") = .result 37 "" true false

/-- The theorem for one file, with any library. -/
example {opts : Pipeline.Options} {name text : String} {c : Capture} {t : Trace} {p' q' q : Asm.program}
    {L : CSemantics.Objects.Library} (hL : Cfrontend.C2CProof.Objects.Honest L)
    (hP : Cfrontend.C2CProof.Objects.Plain L.model) (h : Execution opts name text c)
    (run : CSemantics.Objects.Behaves (heap L.model) c.typed t (I32.repr 0))
    (compiled : compileStaticHeap opts name c = some (p', q', q)) :
    ∀ b, ProgramBehaves (AsmexpandProof.Heap.semantics (AsmexpandProof.Open.meaning L) (marks p') q') b ↔
      b = .Terminates t (I32.repr 0) :=
  let ⟨_, _, _, _, hq⟩ := compileStaticHeap_behaviors (temps := false) compiled h hL hP run
  hq

#print axioms Cfrontend.C2CProof.Objects.AgreesAs.heap
#print axioms Cfrontend.C2CProof.Objects.tr_fine
#print axioms Cfrontend.C2CProof.Objects.call_moved
#print axioms Cfrontend.C2CProof.Objects.expr_runs
#print axioms ExpandedCompiler.heap_backward
#print axioms ExpandedCompiler.heap_terminates_or_overflows
#print axioms agrees_heap
#print axioms compileStaticHeap_agrees
#print axioms compileCodeHeap_agrees
#print axioms compileStaticHeap_behaviors
#print axioms compileCodeHeap_behaviors

end LCC.Integration.ObjectHeapTests
