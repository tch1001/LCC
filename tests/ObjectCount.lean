/-
  Counting statements (`x++;` on an `int` or `long` variable): two calls in one
  expression that count in the same variable have a value, in the source unit
  and in the output of the driver. Anything that could tell the order of the
  calls has none.
-/
import LCC.Cparser.ObjectTempDriver
import LCC.Cparser.ObjectTempAtoms
import LCC.Cparser.ObjectConsole
import LCC.Cparser.ObjectCount
import LCC.Cparser.ObjectUpdate
import LCC.Cparser.ObjectSolid
import LCC.Cparser.ObjectEither

namespace LCC.Cparser.CSemantics.Objects.CountTests
open Driver.FrontendHook

#print axioms value_counts
#print axioms counts_log
#print axioms count_local
#print axioms drop_local
#print axioms After.updated
#print axioms After.near
#print axioms apart_free
#print axioms apart_writes
#print axioms runFun_local
#print axioms callWith_local
#print axioms After.shifted
#print axioms After.shiftedAll
#print axioms After.reruns
#print axioms After.either
#print axioms After.either_end
#print axioms After.seen
#print axioms Mem.Near.symm
#print axioms Mem.Near.one
#print axioms Mem.Near.bytes
#print axioms Mem.Holds.put
#print axioms Mem.Holds.concrete
#print axioms Mem.Counted.adds
#print axioms solid_iff
#print axioms solid_congr
#print axioms solid_inject
#print axioms solid_of_inject
#print axioms discard_sim
#print axioms counts_load
#print axioms Mem.Counted.before
#print axioms Temp.discard_simT
#print axioms Temp.validate_runLinked
#print axioms transformWithDebug_results_exact

structure Run where
  source : C.program
  out : C.program
  checked : Bool

def frontend (src : String) : Option Run := do
  let .ok ast := Parse.parse_string "count.c" src | none
  let (initial, gensym) := initialEnvironment
  let .ok ((p, es), ds) := Diagnostics.Diag.run
    (StateT.run (Elab.elab_file ast) {initial, gensym}) | none
  let flags : LCC.Clflags := { option_fstruct_passing := true }
  let .ok (q, _) := transformWithDebug flags initial es p ds | none
  return ⟨p, q.program, checkResultTransforms flags initial es p ds⟩

/-- The check accepts, and both units return `r`. -/
def returns (src : String) (r : Int) : Bool :=
  match frontend src with
  | some u => u.checked &&
      (Temp.runLinked Console.model 4096 u.source).map (·.1) == some (I32.repr r) &&
      (runLinked Console.model 4096 u.out).map (·.1) == some (I32.repr r)
  | none => false

/-- Neither unit has a value. -/
def stuck (src : String) : Bool :=
  match frontend src with
  | some u => (Temp.runLinked Console.model 4096 u.source).isNone && (runLinked Console.model 4096 u.out).isNone
  | none => false

-- Calls that count.
#guard returns "int g; int f(void){g++; return 1;} int main(void){int r=f()+f(); return r*10+g;}" 22
#guard returns "int calls; int f(int x){calls++; return 2*x;} int main(void){int r=f(1)+f(2)*f(3); return r*10+calls;}" 263
#guard returns "long n; int f(int x){++n; return x;} int g(int x,int y){n++; return x-y;} int main(void){int r=g(f(7),f(2)); return r*10+(int)n;}" 53
#guard returns "unsigned n=5; int f(void){n--; return 1;} int g(void){--n; return 2;} int main(void){int r=f()+g(); return r*10+(int)n;}" 33
#guard returns "static long n; int fib(int k){n++; if(k<2) return k; return fib(k-1)+fib(k-2);} int main(void){int r=fib(6); return r*10+(n==25);}" 81
#guard returns "int n; int f(int x){for(int i=0;i<x;i++){n++;} return x;} int main(void){int r=f(2)*f(3); return r*10+n;}" 65
-- One call counts up, the other one down.
#guard returns "int n; int f(void){n++; return 1;} int g(void){n--; return 2;} int main(void){int r=f()-g(); return n*10+r+1;}" 0
-- A local counter is no access for the caller.
#guard returns "int f(int x){int n=0; n++; n++; return n+x;} int main(void){return f(1)*f(2);}" 12

-- The value of the counter is used: the result depends on the order.
#guard stuck "int g; int f(void){return ++g;} int main(void){return f()-f();}"
#guard stuck "int g; int f(void){g++; return g;} int main(void){return f()-f();}"
#guard stuck "int g; int f(void){int r=g++; return r;} int main(void){return f()-f();}"
-- Two side effects on one object without a call between them.
#guard stuck "int g; int main(void){return g++ + g++;}"
-- A count and another access to the counter.
#guard stuck "int g; int f(void){g++; return 1;} int main(void){return f()+g;}"
#guard stuck "int g; int f(void){g++; return 1;} int h(void){g=5; return 1;} int main(void){return f()+h();}"
#guard stuck "int g; int f(void){g++; return 1;} int h(void){g+=1; return 1;} int main(void){return f()+h();}"
-- Not a variable of type `int` or `long`: these stay a read and a write.
#guard stuck "char c; int f(void){c++; return 1;} int main(void){return f()+f();}"
#guard stuck "int a[2]; int f(void){a[0]++; return 1;} int main(void){return f()+f();}"
#guard stuck "int g; int *p=&g; int f(void){(*p)++; return 1;} int main(void){return f()+f();}"
#guard stuck "double d; int f(void){d++; return 1;} int main(void){return f()+f();}"
-- The clause of a loop is no statement of its own.
#guard stuck "int n; int f(int x){for(int i=0;i<x;n++){i++;} return x;} int main(void){return f(2)*f(3);}"
-- The entries of the trace are written in the order of the calls (tests/c/69).
#guard stuck "int t[4]; int k; int mark(int v){t[k++]=v; return v;} int main(void){return (mark(0)&&mark(9))+(mark(4)||mark(8));}"

/-! The memory that made the first form of the rule false (and that the test `solid` is for): the
    eight fragments of a `long`, as a store with `Many64` leaves them. The range loads as that
    `long` with `Mint64`, and it has not the bytes of an integer. After a store with `Mint64` it has. -/

def fragments (chunk : MemoryChunk) : Option (Mem × Block) :=
  let (m, b) := Mem.alloc Mem.empty 0 8
  (Mem.store chunk m b 0 (.Vlong (I64.repr 5))).map (·, b)

#guard ((fragments .Many64).bind fun (m, b) => Mem.load .Mint64 m b 0) == some (.Vlong (I64.repr 5))
#guard ((fragments .Many64).map fun (m, b) => solid m [.bytes .read b 0 8]) == some false
#guard ((fragments .Mint64).bind fun (m, b) => Mem.load .Mint64 m b 0) == some (.Vlong (I64.repr 5))
#guard ((fragments .Mint64).map fun (m, b) => solid m [.bytes .read b 0 8]) == some true

/-- Two calls in one expression, in either order. The functions are those of a unit without nested
    blocks (`hc`, as in `callWith_local`), and the model of the library is local. If the calls make
    no new block and their logs have no conflict, the second call gives the same value and log when
    it runs first, and the first call the same after it. Both may count in the same variable
    (`g++;`): two updates of one range are no conflict. The memory at the end has the same blocks,
    permissions and contents in both orders; the contents at every byte with a permission outside of the ranges that both calls update,
    and in each such range of a block that was there before the calls. -/
theorem calls_either {X : Model} {calm : Calm} (hX : X.Local calm) {N : Names} {Λ : Layout}
    {code : Block → Option Callee} (hc : ∀ b f, code b = some (.defined f) → nested f.fd_body = [])
    (n : Nat) {f g : Block} {tf tg : Ctypes.type} {vs ws : List Val} {m m₁ m₂ : Mem} {a b : Val}
    {L K : Log} (h : callWith X N Λ code n f tf vs m = some (a, m₁, L))
    (k : callWith X N Λ code n g tg ws m₁ = some (b, m₂, K))
    (hn : m₁.nextblock = m.nextblock) (hn' : m₂.nextblock = m₁.nextblock) (hp : apart L K) :
    ∃ m₃ m₄, callWith X N Λ code n g tg ws m = some (b, m₃, K) ∧
      callWith X N Λ code n f tf vs m₃ = some (a, m₄, L) ∧ m₄.nextblock = m₂.nextblock ∧
      (∀ c o, PMap.get c m₄.mem_access o = PMap.get c m₂.mem_access o) ∧
      (∀ c o, Mem.perm m₂ c o .Max .Nonempty →
        ¬ (∃ lo hi, .bytes .update c lo hi ∈ L ∧ .bytes .update c lo hi ∈ K ∧ lo ≤ o ∧ o < hi) →
        ZMap.get o (PMap.get c m₄.mem_contents) = ZMap.get o (PMap.get c m₂.mem_contents)) ∧
      ∀ c lo hi, .bytes .update c lo hi ∈ L → .bytes .update c lo hi ∈ K → Mem.valid_block m c → lo < hi →
        Mem.getN (hi - lo).toNat lo (PMap.get c m₄.mem_contents) =
          Mem.getN (hi - lo).toNat lo (PMap.get c m₂.mem_contents) :=
  After.either_end (callWith_local hX hc n f tf vs) (callWith_local hX hc n g tg ws) h k hn hn' hp

#print axioms calls_either

end LCC.Cparser.CSemantics.Objects.CountTests
