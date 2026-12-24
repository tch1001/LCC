/- Run with lake env lean tests/ARMC.lean -/
import LCC.ARM.PipelineProof

namespace LCC.ARM.CTests

open Smallstep

/- Hard-float and soft-float, both byte orders, ARM and Thumb. -/
def configs : List Config :=
  [⟨.armv7a, false, .hardfloat, false, by decide⟩,⟨.armv6, false, .eabi, false, by decide⟩,
   ⟨.armv7r, true, .eabi, false, by decide⟩,⟨.armv7m, true, .hardfloat, true, by decide⟩]

def assembly (cfg : Config) (text : String) (stack : Option Int := none) : Except String Asm.Program := do
  let o : Pipeline.Options := { cfg }
  match Pipeline.parse o "test.i" text with
  | .error lines => .error ("\n".intercalate lines)
  | .ok (unit,_) => match stack with
    | some n => Pipeline.build o n unit
    | none => Pipeline.compile o unit

/-- The exit code of the expanded assembly, in `size` bytes of stack. -/
def exitCode (cfg : Config) (text : String) (size : Int := 65536) : Except String (Option Int32) := do
  return Expanded.run cfg size 100000 (← assembly cfg text)

def everywhere (text : String) (n : Int32) : Bool :=
  configs.all fun cfg => match exitCode cfg text with
    | .ok r => r == some n
    | .error _ => false

def refused (text : String) : Bool := configs.all fun cfg => !(assembly cfg text).isOk

/-! ## Programs -/

#guard everywhere "int main(void) { return 42; }" 42

/-- Recursion, pointers and structures. -/
def tree := "
struct node { int key; struct node *left, *right; };
static struct node pool[16];
static int used;
static struct node *insert(struct node *t, int key) {
  if (!t) { t = &pool[used++]; t->key = key; return t; }
  if (key < t->key) t->left = insert(t->left, key); else t->right = insert(t->right, key);
  return t;
}
static int sum(struct node *t, int depth) { return t ? t->key * depth + sum(t->left, depth+1) + sum(t->right, depth+1) : 0; }
int main(void) {
  struct node *root = 0;
  int i;
  for (i = 0; i < 10; i++) root = insert(root, (i * 7) % 11);
  return sum(root, 1);
}"
#guard everywhere tree 191

/- 64-bit integers. The evaluator has no runtime library, so neither
   divisions nor shifts by variable amounts. -/
#guard everywhere "
unsigned long long hash(unsigned long long h, const char *s) {
  while (*s) { h ^= (unsigned char) *s++; h *= 1099511628211ULL; }
  return h;
}
int main(void) {
  unsigned long long h = hash(14695981039346656037ULL, \"foobar\");
  long long x = (long long) h;
  return h == 0x85944171f73967e8ULL && x < 0 && (x >> 60) == -8 && (int) (h >> 40) == 0x859441;
}" 1

/- Doubles and singles as arguments and results, on registers and stack. -/
#guard everywhere "
double mix(float a, double b, float c, double d, int i, double e, float f, double g, double h, float j, double k, double l) {
  return a + 2*b + 3*c + 4*d + 5*i + 6*e + 7*f + 8*g + 9*h + 10*j + 11*k + 12*l;
}
float half(float x) { return x / 2; }
int main(void) { return (int) mix(half(2), 2, half(6), 4, 5, 6, half(14), 8, 9, half(20), 11, 12); }" 650

/- A function pointer table, a switch and a string. -/
#guard everywhere "
static int add(int a, int b) { return a + b; }
static int sub(int a, int b) { return a - b; }
static int mul(int a, int b) { return a * b; }
static int (*const ops[])(int, int) = { add, sub, mul };
int main(void) {
  const char *p = \"3+4*2-5\";
  int acc = *p++ - '0';
  while (*p) {
    int op;
    switch (*p++) { case '+': op = 0; break; case '-': op = 1; break; case '*': op = 2; break; default: return -1; }
    acc = ops[op](acc, *p++ - '0');
  }
  return acc;
}" 9

/- Bit-fields of an initialized global object. -/
#guard everywhere "
struct s { unsigned a : 3; int b : 5; unsigned c : 11; signed char d; } g = { 5, -3, 1000, -7 };
int main(void) { g.a++; g.b -= 4; g.c += g.d; return g.a * 1000 + g.b * 100 + g.c; }" 6293

/- The value of an expression whose evaluation order is not fixed is one
    that C allows. -/
#guard configs.all fun cfg => match exitCode cfg
    "int x; int f(void) { x = x * 2 + 1; return x; } int g(void) { x = x + 10; return x; }
     int main(void) { return f() + g() * 100; }" with
  | .ok (some n) => n == 1101 || n == 1021
  | _ => false

/-! ## The bound on the stack -/

def nested := "
int leaf(int *a, int n) { int b[20]; int i; for (i = 0; i < 20; i++) b[i] = a[i % n] * i; return b[7]; }
int mid(int n) { int a[10]; int i; for (i = 0; i < 10; i++) a[i] = n + i; return leaf(a, 10); }
int main(void) { return mid(5) + mid(6); }"

#guard configs.all fun cfg => match assembly cfg nested (some 512) with
  | .ok p => Expanded.run cfg 512 100000 p == some 175
  | _ => false
#guard configs.all fun cfg => !(assembly cfg nested (some 64)).isOk
/- Recursive programs have no static bound. -/
#guard configs.all fun cfg => !(assembly cfg tree (some 65536)).isOk

/-! ## Refusals -/

/- Definitions of variadic functions. -/
#guard refused "int f(int n, ...) { return n; } int main(void) { return f(1, 2); }"
/- A type error. -/
#guard refused "int main(void) { struct s x; return x; }"

/-! ## Kinds: a double from a call goes on to a variadic function -/

#guard configs.all fun cfg => (assembly cfg "
extern int printf(const char *, ...);
double f(double x) { return x * 2; }
int main(void) { double t = f(1.0); printf(\"%f %f\", t, 2.0); return 0; }").isOk

/-! ## Printing -/

def output (cfg : Config) (text : String) (fallback : Bool := false) : Except String Pipeline.Output := do
  let o : Pipeline.Options := { cfg, flags := { Clflags.defaultFlags with option_finline_asm := true } }
  match Pipeline.parse o "test.i" text with
  | .error lines => .error ("\n".intercalate lines)
  | .ok (unit,_) => Pipeline.run o none fallback unit

def count (s part : String) : Nat := (s.splitOn part).length - 1

/- Variadic definitions are outside of the verified expansion, so that they
   need the option -fallback, and the result says so. -/
def variadic := "int f(int n, ...) { return n; } int main(void) { return f(1, 2); }"
#guard configs.all fun cfg => !(output cfg variadic).isOk
#guard configs.all fun cfg => match output cfg variadic true with
  | .ok o => o.unverified.isSome
  | _ => false
/- The option changes nothing for a program that the verified compiler accepts. -/
#guard configs.all fun cfg => match output cfg tree, output cfg tree true with
  | .ok a, .ok b => a.text == b.text && b.unverified.isNone
  | _, _ => false

/- Equal constants of a function are in its pool once, and the pool of a
   small function is behind it, where no jump around it is necessary. -/
def constants := "double f(double x) { return (x + 0.1) * (x - 0.1) * 0.3; }"
#guard match output ⟨.armv7a, false, .hardfloat, false, by decide⟩ constants with
  | .ok o => count o.text ".word" == 2 && count ((o.text.splitOn "\tbx\tlr\n").getD 1 "") ".word" == 2
  | _ => false
/- A long function has a pool inside, and each load reaches its constant. -/
def long := "double f(double x) {" ++ String.join ((List.range 400).map fun i =>
  s!" x = x * {i}.3;") ++ " return x; }"
#guard configs.all fun cfg => (output cfg long).isOk

/- A dollar in a name must not look like an immediate operand. The names of
   the mapping symbols are refused. -/
#guard configs.all fun cfg => match output cfg "int $f(void) { return 1; } int g(void) { return $f() + 1; }" with
  | .ok o => count o.text "bl\t($f)" == 1
  | _ => false
#guard configs.all fun cfg => !(output cfg "int $a(void) { return 1; }").isOk

/- Annotations and inline assembly name the registers of their operands. -/
#guard configs.all fun cfg => match output cfg
    "int f(int x, double d) { __builtin_annot(\"%% x=%1 seven=%2 none=%3\", x, 7); return x; }" with
  | .ok o => count o.text "@ annotation: \"% x=r0 seven=7 none=<bad parameter %3>\"\n" == 1 && o.unverified.isNone
  | _ => false
#guard configs.all fun cfg => match output cfg
    "int f(int x) { int y; __asm__(\"add %0, %1, #1\" : \"=r\"(y) : \"r\"(x)); return y; }" with
  | .ok o => count o.text "@ begin inline assembly\n\tadd r0, r0, #1\n@ end inline assembly\n" == 1
  | _ => false

/-! ## New names of the front end -/

/- A temporary of -fstruct-passing is not the global variable of the same
   name. The counter used to start at 1. -/
#guard configs.all fun cfg => match (show Except String (Option Int32) from do
    let o : Pipeline.Options := { cfg, flags := { Clflags.defaultFlags with option_fstruct_passing := true } }
    match Pipeline.parse o "test.i" ("struct t { int x, y, z; }; struct t _res = { 1, 2, 3 };
      struct t make(int i) { struct t r; r.x = i; r.y = 2*i; r.z = 3*i; return r; }
      int main(void) { struct t a; int s = 0;" ++ String.join (List.replicate 40 " a = make(s); s += a.x + 1;") ++
      " return _res.x + _res.y + _res.z + (s & 0); }") with
    | .error lines => .error ("\n".intercalate lines)
    | .ok (unit,_) => return Expanded.run cfg 65536 100000 (← Pipeline.compile o unit)) with
  | .ok r => r == some 6
  | _ => false

/-! ## Axioms -/

#print axioms Pipeline.run_stack_correct
#print axioms Pipeline.run_stack_syscalls
#print axioms Pipeline.run_correct
#print axioms Pipeline.run_unverified
#print axioms Constants.check_placed
#print axioms Constants.Placed.load
#print axioms Constants.expandProgram_placed
#print axioms AsmC.compile_backward
#print axioms AsmC.compile_improves
#print axioms AsmC.separate_correct
#print axioms Upper.Middle.optimize_sound

#print axioms Kinds.program_correct
#print axioms Upper.SimplExprproof.transl_program_correct
#print axioms Upper.SimplLocalsproof.transf_program_correct
#print axioms Upper.Cshmgenproof.transl_program_correct
#print axioms Upper.Cminorgenproof.transl_program_correct
#print axioms Upper.Front.strategy_backward
#print axioms Upper.Front.lower_sound
#print axioms ExpandedC.compile_forward
#print axioms ExpandedC.compile_backward
#print axioms ExpandedC.build_forward
#print axioms ExpandedC.build_backward
#print axioms ExpandedC.build_improves
#print axioms ExpandedC.build_safe
#print axioms ExpandedC.separate_correct
#print axioms ExpandedC.buildUnits_correct

end LCC.ARM.CTests
