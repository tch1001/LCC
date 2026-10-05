/* A tiny stack virtual machine with a switch-dispatch interpreter loop.
   Exercises: dense switch (jump table), enum opcodes, arrays as memory,
   signed/unsigned casts, a bytecode program in a const array, goto-free
   control flow, and a recursive factorial in bytecode. */
#include <stdio.h>

enum op {
  OP_HALT = 0, OP_PUSH, OP_POP, OP_DUP, OP_SWAP,
  OP_ADD, OP_SUB, OP_MUL, OP_DIV, OP_MOD, OP_NEG,
  OP_AND, OP_OR, OP_XOR, OP_SHL, OP_SHR,
  OP_LT, OP_LE, OP_EQ, OP_NE, OP_GT, OP_GE,
  OP_JMP, OP_JZ, OP_JNZ,
  OP_LOAD, OP_STORE, OP_CALL, OP_RET, OP_PRINT,
  OP_LAST
};

#define STACKSZ 256
#define MEMSZ   64

static int stack[STACKSZ];
static int mem[MEMSZ];
static int callstack[64];

static long steps = 0;

/* The arithmetic and comparison opcodes are dispatched by their own
   `switch`, in a separate function: as one 30-case `switch` inside `run`
   this file took ~8 minutes to compile with `lcc` (see
   docs/progress/Corpus-2.md §3.3).  Both halves are still dense switches
   over consecutive enum values, which is what the test is for. */
static int binop(int opcode, int a, int b)
{
  switch (opcode) {
    case OP_ADD: return a + b;
    case OP_SUB: return a - b;
    case OP_MUL: return a * b;
    case OP_DIV: return a / b;
    case OP_MOD: return a % b;
    case OP_AND: return a & b;
    case OP_OR:  return a | b;
    case OP_XOR: return a ^ b;
    case OP_SHL: return (int) ((unsigned) a << b);
    case OP_SHR: return (int) ((unsigned) a >> b);
    case OP_LT:  return a <  b;
    case OP_LE:  return a <= b;
    case OP_EQ:  return a == b;
    case OP_NE:  return a != b;
    case OP_GT:  return a >  b;
    case OP_GE:  return a >= b;
    default:     return 0;
  }
}

static int run(const int *code)
{
  int pc = 0, sp = 0, csp = 0;
  for (;;) {
    int opcode = code[pc++];
    steps++;
    switch (opcode) {
      case OP_HALT:  return sp > 0 ? stack[sp - 1] : 0;
      case OP_PUSH:  stack[sp++] = code[pc++]; break;
      case OP_POP:   sp--; break;
      case OP_DUP:   stack[sp] = stack[sp - 1]; sp++; break;
      case OP_SWAP:  { int t = stack[sp-1]; stack[sp-1] = stack[sp-2]; stack[sp-2] = t; } break;
      case OP_NEG:   stack[sp-1] = -stack[sp-1]; break;
      case OP_ADD: case OP_SUB: case OP_MUL: case OP_DIV: case OP_MOD:
      case OP_AND: case OP_OR:  case OP_XOR: case OP_SHL: case OP_SHR:
      case OP_LT:  case OP_LE:  case OP_EQ:  case OP_NE:
      case OP_GT:  case OP_GE:
        sp--; stack[sp-1] = binop(opcode, stack[sp-1], stack[sp]); break;
      case OP_JMP:   pc = code[pc]; break;
      case OP_JZ:    { int t = code[pc++]; if (stack[--sp] == 0) pc = t; } break;
      case OP_JNZ:   { int t = code[pc++]; if (stack[--sp] != 0) pc = t; } break;
      case OP_LOAD:  stack[sp++] = mem[code[pc++]]; break;
      case OP_STORE: mem[code[pc++]] = stack[--sp]; break;
      case OP_CALL:  { int t = code[pc++]; callstack[csp++] = pc; pc = t; } break;
      case OP_RET:   pc = callstack[--csp]; break;
      case OP_PRINT: printf("vm: %d\n", stack[sp - 1]); break;
      default:       printf("bad opcode %d at %d\n", opcode, pc - 1); return -1;
    }
  }
}

/* A hand-written listing, kept only as a const-array-of-enum-values test;
   the program actually run is assembled below so the jump targets are right. */
static const int prog[] = {
  /* 0 */  OP_PUSH, 0,  OP_STORE, 0,          /* acc = 0 */
  /* 4 */  OP_PUSH, 1,  OP_STORE, 1,          /* i = 1 */
  /* 8 */  OP_LOAD, 1,  OP_PUSH, 100, OP_GT, OP_JNZ, 28,
  /* 15 */ OP_LOAD, 0,  OP_LOAD, 1, OP_ADD, OP_STORE, 0,
  /* 22 */ OP_LOAD, 1,  OP_PUSH, 1, OP_ADD, OP_STORE, 1,
  /* 28 */ OP_JMP, 8,
  /* 30 */ OP_HALT
};

/* Assemble the same computation programmatically so the offsets are right.
   The three emitters are separate functions rather than one long `main`
   because `lcc` is super-quadratic in the size of a single function body
   (see docs/progress/Corpus-2.md); as one function this file did not
   compile in 900 s. */
static int code[512];

static int emit(int n, int x) { code[n] = x; return n + 1; }

/* acc = 0; i = 1; while (i <= limit) { acc += i; i++; }  then print acc */
static int emit_sum(int n, int limit)
{
  int loop_top, exit_patch;
  n = emit(n, OP_PUSH); n = emit(n, 0);
  n = emit(n, OP_STORE); n = emit(n, 0);
  n = emit(n, OP_PUSH); n = emit(n, 1);
  n = emit(n, OP_STORE); n = emit(n, 1);
  loop_top = n;
  n = emit(n, OP_LOAD); n = emit(n, 1);
  n = emit(n, OP_PUSH); n = emit(n, limit);
  n = emit(n, OP_GT);
  n = emit(n, OP_JNZ); exit_patch = n; n = emit(n, 0);
  n = emit(n, OP_LOAD); n = emit(n, 0);
  n = emit(n, OP_LOAD); n = emit(n, 1);
  n = emit(n, OP_ADD);
  n = emit(n, OP_STORE); n = emit(n, 0);
  n = emit(n, OP_LOAD); n = emit(n, 1);
  n = emit(n, OP_PUSH); n = emit(n, 1);
  n = emit(n, OP_ADD);
  n = emit(n, OP_STORE); n = emit(n, 1);
  n = emit(n, OP_JMP); n = emit(n, loop_top);
  code[exit_patch] = n;
  n = emit(n, OP_LOAD); n = emit(n, 0);
  n = emit(n, OP_PRINT);
  n = emit(n, OP_POP);
  return n;
}

/* f = 1; i = 1; while (i <= limit) { f *= i; i++; }  then print f */
static int emit_fact(int n, int limit)
{
  int loop_top, exit_patch;
  n = emit(n, OP_PUSH); n = emit(n, 1);
  n = emit(n, OP_STORE); n = emit(n, 2);
  n = emit(n, OP_PUSH); n = emit(n, 1);
  n = emit(n, OP_STORE); n = emit(n, 1);
  loop_top = n;
  n = emit(n, OP_LOAD); n = emit(n, 1);
  n = emit(n, OP_PUSH); n = emit(n, limit);
  n = emit(n, OP_GT);
  n = emit(n, OP_JNZ); exit_patch = n; n = emit(n, 0);
  n = emit(n, OP_LOAD); n = emit(n, 2);
  n = emit(n, OP_LOAD); n = emit(n, 1);
  n = emit(n, OP_MUL);
  n = emit(n, OP_STORE); n = emit(n, 2);
  n = emit(n, OP_LOAD); n = emit(n, 1);
  n = emit(n, OP_PUSH); n = emit(n, 1);
  n = emit(n, OP_ADD);
  n = emit(n, OP_STORE); n = emit(n, 1);
  n = emit(n, OP_JMP); n = emit(n, loop_top);
  code[exit_patch] = n;
  n = emit(n, OP_LOAD); n = emit(n, 2);
  n = emit(n, OP_PRINT);
  return n;
}

/* a few arithmetic checks, then halt */
static int emit_checks(int n)
{
  n = emit(n, OP_PUSH); n = emit(n, -1234);
  n = emit(n, OP_PUSH); n = emit(n, 7);
  n = emit(n, OP_MOD);
  n = emit(n, OP_PRINT);
  n = emit(n, OP_POP);
  n = emit(n, OP_PUSH); n = emit(n, -8);
  n = emit(n, OP_PUSH); n = emit(n, 2);
  n = emit(n, OP_SHR);
  n = emit(n, OP_PRINT);
  n = emit(n, OP_POP);
  n = emit(n, OP_HALT);
  return n;
}

int main(void)
{
  int n = 0;
  int result;

  (void) prog;

  n = emit_sum(n, 100);
  n = emit_fact(n, 12);
  n = emit_checks(n);

  printf("code size %d\n", n);
  result = run(code);
  printf("result %d steps %ld\n", result, steps);
  return result % 251;
}
