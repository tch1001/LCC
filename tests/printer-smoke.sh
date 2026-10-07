#!/usr/bin/env bash
set -euo pipefail

root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
lake="${LAKE:-$HOME/.elan/bin/lake}"
cc_tool="${CC:-cc}"
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT

fail() {
  printf 'printer smoke: %s\n' "$*" >&2
  exit 1
}

command -v "$lake" >/dev/null 2>&1 || fail "Lake executable not found: $lake"
command -v "$cc_tool" >/dev/null 2>&1 || fail "C compiler not found: $cc_tool"

(
  cd "$root"
  flock /tmp/lcc-wave134-build.lock "$lake" build \
    LCC.Cfrontend.PrintCsyntax \
    LCC.Cfrontend.PrintClight \
    LCC.Cparser.Cprint
)

cat > "$work/PrinterSmoke.lean" <<'EOF'
import LCC.Cfrontend.PrintClight
import LCC.Cfrontend.PrintCsyntax
import LCC.Cparser.Cprint

namespace PrinterSmoke

open LCC

private def intType : Ctypes.type := Ctypes.type_int32s
private def helperId : Ident := Pos.ofNat 101
private def stringId : Ident := Pos.ofNat 102

private def atom (id : Ident) : String :=
  if id == helperId then "helper" else if id == stringId then "stringlit" else "x"

private def clightFunction : Clight.function :=
  { fn_return := intType
    fn_callconv := cc_default
    fn_params := []
    fn_vars := []
    fn_temps := []
    fn_body := .Sreturn (some (.Econst_int I32.zero intType)) }

private def stringGlobal : Globvar Ctypes.type :=
  { gvar_info := .Tarray (.Tint .I8 .Unsigned Ctypes.noattr) 2 Ctypes.noattr
    gvar_init := [.Init_int8 (I32.repr 65), .Init_int8 I32.zero]
    gvar_readonly := true
    gvar_volatile := false }

private def clightProgramText : String :=
  match Ctypes.make_program []
      [(helperId, .Gfun (.Internal clightFunction)), (stringId, .Gvar stringGlobal)]
      [] helperId with
  | .ok program =>
      PrintClight.print_program_with
        { atom
          atom_literal := fun id =>
            if id == stringId then .String_literal else .No_literal }
        .Clight2 program
  | .error _ => "program construction failed"

#guard clightProgramText =
  "int helper(void);\nint helper(void) { return 0; }\nunsigned char const stringlit[2] = \"A\";\n"

private def clightUnary : Clight.expr :=
  .Eunop .Oneg (.Eunop .Oneg (.Evar helperId intType) intType) intType

#guard PrintClight.print_expr { atom } clightUnary = "- -helper"

#guard PrintClight.extendedAsm { atom } "line\n\"q\"\\tail"
    none [] ["cc\n\"x\""] =
  "asm volatile (\"line\\n\\\"q\\\"\\\\tail\" : : : \"cc\\n\\\"x\\\"\")"

private def csyntaxUnary : Csyntax.expr :=
  .Eunop .Oneg (.Eunop .Oneg (.Evar helperId intType) intType) intType

#guard PrintCsyntax.print_expr atom csyntaxUnary = "- -helper"

#guard PrintCsyntax.extendedAsm atom (fun _ => "") "line\n\"q\"\\tail"
    none .Enil ["cc\n\"x\""] =
  "asm volatile (\"line\\n\\\"q\\\"\\\\tail\" : : : \"cc\\n\\\"x\\\"\")"

private def cprintInt : C.typ := .TInt .IInt []
private def cprintVar : C.exp :=
  .mk (.EVar { name := "x", stamp := 0 }) cprintInt
private def cprintUnary : C.exp :=
  .mk (.EUnop .Ominus (.mk (.EUnop .Ominus cprintVar) cprintInt)) cprintInt

#guard Cparser.Cprint.print_expr Cparser.Cprint.defaultConfig cprintUnary = "- -x"
#guard Cparser.Cprint.const (.CWStr [0x20ac] .IInt) = "L\"\" \"\\x20ac\" \"\""
#guard Cparser.Cprint.printStmt
    { printLineNumbers := true }
    (.mk .Sskip ("dir/\"quoted\"\\file.c", 7)) =
  "# 7 \"dir/\\\"quoted\\\"\\\\file.c\"\n/*skip*/;"

def run : IO Unit := do
  IO.print clightProgramText
  IO.println ("int csyntax_expr(int x) { return " ++
    PrintCsyntax.print_expr (fun _ => "x") csyntaxUnary ++ "; }")
  IO.println ("int cprint_expr(int x) { return " ++
    Cparser.Cprint.print_expr Cparser.Cprint.defaultConfig cprintUnary ++ "; }")
  IO.println ("void wide_literal(void) { (void)" ++
    Cparser.Cprint.const (.CWStr [0x20ac] .IInt) ++ "; }")

end PrinterSmoke

def main : IO Unit := PrinterSmoke.run
EOF

if ! (cd "$root" && "$lake" env lean --run "$work/PrinterSmoke.lean") \
    > "$work/printer-output.c"; then
  sed 's/^/printer smoke Lean probe: /' "$work/printer-output.c" >&2
  fail 'generated Lean probe failed'
fi

grep -Fxq 'int helper(void);' "$work/printer-output.c" ||
  fail 'Clight output lacks the internal-function prototype'
grep -Fxq 'unsigned char const stringlit[2] = "A";' "$work/printer-output.c" ||
  fail 'Clight output did not remove the source string terminator'
if grep -Fq '"A\000"' "$work/printer-output.c"; then
  fail 'Clight output retained an overlong explicit NUL byte'
fi

"$cc_tool" -std=gnu11 -Wall -Wextra -Werror -fsyntax-only "$work/printer-output.c"

printf '%s\n' 'printer smoke checks passed (exact output and C syntax)'
