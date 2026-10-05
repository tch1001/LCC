/-
  LCC — Lean C Compiler
  Port of CompCert `driver/Version.ml`.
-/

namespace LCC.Version

def version : String := "3.17"
def buildnr : String := ""
def tag : String := ""
def branch : String := ""

#guard version == "3.17"
#guard buildnr == ""
#guard tag == ""
#guard branch == ""

end LCC.Version
