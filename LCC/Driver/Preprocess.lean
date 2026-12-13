/-
  Opt-in pure preprocessing and frontend composition. The caller supplies
  the preprocessing environment. The standard driver still invokes gcc -E.
-/
import LCC.Cparser.Preprocess.Validate
import LCC.Driver.FrontendHook

namespace LCC.Driver.Preprocess


/-- Options are passed unchanged to the existing frontend. Preprocessing
    uses only the explicit environment. The outer none denotes preprocessing
    rejection. Frontend errors retain their diagnostics in the inner Except. -/
def checkedRun (env : Cparser.Preprocess.Env) (opts : FrontendHook.Options)
    (sourcename source : String) : Option FrontendHook.RunResult :=
  (Cparser.Preprocess.run env source).map (FrontendHook.run opts sourcename)

/-- Reject a mismatched external candidate before invoking the frontend.
    Canonical rendering prevents untrusted line markers reaching the parser. -/
def validatedRun (env : Cparser.Preprocess.Env) (opts : FrontendHook.Options)
    (sourcename source candidate : String) : Option FrontendHook.RunResult :=
  (Cparser.Preprocess.validate env source candidate).map (FrontendHook.run opts sourcename)

end LCC.Driver.Preprocess
