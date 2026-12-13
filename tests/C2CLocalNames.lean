import LCC.Cfrontend.C2CLocalNames

namespace LCC.Cfrontend.C2CProof.Direct
#print axioms Regular.empty
#print axioms Regular.intern
#print axioms Named.distinct
#print axioms convertLocals_correct

#guard match convertLocals Cparser.Env.empty [⟨"a", 3⟩, ⟨"b", 8⟩] {} {} with
  | .ok (([(a, _), (b, _)], st), _) =>
    a != b && Atoms.lookup st.atoms "a" == some a && Atoms.lookup st.atoms "b" == some b
  | _ => false
end LCC.Cfrontend.C2CProof.Direct
