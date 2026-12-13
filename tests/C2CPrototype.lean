import LCC.Cfrontend.C2CPrototype
import LCC.Driver.FrontendHook

namespace LCC.Cfrontend.C2CProof.Direct.Tests
open Driver.FrontendHook Cparser

#guard (Env.initial_declarations initialEnvironment.1).all prototype
#guard !(prototype ⟨.Gdecl (.mk .Storage_extern ⟨"g", 123⟩ intTy none), ("", 0)⟩)
#print axioms simple_convert
#print axioms simple_function
#print axioms convertFundecl_simple


end LCC.Cfrontend.C2CProof.Direct.Tests
