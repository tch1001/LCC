import LCC.RISCV
open LCC LCC.RISCV

#guard all_mregs.length == 58
#guard register_by_name "X31" == none
#guard register_by_name "X5" == some (.int 0)
#guard register_by_name "F31" == some (.fp 31)
#guard destroyed_at_call.length == 34
#guard (Model.rv32.proj_xtype .Xptr, Model.rv64.proj_xtype .Xptr) == (.Tint, .Tlong)
#guard loc_result .rv32 ⟨[], .Xlong, cc_default⟩ == .Twolong (.int 6) (.int 5)
#guard loc_result .rv64 ⟨[], .Xlong, cc_default⟩ == .One (.int 5)

private def eight := List.replicate 8 Xtype.Xint
private def locations (m : Model) (xs : List Xtype) (va : Option Int := none) :=
  loc_arguments m ⟨xs, .Xvoid, { cc_default with cc_vararg := va }⟩

#guard (locations .rv32 (eight.take 7 ++ [.Xlong, .Xlong])).drop 7 ==
  [.Twolong (.outgoing 0 .Tint) (.reg (.int 12)),
   .Twolong (.outgoing 3 .Tint) (.outgoing 2 .Tint)]
#guard (locations .rv32 (eight.take 7 ++ [.Xlong]) (some 7)).drop 7 ==
  [.Twolong (.outgoing 1 .Tint) (.outgoing 0 .Tint)]
#guard (locations .rv64 (eight ++ [.Xint, .Xint])).drop 8 ==
  [.One (.outgoing 0 .Tint), .One (.outgoing 2 .Tint)]
#guard (locations .rv32 [.Xint, .Xfloat, .Xint] (some 1)) ==
  [.One (.reg (.int 5)), .One (.reg (.fp 2)), .One (.reg (.int 9))]
#guard (locations .rv64 [.Xint, .Xfloat, .Xint] (some 1)) ==
  [.One (.reg (.int 5)), .One (.reg (.fp 1)), .One (.reg (.int 7))]
#guard (locations .rv32 (List.replicate 8 .Xfloat ++ eight.take 7 ++ [.Xfloat, .Xint])).drop 15 ==
  [.One (.reg (.fp 7)), .One (.outgoing 1 .Tint)]
#guard make_env .rv32 ⟨3, 2, 4, [.int 3, .fp 8]⟩ == ⟨48, 12, 16, 32, 20, 40, [.int 3, .fp 8]⟩
#guard make_env .rv64 ⟨3, 2, 4, [.int 3, .fp 8]⟩ == ⟨64, 16, 24, 48, 32, 56, [.int 3, .fp 8]⟩

#print axioms loc_arguments_acceptable
#print axioms frame_env_ranges
#print axioms frame_env_aligned
#print axioms MReg.index_inj
