# Direct calls through C2C, Csem and expanded assembly

## 2026-12-24 · Calls inside expressions under every evaluation order

`LCC.Cfrontend.C2CCallMemory` defines `Grows m m'`: every block valid in m has the same
permissions and contents in m'. Allocation, stores in blocks newer than m and freeing such
blocks preserve it. `Owned e m₀ m` is the invariant of an activation that started in m₀: its
environment holds freeable, pairwise distinct int blocks, all invalid in m₀.
`Owned.release` shows that leaving the function gives back a memory that `Grows` from m₀.

`LCC.Cfrontend.C2CCallExpr` gives Csyntax expressions with calls a value (`Den`), relative to
a relation R for call results. The rules fix no order. `Den.exits` proves that *every* Csem
reduction sequence, with operands interleaved and calls entered at any point a context allows,
silently reaches this value in a grown memory, provided calls satisfy `Returns ge R` for every
continuation. Cstrategy is not used. The proof is by the number of reductions left in this
activation: a step either stays in the activation, or enters a call whose return fills the hole
in a memory where the other operands still have the values they had (`Den.context`, `Den.grow`).
