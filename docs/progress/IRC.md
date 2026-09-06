# IRC

The remaining recursive graph traversals in `LCC.Backend.IRC` are now total.
Linked-list snapshots, alias chasing, and allocator node ordering use explicit
fuel derived from the graph's node and move stores.  Well-formed allocator
graphs have enough fuel for the original traversal; malformed cyclic state
returns the accumulated result or current node rather than relying on
`partial` recursion.

Checked with:

```text
lake env lean -DwarningAsError=true LCC/Backend/IRC.lean
```
