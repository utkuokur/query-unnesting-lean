# Machine-checked query unnesting in Lean 4

[![Lean build](https://github.com/utkuokur/query-unnesting-lean/actions/workflows/lean_build.yml/badge.svg)](https://github.com/utkuokur/query-unnesting-lean/actions/workflows/lean_build.yml)

A small, self-contained Lean 4 development showing how query-optimizer rewrite rules can be
proved correct, and how plausible-looking variants are caught, using the unnesting technique of
Neumann and Kemper, *Unnesting Arbitrary Queries* (BTW 2015), as the example.

Tables are bags (multisets) of rows, as in SQL, so every theorem holds with duplicates counted.
Rows are arbitrary types, so the results hold for every schema.

## What is proved

| File | Statement | Kind |
|---|---|---|
| `Unnesting.lean` | `djoin_eq_unnest`: `T ⋈ᵈ Q ≡ T ⋈_{k(T)=D} (D ⋈ᵈ Q)` with `D = DISTINCT Π_k(T)` | proof, all inputs |
| `PushDown.lean` | `djoin_const`: independent subquery, `D ⋈ᵈ Q = D × Q` | proof, all inputs |
| `PushDown.lean` | `djoin_select`: `D ⋈ᵈ σ_p(Q) = σ_p(D ⋈ᵈ Q)` | proof, all inputs |
| `PushDown.lean` | `djoin_project`: `D ⋈ᵈ Π_f(Q) = Π_{D,f}(D ⋈ᵈ Q)` | proof, all inputs |
| `Pitfalls.lean` | `unnestNoDistinct_wrong`: without `DISTINCT`, duplicates multiply | counterexample |
| `Pitfalls.lean` | `unnestSqlEq_wrong`: joining back with SQL `=` instead of `IS NOT DISTINCT FROM` drops rows whose correlation attribute is `NULL` | counterexample |
| `CountBug.lean` | `countUnnestInner_wrong`: the classic COUNT bug (Kim 1982; Ganski and Wong 1987) | counterexample |
| `CountBug.lean` | `countSubquery_eq_outer`: the outer-join + `COALESCE(count, 0)` rewrite is correct | proof, all inputs |

Every theorem is checked by Lean's kernel and depends only on Lean's standard axioms
(`propext`, `Classical.choice`, `Quot.sound`); there is no `sorry`. The counterexamples are
found and verified by evaluation.

## Build

Requires [elan](https://github.com/leanprover/elan). Then:

```
lake exe cache get   # downloads the precompiled Mathlib
lake build
```

Lean 4 v4.36.0, Mathlib v4.36.0.

## Scope

This is a demonstration on a deliberately small model: selection, projection, joins, `DISTINCT`,
the dependent join and `COUNT`. A production setting would add the remaining operators of the
optimizer (outer joins, grouping with general aggregates, set operations), three-valued logic in
predicates, and a link to the optimizer's actual rule implementation, for example by testing the
Lean model against the engine on random queries.
