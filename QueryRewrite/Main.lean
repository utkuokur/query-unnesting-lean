import QueryRewrite.Basic

/-!
# Unnesting a correlated subquery

Neumann and Kemper, *Unnesting Arbitrary Queries* (BTW 2015), remove the dependent join
`T ⋈ᵈ Q` from a query plan as follows. Suppose the subquery `Q` depends on the outer row `t`
only through some attributes `k t` (its free variables). Let `D` be the *distinct* values of
`k` in `T`. Then

  `T ⋈ᵈ Q  ≡  T ⋈_{k(T) = D} (D ⋈ᵈ Q)`,

so the subquery is evaluated once per distinct binding instead of once per outer row, and the
dependent join `D ⋈ᵈ Q` can then be pushed further down and eliminated.

`djoin_eq_unnest` proves this equivalence for bag semantics: the results agree row for row,
including the number of duplicates. The comparison `k(T) = D` is Lean's equality, which for a
nullable attribute (`Option`) is SQL's `IS NOT DISTINCT FROM`; see `Pitfalls.lean` for what goes
wrong with SQL's `=`, or without `DISTINCT`.
-/

namespace QueryRewrite

open Multiset

variable {α β κ : Type*}

/-- In a bag without duplicates that contains `x`, keeping only the part indexed by `x`. -/
lemma bind_ite_eq_of_nodup [DecidableEq κ] {D : Multiset κ} (hD : D.Nodup) {x : κ}
    (hx : x ∈ D) (f : κ → Multiset β) :
    D.bind (fun d => if d = x then f d else 0) = f x := by
  rw [← bind_filter, filter_eq', count_eq_one_of_mem hD hx]
  simp

/-- Filtering the rows `(d, s)` of a dependent join by their binding `d`. -/
lemma filter_map_pair [DecidableEq κ] (x d : κ) (S : Multiset β) :
    (S.map fun s => (d, s)).filter (fun e => x = e.1) =
      if d = x then S.map (fun s => (d, s)) else 0 := by
  split_ifs with h
  · subst h
    rw [filter_eq_self]
    intro a ha
    obtain ⟨b, -, rfl⟩ := mem_map.mp ha
    rfl
  · rw [filter_eq_nil]
    intro a ha
    obtain ⟨b, -, rfl⟩ := mem_map.mp ha
    exact fun h' => h h'.symm

/-- **Unnesting is correct** (Neumann–Kemper, BTW 2015). Evaluating the subquery once per
distinct binding and joining back gives exactly the result of the dependent join, with the same
multiplicities. -/
theorem djoin_eq_unnest [DecidableEq κ] (T : Table α) (k : α → κ) (Q : κ → Table β) :
    djoin T (fun t => Q (k t)) =
      project (fun x => (x.1, x.2.2))
        (join (fun t e => k t = e.1) T (djoin (distinct (project k T)) Q)) := by
  unfold djoin join project distinct
  rw [map_bind]
  apply Multiset.bind_congr
  intro t ht
  rw [filter_bind]
  simp only [filter_map_pair]
  rw [bind_ite_eq_of_nodup (nodup_dedup _) (mem_dedup.mpr (mem_map_of_mem k ht))]
  simp only [map_map, Function.comp_apply]

end QueryRewrite
