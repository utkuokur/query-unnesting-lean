import QueryRewrite.Basic

/-!
# Two plausible but wrong versions of the unnesting rule

Each variant below differs from the correct rule (`djoin_eq_unnest`) in one detail, and each
silently changes query results. Lean finds the difference on a two-row example; the
counterexamples are checked by evaluation (`decide`).
-/

namespace QueryRewrite

variable {α β κ : Type*}

open Multiset

/-! ## Pitfall 1: forgetting `DISTINCT` -/

/-- The rewrite with `D = Π_k(T)` instead of `D = DISTINCT Π_k(T)`. -/
def unnestNoDistinct [DecidableEq κ] (T : Table α) (k : α → κ) (Q : κ → Table β) :
    Table (α × β) :=
  project (fun x => (x.1, x.2.2)) (join (fun t e => k t = e.1) T (djoin (project k T) Q))

/-- Without `DISTINCT`, an outer value occurring twice produces four result rows instead of
two: every duplicate is multiplied. -/
theorem unnestNoDistinct_wrong :
    djoin ({1, 1} : Table ℕ) (fun _ => ({()} : Table Unit)) ≠
      unnestNoDistinct ({1, 1} : Table ℕ) id (fun _ => ({()} : Table Unit)) := by
  have hL : Multiset.card (djoin ({1, 1} : Table ℕ) (fun _ => ({()} : Table Unit))) = 2 := by
    simp only [djoin, map_singleton, insert_eq_cons, bind_singleton, map_cons, card_cons,
      card_singleton, Nat.reduceAdd]
  have hR : Multiset.card (unnestNoDistinct ({1, 1} : Table ℕ) id (fun _ => ({()} : Table Unit))) = 4 := by
    simp [unnestNoDistinct, join, djoin, project, Multiset.filter_singleton]
  intro h
  rw [h, hR] at hL
  omega

/-! ## Pitfall 2: comparing NULLs with SQL's `=` -/

/-- SQL's `=` on a nullable value (`none` is `NULL`): `NULL = x` is never true. -/
def sqlEq (x y : Option κ) : Prop :=
  x.isSome ∧ x = y

instance [DecidableEq κ] (x y : Option κ) : Decidable (sqlEq x y) := by
  unfold sqlEq; infer_instance

/-- The rewrite with SQL's `=` in the join back to `D`, instead of `IS NOT DISTINCT FROM`. -/
def unnestSqlEq [DecidableEq κ] (T : Table α) (k : α → Option κ) (Q : Option κ → Table β) :
    Table (α × β) :=
  project (fun x => (x.1, x.2.2))
    (join (fun t e => sqlEq (k t) e.1) T (djoin (distinct (project k T)) Q))

/-- With SQL's `=`, an outer row whose correlation attribute is `NULL` disappears from the
result. -/
theorem unnestSqlEq_wrong :
    djoin ({none} : Table (Option ℕ)) (fun _ => ({()} : Table Unit)) ≠
      unnestSqlEq ({none} : Table (Option ℕ)) id (fun _ => ({()} : Table Unit)) := by
  have hL : djoin ({none} : Table (Option ℕ)) (fun _ => ({()} : Table Unit)) = {(none, ())} := by
    simp only [djoin, map_singleton, bind_singleton]
  have hR : unnestSqlEq ({none} : Table (Option ℕ)) id (fun _ => ({()} : Table Unit)) = 0 := by
    simp [unnestSqlEq, join, djoin, distinct, project, sqlEq]
  rw [hL, hR]
  exact Multiset.singleton_ne_zero _

end QueryRewrite
