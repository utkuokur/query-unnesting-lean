import QueryRewrite.Basic

/-!
# The COUNT bug

The query

  `SELECT t.*, (SELECT COUNT(*) FROM S WHERE S.key = t.key) FROM T`

has a correlated scalar subquery. Kim (1982) unnested such queries by grouping `S` by key and
joining: `T ⋈ (SELECT key, COUNT(*) FROM S GROUP BY key)`. Ganski and Wong (1987) observed that
this loses every row of `T` whose key does not occur in `S`: there the subquery returns `0`,
but the group does not exist. This is the classic *COUNT bug*. The fix is a left outer join with
`COALESCE(count, 0)`, which is what Neumann and Kemper's rules produce as well.

Here Lean finds the bug on a one-row example and proves the fixed rewrite correct for all
inputs.
-/

namespace QueryRewrite

open Multiset

variable {α σ κ : Type*} [DecidableEq κ]

/-- The correlated query, executed naively: one `COUNT(*)` per outer row. -/
def countSubquery (T : Table α) (k : α → κ) (S : Table σ) (key : σ → κ) : Table (α × ℕ) :=
  djoin T fun t => {card (S.filter fun s => key s = k t)}

/-- `SELECT key, COUNT(*) FROM S GROUP BY key`. -/
def countPerKey (S : Table σ) (key : σ → κ) : Table (κ × ℕ) :=
  (distinct (project key S)).map fun x => (x, card (S.filter fun s => key s = x))

/-- Kim's rewrite: an inner join with the grouped counts. -/
def countUnnestInner (T : Table α) (k : α → κ) (S : Table σ) (key : σ → κ) :
    Table (α × ℕ) :=
  project (fun x => (x.1, x.2.2)) (join (fun t g => k t = g.1) T (countPerKey S key))

/-- The fixed rewrite: a left outer join, with `COALESCE(count, 0)` for outer rows that have
no group. -/
def countUnnestOuter (T : Table α) (k : α → κ) (S : Table σ) (key : σ → κ) :
    Table (α × ℕ) :=
  T.bind fun t =>
    let m := (countPerKey S key).filter fun g => k t = g.1
    if m = 0 then {(t, 0)} else m.map fun g => (t, g.2)

/-- **The COUNT bug.** For an outer row whose key does not occur in `S`, the correct answer is
the row with count `0`; the inner-join rewrite returns no row at all. -/
theorem countUnnestInner_wrong :
    countSubquery ({1} : Table ℕ) id (0 : Table ℕ) id ≠
    countUnnestInner ({1} : Table ℕ) id (0 : Table ℕ) id := by
  have hL : countSubquery ({1} : Table ℕ) id (0 : Table ℕ) id = {(1, 0)} := by
    simp [countSubquery, djoin]
  have hR : countUnnestInner ({1} : Table ℕ) id (0 : Table ℕ) id = 0 := by
    simp [countUnnestInner, countPerKey, join, project, distinct]
  rw [hL, hR]
  exact Multiset.singleton_ne_zero _

/-- **The fix is correct.** With a left outer join and `COALESCE(count, 0)`, the unnested
query returns exactly the result of the correlated query, for all tables. -/
theorem countSubquery_eq_outer (T : Table α) (k : α → κ) (S : Table σ) (key : σ → κ) :
    countSubquery T k S key = countUnnestOuter T k S key := by
  unfold countSubquery countUnnestOuter countPerKey djoin distinct project
  apply Multiset.bind_congr
  intro t _
  rw [filter_map]
  have hD : ((S.map key).dedup.filter fun x => k t = x) =
      if k t ∈ S.map key then {k t} else 0 := by
    rw [filter_eq, count_dedup]
    split_ifs <;> simp
  simp only [Function.comp_def, hD]
  by_cases h : k t ∈ S.map key
  · simp [h]
  · have h0 : (S.filter fun s => key s = k t) = 0 := by
      rw [filter_eq_nil]
      intro s hs hks
      exact h (mem_map.mpr ⟨s, hs, hks⟩)
    simp only [h0, card_zero, map_singleton, h, ↓reduceIte, Multiset.map_zero]

end QueryRewrite
