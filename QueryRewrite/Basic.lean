import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Multiset.Dedup

/-!
# A bag semantics for relational queries

Tables are *bags* (multisets) of rows, as in SQL: a row may occur several times and the number
of occurrences matters. Rows are arbitrary Lean types, so the operators below work for any
schema.

The central operator is the *dependent join* `T ⋈ᵈ Q`: for every row `t` of the outer table `T`
the subquery `Q t` is evaluated, and `t` is paired with each of its result rows. This is how a
correlated subquery executes naively: once per outer row.
-/

namespace QueryRewrite

/-- A table is a bag of rows. -/
abbrev Table (ρ : Type*) := Multiset ρ

variable {α β γ κ : Type*}

/-- Selection `σ_p T`: the rows of `T` satisfying `p`, with their multiplicities. -/
def select (p : α → Prop) [DecidablePred p] (T : Table α) : Table α :=
  T.filter p

/-- Projection `Π_f T` with bag semantics: duplicates are kept. -/
def project (f : α → β) (T : Table α) : Table β :=
  T.map f

/-- `DISTINCT`: each row once. -/
def distinct [DecidableEq α] (T : Table α) : Table α :=
  T.dedup

/-- Join `T ⋈_p S`: all pairs of rows satisfying the join predicate `p`. -/
def join (p : α → β → Prop) [∀ a b, Decidable (p a b)] (T : Table α) (S : Table β) :
    Table (α × β) :=
  T.bind fun t => (S.filter (p t)).map fun s => (t, s)

/-- Dependent join `T ⋈ᵈ Q`: the subquery `Q t` is evaluated for every row `t` of `T`. -/
def djoin (T : Table α) (Q : α → Table β) : Table (α × β) :=
  T.bind fun t => (Q t).map fun s => (t, s)

end QueryRewrite
