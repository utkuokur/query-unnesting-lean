import QueryRewrite.Basic

/-!
# Pushing the dependent join down

After the first unnesting step, Neumann and Kemper push the remaining dependent join `D ⋈ᵈ Q`
through the operators of `Q` until the subquery no longer depends on `D`, where it becomes an
ordinary cross product. Three of these rules, proved for bag semantics:

* `djoin_const`: if `Q` does not depend on the outer row, `D ⋈ᵈ Q = D × Q`;
* `djoin_select`: a selection moves above the dependent join;
* `djoin_project`: a projection moves above the dependent join, keeping the outer columns.
-/

namespace QueryRewrite

open Multiset

variable {β γ κ : Type*}

/-- An independent subquery: the dependent join is a cross product. -/
theorem djoin_const (D : Table κ) (S : Table β) :
    djoin D (fun _ => S) = D ×ˢ S :=
  rfl

/-- `D ⋈ᵈ σ_p(Q) = σ_p(D ⋈ᵈ Q)`. -/
theorem djoin_select (D : Table κ) (Q : κ → Table β) (p : κ → β → Prop)
    [∀ d b, Decidable (p d b)] :
    djoin D (fun d => select (p d) (Q d)) = select (fun e => p e.1 e.2) (djoin D Q) := by
  unfold djoin select
  rw [filter_bind]
  apply Multiset.bind_congr
  intro d _
  rw [filter_map]
  rfl

/-- `D ⋈ᵈ Π_f(Q) = Π_{D, f}(D ⋈ᵈ Q)`. -/
theorem djoin_project (D : Table κ) (Q : κ → Table β) (f : κ → β → γ) :
    djoin D (fun d => project (f d) (Q d)) =
      project (fun e => (e.1, f e.1 e.2)) (djoin D Q) := by
  unfold djoin project
  rw [map_bind]
  apply Multiset.bind_congr
  intro d _
  simp only [map_map, Function.comp_apply]

end QueryRewrite
