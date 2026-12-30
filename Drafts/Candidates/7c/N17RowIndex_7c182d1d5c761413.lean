import Q484.Crystal.Columns
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Finsupp.Defs

namespace Q484.HeightGrid
open Q484.Crystal
open scoped Classical

theorem n17RowIndex : ∀ {I J : Type} {n : ℕ} (e : Fin n ≃ Q484.Crystal.Col I J),
    let σ := {x : Q484.Crystal.Col I J // x ≠ Q484.Crystal.Col.scalar}
    ∃ index : (Fin n → ℕ) ≃ (Option σ →₀ ℕ),
      (∀ k, index k none = k (e.symm Q484.Crystal.Col.scalar)) ∧
      (∀ k (x : σ), index k (some x) = k (e.symm x.val)) ∧
      (∀ k, Finsupp.degree (index k) = ∑ i, k i) ∧
      (∀ (cut : ℕ) (m : Option σ →₀ ℕ),
        Finsupp.degree m < cut ↔ (∑ i, index.symm m i) < cut) ∧
      (∀ (k l : Fin n → ℕ), index (k + l) = index k + index l) := by
  intro I J n e σ
  let r : Option σ ≃ Fin n :=
    (Equiv.optionSubtypeNe (Col.scalar : Col I J)).trans e.symm
  letI : Fintype (Option σ) := Fintype.ofEquiv (Fin n) r.symm
  let pre : (Fin n → ℕ) ≃ (Option σ → ℕ) :=
    { toFun := fun k i => k (r i)
      invFun := fun m i => m (r.symm i)
      left_inv := by intro k; funext i; exact congrArg k (r.apply_symm_apply i)
      right_inv := by intro m; funext i; exact congrArg m (r.symm_apply_apply i) }
  let index : (Fin n → ℕ) ≃ (Option σ →₀ ℕ) :=
    pre.trans Finsupp.equivFunOnFinite.symm
  have hd (k : Fin n → ℕ) : Finsupp.degree (index k) = ∑ i, k i := by
    rw [Finsupp.degree_eq_sum]
    exact Equiv.sum_comp r k
  refine ⟨index, fun _ => rfl, fun _ _ => rfl, hd, ?_, ?_⟩
  · intro cut m
    have hm := hd (index.symm m)
    rw [index.apply_symm_apply] at hm
    rw [hm]
  · intro k l
    apply Finsupp.ext
    intro i
    rfl

end Q484.HeightGrid
