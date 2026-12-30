import N7TorsionCommonRadius
import Q484.Readout.GeometricJet

open Q484.AddBounds
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph Q484.Local
open Q484.Projection.ProjectiveChart
open scoped CategoryTheory.MonObj
namespace Q484.AddChange
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 3600000
set_option backward.isDefEq.respectTransparency false
variable {K I D : Type} [Field K] {A : AbelianVariety K} (E : VectorExtension A)
    (e : A.variety.left ⟶ space I K) [IsClosedImmersion e]
    (he : e ≫ projection I K = A.variety.hom)
    (i : I) (V : E.total.left.Opens) (hV : E.projection.left ⁻¹ᵁ (e ⁻¹ᵁ U K i) ≤ V)

include he hV in
theorem atlasN7Closed [NumberField K] [Fintype I] [Finite D]
    (f : D → Γ(E.total.left,V)) (p : ℕ) [Fact p.Prime]
    (L : Type) [NormedField L] [NormedAlgebra ℚ_[p] L] [Algebra K L]
    (c δ : ℝ) (hc : 0 < c) (hδ : 0 < δ)
    {d : Type} [Fintype d] (coeff : E.ambientPoints L → (d → ℕ) → L)
    (growth : ∀ B : ℝ, 0 < B → ∃ C R : ℝ, 0 ≤ C ∧ 0 < R ∧
      ∀ (T : E.ambientPoints L) (hb : T.toMul.left (⊥ : PrimeSpectrum L) ∈ V),
        (∀ j, ‖ambientEval V T.toMul hb (f j)‖ ≤ B) →
        ∀ k, ‖coeff T k‖ ≤ C * R ^ (∑ j, k j)) :
    ∃ r C : ℝ, 0 < r ∧ r < δ ∧
      Summable (fun k : d → ℕ => C * (1/2 : ℝ) ^ (∑ j, k j)) ∧
      ∀ (T : E.ambientPoints L) (a : MaxChart e (E.project _ T)) (n : ℕ),
        ¬ p ∣ n → n • T = 0 → c ≤ ‖a.coord i‖ →
        ∀ x : d → L, (∀ j, ‖x j‖ ≤ r) →
        (∀ k, ‖coeff T k * ∏ j, x j ^ k j‖ ≤ C * (1/2 : ℝ) ^ (∑ j, k j)) ∧
        Summable (fun k => ‖coeff T k * ∏ j, x j ^ k j‖) := by
  classical
  obtain ⟨r,C,hr,hrδ,hbound⟩ := n7_torsion_common_radius E e he i V hV f p L c δ hc hδ
    (fun k : d → ℕ => ∑ j, k j) (fun T k => ‖coeff T k‖) growth
  have hsum : Summable (fun k : d → ℕ => C * (1/2 : ℝ) ^ (∑ j, k j)) := by
    refine Summable.mul_left C ?_
    let u := Fintype.equivFin d
    apply (Equiv.arrowCongr u.symm (Equiv.refl ℕ)).summable_iff.mp
    convert Q484.Readout.geometricJet_summable (Fintype.card d) (q := (1/2 : ℝ)) (by norm_num) (by norm_num) using 1
    funext k
    change (1/2 : ℝ) ^ (∑ j : d, k (u j)) = _
    rw [Equiv.sum_comp u k]
  refine ⟨r,C,hr,hrδ,hsum,?_⟩
  intro T a n hpn ht hlow x hx
  have hterm : ∀ k, ‖coeff T k * ∏ j, x j ^ k j‖ ≤ C * (1/2 : ℝ) ^ (∑ j, k j) := by
    intro k
    rw [norm_mul, norm_prod]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)) (hbound T a n hpn ht hlow k)
    rw [← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_le_prod₀ (fun j _ => norm_nonneg _)
      (fun j _ => by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hx j) _)
  exact ⟨hterm, Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm hsum⟩

#print axioms atlasN7Closed
end Q484.AddChange
