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

theorem atlasN7AllGenerators : ∀ {K I D : Type} [Field K] {A : AbelianVariety K}
    (E : VectorExtension A) (e : A.variety.left ⟶ space I K) [IsClosedImmersion e],
    e ≫ projection I K = A.variety.hom →
    ∀ (i : I) (V : E.total.left.Opens), E.projection.left ⁻¹ᵁ (e ⁻¹ᵁ U K i) ≤ V →
    ∀ [NumberField K] [Fintype I] [Finite D]
    (f : D → Γ(E.total.left,V)) (p : ℕ) [Fact p.Prime]
    (L : Type) [NormedField L] [NormedAlgebra ℚ_[p] L] [Algebra K L]
    (c δ : ℝ), 0 < c → 0 < δ →
    ∀ {d : ℕ} (coeff : D → E.ambientPoints L → (Fin d → ℕ) → L),
    (∀ B : ℝ, 0 < B → ∃ C R : ℝ, 0 ≤ C ∧ 0 < R ∧
      ∀ (T : E.ambientPoints L) (hb : T.toMul.left (⊥ : PrimeSpectrum L) ∈ V),
        (∀ j, ‖ambientEval V T.toMul hb (f j)‖ ≤ B) →
        ∀ j m, ‖coeff j T m‖ ≤ C * R ^ (∑ i, m i)) →
    ∃ r C : ℝ, 0 < r ∧ r < δ ∧
      Summable (fun m : Fin d → ℕ => C * (1/2 : ℝ) ^ (∑ i, m i)) ∧
      ∀ (T : E.ambientPoints L) (a : MaxChart e (E.project _ T)) (n : ℕ),
        ¬ p ∣ n → n • T = 0 → c ≤ ‖a.coord i‖ →
        ∀ (j : D) (x : Fin d → L), (∀ i, ‖x i‖ ≤ r) →
        (∀ m, ‖coeff j T m * ∏ i, x i ^ m i‖ ≤ C * (1/2 : ℝ) ^ (∑ i, m i)) ∧
        Summable (fun m => ‖coeff j T m * ∏ i, x i ^ m i‖) := by
  intro K I D _ A E e _ he i V hV _ _ _ f p _ L _ _ _ c δ hc hδ d coeff growth
  classical
  have uniform : ∀ B : ℝ, 0 < B → ∃ C R : ℝ, 0 ≤ C ∧ 0 < R ∧
      ∀ (T : E.ambientPoints L) (hb : T.toMul.left (⊥ : PrimeSpectrum L) ∈ V),
        (∀ j, ‖ambientEval V T.toMul hb (f j)‖ ≤ B) →
        ∀ k : D × (Fin d → ℕ), ‖coeff k.1 T k.2‖ ≤ C * R ^ (∑ i, k.2 i) := by
    intro B hB
    obtain ⟨C,R,hC,hR,h⟩ := growth B hB
    exact ⟨C,R,hC,hR,fun T hb hf k => h T hb hf k.1 k.2⟩
  obtain ⟨r,C,hr,hrδ,hbound⟩ := n7_torsion_common_radius E e he i V hV f p L c δ hc hδ
    (fun k : D × (Fin d → ℕ) => ∑ i, k.2 i) (fun T k => ‖coeff k.1 T k.2‖) uniform
  have hsum := (Q484.Readout.geometricJet_summable d (q := (1/2 : ℝ))
    (by norm_num) (by norm_num)).mul_left C
  refine ⟨r,C,hr,hrδ,hsum,?_⟩
  intro T a n hpn ht hlow j x hx
  have hterm : ∀ m, ‖coeff j T m * ∏ i, x i ^ m i‖ ≤ C * (1/2 : ℝ) ^ (∑ i, m i) := by
    intro m
    rw [norm_mul, norm_prod]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)) (hbound T a n hpn ht hlow (j,m))
    rw [← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_le_prod₀ (fun i _ => norm_nonneg _)
      (fun i _ => by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hx i) _)
  exact ⟨hterm, Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm hsum⟩

end Q484.AddChange
