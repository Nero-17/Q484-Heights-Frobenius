import N7TorsionCommonRadius
import Q484.Local.TowerDerivative
import Q484.Mixed.ExpRadius

open Q484.AddBounds Q484.Readout
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph Q484.Local
open Q484.Projection.ProjectiveChart
open scoped CategoryTheory.MonObj
namespace Q484.AddChange
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 3600000
set_option backward.isDefEq.respectTransparency false

noncomputable def atlasN7DividedCoeff {K D : Type} [Field K] {A : AbelianVariety K}
    (E : VectorExtension A) (V : E.total.left.Opens) (f : D → Γ(E.total.left,V))
    {d : ℕ} (der : Fin d → Derivation K Γ(E.total.left,V) Γ(E.total.left,V))
    {L : Type} [NormedField L] [Algebra K L] (T : E.ambientPoints L)
    (k : Σ m : Fin d → ℕ, (Fin (∑ i, m i) → Fin d) × D) : ℝ := by
  classical
  exact if hb : T.toMul.left (⊥ : PrimeSpectrum L) ∈ V then
    ‖ambientEval V T.toMul hb (wordDeriv (fun i => der i) k.2.1 (f k.2.2)) /
      (∏ i, ((k.1 i).factorial : L))‖ else 0

theorem atlasN7DividedCommonRadius {K I D : Type} [Field K] [NumberField K]
    [Fintype I] [Fintype D] {A : AbelianVariety K} (E : VectorExtension A)
    (e : A.variety.left ⟶ space I K) [IsClosedImmersion e]
    (he : e ≫ projection I K = A.variety.hom)
    (i : I) (V : E.total.left.Opens) (hV : E.projection.left ⁻¹ᵁ (e ⁻¹ᵁ U K i) ≤ V)
    (f : D → Γ(E.total.left,V)) (gen : Function.Surjective (MvPolynomial.aeval (R := K) f))
    {d : ℕ} (der : Fin d → Derivation K Γ(E.total.left,V) Γ(E.total.left,V))
    (p : ℕ) [Fact p.Prime] (L : Type) [NormedField L] [NormedAlgebra ℚ_[p] L]
    [Algebra K L] [CharZero L] [IsUltrametricDist L]
    (hsmall : ‖(p : L)‖ < 1) (ρ : ℝ) (hr : 0 < ρ) (hr1 : ρ ≤ 1)
    (hrp : ρ ^ (p - 1) ≤ ‖(p : L)‖)
    (c δ : ℝ) (hc : 0 < c) (hδ : 0 < δ) :
    ∃ r C : ℝ, 0 < r ∧ r < δ ∧ ∀ (T : E.ambientPoints L)
      (a : MaxChart e (E.project _ T)) (n : ℕ), ¬ p ∣ n → n • T = 0 →
      c ≤ ‖a.coord i‖ → ∀ k, atlasN7DividedCoeff E V f der T k *
        r ^ (∑ j, k.1 j) ≤ C * (1 / 2 : ℝ) ^ (∑ j, k.1 j) := by
  refine n7_torsion_common_radius E e he i V hV f p L c δ hc hδ
    (fun k : Σ m : Fin d → ℕ, (Fin (∑ j, m j) → Fin d) × D => ∑ j, k.1 j)
    (atlasN7DividedCoeff E V f der) ?_
  intro B hB
  have hp : p.Prime := Fact.out
  letI : NontriviallyNormedField L := NontriviallyNormedField.ofNormNeOne
    ⟨(p : L), Nat.cast_ne_zero.mpr hp.ne_zero, hsmall.ne⟩
  obtain ⟨M,hM,bound⟩ := Q484.Local.generatedWordBound (L := L) f B hB gen der
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one hM
  refine ⟨B,M / ρ,hB.le,div_pos hMpos hr,?_⟩
  intro T hb hf k
  have fac : ρ ^ (∑ j, k.1 j) ≤ ‖∏ j, ((k.1 j).factorial : L)‖ := by
    rw [norm_prod, ← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_le_prod₀ (fun j _ => pow_nonneg hr.le (k.1 j))
      (fun j _ => Q484.Mixed.factorial_norm_ge_pow hp hsmall hr.le hr1 hrp (k.1 j))
  have pos := pow_pos hr (∑ j, k.1 j)
  unfold atlasN7DividedCoeff
  rw [dif_pos hb, norm_div, div_pow, ← mul_div_assoc]
  exact (div_le_div_of_nonneg_right
    (bound (ambientEval V T.toMul hb) hf _ k.2.1 k.2.2) (pos.le.trans fac)).trans
      (div_le_div_of_nonneg_left (by positivity) pos fac)

#print axioms atlasN7DividedCommonRadius
end Q484.AddChange
