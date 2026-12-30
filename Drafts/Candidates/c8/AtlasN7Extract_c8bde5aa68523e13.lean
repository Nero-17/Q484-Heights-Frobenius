import N7TorsionCommonRadius
import Q484.Local.TowerDerivative
import Q484.Mixed.ExpRadius
import Q484.Readout.AlgebraicJet

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Readout
open scoped CategoryTheory.MonObj
namespace Q484.AddChange
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 3600000
set_option backward.isDefEq.respectTransparency false

noncomputable def atlasN7WordCoeff {K D : Type} [Field K] {A : AbelianVariety K}
    (E : VectorExtension A) (V : E.total.left.Opens) (f : D → Γ(E.total.left,V))
    {d : ℕ} (der : Fin d → Derivation K Γ(E.total.left,V) Γ(E.total.left,V))
    (j : D) {L : Type} [NormedField L] [Algebra K L] (T : E.ambientPoints L)
    (m : Fin d → ℕ) : L := by
  classical
  exact if hb : T.toMul.left (⊥ : PrimeSpectrum L) ∈ V then
    algebraicJet (fun i => der i) (ambientEval V T.toMul hb) (f j) m else 0

theorem atlasN7WordGrowth {K D : Type} [Field K] [Fintype D] {A : AbelianVariety K}
    (E : VectorExtension A) (V : E.total.left.Opens) (f : D → Γ(E.total.left,V))
    (gen : Function.Surjective (MvPolynomial.aeval (R := K) f))
    {d : ℕ} (der : Fin d → Derivation K Γ(E.total.left,V) Γ(E.total.left,V))
    (p : ℕ) [hp : Fact p.Prime] (L : Type) [NormedField L] [NormedAlgebra ℚ_[p] L]
    [Algebra K L] [CharZero L] [IsUltrametricDist L] :
    ∀ B : ℝ, 0 < B → ∃ C R : ℝ, 0 ≤ C ∧ 0 < R ∧
      ∀ (T : E.ambientPoints L) (hb : T.toMul.left (⊥ : PrimeSpectrum L) ∈ V),
        (∀ j, ‖ambientEval V T.toMul hb (f j)‖ ≤ B) →
        ∀ (j : D) (m : Fin d → ℕ), ‖atlasN7WordCoeff E V f der j T m‖ ≤
          C * R ^ (∑ i, m i) := by
  intro B hB
  have hs : ‖(p : L)‖ < 1 := by
    rw [← map_natCast (algebraMap ℚ_[p] L) p, norm_algebraMap']
    exact Padic.norm_p_lt_one
  have hr : 0 < ‖(p : L)‖ := norm_pos_iff.mpr (Nat.cast_ne_zero.mpr hp.out.ne_zero)
  have hrp : ‖(p : L)‖ ^ (p - 1) ≤ ‖(p : L)‖ := by
    simpa only [pow_one] using pow_le_pow_of_le_one hr.le hs.le
      (show 1 ≤ p - 1 from Nat.sub_pos_of_lt hp.out.one_lt)
  letI : NontriviallyNormedField L := NontriviallyNormedField.ofNormNeOne
    ⟨(p : L), Nat.cast_ne_zero.mpr hp.out.ne_zero, hs.ne⟩
  obtain ⟨M,hM,bound⟩ := Q484.Local.generatedWordBound (L := L) f B hB gen der
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one hM
  refine ⟨B,M / ‖(p : L)‖,hB.le,div_pos hMpos hr,?_⟩
  intro T hb hf j m
  have fac := Q484.Mixed.factorial_norm_ge_pow hp.out hs hr.le hs.le hrp (∑ i, m i)
  have pos := pow_pos hr (∑ i, m i)
  unfold atlasN7WordCoeff
  rw [dif_pos hb]
  unfold algebraicJet wordCoefficient
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
  intro w _
  split
  · rw [norm_div, div_pow, ← mul_div_assoc]
    exact (div_le_div_of_nonneg_right
      (bound (ambientEval V T.toMul hb) hf _ w j) (pos.le.trans fac)).trans
        (div_le_div_of_nonneg_left (by positivity) pos fac)
  · rw [norm_zero]
    positivity

#print axioms atlasN7WordGrowth
end Q484.AddChange
