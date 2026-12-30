import Q484.Tensor.RoundStation
import Mathlib.Analysis.InnerProductSpace.PiL2

namespace Q484.Tensor
open Q484.Smooth
open scoped NumberField

theorem recovery104AdjointStation {F Z I J W U : Type} [Field F] [NumberField F]
    [Fintype I] [DecidableEq I] [Fintype J]
    (σ : F →+* ℂ) (ii : F) (hi : σ ii = Complex.I)
    (bits : ℕ) (s : Z → Finset W) (w : Z → W → ℂ)
    (correction : Z → Matrix I I ℂ)
    (basis : ∀ z, Module.Basis J ℂ (LinearMap.range (correction z).mulVecLin))
    (orth : ∀ z, Orthonormal ℂ (fun j =>
      (WithLp.toLp 2 ((basis z j).val) : EuclideanSpace ℂ I)))
    (bound : ℝ) (hc : ∀ z x y, ‖correction z x y‖ ≤ bound) :
    let L := fun z => Matrix.of (fun x j => (basis z j).val x)
    let R := fun z => (L z).conjTranspose * correction z
    let D := Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 F)}
    let e := 2 / (2 : ℝ)^bits
    ∃ (v : Z → W → F) (A : Z → Matrix I J F) (B : Z → Matrix J I F),
      (∀ z k, k ∈ s z → IdealClears D (v z k)) ∧
      (∀ z i j, IdealClears D (A z i j)) ∧
      (∀ z i j, IdealClears D (B z i j)) ∧
      (∀ z k, ‖w z k - σ (v z k)‖ ≤ e) ∧
      (∀ z i j, ‖L z i j - σ (A z i j)‖ ≤ e) ∧
      (∀ z i j, ‖R z i j - σ (B z i j)‖ ≤ e) ∧
      (∀ z (τ : F →+* ℂ), ((A z * B z).map τ).rank ≤ (correction z).rank) ∧
      (∀ z (letters : W → List U) (T : U → Matrix I I F) (E : W → Matrix I I F) i j,
        ‖weightedWords (s z) (w z) (L z * R z) letters
          (fun u => (T u).map σ) (fun k => (E k).map σ) i j -
          σ (weightedWords (s z) (v z) (A z * B z) letters T E i j)‖ ≤
          Fintype.card J * (1 * e + e * ((Fintype.card I : ℝ) * bound + e)) +
          ∑ k ∈ s z, e * ‖(((letters k).map (fun u => (T u).map σ)).prod *
            (E k).map σ) i j‖) := by
  intro L R D e
  have hl (z : Z) (x : I) (j : J) : ‖L z x j‖ ≤ 1 := by
    exact (PiLp.norm_apply_le (p := 2)
      (WithLp.toLp 2 ((basis z j).val) : EuclideanSpace ℂ I) x).trans_eq ((orth z).1 j)
  have hr (z : Z) (j : J) (y : I) : ‖R z j y‖ ≤ (Fintype.card I : ℝ) * bound := by
    change ‖((L z).conjTranspose * correction z) j y‖ ≤ _
    rw [Matrix.mul_apply]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _x : I, bound := by
        apply Finset.sum_le_sum
        intro x _
        rw [norm_mul, Matrix.conjTranspose_apply, norm_star]
        exact (mul_le_mul_of_nonneg_right (hl z x j) (norm_nonneg _)).trans
          (by simpa only [one_mul] using hc z x y)
      _ = _ := by simp
  obtain ⟨v, A, B, hv, ha, hb, hw, hA, hB, hRank, hWord⟩ :=
    roundStation (U := U) σ ii hi bits s w L R hl hr
  refine ⟨v, A, B, hv, ha, hb, hw, hA, hB, ?_, hWord⟩
  intro z τ
  exact (hRank z τ).trans_eq (Module.finrank_eq_card_basis (basis z)).symm

end Q484.Tensor
