import Mathlib

namespace Q484.Quant
open MvPolynomial

theorem ft15AffineDen {ι S K : Type} [Fintype ι] [Field K] [CharZero K]
    (τ : K) (U : S → Matrix ι ι K) (c₀ : ℕ) (hc : 0 < c₀)
    (hτ : ∃ a : ℤ, (a : K) = (c₀ : K) * τ)
    (hU : ∀ σ i j, ∃ a : ℤ, (a : K) = (c₀ : K) * U σ i j) :
    let entry : S → (Unit ⊕ (ι ⊕ (ι × ι))) → MvPolynomial ι K :=
      fun σ => Sum.elim (fun _ => C τ) (Sum.elim
        (fun i => ∑ j, C (-U σ i j) * X j)
        (fun ij => C (U σ ij.1 ij.2)))
    0 < c₀ ∧ ∃ integralEntry : S → (Unit ⊕ (ι ⊕ (ι × ι))) → MvPolynomial ι ℤ,
      ∀ σ, (∀ j, (entry σ j).totalDegree ≤ 1) ∧
        ∀ j, MvPolynomial.map (Int.castRingHom K) (integralEntry σ j) =
          C (c₀ : K) * entry σ j := by
  classical
  have castInt (z : ℤ) : Int.castRingHom K z = (z : K) := rfl
  intro entry
  obtain ⟨a, ha⟩ := hτ
  choose V hV using hU
  refine ⟨hc, fun σ => Sum.elim (fun _ => C a) (Sum.elim
    (fun i => ∑ j, C (-V σ i j) * X j)
    (fun ij => C (V σ ij.1 ij.2))), ?_⟩
  intro σ
  constructor
  · rintro (_ | (i | ij))
    · simp [entry]
    · change (∑ j, C (-U σ i j) * X j : MvPolynomial ι K).totalDegree ≤ 1
      refine (totalDegree_finsetSum _ _).trans (Finset.sup_le ?_)
      intro j _
      exact (totalDegree_mul _ _).trans (by simp)
    · simp [entry]
  · rintro (_ | (i | ij))
    · change MvPolynomial.map (Int.castRingHom K) (C a) = C (c₀ : K) * C τ
      rw [MvPolynomial.map_C, castInt, ha, map_mul]
    · change MvPolynomial.map (Int.castRingHom K) (∑ j, C (-V σ i j) * X j) =
        C (c₀ : K) * ∑ j, C (-U σ i j) * X j
      rw [map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro j _
      rw [map_mul, MvPolynomial.map_C, MvPolynomial.map_X, castInt,
        Int.cast_neg, hV, ← mul_neg, map_mul, mul_assoc]
    · change MvPolynomial.map (Int.castRingHom K) (C (V σ ij.1 ij.2)) =
        C (c₀ : K) * C (U σ ij.1 ij.2)
      rw [MvPolynomial.map_C, castInt, hV, map_mul]

end Q484.Quant
