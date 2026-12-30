import Mathlib

namespace Q484.Tensor
open scoped NumberField

theorem ft15RawCoeffFromRingLift :
∀ {S I J F K : Type} [Fintype J] [Field F] [NumberField F] [NormedField K] [CharZero K]
    (w : List S) (Q : S → I → I → MvPolynomial J F) (ρ : F →+* K)
    (d k L₁ N T c D : ℕ) (coeffBits : ℝ),
    (∀ a : 𝓞 F, ‖ρ (algebraMap (𝓞 F) F a)‖ ≤ 1) →
    (∀ n : ℕ, 0 < n → ‖(n : K)‖⁻¹ ≤ (n : ℝ)) →
    0 < N → 0 < c → (c : ℝ) ≤ (2 : ℝ)^coeffBits →
    (∀ s ∈ w, ∀ i j, (Q s i j).totalDegree ≤ D) →
    (∀ s ∈ w, ∀ i j, ∃ R : MvPolynomial J (𝓞 F),
      MvPolynomial.map (algebraMap (𝓞 F) F) R =
        MvPolynomial.C ((N ^ (d * k * L₁) * T.factorial * c : ℕ) : F) * Q s i j) →
    (∀ s ∈ w, ∀ i j, ∀ b ∈ (Q s i j).support, (∑ a, b a) ≤ D) ∧
    (∀ s ∈ w, ∀ i j, ∀ b ∈ (Q s i j).support,
      ‖ρ ((Q s i j).coeff b)‖ ≤ (N : ℝ) ^ (d * k * L₁) * (T.factorial : ℝ) * (2 : ℝ)^coeffBits) := by
  classical
  intro S I J F K _ _ _ _ _ w Q ρ d k L₁ N T c D coeffBits
    hint hinv hN hc hbits hdeg hclear
  constructor
  · intro s hs i j b hb
    have hsum : (∑ a, b a) = b.sum (fun _ e => e) := by
      unfold Finsupp.sum
      symm
      exact Finset.sum_subset (Finset.subset_univ _) (fun a _ ha =>
        not_ne_iff.mp (mt Finsupp.mem_support_iff.mpr ha))
    rw [hsum]
    exact (MvPolynomial.le_totalDegree hb).trans (hdeg s hs i j)
  · intro s hs i j b _hb
    obtain ⟨R, hR⟩ := hclear s hs i j
    let n : ℕ := N ^ (d * k * L₁) * T.factorial * c
    have hn : 0 < n := by
      unfold n
      exact Nat.mul_pos (Nat.mul_pos (pow_pos hN _) (Nat.factorial_pos T)) hc
    have hcoeff := congrArg (fun p : MvPolynomial J F => p.coeff b) hR
    rw [MvPolynomial.coeff_map, MvPolynomial.coeff_C_mul] at hcoeff
    have hmul : ‖(n : K)‖ * ‖ρ ((Q s i j).coeff b)‖ ≤ 1 := by
      have h := hint (R.coeff b)
      rw [hcoeff, map_mul, map_natCast, norm_mul] at h
      exact h
    have hnK : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    calc
      ‖ρ ((Q s i j).coeff b)‖ = ‖(n : K)‖⁻¹ * (‖(n : K)‖ * ‖ρ ((Q s i j).coeff b)‖) :=
        (inv_mul_cancel_left₀ (norm_ne_zero_iff.mpr hnK) _).symm
      _ ≤ ‖(n : K)‖⁻¹ * 1 := mul_le_mul_of_nonneg_left hmul (by positivity)
      _ ≤ (n : ℝ) := by rw [mul_one]; exact hinv n hn
      _ = (N : ℝ) ^ (d * k * L₁) * (T.factorial : ℝ) * (c : ℝ) := by
        simp only [n, Nat.cast_mul, Nat.cast_pow]
      _ ≤ _ := mul_le_mul_of_nonneg_left hbits (by positivity)

end Q484.Tensor
