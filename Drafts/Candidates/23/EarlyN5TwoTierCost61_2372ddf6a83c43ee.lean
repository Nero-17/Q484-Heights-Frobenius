import Mathlib

namespace Q484.Unnumbered20

theorem earlyN5TwoTierCost61 (s d₀ N k n m : ℕ) {Y : Type} [Fintype Y]
    (P R a B M loss : ℝ) (hp : 1 ≤ P) (hr : 2 ≤ R) (hm : 1 ≤ M) (hl : 0 ≤ loss)
    (budget : ∀ (p r b bound pathLoss : ℝ), 0 ≤ p → 2 ≤ r → 0 ≤ pathLoss →
      Real.sqrt ((2 : ℝ)^s) * (2^s * (d₀ : ℝ)) ≤ (2 : ℝ) ^ (p * r ^ b) →
      (Fintype.card Y : ℝ) * (N : ℝ)^k ≤ (2 : ℝ) ^ (p * r ^ b) →
      bound^2 ≤ (2 : ℝ) ^ (p * r ^ b) →
      pathLoss ≤ (2 : ℝ) ^ (p * r ^ b) →
      Real.sqrt ((2 : ℝ)^s) * (2^s * (d₀ : ℝ)) *
        ((Fintype.card Y : ℝ) * (N : ℝ)^k * bound^2) * pathLoss ≤
          (2 : ℝ) ^ (p * r ^ (b + 2))) :
    let pathLoss := (↑((2*n+1+1)^s : ℕ) : ℝ) * ((s : ℝ) * M^s * loss)
    let cost := Real.sqrt (↑(2^s : ℕ) : ℝ) * (Real.sqrt (↑((2^s*d₀)*(2^s*d₀) : ℕ) : ℝ) *
      (((Fintype.card Y : ℝ) * (N : ℝ)^k * B^2) * pathLoss))
    let fits := fun p : ℝ =>
      Real.sqrt ((2 : ℝ)^s) * (2^s * (d₀ : ℝ)) ≤ (2 : ℝ) ^ (p * R ^ a) ∧
      (Fintype.card Y : ℝ) * (N : ℝ)^k ≤ (2 : ℝ) ^ (p * R ^ a) ∧
      B^2 ≤ (2 : ℝ) ^ (p * R ^ a) ∧ pathLoss ≤ (2 : ℝ) ^ (p * R ^ a)
    (fits m → (m : ℝ) * R ^ (a + 2) + 2 ≤ P → cost ≤ (2 : ℝ) ^ (P - 2)) ∧
    (fits P → cost ≤ (2 : ℝ) ^ (P * R ^ (a + 2))) := by
  intro pathLoss cost fits
  have hm0 : 0 ≤ M := zero_le_one.trans hm
  have hn : 0 ≤ pathLoss := by unfold pathLoss; positivity
  have bound (p : ℝ) (h : 0 ≤ p) (hf : fits p) : cost ≤ (2 : ℝ) ^ (p * R ^ (a + 2)) := by
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hf
    refine le_trans ?_ (budget p R a B pathLoss h hr hn h₁ h₂ h₃ h₄)
    apply le_of_eq
    unfold cost
    push_cast
    rw [Real.sqrt_mul_self (by positivity : 0 ≤ (2 : ℝ)^s * d₀)]
    ring
  refine ⟨fun hf h => (bound m (by positivity) hf).trans ?_, bound P (zero_le_one.trans hp)⟩
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

end Q484.Unnumbered20
