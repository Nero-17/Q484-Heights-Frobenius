import EarlyN5EndpointLoss59

namespace Q484.Unnumbered20

theorem earlyN5FixedReadout97 {E I : Type} [Fintype E] [Fintype I]
    (b s d₀ n k height bits : ℕ) (P R a M loss : ℝ)
    (hp : 0 ≤ P) (hr : 2 ≤ R) (hm : 1 ≤ M) (hl : 0 ≤ loss)
    (he : Fintype.card E = 2^(b*s) * d₀) :
    let length := max 1 (k*(3*2^k))
    let factor := ((b*s : ℕ) : ℝ)*(2*M^length)^(b*s)*(2*((length : ℝ)*M^length*loss))
    let count := (↑((2*n+1+1)^(b*s) : ℕ) : ℝ)
    let amplitude := (2 : ℝ)^height + 2 / 2^bits
    let outputs := Real.sqrt (↑(2^(b*s) * (Fintype.card E * Fintype.card E) : ℕ) : ℝ)
    outputs ≤ (2 : ℝ)^(P * R ^ a) →
    (Fintype.card E : ℝ) * Fintype.card I ≤ (2 : ℝ)^(P * R ^ a) →
    amplitude^2 ≤ (2 : ℝ)^(P * R ^ a) →
    count * factor ≤ (2 : ℝ)^(P * R ^ a) →
    ∀ error : ℝ, 0 ≤ error →
      outputs * (count * ((Fintype.card E : ℝ) * Fintype.card I * amplitude^2 *
        (factor * error))) ≤ (2 : ℝ)^(P * R ^ (a+2)) * error := by
  intro length factor count amplitude outputs hout hdim hend hpaths error herr
  have ho : outputs = Real.sqrt ((2 : ℝ)^(b*s)) * (2^(b*s) * (d₀ : ℝ)) := by
    dsimp only [outputs]
    push_cast
    rw [Real.sqrt_mul (by positivity : (0:ℝ) ≤ 2^(b*s)), Real.sqrt_mul_self (by positivity : (0:ℝ) ≤ Fintype.card E)]
    simp only [he, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hm0 : 0 ≤ M := by linarith
  have hf : 0 ≤ count * factor := by
    dsimp only [count, factor]
    positivity
  have h := earlyN5EndpointLoss59 (b*s) d₀ (Fintype.card I) 1 (Y := E)
    P R a amplitude (count * factor) hp hr hf (ho ▸ hout)
    (by simpa only [pow_one] using hdim) hend hpaths
  rw [← ho] at h
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right h herr)
  ring

end Q484.Unnumbered20
