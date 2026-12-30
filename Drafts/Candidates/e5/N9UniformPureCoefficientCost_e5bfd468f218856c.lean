import Q484.PositiveSection.ZeroQEnvelope
import Q484.Local.ReceiveRatio
namespace Q484.Local
theorem n9UniformPureCoefficientCost : (open NumberField IsDedekindDomain Q484.Division Q484.Local Q484.PositiveSection MvPolynomial in
∀ {K F L U I : Type} [Field K] [NumberField K] [Field F] [NumberField F] [Algebra K F]
    [NormedField L] [Algebra K L]
    (p : ℕ) [Fact p.Prime] (place : Ideal (𝓞 K)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(p : ℤ)})]
    (σ : ↥(primesOverFinset place (𝓞 F)) → (F →ₐ[K] L))
    (hs : ∀ w a, ‖σ w a‖ = ‖algebraMap F (receiveField F p place w) a‖)
    (q : U → MvPolynomial I F) (bits : U → ℕ) (bitsMax d J N : ℕ)
    (root : F) (hr : root ^ 2 = -1) (hb : ∀ u, bits u ≤ bitsMax)
    (hden : ∀ u k, ∃ a c : ℤ, (2:F)^(bits u) * (q u).coeff k = (a:F) + (c:F) * root)
    (hdeg : ∀ u, (q u).totalDegree ≤ d) (hn : ¬p ∣ N)
    (H δ : ℝ) (hd : 0 < δ) (hd1 : δ ≤ 1),
    let m := ((bitsMax:ℝ) * Real.log 2 + d * Real.log (max 1 H) + J * Real.log (1/δ)) / Real.log 2
    0 ≤ m ∧
    (∀ w (a : ℕ), ‖σ w ((a : F)/N)‖ ≤ 1) ∧
    (∀ w u k, ‖σ w ((q u).coeff k)‖ ≤ (2:ℝ)^bitsMax) ∧
    ∀ u, (2:ℝ)^bitsMax * (max 1 H) ^ (q u).totalDegree / δ ^ J ≤ (2:ℝ)^m) := by
  intro K F L U I _ _ _ _ _ _ _ p _ place _ _ σ hs q bits bitsMax d J N root hr hb hden hdeg hn H δ hd hd1 m
  have htwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hmax : 1 ≤ max 1 H := le_max_left _ _
  have hpos : 0 < max 1 H := zero_lt_one.trans_le hmax
  have hlog := Real.log_nonneg hmax
  have hratio := Real.log_nonneg ((one_le_div hd).mpr hd1)
  refine ⟨?_, ?_, Q484.PositiveSection.zeroQReceiving p place σ hs q bits bitsMax root hr hb hden, ?_⟩
  · unfold m
    positivity
  · intro w a
    rw [hs]
    exact Q484.Local.receiveRatio F p place w a N hn
  · intro u
    refine (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hmax (hdeg u)) (by positivity : (0:ℝ) ≤ 2 ^ bitsMax))
      (pow_nonneg hd.le J)).trans ?_
    apply le_of_eq
    rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2)]
    conv_lhs => rw [← Real.exp_log (by positivity : (0:ℝ) < 2 ^ bitsMax * (max 1 H) ^ d / δ ^ J)]
    congr 1
    rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow]
    unfold m
    rw [mul_div_cancel₀ _ htwo.ne', one_div, Real.log_inv]
    ring
end Q484.Local
