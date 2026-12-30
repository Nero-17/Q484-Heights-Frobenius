import Q484.SignedFull.RegisterMono

theorem Q484.TraceNext.n4PhysicalSameCRegister :
open Q484.Criterion Q484.Smooth in
∀ {M U C : ℕ} (hm : 1 ≤ M)
  (cap : ∀ budget : ℝ, budget ≤ (2 : ℝ)^(M ^ (max 2 12 : ℕ)) →
    budget + 2 / (2 : ℝ)^(2^U : ℕ) ≤ (2 : ℝ)^(M^C) ∧ budget ≤ (2 : ℝ)^(2^U : ℕ))
  {H ci b N s ca width : ℕ} {tol : ℝ}
  {sample : Matrix (sliceWords b s × sliceEndpoint H b N s) (sliceEndpoint H b N s) ℂ},
  RegisterModel (Fin H) (Fin ci) H b N s ca (M^11) width ((2:ℝ)^((M:ℝ)^12))
    ((2:ℝ)^((M:ℝ)^12)) tol sample →
  RegisterModel (Fin H) (Fin ci) H b N s ca (2^U) width ((2:ℝ)^(M^C))
    ((2:ℝ)^(M^12 : ℕ)) tol sample := by
  intro M U C hm cap H ci b N s ca width tol sample reg
  have hpow : (2 : ℝ)^((M : ℝ)^12) = (2 : ℝ)^(M^12 : ℕ) := by
    rw [← Real.rpow_natCast (2 : ℝ) (M^12), Nat.cast_pow]
  rw [hpow] at reg
  obtain ⟨hs, hd⟩ := cap ((2 : ℝ)^(M^12 : ℕ)) (by norm_num)
  have hdigits : M^12 ≤ (2^U : ℕ) :=
    (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp hd
  have hcap : (2 : ℝ)^(M^12 : ℕ) ≤ (2 : ℝ)^(M^C) :=
    (le_add_of_nonneg_right (by positivity : (0 : ℝ) ≤ 2 / (2 : ℝ)^(2^U : ℕ))).trans hs
  exact reg.mono ((Nat.pow_le_pow_right hm (by decide : 11 ≤ 12)).trans hdigits)
    hcap le_rfl le_rfl
