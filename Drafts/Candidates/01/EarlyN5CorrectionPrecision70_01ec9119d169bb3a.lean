import EarlyN5CorrectionNorm69

namespace Q484.Compression
open scoped Matrix.Norms.L2Operator

theorem earlyN5CorrectionPrecision70 {K F : Type} [Field K] {k N s U M bits : ℕ}
    (σ : K →+* ℂ) (f : (Fin k → Fin N) ↪ F)
    (C : Fin s → Bool → Matrix F F K) (exactC : Fin s → Bool → Matrix F F ℂ)
    (hbits : 1 ≤ bits) (hsize : N^k ≤ 2^U)
    (hentry : ∀ i b j l, ‖exactC i b (f j) (f l)‖ ≤ (2 : ℝ)^M)
    (hround : ∀ i b j l, ‖σ (C i b (f j) (f l)) - exactC i b (f j) (f l)‖ ≤
      2 / (2 : ℝ)^bits) :
    let correction := fun i b => ((C i b).map σ).submatrix f f
    (∀ i b, ‖correction i b‖ ≤ (2 : ℝ)^(U+(M+1))) ∧
    (∀ i b, ‖correction i b - (exactC i b).submatrix f f‖ ≤
      (N : ℝ)^k * (2 / (2 : ℝ)^bits)) := by
  intro correction
  have hp : (2 : ℝ) ≤ 2^bits := by
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hbits
  have hr : 2 / (2 : ℝ)^bits ≤ 1 :=
    (div_le_one (by positivity : (0 : ℝ) < 2^bits)).mpr hp
  have he : ∀ i b j l, ‖σ (C i b (f j) (f l))‖ ≤ (2 : ℝ)^(M+1) := by
    intro i b j l
    have ht := norm_add_le (σ (C i b (f j) (f l)) - exactC i b (f j) (f l))
      (exactC i b (f j) (f l))
    rw [sub_add_cancel] at ht
    refine ht.trans ((add_le_add ((hround i b j l).trans hr) (hentry i b j l)).trans ?_)
    rw [pow_succ]
    linarith [one_le_pow₀ (n := M) (by norm_num : (1 : ℝ) ≤ 2)]
  constructor
  · intro i b
    refine ((earlyN5CorrectionNorm69 σ f C ((2 : ℝ)^(M+1)) (by positivity) he).1 i b).trans ?_
    rw [pow_add (2 : ℝ) U (M+1)]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have hn : Fintype.card (Fin k → Fin N) ≤ 2^U := by simpa using hsize
    exact_mod_cast hn
  · intro i b
    let delta := fun i b => (C i b).map σ - exactC i b
    have hd : ∀ i b j l, ‖(RingHom.id ℂ) (delta i b (f j) (f l))‖ ≤
        2 / (2 : ℝ)^bits := hround
    have h := (earlyN5CorrectionNorm69 (RingHom.id ℂ) f delta
      (2 / (2 : ℝ)^bits) (by positivity) hd).1 i b
    change ‖correction i b - (exactC i b).submatrix f f‖ ≤
      (Fintype.card (Fin k → Fin N) : ℝ) * (2 / (2 : ℝ)^bits) at h
    simpa using h

end Q484.Compression
