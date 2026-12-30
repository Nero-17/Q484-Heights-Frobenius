import EarlyN5CorrectionNorm69

namespace Q484.Compression
open scoped Matrix.Norms.L2Operator

theorem earlyN5FullCorrection75 {I K : Type} [Fintype I] [DecidableEq I] [Field K]
    {s U T P : ℕ} (σ : K →+* ℂ) (C : Fin s × Bool → Matrix I I K)
    (exactC : Fin s × Bool → Matrix I I ℂ) (hd : Fintype.card I ≤ 2^(U/2))
    (hsize : ∀ t j l, ‖exactC t j l‖ ≤ (2 : ℝ)^T)
    (hc : ∀ t j l, ‖σ (C t j l) - exactC t j l‖ ≤ 1 / (2 : ℝ)^(P+1)) :
    (∀ (i : Fin s) (b : Bool), ‖(C (i,b)).map σ‖ ≤ (2 : ℝ)^(U/2+(T+1))) ∧
    (∀ t, ‖(C t).map σ - exactC t‖ ≤ (Fintype.card I : ℝ) * (1 / (2 : ℝ)^(P+1))) := by
  have hε : 1 / (2 : ℝ)^(P+1) ≤ 1 :=
    (div_le_one (by positivity : (0 : ℝ) < 2^(P+1))).mpr (one_le_pow₀ (by norm_num))
  have he (i : Fin s) (b : Bool) (j l : I) : ‖σ (C (i,b) j l)‖ ≤ (2 : ℝ)^(T+1) := by
    have ht := norm_add_le (σ (C (i,b) j l) - exactC (i,b) j l) (exactC (i,b) j l)
    rw [sub_add_cancel] at ht
    refine ht.trans ((add_le_add ((hc (i,b) j l).trans hε) (hsize (i,b) j l)).trans ?_)
    rw [pow_succ]
    linarith [one_le_pow₀ (n := T) (by norm_num : (1 : ℝ) ≤ 2)]
  constructor
  · intro i b
    have h := (earlyN5CorrectionNorm69 σ (Function.Embedding.refl I)
      (fun j c => C (j,c)) ((2 : ℝ)^(T+1)) (by positivity) he).1 i b
    change ‖(C (i,b)).map σ‖ ≤ (Fintype.card I : ℝ) * (2 : ℝ)^(T+1) at h
    refine h.trans ?_
    rw [pow_add (2 : ℝ) (U/2) (T+1)]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact_mod_cast hd
  · rintro ⟨i,b⟩
    exact (earlyN5CorrectionNorm69 (RingHom.id ℂ) (Function.Embedding.refl I)
      (fun (j : Fin s) c => (C (j,c)).map σ - exactC (j,c))
      (1 / (2 : ℝ)^(P+1)) (by positivity) (fun j c => hc (j,c))).1 i b

end Q484.Compression
