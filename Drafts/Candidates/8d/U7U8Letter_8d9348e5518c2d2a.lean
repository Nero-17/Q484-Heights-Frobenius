import Q484.Local.RegisterCost
import U7JointBits

namespace Q484.Local
open NumberField
open scoped NumberField
set_option maxHeartbeats 1800000

theorem u7U8Letter : ∀ {F I V D W Y X : Type} [Field F] [NumberField F] {m₀ s₀ : ℕ}
    (y : ℝ)
    (raw : (Fin (m₀*s₀) × Bool) → ℤ → Matrix (I × D) (I × D) (MvPolynomial V F))
    (source : W → Y → X) (U : W → Matrix Y Y F) (row : I → X)
    (H : ℝ) (hh : 0 ≤ H)
    (h : ∀ x, Q484.Local.jointEnvelope (K := F)
      (fun q => ∃ w i j, source w i = x ∧ U w i j = q) H)
    (read : ∀ i (u : Q484.Tensor.waveDomain m₀ s₀ y) k l d,
      ∃ w a b, source w a = row i ∧
        U w a b = (raw u.1.1 u.1.2 (i,k) (i,l)).coeff d)
    (keep : I → Prop) [DecidablePred keep],
    let M := fun w : Q484.Tensor.waveDomain m₀ s₀ y × (V →₀ ℕ) =>
      fun i : I => Matrix.of fun k l : D =>
        if keep i then (raw w.1.1.1 w.1.1.2 (i,k) (i,l)).coeff w.2 else 0
    0 ≤ H / Real.log 2 ∧
    (∀ i, Q484.Local.jointEnvelope (K := F)
      (fun z => ∃ u : Q484.Tensor.waveDomain m₀ s₀ y, ∃ k l d,
        (raw u.1.1 u.1.2 (i,k) (i,l)).coeff d = z) H) ∧
    (∀ i, Q484.Local.groupRankHeight (F := F)
      (fun z => ∃ u : Q484.Tensor.waveDomain m₀ s₀ y, ∃ k l d,
        (raw u.1.1 u.1.2 (i,k) (i,l)).coeff d = z) (H / Real.log 2)) ∧
    (∀ w i, ¬ keep i → M w i = 0) ∧
    (∀ i, Q484.Local.groupRankHeight (F := F)
      (fun z => ∃ w k l, M w i k l = z) (H / Real.log 2)) := by
  intro F I V D W Y X _ _ m₀ s₀ y raw source U row H hh h read keep dec M
  have hrow := registerRowsOfLetterFamily y raw source U row H h read
  have discard : ∀ w i, ¬ keep i → M w i = 0 := by
    intro w i hi
    ext k l
    simp [M, hi]
  refine ⟨div_nonneg hh (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le,
    hrow, fun i => u7JointBits _ H (hrow i), discard, ?_⟩
  intro i
  apply u7JointBits _ H
  by_cases hi : keep i
  · refine (hrow i).mono ?_ le_rfl
    rintro _ ⟨w,k,l,rfl⟩
    exact ⟨w.1,k,l,w.2,by simp [M,hi]⟩
  · obtain ⟨f,a,hf,ha,_,_,hc⟩ := hrow i
    refine ⟨f,a,hf,ha,?_,?_,hc⟩
    · rintro v _ ⟨w,k,l,rfl⟩
      rw [discard w i hi, Matrix.zero_apply, map_zero]
      exact (Real.exp_pos _).le
    · rintro v _ ⟨w,k,l,rfl⟩
      rw [discard w i hi, Matrix.zero_apply, map_zero, norm_zero]
      exact (Real.exp_pos _).le

end Q484.Local
