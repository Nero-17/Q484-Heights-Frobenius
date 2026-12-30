import Q484.Local.RegisterCost

namespace Q484.Local

theorem u7LetterMono : ∀ {F I V D W Y X : Type} [Field F] [NumberField F] {m₀ s₀ : ℕ} (y : ℝ)
    (raw : (Fin (m₀*s₀) × Bool) → ℤ → Matrix (I × D) (I × D) (MvPolynomial V F))
    (source : W → Y → X) (U : W → Matrix Y Y F) (row : I → X) (H : ℝ)
    (h : ∀ x, Q484.Local.jointEnvelope (K := F)
      (fun q => ∃ w i j, source w i = x ∧ U w i j = q) H)
    (read : ∀ i (u : Q484.Tensor.waveDomain m₀ s₀ y) k l d,
      (raw u.1.1 u.1.2 (i,k) (i,l)).coeff d ≠ 0 →
      ∃ w a b, source w a = row i ∧ U w a b = (raw u.1.1 u.1.2 (i,k) (i,l)).coeff d),
    let M := fun (u : Q484.Tensor.waveDomain m₀ s₀ y × (V →₀ ℕ)) (i : I) =>
      Matrix.of fun k l : D => (raw u.1.1.1 u.1.1.2 (i,k) (i,l)).coeff u.2
    ∀ i, Q484.Local.jointEnvelope (K := F)
      (fun z => (∃ w a b, source w a = row i ∧ U w a b = z) ∨
        (∃ u k l, M u i k l = z)) H ∧
      Q484.Local.jointEnvelope (K := F) (fun z => ∃ u k l, M u i k l = z) H := by
  intro F I V D W Y X _ _ m₀ s₀ y raw source U row H h read M i
  have includeRow : ∀ z : F, (∃ u k l, M u i k l = z) → z ≠ 0 →
      ∃ w a b, source w a = row i ∧ U w a b = z := by
    rintro _ ⟨⟨u,d⟩,k,l,rfl⟩ hn
    exact read i u k l d hn
  have both : jointEnvelope (K := F)
      (fun z => (∃ w a b, source w a = row i ∧ U w a b = z) ∨
        (∃ u k l, M u i k l = z)) H := by
    obtain ⟨f,a,hf,ha,hfin,hinf,hcost⟩ := h (row i)
    refine ⟨f,a,hf,ha,?_,?_,hcost⟩
    · intro v z hz
      by_cases hz0 : z = 0
      · simpa only [hz0, map_zero] using (Real.exp_pos (f v)).le
      exact hfin v z (hz.elim id (fun hm => includeRow z hm hz0))
    · intro v z hz
      by_cases hz0 : z = 0
      · simpa only [hz0, map_zero, norm_zero] using (Real.exp_pos (a v)).le
      exact hinf v z (hz.elim id (fun hm => includeRow z hm hz0))
  exact ⟨both, both.mono (fun _ hz => Or.inr hz) le_rfl⟩

end Q484.Local
