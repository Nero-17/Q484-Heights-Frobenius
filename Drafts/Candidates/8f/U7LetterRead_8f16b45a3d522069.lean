import Q484.Arch.GridEvaluation
import Q484.Arch.ShiftedJet
import Q484.HeightGrid.JetTail
import Q484.Local.RegisterCost

namespace Q484.Local

theorem u7LetterRead : ∀ {L X Y W V : Type} [Field L] [NumberField L] [DecidableEq X]
    {d m₀ s₀ : ℕ} (y : ℝ) (S : Finset (Fin d → ℕ)) (idx : Y ≃ X × ↥S)
    (U : W → Matrix Y Y L) (a : W → X → (Fin d → ℕ) → L)
    (hu : ∀ w, U w = Q484.Arch.shiftedJet S idx 1 (a w))
    (layer : (Fin (m₀*s₀) × Bool) → ℤ → X → (Fin d → ℕ) → ℕ → MvPolynomial V L)
    (cut : ℕ) (H : ℝ)
    (h : ∀ x, Q484.Local.jointEnvelope (K := L)
      (fun q => ∃ w i j, (idx i).1 = x ∧ U w i j = q) H)
    (matchLayer : ∀ (u : Q484.Tensor.waveDomain m₀ s₀ y) x (k r : ↥S) (t : V →₀ ℕ),
      r.val ≤ k.val →
      let b := ∑ j ∈ Finset.range (cut + 1),
        (layer u.1.1 u.1.2 x (k.val - r.val) j).coeff t
      b ≠ 0 → ∃ w, a w x (k.val - r.val) = b),
    let raw := fun q z => Q484.Arch.polyGridJet S
      (fun x k => Q484.HeightGrid.jetCut (layer q z x k) cut)
    (∀ x (u : Q484.Tensor.waveDomain m₀ s₀ y) (k r : ↥S) (t : V →₀ ℕ),
      let b := (raw u.1.1 u.1.2 (x,k) (x,r)).coeff t
      b ≠ 0 → ∃ w, (idx (idx.symm (x,k))).1 = x ∧
        U w (idx.symm (x,k)) (idx.symm (x,r)) = b) ∧
    ∀ x, Q484.Local.jointEnvelope (K := L)
      (fun z => ∃ u : Q484.Tensor.waveDomain m₀ s₀ y, ∃ k r t,
        (raw u.1.1 u.1.2 (x,k) (x,r)).coeff t = z) H := by
  classical
  intro L X Y W V _ _ _ d m₀ s₀ y S idx U a hu layer cut H h matchLayer raw
  have read (x : X) (u : Q484.Tensor.waveDomain m₀ s₀ y) (k r : ↥S) (t : V →₀ ℕ)
      (hne : (raw u.1.1 u.1.2 (x,k) (x,r)).coeff t ≠ 0) :
      ∃ w, (idx (idx.symm (x,k))).1 = x ∧
        U w (idx.symm (x,k)) (idx.symm (x,r)) =
          (raw u.1.1 u.1.2 (x,k) (x,r)).coeff t := by
    by_cases hr : r.val ≤ k.val
    · have he : (raw u.1.1 u.1.2 (x,k) (x,r)).coeff t =
          ∑ j ∈ Finset.range (cut + 1),
            (layer u.1.1 u.1.2 x (k.val - r.val) j).coeff t := by
        simp [raw, Q484.Arch.polyGridJet, hr, Q484.HeightGrid.jetCut, MvPolynomial.coeff_sum]
      rw [he] at hne ⊢
      obtain ⟨w, hw⟩ := matchLayer u x k r t hr hne
      refine ⟨w, by simp, ?_⟩
      simpa [hu, Q484.Arch.shiftedJet, hr] using hw
    · simp [raw, Q484.Arch.polyGridJet, hr] at hne
  refine ⟨read, ?_⟩
  intro x
  obtain ⟨f,b,hf,hb,hfin,hinf,hcost⟩ := h x
  refine ⟨f,b,hf,hb,?_,?_,hcost⟩
  · rintro v z ⟨u,k,r,t,rfl⟩
    by_cases hz : (raw u.1.1 u.1.2 (x,k) (x,r)).coeff t = 0
    · rw [hz, map_zero]
      exact (Real.exp_pos _).le
    obtain ⟨w,hs,hw⟩ := read x u k r t hz
    exact hfin v _ ⟨w,idx.symm (x,k),idx.symm (x,r),hs,hw⟩
  · rintro v z ⟨u,k,r,t,rfl⟩
    by_cases hz : (raw u.1.1 u.1.2 (x,k) (x,r)).coeff t = 0
    · rw [hz, map_zero, norm_zero]
      exact (Real.exp_pos _).le
    obtain ⟨w,hs,hw⟩ := read x u k r t hz
    exact hinf v _ ⟨w,idx.symm (x,k),idx.symm (x,r),hs,hw⟩

end Q484.Local
