import Q484.ReceivingFull.BadRank
import Q484.Local.CorrectionSize
namespace Q484.Local
open scoped Classical
set_option maxHeartbeats 2500000
theorem n9TwoWidthLiftInputs : open Q484.Local in
open scoped Classical in
∀ {F D G S : Type} [Field F] [Fintype D] [DecidableEq D] [Fintype G] [DecidableEq G]
    (K : S → Type) [∀ s, NormedField (K s)] [∀ s, IsUltrametricDist (K s)]
    (σ : ∀ s, F →+* K s) (π : S → Equiv.Perm (D × G))
    (A : Matrix (D × G) (D × G) F) (V₀ U₁ : Matrix (G × D) (G × D) F)
    (d₀ d₁ c : ℕ)
    (hv : (1 - V₀).rank * d₀ ≤ 2 * c * Fintype.card (G × D))
    (hu : (1 - U₁).rank * d₁ ≤ 2 * c * Fintype.card (G × D))
    (bad : S → Finset (D × G))
    (original sample cut old : ∀ s, Matrix (D × G) (D × G) (K s))
    (hrows : ∀ s i, i ∉ bad s → ∀ j, σ s (A i j) = original s i j)
    (H P : ℝ) (hH : 0 ≤ H) (hP : 0 ≤ P),
    let V := V₀.submatrix Prod.swap Prod.swap
    let U := U₁.submatrix Prod.swap Prod.swap
    let new := fun s => (waveShear (π s) U).map (σ s)
    let Z := fun s => (A * V).map (σ s)
    ∀ (heq : ∀ s, sample s * new s = cut s * old s)
      (hz : ∀ s i j, ‖Z s i j‖ ≤ (2:ℝ)^H)
      (hc : ∀ s i j, ‖(cut s * old s) i j‖ ≤ (2:ℝ)^H)
      (ht : ∀ s i j, ‖(original s - sample s) i j‖ ≤ (2:ℝ)^(-40 * P)),
      (∀ s, (A.map (σ s) - original s).rank ≤ (bad s).card) ∧
      (1 - V).rank * min d₀ d₁ ≤ 2 * c * Fintype.card (D × G) ∧
      (1 - U).rank * min d₀ d₁ ≤ 2 * c * Fintype.card (D × G) ∧
      ∀ s i j, ‖(Z s - original s + sample s * (1 - new s)) i j‖ ≤ (2:ℝ)^H := by
  classical
  intro F D G S _ _ _ _ _ K _ _ σ π A V₀ U₁ d₀ d₁ c hv hu bad original sample cut old
  intro hrows H P hH hP V U new Z heq hz hc ht
  have swap (X : Matrix (G × D) (G × D) F) (d : ℕ) (hd : min d₀ d₁ ≤ d)
      (hr : (1 - X).rank * d ≤ 2 * c * Fintype.card (G × D)) :
      (1 - X.submatrix Prod.swap Prod.swap).rank * min d₀ d₁ ≤
        2 * c * Fintype.card (D × G) := by
    have h : 1 - X.submatrix Prod.swap Prod.swap = (1 - X).submatrix Prod.swap Prod.swap := by
      ext i j
      have hs : i.swap = j.swap ↔ i = j := (Equiv.prodComm D G).injective.eq_iff
      simp [Matrix.one_apply, hs]
    rw [h, Fintype.card_congr (Equiv.prodComm D G)]
    exact (Nat.mul_le_mul (Matrix.rank_submatrix_le _ _ _) hd).trans hr
  refine ⟨fun s => Q484.ReceivingFull.bad_rows (σ s) A (original s) (bad s) (hrows s),
    swap V₀ d₀ (min_le_left _ _) hv,swap U₁ d₁ (min_le_right _ _) hu,?_⟩
  intro s
  have hs : (2:ℝ)^(-40*P) ≤ (2:ℝ)^H :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  exact correction_size (fun _ _ => IsUltrametricDist.norm_add_le_max _ _)
    (Z s) (original s) (sample s) (new s) _ (hz s)
    (by rw [heq s]; exact hc s) (fun i j => (ht s i j).trans hs)
end Q484.Local
