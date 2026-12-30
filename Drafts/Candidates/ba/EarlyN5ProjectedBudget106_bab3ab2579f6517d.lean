import EarlyN5ProjectedColumn105
namespace Q484.CompareFull
open Q484.Smooth Q484.Stopping Q484.Compression Q484.Corners
open scoped Classical
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192

theorem earlyN5ProjectedBudget106
    {k d m slots J N : ℕ} [NeZero N] {β G K Y : Type}
    [Field K] [CharZero K] [Fintype β] [DecidableEq β]
    [Group G] [Fintype G] [DecidableEq G] [Fintype Y] [DecidableEq Y]
    (e : Fin slots ≃ Fin k × β × Fin d) (pick : Fin k → β × Fin d)
    (z : Fin k → ℤ) (hz : ∀ a, (z a).natAbs ≤ m)
    (τ : K →+* ℂ) (χ : Fin k × β → G → G →* Kˣ)
    (q : Fin k × β → G → Fin d → ZMod N) (hq : ∀ r, Function.Bijective (q r))
    (hχ : ∀ r, Function.Injective (χ r))
    (hqmul : ∀ r a b, q r (a*b) = q r a + q r b)
    (hχmul : ∀ r a b, χ r (a*b) = χ r a * χ r b)
    (M D : Fin k → Matrix (Fin d) (Fin d) ℂ) (hDM : ∀ a, D a * M a = 1)
    (r : Fin k × β) (ix : JetIndex d J × G ≃ Y) (Z₀ proj : Matrix Y Y K)
    (L₀ E : Matrix (JetIndex d J × G) (JetIndex d J × G) ℂ)
    (hleft : (Z₀.submatrix ix ix).map τ = frequencyIdeal τ χ q hq (fun a => M a.1) J r
      (activeFrequency (m := m) e pick z r) + L₀ + E)
    (bad : ℕ) (ε : ℝ) (hrank : L₀.rank ≤ bad) (he : ∀ i j, ‖E i j‖ ≤ ε) :
    let U := simplexSampleU τ (χ r) J (M r.1) (q r)
    let V := simplexSampleD τ (χ r) J (D r.1) (q r)
    let L := L₀ - ((Z₀ * (1-proj)).submatrix ix ix).map τ
    let left := Z₀.submatrix ix ix * proj.submatrix ix ix
    let b := activeShift (activeEmbedding e pick) z
    L.rank ≤ bad + (1-proj).rank ∧
    (V * L * U).rank ≤ bad + (1-proj).rank ∧
    (∀ i j, ‖E i j‖ ≤ ε) ∧
    left.map τ = frequencyIdeal τ χ q hq (fun a => M a.1) J r
      (activeFrequency (m := m) e pick z r) + L + E ∧
    ∀ (w : Fin k × β → JetIndex d J) (x : Fin slots → Fin N), x ∉ crossingRows N (-b) →
      let f := jetBoxEquiv q hq e J (w,x) r
      let g := jetBoxEquiv q hq e J (w,shiftLetters N (-b) x) r
      ∀ i, (V * (left.map τ - E) * U) i f =
        (1 : Matrix (JetIndex d J × G) (JetIndex d J × G) ℂ) i g + (V * L * U) i f := by
  intro U V L left b
  have h := earlyN5ProjectedColumn105 e pick z hz τ χ q hq hχ hqmul hχmul M D hDM r ix Z₀ proj L₀ E hleft
  have hl : L.rank ≤ bad + (1-proj).rank := by
    unfold L
    rw [sub_eq_add_neg]
    refine (Q484.Tensor.rankSumBound _ _).trans (Nat.add_le_add hrank ?_)
    have hm := Q484.General.mapped_difference_rank τ (0 : Matrix (JetIndex d J × G) (JetIndex d J × G) K)
      ((Z₀ * (1-proj)).submatrix ix ix)
    have hz' : (0 : Matrix (JetIndex d J × G) (JetIndex d J × G) K).map τ = 0 := by
      ext i j
      simp
    have hneg : -((Z₀ * (1-proj)).submatrix ix ix) = ((-Z₀) * (1-proj)).submatrix ix ix := by
      rw [neg_mul]
      rfl
    rw [hz', zero_sub, zero_sub, hneg] at hm
    exact hm.trans ((Matrix.rank_submatrix_le _ _ _).trans (Matrix.rank_mul_le_right _ _))
  exact ⟨hl, (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_mul_le_right _ _).trans hl), he, h.2⟩
end Q484.CompareFull
