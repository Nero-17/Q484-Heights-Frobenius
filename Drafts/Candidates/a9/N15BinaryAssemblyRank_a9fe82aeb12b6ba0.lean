import Q484.Scales.CoordinateActualRank
import Q484.Scales.CoordinateError
import Q484.Smooth.SliceDimension
open Q484.Upper Q484.Scales Q484.Smooth Filter

set_option maxHeartbeats 2200000 in
theorem Q484.Quant.n15BinaryAssemblyRank :
open Q484.Upper Q484.Scales Q484.Smooth Filter in
∀ {m D : ℕ → ℕ} (h : PaperScale m D) {k : ℕ} (hk : 0 < k)
    {a : ℝ} (ha : 0 < a) (C : ℝ),
    ∀ᶠ i in atTop,
    let U := auxU k (m i)
    let N := (m i)^k
    let s := gridS k (m i)
    let x := gridY (m i)
    let W := (m i : ℝ) * smoothR (m i) ^ (C+1)
    let Q := precision a (m i) (D i)
    ∀ {H n : ℕ} {X F Y : Type} [Fintype X] [Fintype F] [DecidableEq F]
      [Fintype Y] [DecidableEq Y]
      (e : X ≃ Fin H × Y) (f : (Fin n → Fin N) ↪ F)
      {A : Matrix Y F ℂ} {B : Matrix F Y ℂ}, B*A = 1 →
      0 < H → 0 < n → Fintype.card X ≤ 2^(U/2) →
      let d := (Fintype.card X : ℝ)
      let ρ := d / smoothR (m i)^10
      let r := coordinateRank H n N s x ρ
      (∀ t : Fin (n*s) × Bool, H * ((8*(1/x)*N+4*(2:ℝ)^(waveBit t)) *
        (N:ℝ)^(n-1)) + (waveIndices x).card * ρ ≤ r) ∧
      r ≤ 2^U ∧ (r:ℝ) ≤ d/(2*(U:ℝ)^500) ∧
      H * N^n ≤ Fintype.card X ∧
      2^(n*s) * Fintype.card (sliceData H n N s) ≤ 2^(U/2) ∧
      Fintype.card (sliceData H n N s) ≤ 2^U ∧
      ∀ (l : ℕ) (α : ℝ), 1 ≤ U → (U:ℝ) ≤ W → l ≤ U →
        α ≤ (2:ℝ)^(-2*Q) →
        α ≤ (2:ℝ)^(-Q - selectionLoss U W - (((U/2:ℕ):ℝ)+1+W)*(l:ℝ)) := by
  intro m D h k hk a ha C
  filter_upwards [h.coordinate_actual_rank hk, h.coordinate_error k ha C] with i hr he
  intro U N s x W Q H n X F Y _ _ _ _ _ e f A B hba hH hn hX d ρ r
  obtain ⟨hrank,hrd,_,hratio⟩ := hr e f hba hH hn hX
  have hf : Fintype.card F ≤ Fintype.card Y := by
    have hh := (Matrix.rank_mul_le_left B A).trans B.rank_le_card_width
    simpa [hba] using hh
  have hne : N^n ≤ Fintype.card Y := by
    simpa [Fintype.card_fun] using (Fintype.card_le_of_embedding f).trans hf
  have hc : H * N^n ≤ Fintype.card X := by
    rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_fin]
    exact Nat.mul_le_mul_left H hne
  have hs : 2^(n*s) * Fintype.card (sliceData H n N s) ≤ 2^(U/2) := by
    refine le_trans ?_ (hc.trans hX)
    simp only [sliceData, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    rw [Nat.mul_comm n s, pow_mul, mul_left_comm, ← mul_pow]
    exact Nat.mul_le_mul_left H (Nat.pow_le_pow_left (Nat.mul_div_le N (2^s)) n)
  refine ⟨hrank,hrd,hratio,hc,hs,?_,?_⟩
  · exact (Nat.le_mul_of_pos_left _ (by positivity : 0 < 2^(n*s))).trans
      (hs.trans (Nat.pow_le_pow_right (by decide) (Nat.div_le_self U 2)))
  · intro l α hu hw hl hα
    exact (he 0 l α 0 hu hw (by simpa using (Nat.cast_nonneg (α := ℝ) U).trans hw)
      hl hα (by positivity)).1
