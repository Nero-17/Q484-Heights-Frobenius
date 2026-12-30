import U10FullTaylorDiscPrice
import U10FullTaylorInitialPrice
import U10FullTaylorMixedPrice

open Q484.Scales Q484.Local Q484.ReceivingFull MvPolynomial Filter
set_option maxHeartbeats 1800000
theorem Q484.ReceivingFull.u10FullTaylorRoundPrice :
open Q484.Scales Q484.Local MvPolynomial Filter in
∀ {m D : ℕ → ℕ} (paper : PaperScale m D) {α : ℝ}, 0 < α →
  ∀ (H Nmax : ℝ) (d : ℕ), 1 ≤ H → 1 ≤ Nmax →
  ∀ᶠ r in atTop,
    let bound := (m r : ℝ) * smoothR (m r) ^ (d+3)
    let scale := precision α (m r) (D r)
    ∀ {F I V U Place : Type} [Field F] [NumberField F]
      (τ : F →+* ℂ) (im : F), τ im = Complex.I →
      ∀ (bits : ℕ) (q : U → MvPolynomial I F), (bits : ℝ) ≤ bound →
      (∀ u, ((q u).totalDegree : ℝ) ≤ bound) →
      (∀ u e, ∃ l c : ℤ, (2:F)^bits * (q u).coeff e = (l:F) + (c:F)*im) →
      ∀ (S : Finset Place) (M N : Place → ℝ) (δ B : ℝ), 0 ≤ B → B < δ →
      (∀ v ∈ S, 0 ≤ M v ∧ δ * (M v * 3 + 1) ≤ 1 ∧ 1 ≤ N v ∧ N v ≤ Nmax) →
      ∀ v ∈ S, ∀ {L : Type} [NormedField L] [CharZero L] [IsUltrametricDist L]
        [Fact (Nat.Prime 3)] [NormedAlgebra ℚ_[3] L]
        (φ : F →+* L) (e : I → V) (w : V → ℝ), (∀ i, w (e i) ≤ H) →
        ∀ u, let s := (2:ℝ)^bits * H^(q u).totalDegree
        ChartBound (K := L) (X : V → MvPolynomial V L) w
          (MvPolynomial.map φ (MvPolynomial.rename e (q u))) s ∧
        ∀ k : ℕ, k ≤ jetOrder (m r) → ∀ n : ℕ, ∀ a : ℝ, 0 ≤ a →
          a * (1 / (M v * 3 + 1))^n ≤ s * (N v * 3)^k →
          B < 1 / (M v * 3 + 1) ∧ a * δ^n ≤ (2:ℝ)^scale := by
  intro m D paper α ha H Nmax d hH hN
  have hn : 0 < Nmax := lt_of_lt_of_le zero_lt_one hN
  have hd : 1 / (Nmax * 3) ≤ (1:ℝ) := by
    apply (div_le_iff₀ (by positivity : 0 < Nmax * 3)).mpr
    linarith
  filter_upwards [u10FullTaylorDiscPrice paper ha H (1 / (Nmax * 3))
    ((d+3 : ℕ) : ℝ) (by positivity) hd] with r hp
  intro bound scale F I V U Place _ _ τ im him bits q hb hdeg hden S M N δ B hB hδ hMN
    v hv L _ _ _ _ _ φ e w hw u s
  have hi : im ^ 2 = -1 := by
    apply τ.injective
    rw [map_pow, him, Complex.I_sq, map_neg, map_one]
  refine ⟨u10FullTaylorInitialPrice 3 φ (fun _ : Unit => q u) (fun _ => bits)
    bits (q u).totalDegree im hi (fun _ => le_rfl) (fun _ => le_rfl)
    (fun _ => hden u) e w H hH hw (), ?_⟩
  have hb' : (bits : ℝ) ≤ (m r : ℝ) * smoothR (m r) ^ ((d+3 : ℕ) : ℝ) := by
    rw [Real.rpow_natCast]
    exact hb
  have hd' : ((q u).totalDegree : ℝ) ≤ (m r : ℝ) * smoothR (m r) ^ ((d+3 : ℕ) : ℝ) := by
    rw [Real.rpow_natCast]
    exact hdeg u
  have hh : 0 < H := lt_of_lt_of_le zero_lt_one hH
  exact u10FullTaylorMixedPrice S M N δ B Nmax scale bits (q u).totalDegree
    (jetOrder (m r)) H hB hδ hN hMN (hp bits (q u).totalDegree hb' hd')
    v hv s (by unfold s; positivity) (by rw [max_eq_right hH]; exact le_rfl)
