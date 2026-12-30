import Q484.Corners.PhysicalCoupling
namespace Q484.Corners
open Q484.Smooth Q484.Compression Q484.Readout Q484.Tensor
open scoped Classical
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

theorem earlyN5CouplingLetter51 {σ : Type} [Fintype σ] [DecidableEq σ] {n₀ : ℕ}
    {Ξ X D κ W Λ₀ W₀ : Type} {k m J d₀ N : ℕ} {full : Finset σ} {q : Fin n₀ → ℕ}
    [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
    [Fintype κ] [DecidableEq κ] [Fintype W] [DecidableEq W] [NeZero N]
    [Fintype Λ₀] [DecidableEq Λ₀] [Fintype W₀] [DecidableEq W₀]
    [∀ i, NeZero (N * q i)] (u : GlobalInputs Ξ X D κ W k m J d₀ N full q)
    (b : (Λ₀ × W₀) ≃ ((↥full → u.Λ) × W))
    (l : Ξ) (s : Finset (Fin k)) (hl : u.letter l = .inr s) :
    letI := u.finΛ
    letI := u.decΛ
    let e := reorderEquiv (RetainedBox full m J) (Fin k → Fin N) b
    let v := fun w a => atomPhase full (gridLabelA full u.v₀) (gridLabelB full u.B₀)
      (u.Δ w a) (u.proper w a) (u.scalar w a)
    let z := fun p : Λ₀ × W₀ × (Fin k → Fin N) =>
      let y := b (p.1,p.2.1)
      (∑ a, (u.x l s p.2.2 y.2 a : ℂ) • v y.2 a) y.1
    let Y := RetainedBox full m J × Λ₀ × W₀ × (Fin k → Fin N)
    let B := Matrix.blockDiagonal (fun p => retainedMatrix full m J (polyMul
        (phaseCoupling (J + full.card * (m-1)) (fun j => Complex.exp (z p).1 * expWeight j)
          (phaseLinear (z p).2))))
    ∀ (V : Matrix X Y ℂ) (A : Matrix Y X ℂ) (L D M : Matrix Y Y ℂ) (R : ℕ),
    u.C.submatrix id e = V * L → u.R.submatrix e id = D * A →
    ∀ (bad : Finset Y) (L₁ d Tpartial : ℕ) (scale : ℝ),
      0 < J → 1 ≤ scale → scale ≤ (R : ℝ) →
      R^18 * (k * L₁ * d * Tpartial) ≤ J →
      J * bad.card ≤ (k * L₁ * d * Tpartial) * Fintype.card Y →
      Function.support (M - L * B * D).row ⊆ bad →
      ∀ {I : Type} [Fintype I] (axis : I ≃ X) (P Q : Matrix I I ℂ),
        P.reindex axis axis = V * M * A → Q.reindex axis axis = u.U₀ l →
        ((P - Q).rank : ℝ) ≤ (1 / scale^18) * (Fintype.card I : ℝ) := by
  letI := u.finΛ
  letI := u.decΛ
  intro e v z Y B V A L D M R hL hD bad L₁ d Tpartial scale hJ hs hr budget layers support I instI axis P Q hP hQ
  have hb : R^18 * bad.card ≤ Fintype.card Y := by
    apply Nat.le_of_mul_le_mul_left _ hJ
    calc
      J * (R^18 * bad.card) = R^18 * (J * bad.card) := by ac_rfl
      _ ≤ R^18 * ((k * L₁ * d * Tpartial) * Fintype.card Y) := Nat.mul_le_mul_left _ layers
      _ ≤ J * Fintype.card Y := by
        rw [← mul_assoc]
        exact Nat.mul_le_mul_right _ budget
  have he := (Nat.mul_le_mul_left (R^18)
    (Matrix.rank_le_card_of_support_subset (M - L * B * D) bad support)).trans hb
  have hx := physicalCoupling_rank u b l s hl V A L D M R hL hD he
  have eq : (P - Q).reindex axis axis = V * M * A - u.U₀ l := by
    rw [← hP, ← hQ]
    rfl
  rw [← eq, Matrix.rank_reindex, ← Fintype.card_congr axis] at hx
  have hc := (Nat.cast_le (α := ℝ)).mpr hx
  rw [Nat.cast_mul, Nat.cast_pow] at hc
  have pos : 0 < scale := lt_of_lt_of_le zero_lt_one hs
  rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity), mul_comm]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ pos.le hr 18) (by positivity)).trans hc

end Q484.Corners
