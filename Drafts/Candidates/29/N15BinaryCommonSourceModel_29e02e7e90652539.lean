import Q484.QuantFull.CommonSource

namespace Q484.Quant
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
set_option synthInstance.maxSize 8192
set_option backward.isDefEq.respectTransparency false

open Filter Q484.QuantTheta

theorem n15BinaryCommonSourceModel :
open Q484.QuantTheta Q484.CompareFull Q484.Main Q484.Quant Q484.Scales Q484.Readout Q484.Tensor Q484.Upper Q484.Mixed Filter in
open scoped Classical Matrix in
∀ {ι : Type} [Fintype ι] [DecidableEq ι] {k d : ℕ}
    (e : Fin d ≃ Letter ι) {τ : ℂ} {U : Matrix ι ι ℂ}
    (hτ : τ ≠ 0) (hu : U.det ≠ 0) (v : ι → ℂ)
    {M : ℕ → ℕ} {y : ℕ → ℝ} {β lam : ℝ}
    (scale : PaperScale M (fun i => ⌈y i ^ ((⌊Real.log 2 * y i ^ β / Real.log (y i)⌋₊ : ℝ) / lam)⌉₊)),
    ∀ᶠ i in atTop,
    let D := ⌈y i ^ ((⌊Real.log 2 * y i ^ β / Real.log (y i)⌋₊ : ℝ) / lam)⌉₊
    ∀ [NeZero (M i ^ k)] {L F : Type} [Field L] [NumberField L] [Field F] [NumberField F]
      [Algebra L F] [IsScalarTower ℚ L F]
      (imag : L), imag ^ 2 = -1 → ∀ {θ K₀ C₀ u T C : ℝ} (E : ℝ) (e₁ : ℕ)
      (g : (F ≃ₐ[L] F) → (Matrix (Fin d) (Fin d) (ZMod (M i^k)))ˣ),
      (Module.finrank ℚ F : ℝ) + Q484.Division.rootDiscr F ≤ (M i : ℝ)^e₁ →
      Q484.Local.complexBallApproximation F →
      CommonSource (k:=k) (d:=d) (m:=M i) (F:=F) L θ D K₀ C₀ (u-1) T C g
        ((periodDiagonal τ U * jetMatrix v).submatrix e e)ᵀ →
      ModelAt L F k d (M i) ((D:ℝ)^((1+θ)/2)) e₁ 1 1 E K₀ C₀ (u-1) T 1 C ⊥ g
        (periodVector τ U v ∘ e) := by
  intro ι _ _ k d e τ U hτ hu v M y β lam scale
  filter_upwards [scale.m_top.eventually (commonSource_orbit k e hτ hu v)] with i hsource
  intro D nz L F _ _ _ _ _ _ imag himag θ K₀ C₀ u T C E e₁ g hfield fw data
  have model := hsource (L := L) (F := F) imag himag data
  exact sourceModel (E := E) (D := (D : ℝ)) (Nat.cast_nonneg _) hfield fw model

end Q484.Quant
