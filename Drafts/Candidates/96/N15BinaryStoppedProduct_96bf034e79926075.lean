import Q484.QuantFull.StoppedGraphBudget
import N15BinaryGapAny
import N15BinaryReceiverProduct
open Q484.QuantTheta Q484.Quant Q484.Main Q484.Tensor Q484.Division Q484.Mixed Q484.Scales Q484.Readout Q484.OneEquation Q484.ChartPhysical Q484.FourierCut Q484.Arch Q484.TraceNext Q484.Stopping NumberField IsDedekindDomain Filter Q484.CompareFull Q484.OnePlaceFull Q484.TraceComplex Q484.ExtensionsFull Q484.TraceFull Q484.HeightGrid Q484.Upper Q484.Criterion Q484.Spectral Q484.Smooth Real Q484.Perimeter Asymptotics Q484.Corners Q484.Compression Q484.General Q484.MovingCompare Q484.Local Q484.PositiveSection
open scoped Matrix Classical NumberField

set_option maxHeartbeats 30000000
set_option maxRecDepth 16384
set_option synthInstance.maxSize 8192
set_option backward.isDefEq.respectTransparency false
theorem Q484.QuantTheta.n15BinaryStoppedProduct :
open Q484.QuantTheta Q484.Quant Q484.Main Q484.Tensor Q484.Division Q484.Mixed Q484.Scales Q484.Readout Q484.OneEquation Q484.ChartPhysical Q484.FourierCut Q484.Arch Q484.TraceNext Q484.Stopping NumberField IsDedekindDomain Filter Q484.CompareFull Q484.OnePlaceFull Q484.TraceComplex Q484.ExtensionsFull Q484.TraceFull Q484.HeightGrid Q484.Upper Q484.Criterion Q484.Spectral Q484.Smooth Real Q484.Perimeter Asymptotics Q484.Corners Q484.Compression Q484.General Q484.MovingCompare Q484.Local Q484.PositiveSection in
open scoped Matrix Classical NumberField in
∀ {I T Cp : Type} [Fintype I] [Fintype T] [DecidableEq I] [DecidableEq T] [Nonempty (I ⊕ T)]
  [NormedField Cp] [CharZero Cp] [IsUltrametricDist Cp] {r t : ℕ} {E : ℝ} {x₀ : (I ⊕ T) → Cp}
  (seq : QuantitativeInput r t E x₀) (M stage q : ℕ → ℕ) (j : ℕ) (A C₁ β L₀ : ℝ)
  (τ : ℂ) (U : Matrix (I ⊕ T) (I ⊕ T) ℂ) (v : I ⊕ T → ℂ) (hτ : τ ≠ 0) (hu : U.det ≠ 0)
  (hs : seq.SmallValue) (hr : 0 < r) (hA : 1 ≤ A) {b₁ : ℕ} (hb₁ : 1 ≤ b₁)
  (hc₁ : 0 < C₁) (hC : ScaleBound b₁ t C₁) (p : ℕ) (stop : Stopped seq A C₁ τ U v p stage q M)
    (B : Type) [Field B] [NumberField B] [Algebra B ℂ]
    {d : ℕ} (hk : 2 ≤ Fintype.card (I ⊕ T) * r) (hdim : 0 < d) [Fact p.Prime]
    (e : ℕ) (z u T₁ C accuracy : ℝ)
    (ιe : Fin d ≃ Letter (I ⊕ T))
    (v₀ : Ideal (𝓞 B)) [v₀.IsMaximal] [v₀.LiesOver (Ideal.span {(p : ℤ)})]
    (W : Finset ℕ) (L' : ℕ → Type) [∀ n, Field (L' n)] [∀ n, NumberField (L' n)]
    [∀ n, Algebra B (L' n)] [∀ n, FiniteDimensional B (L' n)]
    (point : ∀ n v, (I ⊕ T) → receiveField (L' n) p v₀ v)
    (lift : ∀ n v, receiveField (L' n) p v₀ v →+* Cp)
    (isom : ∀ n v x, ‖lift n v x‖ = ‖x‖) (hp : ∀ n v i, lift n v (point n v i) = x₀ i)
    (hdisc : ∀ᶠ n in atTop, (Module.finrank ℚ (L' n):ℝ) + Q484.Division.rootDiscr (L' n) ≤
      divisionBoundConstant B W * ((M n ^ (Fintype.card (I ⊕ T) * r) : ℕ):ℝ)^(e+1))
    (ball : ∀ (F : Type) [Field F] [NumberField F], Q484.Local.complexBallApproximation F),
    let k := Fintype.card (I ⊕ T) * r
    let y := fun n => seq.powerStage A n (stage n)
    let D := fun n => ⌈y n ^ ((⌊Real.log 2 * y n ^ β / Real.log (y n)⌋₊ : ℝ) / L₀)⌉₊
    ∀ (scale : PaperScale M D),
    ∃ power : ℕ, ∀ (E₀ K₀ C₀ b cGrid : ℝ), 43 ≤ b → b+5 ≤ z →
    ∀ᶠ n in atTop, stage n = j → coeffHeight (seq.f n) ≤ (M n:ℝ) →
    ∀ [IsScalarTower ℚ B (L' n)] [NeZero (M n ^ k)]
      (g : (L' n ≃ₐ[B] L' n) → (Matrix (Fin d) (Fin d) (ZMod (M n ^ k)))ˣ),
      let F := powerForms k τ U v C₁ (seq.powerStage A n (t-1)) (seq.powerStage A n) j
      let stable := ∀ w : (I ⊕ T) → ℂ, ∀ l ∈ equationSpace ℂ F, tensorShear k w l ∈ equationSpace ℂ F
      let src := CommonSource (k:=k) (d:=d) (m:=M n) (F:=L' n) B seq.θ (D n) K₀ C₀
        (u-1) T₁ C g ((periodDiagonal τ U * jetMatrix v).submatrix ιe ιe)ᵀ
      (src → stable) →
      (stable → MovingPoly seq B M (fun i => (D i:ℝ)) d p (k*(e+1)+1) power ιe E₀ z K₀ C₀ accuracy 3 b cGrid k u T₁ 1 C n
        (integerTest seq B ιe τ U v A C₁ j n (M n) 3)) →
      (src → stable ∧ ProductDivisionAt seq B M D d p ιe E₀ z K₀ C₀ accuracy b cGrid u T₁ C n (L' n) v₀ (point n) τ U v) ∧
      PairedProduct seq B M D d p ιe E₀ z K₀ C₀ accuracy b cGrid u T₁ C n (L' n) v₀ (point n) τ U v g := by
  intro I T Cp _ _ _ _ _ _ _ _ r t E x₀ seq M stage q j A C₁ β L₀ τ U v hτ hu
  intro hs hr hA b₁ hb₁ hc₁ hC p stop B _ _ _ d hk hdim _ e z u T₁ C accuracy ιe v₀ _ _
  intro W L' _ _ _ _ point lift isom hp hdisc ball k y D scale
  obtain ⟨power,product⟩ := Q484.QuantTheta.n15BinaryReceiverProduct seq M y β L₀ scale d hk hdim
    B ιe τ U hτ hu (k*(e+1)+1) p v₀
  refine ⟨power,?_⟩
  intro E₀ K₀ C₀ b cGrid hb hzb
  have receive := Q484.Quant.n15BinaryGapAny seq M stage j A C₁ β L₀ τ U v hτ hu B p hk hdim
    e z u T₁ C accuracy ιe v₀ W L' point lift isom hp hdisc ball scale power E₀ K₀ C₀ b cGrid hb hzb
  filter_upwards [product b cGrid hb, receive, movingFieldBound B W k e scale.m_top,
    hdisc, stoppedGraphBudget hs hr hA hb₁ hc₁ hC hτ hu stop ιe] with n prod recv field disc budget
  intro hstage hheight _ _ g F stable src hstable poly
  refine prod hheight E₀ z K₀ C₀ accuracy u T₁ C v (L' n) (point n) g
    (field _ disc) (ball _) stable ?_
  intro model
  have st := hstable model
  rw [hstage] at budget
  exact ⟨st,recv hstage (poly st) (budget st (fun g => g))⟩
