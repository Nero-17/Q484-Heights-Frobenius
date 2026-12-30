import Q484.QuantFull.PhysicalAtProof
import Q484.QuantFull.ProductAt
import Q484.QuantFull.PairedProduct
namespace Q484.QuantTheta
set_option maxHeartbeats 30000000
set_option maxRecDepth 16384
set_option synthInstance.maxSize 8192
set_option backward.isDefEq.respectTransparency false
theorem n15BinaryReceiverProduct :
open Q484.QuantTheta Q484.Quant Q484.Main Q484.Tensor Q484.Division Q484.Mixed Q484.Scales Q484.Readout Q484.OneEquation Q484.ChartPhysical Q484.FourierCut Q484.Arch Q484.TraceNext Q484.Stopping NumberField IsDedekindDomain Filter Q484.CompareFull Q484.OnePlaceFull Q484.TraceComplex Q484.ExtensionsFull Q484.TraceFull Q484.HeightGrid Q484.Upper Q484.Criterion Q484.Spectral Q484.Smooth Real Q484.Perimeter Asymptotics Q484.Corners Q484.Compression Q484.General Q484.MovingCompare Q484.Local Q484.PositiveSection in
open scoped Matrix Classical NumberField in
∀ {I T Cp : Type} [Fintype I] [Fintype T] [DecidableEq I] [DecidableEq T] [Nonempty (I ⊕ T)]
  [NormedField Cp] [CharZero Cp] [IsUltrametricDist Cp] {r t : ℕ} {E : ℝ} {x₀ : (I ⊕ T) → Cp}
  (seq : QuantitativeInput r t E x₀) (M : ℕ → ℕ) (y : ℕ → ℝ) (β lam : ℝ),
  let D := fun n => ⌈y n ^ ((⌊Real.log 2 * y n ^ β / Real.log (y n)⌋₊ : ℝ) / lam)⌉₊
  let k := Fintype.card (I ⊕ T) * r
  ∀ (scale : PaperScale M D) (d : ℕ) (hk : 2 ≤ k) (hdim : 0 < d)
    (L : Type) [Field L] [NumberField L] [Algebra L ℂ] (ιe : Fin d ≃ Letter (I ⊕ T))
    (τ : ℂ) (U : Matrix (I ⊕ T) (I ⊕ T) ℂ) (hτ : τ ≠ 0) (hU : U.det ≠ 0)
    (e p : ℕ) [Fact p.Prime] (v₀ : Ideal (𝓞 L)) [v₀.IsMaximal] [v₀.LiesOver (Ideal.span {(p : ℤ)})],
  ∃ power : ℕ, ∀ b cGrid : ℝ, 43 ≤ b → ∀ᶠ i in atTop,
    coeffHeight (seq.f i) ≤ (M i:ℝ) →
    ∀ (E₀ z K₀ C₀ accuracy u T₁ C : ℝ) (v : I ⊕ T → ℂ)
      (F : Type) [Field F] [NumberField F] [Algebra L F] [FiniteDimensional L F]
      [IsScalarTower ℚ L F] [NeZero (M i ^ k)]
      (point : ∀ w, (I ⊕ T) → receiveField F p v₀ w)
      (g : (F ≃ₐ[L] F) → (Matrix (Fin d) (Fin d) (ZMod (M i ^ k)))ˣ),
      (Module.finrank ℚ F : ℝ) + Q484.Division.rootDiscr F ≤ (M i:ℝ)^e →
      Q484.Local.complexBallApproximation F →
      ∀ stable : Prop,
      let src := CommonSource (k:=k) (d:=d) (m:=M i) (F:=F) L seq.θ (D i) K₀ C₀
        (u-1) T₁ C g ((periodDiagonal τ U * jetMatrix v).submatrix ιe ιe)ᵀ
      (src → stable ∧ AnyReceive seq L M D d p power ιe E₀ z K₀ C₀ accuracy 3 b cGrid u T₁ C i F v₀ point τ U v) →
      (src → stable ∧ ProductDivisionAt seq L M D d p ιe E₀ z K₀ C₀ accuracy b cGrid u T₁ C i F v₀ point τ U v) ∧
      PairedProduct seq L M D d p ιe E₀ z K₀ C₀ accuracy b cGrid u T₁ C i F v₀ point τ U v g := by
  intro I T Cp _ _ _ _ _ _ _ _ r t E x₀ seq M y β lam D k scale d hk hdim L _ _ _ ιe τ U hτ hU e p _ v₀ _ _
  obtain ⟨power, bridge⟩ := physicalAt_of_any seq scale hk hdim L ιe hτ hU e (p:=p) v₀
  refine ⟨power, ?_⟩
  intro b cGrid hb
  filter_upwards [bridge b cGrid hb] with i hbridge
  intro hheight E₀ z K₀ C₀ accuracy u T₁ C v F _ _ _ _ _ _ point g hfield fw stable src run
  have together : src → stable ∧ ProductDivisionAt seq L M D d p ιe E₀ z K₀ C₀ accuracy
      b cGrid u T₁ C i F v₀ point τ U v := by
    intro model
    obtain ⟨hs,grid⟩ := run model
    exact ⟨hs, productDivision_of_physical seq L M D d p ιe E₀ z K₀ C₀ accuracy e
      b cGrid u T₁ C i F v₀ point τ U v hfield fw (hbridge hheight (z:=z) F point grid)⟩
  exact ⟨together, pairedProduct seq L M D d p ιe E₀ z K₀ C₀ accuracy b cGrid u T₁ C i
    F v₀ point τ U v g (fun model => (together model).2)⟩

end Q484.QuantTheta
