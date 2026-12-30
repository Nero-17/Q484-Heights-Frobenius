import Q484.QuantFull.AlphaStation
import Q484.QuantFull.AlphaInclusion

namespace Q484.QuantTheta
set_option maxHeartbeats 20000000
set_option maxRecDepth 16384
set_option synthInstance.maxSize 8192
set_option backward.isDefEq.respectTransparency false

open Q484.OneEquation Q484.Mixed Q484.Main Q484.Readout Q484.Local Q484.Quant

theorem n15BinaryStationPoint :
open Q484.QuantTheta Q484.Mixed Q484.Division NumberField Q484.Main Q484.Geometry Q484.Readout Q484.Scales Q484.Stopping CategoryTheory Filter Q484.CompareFull Q484.OnePlaceFull Q484.TraceNext Q484.TraceComplex Q484.ExtensionsFull Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Real IsDedekindDomain Q484.Perimeter Asymptotics Q484.Corners Q484.Compression Q484.General Q484.MovingCompare Q484.OneEquation Q484.Signed Q484.AddChange Q484.ReceivingFull Q484.ChartPhysical Q484.TangentBase Q484.Spread Q484.FourierCut Q484.Arch Q484.Local in
open scoped CategoryTheory.MonObj Classical NumberField Matrix in
∀ {K L : Type} [Field K] [Field L] [Algebra K L]
  {A : AbelianVariety K} (E : VectorExtension A) (T I : Type)
  [Fintype T] [Fintype I] [Nonempty (I ⊕ T)] [DecidableEq I] [DecidableEq T]
  [CharZero L] [IsAlgClosed L] [AlgebraicGeometry.IsIntegral A.variety.left]
  [NumberField K] [IsGalois K L] [Algebra K ℂ] [Algebra L ℂ] [IsScalarTower K L ℂ]
    (R : E.points × Additive (T → Kˣ))
    (expE : (I → ℂ) →+ fieldRows E.total ℂ) (u₀ v : I ⊕ T → ℂ)
    {l : ℕ} (ιe : Fin l ≃ Letter (I ⊕ T))
    (τ₀ : ℂ) (U : Matrix (I ⊕ T) (I ⊕ T) ℂ)
    {Cp : Type} [NontriviallyNormedField Cp] [CharZero Cp] [CompleteSpace Cp]
    [IsAlgClosed Cp] [IsUltrametricDist Cp] {p : ℕ}
    [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] Cp]
    (σ : K →ₐ[ℚ] Cp) (point₀ : I ⊕ T → Cp) (mem : ∀ i, point₀ i ∈ closure (Set.range σ))
    (k : ℕ) (θ E₁ cost T₁ C₂ K₂ C₀ b₀ cGrid accuracy : ℝ) (m : ℕ) (y β lam : ℝ),
    let D := ⌈y ^ ((⌊Real.log 2 * y ^ β / Real.log y⌋₊ : ℝ) / lam)⌉₊
    AlphaStation (L:=L) (p:=p) E T I R expE u₀ v ιe τ₀ U σ point₀ mem
      k θ E₁ cost T₁ C₂ K₂ C₀ b₀ cGrid accuracy m D →
    let α := (1+θ)*exponent l k/2
    let v₀ := markedPlace σ.toRingHom
    ∀ [v₀.IsMaximal] [v₀.LiesOver (Ideal.span {(p : ℤ)})],
    let τ := groundMap p σ
    let Γ := fun i => (⟨point₀ i,mem i⟩ : cmBaseClosure p σ)
    let N := m^k
    let ef := k*(Fintype.card (I) ^ 2 + Fintype.card (I) + 1 + Fintype.card T + 1)+1
    ∀ [NeZero N], ¬ p ∣ N →
    ∀ (F : IntermediateField K L) [NumberField F] [FiniteDimensional K F] [Normal K F]
      (Q : vectorPoints E T F),
    N • Q = vectorMarked E T R →
    vectorEmbedding E T (towerPoints K L ℂ E.total) (algebraMap L ℂ)
      (vectorTower E T F L Q) = complexProductExp expE ((N : ℂ)⁻¹ • u₀) →
    letI := vectorAction E T F
    ∀ (label : (I ⊕ T → ZMod N) →+ vectorPoints E T F),
      (∀ w, vectorEmbedding E T (towerPoints K L ℂ E.total) (algebraMap L ℂ)
        (vectorTower E T F L (label w)) = periodValue (complexProductExp expE) N w) →
    ∀ (hi : Function.Injective label)
      (ho : ∀ y, N • y = 0 → ∃ w, label w = y)
      (hf : ∀ g : F ≃ₐ[K] F, vectorAct E T g (N • Q) = N • Q),
    ∀ (g : (F ≃ₐ[K] F) → (Matrix (Fin l) (Fin l) (ZMod N))ˣ),
      (∀ gal, g gal = reindexUnit ιe (globalLetter label hi ho Q hf gal)) →
      (∀ a ∈ v₀, ‖σ (a:K)‖ < 1) →
      ∀ (point : ∀ w, (I ⊕ T) → receiveField F p v₀ w)
        (lift : ∀ w, receiveField F p v₀ w →+* Cp),
      (∀ w x, ‖lift w x‖ = ‖x‖) →
      (∀ w i, lift w (point w i) = point₀ i) →
      (∀ w a, lift w (algebraMap F (receiveField F p v₀ w) (algebraMap K F a)) = σ a) →
      (Module.finrank ℚ F : ℝ) + Q484.Division.rootDiscr F ≤ (m:ℝ)^ef →
    ∀ (σ₀ : F →ₐ[ℚ] ℂ), (∀ x : F, σ₀ x = algebraMap L ℂ (x : L)) →
    ∀ im : F, σ₀ im = Complex.I → ∀ ζ : F, σ₀ ζ = ZMod.stdAddChar (1 : ZMod N) →
      ζ ^ N = 1 →
      ∃ incl : ∀ w, ↥(cmBaseClosure p σ) →+* receiveField F p v₀ w,
      (∀ w, Isometry (incl w)) ∧
      (∀ w a, incl w (τ a) = algebraMap F (receiveField F p v₀ w) (algebraMap K F a)) ∧
      (∀ w i, incl w (Γ i) = point w i) ∧
      CommonSource (k:=k) (d:=l) (m:=m) (F:=↥F) K θ D K₂ C₀
        (cost-1) T₁ C₂ g ((periodDiagonal τ₀ U * jetMatrix v).submatrix ιe ιe)ᵀ ∧
      alphaRows K m D k l p ιe α E₁ K₂ C₀ accuracy
        b₀ cGrid cost T₁ C₂ F v₀ point τ₀ U v σ₀ := by
  intro K L _ _ _ A E T I _ _ _ _ _ _ _ _ _ _ _ _ _ R expE u₀ v l ιe τ₀ U
  intro Cp _ _ _ _ _ p _ _ σ point₀ mem k θ E₁ cost T₁ C₂ K₂ C₀ b₀ cGrid accuracy m y β lam
  intro D station α v₀ _ _ τ Γ N ef nz hpN F _ _ _ Q hQ hdiv inst label hlab hi ho hf g hg hw₀ point lift isom hpoint hbase bound σ₀ hσ₀ im him ζ hζ hroot
  obtain ⟨incl,iso,baseEq,hpt⟩ := alphaInclusion (F:=↥F) (p:=p) σ mem v₀ hw₀ point lift isom hpoint hbase
  unfold AlphaStation at station
  obtain ⟨src,recv⟩ := station hpN F Q hQ hdiv label hlab hi ho hf incl iso baseEq bound σ₀ hσ₀ im him ζ hζ hroot
  have hge := funext hg
  rw [← hge] at src
  have hpeq : (fun w j => incl w ⟨point₀ j,mem j⟩) = point := funext fun w => funext (hpt w)
  rw [hpeq] at recv
  exact ⟨incl,iso,baseEq,hpt,src,recv⟩

end Q484.QuantTheta
