import Q484.QuantFull.ReceiveNodeWindow
open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Classical
namespace Q484.QuantTheta
open Q484.ChartPhysical Q484.Division Q484.Local
open Q484.ChartFull
open Q484.Scales Q484.PositiveSection Q484.Smooth Q484.Geometry Q484.Projection Q484.Projection.ProjectiveChart Matrix MvPolynomial
  Q484.TangentBase Q484.Spread Q484.Arch Q484.Readout
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 20000000
set_option maxRecDepth 16384
set_option backward.isDefEq.respectTransparency false
theorem u10UniformNodeWindowActual {K : Type} [Field K] [NumberField K] [Algebra K ℂ] {A : AbelianVariety K}
    (E : VectorExtension A) {n : ℕ}
    (e : (Fin n → ℂ) ≃ₗ[ℂ] lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ)
    (hexp : complexExponential E exp) (onto : Function.Surjective exp)
    (ker : ∀ z : Fin n → ℂ, exp (e z) = 0 ↔ ∀ i, ∃ a : ℤ, z i = a)
    (t : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) ≃ₗ[ℂ] (Fin n → ℂ))
    (Z : E.total.left.Opens) {ρ : Type} [Fintype ρ] (X : ρ → Γ(E.total.left,Z))
    (present : SourcePresentation E Z X)
    (fw : ∀ {r : ℕ} (emb : A.variety.left ⟶ space (Fin r) K) [IsClosedImmersion emb]
      (i : Fin r) (q : poly K i →ₐ[K] Γ(A.variety.left, emb ⁻¹ᵁ U K i)), characterSection84 E emb i q)
    {dim l : ℕ} {T : Type} [Fintype T] [DecidableEq T]
    (bix : Fin dim ≃ Fin n ⊕ T) (ιe : Fin l ≃ Letter (Fin n ⊕ T))
    {base : fieldSource K ⟶ E.total}
    (hx : pointSupport E.total base ∈ Z)
    {power : ℕ} (hp : 2 ≤ power)
    {L : Type} [Field L] [Algebra K L] [Algebra L ℂ] [IsScalarTower K L ℂ]
    (a : ℕ) (E₀ accuracy cGrid : ℝ) (ha : 0 < accuracy) :
    let C := receivingRegular E Z X hx
    ∀ (D : Fin n → Γ(E.total.left, C.U) → Γ(E.total.left, C.U))
      (hD : ∀ y : fieldRows E.total ℂ, ∀ hy : y.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ C.U,
        ∀ s i, Lie.eval _ _ (t.symm (Pi.single i 1)) ((translatedSectionChart C y hy s).germ ()) =
          sectionValue C.U (D i s) y.toMul.left hy)
      (P : Fin n → ρ → MvPolynomial ρ K)
      (hP : letI := (sectionConstants C).toAlgebra
            ∀ i j, aeval C.coord (P i j) = D i (C.coord j)),
    ∃ br : ℕ, ∀ m aux, PaperScale m aux → ∀ᶠ j in atTop,
      let P₀ := (m j : ℝ) * (aux j : ℝ) ^ (2 * exponent l power)
      let R := ⌊smoothR (m j)⌋₊
      let ℓ := ⌈P₀ * smoothR (m j) ^ (receiveExponent a power br (nodeAccuracy E₀ accuracy))⌉₊
      receiveRowsAt (L := L) E C e exp t bix ιe D power power a (exponent l power)
        (nodeAccuracy E₀ accuracy) cGrid 0 br (m j) (aux j) ∧
      0 < (m j) ^ power ∧
      (0 < ℓ ∧ 1 ≤ smoothR (m j) ∧ ℓ * R^40 ≤ (m j)^power ∧
        ((3 * (ℓ * R^40) : ℕ) : ℝ) ≤ P₀ * smoothR (m j) ^ (nodeC a power br E₀ accuracy)) ∧
      ∀ C₀ : ℝ, nodeC a power br E₀ accuracy ≤ C₀ →
        ((3 * (ℓ * R^40) : ℕ) : ℝ) ≤ P₀ * smoothR (m j) ^ C₀ := by
  intro C D hD P hP
  have hα : 0 ≤ exponent l power := by unfold exponent; positivity
  have hT : 0 ≤ nodeAccuracy E₀ accuracy := by
    unfold nodeAccuracy
    linarith [le_max_right (E₀ + 3) accuracy]
  obtain ⟨br, hbr⟩ := uniformReceiveRows (L := L) E e exp hexp onto ker t Z X present fw
    bix ιe hx hp power a hα hT cGrid 0 D hD P hP
  refine ⟨br, ?_⟩
  intro m aux scale
  filter_upwards [hbr m aux scale] with j hr
  intro P₀ R ℓ
  obtain ⟨hl, hs, hn, hside, _, _, hN⟩ := receiveNodeWindow E C e exp t bix ιe D hr
  refine ⟨hr, hN, ⟨hl, hs, hn, hside⟩, ?_⟩
  intro C₀ hC
  have hscale : 0 ≤ P₀ := by unfold P₀; positivity
  exact hside.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hs hC) hscale)

end Q484.QuantTheta
