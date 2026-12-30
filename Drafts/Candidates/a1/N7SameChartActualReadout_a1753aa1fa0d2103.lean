import N7SameChartDiscBudget
import N7PairRealGridDiscReadout
open Filter Q484.Height.ComplexFactor Q484.Height.MarkedProjection Q484.Quant
open Q484.FourierCut
namespace Q484.JointCrystal
open Q484.Smooth Q484.Arch Q484.Mixed Q484.Corners Q484.Upper Q484.Crystal Q484.General Q484.Stopping Q484.CompareFull MvPolynomial
open Q484.Height Q484.Geometry WeierstrassCurve.Affine
open scoped CategoryTheory.MonObj Classical
open Q484.HeightFull Q484.AddSection Q484.AddGraph Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart AlgebraicGeometry Q484.HeightGrid
attribute [local instance] sectionAlgebra weierstrassAction
set_option Elab.async false
set_option pp.universes false
set_option quotPrecheck false
set_option maxRecDepth 14000
set_option maxHeartbeats 4800000
set_option backward.isDefEq.respectTransparency false
noncomputable section

theorem n7SameChartActualReadout {S : Type} [Fintype S] [DecidableEq S] {d n b₀ : ℕ}
    (h : Fin d ≃ Q484.CrystalFull.Letter S) (U₀ : Q484.CrystalFull.Frame ℂ) (V : S → Q484.CrystalFull.Frame ℂ)
    (C : Option S × Fin 2 → EllipticChart (fun _ : Option S × Fin 2 => Empty))
    (periods : Option S × Fin 2 → FW.Periods)
    (Λ η : Option S × Fin 2 → ℤ × ℤ →+ ℂ)
    (hΛ : ∀ (i : Option S × Fin 2) (r : Fin 2), (2*Real.pi*Complex.I : ℂ) * (i.1.elim U₀ V)⁻¹ 0 r =
      Λ i (if r = 0 then (1,0) else (0,1)))
    (hη : ∀ (i : Option S × Fin 2) (r : Fin 2), (2*Real.pi*Complex.I : ℂ) * (i.1.elim U₀ V)⁻¹ 1 r =
      η i (if r = 0 then (1,0) else (0,1)))
    (sigma : ∀ i, SigmaPeriods (C i).S (Λ i) (η i))
    (period_eq : ∀ i k, Λ i k = FW.period (periods i) k)
    (zeros : ∀ i z, (C i).S z = 0 → ∃ k, z = FW.period (periods i) k)
    (hn : 1 ≤ n) (hv₀ : 154 ≤ b₀) :
    ∀ᶠ m : ℕ in atTop, ∀ [NeZero (m^(2*n))],

    ∃ (Ω : Set (Fin d → ℝ)) (margin : ℝ), 0 < margin ∧
    let N := m^(2*n)
    let rad := (smoothR m^((b₀:ℝ)+1))⁻¹
    let w := ⌈smoothR m^2⌉₊
    let bad := 2 * (Fintype.card (Fin d → ZMod N) / ⌊smoothR m⌋₊^40)
    ∀ {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]
      [Algebra K F] [decF : DecidableEq F]
    (models : Option S → ManyNodeVectorModel K) (k₂ g₃ : Option S → K)


    (β : ∀ i, killedBy N ((models i).A.pointsOver F) ≃+ ZMod N × ZMod N)
    (φ : ∀ i, (models i).A.pointsOver F →+ Point (((fun a : Option S => markedShort (k₂ a) (g₃ a)) i).baseChange F))
    (inj : ∀ i, Function.Injective (φ i))
    (liftQ : ∀ i, killedBy N (((fun a : Option S => markedShort (k₂ a) (g₃ a)) i).baseChange F).Point → killedBy N ((models i).A.pointsOver F))
    (hq : ∀ i p, φ i (liftQ i p).val = p.val)
    (pts : (Fin d → ZMod N) → ManyNodePoints (fun a : Option S => markedShort (k₂ a) (g₃ a)) F N)
    [IsScalarTower ℚ K F] [Algebra F ℂ] [Algebra K ℂ] [IsScalarTower K F ℂ]
    (he : ∀ i (g : F ≃ₐ[K] F) y, φ i (g • y) = Point.map (W' := (fun a : Option S => markedShort (k₂ a) (g₃ a)) i) g.toAlgHom (φ i y))
    (τ : F →ₐ[ℚ] ℂ) (hτ : τ.toRingHom = algebraMap F ℂ)
    (u : ∀ i : Option S × Fin 2, ℂ →+ ((((fun a : Option S => markedShort (k₂ a) (g₃ a)) i.1).baseChange F).baseChange ℂ).Point)
    (aff : ∀ i t, (C i).S t ≠ 0 → ∃ h, u i t = Point.some ((C i).X t) ((C i).Y t / 2) h)
    (zeroes : ∀ i z, (C i).S z = 0 ↔ u i z = 0)
    {L : Type} [Field L] [Algebra K L] [Algebra F L] [IsScalarTower K F L]
    [Algebra L ℂ] [IsScalarTower F L ℂ] [DecidableEq L]
    (D : ∀ i, CurveBetti ((fun a : Option S => markedShort (k₂ a) (g₃ a)) i) L)
    (hP : ∀ y i j, Point.map (W' := (fun a : Option S => markedShort (k₂ a) (g₃ a)) i) (IsScalarTower.toAlgHom K F L) (pts y i j).val =
        (manyNodeDecode D N (y ∘ h.symm) i j).val)
    (hu : ∀ i z, u i z = bettiPointCast (bettiComplexEq ((fun a : Option S => markedShort (k₂ a) (g₃ a)) i.1) F L) ((D i.1).exp z))
    (R : ∀ i, MarkedArchClassical (models i).E (models i).e (models i).s (models i).c (k₂ i))
    (compat : ∀ i z x y h, φ i z = .some x y h →
      ∃ hy : z.toMul.left (⊥ : PrimeSpectrum F) ∈ (models i).e ⁻¹ᵁ Q484.Projection.ProjectiveChart.U K 2,
        pivotRatios (models i).e 2 z hy = ![x,y,1])
    (deg : ∀ i, (models i).E.degree = 1)
    (φC : ∀ i, (models i).A.pointsOver ℂ ≃+ Point ((((fun a : Option S => markedShort (k₂ a) (g₃ a)) i).baseChange F).baseChange ℂ))
    (hcast : ∀ i y, φC i (restrictPoints (models i).A.variety (changeArrow (IsScalarTower.toAlgHom K F ℂ)) y) =
      complexPointEmbedding ((fun a : Option S => markedShort (k₂ a) (g₃ a)) i) F (φ i y))
    (hproj : ∀ (i : Option S × Fin 2) z, φC i.1 ((R i.1).projC z) = u i z)
    (hζ : ∀ i, (C i).ζ = (R i.1).ζ)
    (hper : ∀ i, (D i).Λ = (R i).Λ)

    (hDΛ : ∀ i : Option S × Fin 2, (D i.1).Λ = Λ i)
    (hRη : ∀ i : Option S × Fin 2, (R i.1).quasi = η i)
    {m₀ J₀ : ℕ}
    (ρ : (F ≃ₐ[K] F) →* CoordinateAut (Q484.CrystalFull.Letter S) N)
    (a : Fin d → Frame (fun _ : Option S × Fin 2 => Empty) K)
    (M : Matrix (Fin d) (Fin d) ℂ),
    let A := manyPairForms h U₀ V
    let B := manyPairVectorFamily models (fun a : Option S => markedShort (k₂ a) (g₃ a)) β liftQ pts
    let g₂ := fun i : Option S × Fin 2 => k₂ i.1
    let π := fun g => (curveBoxTransport (manyNodeBoxMatrix N h (ρ g)).val
      (manyNodeBoxMatrix N h (ρ g)).isUnit).toEquiv
    ∀ (hp : ∀ g y i j, pts (π g y) i j = torsionTranslate N g (pts y i j))
      (h₂ : ∀ i, τ (algebraMap K F (g₂ i)) = (C i).g₂)
      (hx : ∀ l, A.x (symbolDirections M l) = τ (algebraMap K F (a l).scalar))
      (hz : ∀ i l, A.z i (symbolDirections M l) = τ (algebraMap K F ((a l).z i)))
      (ht : ∀ i l, A.t i (symbolDirections M l) = τ (algebraMap K F ((a l).t i))),
    (∀ g y, manyPairValid pts y → GridManyValues (orbitEmbedding τ g).toRingHom
      (manyPairValues pts B y) A C (fun j => (gridPoint (torsionEquiv d N (π g y)) j : ℂ))) ∧
    ∀ (q : BoundedFrequency d m₀ → MvPolynomial (Unit × P (fun _ : Option S × Fin 2 => Empty)) K)
      (g : F ≃ₐ[K] F) (κ : (ZMod N)ˣ) (ζ : F) 
      (χ₀ : Multiplicative (Fin d → ZMod N) → Multiplicative (Fin d → ZMod N) →* Fˣ)

      (cut H b degree k : ℕ) (c₀ : ℝ),
      let x := fun y : Multiplicative (Fin d → ZMod N) => torsionEquiv d N (π g y.toAdd)
      let v := symbolDirections M
      let ψ := (orbitEmbedding τ g).toRingHom
      let coeff := fun (u : BoundedFrequency d m₀) (y : Multiplicative (Fin d → ZMod N)) =>
        jetAtPoint (denom (fun _ : Option S × Fin 2 => Empty))
          (fun i => frameManyW g₂ (fun _ => Empty.elim) (a i)) q
          (point (manyPairValid pts y.toAdd) (manyPairValues pts B y.toAdd)) u
      let U := fun u => productJet J₀ (coeff u)
      let R := manyNodeBoxMatrix N h (ρ g)
      let qG := curveBoxDual R.val R.isUnit κ
      let hqG := curveBoxDual_bijective R.val R.isUnit κ
      ψ ζ = ZMod.stdAddChar κ.val →
      (∀ y z, (χ₀ y z : F) = ζ ^ (∑ i, y.toAdd i * z.toAdd i).val) →

      (Finset.univ.filter (fun y : Fin d → ZMod N => ¬ manyPairValid pts y)).card *
        ⌊smoothR m⌋₊^40 ≤ Fintype.card (Fin d → ZMod N) →
      (∀ u, (q u).totalDegree ≤ degree) →
      (∀ u, (∑ j ∈ (q u).support, ‖τ (algebraMap K F ((q u).coeff j))‖) ≤ (2:ℝ)^k) →
      k + w * degree ≤ H →
      0 < cut → 1 ≤ c₀ → 24 * ((b:ℝ) / rad) ≤ cut →
      (2:ℝ)^H * (c₀ * (2 * cut))^J₀ * (4 * (cut:ℝ) + 1)^d ≤ 2^b →
      J₀ + d < b → 2 * Real.pi ≤ c₀ →
      (∀ i, (∑ j, ‖symbolDirections M i j‖) * (2 * Real.pi) ≤ c₀) →
      ∀ m : ℕ, cut ≤ m^2 →
      ∃ badSet : Finset (Multiplicative (Fin d → ZMod N)), badSet.card ≤ bad ∧
      (∀ y ∉ badSet, 3 * margin ≤ Metric.infDist (Q484.FourierCut.gridPoint (x y)) Ωᶜ) ∧
      ∀ u : BoundedFrequency d m₀,
        ∃ w : (Fin d → ℤ) → ℂ,
          (∑ j ∈ retainedModes d cut, ‖w j‖) ≤ (2 * (m : ℝ)^2 + 1)^d * 2^H ∧
          let T := fourierRegister ψ J₀ χ₀ qG hqG M cut w
          (∀ i j, ‖T i j‖ ≤ ((2 * (m : ℝ)^2 + 1)^d * 2^H) * (1 + c₀ * cut)^J₀) ∧
          ∃ D₁ E₁, (U u).map ψ = T + D₁ + E₁ ∧
            D₁.rank ≤ bad * (jetIndices d J₀).card ∧
            ∀ i j, ‖E₁ i j‖ ≤ (1 / 2 : ℝ)^b := by

  filter_upwards [n7SameChartDiscBudget h U₀ V C periods Λ η hΛ hη sigma period_eq zeros hn hv₀] with m hm
  intro nz
  obtain ⟨Ω,margin,δ,hmarg,hrad,hr,hδ,inside,balls,count⟩ := hm
  refine ⟨Ω,margin,hmarg,?_⟩
  intro N rad w bad K F _ _ _ _ _ decF models k₂ g₃ β φ inj liftQ hq pts _ _ _ _ he τ hτ
  intro u aff zeroes L _ _ _ _ _ _ _ D hP hu R compat deg φC hcast hproj hζ hper hDΛ hRη
  intro m₀ J₀ ρ a M A B g₂ π hp h₂ hx hz ht
  have readout := pairRealGridDiscReadoutN7 (m₀:=m₀) (J₀:=J₀)
    models k₂ g₃ β φ inj liftQ hq pts he τ hτ h U₀ V C u aff zeroes
    D hP hu R compat deg φC hcast hproj hζ hper
    (fun i r => by rw [hDΛ i]; exact hΛ i r)
    (fun i r => by rw [hRη i]; exact hη i r) ρ a M hp h₂ hx hz ht
  refine ⟨readout.1,?_⟩
  intro q g κ ζ χ₀ cut H b degree k c₀ x v ψ coeff U Rg qG hqG heq chars hi hdeg mass budget
  exact readout.2 q g κ ζ χ₀ Ω margin cut H b bad degree w k rad δ c₀ heq chars
    (count _ hi) hdeg balls mass budget hrad hr hδ inside
end
end Q484.JointCrystal
