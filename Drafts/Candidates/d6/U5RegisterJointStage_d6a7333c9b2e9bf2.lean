import U5RegisterPhysicalJoint
import Q484.PositiveSection.RegisterPhysicalStage
namespace Q484.PositiveSection
open Q484.FourierCut Q484.Criterion Q484.Tensor Q484.Scales Q484.MovingCompare
open Q484.Upper Q484.Smooth Q484.Stopping Q484.Main Q484.Corners Q484.Compression Q484.Readout Q484.Arch
open scoped Classical Fin.CommRing NumberField
noncomputable section
set_option Elab.async false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 20000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

variable {I K : Type} [Field K] [NumberField K] {k n m₀ d₀ g cc aux r m : ℕ}
    [NeZero (m₀^k)]
    {Γ E V : Type} [Group Γ] [AddCommGroup E] [DistribMulAction Γ E]
    [AddCommGroup V] [Module ℂ V]
    (label : (Fin n → ZMod (m₀^k)) →+ E) (hi : Function.Injective label)
    (ho : ∀ t : E, (m₀^k) • t = 0 → ∃ v, label v = t)
    (Q : E) (hf : ∀ g : Γ, g • ((m₀^k) • Q) = (m₀^k) • Q)
    (period : (Fin n → ℂ) ≃ₗ[ℂ] V) (t : V ≃ₗ[ℂ] (Fin n → ℂ)) (mark : V)

def u5RegisterJointResult (d₀ g cc aux : ℕ)
    (D : Fin k → Matrix (Fin (Fintype.card (Fin 1 × Letter (Fin n)))) (Fin (Fintype.card (Fin 1 × Letter (Fin n)))) ℂ)
    (idx : Fin r ≃ Fin k × Fin ⌈X m₀^3⌉₊ × Fin (Fintype.card (Fin 1 × Letter (Fin n))))
    (coord : Fin m ≃ ↥(collapsedFull (↥((fullSelectionIndices (Fin k) (Fin ⌈X m₀^3⌉₊ × Fin (Fintype.card (Fin 1 × Letter (Fin n)))))ᶜ)) (Fin k → Fin ⌈X m₀^3⌉₊)) × (Fin k → Letter (Fin n)))
    (active : I → Fin m)
    (S : AddSubgroup ((Fin k → Letter (Fin n)) → ZMod (m₀^k)))
    (τ : K →+* ℂ) (ζ : K) (side : ℕ) (P Wmax : ℝ) (ψ : Γ → K →+* ℂ) : Prop :=
    let β := Fin ⌈X m₀^3⌉₊
    let R := smoothR m₀
    let J := m₀ * ⌈R⌉₊^(k+65)
    let N := m₀^k
    let L := jetOrder m₀
    let cutoff := ⌈precision 0 m₀ aux * R^((d₀+1:ℕ):ℝ)⌉₊
    let δ := (1/2:ℝ)^(cutoff/8)
    let d := Fintype.card (Fin 1 × Letter (Fin n))
    let G := Multiplicative (FullGrid (Fin n) N)
    let e := targetWord k (flattenShift n)
    let Ξ := I × ((Fin k → ℤ) ⊕ Finset (Fin k))
    let P₂ := ↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)
    let F₁ := collapsedFull P₂ (Fin k → β)
    let M := fun _ : Fin k => shiftBasisMatrix (flattenShift n) period t mark
    let h := pureCoordinates k (jetDirection (Fin n) ℂ ∘ targetLetter (flattenShift n))
    let q := fun _ : Fin k × β => fun x : G => (shiftQ (flattenShift n) N x).toAdd
    let hq : ∀ a, Function.Bijective (q a) := fun _ => (shiftQ (flattenShift n) N).bijective
    let P₀ := allowedLabels β (S.map (targetEquiv N e).toAddMonoidHom : Set _)
    let X := Subtype P₀ × ((RetainedBox F₁ m₀ L × (Fin k × β → G)) × (Fin k × β → JetIndex d J))
    ∃ χ₀ : G → G →* Kˣ, Function.Injective χ₀ ∧
    ∃ A : Ξ → Matrix X X K,
    (∀ g₀ : Γ,
      let Sg := S.map (globalOrdered label hi ho Q hf k g₀).toAddEquiv.toAddMonoidHom
      BoxStageInput (m := m₀) (J := L) (J₀ := J) (G := G) (k := r)
        e Sg P₀ (ψ g₀) M h side ⌈R⌉₊ ((2:ℝ)^(-3*P)) A Wmax) ∧
    (Fintype.card X ≤ 2^(auxU k m₀/2) →
    (∀ a : ℕ, d₀+2+(62*(g+1)+4) ≤ a →
    let budget := (m₀:ℝ)*R^((a+135:ℕ):ℝ)
    ∃ corr : Matrix X X K,
      ((1-corr).rank:ℝ)*R^29 ≤ Fintype.card X * (8*(cc:ℝ)) ∧
      ∀ {n' l' : ℕ} (x : ℝ) (digits : Fin (n'*l') × Bool → ℤ → List Ξ),
        (∀ t y, (digits t y).length ≤ k * (3 * 2^k)) →
        Nonempty (WordSize (n := n') (l := l') x (fun i => A i * corr) digits budget ((2:ℝ)^budget)) ∧
        ∃ den : Ideal (𝓞 K), den ≠ ⊥ ∧
          (∀ t j, |j| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊ →
            ∀ i k, IdealClears den (((digits t j).map (fun z => A z * corr)).prod i k)) ∧
          (∀ t j, |j| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊ →
            ∀ (σ : K →+* ℂ) i k, ‖σ (((digits t j).map (fun z => A z * corr)).prod i k)‖ ≤ (2:ℝ)^budget) ∧
          normalizedLogNorm den ≤ budget * Real.log 2) ∧
    (0 < Fintype.card X → ∀ {P₁ Y₁ : Type} [DecidableEq P₁] [Fintype Y₁] [DecidableEq Y₁]
    {H₁ : ℕ}
    (orb : RetainedBox (collapsedFull (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) (Fin k → β)) m₀ L × (↥(collapsedFull (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) (Fin k → β)) → Multiplicative S) ≃ P₁ × Y₁)
    (row : (((↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) → ZMod N) × (Fin k × β → JetIndex d J × G)) × P₁ ≃ Fin H₁)
    (col : (Fin k → Fin N) × ((((↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) → ZMod N) × ((Fin k × β → JetIndex d J) ×
      (Fin (r-k) → Fin N))) × P₁) ≃ Fin H₁),
    let χ := fun _ : Fin k × β => χ₀
    let W := (Fin k × β → JetIndex d J) × (Fin (r-k) → Fin N)
    let fr := fun p => globalRegister q hq idx (uniformPick (activeEmbedding idx (targetGridKey e coord p))) J
    let rows := multiJointRows (RetainedBox (collapsedFull (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) (Fin k → β)) m₀ L) (Fin k × β) G d J
    let E₀ := ((Equiv.refl (Subtype (allowedLabels β (↑(S.map (targetEquiv N e).toAddMonoidHom) : Set ((Fin k → Fin d) → ZMod N))))).prodCongr rows).trans (globalPassiveRow (targetGridLabels e S β) orb row)
    let E₁ := passiveEquiv (spectatorEquiv orb (((↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) → ZMod N) × W)) col
    let U := jointMatrix (fun a => simplexSampleU τ (χ a) J (M a.1) (q a))
    let V := jointMatrix (fun a => simplexSampleD τ (χ a) J (D a.1) (q a))
    let u := fun p => coordinatePhase (gridCoefficient (collapsedFull (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) (Fin k → β)) (targetGridEmbedding e coord)
        (globalLabelValue S coord) (globalDirectionValue M h e coord) (globalBothRest M h S))
        (uniformGridOffset e coord idx p J) (targetGridEmbedding e coord p)
    let ideal : I → ((Fin k → ℤ) ⊕ Finset (Fin k)) → Matrix X X ℂ := fun t l => passiveTransport E₀ E₁ (globalPassiveCore (fr (active t)) row col U) *
      selectionAlphabet N Finset.univ (u (active t)) (spectatorAction (((↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) → ZMod N) × W)
        (labelAction (collapsedFull (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) (Fin k → β)) m₀ L)) l *
      passiveTransport E₁ E₀ (globalPassiveCore (fr (active t)) row col V.transpose).transpose

    physicalOutput X I k K m₀ d₀ R δ τ (fun a l => A (a,l)) ideal))

end
end Q484.PositiveSection

open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj NumberField Classical
namespace Q484.PositiveSection
open Q484.Main Q484.Compression Q484.Corners
open Q484.Readout Q484.Scales Topology
open Q484.Geometry Q484.Arch Q484.Spread Q484.Smooth Q484.TangentBase
open Q484.Projection Q484.Projection.ProjectiveChart Q484.AddChange NumberField Q484.Local MvPolynomial Matrix Q484.PositiveSection
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 18000000
set_option backward.isDefEq.respectTransparency false

attribute [local instance] VectorExtension.ambientTopology
set_option maxRecDepth 4096

open Q484.Upper Q484.Division
variable {K Ω L : Type} [Field K] [NumberField K] [Field Ω] [CharZero Ω] [Algebra K Ω]
    [Algebra K ℂ] [Algebra Ω ℂ] [IsScalarTower K Ω ℂ]
    [NontriviallyNormedField L] [Algebra K L]
    {A : AbelianVariety K} (E : VectorExtension A) {n : ℕ}
    (eₚ : (Fin n → L) → E.ambientPoints L) (v : Fin n → L)
    {base : fieldSource K ⟶ E.total} {ρ : Type} [Fintype ρ]
    (C : RegularChart E.total base ρ) (B : ℝ)
    {k : ℕ} {m : ℕ → ℕ} {D : ℕ → IntermediateField K Ω}
    {Q : ∀ r, fieldRows E.total (D r)}
    {label : ∀ r, (Fin n → ZMod (m r ^ k)) →+ fieldRows E.total (D r)}


open Q484.MovingCompare IsDedekindDomain
open scoped Fin.CommRing


open Q484.FourierCut Q484.Tubes Q484.Stopping
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 80000
set_option Elab.async false

def u5RegisterJointData (R₀ : E.points)
    (params : E.parameters (Fin n)) (good : chartGood params)
    [fin : ∀ r, FiniteDimensional K (D r)]
    (period : (Fin n → ℂ) ≃ₗ[ℂ] lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (mark : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (aux : ℕ → ℕ) (α : ℝ) : Prop :=
    let t := baseCoordinates ℂ params good
    let g := Module.finrank K (lieSpace A.variety A.origin)
    let l := Fintype.card (Fin 1 × Letter (Fin n))
    let h := flattenShift n
    ∃ D₁ : Matrix (Fin l) (Fin l) ℂ, D₁ * shiftBasisMatrix h period t mark = 1 ∧
    ∃ cc d₀ : ℕ, k+75 ≤ d₀ ∧
    ∀ᶠ b₀ : ℕ in atTop, ∀ T : ℝ, 0 ≤ T →
    let s := ((d₀+6:ℕ):ℝ)+1+T+(k:ℝ)+70+((b₀:ℝ)+1)+1
    ∀ C₀ : ℝ, s+20 ≤ C₀ → ∀ᶠ j in atTop,
    let R := smoothR (m j)
    let N := m j ^ k
    let P := precision α (m j) (aux j)
    let Wmax := (2:ℝ)^((m j:ℝ)*R^((d₀+10:ℕ):ℝ))
    let side := ⌊(m j:ℝ)*(aux j:ℝ)^(2*α)*R^C₀⌋₊
    let β := Fin ⌈X (m j)^3⌉₊
    0 < N ∧ ∀ [NeZero N] [Nonempty β],
    letI : NumberField (D j) := towerNumberField K (D j)
    ∃ bad : Finset (FullGrid (Fin n) N),
    bad.card * ⌊R⌋₊ ^ 40 ≤ 2 * Fintype.card (FullGrid (Fin n) N) ∧
    N • Q j = restrictPoints E.total (fieldPointArrow K (D j)) R₀ ∧
    ∃ (hinj : Function.Injective (label j))
      (ho : ∀ y : fieldRows E.total (D j), N • y = 0 → ∃ x, label j x = y)
      (hfix : ∀ σ : D j ≃ₐ[K] D j, σ • (N • Q j) = N • Q j),
      let τ := (conjugateEmbedding K (D j) Ω 1).toRingHom
      let ψ := fun σ => (conjugateEmbedding K (D j) Ω σ).toRingHom
      ∃ ζ : D j, IsPrimitiveRoot ζ N ∧ τ ζ = Complex.exp (2 * Real.pi * Complex.I / N) ∧
      ∀ {I : Type} {r m₁ : ℕ} (idx : Fin r ≃ Fin k × β × Fin l)
        (coord : Fin m₁ ≃ ↥(collapsedFull (↥((fullSelectionIndices (Fin k) (β × Fin l))ᶜ)) (Fin k → β)) × (Fin k → Letter (Fin n)))
        (active : I → Fin m₁) (S : AddSubgroup ((Fin k → Letter (Fin n)) → ZMod N)), 0 < m₁ →
        u5RegisterJointResult (m₀ := m j) (k := k) (label j) hinj ho (Q j) hfix period t mark
          d₀ g cc (aux j) (fun _ => D₁) idx coord active S τ ζ side P Wmax ψ


end Q484.PositiveSection

open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj NumberField Classical
namespace Q484.Main
open Q484.Readout Q484.Scales Topology
open Q484.Geometry Q484.Arch Q484.Spread Q484.Smooth Q484.TangentBase
open Q484.Projection Q484.Projection.ProjectiveChart Q484.AddChange NumberField Q484.Local MvPolynomial Matrix Q484.PositiveSection
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 18000000
set_option backward.isDefEq.respectTransparency false

attribute [local instance] VectorExtension.ambientTopology
set_option maxRecDepth 4096

open Q484.Upper Q484.Division
variable {K Ω L : Type} [Field K] [NumberField K] [Field Ω] [CharZero Ω] [Algebra K Ω]
    [Algebra K ℂ] [Algebra Ω ℂ] [IsScalarTower K Ω ℂ]
    [NontriviallyNormedField L] [Algebra K L]
    {A : AbelianVariety K} (E : VectorExtension A) {n : ℕ}
    (eₚ : (Fin n → L) → E.ambientPoints L) (v : Fin n → L)
    {base : fieldSource K ⟶ E.total} {ρ : Type} [Fintype ρ]
    (C : RegularChart E.total base ρ) (B : ℝ)
    {k : ℕ} {m : ℕ → ℕ} {D : ℕ → IntermediateField K Ω}
    {Q : ∀ r, fieldRows E.total (D r)}
    {label : ∀ r, (Fin n → ZMod (m r ^ k)) →+ fieldRows E.total (D r)}


open Q484.MovingCompare IsDedekindDomain
open scoped Fin.CommRing


open Q484.FourierCut Q484.Tubes Q484.Stopping
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 80000
theorem u5RegisterJointStage [IsAlgClosed Ω] [IsAlgClosed L] [IsUltrametricDist L]
    (im : K) (him : algebraMap K ℂ im = Complex.I)
    (R₀ : E.points)
    (params : E.parameters (Fin n)) (good : chartGood params)
    [fin : ∀ r, FiniteDimensional K (D r)]
    (period : (Fin n → ℂ) ≃ₗ[ℂ] lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ)
    (hexp : complexExponential E exp) (onto : Function.Surjective exp)
    (mark : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (aux : ℕ → ℕ) (hscale : PaperScale m aux)
    (p : ℕ) [Fact p.Prime] (hn : ‖(p : L)‖ = (p : ℝ)⁻¹)
    (place : Ideal (𝓞 K)) [place.IsMaximal] [place.LiesOver (Ideal.span {(p : ℤ)})]
    (heq : place = markedPlace (algebraMap K L))
    (rows : receivingRows E eₚ v C.U C.coord B k m D Q label)
    (bost : ∀ σ : K →+* ℂ, letI := σ.toAlgebra; bostPeriods E)
    {Idx : Type} [Fintype Idx] (f : A.variety.left ⟶ space Idx K) (i : Idx)
    [IsClosedImmersion f] (hf : f ≫ projection Idx K = A.variety.hom)
    (hi : f ⁻¹ᵁ U K i ≠ ⊥) (hne : Nonempty (f ⁻¹ᵁ U K i))
    (hC : C.U = E.projection.left ⁻¹ᵁ (f ⁻¹ᵁ U K i))
    (count : powerTorsionSource K Ω) (hggk : GGKComparison (K := K) A)
    (hpos : 0 < n) (hk : 2 ≤ k)
    (hdim : n = 2 * Module.finrank K (lieSpace A.variety A.origin))
    (fw : ∀ (F : Type) [Field F] [NumberField F], complexBallApproximation F)
    (size : ∀ᶠ r in atTop, Module.finrank K (D r) ≤ (m r ^ k)^(n^2+n+1))
    (prime : ∀ᶠ r in atTop, ¬p ∣ m r ^ k) (Z : ℝ) (z : ℕ)
    (disc : ∀ᶠ r in atTop, letI : NumberField (D r) := towerNumberField K (D r)
      (Module.finrank ℚ (D r) : ℝ) + Q484.Division.rootDiscr (D r) ≤ Z*(m r:ℝ)^z)
    {α : ℝ} (hα : 0 < α)
    (roots : ∀ᶠ j in atTop, ∀ z : Ω, z ^ (m j ^ k) = 1 → z ∈ D j)
    (sample : towerSamplingBound (k := k) (m := m) (D := D) (Q := Q) (label := label)
      E eₚ v C B R₀ params good period exp mark aux) :
    u5RegisterJointData (k := k) (m := m) (D := D) (Q := Q) (label := label) E R₀ params good period mark aux α := by
  have boxes := register_box_stage E eₚ v C B im him R₀ params good period exp hexp onto mark
    aux hscale p hn place heq rows bost f i hf hi hne hC count hggk hpos hk hdim fw size prime Z z disc hα roots sample
  unfold u5RegisterJointData
  intro t g l h
  obtain ⟨D₁,B₁,hB,hDM,hM,hD⟩ := registerPhysicalConstants period t mark
  obtain ⟨cc,d₀,hd,run⟩ := boxes
  refine ⟨D₁,hDM,cc,d₀,hd,?_⟩
  have hl : 0 < l := Fintype.card_pos
  filter_upwards [run] with b₀ hb₀
  intro T hT s C₀ hC₀
  filter_upwards [hb₀ T hT C₀ hC₀, registerPhysicalWords hscale (show 0 < k by omega) d₀ g cc n (by omega),
    eventually_physicalInput hscale hk hl hd hB,
    hscale.m_top.eventually (registerPhysicalBound l (show 4 < d₀ by omega) hB),
    (smooth_top.comp hscale.m_top).eventually (eventually_ge_atTop 1),
    hscale.m_top.eventually (eventually_ge_atTop 1)] with j dat hword hp hbound hR hm
  intro R N P Wmax side β
  obtain ⟨hN,dat⟩ := dat
  refine ⟨hN,?_⟩
  intro nz ne
  letI : NumberField (D j) := towerNumberField K (D j)
  obtain ⟨bad,hbad,hQ,hinj,ho,hfix,ζ,hζ,hτ,letters⟩ := dat
  refine ⟨bad,hbad,hQ,hinj,ho,hfix,?_⟩
  intro τ ψ
  refine ⟨ζ,hζ,hτ,?_⟩
  intro I r m₁ idx coord active S hm₁
  let slot := fun a => activeEmbedding idx (targetGridKey (targetWord k h) coord (active a))
  obtain ⟨raw,hboxes,hphys,U₀,hU,hw⟩ := letters idx slot
  have hJ : 0 < m j * ⌈R⌉₊^(k+65) :=
    Nat.mul_pos hm (pow_pos (Nat.ceil_pos.mpr (zero_lt_one.trans_le hR)) _)
  exact u5RegisterPhysicalJoint (m₀ := m j) (k := k) (label j) hinj ho (Q j) hfix period t mark
    (fun _ => D₁) (fun _ => hDM) hM (fun _ => hD) hword hp hbound idx coord active S τ ζ side P Wmax ψ
    hζ.pow_eq_one hτ hm₁ hR bad.card hbad hJ raw U₀ (hboxes S) hphys hU hw

end Q484.Main
