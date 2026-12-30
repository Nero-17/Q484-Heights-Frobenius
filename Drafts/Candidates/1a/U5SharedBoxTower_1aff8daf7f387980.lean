import U5JointRegisteredTower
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
set_option Elab.async false
def u5SharedBoxData (R₀ : E.points)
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
    let M := ⌈precision 0 (m j) (aux j) * R ^ ((d₀+1:ℕ):ℝ)⌉₊
    let N := m j ^ k
    let J := m j * ⌈R⌉₊^(k+65)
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
      ∀ {T₀ : Type} {d' : ℕ} (e : Fin d' ≃ Fin k × β × Fin l) (slot : T₀ → Fin k ↪ Fin d'),
        let Ξ := T₀ × ((Fin k → ℤ) ⊕ Finset (Fin k))
        let b := towerShift slot (m j)
        let F := Ξ × (Fin k × β)
        let freq := fun (w : F) (i : Fin l) => -b w.1 (e.symm (w.2.1,w.2.2,i))
        let S := jetIndices l J
        let Y := JetIndex l J × FullGrid (Fin n) N
        let idx := globalJetOrder (FullGrid (Fin n) N) l J
        ∃ raw : F → Matrix Y Y (D j),
          (∀ S₀ : AddSubgroup ((Fin k → Letter (Fin n)) → ZMod N),
            registerBoxes (label j) hinj ho (Q j) hfix period t mark (m j) (jetOrder (m j))
              S₀ τ ζ slot J side R P Wmax ψ raw) ∧
          (∀ w,
            ∀ σ : (D j) ≃ₐ[K] (D j), ∃ M₀ E₀ : Matrix Y Y ℂ, (raw w).map (τ.comp σ.toRingEquiv.toRingHom) =
              shiftedJet S idx 1 (fun x => physicalJet (N := N) h period t mark (freq w)
                (fullGridPerm (label j) hinj ho (Q j) hfix σ x)) + M₀ + E₀ ∧
              M₀.rank ≤ bad.card * S.card ∧ ∀ y x, ‖E₀ y x‖ ≤ (1/2 : ℝ)^(M/4)) ∧
    let t' := 62*(g+1)+4
    let W := (m j:ℝ)*R^((d₀+2+t'+130:ℕ):ℝ)
    ∃ U : Matrix Y Y (D j),
      ((1 - U).rank : ℝ) * R^31 ≤ (Fintype.card Y : ℝ) * (2 * (cc:ℝ)) ∧
      (∀ {n' l' : ℕ} (x : ℝ) (digits : Fin (n'*l') × Bool → ℤ → List (Option F)),
        (∀ t' y, (digits t' y).length ≤ k * (3 * 2^k)) →
        Nonempty (WordSize (n := n') (l := l') x (fun i => Option.elim i 1 raw * U) digits W ((2:ℝ)^W))) ∧
      ∀ {m₁ : ℕ}
        (coord : Fin m₁ ≃ ↥(collapsedFull (↥((fullSelectionIndices (Fin k) (β × Fin l))ᶜ)) (Fin k → β)) × (Fin k → Letter (Fin n)))
        (active : T₀ → Fin m₁) (S₀ : AddSubgroup ((Fin k → Letter (Fin n)) → ZMod N)), 0 < m₁ →
        slot = (fun a => activeEmbedding e (targetGridKey (targetWord k h) coord (active a))) →
        u5RegisterJointResult (m₀ := m j) (k := k) (label j) hinj ho (Q j) hfix period t mark
          d₀ g cc (aux j) (fun _ => D₁) e coord active S₀ τ ζ side P Wmax ψ

theorem u5SharedBoxStage [IsAlgClosed Ω] [IsAlgClosed L] [IsUltrametricDist L]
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
    u5SharedBoxData (k := k) (m := m) (D := D) (Q := Q) (label := label) E R₀ params good period mark aux α := by
  have boxes := register_box_stage E eₚ v C B im him R₀ params good period exp hexp onto mark
    aux hscale p hn place heq rows bost f i hf hi hne hC count hggk hpos hk hdim fw size prime Z z disc hα roots sample
  unfold u5SharedBoxData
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
  intro R M N J P Wmax side β
  obtain ⟨hN,dat⟩ := dat
  refine ⟨hN,?_⟩
  intro nz ne
  letI : NumberField (D j) := towerNumberField K (D j)
  obtain ⟨bad,hbad,hQ,hinj,ho,hfix,ζ,hζ,hτ,letters⟩ := dat
  refine ⟨bad,hbad,hQ,hinj,ho,hfix,?_⟩
  intro τ ψ
  refine ⟨ζ,hζ,hτ,?_⟩
  intro T₀ r idx slot
  obtain ⟨raw,hboxes,hphys,U₀,hU,hw⟩ := letters idx slot
  refine ⟨raw,hboxes,hphys,U₀,hU,@hw,?_⟩
  intro m₁ coord active S hm₁ hslot
  subst slot
  have hJ : 0 < m j * ⌈R⌉₊^(k+65) :=
    Nat.mul_pos hm (pow_pos (Nat.ceil_pos.mpr (zero_lt_one.trans_le hR)) _)
  exact u5RegisterPhysicalJoint (m₀ := m j) (k := k) (label j) hinj ho (Q j) hfix period t mark
    (fun _ => D₁) (fun _ => hDM) hM (fun _ => hD) hword hp hbound idx coord active S τ ζ side P Wmax ψ
    hζ.pow_eq_one hτ hm₁ hR bad.card hbad hJ raw U₀ (hboxes S) hphys hU hw

theorem u5SharedBoxes (R₀ : E.points)
    (params : E.parameters (Fin n)) (good : chartGood params)
    [fin : ∀ r, FiniteDimensional K (D r)]
    (period : (Fin n → ℂ) ≃ₗ[ℂ] lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (mark : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (aux : ℕ → ℕ) (α : ℝ)
    (shared : u5SharedBoxData (k := k) (m := m) (D := D) (Q := Q) (label := label) E R₀ params good period mark aux α) :
    registerBoxData (k := k) (m := m) (D := D) (Q := Q) (label := label) E R₀ params good period mark aux α := by
  unfold registerBoxData
  intro t g l h
  obtain ⟨D₁,hD,cc,d₀,hd,run⟩ := shared
  refine ⟨cc,d₀,hd,?_⟩
  filter_upwards [run] with b₀ hb
  intro T hT s C₀ hC
  filter_upwards [hb T hT C₀ hC] with j hj
  intro R M N J P Wmax side β
  obtain ⟨hN,rest⟩ := hj
  refine ⟨hN,?_⟩
  intro nz ne
  letI : NumberField (D j) := towerNumberField K (D j)
  obtain ⟨bad,hbad,hQ,hinj,ho,hfix,ζ,hζ,hτ,letters⟩ := rest
  refine ⟨bad,hbad,hQ,hinj,ho,hfix,?_⟩
  intro τ ψ
  refine ⟨ζ,hζ,hτ,?_⟩
  intro T₀ r idx slot
  obtain ⟨raw,hboxes,hphys,U₀,hU,hw,_⟩ := letters idx slot
  exact ⟨raw,hboxes,hphys,U₀,hU,@hw⟩

theorem u5SharedJoint (R₀ : E.points)
    (params : E.parameters (Fin n)) (good : chartGood params)
    [fin : ∀ r, FiniteDimensional K (D r)]
    (period : (Fin n → ℂ) ≃ₗ[ℂ] lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (mark : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (aux : ℕ → ℕ) (α : ℝ)
    (shared : u5SharedBoxData (k := k) (m := m) (D := D) (Q := Q) (label := label) E R₀ params good period mark aux α) :
    u5RegisterJointData (k := k) (m := m) (D := D) (Q := Q) (label := label) E R₀ params good period mark aux α := by
  unfold u5RegisterJointData
  intro t g l h
  obtain ⟨D₁,hD,cc,d₀,hd,run⟩ := shared
  refine ⟨D₁,hD,cc,d₀,hd,?_⟩
  filter_upwards [run] with b₀ hb
  intro T hT s C₀ hC
  filter_upwards [hb T hT C₀ hC] with j hj
  intro R N P Wmax side β
  obtain ⟨hN,rest⟩ := hj
  refine ⟨hN,?_⟩
  intro nz ne
  letI : NumberField (D j) := towerNumberField K (D j)
  obtain ⟨bad,hbad,hQ,hinj,ho,hfix,ζ,hζ,hτ,letters⟩ := rest
  refine ⟨bad,hbad,hQ,hinj,ho,hfix,?_⟩
  intro τ ψ
  refine ⟨ζ,hζ,hτ,?_⟩
  intro I r m₁ idx coord active S hm₁
  let slot := fun a => activeEmbedding idx (targetGridKey (targetWord k h) coord (active a))
  obtain ⟨raw,hboxes,hphys,U₀,hU,hw,models⟩ := letters idx slot
  exact models coord active S hm₁ rfl

end Q484.Main

open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Classical TensorProduct NumberField Fin.CommRing
open MvPolynomial Matrix Module Asymptotics Q484.Criterion
namespace Q484.Main
open Q484.Arch Q484.TangentBase Q484.Spread Q484.Geometry Q484.Stopping Q484.Readout Q484.Scales Q484.Upper

variable {K Ω : Type} [Field K] [nf : NumberField K] [Field Ω] [CharZero Ω]
    [Algebra K Ω] [ac : IsAlgClosure K Ω] {A : AbelianVariety K}
    {n : ℕ} [Nonempty (Fin n)]
    {M : Type} [NontriviallyNormedField M] [CharZero M] [Algebra K M]
    [Algebra K ℂ] [Algebra Ω ℂ] [IsScalarTower K Ω ℂ]

set_option maxHeartbeats 20000000
set_option maxRecDepth 4096

open Topology Q484.Projection Q484.Projection.ProjectiveChart Q484.AddChange
attribute [local instance] sectionAlgebra

open Q484.PositiveSection Q484.Local Q484.Division
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

open Q484.MovingCompare Q484.Smooth Q484.FourierCut Q484.Tubes
open IsDedekindDomain
include ac nf in
theorem u5SharedRegisteredTower [IsAlgClosed M] [IsUltrametricDist M]
    (E : VectorExtension A) (R : E.points)
    (hdense : DenseRange (fun r : ℤ =>
      pointSupport A.variety (r • E.project (fieldSource K) R).toMul))
    (cd : CD17 A (E.project (fieldSource K) R) Ω)
    (params : E.parameters (Fin n)) (good : chartGood params)
    (exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ)
    (hexp : complexExponential E exp) (onto : Function.Surjective exp)
    (basis : Module.Basis (Fin n) ℤ exp.ker)
    (f : MvPolynomial (Fin n) ℚ) (p : ℕ) [Fact p.Prime]
    (eₚ : (Fin n → M) → E.ambientPoints M) (vₚ : Fin n → M)
    {base : fieldSource K ⟶ E.total} {J : Type} [Fintype J] (C : RegularChart E.total base J) (H : ℝ)
    (hn : ‖(p : M)‖ = (p : ℝ)⁻¹)
    (place : Ideal (𝓞 K)) [place.IsMaximal] [place.LiesOver (Ideal.span {(p : ℤ)})]
    (heq : place = markedPlace (algebraMap K M))
    (bost : ∀ σ : K →+* ℂ, letI := σ.toAlgebra; bostPeriods E)
    {Idx : Type} [Fintype Idx] (F : A.variety.left ⟶ space Idx K) (i₀ : Idx)
    [IsClosedImmersion F] (hf : F ≫ projection Idx K = A.variety.hom)
    (hi₀ : F ⁻¹ᵁ U K i₀ ≠ ⊥) (hne : Nonempty (F ⁻¹ᵁ U K i₀))
    (hC : C.U = E.projection.left ⁻¹ᵁ (F ⁻¹ᵁ U K i₀))
    (count : letI : IsAlgClosed Ω := IsAlgClosure.isAlgClosed K; powerTorsionSource K Ω)
    (hggk : GGKComparison (K := K) A)
    (hpos : 0 < n) (hdim : n = 2 * Module.finrank K (lieSpace A.variety A.origin))
    {Γ : Type} (planes : Q484.Spectral.PlanarInput Γ)
    (fw : ∀ (F : Type) [Field F] [NumberField F], complexBallApproximation F)
    (data : selectedTowerBound (Ω := Ω) E R params good exp basis f p eₚ vₚ C H) :
    registeredTower (Ω := Ω) E R params good exp basis f p eₚ vₚ C H := by
  letI : IsAlgClosed Ω := IsAlgClosure.isAlgClosed K
  unfold registeredTower
  intro V t τ power k d b
  obtain ⟨i,S,e,u,a,c,j,q,hi,hiC,hS,hk,hb,hτ,ker,hu,hU,he,hcmp,ha,read,hN,hD,h,
    L,hfin,hnorm,enum,hiL,roots,size,hfield,grow,Q,label,B,hB,hQ,hl,hdata,rows,scales,sampling,_⟩ := data
  letI : ∀ r, FiniteDimensional K (L r) := hfin
  letI : ∀ r, Normal K (L r) := hnorm
  letI : ∀ r, Fintype (L r ≃ₐ[K] L r) := enum
  have prime := (selected_bounds h).mono fun r hr =>
    (mt ((Fact.out : p.Prime).dvd_of_dvd_pow (n := k)) hr.2)
  have disc := grow.mono fun r hr => hr.2
  let Z := Q484.Division.divisionBoundConstant K S
  let z := k * (Fintype.card (Fin n) ^ 2 + Fintype.card (Fin n) + 1 + 1)
  have shared := u5SharedBoxStage E eₚ vₚ C H i hiC R params good e exp hexp onto u
    (fun r => degree b r (j r)) scales p hn place heq rows bost F i₀ hf hi₀ hne hC
    count hggk hpos hk hdim fw (by simpa only [Fintype.card_fin] using size) prime
    Z z disc (by positivity : 0 < 1/(b:ℝ)) roots sampling
  have boxes := u5SharedBoxes E R params good e u (fun r => degree b r (j r)) (1/(b:ℝ)) shared
  have joint := u5SharedJoint E R params good e u (fun r => degree b r (j r)) (1/(b:ℝ)) shared
  have phys := u5JointToPhysical E R params good e u (fun r => degree b r (j r))
    (1/(b:ℝ)) joint
  have prob := register_selected E R params good e u i hiC hk (d := d) rfl le_rfl h
    planes fw L Q Z z label B hB disc phys
  refine ⟨i,S,e,u,a,c,j,q,hi,hiC,hS,hk,hb,hτ,ker,hu,hU,he,hcmp,ha,read,hN,hD,h,
    L,hfin,hnorm,enum,hiL,roots,size,hfield,grow,Q,label,B,hB,hQ,hl,hdata,rows,scales,sampling,boxes,?_⟩
  exact register_four_tests E R hdense cd rfl h hb (fun r => ↥(L r)) Q label B hB hdata prob
    (lt_of_lt_of_le (by decide : 0 < 2) hk) hτ hU.ne_zero f a c _ (pow_ne_zero _ hU.ne_zero) ha read hN

end Q484.Main
