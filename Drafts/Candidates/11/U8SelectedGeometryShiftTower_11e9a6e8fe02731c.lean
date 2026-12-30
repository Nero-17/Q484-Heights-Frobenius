import U8SelectedLayerMarkedGridMatrix
import U8ActualShiftTowerEventually
import Q484.Scales.Paper
import Q484.MixedFull.TowerArchPowerMixed
open Finset
open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Classical
namespace Q484.QuantTheta
open Q484.ChartPhysical Q484.Division Q484.Local
open Q484.ChartFull
open Q484.Scales Q484.PositiveSection Q484.Smooth Q484.Geometry Q484.Projection Q484.Projection.ProjectiveChart Matrix MvPolynomial
  Q484.TangentBase Q484.Spread Q484.Arch Q484.Readout
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency true

open Q484.ReceivingFull Q484.Main Q484.Mixed
open Q484.CompareFull Q484.QuantTheta
open Q484.Tubes Q484.FourierCut
local notation "ω" => (2 * Real.pi * Complex.I : ℂ)

open Q484.MovingCompare Q484.Stopping NumberField IsDedekindDomain
open scoped NumberField
set_option maxHeartbeats 9000000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 8192

open Q484.General
open scoped Fin.CommRing
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 20000000

open NormedSpace
open Q484.AddChange Q484.AddSection Q484.AddGraph
set_option backward.isDefEq.respectTransparency false

theorem u8SelectedGeometryShiftTower : (open CategoryTheory AlgebraicGeometry Filter Q484.QuantTheta Q484.ChartPhysical Q484.Division Q484.Local Q484.ChartFull Q484.Scales Q484.PositiveSection Q484.Smooth Q484.Geometry Q484.Projection Q484.Projection.ProjectiveChart Matrix MvPolynomial Q484.TangentBase Q484.Spread Q484.Arch Q484.Readout Q484.ReceivingFull Q484.Main Q484.Mixed Q484.CompareFull Q484.Tubes Q484.FourierCut Q484.MovingCompare Q484.Stopping NumberField IsDedekindDomain Q484.General NormedSpace Finset Q484.AddChange Q484.AddSection Q484.AddGraph in
open scoped CategoryTheory.MonObj Classical NumberField Fin.CommRing in
∀ {K Ω L I : Type} [Field K] [NumberField K] [Field Ω] [CharZero Ω]
    [NontriviallyNormedField L] [CharZero L] [Algebra K L] [Algebra K Ω]
    [Algebra K ℂ] [Algebra Ω ℂ] [IsScalarTower K Ω ℂ]
    {A : AbelianVariety K} (E : VectorExtension A) (hM : A.MilneFiniteFlat)
    [IsAlgClosed Ω] [Algebra Ω L] [IsScalarTower K Ω L] [IsUltrametricDist L]
    [Fintype I] (f : A.variety.left ⟶ space I K) [IsClosedImmersion f]
    [IsAlgClosed L] [CompleteSpace L] {p : ℕ} [Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    (fw : geometricIntersectionInput K L)
    (i : I) (hn : Nonempty (f ⁻¹ᵁ U K i)) (g : ℕ) (hg : 0 < g)
    (hdim : Module.finrank K (lieSpace A.variety A.origin) = g)
    {n : ℕ} (hdg : n = 2*g) {T : Type} [Fintype T] [DecidableEq T]
    (R : E.points × Additive (T → Kˣ))
    (expE : (Fin n → ℂ) →+ fieldRows E.total ℂ) (onto : Function.Surjective expE)
    (ker : ∀ z, expE z = 0 ↔ ∀ i, ∃ a : ℤ, z i = a)
    (ep : (Fin n → L) → E.ambientPoints L) (v : Fin n → L) (ww : T → L)
    (hs : ∀ n : ℕ, ¬ p ∣ n → ∃ z : vectorPoints E T L,
      n • z = vectorMarked E T R ∧ ∀ j : ℕ,
      (j • z).1 = ep (((j : L) / (n : L)) • v) ∧
      ∀ i, ((j • z).2.toMul i : L) = exp (((j : L) / (n : L)) * ww i))
    {ρ : Type} [Fintype ρ] {dim l : ℕ}
    {base : fieldSource K ⟶ E.total}
    {params : E.parameters (Fin n)} {good : chartGood params}
    {C : RegularChart E.total base ρ} {B δ : ℝ}
    {D : Fin n → Γ(E.total.left,C.U) → Γ(E.total.left,C.U)}
    (ctrl : jetControl E params good ep C B δ)
    (hD : SectionDirectionsL (E := E) C params good D)
    (bix : Fin dim ≃ Fin n ⊕ T)
    (ιe : Fin l ≃ Letter (Fin n ⊕ T))

    (zero : ep 0 = 0)
    (add : ∀ s t : Fin n → L, ‖s‖ ≤ δ → ‖t‖ ≤ δ → ep (s + t) = ep s + ep t)
    (hd : 0 < δ) (hd1 : δ ≤ 1) (hv : ∀ u, ‖Sum.elim v ww u‖ ≤ δ/2)
    (hw : ∀ i, ‖ww i‖ ≤ (p:ℝ)⁻¹/2)
    (v₀ : Ideal (𝓞 K)) [v₀.IsMaximal] [v₀.LiesOver (Ideal.span {(p : ℤ)})]
    (he : f ≫ projection I K = A.variety.hom)
    (hU : C.U = E.projection.left ⁻¹ᵁ (f ⁻¹ᵁ U K i))
    (count : powerTorsionSource K Ω) (hggk : GGKComparison (K:=K) A)
    (hsil : SilvermanHeight (K:=K) A)
    [IsScalarTower ℚ ℚ_[p] L] [Nonempty (Fin n ⊕ T)]
    (logmap : E.points →+ ((Fin n) → L)) (hnlog : E.normalizedLog p params logmap)
    (logG : Kˣ →* Multiplicative L) (hlogG : NormalizedLog p (algebraMap K L) logG)
    (hvlog : logmap R.1 = v) (hwlog : (fun i => (logG (R.2.toMul i)).toAdd) = ww)
    (P : MvPolynomial ((Fin n) ⊕ T) ℚ)
    (hz : aeval (Sum.elim (logmap R.1) (fun i => (logG (R.2.toMul i)).toAdd)) P = 0)
    (hnorm : ‖(p : L)‖ = (p : ℝ)⁻¹)
    (hc : E.goodParameters params)
    (bost : ∀ σ : K →+* ℂ, letI := σ.toAlgebra; bostPeriods E)
    (hiU : f ⁻¹ᵁ U K i ≠ ⊥),
    let fieldPower := n^2+n+1+Fintype.card T+1
    ∃ (ε : ℝ) (height : ℕ), 0 < ε ∧ ε ≤ 1 ∧
    let c₀ := (Fintype.card T+1)*(2*markedSampleCount n g fieldPower ε)
    ∀ {k windowB stageD : ℕ} {τ₀ : ℂ} {matrix₀ : Matrix ((Fin n) ⊕ T) ((Fin n) ⊕ T) ℂ} {y u : (Fin n) ⊕ T → ℂ}
    {j q : ℕ → ℕ} {δsel : ℝ}
    (sel : ∀ᶠ r in atTop, SelectedAt k τ₀ matrix₀ y p windowB stageD r (j r) (q r))
    (data : BoundedWitness (L := Ω) E T (Fin n) R expE u k p windowB stageD τ₀ matrix₀ y j q δsel)
    (hn' : 0 < n) (hk : 0 < k) (hwindow : 0 < windowB),
    let H := fun r => stageSystem k τ₀ matrix₀ y stageD (level windowB stageD) (cutoff windowB) r (j r)
    let pool := fun r => primeWindowSet (window windowB r (j r))
    ∃ W : Finset ℕ, (∀ a ∈ W, Nat.Prime a) ∧ ∃ fields : ℕ → IntermediateField K Ω,
    ∃ (_nf : ∀ r, NumberField (fields r)) (_fin : ∀ r, FiniteDimensional K (fields r)),
    ∀ (d c w : ℕ) (_ : c₀ ≤ c)
      (_ : max 41 (d+3) + max 41 (d+3) + 1 ≤ w) (_ : 64*(g+5)+1 ≤ w),
    ∀ᶠ r in atTop,
    let D₀ := fields r
    letI : NumberField D₀ := _nf r
    letI : FiniteDimensional K D₀ := _fin r
    let N := (sampledIndex (H r) (pool r) (q r)) ^ k
    let e := Fintype.card (Fin n) ^ 2 + Fintype.card (Fin n) + 1 + Fintype.card T
    Module.finrank K D₀ ≤ N ^ e ∧ unramifiedOutside K D₀ (W ∪ N.primeFactors) ∧
    (Module.finrank ℚ D₀ : ℝ) + Q484.Division.rootDiscr D₀ ≤ divisionBoundConstant K W * (N : ℝ) ^ (e + 1) ∧
    0 < N ∧ ¬ p ∣ N ∧ ∃ Q : vectorPoints E T D₀, N • Q = vectorMarked E T R ∧
    vectorEmbedding E T (towerPoints K Ω ℂ E.total) (algebraMap Ω ℂ)
      (vectorTower E T D₀ Ω Q) = complexProductExp expE ((N : ℂ)⁻¹ • u) ∧
    ∃ label : ((Fin n) ⊕ T → ZMod N) →+ vectorPoints E T D₀,
    (∀ a, vectorEmbedding E T (towerPoints K Ω ℂ E.total) (algebraMap Ω ℂ)
      (vectorTower E T D₀ Ω (label a)) = periodValue (complexProductExp expE) N a) ∧
    Function.Injective label ∧ (∀ t, N • t = 0 → ∃ a, label a = t) ∧
    Module.finrank ℚ D₀ ≤ N ^ fieldPower ∧
    let m := sampledIndex (H r) (pool r) (q r)
    let q₁ := ⌊(N:ℝ)^ε⌋₊
    ∀ [NeZero N] (τ : D₀ →ₐ[K] ℂ)
    (bound : ∀ Y : E.ambientPoints L, N • Y = 0 →
        inChart ((projectAmbient E L Y).toMul.left ≫ f) i →
        ∀ t : L, ‖t‖ ≤ 1 → rowBound E C.U C.coord B (Y + ep (t • v))),

    let places := receivingPlaces D₀ v₀
    let Kv := fun z : ↥places => receiveField D₀ p v₀ ((receivingIndex D₀ v₀).symm z)
    let embed := fun z : ↥places => algebraMap D₀ (Kv z)
    ∀ (φ : ∀ z, Kv z →+* L) (point : ∀ z, Fin n ⊕ T → Kv z)
    (isom : ∀ t x, ‖φ t x‖ = ‖x‖)
    (hpoint : ∀ t j, φ t (point t j) = Sum.elim v ww j)
    (hbase : ∀ t a, φ t (embed t (algebraMap K D₀ a)) = algebraMap K L a),
    ∃ (pureLabel : (Fin n → ZMod N) →+ E.ambientPoints D₀),
    (∀ v, (label v).1 = pureLabel (fun i => v (.inl i))) ∧ Function.Injective pureLabel ∧
    ∃ (arch : InfinitePlace D₀ → FullGrid (Fin n) N → Prop),
    (∀ w (x : FullGrid (Fin n) N), (univ.filter fun a : Option (Fin n) → Fin n → ZMod N =>
      ¬ arch w (x + gridTorsionEmbed (Fin n) N a)).card * q₁ ≤
      Fintype.card (Option (Fin n) → Fin n → ZMod N)) ∧
    (∀ w x, arch w x → rowHeight C Q.1 pureLabel x w.embedding ≤ (N:ℝ)^height) ∧
    ∃ (z : vectorPoints E T L) (σ : ↥(primesOverFinset v₀ (𝓞 D₀)) → (D₀ →ₐ[K] L))
      (offset : ↥(primesOverFinset v₀ (𝓞 D₀)) → Fin n ⊕ T → ZMod N)
      (accept₁ : ↥(primesOverFinset v₀ (𝓞 D₀)) → FullGrid (Fin n) N → Prop),
      let b := fun u (i : Fin n) => offset u (.inl i)
      N • z = vectorMarked E T R ∧
      (∀ j : ℕ, (j • z).1 = ep (((j : L) / (N : L)) • v)) ∧
      (∀ (w : ↥places) a, σ ((receivingIndex D₀ v₀).symm w) a = φ w (embed w a)) ∧
      (∀ u a, ‖σ u a‖ = ‖algebraMap D₀ (receiveField D₀ p v₀ u) a‖) ∧
      (∀ u (j : ℕ) a, receivingVector E T (σ u) (j • Q + label a) =
        j • z + receivingVector E T (σ u) (label (a + j • offset u))) ∧
      (∀ u, receivingPoints E (σ u) Q.1 - z.1 = receivingPoints E (σ u) (pureLabel (b u))) ∧
      (∀ u (x : FullGrid (Fin n) N), (univ.filter fun a : Option (Fin n) → Fin n → ZMod N =>
        ¬ accept₁ u (x + gridTorsionEmbed (Fin n) N a)).card * q₁ ≤
        Fintype.card (Option (Fin n) → Fin n → ZMod N)) ∧
      (∀ u y, accept₁ u y → ∀ j, rowBound E C.U C.coord B
        (receivingPoints E (σ u) (gridBlock 0 pureLabel y j))) ∧
      (∀ u x, accept₁ u (discShear (b u) x) → ∀ j, rowBound E C.U C.coord B
        (receivingPoints E (σ u) (gridBlock Q.1 pureLabel x j))) ∧
      towerArithmetic C bix ιe D p v₀ m d c w label Q) := by
  intro K Ω L I fk nk fo co fl cl akl ako akc aoc skoc
  intro A E hM ao aol skol ul fi f fc al complete p prime normed fw i hn g hg hdim
  intro n hdg T ft dt R expE onto ker ep v ww hs ρ fr dim l base params good C B δ D ctrl hD
  intro bix ιe zero add hd hd1 hv hw v₀ hmax hover he hU count hggk hsil
  intro towerL ne logmap hnlog logG hlogG hvlog hwlog P hz hnorm
  intro hc bost hiU fieldPower
  have hnpos : 0 < n := by omega
  have hC : (E.projection.left ≫ f) ⁻¹ᵁ U K i ≤ C.U := by rw [hU]; exact le_rfl
  obtain ⟨ε,height,hε,hε',harch⟩ := towerArchPowerMixed (Ω:=Ω) C R params hc bost f i hiU hC hnpos
  refine ⟨ε,height,hε,hε',?_⟩
  intro c₀ k windowB stageD τ₀ matrix₀ y u j q δsel sel data hn' hk hwindow H pool
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.1 harch
  obtain ⟨_,_,_,_,_,_,selected⟩ :=
    u8SelectedLayerMarkedGridMatrix E hM R expE onto ker ep v ww hs params logmap hnlog
      logG hlogG hvlog hwlog P hz hnorm sel data f he i C hU count hn g hg hdim hggk
      v₀ hn' hk hwindow hε hε' height 0 B
  obtain ⟨W,hW,fields,nf,fin,facts⟩ := selected
  refine ⟨W,hW,fields,nf,fin,?_⟩
  intro d c w hcount hw₀ hw₁
  have actual := u8ActualShiftTowerEventually (Ω:=Ω) (p:=p) E hM f fw i hn g hg hdim
    hdg R expE onto ker ep v ww hs ctrl hD bix ιe zero add hd hd1 hv hw v₀ he hU count hggk hsil
    (selected_scales hwindow sel).1 hk d c w fieldPower height (ιe.symm (.inl ())) hε hε'
    hcount hw₀ hw₁
  filter_upwards [facts,actual,(selected_scales hwindow sel).1.m_top.eventually
    (eventually_ge_atTop N₀)] with r hr ar hj
  intro D₀
  letI : NumberField D₀ := nf r
  letI : FiniteDimensional K D₀ := fin r
  intro N e
  obtain ⟨hrel,hu,hdisc,hpos,hp,Q,hQ,hval,label,hlab,hi,ho,hF,_⟩ := hr
  refine ⟨hrel,hu,hdisc,hpos,hp,Q,hQ,hval,label,hlab,hi,ho,hF,?_⟩
  intro m q₁ inst τ bound places Kv embed φ point isom hpoint hbase
  have hN : N₀ ≤ N := hj.trans (Nat.le_self_pow hk.ne' _)
  obtain ⟨pureLabel,hpure,hip,arch⟩ := hN₀ N hN D₀ Q hQ label expE ker hlab
  obtain ⟨arch',har,hheight⟩ := arch (q:=q₁) le_rfl
  refine ⟨pureLabel,hpure,hip,arch',har,hheight,?_⟩
  exact ar hp D₀ hF τ Q hQ label hlab hi ho bound φ point isom hpoint hbase pureLabel hpure
    arch' har hheight

end Q484.QuantTheta
