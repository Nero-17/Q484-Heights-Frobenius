import U8MarkedZeroCommonWeight
import U8MarkedZeroSigmaRows
import U8OriginalSampleIncidenceCertificate
import U8OriginalSampleLiftIndex
import U8SameSampleRegularCounts
import Q484.MixedFull.TowerArithmeticRegular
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
open Finset

theorem u8IncidenceSameSampleTowerArithmetic : (open CategoryTheory AlgebraicGeometry Filter Q484.QuantTheta Q484.ChartPhysical Q484.Division Q484.Local Q484.ChartFull Q484.Scales Q484.PositiveSection Q484.Smooth Q484.Geometry Q484.Projection Q484.Projection.ProjectiveChart Matrix MvPolynomial Q484.TangentBase Q484.Spread Q484.Arch Q484.Readout Q484.ReceivingFull Q484.Main Q484.Mixed Q484.CompareFull Q484.Tubes Q484.FourierCut Q484.MovingCompare Q484.Stopping NumberField IsDedekindDomain Q484.General NormedSpace Finset in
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
    (hdim : Module.finrank K (lieSpace A.variety A.origin) = g),
    ∀ {n N : ℕ} [NeZero N] (_ : n = 2*g) (_ : ¬ p ∣ N)
    {T : Type} [Fintype T] [DecidableEq T]
    (R : E.points × Additive (T → Kˣ)) (F : IntermediateField K Ω)
    (expE : (Fin n → ℂ) →+ fieldRows E.total ℂ) (onto : Function.Surjective expE)
    (ker : ∀ z, expE z = 0 ↔ ∀ i, ∃ a : ℤ, z i = a)
    (Q : vectorPoints E T F) (hQ : N • Q = vectorMarked E T R)
    (label : (Fin n ⊕ T → ZMod N) →+ vectorPoints E T F)
    (hl : ∀ w, vectorEmbedding E T (towerPoints K Ω ℂ E.total) (algebraMap Ω ℂ)
      (vectorTower E T F Ω (label w)) = periodValue (complexProductExp expE) N w)
    (hi : Function.Injective label) (ho : ∀ y, N • y = 0 → ∃ w, label w = y)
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
    (τ : F →ₐ[K] ℂ)
    (bix : Fin dim ≃ Fin n ⊕ T)
    (ιe : Fin l ≃ Letter (Fin n ⊕ T))

    (zero : ep 0 = 0)
    (add : ∀ s t : Fin n → L, ‖s‖ ≤ δ → ‖t‖ ≤ δ → ep (s + t) = ep s + ep t)
    (hd : 0 < δ) (hd1 : δ ≤ 1) (hv : ∀ u, ‖Sum.elim v ww u‖ ≤ δ/2)
    (bound : ∀ Y : E.ambientPoints L, N • Y = 0 →
        inChart ((projectAmbient E L Y).toMul.left ≫ f) i →
        ∀ t : L, ‖t‖ ≤ 1 → rowBound E C.U C.coord B (Y + ep (t • v))),

    ∀ (hw : ∀ i, ‖ww i‖ ≤ (p:ℝ)⁻¹/2)
    (v₀ : Ideal (𝓞 K)) [v₀.IsMaximal] [v₀.LiesOver (Ideal.span {(p : ℤ)})]
    [NumberField F] (m d c w : ℕ) (t₀ : Fin l)
    (hh : B ≤ (2:ℝ)^(smoothR m)) (hiδ : δ⁻¹ ≤ (2:ℝ)^(smoothR m))
    (hpr : (p:ℝ) ≤ (2:ℝ)^(smoothR m)),
    let places := receivingPlaces F v₀
    let Kv := fun z : ↥places => receiveField F p v₀ ((receivingIndex F v₀).symm z)
    let embed := fun z : ↥places => algebraMap F (Kv z)
    ∀ (φ : ∀ z, Kv z →+* L) (point : ∀ z, Fin n ⊕ T → Kv z)
    (isom : ∀ t x, ‖φ t x‖ = ‖x‖)
    (hpoint : ∀ t j, φ t (point t j) = Sum.elim v ww j)
    (hbase : ∀ t a, φ t (embed t (algebraMap K F a)) = algebraMap K L a)
    (pureLabel : (Fin n → ZMod N) →+ E.ambientPoints F)
    (hpure : ∀ v, (label v).1 = pureLabel (fun i => v (.inl i)))
    {P : Type} [Fintype P] [DecidableEq P] [Nonempty P]
    (hsize : Fintype.card P = ⌈smoothR m^31⌉₊^2)
    {cSel c₀ e₀ height Cinc : ℕ} {H₀ G : ℝ}
    (sel : gridSelection (E := E) C Q.1 pureLabel v₀ p g (Fintype.card P) cSel e₀ height Cinc H₀ G)
    (hcg : Fintype.card (Option (Fin n)) * g ≤ cSel)
    (hsel : cSel ≤ 2*c₀) (hcount : (Fintype.card T+1)*(2*c₀) ≤ c)
    (q₁ : ℕ) (accept₁ : ↥(primesOverFinset v₀ (𝓞 F)) → FullGrid (Fin n) N → Prop)
    (hq₁ : 0 < q₁)
    (ht₁ : 3 * ((((receivingPlaces F v₀).card + Fintype.card (InfinitePlace F)) *
      Fintype.card (FullGrid (Fin n) N)) * (Fintype.card P).choose cSel) < q₁^cSel)
    (ha₁ : ∀ u (x : FullGrid (Fin n) N), (univ.filter fun a : Option (Fin n) → Fin n → ZMod N =>
      ¬ accept₁ u (x + gridTorsionEmbed (Fin n) N a)).card * q₁ ≤
        Fintype.card (Option (Fin n) → Fin n → ZMod N))
    (Hf : ℝ)
    (budget : H₀ * (1 + Real.log N) + (Fintype.card (Option (Fin n)) : ℝ) *
      ((Fintype.card P).choose (g+1) : ℝ) * G ≤ Hf - Real.log N)
    (b : ↥(primesOverFinset v₀ (𝓞 F)) → Fin n → ZMod N)
    (σ : ↥(primesOverFinset v₀ (𝓞 F)) → (F →ₐ[K] L))
    (hσ : ∀ u a, ‖σ u a‖ = ‖algebraMap F (receiveField F p v₀ u) a‖)
    (ry : ∀ u y, accept₁ u y → ∀ j, rowBound E C.U C.coord B
      (receivingPoints E (σ u) (gridBlock 0 pureLabel y j)))
    (rx : ∀ u x, accept₁ u (discShear (b u) x) → ∀ j, rowBound E C.U C.coord B
      (receivingPoints E (σ u) (gridBlock Q.1 pureLabel x j)))
    (hB : (N:ℝ)^height ≤ Real.exp (smoothR m^2))
    (hm : 1 ≤ m) (hR : 5 ≤ smoothR m) (r : ℕ) (hw₀ : r+r+1 ≤ w)
    (hw' : 41 ≤ r) (hdr : d+3 ≤ r)
    (hG : 0 ≤ (Hf - Real.log N) + (Hf - Real.log N) + Real.log N + Real.log (max 1 B))
    (hG' : (Hf - Real.log N) + (Hf - Real.log N) + Real.log N + Real.log (max 1 B) ≤ smoothR m^w)
    (hheight : ∀ y, jointEnvelope (K := F) (fun z => ∃ i, trueVectorTuple bix C label Q y i = z) (smoothR m^2)),
    towerArithmetic C bix ιe D p v₀ m d c w label Q) := by
  intro K Ω L I fk nk fo co fl cl akl ako akc aoc skoc
  intro A E hM ao aol skol ul fi f fc al complete p prime normed fw i hn g hg hdim
  intro n N inst hdg hp T ft dt R F expE onto ker Q hQ label hl hi ho ep v ww hs
  intro ρ fr dim l base params good C B δ D ctrl hD τ bix ιe zero add hd hd1 hv bound
  intro hw v₀ hmax hover nF m d c w t₀ hh hiδ hpr places Kv embed φ point isom hpoint hbase
  intro pureLabel hpure P fp dp np hsize cSel c₀ e₀ height Cinc H₀ G sel hcg hsel hcount
  intro q₁ accept₁ hq₁ ht₁ ha₁ Hf budget b σ hσ ry rx hB hm hR r hw₀ hw' hdr hG hG' hheight
  have hTor : Fintype.card (Fin n → ZMod N) = N^(2*g) := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin, hdg]
  obtain ⟨loci,t,S,archQ,ht₀,hinj,himage,hne,hcard,haccept,harch,hheightQ,cert⟩ :=
    u8OriginalSampleIncidenceCertificate (E := E) (T := P) C Q.1 pureLabel v₀ p sel
      rfl hg hTor hcg q₁ accept₁ hq₁ ht₁ ha₁
  let incidence := (powersetCard (g+1) (univ : Finset P)).biUnion
    (fun J => incidenceSamples J (productLoci (loci J)))
  obtain ⟨goodAt,hgood⟩ :=
    Q484.Local.u8MarkedZeroCommonWeight (E := E) C Q.1 pureLabel (receivingPlaces F v₀)
      g incidence (H₀ * (1 + Real.log N)) G Hf budget cert
  obtain ⟨weight,paid,hweight,hcost,_,_,_,_,hval⟩ := hgood.2 t ht₀ hinj
  obtain ⟨hne',hcard',_⟩ := u8OriginalSampleLiftIndex (m := m) T t S hinj himage hne hcard hsize
  obtain ⟨hreal,_,_,hfinite,_,hinfinite⟩ :=
    u8SameSampleRegularCounts (E := E) v₀ C Q.1 pureLabel T t S himage b accept₁ archQ
      (goodAt t) g c₀ c m height (hcg.trans hsel) hcount
      (fun u x => (haccept u x).trans hsel) (fun u x => (harch u x).trans hsel)
      hheightQ hB (hgood.1 t ht₀ hinj)
  have hrows := u8MarkedZeroSigmaRows (E := E) p v₀ σ hσ C B Q.1 pureLabel b accept₁ ry rx
  let proj := fun (s : Bool) (y : FullGrid (Fin n) N) => if s then ((0 : Fin N),y.2) else y
  let ac := fun (s : Bool) (z : ↥(receivingPlaces F v₀)) (y : FullGrid (Fin n) N) =>
    let u := (receivingIndex F v₀).symm z
    accept₁ u (if s then y else discShear (b u) y)
  let other := fun (s : Bool) (z : FinitePlace F) (y : FullGrid (Fin n) N) => goodAt t z (proj s y)
  let both := fun sw : Bool × InfinitePlace F => fun y => archQ sw.2 (proj sw.1 y)
  refine towerArithmeticRegular (Ω:=Ω) (p:=p) E hM f fw i hn g hg hdim hdg hp R F expE onto ker
    Q hQ label hl hi ho ep v ww hs ctrl hD τ bix ιe zero add hd hd1 hv bound hw v₀
    m d c w t₀ hh hiδ hpr φ point isom hpoint hbase pureLabel hpure both
    (S.map (mixedHeightLift T)) hne' hcard' ac other (fun _ => Hf - Real.log N)
    (fun s z y hy => (hrows z s y hy).1)
    (fun s => ⟨weight,hweight,hcost,hval s⟩)
    (fun z s y hy => (hrows z s y hy).2)
    hm hR r hw₀ hw' hdr hG hG' hheight hreal ?_ ?_
  · intro z x
    refine le_trans (Finset.card_le_card ?_) (hfinite z x)
    intro y hy
    simp only [Finset.mem_filter] at hy ⊢
    exact hy
  · intro z x
    refine le_trans (Finset.card_le_card ?_) (hinfinite z x)
    intro y hy
    simp only [Finset.mem_filter] at hy ⊢
    exact hy

end Q484.QuantTheta
