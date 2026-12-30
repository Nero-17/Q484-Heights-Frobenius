import N9FixedCartierGridLift
import N9MixedCartierColumns
import Q484.Mixed.ReceivingVector
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Division Q484.Readout Q484.Main Q484.Local Q484.Mixed Q484.General Q484.Projection.ProjectiveChart
open scoped CategoryTheory.MonObj Classical Fin.CommRing
namespace Q484.Local
set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 6500000 in
theorem n9MixedCartierReceiving : open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Division Q484.Readout Q484.Main Q484.Local Q484.Mixed Q484.General Q484.Projection.ProjectiveChart in
open scoped CategoryTheory.MonObj Classical Fin.CommRing in
∀ {K : Type} [Field K] [NumberField K] {Ω : Type} [Field Ω] [CharZero Ω] [Algebra K Ω]
    [Algebra K ℂ] [Algebra Ω ℂ] [IsScalarTower K Ω ℂ]
    {A : AbelianVariety K} {E : VectorExtension A} {T : Type} [Fintype T]
    {n N : ℕ} [NeZero N] (F : IntermediateField K Ω)
    (label : (Fin n ⊕ T → ZMod N) →+ vectorPoints E T F)
    (expE : (Fin n → ℂ) →+ fieldRows E.total ℂ)
    (ker : ∀ z, expE z = 0 ↔ ∀ i, ∃ a : ℤ, z i = a)
    (hl : ∀ w, vectorEmbedding E T (towerPoints K Ω ℂ E.total) (algebraMap Ω ℂ)
      (vectorTower E T F Ω (label w)) = periodValue (complexProductExp expE) N w)
    {m : ℕ} (f : A.variety.left ⟶ space (Q484.Projection.Veronese.Coord (Fin m)) K)
    [IsClosedImmersion f] {D : Over (Spec (.of K))} (j : D ⟶ A.variety)
    (_hc : EffectiveCartierImmersion j.left) (_cut : HyperplaneCut f none j.left),
    ∃ pureLabel : (Fin n → ZMod N) →+ fieldRows E.total F,
      (∀ v, (label v).1 = pureLabel (fun i => v (.inl i))) ∧ Function.Injective pureLabel ∧
      ∀ {L : Type} [NormedField L] [Algebra K L] (σ : F →ₐ[K] L)
        {base : fieldSource K ⟶ E.total} {J : Type} [Fintype J]
        (C : RegularChart E.total base J),
        C.U = E.projection.left ⁻¹ᵁ (f ⁻¹ᵁ U K none) →
        ∀ (Q : vectorPoints E T F) (b : Fin n ⊕ T → ZMod N) (x : FullGrid (Fin n ⊕ T) N),
        let clear := fun P : fieldRows E.total L =>
          ¬ ∃ y : Over.mk (fieldSpecMap K L) ⟶ D, y ≫ j = (projectAmbient E L P).toMul
        let allClear := fun (q : vectorPoints E T F) (w : FullGrid (Fin n ⊕ T) N) =>
          ∀ k, clear (receivingVector E T σ (gridBlock q label w k)).1
        let atPure := fun (q : fieldRows E.total F) (w : FullGrid (Fin n) N) =>
          ∀ k, clear (receivingPoints E σ (gridBlock q pureLabel w k))
        let z := mixedHeightProj none x
        let marked := markAddEquiv (fun i => b (.inl i)) z
        (allClear Q x ∧ allClear 0 (markAddEquiv b x) ↔
          atPure Q.1 z ∧ atPure 0 marked ∧ ∀ t : T, atPure 0 (mixedHeightProj (some t) x)) ∧
        (allClear Q x ∧ allClear 0 (markAddEquiv b x) ↔
          chartKeep C Q.1 pureLabel z ∧ chartKeep C 0 pureLabel marked ∧
          ∀ t : T, chartKeep C 0 pureLabel (mixedHeightProj (some t) x)) := by
  intro K field nf Ω fieldΩ charΩ algΩ algC algΩC tower A E T ft n N nz F label expE ker hl m f closed D j hc cut
  obtain ⟨pureLabel, hp, hi, columns⟩ :=
    n9MixedCartierColumns (E := E) F label expE ker hl f j hc cut
  refine ⟨pureLabel, hp, hi, ?_⟩
  intro L normL algL σ base J fj C hC Q b x clear allClear atPure z marked
  let : IsClosedImmersion j.left := hc.1
  let safe := fun P : fieldRows E.total F =>
    ¬ ∃ y : Over.mk (fieldSpecMap K F) ⟶ D, y ≫ j = (projectAmbient E F P).toMul
  have transfer (P : fieldRows E.total F) :
      clear (receivingPoints E σ P) ↔ safe P := by
    apply not_congr
    exact (relativeChartLift_iff j f none cut
      (projectAmbient E L (receivingPoints E σ P)).toMul).trans
      ((not_congr (receiving_chart_iff E f none σ P)).trans
        (relativeChartLift j f none cut (projectAmbient E F P).toMul).symm)
  have mixed (q : vectorPoints E T F) (w : FullGrid (Fin n ⊕ T) N) :
      allClear q w ↔ ∀ k, safe (gridBlock q label w k).1 :=
    forall_congr' fun k => transfer (gridBlock q label w k).1
  have pureGrid (q : fieldRows E.total F) (w : FullGrid (Fin n) N) :
      atPure q w ↔ ∀ k, safe (gridBlock q pureLabel w k) :=
    forall_congr' fun k => transfer (gridBlock q pureLabel w k)
  have keep (q : fieldRows E.total F) (w : FullGrid (Fin n) N) :
      chartKeep C q pureLabel w ↔ ∀ k, safe (gridBlock q pureLabel w k) :=
    ((n9FixedCartierGridLift E f j hc cut).2 q pureLabel σ w).2 C hC
  obtain ⟨_, left, right⟩ := columns Q b x
  have joint : allClear Q x ∧ allClear 0 (markAddEquiv b x) ↔
      (∀ k, safe (gridBlock Q.1 pureLabel z k)) ∧
      (∀ k, safe (gridBlock 0 pureLabel marked k)) ∧
      ∀ t : T, ∀ k, safe (gridBlock 0 pureLabel (mixedHeightProj (some t) x) k) := by
    rw [mixed, mixed]
    exact (and_congr left right).trans
      ⟨fun h => ⟨h.1.1, h.2.1, h.1.2⟩, fun h => ⟨⟨h.1, h.2.2⟩, ⟨h.2.1, h.2.2⟩⟩⟩
  constructor
  · exact joint.trans (and_congr (pureGrid Q.1 z).symm
      (and_congr (pureGrid 0 marked).symm
        (forall_congr' fun t => (pureGrid 0 (mixedHeightProj (some t) x)).symm)))
  · exact joint.trans (and_congr (keep Q.1 z).symm
      (and_congr (keep 0 marked).symm
        (forall_congr' fun t => (keep 0 (mixedHeightProj (some t) x)).symm)))

end Q484.Local
