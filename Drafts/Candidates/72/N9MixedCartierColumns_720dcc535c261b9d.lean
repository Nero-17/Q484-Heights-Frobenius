import Q484.MixedFull.TowerArchPowerMixed
import Q484.MixedFull.MixedRowHeight
import Q484.General.MarkAutomorphism
import Q484.Local.ProjectiveDivisor
import Q484.Projection.VeroneseForms
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Division Q484.Readout Q484.Main Q484.Local Q484.Mixed Q484.General Q484.Projection.ProjectiveChart
open scoped CategoryTheory.MonObj Classical Fin.CommRing
namespace Q484.Local
set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 5000000 in
theorem n9MixedCartierColumns : open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Division Q484.Readout Q484.Main Q484.Local Q484.Mixed Q484.General Q484.Projection.ProjectiveChart in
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
      ∀ (Q : vectorPoints E T F) (b : Fin n ⊕ T → ZMod N) (x : FullGrid (Fin n ⊕ T) N),
      let bad := fun P : fieldRows E.total F =>
        ∃ y : Over.mk (fieldSpecMap K F) ⟶ D, y ≫ j = (projectAmbient E F P).toMul
      let clean := fun (R : fieldRows E.total F) (z : FullGrid (Fin n) N) =>
        ∀ k : Option (Fin n), ¬ bad (gridBlock R pureLabel z k)
      (∀ t : T, (gridBlock Q label x (some (.inr t))).1 =
        gridBlock 0 pureLabel (mixedHeightProj (some t) x) none) ∧
      ((∀ k, ¬ bad (gridBlock Q label x k).1) ↔
        clean Q.1 (mixedHeightProj none x) ∧ ∀ t : T, clean 0 (mixedHeightProj (some t) x)) ∧
      ((∀ k, ¬ bad (gridBlock 0 label (markAddEquiv b x) k).1) ↔
        clean 0 (markAddEquiv (fun i => b (.inl i)) (mixedHeightProj none x)) ∧
        ∀ t : T, clean 0 (mixedHeightProj (some t) x)) := by
  intro K field nf Ω fieldΩ charΩ algΩ algC algΩC tower A E T ft n N nz F label expE ker hl m f closed D j hc cut
  obtain ⟨pureLabel, hp, hi, _⟩ := towerPureLabel (E := E) F label expE ker hl
  refine ⟨pureLabel, hp, hi, ?_⟩
  intro Q b x bad clean
  have split (q : vectorPoints E T F) (y : FullGrid (Fin n ⊕ T) N) :
      (∀ k, ¬ bad (gridBlock q label y k).1) ↔
        clean q.1 (mixedHeightProj none y) ∧ ∀ t : T, clean 0 (mixedHeightProj (some t) y) := by
    constructor
    · intro h
      constructor
      · intro k
        cases k with
        | none => simpa [gridBlock, mixedHeightProj, hp] using h none
        | some i => simpa [gridBlock, mixedHeightProj, hp] using h (some (.inl i))
      · intro t k
        cases k with
        | none => simpa [gridBlock, mixedHeightProj, hp] using h (some (.inr t))
        | some i => simpa [gridBlock, mixedHeightProj, hp] using h (some (.inl i))
    · rintro ⟨h, ht⟩ k
      cases k with
      | none => simpa [gridBlock, mixedHeightProj, hp] using h none
      | some k =>
        cases k with
        | inl i => simpa [gridBlock, mixedHeightProj, hp] using h (some i)
        | inr t => simpa [gridBlock, mixedHeightProj, hp] using ht t none
  refine ⟨?_, split Q x, ?_⟩
  · intro t
    simp [gridBlock, mixedHeightProj, hp]
  · have center : mixedHeightProj none (markAddEquiv b x) =
        markAddEquiv (fun i => b (.inl i)) (mixedHeightProj none x) := by
      rw [markAddEquiv_apply, markAddEquiv_apply]
      <;> rfl
    have rest (t : T) : mixedHeightProj (some t) (markAddEquiv b x) =
        mixedHeightProj (some t) x := rfl
    simpa only [center, rest, Prod.fst_zero] using split 0 (markAddEquiv b x)

end Q484.Local
