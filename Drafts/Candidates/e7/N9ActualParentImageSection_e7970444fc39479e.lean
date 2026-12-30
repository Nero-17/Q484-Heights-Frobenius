import Mathlib
import JMapSevenN9FiniteCosetCuts
import N9ActualProductMilneTerminal
import N9ReducedFullChartPrefixPurity
import N9ActualCosetCutsPrefixPurity
import N9PureParentAvoidance
import N9ActualCosetAllParentAvoidance
import N9PrefixComponentParentLift
import N9ReducedParentImage
import N9ActualChartSectionNonzero

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 600000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 8192
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry in
open Q484.Projection.ProjectiveChart TopologicalSpace Topology in
open scoped CategoryTheory.MonObj Classical ENat in
open Q484.Local in
theorem Q484.Local.n9ActualParentImageSection :
∀ {L I : Type} [Field L] [Finite I] {K : Type} [Field K] [NumberField K] [CharZero L] [IsAlgClosed L]
    (A : AbelianVariety K) (s : Spec (.of L) ⟶ Spec (.of K)) (k : ℕ)
    (hM : A.MilneFiniteFlat)
    (e : (n9FWActualAbelian A s k).variety.left ⟶ space I L) [IsClosedImmersion e]
    (he : e ≫ projection I L = (n9FWActualAbelian A s k).variety.hom)
    (W : Set (fwBase A s k)) (hw : IsClosed W) (hi : IsIrreducible W)
    (a : ℕ) (hd : topologicalKrullDim W = a) (N : ℕ) (hN : 0 < N)
    (b : Fin k → (Over.mk s ⟶ A.variety)),
    letI := MvPolynomial.weightedGradedAlgebra L (1 : I → ℕ)
    let B := n9FWActualAbelian A s k
    let F := (B.multiplication N).left ≫ e
    let y := (fwPointEquiv A s k (CategoryTheory.Limits.Pi.lift b)).left ≫ F
    let good := fun f : grading I L 1 => f.val ≠ 0 ∧
      y (⊥ : PrimeSpectrum L) ∉ Proj.basicOpen (grading I L) f.val
    let cut := fun f : grading I L 1 =>
      F ⁻¹' (↑(Proj.basicOpen (grading I L) f.val) : Set (space I L))ᶜ
    let hit := fun x : Fin k → (Over.mk s ⟶ A.variety) => ∀ i, (x i)^N = (b i)^N
    let V := fun p : List ↥(Q484.Projection.ProjectiveChart.grading I L 1) =>
      p.foldl (fun Y f => Y ∩ cut f) W
    let Pure := fun (Y : Set (fwBase A s k)) (d : ℕ) =>
      topologicalKrullDim Y = d ∧
      ∀ C ∈ irreducibleComponents Y, topologicalKrullDim C = d
    ∃ (fs : List (grading I L 1)) (Z : Set (fwBase A s k))
      (S T : Finset (Fin k → (Over.mk s ⟶ A.variety))),
      fs.length ≤ a ∧ N9CutChain cut good (fwEval A s k) hit fs W Z ∧
      IsClosed Z ∧ topologicalKrullDim Z ≤ 0 ∧
      (∀ x, hit x → (fwEval A s k x ∈ Z ↔ fwEval A s k x ∈ W)) ∧
      (∀ x, x ∈ S ↔ fwEval A s k x ∈ Z) ∧ T = S.filter hit ∧
      (∀ x, x ∈ T ↔ fwEval A s k x ∈ W ∧ hit x) ∧ T.card ≤ S.card ∧
      Z = V fs ∧
    (∀ (p q : List ↥(Q484.Projection.ProjectiveChart.grading I L 1)), fs = p ++ q → (V p).Nonempty → Pure (V p) (a - p.length)) ∧
    (Z.Nonempty → fs.length = a) ∧
    (Z = ∅ → ∀ x : fwBase A s k, x ∈ W → (∀ f ∈ fs, x ∈ cut f) → False) ∧
    (a = 0 → fs = [] ∧ Z = W) ∧
    (∀ (p q : List ↥(grading I L 1)) (f : grading I L 1), fs = p ++ (f :: q) →
      ∀ C ∈ irreducibleComponents (V p),
        ¬ ((Subtype.val : V p → fwBase A s k) '' C ⊆ cut f) ∧
        ∀ z : fwBase A s k, closure ({z} : Set (fwBase A s k)) =
          (Subtype.val : V p → fwBase A s k) '' C → z ∉ cut f) ∧
    ∀ (r : Fin fs.length),
      let p := fs.take r.val
      let Y := V p
      let imageSet := fun C : Set ↥Y => (Subtype.val : ↥Y → fwBase A s k) '' C
      ∀ (D : Set (fwBase A s k)), IsClosed D → IsIrreducible D →
        D ⊆ Y ∩ cut (fs.get r) →
        ∀ (parents : Finset (Set ↥Y)), (∀ C, C ∈ parents ↔ C ∈ irreducibleComponents Y) →
        ∃ (z : fwBase A s k) (i : I), closure ({z} : Set (fwBase A s k)) = D ∧
          z ∈ D ∧ F z ∈ U L i ∧
          (∃ C ∈ parents, z ∈ imageSet C) ∧
          (∀ C ∈ parents, z ∈ imageSet C ↔ D ⊆ imageSet C) ∧
          ∀ C ∈ parents, z ∈ imageSet C →
            ∃ (R : Scheme.{0}) (j : R ⟶ B.variety.left) (x : R),
              AlgebraicGeometry.IsIntegral R ∧ IsClosedImmersion j ∧
              Set.range j = imageSet C ∧ j x = z ∧
              closure ({j x} : Set (fwBase A s k)) = D ∧
              let G := j ≫ F
              let O := (TopologicalSpace.Opens.map G.base).obj (U L i)
              x ∈ O ∧
              (IsAffineOpen O →
                (G.app (U L i)).hom (chartEquiv L i (specialize L i (fs.get r).val)) ≠ 0) := by
  intro L I _ _ K _ _ _ _ A s k hM e _ he W hw hi a hd N hN b
  let := MvPolynomial.weightedGradedAlgebra L (1 : I → ℕ)
  let B := n9FWActualAbelian A s k
  let mulMap := (B.multiplication (N : ℤ)).left
  obtain ⟨fs,Z,S,T,hlen,hchain,hZ,hdZ,hkeep,hS,hT,hmem,hcard,hlast,hpure,hfull,hempty,hzero,havoid⟩ :=
    n9ActualCosetAllParentAvoidance A s k hM e he W hw hi a hd N hN b
  refine ⟨fs,Z,S,T,hlen,hchain,hZ,hdZ,hkeep,hS,hT,hmem,hcard,hlast,hpure,hfull,hempty,hzero,havoid,?_⟩
  let F := mulMap ≫ e
  let cut := fun f : grading I L 1 =>
    F ⁻¹' (↑(Proj.basicOpen (grading I L) f.val) : Set (space I L))ᶜ
  intro r p Y imageSet D hD hirr hsub parents hparents
  have hsplit : fs = p ++ (fs.get r :: fs.drop (r.val + 1)) := by
    have h := List.take_append_drop r.val fs
    rw [List.drop_eq_getElem_cons r.isLt] at h
    exact h.symm
  have hfold : ∀ (l : List ↥(grading I L 1)) (X : Set (fwBase A s k)), IsClosed X →
      IsClosed (l.foldl (fun T g => T ∩ cut g) X) := by
    intro l
    induction l with
    | nil => exact fun _ h => h
    | cons g l ih =>
      intro X hX
      exact ih _ (hX.inter ((Proj.basicOpen (grading I L) g.val).isOpen.isClosed_compl.preimage F.continuous))
  have hY : IsClosed Y := hfold p W hw
  have hcov : ∀ y ∈ Y, ∃ C ∈ parents, y ∈ imageSet C := by
    intro y hy
    let u : ↥Y := ⟨y,hy⟩
    exact ⟨irreducibleComponent u, (hparents _).mpr (irreducibleComponent_mem_irreducibleComponents u),
      u, mem_irreducibleComponent, rfl⟩
  have hcl : ∀ C ∈ parents, IsClosed (imageSet C) := by
    intro C hC
    exact hY.isClosedEmbedding_subtypeVal.isClosedMap C
      (isClosed_of_mem_irreducibleComponents C ((hparents C).mp hC))
  have hc : ∀ z : space I L, ∃ i : I, z ∈ U L i := by
    intro z
    apply TopologicalSpace.Opens.mem_iSup.mp
    rw [cover I L]
    trivial
  obtain ⟨z,i,hz,hzD,hzi,hex,hiff,hlift⟩ :=
    n9PrefixComponentParentLift Y (cut (fs.get r)) D hD hirr hsub parents imageSet hcov hcl
      F (fun i : I => (↑(U L i) : Set (space I L))) hc
  refine ⟨z,i,hz,hzD,hzi,hex,hiff,?_⟩
  intro C hC hzC
  have hcomp := (hparents C).mp hC
  have hI : IsIrreducible (imageSet C) := hcomp.1.image
    (Subtype.val : ↥Y → fwBase A s k) continuous_subtype_val.continuousOn
  let f := B.variety.left.fromSpecResidueField hI.genericPoint
  obtain ⟨_,hint,hj,hr,_⟩ := n9ReducedParentImage L B.variety.left B.variety.hom (imageSet C) (hcl C hC) hI
  haveI : AlgebraicGeometry.IsIntegral f.image := hint
  obtain ⟨x,hx,hgen⟩ := hlift C hC hzC f.image f.imageι hr
  refine ⟨f.image,f.imageι,x.val,hint,hj,hr,hx,hgen,x.property,?_⟩
  intro hO
  apply n9ActualChartSectionNonzero f.imageι mulMap e fs r i hO ⟨x.val,x.property⟩
  rw [hr]
  exact (havoid p _ (fs.get r) hsplit C hcomp).1
