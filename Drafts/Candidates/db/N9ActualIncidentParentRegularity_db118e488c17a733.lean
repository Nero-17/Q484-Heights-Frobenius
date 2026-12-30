import N9ActualParentImageSection
import N9ActualChartRegularTransition

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Local Q484.Projection.ProjectiveChart
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 600000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 8192
theorem Q484.Local.n9ActualIncidentParentRegularity :
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry in
open Q484.Projection.ProjectiveChart TopologicalSpace Topology in
open scoped CategoryTheory.MonObj Classical ENat in
open Q484.Local in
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
              AlgebraicGeometry.IsFinite G ∧ IsAffineOpen O ∧
              (G.app (U L i)).hom (chartEquiv L i (specialize L i (fs.get r).val)) ≠ 0 ∧
              ∃ hi : x ∈ O, ∀ (u : I) (hu : x ∈ G ⁻¹ᵁ U L u),
                let S := ↥(R.presheaf.stalk x)
                let g := fun (r : I) (hr : x ∈ G ⁻¹ᵁ U L r) (s : Γ(space I L, U L r)) =>
                  (R.presheaf.germ (G ⁻¹ᵁ U L r) x hr).hom ((G.app (U L r)).hom s)
                let a : S := g i hi (chartEquiv L i (specialize L i (fs.get r).val))
                let b : S := g u hu (chartEquiv L u (specialize L u (fs.get r).val))
                a ≠ 0 ∧ Function.Injective (fun z : S => z * a) ∧
                b ≠ 0 ∧ Function.Injective (fun z : S => z * b) ∧
                (∃! v : Sˣ, b = (v : S) * a) ∧
                ∃ v : Sˣ, (v : S) = g u hu (sectionEquiv L u (ratio L u i)) ∧
                  (↑(v⁻¹) : S) = g i hi (sectionEquiv L i (ratio L i u)) ∧
                  b = (v : S) * a ∧
                  Ideal.span ({b} : Set S) = Ideal.span ({a} : Set S) ∧
                  Module.length S (S ⧸ Ideal.span ({a} : Set S)) =
                    Module.length S (S ⧸ Ideal.span ({b} : Set S)) := by
  intro L I _ _ K _ _ _ _ A s k hM e _ he W hw hi a hd N hN b
  letI := MvPolynomial.weightedGradedAlgebra L (1 : I → ℕ)
  obtain ⟨fs,Z,S,T,hlen,hchain,hZ,hdZ,hkeep,hS,hT,hmem,hcard,hlast,hpure,hfull,hempty,hzero,havoid,hparents⟩ :=
    n9ActualParentImageSection A s k hM e he W hw hi a hd N hN b
  refine ⟨fs,Z,S,T,hlen,hchain,hZ,hdZ,hkeep,hS,hT,hmem,hcard,hlast,hpure,hfull,hempty,hzero,havoid,?_⟩
  intro r p Y imageSet D hD hirr hsub parents hset
  obtain ⟨z,i,hz,hzD,hzi,hex,hiff,hlift⟩ := hparents r D hD hirr hsub parents hset
  refine ⟨z,i,hz,hzD,hzi,hex,hiff,?_⟩
  intro C hC hzC
  obtain ⟨R,j,x,hR,hj,hr,hx,hgen,hxi,hsec⟩ := hlift C hC hzC
  haveI : AlgebraicGeometry.IsIntegral R := hR
  haveI : IsClosedImmersion j := hj
  have hreg := n9ActualChartRegularTransition A s k N hM hN j e fs r i hsec
  exact ⟨R,j,x,hR,hj,hr,hx,hgen,hreg.1,hreg.2.1,hsec hreg.2.1,hxi,
    fun u hu => hreg.2.2 x u hxi hu⟩
