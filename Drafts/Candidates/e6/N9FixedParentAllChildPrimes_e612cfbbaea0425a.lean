import Mathlib
import N9FixedParentAllChildGerms
import N9SameParentGenericPrime
import N9FiniteChartPreimage
import N9ActualProductMilneTerminal
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Local Q484.Projection.ProjectiveChart
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 600000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 8192
theorem Q484.Local.n9FixedParentAllChildPrimes :
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Local Q484.Projection.ProjectiveChart in
open scoped Classical in
∀ {I K L : Type} [Field K] [Field L] (A : AbelianVariety K)
    (s : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of K)) (k N : ℕ)
    (hM : A.MilneFiniteFlat) (hN : 0 < N),
    let B := n9FWActualAbelian A s k
    ∀ [LocallyOfFiniteType B.variety.hom]
      (e : B.variety.left ⟶ space I L) [IsClosedImmersion e]
      (fs : List ↥(grading I L 1)) (r : Fin fs.length),
      letI := MvPolynomial.weightedGradedAlgebra L (1 : I → ℕ)
      let F := (B.multiplication (N : ℤ)).left ≫ e
      let cut := F ⁻¹' (↑(Proj.basicOpen (grading I L) (fs.get r).val) : Set (space I L))ᶜ
      ∀ (Q : Finset B.variety.left) (i : ↥Q → I) (hi : ∀ q : ↥Q, F q.val ∈ U L (i q))
        (Y : Set B.variety.left) (hY : IsClosed Y) (hirr : IsIrreducible Y) (havoid : ¬ Y ⊆ cut),
        ∀ (Z : Set B.variety.left) (hsub : Y ∩ cut ⊆ Z)
          (hQ : ∀ q ∈ Q, q ∈ cut ∧ ∀ S : Set B.variety.left, IsIrreducible S →
            closure ({q} : Set B.variety.left) ⊆ S → S ⊆ Z →
            S ⊆ closure ({q} : Set B.variety.left)),
        ∃ (R : Scheme.{0}) (j : R ⟶ B.variety.left),
          AlgebraicGeometry.IsIntegral R ∧ IsClosedImmersion j ∧ Set.range j = Y ∧
          ∀ (C : Finset B.variety.left) (hC : ∀ q, q ∈ C ↔ q ∈ Q ∧ q ∈ Y),
            let G := j ≫ F
            let u := fun q : ↥C => i ⟨q.val, ((hC q.val).mp q.property).1⟩
            ∃ (x : ↥C → R) (hx : ∀ q : ↥C, x q ∈ G ⁻¹ᵁ U L (u q)),
              let g := fun (f : ↥(grading I L 1)) (q : ↥C) =>
                (R.presheaf.germ (G ⁻¹ᵁ U L (u q)) (x q) (hx q)).hom
                  ((G.app (U L (u q))).hom (chartEquiv L (u q) (specialize L (u q) f.val)))
              (∀ q : ↥C, j (x q) = q.val) ∧
              (∀ q : ↥C, Function.Injective
                (fun z : ↥(R.presheaf.stalk (x q)) => z * g (fs.get r) q)) ∧
              ∃ l : B.variety.left → ℕ,
                (∀ q : ↥C, l q.val =
                  (Ring.ord ↥(R.presheaf.stalk (x q)) (g (fs.get r) q)).toNat) ∧
                (∀ q, q ∉ C → l q = 0) ∧
                ∀ q : ↥C,
                  let V := G ⁻¹ᵁ U L (u q)
                  let a := (G.app (U L (u q))).hom
                    (chartEquiv L (u q) (specialize L (u q) (fs.get r).val))
                  let J := Ideal.span ({a} : Set ↥(R.presheaf.obj (Opposite.op V)))
                  ∃ hV : IsAffineOpen V,
                    (hV.primeIdealOf ⟨x q, hx q⟩).asIdeal ∈ J.minimalPrimes ∧
                    ∃ D ∈ irreducibleComponents ↥(Y ∩ cut),
                      closure ({q.val} : Set B.variety.left) =
                        (Subtype.val : ↥(Y ∩ cut) → B.variety.left) '' D := by
  intro I K L _ _ A s k N hM hN B hft e he fs r F cut Q i hi Y hY hirr havoid Z hsub hQ
  letI := MvPolynomial.weightedGradedAlgebra L (1 : I → ℕ)
  obtain ⟨R, j, hint, hj, hr, hall⟩ :=
    n9FixedParentAllChildGerms A s k N hM hN e fs r Q i hi Y hY hirr havoid
  haveI : IsClosedImmersion j := hj
  haveI : AlgebraicGeometry.IsFinite (B.multiplication (N : ℤ)).left :=
    (n9ActualProductMilneTerminal A s k N hM hN).2.2
  have hc : ∀ z : space I L, ∃ t : I, z ∈ U L t := by
    intro z
    apply TopologicalSpace.Opens.mem_iSup.mp
    rw [cover I L]
    trivial
  have hcut : IsClosed cut :=
    (Proj.basicOpen (grading I L) (fs.get r).val).isOpen.isClosed_compl.preimage F.continuous
  refine ⟨R, j, hint, hj, hr, ?_⟩
  intro C hC G u
  haveI : AlgebraicGeometry.IsFinite G :=
    (n9FiniteChartPreimage j (B.multiplication (N : ℤ)).left e (U L) (affine_U L) hc).1
  obtain ⟨x, hx, hjx, hinj, l, hl, hoff⟩ := hall C hC
  refine ⟨x, hx, ?_⟩
  intro g
  refine ⟨hjx, hinj, l, hl, hoff, ?_⟩
  intro q V a J
  obtain ⟨hqQ, hqY⟩ := (hC q.val).mp q.property
  obtain ⟨hqcut, hmax⟩ := hQ q.val hqQ
  let z : ↥(Y ∩ cut) := ⟨q.val, hqY, hqcut⟩
  let D := irreducibleComponent z
  have hD : D ∈ irreducibleComponents ↥(Y ∩ cut) :=
    irreducibleComponent_mem_irreducibleComponents z
  let b : ↥(Y ∩ cut) → B.variety.left := Subtype.val
  have hclosed : IsClosed (b '' D) :=
    (hY.inter hcut).isClosedMap_subtype_val D (isClosed_of_mem_irreducibleComponents _ hD)
  have hinc : closure ({q.val} : Set B.variety.left) ⊆ b '' D :=
    closure_minimal (Set.singleton_subset_iff.mpr ⟨z, mem_irreducibleComponent, rfl⟩) hclosed
  have heq : closure ({q.val} : Set B.variety.left) = b '' D := by
    refine Set.Subset.antisymm hinc (hmax _ (hD.1.image b continuous_subtype_val.continuousOn) hinc ?_)
    rintro _ ⟨y, _, rfl⟩
    exact hsub y.property
  have hV : IsAffineOpen V := (affine_U L (u q)).preimage G
  refine ⟨hV, ?_, D, hD, heq⟩
  exact (n9SameParentGenericPrime j (B.multiplication (N : ℤ)).left e fs r (u q)
    Y hr.subset hV ⟨x q, hx q⟩ j.isClosedEmbedding.toIsEmbedding (hY.inter hcut)
    q.val (hjx q) D hD heq).2.1
