import Mathlib
import N9FixedParentAllChildPrimes
import N9SameParentChartPositiveLength
import N9CutComponentAmbientMax
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Local Q484.Projection.ProjectiveChart
open scoped Classical ENat
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 600000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 8192
theorem Q484.Local.n9BiUnionParentLocalLengths :
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Local Q484.Projection.ProjectiveChart in
open scoped Classical ENat in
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
      ∀ (P : Finset B.variety.left) (children : B.variety.left → Finset B.variety.left),
        let Pnext := P.biUnion children
        ∀ (i : ↥Pnext → I) (hi : ∀ q : ↥Pnext, F q.val ∈ U L (i q))
          (p : B.variety.left) (hp : p ∈ P),
          let Y := closure ({p} : Set B.variety.left)
          let C := children p
          let T := Y ∩ cut
          let hinc : ∀ q, q ∈ C → q ∈ Pnext :=
            fun q hq => Finset.mem_biUnion.mpr ⟨p, hp, hq⟩
          (¬ Y ⊆ cut) →
          (∀ q : B.variety.left, q ∈ C ↔ ∃ D ∈ irreducibleComponents ↥T,
            closure ({q} : Set B.variety.left) = (Subtype.val : ↥T → B.variety.left) '' D) →
          ∃ (R : Scheme.{0}) (j : R ⟶ B.variety.left),
            AlgebraicGeometry.IsIntegral R ∧ IsClosedImmersion j ∧ Set.range j = Y ∧
              let G := j ≫ F
              let u := fun q : ↥C => i ⟨q.val, hinc q.val q.property⟩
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
                  (∀ q, q ∈ C ↔ 0 < l q) ∧
                  (∀ q : ↥C,
                    let S := ↥(R.presheaf.stalk (x q))
                    let b := g (fs.get r) q
                    Ideal.span ({b} : Set S) ≠ ⊤ ∧
                    Module.length S (S ⧸ Ideal.span ({b} : Set S)) ≠ ⊤ ∧
                    (l q.val : ℕ∞) = Ring.ord S b) ∧
                  ∀ d : B.variety.left → ℕ,
                    (∑ q ∈ Pnext, l q * d q) =
                      ∑ q : ↥C, (Ring.ord ↥(R.presheaf.stalk (x q)) (g (fs.get r) q)).toNat * d q.val := by
  intro I K L _ _ A s k N hM hN B hft e he fs r F cut P children Pnext i hi p hp Y C T hinc havoid hmem
  letI := MvPolynomial.weightedGradedAlgebra L (1 : I → ℕ)
  have hT : IsClosed T := isClosed_closure.inter
    ((Proj.basicOpen (grading I L) (fs.get r).val).isOpen.isClosed_compl.preimage F.continuous)
  have hqT : ∀ q ∈ C, q ∈ T := by
    intro q hq
    obtain ⟨D, _, hd⟩ := (hmem q).mp hq
    have h : q ∈ closure ({q} : Set B.variety.left) := subset_closure (Set.mem_singleton q)
    rw [hd] at h
    obtain ⟨y, _, hy⟩ := h
    exact hy ▸ y.property
  let w := fun q : ↥C => i ⟨q.val, hinc q.val q.property⟩
  obtain ⟨R,j,hint,hj,hr,hall⟩ := n9FixedParentAllChildPrimes A s k N hM hN e fs r C w
    (fun q => hi ⟨q.val,hinc q.val q.property⟩) Y isClosed_closure
    isIrreducible_singleton.closure havoid T (Set.Subset.rfl) (by
      intro q hq
      obtain ⟨D,hD,hd⟩ := (hmem q).mp hq
      refine ⟨(hqT q hq).2, ?_⟩
      rw [hd]
      exact n9CutComponentAmbientMax T D hD)
  haveI : AlgebraicGeometry.IsIntegral R := hint
  haveI : IsClosedImmersion j := hj
  obtain ⟨x,hx,hjx,hinj,l,hl,hoff,hs⟩ := hall C
    (fun q => ⟨fun h => ⟨h,(hqT q h).1⟩, fun h => h.1⟩)
  refine ⟨R,j,hint,hj,hr,?_⟩
  intro G u
  refine ⟨x,hx,?_⟩
  intro g
  have hlen : ∀ q : ↥C,
      let S := ↥(R.presheaf.stalk (x q))
      let b := g (fs.get r) q
      Ideal.span ({b} : Set S) ≠ ⊤ ∧ Module.length S (S ⧸ Ideal.span ({b} : Set S)) ≠ ⊤ ∧
      0 < (Ring.ord S b).toNat := by
    intro q
    obtain ⟨hV,_,D,hD,hd⟩ := hs q
    exact (n9SameParentChartPositiveLength (j ≫ B.variety.hom) j
      (B.multiplication (N : ℤ)).left e fs r (u q) Y hr hV ⟨x q,hx q⟩ havoid
      j.isClosedEmbedding.toIsEmbedding hT q.val (hjx q) D hD hd).2.2.2.2.2.2
  refine ⟨hjx,hinj,l,hl,hoff,?_,?_,?_⟩
  · intro q
    constructor
    · intro h
      exact (hl ⟨q,h⟩).symm ▸ (hlen ⟨q,h⟩).2.2
    · intro h
      by_contra hn
      exact (Nat.ne_of_gt h) (hoff q hn)
  · intro q
    refine ⟨(hlen q).1,(hlen q).2.1,?_⟩
    rw [hl q]
    exact ENat.natCast_toNat (hlen q).2.1
  · intro d
    have hsub : C ⊆ Pnext := fun q h => hinc q h
    rw [← Finset.sum_subset hsub (fun q _ hn => by rw [hoff q hn, zero_mul])]
    change (∑ q ∈ C, l q * d q) = ∑ q ∈ C.attach, _
    rw [← Finset.sum_attach C (fun q => l q * d q)]
    exact Finset.sum_congr rfl (fun q _ => by rw [hl q])
