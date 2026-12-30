import Mathlib
import N9BiUnionParentLocalLengths
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Local Q484.Projection.ProjectiveChart
open scoped Classical ENat
theorem Q484.Local.n9CommonChartParentLengths :
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Local Q484.Projection.ProjectiveChart in
open scoped Classical ENat in
∀ {I K L : Type} [Field K] [Field L] (A : AbelianVariety K)
    (s : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of K)) (k N : ℕ)
    (hM : A.MilneFiniteFlat) (hN : 0 < N),
    let B := n9FWActualAbelian A s k
    ∀ [LocallyOfFiniteType B.variety.hom]
      (e : B.variety.left ⟶ space I L) [IsClosedImmersion e]
      (fs : List ↥(grading I L 1)),
      letI := MvPolynomial.weightedGradedAlgebra L (1 : I → ℕ)
      let F := (B.multiplication (N : ℤ)).left ≫ e
      let cut := fun f : grading I L 1 =>
        F ⁻¹' (↑(Proj.basicOpen (grading I L) f.val) : Set (space I L))ᶜ
      ∀ (P : ℕ → Finset B.variety.left)
        (C : ℕ → B.variety.left → Finset B.variety.left)
        (hnext : ∀ n, P (n+1) = (P n).biUnion (C n))
        (havoid : ∀ r : Fin fs.length, ∀ p ∈ P r.val,
          ¬ closure ({p} : Set B.variety.left) ⊆ cut (fs.get r))
        (hmem : ∀ r : Fin fs.length, ∀ p ∈ P r.val,
          let T := closure ({p} : Set B.variety.left) ∩ cut (fs.get r)
          ∀ q : B.variety.left, q ∈ C r.val p ↔ ∃ D ∈ irreducibleComponents ↥T,
            closure ({q} : Set B.variety.left) = (Subtype.val : ↥T → B.variety.left) '' D),
        ∃ (i : B.variety.left → I), (∀ q, F q ∈ U L (i q)) ∧
          ∃ l : ℕ → B.variety.left → B.variety.left → ℕ,
            (∀ n < fs.length, ∀ p ∈ P n, ∀ q, q ∈ C n p ↔ 0 < l n p q) ∧
            ∀ r : Fin fs.length, ∀ p ∈ P r.val,
              let Y := closure ({p} : Set B.variety.left)
              let children := C r.val p
              ∃ (R : Scheme.{0}) (j : R ⟶ B.variety.left),
                AlgebraicGeometry.IsIntegral R ∧ IsClosedImmersion j ∧ Set.range j = Y ∧
                  let G := j ≫ F
                  let u := fun q : ↥children => i q.val
                  ∃ (x : ↥children → R) (hx : ∀ q : ↥children, x q ∈ G ⁻¹ᵁ U L (u q)),
                    let g := fun (f : ↥(grading I L 1)) (q : ↥children) =>
                      (R.presheaf.germ (G ⁻¹ᵁ U L (u q)) (x q) (hx q)).hom
                        ((G.app (U L (u q))).hom (chartEquiv L (u q) (specialize L (u q) f.val)))
                    (∀ q : ↥children, j (x q) = q.val) ∧
                    (∀ q : ↥children, Function.Injective
                      (fun z : ↥(R.presheaf.stalk (x q)) => z * g (fs.get r) q)) ∧
                    let l := l r.val p;
                      (∀ q : ↥children, l q.val =
                        (Ring.ord ↥(R.presheaf.stalk (x q)) (g (fs.get r) q)).toNat) ∧
                      (∀ q, q ∉ children → l q = 0) ∧
                      (∀ q, q ∈ children ↔ 0 < l q) ∧
                      (∀ q : ↥children,
                        let S := ↥(R.presheaf.stalk (x q))
                        let b := g (fs.get r) q
                        Ideal.span ({b} : Set S) ≠ ⊤ ∧
                        Module.length S (S ⧸ Ideal.span ({b} : Set S)) ≠ ⊤ ∧
                        (l q.val : ℕ∞) = Ring.ord S b) ∧
                      ∀ d : B.variety.left → ℕ,
                        (∑ q ∈ P (r.val+1), l q * d q) =
                          ∑ q : ↥children, (Ring.ord ↥(R.presheaf.stalk (x q)) (g (fs.get r) q)).toNat * d q.val := by
  intro I K L _ _ A s k N hM hN B hft e he fs F cut P C hnext havoid hmem
  letI := MvPolynomial.weightedGradedAlgebra L (1 : I → ℕ)
  have hc : ∀ q : B.variety.left, ∃ i : I, F q ∈ U L i := by
    intro q
    apply TopologicalSpace.Opens.mem_iSup.mp
    rw [cover I L]
    trivial
  choose i hi using hc
  refine ⟨i, hi, ?_⟩
  have aux : ∀ (r : Fin fs.length) (p : B.variety.left), p ∈ P r.val →
      ∃ len : B.variety.left → ℕ, (∀ q, q ∈ C r.val p ↔ 0 < len q) ∧
              let Y := closure ({p} : Set B.variety.left)
              let children := C r.val p
              ∃ (R : Scheme.{0}) (j : R ⟶ B.variety.left),
                AlgebraicGeometry.IsIntegral R ∧ IsClosedImmersion j ∧ Set.range j = Y ∧
                  let G := j ≫ F
                  let u := fun q : ↥children => i q.val
                  ∃ (x : ↥children → R) (hx : ∀ q : ↥children, x q ∈ G ⁻¹ᵁ U L (u q)),
                    let g := fun (f : ↥(grading I L 1)) (q : ↥children) =>
                      (R.presheaf.germ (G ⁻¹ᵁ U L (u q)) (x q) (hx q)).hom
                        ((G.app (U L (u q))).hom (chartEquiv L (u q) (specialize L (u q) f.val)))
                    (∀ q : ↥children, j (x q) = q.val) ∧
                    (∀ q : ↥children, Function.Injective
                      (fun z : ↥(R.presheaf.stalk (x q)) => z * g (fs.get r) q)) ∧
                    let l := len;
                      (∀ q : ↥children, l q.val =
                        (Ring.ord ↥(R.presheaf.stalk (x q)) (g (fs.get r) q)).toNat) ∧
                      (∀ q, q ∉ children → l q = 0) ∧
                      (∀ q, q ∈ children ↔ 0 < l q) ∧
                      (∀ q : ↥children,
                        let S := ↥(R.presheaf.stalk (x q))
                        let b := g (fs.get r) q
                        Ideal.span ({b} : Set S) ≠ ⊤ ∧
                        Module.length S (S ⧸ Ideal.span ({b} : Set S)) ≠ ⊤ ∧
                        (l q.val : ℕ∞) = Ring.ord S b) ∧
                      ∀ d : B.variety.left → ℕ,
                        (∑ q ∈ P (r.val+1), l q * d q) =
                          ∑ q : ↥children, (Ring.ord ↥(R.presheaf.stalk (x q)) (g (fs.get r) q)).toNat * d q.val := by
    intro r p hp
    obtain ⟨R,j,hR,hj,hr,x,hx,hjx,hinj,len,hl,hoff,hpos,hord,hs⟩ :=
      n9BiUnionParentLocalLengths A s k N hM hN e fs r (P r.val) (C r.val)
        (fun q => i q.val) (fun q => hi q.val) p hp (havoid r p hp) (hmem r p hp)
    refine ⟨len,hpos,R,j,hR,hj,hr,x,hx,hjx,hinj,hl,hoff,hpos,hord,?_⟩
    rw [hnext r.val]
    exact hs
  choose len hlen using aux
  let l := fun (n : ℕ) (p : B.variety.left) =>
    if hn : n < fs.length then
      if hp : p ∈ P n then len ⟨n, hn⟩ p hp else 0
    else 0
  refine ⟨l, ?_, ?_⟩
  · intro n hn p hp
    simpa only [l, dif_pos hn, dif_pos hp] using (hlen ⟨n, hn⟩ p hp).1
  · intro r p hp
    simpa only [l, dif_pos r.isLt, dif_pos hp] using (hlen r p hp).2
