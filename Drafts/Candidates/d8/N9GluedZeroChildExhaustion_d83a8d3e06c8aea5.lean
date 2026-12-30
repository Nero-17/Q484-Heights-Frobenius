import N9ParentGluedZeroSupport
import N9ZeroSchemeChildLift
import N9ZeroSchemeChildExhaustion

open CategoryTheory AlgebraicGeometry Q484.Projection.ProjectiveChart
set_option backward.isDefEq.respectTransparency false in
theorem Q484.Local.n9GluedZeroChildExhaustion
    {I L : Type} [Finite I] [Field L] {R B : Scheme.{0}}
    (π : B ⟶ Spec (CommRingCat.of L)) [IsSeparated π]
    (j : R ⟶ B) [IsClosedImmersion j] (μ : B ⟶ B) (e : B ⟶ space I L)
    [IsAffineHom (j ≫ μ ≫ e)] (fs : List (grading I L 1)) (k : Fin fs.length) :
    letI := MvPolynomial.weightedGradedAlgebra L (1 : I → ℕ)
    let F := μ ≫ e
    let G := j ≫ F
    let V : I → R.affineOpens := fun i => ⟨G ⁻¹ᵁ U L i, (affine_U L i).preimage G⟩
    let a : ∀ i, Γ(R, (V i).1) := fun i =>
      (G.app (U L i)).hom (chartEquiv L i (specialize L i (fs.get k).val))
    let cut := Set.preimage F (↑(Proj.basicOpen (grading I L) (fs.get k).val) : Set (space I L))ᶜ
    ∃! J : R.IdealSheafData,
      (∀ i, J.ideal (V i) = Ideal.span ({a i} : Set Γ(R, (V i).1))) ∧
      (J.support : Set R) = Set.preimage j cut ∧
      Set.range J.subschemeι = Set.preimage j cut ∧
      ∀ (p : B) (hY : Set.range j = closure ({p} : Set B)) (C : Finset B),
        let T := closure ({p} : Set B) ∩ cut
        (∀ q : B, q ∈ C ↔ ∃ D ∈ irreducibleComponents ↥T,
          closure ({q} : Set B) = Set.image (Subtype.val : ↥T → B) D) →
        ∀ (x : ↥C → R), (∀ q, j (x q) = q.val) →
        ∃ z : ↥C → J.subscheme, Function.Injective z ∧
          (∀ q, J.subschemeι (z q) = x q) ∧
          (∀ w : J.subscheme, closure ({w} : Set J.subscheme) ∈
            irreducibleComponents J.subscheme ↔ ∃! q : ↥C, z q = w) := by
  letI := MvPolynomial.weightedGradedAlgebra L (1 : I → ℕ)
  intro F G V a cut
  obtain ⟨J, ⟨ha, hs, ht⟩, hu⟩ := Q484.Local.n9ParentGluedZeroSupport π j μ e fs k
  refine ⟨J, ⟨ha, hs, ht, ?_⟩, fun K h => hu K ⟨h.1, h.2.1, h.2.2.1⟩⟩
  intro p hY C T hmem x hx
  obtain ⟨hr, z, hinj, hzx, hz, _⟩ :=
    Q484.Local.n9ZeroSchemeChildLift J.subschemeι j p cut C hY ht hmem x hx
  have hT : IsClosed T :=
    hr ▸ (j.isClosedEmbedding.comp J.subschemeι.isClosedEmbedding).isClosed_range
  have hcover (y : B) : y ∈ T ↔ ∃ q ∈ C, y ∈ closure ({q} : Set B) := by
    constructor
    · intro hy
      let v : ↥T := ⟨y, hy⟩
      let D := irreducibleComponent v
      have hd : D ∈ irreducibleComponents ↥T := irreducibleComponent_mem_irreducibleComponents v
      have hi : IsIrreducible ((Subtype.val : ↥T → B) '' D) :=
        hd.1.image _ continuous_subtype_val.continuousOn
      have he := hi.closure_genericPoint (hT.isClosedMap_subtype_val _
        (isClosed_of_mem_irreducibleComponents _ hd))
      refine ⟨hi.genericPoint, (hmem _).mpr ⟨D, hd, he⟩, ?_⟩
      rw [he]
      exact ⟨v, mem_irreducibleComponent, rfl⟩
    · rintro ⟨q,hq,hy⟩
      obtain ⟨D, _, he⟩ := (hmem q).mp hq
      rw [he] at hy
      obtain ⟨v, _, rfl⟩ := hy
      exact v.property
  exact ⟨z, hinj, hzx, Q484.Local.n9ZeroSchemeChildExhaustion
    J.subschemeι j T C z hr hz hmem hcover⟩
