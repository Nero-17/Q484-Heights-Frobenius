import Q484.Projection.VeroneseExt
import Q484.Projection.VeronesePull

open CategoryTheory AlgebraicGeometry MvPolynomial
namespace Q484.Projection.ProjectiveChart
open Q484.Projection.Veronese
noncomputable section
open scoped Classical
attribute [local instance] MvPolynomial.weightedGradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
variable {K I : Type} [Field K]

private theorem n9ChartAt (u : Spec (.of K) ⟶ space I K) (j : I)
    (h : u (⊥ : PrimeSpectrum K) ∈ U K j) : u ⁻¹ᵁ U K j = ⊤ := by
  apply top_unique
  intro z _
  rw [show z = (⊥ : PrimeSpectrum K) from Subsingleton.elim _ _]
  exact h

private theorem n9HasChart (u : Spec (.of K) ⟶ space I K) :
    ∃ i, u (⊥ : PrimeSpectrum K) ∈ U K i := by
  have h : u (⊥ : PrimeSpectrum K) ∈ ⨆ i : I, U K i := by rw [cover]; trivial
  exact TopologicalSpace.Opens.mem_iSup.mp h

private theorem n9LinearDegree (i j : I) (c : K) :
    (X i - C c * X j : MvPolynomial I K).IsHomogeneous 1 := by
  apply (isHomogeneous_X K i).sub
  simpa only [zero_add] using (isHomogeneous_C I c).mul (isHomogeneous_X K j)

private theorem n9DiffOpen (u : Spec (.of K) ⟶ space I K)
    (base : u ≫ projection I K = 𝟙 _) (j : I) (h : u ⁻¹ᵁ U K j = ⊤)
    (i : I) (c : K) :
    u (⊥ : PrimeSpectrum K) ∈ Proj.basicOpen (grading I K) (X i - C c * X j) ↔
      coord u j h i ≠ (Scheme.ΓSpecIso (.of K)).inv c := by
  have hc : homValue u j h (C c) = (Scheme.ΓSpecIso (.of K)).inv c := by
    have eq := pull_constant u j h
    rw [base,Scheme.Hom.id_appTop,Category.comp_id] at eq
    unfold homValue
    rw [specialize,eval₂Hom_C]
    exact ConcreteCategory.congr_hom eq c
  have val : homValue u j h (X i - C c * X j) =
      coord u j h i - (Scheme.ΓSpecIso (.of K)).inv c := by
    have e : homValue u j h (X i - C c * X j) =
        homValue u j h (X i) - homValue u j h (C c) * homValue u j h (X j) := by
      simp only [homValue,map_sub,map_mul]
    rw [e,homValue_X,homValue_X,coord_self,hc,mul_one]
  change (⊥ : PrimeSpectrum K) ∈ u ⁻¹ᵁ Proj.basicOpen (grading I K) (X i - C c * X j) ↔ _
  rw [pull_homogeneous_open u j h _ (n9LinearDegree i j c)]
  change (⊥ : PrimeSpectrum K) ∈ (Spec (.of K)).basicOpen (homValue u j h (X i - C c * X j)) ↔ _
  rw [val,basicOpen_eq_of_affine',PrimeSpectrum.mem_basicOpen]
  change (Scheme.ΓSpecIso (.of K)).hom
    (coord u j h i - (Scheme.ΓSpecIso (.of K)).inv c) ≠ 0 ↔ _
  have inj : Function.Injective (Scheme.ΓSpecIso (.of K)).hom := by
    intro x y e
    simpa only [Iso.hom_inv_id_apply] using congrArg (Scheme.ΓSpecIso (.of K)).inv e
  rw [map_sub,sub_ne_zero,inj.ne_iff]

private def n9PointKernel (u : Spec (.of K) ⟶ space I K) :
    Submodule K (grading I K 1) :=
  ((u (⊥ : PrimeSpectrum K)).asHomogeneousIdeal.toIdeal.restrictScalars K).comap
    (grading I K 1).subtype

private theorem n9PointSeparate (y x : Spec (.of K) ⟶ space I K)
    (by₀ : y ≫ projection I K = 𝟙 _) (bx : x ≫ projection I K = 𝟙 _)
    (hne : x ≠ y) : ¬ n9PointKernel y ≤ n9PointKernel x := by
  intro incl
  obtain ⟨j,hj⟩ := n9HasChart y
  have hy := n9ChartAt y j hj
  let c := fun i => (Scheme.ΓSpecIso (.of K)).hom (coord y j hy i)
  have hc (i) : (Scheme.ΓSpecIso (.of K)).inv (c i) = coord y j hy i :=
    Iso.hom_inv_id_apply _ _
  have van (i : I) : X i - C (c i) * X j ∈
      (x (⊥ : PrimeSpectrum K)).asHomogeneousIdeal.toIdeal := by
    let f : grading I K 1 := ⟨X i - C (c i) * X j,n9LinearDegree i j (c i)⟩
    have mem : f ∈ n9PointKernel y := by
      by_contra bad
      have hit : y (⊥ : PrimeSpectrum K) ∈ Proj.basicOpen (grading I K) f.val := bad
      exact (n9DiffOpen y by₀ j hy i (c i)).mp hit (hc i).symm
    exact incl mem
  have hx : x (⊥ : PrimeSpectrum K) ∈ U K j := by
    obtain ⟨i,hi⟩ := n9HasChart x
    change X j ∉ (x (⊥ : PrimeSpectrum K)).asHomogeneousIdeal.toIdeal
    intro zero
    have hmul := (x (⊥ : PrimeSpectrum K)).asHomogeneousIdeal.toIdeal.mul_mem_left (C (c i)) zero
    have hm := (x (⊥ : PrimeSpectrum K)).asHomogeneousIdeal.toIdeal.add_mem (van i) hmul
    rw [sub_add_cancel] at hm
    exact (Proj.mem_basicOpen _ _ _).mp hi hm
  have ht := n9ChartAt x j hx
  apply hne
  apply coord_ext x y j ht hy (bx.trans by₀.symm)
  intro i
  rw [← hc i]
  by_contra diff
  exact (Proj.mem_basicOpen _ _ _).mp ((n9DiffOpen x bx j ht i (c i)).mpr diff) (van i)

/-- One degree-one equation through the given rational point avoids all
the other images, even when they are not in its chosen chart. -/
theorem n9HyperplaneThroughImage [Infinite K] [Finite I] {R : Type} [Finite R] [Nonempty R]
    (y : Spec (.of K) ⟶ space I K) (x : R → (Spec (.of K) ⟶ space I K))
    (hy : y ≫ projection I K = 𝟙 _) (hx : ∀ r, x r ≫ projection I K = 𝟙 _)
    (hne : ∀ r, x r ≠ y) :
    ∃ f : grading I K 1, f.val ≠ 0 ∧
      y (⊥ : PrimeSpectrum K) ∉ Proj.basicOpen (grading I K) f.val ∧
      ∀ r, x r (⊥ : PrimeSpectrum K) ∈ Proj.basicOpen (grading I K) f.val := by
  let V := n9PointKernel y
  let bad := fun r => (n9PointKernel (x r)).comap V.subtype
  have proper (r : R) : bad r ≠ ⊤ := by
    intro eq
    apply n9PointSeparate y (x r) hy (hx r) (hne r)
    intro f hf
    have h : (⟨f,hf⟩ : V) ∈ bad r := by rw [eq]; trivial
    exact h
  have avoid : ∃ f : V, ∀ r, f ∉ bad r := by
    by_contra! coverAll
    have union : (⋃ r, (bad r : Set V)) = Set.univ := by
      apply Set.eq_univ_of_forall
      intro f
      exact Set.mem_iUnion.mpr (coverAll f)
    obtain ⟨r,eq⟩ := Subspace.exists_eq_top_of_iUnion_eq_univ (p := bad) union
    exact proper r eq
  obtain ⟨f,hf⟩ := avoid
  refine ⟨f.val,?_,fun h => (Proj.mem_basicOpen _ _ _).mp h f.property,fun r => hf r⟩
  intro zero
  obtain ⟨r⟩ := ‹Nonempty R›
  apply hf r
  have eq : f = 0 := Subtype.ext (Subtype.ext zero)
  rw [eq]
  exact (bad r).zero_mem

#print axioms n9HyperplaneThroughImage
end
end Q484.Projection.ProjectiveChart
