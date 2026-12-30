import N9ActualChartSectionNonzero
import N9CartierGermRegular
import N9SubschemeKernelGenerator

open CategoryTheory AlgebraicGeometry Q484.Projection.ProjectiveChart
namespace Q484.Local

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
theorem n9ActualChartKernelGenerator
    {I L : Type} [Field L] {R B : Scheme.{0}} [AlgebraicGeometry.IsIntegral R]
    (j : R ⟶ B) [IsClosedImmersion j] (μ : B ⟶ B) (e : B ⟶ space I L)
    [IsAffineHom (j ≫ μ ≫ e)] (fs : List (grading I L 1)) (k : Fin fs.length)
    (p : B) (hrange : Set.range j = closure ({p} : Set B)) (J : R.IdealSheafData) :
    letI := MvPolynomial.weightedGradedAlgebra L (1 : I → ℕ)
    let F := μ ≫ e
    let G := j ≫ F
    let V : I → R.affineOpens := fun i => ⟨G ⁻¹ᵁ U L i, (affine_U L i).preimage G⟩
    let a : ∀ i, Γ(R, (V i).1) := fun i =>
      (G.app (U L i)).hom (chartEquiv L i (specialize L i (fs.get k).val))
    let cut := Set.preimage F (↑(Proj.basicOpen (grading I L) (fs.get k).val) : Set (space I L))ᶜ
    ¬ closure ({p} : Set B) ⊆ cut →
    (∀ i, J.ideal (V i) = Ideal.span ({a i} : Set Γ(R, (V i).1))) →
    (∀ x : R, ∃ i : I, x ∈ (V i).1) ∧
    (∀ (i : I) (x : R) (hx : x ∈ (V i).1),
      let g := (R.presheaf.germ (V i).1 x hx).hom (a i)
      g ≠ 0 ∧ Function.Injective (fun b : ↥(R.presheaf.stalk x) => b * g)) ∧
    ∀ (z : J.subscheme) (i : I) (hz : J.subschemeι z ∈ (V i).1),
      let S := ↥(R.presheaf.stalk (J.subschemeι z))
      let g : S := (R.presheaf.germ (V i).1 (J.subschemeι z) hz).hom (a i)
      ∃ E : S ≃ₗ[S] ↥(RingHom.ker (J.subschemeι.stalkMap z).hom),
        ∀ b : S, (E b : S) = b * g := by
  letI := MvPolynomial.weightedGradedAlgebra L (1 : I → ℕ)
  intro F G V a cut havoid ha
  have hav : ¬ Set.range j ⊆ cut := by rw [hrange]; exact havoid
  have reg (i : I) (x : R) (hx : x ∈ (V i).1) :=
    n9CartierGermRegular (X := R) (U := (V i).1) (a i)
      (n9ActualChartSectionNonzero j μ e fs k i (V i).2 ⟨x, hx⟩ hav) x hx
  refine ⟨?_, fun i x hx => ⟨(reg i x hx).1, (reg i x hx).2.1⟩, ?_⟩
  · intro x
    have hx : G x ∈ ⨆ i : I, U L i := by
      rw [cover I L]
      exact trivial
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
    exact ⟨i, hi⟩
  · intro z i hz
    exact n9SubschemeKernelGenerator J z (V i).1 (V i).2 hz (a i) (ha i)
      (reg i (J.subschemeι z) hz).2.1

end Q484.Local
