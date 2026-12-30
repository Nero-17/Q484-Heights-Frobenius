import Q484.Tubes.LogLipschitz
import Q484.Tubes.ProjectiveFrame
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Readout Q484.TangentBase Q484.Spread Q484.Arch Q484.Tubes Q484.Main Q484.Projection.ProjectiveChart Metric Filter
open scoped CategoryTheory.MonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

theorem Q484.Tubes.atlasN6CutoffProject {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K}
    {E : VectorExtension A} {n : ℕ}
    {exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ}
    (t : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) ≃ₗ[ℂ] (Fin n → ℂ))
    {X : Type} {T : Over (Spec (.of K))} (f : T ⟶ A.variety)
    (r : X → (Over.mk (fieldSpecMap K ℂ) ⟶ T))
    {d : ℕ} (emb : A.variety.left ⟶ space (Fin d) K) (i : Fin d)
    (B a «η» : ℝ) (M : ℕ) (heta : 0 < «η»)
    (rep : ∀ x : X, ∃ z : Fin n → ℂ, ‖z‖ ≤ B ∧
      (exp (t.symm z)).toMul ≫ E.projection = r x ≫ f)
    (logBall : ∀ z : Fin n → ℂ, ‖z‖ ≤ B →
      4 * «η» ≤ projectiveNorm (projectPoint E emb (exp (t.symm z))) i →
      ∀ y ∈ closedBall z (a / (M : ℝ)),
        3 * «η» ≤ projectiveNorm (projectPoint E emb (exp (t.symm y))) i) :
    ∀ x : X, 4 * «η» ≤ projectiveNorm ((r x ≫ f).left ≫ emb) i →
      ∃ z : Fin n → ℂ, ‖z‖ ≤ B ∧ (exp (t.symm z)).toMul ≫ E.projection = r x ≫ f ∧
        ∀ y ∈ closedBall z (a / (M : ℝ)),
          inChart (projectPoint E emb (exp (t.symm y))) i ∧
          3 * «η» ≤ projectiveNorm (projectPoint E emb (exp (t.symm y))) i := by
  intro x hx
  obtain ⟨z,hz,hproj⟩ := rep x
  have heq : projectPoint E emb (exp (t.symm z)) = (r x ≫ f).left ≫ emb := by
    rw [← hproj]
    change (exp (t.symm z)).toMul.left ≫ E.projection.left ≫ emb =
      ((exp (t.symm z)).toMul.left ≫ E.projection.left) ≫ emb
    exact (Category.assoc _ _ _).symm
  have hc : 4 * «η» ≤ projectiveNorm (projectPoint E emb (exp (t.symm z))) i := by
    rw [heq]
    exact hx
  refine ⟨z,hz,hproj,?_⟩
  intro y hy
  have hm := logBall z hz hc y hy
  exact ⟨(projectiveNorm_pos _ _).mp (lt_of_lt_of_le (by positivity : 0 < 3 * «η») hm),hm⟩
