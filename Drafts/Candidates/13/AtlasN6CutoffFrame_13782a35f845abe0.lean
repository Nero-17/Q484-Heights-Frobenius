import Q484.Tubes.ProjectiveFrame
import Q484.Geometry.ChartEval
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Readout Q484.TangentBase Q484.Spread Q484.Arch Q484.Tubes Q484.Main Q484.Projection.ProjectiveChart Metric MvPolynomial
open scoped CategoryTheory.MonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

theorem Q484.Tubes.atlasN6CutoffFrame {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K}
    {E : VectorExtension A} {n : ℕ}
    {exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ}
    (t : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) ≃ₗ[ℂ] (Fin n → ℂ))
    {d : ℕ} (emb : A.variety.left ⟶ space (Fin d) K) [IsClosedImmersion emb] (i : Fin d) :
    let V := emb ⁻¹ᵁ U K i
    letI : Algebra K Γ(A.variety.left,V) := sectionAlgebra V
    ∀ (q : poly K i →ₐ[K] Γ(A.variety.left,V))
      (_hq : ∀ u, q u = emb.app (U K i) (chartEquiv K i u))
      (φ : Γ(A.variety.left,V) →ₐ[K] ℂ)
      (cut : (Γ(A.variety.left,V) →ₐ[K] ℂ) → ℂ)
      (B a eta : ℝ) (M : ℕ) (z : Fin n → ℂ),
      let coord := fun l : {l : Fin d // l ≠ i} => q (X l)
      0 < eta → ‖z‖ ≤ B →
      (specFamily φ).left ≫ ((affine_U K i).preimage emb).fromSpec =
        ((exp (t.symm z)).toMul ≫ E.projection).left →
      4 * eta ≤ ‖Q484.PositiveSection.frame coord φ‖ →
      (∀ ψ, 2 * eta ≤ ‖Q484.PositiveSection.frame coord ψ‖ → cut ψ = 1) →
      (∀ w : Fin n → ℂ, ‖w‖ ≤ B →
        4 * eta ≤ projectiveNorm (projectPoint E emb (exp (t.symm w))) i →
        ∀ y ∈ closedBall w (a / (M : ℝ)),
          3 * eta ≤ projectiveNorm (projectPoint E emb (exp (t.symm y))) i) →
      ‖Q484.PositiveSection.frame coord φ‖ = projectiveNorm (projectPoint E emb (exp (t.symm z))) i ∧
      ∀ y ∈ closedBall z (a / (M : ℝ)),
        ∃ hy : inChart (projectPoint E emb (exp (t.symm y))) i,
          let ψ := ambientEval V ((exp (t.symm y)).toMul ≫ E.projection) hy
          3 * eta ≤ ‖Q484.PositiveSection.frame coord ψ‖ ∧ cut ψ = 1 := by
  intro V q hq φ cut B a eta M z coord heta hz hx hφ hcut logBall
  have hp : ((exp (t.symm z)).toMul ≫ E.projection).left (⊥ : PrimeSpectrum ℂ) ∈ V := by
    have hV : IsAffineOpen V := (affine_U K i).preimage emb
    have hmem (x : Spec Γ(A.variety.left, V)) : hV.fromSpec x ∈ V := by
      change hV.fromSpec x ∈ (V : Set A.variety.left)
      rw [← hV.range_fromSpec]
      exact ⟨x, rfl⟩
    rw [← hx, Scheme.Hom.comp_apply]
    exact hmem ((specFamily φ).left (⊥ : PrimeSpectrum ℂ))
  have hval : ambientEval V ((exp (t.symm z)).toMul ≫ E.projection) hp = φ := by
    apply AlgHom.ext
    intro u
    exact Q484.Geometry.chartEval V ((affine_U K i).preimage emb) φ _ hx hp u
  have hc := projectiveFrame_eq E emb i q hq (exp (t.symm z)) hp
  rw [hval] at hc
  refine ⟨hc, ?_⟩
  intro y hy
  have hm := logBall z hz (hφ.trans_eq hc) y hy
  have hmem := (projectiveNorm_pos _ _).mp (lt_of_lt_of_le (by positivity : 0 < 3 * eta) hm)
  refine ⟨hmem, ?_⟩
  have hbound := hm.trans_eq (projectiveFrame_eq E emb i q hq (exp (t.symm y)) hmem).symm
  exact ⟨hbound, hcut _ ((by linarith : 2 * eta ≤ 3 * eta).trans hbound)⟩
