import JMapSevenN6ChosenPolynomialPullback
import JMapSevenN6ChartScalarCompatibility
import Q484.Projection.Finite

open CategoryTheory AlgebraicGeometry Q484.Geometry MvPolynomial
namespace Q484.Projection
open ProjectiveChart
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 6000000

private theorem atlasN6SameTransport {X : Scheme.{0}} {V W : X.Opens} (h : V = W) :
    n6ChartTransport h = n6NoneTransport h := by
  subst W
  rfl

theorem atlasN6ProjectionApp {K : Type} [Field K] {g : ℕ} {Y : Scheme.{0}}
    (π : Y ⟶ space (Option (Fin g)) K)
    [IsFinite π] [IsDominant π] [AlgebraicGeometry.IsReduced (space (Option (Fin g)) K)] :
    Function.Injective (π.app (U K none)).hom ∧ (π.app (U K none)).hom.Finite := by
  have dom := IsSchemeTheoreticallyDominant.of_isDominant π
  exact ⟨π.app_injective (U K none), (finiteAffine π (U K none) (affine_U K none)).2⟩

theorem atlasN6ProjectionLinear {K I : Type} [Field K] [CharZero K] (g : ℕ)
    (Y : Over (Spec (.of K))) [IsIntegral Y.left] [TopologicalSpace.NoetherianSpace Y.left]
    (proper : IsProper Y.hom) (dim : topologicalKrullDim Y.left = g)
    (e : Y.left ⟶ space I K) [IsClosedImmersion e]
    (he : e ≫ projection I K = Y.hom) (i : I)
    (hit : (e ⁻¹' (U K i : Set (space I K))).Nonempty) :
    ∃ v : Option (Fin g) → MvPolynomial I K, v none = MvPolynomial.X i ∧
    (∀ j, v j ∈ grading I K 1) ∧
    ∃ π : Y.left ⟶ space (Option (Fin g)) K, π ≫ projection _ K = Y.hom ∧
      IsFinite π ∧ IsDominant π ∧
      ∃ first : π ⁻¹ᵁ U K none = e ⁻¹ᵁ U K i,
        let q := (n6ChartTransport first).toRingHom.comp ((π.app (U K none)).hom.comp
          ((chartEquiv K none).toRingHom.comp (renameEquiv K (n6ChartIndex g)).toRingEquiv.toRingHom))
        Function.Injective (π.app (U K none)).hom ∧ (π.app (U K none)).hom.Finite ∧
        (∀ j : Fin g, n6ChartTransport first
          (π.app (U K none) (sectionEquiv K none (ratio K none (some j)))) =
            e.app (U K i) (chartEquiv K i (specialize K i (v (some j))))) ∧
        IsDomain Γ(Y.left,e ⁻¹ᵁ U K i) ∧ Function.Injective q ∧ q.Finite ∧
        (∀ j, q (MvPolynomial.X j) =
          e.app (U K i) (chartEquiv K i (specialize K i (v (some j))))) := by
  obtain ⟨v,hv,h0,_,f,π,base,_,_,first,_,_,_,frames,finish⟩ :=
    n6_chosen_chart_projection g Y dim.le e he i hit
  obtain ⟨fin,dom,red⟩ := finish proper dim
  obtain ⟨inj,finite⟩ := atlasN6ProjectionApp π
  have linear (j : Fin g) : n6ChartTransport first
      (π.app (U K none) (sectionEquiv K none (ratio K none (some j)))) =
      e.app (U K i) (chartEquiv K i (specialize K i (v (some j)))) := by
    have h := n6_chosen_polynomial_pullback Y e he i v hv h0 π base first frames
      (MvPolynomial.X ⟨some j,by simp⟩)
    rw [MvPolynomial.eval₂Hom_X] at h
    change n6NoneTransport first
      (π.app (U K none) (chartEquiv K none (MvPolynomial.X ⟨some j,by simp⟩))) = _ at h
    rw [chartEquiv_X] at h
    rw [atlasN6SameTransport]
    exact h
  haveI : Nonempty (e ⁻¹ᵁ U K i) := by
    obtain ⟨x,hx⟩ := hit
    exact ⟨⟨x,hx⟩⟩
  have scalar := (n6ChartScalarCompatibility Y π e i he base first
    ((affine_U K i).preimage e)).2.1
  obtain ⟨domain,hi,hf,_,ht⟩ := n6ChartAlgebraTransport Y π e i he first inj finite
    (fun j => v (some j)) linear scalar
  exact ⟨v,h0,hv,π,base,fin,dom,first,inj,finite,linear,domain,hi,hf,ht⟩

theorem atlasN6ProjectionFamily {K I : Type} [Field K] [CharZero K] (g : ℕ)
    (Y : Over (Spec (.of K))) [IsIntegral Y.left] [TopologicalSpace.NoetherianSpace Y.left]
    (proper : IsProper Y.hom) (dim : topologicalKrullDim Y.left = g)
    (e : Y.left ⟶ space I K) [IsClosedImmersion e]
    (he : e ≫ projection I K = Y.hom) (i : I)
    (hit : (e ⁻¹' (U K i : Set (space I K))).Nonempty)
    (traceData : ∀ q : MvPolynomial (Fin g) K →+* Γ(Y.left,e ⁻¹ᵁ U K i),
      IsDomain Γ(Y.left,e ⁻¹ᵁ U K i) → Function.Injective q → q.Finite →
        ∃ (n : ℕ) (w : Fin n → Γ(Y.left,e ⁻¹ᵁ U K i))
          (A : Matrix (Fin n) (Fin n) (MvPolynomial (Fin g) K))
          (a : ℕ) (P : Fin n → MvPolynomial I K),
          A.det ≠ 0 ∧ q A.det ≠ 0 ∧
          (∀ j, (P j).IsHomogeneous a ∧
            e.app (U K i) (chartEquiv K i (specialize K i (P j))) = w j) ∧
          (letI := q.toAlgebra; letI := (q.comp (algebraMap K (MvPolynomial (Fin g) K))).toAlgebra;
            Function.Surjective (localizedGenerators (Fin g) K w (q A.det)))) :
    ∃ v : Option (Fin g) → MvPolynomial I K, v none = MvPolynomial.X i ∧
    (∀ j, v j ∈ grading I K 1) ∧
    ∃ π : Y.left ⟶ space (Option (Fin g)) K, π ≫ projection _ K = Y.hom ∧
      IsFinite π ∧ IsDominant π ∧
      ∃ first : π ⁻¹ᵁ U K none = e ⁻¹ᵁ U K i,
        let q := (n6ChartTransport first).toRingHom.comp ((π.app (U K none)).hom.comp
          ((chartEquiv K none).toRingHom.comp (renameEquiv K (n6ChartIndex g)).toRingEquiv.toRingHom))
        Function.Injective (π.app (U K none)).hom ∧ (π.app (U K none)).hom.Finite ∧
        (∀ j : Fin g, n6ChartTransport first
          (π.app (U K none) (sectionEquiv K none (ratio K none (some j)))) =
            e.app (U K i) (chartEquiv K i (specialize K i (v (some j))))) ∧
        IsDomain Γ(Y.left,e ⁻¹ᵁ U K i) ∧ Function.Injective q ∧ q.Finite ∧
        (∀ j, q (MvPolynomial.X j) =
          e.app (U K i) (chartEquiv K i (specialize K i (v (some j))))) ∧
        ∃ (n : ℕ) (w : Fin n → Γ(Y.left,e ⁻¹ᵁ U K i))
          (A : Matrix (Fin n) (Fin n) (MvPolynomial (Fin g) K))
          (a : ℕ) (P : Fin n → MvPolynomial I K),
          A.det ≠ 0 ∧ q A.det ≠ 0 ∧
          (∀ j, (P j).IsHomogeneous a ∧
            e.app (U K i) (chartEquiv K i (specialize K i (P j))) = w j) ∧
          (letI := q.toAlgebra; letI := (q.comp (algebraMap K (MvPolynomial (Fin g) K))).toAlgebra;
            Function.Surjective (localizedGenerators (Fin g) K w (q A.det))) := by
  obtain ⟨v,h0,hv,π,base,fin,dom,first,inj,finite,linear,domain,hi,hf,ht⟩ :=
    atlasN6ProjectionLinear g Y proper dim e he i hit
  exact ⟨v,h0,hv,π,base,fin,dom,first,inj,finite,linear,domain,hi,hf,ht,
    traceData _ domain hi hf⟩

end Q484.Projection
