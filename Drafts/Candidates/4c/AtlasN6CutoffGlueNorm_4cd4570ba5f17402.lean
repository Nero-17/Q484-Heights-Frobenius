import Q484.Tubes.ProjectiveRatio
import Q484.Tubes.ProjectiveFrame
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Readout Q484.Tubes Q484.Main Q484.Projection.ProjectiveChart MvPolynomial
open scoped CategoryTheory.MonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

theorem Q484.Tubes.atlasN6CutoffGlueNorm {K : Type} [Field K] [Algebra K ℂ]
    {A : AbelianVariety K} (E : VectorExtension A) {d : ℕ}
    (emb : A.variety.left ⟶ space (Fin d) K) (M : ℕ)
    (coeff : (Over.mk (fieldSpecMap K ℂ) ⟶ A.variety) → Fin d → ℂ)
    (transition : ∀ (x : Over.mk (fieldSpecMap K ℂ) ⟶ A.variety) (i j : Fin d),
      inChart (x.left ≫ emb) i → ∀ hj : inChart (x.left ≫ emb) j,
      coeff x j = coeff x i * affineCoord (x.left ≫ emb) j hj i ^ M) :
    ∃ u : (Over.mk (fieldSpecMap K ℂ) ⟶ A.variety) → ℝ,
      (∀ x, 0 ≤ u x) ∧
      (∀ x i, inChart (x.left ≫ emb) i →
        u x = ‖coeff x i‖ * projectiveNorm (x.left ≫ emb) i ^ M) ∧
      ∀ i : Fin d,
        letI : Algebra K Γ(A.variety.left, emb ⁻¹ᵁ U K i) := sectionAlgebra (A := A.variety) (emb ⁻¹ᵁ U K i)
        ∀ (q : poly K i →ₐ[K] Γ(A.variety.left, emb ⁻¹ᵁ U K i)),
          (∀ r, q r = emb.app (U K i) (chartEquiv K i r)) →
          ∀ (p : fieldRows E.total ℂ) (hp : inChart (projectPoint E emb p) i),
            u (p.toMul ≫ E.projection) = ‖coeff (p.toMul ≫ E.projection) i‖ *
              ‖Q484.PositiveSection.frame (fun l : {l : Fin d // l ≠ i} => q (X l))
                (ambientEval (emb ⁻¹ᵁ U K i) (p.toMul ≫ E.projection) hp)‖ ^ M := by
  classical
  have cover (x : Over.mk (fieldSpecMap K ℂ) ⟶ A.variety) :
      ∃ i, inChart (x.left ≫ emb) i := by
    obtain ⟨r,hr⟩ := normalized_exists (x.left ≫ emb)
    obtain ⟨i,hi⟩ := hr.unit
    exact ⟨i,(hr.mem i).mp (by rw [hi]; exact one_ne_zero)⟩
  let u := fun x => ‖coeff x (cover x).choose‖ *
    projectiveNorm (x.left ≫ emb) (cover x).choose ^ M
  have agree (x : Over.mk (fieldSpecMap K ℂ) ⟶ A.variety) (i : Fin d)
      (hi : inChart (x.left ≫ emb) i) :
      u x = ‖coeff x i‖ * projectiveNorm (x.left ≫ emb) i ^ M := by
    unfold u
    rw [transition x i _ hi (cover x).choose_spec, norm_mul, norm_pow, mul_assoc,
      ← mul_pow, affineCoord_norm_mul_projectiveNorm]
  refine ⟨u, fun x => mul_nonneg (norm_nonneg _) (pow_nonneg (projectiveNorm_nonneg _ _) _),
    agree, ?_⟩
  intro i
  letI : Algebra K Γ(A.variety.left, emb ⁻¹ᵁ U K i) := sectionAlgebra (A := A.variety) (emb ⁻¹ᵁ U K i)
  intro q hq p hp
  rw [projectiveFrame_eq E emb i q hq p hp]
  have hproj : (p.toMul ≫ E.projection).left ≫ emb = projectPoint E emb p :=
    Category.assoc p.toMul.left E.projection.left emb
  rw [← hproj]
  exact agree _ i (by rw [hproj]; exact hp)
