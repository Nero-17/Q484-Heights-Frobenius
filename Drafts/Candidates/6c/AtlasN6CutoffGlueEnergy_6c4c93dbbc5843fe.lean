import Q484.Geometry.Abelian
import Mathlib
import Q484.Tubes.ProjectiveRatio
import Q484.Geometry.Chart
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Tubes Q484.Main Q484.Projection.ProjectiveChart MeasureTheory Filter
open scoped InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000

theorem Q484.Tubes.atlasN6CutoffGlueEnergy {K : Type} [Field K] [Algebra K ℂ]
    (A : AbelianVariety K) {d : ℕ} (emb : A.variety.left ⟶ space (Fin d) K) (M : ℕ)
    (coeff : (Over.mk (fieldSpecMap K ℂ) ⟶ A.variety) → Fin d → ℂ)
    (u : (Over.mk (fieldSpecMap K ℂ) ⟶ A.variety) → ℝ)
    (agree : ∀ x i, inChart (x.left ≫ emb) i →
      u x = ‖coeff x i‖ * projectiveNorm (x.left ≫ emb) i ^ M) :
    letI : TopologicalSpace (Over.mk (fieldSpecMap K ℂ) ⟶ A.variety) :=
      fieldPointTopology ℂ A.variety
    ∀ [MeasurableSpace (Over.mk (fieldSpecMap K ℂ) ⟶ A.variety)]
      [OpensMeasurableSpace (Over.mk (fieldSpecMap K ℂ) ⟶ A.variety)]
      (μ : Measure (Over.mk (fieldSpecMap K ℂ) ⟶ A.variety))
      {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
      (Jlp : H →ₗᵢ[ℝ] Lp ℂ 2 μ) (v : H)
      (vfun : (Over.mk (fieldSpecMap K ℂ) ⟶ A.variety) → ℂ),
      vfun =ᵐ[μ] (Jlp v : (Over.mk (fieldSpecMap K ℂ) ⟶ A.variety) → ℂ) →
      (∀ i : Fin d, ∀ᵐ x ∂μ.restrict {x | inChart (x.left ≫ emb) i},
        projectiveNorm (x.left ≫ emb) i ^ M * ‖coeff x i‖ = ‖vfun x‖) →
      u =ᵐ[μ] (fun x => ‖Jlp v x‖) ∧ (∫ x, u x ^ 2 ∂μ) = ‖v‖ ^ 2 := by
  classical
  letI : TopologicalSpace (Over.mk (fieldSpecMap K ℂ) ⟶ A.variety) :=
    fieldPointTopology ℂ A.variety
  intro ms om μ H nh ih Jlp v vfun hv localEq
  have hall : ∀ᵐ x ∂μ, ∀ i : Fin d, inChart (x.left ≫ emb) i →
      projectiveNorm (x.left ≫ emb) i ^ M * ‖coeff x i‖ = ‖vfun x‖ := by
    apply ae_all_iff.mpr
    intro i
    have hs : MeasurableSet {x : Over.mk (fieldSpecMap K ℂ) ⟶ A.variety |
        inChart (x.left ≫ emb) i} :=
      (fieldPoint_domain_open (A := A.variety) (L := ℂ) (emb ⁻¹ᵁ U K i)).measurableSet
    exact (ae_restrict_iff' hs).mp (localEq i)
  have same : u =ᵐ[μ] (fun x => ‖Jlp v x‖) := by
    filter_upwards [hall, hv] with x hx he
    obtain ⟨r,hr⟩ := normalized_exists (x.left ≫ emb)
    obtain ⟨i,hi⟩ := hr.unit
    have hmem : inChart (x.left ≫ emb) i := (hr.mem i).mp (by rw [hi]; exact one_ne_zero)
    exact (agree x i hmem).trans ((mul_comm _ _).trans ((hx i hmem).trans (congrArg (fun z : ℂ => ‖z‖) he)))
  refine ⟨same, ?_⟩
  calc
    _ = ∫ x, ⟪Jlp v x, Jlp v x⟫_ℝ ∂μ := by
      apply integral_congr_ae
      filter_upwards [same] with x hx
      change u x ^ 2 = ⟪Jlp v x, Jlp v x⟫_ℝ
      rw [hx, real_inner_self_eq_norm_sq]
    _ = ⟪Jlp v, Jlp v⟫_ℝ := rfl
    _ = ‖v‖ ^ 2 := by rw [real_inner_self_eq_norm_sq, Jlp.norm_map]
