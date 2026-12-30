import AtlasN6CutoffGlueNorm
import AtlasN6CutoffIntegrable
import AtlasN6CutoffLocalMass
import AtlasN6CutoffRoot
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Tubes Q484.Main Q484.Projection.ProjectiveChart Q484.PositiveSection Filter Metric MeasureTheory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000

theorem Q484.Tubes.atlasN6CutoffBaseRoot {K : Type} [Field K] [Algebra K ℂ]
    {A : AbelianVariety K} (E : VectorExtension A) {d : ℕ}
    (emb : A.variety.left ⟶ space (Fin d) K)
    [MetricSpace (Over.mk (fieldSpecMap K ℂ) ⟶ A.variety)]
    (htop : (inferInstance : TopologicalSpace (Over.mk (fieldSpecMap K ℂ) ⟶ A.variety)) =
      fieldPointTopology ℂ A.variety)
    [MeasurableSpace (Over.mk (fieldSpecMap K ℂ) ⟶ A.variety)]
    [BorelSpace (Over.mk (fieldSpecMap K ℂ) ⟶ A.variety)]
    (μ : Measure (Over.mk (fieldSpecMap K ℂ) ⟶ A.variety)) [IsFiniteMeasure μ]
    (h : (Over.mk (fieldSpecMap K ℂ) ⟶ A.variety) → ℝ)
    (a L : ℝ) (ha : 0 < a) (hL : 0 ≤ L)
    (hlip : ∀ x y, |h x - h y| ≤ L * dist x y)
    (g : ℕ) (B Lip : ℝ) (hB : 0 ≤ B) (hLip : 0 ≤ Lip) :
    ∀ᶠ b : ℕ in atTop, ∀ (R : ℕ → ℝ) (M : ℕ → ℕ), Tendsto R atTop atTop →
      Tendsto (fun j => (M j : ℝ) * (R j ^ b)⁻¹) atTop atTop →
      ∀ᶠ j in atTop, ∀ coeff : (Over.mk (fieldSpecMap K ℂ) ⟶ A.variety) → Fin d → ℂ,
        (∀ (x : Over.mk (fieldSpecMap K ℂ) ⟶ A.variety) (i k : Fin d),
          inChart (x.left ≫ emb) i → ∀ hk : inChart (x.left ≫ emb) k,
          coeff x k = coeff x i * affineCoord (x.left ≫ emb) k hk i ^ M j) →
        (∀ (x : Over.mk (fieldSpecMap K ℂ) ⟶ A.variety) i,
          inChart (x.left ≫ emb) i → ContinuousAt (fun y => coeff y i) x) →
        ∃ u : (Over.mk (fieldSpecMap K ℂ) ⟶ A.variety) → ℝ,
          Continuous u ∧ Integrable (fun y => u y ^ 2) μ ∧
          (∀ x i, inChart (x.left ≫ emb) i →
            u x = ‖coeff x i‖ * projectiveNorm (x.left ≫ emb) i ^ M j) ∧
          ∀ V : ℝ, 0 ≤ V → (∫ y, u y ^ 2 ∂μ) ≤ V ^ 2 →
          ∀ x, 4 * (R j ^ b)⁻¹ ≤ h x → ∀ i : Fin d,
            let S := closedBall x (a / (M j : ℝ))
            let w := fun y : Over.mk (fieldSpecMap K ℂ) ⟶ A.variety => projectiveNorm (y.left ≫ emb) i
            (∀ y ∈ S, inChart (y.left ≫ emb) i) →
            (∀ y ∈ S, 0 < w y) →
            (∀ y ∈ S, |Real.log (w x) - Real.log (w y)| ≤ Lip * dist y x) →
            IntegrableOn (fun y => ‖coeff y i‖ ^ 2) S μ →
            1 ≤ μ.real S * (B * (M j : ℝ) ^ g) ^ 2 →
            ((∀ y ∈ S, 2 * (R j ^ b)⁻¹ ≤ h y) →
              μ.real S * ‖coeff x i‖ ^ 2 ≤ ∫ y in S, ‖coeff y i‖ ^ 2 ∂μ) →
            u x ≤ (B * Real.exp (a * Lip)) * (M j : ℝ) ^ g * V := by
  filter_upwards [atlasN6CutoffRoot μ h a L ha hL hlip g B Lip hB hLip] with b hb
  intro R M hR hM
  filter_upwards [hb R M hR hM] with j hj
  intro coeff transition hc
  obtain ⟨u, _, agree, _⟩ := atlasN6CutoffGlueNorm E emb (M j) coeff transition
  have hi := @atlasN6CutoffIntegrable K inferInstance inferInstance A d emb (M j) coeff u agree
  rw [← htop] at hi
  obtain ⟨hu, hu2⟩ := hi μ hc
  refine ⟨u, hu, hu2, agree, ?_⟩
  intro V hV hglobal x hx i S w hchart hw hl hf hvol hmean
  obtain ⟨hlocal, hmass⟩ := atlasN6CutoffLocalMass μ x a (M j) w u
    (fun y => coeff y i) V hu2 hglobal (fun y hy => agree y i (hchart y hy))
  rw [agree x i (hchart x (Metric.mem_closedBall_self (by positivity)))]
  exact hj x hx w (fun y => coeff y i) V hV hw hl hf hlocal hvol hmean hmass
