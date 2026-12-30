import AtlasN6CutoffBaseRoot
import AtlasN6CutoffGlueEnergy
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Tubes Q484.Main Q484.Projection.ProjectiveChart Q484.PositiveSection Filter Metric MeasureTheory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000

theorem Q484.Tubes.atlasN6CutoffBaseEnergy {K : Type} [Field K] [Algebra K ℂ]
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
          ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
            (Jlp : H →ₗᵢ[ℝ] Lp ℂ 2 μ) (v : H)
            (vfun : (Over.mk (fieldSpecMap K ℂ) ⟶ A.variety) → ℂ),
            vfun =ᵐ[μ] (Jlp v : (Over.mk (fieldSpecMap K ℂ) ⟶ A.variety) → ℂ) →
            (∀ i : Fin d, ∀ᵐ y ∂μ.restrict {y | inChart (y.left ≫ emb) i},
              projectiveNorm (y.left ≫ emb) i ^ M j * ‖coeff y i‖ = ‖vfun y‖) →
            u =ᵐ[μ] (fun y => ‖Jlp v y‖) ∧ (∫ y, u y ^ 2 ∂μ) = ‖v‖ ^ 2 ∧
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
            u x ≤ (B * Real.exp (a * Lip)) * (M j : ℝ) ^ g * ‖v‖ := by
  filter_upwards [atlasN6CutoffBaseRoot E emb htop μ h a L ha hL hlip g B Lip hB hLip] with b hb
  intro R M hR hM
  filter_upwards [hb R M hR hM] with j hj
  intro coeff transition hc
  obtain ⟨u, hu, hu2, agree, estimate⟩ := hj coeff transition hc
  refine ⟨u, hu, hu2, agree, ?_⟩
  intro H nh ih Jlp v vfun hv localEq
  have energy := @atlasN6CutoffGlueEnergy K inferInstance inferInstance A d emb (M j) coeff u agree
  rw [← htop] at energy
  obtain ⟨same, mass⟩ := energy μ Jlp v vfun hv localEq
  exact ⟨same, mass, estimate ‖v‖ (norm_nonneg _) mass.le⟩
