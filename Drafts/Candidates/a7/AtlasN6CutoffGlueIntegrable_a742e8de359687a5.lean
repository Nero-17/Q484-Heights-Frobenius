import AtlasN6CutoffGlueMass
import AtlasN6CutoffIntegrable
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Tubes Q484.Main Q484.Projection.ProjectiveChart MeasureTheory Metric
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000

theorem Q484.Tubes.atlasN6CutoffGlueIntegrable {K : Type} [Field K] [Algebra K ℂ]
    {A : AbelianVariety K} (E : VectorExtension A) {d : ℕ}
    (emb : A.variety.left ⟶ space (Fin d) K) (M : ℕ)
    (coeff : (Over.mk (fieldSpecMap K ℂ) ⟶ A.variety) → Fin d → ℂ)
    (transition : ∀ (x : Over.mk (fieldSpecMap K ℂ) ⟶ A.variety) (i j : Fin d),
      inChart (x.left ≫ emb) i → ∀ hj : inChart (x.left ≫ emb) j,
      coeff x j = coeff x i * affineCoord (x.left ≫ emb) j hj i ^ M) :
    letI : TopologicalSpace (Over.mk (fieldSpecMap K ℂ) ⟶ A.variety) :=
      fieldPointTopology ℂ A.variety
    ∀ [MeasurableSpace (Over.mk (fieldSpecMap K ℂ) ⟶ A.variety)]
      [OpensMeasurableSpace (Over.mk (fieldSpecMap K ℂ) ⟶ A.variety)]
      (ν : Measure (Over.mk (fieldSpecMap K ℂ) ⟶ A.variety)) [IsFiniteMeasure ν],
      (∀ (x : Over.mk (fieldSpecMap K ℂ) ⟶ A.variety) i,
        inChart (x.left ≫ emb) i → ContinuousAt (fun y => coeff y i) x) →
      ∃ u : (Over.mk (fieldSpecMap K ℂ) ⟶ A.variety) → ℝ,
        (∀ x, 0 ≤ u x) ∧ Continuous u ∧ Integrable (fun y => u y ^ 2) ν ∧
        (∀ x i, inChart (x.left ≫ emb) i →
          u x = ‖coeff x i‖ * projectiveNorm (x.left ≫ emb) i ^ M) ∧
        ∀ {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
          (μ : Measure X) (coord : X → (Over.mk (fieldSpecMap K ℂ) ⟶ A.variety))
          (x : X) (a C V : ℝ) (i : Fin d), 0 ≤ C →
          let S := closedBall x (a / (M : ℝ))
          AEMeasurable coord (μ.restrict S) →
          (μ.restrict S).map coord ≤ ENNReal.ofReal C • ν →
          (∫ y, u y ^ 2 ∂ν) ≤ V ^ 2 →
          (∀ y ∈ S, inChart ((coord y).left ≫ emb) i) →
          let f := fun y => coeff (coord y) i
          let w := fun y => projectiveNorm ((coord y).left ≫ emb) i
          IntegrableOn (fun y => (‖f y‖ * w y ^ M) ^ 2) S μ ∧
          (∫ y in S, (‖f y‖ * w y ^ M) ^ 2 ∂μ) ≤ (Real.sqrt C * V) ^ 2 := by
  letI : TopologicalSpace (Over.mk (fieldSpecMap K ℂ) ⟶ A.variety) :=
    fieldPointTopology ℂ A.variety
  refine fun ms om ν fin hc => ?_
  exact atlasN6CutoffGlueMass E emb M coeff transition ν hc
    (fun u agree hcont => atlasN6CutoffIntegrable A emb M coeff u agree ν hcont)
