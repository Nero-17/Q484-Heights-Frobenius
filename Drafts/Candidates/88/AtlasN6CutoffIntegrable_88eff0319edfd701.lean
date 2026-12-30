import Q484.Geometry.ProperCompact
import Q484.Geometry.SectionPullValue
import Q484.Tubes.ProjectiveFrame
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Tubes Q484.Main Q484.Projection.ProjectiveChart MeasureTheory Filter
open scoped Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000

theorem Q484.Tubes.atlasN6CutoffIntegrable {K : Type} [Field K] [Algebra K ℂ]
    (A : AbelianVariety K) {d : ℕ} (emb : A.variety.left ⟶ space (Fin d) K) (M : ℕ)
    (coeff : (Over.mk (fieldSpecMap K ℂ) ⟶ A.variety) → Fin d → ℂ)
    (u : (Over.mk (fieldSpecMap K ℂ) ⟶ A.variety) → ℝ)
    (agree : ∀ x i, inChart (x.left ≫ emb) i →
      u x = ‖coeff x i‖ * projectiveNorm (x.left ≫ emb) i ^ M) :
    letI : TopologicalSpace (Over.mk (fieldSpecMap K ℂ) ⟶ A.variety) :=
      fieldPointTopology ℂ A.variety
    ∀ [MeasurableSpace (Over.mk (fieldSpecMap K ℂ) ⟶ A.variety)]
      [OpensMeasurableSpace (Over.mk (fieldSpecMap K ℂ) ⟶ A.variety)]
      (ν : Measure (Over.mk (fieldSpecMap K ℂ) ⟶ A.variety)) [IsFiniteMeasure ν],
      (∀ (x : Over.mk (fieldSpecMap K ℂ) ⟶ A.variety) i,
        inChart (x.left ≫ emb) i → ContinuousAt (fun y => coeff y i) x) →
      Continuous u ∧ Integrable (fun y => u y ^ 2) ν := by
  classical
  letI : TopologicalSpace (Over.mk (fieldSpecMap K ℂ) ⟶ A.variety) :=
    fieldPointTopology ℂ A.variety
  refine fun ms om ν fin hc => ?_
  have hu : Continuous u := by
    apply continuous_iff_continuousAt.mpr
    intro x
    obtain ⟨r,hr⟩ := normalized_exists (x.left ≫ emb)
    obtain ⟨i,hi⟩ := hr.unit
    have hx : inChart (x.left ≫ emb) i := (hr.mem i).mp (by rw [hi]; exact one_ne_zero)
    let V := emb ⁻¹ᵁ U K i
    have hV : x.left (⊥ : PrimeSpectrum ℂ) ∈ V := hx
    let q := fun k : Fin d => emb.app (U K i) (sectionEquiv K i (ratio K i k))
    let z := fun y k => totalEval V x hV y (q k)
    have he (y : Over.mk (fieldSpecMap K ℂ) ⟶ A.variety)
        (hy : y.left (⊥ : PrimeSpectrum ℂ) ∈ V) (k : Fin d) :
        z y k = affineCoord (y.left ≫ emb) i hy k := by
      unfold z
      rw [totalEval_of_mem V x hV y hy]
      exact sectionPullValue y.left emb (U K i) (sectionEquiv K i (ratio K i k)) hy
    have hz (k : Fin d) : ContinuousAt (fun y => z y k) x :=
      continuousAt_totalEval V x hV (q k)
    have hsum (s : Finset (Fin d)) : ContinuousAt (fun y => ∑ k ∈ s, ‖z y k‖ ^ 2) x := by
      induction s using Finset.induction_on with
      | empty => simp only [Finset.sum_empty]; exact continuousAt_const
      | @insert k s hk ih =>
        simp only [Finset.sum_insert hk]
        exact ((hz k).norm.pow 2).add ih
    have hpos : 0 < Real.sqrt (∑ k, ‖z x k‖ ^ 2) := by
      simp only [he x hV]
      exact affineCoord_length_pos (x.left ≫ emb) i hx
    have hratio := (hz i).norm.div (hsum Finset.univ).sqrt hpos.ne'
    apply ((hc x i hx).norm.mul (hratio.pow M)).congr
    filter_upwards [(fieldPoint_domain_open (A := A.variety) (L := ℂ) V).mem_nhds hV] with y hy
    change y.left (⊥ : PrimeSpectrum ℂ) ∈ V at hy
    change ‖coeff y i‖ * (‖z y i‖ / Real.sqrt (∑ k, ‖z y k‖ ^ 2)) ^ M = u y
    rw [agree y i hy, projectiveNorm_eq (y.left ≫ emb) i i hy]
    simp only [he y hy]
  letI : CompactSpace (Over.mk (fieldSpecMap K ℂ) ⟶ A.variety) :=
    proper_fieldPoints_compact A.variety ℂ
  exact ⟨hu, integrableOn_univ.mp ((hu.pow 2).continuousOn.integrableOn_of_subset_isCompact
    isCompact_univ MeasurableSet.univ Set.Subset.rfl (measure_ne_top ν _))⟩
