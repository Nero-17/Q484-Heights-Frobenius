import AtlasN6CutoffUniformRep
import AtlasN6CutoffThreshold
import AtlasN6CutoffBall
import Q484.Tubes.LogLipschitz
open CategoryTheory AlgebraicGeometry MvPolynomial Q484.Geometry Q484.Projection.ProjectiveChart Q484.PositiveSection Q484.Arch Q484.Readout Q484.TangentBase Q484.Spread Filter Metric Q484.Tubes Q484.ChartFull
open scoped CategoryTheory.MonObj NNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000

theorem Q484.Tubes.atlasN6CutoffCommonBudget {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K}
    {E : VectorExtension A} {n : ℕ}
    {exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ}
    (t : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) ≃ₗ[ℂ] (Fin n → ℂ))
    {J : Type} [Fintype J] [DecidableEq J]
    (e : A.variety.left ⟶ space J K) [IsClosedImmersion e]
    [∀ j, Algebra K Γ(A.variety.left, e ⁻¹ᵁ U K j)]
    (hbase : ∀ j, ((affine_U K j).preimage e).isoSpec.inv ≫ (e ⁻¹ᵁ U K j).ι ≫ A.variety.hom =
      Spec.map (CommRingCat.ofHom (algebraMap K Γ(A.variety.left, e ⁻¹ᵁ U K j))))
    (q : ∀ j, poly K j →ₐ[K] Γ(A.variety.left, e ⁻¹ᵁ U K j))
    (hq : ∀ j p, q j p = e.app (U K j) (chartEquiv K j p))
    (bounded : ∀ j, ∃ B : ℝ, 0 ≤ B ∧ ∀ S : Set (boundedSpec (q j)), ∀ x : S,
      ∃ z : Fin n → ℂ, ‖z‖ ≤ B ∧ (exp (t.symm z)).toMul ≫ E.projection =
        specFamily (boundedEval (q j) x.val) ≫ projectiveChartMap A.variety e j (hbase j))
    (hexp : complexExponential E exp) (a : ℝ) (ha : 0 < a) :
    ∃ B L : ℝ, 0 ≤ B ∧ 0 ≤ L ∧
      (∀ i, ∀ φ : Γ(A.variety.left, e ⁻¹ᵁ U K i) →ₐ[K] ℂ,
        ∃ z : Fin n → ℂ, ‖z‖ ≤ B ∧
          (specFamily φ).left ≫ ((affine_U K i).preimage e).fromSpec =
            ((exp (t.symm z)).toMul ≫ E.projection).left) ∧
      ∀ᶠ b : ℕ in atTop, ∀ (R : ℕ → ℝ) (M : ℕ → ℕ), Tendsto R atTop atTop →
        Tendsto (fun j => (M j : ℝ) * (R j ^ b)⁻¹) atTop atTop →
        ∀ᶠ j in atTop, 0 < (R j ^ b)⁻¹ ∧ 1 ≤ (M j : ℝ) ∧
          a * L ≤ (M j : ℝ) * (R j ^ b)⁻¹ ∧ a / (M j : ℝ) ≤ 1 ∧
          ∀ i : J, ∀ z : Fin n → ℂ, ‖z‖ ≤ B →
            4 * (R j ^ b)⁻¹ ≤ projectiveNorm (projectPoint E e (exp (t.symm z))) i →
            ∀ y ∈ closedBall z (a / (M j : ℝ)),
              3 * (R j ^ b)⁻¹ ≤ projectiveNorm (projectPoint E e (exp (t.symm y))) i := by
  classical
  obtain ⟨B,hB,centers⟩ := atlasN6CutoffUniformRep t e hbase q hq bounded
  let S := closedBall (0 : Fin n → ℂ) (B + 1)
  choose D hd using fun i => log_lipschitz hexp t e i (isCompact_closedBall (0 : Fin n → ℂ) (B + 1))
  let L : ℝ := ∑ i, (D i : ℝ)
  have hL : 0 ≤ L := Finset.sum_nonneg (fun i _ => (D i).coe_nonneg)
  refine ⟨B,L,hB,hL,centers,?_⟩
  filter_upwards [atlasN6CutoffThreshold a (L + 1)] with b hb
  intro R M hR hM
  filter_upwards [hb R M hR hM] with j hj
  obtain ⟨_,heta,hsmall,hpos,hbudget⟩ := hj
  have hstep : a / (M j : ℝ) ≤ 1 := by
    rw [div_le_iff₀ (zero_lt_one.trans_le hpos), one_mul]
    exact (le_mul_of_one_le_right ha.le (by linarith : 1 ≤ L + 1)).trans
      (hbudget.trans (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)))
  refine ⟨heta,hpos,(mul_le_mul_of_nonneg_left (by linarith : L ≤ L + 1) ha.le).trans hbudget,hstep,?_⟩
  intro i z hz hc y hy
  have hzS : z ∈ S := by
    change dist z 0 ≤ B + 1
    rw [dist_zero_right]
    linarith
  have hyS : y ∈ S := by
    change dist y 0 ≤ B + 1
    refine (dist_triangle y z 0).trans ?_
    rw [dist_zero_right]
    exact (add_le_add ((mem_closedBall.mp hy).trans hstep) hz).trans (by rw [add_comm])
  have hi : (D i : ℝ) ≤ L :=
    Finset.single_le_sum (f := fun k => (D k : ℝ)) (fun k _ => (D k).coe_nonneg) (Finset.mem_univ i)
  let H := fun x : S => projectiveNorm (projectPoint E e (exp (t.symm x.val))) i
  have hLip : ∀ x y : S, |H x - H y| ≤ (D i : ℝ) * dist x y := by
    intro x y
    rw [← Real.dist_eq]
    exact (hd i).dist_le_mul x.val x.property y.val y.property
  exact atlasN6CutoffBall H a (D i) (R j ^ b)⁻¹ (M j) (D i).coe_nonneg hpos
    ((mul_le_mul_of_nonneg_left (by linarith : (D i : ℝ) ≤ L + 1) ha.le).trans hbudget)
    hLip ⟨z,hzS⟩ hc ⟨y,hyS⟩ hy
