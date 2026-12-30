import Q484.AddChange.RowLocal
import Q484.HeightFull.VectorAffine
import Q484.HeightFull.MarkedVectorPlace

open NumberField CategoryTheory AlgebraicGeometry Q484.Main Q484.Geometry Q484.AddSection
open Q484.AddGraph Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart
open scoped CategoryTheory.MonObj
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 3600000
set_option backward.isDefEq.respectTransparency false

theorem Q484.HeightFull.n22SingleOriginFiniteRow : (open NumberField CategoryTheory AlgebraicGeometry Q484.Main Q484.Geometry Q484.AddSection Q484.AddGraph Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart in
open scoped CategoryTheory.MonObj in
∀ (K : Type) [Field K] [NumberField K] (A : AbelianVariety K)
  (E : VectorExtension A) (e : A.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e]
  (_ : e ≫ projection (Fin 3) K = A.variety.hom)
  (V : E.total.left.Opens) (hV : E.projection.left ⁻¹ᵁ (e ⁻¹ᵁ U K 2) ≤ V)
  (f : Fin 3 → Γ(E.total.left,V)) (A₀ : Fin 5 → K)
  (_ : Q484.HeightFull.VectorAffineModel e A₀),
  ∃ (M P : ℕ) (d : ℝ), 0 < M ∧ 0 < P ∧ 0 ≤ d ∧
  ∀ (F : Type) [Field F] [NumberField F] [Algebra K F]
    (Y : E.ambientPoints F) (N : ℕ), 0 < N → N • Y = 0 →
    ∀ (hy : (E.project _ Y).toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U K 2)
      (v : FinitePlace F) (j : Fin 3),
      let X := pivotRatios e 2 (E.project _ Y) hy 0
      let L := fun b : ℕ => Real.log ((v (b : F))⁻¹)
      Real.log (max 1 (v (ambientEval V Y.toMul (hV hy) (f j)))) ≤
        ((1 + d) * L M + 2 * d * L P) +
          (6 * d) * (L N + Real.log (max 1 (v X)) / 2)) := by
  intro K _ _ A E e _ he V hV f A₀ hcurve
  obtain ⟨M, d, _, hM, hd, _, rows⟩ := rowLocal E e he 2 V hV f 0
  obtain ⟨P, _, hP, _, coeff⟩ := Q484.Height.vectorCoefficientsUniform A₀
  refine ⟨M, P, d, hM, hP, hd, ?_⟩
  intro F _ _ _ Y N hN tors hy v j X L
  have nonneg (b : ℕ) (hb : 0 < b) : 0 ≤ L b := by
    have hp : 0 < v (b : F) := lt_of_le_of_ne (NonnegHomClass.apply_nonneg v _)
      (Ne.symm ((map_ne_zero v).mpr (Nat.cast_ne_zero.mpr hb.ne')))
    apply Real.log_nonneg
    rw [one_le_inv₀ hp]
    exact (show IsNonarchimedean v from fun x y => map_add_le_max v x y).apply_natCast_le_one
      (by simp) (map_one v)
  have hm := nonneg M hM
  have hn := nonneg N hN
  obtain ⟨hp, _, _, hc, _⟩ := coeff F
  have hr := hp v
  change 0 ≤ L P at hr
  have hx : 0 ≤ Real.log (max 1 (v X)) := Real.log_nonneg (le_max_left _ _)
  have hv : v X ≤ Real.exp (Real.log (max 1 (v X))) := by
    rw [Real.exp_log (zero_lt_one.trans_le (le_max_left _ _))]
    exact le_max_right _ _
  obtain ⟨eqn, triple⟩ := Q484.HeightFull.vectorAffine e A₀ hcurve
    (fun _ : Unit => E.project _ Y) (fun _ => hy)
  have pivotBound : logSize (pivotRatios e 2 (E.project _ Y) hy) v.1 ≤
      3 * Real.log (max 1 (v X)) + 2 * L P :=
    Q484.Height.vectorPivotLogFinite v (eqn ()) hr hx (hc v 0) (hc v 1) (hc v 2)
      (hc v 3) (hc v 4) hv _ (triple ())
  have hrow := (rows F Y N 0 hN (Nat.zero_le _) (by rw [zero_smul]; exact tors)
    hy (hV hy)).1 v j
  apply Real.log_le_iff_le_exp (zero_lt_one.trans_le (le_max_left _ _)) |>.mpr
  apply max_le
  · apply Real.one_le_exp_iff.mpr
    positivity
  · refine hrow.trans (Real.exp_le_exp.mpr ?_)
    change L M + d * (logSize (pivotRatios e 2 (E.project _ Y) hy) v.1 + (L M + L N)) ≤ _
    linarith only [mul_le_mul_of_nonneg_left pivotBound hd, mul_nonneg hd hn]
