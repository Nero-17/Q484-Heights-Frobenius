import Q484.Tubes.LogLipschitz
namespace Q484.Tubes
open CategoryTheory AlgebraicGeometry Q484.Tubes Q484.Geometry Q484.Readout Q484.Arch Q484.TangentBase Q484.Projection.ProjectiveChart Metric
open scoped CategoryTheory.MonObj Topology NNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000
open Filter
theorem n6ProjectiveDirectionalFactor :
open CategoryTheory AlgebraicGeometry Q484.Tubes Q484.Geometry Q484.Readout Q484.Arch Q484.TangentBase Q484.Projection.ProjectiveChart Metric in
open scoped CategoryTheory.MonObj in
∀ {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K} {E : VectorExtension A}
    {Idx : Type} [Fintype Idx]
    {exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ},
    complexExponential E exp → ∀ {n : ℕ}
    (t : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) ≃ₗ[ℂ] (Fin n → ℂ))
    (e : A.variety.left ⟶ space Idx K) (B : ℝ),
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (i : Idx) («η» : ℝ), 0 < «η» →
      ∀ χ : ℝ → ℝ, ContDiff ℝ 1 χ → (∀ u, u ≤ «η» → χ u = 0) →
        let H := fun z => projectiveNorm (projectPoint E e (exp (t.symm z))) i
        ∀ z ∈ closedBall (0 : Fin n → ℂ) (B + 1),
          (H z = 0 → fderiv ℝ (χ ∘ H) z = 0) ∧
          ‖fderiv ℝ (χ ∘ H) z‖ ≤ L * ‖deriv χ (H z)‖ ∧
          ∀ (v : Fin n → ℂ) (M : ℕ) (f : ℂ),
            ‖fderiv ℝ (χ ∘ H) z v‖ * H z ^ M * ‖f‖ ≤
              (L * ‖v‖) * (‖deriv χ (H z)‖ * H z ^ M * ‖f‖) := by
  intro K _ _ A E Idx _ exp hexp n t e B
  classical
  choose D hD using fun i => log_lipschitz hexp t e i
    (isCompact_closedBall (0 : Fin n → ℂ) (B + 2))
  let L : ℝ := ∑ i, (D i : ℝ)
  have hL : 0 ≤ L := Finset.sum_nonneg fun i _ => (D i).coe_nonneg
  refine ⟨L, hL, ?_⟩
  intro i scale hscale χ hs hz H z hzball
  have hn : closedBall (0 : Fin n → ℂ) (B + 2) ∈ 𝓝 z := by
    apply closedBall_mem_nhds_of_mem
    rw [mem_ball]
    exact lt_of_le_of_lt (mem_closedBall.mp hzball) (by linarith)
  have hH : LipschitzOnWith (D i) H (closedBall 0 (B + 2)) := hD i
  have hc : ContinuousAt H z := hH.continuousOn.continuousAt hn
  have hzero (hh : H z ≤ 0) : fderiv ℝ (χ ∘ H) z = 0 := by
    have eq : χ ∘ H =ᶠ[𝓝 z] fun _ => (0 : ℝ) :=
      (hc.eventually (gt_mem_nhds (hh.trans_lt hscale))).mono fun y hy => hz _ (le_of_lt hy)
    exact eq.fderiv_eq.trans (by simp)
  have hi : (D i : ℝ) ≤ L := Finset.single_le_sum
    (f := fun j => (D j : ℝ)) (fun j _ => (D j).coe_nonneg) (Finset.mem_univ i)
  have hb : ‖fderiv ℝ (χ ∘ H) z‖ ≤ L * ‖deriv χ (H z)‖ := by
    rw [norm_deriv_eq_norm_fderiv, mul_comm L]
    apply le_of_tendsto (Filter.Tendsto.mul_const
      (show Filter.Tendsto (fun b : ℝ => b) (𝓝[>] ‖fderiv ℝ χ (H z)‖) (𝓝 ‖fderiv ℝ χ (H z)‖) from tendsto_nhdsWithin_of_tendsto_nhds Filter.tendsto_id) L)
    filter_upwards [self_mem_nhdsWithin] with b hb
    have hlt : ‖fderiv ℝ χ (H z)‖ < b := hb
    have hb0 := (norm_nonneg _).trans hlt.le
    obtain ⟨s, hsz, hsχ⟩ := (hs.contDiffAt (x := H z)).exists_lipschitzOnWith_of_nnNorm_lt
      (⟨b, hb0⟩ : ℝ≥0) (show ‖fderiv ℝ χ (H z)‖₊ < (⟨b, hb0⟩ : ℝ≥0) from hlt)
    have hnz := Filter.inter_mem hn (hc.preimage_mem_nhds hsz)
    exact (norm_fderiv_le_of_lipschitzOn ℝ hnz
      (hsχ.comp (hH.mono Set.inter_subset_left) (fun _ hx => hx.2))).trans
        (mul_le_mul_of_nonneg_left hi hb0)
  refine ⟨fun hh => hzero hh.le, hb, ?_⟩
  intro v M f
  by_cases hp : 0 ≤ H z
  · have hv := (fderiv ℝ (χ ∘ H) z).le_opNorm v
    calc
      _ ≤ L * ‖deriv χ (H z)‖ * ‖v‖ * H z ^ M * ‖f‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (hv.trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _)))
          (pow_nonneg hp M)) (norm_nonneg _)
      _ = _ := by ring
  · have hd : deriv χ (H z) = 0 := by
      have eq : χ =ᶠ[𝓝 (H z)] fun _ => (0 : ℝ) :=
        Filter.Eventually.mono (gt_mem_nhds ((lt_of_not_ge hp).trans hscale))
          fun y hy => hz y (le_of_lt hy)
      exact eq.deriv_eq.trans (by simp)
    simp [hd, hzero (lt_of_not_ge hp).le]
end Q484.Tubes
