import Q484Recovery139Cond
import Q484.JointCrystal.Entry75PeriodZeta
open MvPolynomial Filter Topology Q484.Crystal
open scoped PeriodPair
namespace Q484.Height
noncomputable section

private theorem n17ActualX (L : PeriodPair) (z : ℂ) (hz : z ∉ L.lattice) :
    HasDerivAt ℘[L] (℘'[L] z) z := by
  simpa only [L.deriv_weierstrassP] using
    (L.analyticOnNhd_weierstrassP z hz).differentiableAt.hasDerivAt

private theorem n17ActualY (L : PeriodPair) (z : ℂ) (hz : z ∉ L.lattice) :
    HasDerivAt ℘'[L] (6 * ℘[L] z ^ 2 - L.g₂ / 2) z := by
  have hy := L.analyticOnNhd_derivWeierstrassP z hz
  have hn : ∀ᶠ w in 𝓝[≠] z, ℘'[L] w ≠ 0 := by
    refine hy.eventually_eq_zero_or_eventually_ne_zero.resolve_left ?_
    intro he
    have hall := L.analyticOnNhd_derivWeierstrassP.eqOn_of_preconnected_of_eventuallyEq
      (g := fun _ => (0 : ℂ)) analyticOnNhd_const
      (Set.Countable.isConnected_compl_of_one_lt_rank (by simp)
        (countable_of_Lindelof_of_discrete (X := L.lattice))).2 (z₀ := z) hz he
    have ht : Tendsto (fun w : ℂ => ℘'[L - (0 : ℂ)] w * w ^ 3) (𝓝[≠] 0) (𝓝 0) := by
      have hc : ContinuousAt (fun w : ℂ => ℘'[L - (0 : ℂ)] w * w ^ 3) 0 :=
        (L.analyticAt_derivWeierstrassPExcept 0).continuousAt.mul (continuousAt_id.pow 3)
      simpa using (hc.tendsto.mono_left (nhdsWithin_le_nhds (s := ({0} : Set ℂ)ᶜ)))
    have htwo : (fun w : ℂ => ℘'[L - (0 : ℂ)] w * w ^ 3) =ᶠ[𝓝[≠] 0] fun _ => 2 := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds (L.compl_lattice_sdiff_singleton_mem_nhds 0),
        self_mem_nhdsWithin] with w hw hw0
      have hwne : w ≠ 0 := hw0
      have hwl : w ∉ L.lattice := fun h => hw ⟨h, hwne⟩
      change ℘'[L - (0 : ℂ)] w * w ^ 3 = 2
      have hf := L.derivWeierstrassPExcept_def (0 : L.lattice) w
      simp only [ZeroMemClass.coe_zero, sub_zero, hall hwl, zero_add] at hf
      rw [hf, div_mul_cancel₀ _ (pow_ne_zero 3 hwne)]
    have h02 : (0 : ℂ) = 2 := tendsto_nhds_unique ht (tendsto_const_nhds.congr' htwo.symm)
    norm_num at h02
  have heq : deriv ℘'[L] =ᶠ[𝓝[≠] z] fun w => 6 * ℘[L] w ^ 2 - L.g₂ / 2 := by
    filter_upwards [hn, mem_nhdsWithin_of_mem_nhds (L.isClosed_lattice.isOpen_compl.mem_nhds hz)]
      with w hw hwL
    have hx := n17ActualX L w hwL
    have h1 := (L.analyticOnNhd_derivWeierstrassP w hwL).differentiableAt.hasDerivAt.pow 2
    have h2 := (((hx.pow 3).const_mul 4).sub (hx.const_mul L.g₂)).sub_const L.g₃
    have hrel : (fun u => ℘'[L] u ^ 2) =ᶠ[𝓝 w]
        fun u => 4 * ℘[L] u ^ 3 - L.g₂ * ℘[L] u - L.g₃ := by
      filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds hwL] with u hu
      exact L.derivWeierstrassP_sq u hu
    have hd := (h1.congr_of_eventuallyEq hrel.symm).unique h2
    norm_num at hd
    apply mul_left_cancel₀ hw
    linear_combination hd / 2
  have hc : ContinuousAt (fun w => 6 * ℘[L] w ^ 2 - L.g₂ / 2) z :=
    (continuousAt_const.mul ((L.analyticOnNhd_weierstrassP z hz).continuousAt.pow 2)).sub
      continuousAt_const
  have hd := tendsto_nhds_unique
    (hy.deriv.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    ((hc.tendsto.mono_left nhdsWithin_le_nhds).congr' heq.symm)
  rw [← hd]
  exact hy.differentiableAt.hasDerivAt

def n17ActualPoint (L : PeriodPair) (t z : ℂ) : Fin 3 → ℂ :=
  ![℘[L] z, ℘'[L] z, t - tracePeriodZeta L z]

theorem n17ActualChain (L : PeriodPair) (t z : ℂ) (hz : z ∉ L.lattice)
    (P : MvPolynomial (Fin 3) ℂ) :
    HasDerivAt (fun w => eval (n17ActualPoint L t w) P)
      (eval (n17ActualPoint L t z) (n17ZField L.g₂ P)) z := by
  obtain ⟨h0,h1,h2,hm⟩ := n17ZField_generators L.g₂
  have gen (i : Fin 3) : HasDerivAt (fun w => eval (n17ActualPoint L t w) (X i))
      (eval (n17ActualPoint L t z) (n17ZField L.g₂ (X i))) z := by
    simp only [eval_X]
    fin_cases i
    · rw [h0, eval_X]
      exact n17ActualX L z hz
    · rw [h1, map_sub, map_mul, map_pow, eval_X, eval_C, map_ofNat]
      exact n17ActualY L z hz
    · rw [h2, eval_X]
      simpa only [neg_neg] using (trace_period_zeta_deriv L z hz).const_sub t
  induction P using MvPolynomial.induction_on with
  | C a =>
    have hc : n17ZField L.g₂ (C a) = 0 :=
      Derivation.map_algebraMap (n17ZField L.g₂) a
    simp only [hc, map_zero, eval_C]
    exact hasDerivAt_const z a
  | add P Q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X P i hp =>
    simp only [hm, map_add, map_mul]
    convert hp.mul (gen i) using 1 <;> ring

theorem n17ActualIterate (L : PeriodPair) (t : ℂ) :
    ∃ P : ℕ → MvPolynomial (Fin 3) ℂ, P 0 = X 0 ∧
      (∀ n, P (n+1) = n17ZField L.g₂ (P n)) ∧
      ∀ h : ℕ, ∀ z : ℂ, z ∉ L.lattice →
        eval (n17ActualPoint L t z) (P (h-2)) = iteratedDeriv (h-2) ℘[L] z := by
  let P : ℕ → MvPolynomial (Fin 3) ℂ := fun n => (n17ZField L.g₂)^[n] (X 0)
  have step (n : ℕ) : P (n+1) = n17ZField L.g₂ (P n) := Function.iterate_succ_apply' _ n _
  refine ⟨P, rfl, step, ?_⟩
  intro h
  generalize h - 2 = n
  induction n with
  | zero =>
    intro z _
    rw [iteratedDeriv_zero]
    change eval _ (X 0) = _
    rw [eval_X]
    rfl
  | succ n ih =>
    intro z hz
    rw [step, iteratedDeriv_succ]
    have he : (fun w => eval (n17ActualPoint L t w) (P n)) =ᶠ[𝓝 z] iteratedDeriv n ℘[L] := by
      filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds hz] with w hw
      exact ih w hw
    exact ((n17ActualChain L t z hz (P n)).congr_of_eventuallyEq he.symm).deriv.symm

end
end Q484.Height
