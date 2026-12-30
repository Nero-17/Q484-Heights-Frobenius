import JPackSevenChartRing
namespace Q484.PackSeven
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
variable {O V I : Type} [CommRing O] [CommRing V]

theorem n7_chart_vanishes (S : Set (I → V))
    (x : MvPolynomial I V ⧸ integralChartIdeal S)
    (hx : ∀ a : S, chartEval a.val (integralChartIdeal S)
      (integralChartIdeal_eval a.property) x = 0) : x = 0 := by
  obtain ⟨u,rfl⟩ := Ideal.Quotient.mk_surjective x
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  apply (integralChartIdeal_mem S u).mpr
  intro a ha
  exact hx ⟨a,ha⟩

theorem n7_chart_flat [IsDedekindDomain O] [IsDomain V] (ι : O →+* V)
    (hinj : Function.Injective ι) (S : Set (I → V)) :
    let D := integralChartIdeal S
    let c := ((Ideal.Quotient.mk D).comp MvPolynomial.C).comp ι
    let x := fun i : I => Ideal.Quotient.mk D (MvPolynomial.X i)
    Module.Flat O (N7ChartRing c x) := by
  intro D c x
  letI : Module.IsTorsionFree O (N7ChartRing c x) := by
    constructor
    intro b hb
    have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
    have hi : ι b ≠ 0 := fun h => hb0 (hinj (h.trans (map_zero ι).symm))
    intro u v huv
    apply n7_chart_injective c x
    apply sub_eq_zero.mp
    apply n7_chart_vanishes S
    intro a
    let e := chartEval a.val D (integralChartIdeal_eval a.property)
    have he : e (c b) = ι b := chartEval_C _ _ _ _
    have h := congrArg (fun z => e (n7_chart_inclusion c x z)) huv
    simp only [Algebra.smul_def,map_mul,n7_chart_coefficient,he] at h
    rw [map_sub]
    exact sub_eq_zero.mpr (mul_left_cancel₀ hi h)
  infer_instance

end
end Q484.PackSeven
