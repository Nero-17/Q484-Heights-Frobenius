import JPackSevenModelMap
open Filter Topology Q484.Main Q484.Geometry
namespace Q484.PackSeven

set_option backward.isDefEq.respectTransparency false in
theorem chart_model_tendsto (p : ℕ) [Fact p.Prime] (L : Type) [NontriviallyNormedField L]
    [CharZero L] [NormedAlgebra ℚ_[p] L] [CompleteSpace L] [IsAlgClosed L]
    {I : Type} (a : ℕ → I → valuationSubring p L)
    (D E : Ideal (MvPolynomial I (valuationSubring p L))) (h : D ≤ E)
    (ha : ∀ n, ∀ x ∈ E, MvPolynomial.aeval (a n) x = 0)
    (π g : MvPolynomial I (valuationSubring p L))
    (ht : ∀ y ∈ JPGeoSatIdeal (Ideal.Quotient.mk E π)
      (Ideal.span (Set.range (fun _ : Unit => Ideal.Quotient.mk E g))),
      Tendsto (fun n => reductionDistance p L (chartEval (a n) E (ha n) y : L)
        (chartEval (a n) E (ha n) y).property) atTop (𝓝 0)) :
    ∀ x ∈ JPGeoSatIdeal (Ideal.Quotient.mk D π)
      (Ideal.span (Set.range (fun _ : Unit => Ideal.Quotient.mk D g))),
      Tendsto (fun n => reductionDistance p L
        (chartEval (a n) D (fun t ht => ha n t (h ht)) x : L)
        (chartEval (a n) D (fun t ht => ha n t (h ht)) x).property) atTop (𝓝 0) := by
  intro x hx
  have hy : Ideal.Quotient.factor h x ∈ JPGeoSatIdeal (Ideal.Quotient.mk E π)
      (Ideal.span (Set.range (fun _ : Unit => Ideal.Quotient.mk E g))) := by
    exact saturated_principal_map
      (R := MvPolynomial I (valuationSubring p L) ⧸ D)
      (S := MvPolynomial I (valuationSubring p L) ⧸ E)
      (Ideal.Quotient.factor h) (Ideal.Quotient.mk D π) (Ideal.Quotient.mk D g) x hx
  have hlim := ht (Ideal.Quotient.factor h x) hy
  simpa only [reductionDistance_eq, chartEval_quotient_factor] using hlim

end Q484.PackSeven
