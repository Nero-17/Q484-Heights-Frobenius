import Mathlib
namespace Q484.Quant
open MvPolynomial
variable {ι R K : Type*} [CommRing R] [Field K]
noncomputable def scalePolynomialB15 (f : MvPolynomial ι R) (r : ℕ) (c : R) :
    MvPolynomial ι R :=
  ∑ m ∈ f.support, monomial m (f.coeff m * c ^ (r - m.sum fun _ e => e))

end Q484.Quant
namespace Q484.Quant
open MvPolynomial

theorem bench17_B15 {ι R K : Type*} [CommRing R] [Field K] (φ : R →+* K) (f : MvPolynomial ι R)
    (r : ℕ) (c : R) (z : ι → K) (hr : f.totalDegree ≤ r)
    (hc : φ c ≠ 0) (hz : eval z (MvPolynomial.map φ f) ≠ 0) :
    eval (fun i => φ c * z i) (MvPolynomial.map φ (scalePolynomialB15 f r c)) ≠ 0 := by
  solve | rfl | assumption | simp_all | omega | ring | positivity | aesop
end Q484.Quant
