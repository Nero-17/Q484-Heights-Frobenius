import JMapBridgeN6JetThreeBoundaryFromSeries

namespace Q484.Arch

/- N6Jet, TeX 868. For orig = f * exp(z+y), supply ha from the original
factor and hb from the exponential in the same radius coordinates. Group
these pairs by i+j before passing the resulting orig series to the first
argument of n6JetThreeBoundaryFromSeries. The two factor expansions and
the comparison with the section remain inputs of that application. -/
set_option maxHeartbeats 2400000 in
theorem n6JetSeriesProductExpansion {d : ℕ} {rad : ℝ}
    {a b : (Fin d → ℕ) → ℂ} {f g : (Fin d → ℂ) → ℂ}
    (ha : N6JetRadiusSeries rad a f) (hb : N6JetRadiusSeries rad b g) :
    Summable (fun ij : (Fin d → ℕ) × (Fin d → ℕ) =>
      ‖a ij.1 * b ij.2 * (rad : ℂ) ^ (∑ k, (ij.1 + ij.2) k)‖) ∧
    ∀ x : Fin d → ℂ, (∀ k, ‖x k‖ = 1) →
      HasSum (fun ij : (Fin d → ℕ) × (Fin d → ℕ) =>
        a ij.1 * b ij.2 * (rad : ℂ) ^ (∑ k, (ij.1 + ij.2) k) *
          ∏ k, x k ^ ((ij.1 + ij.2) k)) (f x * g x) := by
  let A := fun i : Fin d → ℕ => a i * (rad : ℂ) ^ (∑ k, i k)
  let B := fun i : Fin d → ℕ => b i * (rad : ℂ) ^ (∑ k, i k)
  have hA : Summable (fun i => ‖A i‖) := ha.1
  have hB : Summable (fun j => ‖B j‖) := hb.1
  have coeff (i j : Fin d → ℕ) :
      a i * b j * (rad : ℂ) ^ (∑ k, (i+j) k) = A i * B j := by
    simp only [Pi.add_apply, Finset.sum_add_distrib, pow_add, A, B]
    exact mul_mul_mul_comm _ _ _ _
  constructor
  · simp only [coeff]
    exact hA.mul_norm hB
  intro x hx
  let m := fun i : Fin d → ℕ => ∏ k, x k ^ i k
  have hm (i : Fin d → ℕ) : ‖m i‖ = 1 := by
    simp [m, norm_prod, norm_pow, hx]
  have hAm : Summable (fun i => ‖A i * m i‖) := by
    simpa only [norm_mul, hm, mul_one] using hA
  have hBm : Summable (fun j => ‖B j * m j‖) := by
    simpa only [norm_mul, hm, mul_one] using hB
  have prod (i j : Fin d → ℕ) :
      a i * b j * (rad : ℂ) ^ (∑ k, (i+j) k) * (∏ k, x k ^ ((i+j) k)) =
        A i * m i * (B j * m j) := by
    rw [coeff]
    simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib, m]
    exact mul_mul_mul_comm _ _ _ _
  simp only [prod]
  exact (ha.2 x hx).mul (hb.2 x hx) (summable_mul_of_summable_norm hAm hBm)

#print axioms n6JetSeriesProductExpansion
end Q484.Arch
