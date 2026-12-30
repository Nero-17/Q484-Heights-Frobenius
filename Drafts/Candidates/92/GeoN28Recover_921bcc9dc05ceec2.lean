import N28Differential
import Q484.Katz.Entry77JetScale

namespace Q484.Katz

theorem geoN28Recover {K : Type} [NormedField K] [CharZero K] [IsUltrametricDist K] [CompleteSpace K]
    (u e : K) (R Binv U : Matrix (Fin 2) (Fin 2) (entry77Ring u))
    (B : Matrix (Fin 2) (Fin 2) K) :
    let R₀ := R.map (entry77Center u)
    let R₁ := R.map (entry77Endpoint u)
    let T := R * Binv * (R₀⁻¹).map (algebraMap K (entry77Ring u)) *
      (!![1,0;e,1] : Matrix (Fin 2) (Fin 2) K).map (algebraMap K (entry77Ring u))
    IsUnit R₀.det → IsUnit R₁.det → Binv.map (entry77Endpoint u) = B⁻¹ →
    T.map (entry77Endpoint u) = U.map (entry77Endpoint u) →
    U 0 0 * U 1 1 - U 0 1 * U 1 0 = 1 →
    (U.map (entry77Endpoint u)).det = 1 ∧
    R₁⁻¹ * U.map (entry77Endpoint u) * !![1,0;-e,1] * R₀ = B⁻¹ := by
  intro R₀ R₁ T h₀ h₁ comparison endpoint wr
  constructor
  · rw [Matrix.det_fin_two]
    simpa only [Matrix.map_apply, map_sub, map_mul, map_one] using
      congrArg (entry77Endpoint u) wr
  · have lift (M : Matrix (Fin 2) (Fin 2) K) :
        (M.map (algebraMap K (entry77Ring u))).map (entry77Endpoint u) = M := by
      apply Matrix.ext
      intro i j
      exact (entry77Endpoint u).commutes (M i j)
    rw [← endpoint]
    unfold T
    rw [Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, comparison, lift, lift]
    exact Q484.N28.recoverInverseComparison R₁ R₀ B h₁ h₀ e

end Q484.Katz
