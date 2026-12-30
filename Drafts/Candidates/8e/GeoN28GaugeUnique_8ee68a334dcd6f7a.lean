import GeoN28Gauge
import GeoN28ArbitraryScaleUnique

namespace Q484.Katz
set_option maxHeartbeats 2200000

theorem geoN28GaugeUnique {K : Type} [NormedField K] [CharZero K]
    [IsUltrametricDist K] [CompleteSpace K]
    (u a h e : K) (ha : a ≠ 0) (ha1 : a ≠ 1) (hh : h ≠ 0) :
    let x := flexX u a h
    let A : Matrix (Fin 2) (Fin 2) (entry77Ring u) := !![0,1;-(x*(x-1)),0]
    ∀ R Binv H U : Matrix (Fin 2) (Fin 2) (entry77Ring u),
    let R₀ := R.map (entry77Center u)
    let T := R * Binv * (R₀⁻¹).map (algebraMap K (entry77Ring u)) *
      (!![1,0;e,1] : Matrix (Fin 2) (Fin 2) K).map (algebraMap K (entry77Ring u))
    IsUnit R₀.det → Binv.map (entry77Center u) = 1 →
    R.map (flexJetD u a h) = algebraMap K (entry77Ring u) h • (A * R) - R * H →
    Binv.map (flexJetD u a h) = H * Binv →
    U.map (flexJetD u a h) = algebraMap K (entry77Ring u) h • (A * U) →
    U.map (entry77Center u) = !![1,0;e,1] →
    T.map (entry77Center u) = !![1,0;e,1] ∧ T = U ∧
      T.map (entry77Endpoint u) = U.map (entry77Endpoint u) := by
  intro x A R Binv H U R₀ T unit center gauge horizontal sysU initU
  have unscale (z : entry77Ring u) :
      flexJetD u a h z = algebraMap K (entry77Ring u) h * entry77ScaledD u a h z := by
    rw [← n28_flexD_scaled, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hh, map_one, one_mul]
  have prod (z w : entry77Ring u) :
      flexJetD u a h (z*w) = flexJetD u a h z * w + z * flexJetD u a h w := by
    rw [unscale, unscale z, unscale w, entry77Scaled_prod]
    ring
  have dc (c : K) : flexJetD u a h (algebraMap K (entry77Ring u) c) = 0 := by
    rw [unscale, entry77Scaled_dc, mul_zero]
  have sys : T.map (flexJetD u a h) = algebraMap K (entry77Ring u) h • (A * T) :=
    geoN28Gauge (flexJetD u a h) h e A R Binv H R₀ prod dc gauge horizontal
  have lift (M : Matrix (Fin 2) (Fin 2) K) :
      (M.map (algebraMap K (entry77Ring u))).map (entry77Center u) = M := by
    apply Matrix.ext
    intro i j
    exact (entry77Center u).commutes (M i j)
  have init : T.map (entry77Center u) = !![1,0;e,1] := by
    unfold T
    rw [Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, center, lift, lift, mul_one]
    change R₀ * R₀⁻¹ * !![1,0;e,1] = !![1,0;e,1]
    rw [Matrix.mul_nonsing_inv R₀ unit, one_mul]
  obtain ⟨same, _, endpoint⟩ :=
    geoN28ArbitraryScaleUnique u a h e ha ha1 hh T U sys sysU init initU
  exact ⟨init, same, endpoint⟩

end Q484.Katz
