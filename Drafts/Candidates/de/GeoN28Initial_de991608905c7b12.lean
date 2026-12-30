import N28Differential
import JMapBridgeN28HorizontalPairUnique

namespace Q484.Katz
variable {K : Type} [NormedField K] [CharZero K] [IsUltrametricDist K] [CompleteSpace K]

theorem geoN28Initial (δ a e : K) (n : ℕ) (ha : a ≠ 0) (ha1 : a ≠ 1) :
    let h := (2 : K)^n
    let u := δ/h
    let x := flexX u a h
    let A : Matrix (Fin 2) (Fin 2) (entry77Ring u) := !![0,1;-(x*(x-1)),0]
    ∀ R Binv U : Matrix (Fin 2) (Fin 2) (entry77Ring u),
    let R₀ := R.map (entry77Center u)
    let T := R * Binv * (R₀⁻¹).map (algebraMap K (entry77Ring u)) *
      (!![1,0;e,1] : Matrix (Fin 2) (Fin 2) K).map (algebraMap K (entry77Ring u))
    IsUnit R₀.det → Binv.map (entry77Center u) = 1 →
    T.map (flexJetD u a h) = algebraMap K (entry77Ring u) h • (A * T) →
    U.map (flexJetD u a h) = algebraMap K (entry77Ring u) h • (A * U) →
    U.map (entry77Center u) = !![1,0;e,1] →
    T.map (entry77Center u) = !![1,0;e,1] ∧ T = U ∧
      T.map (entry77Endpoint u) = U.map (entry77Endpoint u) := by
  intro h u x A R Binv U R₀ T unit center sys sysU initU
  have lift (M : Matrix (Fin 2) (Fin 2) K) :
      (M.map (algebraMap K (entry77Ring u))).map (entry77Center u) = M := by
    apply Matrix.ext
    intro i j
    exact (entry77Center u).commutes (M i j)
  have init : T.map (entry77Center u) = !![1,0;e,1] := by
    unfold T
    rw [Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, center, lift, lift]
    exact Q484.N28.frameAtCenter R₀ unit e
  obtain ⟨eq, _, endpoint⟩ :=
    n28HorizontalPairUnique δ a e n ha ha1 T U sys sysU init initU
  exact ⟨init, eq, endpoint⟩

end Q484.Katz
