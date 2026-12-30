import N28ScaledJetOperatorCompat

namespace Q484.Katz
set_option maxHeartbeats 1800000

theorem geoN28ScalarInitial {K : Type} [NormedField K] [CharZero K]
    [IsUltrametricDist K] [CompleteSpace K] (u a h e : K) (hh : h ≠ 0)
    (f g : entry77Ring u) :
    let x := flexX u a h
    let D := entry77ScaledD u a h
    let U : Matrix (Fin 2) (Fin 2) (entry77Ring u) := !![f,g;D f,D g]
    D (D f) = -(x*(x-1))*f → D (D g) = -(x*(x-1))*g →
    entry77Center u f = 1 → entry77Center u g = 0 →
    entry77Center u (D f) = e → entry77Center u (D g) = 1 →
    U.map (flexJetD u a h) = algebraMap K (entry77Ring u) h •
      ((!![0,1;-(x*(x-1)),0] : Matrix (Fin 2) (Fin 2) (entry77Ring u)) * U) ∧
    U.map (entry77Center u) = !![1,0;e,1] := by
  intro x D U hf hg f0 g0 df0 dg0
  have scale (z : entry77Ring u) :
      flexJetD u a h z = algebraMap K (entry77Ring u) h * D z := by
    unfold D
    rw [← n28_flexD_scaled, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hh, map_one, one_mul]
  constructor
  · apply Matrix.ext
    intro i j
    rw [Matrix.map_apply, scale, Matrix.smul_apply, smul_eq_mul]
    fin_cases i <;> fin_cases j <;>
      simp [U, Matrix.mul_apply, Fin.sum_univ_two, hf, hg]
  · apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [U, Matrix.map_apply, f0, g0, df0, dg0]

end Q484.Katz
