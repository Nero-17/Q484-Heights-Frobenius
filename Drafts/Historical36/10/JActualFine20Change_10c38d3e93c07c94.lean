import Mathlib
namespace Q484.Height
open scoped Matrix
variable {K L V I : Type} [Field K] [Field L] [Algebra K L]
    [CharZero L] [Fintype I] [DecidableEq I] [AddCommGroup V] [Module L V]

theorem fine20GramChange (B : LinearMap.BilinForm L V) (v : I → V) (C : Matrix I I L) :
    (Matrix.of fun i j => B (∑ k, C i k • v k) (∑ l, C j l • v l)) =
      C * (Matrix.of fun i j => B (v i) (v j)) * Cᵀ := by
  ext i j
  simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply,
    map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  ring

theorem fine20IntegralChangeTranscendental (M : Matrix I I L) (C : Matrix I I ℤ)
    (hc : C.det ≠ 0) (ht : Transcendental K M.det) :
    Transcendental K ((Int.castRingHom L).mapMatrix C * M *
      ((Int.castRingHom L).mapMatrix C)ᵀ).det := by
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, ← RingHom.map_det]
  change Transcendental K ((C.det : L) * M.det * (C.det : L))
  intro ha
  change IsAlgebraic K ((C.det : L) * M.det * (C.det : L)) at ha
  have hC : IsAlgebraic K (C.det : L) := by
    have hi : IsIntegral K (algebraMap K L (C.det : K)) := by apply isIntegral_algebraMap
    simpa using hi.isAlgebraic
  have hz : (C.det : L) ≠ 0 := Int.cast_ne_zero.mpr hc
  apply ht
  have hdiv := (ha.div hC).div hC
  rw [mul_div_cancel_right₀ _ hz, mul_comm, mul_div_cancel_right₀ _ hz] at hdiv
  exact hdiv
end Q484.Height
