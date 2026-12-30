import JMapTowerN26orbit

namespace Q484.Crystal

/-- The quadratic equation, trace and degree refer to the same lifted endomorphism.
The matrix is written over the algebraic coefficient field supplied by the lift. -/
theorem geoN26Distinct {L F : Type*} [Field L] [Algebra ℚ L]
    [Field F] [Algebra ℚ F] [IsAlgClosed F]
    (α : L) (t d : ℚ) (A : Matrix (Fin 2) (Fin 2) F)
    (nonscalar : ∀ q : ℚ, α ≠ algebraMap ℚ L q)
    (quad : α ^ 2 - algebraMap ℚ L t * α + algebraMap ℚ L d = 0)
    (trace : A.trace = algebraMap ℚ F t) (degree : A.det = algebraMap ℚ F d) :
    A.trace ^ 2 ≠ 4 * A.det ∧
    {B : Matrix (Fin 2) (Fin 2) F | B.trace = algebraMap ℚ F t ∧ B.det = algebraMap ℚ F d} =
      (fun P : Matrix (Fin 2) (Fin 2) F => P * A * P⁻¹) '' {P | P.det = 1} := by
  have sep : t ^ 2 ≠ 4 * d := by
    intro he
    have hd : d = (t / 2) ^ 2 := by linear_combination -he / 4
    have ht : t = t / 2 + t / 2 := by ring
    have hsum := congrArg (algebraMap ℚ L) ht
    rw [map_add] at hsum
    have hd' := congrArg (algebraMap ℚ L) hd
    rw [map_pow] at hd'
    apply pow_ne_zero 2 (sub_ne_zero.mpr (nonscalar (t / 2)))
    rw [hsum, hd'] at quad
    linear_combination quad
  have hs : A.trace ^ 2 ≠ 4 * A.det := by
    rw [trace, degree]
    intro he
    apply sep
    apply (algebraMap ℚ F).injective
    rw [map_pow, map_mul, map_ofNat]
    exact he
  exact ⟨hs, by simpa only [trace, degree] using n26Orbit A hs⟩

end Q484.Crystal
