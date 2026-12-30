import Mathlib

namespace Q484.Height.GeoN29

theorem markedDiagonal {F L : Type} [Field F] [Field L] (f : F →+* L)
    (u : Fˣ) (P₀ Q : Matrix (Fin 2) (Fin 2) F)
    (hdiag : P₀ * !![(u:F),0;0,(↑u⁻¹:F)] = !![(u:F),0;0,(↑u⁻¹:F)] * Q)
    (S Y : Matrix (Fin 2) (Fin 2) L) :
    S * P₀.map f = Y * S ↔
      (S * (!![(u:F),0;0,(↑u⁻¹:F)] : Matrix (Fin 2) (Fin 2) F).map f) * Q.map f =
        Y * (S * (!![(u:F),0;0,(↑u⁻¹:F)] : Matrix (Fin 2) (Fin 2) F).map f) := by
  let D : Matrix (Fin 2) (Fin 2) F := !![(u:F),0;0,(↑u⁻¹:F)]
  let E : Matrix (Fin 2) (Fin 2) F := !![(↑u⁻¹:F),0;0,(u:F)]
  have inv : D * E = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [D, E, Matrix.mul_apply, Fin.sum_univ_two]
  have right : D.map f * E.map f = 1 := by
    rw [← Matrix.map_mul, inv]
    exact Matrix.map_one _ (map_zero f) (map_one f)
  have eq : P₀.map f * D.map f = D.map f * Q.map f := by
    rw [← Matrix.map_mul, ← Matrix.map_mul]
    exact congrArg (fun M : Matrix (Fin 2) (Fin 2) F => M.map f) hdiag
  change S * P₀.map f = Y * S ↔ (S * D.map f) * Q.map f = Y * (S * D.map f)
  rw [mul_assoc S (D.map f), ← eq, ← mul_assoc S, ← mul_assoc Y]
  constructor
  · intro h
    rw [h]
  · intro h
    have cancel := congrArg (fun M : Matrix (Fin 2) (Fin 2) L => M * E.map f) h
    simpa only [mul_assoc, right, mul_one] using cancel

end Q484.Height.GeoN29
