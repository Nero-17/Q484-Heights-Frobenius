import Mathlib

namespace Q484.Height.GeoN36

theorem columns {L V : Type} [Field L] [AddCommGroup V] [Module L V]
    (A : Module.End L V) (a : L) (b : Module.Basis (Fin 2) L V)
    (h : LinearMap.toMatrix b b A = Matrix.diagonal ![a, -a]) :
    A (b 0) = a • b 0 ∧ A (b 1) = (-a) • b 1 := by
  constructor
  · apply b.repr.injective
    ext i
    have hi := congrArg (fun M : Matrix (Fin 2) (Fin 2) L => M i 0) h
    rw [LinearMap.toMatrix_apply] at hi
    fin_cases i <;> simpa [Matrix.diagonal_apply] using hi
  · apply b.repr.injective
    ext i
    have hi := congrArg (fun M : Matrix (Fin 2) (Fin 2) L => M i 1) h
    rw [LinearMap.toMatrix_apply] at hi
    fin_cases i <;> simpa [Matrix.diagonal_apply] using hi

end Q484.Height.GeoN36
