import Mathlib

namespace Q484.Crystal

variable {K : Type*} [CommRing K] {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (D : Matrix ι ι K → Matrix ι ι K)
  (leibniz : ∀ X Y, D (X * Y) = D X * Y + X * D Y)
  (A B A' B' M P Q : Matrix ι ι K)

include leibniz in
theorem n22HorizontalGauge
    (horizontal : D M + A * M = M * B)
    (left : D P + A' * P = P * A)
    (right : D Q + B * Q = Q * B') :
    D (P * M * Q) + A' * (P * M * Q) = (P * M * Q) * B' := by
  rw [leibniz (P * M) Q, leibniz P M, eq_sub_of_add_eq horizontal,
    eq_sub_of_add_eq left, eq_sub_of_add_eq right]
  noncomm_ring

include leibniz in
theorem n22HorizontalGaugeConstant
    (horizontal : D M + A * M = M * B)
    (constP : D P = 0) (constQ : D Q = 0)
    (left : A' * P = P * A) (right : B * Q = Q * B') :
    D (P * M * Q) + A' * (P * M * Q) = (P * M * Q) * B' := by
  apply n22HorizontalGauge D leibniz A B A' B' M P Q horizontal
  · rw [constP, zero_add, left]
  · rw [constQ, zero_add, right]

end Q484.Crystal
