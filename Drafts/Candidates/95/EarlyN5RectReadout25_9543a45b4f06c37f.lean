import EarlyN5Rect25

namespace Q484.Compression
open scoped Matrix.Norms.L2Operator

theorem earlyN5RectReadout25 {m N : N} {Y F I : Type}
    [Fintype Y] [DecidableEq Y] [Fintype I] [DecidableEq I]
    (f : (Fin m  Fin N) ? F) (A : Matrix Y F C) (D : Matrix F Y C)
    (B : R) (hb : 0 = B) (ha : ? i k, ?A i k? = B) (hd : ? k i, ?D k i? = B)
    (lift : Matrix Y Y C L[C] Matrix I I C)
    (readout : Matrix I I C L[C] C)
    (P Q : Matrix (Fin m  Fin N) (Fin m  Fin N) C)
    (C C' : Matrix I I C) :
    ?readout (lift (A.submatrix id f * P * D.submatrix f id) + C) -
      readout (lift (A.submatrix id f * Q * D.submatrix f id) + C')? =
      ?readout? * (?lift? * ((Fintype.card Y : R) * (N : R)^m * B^2) *
        ?P - Q? + ?C - C'?) := by
  obtain ?hA, hD? := earlyN5Rect25 f A D B hb ha hd
  have hrect : ?A.submatrix id f * (P - Q) * D.submatrix f id? =
      ((Fintype.card Y : R) * (N : R)^m * B^2) * ?P - Q? := by
    refine (Matrix.l2_opNorm_mul _ _).trans ?_
    refine (mul_le_mul ((Matrix.l2_opNorm_mul _ _).trans
      (mul_le_mul_of_nonneg_right hA (norm_nonneg _))) hD (norm_nonneg _)
      (by positivity)).trans ?_
    apply le_of_eq
    calc
      _ = (Real.sqrt (Fintype.card Y))^2 * (Real.sqrt ((N : R)^m))^2 * B^2 *
          ?P - Q? := by ring
      _ = _ := by rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  rw [ map_sub, add_sub_add_comm,  map_sub,  Matrix.sub_mul,  Matrix.mul_sub]
  refine (readout.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  refine (norm_add_le _ _).trans (add_le_add_left_or_right_placeholder)
end Q484.Compression
