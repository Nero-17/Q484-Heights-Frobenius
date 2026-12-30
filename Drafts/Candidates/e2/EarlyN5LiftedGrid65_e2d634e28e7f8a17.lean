import Mathlib

namespace Q484.Compression
open scoped Matrix.Norms.L2Operator

theorem earlyN5LiftedGrid65 {m N l : ℕ} {Y F I J E : Type}
    [Fintype Y] [DecidableEq Y] [Fintype I] [DecidableEq I] [Fintype J] [Fintype E]
    (f : (Fin m → Fin N) ↪ F) (A : Matrix Y F ℂ) (D : Matrix F Y ℂ)
    (B : ℝ) (lift : Matrix Y Y ℂ →L[ℂ] Matrix I I ℂ)
    (row col : E → I) (C C' : Matrix I I ℂ)
    (block : Bool → Fin l → Matrix (Fin m → Fin N) (Fin m → Fin N) ℂ)
    (sampled encoded : Bool → J → Matrix (Fin m → Fin N) (Fin m → Fin N) ℂ) :
    let total := fun side => ((List.ofFn (fun j : Fin l => j.rev)).map (block side)).prod
    let read := fun M : Matrix (Fin m → Fin N) (Fin m → Fin N) ℂ => lift (A.submatrix id f * M * D.submatrix f id)
    (∀ side j, sampled side j = encoded side j) →
    (∀ side, total side = ∑ j, encoded side j) →
    (let output := fun side => ∑ j, (1 : ℂ) • read (sampled side j)
     Real.sqrt (∑ e : E, ‖(output false + C) (row e) (col e) -
       (output true + C') (row e) (col e)‖ ^ 2) ≤
       Real.sqrt (Fintype.card E) * ((∑ j, ‖(1 : ℂ)‖ *
         (‖lift‖ * ((Fintype.card Y : ℝ) * (N : ℝ)^m * B^2) *
           ‖sampled false j - sampled true j‖)) + ‖C - C'‖)) →
    Real.sqrt (∑ e : E, ‖(read (total false) + C) (row e) (col e) -
      (read (total true) + C') (row e) (col e)‖ ^ 2) ≤
      Real.sqrt (Fintype.card E) * ((∑ j, ‖lift‖ *
        ((Fintype.card Y : ℝ) * (N : ℝ)^m * B^2) *
          ‖encoded false j - encoded true j‖) + ‖C - C'‖) := by
  classical
  intro total read hpath hprod hcoord
  have heq : sampled = encoded := funext fun side => funext (hpath side)
  have hread (side : Bool) : read (total side) = ∑ j, read (encoded side j) := by
    rw [hprod side]
    simp only [read, Matrix.mul_sum, Matrix.sum_mul, map_sum]
  rw [hread false, hread true]
  simpa only [heq, one_smul, norm_one, one_mul] using hcoord

end Q484.Compression
