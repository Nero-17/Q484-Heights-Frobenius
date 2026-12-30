import EarlyN5Rect25
import EarlyN5Middle25

namespace Q484.Compression
open scoped Matrix.Norms.L2Operator

theorem earlyN5RectMiddle25 {m N : ℕ} {Y F J : Type} [Fintype Y] [DecidableEq Y]
    (f : (Fin m → Fin N) ↪ F) (A : Matrix Y F ℂ) (D : Matrix F Y ℂ)
    (B : ℝ) (hb : 0 ≤ B) (ha : ∀ i k, ‖A i k‖ ≤ B) (hd : ∀ k i, ‖D k i‖ ≤ B)
    (paths : Finset J) (C C' : J → Matrix Y Y ℂ)
    (loss : J → ℝ) (direction localization : ℝ)
    (hc : ∀ j ∈ paths, ‖C j - C' j‖ ≤ loss j * (direction + localization)) :
    ‖(∑ j ∈ paths, D.submatrix f id * C j * A.submatrix id f) -
      (∑ j ∈ paths, D.submatrix f id * C' j * A.submatrix id f)‖ ≤
      (∑ j ∈ paths, (Real.sqrt ((N : ℝ)^m) * (Real.sqrt (Fintype.card Y) * B)) *
        loss j * (Real.sqrt (Fintype.card Y) * (Real.sqrt ((N : ℝ)^m) * B))) *
        (direction + localization) := by
  obtain ⟨hA, hD⟩ := earlyN5Rect25 f A D B hb ha hd
  exact earlyN5Middle25 paths (fun _ => D.submatrix f id) (fun _ => A.submatrix id f)
    C C' (fun _ => Real.sqrt ((N : ℝ)^m) * (Real.sqrt (Fintype.card Y) * B))
    (fun _ => Real.sqrt (Fintype.card Y) * (Real.sqrt ((N : ℝ)^m) * B))
    loss direction localization (fun _ _ => hD) (fun _ _ => hA) hc

end Q484.Compression
