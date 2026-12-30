import Mathlib

namespace Q484.Compression
open scoped Matrix.Norms.L2Operator

theorem earlyN5ReindexNorm42 {X Y Z : Type} [Fintype X] [DecidableEq X]
    (outMap : Matrix Y X ℂ) (inMap : Matrix X Z ℂ)
    (B : ℝ) (hout : ∀ y x, ‖outMap y x‖ ≤ B)
    (hin : ∀ x z, ‖inMap x z‖ ≤ B)
    (e : (Fin 1 → Fin (Fintype.card X)) ≃ X) :
    (∀ y j, ‖(outMap.submatrix id e) y j‖ ≤ B) ∧
    (∀ j z, ‖(inMap.submatrix e id) j z‖ ≤ B) ∧
    ∀ P Q : Matrix X X ℂ,
      ‖P.submatrix e e - Q.submatrix e e‖ = ‖P - Q‖ := by
  refine ⟨fun y j => hout y (e j), fun j z => hin (e j) z, ?_⟩
  intro P Q
  let φ := Matrix.reindexStarAlgEquiv ℂ ℂ e.symm
  change ‖φ P - φ Q‖ = ‖P - Q‖
  rw [← map_sub, StarAlgEquiv.norm_map]

end Q484.Compression
