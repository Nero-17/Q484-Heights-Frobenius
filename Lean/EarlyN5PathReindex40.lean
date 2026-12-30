import Mathlib

namespace Q484.Compression

theorem earlyN5PathReindex40 {X Y Z : Type} [Fintype X] [DecidableEq X]
    (outMap : Matrix Y X ℂ) (inMap : Matrix X Z ℂ)
    (B : ℝ) (hout : ∀ y x, ‖outMap y x‖ ≤ B)
    (hin : ∀ x z, ‖inMap x z‖ ≤ B) :
    ∃ e : (Fin 1 → Fin (Fintype.card X)) ≃ X,
      (∀ y j, ‖(outMap.submatrix id e) y j‖ ≤ B) ∧
      (∀ j z, ‖(inMap.submatrix e id) j z‖ ≤ B) ∧
      (∀ l : List (Matrix X X ℂ),
        (l.map (fun M => M.submatrix e e)).prod = l.prod.submatrix e e) ∧
      (∀ l : List (Matrix X X ℂ),
        outMap.submatrix id e * (l.map (fun M => M.submatrix e e)).prod *
          inMap.submatrix e id = outMap * l.prod * inMap) ∧
      (∀ M : Matrix X X ℂ, outMap.submatrix id e * M.submatrix e e *
          inMap.submatrix e id = outMap * M * inMap) := by
  classical
  let e : (Fin 1 → Fin (Fintype.card X)) ≃ X :=
    Fintype.equivOfCardEq (by simp [Fintype.card_fun])
  have hp (l : List (Matrix X X ℂ)) :
      (l.map (fun M => M.submatrix e e)).prod = l.prod.submatrix e e := by
    induction l with
    | nil =>
      simp only [List.map_nil, List.prod_nil]
      ext i j
      simp [Matrix.one_apply, Matrix.submatrix_apply, e.injective.eq_iff]
    | cons M l ih =>
      rw [List.map_cons, List.prod_cons, List.prod_cons, ih, Matrix.submatrix_mul_equiv]
  have he (M : Matrix X X ℂ) : outMap.submatrix id e * M.submatrix e e *
      inMap.submatrix e id = outMap * M * inMap := by
    rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
    rfl
  refine ⟨e, fun y j => hout y (e j), fun j z => hin (e j) z, hp, ?_, he⟩
  intro l
  rw [hp, he]

end Q484.Compression
