import Mathlib

namespace Q484.Compression

theorem padCorrectedDifference {X Y I : Type} [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y]
    (i : Matrix Y X ℂ) (p : Matrix X Y ℂ) (hp : p * i = 1)
    (s : Finset I) (w : Bool → I → ℂ) (A : Bool → I → Matrix X X ℂ)
    (C : Bool → Matrix X X ℂ) :
    let old := fun b => (∑ j ∈ s, w b j • A b j) + C b
    let ext := fun b => i * old b * p
    (∀ b, ext b = (∑ j ∈ s, w b j • (i * A b j * p)) + i * C b * p) ∧
    ext false - ext true = i * (old false - old true) * p ∧
    (ext false - ext true).rank = (old false - old true).rank := by
  classical
  intro old ext
  have diff : ext false - ext true = i * (old false - old true) * p := by
    dsimp only [ext]
    rw [Matrix.mul_sub, Matrix.sub_mul]
  refine ⟨?_, diff, ?_⟩
  · intro b
    dsimp only [ext, old]
    rw [Matrix.mul_add, Matrix.add_mul]
    congr 1
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j t hj ih =>
      rw [Finset.sum_insert hj, Finset.sum_insert hj, Matrix.mul_add,
        Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, ih]
  · have recover : p * (ext false - ext true) * i = old false - old true := by
      rw [diff, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hp, Matrix.one_mul,
        Matrix.mul_assoc, hp, Matrix.mul_one]
    apply le_antisymm
    · rw [diff]
      exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
    · calc
        _ = (p * (ext false - ext true) * i).rank := congrArg Matrix.rank recover.symm
        _ ≤ _ := (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

end Q484.Compression
