import Mathlib

namespace Q484.Compression

theorem earlyN5EndpointCorner40 {X Y Z : Type} [Fintype X]
    (outMap : Matrix Y X ℂ) (inMap : Matrix X Z ℂ)
    (middle : Bool → Matrix X X ℂ) :
    let outPad : Matrix (Y ⊕ Z) X ℂ :=
      Matrix.of (fun i x => Sum.elim (fun y => outMap y x) (fun _ => 0) i)
    let inPad : Matrix X (Y ⊕ Z) ℂ :=
      Matrix.of (fun x j => Sum.elim (fun _ => 0) (fun z => inMap x z) j)
    let padded := fun b => outPad * middle b * inPad
    (∀ b y z, padded b (Sum.inl y) (Sum.inr z) = (outMap * middle b * inMap) y z) ∧
    (∀ b (z : Z) j, padded b (Sum.inr z) j = 0) ∧
    (∀ b i (y : Y), padded b i (Sum.inl y) = 0) ∧
    (padded false - padded true).submatrix Sum.inl Sum.inr =
      outMap * middle false * inMap - outMap * middle true * inMap ∧
    (padded false - padded true).submatrix Sum.inl Sum.inr =
      outMap * (middle false - middle true) * inMap := by
  intro outPad inPad padded
  have corner (b : Bool) (y : Y) (z : Z) :
      padded b (Sum.inl y) (Sum.inr z) = (outMap * middle b * inMap) y z := by
    simp only [padded, Matrix.mul_apply, outPad, inPad, Matrix.of_apply,
      Sum.elim_inl, Sum.elim_inr]
  have diff : (padded false - padded true).submatrix Sum.inl Sum.inr =
      outMap * middle false * inMap - outMap * middle true * inMap := by
    ext y z
    simp only [Matrix.submatrix_apply, Matrix.sub_apply, corner]
  refine ⟨corner, ?_, ?_, diff, ?_⟩
  · intro b z j
    simp [padded, Matrix.mul_apply, outPad]
  · intro b i y
    simp [padded, Matrix.mul_apply, inPad]
  · rw [Matrix.mul_sub, Matrix.sub_mul]
    exact diff

end Q484.Compression
