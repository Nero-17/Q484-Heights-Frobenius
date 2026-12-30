import EarlyN5EndpointCorner40

namespace Q484.Compression

theorem earlyN5FullCorner69 {X V Y O H F : Type}
    [Fintype X] [Fintype V] [Fintype Y]
    (e : V ≃ X) (f : X ↪ F) (out : Matrix O F ℂ) (input : Matrix F H ℂ)
    (middle : Bool → Matrix X X ℂ)
    (p : Matrix V Y ℂ) (i : Matrix Y V ℂ) (large : Bool → Matrix Y Y ℂ)
    (h : ∀ side, p * large side * i = (middle side).submatrix e e) :
    let A : Matrix (O ⊕ H) F ℂ :=
      Matrix.of (fun a x => Sum.elim (fun y => out y x) (fun _ => 0) a)
    let D : Matrix F (O ⊕ H) ℂ :=
      Matrix.of (fun x a => Sum.elim (fun _ => 0) (fun z => input x z) a)
    let pad := fun side => (A.submatrix id (f ∘ e) * p) * large side * (i * D.submatrix (f ∘ e) id)
    (∀ side, pad side = A.submatrix id f * middle side * D.submatrix f id) ∧
    (∀ side y z, pad side (.inl y) (.inr z) =
      (out.submatrix id f * middle side * input.submatrix f id) y z) ∧
    (∀ side (z : H) j, pad side (.inr z) j = 0) ∧
    (∀ side j (y : O), pad side j (.inl y) = 0) ∧
    (pad false - pad true).submatrix Sum.inl Sum.inr =
      out.submatrix id f * (middle false - middle true) * input.submatrix f id := by
  intro A D pad
  have eq : pad = fun side => A.submatrix id f * middle side * D.submatrix f id := by
    funext side
    dsimp only [pad]
    rw [Matrix.mul_assoc (A.submatrix id (f ∘ e)) p,
      Matrix.mul_assoc (A.submatrix id (f ∘ e)),
      ← Matrix.mul_assoc (p * large side) i, h side]
    change (A.submatrix id f).submatrix id e *
      ((middle side).submatrix e e * (D.submatrix f id).submatrix e id) = _
    rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv,
      Matrix.submatrix_id_id, Matrix.mul_assoc]
  rw [eq]
  obtain ⟨entry, bottom, first, _, diff⟩ :=
    earlyN5EndpointCorner40 (out.submatrix id f) (input.submatrix f id) middle
  exact ⟨fun _ => rfl, entry, bottom, first, diff⟩

end Q484.Compression
