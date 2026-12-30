import EarlyN5EndpointCorner40

namespace Q484.Compression

theorem earlyN5RetractedCorner66 {k N l : ℕ} {F O H V : Type}
    [Fintype O] [Fintype H] [Fintype V] [DecidableEq V]
    (f : (Fin k → Fin N) ↪ F) (out : Matrix O F ℂ) (input : Matrix F H ℂ)
    (i : Matrix V (Fin k → Fin N) ℂ) (p : Matrix (Fin k → Fin N) V ℂ)
    (hp : p * i = 1)
    (block : Bool → Fin l → Matrix (Fin k → Fin N) (Fin k → Fin N) ℂ) :
    let order := List.ofFn (fun j : Fin l => j.rev)
    let middle := fun side => (order.map (block side)).prod
    let lifted := fun side => (order.map (fun j => i * block side j * p)).prod
    let A : Matrix (O ⊕ H) F ℂ :=
      Matrix.of (fun a x => Sum.elim (fun y => out y x) (fun _ => 0) a)
    let D : Matrix F (O ⊕ H) ℂ :=
      Matrix.of (fun x a => Sum.elim (fun _ => 0) (fun z => input x z) a)
    let pad := fun side => (A.submatrix id f * p) * lifted side * (i * D.submatrix f id)
    D * A = 0 ∧
    (∀ side, p * lifted side * i = middle side) ∧
    (∀ side y z, pad side (.inl y) (.inr z) =
      (out.submatrix id f * middle side * input.submatrix f id) y z) ∧
    (∀ side (z : H) j, pad side (.inr z) j = 0) ∧
    (∀ side j (y : O), pad side j (.inl y) = 0) ∧
    (pad false - pad true).submatrix Sum.inl Sum.inr =
      out.submatrix id f * (middle false - middle true) * input.submatrix f id := by
  intro order middle lifted A D pad
  have contract (side : Bool) : p * lifted side * i = middle side := by
    have aux (w : List (Fin l)) :
        p * (w.map (fun j => i * block side j * p)).prod = (w.map (block side)).prod * p := by
      induction w with
      | nil => simp
      | cons j w ih =>
        simp only [List.map_cons, List.prod_cons, ← Matrix.mul_assoc, hp, Matrix.one_mul]
        rw [Matrix.mul_assoc, ih, Matrix.mul_assoc]
    dsimp only [lifted, middle]
    rw [aux, Matrix.mul_assoc, hp, Matrix.mul_one]
  have hpadded : pad = fun side => A.submatrix id f * middle side * D.submatrix f id := by
    funext side
    dsimp only [pad]
    rw [← contract side]
    simp only [Matrix.mul_assoc]
  refine ⟨?_, contract, ?_⟩
  · ext a b
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro j _
    cases j <;> simp [A, D]
  · rw [hpadded]
    obtain ⟨entry, bottom, first, _, diff⟩ :=
      earlyN5EndpointCorner40 (out.submatrix id f) (input.submatrix f id) middle
    exact ⟨entry, bottom, first, diff⟩

end Q484.Compression
