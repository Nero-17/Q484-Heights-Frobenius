import EarlyN5EndpointCorner40

namespace Q484.Compression

theorem earlyN5EmbeddedCorner64 {k N l : ℕ} {F O H : Type}
    [Fintype O] [Fintype H]
    (f : (Fin k → Fin N) ↪ F) (out : Matrix O F ℂ) (input : Matrix F H ℂ)
    (B : ℝ) (hb : 0 ≤ B) (ho : ∀ y x, ‖out y x‖ ≤ B) (hi : ∀ x z, ‖input x z‖ ≤ B)
    (block : Bool → Fin l → Matrix (Fin k → Fin N) (Fin k → Fin N) ℂ) :
    let order := List.ofFn (fun j : Fin l => j.rev)
    let middle := fun side => (order.map (block side)).prod
    let A : Matrix (O ⊕ H) F ℂ :=
      Matrix.of (fun i x => Sum.elim (fun y => out y x) (fun _ => 0) i)
    let D : Matrix F (O ⊕ H) ℂ :=
      Matrix.of (fun x j => Sum.elim (fun _ => 0) (fun z => input x z) j)
    let pad := fun side => A.submatrix id f * middle side * D.submatrix f id
    (∀ i x, ‖A i x‖ ≤ B) ∧ (∀ x j, ‖D x j‖ ≤ B) ∧
    (∀ side y z, pad side (.inl y) (.inr z) =
      (out.submatrix id f * middle side * input.submatrix f id) y z) ∧
    (∀ side (z : H) j, pad side (.inr z) j = 0) ∧
    (∀ side i (y : O), pad side i (.inl y) = 0) ∧
    (pad false - pad true).submatrix Sum.inl Sum.inr =
      out.submatrix id f * (middle false - middle true) * input.submatrix f id ∧
    Fintype.card (O ⊕ H) = Fintype.card O + Fintype.card H ∧
    Fintype.card (O × H) = Fintype.card O * Fintype.card H ∧
    Fintype.card (Fin k → Fin N) = N ^ k := by
  intro order middle A D pad
  obtain ⟨entry, bottom, first, _, diff⟩ :=
    earlyN5EndpointCorner40 (out.submatrix id f) (input.submatrix f id) middle
  refine ⟨?_, ?_, entry, bottom, first, diff, Fintype.card_sum, Fintype.card_prod _ _, ?_⟩
  · intro i x
    cases i with
    | inl y => exact ho y x
    | inr z => simpa [A] using hb
  · intro x j
    cases j with
    | inl y => simpa [D] using hb
    | inr z => exact hi x z
  · simp [Fintype.card_fun]

end Q484.Compression
