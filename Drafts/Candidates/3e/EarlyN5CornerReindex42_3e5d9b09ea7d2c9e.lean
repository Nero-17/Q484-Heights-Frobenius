import EarlyN5PathReindex40
import EarlyN5EndpointCorner40

namespace Q484.Compression

theorem earlyN5CornerReindex42 {X Y Z : Type} [Fintype X] [DecidableEq X]
    (outMap : Matrix Y X ℂ) (inMap : Matrix X Z ℂ)
    (B : ℝ) (hb : 0 ≤ B) (hout : ∀ y x, ‖outMap y x‖ ≤ B)
    (hin : ∀ x z, ‖inMap x z‖ ≤ B) :
    let A : Matrix (Y ⊕ Z) X ℂ :=
      Matrix.of (fun i x => Sum.elim (fun y => outMap y x) (fun _ => 0) i)
    let D : Matrix X (Y ⊕ Z) ℂ :=
      Matrix.of (fun x j => Sum.elim (fun _ => 0) (fun z => inMap x z) j)
    (∀ i x, ‖A i x‖ ≤ B) ∧ (∀ x j, ‖D x j‖ ≤ B) ∧
    ∃ e : (Fin 1 → Fin (Fintype.card X)) ≃ X,
      (∀ l : List (Matrix X X ℂ),
        (l.map (fun M => M.submatrix e e)).prod = l.prod.submatrix e e) ∧
      (∀ M : Matrix X X ℂ, ∀ y : Y, ∀ z : Z,
        (A.submatrix id e.toEmbedding * M.submatrix e e * D.submatrix e.toEmbedding id)
          (Sum.inl y) (Sum.inr z) = (outMap * M * inMap) y z) ∧
      (∀ l : List (Matrix X X ℂ), ∀ y : Y, ∀ z : Z,
        (A.submatrix id e.toEmbedding * (l.map (fun M => M.submatrix e e)).prod *
          D.submatrix e.toEmbedding id) (Sum.inl y) (Sum.inr z) =
          (outMap * l.prod * inMap) y z) := by
  intro A D
  have ha : ∀ i x, ‖A i x‖ ≤ B := by
    intro i x
    cases i with
    | inl y => exact hout y x
    | inr z => simpa [A] using hb
  have hd : ∀ x j, ‖D x j‖ ≤ B := by
    intro x j
    cases j with
    | inl y => simpa [D] using hb
    | inr z => exact hin x z
  obtain ⟨e, _, _, hp, _, he⟩ := earlyN5PathReindex40 A D B ha hd
  have corner (M : Matrix X X ℂ) (y : Y) (z : Z) :
      (A.submatrix id e.toEmbedding * M.submatrix e e * D.submatrix e.toEmbedding id)
        (Sum.inl y) (Sum.inr z) = (outMap * M * inMap) y z := by
    change (A.submatrix id e * M.submatrix e e * D.submatrix e id)
      (Sum.inl y) (Sum.inr z) = _
    rw [he]
    exact (earlyN5EndpointCorner40 outMap inMap (fun _ => M)).1 false y z
  refine ⟨ha, hd, e, hp, corner, ?_⟩
  intro l y z
  rw [hp]
  exact corner l.prod y z

end Q484.Compression
