import Mathlib

namespace Q484.Height.GeoN30

variable {E D k L : Type} [Field E] [DivisionRing D] [Algebra ℚ E] [Algebra ℚ D]
  [Field k] [Field L] [Algebra k L]
  (ι : E →ₐ[ℚ] D) (j : D) (ρ : D →+* Matrix (Fin 2) (Fin 2) L)

theorem representedSpan
    (decomp : ∀ d : D, ∃ x y : E, d = ι x + ι y * j)
    (diag : ∀ x : E, ∃ X : Fin 2 → k,
      ρ (ι x) = Matrix.diagonal (fun r => algebraMap k L (X r))) :
    ∀ d : D, ∃ X Y : Fin 2 → k,
      ρ d = Matrix.diagonal (fun r => algebraMap k L (X r)) +
        Matrix.diagonal (fun r => algebraMap k L (Y r)) * ρ j := by
  intro d
  obtain ⟨x, y, hd⟩ := decomp d
  obtain ⟨X, hx⟩ := diag x
  obtain ⟨Y, hy⟩ := diag y
  exact ⟨X, Y, by rw [hd, map_add, map_mul, hx, hy]⟩

theorem representedEntries
    (decomp : ∀ d : D, ∃ x y : E, d = ι x + ι y * j)
    (diag : ∀ x : E, ∃ X : Fin 2 → k,
      ρ (ι x) = Matrix.diagonal (fun r => algebraMap k L (X r)))
    (entries : ∀ (X Y : Fin 2 → k) (i t : Fin 2),
      (Matrix.diagonal (fun r => algebraMap k L (X r)) +
        Matrix.diagonal (fun r => algebraMap k L (Y r)) * ρ j) i t ∈
        IntermediateField.adjoin k {ρ j 0 1}) :
    ∀ (d : D) (i t : Fin 2), ρ d i t ∈ IntermediateField.adjoin k {ρ j 0 1} := by
  intro d i t
  obtain ⟨X, Y, hd⟩ := representedSpan ι j ρ decomp diag d
  exact (congrArg (fun M : Matrix (Fin 2) (Fin 2) L => M i t) hd).symm ▸ entries X Y i t

end Q484.Height.GeoN30
