import Q484.Smooth.SliceEmbedding
import Q484.Smooth.KSlice
import Q484.Smooth.SliceWord

namespace Q484.Smooth

theorem earlyN5SliceCrop72 {H m N s k : ℕ} {F : Type}
    (f : (Fin k → Fin N) ↪ F)
    (A : Matrix (Fin H × (Fin m → Fin N)) F ℂ)
    (D : Matrix F (Fin H × (Fin m → Fin N)) ℂ)
    (station : Bool → Fin (m*s) × Bool → Matrix (Fin k → Fin N) (Fin k → Fin N) ℂ) :
    let e := (Equiv.prodCongr (Equiv.refl (sliceWords m s))
      (Fintype.equivFin (sliceData H m N s)).symm).trans (Equiv.prodComm _ _)
    let row := fun i => gridEmbed N s m H (e i)
    let out := A.submatrix (gridEmbed N s m H) f
    let input := D.submatrix f (gridEmbed N s m H)
    let read := fun (b : Bool) (z : sliceWords m s) i j =>
      (A.submatrix id f * ((word z).map (station b)).prod * D.submatrix f id) (row i) (row j)
    (∀ b z i j, read b z i j = sliceK (station b) word out input (z, e i, e j)) ∧
    (∑ z : sliceWords m s, ∑ ij : (sliceWords m s × Fin (Fintype.card (sliceData H m N s))) ×
        (sliceWords m s × Fin (Fintype.card (sliceData H m N s))),
      ‖read false z ij.1 ij.2 - read true z ij.1 ij.2‖^2) =
      ∑ z : sliceWords m s, ∑ ij : sliceEndpoint H m N s × sliceEndpoint H m N s,
        ‖sliceK (station false) word out input (z, ij) -
          sliceK (station true) word out input (z, ij)‖^2 := by
  intro e row out input read
  have h : ∀ b z i j, read b z i j = sliceK (station b) word out input (z, e i, e j) := by
    intro b z i j
    simp only [read, row, sliceK, out, input, Matrix.mul_apply, Matrix.submatrix_apply, id]
  refine ⟨h, ?_⟩
  apply Finset.sum_congr rfl
  intro z _
  apply Fintype.sum_equiv (Equiv.prodCongr e e)
  intro ij
  rw [h, h]
  rfl

end Q484.Smooth
