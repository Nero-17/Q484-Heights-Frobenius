import Q484.Smooth.SliceEmbedding
import Q484.Smooth.KSlice
import Q484.Smooth.SliceWord
import Q484.Smooth.Kernel

namespace Q484.Smooth
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem earlyN5CropFrob73 {H m N s k n : ℕ} {F L : Type}
    (f : (Fin k → Fin N) ↪ F)
    (A : Matrix (Fin H × (Fin m → Fin N)) F ℂ)
    (D : Matrix F (Fin H × (Fin m → Fin N)) ℂ)
    (r : Fin (m*s) → ℕ) (digitsOf : Fin (m*s) → ℤ → List L)
    (letter : Bool → L → Matrix (Fin k → Fin N) (Fin k → Fin N) ℂ)
    (v : Fin (m*s) → Bool → ℕ → ℂ)
    (C : Fin (m*s) → Bool → Matrix (Fin k → Fin N) (Fin k → Fin N) ℂ)
    (K : ℕ) (M loss error : ℝ) :
    let e := (Equiv.prodCongr (Equiv.refl (sliceWords m s))
      (Fintype.equivFin (sliceData H m N s)).symm).trans (Equiv.prodComm _ _)
    let row := fun i => gridEmbed N s m H (e i)
    let out := A.submatrix (gridEmbed N s m H) f
    let input := D.submatrix f (gridEmbed N s m H)
    let W := fun b (i : Fin (m*s)) (t : ℕ) =>
      ((digitsOf i ((2 : ℤ)^(r i) * kernelFreq n t)).map (letter b)).prod
    let station := fun b (x : Fin (m*s) × Bool) =>
      (∑ t ∈ Finset.range (2*n+1), v x.1 x.2 t • W b x.1 t) + C x.1 x.2
    let p := List.ofFn (fun j : Fin (m*s) => j.rev)
    let path := fun (z : sliceWords m s) b (choice : Fin p.length → Option (↥(Finset.range (2*n+1)))) =>
      (List.ofFn (fun j =>
        let i := (p.get j).rev
        (choice j).elim (1 : ℂ) (fun t => v i (z i) t.val) •
        (choice j).elim (C i (z i)) (fun t => W b i t.val))).prod
    let value := fun b (a : sliceWords m s × sliceEndpoint H m N s × sliceEndpoint H m N s) =>
      ∑ c, (out * path a.1 b c * input) a.2.1 a.2.2
    let read := fun b (z : sliceWords m s) i j =>
      (A.submatrix id f * ((word z).map (station b)).prod * D.submatrix f id) (row i) (row j)
    let J := sliceWords m s × Fin (Fintype.card (sliceData H m N s))
    let bound := Real.sqrt (↑(2^(m*s) * (Fintype.card (sliceEndpoint H m N s) *
      Fintype.card (sliceEndpoint H m N s)) : ℕ) : ℝ) *
      ((↑((2*n+1+1)^(m*s) : ℕ) : ℝ) * (‖out‖ *
        ((((m*s : ℕ) : ℝ)*(2*M^K)^(m*s)*(2*((K : ℝ)*M^K*loss)))*error) * ‖input‖))
    (∀ b z i j, read b z i j = sliceK (station b) word out input (z,e i,e j)) →
    (∀ z b i j, sliceK (station b) word out input (z,i,j) = value b (z,i,j)) →
    Real.sqrt (∑ a, ‖value false a - value true a‖^2) ≤ bound →
    Real.sqrt (∑ z : sliceWords m s, ∑ ij : J × J,
      ‖read false z ij.1 ij.2 - read true z ij.1 ij.2‖^2) ≤ bound := by
  intro e row out input W station p path value read J bound crop expand budget
  rw [Fintype.sum_prod_type] at budget
  refine le_trans (le_of_eq (congrArg Real.sqrt ?_)) budget
  apply Finset.sum_congr rfl
  intro z _
  apply Fintype.sum_equiv (Equiv.prodCongr e e)
  intro ij
  rw [crop, crop, expand, expand]
  rfl

end Q484.Smooth
