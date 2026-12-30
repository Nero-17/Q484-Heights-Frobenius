import Q484.Compression.FullBasis
import Q484.Smooth.GridSlice

namespace Q484.Compression
open Q484.Smooth
set_option maxHeartbeats 3500000

theorem recovery104GridReverse {H m N s : ℕ} [NeZero N] {Y F I : Type}
    [Fintype I] [DecidableEq I] [Fintype Y] [Fintype F] [DecidableEq F]
    (e : I ≃ Fin H × Y) (f : (Fin m → Fin N) ↪ F)
    (A : Matrix Y F ℂ) (D : Matrix F Y ℂ) {B : ℝ}
    (hda : D * A = 1) (ha : ∀ i j, ‖A i j‖ ≤ B) (hd : ∀ i j, ‖D i j‖ ≤ B)
    (x : ℝ) :
    let L := fullGridLeft e f A
    let R := fullGridRight e f D
    let intended := fun t => L * Matrix.diagonal (gridValue N s m H x t) * R
    let path := fun z : sliceWords m s => List.ofFn (fun j : Fin (m*s) => (j.rev,z j.rev))
    ∀ p, slice intended path (coordOut (gridEmbed N s m H) * R)
      (L * coordIn (gridEmbed N s m H)) p = slice (testStation N s m H x) word 1 1 p := by
  intro L R intended path
  have h : R * L = 1 := (full_grid_basis e f A D hda ha hd).1
  have restrict : slice intended path (coordOut (gridEmbed N s m H) * R)
      (L * coordIn (gridEmbed N s m H)) = slice (testStation N s m H x) path 1 1 := by
    apply slice_restrict
    · rw [Matrix.mul_assoc, ← Matrix.mul_assoc R, h, Matrix.one_mul, coord_left]
    · intro t
      unfold intended
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc R, h, Matrix.one_mul,
        Matrix.mul_assoc, grid_action, Matrix.mul_assoc]
  rintro ⟨z,i,j⟩
  rw [restrict]
  have hp : List.Perm (path z) (word z) := by
    let rev : Equiv.Perm (Fin (m*s)) := ⟨Fin.rev, Fin.rev, fun a => by simp, fun a => by simp⟩
    unfold word
    rw [← List.ofFn_eq_map]
    exact rev.ofFn_comp_perm (fun a => (a,z a))
  unfold testStation
  rw [slice_diagonal, slice_diagonal]
  by_cases hij : i = j
  · rw [if_pos hij, if_pos hij]
    apply List.Perm.prod_eq
    exact hp.map _
  · rw [if_neg hij, if_neg hij]

end Q484.Compression
