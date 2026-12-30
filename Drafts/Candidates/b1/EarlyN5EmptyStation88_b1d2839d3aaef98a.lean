import Q484.Compression.FullBasis
import Q484.Smooth.KSlice

namespace Q484.Smooth
open Q484.Compression
set_option maxHeartbeats 4000000
theorem earlyN5EmptyStation88 {H n N s : ℕ} [NeZero N] {Y F I : Type}
    [Fintype I] [DecidableEq I] [Fintype Y] [Fintype F] [DecidableEq F]
    (e : I ≃ Fin H × Y) (f : (Fin n → Fin N) ↪ F)
    (A : Matrix Y F ℂ) (D : Matrix F Y ℂ) {B : ℝ}
    (hda : D * A = 1) (ha : ∀ i j, ‖A i j‖ ≤ B) (hd : ∀ i j, ‖D i j‖ ≤ B)
    (hs : n*s = 0) :
    let out := coordOut (gridEmbed N s n H) * fullGridRight e f D
    let input := fullGridLeft e f A * coordIn (gridEmbed N s n H)
    out * input = 1 ∧
    ∀ G : Fin (n*s) × Bool → Matrix I I ℂ, ∀ a,
      sliceK G word out input a = exactTest N s n H a := by
  intro out input
  obtain ⟨h,_,_⟩ := full_grid_basis e f A D hda ha hd
  have hprod : out * input = 1 := by
    unfold out input
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (fullGridRight e f D), h, Matrix.one_mul, coord_left]
  refine ⟨hprod, ?_⟩
  rintro G ⟨z,i,j⟩
  have hw : word z = [] := List.length_eq_zero_iff.mp ((word_length z).trans hs)
  have hz : z = i.2 := by
    funext a
    exact False.elim (Nat.not_lt_zero _ (hs ▸ a.isLt))
  simp only [sliceK, hw, List.map_nil, List.prod_nil, Matrix.mul_one, hprod,
    exactTest, hz, if_true, Matrix.one_apply]
end Q484.Smooth
