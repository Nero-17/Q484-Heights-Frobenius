import EarlyN5WeightCount25
import Q484.Smooth.FourierTest

namespace Q484.Unnumbered20

theorem earlyN5CosineWeight25 {s : ℕ} (x R : ℝ) (hx : 0 ≤ x)
    (hR : 1 ≤ R) (hscale : x^3 ≤ R) (bits : Fin s → Bool) :
    let words := Finset.range (2*⌊x^3/2⌋₊+1)
    let w := fun j : Fin s => fun k : ℕ =>
      Q484.Smooth.bitWeight Q484.Smooth.centeredLength ⌊x^3/2⌋₊ k
        (Q484.Smooth.cosineMass ⌊x^3/2⌋₊) (bits j)
    (words.card : ℝ) ≤ 3 * R ∧
    (Fintype.card (Fin s → Option (↥words)) : ℝ) ≤ (3 * R + 1)^s ∧
    ∀ p : Fin s → Option (↥words),
      ‖(List.ofFn (fun j => (p j).elim (1 : ℂ) (fun k => w j k.val))).prod‖ ≤ 1 := by
  intro words w
  exact earlyN5WeightCount25 x R hx hR hscale w
    (fun j k _ => Q484.Smooth.cosineBitWeight_norm ⌊x^3/2⌋₊ k (bits j))

end Q484.Unnumbered20
