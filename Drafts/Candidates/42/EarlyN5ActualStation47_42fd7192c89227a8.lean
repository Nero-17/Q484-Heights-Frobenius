import EarlyN5ActualDepth46
import EarlyN5StationWitness34

namespace Q484.Unnumbered20

theorem earlyN5ActualStation47 (m k b L : ℕ) (hm : 0 < m) :
    let s := Q484.Scales.gridS k m
    let r := fun i : Fin (b * L^k * s) × Bool =>
      ((finProdFinEquiv (m := b * L^k) (n := s)).symm i.1).2.val
    let n := ⌊Q484.Scales.smoothR m / 2⌋₊
    ∃ d : Fin (b * L^k * s) × Bool → ℕ → Fin k → ℤ,
      (∀ i, (2 : ℤ)^(r i) * n < (m : ℤ)^k) ∧
      (∀ i, ∀ a ∈ Finset.range (2*n+1),
        (∀ p, (d i a p).natAbs < m) ∧
        (∀ p q, (Q484.Smooth.digitFactor m (d i a p) p q).natAbs ≤ m) ∧
        (2 : ℤ)^(r i) * Q484.Smooth.kernelFreq n a =
          ∑ p, ∏ q, Q484.Smooth.digitFactor m (d i a p) p q) ∧
      ∀ (X : Type) (encode : Fin (b * L^k * s) × Bool → ((Fin k → ℤ) ⊕ Finset (Fin k)) → X),
        let digitsOf := fun (i : Fin (b * L^k * s) × Bool) (z : ℤ) =>
          (Q484.Smooth.digitLetters m (d i (z / (2 : ℤ)^(r i) + n).toNat)).map (encode i)
        ∀ i, ∀ a ∈ Finset.range (2*n+1),
          digitsOf i ((2 : ℤ)^(r i) * Q484.Smooth.kernelFreq n a) =
            (Q484.Smooth.digitLetters m (d i a)).map (encode i) ∧
          (digitsOf i ((2 : ℤ)^(r i) * Q484.Smooth.kernelFreq n a)).length ≤ k * (3 * 2^k) := by
  have hr : 1 ≤ Q484.Scales.smoothR m := by
    unfold Q484.Scales.smoothR
    exact Real.one_le_rpow (by norm_num) (sq_nonneg _)
  have hy : 0 ≤ Q484.Scales.gridY m := by
    unfold Q484.Scales.gridY
    exact Real.rpow_nonneg (zero_le_one.trans hr) _
  have h := earlyN5StationWitness34 m k (m^k) (b * L^k) (Q484.Scales.gridS k m)
    (Q484.Scales.smoothR m) (Q484.Scales.gridY m) hm rfl hr hy
    (Q484.Scales.gridY_cube m).le (earlyN5ActualDepth46 m k b L).1
  rw [Q484.Scales.gridY_cube] at h
  exact h

end Q484.Unnumbered20
