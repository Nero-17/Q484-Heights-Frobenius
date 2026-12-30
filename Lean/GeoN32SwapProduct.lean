import GeoN30SwapEntries
import GeoN29CMProduct

namespace Q484.Height.GeoN32

theorem swapProduct {L : Type} [Field L] (k : Type) [Field k] [CharZero k] [Algebra k L]
    (J : Matrix (Fin 2) (Fin 2) L) (a b : L) (hne : a ≠ b)
    (swap : J * Matrix.diagonal ![a,b] = Matrix.diagonal ![b,a] * J)
    (q : ℚ) (hq : q ≠ 0)
    (square : J * J = algebraMap k L (q : k) • (1 : Matrix (Fin 2) (Fin 2) L)) :
    (∀ (X Y : Fin 2 → k) (i j : Fin 2),
      (Matrix.diagonal (fun r => algebraMap k L (X r)) +
        Matrix.diagonal (fun r => algebraMap k L (Y r)) * J) i j ∈
        IntermediateField.adjoin k {J 0 1}) ∧
    Algebra.trdeg k (IntermediateField.adjoin k {J 0 1}) ≤ 1 := by
  have hz := (Q484.Height.GeoN30.swapDiagonal J a b hne swap).1
  obtain ⟨hp, hfield, _, ht⟩ :=
    Q484.Height.GeoN29CM.eitherEntry k J hz q hq square
  have hqk : (q : k) ≠ 0 := by exact_mod_cast hq
  rw [hfield] at ht
  exact ⟨(Q484.Height.GeoN30.swapEntries k J a b hne swap (q : k) hqk hp).2, ht⟩

end Q484.Height.GeoN32
