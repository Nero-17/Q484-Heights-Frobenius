import Q484.HeightGrid.Shear
import Q484.CrystalFull.JetEmbedded

namespace Q484.HeightGrid
open Q484.Crystal Q484.CrystalFull

theorem n17GeomEval : ∀ {I J F K σ : Type} [Field F] [CharZero F] [Field K] [CharZero K]
    [Fintype J] [DecidableEq J] (row col : J → I)
    (z : Q484.HeightGrid.MarkParam I J → F) (n x : F)
    (φ : F →+* K) (g : Q484.Crystal.Col I J → MvPowerSeries (Option σ) K),
    let X := (MvPolynomial.X : Q484.Crystal.Col I J → MvPolynomial (Q484.Crystal.Col I J) F)
    let marked : Q484.HeightGrid.MarkParam I J → MvPolynomial (Q484.Crystal.Col I J) F := fun i => MvPolynomial.C (z i)
    let E := Q484.CrystalFull.jetEval φ g
    let D := fun i => Q484.HeightGrid.cross row col marked Finset.univ X i -
      MvPolynomial.C n * X .scalar * Q484.HeightGrid.shift marked i
    let t := MvPowerSeries.C (φ x) + g .scalar
    let Z : Q484.HeightGrid.MarkParam I J → MvPowerSeries (Option σ) K := fun i => MvPowerSeries.C (φ (z i))
    (∀ i a, E (D (.log i a)) + MvPowerSeries.C (φ n) * t * Z (.inl (.inl (i,a))) =
      g (.log i a) + MvPowerSeries.C (φ n) * MvPowerSeries.C (φ x) * Z (.inl (.inl (i,a)))) ∧
    (∀ j, E (D (.center j)) + MvPowerSeries.C (φ n) * t * Z (.inl (.inr j)) =
      g (.center j) - Z (.inr (col j)) * g (.log (row j) 0) +
        Z (.inl (.inl (col j,0))) * g (.log (row j) 1) +
        MvPowerSeries.C (φ n) * MvPowerSeries.C (φ x) * Z (.inl (.inr j))) ∧
    (∀ a b, E (D (.moving a b)) = g (.moving a b) ∧ E (D (.fixed a b)) = g (.fixed a b)) := by
  intro I J F K σ _ _ _ _ _ _ row col z n x φ g
  intro X marked E D t Z
  have hx (i : Col I J) : E (X i) = g i := by
    simp [E, X, jetEval]
  have hc (a : F) : E (MvPolynomial.C a) = MvPowerSeries.C (φ a) := by
    simp [E, jetEval]
  refine ⟨?_, ?_, ?_⟩
  · intro i a
    simp only [D, cross, shift, marked, map_sub, map_mul, hx, hc, t, Z]
    ring
  · intro j
    simp only [D, cross, shift, marked, Finset.mem_univ, if_true, map_sub,
      map_add, map_mul, map_neg, hx, hc, t, Z]
    ring
  · intro a b
    simp [D, cross, shift, hx]

end Q484.HeightGrid
