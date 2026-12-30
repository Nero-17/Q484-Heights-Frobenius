import Q484.Rank.CounterStructural

namespace Q484.Unnumbered
open Q484.Rank

theorem n37BasisDet {L : Type} [Field L] [CharZero L]
    (Y : Matrix (Fin 2) (Fin 2) L) (u s : L)
    (hs : s ^ 2 = -1) (hu : u ≠ 0)
    (hy : Y = counterMatrix u (s * u))
    (hcol : ∀ i : Fin 2, Y i 1 = s * Y i 0)
    (hli : LinearIndependent ℚ ![u,s * u]) :
    let M : Fin 2 → Fin 2 × Fin 2 → ℚ :=
      ![fun z => counterMatrix (1 : ℚ) 0 z.1 z.2, fun z => counterMatrix (0 : ℚ) 1 z.1 z.2]
    let T := (structuralPolynomial ℚ M).map (algebraMap CounterPoly (FractionRing CounterPoly))
    (∀ i : Fin 2, Y i 1 = s * Y i 0) ∧
    LinearIndependent ℚ ![u,s * u] ∧
    Submodule.span ℚ (Set.range fun z : Fin 2 × Fin 2 => Y z.1 z.2) =
      Submodule.span ℚ (Set.range ![u,s * u]) ∧
    (∀ i j, Y i j = ∑ k, algebraMap ℚ L (M k (i,j)) * (![u,s * u] : Fin 2 → L) k) ∧
    T = counterMatrix (counterVar 0) (counterVar 1) ∧
    T.det = -(counterVar 0)^2 - (counterVar 1)^2 ∧
    T.rank = 2 ∧ Y.rank = 1 ∧ structuralRank ℚ Y = 2 := by
  intro M T
  have h (i j : Fin 2) :
      Y i j = ∑ k, algebraMap ℚ L (M k (i,j)) * (![u,s * u] : Fin 2 → L) k := by
    rw [hy]
    fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_two, M, counterMatrix]
  have ht : T = counterMatrix (counterVar 0) (counterVar 1) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [T, structuralPolynomial, Fin.sum_univ_two, M, counterMatrix, counterVar, CounterPoly]
  have hr : T.rank = 2 := (congrArg Matrix.rank ht).trans counter_fraction_rank
  refine ⟨hcol, hli, ?_, h, ht, ?_, hr, ?_, ?_⟩
  · rw [hy]
    exact counter_span u s
  · rw [ht]
    exact counter_det _ _
  · rw [hy]
    exact counter_rank_one hu hs
  · exact (structuralRank_eq_fractionRing ℚ Y _ M hli h).trans hr

#print axioms n37BasisDet
end Q484.Unnumbered
