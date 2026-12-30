import Q484.HeightGrid.StationPolynomialInverse

namespace Q484.HeightGrid
open MvPolynomial
open scoped Classical

theorem n17AffineActual {I J F : Type} [Field F] {L : ℕ}
    (i : I) (ξ : MarkParam I J) (a : Fin (L+1) → F)
    (order : ℕ) (horder : 1 ≤ order) (n : ℕ) (b : Unit) :
    ∃ (count : ℕ) (length : Fin count → ℕ) (coeff : Fin count → F)
      (factor : ∀ k : Fin count, Fin (length k) → MvPolynomial (MarkParam I J) F),
      (stationInverse i (stationXiLayers ξ a) (order - 1)).jet n b =
        (∑ k, C (coeff k) * ∏ j, factor k j) ∧
      (∀ k, length k < order) ∧ (∀ k j, (factor k j).totalDegree ≤ 1) := by
  classical
  let words := (Finset.univ : Finset (Fin (n-1) → Fin (L+1))).filter
    (fun u => ∑ j, (u j).val ≤ order - 1)
  let e := (Fintype.equivFin ↥words).symm
  refine ⟨Fintype.card ↥words, fun k => ∑ j, ((e k).val j).val,
    fun k => -(∏ j, a ((e k).val j)), fun _ _ => X ξ, ?_, ?_, ?_⟩
  · change -(∑ u ∈ words, ∏ j, stationXiLayers ξ a (u j)) = _
    rw [← Finset.sum_attach, ← Finset.sum_neg_distrib]
    symm
    refine Fintype.sum_equiv e _ _ ?_
    intro k
    simp only [stationXiLayers, Finset.prod_mul_distrib, ← map_prod,
      ← Finset.prod_pow_eq_pow_sum, map_neg, neg_mul, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
  · intro k
    have h : (∑ j, ((e k).val j).val) ≤ order - 1 :=
      (Finset.mem_filter.mp (e k).property).2
    exact Nat.lt_of_le_of_lt h (Nat.sub_lt horder Nat.one_pos)
  · intro k j
    simp

end Q484.HeightGrid
