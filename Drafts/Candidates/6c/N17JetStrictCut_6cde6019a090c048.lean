import Q484.HeightGrid.SeriesCut

namespace Q484.HeightGrid
open Q484.Crystal Q484.Readout MvPolynomial
open scoped Classical

theorem n17JetStrictCut {I J F T : Type} [Field F] (S : MarkSeries I J F T)
    (c : I → F) (A order : ℕ) (horder : 1 ≤ order)
    (hexpand : ∀ n ≤ A, ∀ b ∈ S.terms n,
      ∃ (count : ℕ) (length : Fin count → ℕ) (coeff : Fin count → F)
        (factor : ∀ k : Fin count, Fin (length k) → MvPolynomial (MarkParam I J) F),
        S.jet n b = (∑ k, C (coeff k) * ∏ i, factor k i) ∧
        (∀ k, length k < order) ∧ (∀ k i, (factor k i).totalDegree ≤ 1)) :
    (∀ n ≤ A, ∀ b ∈ S.terms n, (S.jet n b).totalDegree ≤ order - 1) ∧
    (jetCut (S.layer c) A).totalDegree ≤ A + order - 1 := by
  have hj : ∀ n ≤ A, ∀ b ∈ S.terms n, (S.jet n b).totalDegree ≤ order - 1 := by
    intro n hn b hb
    obtain ⟨count, length, coeff, factor, heq, hlen, hdeg⟩ := hexpand n hn b hb
    rw [heq]
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le ?_)
    intro k _
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    refine (totalDegree_finsetProd _ _).trans ?_
    calc
      _ ≤ ∑ _i : Fin (length k), (1 : ℕ) := Finset.sum_le_sum fun i _ => hdeg k i
      _ = length k := by simp
      _ ≤ order - 1 := Nat.le_sub_one_of_lt (hlen k)
  refine ⟨hj, ?_⟩
  rw [Nat.add_sub_assoc horder]
  exact S.trunc_degree c A (order - 1) hj

end Q484.HeightGrid
