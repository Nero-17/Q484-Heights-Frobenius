import JPackSevenCrossBudget
namespace Q484.PackSeven

theorem n7_monomial_ball {I L : Type*} [NontriviallyNormedField L]
    (x : I → L) (hx : ∀ i, ‖x i‖ ≤ 1) (m : I →₀ ℕ) :
    ‖m.prod (fun i n => x i ^ n)‖ ≤ 1 := by
  classical
  change ‖∏ i ∈ m.support, x i ^ m i‖ ≤ 1
  rw [norm_prod]
  apply Finset.prod_le_one
  · intro i _
    exact norm_nonneg _
  · intro i _
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (hx i)

theorem n7_graph_monomial_ball {I L : Type*} [NontriviallyNormedField L]
    (X Y Z : I → L) (hx : ∀ i, ‖X i‖ ≤ 1) (hy : ∀ i, ‖Y i‖ ≤ 1)
    (hz : ∀ i, ‖Z i‖ ≤ 1) (m : (I ⊕ I ⊕ I) →₀ ℕ) :
    ‖m.prod (fun i n => Sum.elim X (Sum.elim Y Z) i ^ n)‖ ≤ 1 := by
  apply n7_monomial_ball
  rintro (i | (i | i))
  · exact hx i
  · exact hy i
  · exact hz i

end Q484.PackSeven
