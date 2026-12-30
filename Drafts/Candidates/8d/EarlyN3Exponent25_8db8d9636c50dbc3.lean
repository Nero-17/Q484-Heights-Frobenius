import N3GridVariableCompletion

namespace Q484.Unnumbered20
open Filter Q484.Scales Q484.Criterion Q484.Smooth Q484.MovingCompare

/-- An explicit integer alphabet for the degree bound. For the comparison
hypothesis the supplied grids can instead be restricted to this cardinality. -/
theorem earlyN3Exponent25 {seq D : ℕ → ℕ} (paper : PaperScale seq D)
    {k : ℕ} (hk : 0 < k) {a : ℝ} (ha : 0 < a)
    (E threshold : ℝ) (V : Type) [Fintype V] :
    ∃ c : ℝ, threshold < c ∧ E + 1 ≤ c ∧
      ∀ᶠ i in atTop,
        let scale := precision a (seq i) (D i)
        let radius := smoothR (seq i)
        let size := ⌊scale * radius ^ c⌋₊ + 1
        let G := (Finset.range size).map Nat.castEmbedding
        scale * radius ^ c < ((G : Finset ℤ).card : ℝ) ∧
        (∀ x ∈ G, 0 ≤ x ∧ x < (size : ℤ)) ∧
        (Fintype.card (V → Fin G.card) : ℝ) ≤ (2 : ℝ) ^ (auxU k (seq i) : ℝ) ∧
        ∀ m ℓ d degree : ℕ, m * ℓ ≤ auxU k (seq i) →
          (d : ℝ) ≤ scale * radius ^ E → degree ≤ (m * ℓ + 2) * d →
          auxU k (seq i) ^ 100 * degree < G.card := by
  classical
  let c := max threshold E + 1
  have hc : E + 1 ≤ c := by unfold c; linarith [le_max_right threshold E]
  refine ⟨c, by unfold c; linarith [le_max_left threshold E], hc, ?_⟩
  have topD : Tendsto (fun i => (D i : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp paper.D_top
  filter_upwards [Q484.CompareFull.gridAbsorb paper.m_top topD paper.log_R paper.log_D
    hk ha E c hc (Fintype.card V),
    Q484.OnePlaceFull.letterBudget paper.m_top topD paper.log_R paper.log_D hk ha
      (E-1) c (by linarith) (Fintype.card V) 1] with i absorb letters
  intro scale radius size G
  have hcard : G.card = size := by simp [G]
  have hsize : scale * radius ^ c < (size : ℝ) := by
    simpa only [size, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (scale * radius ^ c)
  refine ⟨by rw [hcard]; exact hsize, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hx
    change 0 ≤ (j : ℤ) ∧ (j : ℤ) < (size : ℤ)
    exact ⟨by positivity, by exact_mod_cast Finset.mem_range.mp hj⟩
  · rw [hcard]
    simpa only [one_mul] using letters.2.2.2 V rfl
  · intro m ℓ d degree hml hd hdeg
    rw [hcard]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ hdeg)
      (absorb.1 m ℓ d size hml hd hsize.le)

end Q484.Unnumbered20
