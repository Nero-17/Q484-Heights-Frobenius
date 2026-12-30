import Mathlib

namespace Q484.Compression

theorem earlyN5ReadoutMax33 {E : Type} [Fintype E]
    (pathCost correctionCost : E → ℝ) :
    ∃ bound : ℝ, (0 ≤ bound) ∧
      (∀ e, pathCost e + correctionCost e ≤ bound) ∧
      (bound = 0 ∨ ∃ e, pathCost e + correctionCost e = bound) := by
  classical
  let values : Finset ℝ := insert 0 (Finset.univ.image fun e => pathCost e + correctionCost e)
  have hz : (0 : ℝ) ∈ values := Finset.mem_insert_self _ _
  have hn : values.Nonempty := ⟨0, hz⟩
  refine ⟨values.max' hn, Finset.le_max' values 0 hz, ?_, ?_⟩
  · intro e
    exact Finset.le_max' values _ (Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨e, Finset.mem_univ e, rfl⟩))
  · have hm := Finset.max'_mem values hn
    simpa only [values, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] using hm

end Q484.Compression
