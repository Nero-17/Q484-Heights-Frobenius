import Mathlib.Analysis.Normed.Affine.Convex
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Convex.Between
import Mathlib.Analysis.Convex.Hull
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Set.Finite.Basic

theorem Q484.Perimeter.n51CollinearEndpoints : ∀ (V : Set (ℝ × ℝ)), V.Finite → V.Nonempty → Collinear ℝ V → ∃ a ∈ V, ∃ b ∈ V, convexHull ℝ V = convexHull ℝ ({a, b} : Set (ℝ × ℝ)) ∧ (a = b ↔ V = {a}) := by
  classical
  intro V hv hn hc
  obtain ⟨z, hz⟩ := hn
  have hz' := hv.mem_toFinset.mpr hz
  obtain ⟨⟨a,b⟩, hab, hmax⟩ := Finset.exists_max_image
    (hv.toFinset.product hv.toFinset) (fun p => dist p.1 p.2)
    ⟨(z,z), Finset.mk_mem_product hz' hz'⟩
  have ha : a ∈ V := hv.mem_toFinset.mp (Finset.mem_product.mp hab).1
  have hb : b ∈ V := hv.mem_toFinset.mp (Finset.mem_product.mp hab).2
  have bound (x y : ℝ × ℝ) (hx : x ∈ V) (hy : y ∈ V) : dist x y ≤ dist a b :=
    hmax (x,y) (Finset.mk_mem_product (hv.mem_toFinset.mpr hx) (hv.mem_toFinset.mpr hy))
  refine ⟨a, ha, b, hb, ?_, ?_⟩
  · apply Set.Subset.antisymm
    · rw [convexHull_pair]
      refine convexHull_min ?_ (convex_segment ℝ a b)
      intro x hx
      have h : Collinear ℝ ({a,x,b} : Set (ℝ × ℝ)) :=
        hc.subset (Set.insert_subset ha (Set.insert_subset hx (Set.singleton_subset_iff.mpr hb)))
      rcases h.wbtw_or_wbtw_or_wbtw with h₁ | h₂ | h₃
      · exact h₁.mem_segment
      · have e : dist x b + dist a b ≤ dist a b := by
          rw [dist_comm a b, h₂.dist_add_dist, dist_comm b a]
          exact bound x a hx ha
        rw [add_le_iff_nonpos_left] at e
        have eq : x = b := dist_eq_zero.mp (le_antisymm e dist_nonneg)
        rw [eq]
        exact right_mem_segment ℝ a b
      · have e : dist a b + dist a x ≤ dist a b := by
          rw [dist_comm a b, h₃.dist_add_dist, dist_comm b a]
          exact bound b x hb hx
        rw [add_le_iff_nonpos_right] at e
        have eq : a = x := dist_eq_zero.mp (le_antisymm e dist_nonneg)
        rw [← eq]
        exact left_mem_segment ℝ a b
    · exact convexHull_mono (Set.insert_subset ha (Set.singleton_subset_iff.mpr hb))
  · constructor
    · intro e
      refine Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr ha)
      intro x hx
      have h := bound x a hx ha
      rw [← e, dist_self] at h
      exact Set.mem_singleton_iff.mpr (dist_eq_zero.mp (le_antisymm h dist_nonneg))
    · intro e
      rw [e] at hb
      exact (Set.mem_singleton_iff.mp hb).symm
