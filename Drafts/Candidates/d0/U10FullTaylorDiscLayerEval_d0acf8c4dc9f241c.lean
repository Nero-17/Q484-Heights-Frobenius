import Q484.Criterion.SpecializeEval
import Q484.Local.DiscExpansion
import Q484.Mixed.AbelianLayer

open Q484.Local Q484.PositiveSection Q484.Mixed MvPolynomial
open scoped Classical

theorem Q484.Local.u10FullTaylorDiscLayerEval :
open Q484.Local Q484.PositiveSection Q484.Mixed MvPolynomial in
open scoped Classical in
∀ {F L : Type} [Field F] [NontriviallyNormedField L] {n l : ℕ}
  (σ : F →+* L) (h : Fin l ≃ Unit ⊕ (Option (Fin n) × Fin n))
  (x : F) (P : (Fin l → ℕ) → F) (A J : ℕ) (j : Fin l → ℕ),
  (∑ i, j i) ≤ J → ∀ (z : L) (dir : Fin n → L),
  let v := z • dir
  let b := discExpansion h (σ x) v (σ ∘ P) j
  eval v (MvPolynomial.map σ (zeroSpecialize (discJet h x A J P j))) =
    ∑ n ∈ Finset.range (A + 1), abelianLayer b dir n * z ^ n := by
  intro F L _ _ n l σ h x P A J j hj z dir v b
  rw [Q484.Criterion.zeroSpecialize_map_eval, discJet_map, discJet_truncate _ _ _ _ _ A J hj]
  have hm : ∀ a ∈ discIndices n A, (∑ i, a i) ∈ Finset.range (A + 1) := by
    intro a ha
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le ((mem_discIndices _ _ _).mp ha))
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun a : Fin n → ℕ => ∑ i, a i) hm]
  refine Finset.sum_congr rfl ?_
  intro k hk
  letI := degreeFiberFintype n k
  unfold abelianLayer
  rw [tsum_fintype, Finset.sum_mul]
  symm
  refine Finset.sum_bij (fun a _ => a.val) ?_ ?_ ?_ ?_
  · intro a _
    have he : (∑ i, a.val i) = k := a.property
    exact Finset.mem_filter.mpr ⟨(mem_discIndices _ _ _).mpr
      (he.le.trans (Nat.le_of_lt_succ (Finset.mem_range.mp hk))), he⟩
  · intro a _ c _ he
    exact Subtype.ext he
  · intro a ha
    exact ⟨⟨a, (Finset.mem_filter.mp ha).2⟩, Finset.mem_univ _, rfl⟩
  · intro a _
    have he : (∑ i, a.val i) = k := a.property
    change b a.val * (∏ i, dir i ^ a.val i) * z ^ k =
      b a.val * ∏ i, (z * dir i) ^ a.val i
    simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, he]
    ring
