import Q484.Local.FlowIdentity
import Q484.MixedSlots.ThreeGridExpansion
import Q484.Criterion.SpecializeEval
import Q484.Local.DiscExpansion
import Q484.Mixed.AbelianLayer

open Q484.Local Q484.PositiveSection Q484.Mixed Q484.ChartPhysical MvPolynomial
open scoped Classical Topology
set_option maxHeartbeats 2400000
theorem Q484.Local.u10FullTaylorSameCut :
open Q484.Local Q484.PositiveSection Q484.Mixed Q484.ChartPhysical MvPolynomial in
open scoped Classical Topology in
∀ {K F L Vars ι : Type} [Field K] [Field F] [NontriviallyNormedField L]
    [Fintype Vars] [Fintype ι] {n l : ℕ}
    (σ : F →+* L) (h : Fin l ≃ Unit ⊕ (Option (Fin n) × Fin n))
    (x : F) (P : (Fin l → ℕ) → F) (j : Fin l → ℕ) (J : ℕ)
    (W : Fin l → ι → MvPolynomial (Vars ⊕ ι) K)
    (Q : ℕ → MvPolynomial (Vars ⊕ ι) K)
    (read : MvPolynomial Vars (MvPolynomial ι K) →+* L)
    (v dir : Fin n → L) (z : L) (δ : ℝ) (A : ℕ → L)
    (wordValue discValue : L → L),
    (∑ i, j i) ≤ J → 0 < δ → ‖z‖ < δ → (∀ i, ‖v i‖ ≤ δ/2) →
    (∀ i, v i = dir i * z) →
    let b := abelianLayer (discExpansion h (σ x) v (σ ∘ P) j) dir
    (∀ r : ℕ, read (threeGridTaylor W (Q r) j) = A r * z ^ r) →
    HasFPowerSeriesAt wordValue (FormalMultilinearSeries.ofScalars L A) 0 →
    HasFPowerSeriesOnBall discValue (FormalMultilinearSeries.ofScalars L b) 0 (ENNReal.ofReal δ) →
    wordValue =ᶠ[𝓝 0] discValue →
    A = b ∧ ∀ cut : ℕ,
      read (∑ r ∈ Finset.range (cut + 1), threeGridTaylor W (Q r) j) =
        eval v (MvPolynomial.map σ (zeroSpecialize (discJet h x cut J P j))) := by
  intro K F L Vars ι _ _ _ _ _ n l σ h x P j J W Q read v dir z δ A wordValue discValue hj _hd _hz _hv hv b layer hw hdisk germ
  have hab : A = b := FormalMultilinearSeries.ofScalars_series_injective L L
    ((hw.congr germ).eq_formalMultilinearSeries hdisk.hasFPowerSeriesAt)
  refine ⟨hab, ?_⟩
  intro cut
  rw [map_sum]
  simp only [layer, hab]
  have ev : v = z • dir := by
    funext i
    rw [hv, Pi.smul_apply, smul_eq_mul, mul_comm]
  unfold b
  rw [ev]
  symm
  rw [Q484.Criterion.zeroSpecialize_map_eval, discJet_map, discJet_truncate _ _ _ _ _ cut J hj]
  have hm : ∀ a ∈ discIndices n cut, (∑ i, a i) ∈ Finset.range (cut + 1) := by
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
    change discExpansion h (σ x) (z • dir) (σ ∘ P) j a.val * (∏ i, dir i ^ a.val i) * z ^ k =
      discExpansion h (σ x) (z • dir) (σ ∘ P) j a.val * ∏ i, (z * dir i) ^ a.val i
    simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, he]
    ring
