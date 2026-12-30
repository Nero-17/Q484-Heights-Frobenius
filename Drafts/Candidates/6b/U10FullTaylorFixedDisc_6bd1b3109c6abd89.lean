import Q484.Local.DiscDouble
import Q484.Local.DiscFubini

open Q484.Local MvPolynomial
open scoped Classical
private theorem fixedDiscEstimate {s δ r M t : ℝ} {k j a : ℕ}
    (hs : 0 < s) (hs1 : s ≤ 1) (hd : 0 < δ) (hr : 0 < r)
    (ht : 0 ≤ t) (hM : t * δ ^ k ≤ M) (hk : k ≤ j + a) :
    t * r ^ a ≤ M / s ^ j * ((s / δ) ^ k * (r / s) ^ a) := by
  calc
    _ = t * δ ^ k / s ^ j * ((s ^ (j+a) / δ ^ k) * (r / s) ^ a) := by
      rw [pow_add, div_pow]
      field_simp
    _ ≤ M / s ^ j * ((s ^ k / δ ^ k) * (r / s) ^ a) := by
      have hm := (mul_nonneg ht (pow_nonneg hd.le k)).trans hM
      have he := pow_le_pow_of_le_one hs.le hs1 hk
      exact mul_le_mul (div_le_div_of_nonneg_right hM (by positivity))
        (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right he (by positivity))
          (by positivity)) (by positivity) (by positivity)
    _ = _ := by rw [div_pow s δ]

theorem Q484.Local.u10FullTaylorFixedDisc :
open Q484.Local MvPolynomial in
open scoped Classical in
∀ {n l : ℕ} {F : Type} [NormedField F] [CompleteSpace F]
    (h : Fin l ≃ Unit ⊕ (Option (Fin n) × Fin n)) (x : F) (v : Fin n → F)
    (P : (Fin l → ℕ) → F) (j : Fin l → ℕ)
    (ultra : ∀ a b : F, ‖a + b‖ ≤ max ‖a‖ ‖b‖)
    {δ M : ℝ}, 0 < δ → δ ≤ 1 → ‖x‖ ≤ 1 → (∀ i, ‖v i‖ ≤ 1) →
    (∀ k, ‖P k‖ * δ ^ (∑ i, k i) ≤ M) →
    ∀ w : Fin n → F, ‖w‖ < δ →
    ∃ value : F,
      HasSum (fun k : Fin l → ℕ => P k *
        (discCollapse w (∏ i, discAtIdentity h x v i ^ k i)).coeff
          (Finsupp.equivFunOnFinite.symm j)) value ∧
      HasSum (fun a : Fin n → ℕ => discExpansion h x v P j a * ∏ i, w i ^ a i) value := by
  intro n l F _ _ h x v P j ultra δ M hd hd1 hx hv hp w hwδ
  obtain ⟨r,hwr,hrd⟩ := exists_between hwδ
  have hr := (norm_nonneg w).trans_lt hwr
  have hw (u : Fin n) : ‖w u‖ ≤ r := (norm_le_pi_norm w u).trans hwr.le
  let f := fun p : (Fin l → ℕ) × (Fin n → ℕ) =>
    P p.1 * (∏ i, discAtIdentity h x v i ^ p.1 i).coeff (discIndex j p.2) *
      ∏ u, w u ^ p.2 u
  have rows (k : Fin l → ℕ) : HasSum (fun a => f (k,a))
      (P k * (discCollapse w (∏ i, discAtIdentity h x v i ^ k i)).coeff
        (Finsupp.equivFunOnFinite.symm j)) := by
    let q := ∏ i, discAtIdentity h x v i ^ k i
    rw [discCollapse_coeff, Finset.mul_sum]
    simp only [← mul_assoc]
    change HasSum (fun a => f (k,a)) (∑ a ∈ discIndices n q.totalDegree, f (k,a))
    apply hasSum_sum_of_ne_finset_zero
    intro a ha
    have hz : q.coeff (discIndex j a) = 0 := by
      by_contra hn
      have hd : (discIndex j a).degree ≤ q.totalDegree :=
        le_totalDegree (mem_support_iff.mpr hn)
      rw [discIndex_degree] at hd
      exact ha ((mem_discIndices _ _ _).mpr (by omega))
    change P k * q.coeff (discIndex j a) * _ = 0
    rw [hz, mul_zero, zero_mul]
  have cols (a : Fin n → ℕ) : HasSum (fun k => f (k,a))
      (discExpansion h x v P j a * ∏ u, w u ^ a u) := by
    rw [discExpansion, Finset.sum_mul]
    apply hasSum_sum_of_ne_finset_zero
    intro k hk
    rw [mem_discIndices] at hk
    simp only [f, discOrder h x v k j a (lt_of_not_ge hk), mul_zero, zero_mul]

  have hs : Summable f := by
    unfold f
    obtain ⟨s,hrs,hsd⟩ := exists_between hrd
    have hs := hr.trans hrs
    have hm := (mul_nonneg (norm_nonneg _) (pow_nonneg hd.le _)).trans (hp 0)
    have hsum := summable_mul_of_summable_norm
      (Q484.Readout.geometricJet_summable l (div_nonneg hs.le hd.le) ((div_lt_one hd).mpr hsd)).norm
      (Q484.Readout.geometricJet_summable n (div_nonneg hr.le hs.le) ((div_lt_one hs).mpr hrs)).norm
    apply Summable.of_norm_bounded (hsum.mul_left (M / s ^ (∑ i, j i)))
    rintro ⟨k,a⟩
    change ‖P k * (∏ i, discAtIdentity h x v i ^ k i).coeff (discIndex j a) *
      ∏ u, w u ^ a u‖ ≤ M / s ^ (∑ i, j i) * ((s / δ) ^ (∑ i, k i) * (r / s) ^ (∑ u, a u))
    by_cases hk : (∑ i, j i) + (∑ u, a u) < ∑ i, k i
    · rw [discOrder h x v k j a hk, mul_zero, zero_mul, norm_zero]
      positivity
    have hcoeff := discIntegral h x v hx hv
      ultra k (discIndex j a)
    have hmprod : ‖∏ u, w u ^ a u‖ ≤ r ^ (∑ u, a u) := by
      rw [norm_prod, ← Finset.prod_pow_eq_pow_sum]
      refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun u _ => ?_
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hw u) _
    rw [norm_mul, norm_mul]
    exact (mul_le_mul (mul_le_of_le_one_right (norm_nonneg _) hcoeff) hmprod
      (norm_nonneg _) (norm_nonneg _)).trans
        (fixedDiscEstimate hs (hsd.le.trans hd1) hd hr (norm_nonneg _) (hp k) (le_of_not_gt hk))
  obtain ⟨s, hsum⟩ := hs
  refine ⟨s, hsum.prod_fiberwise rows, ?_⟩
  have swap : HasSum (fun p : (Fin n → ℕ) × (Fin l → ℕ) => f (p.2,p.1)) s :=
    (Equiv.prodComm _ _).hasSum_iff.mpr hsum
  exact swap.prod_fiberwise cols
