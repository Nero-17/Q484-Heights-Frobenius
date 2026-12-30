import Q484.Local.DiscUnique
import Q484.Local.DiscCollapse
import Q484.Local.DiscSubstitution

open Filter Q484.Local MvPolynomial
open scoped Classical Topology

theorem Q484.Local.u10FullTaylorDiscGerm :
open Q484.Local MvPolynomial in
open scoped Classical Topology in
∀ {F L : Type} [Field F] [NontriviallyNormedField L] [CompleteSpace L] {n l : ℕ}
  (σ : F →+* L) (h : Fin l ≃ Unit ⊕ (Option (Fin n) × Fin n))
  (x : F) (P : (Fin l → ℕ) → F) (v dir : Fin n → L) (δ : ℝ)
  (word : L → (Fin l → ℕ) → L) (value : L → (Fin l → L) → L),
  0 < δ →
  (∀ t : L, ‖t‖ ≤ δ/2 → ∀ ξ : Fin l → L, ‖ξ‖ ≤ δ/2 →
    HasSum (fun j => word t j * ∏ i, ξ i ^ j i) (value t ξ)) →
  (∀ t : L, ‖t‖ ≤ δ/2 → ∀ ξ : Fin l → L, ‖ξ‖ ≤ δ/2 →
    HasSum (fun p : (Fin l → ℕ) × (Fin l → ℕ) =>
      σ (P p.1) * (discCollapse (t • dir) (∏ i, discAtIdentity h (σ x) v i ^ p.1 i)).coeff
        (Finsupp.equivFunOnFinite.symm p.2) * ∏ i, ξ i ^ p.2 i) (value t ξ)) →
  ∀ᶠ t : L in 𝓝 0, ∀ j : Fin l → ℕ, word t j =
    ∑' k : Fin l → ℕ, σ (P k) *
      (discCollapse (t • dir) (∏ i, discAtIdentity h (σ x) v i ^ k i)).coeff
        (Finsupp.equivFunOnFinite.symm j) := by
  intro F L _ _ _ n l σ h x P v dir δ word value hδ hw hd
  have hr : 0 < δ / 2 := half_pos hδ
  filter_upwards [Metric.ball_mem_nhds (0 : L) hr] with t ht
  have ht' : ‖t‖ ≤ δ / 2 := (show ‖t‖ < δ / 2 by simpa only [Metric.mem_ball, dist_zero_right] using ht).le
  let a := fun (j k : Fin l → ℕ) => σ (P k) *
    (discCollapse (t • dir) (∏ i, discAtIdentity h (σ x) v i ^ k i)).coeff
      (Finsupp.equivFunOnFinite.symm j)
  intro j
  refine discSeriesUnique (word t) (fun z => ∑' k, a z k) (value t) hr (hw t ht') ?_ j
  intro ξ hx
  have hs : HasSum (fun p : (Fin l → ℕ) × (Fin l → ℕ) =>
      a p.1 p.2 * ∏ i, ξ i ^ p.1 i) (value t ξ) :=
    (Equiv.prodComm _ _).hasSum_iff.mpr (hd t ht' ξ hx)
  have hg : HasSum (fun z : Fin l → ℕ => ∑' k, a z k * ∏ i, ξ i ^ z i) (value t ξ) :=
    (hs.summable.prod.hasSum_iff).mpr (hs.summable.tsum_prod.symm.trans hs.tsum_eq)
  simpa only [tsum_mul_right] using hg
