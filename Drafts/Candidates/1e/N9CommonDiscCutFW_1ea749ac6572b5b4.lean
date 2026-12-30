import Q484.Local.GridTaylor
import Q484.Local.DiscIndices
namespace Q484.Local
open Q484.Arch MvPolynomial
open scoped Classical

set_option maxHeartbeats 6500000 in
theorem n9CommonDiscCutFW : open Q484.Arch Q484.Local MvPolynomial in
open scoped Classical in
∀ {K V I R : Type} [Field K] [DecidableEq R] {n d J : ℕ}
    (F : V → Type) [∀ v, NormedField (F v)] [∀ v, Algebra K (F v)]
    (ultra : ∀ v, ∀ x y : F v, ‖x+y‖ ≤ max ‖x‖ ‖y‖)
    (jets : Finset (Fin d → ℕ)) (hj : ∀ k ∈ jets, (∑ i, k i) ≤ J)
    (idx : I ≃ R × ↥jets) (π : V → Equiv.Perm I)
    (x : ∀ v, Fin n → F v) (av : ∀ v, R → (Fin d → ℕ) → F v)
    (b : R → (Fin d → ℕ) → (Fin n →₀ ℕ) → MvPolynomial (Fin n) K)
    (δ m P C₁ : ℝ) (hd : 0 < δ) (hp : 0 ≤ P) (hm : m ≤ P) (hc : 41 ≤ C₁)
    (hx : ∀ v i, ‖x v i‖ ≤ δ/2)
    (gauss : ∀ v i (k : Fin d → ℕ), (∑ j, k j) ≤ J → ∀ u,
      ‖eval (x v) (MvPolynomial.map (algebraMap K (F v)) (b i k u))‖ *
        δ ^ (∑ l ∈ u.support, u l) ≤ (2 : ℝ) ^ m)
    (series : ∀ v i (k : Fin d → ℕ), (∑ j, k j) ≤ J →
      HasSum (fun u => eval (x v) (MvPolynomial.map (algebraMap K (F v)) (b i k u)) *
        ∏ l ∈ u.support, x v l ^ u l) (av v i k)),
    let A := ⌈C₁ * P⌉₊
    let keep := (discIndices n A).image (Finsupp.equivFunOnFinite.symm : (Fin n → ℕ) → (Fin n →₀ ℕ))
    let raw := (polyGridJet jets (fun i k => ∑ u ∈ keep,
      b i k u * monomial u (1 : K))).submatrix idx idx
    ⌈(41 : ℝ) * P⌉₊ ≤ A ∧ (A : ℝ) < C₁ * P + 1 ∧
    (∀ u : Fin n →₀ ℕ, u ∈ keep ↔ (∑ k ∈ u.support, u k) ≤ A) ∧
    (∀ u : Fin n →₀ ℕ, (∑ k ∈ u.support, u k) ≤ ⌈(41 : ℝ) * P⌉₊ → u ∈ keep) ∧
    m + 40 * P ≤ (A : ℝ) + 1 ∧
    ∀ v, let original := waveShear (π v) ((localGridJet jets (av v)).submatrix idx idx)
         let sample := (waveShear (π v) raw).map (MvPolynomial.map (algebraMap K (F v)))
         (∀ i j, ‖(original - sample.map (eval (x v))) i j‖ ≤ (2 : ℝ) ^ (-40 * P)) ∧
         (∀ i j, ‖original i j‖ ≤ (2 : ℝ) ^ m) := by
  intro K V I R field dec n d J F norms algebras ultra jets hj idx π x av b δ m P C₁ hd hp hm hc hx gauss series A keep raw
  have hcut : ⌈(41 : ℝ) * P⌉₊ ≤ A := Nat.ceil_mono (mul_le_mul_of_nonneg_right hc hp)
  have hmem (u : Fin n →₀ ℕ) : u ∈ keep ↔ (∑ k ∈ u.support, u k) ≤ A := by
    have hs : (∑ k ∈ u.support, u k) = ∑ k, u k := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i _ hi
      exact not_ne_iff.mp (mt Finsupp.mem_support_iff.mpr hi)
    rw [hs]
    change u ∈ (discIndices n A).image Finsupp.equivFunOnFinite.symm ↔ _
    rw [Finset.mem_image]
    constructor
    · rintro ⟨k, hk, rfl⟩
      have he : (fun i => (Finsupp.equivFunOnFinite.symm k) i) = k :=
        Finsupp.equivFunOnFinite.apply_symm_apply k
      simpa only [he] using (mem_discIndices n A k).mp hk
    · intro hu
      exact ⟨Finsupp.equivFunOnFinite u, (mem_discIndices n A _).mpr hu,
        Finsupp.equivFunOnFinite.symm_apply_apply u⟩
  have trunc : ∀ u : Fin n →₀ ℕ, (∑ k ∈ u.support, u k) ≤ ⌈(41 : ℝ) * P⌉₊ → u ∈ keep :=
    fun u hu => (hmem u).mpr (hu.trans hcut)
  refine ⟨hcut, Nat.ceil_lt_add_one (mul_nonneg (by linarith : 0 ≤ C₁) hp), hmem, trunc, ?_, ?_⟩
  · have hA : C₁ * P ≤ (A : ℝ) := Nat.le_ceil _
    linarith [mul_le_mul_of_nonneg_right hc hp]
  · intro v
    have ratio : δ / 2 / δ ≤ (2 : ℝ) ^ (-(1 : ℝ)) := by
      rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_one]
      apply le_of_eq
      field_simp
    exact gridTaylor jets hj idx (π v) (algebraMap K (F v)) (ultra v) (x v)
      (av v) b (half_pos hd).le (hx v) (half_lt_self hd) ratio hp zero_lt_one hm
      (by norm_num : (41 : ℝ) ≤ 1 * 41) keep trunc (gauss v) (series v)
end Q484.Local
