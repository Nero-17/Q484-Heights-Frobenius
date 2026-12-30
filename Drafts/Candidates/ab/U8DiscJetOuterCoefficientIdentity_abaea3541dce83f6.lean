import Q484.Local.DiscOrder
import Q484.Local.DiscLetter
import Q484.PositiveSection.ZeroSpecialize
namespace Q484.Local
open scoped Classical
open Q484.PositiveSection MvPolynomial
set_option maxHeartbeats 2500000
theorem u8DiscJetOuterCoefficientIdentity : open Q484.Local Q484.PositiveSection MvPolynomial in open scoped Classical in
∀ {F : Type} [Field F] {n l : ℕ}
    (h : Fin l ≃ Unit ⊕ (Option (Fin n) × Fin n)) (x : F)
    (P : (Fin l → ℕ) → F) (A J : ℕ) (j : Fin l → ℕ) (_hj : (∑ i, j i) ≤ J),
    let keep : Finset (Fin n →₀ ℕ) := (discIndices n A).image (fun a => Finsupp.equivFunOnFinite.symm a)
    let b := fun (u : Fin n →₀ ℕ) => zeroSpecialize
      (∑ k ∈ discIndices l ((∑ i, j i) + ∑ i, u i),
        MvPolynomial.C (P k) * (∏ i, discSubstitution h x i ^ k i).coeff
          (discIndex j (fun i => u i)))
    (∀ u : Fin n →₀ ℕ, u ∈ keep ↔ (∑ i ∈ u.support, u i) ≤ A) ∧
    zeroSpecialize (discJet h x A J P j) =
      ∑ u ∈ keep, b u * monomial u (1 : F) := by
  intro F _ n l h x P A J j hj keep b
  classical
  have hs (u : Fin n →₀ ℕ) : (∑ i ∈ u.support, u i) = ∑ i, u i :=
    Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => Finsupp.notMem_support_iff.mp hi)
  constructor
  · intro u
    unfold keep
    rw [hs, Finset.mem_image]
    constructor
    · rintro ⟨a,ha,rfl⟩
      simpa using (mem_discIndices n A a).mp ha
    · intro hu
      exact ⟨Finsupp.equivFunOnFinite u, (mem_discIndices _ _ _).mpr hu,
        Equiv.symm_apply_apply _ _⟩
  · unfold keep
    rw [Finset.sum_image (Finsupp.equivFunOnFinite.symm.injective.injOn)]
    unfold discJet
    rw [Finset.sum_comm, map_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    have haA := (mem_discIndices n A a).mp ha
    have hm : monomial (Finsupp.equivFunOnFinite.symm a) (1 : F) =
        ∏ i, (X i : MvPolynomial (Fin n) F) ^ a i := by
      rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ (by simp)]
      simp
    rw [hm]
    have hx (i : Fin n) : zeroSpecialize (X (Sum.inl i) :
        MvPolynomial (Fin n ⊕ (Fin n × Fin n)) F) = X i := by
      simp [zeroSpecialize, discParameter]
    change _ = zeroSpecialize (∑ k ∈ discIndices l ((∑ i, j i) + ∑ i, a i),
      C (P k) * (∏ i, discSubstitution h x i ^ k i).coeff (discIndex j a)) * _
    rw [← show zeroSpecialize (∏ i, (X (Sum.inl i) :
        MvPolynomial (Fin n ⊕ (Fin n × Fin n)) F) ^ a i) =
        ∏ i, (X i : MvPolynomial (Fin n) F) ^ a i by simp only [map_prod,map_pow,hx],
      ← map_mul, Finset.sum_mul]
    apply congrArg zeroSpecialize
    simp only [discWeight, ← mul_assoc]
    symm
    apply Finset.sum_subset
    · intro k hk
      rw [mem_discIndices] at hk ⊢
      omega
    · intro k _ hk
      rw [mem_discIndices] at hk
      have hz := discMonomial_coeff_zero (discSubstitution h x) k
        (discSubstitution_coeff_zero h x) (discIndex j a) (by rw [discIndex_degree]; omega)
      unfold discMonomial at hz
      rw [hz, mul_zero, zero_mul]
end Q484.Local
