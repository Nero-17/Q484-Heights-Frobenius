import Q484.Tensor.LocalPath
namespace Q484.Local
open scoped Classical
open Q484.Tensor
theorem n9PhysicalWeightedLiftPair : open Q484.Tensor in
open scoped Classical in
∀ {K I W T : Type} [NormedField K] [Fintype I]
    (ultra : ∀ a b : K, ‖a + b‖ ≤ max ‖a‖ ‖b‖)
    (s : Finset W) (support : W → Finset T) (a : W → K) (weight : T → K)
    (Z sample lift : W → Matrix I I K) (row : W → T → Matrix I I K)
    (new : Matrix I I K) (B ε R : ℝ) (hB : 0 ≤ B) (he : 0 ≤ ε) (hR : 0 ≤ R)
    (ha : ∀ w ∈ s, ‖a w‖ ≤ R)
    (hw : ∀ p ∈ s.sigma support, ‖a p.1 * weight p.2‖ ≤ ‖a p.1‖)
    (hsample : (∑ w ∈ s, a w • sample w) =
      ∑ p ∈ s.sigma support, (a p.1 * weight p.2) • row p.1 p.2)
    (hp : ∀ w ∈ s, ∀ i j, localPair B ε (Z w i j) ((sample w * new + lift w) i j)),
    (∀ p ∈ s.sigma support, ‖a p.1 * weight p.2‖ ≤ R) ∧
    ∀ i j, localPair (R * B) (R * ε) ((∑ w ∈ s, a w • Z w) i j)
      (((∑ p ∈ s.sigma support, (a p.1 * weight p.2) • row p.1 p.2) * new +
        ∑ w ∈ s, a w • lift w) i j) := by
  classical
  intro K I W T _ _ ultra s support a weight Z sample lift row new B ε R hB he hR ha hw hsample hp
  refine ⟨fun p h => (hw p h).trans (ha p.1 (Finset.mem_sigma.mp h).1), ?_⟩
  intro i j
  rw [← hsample, Finset.sum_mul, ← Finset.sum_add_distrib]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.add_apply, smul_mul_assoc]
  have bound (u : Finset W) (hu : u ⊆ s) :
      localPair (R * B) (R * ε) (∑ w ∈ u, a w * Z w i j)
        (∑ w ∈ u, (a w * (sample w * new) i j + a w * lift w i j)) := by
    induction u using Finset.induction_on with
    | empty => simp [localPair, mul_nonneg hR hB, mul_nonneg hR he]
    | @insert w u h ih =>
      have hw' := hu (Finset.mem_insert_self w u)
      have ih' := ih (fun t ht => hu (Finset.mem_insert_of_mem ht))
      have hpair := hp w hw' i j
      rw [Matrix.add_apply] at hpair
      rw [Finset.sum_insert h, Finset.sum_insert h, ← mul_add]
      refine ⟨(ultra _ _).trans (max_le ?_ ih'.1),
        (ultra _ _).trans (max_le ?_ ih'.2.1), ?_⟩
      · rw [norm_mul]
        exact mul_le_mul (ha w hw') hpair.1 (norm_nonneg _) hR
      · rw [norm_mul]
        exact mul_le_mul (ha w hw') hpair.2.1 (norm_nonneg _) hR
      · rw [add_sub_add_comm, ← mul_sub]
        apply (ultra _ _).trans
        refine max_le ?_ ih'.2.2
        rw [norm_mul]
        exact mul_le_mul (ha w hw') hpair.2.2 (norm_nonneg _) hR
  exact bound s (Finset.Subset.refl _)
end Q484.Local
