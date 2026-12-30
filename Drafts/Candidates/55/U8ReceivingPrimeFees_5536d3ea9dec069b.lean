import Q484.Local.GroupRankNormalized
import Q484.Local.PlaceProduct
namespace Q484.Local
open NumberField IsDedekindDomain
open scoped NumberField Classical
set_option maxHeartbeats 3000000 in
theorem u8ReceivingPrimeFees : (open NumberField Q484.Local in open scoped NumberField Classical in
∀ {F : Type} [Field F] [NumberField F]
    (recv : Finset (FinitePlace F))
    (primes : Finset (Ideal (𝓞 ℚ)))
    (hmax : ∀ p ∈ primes, p.IsMaximal)
    (hne : ∀ p ∈ primes, p ≠ ⊥)
    (cover : ∀ v ∈ recv, v.maximalIdeal.asIdeal.under (𝓞 ℚ) ∈ primes)
    (cap : Ideal (𝓞 ℚ) → ℝ) (nonneg : ∀ p ∈ primes, 0 ≤ cap p)
    (rate : FinitePlace F → ℝ)
    (hr : ∀ v ∈ recv, 0 ≤ rate v)
    (hle : ∀ v ∈ recv, rate v ≤ cap (v.maximalIdeal.asIdeal.under (𝓞 ℚ)))
    (arch : InfinitePlace F → ℝ) (A : ℝ)
    (ha : ∀ w, 0 ≤ arch w) (haA : ∀ w, arch w ≤ A),
    let r := fun v => if v ∈ recv then rate v else 0
    (∀ v, 0 ≤ r v) ∧
    (∀ v ∈ recv, r v = rate v) ∧
    (∀ s : Finset (FinitePlace F),
      (∑ v ∈ s, groupRankDegree v / Module.finrank ℚ F * r v) ≤ ∑ p ∈ primes, cap p) ∧
    (∑ w : InfinitePlace F, (w.mult : ℝ) / Module.finrank ℚ F * arch w) ≤ A ∧
    ∀ (base : FinitePlace F → ℝ) (B : ℝ),
      (∀ s : Finset (FinitePlace F),
        (∑ v ∈ s, groupRankDegree v / Module.finrank ℚ F * base v) ≤ B) →
      ∀ s : Finset (FinitePlace F),
        (∑ v ∈ s, groupRankDegree v / Module.finrank ℚ F * (base v + r v)) +
          (∑ w : InfinitePlace F, (w.mult : ℝ) / Module.finrank ℚ F * arch w) ≤
          B + (∑ p ∈ primes, cap p) + A) := by
  classical
  intro F _ _ recv primes hmax hne cover cap nonneg rate hr hle arch A ha haA r
  have hd : 0 < (Module.finrank ℚ F : ℝ) := by
    exact_mod_cast (Module.finrank_pos : 0 < Module.finrank ℚ F)
  have pos (v : FinitePlace F) : 0 ≤ r v := by
    by_cases h : v ∈ recv
    · simpa [r,h] using hr v h
    · simp [r,h]
  have pay (s : Finset (FinitePlace F)) :
      (∑ v ∈ s, groupRankDegree v / Module.finrank ℚ F * r v) ≤ ∑ p ∈ primes, cap p := by
    let B := s.filter fun v => v ∈ recv
    let under := fun v : FinitePlace F => v.maximalIdeal.asIdeal.under (𝓞 ℚ)
    have maps : ∀ v ∈ B, under v ∈ primes := fun v hv => cover v (Finset.mem_filter.mp hv).2
    have restrict : (∑ v ∈ s, groupRankDegree v / Module.finrank ℚ F * r v) =
        ∑ v ∈ B, groupRankDegree v / Module.finrank ℚ F * rate v := by
      simp only [B, Finset.sum_filter, r, mul_ite, mul_zero]
    rw [restrict, ← Finset.sum_fiberwise_of_maps_to maps]
    refine Finset.sum_le_sum ?_
    intro p hp
    letI : p.IsMaximal := hmax p hp
    let S := B.filter fun v => under v = p
    let q := fun v : FinitePlace F => v.maximalIdeal.asIdeal
    have lies (v : FinitePlace F) (hv : v ∈ S) : (q v).LiesOver p := by
      have hu : under v = p := (Finset.mem_filter.mp hv).2
      rw [← hu]
      change (q v).LiesOver ((q v).under (𝓞 ℚ))
      infer_instance
    have sub : S.image q ⊆ primesOverFinset p (𝓞 F) := by
      intro P hP
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hP
      exact (mem_primesOverFinset_iff (hne p hp) (𝓞 F)).mpr ⟨v.maximalIdeal.isPrime, lies v hv⟩
    have inj : Function.Injective q := by
      intro v w h
      exact FinitePlace.maximalIdeal_injective (HeightOneSpectrum.asIdeal_injective h)
    have degree : (∑ v ∈ S, groupRankDegree v) ≤ (Module.finrank ℚ F : ℝ) := by
      calc
        _ = ∑ P ∈ S.image q, ((p.ramificationIdx' P * p.inertiaDeg' P : ℕ) : ℝ) := by
          rw [Finset.sum_image inj.injOn]
          refine Finset.sum_congr rfl ?_
          intro v hv
          letI : (q v).LiesOver p := lies v hv
          letI : (q v).IsMaximal := by change v.maximalIdeal.asIdeal.IsMaximal; infer_instance
          rw [Ideal.ramificationIdx'_eq_ramificationIdx p (q v) (hne p hp),
            Ideal.inertiaDeg'_eq_inertiaDeg p (q v)]
          rfl
        _ ≤ ∑ P ∈ primesOverFinset p (𝓞 F), ((p.ramificationIdx' P * p.inertiaDeg' P : ℕ) : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)
        _ = _ := by rw [← Nat.cast_sum, Ideal.sum_ramification_inertia (𝓞 F) ℚ F (hne p hp)]
    calc
      _ ≤ ∑ v ∈ S, groupRankDegree v / Module.finrank ℚ F * cap p := by
        refine Finset.sum_le_sum ?_
        intro v hv
        obtain ⟨hvB, hvp⟩ := Finset.mem_filter.mp hv
        apply mul_le_mul_of_nonneg_left _ (div_nonneg (groupRankDegree_pos v).le hd.le)
        rw [← hvp]
        exact hle v (Finset.mem_filter.mp hvB).2
      _ ≤ cap p := by
        rw [← Finset.sum_mul, ← Finset.sum_div]
        exact mul_le_of_le_one_left (nonneg p hp) ((div_le_one hd).mpr degree)
  have archTotal : (∑ w : InfinitePlace F, (w.mult : ℝ) / Module.finrank ℚ F * arch w) ≤ A := by
    calc
      _ ≤ ∑ w : InfinitePlace F, (w.mult : ℝ) / Module.finrank ℚ F * A :=
        Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (haA w) (by positivity)
      _ = A := by rw [← Finset.sum_mul, infinite_weight_normalized F, one_mul]
  refine ⟨pos, fun v hv => if_pos hv, pay, archTotal, ?_⟩
  intro base B hb s
  simp only [mul_add, Finset.sum_add_distrib]
  exact add_le_add (add_le_add (hb s) (pay s)) archTotal
end Q484.Local
