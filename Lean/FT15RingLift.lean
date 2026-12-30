import Mathlib

namespace Q484.Quant
open MvPolynomial NumberField
open scoped NumberField

theorem ft15RingLift {ι S K : Type} [Fintype ι] [Fintype S] [Field K] [NumberField K]
    (τ : K) (U : S → Matrix ι ι K) (extra : Finset K) :
    let entry : S → (Unit ⊕ (ι ⊕ (ι × ι))) → MvPolynomial ι K :=
      fun σ => Sum.elim (fun _ => C τ) (Sum.elim
        (fun i => ∑ j, C (-U σ i j) * X j)
        (fun ij => C (U σ ij.1 ij.2)))
    ∃ c₀ : ℕ, 0 < c₀ ∧
      (∀ x ∈ extra, IsIntegral ℤ ((c₀ : K) * x)) ∧
      IsIntegral ℤ ((c₀ : K) * τ) ∧
      (∀ σ i j, IsIntegral ℤ ((c₀ : K) * U σ i j)) ∧
      ∃ integralEntry : S → (Unit ⊕ (ι ⊕ (ι × ι))) → MvPolynomial ι (𝓞 K),
      ∀ σ, (∀ j, (entry σ j).totalDegree ≤ 1) ∧
        (∀ j, MvPolynomial.map (algebraMap (𝓞 K) K) (integralEntry σ j) =
          C (c₀ : K) * entry σ j) ∧
        ∀ (k : ℕ) (word : Fin k → (Unit ⊕ (ι ⊕ (ι × ι)))),
          MvPolynomial.map (algebraMap (𝓞 K) K) (∏ i, integralEntry σ (word i)) =
            C ((c₀ : K) ^ k) * ∏ i, entry σ (word i) := by
  classical
  intro entry
  let coeffs := insert τ (extra ∪ Finset.univ.image
    (fun t : S × ι × ι => U t.1 t.2.1 t.2.2))
  obtain ⟨a, ha, hi⟩ := exists_integral_multiples ℤ ℚ coeffs
  have pos : ∃ c₀ : ℕ, 0 < c₀ ∧ ∀ x ∈ coeffs, IsIntegral ℤ ((c₀ : K) * x) := by
    obtain ⟨n, rfl | rfl⟩ := a.eq_nat_or_neg
    · refine ⟨n, by omega, ?_⟩
      intro x hx
      simpa only [zsmul_eq_mul, Int.cast_natCast] using hi x hx
    · refine ⟨n, by omega, ?_⟩
      intro x hx
      simpa only [zsmul_eq_mul, Int.cast_neg, Int.cast_natCast, neg_mul, neg_neg]
        using (hi x hx).neg
  obtain ⟨c₀, hc, hall⟩ := pos
  have ht := hall τ (Finset.mem_insert_self _ _)
  have hu : ∀ σ i j, IsIntegral ℤ ((c₀ : K) * U σ i j) := by
    intro σ i j
    exact hall _ (Finset.mem_insert_of_mem (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨(σ,i,j), Finset.mem_univ _, rfl⟩)))
  let t : 𝓞 K := ⟨(c₀ : K) * τ, ht⟩
  let V : S → ι → ι → 𝓞 K := fun σ i j => ⟨(c₀ : K) * U σ i j, hu σ i j⟩
  let g : S → (Unit ⊕ (ι ⊕ (ι × ι))) → MvPolynomial ι (𝓞 K) :=
    fun σ => Sum.elim (fun _ => C t) (Sum.elim
      (fun i => ∑ j, C (-V σ i j) * X j)
      (fun ij => C (V σ ij.1 ij.2)))
  refine ⟨c₀, hc, fun x hx => hall x (Finset.mem_insert_of_mem
    (Finset.mem_union_left _ hx)), ht, hu, g, ?_⟩
  intro σ
  have hmap : ∀ j, MvPolynomial.map (algebraMap (𝓞 K) K) (g σ j) =
      C (c₀ : K) * entry σ j := by
    rintro (_ | (i | ij))
    · change MvPolynomial.map (algebraMap (𝓞 K) K) (C t) = C (c₀ : K) * C τ
      rw [MvPolynomial.map_C, ← map_mul]
      rfl
    · change MvPolynomial.map (algebraMap (𝓞 K) K) (∑ j, C (-V σ i j) * X j) =
        C (c₀ : K) * ∑ j, C (-U σ i j) * X j
      rw [map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro j _
      rw [map_mul, MvPolynomial.map_C, MvPolynomial.map_X, map_neg, ← mul_assoc,
        ← map_mul, mul_neg]
      rfl
    · change MvPolynomial.map (algebraMap (𝓞 K) K) (C (V σ ij.1 ij.2)) =
        C (c₀ : K) * C (U σ ij.1 ij.2)
      rw [MvPolynomial.map_C, ← map_mul]
      rfl
  refine ⟨?_, hmap, ?_⟩
  · rintro (_ | (i | ij))
    · simp [entry]
    · change (∑ j, C (-U σ i j) * X j : MvPolynomial ι K).totalDegree ≤ 1
      refine (totalDegree_finsetSum _ _).trans (Finset.sup_le ?_)
      intro j _
      exact (totalDegree_mul _ _).trans (by simp)
    · simp [entry]
  · intro k word
    rw [map_prod]
    simp only [hmap, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, map_pow]

end Q484.Quant
