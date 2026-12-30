import JResumeSevenSeries
open Filter Topology
namespace Q484.AddGauss
theorem resume_seven_actual_log_chart {K : Type*} [NontriviallyNormedField K]
    [CompleteSpace K] [IsUltrametricDist K] {m n : ℕ}
    (pack : ((Fin n → K) × (Fin n → K)) →ₗᵢ[K] (Fin m → K))
    (F : (Fin n → K) → (Fin n → K) → Fin n → K)
    (a : Fin n → (Fin m → ℕ) → K)
    (R : ℝ) (hR : 0 < R)
    (q : K) (hq : ‖q‖ = R)
    (absSeries : ∀ j, Summable (fun k : Fin m → ℕ => ‖a j k * ∏ i, q ^ k i‖))
    (low : ∀ j k, (∑ i, k i) < 2 → a j k = 0)
    (expansion : ∀ j u v, ‖u‖ ≤ R → ‖v‖ ≤ R →
      HasSum (fun k : Fin m → ℕ => a j k * ∏ i, pack (u,v) i ^ k i)
        ((F u v - (u + v)) j))
    (p : ℕ) (hp0 : 0 < ‖(p : K)‖) (hp : ‖(p : K)‖ < 1)
    (h0 : F 0 0 = 0)
    (comm : ∀ x y, ‖x‖ ≤ R → ‖y‖ ≤ R → F x y = F y x)
    (assoc : ∀ x y z, ‖x‖ ≤ R → ‖y‖ ≤ R → ‖z‖ ≤ R → F (F x y) z = F x (F y z)) :
    ∃ B : ℝ, 0 ≤ B ∧ (∀ j k, ‖a j k‖ * R ^ (∑ i, k i) ≤ B) ∧ ∃ r : ℝ, 0 < r ∧ r ≤ R ∧ B / R ^ 2 * r < ‖(p : K)‖ ∧
    ∃ g : (Fin n → K) → (Fin n → K), g 0 = 0 ∧ (∀ x, ‖x‖ ≤ r → Tendsto (fun k : ℕ => ((p : K) ^ k)⁻¹ •
      (fun z => n7_recursive_multiple F z p)^[k] x) atTop (𝓝 (g x))) ∧
      (∀ x y, ‖x‖ ≤ r → ‖y‖ ≤ r → g (F x y) = g x + g y) ∧
      (∀ x y, ‖x‖ ≤ r → ‖y‖ ≤ r → ‖g x - g y‖ = ‖x - y‖) ∧
      HasStrictFDerivAt g (ContinuousLinearMap.id K (Fin n → K)) 0 ∧
      ∃ e : (Fin n → K) → (Fin n → K), HasStrictFDerivAt e (ContinuousLinearMap.id K (Fin n → K)) 0 ∧
        (∀ᶠ x in 𝓝 (0 : (Fin n → K)), e (g x) = x) ∧ (∀ᶠ y in 𝓝 (0 : (Fin n → K)), g (e y) = y) := by
  classical
  refine resume_seven_series_log_chart pack F a R hR ?_ ?_ p hp0 hp h0 comm assoc
  · intro j
    simpa only [norm_mul, norm_prod, norm_pow, hq, Finset.prod_pow_eq_pow_sum]
      using absSeries j
  · intro j u v hu hv
    let term := fun k : Fin m → ℕ => a j k * ∏ i, pack (u,v) i ^ k i
    let S : Set (Fin m → ℕ) := {k | 2 ≤ ∑ i, k i}
    have he : S.indicator term = term := by
      funext k
      by_cases hk : k ∈ S
      · exact Set.indicator_of_mem hk term
      · rw [Set.indicator_of_notMem hk]
        change 0 = a j k * _
        rw [low j k (lt_of_not_ge hk), zero_mul]
    change HasSum (fun k : S => term k.val) _
    rw [hasSum_subtype, he]
    exact expansion j u v hu hv
end Q484.AddGauss
