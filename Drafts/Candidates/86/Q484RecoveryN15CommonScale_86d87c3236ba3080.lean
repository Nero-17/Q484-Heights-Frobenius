import Q484Recovery137
import Q484Recovery138

namespace Q484.N15
open MvPolynomial Q484.Quant

theorem clearMarkedCommonScale {I A σ M : Type} {K : Type*}
    [Finite I] [AddCommGroup A] [Field K] [CharZero K]
    [NormedField M] [IsUltrametricDist M] (φ : ℤ →+* K)
    (mark : I → A) (disk : I → AddSubgroup A)
    (localChoice : ∀ i, ∃ n : ℕ, 0 < n ∧ n • mark i ∈ disk i) :
    ∃ c : ℕ, 0 < c ∧
      (∀ i, c • mark i ∈ disk i ∧ ∀ n : ℕ, c ∣ n → n • mark i ∈ disk i) ∧
      (∀ (r : ℕ) (f : MvPolynomial σ ℤ), f.totalDegree ≤ r →
        (f ≠ 0 → (clearMarked c r f).support = f.support ∧
          clearMarked c r f ≠ 0 ∧ (clearMarked c r f).totalDegree = f.totalDegree ∧
          (clearMarked c r f).totalDegree ≤ r) ∧
        ∀ z : σ → K,
          eval (fun i => φ (c : ℤ) * z i) (MvPolynomial.map φ (clearMarked c r f)) =
            φ (c : ℤ) ^ r * eval z (MvPolynomial.map φ f) ∧
          (eval (fun i => φ (c : ℤ) * z i) (MvPolynomial.map φ (clearMarked c r f)) ≠ 0 ↔
            eval z (MvPolynomial.map φ f) ≠ 0)) ∧
      ∀ (r : ℕ) (D : ℝ), 0 < D →
        (∀ (f : MvPolynomial σ ℤ) (H : ℝ), f ≠ 0 → f.totalDegree ≤ r →
          2 ≤ H → (∀ e, |(f.coeff e : ℝ)| ≤ H) →
          clearMarked c r f ≠ 0 ∧ (clearMarked c r f).totalDegree ≤ r ∧
          (∀ e, |((clearMarked c r f).coeff e : ℝ)| ≤ (c:ℝ)^r * H) ∧
          Real.log ((c:ℝ)^r * H) ^ D ≤
            (1 + r * Real.log c / Real.log 2) ^ D * Real.log H ^ D) ∧
        ∀ z : σ → M, IntegralMeasure (fun i => (c : M) * z i) r D →
          IntegralMeasure z r D := by
  obtain ⟨c,hc,hd,clear⟩ := clearMarkedActual (σ := σ) mark disk localChoice
  refine ⟨c,hc,hd,?_,?_⟩
  · intro r f hr
    constructor
    · intro hf
      obtain ⟨hs,hn,he,hle,_⟩ := clear r f hf hr
      exact ⟨hs,hn,he,hle⟩
    intro z
    have eq : clearMarked c r f = n15ClearScale f r (c : ℤ) := rfl
    rw [eq]
    have hφ : φ (c : ℤ) ≠ 0 := by
      rw [map_natCast]
      exact Nat.cast_ne_zero.mpr hc.ne'
    refine ⟨n15_clear_scale_eval φ f r _ z hr, ?_, n15_clear_scale_nonzero φ f r _ z hr hφ⟩
    intro hn hz
    rw [n15_clear_scale_eval φ f r _ z hr, hz, mul_zero] at hn
    exact hn rfl
  · intro r D hD
    refine ⟨?_,fun z h => recovery138_measure hc hD h⟩
    intro f H hf hr hH hcoeff
    obtain ⟨_,hn,_,hle,hw⟩ := clear r f hf hr
    exact ⟨hn,hle,recovery138_height f (clearMarked c r f) hc hH hD hcoeff (fun e => (hw e).1)⟩

end Q484.N15
