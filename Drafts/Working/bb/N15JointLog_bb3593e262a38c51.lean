import N15MarkedJoint
namespace Q484.N15
open MvPolynomial Q484.Quant
theorem n15MarkedJointLog {I A : Type*} [Finite I] [AddCommGroup A]
    {σ M : Type} [NormedField M] [IsUltrametricDist M] [CharZero M]
    (mark : I → A) (disk : I → AddSubgroup A)
    (localChoice : ∀ i, ∃ n : ℕ, 0 < n ∧ n • mark i ∈ disk i) :
    ∃ c : ℕ, 0 < c ∧
      (∀ i, c • mark i ∈ disk i ∧ ∀ n : ℕ, c ∣ n → n • mark i ∈ disk i) ∧
      ∀ (r : ℕ) (f : MvPolynomial σ ℤ), f ≠ 0 → f.totalDegree ≤ r →
      ∀ (H : ℝ), 2 ≤ H → (∀ m, |(f.coeff m : ℝ)| ≤ H) →
      ∀ (D : ℝ), 0 < D → ∀ z : σ → M,
        let g := clearMarked c r f
        g.support = f.support ∧ g ≠ 0 ∧
        g.totalDegree = f.totalDegree ∧ g.totalDegree ≤ r ∧
        eval (fun i => (c : M) * z i) (MvPolynomial.map (algebraMap ℤ M) g) =
          (c : M)^r * eval z (MvPolynomial.map (algebraMap ℤ M) f) ∧
        (eval (fun i => (c : M) * z i) (MvPolynomial.map (algebraMap ℤ M) g) ≠ 0 ↔
          eval z (MvPolynomial.map (algebraMap ℤ M) f) ≠ 0) ∧
        (eval z (MvPolynomial.map (algebraMap ℤ M) f) ≠ 0 →
          Real.log ‖eval (fun i => (c : M) * z i) (MvPolynomial.map (algebraMap ℤ M) g)‖ -
          Real.log ‖eval z (MvPolynomial.map (algebraMap ℤ M) f)‖ =
            (r : ℝ) * Real.log ‖(c : M)‖) ∧
        (∀ m, |(g.coeff m : ℝ)| ≤ (c : ℝ)^r * H) ∧
        Real.log ((c : ℝ)^r * H) ^ D ≤
          (1 + r * Real.log c / Real.log 2) ^ D * Real.log H ^ D ∧
        (IntegralMeasure (fun i => (c : M) * z i) r D → IntegralMeasure z r D) := by
  obtain ⟨c,hc,hdisk,hjoint⟩ := n15MarkedJoint (σ := σ) (M := M) mark disk localChoice
  refine ⟨c,hc,hdisk,?_⟩
  intro r f hf hr H hH hcoeff D hD z g
  obtain ⟨hs,hn,he,hle,hev,hbound,hlog,hmeasure⟩ := hjoint r f hf hr H hH hcoeff D hD z
  refine ⟨hs,hn,he,hle,hev,?_,?_,hbound,hlog,hmeasure⟩
  · rw [hev]
    simp only [ne_eq, mul_eq_zero, pow_ne_zero r (Nat.cast_ne_zero.mpr hc.ne' : (c : M) ≠ 0), false_or]
  · intro hz
    have hcM : (c : M) ≠ 0 := Nat.cast_ne_zero.mpr hc.ne'
    rw [hev, norm_mul, norm_pow, Real.log_mul (pow_ne_zero r (norm_ne_zero_iff.mpr hcM))
      (norm_ne_zero_iff.mpr hz), Real.log_pow, add_sub_cancel_right]
#print axioms n15MarkedJointLog
end Q484.N15
