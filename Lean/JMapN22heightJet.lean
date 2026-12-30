import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Logic.Function.Iterate

namespace Q484.Height
open MvPolynomial

theorem n22_transport_jet {σ ι K : Type} [Field K] [Fintype ι]
    (D : MvPolynomial σ K → MvPolynomial σ K)
    (step : ∀ f, (D f).totalDegree ≤ f.totalDegree + 2)
    (P : MvPolynomial σ K) (u : K) (d₀ H J : ℕ) (initial : P.totalDegree ≤ d₀) :
    (∑ j ∈ Finset.range (H+1), (u^j / (Nat.factorial j : K)) •
      (D^[j] P)).totalDegree ≤ d₀ + 2*H ∧
    ∀ j ≤ H, ∀ a : ι → ℕ, (∑ i, a i) < J →
      Nat.factorial j * (∏ i, Nat.factorial (a i)) ∣
        Nat.factorial H * Nat.factorial J := by
  constructor
  · have iter (j : ℕ) : (D^[j] P).totalDegree ≤ d₀ + 2*j := by
      induction j with
      | zero => simpa using initial
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        exact (step _).trans ((Nat.add_le_add_right ih 2).trans
          (by rw [Nat.mul_succ, Nat.add_assoc]))
    apply totalDegree_finsetSum_le
    intro j hj
    have h : j ≤ H := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    exact (totalDegree_smul_le _ _).trans ((iter j).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_left 2 h) d₀))
  · intro j hj a ha
    exact Nat.mul_dvd_mul (Nat.factorial_dvd_factorial hj)
      ((Nat.prod_factorial_dvd_factorial_sum Finset.univ a).trans
        (Nat.factorial_dvd_factorial ha.le))

end Q484.Height
