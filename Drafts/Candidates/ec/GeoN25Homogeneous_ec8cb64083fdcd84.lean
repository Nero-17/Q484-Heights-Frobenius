import Q484.CrystalFull.ManyCharts
import Mathlib.Algebra.MvPolynomial.Degrees

namespace Q484.CrystalFull
open MvPolynomial

variable {σ F K : Type} [Field F] [Field K] [Algebra F K]

theorem geoN25Monomial (Sfix : Frame K) (S : σ → Frame K)
    (invertible : Sfix.det ≠ 0) (h : ℕ) (d : Slots σ →₀ ℕ)
    (degree : (∑ i ∈ d.support, d i) ≤ h) (c : K) :
    Sfix.det ^ (h - ∑ i ∈ d.support, d i) * c *
      (∏ i ∈ d.support, entries (fun j => Sfix.adjugate * S j) i ^ d i) =
    Sfix.det ^ h * (c *
      ∏ i ∈ d.support, entries (fun j => Sfix⁻¹ * S j) i ^ d i) := by
  classical
  have adj : Sfix.adjugate = Sfix.det • Sfix⁻¹ := by
    calc
      _ = Sfix.adjugate * (Sfix * Sfix⁻¹) := by
        rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr invertible), mul_one]
      _ = _ := by rw [← mul_assoc, Matrix.adjugate_mul, Matrix.smul_mul, one_mul]
  have entry (i : Slots σ) : entries (fun j => Sfix.adjugate * S j) i =
      Sfix.det * entries (fun j => Sfix⁻¹ * S j) i := by
    simp only [entries, adj, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
  have powers (s : Finset (Slots σ)) :
      (∏ i ∈ s, Sfix.det ^ d i) = Sfix.det ^ (∑ i ∈ s, d i) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, pow_add]
  simp only [entry, mul_pow, Finset.prod_mul_distrib, powers]
  have cancel : Sfix.det ^ (h - ∑ i ∈ d.support, d i) *
      Sfix.det ^ (∑ i ∈ d.support, d i) = Sfix.det ^ h := by
    rw [← pow_add, Nat.sub_add_cancel degree]
  rw [← cancel]
  ac_rfl

theorem geoN25Homogeneous (Sfix : Frame K) (S : σ → Frame K)
    (invertible : Sfix.det ≠ 0) (τ : K) (readout : Sfix.det = τ)
    (f : MvPolynomial (Slots σ) F) (h : ℕ) (degree : f.totalDegree ≤ h) :
    (∑ d ∈ f.support, Sfix.det ^ (h - ∑ i ∈ d.support, d i) *
      algebraMap F K (f.coeff d) *
      ∏ i ∈ d.support, entries (fun j => Sfix.adjugate * S j) i ^ d i) =
    τ ^ h * aeval (entries (fun j => Sfix⁻¹ * S j)) f := by
  classical
  rw [← readout, aeval_def, eval₂_eq, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  exact geoN25Monomial Sfix S invertible h d ((le_totalDegree hd).trans degree) _

end Q484.CrystalFull
