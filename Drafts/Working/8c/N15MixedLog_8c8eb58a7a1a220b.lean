import N15ActualMarkedEK

set_option autoImplicit false

theorem Q484.N15.n15ProductNonzero {L : Type} [NontriviallyNormedField L] {x y : L} (hx : x ≠ 0) (hy : y ≠ 0) : x * y ≠ 0 := by
  first
  | solve | exact mul_ne_zero hx hy
  | solve | apply mul_ne_zero hx hy
  | solve | exact mul_ne_zero
  | solve | simpa using (mul_ne_zero hx hy)

namespace Q484.N15
open MvPolynomial Q484.Geometry Q484.Quant
open scoped CategoryTheory.MonObj Classical
set_option maxHeartbeats 3000000

theorem n15MixedLog {F I T L : Type} [Field F] [NontriviallyNormedField L] [CharZero L]
    {A : AbelianVariety F} {E : VectorExtension A}
    (l : E.points →+ (I → L)) (g : Fˣ →* Multiplicative L)
    {R : E.points} {a : T → Fˣ} {e k : ℕ} (he : 0 < e) (hk : 0 < k)
    {M : E.points × Additive (T → Fˣ)}
    (hM : M.1 = (e*k) • R)
    (hnear : ∀ i, g (M.2.toMul i) = (g (a i)) ^ (e*k))
    {r : ℕ} (f : MvPolynomial (I ⊕ T) ℤ) (hf : f ≠ 0) (hr : f.totalDegree ≤ r)
    {H D : ℝ} (hH : 2 ≤ H) (hcoeff : ∀ m, |(f.coeff m : ℝ)| ≤ H) (hD : 0 < D) :
    let c := e*k
    let z := Sum.elim (l R) (fun i => (g (a i)).toAdd)
    let marked := Sum.elim (l M.1) (fun i => (g (M.2.toMul i)).toAdd)
    let p := clearMarked c r f
    0 < c ∧ marked = (fun i => (c : L) * z i) ∧
    p.support = f.support ∧ p ≠ 0 ∧ p.totalDegree = f.totalDegree ∧ p.totalDegree ≤ r ∧
    eval marked (MvPolynomial.map (algebraMap ℤ L) p) =
      (c : L)^r * eval z (MvPolynomial.map (algebraMap ℤ L) f) ∧
    (∀ m, |(p.coeff m : ℝ)| ≤ (c : ℝ)^r * H) ∧
    Real.log ((c : ℝ)^r * H) ^ D ≤
      (1 + r * Real.log c / Real.log 2) ^ D * Real.log H ^ D ∧
    (eval marked (MvPolynomial.map (algebraMap ℤ L) p) ≠ 0 ↔
      eval z (MvPolynomial.map (algebraMap ℤ L) f) ≠ 0) ∧
    (eval z (MvPolynomial.map (algebraMap ℤ L) f) ≠ 0 →
      Real.log ‖eval marked (MvPolynomial.map (algebraMap ℤ L) p)‖ -
      Real.log ‖eval z (MvPolynomial.map (algebraMap ℤ L) f)‖ =
      (r : ℝ) * Real.log ‖(c : L)‖) := by
  intro c z marked p
  obtain ⟨hc, hm, hs, hn, hd, hl, heval, hbound, hlog⟩ :=
    n15ActualMarkedEK l g he hk hM hnear f hf hr hH hcoeff hD
  have hpow : (c : L)^r ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hc))
  refine ⟨hc, hm, hs, hn, hd, hl, heval, hbound, hlog, ?_, ?_⟩
  · rw [heval]
    constructor
    · intro h hz
      exact h (by rw [hz, mul_zero])
    · exact n15ProductNonzero hpow
  · intro hz
    rw [heval, norm_mul, Real.log_mul (norm_ne_zero_iff.mpr hpow)
      (norm_ne_zero_iff.mpr hz), norm_pow, Real.log_pow, add_sub_cancel_right]
end Q484.N15
