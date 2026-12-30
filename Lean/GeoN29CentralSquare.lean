import Mathlib

namespace Q484.Height.GeoN29

theorem centralSquare {E D : Type} [Field E] [DivisionRing D] [Algebra ℚ D]
    [Algebra.IsCentral ℚ D] (ι : E →+* D) (σ : E ≃+* E)
    (inv : Function.Involutive σ) (j : D) (hj : j ≠ 0)
    (swap : ∀ x, j * ι x = ι (σ x) * j)
    (span : ∀ d : D, ∃ x y : E, d = ι x + ι y * j) :
    ∃ q : ℚ, q ≠ 0 ∧ j ^ 2 = algebraMap ℚ D q := by
  have hc (x : E) : j ^ 2 * ι x = ι x * j ^ 2 := by
    rw [pow_two, mul_assoc, swap x, ← mul_assoc, swap (σ x), inv x, mul_assoc]
  have hjc : j ^ 2 * j = j * j ^ 2 := by rw [pow_two, mul_assoc]
  have hz : j ^ 2 ∈ Subalgebra.center ℚ D := by
    rw [Subalgebra.mem_center_iff]
    intro d
    obtain ⟨x,y,rfl⟩ := span d
    have he : j ^ 2 * (ι x + ι y * j) = (ι x + ι y * j) * j ^ 2 := by
      rw [mul_add, add_mul, hc x, ← mul_assoc, hc y, mul_assoc, hjc, ← mul_assoc]
    first | exact he.symm | exact he
  obtain ⟨q,hq⟩ := ((Algebra.IsCentral.mem_center_iff ℚ).mp hz)
  refine ⟨q, ?_, hq⟩
  intro h
  rw [h, map_zero] at hq
  exact pow_ne_zero 2 hj hq

end Q484.Height.GeoN29
