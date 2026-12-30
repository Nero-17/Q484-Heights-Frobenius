import Mathlib

namespace Q484.Height.GeoN29

theorem traceZeroEigenvalues {E K : Type} [Field E] [CharZero E] [Field K]
    (σ : E ≃+* E) (inv : Function.Involutive σ) (nontriv : ∃ x, σ x ≠ x)
    (ι : E →+* K) :
    ∃ u : E, u ≠ 0 ∧ σ u = -u ∧ ι u ≠ ι (σ u) ∧ ι u + ι (σ u) = 0 := by
  obtain ⟨x,hx⟩ := nontriv
  have hn : x - σ x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
  have hs : σ (x - σ x) = -(x - σ x) := by
    rw [map_sub, inv x, neg_sub]
  refine ⟨x - σ x, hn, hs, ?_, ?_⟩
  · intro he
    have h := ι.injective he
    rw [hs] at h
    apply hn
    apply (mul_eq_zero.mp (show (2 : E) * (x - σ x) = 0 by
      rw [two_mul]
      exact eq_neg_iff_add_eq_zero.mp h)).resolve_left (by norm_num)
  · rw [hs, map_neg, add_neg_cancel]

end Q484.Height.GeoN29
