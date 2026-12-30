import Q484.Smooth.Ideal

namespace Q484.Quant
open Q484.Smooth NumberField
open scoped NumberField

theorem ft15JointDen {K : Type} [Field K] [NumberField K]
    (c₀ d k T p : ℕ) (hc : 0 < c₀) (hd : d = c₀ ^ k)
    (G : Ideal (𝓞 K)) (hG : G ≠ ⊥) (x : Fin T → K) (y : K)
    (hx : ∀ i, ∃ b : 𝓞 K, (d : K) * x i = algebraMap (𝓞 K) K b)
    (hy : IdealClears (G ^ p) y) :
    (Ideal.span {(d : 𝓞 K)}) ^ T * G ^ p ≠ ⊥ ∧
      IdealClears ((Ideal.span {(d : 𝓞 K)}) ^ T * G ^ p) ((∏ i, x i) * y) := by
  have hpos : 0 < d := hd.symm ▸ pow_pos hc k
  have hspan : (Ideal.span {(d : 𝓞 K)} : Ideal (𝓞 K)) ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact Nat.cast_ne_zero.mpr hpos.ne'
  constructor
  · change (Ideal.span {(d : 𝓞 K)}) ^ T * G ^ p ≠ 0
    exact mul_ne_zero (pow_ne_zero T hspan) (pow_ne_zero p hG)
  · refine (idealClearsFinProduct x (D := Ideal.span {(d : 𝓞 K)}) ?_).mul hy
    intro i a ha
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp ha
    obtain ⟨b, hb⟩ := hx i
    refine ⟨r * b, ?_⟩
    rw [hr, map_mul, map_natCast, map_mul, ← hb]
    ac_rfl

end Q484.Quant
