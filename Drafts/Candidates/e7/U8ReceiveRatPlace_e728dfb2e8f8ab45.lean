import Q484.Local.GroupRankRational
import Q484.Local.ReceiveScale

open NumberField IsDedekindDomain Q484.Division Q484.Local
open scoped NumberField

theorem Q484.Local.u8ReceiveRatPlace : (open NumberField IsDedekindDomain in
∀ {Base : Type} [Field Base] [NumberField Base]
    (F : Type) [Field F] [NumberField F] [Algebra Base F]
    (p : ℕ) [hp : Fact p.Prime]
    (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [hw : place.LiesOver (Ideal.span {(p : ℤ)})]
    (v : ↥(primesOverFinset place (𝓞 F))),
    ∃ w : NumberField.FinitePlace ℚ,
      (∀ z : ℚ, Q484.Local.groupRankAbs (NumberField.FinitePlace.mk
        (Q484.Division.vPrime (NeZero.ne place) v)) (algebraMap ℚ F z) = w z) ∧
      w (p : ℚ) < 1) := by
  intro Base _ _ F _ _ _ p hp place _ hw v
  obtain ⟨w, hwrat⟩ := groupRankAbs_rat (FinitePlace.mk (vPrime (NeZero.ne place) v))
  refine ⟨w, hwrat, ?_⟩
  rw [← hwrat, map_natCast]
  have ht := (FinitePlace.norm_lt_one_iff_mem F (vPrime (NeZero.ne place) v) (p : 𝓞 F)).mpr
    (placeAbove_mem (NeZero.ne place) v hw)
  rw [map_natCast] at ht
  unfold groupRankAbs
  exact Real.rpow_lt_one ((FinitePlace.mk (vPrime (NeZero.ne place) v)).val.nonneg (p : F)) ht
    (inv_pos.mpr (groupRankDegree_pos _))
