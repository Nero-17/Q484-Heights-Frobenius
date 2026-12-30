import Mathlib

set_option maxHeartbeats 1600000 in
theorem Q484.Local.n9FullHeightSectionPoint :
∀ (K R : Type) [Field K] [CommRing R] [IsDomain R] [Algebra K R]
    [Algebra.FiniteType K R] (r : R) (hr : Ideal.span ({r} : Set R) ≠ ⊤),
    ∃ p : Ideal R, p.IsMaximal ∧ r ∈ p ∧
      ringKrullDim R ≤ (p.height : WithBot ENat) := by
  intro K R _ _ _ _ _ r hr
  obtain ⟨p, hp, hle⟩ := Ideal.exists_le_maximal _ hr
  letI : p.IsMaximal := hp
  refine ⟨p, hp, hle (Ideal.subset_span (Set.mem_singleton r)), ?_⟩
  have polynomialHeight : ∀ n : ℕ, ∀ P : Ideal (MvPolynomial (Fin n) K), P.IsMaximal →
      ringKrullDim (MvPolynomial (Fin n) K) ≤ (P.height : WithBot ENat) := by
    intro n
    induction n with
    | zero =>
      intro P _
      rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
        ringKrullDim_eq_zero_of_field]
      simpa using (WithBot.coe_le_coe.mpr (show (0 : ENat) ≤ P.height from bot_le))
    | succ n ih =>
      intro P hP
      letI : P.IsMaximal := hP
      let e := (MvPolynomial.finSuccEquiv K n).toRingEquiv
      let Q := P.comap e.symm
      letI : Q.IsMaximal := Ideal.comap_isMaximal_of_surjective e.symm e.symm.surjective
      have hm := Polynomial.isMaximal_comap_C_of_isJacobsonRing Q
      have hq := ih (Q.under (MvPolynomial (Fin n) K)) hm
      have hheight : Q.height = P.height := RingEquiv.height_comap e.symm P
      rw [ringKrullDim_eq_of_ringEquiv e, Polynomial.ringKrullDim_of_isNoetherianRing,
        ← hheight, (by
          haveI : Q.LiesOver (Q.under (MvPolynomial (Fin n) K)) := ⟨rfl⟩
          exact Polynomial.height_eq_height_add_one (Q.under (MvPolynomial (Fin n) K)) Q :
            Q.height = (Q.under (MvPolynomial (Fin n) K)).height + 1),
        WithBot.coe_add, WithBot.coe_one]
      exact add_le_add_left hq 1
  obtain ⟨n, g, hinj, hint⟩ := exists_integral_inj_algHom_of_fg K R
  let A := MvPolynomial (Fin n) K
  letI : Algebra A R := g.toRingHom.toAlgebra
  letI : FaithfulSMul A R := (faithfulSMul_iff_algebraMap_injective A R).mpr hinj
  letI : Algebra.IsIntegral A R := ⟨hint⟩
  letI : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing K R
  have hdim : ringKrullDim R ≤ ringKrullDim A := by
    apply Order.krullDim_le_of_strictMono (PrimeSpectrum.comap (algebraMap A R))
    intro I J h
    exact Ideal.IsIntegral.under_lt_under (R := A) (I := I.asIdeal) (J := J.asIdeal) h
  have hm : (p.under A).IsMaximal :=
    Ideal.isMaximal_under_of_isIntegral_of_isMaximal p
  refine hdim.trans ((polynomialHeight n (p.under A) hm).trans ?_)
  apply WithBot.coe_le_coe.mpr
  rw [Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown (p.under A) p]
  exact le_add_of_nonneg_right (show (0 : ENat) ≤ _ from bot_le)
