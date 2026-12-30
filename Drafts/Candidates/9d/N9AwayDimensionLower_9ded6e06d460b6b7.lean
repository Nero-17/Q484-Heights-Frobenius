import N9FullHeightSectionPoint

theorem Q484.Local.n9AwayDimensionLower :
∀ (K A : Type) [Field K] [CommRing A] [IsDomain A] [Algebra K A]
    [Algebra.FiniteType K A] (p : Ideal A) [p.IsPrime] (f : A) (hf : f ∉ p),
    ringKrullDim A ≤ ringKrullDim (Localization.Away f) := by
  intro K A _ _ _ _ _ p hp f hf
  have hj : IsJacobsonRing A := isJacobsonRing_of_finiteType (A := K)
  have hn : f ∉ p.jacobson := by
    rw [isJacobsonRing_iff_prime_eq.mp hj p hp]
    exact hf
  rw [Ideal.mem_jacobson_iff] at hn
  obtain ⟨y, hy⟩ := not_forall.mp hn
  have hproper : Ideal.span ({1 + y * f} : Set A) ≠ ⊤ := by
    intro h
    obtain ⟨z, hz⟩ := isUnit_iff_exists_inv.mp (Ideal.span_singleton_eq_top.mp h)
    apply hy
    refine ⟨z, ?_⟩
    have hzero : z * y * f + z - 1 = 0 := by
      calc
        _ = (1 + y * f) * z - 1 := by ring
        _ = 0 := sub_eq_zero.mpr hz
    rw [hzero]
    exact p.zero_mem
  obtain ⟨m, hm, he, hdim⟩ := Q484.Local.n9FullHeightSectionPoint K A (1 + y * f) hproper
  have hfm : f ∉ m := by
    intro h
    have h1 : (1 : A) ∈ m := by simpa using m.sub_mem he (m.mul_mem_left y h)
    exact hm.ne_top ((Ideal.eq_top_iff_one m).mpr h1)
  have hd : Disjoint (Submonoid.powers f : Set A) (m : Set A) :=
    (Ideal.disjoint_powers_iff_notMem_of_isPrime f).mpr hfm
  have hprime : (m.map (algebraMap A (Localization.Away f))).IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers f) _ m hm.isPrime hd
  refine hdim.trans ?_
  rw [← IsLocalization.height_map_of_disjoint (S := Localization.Away f) (Submonoid.powers f) m hd]
  exact Ideal.height_le_ringKrullDim_of_isPrime
