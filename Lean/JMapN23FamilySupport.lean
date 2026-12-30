import Mathlib

namespace Q484.Crystal

theorem n23ZeroOnClosedFiber (R : Type*) [CommRing R] [IsLocalRing R]
    {B : Type*} [CommRing B] [Algebra R B] [Module.Finite R B]
    (e : B) (idem : e * e = e)
    (closed : e ∈ Ideal.map (algebraMap R B) (IsLocalRing.maximalIdeal R)) :
    e = 0 := by
  have hu : IsUnit (1 - e) := by
    by_contra h
    obtain ⟨M,hM,le⟩ := Ideal.exists_le_maximal (Ideal.span ({1 - e} : Set B))
      (fun htop => h (Ideal.span_singleton_eq_top.mp htop))
    letI : M.IsMaximal := hM
    have heq : M.comap (algebraMap R B) = IsLocalRing.maximalIdeal R :=
      IsLocalRing.eq_maximalIdeal
        (Ideal.isMaximal_under_of_isIntegral_of_isMaximal (R := R) M)
    have hle : Ideal.map (algebraMap R B) (IsLocalRing.maximalIdeal R) ≤ M :=
      Ideal.map_le_iff_le_comap.mpr heq.ge
    have hsub : 1 - e ∈ M := le (Ideal.subset_span (Set.mem_singleton _))
    have hone : (1 : B) ∈ M := by
      simpa only [sub_add_cancel] using M.add_mem hsub (hle closed)
    apply hM.ne_top
    apply top_unique
    intro b _
    simpa only [mul_one] using M.mul_mem_left b hone
  apply hu.mul_left_cancel
  rw [sub_mul,one_mul,idem,sub_self,mul_zero]

/-- Pull back the characteristic idempotent of the complement of the
chosen summand along the three structural maps, on their respective
finite source algebras. The argument also works for any family of maps. -/
theorem n23FamilyClosed (R : Type*) [CommRing R] [IsLocalRing R]
    {A : Type*} [CommRing A] (e : A) (idem : e * e = e)
    {I : Type*} (B : I → Type*) [∀ i, CommRing (B i)]
    [∀ i, Algebra R (B i)] [∀ i, Module.Finite R (B i)]
    (pull : ∀ i, A →+* B i)
    (closed : ∀ i, pull i e ∈ Ideal.map (algebraMap R (B i)) (IsLocalRing.maximalIdeal R)) :
    ∀ i, pull i e = 0 := by
  intro i
  exact n23ZeroOnClosedFiber R _ (by rw [← map_mul,idem]) (closed i)

end Q484.Crystal
