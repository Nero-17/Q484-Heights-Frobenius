import Q484.Local.DiscTransfer
namespace Q484.Local
open MvPolynomial
theorem n9DiscExpansionHasSum : (open Q484.Local in
∀ {F : Type} [NontriviallyNormedField F] [CompleteSpace F]
    {n l : ℕ} (h : Fin l ≃ Unit ⊕ (Option (Fin n) × Fin n)) (x : F)
    (v : Fin n → F) (P Q : (Fin l → ℕ) → F)
    (ultra : ∀ a b : F, ‖a + b‖ ≤ max ‖a‖ ‖b‖)
    {M δ : ℝ} (hd : 0 < δ) (hd1 : δ ≤ 1) (hx : ‖x‖ ≤ 1) (hv : ∀ i, ‖v i‖ ≤ δ/2)
    (hP : ∀ k, ‖P k‖ * δ ^ (∑ i, k i) ≤ M)
    {r : ℝ} (hr : 0 < r)
    (agree : ∀ ξ : Fin l → F, ‖ξ‖ ≤ r → ∃ value : F,
      HasSum (fun k => Q k * ∏ i, ξ i ^ k i) value ∧
      HasSum (fun k => P k * ∏ i, (ξ i + discOffset h x v i) ^ k i) value),
    ∀ j : Fin l → ℕ, HasSum (fun u : Fin n →₀ ℕ =>
      discExpansion h x v P j (fun i => u i) * ∏ i ∈ u.support, v i ^ u i) (Q j)) := by
  intro F _ _ n l h x v P Q ultra M δ hd hd1 hx hv hP r hr agree j
  have hw : ‖discOffset h x v‖ ≤ δ/2 := by
    refine (pi_norm_le_iff_of_nonneg (half_pos hd).le).mpr ?_
    intro i
    obtain ⟨u,rfl⟩ := h.symm.surjective i
    rcases u with ⟨⟩ | ⟨_ | c,t⟩ <;> simp only [discOffset, Equiv.apply_symm_apply, norm_zero]
    · exact (half_pos hd).le
    · rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) hx).trans (hv t)
    · exact (half_pos hd).le
  let g := fun ξ : Fin l → F => ∑' k, Q k * ∏ i, ξ i ^ k i
  have ht : HasSum (fun k => P k *
      (∏ i, (X i + C (discOffset h x v i)) ^ k i).coeff
        (Finsupp.equivFunOnFinite.symm j)) (Q j) := by
    refine discUnique P Q (discOffset h x v) g (lt_min hr (half_pos hd)) ?_ ?_ j
    · intro ξ hξ
      obtain ⟨_,hs,_⟩ := agree ξ (hξ.trans (min_le_left _ _))
      exact hs.summable.hasSum
    intro ξ hξ
    obtain ⟨value,hs,hb⟩ := agree ξ (hξ.trans (min_le_left _ _))
    have he : g ξ = value := hs.tsum_eq
    rw [he]
    exact discTranslatedEval _ _ P
      (discTranslatedDouble _ _ P ultra (half_pos hd) (half_lt_self hd) hw
        (hξ.trans (min_le_right _ _)) hP) hb
  have hs := discDouble h x v P j ultra hd hd1 (half_pos hd) (half_lt_self hd) hx hv hP
  have hf := discFubini h x v P j hs ht
  refine (Finsupp.equivFunOnFinite.hasSum_iff.mpr hf).congr_fun ?_
  intro u
  have hu : (∏ i ∈ u.support, v i ^ u i) = ∏ i, v i ^ u i :=
    Finset.prod_subset (Finset.subset_univ _) (fun i _ hi => by
      rw [Finsupp.notMem_support_iff.mp hi,pow_zero])
  rw [hu]
  <;> rfl
end Q484.Local
