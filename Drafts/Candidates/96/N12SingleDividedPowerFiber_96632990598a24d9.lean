import Q484.HeightFull.Rank61SingleWords
open Q484.Readout Q484.HeightGrid
open scoped Classical
set_option maxHeartbeats 14000000
set_option maxRecDepth 16384
theorem Q484.HeightGrid.singleDividedPowerFiberN12 :
∀ {D d : ℕ} (π : Fin D → Fin d) (v : Fin D → ℂ) (k : Fin d → ℕ),
    (∏ i, (∑ j, if π j = i then v j else 0) ^ k i / ((k i).factorial : ℂ)) =
    ∑ l ∈ rank61Labels D (∑ i, k i) with rank61Push π l = k,
      ∏ j, v j ^ l j / ((l j).factorial : ℂ) := by
  intro D d π v k
  have extract {b n : ℕ} (x : Fin b → ℂ) (a : (Fin n → Fin b) → ℂ)
      (ha : ∀ z : Fin b → ℂ, (∑ u, a u * ∏ t, z (u t)) =
        (∑ i, x i * z i)^n / (n.factorial : ℂ))
      (l : Fin b → ℕ) (hl : (∑ i, l i) = n) :
      wordCoefficient a l = ∏ i, x i ^ l i / ((l i).factorial : ℂ) := by
    let s := Finset.piAntidiag (Finset.univ : Finset (Fin b)) n
    have hs (u : Fin n → Fin b) : wordIndex ⟨n,u⟩ ∈ s :=
      Finset.mem_piAntidiag.mpr ⟨wordIndex_sum _, fun i _ => Finset.mem_univ i⟩
    have hl' : l ∈ s := Finset.mem_piAntidiag.mpr ⟨hl,fun i _ => Finset.mem_univ i⟩
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    refine le_antisymm ?_ (norm_nonneg _)
    apply Q484.Arch.polycircle_sum_coeff_le s
      (fun t => wordCoefficient a t - ∏ i, x i ^ t i / ((t i).factorial : ℂ)) l hl'
    intro z _
    simp only [sub_mul, Finset.sum_sub_distrib, wordCoefficient_sum a s hs z, ha z]
    apply le_of_eq
    rw [norm_eq_zero, sub_eq_zero, Finset.sum_pow_eq_sum_piAntidiag, Finset.sum_div]
    refine Finset.sum_congr rfl ?_
    intro t ht
    have he := (Finset.mem_piAntidiag.mp ht).1
    have hc : (∏ i, ((t i).factorial : ℂ)) * (Nat.multinomial Finset.univ t : ℂ) =
        (n.factorial : ℂ) := by
      exact_mod_cast (Nat.multinomial_spec Finset.univ t).trans (congrArg Nat.factorial he)
    have hn : (n.factorial : ℂ) ≠ 0 := by positivity
    have hp : (∏ i, ((t i).factorial : ℂ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun _ _ => by positivity)
    simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_div_distrib]
    field_simp
    linear_combination (∏ i, x i ^ t i) * (∏ i, z i ^ t i) * hc
  let n := ∑ i, k i
  let a := fun u : Fin n → Fin D => (∏ t, v (u t)) / (n.factorial : ℂ)
  have expand (z : Fin D → ℂ) : (∑ u, a u * ∏ t, z (u t)) =
      (∑ i, v i * z i)^n / (n.factorial : ℂ) := by
    have e := Fintype.prod_sum (fun _ : Fin n => fun i : Fin D => v i * z i)
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at e
    rw [e, Finset.sum_div]
    refine Finset.sum_congr rfl ?_
    intro u _
    rw [Finset.prod_mul_distrib]
    exact div_mul_eq_mul_div _ _ _
  let x := fun i => ∑ j, if π j = i then v j else 0
  let c := fun u : Fin n → Fin d => ∑ w : Fin n → Fin D with π ∘ w = u, a w
  have collect (z : Fin d → ℂ) : (∑ u, c u * ∏ t, z (u t)) =
      (∑ i, x i * z i)^n / (n.factorial : ℂ) := by
    have ez : (∑ i, x i * z i) = ∑ j, v j * (z ∘ π) j := by
      simp only [x, Finset.sum_mul]
      rw [Finset.sum_comm]
      simp [Function.comp_apply,ite_mul]
    rw [ez, ← expand]
    simp only [c, Finset.sum_mul, Finset.sum_filter, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl ?_
    intro w _
    rw [Finset.sum_eq_single_of_mem (π ∘ w) (Finset.mem_univ _)]
    · simp [Function.comp_apply]
    · intro u _ hu
      simp [Ne.symm hu]
  refine (extract x c collect k rfl).symm.trans ((rank61SingleWords π a k).trans ?_)
  refine Finset.sum_congr rfl ?_
  intro l hl
  obtain ⟨w,_,hw⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hl).1
  exact extract v a expand l (by rw [← hw]; exact wordIndex_sum _)
