import Q484.Local.DiscOffsetSeries
import Q484.Local.DiscRowControl
import Q484.Local.DiscSubstitution

set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry Q484.Local Q484.Geometry Q484.Readout Q484.Division Q484.Spread Q484.TangentBase MvPolynomial in
open scoped CategoryTheory.MonObj Classical in
theorem Q484.Local.u10FullTaylorDiscShearSection : ∀ {K F L : Type} [Field K] [Field F] [Algebra K F]
  [NontriviallyNormedField L] [CompleteSpace L] [Algebra K L]
  {A : AbelianVariety K} {E : VectorExtension A} {n l : ℕ}
  {base : fieldSource K ⟶ E.total} {ρ : Type} [Fintype ρ]
  (C : RegularChart E.total base ρ)
  (D : Fin n → Γ(E.total.left,C.U) → Γ(E.total.left,C.U))
  (σ : F →ₐ[K] L) (ep : (Fin n → L) → E.ambientPoints L)
  (Y : E.ambientPoints F) (hy : Y.toMul.left (⊥ : PrimeSpectrum F) ∈ C.U)
  (H δ : ℝ) (h : Fin l ≃ Unit ⊕ (Option (Fin n) × Fin n))
  (x : L) (v dir : Fin n → L),
  discSectionSeries E C D σ ep H δ Y hy →
  (∀ a b : L, ‖a + b‖ ≤ max ‖a‖ ‖b‖) →
  0 < δ → δ ≤ 1 → ‖x‖ ≤ 1 → (∀ u, ‖v u‖ ≤ δ/2) → ‖dir‖ ≤ 1 →
  (∀ a b : Fin n → L, ‖a‖ ≤ δ → ‖b‖ ≤ δ → ep (a+b) = ep a + ep b) →
  ∀ (ξ : Fin l → L) (t : L), ‖ξ‖ ≤ δ/2 → ‖t‖ ≤ δ/2 →
  ∀ j : Option (Fin n),
  let ξ₀ := ξ (h.symm (.inl ()))
  let s := fun u => ξ (shiftBlock h j u) - (if j = none then v u * ξ₀ else 0)
  let w := if j = none then (x + ξ₀) • (t • dir) else 0
  let a := fun u => eval (Sum.elim ξ (t • dir)) (discAtIdentity h x v (shiftBlock h j u))
  a = s + w ∧ ‖s‖ ≤ δ/2 ∧ ‖w‖ ≤ δ/2 ∧ ‖a‖ ≤ δ/2 ∧
  ∃ hm : ((receivingPoints E σ Y + ep s) + ep w).toMul.left (⊥ : PrimeSpectrum L) ∈ C.U,
    ∀ i, HasSum (fun k => σ (sectionJet C D Y hy (C.coord i) k) * ∏ u, a u ^ k u)
      (sectionValue C.U (C.coord i) ((receivingPoints E σ Y + ep s) + ep w).toMul.left hm) := by
  intro K F L _ _ _ _ _ _ A E n l base ρ _ C D σ ep Y hy H δ h x v dir
  intro series ultra hd hd1 hx hv hdir add ξ t hξ ht j ξ₀ s w a
  have half : δ / 2 ≤ δ := (half_lt_self hd).le
  have h0 : ‖ξ₀‖ ≤ 1 := (norm_le_pi_norm ξ _).trans (hξ.trans (half.trans hd1))
  have ha : a = s + w := by
    funext u
    dsimp only [a, s, w, ξ₀, Pi.add_apply]
    cases j with
    | none =>
      simp only [shiftBlock, Function.Embedding.coeFn_mk, discAtIdentity,
        Equiv.apply_symm_apply, ↓reduceIte]
      rw [map_add, map_sub, map_mul, map_mul, map_add, eval_C, eval_C,
        eval_X, eval_X, eval_X]
    | some c =>
      simp only [shiftBlock, Function.Embedding.coeFn_mk, discAtIdentity,
        Equiv.apply_symm_apply, reduceCtorEq, ↓reduceIte, Pi.zero_apply, sub_zero, add_zero]
      exact MvPolynomial.eval_X _ _
  have hs : ‖s‖ ≤ δ / 2 := by
    apply (pi_norm_le_iff_of_nonneg (half_pos hd).le).mpr
    intro u
    dsimp only [s]
    rw [sub_eq_add_neg]
    refine (ultra _ _).trans (max_le ((norm_le_pi_norm ξ _).trans hξ) ?_)
    rw [norm_neg]
    split
    · rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) h0).trans (hv u)
    · simpa only [norm_zero] using (half_pos hd).le
  have hw : ‖w‖ ≤ δ / 2 := by
    dsimp only [w]
    split
    · have hsum := (ultra x ξ₀).trans (max_le hx h0)
      exact (norm_smul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hsum).trans
        ((norm_smul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hdir).trans ht)))
    · simpa only [norm_zero] using (half_pos hd).le
  have hb : ‖a‖ ≤ δ / 2 := by
    rw [ha]
    apply (pi_norm_le_iff_of_nonneg (half_pos hd).le).mpr
    intro u
    exact (ultra (s u) (w u)).trans (max_le ((norm_le_pi_norm s u).trans hs)
      ((norm_le_pi_norm w u).trans hw))
  refine ⟨ha, hs, hw, hb, ?_⟩
  obtain ⟨hm, hseries⟩ := series
  have he : receivingPoints E σ Y + ep s + ep w = receivingPoints E σ Y + ep a := by
    rw [ha, add s w (hs.trans half) (hw.trans half), add_assoc]
  rw [he]
  refine ⟨hm a (hb.trans half), ?_⟩
  intro i
  obtain ⟨sm, eq⟩ := (hseries i).2 a (hb.trans half)
  rw [eq]
  exact sm.of_norm.hasSum
