import Q484.ExtensionsFull.Relabel

open Q484.Smooth Q484.Criterion Q484.Compression Q484.Tensor Q484.Spectral Q484.General in
theorem Q484.ExtensionsFull.n4NodeExactRaw :
∀ {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  {H b N s U ca ci rank digits : ℕ} {entryBound budget cap err : ℝ}
  (sample : Matrix (sliceWords b s × sliceEndpoint H b N s) (sliceEndpoint H b N s) F)
  (σ : F →ₐ[ℚ] ℂ),
  2 ≤ U → 0 < H → 0 < ca → 0 < ci → N^b ≤ ca*ci →
  rank ≤ ⌊((N^b : ℕ) : ℝ)*H*((U:ℝ)^500)⁻¹⌋₊ →
  Real.logb 2 ((ca:ℝ)*ci*H) ≤ ((b*s:ℕ):ℝ) + Real.logb 2 (Fintype.card (sliceData H b N s)) + 1/(U:ℝ)^205 →
  1000*Real.logb 2 U ≤ ((b*s:ℕ):ℝ)-Real.logb 2 ca-2*Real.logb 2 H →
  entryBound ≤ cap + 2/(2:ℝ)^digits → budget ≤ cap →
  RegisterModel (Fin H) (Fin ci) H b N s ca digits rank entryBound budget err (sample.map σ) →
  (Real.logb 2 ((ca:ℝ)*ci*H) ≤ ((b*s:ℕ):ℝ) + Real.logb 2 (Fintype.card (sliceData H b N s)) + 1/(U:ℝ)^201 ∧
   7 + 600*Real.logb 2 U ≤ ((b*s:ℕ):ℝ)-Real.logb 2 ca-2*Real.logb 2 H ∧
   (rank:ℝ)/((ca:ℝ)*ci*H) ≤ ((U:ℝ)^500)⁻¹) ∧
  Q484.TraceFull.RawModel (Fin H) (Fin ci) H b N s ca rank cap err (sample.map σ) := by
  intro F _ _ _ H b N s U ca ci rank digits entryBound budget cap err sample σ
    hu hh ha hi hcover hrank hvol hgap he hb hreg
  have hu2 : (2 : ℝ) ≤ U := by exact_mod_cast hu
  have hu1 : (1 : ℝ) ≤ U := by linarith
  have hlog : 1 ≤ Real.logb 2 U := by
    rw [Real.logb, le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2)), one_mul]
    exact Real.log_le_log (by norm_num) hu2
  refine ⟨⟨hvol.trans (add_le_add_right ?_ _), ?_, ?_⟩, ?_⟩
  · exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hu1 (by decide : 201 ≤ 205))
  · linarith only [hlog, hgap]
  · apply (div_le_iff₀ (by positivity : 0 < (ca:ℝ)*ci*H)).mpr
    have hc : ((N^b : ℕ):ℝ) ≤ (ca:ℝ)*ci := by exact_mod_cast hcover
    have hf := Nat.floor_le (by positivity : 0 ≤ ((N^b : ℕ):ℝ)*H*((U:ℝ)^500)⁻¹)
    rw [mul_comm (((U:ℝ)^500)⁻¹)]
    exact ((Nat.cast_le.mpr hrank).trans hf).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (by positivity)) (by positivity))
  · obtain ⟨B,D,R,L,M,hB,hD,hd,hR,hL,ht,hm⟩ := hreg
    exact ⟨B,D,R,L,M,
      fun i b k x y => le_of_add_le_add_right ((hB i b k x y).1.trans he), hD,
      fun i b x y => (hd i b x y).trans hb,
      fun x y => le_of_add_le_add_right ((hR x y).1.trans he),
      fun x y => le_of_add_le_add_right ((hL x y).1.trans he), ht, hm⟩
