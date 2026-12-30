import Q484.JointCrystal.ManyArithmeticSignedShift
import Q484.SignedFull.DirectFinalJetSignedSlot
import Q484.HeightFull.ChosenIdealWord
import Q484.Tensor.GridSelect
import Q484.ExtensionsFull.CommonDen
open NumberField Q484.Smooth Q484.Tensor Q484.JointCrystal Q484.CrystalFull Q484.Crystal Q484.Criterion Q484.HeightGrid Q484.Signed.Direct MvPolynomial
set_option maxHeartbeats 4000000 in
theorem Q484.JointCrystal.n4ShiftSampleJoint :
∀ {F I J S X Y : Type} [Field F] [NumberField F] [Fintype S] [DecidableEq S]
  [Fintype I] [Fintype J] [Fintype X] [DecidableEq X] {L bits : ℕ} (h : ℕ)
  (op : Fin bits × Bool → Matrix X X (MvPolynomial (FinalParam I J S) F))
  (out : Matrix Y X F) (input : Matrix X Y F) (c : F)
  (dc dout dop din : Ideal (NumberField.RingOfIntegers F))
  (A B D H : ℝ),
  (∀ z i j, gridIdealClear dop (op z i j)) →
  (∀ i j, IdealClears dout (out i j)) → (∀ i j, IdealClears din (input i j)) →
  IdealClears dc c →
  (∀ σ : F →ₐ[ℚ] ℂ, ‖σ c‖ ≤ A) → 0 ≤ B → 0 ≤ D →
  (∀ (σ : F →ₐ[ℚ] ℂ) t i j, nodeMass σ (L+2*L) (op t i j) ≤ B) →
  (∀ (σ : F →ₐ[ℚ] ℂ) i j, ‖σ (out i j)‖ ≤ D) →
  (∀ (σ : F →ₐ[ℚ] ℂ) i j, ‖σ (input i j)‖ ≤ D) →
  let G := dc * (dout * (dop^bits * din))
  G ≠ ⊥ →
  normalizedLogNorm G / Real.log 2 + Real.logb 2 (max 1
    (A * (1 + (L:ℝ)*L^(2*h)) * ((Fintype.card X:ℝ)^(bits+1)*D^2*B^bits))) ≤ H →
  ∀ x : SignedSlot I J S → Fin L,
    let actual := c • sliceMatrix
      (fun z => ((op z).map (fun f => rename signedSlot (finalJetTranslate L f))).map (eval fun i => ((x i).val : F))) word
      (((manyWordWeight (x ∘ Sum.inr) (fun _ : Fin (2*h) => (none,0,0))) : F) • out) input
    G ≠ ⊥ ∧ normalizedLogNorm G / Real.log 2 ≤ H ∧
    (∀ p q, IdealClears G (actual p q)) ∧
    ∀ (σ : F →ₐ[ℚ] ℂ) p q, normalizedLogNorm G / Real.log 2 +
      Real.logb 2 (max 1 ‖σ (actual p q)‖) ≤ H := by
  classical
  intro F I J S X Y _ _ _ _ _ _ _ _ L bits h op out input c dc dout dop din A B D H
    hop ho hi hc ha hb hd hs hout hin G hG hcost x actual
  refine ⟨hG, ?_, ?_, ?_⟩
  · apply le_trans _ hcost
    exact le_add_of_nonneg_right (Real.logb_nonneg (by norm_num) (le_max_left _ _))
  · intro p q
    let w := manyWordWeight (x ∘ Sum.inr) (fun _ : Fin (2*h) => (none,0,0))
    let P := fun z => (op z).map (fun f => rename signedSlot (finalJetTranslate L f))
    have hw (i j) : IdealClears dout (((w:F) • out) i j) := by
      intro r hr
      obtain ⟨a,ha'⟩ := ho i j r hr
      refine ⟨(w : RingOfIntegers F) * a, ?_⟩
      rw [Matrix.smul_apply, smul_eq_mul, mul_left_comm, ha', map_mul, map_intCast]
    have hP : ∀ z i j, gridIdealClear dop (P z i j) :=
      fun z i j => finalJetSigned_integral (hop z i j)
    have ht := gridIdealClear.slice (n := bits) hP hw hi hc
      (fun a : Fin bits → Bool => (word_length a).le) p q
    have he := waveIntegerNodeDen G _ (fun i => ((x i).val : ℤ)) ht
    let y := fun i => ((x i).val : F)
    have eq : (sliceMatrix P word (((w:F) • out).map C) (input.map C)).map (eval y) =
        sliceMatrix (fun z => (P z).map (eval y)) word ((w:F) • out) input := by
      rw [sliceMatrix_map]
      congr 1 <;> ext i j : 1 <;> simp
    change IdealClears G (c * (sliceMatrix (fun z => (P z).map (eval y)) word
      ((w:F) • out) input p q))
    rw [← eq, Matrix.map_apply]
    simpa only [map_mul, eval_C, Int.cast_natCast, y] using he
  · intro σ p q
    apply le_trans _ hcost
    apply add_le_add_right
    exact Real.logb_le_logb_of_le (by norm_num) (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
      (max_le_max le_rfl (manySignedShiftNorm (w := h) σ x L op out input c
        (ha σ) hb hd (hs σ) (hout σ) (hin σ) p q))
