import Q484.TraceFull.Paper
namespace Q484.TraceFull
open Q484.ExtensionsFull
open Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper
open Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Real
open scoped Classical NumberField
open IsDedekindDomain
set_option maxHeartbeats 14000000
set_option maxRecDepth 8192
open Filter Q484.Scales

theorem n4LocalSamplesNonempty :
∀ {M D : ℕ → ℕ} (h : PaperScale M D) {k : ℕ} (hk : 0 < k) {α : ℝ} (ha : 0 < α)
    (p : ℕ) [Fact p.Prime] (e : ℕ) (fieldBound C : ℝ), ∀ᶠ j in atTop,
    let U := auxU k (M j)
    let u := (U:ℝ)
    let t := U^100
    let scale := Q484.Scales.precision α (M j) (D j)
    let radius := smoothR (M j)
    ∀ (F : Type) [Field F] [NumberField F] (m n N ℓ : ℕ)
    (hfield : (Module.finrank ℚ F:ℝ) + Q484.Division.rootDiscr F ≤ fieldBound * (M j:ℝ)^e)
    (hdim0 : 0 < Fintype.card (sliceData n m N ℓ))
    (hwidth : ((m*ℓ : ℕ):ℝ) + logb 2 (Fintype.card (sliceData n m N ℓ)) ≤ (U:ℝ)/2)
    (fw : Q484.Local.complexBallApproximation F)
    (places : Finset (Ideal (𝓞 F)))
    (hs : ∀ v ∈ places, v.IsMaximal)
    (K : ↥places → Type) [∀ v, NormedField (K v)]
    (embed : ∀ v, F →+* K v) (hdense : ∀ v, DenseRange (embed v))
    (ultra : ∀ v, ∀ x y : K v, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (prime : ↥places → HeightOneSpectrum (𝓞 F)) (hprime : ∀ v, (prime v).asIdeal = v.val)
    (compat : ∀ v x, ‖embed v x‖ ≤ 1 → (prime v).valuation F x ≤ 1)
    (hn0 : ∀ v ∈ places, v ≠ ⊥)
    (hover : ∀ v ∈ places, v.LiesOver (Ideal.span {(p : ℤ)}))
    (hnorm : ∀ v, ‖embed v (p : F)‖ = (p : ℝ)⁻¹)
    (hint : ∀ v, ∀ z : 𝓞 F, ‖embed v (algebraMap (𝓞 F) F z)‖ ≤ 1)
    (hunit : ∀ v, ∀ z : 𝓞 F, z ∉ v.val → ‖embed v (algebraMap (𝓞 F) F z)‖ = 1)
    (w : ℝ) (hw₀ : (D j:ℝ)^(-α) / 2 ≤ w)
    (hweight₀ : w ≤ ∑ v ∈ places, (((Ideal.span {(p : ℤ)}).ramificationIdx' v *
      (Ideal.span {(p : ℤ)}).inertiaDeg' v : ℕ) : ℝ) / (Module.finrank ℚ F : ℝ))
    (original : Matrix (Fin 3 → Fin (m*ℓ) → Fin 2) (Fin 2 → Fin (Fintype.card (sliceData n m N ℓ))) F)
    (origDen : Ideal (𝓞 F)) (hne0 : origDen ≠ ⊥)
    (clear0 : ∀ i j, IdealClears origDen (original i j)) (n₀ : ℝ)
    (height0 : ∀ (σ : F →ₐ[ℚ] ℂ) i j, normalizedLogNorm origDen / Real.log 2 +
      Real.logb 2 (max 1 ‖σ (original i j)‖) ≤ n₀)
    (hH₀ : normalizedLogNorm origDen / Real.log 2 ≤ n₀)
    (hOrig : n₀ ≤ (M j:ℝ) * radius^C)
    (σ₀ : F →ₐ[ℚ] ℂ) (hne : conjEmbedding σ₀ ≠ σ₀)
    (X₀ : (F →ₐ[ℚ] ℂ) → EuclideanSpace ℂ ((Fin 3 → Fin (m*ℓ) → Fin 2) × (Fin 2 → Fin (Fintype.card (sliceData n m N ℓ)))))
    (hx₀ : ∀ σ i j, X₀ σ (i,j) = σ (original i j))
    (Z₀ : EuclideanSpace ℂ ((Fin 3 → Fin (m*ℓ) → Fin 2) × (Fin 2 → Fin (Fintype.card (sliceData n m N ℓ))))) (hz₀ : ∀ i j, Z₀ (i,j) = stationIdentity i j)
    (approx : ‖X₀ σ₀ - Z₀‖ ≤ (2 : ℝ) ^ (-(u ^ 400)) * ‖Z₀‖)
    (count : ↥places → ℕ)
    (sample : ∀ v : ↥places, Fin (count v) → SliceArray n m N ℓ F)
    (coeff : ∀ v : ↥places, Fin (count v) → K v)
    (hlocal : ∀ v : ↥places,
      ‖(fun z : (Fin t → (Fin 3 → Fin (m*ℓ) → Fin 2)) × (Fin t → (Fin 2 → Fin (Fintype.card (sliceData n m N ℓ)))) =>
        (∏ k, embed v (original (z.1 k) (z.2 k))) -
        ∑ i, coeff v i * ∏ k, embed v (readMatrix (sample v i) (z.1 k,z.2 k)))‖ ≤ (2:ℝ)^(-scale)),
    ∃ v : ↥places, 0 < count v := by
  intro M D h k hk α ha p hpPrime e fieldBound C
  let E : ℝ := 0
  let A : ℝ := 0
  let η : ℝ := 0
  have hE : 0 ≤ E := le_rfl
  have hη : 0 ≤ η := le_rfl
  obtain ⟨β,hβ,hsample⟩ := asymSample h hk (e+1) 1 E A hE
  filter_upwards [hsample,asymOriginalHalf h hk ha p (e+1) C,asymTerms h hk (e+1) 1 A,
    asymCharge h hk ha C (e+1), h.m_top.eventually (eventually_ge_atTop ⌈fieldBound⌉₊),
    ((U_top hk).comp h.m_top).eventually (eventually_ge_atTop 40),
    (smooth_top.comp h.m_top).eventually (eventually_ge_atTop 8),
    h.m_top.eventually (eventually_gt_atTop 0),h.D_top.eventually (eventually_ge_atTop 1)]
    with j samp orig terms charge hbound hU hradius hm hD
  intro U u t scale radius F _ _ m n N ℓ hf hdim0 hwidth fw places hs K _ embed hdense
    ultra prime hprime compat hn0 hover hnorm hint hunit w hw₀ hweight₀ original origDen
    hne0 clear0 n₀ height0 hH₀ hOrig σ₀ hne X₀ hx₀ Z₀ hz₀ approx count sample weights hlocal
  by_contra hnone
  have zeroCount (v : ↥places) : count v = 0 :=
    Nat.eq_zero_of_not_pos (fun hv => hnone ⟨v,hv⟩)
  have hfield : (Module.finrank ℚ F:ℝ) + Q484.Division.rootDiscr F ≤ (M j:ℝ)^(e+1) := by
    rw [pow_succ,mul_comm]
    exact hf.trans (mul_le_mul_of_nonneg_right ((Nat.le_ceil fieldBound).trans
      (by exact_mod_cast hbound)) (by positivity))
  let L := Fin 0
  letI : IsEmpty L := inferInstanceAs (IsEmpty (Fin 0))
  have hL : (Fintype.card L:ℝ) ≤ (2:ℝ)^(A*u) := by simp [L,A]
  change 40 ≤ U at hU
  change 8 ≤ radius at hradius
  have hm' : 0 < (M j:ℝ) := by exact_mod_cast hm
  have hD' : 1 ≤ (D j:ℝ) := by exact_mod_cast hD
  have hscale : (M j:ℝ) ≤ scale := le_mul_of_one_le_right hm'.le
    (Real.one_le_rpow hD' (by positivity))
  have hp := hm'.trans_le hscale
  let d := Fintype.card (sliceData n m N ℓ)
  let q := upperQ α (M j) (D j)
  let sampleHeight : ℝ := 0
  have hSample : sampleHeight ≤ scale * radius^E := by
    simpa [sampleHeight,E] using hp.le
  let den : ↥places → L → Ideal (𝓞 F) := fun _ _ => ⊤
  have hneD : ∀ v i, den v i ≠ ⊥ := fun _ i => isEmptyElim i
  let originPower : ((Fin t → (Fin 3 → Fin (m*ℓ) → Fin 2)) × (Fin t → (Fin 2 → Fin d))) → F :=
    fun z => ∏ i, original (z.1 i) (z.2 i)
  have hA : ∀ z, originPower z = ∏ i, original (z.1 i) (z.2 i) := fun _ => rfl
  let T : Ideal (𝓞 F) → L → ((Fin t → (Fin 3 → Fin (m*ℓ) → Fin 2)) × (Fin t → (Fin 2 → Fin d))) → F := fun _ _ _ => 0
  let coeff : ∀ v, L → K v := fun _ _ => 0
  have hfit : ∀ v z, ‖embed v (originPower z) - ∑ i, coeff v i * embed v (T v.val i z)‖ ≤ (2 : ℝ) ^ (-scale) := by
    intro v z
    letI : IsEmpty (Fin (count v)) := by rw [zeroCount v]; infer_instance
    have hc := (norm_le_pi_norm _ z).trans (hlocal v)
    simpa only [originPower,map_prod,Finset.sum_of_isEmpty,sub_zero] using hc
  obtain ⟨hbits,hd,hentries⟩ := widthExtras hwidth hdim0 hU
  obtain ⟨hp0,hqScale,origBudget⟩ := orig F n₀ w hfield hOrig hw₀
  have hfield' : (Module.finrank ℚ F:ℝ) + Q484.Division.rootDiscr F ≤ 1*(M j:ℝ)^(e+1) := by
    rw [one_mul]; exact hfield
  obtain ⟨hplaces,hterms⟩ := terms F L p places hs hover hfield' hL
  have hentry := sampleEntryCard hdim0 hwidth
  have hq : (q:ℝ) ≤ scale := hqScale.trans (by change 2 * scale / 3 ≤ scale; linarith)
  obtain ⟨sampleCost,hsize,a,hcount,hsz⟩ := samp (Fin 3 → Fin (m*ℓ) → Fin 2)
    (Fin 2 → Fin d) L F places q t scale sampleHeight hscale hq le_rfl hSample hfield' hentry hplaces hL
  have hcharge := charge (m*ℓ) d (Fintype.card (F →ₐ[ℚ] ℂ)) n₀ Z₀ hbits hd
    (fieldExtras hfield) hOrig (by intro i l; rw [hz₀,stationIdentity]; split <;> simp)
  have htwo := two_norm p q places K embed hover hnorm hunit
  have hwp : 0 < w := lt_of_lt_of_le (by positivity) hw₀
  have hplacesNE : places.Nonempty := by
    by_contra he
    rw [Finset.not_nonempty_iff_eq_empty.mp he, Finset.sum_empty] at hweight₀
    exact hwp.not_ge hweight₀
  letI : Nonempty ↥places := hplacesNE.to_subtype
  letI : Nonempty (F →ₐ[ℚ] ℂ) := ⟨σ₀⟩
  have hLne : Nonempty L := by
    let target : Matrix (Fin 3 → Fin (m*ℓ) → Fin 2) (Fin 2 → Fin d) ℝ :=
      Matrix.of fun i l => (stationIdentity i l).re
    have entry (i l) : (target i l : ℂ) = stationIdentity i l := by
      simp only [target, Matrix.of_apply, stationIdentity]
      split <;> simp
    have hentry' (i l) : ‖(target i l : ℂ)‖ ≤ 1 := by
      rw [entry,stationIdentity]
      split <;> simp
    have trace := onePlaceTrace (Z := ℂ) fw q t places hs K embed hdense ultra prime hprime compat
      originPower T scale radius β η hp hradius hη hqScale htwo coeff hfit p hn0 hover hnorm hint
      hunit w hp0 hweight₀ original hA origDen hne0 clear0 n₀ height0 hH₀ origBudget σ₀ hne
      target (fun l => ∏ i, target (l.1 i) (l.2 i)) (fun _ => rfl) hentry' X₀ hx₀ Z₀
      (fun i l => (hz₀ i l).trans (entry i l).symm) u _ approx hcharge
      (fun _ _ _ => False) (fun _ _ i => isEmptyElim i) (fun _ _ i => isEmptyElim i)
      (fun _ i => isEmptyElim i) sampleHeight den hneD (fun _ i => isEmptyElim i)
      (fun _ i => isEmptyElim i) (fun _ i => isEmptyElim i) (fun _ i => isEmptyElim i)
      sampleCost (fun _ _ => 0) (by simp) (fun _ _ _ => 0) (fun _ i => isEmptyElim i)
      (fun _ _ i => isEmptyElim i) hsize a hcount hsz (β+η+4) (by linarith)
      (fun _ _ _ => 0) (fun _ _ i => isEmptyElim i)
    have hqpos : 0 < q := by
      unfold q upperQ
      exact Nat.ceil_pos.mpr (by positivity)
    have hu2 : 2 ≤ u := by unfold u; exact_mod_cast (by omega : 2 ≤ U)
    have hbound : (2:ℝ)^(-(u^390)) < (2:ℝ)⁻¹ := by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num)
        (neg_lt_neg (one_lt_pow₀ (by linarith : 1 < u) (by decide)))
    refine emptyTrace trace hqpos (by change (2:ℝ)^(-(u^390)) + (2:ℝ)^(-(u^390)) < 1; linarith) ?_
    refine ⟨(fun _ _ _ => 0, fun _ _ => ⟨0,hdim0⟩), ?_⟩
    simp [target,stationIdentity]
  exact isEmptyElim (Classical.choice hLne)

end Q484.TraceFull
