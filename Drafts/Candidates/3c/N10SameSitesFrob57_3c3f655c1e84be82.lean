import N10SameSitesUniform45
import Q484.TraceFull.AsymError
import Q484.TraceFull.AsymSample
import Q484.ExtensionsFull.Frob
import Q484.ExtensionsFull.Choose
open Q484 Q484.TraceNext Q484.Upper Q484.Corners Q484.Criterion Q484.Compression Q484.Smooth Q484.Readout Q484.Tensor Q484.Scales Q484.General Q484.TraceFull Q484.ExtensionsFull Filter Asymptotics Q484.MovingCompare Q484.CompareFull Q484.Quant Q484.Spectral Real Q484.Signed Q484.OnePlaceFull Q484.JointCrystal
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 10000000
set_option maxRecDepth 16384
theorem Q484.JointCrystal.n10SameSitesFrob57 :
    ∀ {seq deg : ℕ → ℕ} (paper : PaperScale seq deg)
    {β η : ℝ} (hβ : 0 < β) (hη : 0 ≤ η)
    {k d : ℕ} (hk : 2 ≤ k) (hd : 0 < d) (ha : 0 < exponent d k)
    (initial : ℕ → ℝ)
    (hi : ∀ c : ℝ, initial =o[atTop] (fun i => (auxU k (seq i):ℝ)^(-c))),
    ∀ᶠ i in atTop,
    let m := seq i
    let u := auxU k m
    40 ≤ u ∧ ∀ {E : ℝ} {power : ℕ} {loss Cside C : ℝ}
      {S : AddSubgroup ((Fin k → Fin d) → ZMod (m^k))}
      {g : (Matrix (Fin d) (Fin d) (ZMod (m^k)))ˣ}
      {direction : (Fin k → Fin d) → ℂ}
      {Ξ F K : Type} [Field F] [NumberField F] [Field K] [NumberField K]
      [Algebra K F] [FiniteDimensional K F] [Algebra K ℂ] {τ : F →+* ℂ}
      {I : Type} [Fintype I] [DecidableEq I] {letters : Ξ → Matrix I I F}
      {H b N s : ℕ} (t₀ : ℝ),
      Q484.CompareFull.Split.LocalizedLetters (deg i : ℝ) E (some t₀) power loss Cside C S g direction τ I letters H b N s →
      ∀ {V L : Type} [Nonempty L] (places : Finset V) [Nonempty ↥places]
        (sample : V → L → SliceArray H b N s F)
        (sep : ∀ σ ∈ fixedSet K F, conjEmbedding σ ∉ fixedSet K F),
      β+η+5 ≤ t₀ →
      let P := precision (exponent d k) m (deg i)
      let R := smoothR m
      let rank := ⌊(Fintype.card I:ℝ)/stationWeight (smoothR m) (initial i)⌋₊
      let cap := (2:ℝ)^((m:ℝ)^12)
      let tol := (2:ℝ)^(-(P*R^t₀))
      let width := Fintype.card (sliceData H b N s)
      0 < width → ((b*s:ℕ):ℝ) + logb 2 width ≤ (u:ℝ)/2 →
      (∀ v ∈ places, ∀ j (φ : F →ₐ[K] ℂ), ∃ ca ci : ℕ, physicalTileShape m (deg i : ℝ) d k ca ci ∧
        RegisterModel (Fin H) (Fin ci) H b N s ca (m^11) rank cap cap tol
          ((sample v j).map (φ.restrictScalars ℚ))) →
      ∃ copies rep : ℕ, 0 < copies ∧ 0 < rep ∧ 0 < H ∧
        logb 2 ((copies:ℝ)*rep*H) ≤ ((b*s:ℕ):ℝ) + logb 2 (Fintype.card (sliceData H b N s)) + 1/(u:ℝ)^201 ∧
        7 + 600*logb 2 u ≤ ((b*s:ℕ):ℝ)-logb 2 copies-2*logb 2 H ∧
        (rank:ℝ)/((copies:ℝ)*rep*H) ≤ ((u:ℝ)^500)⁻¹ ∧
        Packing (b*s) width u copies rep H rank ∧ width ≤ 2^u ∧ copies*rep*H+rank ≤ 2^(2*u) ∧
        Real.sqrt (Fintype.card (ReadIndex H b N s)) * tol ≤ (2:ℝ)^(-(P*R^(β+η+4))) ∧
        ∃ Y : V → L → (F →ₐ[ℚ] ℂ) → SliceArray H b N s ℂ,
          ∀ v ∈ places, ∀ j σ, represented (fixedSet K F) σ →
            RegisterModel (Fin H) (Fin rep) H b N s copies (m^11) rank cap cap 0 (Y v j σ) ∧
            (∀ a c, ‖σ (sample v j a c) - Y v j σ a c‖ ≤ tol) ∧
            (∀ a c, Y v j (conjEmbedding σ) a c = star (Y v j σ a c)) ∧
            ‖sliceVector ((sample v j).map σ) - sliceVector (Y v j σ)‖ ≤
              (2:ℝ)^(-(P*R^(β+η+4))) := by
  intro seq deg paper β η hβ hη k d hk hd ha initial hi
  have hdeg : Tendsto (fun i => (deg i : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp paper.D_top
  filter_upwards [n10SameSitesUniform45 paper.m_top hdeg paper.log_R paper.log_D hk hd ha initial hi,
    asymError paper (by omega : 0 < k) ha hβ hη,
    (smooth_top.comp paper.m_top).eventually (eventually_ge_atTop 4)] with i unif he hR
  intro m u
  refine ⟨unif.1,?_⟩
  intro E power loss Cside C S g direction Ξ F K _ _ _ _ _ _ _ τ I _ _ letters H b N s t₀ loc
    V L _ places _ sample sep ht P R rank cap tol width hw geometry model
  obtain ⟨copies,rep,pa,pr,ph,vol,gap,fee,pack,bw,bd,reg⟩ :=
    unif.2 (K := K) t₀ loc (fun j : ↥places × L => sample j.1.val j.2) hw geometry
      (fun j φ => model j.1.val j.1.property j.2 φ)
  change (4:ℝ) ≤ R at hR
  have herr : Real.sqrt (Fintype.card (ReadIndex H b N s)) * tol ≤
      (2:ℝ)^(-(P*R^(β+η+4))) := by
    refine le_trans ?_ (he _ (sampleEntryCard hw geometry))
    apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    apply neg_le_neg
    have hp : 0 ≤ P := by unfold P precision; positivity
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ R) ht) hp
  refine ⟨copies,rep,pa,pr,ph,vol,gap,fee,pack,bw,bd,herr,?_⟩
  have fixed : ∀ v ∈ places, ∀ j σ, σ ∈ fixedSet K F →
      RegisterModel (Fin H) (Fin rep) H b N s copies (m^11) rank cap cap tol
        ((sample v j).map σ) := by
    intro v hv j σ hσ
    exact reg (⟨v,hv⟩,j) σ ((mem_paired _ _).mpr (Or.inl hσ))
  obtain ⟨Y,hy,hmodel⟩ := choose_models places sample (fun _ _ => fixedSet K F)
    (fun _ _ _ => sep) fixed
  refine ⟨Y,?_⟩
  intro v hv j σ hσ
  obtain ⟨exactModel,entry⟩ := hmodel v hv j σ hσ
  have ht0 : 0 ≤ tol := by unfold tol; positivity
  exact ⟨exactModel,entry,hy v hv j σ hσ,(sliceVector_error _ _ ht0 entry).trans herr⟩
