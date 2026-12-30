import Q484.CrystalFull.ManyArithmeticRegisterShift
open Q484.CrystalFull Q484.Quant Filter
open scoped Classical
set_option maxHeartbeats 8000000
set_option maxRecDepth 16384
set_option synthInstance.maxSize 8192
theorem Q484.CrystalFull.n4ShiftFiberSupply :
open Q484.CrystalFull Q484.Signed.Direct Q484.HeightGrid Q484.Upper Q484.Quant Q484.MovingCompare Q484.General Q484.Compression Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Matrix MvPolynomial Q484.Signed Q484.Readout Q484.CompareFull Q484.JointCrystal Q484.TraceNext Q484.Scales Q484.Corners Q484.TraceFull Q484.ExtensionsFull Filter Asymptotics in
open scoped Classical in
∀ {seq : ℕ → ℕ} {deg : ℕ → ℝ}
    (hm : Tendsto seq atTop atTop) (hdeg : Tendsto deg atTop atTop)
    (hr : (fun i => Real.log (smoothR (seq i))) =o[atTop] (fun i => Real.log (deg i)))
    (hlg : (fun i => Real.log (deg i)) =o[atTop] (fun i => Real.log (seq i : ℝ)))
    {k₁ d : ℕ} (hk : 2 ≤ k₁) (hdim₀ : 0 < d) {Cside C₁ : ℝ}
    (ha₀ : 0 < exponent d k₁) (hsideCost : 0 ≤ Cside) (hC : 0 ≤ C₁) (loss : ℝ) (power : ℕ)
    {heightLoss : ℕ → ℝ} (hloss : ∀ᶠ i in atTop, 1 ≤ heightLoss i)
    (hlog : (fun i => Real.log (heightLoss i)) =o[atTop] (fun i => Real.log (deg i)))
    (t₀ : ℝ) {c z E : ℝ}
    (hc₀ : ((2*(k₁+65):ℕ):ℝ) ≤ c) (hc : 0 < c) (hz : 41 ≤ z)
    (hz₀ : 10*c ≤ z) (hCz : C₁ ≤ z) (hE : 6*z+1 ≤ E),
    ∀ᶠ j₀ in atTop,
    let m := seq j₀
    let ρ := smoothR m
    let P := (m:ℝ)*(deg j₀)^(2*exponent d k₁)
    let W₀ := P*ρ^(max (E+3) t₀)
    let δ := (2:ℝ)^(-2*(W₀*ρ^2))
    let radius := gridY m
    ∀ {F Base S Y I J : Type} [Field F] [NumberField F] [Field Base] [NumberField Base]
      [Algebra Base F] [IsScalarTower ℚ Base F] [Fintype Y] [DecidableEq Y]
      [Nonempty (Fin ⌈(X m)^3⌉₊)] [NeZero (m^k₁)]
      [FiniteDimensional Base F] [IsGalois Base F]
      (S₀ : AddSubgroup ((Fin k₁ → Fin d) → ZMod (m^k₁)))
      {H b N s L h : ℕ} [NeZero L] {V C₀ : Type} [Fintype C₀] [DecidableEq C₀]
      (places : Finset V) [Nonempty ↥places]
      (letters : V → S → Matrix Y Y (MvPolynomial (FinalParam I J C₀) F))
      (models : ∀ z₀ ∈ Set.range (fun σ : F →ₐ[ℚ] ℂ => fun a : Base => σ (algebraMap Base F a)),
      ∃ τ : F →ₐ[ℚ] ℂ, (∀ a : Base, τ (algebraMap Base F a) = z₀ a) ∧
        ∀ v ∈ places, ∀ (x : FinalParam I J C₀ → Fin L) (g : F ≃ₐ[Base] F),
        ∃ (g₀ : (Matrix (Fin d) (Fin d) (ZMod (m^k₁)))ˣ) (direction : (Fin k₁ → Fin d) → ℂ),
        Four (relabelGroup g₀ S₀) (deg j₀) (heightLoss j₀) m direction ∧
        Q484.CompareFull.Split.LocalizedLetters (deg j₀) E (some t₀) power loss Cside C₁
          S₀ g₀ direction (orbitEmbedding τ g).toRingHom Y
          (fun a => (letters v a).map (eval fun i => ((x i).val:F) + (finalJetOffset L i:F))) H b N s)
      (digits : Fin (b*s) × Bool → ℤ → List S)
      (scalar : V → F) (out : V → Matrix (sliceEndpoint H b N s) Y F) (input : V → Matrix Y (sliceEndpoint H b N s) F)
      (w : Fin (b*s) × Bool → ℕ → F) (corr : Fin (b*s) × Bool → Matrix Y Y F)
      (u : Fin (b*s) × Bool → ℕ → ℤ)
      (hu : ∀ t j, j ∈ waveIndices radius → |u t j| ≤ (2 : ℤ)^(waveBit t) * ⌊radius^3/2⌋₊),
    let op : V → Fin (b*s) × Bool → ℕ → Matrix Y Y (MvPolynomial (FinalParam I J C₀) F) := fun v t j => ((digits t (u t j)).map (letters v)).prod
    let poly : V → Fin (b*s) × Bool → Matrix Y Y (MvPolynomial (FinalParam I J C₀) F) := fun v t => (∑ l ∈ waveIndices radius, (C (w t l) : MvPolynomial (FinalParam I J C₀) F) • op v t l) + (corr t).map C
    let actual := fun v (x : SignedSlot I J C₀ → Fin L) => scalar v • sliceMatrix
      (fun z => ((poly v z).map (fun f => rename signedSlot (finalJetTranslate L f))).map (eval fun i => ((x i).val : F))) word
      (((manyWordWeight (x ∘ Sum.inr) (fun _ : Fin (2*h) => (none,0,0))) : F) • out v) (input v)
    ∀ (rank len : ℕ) (δ₀ R B : ℝ)
      (hl : ∀ t z, (digits t z).length ≤ len) (hlen : 1 ≤ len)
      (hrank : (rank:ℝ) ≤ δ₀*Fintype.card Y)
      (hcorr : ∀ (φ : F →ₐ[ℚ] ℂ) t, ((corr t).map φ).rank ≤ rank)
      (hl₀ : (len:ℝ) ≤ ρ) (hp₀ : ((b*s:ℕ):ℝ) ≤ ρ)
      (hx₀ : (Fintype.card Y : ℝ) ≤ 2^W₀) (hh₀ : (H:ℝ) ≤ 2^W₀)
      (hv₀ : ((waveIndices radius).card:ℝ) ≤ 2^W₀) (hr₀ : R ≤ 2^W₀)
      (hR : 0 ≤ R) (hB : 0 ≤ B) (hb₀ : B ≤ 2^W₀)
      (hw : ∀ (φ : F →ₐ[ℚ] ℂ) t j, j ∈ waveIndices radius → ‖φ (w t j)‖ ≤ B)
      (A D T : ℝ) (hA : 0 ≤ A) (hD : 0 ≤ D)
      (ha : ∀ v ∈ places, ∀ (φ : F →ₐ[ℚ] ℂ) t i j, nodeMass φ (L+2*L) (poly v t i j) ≤ T)
      (ht : T + δ ≤ R)
      (hs : ∀ v ∈ places, ∀ (φ : F →ₐ[ℚ] ℂ), ‖φ (scalar v)‖ ≤ A)
      (ho : ∀ v ∈ places, ∀ (φ : F →ₐ[ℚ] ℂ) i j, ‖φ (out v i j)‖ ≤ D)
      (hi : ∀ v ∈ places, ∀ (φ : F →ₐ[ℚ] ℂ) i j, ‖φ (input v i j)‖ ≤ D)
      (houtput : A * ((1 + (L:ℝ)*L^(2*h)) * D) ≤ R) (hinput : D ≤ R),
    ∀ z₀ ∈ Set.range (fun σ : F →ₐ[ℚ] ℂ => fun a : Base => σ (algebraMap Base F a)),
      ∃ τ : F →ₐ[ℚ] ℂ, (∀ a : Base, τ (algebraMap Base F a) = z₀ a) ∧
    (∃ (v : ↥places) (g₀ : (Matrix (Fin d) (Fin d) (ZMod (m^k₁)))ˣ) (direction : (Fin k₁ → Fin d) → ℂ),
      Q484.CompareFull.Split.LocalizedLetters (deg j₀) E (some t₀) power loss Cside C₁
        S₀ g₀ direction (orbitEmbedding τ (AlgEquiv.refl : F ≃ₐ[Base] F)).toRingHom Y
        (fun a => (letters v.val a).map (eval fun i => (finalJetOffset L i:F))) H b N s) ∧
    ∀ (γ : F ≃ₐ[Base] F) (j : ↥places × (SignedSlot I J C₀ → Fin L)),
    ∃ ca ci : ℕ, physicalTileShape m (deg j₀) d k₁ ca ci ∧
      RegisterModel (Fin H) (Fin ci) H b N s ca (m^11)
        ⌊(Fintype.card Y:ℝ)/stationWeight ρ δ₀⌋₊ ((2:ℝ)^((m:ℝ)^12))
        ((2:ℝ)^((m:ℝ)^12)) ((2:ℝ)^(-(P*ρ^t₀)))
        ((actual j.1.val j.2).map (orbitEmbedding τ γ)) := by
  intro seq deg hm hdeg hr hlg k₁ d hk hdim₀ Cside C₁ ha₀ hsideCost hC loss power
    heightLoss hloss hlog t₀ c z E hc₀ hc hz hz₀ hCz hE
  filter_upwards [many_arithmetic_register_shift hm hdeg hr hlg hk hdim₀ ha₀ hsideCost hC
    loss power hloss hlog t₀ hc₀ hc hz hz₀ hCz hE] with j₀ run
  intro m ρ P W₀ δ radius F Base S Y I J _ _ _ _ _ _ _ _ _ _ _ _ S₀ H b N s L h _
    V C₀ _ _ places _ letters models digits scalar out input w corr u hu op poly actual
    rank len δ₀ R B hl hlen hrank hcorr hl₀ hp₀ hx₀ hh₀ hv₀ hr₀ hR hB hb₀ hw A D T hA hD
    ha ht hs ho hi houtput hinput z₀ hz₀'
  obtain ⟨τ, lift, loc⟩ := models z₀ hz₀'
  letI : Algebra Base ℂ := (τ.toRingHom.comp (algebraMap Base F)).toAlgebra
  obtain ⟨offsetNode, reg⟩ := run (Base := Base) (h := h) τ (fun _ => rfl) S₀ places
    letters loc digits scalar out input w corr u hu rank len δ₀ R B hl hlen hrank
    (fun φ => hcorr (φ.restrictScalars ℚ)) hl₀ hp₀ hx₀ hh₀ hv₀ hr₀ hR hB hb₀
    (fun φ => hw (φ.restrictScalars ℚ)) A D T hA hD
    (fun v hv φ => ha v hv (φ.restrictScalars ℚ)) ht
    (fun v hv φ => hs v hv (φ.restrictScalars ℚ))
    (fun v hv φ => ho v hv (φ.restrictScalars ℚ))
    (fun v hv φ => hi v hv (φ.restrictScalars ℚ)) houtput hinput
  refine ⟨τ, lift, offsetNode, ?_⟩
  intro γ j
  let φ : F →ₐ[Base] ℂ := { (orbitEmbedding τ γ).toRingHom with
    commutes' := by
      intro a
      change τ (γ (algebraMap Base F a)) = τ (algebraMap Base F a)
      rw [γ.commutes] }
  exact reg (j.1, j.2, φ)
