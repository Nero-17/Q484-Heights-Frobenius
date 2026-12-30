import Q484.SignedFull.SplitLocalized
import Q484.HeightFull.ChosenWaveSize
import Q484.CrystalFull.ManyArithmeticRegisterGrid
import Q484.JointCrystal.ManyArithmeticSample
import Q484.HeightFull.ChosenRankedWave
open Q484.JointCrystal Q484.CrystalFull Q484.HeightGrid Q484.Upper Q484.Quant Q484.MovingCompare Q484.General Q484.Compression Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Matrix MvPolynomial Q484.Signed Q484.Readout Q484.CompareFull Q484.TraceNext Q484.Scales Q484.Corners Q484.TraceFull Q484.ExtensionsFull Filter Asymptotics NumberField IsDedekindDomain Real Q484.SingleCrystal Q484.Crystal Q484
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 18000000
set_option maxRecDepth 16384
theorem Q484.JointCrystal.n10DoubleInitialStation57 :
    ∀ {m₀ D₀ : ℕ → ℕ} (scale : PaperScale m₀ D₀) {k d : ℕ} (hk : 2 ≤ k) (hd : 0 < d) (ha : 0 < exponent d k)
    {Cside C₁ : ℝ} (hsideCost : 0 ≤ Cside) (hC : 0 ≤ C₁) (loss : ℝ) (power : ℕ)
    {heightLoss : ℕ → ℝ} (hloss : ∀ᶠ i in atTop, 1 ≤ heightLoss i)
    (hlog : (fun i => Real.log (heightLoss i)) =o[atTop] (fun i => Real.log (D₀ i:ℝ)))
    (t₀ : ℝ) {c z Egrid : ℝ}
    (hc₀ : ((2*(k+65):ℕ):ℝ) ≤ c) (hc : 0 < c) (hz : 41 ≤ z)
    (hz₀ : 10*c ≤ z) (hCz : C₁ ≤ z) (hE : 6*z+1 ≤ Egrid)
    (gridExp a l e : ℕ) (S : Type) [Fintype S] [DecidableEq S],
    ∀ᶠ n in atTop, let m := m₀ n; let U := auxU k m; let r := m^11
    let budget := (2:ℝ)^(-((U:ℝ)^390))
    ∀ {Γ : Type} {K F : Type}
      [Field F] [NumberField F] [Field K] [NumberField K] [Algebra K F] [FiniteDimensional K F] [Algebra K ℂ] [IsScalarTower ℚ K F]
      
      (ii : K) (hi : ii^2 = -1) [DecidablePred (pairedProlongation (F := F) K)]
      (p : ℕ) [Fact p.Prime] [(Ideal.span {(p : ℤ)}).IsMaximal]
      (place : Ideal (RingOfIntegers K)) [place.IsMaximal] [place.LiesOver (Ideal.span {(p : ℤ)})]
      (N t h n₁ m₁ N₁ ℓ : ℕ),
    let bits := m₁*ℓ
    let width := Fintype.card (sliceData n₁ m₁ N₁ ℓ)
    let Rows := sliceWords m₁ ℓ × sliceEndpoint n₁ m₁ N₁ ℓ
    let Cols := sliceEndpoint n₁ m₁ N₁ ℓ

    ∀
      (hK : Module.finrank ℚ K ≤ m ^ a) (hN : N ≤ m ^ l) (hF : Module.finrank K F ≤ N ^ e)
      (ht : t ≤ U^100) (hgrid : t*((0+1)*h)+1 ≤ m^gridExp),
    let V := Ideal (RingOfIntegers F)
    let G := S → Fin (t*((0+1)*h)+1)
    let places := primesOverFinset place (RingOfIntegers F)
    ∀ [Nonempty ↥places] {Ξ I : Type} [Fintype I] [DecidableEq I]
      [Nonempty (Fin ⌈(X m)^3⌉₊)] [NeZero (m^k)] [IsGalois K F]
      {C₀ : Type} [Fintype C₀] [DecidableEq C₀],
    let deg := fun i => (D₀ i : ℝ)
    let lengthGrid := t*((0+1)*h)+1
    let ρ := smoothR m
    let P := (m:ℝ)*(deg n)^(2*exponent d k)
    let W₀ := P*ρ^(max (Egrid+3) t₀)
    let δ := (2:ℝ)^(-2*(W₀*ρ^2))
    let radius := gridY m
    ∀ (emb : F →ₐ[ℚ] ℂ) (hemb : ∀ a : K, emb (algebraMap K F a) = algebraMap K ℂ a)
      (S₀ : AddSubgroup ((Fin k → Fin d) → ZMod (m^k)))
      (slot : Option (Letter C₀) → S)
      (letters : V → Ξ → Matrix I I (MvPolynomial S F))
      (models : ∀ v ∈ places, ∀ (x : S → Fin lengthGrid) (g : F ≃ₐ[K] F),
        ∃ (g₀ : (Matrix (Fin d) (Fin d) (ZMod (m^k)))ˣ) (direction : (Fin k → Fin d) → ℂ),
        Four (relabelGroup g₀ S₀) (deg n) (heightLoss n) m direction ∧
        Q484.CompareFull.Split.LocalizedLetters (deg n) Egrid (some t₀) power loss Cside C₁
          S₀ g₀ direction (orbitEmbedding emb g).toRingHom I
          (fun a => (letters v a).map (eval fun i => ((x i).val:F))) n₁ m₁ N₁ ℓ)
      (digits : Fin (m₁*ℓ) × Bool → ℤ → List Ξ)
      (scalar : V → F) (out : V → Matrix (sliceEndpoint n₁ m₁ N₁ ℓ) I F) (input : V → Matrix I (sliceEndpoint n₁ m₁ N₁ ℓ) F)
      (w : Fin (m₁*ℓ) × Bool → ℕ → F) (corr : Fin (m₁*ℓ) × Bool → Matrix I I F)
      (u : Fin (m₁*ℓ) × Bool → ℕ → ℤ)
      (huDigits : ∀ t j, j ∈ waveIndices radius → |u t j| ≤ (2 : ℤ)^(waveBit t) * ⌊radius^3/2⌋₊),
    let op : V → Fin (m₁*ℓ) × Bool → ℕ → Matrix I I (MvPolynomial S F) := fun v t j => ((digits t (u t j)).map (letters v)).prod
    let poly : V → Fin (m₁*ℓ) × Bool → Matrix I I (MvPolynomial S F) := fun v t => (∑ l ∈ waveIndices radius, (C (w t l) : MvPolynomial S F) • op v t l) + (corr t).map C
    let actual := fun v (x : S → Fin lengthGrid) => scalar v • sliceMatrix
      (fun z => (poly v z).map (eval fun i => ((x i).val : F))) word
      (((manyWordWeight (x ∘ slot) (fun _ : Fin (2*h) => (none,0,0))) : F) • out v) (input v)
    ∀ (rank len : ℕ) (R B : ℝ)
      (hl : ∀ t z, (digits t z).length ≤ len) (hlen : 1 ≤ len)
      (hrank : (rank:ℝ) ≤ (2*(gridZ m)⁻¹)*(Fintype.card I:ℝ))
      (hcorr : ∀ (φ : F →ₐ[K] ℂ) t, ((corr t).map φ).rank ≤ rank)
      (hl₀ : (len:ℝ) ≤ ρ) (hp₀ : ((m₁*ℓ:ℕ):ℝ) ≤ ρ)
      (hx₀ : (Fintype.card I : ℝ) ≤ 2^W₀) (hh₀ : (n₁:ℝ) ≤ 2^W₀)
      (hv₀ : ((waveIndices radius).card:ℝ) ≤ 2^W₀) (hr₀ : R ≤ 2^W₀)
      (hR : 0 ≤ R) (hB : 0 ≤ B) (hb₀ : B ≤ 2^W₀)
      (hw : ∀ (φ : F →ₐ[K] ℂ) t j, j ∈ waveIndices radius → ‖φ (w t j)‖ ≤ B)
      (A D T : ℝ) (hA : 0 ≤ A) (hD : 0 ≤ D)
      (haMass : ∀ v ∈ places, ∀ (φ : F →ₐ[K] ℂ) t i j, nodeMass (φ.restrictScalars ℚ) lengthGrid (poly v t i j) ≤ T)
      (htMass : T + δ ≤ R)
      (hsScalar : ∀ v ∈ places, ∀ (φ : F →ₐ[K] ℂ), ‖φ (scalar v)‖ ≤ A)
      (ho : ∀ v ∈ places, ∀ (φ : F →ₐ[K] ℂ) i j, ‖φ (out v i j)‖ ≤ D)
      (hiInput : ∀ v ∈ places, ∀ (φ : F →ₐ[K] ℂ) i j, ‖φ (input v i j)‖ ≤ D)
      (houtput : A * ((1 + (lengthGrid:ℝ)*lengthGrid^(2*h)) * D) ≤ R) (hinput : D ≤ R),
    let Z := actual
    let read := fun a : Rows => fun b : Cols =>
      (ContinuousLinearMap.proj b : (Cols → ℂ) →L[ℂ] ℂ).comp
        (ContinuousLinearMap.proj a : (Rows → Cols → ℂ) →L[ℂ] (Cols → ℂ))
    let samples := fun v i (φ : F →ₐ[ℚ] ℂ) a b => φ (Z v i a b)
    let L := ↥places × G × (F →ₐ[K] ℂ)
    let J := (Fin t → Rows) × (Fin t → Cols)
    let Y := fun lift : V → G → F => ∑ v ∈ places, ∑ i, ∑ τ ∈ Finset.univ.filter (pairedProlongation (F := F) K),
      τ (lift v i) • sampleTensorFrob read t (samples v i τ)
    ∃ (hs : 0 < bits) (hsU : (bits:ℝ) ≤ U),
    ∀ (planar : PlanarInput Γ) (hu : 40 ≤ (U:ℝ))
      (E br cr : ℝ) (hp : (m:ℝ) ≤ P) (he : 0 ≤ E) (hτ : E+3 ≤ t₀)
      (hcost : br+cr+2 ≤ E) (hprice : P*smoothR m^(br+cr+2) ≤ (m:ℝ)^12),
    let price := (2:ℝ)^(P*smoothR m^(br+cr+2))
    ∀ (size : ∀ j : L, ∀ a b, ‖j.2.2 (Z j.1.val j.2.1 a b)‖ ≤ (2:ℝ)^(P*smoothR m^E)),
    let family := planar.stations hs hu hsU
    let legs := (sliceEntries n₁ m₁ N₁ ℓ t).trans (groupLegs bits width t)
    let system := imageSystem family.chain width t
    let value := fun z : J → ℝ => ⨆ b, family.scale * (log ((system b).value (siteBasis bits width t)
      (fun j => (z (legs.symm j) : ℂ))) / log 2)

    ∃ c aux : ℝ, 0 ≤ c ∧ 0 ≤ aux ∧
      c + aux ≤ (bits:ℝ) + log width / log 2 + ((U:ℝ)^100)⁻¹ ∧ 1 ≤ (bits:ℝ) - 2*aux ∧
      let base := (t:ℝ) * ∑ i : Fin (bits+1), edgeExpense bits (stationAbscissa bits (U:ℝ)) (U:ℝ) c aux i.val
      0 ≤ base ∧ ∀ (lift : V → G → F), (∀ j : L, ‖j.2.2 (lift j.1.val j.2.1)‖ ≤ price) →
      ∃ (support : J → Finset ℤ) (coeff : J → ℤ → ℤ),
        let rounded := fun j => dyadicTrunc (support j) (coeff j) m
        ‖Y lift - traceVector rounded‖ ≤
          budget ∧
        Nonempty (ModelData J rounded (value rounded) base ((U:ℝ)^2)) := by
  intro m₀ D₀ scale k d hk hd ha Cside C₁ hsideCost hC loss power heightLoss hloss hlog t₀ c z Egrid hc₀ hc hz hz₀ hCz hE gridExp a l e S _ _
  have hdeg : Tendsto (fun i => (D₀ i : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp scale.D_top
  filter_upwards [many_arithmetic_register_grid scale.m_top hdeg scale.log_R scale.log_D hk hd ha hsideCost hC loss power hloss hlog t₀ hc₀ hc hz hz₀ hCz hE,
    many_arithmetic_sample scale hk hd ha (fun i => 2*(gridZ (m₀ i))⁻¹) (Q484.MovingCompare.doubleInitialGrid scale.m_top k) gridExp a l e S,
    chosenWaveSize scale hk hd] with n run solve dims
  intro m U r budget Γ K F _ _ _ _ _ _ _ _ ii hi _ p _ _ place _ _ N t h n₁ m₁ N₁ ℓ
    bits width Rows Cols hK hN hF ht hgrid V G places _ Ξ I _ _ _ _ _ C₀ _ _
    deg lengthGrid ρ P W₀ δ radius emb hemb S₀ slot letters models digits scalar out input w corr u huDigits
    op poly actual rank len R B hl hlen hrank hcorr hl₀ hp₀ hx₀ hh₀ hv₀ hr₀ hR hB hb₀ hw A D T hA hD haMass htMass hsScalar ho hiInput houtput hinput
    Z read samples L J Y
  letI : NeZero lengthGrid := ⟨Nat.succ_ne_zero _⟩
  obtain ⟨⟨v,g₀,direction,loc⟩,reg⟩ := run (Base := K) (h := h) (L := lengthGrid) emb hemb S₀ places slot letters models digits scalar out input w corr u huDigits rank len (2*(gridZ m)⁻¹) R B hl hlen hrank hcorr hl₀ hp₀ hx₀ hh₀ hv₀ hr₀ hR hB hb₀ hw A D T hA hD haMass htMass hsScalar ho hiInput houtput hinput
  have siteGeometry : 0 < bits ∧ 0 < width ∧ (bits:ℝ) + logb 2 width ≤ (U:ℝ)/2 := by
    refine loc (fun _ _ _ _ H b N s =>
      0 < b*s ∧ 0 < Fintype.card (sliceData H b N s) ∧
      ((b*s:ℕ):ℝ) + logb 2 (Fintype.card (sliceData H b N s)) ≤ (U:ℝ)/2) ?_
    intro _ α _ _ _ _ _ _ β _ B₁ _ _ _ hN' hβ ss _ _ P₁ F₁ _ _ _ _ κ letters' Z' hi'
      shift reg' M₀ D' hDM h' hem hdir hM hD' e' L' hL qG hqG
    intros
    obtain ⟨_,_,_,hs₀,_,hne,hgeom⟩ := dims S₀ qG hi' hqG
    exact ⟨hs₀,Fintype.card_pos_iff.mpr hne,hgeom⟩
  obtain ⟨hs,hwidth,geometry⟩ := siteGeometry
  have hwidthReal : (1 : ℝ) ≤ (width : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hwidth)
  have hlogWidth : 0 ≤ logb 2 (width : ℝ) := Real.logb_nonneg (by norm_num) hwidthReal
  have hsU : (bits : ℝ) ≤ (U : ℝ) :=
    (le_add_of_nonneg_right hlogWidth).trans (geometry.trans (half_le_self (by positivity)))
  have hbits : bits ≤ U := by exact_mod_cast hsU
  refine ⟨hs,hsU,?_⟩
  intro planar hu E br cr hp he hτ hcost hprice price size
  exact solve ii hi p place N t h n₁ m₁ N₁ ℓ hK hN hF hbits ht hgrid geometry Z planar hs hu hsU hwidth P E t₀ br cr hp he hτ hcost hprice size loc reg
