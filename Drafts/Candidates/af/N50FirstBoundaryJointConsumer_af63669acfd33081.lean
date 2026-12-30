import Q484.Unnumbered.NormalFirstN6
import Q484.Unnumbered20.BoundaryPaperN6
import N50SamePrecisionAsymRoundPlanar
import N50SameZPlanarExport

namespace Q484.Unnumbered
open Filter Q484.MovingCompare Q484.Scales Q484.ExtensionsFull Q484.Perimeter
open Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper Q484.Criterion Q484.Tensor
open Q484.Spectral Q484.Smooth Q484.Readout Q484.TraceComplex Real Q484.Unnumbered20
open scoped NumberField Classical
set_option maxHeartbeats 24000000 in
set_option maxRecDepth 12000 in
theorem n50FirstBoundaryJointConsumer : open Filter Q484.Unnumbered Q484.MovingCompare Q484.Scales Q484.ExtensionsFull Q484.Perimeter Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Q484.TraceComplex Real Q484.Unnumbered20 MvPolynomial in
open scoped NumberField Classical in
(  ∀ {seq D : ℕ → ℕ} (paper : PaperScale seq D) {k : ℕ} (hk : 0 < k) {a : ℝ} (ha : 0 < a) (C : ℕ) (countBound Kdim : ℝ),
    let K := max Kdim (max 12 (3 * ((⌈max 1 (countBound+2)⌉₊ : ℝ) + 3)))
    ∀ᶠ i in atTop,
    let stage := auxU k (seq i)
    let t := stage^100
    let q := upperQ a (seq i) (D i)

    let digits : ℕ := 2^stage
    let B := (2:ℝ)^((seq i)^C)
    let u := (stage : ℝ)
    ∀ {F I H : Type} [Field F] [NumberField F] [Fintype I] [DecidableEq I] [Fintype H] [DecidableEq H] (A ρ m n N ℓ : ℕ)
    (hs : 0 < m*ℓ) (hu : 40 ≤ (stage : ℝ))
    (targets : Set ImageTarget) (data : ∀ T ∈ targets, InjectivePlacementN6 T)
    (plane : Q484.HeightFull.N6Plane) (complete : Set ImageTarget)
    (extend : ∀ T ∈ complete, ∀ (S : Type) [Fintype S] (q : S → T.Y),
      ∃ U ∈ targets, ∃ p : S → U.Y,
        (∀ i j, U.dist (p i) (p j) = T.dist (q i) (q j)) ∧
        ∀ (D : S → Type) (fin : ∀ i, Fintype (D i)) (V : (∀ i, D i) → ℂ),
          V ≠ 0 → @ImageTarget.cost U S _ p D fin V = @ImageTarget.cost T S _ q D fin V)
    (cat : ∀ T ∈ targets, ∃ _m : MetricSpace T.Y, CompleteSpace T.Y ∧ Nonempty T.Y ∧
      (∀ u v, T.dist u v = dist u v) ∧
      ∀ u v : T.Y, ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∃ w : T.Y, ∀ a : T.Y,
        dist w a ^ 2 ≤ (1-t)*dist u a ^ 2 + t*dist v a ^ 2 - t*(1-t)*dist u v ^ 2) (terminal : n6BoundaryIntegral complete)
    (sizes : PackedWidths A (Fintype.card I) (Fintype.card H) (m*ℓ)
      (Fintype.card (sliceData n m N ℓ)) stage)
    (hwidth : ρ ≤ ⌊(A:ℝ)*Fintype.card I*Fintype.card H*((stage : ℝ)^500)⁻¹⌋₊)
    (hn : 0 < n) (hN : 2^ℓ ≤ N) (hgrid : n * N^m ≤ 2^(stage/2))
    (budget : ℝ) (hC : 1 ≤ budget) (hB : budget + 2 / (2 : ℝ)^digits ≤ B)
    (hd : budget ≤ 2^digits)
    (fw : Q484.Local.complexBallApproximation F)
    (scale radius a₀ : ℝ) (hp : 0 ≤ scale) (hr : 8 ≤ radius)
    (samples : SliceArray n m N ℓ F)
    (G : Ideal (𝓞 F)) (hG : G ≠ ⊥)
    (clear : ∀ i j, IdealClears G (readMatrix samples (i,j))) (heightBound : ℝ)
    (height : ∀ (σ : F →ₐ[ℚ] ℂ) i j, normalizedLogNorm G / Real.log 2 +
      Real.logb 2 (max 1 ‖σ (readMatrix samples (i,j))‖) ≤ heightBound)
    (hH : normalizedLogNorm G / Real.log 2 ≤ heightBound)
    (σ₀ : F →ₐ[ℚ] ℂ) (hne : conjEmbedding σ₀ ≠ σ₀)
    (X : (F →ₐ[ℚ] ℂ) → EuclideanSpace ℂ (ReadIndex n m N ℓ))
    (hx : ∀ σ i j, X σ (i,j) = σ (readMatrix samples (i,j)))
    (Z : EuclideanSpace ℂ (ReadIndex n m N ℓ))
    (hz : ∀ i j, Z (i,j) = stationIdentity i j)
    (approx : ‖X σ₀ - Z‖ ≤ (2 : ℝ) ^ (-(u ^ 400)) * ‖Z‖)
    (reps : Finset (F →ₐ[ℚ] ℂ))
    (hsep : ∀ σ, σ ∈ reps → conjEmbedding σ ∉ reps)
    (hbad : ¬represented reps σ₀)
    (w : ℝ) (hw : w * (Module.finrank ℚ F : ℝ) ≤ 2 * (reps.card : ℝ))
    (traceBudget : Real.logb 2 (Module.finrank ℚ F : ℝ) +
      Real.logb 2 |(NumberField.discr F : ℝ)| / (Module.finrank ℚ F : ℝ) +
      2 * q + t * heightBound ≤ w * (scale / 3))
    (charge : Real.sqrt (Fintype.card (StationStreams (m*ℓ) (Fintype.card (sliceData n m N ℓ)) t)) *
      (t * ((2 : ℝ) ^ (-(u ^ 400)) * ‖Z‖) * (1 + (2 : ℝ) ^ (-(u ^ 400)) * ‖Z‖) ^ t) +
      Fintype.card (F →ₐ[ℚ] ℂ) * (2 : ℝ) ^ (-(q : ℤ)) *
      (Real.sqrt (Fintype.card (StationStreams (m*ℓ) (Fintype.card (sliceData n m N ℓ)) t)) *
        (1 + Real.sqrt (Fintype.card (ReadIndex n m N ℓ)) * (2 : ℝ)^heightBound) ^ t) ≤ a₀)
    (modelCharge : Fintype.card (F →ₐ[ℚ] ℂ) *
      (Real.sqrt (Fintype.card (StationStreams (m*ℓ) (Fintype.card (sliceData n m N ℓ)) t)) *
        ((2:ℝ)^(-scale/2) * t * (1 + (2:ℝ)^heightBound)^t)) ≤ (2:ℝ)^(-(u^390)))
    (imag : F) (himag : imag ^ 2 = -1)
    (model : ∀ σ, represented reps σ →
      RegisterModel H I n m N ℓ A digits ρ B budget
        ((2 : ℝ)^(-scale)) (samples.map σ))
    (hw₁ : (2 : ℝ)^(scale * radius^((0:ℝ) + 0 + 2)) + 2 / (2 : ℝ)^digits ≤ B)
    (hw₂ : (2 : ℝ)^(scale * radius^((0:ℝ) + 0 + 2)) ≤ 2^digits),
    a₀ ≤ (2:ℝ)^(-(u^380)) →
    Fintype.card (F →ₐ[ℚ] ℂ) ≤ 2^(stage^2) → 
    let places : Finset (Ideal (𝓞 F)) := {⊥}
    let L := Unit
    let d := Fintype.card (sliceData n m N ℓ)
    let U := (stage : ℝ)
    let degree := 1 + t * (2 + 2*(m*ℓ))
    let precision := seq i
    let overhead := K * U
    let tol := (2:ℝ)^(-(U^350))
    3 ≤ K → Kdim ≤ K → K ≤ U^3 → 0 ≤ overhead →
    3 * (log (Fintype.card (PairedIndex digits degree (↥places × L × (F →ₐ[ℚ] ℂ)))) / log 2) ≤ overhead →
    log (Fintype.card (ChainEntries (m*ℓ) d t)) / log 2 ≤ Kdim * U^101 →
    ∃ Yfirst : (F →ₐ[ℚ] ℂ) → SliceArray n m N ℓ ℂ,
    (∀ σ a b, Yfirst (conjEmbedding σ) a b = star (Yfirst σ a b)) ∧
    (∀ σ, represented reps σ → RegisterModel H I n m N ℓ A digits ρ B budget 0 (Yfirst σ)) ∧
    let Y := fun (_ : Ideal (𝓞 F)) (_ : L) => Yfirst
    let good := fun (_ : Ideal (𝓞 F)) (_ : L) => represented reps
    let β : ℝ := 0
    let γ : ℝ := 0
    let State := Fin A × (I × H)
    let mass := (Fintype.card (↥places × L × (F →ₐ[ℚ] ℂ)) : ℝ) *
      (Fintype.card (StationPath (m*ℓ) State (State ⊕ Fin ρ)) : ℝ)^t
    let coeffMass := mass * (2 * (2 * (digits : ℝ) + 1))^degree
    let loss := Real.sqrt (Fintype.card (StationStreams (m*ℓ) d t)) *
      (2 * (mass * ((degree : ℝ) * (2 / (2 : ℝ)^digits) * B^degree)))
    precision ≤ digits * degree ∧
    a₀ + (2 : ℝ) ^ (-(u ^ 390)) + (loss +
      Real.sqrt (Fintype.card (StationStreams (m*ℓ) d t)) * (2 * coeffMass / (2 : ℝ)^precision)) ≤ tol ∧
    ∃ (c aux : ℝ), 0 ≤ c ∧ 0 ≤ aux ∧ c ≤ U ∧
    c + aux ≤ ((m*ℓ : ℕ) : ℝ) + log d / log 2 + (U ^ 100)⁻¹ ∧
    1 ≤ ((m*ℓ : ℕ) : ℝ) - 2 * aux ∧
    let base := (t : ℝ) * ∑ i : Fin (m*ℓ+1), edgeExpense (m*ℓ) (stationAbscissa (m*ℓ) U) U c aux i.val
    let M := base + overhead
    let γgeom := (sqrt (1 + 4 * ((U ^ 20)⁻¹)^2) - 1) / 2
    let weight := ∑ j : SharedEdge (m*ℓ) t, (log (Fintype.card (edgeAlphabet d j)) / log 2) * δ (chainPosition (m*ℓ) U '' edgeSupport j)
    0 ≤ M ∧ M ≤ weight - t * γgeom / 2 + K * U ∧
    ∃ len : ℝ, Q484.Perimeter.TreeSpan (chainPosition (m*ℓ) U) Set.univ len ∧ len ≤ 3 ∧
    len * (log (Fintype.card (PairedIndex digits degree (↥places × L × (F →ₐ[ℚ] ℂ)))) / log 2) ≤ overhead ∧
    let T := ↥places × L × (F →ₐ[ℚ] ℂ)
    let σ :=  EntryLabels Unit digits B
    let Endpt := EndIndex (m*ℓ) (Fintype.card (sliceData n m N ℓ))
    ∃ mainBlock : T → (Fin (m*ℓ) → Fin 2) → ℕ → Matrix State State σ,
    ∃ rowFactor : T → (Fin (m*ℓ) → Fin 2) → ℕ → Matrix State (Fin ρ) σ,
    ∃ colFactor : T → (Fin (m*ℓ) → Fin 2) → ℕ → Matrix (Fin ρ) State σ,
    ∃ rightEnd : T → Matrix State Endpt σ,
    ∃ leftEnd : T → Matrix Endpt State σ,
    ∃ z : σ → ℂ,
    (∀ i b, entryMask i = some b → z i = if b then 1 else 0) ∧
    (∀ i, ‖z i‖ + 2 / (2 : ℝ)^digits ≤ B) ∧ (∀ i, ‖z i‖ ≤ 2^digits) ∧
    (∀ (k : T) (j : SliceSlot n m N ℓ), good k.1.val k.2.1 k.2.2 →
      ((leftEnd k).map z * gaugeProduct (fun i =>
        (mainBlock k (sliceWord n m N ℓ j) i).map z +
        (rowFactor k (sliceWord n m N ℓ j) i).map z *
        (colFactor k (sliceWord n m N ℓ j) i).map z) (m*ℓ) * (rightEnd k).map z)
        (sliceOutput n m N ℓ j) (sliceInput n m N ℓ j) = Y k.1.val k.2.1 k.2.2 j.1 j.2) ∧
    (∀ k (z : σ → ℂ), (∀ i x, entryMask i = some x → z i = if x then 1 else 0) →
    ∀ f, targetImages targets f → ∀ (G : OrdinarySystem (ChainSites (m*ℓ))) (a : ℝ),
      ProbeNormal f.cost (chainPosition (m*ℓ) U) G a → 0 < a →
      G.value (siteBasis (m*ℓ) (Fintype.card (sliceData n m N ℓ)) t)
        (chainOutput (fun w i => (mainBlock k w i).map z +
          (rowFactor k w i).map z * (colFactor k w i).map z)
          ((rightEnd k).map z) ((leftEnd k).map z)) ≤
        exp ((t * ∑ i : Fin ((m*ℓ)+1), edgeExpense (m*ℓ) (stationAbscissa (m*ℓ) U) U c aux i.val) *
          log 2 / a)) ∧
    ∃ (lift : Ideal (𝓞 F) → L → F) (G : StationStreams (m*ℓ) d t → ℝ),
    (∀ v ∈ places, ∀ i, ∀ σ ∈ Finset.univ.filter (good v i),
      ‖σ (lift v i)‖ ≤ (2 : ℝ) ^ (scale * radius ^ (β + γ + 2))) ∧
    (∀ j, ∃ n : ℤ, G j = 2 ^ q * (n : ℝ)) ∧
    (∀ rounded, frob ((identityPower (m*ℓ) d t ∘ streamEntries (m*ℓ) d t) - rounded - G) ≤
      a₀ + (2 : ℝ) ^ (-(u ^ 390)) +
      ‖(∑ v ∈ places, ∑ i : L, ∑ σ ∈ Finset.univ.filter (good v i),
        σ (lift v i) • sampleTensorFrob (stationRead (H := n) (m := m) (N := N) (s := ℓ) entryRead) t (fun ab => Y v i σ ab.1 ab.2)) - traceVector rounded‖) ∧
    let test := fun V : SiteTensor (m*ℓ) d t =>
      ∀ f, targetImages targets f → ∀ (Q : OrdinarySystem (ChainSites (m*ℓ))) (a : ℝ),
        ProbeNormal f.cost (chainPosition (m*ℓ) U) Q a → 0 < a →
        Q.value (siteBasis (m*ℓ) d t) V ≤ exp (base * log 2 / a)
    ∃ (digitsRe digitsIm : (↥places × L × (F →ₐ[ℚ] ℂ)) ⊕ σ → Fin (2*digits+1) → ℤ)
      (w : (↥places × L × (F →ₐ[ℚ] ℂ)) → MvPolynomial ((↥places × L × (F →ₐ[ℚ] ℂ)) ⊕ σ) ℤ)
      (entries : (↥places × L × (F →ₐ[ℚ] ℂ)) → SliceSlot n m N ℓ → MvPolynomial ((↥places × L × (F →ₐ[ℚ] ℂ)) ⊕ σ) ℤ),
      ∃ p : PairedIndex digits degree (↥places × L × (F →ₐ[ℚ] ℂ)) → SliceSlot n m N ℓ → Polynomial ℂ, ∃ e : PairedIndex digits degree (↥places × L × (F →ₐ[ℚ] ℂ)) → ℕ,
    ∃ pos : ChainEntries (m*ℓ) (Fintype.card (sliceData n m N ℓ)) t → Fin t → SliceSlot n m N ℓ,
    (∀ x, (networkPower t w entries x).totalDegree ≤ degree) ∧
    (∀ k i, (p k i).natDegree ≤ e k) ∧
    (∀ k : Fin (2*digits*degree+1) × (↥places × L × (F →ₐ[ℚ] ℂ)), ∀ j, (p (.inl k) j).eval 0 =
      radixEval digits (fun i => gaussianDigit digits (digitsRe i) (digitsIm i)) (radixNode k.1) (entries k.2 j)) ∧
    (∀ k : Fin (2*digits*degree+1) × (↥places × L × (F →ₐ[ℚ] ℂ)), ∀ j, (p (.inr k) j).eval 0 =
      star (radixEval digits (fun i => gaussianDigit digits (digitsRe i) (digitsIm i)) (radixNode k.1) (entries k.2 j))) ∧
    (∀ k, ∀ z : ℂ, z ≠ 0 →
      test (fun j => ∏ i, (p k (pos ((groupLegs (m*ℓ) (Fintype.card (sliceData n m N ℓ)) t).symm j) i)).eval z)) ∧
    (∀ j : StationStreams (m*ℓ) (Fintype.card (sliceData n m N ℓ)) t,
      let Q := shiftedNetwork (networkPower t w entries
        (pos (streamEntries (m*ℓ) d t j))) degree digits
        (fun i => gaussianDigit digits (digitsRe i) (digitsIm i))
      (∑ i ∈ Q.support, ‖Q.coeff i‖) ≤ mass * (2 * (2 * (digits : ℝ) + 1))^degree) ∧
    ‖(∑ v ∈ places, ∑ i : L,
      ∑ τ ∈ Finset.univ.filter (good v i),
        τ (lift v i) • sampleTensorFrob (stationRead (H := n) (m := m) (N := N) (s := ℓ) entryRead) t (fun ab => Y v i τ ab.1 ab.2)) -
      traceVector (fun j =>
        let w := radixEval digits (fun i => gaussianDigit digits (digitsRe i) (digitsIm i)) 2
          (networkPower t w entries (pos (streamEntries (m*ℓ) d t j)))
        (w + star w).re)‖ ≤
      Real.sqrt (Fintype.card (StationStreams (m*ℓ) (Fintype.card (sliceData n m N ℓ)) t)) *
        (2 * (mass * ((degree : ℝ) * (2 / (2 : ℝ)^digits) * B^degree))) ∧
    let trunc := fun j : ChainEntries (m*ℓ) d t =>
      (pairedTruncation degree digits precision (fun i => gaussianDigit digits (digitsRe i) (digitsIm i))
        (networkPower t w entries (pos j))).re
    (∀ j, ∃ n : ℤ, trunc j = (n : ℝ) / 2 ^ precision) ∧
    ‖(∑ v ∈ places, ∑ i : L, ∑ τ ∈ Finset.univ.filter (good v i), τ (lift v i) • sampleTensorFrob (stationRead (H := n) (m := m) (N := N) (s := ℓ) entryRead) t (fun ab => Y v i τ ab.1 ab.2)) - traceVector (trunc ∘ streamEntries (m*ℓ) d t)‖ ≤
      loss + Real.sqrt (Fintype.card (StationStreams (m*ℓ) d t)) *
        (2 * coeffMass / (2 : ℝ)^precision) ∧
    frob ((identityPower (m*ℓ) d t ∘ streamEntries (m*ℓ) d t) - (trunc ∘ streamEntries (m*ℓ) d t) - G) ≤ tol ∧
    let Z := trunc ∘ (groupLegs (m*ℓ) d t).symm
    (∀ f, targetImages targets f → f.cost (ChainSites (m*ℓ)) (chainPosition (m*ℓ) U)
      (siteBasis (m*ℓ) d t) (fun i => (Z i : ℂ)) ≤ M) ∧
    (∀ T ∈ targets, ∀ a : ℝ, 0 < a → ∀ y : ChainSites (m*ℓ) → T.Y,
      (∀ i j, a * T.dist (y i) (y j) ≤
        cartesianLength (chainPosition (m*ℓ) U i) (chainPosition (m*ℓ) U j)) →
      a * T.cost (ChainSites (m*ℓ)) y (siteBasis (m*ℓ) d t)
        (fun i => (Z i : ℂ)) ≤ M)) := by
  intro seq D paper k hk a ha C countBound Kdim K
  filter_upwards [n50SamePrecisionAsymRoundPlanar n50SameZPlanarExport paper hk ha C countBound Kdim] with i source
  intro stage t q digits B u F I H fF nf fI dI fH dH A ρ m n N ℓ hs hu targets data plane complete extend cat terminal
    sizes hwidth hn hN hgrid budget hC hB hd fw scale radius a₀ hp hr samples G hG clear heightBound
    height hH σ₀ hne X hx Z hz approx reps hsep hbad w hw traceBudget charge modelCharge imag himag model hw₁ hw₂ ha₀ hterms
    places L d U degree precision overhead tol hl hdim hkU ho price hsize
  obtain ⟨ord, ext, flux⟩ := boundary_inputsN6 targets data plane complete extend cat terminal
  obtain ⟨Y,hy,exactModel,traceResult⟩ := normalFirstN6 fw q t scale radius u a₀ hp hr
    samples G hG clear heightBound height hH σ₀ hne X hx Z hz approx reps hsep hbad w hw
    traceBudget charge modelCharge imag himag model
  letI : Nonempty (↥places × Unit × (F →ₐ[ℚ] ℂ)) := ⟨⟨⟨⊥, by simp [places]⟩,(),σ₀⟩⟩
  have hcount : Fintype.card (↥places × Unit × (F →ₐ[ℚ] ℂ)) ≤ 2^(stage^2) := by
    simpa [places,Fintype.card_prod] using hterms
  refine ⟨Y, hy, exactModel, ?_⟩
  exact source (F:=F) (L:=Unit) (I:=I) (H:=H) A ρ m n N ℓ hs hu targets ord ext flux
    sizes hwidth hn hN hgrid budget hC hB hd (fun _ _ => represented reps) places (fun _ _ => Y)
    (fun _ _ _ => represented_stable reps) (fun _ _ => hy) (fun _ _ _ => exactModel)
    scale radius 0 0 hw₁ hw₂ a₀ ha₀ hcount hl hdim hkU ho price hsize traceResult
end Q484.Unnumbered
