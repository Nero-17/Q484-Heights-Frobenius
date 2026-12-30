import Q484.Unnumbered20.NormalRegister
import Q484.Unnumbered20.NormalStationTree
import Q484.Unnumbered20.SharedSaving
import Q484.Unnumbered20.CommonPhysical
import Q484.ExtensionsFull.Round
import Q484.TraceFull.Conclusion
import Q484.Unnumbered.AppBPlanarPriceN7
import Q484.ExtensionsFull.Dimensions
import Q484.Quant.DiscWidth
import Q484.TraceFull.AsymRound
import Q484.MovingCompare.CostProfile
import Q484.Unnumbered20.BoundaryPaperN6
import Q484.Unnumbered20.NormalSecondN6

namespace Q484.Unnumbered20
open Q484.Perimeter NumberField Q484.Division Filter Q484.Scales Q484.MovingCompare Q484.Unnumbered20 Q484.ExtensionsFull Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout MvPolynomial Real
open scoped NumberField Classical

set_option maxHeartbeats 24000000 in
set_option maxRecDepth 12000 in
theorem n50SecondBoundarySameY : ((((∀ {F L : Type} [Field F] [NumberField F] [Fintype L] {I H : Type} [Fintype I] [DecidableEq I] [Fintype H] [DecidableEq H]
    {A ρ r t digits m n N ℓ : ℕ} {B : ℝ} (hrepeat : 0 < r) {U : ℝ}
    (hs : 0 < m*ℓ) (hu : 40 ≤ U) (hsU : ((m*ℓ : ℕ) : ℝ) ≤ U)
    (targets : Set ImageTarget) (ord : ∀ T ∈ targets, T.ordinary)
    (ext : ∀ T ∈ targets, T.kirszbraun) (terminal : fixedTerminalFlux targets)
    (c aux : ℝ)
    (hc : c ≤ U) (hc₀ : 0 ≤ c) (haux₀ : 0 ≤ aux)
    (hcard : (Fintype.card (Fin r × I) : ℝ) ≤ exp (c * log 2))
    (haux : (Fintype.card (Fin (packingBound A r (m*ℓ)) × H) : ℝ) ≤ exp (aux * log 2))
    (hrank : (ρ : ℝ) ≤ (Fintype.card (Fin r × I) : ℝ) *
      Fintype.card (Fin (packingBound A r (m*ℓ)) × H) * (U ^ 500)⁻¹)
    (budget : ℝ) (hC : 1 ≤ budget) (hB : budget + 2 / (2 : ℝ)^digits ≤ B)
    (hd : budget ≤ 2^digits)
    (good : Ideal (𝓞 F) → L → (F →ₐ[ℚ] ℂ) → Prop)
    (places : Finset (Ideal (𝓞 F))) [Nonempty (↥places × L × (F →ₐ[ℚ] ℂ))]
    (Y : Ideal (𝓞 F) → L → (F →ₐ[ℚ] ℂ) → SliceArray n m N ℓ ℂ)
    (stable : ∀ v ∈ places, ∀ i τ, good v i τ → good v i (conjEmbedding τ))
    (hy : ∀ v i τ a b, Y v i (conjEmbedding τ) a b = star (Y v i τ a b))
    (model : ∀ v ∈ places, ∀ i τ, good v i τ →
      RegisterModel H I n m N ℓ A digits ρ B budget 0 (Y v i τ))
    (scale radius β γ : ℝ)
    (hw : (2 : ℝ)^(scale * radius^(β + γ + 2)) + 2 / (2 : ℝ)^digits ≤ B)
    (hw' : (2 : ℝ)^(scale * radius^(β + γ + 2)) ≤ 2^digits)
    (precision q : ℕ) (overhead K tol Dhalf a₀ u : ℝ) (ho₀ : 0 ≤ overhead)
    (hdim0 : 0 < Fintype.card (sliceData n m N ℓ)) (hprecisionPos : 0 < (precision : ℝ)) (hq : 0 < q)
    (hdim : c + aux ≤ ((m*ℓ : ℕ) : ℝ) + log (Fintype.card (sliceData n m N ℓ)) / log 2 + (U ^ 100)⁻¹)
    (hgap : 1 ≤ ((m*ℓ : ℕ) : ℝ) - 2 * aux)
    (hk : K ≤ U^3) (hl : 3 ≤ K) (ht : U^100 ≤ (t : ℝ))
    (hsize : log (Fintype.card (ChainEntries (m*ℓ) (Fintype.card (sliceData n m N ℓ)) t)) /
      log 2 ≤ K * U^101)
    (hD : 0 < Dhalf) (hq' : precision * Dhalf ≤ q)
    (hsmall : ((3 / log 2) * tol + Dhalf⁻¹) * U^101 ≤ 1)
    (hover : overhead ≤ K * U),
    let State := Fin A × (I × H)
    let d := Fintype.card (sliceData n m N ℓ)
    let degree := 1 + t * (2 + 2*(m*ℓ))
    let mass := (Fintype.card (↥places × L × (F →ₐ[ℚ] ℂ)) : ℝ) *
      (Fintype.card (StationPath (m*ℓ) State (State ⊕ Fin ρ)) : ℝ)^t
    let coeffMass := mass * (2 * (2 * (digits : ℝ) + 1))^degree
    let loss := Real.sqrt (Fintype.card (StationStreams (m*ℓ) d t)) *
      (2 * (mass * ((degree : ℝ) * (2 / (2 : ℝ)^digits) * B^degree)))
    precision ≤ digits * degree →
    3 * (log (Fintype.card (PairedIndex digits degree (↥places × L × (F →ₐ[ℚ] ℂ)))) / log 2) ≤ overhead →
    a₀ + (2 : ℝ) ^ (-(u ^ 390)) + (loss +
      Real.sqrt (Fintype.card (StationStreams (m*ℓ) d t)) * (2 * coeffMass / (2 : ℝ)^precision)) ≤ tol →
    TraceConclusion q t places scale radius β γ u a₀ good
      (stationRead (H := n) (m := m) (N := N) (s := ℓ) entryRead)
      (fun v i τ ab => Y v i τ ab.1 ab.2) (identityPower (m*ℓ) d t ∘ streamEntries (m*ℓ) d t) →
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
        (fun i => (Z i : ℂ)) ≤ M))) →
  ∀ {seq D : ℕ → ℕ} (paper : PaperScale seq D) {k : ℕ} (hk : 0 < k) {a : ℝ} (ha : 0 < a) (C : ℕ) (countBound Kdim : ℝ),
    let K := max Kdim (max 12 (3 * ((⌈max 1 (countBound+2)⌉₊ : ℝ) + 3)))
    ∀ᶠ i in atTop,
    let stage := auxU k (seq i)
    let t := stage^100
    let q := upperQ a (seq i) (D i)

    let digits : ℕ := 2^stage
    let B := (2:ℝ)^((seq i)^C)
    let u := (stage : ℝ)
    ∀ {F L I H : Type} [Field F] [NumberField F] [Fintype L] [Fintype I] [DecidableEq I] [Fintype H] [DecidableEq H] (A ρ m n N ℓ : ℕ)
    (hs : 0 < m*ℓ) (hu : 40 ≤ (stage : ℝ))
    (targets : Set ImageTarget) (ord : ∀ T ∈ targets, T.ordinary)
    (ext : ∀ T ∈ targets, T.kirszbraun) (terminal : fixedTerminalFlux targets)
    (sizes : PackedWidths A (Fintype.card I) (Fintype.card H) (m*ℓ)
      (Fintype.card (sliceData n m N ℓ)) stage)
    (hwidth : ρ ≤ ⌊(A:ℝ)*Fintype.card I*Fintype.card H*((stage : ℝ)^500)⁻¹⌋₊)
    (hn : 0 < n) (hN : 2^ℓ ≤ N) (hgrid : n * N^m ≤ 2^(stage/2))
    (budget : ℝ) (hC : 1 ≤ budget) (hB : budget + 2 / (2 : ℝ)^digits ≤ B)
    (hd : budget ≤ 2^digits)
    (good : Ideal (𝓞 F) → L → (F →ₐ[ℚ] ℂ) → Prop)
    (places : Finset (Ideal (𝓞 F))) [Nonempty (↥places × L × (F →ₐ[ℚ] ℂ))]
    (Y : Ideal (𝓞 F) → L → (F →ₐ[ℚ] ℂ) → SliceArray n m N ℓ ℂ)
    (stable : ∀ v ∈ places, ∀ i τ, good v i τ → good v i (conjEmbedding τ))
    (hy : ∀ v i τ a b, Y v i (conjEmbedding τ) a b = star (Y v i τ a b))
    (model : ∀ v ∈ places, ∀ i τ, good v i τ →
      RegisterModel H I n m N ℓ A digits ρ B budget 0 (Y v i τ))
    (scale radius β γ : ℝ)
    (hw : (2 : ℝ)^(scale * radius^(β + γ + 2)) + 2 / (2 : ℝ)^digits ≤ B)
    (hw' : (2 : ℝ)^(scale * radius^(β + γ + 2)) ≤ 2^digits)
    (a₀ : ℝ), a₀ ≤ (2:ℝ)^(-(u^380)) →
    Fintype.card (↥places × L × (F →ₐ[ℚ] ℂ)) ≤ 2^(stage^2) →
    let d := Fintype.card (sliceData n m N ℓ)
    let U := (stage : ℝ)
    let degree := 1 + t * (2 + 2*(m*ℓ))
    let precision := seq i
    let overhead := K * U
    let tol := (2:ℝ)^(-(U^350))
    3 ≤ K → Kdim ≤ K → K ≤ U^3 → 0 ≤ overhead →
    3 * (log (Fintype.card (PairedIndex digits degree (↥places × L × (F →ₐ[ℚ] ℂ)))) / log 2) ≤ overhead →
    log (Fintype.card (ChainEntries (m*ℓ) d t)) / log 2 ≤ Kdim * U^101 →
    TraceConclusion q t places scale radius β γ u a₀ good
      (stationRead (H := n) (m := m) (N := N) (s := ℓ) entryRead)
      (fun v i τ ab => Y v i τ ab.1 ab.2) (identityPower (m*ℓ) d t ∘ streamEntries (m*ℓ) d t) →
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
        (fun i => (Z i : ℂ)) ≤ M)) →
  (∀ {F L : Type} [Field F] [NumberField F] [Fintype L] {I H : Type} [Fintype I] [DecidableEq I] [Fintype H] [DecidableEq H]
    {A ρ r t digits m n N ℓ : ℕ} {B : ℝ} (hrepeat : 0 < r) {U : ℝ}
    (hs : 0 < m*ℓ) (hu : 40 ≤ U) (hsU : ((m*ℓ : ℕ) : ℝ) ≤ U)
    (targets : Set ImageTarget) (ord : ∀ T ∈ targets, T.ordinary)
    (ext : ∀ T ∈ targets, T.kirszbraun) (terminal : fixedTerminalFlux targets)
    (c aux : ℝ)
    (hc : c ≤ U) (hc₀ : 0 ≤ c) (haux₀ : 0 ≤ aux)
    (hcard : (Fintype.card (Fin r × I) : ℝ) ≤ exp (c * log 2))
    (haux : (Fintype.card (Fin (packingBound A r (m*ℓ)) × H) : ℝ) ≤ exp (aux * log 2))
    (hrank : (ρ : ℝ) ≤ (Fintype.card (Fin r × I) : ℝ) *
      Fintype.card (Fin (packingBound A r (m*ℓ)) × H) * (U ^ 500)⁻¹)
    (budget : ℝ) (hC : 1 ≤ budget) (hB : budget + 2 / (2 : ℝ)^digits ≤ B)
    (hd : budget ≤ 2^digits)
    (good : Ideal (𝓞 F) → L → (F →ₐ[ℚ] ℂ) → Prop)
    (places : Finset (Ideal (𝓞 F))) [Nonempty (↥places × L × (F →ₐ[ℚ] ℂ))]
    (Y : Ideal (𝓞 F) → L → (F →ₐ[ℚ] ℂ) → SliceArray n m N ℓ ℂ)
    (stable : ∀ v ∈ places, ∀ i τ, good v i τ → good v i (conjEmbedding τ))
    (hy : ∀ v i τ a b, Y v i (conjEmbedding τ) a b = star (Y v i τ a b))
    (model : ∀ v ∈ places, ∀ i τ, good v i τ →
      RegisterModel H I n m N ℓ A digits ρ B budget 0 (Y v i τ))
    (scale radius β γ : ℝ)
    (hw : (2 : ℝ)^(scale * radius^(β + γ + 2)) + 2 / (2 : ℝ)^digits ≤ B)
    (hw' : (2 : ℝ)^(scale * radius^(β + γ + 2)) ≤ 2^digits)
    (precision q : ℕ) (overhead K tol Dhalf a₀ u : ℝ) (ho₀ : 0 ≤ overhead)
    (hdim0 : 0 < Fintype.card (sliceData n m N ℓ)) (hprecisionPos : 0 < (precision : ℝ)) (hq : 0 < q)
    (hdim : c + aux ≤ ((m*ℓ : ℕ) : ℝ) + log (Fintype.card (sliceData n m N ℓ)) / log 2 + (U ^ 100)⁻¹)
    (hgap : 1 ≤ ((m*ℓ : ℕ) : ℝ) - 2 * aux)
    (hk : K ≤ U^3) (hl : 3 ≤ K) (ht : U^100 ≤ (t : ℝ))
    (hsize : log (Fintype.card (ChainEntries (m*ℓ) (Fintype.card (sliceData n m N ℓ)) t)) /
      log 2 ≤ K * U^101)
    (hD : 0 < Dhalf) (hq' : precision * Dhalf ≤ q)
    (hsmall : ((3 / log 2) * tol + Dhalf⁻¹) * U^101 ≤ 1)
    (hover : overhead ≤ K * U),
    let State := Fin A × (I × H)
    let d := Fintype.card (sliceData n m N ℓ)
    let degree := 1 + t * (2 + 2*(m*ℓ))
    let mass := (Fintype.card (↥places × L × (F →ₐ[ℚ] ℂ)) : ℝ) *
      (Fintype.card (StationPath (m*ℓ) State (State ⊕ Fin ρ)) : ℝ)^t
    let coeffMass := mass * (2 * (2 * (digits : ℝ) + 1))^degree
    let loss := Real.sqrt (Fintype.card (StationStreams (m*ℓ) d t)) *
      (2 * (mass * ((degree : ℝ) * (2 / (2 : ℝ)^digits) * B^degree)))
    precision ≤ digits * degree →
    3 * (log (Fintype.card (PairedIndex digits degree (↥places × L × (F →ₐ[ℚ] ℂ)))) / log 2) ≤ overhead →
    a₀ + (2 : ℝ) ^ (-(u ^ 390)) + (loss +
      Real.sqrt (Fintype.card (StationStreams (m*ℓ) d t)) * (2 * coeffMass / (2 : ℝ)^precision)) ≤ tol →
    TraceConclusion q t places scale radius β γ u a₀ good
      (stationRead (H := n) (m := m) (N := N) (s := ℓ) entryRead)
      (fun v i τ ab => Y v i τ ab.1 ab.2) (identityPower (m*ℓ) d t ∘ streamEntries (m*ℓ) d t) →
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
        (fun i => (Z i : ℂ)) ≤ M)) →
  ∀ {seq D : ℕ → ℕ} (paper : PaperScale seq D) {k : ℕ} (hk : 0 < k) {a : ℝ} (ha : 0 < a) (C : ℕ) (countBound : ℝ),
    let Kdim : ℝ := 2
    let K := max Kdim (max 12 (3 * ((⌈max 1 (countBound+2)⌉₊ : ℝ) + 3)))
    ∀ᶠ i in atTop,
    let stage := auxU k (seq i)
    let t := stage^100
    let q := upperQ a (seq i) (D i)

    let digits : ℕ := 2^stage
    let B := (2:ℝ)^((seq i)^C)
    let u := (stage : ℝ)
    ∀ {F L I H : Type} [Field F] [NumberField F] [Fintype L] [Fintype I] [DecidableEq I] [Fintype H] [DecidableEq H] (A ρ m n N ℓ : ℕ)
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
    (places : Finset (Ideal (𝓞 F))) [Nonempty (↥places × L × (F →ₐ[ℚ] ℂ))]
    (scale radius β γ : ℝ)
    (hw : (2 : ℝ)^(scale * radius^(β + γ + 2)) + 2 / (2 : ℝ)^digits ≤ B)
    (hw' : (2 : ℝ)^(scale * radius^(β + γ + 2)) ≤ 2^digits)
    (fw : Q484.Local.complexBallApproximation F)
    (imag : F) (himag : imag ^ 2 = -1)
    (hplaces : ∀ v ∈ places, v.IsMaximal)
    (ξ : F) (raw : ((Fin t → Row m ℓ) × (Fin t → Col n m N ℓ)) → F)
    (sample : Ideal (𝓞 F) → L → SliceArray n m N ℓ F)
    (c : Ideal (𝓞 F) → L → F)
    (res : ∀ M ∈ places, M.IsMaximal → ∀ j,
      localMultiple (2 ^ q) (nodeRing F M : Set F)
        (ξ * (raw j - ∑ i, c M i * (fun j : ((Fin t → Row m ℓ) × (Fin t → Col n m N ℓ)) => ∏ k : Fin t, readMatrix (sample M i) (j.1 k, j.2 k)) j)))
    (out : ∀ M : Ideal (𝓞 F), M.IsMaximal → M ∉ places → ∀ j,
      localMultiple (2 ^ q) (nodeRing F M : Set F) (ξ * raw j))
    (hp : 0 < scale) (hr : 2 ≤ radius)
    (hweight : radius ^ (-γ) * (Module.finrank ℚ F : ℝ) ≤
      (Fintype.card (F →ₐ[ℚ] ℂ) : ℝ))
    (hdisc : ∀ v ∈ places, ∀ i, ∀ ht : ∃ j, (fun j : ((Fin t → Row m ℓ) × (Fin t → Col n m N ℓ)) => ∏ k : Fin t, readMatrix (sample v i) (j.1 k, j.2 k)) j ≠ 0,
      discCost (shiftFraction q ((fun j : ((Fin t → Row m ℓ) × (Fin t → Col n m N ℓ)) => ∏ k : Fin t, readMatrix (sample v i) (j.1 k, j.2 k))) ht) ≤ scale * radius ^ (β - 1))
    (M : ℝ) (hm : 0 ≤ M)
    (hx : ∀ v ∈ places, ∀ i (σ : F →ₐ[ℚ] ℂ) a b, ‖σ (sample v i a b)‖ ≤ M)
    (hsize : Real.logb 2 (1 + (Fintype.card (F →ₐ[ℚ] ℂ) : ℝ)) +
      Real.logb 2 (1 + Real.sqrt (Fintype.card ((Fin t → Row m ℓ) × (Fin t → Col n m N ℓ)))) +
      (t : ℝ) * Real.logb 2 (2 + M) ≤ scale * radius ^ (β - 1))
    (exponent : ℝ)
    (model : ∀ v ∈ places, ∀ i (σ : F →ₐ[ℚ] ℂ), 
      RegisterModel H I n m N ℓ A digits ρ B budget
        ((2 : ℝ) ^ (-(scale * radius ^ exponent))) ((sample v i).map σ))
    (a₀ : ℝ)
    (orig : ‖traceVector (identityPower (m*ℓ) (Fintype.card (sliceData n m N ℓ)) t ∘
      streamEntries (m*ℓ) (Fintype.card (sliceData n m N ℓ)) t) - rawVector ξ raw‖ ≤ a₀)
    (herr : (places.card : ℝ) * ((Fintype.card L : ℝ) * discTraceError scale radius β γ exponent) ≤ (2 : ℝ)^(-(u^390)))     (ha₀ : a₀ ≤ (2:ℝ)^(-(u^380)))
    (hc : Fintype.card (↥places × L × (F →ₐ[ℚ] ℂ)) ≤ 2^(stage^2)),
    let d := Fintype.card (sliceData n m N ℓ)
    let U := (stage : ℝ)
    let degree := 1 + t * (2 + 2*(m*ℓ))
    let precision := seq i
    let overhead := K * U
    let tol := (2:ℝ)^(-(U^350))
    3 ≤ K → Kdim ≤ K → K ≤ U^3 → 0 ≤ overhead →
    3 * (log (Fintype.card (PairedIndex digits degree (↥places × L × (F →ₐ[ℚ] ℂ)))) / log 2) ≤ overhead →
    log (Fintype.card (ChainEntries (m*ℓ) d t)) / log 2 ≤ Kdim * U^101 →
    let good := fun (_ : Ideal (𝓞 F)) (_ : L) (_ : F →ₐ[ℚ] ℂ) => True
    ∃ Y : Ideal (𝓞 F) → L → (F →ₐ[ℚ] ℂ) → SliceArray n m N ℓ ℂ,
    (∀ v i σ a b, Y v i (conjEmbedding σ) a b = star (Y v i σ a b)) ∧
    (∀ v ∈ places, ∀ i σ, True →
      RegisterModel H I n m N ℓ A digits ρ B budget 0 (Y v i σ)) ∧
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
  intro samePrecision sameZ seq D paper k hk a ha C countBound Kdim K
  filter_upwards [samePrecision sameZ paper hk ha C countBound Kdim] with i source
  intro stage t q digits B u F L I H fF nf fL fI dI fH dH A ρ m n N ℓ hs hu targets data plane complete extend cat terminal
    sizes hwidth hn hN hgrid budget hC hB hd places ne scale radius β γ hw hw'
    fw imag himag hplaces ξ raw sample c res out hp hr hweight hdisc M hm hx hsize exponent model a₀ orig herr ha₀ hc
    d U degree precision overhead tol hl hKdim hkU ho₀ price hdimSize good
  obtain ⟨ord,ext,flux⟩ := boundary_inputsN6 targets data plane complete extend cat terminal
  obtain ⟨Y,hy,exactModel,trace⟩ := normal_secondN6 fw imag himag q t places hplaces ξ raw sample c res out
    scale radius β γ hp hr hweight hdisc M hm hx hsize exponent model u a₀ orig herr
  refine ⟨Y,hy,exactModel,?_⟩
  have result := source (F:=F) (L:=L) (I:=I) (H:=H) A ρ m n N ℓ hs hu targets ord ext flux
    sizes hwidth hn hN hgrid budget hC hB hd (fun _ _ _ => True) places Y (fun _ _ _ _ _ => trivial)
    hy exactModel scale radius β γ hw hw' a₀ ha₀ hc hl hKdim hkU ho₀ price hdimSize trace
  simpa only [good, Finset.filter_true] using result

end Q484.Unnumbered20
