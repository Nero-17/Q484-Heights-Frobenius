import Q484.Unnumbered20.NormalRegister
import Q484.Unnumbered20.NormalStationTree
import Q484.Unnumbered20.SharedSaving
import Q484.Unnumbered20.CommonPhysical
import Q484.ExtensionsFull.Round
import Q484.TraceFull.Conclusion
import Q484.Unnumbered.AppBPlanarPriceN7

namespace Q484.Unnumbered20
open Q484.Unnumbered20 Q484.ExtensionsFull Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout MvPolynomial Real
open scoped NumberField Classical

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem n50SameZPlanarExport : (∀ {F L : Type} [Field F] [NumberField F] [Fintype L] {I H : Type} [Fintype I] [DecidableEq I] [Fintype H] [DecidableEq H]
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
        (fun i => (Z i : ℂ)) ≤ M)) := by
  intro F L instF instNF instL I H instI decI instH decH A ρ r t digits m n N ℓ B
    hrepeat U hs hu hsU targets ord ext terminal c aux hc hc₀ haux₀ hcard haux hrank
    budget hC hB hd good places hne Y stable hy model scale radius β γ hw hw'
    precision q overhead K tol Dhalf a₀ u ho₀ hdim0 hprecisionPos hq hdim hgap hk hl ht
    hsize hD hq' hsmall hover State d degree mass coeffMass loss hprecision ho htail conclusion
    base M γgeom weight
  let T := ↥places × L × (F →ₐ[ℚ] ℂ)
  obtain ⟨D,P,Q,R,A₀,z,hm,hz,hr,he,upper⟩ :=
    normal_register_mask (t := t) hrepeat hs hu hsU ord ext terminal c aux hc hc₀ haux₀
      hcard haux hrank budget hC hB hd (fun k : T => good k.1.val k.2.1 k.2.2)
      (fun k => Y k.1.val k.2.1 k.2.2) (fun k => model k.1.val k.1.property k.2.1 k.2.2)
  obtain ⟨len,tree,hlen⟩ := normal_station_tree hs hu hsU
  obtain ⟨_,hend,_,_,hmono⟩ := stationAbscissa_bounds hs (by linarith : 8 ≤ U) hsU
  have hn : 0 ≤ base := edgeExpense_nonneg (t := t) (U := U) hc₀ haux₀ hend hmono
  have saving : base ≤ weight - t * γgeom / 2 :=
    shared_station_saving (t := t) (d := d) hs (by linarith : 8 ≤ U) hsU rfl hdim hgap
  have price : len * (log (Fintype.card (PairedIndex digits degree T)) / log 2) ≤ overhead := by
    refine (mul_le_mul_of_nonneg_right hlen ?_).trans ho
    apply div_nonneg _ (log_nonneg (by norm_num))
    apply log_nonneg
    exact_mod_cast (show 1 ≤ Fintype.card (PairedIndex digits degree T) from Fintype.card_pos)
  obtain ⟨lift,G,valid,hG,heval⟩ := conclusion
  let test := fun V : SiteTensor (m*ℓ) d t =>
    ∀ f, targetImages targets f → ∀ (Q : OrdinarySystem (ChainSites (m*ℓ))) (a : ℝ),
      ProbeNormal f.cost (chainPosition (m*ℓ) U) Q a → 0 < a →
      Q.value (siteBasis (m*ℓ) d t) V ≤ exp (base * log 2 / a)
  obtain ⟨re,im,w,entries,p,e,pos,hdeg,hp,hzero,hstar,main,hcoeff,happrox⟩ :=
    commonPhysicalNetwork (H := n) (m := m) (N := N) (s := ℓ) (t := t)
      good places entryRead (fun v i τ ab => Y v i τ ab.1 ab.2) stable
      (fun v _ i τ _ => hy v i τ) digits B scale radius β γ
      (by linarith [show 0 ≤ 2 / (2:ℝ)^digits by positivity]) hw hw' test base hn
      entryMask (.inl false) (.inl true) rfl rfl D P Q R A₀ z hm hz hr he upper lift valid
  have hmass : 0 ≤ coeffMass := by unfold coeffMass mass; positivity
  letI : Nontrivial (ChainSites (m*ℓ)) :=
    ⟨.inl 0, .inl 1, by simp⟩
  have rounded := appBPlanarPriceN7 (m*ℓ) d t precision base overhead U len hn
    degree digits re im hprecision w entries hdeg p e hp hzero hstar pos
    targets ord ext terminal tree price main _ coeffMass loss hmass hcoeff happrox
  let trunc := fun j : ChainEntries (m*ℓ) d t =>
    (pairedTruncation degree digits precision (fun i => gaussianDigit digits (re i) (im i))
      (networkPower t w entries (pos j))).re
  have residual := (heval (trunc ∘ streamEntries (m*ℓ) d t)).trans
    ((add_le_add le_rfl rounded.2.1).trans htail)
  exact ⟨add_nonneg hn ho₀, add_le_add saving hover, len, tree, hlen, price,
    D, P, Q, R, A₀, z, hm, hz, hr, he, upper, lift, G, valid, hG, heval,
    re, im, w, entries, p, e, pos, hdeg, hp, hzero, hstar, main, hcoeff, happrox,
    rounded.1, rounded.2.1, residual, rounded.2.2⟩

end Q484.Unnumbered20
