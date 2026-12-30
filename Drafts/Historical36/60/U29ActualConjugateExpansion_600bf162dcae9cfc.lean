import U29ActualTraceBlocks
import U29ActualPairedRange
import U29ConjugateGaussianDigits
import U29AssignedSumConjugate

namespace Q484.Unnumbered20
open Q484.ExtensionsFull Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper
open Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Q484.Scales
open Q484.Local Q484.Division Q484.Compression Q484.MovingCompare NumberField IsDedekindDomain Filter
open scoped NumberField Classical
set_option maxHeartbeats 9000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
noncomputable section

-- Only destruct the long conjunctions at propositional types. In the
-- applications the station and matrix data stay behind a single local proof.
private theorem appendSymmetry29 {p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 extra : Prop}
    (h : p1 ∧ p2 ∧ p3 ∧ p4 ∧ p5 ∧ p6 ∧ p7 ∧ p8 ∧ p9 ∧ p10 ∧ p11 ∧ p12 ∧ p13 ∧ p14 ∧ p15 ∧ p16 ∧ p17)
    (finish : p11 → p12 → p13 → p14 → p15 → p16 → extra) :
    p1 ∧ p2 ∧ p3 ∧ p4 ∧ p5 ∧ p6 ∧ p7 ∧ p8 ∧ p9 ∧ p10 ∧ p11 ∧ p12 ∧ p13 ∧ p14 ∧ p15 ∧ p16 ∧ p17 ∧ extra := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, finish h11 h12 h13 h14 h15 h16⟩

private theorem appendExpansion29 {p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 extra : Prop}
    (h : p1 ∧ p2 ∧ p3 ∧ p4 ∧ p5 ∧ p6 ∧ p7 ∧ p8 ∧ p9 ∧ p10 ∧ p11 ∧ p12 ∧ p13 ∧ p14 ∧ p15)
    (finish : p2 → p6 → p9 → p10 → p12 → p15 → extra) :
    p1 ∧ p2 ∧ p3 ∧ p4 ∧ p5 ∧ p6 ∧ p7 ∧ p8 ∧ p9 ∧ p10 ∧ p11 ∧ p12 ∧ p13 ∧ p14 ∧ p15 ∧ extra := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, finish h2 h6 h9 h10 h12 h15⟩

section
open Polynomial
variable {F L : Type} [Field F] [NumberField F] [Fintype L]
    (H I : Type) [Fintype H] [DecidableEq H] [Fintype I] [DecidableEq I]
    {n rows N ℓ : ℕ} (A digits ρ t : ℕ)
    (places : Finset (Ideal (𝓞 F)))
    (reps : Ideal (𝓞 F) → L → Finset (F →ₐ[ℚ] ℂ))
    (Y : Ideal (𝓞 F) → L → (F →ₐ[ℚ] ℂ) → SliceArray n rows N ℓ ℂ)
    (lift : Ideal (𝓞 F) → L → F)
    (Zpre : StationStreams (rows*ℓ) (Fintype.card (sliceData n rows N ℓ)) t → ℝ)

/-- One encoding function for the full family, including all zero weights. -/
def U29ConjugateExpansion (k : ℕ) (W : ℝ) : Prop :=
    let good := fun v i σ => σ ∈ reps v i ∪ (reps v i).image conjEmbedding
    let T := ↥places × L × (F →ₐ[ℚ] ℂ)
    let State := Fin A × (I × H)
    let d := Fintype.card (sliceData n rows N ℓ)
    let Endpt := EndIndex (rows*ℓ) d
    let weight := u29TraceWeight places good lift
    let c := fun z : T => (z.1,z.2.1,conjEmbedding z.2.2)
    ∃ (blocks : T → ℕ → Fin 2 → Fin A → Matrix H H ℂ)
      (change : T → ℕ → Fin 2 → Matrix State State ℂ)
      (right : T → Matrix State Endpt ℂ)
      (left : T → Matrix Endpt State ℂ)
      (P : T → ℕ → Fin 2 → Matrix State (Fin ρ) ℂ)
      (Q : T → ℕ → Fin 2 → Matrix (Fin ρ) State ℂ),
      let M := fun z : T => fun w : Fin (rows*ℓ) → Fin 2 => fun i : ℕ =>
        let b := chainLetter w i
        assignedBlocks (repeatedInput I (blocks z i b)) + P z i b * Q z i b
      (∀ z i b, P z i b * Q z i b = change z i b) ∧
      (∀ z i b a j col, EntryRange k ((2:ℝ)^k + 2) (blocks z i b a j col)) ∧
      (∀ z i b j col, EntryRange k ((2:ℝ)^k + 2) (P z i b j col)) ∧
      (∀ z i b j col, EntryRange k ((2:ℝ)^k + 2) (Q z i b j col)) ∧
      (∀ z i j, EntryRange k ((2:ℝ)^k + 2) (right z i j)) ∧
      (∀ z i j, EntryRange k ((2:ℝ)^k + 2) (left z i j)) ∧
      (∀ z, EntryRange k ((2:ℝ)^k + 2) (weight z)) ∧
      (∀ z : T, good z.1.val z.2.1 z.2.2 → ‖weight z‖ ≤ W) ∧
      (∀ z : T, ¬good z.1.val z.2.1 z.2.2 → weight z = 0) ∧
      (∀ z : T, ∀ j : SliceSlot n rows N ℓ, good z.1.val z.2.1 z.2.2 →
        (left z * gaugeProduct (M z (sliceWord n rows N ℓ j)) (rows*ℓ) * right z)
          (sliceOutput n rows N ℓ j) (sliceInput n rows N ℓ j) =
            Y z.1.val z.2.1 z.2.2 j.1 j.2) ∧
      (∀ z i b a, blocks (c z) i b a = (blocks z i b a).map (starRingEnd ℂ)) ∧
      (∀ z i b, P (c z) i b = (P z i b).map (starRingEnd ℂ)) ∧
      (∀ z i b, Q (c z) i b = (Q z i b).map (starRingEnd ℂ)) ∧
      (∀ z, left (c z) = (left z).map (starRingEnd ℂ)) ∧
      (∀ z, right (c z) = (right z).map (starRingEnd ℂ)) ∧
      (∀ z, weight (c z) = star (weight z)) ∧
      (∀ x : ChainEntries (rows*ℓ) d t,
        (∑ z : T, weight z * ∏ i, roundChain (M z) (left z) (right z) (x i)) =
          traceVector Zpre ((streamEntries (rows*ℓ) d t).symm x)) ∧
      ∃ enc : ℂ → GaussianInt[X],
        enc 0 = 0 ∧
        (∀ z n, (enc (star z)).coeff n = star ((enc z).coeff n)) ∧
        (∀ (x : ℝ) n, ((enc (x : ℂ)).coeff n).im = 0) ∧
        (∀ z : ℂ, ‖z‖ ≤ 2^k →
          (enc z).natDegree ≤ digits+k+1 ∧
          gaussianMass (enc z) ≤ 2*((digits+k+1 : ℕ) : ℝ) ∧
          (∀ n, |((enc z).coeff n).re| ≤ 1 ∧ |((enc z).coeff n).im| ≤ 1) ∧
          ‖z - gaussianEval gaussianPlus digits 2 (enc z)‖ ≤ 1/2^digits) ∧
        (∀ z, weight z = 0 → enc (weight z) = 0) ∧
        let cb := fun z (i : Fin (rows*ℓ)) a j =>
          (blocks z i.val a j).map (fun w => enc w * X^digits)
        let cp := fun z (i : Fin (rows*ℓ)) a => (P z i.val a).map enc
        let cq := fun z (i : Fin (rows*ℓ)) a => (Q z i.val a).map enc
        let term := fun z => assignedChain (t:=t) (cb z) (cp z) (cq z)
          (enc (weight z)) ((left z).map enc) ((right z).map enc)
        let total := fun e : ChainEntries (rows*ℓ) d t => ∑ z : T, term z e
        (∀ z e n, (term (c z) e).coeff n = star ((term z e).coeff n)) ∧
        ∀ e n, ((total e).coeff n).im = 0 ∧
          ∀ shift : ℕ, gaussianRealCoeff shift (total e) ((n : ℤ) - shift) =
            ((total e).coeff n).re

private theorem pairedEncoding29 (k : ℕ) (W cap : ℝ)
    (hdis : ∀ v ∈ places, ∀ i, Disjoint (reps v i) ((reps v i).image conjEmbedding))
    (hconj : ∀ v i σ a b, Y v i (conjEmbedding σ) a b = star (Y v i σ a b))
    (hc : 1 ≤ cap) (hcB : cap ≤ (2:ℝ)^k) (hwB : W ≤ (2:ℝ)^k) :
    let good := fun v i σ => σ ∈ reps v i ∪ (reps v i).image conjEmbedding
    (∀ v ∈ places, ∀ i, ∀ σ ∈ Finset.univ.filter (good v i), ‖σ (lift v i)‖ ≤ W) →
    U29TraceBlocks H I A digits ρ t ((2:ℝ)^k) cap places good Y lift Zpre →
    U29ConjugateExpansion H I A digits ρ t places reps Y lift Zpre k W := by
  intro good hw raw
  obtain ⟨blocks,change,right,left,P,Q,paired⟩ :=
    u29_actual_paired_range H I A digits ρ t ((2:ℝ)^k) cap places reps Y lift Zpre
      k W rfl hdis hconj hc hcB hwB hw raw
  obtain ⟨enc,enc0,conj,realDigits,quality⟩ := u29ConjugateGaussianDigits digits k
  unfold U29ConjugateExpansion
  intro g T State d Endpt weight c
  have inv : Function.Involutive c := by
    rintro ⟨v,i,σ⟩
    simp only [c,conjEmbedding_twice]
  refine ⟨blocks,change,right,left,P,Q,?_⟩
  intro M
  refine appendSymmetry29 paired ?_
  intro bc pc qc lc rcj wc
  refine ⟨enc,enc0,conj,realDigits,quality,?_,?_⟩
  · intro z hz
    exact (congrArg enc hz).trans enc0
  · exact u29_assigned_sum_conjugate (T:=T) (I:=I) (H:=H) (A:=A) (ρ:=ρ)
      (s:=rows*ℓ) (d:=d) (t:=t) c inv blocks P Q left right weight
      bc pc qc lc rcj wc enc conj digits

end

theorem u29_actual_conjugate_expansion {seq degree : ℕ → ℕ} (paper : PaperScale seq degree)
    {k : ℕ} (hk₀ : 0 < k) (ex b C : ℝ) (growth cardF cardL : ℕ) :
    ∃ C₀ : ℕ, ∀ᶠ j in atTop,
    let stage := auxU k (seq j)
    let t := stage^100
    let u := (stage : ℝ)
    let q := upperQ ex (seq j) (degree j)
    let digits : ℕ := 2^stage
    let B := (2:ℝ)^(seq j ^ C₀)
    let P := precision ex (seq j) (degree j)
    let R := smoothR (seq j)
    ∀ {F L I H : Type} [Field F] [NumberField F] [Fintype L]
      [Fintype I] [DecidableEq I] [Fintype H] [DecidableEq H]
      (n rows N ℓ A ρ : ℕ) (hdim : 0 < Fintype.card (sliceData n rows N ℓ))
      (cap : ℝ) (hcap : 1 ≤ cap) (hsize : cap ≤ (2:ℝ)^(seq j ^ growth))
      (hu : 2 ≤ u) (hstage : cardF + cardL + cardF ≤ stage)
      (fw : Q484.Local.complexBallApproximation F)
    (places : Finset (Ideal (𝓞 F))) (hs : ∀ v ∈ places, v.IsMaximal)
    (K : ↥places → Type) [∀ v, NormedField (K v)]
    (embed : ∀ v, F →+* K v) (hdense : ∀ v, DenseRange (embed v))
    (ultra : ∀ v, ∀ x y : K v, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (prime : ↥places → HeightOneSpectrum (𝓞 F)) (hprime : ∀ v, (prime v).asIdeal = v.val)
    (compat : ∀ v x, ‖embed v x‖ ≤ 1 → (prime v).valuation F x ≤ 1)
    (original : Matrix (Row rows ℓ) (Col n rows N ℓ) F)
    (samples : Ideal (𝓞 F) → L → SliceArray n rows N ℓ F)
    (hp : 0 < P) (hr : 8 ≤ R) (hC : 0 ≤ C)
    (hq : (q : ℝ) ≤ 2 * P / 3)
    (coeff : ∀ v, L → K v)
    (hfit : ∀ v (j : (Fin t → (Row rows ℓ)) × (Fin t → (Col n rows N ℓ))),
      ‖(∏ k, embed v (original (j.1 k) (j.2 k))) -
        ∑ i, coeff v i * ∏ k, embed v (readMatrix (samples v.val i) (j.1 k,j.2 k))‖ ≤
      (2 : ℝ) ^ (-P))
    (p : ℕ) [Fact p.Prime] (hn0 : ∀ v ∈ places, v ≠ ⊥)
    (hover : ∀ v ∈ places, v.LiesOver (Ideal.span {(p : ℤ)}))
    (hnorm : ∀ v, ‖embed v (p : F)‖ = (p : ℝ)⁻¹)
    (hint : ∀ v, ∀ z : 𝓞 F, ‖embed v (algebraMap (𝓞 F) F z)‖ ≤ 1)
    (hunit : ∀ v, ∀ z : 𝓞 F, z ∉ v.val → ‖embed v (algebraMap (𝓞 F) F z)‖ = 1)
    (w : ℝ) (hp0 : Real.logb 2 p ≤ P / 3)
    (hw : w ≤ ∑ v ∈ places, (((Ideal.span {(p : ℤ)}).ramificationIdx' v *
      (Ideal.span {(p : ℤ)}).inertiaDeg' v : ℕ) : ℝ) / (Module.finrank ℚ F : ℝ))
    (origDen : Ideal (𝓞 F)) (hne0 : origDen ≠ ⊥)
    (clear0 : ∀ i j, IdealClears origDen (original i j)) (H₀ : ℝ)
    (height0 : ∀ (σ : F →ₐ[ℚ] ℂ) i j, normalizedLogNorm origDen / Real.log 2 +
      Real.logb 2 (max 1 ‖σ (original i j)‖) ≤ H₀)
    (hH₀ : normalizedLogNorm origDen / Real.log 2 ≤ H₀)
    (budget : Real.logb 2 (Module.finrank ℚ F : ℝ) +
      Real.logb 2 |(NumberField.discr F : ℝ)| / (Module.finrank ℚ F : ℝ) +
      2 * q + t * H₀ ≤ w * (P / 3 - Real.logb 2 p))
    (σ₀ : F →ₐ[ℚ] ℂ) (hne : conjEmbedding σ₀ ≠ σ₀)
    (X₀ : (F →ₐ[ℚ] ℂ) → EuclideanSpace ℂ ((Row rows ℓ) × (Col n rows N ℓ)))
    (hx₀ : ∀ σ i j, X₀ σ (i,j) = σ (original i j))
    (Z₀ : EuclideanSpace ℂ ((Row rows ℓ) × (Col n rows N ℓ))) (hz₀ : ∀ i j, Z₀ (i,j) = stationIdentity i j)
    (approx : ‖X₀ σ₀ - Z₀‖ ≤ (2 : ℝ) ^ (-(u ^ 400)) * ‖Z₀‖)
    (charge : Real.sqrt (Fintype.card ((Fin t → (Row rows ℓ)) × (Fin t → (Col n rows N ℓ)))) *
      (t * ((2 : ℝ) ^ (-(u ^ 400)) * ‖Z₀‖) * (1 + (2 : ℝ) ^ (-(u ^ 400)) * ‖Z₀‖) ^ t) +
      Fintype.card (F →ₐ[ℚ] ℂ) * (2 : ℝ) ^ (-(q : ℤ)) *
      (Real.sqrt (Fintype.card ((Fin t → (Row rows ℓ)) × (Fin t → (Col n rows N ℓ)))) *
        (1 + Real.sqrt (Fintype.card ((Row rows ℓ) × (Col n rows N ℓ))) * (2 : ℝ)^H₀) ^ t) ≤ (2 : ℝ) ^ (-(u ^ 390)))
    (reps : Ideal (𝓞 F) → L → Finset (F →ₐ[ℚ] ℂ))
    (hdis : ∀ v ∈ places, ∀ i, Disjoint (reps v i) ((reps v i).image conjEmbedding))
    (hwgt : ∀ v ∈ places, ∀ i, R ^ (-C) * (Module.finrank ℚ F : ℝ) ≤ 2 * ((reps v i).card : ℝ))
    {α β : Type} (baseDen : α → Ideal (𝓞 F)) (s : Finset α)
    (paths : ↥places → L → (Row rows ℓ) × (Col n rows N ℓ) → Finset β) (len : β → ℕ)
    (factors : ↥places → L → (Row rows ℓ) × (Col n rows N ℓ) → (j : β) → Fin (len j) → F)
    (m : ℕ) (d a h : ℝ) (ha : 0 ≤ a) (hh : 0 ≤ h)
    (hneD : ∀ r ∈ s, baseDen r ≠ ⊥)
    (hd : ∀ r ∈ s, normalizedLogNorm (baseDen r) ≤ d * Real.log 2)
    (hk : ∀ v i z, ((paths v i z).card : ℝ) ≤ (2 : ℝ) ^ a)
    (hlen : ∀ v i z, ∀ j ∈ paths v i z, len j ≤ m)
    (hf : ∀ v i z, ∀ j ∈ paths v i z, ∀ k, ∃ r ∈ s, IdealClears (baseDen r) (factors v i z j k))
    (hx : ∀ v i z, ∀ j ∈ paths v i z, ∀ k, ∀ σ : F →ₐ[ℚ] ℂ, ‖σ (factors v i z j k)‖ ≤ (2 : ℝ) ^ h)
    (hsample : ∀ (v : ↥places) i r c, readMatrix (samples v.val i) (r,c) =
      ∑ j ∈ paths v i (r,c), ∏ k, factors v i (r,c) j k)
    (hfield : Real.logb 2 (Module.finrank ℚ F : ℝ) +
      Real.logb 2 |(NumberField.discr F : ℝ)| / (Module.finrank ℚ F : ℝ) ≤ P * R ^ b)
    (hprec : (q : ℝ) ≤ P * R ^ b)
    (hden : (t : ℝ) * ((m : ℝ) * s.card * d) ≤ P * R ^ b)
    (harch : (t : ℝ) * (a + (m : ℝ) * h) ≤ P * R ^ b)
    (hemb : Real.logb 2 (1 + (Fintype.card (F →ₐ[ℚ] ℂ) : ℝ)) ≤ P * R ^ b)
    (htensor : Real.logb 2 (1 + Real.sqrt (Fintype.card ((Fin t → (Row rows ℓ)) × (Fin t → (Col n rows N ℓ))))) ≤ P * R ^ b)
    (hgrid : (t : ℝ) * Real.logb 2 (2 + Real.sqrt (Fintype.card ((Row rows ℓ) × (Col n rows N ℓ))) *
      (2 : ℝ)^((m : ℝ) * s.card * d + (a + (m : ℝ) * h))) ≤ P * R ^ b)
    (packed : (2 : ℝ) ^ (1 + u ^ 390) *
       (1 + (places.card : ℝ) * Fintype.card L) ≤ (2 : ℝ) ^ (P * R ^ (b + 2) / 2))
    (D : ℝ) (hD : b + 2 + C + 3 < D)
    (hpCard : places.card ≤ Module.finrank ℚ F)
    (hdCard : Module.finrank ℚ F ≤ 2^(cardF * stage))
    (hlCard : Fintype.card L ≤ 2^(cardL * stage))
    (model : ∀ v ∈ places, ∀ i σ, σ ∈ reps v i →
      RegisterModel H I n rows N ℓ A digits ρ B cap ((2:ℝ)^(-(P * R^(D+1))))
        ((samples v i).map σ)),
    let good := fun v i σ => σ ∈ reps v i ∪ (reps v i).image conjEmbedding
    let coord := stationRead (H:=n) (m:=rows) (N:=N) (s:=ℓ) entryRead
    let width := Fintype.card (sliceData n rows N ℓ)
    let ref := identityPower (rows*ℓ) width t ∘ streamEntries (rows*ℓ) width t
    ∃ (Y : Ideal (𝓞 F) → L → (F →ₐ[ℚ] ℂ) → SliceArray n rows N ℓ ℂ)
      (lift : Ideal (𝓞 F) → L → F) (G Zpre : StationStreams (rows*ℓ) width t → ℝ),
      (∀ v ∈ places, ∀ i σ, good v i σ → good v i (conjEmbedding σ)) ∧
      (∀ v i σ r c, Y v i (conjEmbedding σ) r c = star (Y v i σ r c)) ∧
      (∀ v ∈ places, ∀ i σ, good v i σ →
        RegisterModel H I n rows N ℓ A digits ρ B cap 0 (Y v i σ)) ∧
      (∀ v ∈ places, ∀ i σ, good v i σ →
        ‖sliceVector ((samples v i).map σ) - sliceVector (Y v i σ)‖ ≤ (2:ℝ)^(-(P*R^D))) ∧
      (∀ x, ∃ z : ℤ, G x = 2^q * (z:ℝ)) ∧
      (∀ v ∈ places, ∀ i, ∀ σ ∈ Finset.univ.filter (good v i),
        ‖σ (lift v i)‖ ≤ (2:ℝ)^(P*R^(b+2+C+2))) ∧
      (∑ v ∈ places, ∑ i : L, ∑ σ ∈ Finset.univ.filter (good v i),
        σ (lift v i) • sampleTensorFrob coord t (fun ab => Y v i σ ab.1 ab.2)) = traceVector Zpre ∧
      frob (ref - G - Zpre) ≤ (2:ℝ)^(-(u^380)) ∧
      1 ≤ cap ∧ cap + 2 / (2:ℝ)^digits ≤ B ∧ cap ≤ 2^digits ∧
      (2:ℝ)^(P*R^(b+2+C+2)) + 2 / (2:ℝ)^digits ≤ B ∧
      (2:ℝ)^(P*R^(b+2+C+2)) ≤ 2^digits ∧
      Fintype.card (↥places × L × (F →ₐ[ℚ] ℂ)) ≤ 2^(stage^2) ∧
      U29TraceBlocks H I A digits ρ t B cap places good Y lift Zpre ∧
      (∀ v ∈ places, ∀ i, Disjoint (reps v i) ((reps v i).image conjEmbedding)) ∧
      U29ConjugateExpansion H I A digits ρ t places reps Y lift Zpre
        (seq j ^ C₀) ((2:ℝ)^(P*R^(b+2+C+2))) := by
  obtain ⟨C₀,stages⟩ := u29_actual_trace_blocks paper hk₀ ex b C growth cardF cardL
  refine ⟨C₀,stages.mono ?_⟩
  intro j joint
  intro stage t u q digits B P R F L I H fF nf fL fI dI fH dH n rows N ℓ A ρ hdim
  intro cap hcap hsize hu hstage fw places hs K fK embed hdense ultra prime hprime compat
  intro original samples hp hr hC hq coeff hfit p fp hn0 hover hnorm hint hunit w hp0 hw
  intro origDen hne0 clear0 H₀ height0 hH₀ budget σ₀ hne X₀ hx₀ Z₀ hz₀ approx charge
  intro reps hdis hwgt α β baseDen s paths len factors m d a h ha hh hneD hd hk hlen hf hx
  intro hsample hfield hprec hden harch hemb htensor hgrid packed D hD hpCard hdCard hlCard model
  intro good coord width ref
  obtain ⟨Y,lift,G,Zpre,traceFacts⟩ :=
    joint (F:=F) (L:=L) (I:=I) (H:=H) n rows N ℓ A ρ hdim cap hcap hsize hu hstage
      fw places hs K embed hdense ultra prime hprime compat original samples hp hr hC hq
      coeff hfit p hn0 hover hnorm hint hunit w hp0 hw origDen hne0 clear0 H₀ height0 hH₀
      budget σ₀ hne X₀ hx₀ Z₀ hz₀ approx charge reps hdis hwgt baseDen s paths len factors
      m d a h ha hh hneD hd hk hlen hf hx hsample hfield hprec hden harch hemb htensor
      hgrid packed D hD hpCard hdCard hlCard model
  refine ⟨Y,lift,G,Zpre,appendExpansion29 traceFacts ?_⟩
  intro hconj liftBound one capSlack weightSlack raw
  refine ⟨hdis,?_⟩
  have slack : 0 ≤ 2/(2:ℝ)^digits := by positivity
  exact pairedEncoding29 H I A digits ρ t places reps Y lift Zpre
    (seq j ^ C₀) ((2:ℝ)^(P*R^(b+2+C+2))) cap hdis hconj one
    ((le_add_of_nonneg_right slack).trans capSlack)
    ((le_add_of_nonneg_right slack).trans weightSlack) liftBound raw

#print axioms u29_actual_conjugate_expansion
end
end Q484.Unnumbered20
