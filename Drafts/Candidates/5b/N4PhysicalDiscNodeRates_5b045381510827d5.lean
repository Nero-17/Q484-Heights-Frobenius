import Q484.MixedFull.OriginalNodeRaw
import N4PhysicalDiscTranslatedRate
import N4PhysicalDiscRawArch

set_option maxHeartbeats 8000000
set_option maxRecDepth 6000
theorem Q484.PositiveSection.n4PhysicalDiscNodeRates :
open Q484.Mixed Q484.CompareFull Q484.Criterion Q484.ReceivingFull CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain Q484.Division Q484.PositiveSection Q484.Readout Q484.Geometry Q484.Arch Q484.Spread Q484.Smooth MvPolynomial Q484.Local Q484.Main Q484.TangentBase in
open scoped CategoryTheory.MonObj Classical NumberField in
∀ {K F L : Type} [Field K] [NumberField K] [Algebra K ℂ]
    [Field F] [NumberField F] [Algebra K F]
    [NontriviallyNormedField L] [CharZero L] [Algebra K L]
    (p : ℕ) [Fact p.Prime] (place : Ideal (𝓞 K)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(p : ℤ)})]
    (σ : ↥(primesOverFinset place (𝓞 F)) → (F →ₐ[K] L))
    (hs : ∀ t a, ‖σ t a‖ = ‖algebraMap F (receiveField F p place t) a‖)
    (τ : F →ₐ[K] ℂ)
    {A₀ B₀ : Type} {m₀ : ℕ} {V : AbelianVariety K} {E : VectorExtension V}
    {ρ : Type} [Fintype ρ] {n N l : ℕ} [NeZero N] {base : fieldSource K ⟶ E.total}
    (h : Fin l ≃ Unit ⊕ (Option (Fin n) × Fin n)) (C : RegularChart E.total base ρ)
    (label : (Fin n → ZMod N) →+ fieldRows E.total F)
    (i : Fin l) (e : Option (Fin n) → Fin n ↪ Fin l)
    (Δ : Fin n → Γ(E.total.left,C.U) → Γ(E.total.left,C.U))
    (q : BoundedAlphabet (A₀ × B₀) l m₀ → MvPolynomial (Unit ⊕ (Option (Fin n) × ρ)) F) (A J : ℕ)
    (bits : BoundedAlphabet (A₀ × B₀) l m₀ → ℕ) (bitsMax d : ℕ) (δ H : ℝ)
    (ultra : ∀ a b : L, ‖a+b‖ ≤ max ‖a‖ ‖b‖)
    (hd : 0 < δ) (hd1 : δ ≤ 1) (hH : 0 < H)
    (hn : ¬p ∣ N) {params : E.parameters (Fin n)} {good : chartGood params}
    {ep : (Fin n → L) → E.ambientPoints L}
    (ctrl : jetControl E params good ep C H δ) (hΔ : SectionDirectionsL (E := E) C params good Δ)
    (root : F) (hr : root ^ 2 = -1) (hb : ∀ u, bits u ≤ bitsMax)
    (hden : ∀ u m, ∃ a c : ℤ, (2:F)^(bits u) * (q u).coeff m = (a:F) + (c:F) * root)
    (hdeg : ∀ u, (q u).totalDegree ≤ d)
    (height : ℝ)
    (sample : Finset (FullGrid (Fin n) N)) (c : ℕ)
    (rowGood : FinitePlace F → FullGrid (Fin n) N → Prop)
    (arch : InfinitePlace F → FullGrid (Fin n) N → Prop)
    (accept : ↥(primesOverFinset place (𝓞 F)) → FullGrid (Fin n) N → Prop)
    (W : Fin l → (Unit ⊕ (Option (Fin n) × ρ)) →
      MvPolynomial (Unit ⊕ (Option (Fin n) × ρ)) F)
    (bW : ℕ) (Hq G : ℝ)
    (he : ∀ t j, (W t j).totalDegree ≤ bW)
    (hc : jointEnvelope (K := F) (fun z => ∃ u a, (q u).coeff a = z) Hq)
    (hw : jointEnvelope (K := F) (fun z => ∃ t j a, (W t j).coeff a = z) G)
    (hpA : ∀ (ψ : F →+* ℂ) u m, ‖ψ ((q u).coeff m)‖ ≤ Real.exp Hq)
    (hwA : ∀ (ψ : F →+* ℂ) t j m, ‖ψ ((W t j).coeff m)‖ ≤ Real.exp G)
    (hG : 0 ≤ G)
    (hjet : ∀ x, chartKeep C 0 label x → ∀ j,
      algebraicJet (fun t => zeroWordD W t) (aeval (zeroTupleCoord C label x)) (X j) =
        letterCoordinates C 0 label i e Δ x j)
    (heightGrid : ℕ),
    (∀ w x, arch w x → rowHeight C 0 label x w.embedding ≤ (N:ℝ)^heightGrid) →
    (∀ v (x : FullGrid (Fin n) N), (sample.filter fun y => ¬ rowGood v (x+y)).card ≤ c) →
    (∀ w (x : FullGrid (Fin n) N), (sample.filter fun y => ¬ arch w (x+y)).card ≤ c) →
    (∀ w : ↥(receivingPlaces F place), ∀ x, rowGood w.val x → accept ((receivingIndex F place).symm w) x) →
    (∀ w y, accept w y → ∀ j, rowBound E C.U C.coord H
      (receivingPoints E (σ w) (gridBlock 0 label y j))) →
    0 < J →
    let a := fun u => discLetter h C label i e Δ (q u) A J
    jointEnvelope (K := F) (fun z => ∃ u x k, (∑ j, k j) < J ∧ ∃ m, (a u x k).coeff m = z) height →
    let B := ((bitsMax:ℝ)*Real.log 2 + (d:ℝ)*Real.log (max 1 H) + ((A+J:ℕ):ℝ)*Real.log (1/δ)) / Real.log 2
    ∃ (bad : FinitePlace F → Finset (FullGrid (Fin n) N))
      (bad' : InfinitePlace F → Finset (FullGrid (Fin n) N)),
      (∀ v (x : FullGrid (Fin n) N), (sample.filter fun y => x+y ∈ bad v).card ≤ c) ∧
      (∀ w (x : FullGrid (Fin n) N), (sample.filter fun y => x+y ∈ bad' w).card ≤ c) ∧
      (∀ w : ↥(receivingPlaces F place), ∀ x, x ∉ bad w.val ↔ accept ((receivingIndex F place).symm w) x) ∧
      (∀ v ∉ receivingPlaces F place, ∀ x, x ∉ bad v ↔ rowGood v x) ∧
      (∀ w x, x ∉ bad' w ↔ arch w x) ∧
    0 ≤ B ∧
    (∀ (w : ↥(receivingPlaces F place)) u x, x ∉ bad w.val → ∀ k ∈ jetIndices l J, ∀ m,
      ‖algebraMap F (receiveField F p place ((receivingIndex F place).symm w))
        ((a u x k).coeff m)‖ ≤ (2:ℝ)^B) ∧
    ∃ b : FinitePlace F → ℝ, (∀ v, 0 ≤ b v) ∧
      (∀ s, coefficientCost s b (fun _ => 0) ≤ height / Real.log 2 + B) ∧
      (∀ v : ↥(primesOverFinset place (𝓞 F)), b (FinitePlace.mk (vPrime (NeZero.ne place) v)) =
        receivingCost p B (FinitePlace.mk (vPrime (NeZero.ne place) v))) ∧
      let Dcoord := A+J+(d+(A+J)*bW)
      let M := zeroDiscHeight ρ n l A J (zeroWordHeight (Unit ⊕ (Option (Fin n) × ρ)) l (A+J) d bW Hq G)
      let bound := Real.exp (M + (heightGrid * Real.log N) * Dcoord +
        Real.log (((Dcoord:ℝ)+1)^Fintype.card (Unit ⊕ (Option (Fin n) × ρ))))
      0 ≤ bound ∧
      (∀ (v : InfinitePlace F) (w : (A₀ × B₀) × BoundedFrequency l m₀) x, x ∉ bad' v →
        ∀ k : Fin l → ℕ, (∑ j, k j) < J → ∀ t, ‖v.embedding ((a (nodeDigit w) x k).coeff t)‖ ≤ bound) ∧
      ∀ (v : FinitePlace F) (w : (A₀ × B₀) × BoundedFrequency l m₀) x, x ∉ bad v →
        ∀ k : Fin l → ℕ, (∑ j, k j) < J → ∀ t, v ((a (nodeDigit w) x k).coeff t) ≤ (2:ℝ)^b v := by
  intro K F L _ _ _ _ _ _ _ _ _ p _ place _ _ σ hs τ A₀ B₀ m₀ V E ρ _ n N l _ base h C label i e Δ q A J bits bitsMax d δ H ultra hd hd1 hH hn params good ep ctrl hΔ root hr hb hden hdeg height sample c rowGood arch accept W bW Hq G he hc hw hpA hwA hG hjet heightGrid hheight hf ha hg ry hJ a henv B
  obtain ⟨bad, bad', hbad, hbad', recv, other, inf, hB, recBound, b, hnon, hcost, hrate, hfin⟩ :=
    Q484.PositiveSection.n4PhysicalDiscTranslatedRate p place σ hs τ h C label i e Δ q A J bits bitsMax d δ H ultra hd hd1 hH hn ctrl hΔ root hr hb hden hdeg height sample c rowGood arch accept hf ha hg ry hJ henv
  refine ⟨bad, bad', hbad, hbad', recv, other, inf, hB, recBound, b, hnon, hcost, hrate, ?_⟩
  intro Dcoord M bound
  refine ⟨(Real.exp_pos _).le, ?_, ?_⟩
  · intro v w x hx k _ t
    exact Q484.PositiveSection.n4PhysicalDiscRawArch h C label i e Δ q A J W d bW Hq G hdeg he hc hw hpA hwA hG hjet heightGrid arch hheight v (Q484.Mixed.nodeDigit w) x ((inf v x).mp hx) k t
  · intro v w x hx k hk t
    exact hfin v (Q484.Mixed.nodeDigit w) x hx k ((Q484.Smooth.mem_jetIndices l J k).mpr hk) t
