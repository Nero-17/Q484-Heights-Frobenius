import N4PhysicalDiscTranslatedBad
import N4PhysicalDiscReceiveRate

set_option maxHeartbeats 6000000
set_option maxRecDepth 6000
theorem Q484.PositiveSection.n4PhysicalDiscTranslatedRate :
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain Q484.Division Q484.PositiveSection Q484.Readout Q484.Geometry Q484.Arch Q484.Spread Q484.Smooth MvPolynomial Q484.Local Q484.Main Q484.TangentBase in
open scoped CategoryTheory.MonObj Classical NumberField in
∀ {K F L : Type} [Field K] [NumberField K] [Algebra K ℂ]
    [Field F] [NumberField F] [Algebra K F]
    [NontriviallyNormedField L] [CharZero L] [Algebra K L]
    (p : ℕ) [Fact p.Prime] (place : Ideal (𝓞 K)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(p : ℤ)})]
    (σ : ↥(primesOverFinset place (𝓞 F)) → (F →ₐ[K] L))
    (hs : ∀ t a, ‖σ t a‖ = ‖algebraMap F (receiveField F p place t) a‖)
    (τ : F →ₐ[K] ℂ)
    {U : Type} {V : AbelianVariety K} {E : VectorExtension V}
    {ρ : Type} [Fintype ρ] {n N l : ℕ} [NeZero N] {base : fieldSource K ⟶ E.total}
    (h : Fin l ≃ Unit ⊕ (Option (Fin n) × Fin n)) (C : RegularChart E.total base ρ)
    (label : (Fin n → ZMod N) →+ fieldRows E.total F)
    (i : Fin l) (e : Option (Fin n) → Fin n ↪ Fin l)
    (Δ : Fin n → Γ(E.total.left,C.U) → Γ(E.total.left,C.U))
    (q : U → MvPolynomial (Unit ⊕ (Option (Fin n) × ρ)) F) (A J : ℕ)
    (bits : U → ℕ) (bitsMax d : ℕ) (δ H : ℝ)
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
    (accept : ↥(primesOverFinset place (𝓞 F)) → FullGrid (Fin n) N → Prop),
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
      ∀ (v : FinitePlace F) u x, x ∉ bad v → ∀ k ∈ jetIndices l J, ∀ m,
        v ((a u x k).coeff m) ≤ (2:ℝ)^b v := by
  intro K F L _ _ _ _ _ _ _ _ _ p _ place _ _ σ hs τ U V E ρ _ n N l _ base h C label i e Δ q A J bits bitsMax d δ H ultra hd hd1 hH hn params good ep ctrl hΔ root hr hb hden hdeg height sample c rowGood arch accept hf ha hg ry hJ a he B
  obtain ⟨bad, bad', hbad, hbad', recv, other, inf, hacc⟩ :=
    Q484.PositiveSection.n4PhysicalDiscTranslatedBad p place σ C H label sample c rowGood arch accept hf ha hg ry
  refine ⟨bad, bad', hbad, hbad', recv, other, inf, ?_⟩
  exact Q484.PositiveSection.n4PhysicalDiscReceiveRate p place σ hs τ h C label i e Δ q A J bits bitsMax d δ H ultra hd hd1 hH hn ctrl hΔ root hr hb hden hdeg bad height hJ hacc he
