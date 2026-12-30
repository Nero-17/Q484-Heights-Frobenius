import N9PhysicalCutReceivingResidual
import N9PhysicalGridRankLift
import N9TwoWidthLiftInputs
namespace Q484.Local
open Q484.Division Q484.Arch Q484.Smooth Q484.Readout Q484.Criterion NumberField IsDedekindDomain MvPolynomial
open scoped Classical Fin.CommRing NumberField
set_option maxHeartbeats 10000000
set_option maxRecDepth 4096
theorem n9PhysicalTwoWidthLift : open Q484.Division Q484.Arch Q484.Local Q484.Smooth Q484.Readout Q484.Criterion NumberField IsDedekindDomain MvPolynomial in
open scoped Classical Fin.CommRing NumberField in
∀ {K F A B : Type} [Field K] [NumberField K] [Field F] [NumberField F] [Algebra K F]
    {place : Ideal (𝓞 K)} [place.IsMaximal] {n N l k : ℕ} [NeZero N] (J m : ℕ)
    (b : ↥(primesOverFinset place (𝓞 F)) → Fin n → ZMod N)
    (rem : Finset (FullGrid (Fin n) N)) (blocks : Finset (Finset (FullGrid (Fin n) N)))
    (idx : FullGrid (Fin n) N ≃ Σ g : ↥blocks ⊕ ↥rem, Fin (greedyWidth rem blocks g))
    (jet : BoundedAlphabet (A × B) k m → FullGrid (Fin n) N → (Fin l → ℕ) → MvPolynomial (Fin n) F)
    (P : ∀ g, Matrix (Fin (greedyWidth rem blocks g) × JetIndex l J)
      (Fin (greedyWidth rem blocks g) × JetIndex l J) F)
    (Pold : ∀ g, Matrix (Fin (greedyWidth rem blocks g) × JetIndex l J) (Fin (greedyWidth rem blocks g) × JetIndex l J) F)
    (hl : ∀ a : ↥blocks, P (.inl a) = Pold (.inl a))
    (hz : ∀ r : ↥rem, P (.inr r) = 0),
    let U := sumGrid (gridBlockIndex idx (JetIndex l J)) P
    let jets := jetIndices l J
    let e := globalJetOrder (FullGrid (Fin n) N) l J
    let unused := fun r => ∃ t : ↥rem, (idx r).1 = Sum.inr t
    let raw := boundedExtension m (fun _ : Unit => fun u => shiftedJet jets e 1 (jet u)) ()
    let masked := boundedExtension m (fun _ : Unit => fun u => shiftedJet jets e 1
      (fun r j => if unused r then 0 else jet u r j)) ()
    let corr := U.submatrix Prod.swap Prod.swap
    let corrOld := (sumGrid (gridBlockIndex idx (JetIndex l J)) Pold).submatrix Prod.swap Prod.swap
    ∀ (p : ℕ) [hp : Fact p.Prime] [place.LiesOver (Ideal.span {(p : ℤ)})]
      [Nonempty (JetIndex l J × FullGrid (Fin n) N)] (fw : complexBallApproximation F)
      (H prec : ℝ) (hH : 0 ≤ H),
      let W := ↥(primesOverFinset place (𝓞 F))
      let L := receiveField F p place
      let σ := fun w : W => algebraMap F (L w)
      let π := fun w : W => shiftPerm jets e (discPermutation b w.val)
      let I := JetIndex l J × FullGrid (Fin n) N
      ∀ (Z : Matrix I I F) (V₀ : Matrix (FullGrid (Fin n) N × JetIndex l J) (FullGrid (Fin n) N × JetIndex l J) F) (original : ∀ w : W, Matrix I I (L w))
        (x : ∀ w : W, Fin n → L w)
        (s : Finset ((A × ((Fin k → ℤ) ⊕ Finset (Fin k))) × B))
        (weight : ∀ w : W, (A × ((Fin k → ℤ) ⊕ Finset (Fin k))) × B → L w)
        (bad : W → Finset I) (d₀ d₁ c : ℕ) (hprec : 0 ≤ prec)
        (hrows : ∀ w i, i ∉ bad w → ∀ j, σ w (Z i j) = original w i j)
        (hv : (1 - V₀).rank * d₀ ≤ 2 * c * Fintype.card (FullGrid (Fin n) N × JetIndex l J))
        (hu : (1 - U).rank * d₁ ≤ 2 * c * Fintype.card (FullGrid (Fin n) N × JetIndex l J)),
        let V := V₀.submatrix Prod.swap Prod.swap
        let loss := fun w : W => (bad w).card
        let width := min d₀ d₁
        let sample := fun w : W => ∑ u ∈ s, weight w u •
          (((waveShear (π w) (raw u)).map (MvPolynomial.map (σ w))).map (eval (x w)))
        let cut := fun w : W => ∑ u ∈ s, weight w u •
          (((waveShear (π w) (masked u)).map (MvPolynomial.map (σ w))).map (eval (x w)))
        let new := fun w : W => (waveShear (π w) corr).map (σ w)
        let old := fun w : W => (waveShear (π w) corrOld).map (σ w)
        let marked := fun w : W => (Z * V).map (σ w)
        let E := fun w : W => marked w - original w + sample w * (1 - new w)
        ∀ (ht : ∀ w i j, ‖(original w - sample w) i j‖ ≤ (2:ℝ)^(-40 * prec))
          (hmarked : ∀ w i j, ‖marked w i j‖ ≤ (2:ℝ)^H)
          (hcut : ∀ w i j, ‖(cut w * old w) i j‖ ≤ (2:ℝ)^H),
          let logp := Real.log p / Real.log 2
          let scale := ⌈H / logp⌉₊
          let digits := 2 * scale + ⌈40 * prec / logp⌉₊ + 1
          let budget := (Real.exp (ballThreshold F) * (p:ℝ)^digits / (p:ℝ)^scale)^2
          (∀ w, sample w * new w = cut w * old w) ∧
          ∃ lift : W → Matrix I I F,
            (∀ w i j, IsIntegral ℤ ((p:F)^(2*scale) * lift w i j)) ∧
            ∀ w,
              let Y := (lift w).map (σ w)
              Y.rank ≤ (E w).rank ∧
              (∀ i j, ‖(E w - Y) i j‖ ≤ (2:ℝ)^(-40 * prec)) ∧
              (∀ i j (τ : F →+* ℂ), ‖τ (lift w i j)‖ ≤ ((E w).rank : ℝ) * budget) ∧
              Y.rank * width ≤ loss w * width + 4 * c * Fintype.card I ∧
              (∀ i j (τ : F →+* ℂ), ‖τ (lift w i j)‖ * width ≤
                ((loss w : ℝ) * width + 4 * c * Fintype.card I) * budget) ∧
              ∀ i j, ‖(marked w - (cut w * old w + Y)) i j‖ ≤ (2:ℝ)^(-40 * prec) := by
  classical
  intro K F A B _ _ _ _ _ place _ n N l k _ J m b rem blocks idx jet P Pold hl hz
  intro U jets e unused raw masked corr corrOld p hp _ _ fw H prec hH W L σ π I
  intro Z V₀ original x s weight bad d₀ d₁ c hprec hrows hv hu V loss width
  intro sample cut new old marked E ht hmarked hcut
  have heq : ∀ w, sample w * new w = cut w * old w := by
    intro w
    have h := n9PhysicalCutReceivingResidual J m b rem blocks idx jet P Pold hl hz
      w.val (L w) (σ w) (x w) s (weight w)
    exact h.1.trans h.2.1
  obtain ⟨hr, hV, hU, hE⟩ := n9TwoWidthLiftInputs L σ π Z V₀ U d₀ d₁ c hv hu bad
    original sample cut old hrows H prec hH hprec heq hmarked hcut ht
  exact n9PhysicalGridRankLift J m b rem blocks idx jet P Pold hl hz p fw H prec hH
    Z V original x s weight loss width c hr hV hU ht hE
end Q484.Local
