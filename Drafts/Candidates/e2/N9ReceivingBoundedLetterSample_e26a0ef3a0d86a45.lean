import N9PhysicalLetterMonomialSample
import Q484.Local.DiscLetter
import Q484.ReceivingFull.Alphabet
import Q484.Criterion.DiscMasks
import Q484.Criterion.BoundedExtension
namespace Q484.Local
open scoped CategoryTheory.MonObj Classical Fin.CommRing NumberField
open CategoryTheory AlgebraicGeometry Q484.Main Q484.Division Q484.Readout Q484.Geometry Q484.Arch Q484.Spread Q484.TangentBase Q484.PositiveSection Q484.Smooth Q484.Criterion Q484.ReceivingFull NumberField IsDedekindDomain MvPolynomial
set_option maxHeartbeats 5500000
set_option backward.isDefEq.respectTransparency false
theorem n9ReceivingBoundedLetterSample : open CategoryTheory AlgebraicGeometry Q484.Main Q484.Division Q484.Readout Q484.Geometry Q484.Arch Q484.Spread Q484.TangentBase Q484.Local Q484.PositiveSection Q484.Smooth Q484.Criterion Q484.ReceivingFull NumberField IsDedekindDomain MvPolynomial in
open scoped CategoryTheory.MonObj Classical Fin.CommRing NumberField in
∀ {K F A B : Type} [Field K] [NumberField K] [Field F] [NumberField F] [Algebra K F]
    {place : Ideal (𝓞 K)} [place.IsMaximal] {n N l k : ℕ} [NeZero N]
    {V : AbelianVariety K} {E : VectorExtension V} {ρ : Type} [Fintype ρ]
    {base : fieldSource K ⟶ E.total}
    (h : Fin l ≃ Unit ⊕ (Option (Fin n) × Fin n))
    (C : RegularChart E.total base ρ)
    (label : (Fin n → ZMod N) →+ fieldRows E.total F)
    (Δ : Fin n → Γ(E.total.left,C.U) → Γ(E.total.left,C.U))
    (m₀ order bitsMax d₀ : ℕ) (radius δ prec : ℝ)
    (q : BoundedAlphabet (A × B) k m₀ → MvPolynomial (Unit ⊕ (Option (Fin n) × ρ)) F)
    (b : ↥(primesOverFinset place (𝓞 F)) → Fin n → ZMod N)
    (L : ↥(primesOverFinset place (𝓞 F)) → Type) [∀ v, NormedField (L v)] [∀ v, Algebra F (L v)]
    (x : ∀ v, Fin n → L v) (hx : ∀ v i, ‖x v i‖ ≤ 1),
    let jets := jetIndices l order
    let idx := globalJetOrder (FullGrid (Fin n) N) l order
    let cut := discCutoff bitsMax d₀ order radius δ (2*prec)
    let jet := fun u r j => zeroSpecialize (discLetter h C label (h.symm (.inl ())) (shiftBlock h) Δ (q u) cut order r j)
    let raw := boundedExtension m₀ (fun _ : Unit => fun u => shiftedJet jets idx 1 (jet u)) ()
    let π := fun v => shiftPerm jets idx (discPermutation b v)
    let Ξ := (A × ((Fin k → ℤ) ⊕ Finset (Fin k))) × B
    ∃ support : Ξ → Finset (Fin n →₀ ℕ), ∀ (s : Finset Ξ)
      (hs : ∀ u ∈ s, boundedLetter m₀ u.1.2) (v : ↥(primesOverFinset place (𝓞 F))) (a : Ξ → L v),
      let σ := algebraMap F (L v)
      let S := ∑ w ∈ s, a w • (((waveShear (π v.val) (raw w)).map (MvPolynomial.map σ)).map (eval (x v)))
      let weight := fun t : Fin n →₀ ℕ => ∏ i ∈ t.support, x v i ^ t i
      (∀ p ∈ s.sigma support, ‖a p.1 * weight p.2‖ ≤ ‖a p.1‖) ∧
      S = ∑ p ∈ s.sigma support, (a p.1 * weight p.2) •
        (waveShear (π v.val) ((raw p.1).map (fun r => r.coeff p.2))).map σ := by
  classical
  intro K F A B _ _ _ _ _ place _ n N l k _ V E ρ _ base
  intro h C label Δ m₀ order bitsMax d₀ radius δ prec q b L _ _ x hx
  intro jets idx cut jet raw π Ξ
  let P := fun (w : Ξ) r => letterCoeff (q (boundedPick m₀ w))
    (letterCoordinates C 0 label (h.symm (.inl ())) (Q484.Readout.shiftBlock h) Δ r)
  let removed := fun r => ¬ chartKeep C 0 label r
  let rawFull := fun w : Ξ => shiftedJet jets idx 1 (fun r j => if removed r then 0 else
    zeroSpecialize (discJet h ((r.1.val : F) / N) ⌈(1 : ℝ) * (cut : ℝ)⌉₊ order (P w r) j))
  have same (w : Ξ) (hw : boundedLetter m₀ w.1.2) : raw w = rawFull w := by
    obtain ⟨⟨t,a⟩,r⟩ := w
    change boundedLetter m₀ a at hw
    dsimp only [raw, rawFull]
    rw [boundedExtension_apply _ _ _ _ _ _ hw]
    apply congrArg (shiftedJet jets idx 1)
    funext y j
    by_cases hy : chartKeep C 0 label y <;>
      simp [jet, discLetter, removed, hy, P, boundedPick_apply m₀ t a hw r]
  obtain ⟨support, expand⟩ := n9PhysicalLetterMonomialSample L h order 1 (cut : ℝ) b x hx removed P
  refine ⟨support, ?_⟩
  intro s hs v a σ S weight
  have hsamp := expand s v a
  refine ⟨hsamp.1, ?_⟩
  dsimp only [S, π]
  rw [discPermutation_apply]
  refine Eq.trans ?_ (Eq.trans hsamp.2 ?_)
  · apply Finset.sum_congr rfl
    intro w hw
    rw [same w (hs w hw)]
  · apply Finset.sum_congr rfl
    intro p hp
    rw [same p.1 (hs p.1 (Finset.mem_sigma.mp hp).1)]
end Q484.Local
