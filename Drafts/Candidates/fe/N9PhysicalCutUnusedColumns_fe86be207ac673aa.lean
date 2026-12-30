import Q484.Readout.GridInterface
import N9PhysicalUnusedShearRank
import Q484.Criterion.BoundedExtension
import Q484.Criterion.DiscMasks
namespace Q484.Local
open scoped Classical Fin.CommRing NumberField
open Q484.Arch Q484.Smooth Q484.Readout Q484.Criterion NumberField IsDedekindDomain MvPolynomial
set_option maxHeartbeats 5000000
theorem n9PhysicalCutUnusedColumns : open Q484.Arch Q484.Local Q484.Smooth Q484.Readout Q484.Criterion NumberField IsDedekindDomain MvPolynomial in
open scoped Classical Fin.CommRing NumberField in
∀ {K F A B : Type} [Field K] [NumberField K] [Field F] [NumberField F] [Algebra K F]
    {place : Ideal (𝓞 K)} [place.IsMaximal] {n N l k : ℕ} [NeZero N] (J m : ℕ)
    (b : ↥(primesOverFinset place (𝓞 F)) → Fin n → ZMod N)
    (rem : Finset (FullGrid (Fin n) N)) (blocks : Finset (Finset (FullGrid (Fin n) N)))
    (idx : FullGrid (Fin n) N ≃ Σ g : ↥blocks ⊕ ↥rem, Fin (greedyWidth rem blocks g))
    (jet : BoundedAlphabet (A × B) k m → FullGrid (Fin n) N → (Fin l → ℕ) → MvPolynomial (Fin n) F),
    let jets := jetIndices l J
    let e := globalJetOrder (FullGrid (Fin n) N) l J
    let unused := fun r => ∃ t : ↥rem, (idx r).1 = Sum.inr t
    let raw := boundedExtension m (fun _ : Unit => fun u => shiftedJet jets e 1 (jet u)) ()
    let masked := boundedExtension m (fun _ : Unit => fun u => shiftedJet jets e 1
      (fun r j => if unused r then 0 else jet u r j)) ()
    ∀ (v : Ideal (𝓞 F)) (L : Type) [Field L] (σ : F →+* L) (x : Fin n → L),
      let π := shiftPerm jets e (discPermutation b v)
      let sample := fun u => ((waveShear π (raw u)).map (MvPolynomial.map σ)).map (eval x)
      let cut := fun u => ((waveShear π (masked u)).map (MvPolynomial.map σ)).map (eval x)
      (∀ u i j, cut u i j = if unused (π j).2 then 0 else sample u i j) ∧
      ∀ (s : Finset ((A × ((Fin k → ℤ) ⊕ Finset (Fin k))) × B))
        (weight : (A × ((Fin k → ℤ) ⊕ Finset (Fin k))) × B → L),
        ∀ i j, unused (π j).2 → (∑ u ∈ s, weight u • cut u) i j = 0 := by
  classical
  intro K F A B _ _ _ _ _ place _ n N l k _ J m b rem blocks idx jet
  intro jets e unused raw masked v L _ σ x π sample cut
  have pi (j : JetIndex l J × FullGrid (Fin n) N) :
      (e (π j)).1 = (π j).2 := by
    simp [e, globalJetOrder]
  have cols : ∀ u i j, cut u i j = if unused (π j).2 then 0 else sample u i j := by
    intro u i j
    by_cases hl : boundedLetter m u.1.2
    · by_cases hu : unused (π j).2 <;>
        simp [cut, sample, raw, masked, boundedExtension, hl, waveShear, shiftedJet, pi, hu]
    · simp [cut, sample, raw, masked, boundedExtension, hl, waveShear]
  refine ⟨cols, ?_⟩
  intro s weight i j hj
  simp [Matrix.sum_apply, cols, hj]
end Q484.Local
