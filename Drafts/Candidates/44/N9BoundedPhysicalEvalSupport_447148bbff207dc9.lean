import Q484.Readout.GridInterface
import N9PhysicalUnusedShearRank
import Q484.Criterion.BoundedExtension
import Q484.Criterion.DiscMasks
namespace Q484.Local
open scoped Classical Fin.CommRing NumberField
open Q484.Arch Q484.Smooth Q484.Readout Q484.Criterion NumberField IsDedekindDomain MvPolynomial
set_option maxHeartbeats 5000000
theorem n9BoundedPhysicalEvalSupport : open Q484.Arch Q484.Local Q484.Smooth Q484.Readout Q484.Criterion NumberField IsDedekindDomain MvPolynomial in
open scoped Classical Fin.CommRing NumberField in
∀ {K F A B : Type} [Field K] [NumberField K] [Field F] [NumberField F] [Algebra K F]
    {place : Ideal (𝓞 K)} [place.IsMaximal] {n N l k : ℕ} [NeZero N] (J m : ℕ)
    (b : ↥(primesOverFinset place (𝓞 F)) → Fin n → ZMod N)
    (rem : Finset (FullGrid (Fin n) N)) (blocks : Finset (Finset (FullGrid (Fin n) N)))
    (idx : FullGrid (Fin n) N ≃ Σ g : ↥blocks ⊕ ↥rem, Fin (greedyWidth rem blocks g))
    (jet : BoundedAlphabet (A × B) k m → FullGrid (Fin n) N → (Fin l → ℕ) → MvPolynomial (Fin n) F)
    (U : Matrix (FullGrid (Fin n) N × JetIndex l J) (FullGrid (Fin n) N × JetIndex l J) F),
    let jets := jetIndices l J
    let e := globalJetOrder (FullGrid (Fin n) N) l J
    let unused := fun r => ∃ t : ↥rem, (idx r).1 = Sum.inr t
    let raw := boundedExtension m (fun _ : Unit => fun u => shiftedJet jets e 1 (jet u)) ()
    let masked := boundedExtension m (fun _ : Unit => fun u => shiftedJet jets e 1
      (fun r j => if unused r then 0 else jet u r j)) ()
    let corr := U.submatrix Prod.swap Prod.swap
    ∀ (v : Ideal (𝓞 F)) (L : Type) [Field L] (σ : F →+* L) (x : Fin n → L),
      let π := shiftPerm jets e (discPermutation b v)
      let C₁ := (waveShear π corr).map σ
      let sample := fun u => ((waveShear π (raw u)).map (MvPolynomial.map σ)).map (eval x)
      let cut := fun u => ((waveShear π (masked u)).map (MvPolynomial.map σ)).map (eval x)
      let deleted := Finset.univ.image (fun z : JetIndex l J × ↥rem =>
        (z.1, (discPermutation b v).symm (idx.symm ⟨.inr z.2, (0 : Fin 1)⟩)))
      (∀ u i j, cut u i j = if i ∈ deleted then 0 else sample u i j) ∧
      ∀ (s : Finset ((A × ((Fin k → ℤ) ⊕ Finset (Fin k))) × B))
        (weight : (A × ((Fin k → ℤ) ⊕ Finset (Fin k))) × B → L),
        (((∑ u ∈ s, weight u • sample u) - ∑ u ∈ s, weight u • cut u) * C₁).rank ≤
          rem.card * Fintype.card (JetIndex l J) := by
  classical
  intro K F A B _ _ _ _ _ place _ n N l k _ J m b rem blocks idx jet U
  intro jets e unused raw masked corr v L _ σ x π C₁ sample cut deleted
  have h := n9PhysicalUnusedShearRank (F := F) (W := Unit) (l := l) J
    (discPermutation b v) rem blocks idx (fun _ _ _ => 0)
  have card : deleted.card = rem.card * Fintype.card (JetIndex l J) := h.1
  have tag (i : JetIndex l J × FullGrid (Fin n) N) :
      i ∈ deleted ↔ unused (discPermutation b v i.2) := h.2.1 i
  have pi (j : JetIndex l J × FullGrid (Fin n) N) :
      (e (π j)).1 = discPermutation b v j.2 := by
    simp [π, shiftPerm, e, globalJetOrder]
  have rows : ∀ u i j, cut u i j = if i ∈ deleted then 0 else sample u i j := by
    intro u i j
    simp only [tag i]
    by_cases hl : boundedLetter m u.1.2
    · by_cases he : discPermutation b v i.2 = discPermutation b v j.2
      · by_cases hu : unused (discPermutation b v j.2)
        · simp [cut, sample, raw, masked, boundedExtension, hl, waveShear, shiftedJet, pi, he, hu]
        · simp [cut, sample, raw, masked, boundedExtension, hl, waveShear, shiftedJet, pi, he, hu]
      · simp [cut, sample, raw, masked, boundedExtension, hl, waveShear, shiftedJet, pi, he]
    · simp [cut, sample, raw, masked, boundedExtension, hl, waveShear]
  refine ⟨rows, ?_⟩
  intro s weight
  rw [← card]
  apply Matrix.rank_le_card_of_support_subset _ deleted
  rw [Function.support_subset_iff']
  intro i hi
  change i ∉ deleted at hi
  have eq : ∀ u k, cut u i k = sample u i k := by
    intro u k
    exact (rows u i k).trans (if_neg hi)
  funext j
  simp [Matrix.mul_apply, Matrix.sum_apply, eq]
end Q484.Local
