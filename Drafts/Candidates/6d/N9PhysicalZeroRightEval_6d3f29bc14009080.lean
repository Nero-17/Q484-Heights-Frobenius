import Q484.Local.GridBlocks
import Q484.Readout.GridInterface
import N9PhysicalUnusedShearRank
import Q484.Criterion.BoundedExtension
import Q484.Criterion.DiscMasks
namespace Q484.Local
open scoped Classical Fin.CommRing NumberField
open Q484.Arch Q484.Smooth Q484.Readout Q484.Criterion NumberField IsDedekindDomain MvPolynomial
set_option maxHeartbeats 5000000
theorem n9PhysicalZeroRightEval : open Q484.Arch Q484.Local Q484.Smooth Q484.Readout Q484.Criterion NumberField IsDedekindDomain MvPolynomial in
open scoped Classical Fin.CommRing NumberField in
∀ {K F A B : Type} [Field K] [NumberField K] [Field F] [NumberField F] [Algebra K F]
    {place : Ideal (𝓞 K)} [place.IsMaximal] {n N l k : ℕ} [NeZero N] (J m : ℕ)
    (b : ↥(primesOverFinset place (𝓞 F)) → Fin n → ZMod N)
    (rem : Finset (FullGrid (Fin n) N)) (blocks : Finset (Finset (FullGrid (Fin n) N)))
    (idx : FullGrid (Fin n) N ≃ Σ g : ↥blocks ⊕ ↥rem, Fin (greedyWidth rem blocks g))
    (jet : BoundedAlphabet (A × B) k m → FullGrid (Fin n) N → (Fin l → ℕ) → MvPolynomial (Fin n) F)
    (P : ∀ g, Matrix (Fin (greedyWidth rem blocks g) × JetIndex l J)
      (Fin (greedyWidth rem blocks g) × JetIndex l J) F)
    (hz : ∀ r : ↥rem, P (.inr r) = 0),
    let U := sumGrid (gridBlockIndex idx (JetIndex l J)) P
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
      (∀ u i j, sample u i j ≠ 0 → discPermutation b v i.2 = discPermutation b v j.2) ∧
      (∀ i, unused (discPermutation b v i.2) → ∀ j, C₁ i j = 0) ∧
      (∀ u, sample u * C₁ = cut u * C₁) ∧
      ∀ (s : Finset ((A × ((Fin k → ℤ) ⊕ Finset (Fin k))) × B))
        (weight : (A × ((Fin k → ℤ) ⊕ Finset (Fin k))) × B → L),
        (∑ u ∈ s, weight u • sample u) * C₁ = (∑ u ∈ s, weight u • cut u) * C₁ := by
  classical
  intro K F A B _ _ _ _ _ place _ n N l k _ J m b rem blocks idx jet P hz
  intro U jets e unused raw masked corr v L _ σ x π C₁ sample cut
  have pi (j : JetIndex l J × FullGrid (Fin n) N) :
      (e (π j)).1 = discPermutation b v j.2 := by
    simp [π, shiftPerm, e, globalJetOrder]
  have supp : ∀ u i j, sample u i j ≠ 0 → discPermutation b v i.2 = discPermutation b v j.2 := by
    intro u i j h
    by_contra he
    apply h
    by_cases hl : boundedLetter m u.1.2 <;>
      simp [sample,raw,boundedExtension,hl,waveShear,shiftedJet,pi,he]
  have hu (a z : FullGrid (Fin n) N × JetIndex l J) (h : unused a.1) : U a z = 0 := by
    let E := gridBlockIndex idx (JetIndex l J)
    change sumGrid E P a z = 0
    obtain ⟨⟨g,y⟩,rfl⟩ := E.symm.surjective a
    obtain ⟨⟨g',y'⟩,rfl⟩ := E.symm.surjective z
    by_cases he : g = g'
    · subst g'
      rw [sumGrid_diag]
      obtain ⟨r,hr⟩ := h
      change (idx (idx.symm ⟨g,y.1⟩)).1 = Sum.inr r at hr
      rw [idx.apply_symm_apply] at hr
      change g = Sum.inr r at hr
      subst g
      rw [hz]
      rfl
    · exact sumGrid_offdiag E P he y y'
  have zero : ∀ i, unused (discPermutation b v i.2) → ∀ j, C₁ i j = 0 := by
    intro i h j
    change σ (U (π i).swap (π j).swap) = 0
    rw [hu _ _ (by simpa [π,shiftPerm,e,globalJetOrder] using h),map_zero]
  have eq : ∀ u, sample u * C₁ = cut u * C₁ := by
    intro u
    ext i j
    rw [Matrix.mul_apply,Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro a _
    by_cases h : unused (discPermutation b v a.2)
    · rw [zero a h j,mul_zero,mul_zero]
    · have same : sample u i a = cut u i a := by
        by_cases hl : boundedLetter m u.1.2 <;>
          simp [sample,cut,raw,masked,boundedExtension,hl,waveShear,shiftedJet,pi,h]
      rw [same]
  refine ⟨supp,zero,eq,?_⟩
  intro s weight
  rw [Finset.sum_mul,Finset.sum_mul]
  simp only [Matrix.smul_mul,eq]
end Q484.Local
