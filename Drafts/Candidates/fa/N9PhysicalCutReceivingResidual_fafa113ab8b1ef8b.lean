import N9PhysicalZeroRightEval
import N9PhysicalCutUnusedColumns
import N9ZeroRightShearBound
import Q484.Local.Replacement
namespace Q484.Local
open scoped Classical Fin.CommRing NumberField
theorem n9PhysicalCutReceivingResidual : open Q484.Arch Q484.Local Q484.Smooth Q484.Readout Q484.Criterion NumberField IsDedekindDomain MvPolynomial in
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
    ∀ (v : Ideal (𝓞 F)) (L : Type) [NormedField L] (σ : F →+* L) (x : Fin n → L),
      let π := shiftPerm jets e (discPermutation b v)
      let C₁ := (waveShear π corr).map σ
      let sample := fun u => ((waveShear π (raw u)).map (MvPolynomial.map σ)).map (eval x)
      let cut := fun u => ((waveShear π (masked u)).map (MvPolynomial.map σ)).map (eval x)
      let Uold := sumGrid (gridBlockIndex idx (JetIndex l J)) Pold
      let Cold := (waveShear π (Uold.submatrix Prod.swap Prod.swap)).map σ
      ∀ (s : Finset ((A × ((Fin k → ℤ) ⊕ Finset (Fin k))) × B))
        (weight : (A × ((Fin k → ℤ) ⊕ Finset (Fin k))) × B → L),
        let S := ∑ u ∈ s, weight u • sample u
        let T := ∑ u ∈ s, weight u • cut u
        S * C₁ = T * C₁ ∧ T * C₁ = T * Cold ∧
        ∀ (Z original lift : Matrix (JetIndex l J × FullGrid (Fin n) N)
          (JetIndex l J × FullGrid (Fin n) N) L),
          Z - (T * Cold + lift) =
            original - S + ((Z - original + S * (1 - C₁)) - lift) := by
  classical
  intro K F A B _ _ _ _ _ place _ n N l k _ J m b rem blocks idx jet P Pold hl hz
  intro U jets e unused raw masked corr v L _ σ x π C₁ sample cut Uold Cold s weight S T
  have h₁ : S * C₁ = T * C₁ :=
    (n9PhysicalZeroRightEval J m b rem blocks idx jet P hz v L σ x).2.2.2 s weight
  have hzero := (n9PhysicalCutUnusedColumns J m b rem blocks idx jet v L σ x).2 s weight
  have h₂ : T * C₁ = T * Cold := by
    let E := gridBlockIndex idx (Q484.Smooth.JetIndex l J)
    ext i j
    rw [Matrix.mul_apply, Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro k' _
    by_cases hk : unused (π k').2
    · have ht : T i k' = 0 := hzero i k' hk
      rw [ht, zero_mul, zero_mul]
    · have he : C₁ k' j = Cold k' j := by
        change σ (sumGrid E P (π k').swap (π j).swap) =
          σ (sumGrid E Pold (π k').swap (π j).swap)
        obtain ⟨⟨g,y⟩,hy⟩ := E.symm.surjective (π k').swap
        obtain ⟨⟨g',z⟩,hz'⟩ := E.symm.surjective (π j).swap
        rw [← hy, ← hz']
        by_cases hg : g = g'
        · subst g'
          rw [sumGrid_diag, sumGrid_diag]
          cases g with
          | inl a => rw [hl]
          | inr r =>
            exfalso
            apply hk
            refine ⟨r, ?_⟩
            have hh := congrArg Prod.fst hy
            change idx.symm ⟨Sum.inr r, y.1⟩ = (π k').2 at hh
            rw [← hh, idx.apply_symm_apply]
        · rw [sumGrid_offdiag E P hg y z, sumGrid_offdiag E Pold hg y z]
      rw [he]
  refine ⟨h₁, h₂, ?_⟩
  intro Z original lift
  rw [← h₂, ← h₁]
  exact replacement_error_identity Z original S C₁ lift
end Q484.Local
