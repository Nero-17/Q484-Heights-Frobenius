import U8DiscJetOuterCoefficientIdentity
import U8RawPoleShiftHeight
import U8WaveMaskedCoefficientMatrix
namespace Q484.Local
open scoped Classical
open Q484.Arch Q484.Tensor Q484.PositiveSection MvPolynomial
set_option maxHeartbeats 6000000 in
theorem u8DiscOuterActualMatrix : (open Q484.Local Q484.PositiveSection Q484.Arch Q484.Tensor MvPolynomial in open scoped Classical in
∀ {F R : Type} [Field F] [NumberField F] [Fintype R] [DecidableEq R]
    {m₀ s₀ n l nGrid N : ℕ} [NeZero N] (y : ℝ)
    (h : Fin l ≃ Unit ⊕ (Option (Fin n) × Fin n))
    (A J : ℕ) (jets : Finset (Fin l → ℕ)) (hj : ∀ i ∈ jets, (∑ k, i k) ≤ J)
    (e : Q484.Readout.FullGrid (Fin nGrid) N ≃ R × ↥jets)
    (π : Equiv.Perm (Q484.Readout.FullGrid (Fin nGrid) N))
    (C : Matrix (R × ↥jets) (R × ↥jets) F)
    (rem : Finset R) (blocks : Finset (Finset R))
    (idx : R ≃ Σ g : ↥blocks ⊕ ↥rem, Fin (greedyWidth rem blocks g))
    (shift : waveDomain m₀ s₀ y → Equiv.Perm R)
    (pole : R → Prop) (x : R → F)
    (P : (Fin (m₀*s₀) × Bool) → ℤ → R → (Fin l → ℕ) → F) (H : ℝ),
    let keep : Finset (Fin n →₀ ℕ) := (discIndices n A).image (fun a => Finsupp.equivFunOnFinite.symm a)
    let b := fun w t r (j : Fin l → ℕ) (u : Fin n →₀ ℕ) => zeroSpecialize
      (∑ k ∈ discIndices l ((∑ i, j i) + ∑ i, u i),
        MvPolynomial.C (P w t r k) * (∏ i, discSubstitution h (x r) i ^ k i).coeff
          (discIndex j (fun i => u i)))
    let actual := fun (w : waveDomain m₀ s₀ y) r j =>
      zeroSpecialize (discJet h (x r) A J (P w.1.1 w.1.2 r) j)
    let move := fun (s : Bool) (w : waveDomain m₀ s₀ y) => if s then shift w else (shift w).symm
    let U := fun s w (t : Fin n →₀ ℕ) =>
      shiftedJet jets e (move s w) (fun r j => (actual w r j).coeff t)
    let M := fun (z : waveDomain m₀ s₀ y × (Fin n →₀ ℕ)) r => Matrix.of fun i j : ↥jets =>
      if j.val ≤ i.val then
        (if pole r then (0 : MvPolynomial (Fin n) F) else actual z.1 r (i.val - j.val)).coeff z.2 else 0
    let unused := fun r => ∃ t : ↥rem, (idx r).1 = Sum.inr t
    let masked := fun z r => Sum.elim (fun _ : ↥blocks => M z r)
      (fun _ : ↥rem => (0 : Matrix ↥jets ↥jets F)) (idx r).1
    let raw := fun w : waveDomain m₀ s₀ y =>
      (polyGridJet jets (fun r j => ∑ u ∈ keep,
        (if pole r ∨ unused r then 0 else b w.1.1 w.1.2 r j u) * monomial u (1 : F))).submatrix e e
    let coeffMatrix := fun z : waveDomain m₀ s₀ y × (Fin n →₀ ℕ) =>
      ((raw z.1).map (fun p => p.coeff z.2)).submatrix e.symm e.symm
    (∀ w r (i j : ↥jets), actual w r (i.val - j.val) =
      ∑ u ∈ keep, b w.1.1 w.1.2 r (i.val - j.val) u * monomial u (1 : F)) ∧
    (∀ z, coeffMatrix z = u8RowMatrix (masked z) ∧
      waveShear π ((coeffMatrix z).submatrix e e) * waveShear π (C.submatrix e e) =
      waveShear π ((u8RowMatrix (masked z)).submatrix e e) * waveShear π (C.submatrix e e)) ∧
    ((∀ r, ¬ pole r → jointEnvelope (K := F)
      (fun q => ∃ s w t i j, (move s w).symm (e i).1 = r ∧ U s w t i j = q) H) →
      0 ≤ H → ∀ r, groupRankHeight (F := F) (fun q => ∃ z i j, M z r i j = q) (H / Real.log 2))) := by
  classical
  intro F R _ _ _ _ m₀ s₀ n l nGrid N _ y h A J jets hj e π C rem blocks idx shift pole x P H
    keep b actual move U M unused masked raw coeffMatrix
  let trunc := fun (w : waveDomain m₀ s₀ y) r j =>
    ∑ u ∈ keep, b w.1.1 w.1.2 r j u * monomial u (1 : F)
  have heq (w : waveDomain m₀ s₀ y) (r : R) (i j : ↥jets) :
      actual w r (i.val - j.val) = trunc w r (i.val - j.val) := by
    have hle : (∑ k, (i.val - j.val) k) ≤ J := by
      apply le_trans _ (hj i.val i.property)
      exact Finset.sum_le_sum fun k _ => Nat.sub_le (i.val k) (j.val k)
    exact (u8DiscJetOuterCoefficientIdentity h (x r) (P w.1.1 w.1.2 r) A J
      (i.val - j.val) hle).2
  let M' := fun (z : waveDomain m₀ s₀ y × (Fin n →₀ ℕ)) r => Matrix.of fun i j : ↥jets =>
    if j.val ≤ i.val then
      (if pole r then (0 : MvPolynomial (Fin n) F) else trunc z.1 r (i.val - j.val)).coeff z.2 else 0
  have hM : M = M' := by
    funext z r
    ext i j
    simp only [M, M', Matrix.of_apply, heq]
  refine ⟨heq, ?_, ?_⟩
  · intro z
    unfold masked
    rw [hM]
    exact u8WaveMaskedCoefficientMatrix (m₀ := m₀) (s₀ := s₀) y jets e π C rem blocks idx pole b keep z
  · intro henv hH
    let U' := fun s w (t : Fin n →₀ ℕ) =>
      shiftedJet jets e (move s w) (fun r j => (trunc w r j).coeff t)
    have hU : U = U' := by
      funext s w t
      ext i j
      simp only [U, U', shiftedJet, Matrix.of_apply, heq]
    rw [hU] at henv
    rw [hM]
    exact (u8RawPoleShiftHeight (m₀ := m₀) (s₀ := s₀) y jets e shift pole b keep H henv hH).2.2
end Q484.Local
