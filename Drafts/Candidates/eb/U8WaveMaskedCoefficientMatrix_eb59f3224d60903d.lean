import U8FixedCorrectionOffsetHeight
import AtlasN9OffsetTaylorFW
import Q484.Tensor.UniformWave
namespace Q484.Local
open scoped Classical
open Q484.Arch Q484.Tensor MvPolynomial
set_option maxHeartbeats 2000000 in
theorem u8WaveMaskedCoefficientMatrix : (open scoped Classical in
open Q484.Arch Q484.Local Q484.Tensor MvPolynomial in
∀ {F X R : Type} [Field F] [Fintype R] [DecidableEq R]
    {m₀ s₀ n N d : ℕ} [NeZero N] (y : ℝ)
    (jets : Finset (Fin d → ℕ))
    (e : Q484.Readout.FullGrid (Fin n) N ≃ R × ↥jets)
    (π : Equiv.Perm (Q484.Readout.FullGrid (Fin n) N))
    (C : Matrix (R × ↥jets) (R × ↥jets) F)
    (rem : Finset R) (blocks : Finset (Finset R))
    (idx : R ≃ Σ g : ↥blocks ⊕ ↥rem, Fin (greedyWidth rem blocks g))
    (pole : R → Prop)
    (b : (Fin (m₀*s₀) × Bool) → ℤ → R → (Fin d → ℕ) → (X →₀ ℕ) → MvPolynomial X F)
    (keep : Finset (X →₀ ℕ)),
    let unused := fun r => ∃ t : ↥rem, (idx r).1 = Sum.inr t
    let trunc := fun (w : waveDomain m₀ s₀ y) r k =>
      ∑ a ∈ keep, b w.1.1 w.1.2 r k a * monomial a (1 : F)
    let M := fun (z : waveDomain m₀ s₀ y × (X →₀ ℕ)) r => Matrix.of fun i j : ↥jets =>
      if j.val ≤ i.val then
        (if pole r then (0 : MvPolynomial X F) else trunc z.1 r (i.val - j.val)).coeff z.2 else 0
    let masked := fun z r => Sum.elim (fun _ : ↥blocks => M z r)
      (fun _ : ↥rem => (0 : Matrix ↥jets ↥jets F)) (idx r).1
    let raw := fun w : waveDomain m₀ s₀ y =>
      (polyGridJet jets (fun r k => ∑ a ∈ keep,
        (if pole r ∨ unused r then 0 else b w.1.1 w.1.2 r k a) * monomial a (1 : F))).submatrix e e
    let coeffMatrix := fun z : waveDomain m₀ s₀ y × (X →₀ ℕ) =>
      ((raw z.1).map (fun p => p.coeff z.2)).submatrix e.symm e.symm
    ∀ z, coeffMatrix z = u8RowMatrix (masked z) ∧
      waveShear π ((coeffMatrix z).submatrix e e) * waveShear π (C.submatrix e e) =
      waveShear π ((u8RowMatrix (masked z)).submatrix e e) * waveShear π (C.submatrix e e)) := by
  classical
  intro F X R _ _ _ m₀ s₀ n N d _ y jets e π C rem blocks idx pole b keep
    unused trunc M masked raw coeffMatrix z
  have hmask (r : R) : masked z r = if unused r then 0 else M z r := by
    cases h : (idx r).1 with
    | inl l => simp [masked, unused, h]
    | inr t => simp [masked, unused, h]
  have hcoeff : coeffMatrix z = u8RowMatrix (masked z) := by
    ext i j
    simp only [coeffMatrix, Matrix.submatrix_apply, Matrix.map_apply, raw,
      Equiv.apply_symm_apply, polyGridJet, Matrix.of_apply, u8RowMatrix]
    by_cases h : i.1 = j.1
    · rw [hmask]
      by_cases hu : unused j.1
      · simp [h, hu]
      · by_cases hp : pole j.1
        · by_cases hk : j.2.val ≤ i.2.val <;> simp [h, hu, hp, M, hk]
        · by_cases hk : j.2.val ≤ i.2.val <;> simp [h, hu, hp, M, hk, trunc]
    · simp [h]
  exact ⟨hcoeff, by rw [hcoeff]⟩
end Q484.Local
