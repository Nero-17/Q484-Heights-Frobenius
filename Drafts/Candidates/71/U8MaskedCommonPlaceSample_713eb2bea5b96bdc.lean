import U8WaveMaskedCoefficientMatrix
import U8WaveSampleFiniteSupport
namespace Q484.Local
open scoped Classical
open Q484.Arch Q484.Tensor MvPolynomial
set_option maxHeartbeats 6000000 in
theorem u8MaskedCommonPlaceSample : (open scoped Classical in
open Q484.Arch Q484.Local Q484.Tensor MvPolynomial in
∀ {F X R V : Type} [Field F] [Fintype R] [DecidableEq R]
    {m₀ s₀ n N d : ℕ} [NeZero N] (y : ℝ)
    (jets : Finset (Fin d → ℕ))
    (e : Q484.Readout.FullGrid (Fin n) N ≃ R × ↥jets)
    (π : V → Equiv.Perm (Q484.Readout.FullGrid (Fin n) N))
    (C : Matrix (R × ↥jets) (R × ↥jets) F)
    (rem : Finset R) (blocks : Finset (Finset R))
    (idx : R ≃ Σ g : ↥blocks ⊕ ↥rem, Fin (greedyWidth rem blocks g))
    (pole : R → Prop)
    (b : (Fin (m₀*s₀) × Bool) → ℤ → R → (Fin d → ℕ) → (X →₀ ℕ) → MvPolynomial X F)
    (keep : Finset (X →₀ ℕ))
    (K : V → Type) [∀ v, NormedField (K v)] [∀ v, Algebra F (K v)]
    (x : ∀ v, X → K v) (hx : ∀ v i, ‖x v i‖ ≤ 1),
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
    let rows := fun z => (u8RowMatrix (masked z)).submatrix e e
    let sample := fun v w => (waveShear (π v) (raw w)).map (MvPolynomial.map (algebraMap F (K v)))
    let weight := fun v (z : waveDomain m₀ s₀ y × (X →₀ ℕ)) =>
      ∏ i ∈ z.2.support, x v i ^ z.2 i
    let correction := fun v => (waveShear (π v) (C.submatrix e e)).map (algebraMap F (K v))
    ∀ w : waveDomain m₀ s₀ y,
      ∃ support : Finset (waveDomain m₀ s₀ y × (X →₀ ℕ)),
      (∀ z ∈ support, z.1 = w) ∧
      (∀ v z, ‖weight v z‖ ≤ 1) ∧
      (∀ v, sample v w = (waveShear (π v)
        ((polyGridJet jets (fun r k => ∑ u ∈ keep,
          (if pole r ∨ unused r then 0 else b w.1.1 w.1.2 r k u) * monomial u (1 : F))).submatrix e e)).map
          (MvPolynomial.map (algebraMap F (K v)))) ∧
      (∀ v, (sample v w).map (eval (x v)) =
        ∑ z ∈ support, weight v z • (waveShear (π v) (rows z)).map (algebraMap F (K v))) ∧
      ∀ v, (sample v w).map (eval (x v)) * correction v =
        ∑ z ∈ support, weight v z •
          ((waveShear (π v) (rows z)).map (algebraMap F (K v)) * correction v)) := by
  classical
  intro F X R V _ _ _ m₀ s₀ n N d _ y jets e π C rem blocks idx pole b keep K _ _ x hx
    unused trunc M masked raw rows sample weight correction w
  let support := (Finset.univ.biUnion fun i : Q484.Readout.FullGrid (Fin n) N =>
    Finset.univ.biUnion fun j : Q484.Readout.FullGrid (Fin n) N =>
      (raw w i j).support).image (fun a => (w,a))
  have hs := u8WaveSampleFiniteSupport (m₀ := m₀) (s₀ := s₀) y K jets e e π C
    (fun a t r k u => if pole r ∨ unused r then 0 else b a t r k u) keep x hx w
  let alt := fun z : waveDomain m₀ s₀ y × (X →₀ ℕ) =>
    (((raw z.1).map (fun p => p.coeff z.2)).submatrix e.symm e.symm).submatrix e e
  have hr (v : V) : alt = rows := by
    funext z
    exact congrArg (fun A : Matrix (R × ↥jets) (R × ↥jets) F => A.submatrix e e)
      (u8WaveMaskedCoefficientMatrix (m₀ := m₀) (s₀ := s₀) y jets e (π v) C rem blocks idx pole b keep z).1
  refine ⟨support, hs.1, hs.2.1, fun _ => rfl, ?_, ?_⟩
  · intro v
    rw [← hr v]
    exact hs.2.2.1 v
  · intro v
    rw [← hr v]
    exact hs.2.2.2 v
end Q484.Local
