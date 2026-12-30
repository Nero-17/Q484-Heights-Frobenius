import Q484.CompareFull.ExpandAlphabet
import Q484.CompareFull.PrincipalSize
namespace Q484.CompareFull
open Q484.Smooth Q484.Stopping
open scoped Classical
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192

theorem earlyN5FrequencyBasis101
    {k d m slots J N : ℕ} [NeZero N] {β G K : Type}
    [Field K] [CharZero K] [Fintype β] [DecidableEq β]
    [Group G] [Fintype G] [DecidableEq G]
    (e : Fin slots ≃ Fin k × β × Fin d) (pick : Fin k → β × Fin d)
    (z : Fin k → ℤ) (hz : ∀ a, (z a).natAbs ≤ m)
    (τ : K →+* ℂ) (χ : Fin k × β → G → G →* Kˣ)
    (q : Fin k × β → G → Fin d → ZMod N) (hq : ∀ r, Function.Bijective (q r))
    (hχ : ∀ r, Function.Injective (χ r))
    (hqmul : ∀ r a b, q r (a*b) = q r a + q r b)
    (hχmul : ∀ r a b, χ r (a*b) = χ r a * χ r b)
    (M D : Fin k → Matrix (Fin d) (Fin d) ℂ) (hDM : ∀ a, D a * M a = 1)
    (r : Fin k × β) (mat : Matrix (JetIndex d J × G) (JetIndex d J × G) ℂ) :
    let U := simplexSampleU τ (χ r) J (M r.1) (q r)
    let V := simplexSampleD τ (χ r) J (D r.1) (q r)
    let A := frequencyIdeal τ χ q hq (fun a => M a.1) J r
      (activeFrequency (m := m) e pick z r)
    (A = U * mat * V ↔ V * A * U = mat) ∧
    ∀ f g : JetIndex d J × G,
      (∀ j, ((q r f.2 j).val : ℤ) + (N : ℤ) * (f.1.val j : ℤ) =
        ((q r g.2 j).val : ℤ) + (N : ℤ) * (g.1.val j : ℤ) +
          activeShift (activeEmbedding e pick) z (e.symm (r.1,r.2,j))) →
      ∀ i, (V * A * U) i f = (1 : Matrix (JetIndex d J × G) (JetIndex d J × G) ℂ) i g := by
  intro U V A
  obtain ⟨hQ,_,_⟩ := simplexFourier τ (χ r) (hχ r)
  have inv : V * U = 1 ∧ U * V = 1 :=
    multiSample_inverse (simplexP τ (χ r)) (simplexQ τ (χ r))
      (fun g (i : JetIndex d J) => simplexNode (M r.1) (q r g) i)
      (fun g => simplexInverse (J := J) (simplexInterpolant (D r.1) (q r g))) hQ
      (fun g => simplexInterpolant_inverse (M r.1) (D r.1) (hDM r.1) (q r g))
  constructor
  · constructor
    · intro h
      rw [h, Matrix.mul_assoc V _ U, Matrix.mul_assoc (U * mat) V U, inv.1, Matrix.mul_one,
        ← Matrix.mul_assoc, inv.1, Matrix.one_mul]
    · intro h
      rw [← h, ← Matrix.mul_assoc U (V * A) U,
        Matrix.mul_assoc _ U V, inv.2, Matrix.mul_one, ← Matrix.mul_assoc, inv.2, Matrix.one_mul]
  · intro f g hf i
    have shift (j) : (A * U) j f = U j g := by
      refine globalShiftLetter_column τ (χ r) J (M r.1) (q r) _ _ f g ?_ ?_ j
      · exact simplexP_shift τ (χ r) (q r) (hq r) (hqmul r) (hχmul r)
          (globalShiftResidue_one (q r) (activeFrequency (m := m) e pick z r).val
            (f := f) (f' := g) (by simpa only [activeFrequency_val e pick z hz] using hf))
      · exact globalShiftNode_one (M r.1) (q r) (activeFrequency (m := m) e pick z r).val
          (f := f) (f' := g) (by simpa only [activeFrequency_val e pick z hz] using hf)
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    simp only [shift]
    change (V * U) i g = _
    rw [inv.1]
end Q484.CompareFull
