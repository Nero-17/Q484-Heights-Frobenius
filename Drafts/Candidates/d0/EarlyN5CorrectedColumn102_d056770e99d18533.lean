import EarlyN5FrequencyBasis101
namespace Q484.CompareFull
open Q484.Smooth Q484.Stopping
open scoped Classical
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192

theorem earlyN5CorrectedColumn102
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
    (r : Fin k × β) (left : Matrix (JetIndex d J × G) (JetIndex d J × G) K)
    (L E : Matrix (JetIndex d J × G) (JetIndex d J × G) ℂ)
    (hleft : left.map τ = frequencyIdeal τ χ q hq (fun a => M a.1) J r
      (activeFrequency (m := m) e pick z r) + L + E) :
    let U := simplexSampleU τ (χ r) J (M r.1) (q r)
    let V := simplexSampleD τ (χ r) J (D r.1) (q r)
    (V * L * U).rank ≤ L.rank ∧
    ∀ f g : JetIndex d J × G,
      (∀ j, ((q r f.2 j).val : ℤ) + (N : ℤ) * (f.1.val j : ℤ) =
        ((q r g.2 j).val : ℤ) + (N : ℤ) * (g.1.val j : ℤ) +
          activeShift (activeEmbedding e pick) z (e.symm (r.1,r.2,j))) →
      ∀ i, (V * (left.map τ - E) * U) i f =
        (1 : Matrix (JetIndex d J × G) (JetIndex d J × G) ℂ) i g + (V * L * U) i f := by
  intro U V
  constructor
  · exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  · intro f g hf i
    have h := (earlyN5FrequencyBasis101 e pick z hz τ χ q hq hχ hqmul hχmul
      M D hDM r L).2 f g hf i
    rw [hleft, add_sub_cancel_right, Matrix.mul_add, Matrix.add_mul, Matrix.add_apply]
    exact congrArg (fun x : ℂ => x + (V * L * U) i f) h
end Q484.CompareFull
