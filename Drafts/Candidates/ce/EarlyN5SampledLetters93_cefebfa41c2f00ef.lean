import EarlyN5SampleSupport82
import EarlyN5RectEndpoints88
namespace Q484.Smooth
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 4000000

theorem earlyN5SampledLetters93 {K I Ξ : Type} [Field K] [Fintype I] [DecidableEq I]
    {m k b s : ℕ} (σ : K →+* ℂ)
    (encode : Fin (b*s) × Bool → ((Fin k → ℤ) ⊕ Finset (Fin k)) → Ξ)
    (Z : Bool → Ξ → Matrix I I K)
    (B loss error cap : ℝ) (hb : 0 ≤ B) (hl : 0 ≤ loss) (he : 0 ≤ error)
    (hbase : ∀ t l, boundedLetter m l → ∀ i j, ‖σ (Z false (encode t l) i j)‖ ≤ B)
    (hshift : ∀ t (v : Fin k → ℤ), (∀ i, (v i).natAbs ≤ m) → ∀ i j,
      ‖σ (Z false (encode t (.inl v)) i j) - σ (Z true (encode t (.inl v)) i j)‖ ≤ loss * error)
    (hmask : ∀ t (a : Finset (Fin k)) i j,
      ‖σ (Z false (encode t (.inr a)) i j) - σ (Z true (encode t (.inr a)) i j)‖ ≤ loss * error) :
    let M := max 1 (max cap ((Fintype.card I : ℝ) * (B + loss * error)))
    1 ≤ M ∧ cap ≤ M ∧
    (∀ c t l, boundedLetter m l → ‖(Z c (encode t l)).map σ‖ ≤ M) ∧
    ∀ t l, boundedLetter m l →
      ‖(Z false (encode t l)).map σ - (Z true (encode t l)).map σ‖ ≤
        ((Fintype.card I : ℝ) * loss) * error := by
  intro M
  have square (A : Matrix I I ℂ) (a : ℝ) (ha : 0 ≤ a) (h : ∀ i j, ‖A i j‖ ≤ a) :
      ‖A‖ ≤ (Fintype.card I : ℝ) * a := by
    have h' := Q484.Compression.earlyN5RectEntry88 A a ha h
    rwa [← mul_assoc, ← sq, Real.sq_sqrt (by positivity)] at h'
  have diff : ∀ t l, boundedLetter m l → ∀ i j,
      ‖σ (Z false (encode t l) i j) - σ (Z true (encode t l) i j)‖ ≤ loss * error := by
    intro t l h
    cases l with
    | inl v => exact hshift t v h
    | inr a => exact hmask t a
  refine ⟨le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _), ?_, ?_⟩
  · intro c t l h
    refine le_trans (square _ (B + loss * error) (by positivity) ?_)
      ((le_max_right _ _).trans (le_max_right _ _))
    intro i j
    change ‖σ (Z c (encode t l) i j)‖ ≤ _
    cases c with
    | false => exact (hbase t l h i j).trans (le_add_of_nonneg_right (by positivity))
    | true =>
      have e := norm_sub_le (σ (Z false (encode t l) i j))
        (σ (Z false (encode t l) i j) - σ (Z true (encode t l) i j))
      rw [sub_sub_cancel] at e
      exact e.trans (add_le_add (hbase t l h i j) (diff t l h i j))
  · intro t l h
    rw [mul_assoc]
    exact square _ (loss * error) (by positivity) (diff t l h)

end Q484.Smooth
