import Q484.CompareFull.ExpandAlphabet
import Q484.CompareFull.PrincipalSize

namespace Q484.CompareFull
open Q484.Smooth Q484.Stopping
open scoped Classical NumberField
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192

theorem earlyN5RawAmplitude87
    {k d m slots J : ℕ} {β I G K : Type} [Field K] [NumberField K]
    [Fintype β] [DecidableEq β] [Fintype G] [DecidableEq G]
    (T Y : Type) [Fintype T] [DecidableEq T] [Fintype Y] [DecidableEq Y]
    (idx : Fin slots ≃ Fin k × β × Fin d) (pick : I → Fin k → β × Fin d)
    (left : Fin k × β → BoundedFrequency d m → Matrix (JetIndex d J × G) (JetIndex d J × G) K)
    (right : UnitSign → Matrix
      (Y × ((T × (Fin k × β → G)) × (Fin k × β → JetIndex d J)))
      (Y × ((T × (Fin k × β → G)) × (Fin k × β → JetIndex d J))) K)
    (hk : 0 < k) (D : Ideal (𝓞 K)) (h : ℝ)
    (hden : ∀ a i j, IdealClears D (singleLetters T Y left right a i j))
    (hshift : ∀ p (τ : K →+* ℂ) i j,
      ‖τ (singleLetters T Y left right (.inl p) i j)‖ ≤ (2:ℝ)^h)
    (hcouple : ∀ a (τ : K →+* ℂ) i j, ‖τ (right a i j)‖ ≤ (2:ℝ)^h) :
    ∀ t l, boundedLetter m l → ∀ (σ : K →+* ℂ) i j,
      ‖σ (rawLetters T Y idx pick left right (t,l) i j)‖ ≤
      ((Fintype.card (Y × ((T × (Fin k × β → G)) × (Fin k × β → JetIndex d J))) : ℝ)
        * (2:ℝ)^h + 1)^k := by
  have hall : ∀ a (τ : K →+* ℂ) i j,
      ‖τ (singleLetters T Y left right a i j)‖ ≤ (2:ℝ)^h := by
    rintro (p|a)
    · exact hshift p
    · exact hcouple a
  exact (principalLetters (m := m) (k := k) (h := h)
    (singleLetters T Y left right) (rawExpansion (m := m) idx pick)
    (fun t l => (t,l)) (rawLetters T Y idx pick left right) hden hall
    (expandAlphabet T Y idx pick left right hk)).2

end Q484.CompareFull
