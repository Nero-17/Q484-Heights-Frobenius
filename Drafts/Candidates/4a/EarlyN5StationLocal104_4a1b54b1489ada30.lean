import EarlyN5RawAmplitude87
namespace Q484.CompareFull
open Q484.Smooth Q484.Stopping Q484.TraceNext
open scoped Classical NumberField
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192

theorem earlyN5StationLocal104
    {k d m slots J n r : ℕ} {β G K : Type} [Field K] [NumberField K]
    [Fintype β] [DecidableEq β] [Fintype G] [DecidableEq G]
    (T Y : Type) [Fintype T] [DecidableEq T] [Fintype Y] [DecidableEq Y]
    (idx : Fin slots ≃ Fin k × β × Fin d) (pick : Fin (n*r) × Bool → Fin k → β × Fin d)
    (left : Fin k × β → BoundedFrequency d m → Matrix (JetIndex d J × G) (JetIndex d J × G) K)
    (newLeft E : Fin k × β → BoundedFrequency d m → Matrix (JetIndex d J × G) (JetIndex d J × G) ℂ)
    (right : UnitSign → Matrix
      (Y × ((T × (Fin k × β → G)) × (Fin k × β → JetIndex d J)))
      (Y × ((T × (Fin k × β → G)) × (Fin k × β → JetIndex d J))) K)
    (σ : K →+* ℂ) (hk : 0 < k) (D : Ideal (𝓞 K)) (h δ : ℝ) (hd : 0 ≤ δ)
    (hden : ∀ a i j, IdealClears D (singleLetters T Y left right a i j))
    (hshift : ∀ p (τ : K →+* ℂ) i j,
      ‖τ (singleLetters T Y left right (.inl p) i j)‖ ≤ (2:ℝ)^h)
    (hcouple : ∀ a (τ : K →+* ℂ) i j, ‖τ (right a i j)‖ ≤ (2:ℝ)^h)
    (he : ∀ a u i j, ‖E a u i j‖ ≤ δ)
    (ha : ∀ t (v : Fin k → ℤ) a,
      (left a (activeFrequency (m := m) idx (pick t) v a)).map σ -
        newLeft a (activeFrequency (m := m) idx (pick t) v a) =
        E a (activeFrequency (m := m) idx (pick t) v a)) :
    (∀ t l, boundedLetter m l → ∀ i j,
      ‖(rawLetters T Y idx pick left right (t,l)).map σ i j‖ ≤
        ((Fintype.card (Y × ((T × (Fin k × β → G)) × (Fin k × β → JetIndex d J))) : ℝ)
          * (2:ℝ)^h + 1)^k) ∧
    ∀ t (v : Fin k → ℤ), (∀ i, (v i).natAbs ≤ m) →
      ∀ l ∈ rawExpansion (m := m) idx pick t (t,.inl v), ∀ i j,
        entryApprox (max 1 ((2:ℝ)^h + δ)) δ
          ((singleLetters T Y left right l).map σ i j)
          (singleLetters T Y newLeft (fun a => (right a).map σ) l i j) := by
  constructor
  · intro t l hl i j
    exact earlyN5RawAmplitude87 T Y idx pick left right hk D h hden hshift hcouple t l hl σ i j
  · intro t v _ l hl i j
    simp only [rawExpansion, List.mem_map] at hl
    obtain ⟨a, _, rfl⟩ := hl
    let u := activeFrequency (m := m) idx (pick t) v a
    refine entryApprox_of_round (hshift (a,u) σ i j) ?_ (le_max_right _ _)
    have eq : (left a u).map σ - newLeft a u = E a u := ha t v a
    have localError (c b : JetIndex d J × G) :
        ‖σ (left a u c b) - newLeft a u c b‖ ≤ δ := by
      change ‖((left a u).map σ - newLeft a u) c b‖ ≤ δ
      rw [eq]
      exact he a u c b
    change ‖σ (fieldOriginalShift T Y a (left a u) i j) -
      fieldOriginalShift T Y a (newLeft a u) i j‖ ≤ δ
    simp only [fieldOriginalShift, Matrix.of_apply]
    split_ifs
    · exact localError _ _
    all_goals simpa using hd
end Q484.CompareFull
