import Q484.CompareFull.ExpandAlphabet
import Q484.CompareFull.PrincipalSize
namespace Q484.CompareFull
open Q484.Smooth Q484.Stopping
open scoped Classical
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192

theorem earlyN5StationLetters103
    {k d m slots J n r : ℕ} {β G K : Type} [Field K]
    [Fintype β] [DecidableEq β] [Fintype G] [DecidableEq G]
    (T Y : Type) [Fintype T] [DecidableEq T] [Fintype Y] [DecidableEq Y]
    (idx : Fin slots ≃ Fin k × β × Fin d) (pick : Fin (n*r) × Bool → Fin k → β × Fin d)
    (left : Fin k × β → BoundedFrequency d m → Matrix (JetIndex d J × G) (JetIndex d J × G) K)
    (newLeft : Fin k × β → BoundedFrequency d m → Matrix (JetIndex d J × G) (JetIndex d J × G) ℂ)
    (σ : K →+* ℂ) (hk : 0 < k)
    (right : UnitSign → Matrix
      (Y × ((T × (Fin k × β → G)) × (Fin k × β → JetIndex d J)))
      (Y × ((T × (Fin k × β → G)) × (Fin k × β → JetIndex d J))) K)
    (ideal : Bool → Fin (n*r) × Bool → Finset (Fin k) → Matrix
      (Y × ((T × (Fin k × β → G)) × (Fin k × β → JetIndex d J)))
      (Y × ((T × (Fin k × β → G)) × (Fin k × β → JetIndex d J))) ℂ)
    (modified : (Fin (n*r) × Bool) × RawDigit k → Matrix
      (Y × ((T × (Fin k × β → G)) × (Fin k × β → JetIndex d J)))
      (Y × ((T × (Fin k × β → G)) × (Fin k × β → JetIndex d J))) ℂ)
    (hshift : ∀ t v, modified (t,.inl v) =
      rawLetters T Y idx pick newLeft (fun a => (right a).map σ) (t,.inl v))
    (hmask : ∀ t s, modified (t,.inr s) =
      (right (rawSign s)).map σ + ideal true t s - ideal false t s) :
    (∀ t (v : Fin k → ℤ), (∀ i, (v i).natAbs ≤ m) →
      (rawExpansion (m := m) idx pick t (t,.inl v)).length = k ∧
      (rawLetters T Y idx pick left right (t,.inl v)).map σ =
        ((rawExpansion (m := m) idx pick t (t,.inl v)).map
          (fun l => (singleLetters T Y left right l).map σ)).prod ∧
      modified (t,.inl v) =
        ((rawExpansion (m := m) idx pick t (t,.inl v)).map
          (singleLetters T Y newLeft (fun a => (right a).map σ))).prod) ∧
    ∀ t s, modified (t,.inr s) =
      (rawLetters T Y idx pick left right (t,.inr s)).map σ + ideal true t s - ideal false t s := by
  constructor
  · intro t v hv
    refine ⟨by simp [rawExpansion], ?_, (hshift t v).trans
      (expandAlphabet T Y idx pick newLeft (fun a => (right a).map σ) hk t (.inl v) hv).2⟩
    rw [(expandAlphabet T Y idx pick left right hk t (.inl v) hv).2]
    change σ.mapMatrix (((rawExpansion (m := m) idx pick t (t,.inl v)).map
      (singleLetters T Y left right)).prod) = _
    rw [map_list_prod, List.map_map] <;> rfl
  · intro t s
    rw [rawLetters_right]
    exact hmask t s
end Q484.CompareFull
