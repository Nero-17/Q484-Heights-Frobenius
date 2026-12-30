import Q484.CompareFull.ExpandAlphabet
import Q484.CompareFull.PrincipalSize
namespace Q484.CompareFull
open Q484.Smooth Q484.Stopping Q484.TraceNext
open scoped Classical
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192

theorem earlyN5ShiftReadout98
    (shift : ∀ {k d m slots J : ℕ} {β I G K : Type} [Field K]
    [Fintype β] [DecidableEq β] [Fintype G] [DecidableEq G]
    (T Y : Type) [Fintype T] [DecidableEq T] [Fintype Y] [DecidableEq Y]
    (idx : Fin slots ≃ Fin k × β × Fin d) (pick : I → Fin k → β × Fin d)
    (left : Fin k × β → BoundedFrequency d m → Matrix (JetIndex d J × G) (JetIndex d J × G) K)
    (right : UnitSign → Matrix
      (Y × ((T × (Fin k × β → G)) × (Fin k × β → JetIndex d J)))
      (Y × ((T × (Fin k × β → G)) × (Fin k × β → JetIndex d J))) K)
    (σ : K →+* ℂ) (hk : 0 < k)
    (U V : Fin k × β → Matrix (JetIndex d J × G) (JetIndex d J × G) ℂ)
    (mat L E : Fin k × β → BoundedFrequency d m → Matrix (JetIndex d J × G) (JetIndex d J × G) ℂ)
    (B δ : ℝ) (hd : 0 ≤ δ)
    (hsplit : ∀ r u, (left r u).map σ - U r * mat r u * V r = L r u + E r u)
    (he : ∀ r u i j, ‖E r u i j‖ ≤ δ)
    (hb : ∀ p i j, ‖σ (singleLetters T Y left right (.inl p) i j)‖ ≤ B),
    let newLeft := fun r u => U r * mat r u * V r + L r u
    let newRight := fun a => (right a).map σ
    let W := singleLetters T Y newLeft newRight
    ∀ t (v : Fin k → ℤ), (∀ i, (v i).natAbs ≤ m) →
      let w := rawExpansion (m := m) idx pick t (t,.inl v)
      w.length = k ∧
      rawLetters T Y idx pick left right (t,.inl v) =
        (w.map (singleLetters T Y left right)).prod ∧
      rawLetters T Y idx pick newLeft newRight (t,.inl v) = (w.map W).prod ∧
      ∀ l ∈ w, ∀ i j, entryApprox (B+δ) δ
        (σ (singleLetters T Y left right l i j)) (W l i j))
    {k d m slots J : ℕ} {β I G K : Type} [Field K]
    [Fintype β] [DecidableEq β] [Fintype G] [DecidableEq G]
    (T Y : Type) [Fintype T] [DecidableEq T] [Fintype Y] [DecidableEq Y]
    (idx : Fin slots ≃ Fin k × β × Fin d) (pick : I → Fin k → β × Fin d)
    (left : Fin k × β → BoundedFrequency d m → Matrix (JetIndex d J × G) (JetIndex d J × G) K)
    (right : UnitSign → Matrix
      (Y × ((T × (Fin k × β → G)) × (Fin k × β → JetIndex d J)))
      (Y × ((T × (Fin k × β → G)) × (Fin k × β → JetIndex d J))) K)
    (σ : K →+* ℂ) (hk : 0 < k)
    (U V : Fin k × β → Matrix (JetIndex d J × G) (JetIndex d J × G) ℂ)
    (mat L E : Fin k × β → BoundedFrequency d m → Matrix (JetIndex d J × G) (JetIndex d J × G) ℂ)
    (B δ : ℝ) (hd : 0 ≤ δ)
    (hsplit : ∀ r u, (left r u).map σ - U r * mat r u * V r = L r u + E r u)
    (he : ∀ r u i j, ‖E r u i j‖ ≤ δ)
    (hb : ∀ p i j, ‖σ (singleLetters T Y left right (.inl p) i j)‖ ≤ B)
    (changedRight : UnitSign → Matrix
      (Y × ((T × (Fin k × β → G)) × (Fin k × β → JetIndex d J)))
      (Y × ((T × (Fin k × β → G)) × (Fin k × β → JetIndex d J))) ℂ) :
    let newLeft := fun r u => U r * mat r u * V r + L r u
    let W := singleLetters T Y newLeft (fun a => (right a).map σ)
    let old := fun l => (singleLetters T Y left right l).map σ
    let letters := fun t (v : Fin k → ℤ) => rawExpansion (m := m) idx pick t (t,.inl v)
    (∀ t (v : Fin k → ℤ), (∀ i, (v i).natAbs ≤ m) →
      (letters t v).length = k ∧
      (rawLetters T Y idx pick left right (t,.inl v)).map σ =
        ((letters t v).map old).prod ∧
      rawLetters T Y idx pick newLeft changedRight (t,.inl v) =
        ((letters t v).map W).prod) ∧
    (∀ t (v : Fin k → ℤ), (∀ i, (v i).natAbs ≤ m) →
      ∀ l ∈ letters t v, ∀ i j, entryApprox (B+δ) δ (old l i j) (W l i j)) := by
  intro newLeft W old letters
  have H := shift T Y idx pick left right σ hk U V mat L E B δ hd hsplit he hb
  constructor
  · intro t v hv
    obtain ⟨hlen,hold,hnew,_⟩ := H t v hv
    refine ⟨hlen, ?_, hnew⟩
    rw [hold]
    change σ.mapMatrix (((letters t v).map (singleLetters T Y left right)).prod) = _
    rw [map_list_prod, List.map_map] <;> rfl
  · intro t v hv
    exact (H t v hv).2.2.2
end Q484.CompareFull
