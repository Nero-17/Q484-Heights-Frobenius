import Q484.CompareFull.ExpandAlphabet
import Q484.CompareFull.PrincipalSize
namespace Q484.CompareFull
open Q484.Smooth Q484.Stopping
open scoped Classical
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192

theorem earlyN5RawShift96
    {k d m slots J : ℕ} {β I G K : Type} [Field K]
    [Fintype β] [DecidableEq β] [Fintype G] [DecidableEq G]
    (T Y : Type) [Fintype T] [DecidableEq T] [Fintype Y] [DecidableEq Y]
    (idx : Fin slots ≃ Fin k × β × Fin d) (pick : I → Fin k → β × Fin d)
    (left : Bool → Fin k × β → BoundedFrequency d m → Matrix (JetIndex d J × G) (JetIndex d J × G) K)
    (right : Bool → UnitSign → Matrix
      (Y × ((T × (Fin k × β → G)) × (Fin k × β → JetIndex d J)))
      (Y × ((T × (Fin k × β → G)) × (Fin k × β → JetIndex d J))) K)
    (σ : K →+* ℂ) (hk : 0 < k)
    (W : SingleAlphabet (Fin k × β) d m → Matrix
      (Y × ((T × (Fin k × β → G)) × (Fin k × β → JetIndex d J)))
      (Y × ((T × (Fin k × β → G)) × (Fin k × β → JetIndex d J))) ℂ)
    (hw : ∀ p, (singleLetters T Y (left true) (right true) (.inl p)).map σ = W (.inl p)) :
    ∀ t (v : Fin k → ℤ), (∀ i, (v i).natAbs ≤ m) →
      let w := rawExpansion (m := m) idx pick t (t,.inl v)
      w.length = k ∧
      rawLetters T Y idx pick (left false) (right false) (t,.inl v) =
        (w.map (singleLetters T Y (left false) (right false))).prod ∧
      (rawLetters T Y idx pick (left true) (right true) (t,.inl v)).map σ =
        (w.map W).prod := by
  intro t v hv w
  refine ⟨by simp [w, rawExpansion],
    (expandAlphabet T Y idx pick (left false) (right false) hk t (.inl v) hv).2, ?_⟩
  rw [(expandAlphabet T Y idx pick (left true) (right true) hk t (.inl v) hv).2]
  change σ.mapMatrix ((w.map (singleLetters T Y (left true) (right true))).prod) = _
  rw [map_list_prod, List.map_map]
  apply congrArg List.prod
  apply List.map_congr_left
  intro a ha
  simp only [w, rawExpansion, List.mem_map] at ha
  obtain ⟨p, _, rfl⟩ := ha
  exact hw _
end Q484.CompareFull
