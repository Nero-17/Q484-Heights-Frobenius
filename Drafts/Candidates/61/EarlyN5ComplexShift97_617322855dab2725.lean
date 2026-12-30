import Q484.CompareFull.ExpandAlphabet
import Q484.CompareFull.PrincipalSize
namespace Q484.CompareFull
open Q484.Smooth Q484.Stopping Q484.TraceNext
open scoped Classical
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192

theorem earlyN5ComplexShift97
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
    (hb : ∀ p i j, ‖σ (singleLetters T Y left right (.inl p) i j)‖ ≤ B) :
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
        (σ (singleLetters T Y left right l i j)) (W l i j) := by
  intro newLeft newRight W t v hv w
  refine ⟨by simp [w, rawExpansion],
    (expandAlphabet T Y idx pick left right hk t (.inl v) hv).2,
    (expandAlphabet T Y idx pick newLeft newRight hk t (.inl v) hv).2, ?_⟩
  intro l hl i j
  simp only [w, rawExpansion, List.mem_map] at hl
  obtain ⟨r, _, rfl⟩ := hl
  let u := activeFrequency (m := m) idx (pick t) v r
  refine entryApprox_of_round (hb (r,u) i j) ?_ le_rfl
  have eq : (left r u).map σ - newLeft r u = E r u := by
    dsimp only [newLeft]
    rw [← sub_sub, hsplit, add_sub_cancel_left]
  have localError (a b : JetIndex d J × G) :
      ‖σ (left r u a b) - newLeft r u a b‖ ≤ δ := by
    change ‖((left r u).map σ - newLeft r u) a b‖ ≤ δ
    rw [eq]
    exact he r u a b
  change ‖σ (fieldOriginalShift T Y r (left r u) i j) -
    fieldOriginalShift T Y r (newLeft r u) i j‖ ≤ δ
  simp only [fieldOriginalShift, Matrix.of_apply]
  split_ifs
  · exact localError _ _
  all_goals simpa using hd
end Q484.CompareFull
