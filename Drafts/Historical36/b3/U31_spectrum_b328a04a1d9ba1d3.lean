import U31_frame
import Q484.Unnumbered.ATGFirstN6
namespace Q484.Unnumbered
open Real

theorem u31_spectrum {T : Type} [Nonempty T] (restrictLine : T → RealSpectrumN6)
    {E : ℕ} (C : Matrix (Fin (2^E)) (Fin (2^E)) ℝ) :
    (Set.range restrictLine).Nonempty ∧
    (∀ q : ↥(Set.range restrictLine), q.val.value C = (C.rank : ℝ)) ∧
    sSup (Set.range (fun q : ↥(Set.range restrictLine) =>
      2 * (log (q.val.value C) / log 2))) = 2 * (log (C.rank : ℝ) / log 2) := by
  obtain ⟨t⟩ := ‹Nonempty T›
  have h : (Set.range restrictLine).Nonempty := ⟨_,t,rfl⟩
  refine ⟨h, fun q => realSpectrumRankN6 q.val C, ?_⟩
  have hs : Set.range (fun q : ↥(Set.range restrictLine) =>
      2 * (log (q.val.value C) / log 2)) = {2 * (log (C.rank : ℝ) / log 2)} := by
    ext x
    constructor
    · rintro ⟨q,rfl⟩
      exact Set.mem_singleton_iff.mpr (by rw [realSpectrumRankN6 q.val C])
    · intro hx
      rw [Set.mem_singleton_iff] at hx
      exact ⟨⟨restrictLine t,t,rfl⟩, by rw [realSpectrumRankN6, hx]⟩
  rw [hs,csSup_singleton]
#print axioms u31_spectrum
end Q484.Unnumbered
