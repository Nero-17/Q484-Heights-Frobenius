import Q484.CompareFull.ExpandAlphabet
import Q484.CompareFull.PrincipalSize
namespace Q484.CompareFull
open Q484.Smooth Q484.Stopping
open scoped Classical
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192

theorem earlyN5FrequencyChoice100
    {k d m slots J N bad : ℕ} [NeZero N] {β I G K : Type}
    [Field K] [CharZero K] [Fintype β] [DecidableEq β]
    [Group G] [Fintype G] [DecidableEq G]
    (idx : Fin slots ≃ Fin k × β × Fin d) (pick : I → Fin k → β × Fin d)
    (τ : K →+* ℂ) (χ : Fin k × β → G → G →* Kˣ)
    (q : Fin k × β → G → Fin d → ZMod N) (hq : ∀ r, Function.Bijective (q r))
    (M : Fin k → Matrix (Fin d) (Fin d) ℂ)
    (left : Fin k × β → BoundedFrequency d m → Matrix (JetIndex d J × G) (JetIndex d J × G) K)
    (ε : ℝ)
    (hleft : ∀ r u, ∃ L E : Matrix (JetIndex d J × G) (JetIndex d J × G) ℂ,
      (left r u).map τ = frequencyIdeal τ χ q hq (fun a => M a.1) J r u + L + E ∧
      L.rank ≤ bad ∧ ∀ i j, ‖E i j‖ ≤ ε) :
    ∃ L E : Fin k × β → BoundedFrequency d m →
      Matrix (JetIndex d J × G) (JetIndex d J × G) ℂ,
      (∀ r u, (left r u).map τ - 1 * frequencyIdeal τ χ q hq (fun a => M a.1) J r u * 1 =
        L r u + E r u) ∧
      (∀ r u, (L r u).rank ≤ bad) ∧
      (∀ r u i j, ‖E r u i j‖ ≤ ε) ∧
      ∀ t (v : Fin k → ℤ) r,
        (left r (activeFrequency (m := m) idx (pick t) v r)).map τ -
          (frequencyIdeal τ χ q hq (fun a => M a.1) J r (activeFrequency (m := m) idx (pick t) v r) +
            L r (activeFrequency (m := m) idx (pick t) v r)) =
          E r (activeFrequency (m := m) idx (pick t) v r) := by
  choose L E h using hleft
  refine ⟨L, E, ?_, fun r u => (h r u).2.1, fun r u => (h r u).2.2, ?_⟩
  · intro r u
    rw [one_mul, mul_one, (h r u).1, add_assoc, add_sub_cancel_left]
  · intro t v r
    rw [(h r (activeFrequency (m := m) idx (pick t) v r)).1, add_sub_cancel_left]
end Q484.CompareFull
