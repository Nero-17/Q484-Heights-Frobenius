import EarlyN5CorrectedColumn102
import EarlyN5FrequencyChoice100
namespace Q484.CompareFull
open Q484.Smooth Q484.Stopping Q484.Compression Q484.Corners
open scoped Classical
set_option maxHeartbeats 7000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192

theorem earlyN5InteriorFamily103
    {k d m slots J N bad : ℕ} [NeZero N] {β I G K : Type}
    [Field K] [CharZero K] [Fintype β] [DecidableEq β]
    [Group G] [Fintype G] [DecidableEq G]
    (e : Fin slots ≃ Fin k × β × Fin d) (pick : I → Fin k → β × Fin d)
    (τ : K →+* ℂ) (χ : Fin k × β → G → G →* Kˣ)
    (q : Fin k × β → G → Fin d → ZMod N) (hq : ∀ r, Function.Bijective (q r))
    (hχ : ∀ r, Function.Injective (χ r))
    (hqmul : ∀ r a b, q r (a*b) = q r a + q r b)
    (hχmul : ∀ r a b, χ r (a*b) = χ r a * χ r b)
    (M D : Fin k → Matrix (Fin d) (Fin d) ℂ) (hDM : ∀ a, D a * M a = 1)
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
      ∀ t (z : Fin k → ℤ), (∀ a, (z a).natAbs ≤ m) →
        let b := activeShift (activeEmbedding e (pick t)) z
        ∀ (w : Fin k × β → JetIndex d J) (x : Fin slots → Fin N), x ∉ crossingRows N (-b) →
        ∀ r : Fin k × β,
          let a := activeFrequency (m := m) e (pick t) z r
          let U := simplexSampleU τ (χ r) J (M r.1) (q r)
          let V := simplexSampleD τ (χ r) J (D r.1) (q r)
          let f := jetBoxEquiv q hq e J (w,x) r
          let g := jetBoxEquiv q hq e J (w,shiftLetters N (-b) x) r
          ∀ i, (V * ((left r a).map τ - E r a) * U) i f =
            (1 : Matrix (JetIndex d J × G) (JetIndex d J × G) ℂ) i g + (V * L r a * U) i f := by
  obtain ⟨L,E,hs,hr,he,hact⟩ := earlyN5FrequencyChoice100 e pick τ χ q hq M left ε hleft
  refine ⟨L,E,hs,hr,he,?_⟩
  intro t z hz b w x hx r a U V f g i
  have h := sub_eq_iff_eq_add.mp (hact t z r)
  rw [add_comm] at h
  exact (earlyN5CorrectedColumn102 e (pick t) z hz τ χ q hq hχ hqmul hχmul M D hDM
    r (left r a) (L r a) (E r a) h).2 f g
      (fun j => congrFun (globalShiftInside q hq e b w x hx) (r.1,r.2,j)) i
end Q484.CompareFull
