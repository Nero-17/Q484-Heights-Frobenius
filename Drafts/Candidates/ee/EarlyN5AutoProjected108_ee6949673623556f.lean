import EarlyN5ProjectedFloor107
import Q484.CompareFull.AutoFrequency
namespace Q484.CompareFull
open Q484.Smooth Q484.Stopping Q484.Compression Q484.Corners Q484.Mixed
open scoped Classical
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192

theorem earlyN5AutoProjected108
    {k d m slots J : ℕ} [NeZero (m^k)] {β K Y : Type}
    [Field K] [NumberField K] [Fintype β] [DecidableEq β] [Fintype Y] [DecidableEq Y]
    (e : Fin slots ≃ Fin k × β × Fin d) (pick : Fin k → β × Fin d)
    (z : Fin k → ℤ) (hz : ∀ a, (z a).natAbs ≤ m)
    (σ₀ : K →ₐ[ℚ] ℂ) (ζ : K) (hζ : σ₀ ζ = ZMod.stdAddChar (1 : ZMod (m^k)))
    (hroot : ζ ^ (m^k) = 1)
    (M D : Fin k → Matrix (Fin d) (Fin d) ℂ) (hDM : ∀ a, D a * M a = 1)
    (r : Fin k × β) (ix : JetIndex d J × (Multiplicative (Fin d → ZMod (m^k))) ≃ Y) (Z₀ proj : Matrix Y Y K)
    (x C ε : ℝ) (hx : 8 ≤ x) (hc : 2^22*C ≤ x)
    (hsize : ⌈x⌉₊^8 ≤ (m^k)^d) (bad : ℕ)
    (hb : ((bad + (1-proj).rank : ℕ) : ℝ) ≤ C*(x^30)⁻¹*Fintype.card (JetIndex d J × (Multiplicative (Fin d → ZMod (m^k)))))
    (hleft : ∃ L₀ E : Matrix (JetIndex d J × (Multiplicative (Fin d → ZMod (m^k)))) (JetIndex d J × (Multiplicative (Fin d → ZMod (m^k)))) ℂ,
      (Z₀.submatrix ix ix).map σ₀.toRingHom = autoFrequency (m^k) M J r
        (activeFrequency (m := m) e pick z r) + L₀ + E ∧
      L₀.rank ≤ bad ∧ ∀ i j, ‖E i j‖ ≤ ε) :
    ∃ char : (Multiplicative (Fin d → ZMod (m^k))) → (Multiplicative (Fin d → ZMod (m^k))) →* Kˣ, Function.Injective char ∧
    (∀ a c, char (a*c) = char a * char c) ∧
    (∀ a y, (char a y : K) = ζ ^ (dotProduct a.toAdd y.toAdd).val) ∧
    ∃ L₀ E : Matrix (JetIndex d J × (Multiplicative (Fin d → ZMod (m^k)))) (JetIndex d J × (Multiplicative (Fin d → ZMod (m^k)))) ℂ,
    (Z₀.submatrix ix ix).map σ₀.toRingHom = autoFrequency (m^k) M J r
      (activeFrequency (m := m) e pick z r) + L₀ + E ∧ L₀.rank ≤ bad ∧
    let q : Fin k × β → (Multiplicative (Fin d → ZMod (m^k))) → Fin d → ZMod (m^k) := divisionQ
    let hq : ∀ a, Function.Bijective (q a) := divisionQ_bijective
    let U := simplexSampleU σ₀.toRingHom char J (M r.1) (q r)
    let V := simplexSampleD σ₀.toRingHom char J (D r.1) (q r)
    let L := L₀ - ((Z₀ * (1-proj)).submatrix ix ix).map σ₀.toRingHom
    let left := Z₀.submatrix ix ix * proj.submatrix ix ix
    let b := activeShift (activeEmbedding e pick) z
    (Fintype.card (Multiplicative (Fin d → ZMod (m^k))) / ⌈x⌉₊^8) * ⌈x⌉₊^8 ≤ Fintype.card (Multiplicative (Fin d → ZMod (m^k))) ∧
    L.rank ≤ (Fintype.card (Multiplicative (Fin d → ZMod (m^k))) / ⌈x⌉₊^8) * (jetIndices d J).card ∧
    (V * L * U).rank ≤ (Fintype.card (Multiplicative (Fin d → ZMod (m^k))) / ⌈x⌉₊^8) * (jetIndices d J).card ∧
    (∀ i j, ‖E i j‖ ≤ ε) ∧
    left.map σ₀.toRingHom = frequencyIdeal σ₀.toRingHom (fun _ => char) q hq (fun a => M a.1) J r
      (activeFrequency (m := m) e pick z r) + L + E ∧
    ∀ (w : Fin k × β → JetIndex d J) (x : Fin slots → Fin (m^k)), x ∉ crossingRows (m^k) (-b) →
      let f := jetBoxEquiv q hq e J (w,x) r
      let g := jetBoxEquiv q hq e J (w,shiftLetters (m^k) (-b) x) r
      ∀ i, (V * (left.map σ₀.toRingHom - E) * U) i f =
        (1 : Matrix (JetIndex d J × (Multiplicative (Fin d → ZMod (m^k)))) (JetIndex d J × (Multiplicative (Fin d → ZMod (m^k)))) ℂ) i g + (V * L * U) i f := by
  obtain ⟨char, hinj, hmul, hval⟩ := divisionCharacter d σ₀.toRingHom ζ hζ hroot
  obtain ⟨L₀, E, heq, hrank, he⟩ := hleft
  refine ⟨char, hinj, hmul, hval, L₀, E, heq, hrank, ?_⟩
  refine earlyN5ProjectedFloor107 e pick z hz σ₀.toRingHom (fun _ => char)
    divisionQ divisionQ_bijective (fun _ => hinj) divisionQ_mul (fun _ => hmul)
    M D hDM r ix Z₀ proj L₀ E ?_ x C ε hx hc hsize ?_ he
  · rw [frequencyIdeal_eq_auto σ₀ ζ hζ char hval M J r]
    exact heq
  · exact (Nat.cast_le.mpr (Nat.add_le_add hrank (le_refl (1-proj).rank))).trans hb
end Q484.CompareFull
