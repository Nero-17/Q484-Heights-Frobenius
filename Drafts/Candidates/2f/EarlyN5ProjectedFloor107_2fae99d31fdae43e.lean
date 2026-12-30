import EarlyN5ProjectedBudget106
import EarlyN5RankFloor104
namespace Q484.CompareFull
open Q484.Smooth Q484.Stopping Q484.Compression Q484.Corners
open scoped Classical
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192

theorem earlyN5ProjectedFloor107
    {k d m slots J : ℕ} [NeZero (m^k)] {β G K Y : Type}
    [Field K] [CharZero K] [Fintype β] [DecidableEq β]
    [Group G] [Fintype G] [DecidableEq G] [Fintype Y] [DecidableEq Y]
    (e : Fin slots ≃ Fin k × β × Fin d) (pick : Fin k → β × Fin d)
    (z : Fin k → ℤ) (hz : ∀ a, (z a).natAbs ≤ m)
    (τ : K →+* ℂ) (χ : Fin k × β → G → G →* Kˣ)
    (q : Fin k × β → G → Fin d → ZMod (m^k)) (hq : ∀ r, Function.Bijective (q r))
    (hχ : ∀ r, Function.Injective (χ r))
    (hqmul : ∀ r a b, q r (a*b) = q r a + q r b)
    (hχmul : ∀ r a b, χ r (a*b) = χ r a * χ r b)
    (M D : Fin k → Matrix (Fin d) (Fin d) ℂ) (hDM : ∀ a, D a * M a = 1)
    (r : Fin k × β) (ix : JetIndex d J × G ≃ Y) (Z₀ proj : Matrix Y Y K)
    (L₀ E : Matrix (JetIndex d J × G) (JetIndex d J × G) ℂ)
    (hleft : (Z₀.submatrix ix ix).map τ = frequencyIdeal τ χ q hq (fun a => M a.1) J r
      (activeFrequency (m := m) e pick z r) + L₀ + E)
    (x C ε : ℝ) (hx : 8 ≤ x) (hc : 2^22*C ≤ x)
    (hsize : ⌈x⌉₊^8 ≤ (m^k)^d)
    (hb : ((L₀.rank + (1-proj).rank : ℕ) : ℝ) ≤ C*(x^30)⁻¹*Fintype.card (JetIndex d J × G)) (he : ∀ i j, ‖E i j‖ ≤ ε) :
    let U := simplexSampleU τ (χ r) J (M r.1) (q r)
    let V := simplexSampleD τ (χ r) J (D r.1) (q r)
    let L := L₀ - ((Z₀ * (1-proj)).submatrix ix ix).map τ
    let left := Z₀.submatrix ix ix * proj.submatrix ix ix
    let b := activeShift (activeEmbedding e pick) z
    (Fintype.card G / ⌈x⌉₊^8) * ⌈x⌉₊^8 ≤ Fintype.card G ∧
    L.rank ≤ (Fintype.card G / ⌈x⌉₊^8) * (jetIndices d J).card ∧
    (V * L * U).rank ≤ (Fintype.card G / ⌈x⌉₊^8) * (jetIndices d J).card ∧
    (∀ i j, ‖E i j‖ ≤ ε) ∧
    left.map τ = frequencyIdeal τ χ q hq (fun a => M a.1) J r
      (activeFrequency (m := m) e pick z r) + L + E ∧
    ∀ (w : Fin k × β → JetIndex d J) (x : Fin slots → Fin (m^k)), x ∉ crossingRows (m^k) (-b) →
      let f := jetBoxEquiv q hq e J (w,x) r
      let g := jetBoxEquiv q hq e J (w,shiftLetters (m^k) (-b) x) r
      ∀ i, (V * (left.map τ - E) * U) i f =
        (1 : Matrix (JetIndex d J × G) (JetIndex d J × G) ℂ) i g + (V * L * U) i f := by
  intro U V L left b
  have hg : Fintype.card G = (m^k)^d := by
    simpa only [Fintype.card_fun, Fintype.card_fin, ZMod.card] using
      Fintype.card_congr (Equiv.ofBijective (q r) (hq r))
  obtain ⟨hcard, hbound⟩ := earlyN5RankFloor104 hx hc hb (hsize.trans_eq hg.symm)
  have h := earlyN5ProjectedBudget106 e pick z hz τ χ q hq hχ hqmul hχmul M D hDM
    r ix Z₀ proj L₀ E hleft L₀.rank ε le_rfl he
  exact ⟨hcard, h.1.trans hbound, h.2.1.trans hbound, h.2.2⟩
end Q484.CompareFull
