import EarlyN5SampledLetters93
namespace Q484.Smooth
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 6000000

theorem earlyN5SampledBranches94 {K I Ξ Ω : Type} [Field K] [Fintype I] [DecidableEq I]
    {m k b s : ℕ} (σ : K →+* ℂ)
    (encode : Fin (b*s) × Bool → ((Fin k → ℤ) ⊕ Finset (Fin k)) → Ξ)
    (Z : Bool → Ξ → Matrix I I K)
    (B cap size displacement localization sensitivity : ℝ) (hb : 0 ≤ B)
    (hs : 1 ≤ size) (hd : 0 ≤ displacement) (he : 0 ≤ localization) (hc : 0 ≤ sensitivity)
    (hbase : ∀ t l, boundedLetter m l → ∀ i j, ‖σ (Z false (encode t l) i j)‖ ≤ B)
    (letters : Fin (b*s) × Bool → (Fin k → ℤ) → List Ω)
    (old : Ω → Matrix I I K) (changed : Ω → Matrix I I ℂ)
    (hexpand : ∀ t (v : Fin k → ℤ), (∀ i, (v i).natAbs ≤ m) →
      (letters t v).length = k ∧
      Z false (encode t (.inl v)) = ((letters t v).map old).prod ∧
      (Z true (encode t (.inl v))).map σ = ((letters t v).map changed).prod)
    (hlocal : ∀ t (v : Fin k → ℤ), (∀ i, (v i).natAbs ≤ m) → ∀ l ∈ letters t v, ∀ i j,
      entryApprox size localization (σ (old l i j)) (changed l i j))
    (ideal : Bool → Fin (b*s) × Bool → Finset (Fin k) → Matrix I I ℂ)
    (hchange : ∀ t a, (Z true (encode t (.inr a))).map σ =
      (Z false (encode t (.inr a))).map σ + ideal true t a - ideal false t a)
    (hideal : ∀ t a i j, ‖ideal true t a i j - ideal false t a i j‖ ≤
      sensitivity * displacement) :
    let loss := max ((Fintype.card I : ℝ)^k * (k+1 : ℕ) * size^k) sensitivity
    let error := displacement + localization
    let M := max 1 (max cap ((Fintype.card I : ℝ) * (B + loss * error)))
    1 ≤ M ∧ cap ≤ M ∧
    (∀ c t l, boundedLetter m l → ‖(Z c (encode t l)).map σ‖ ≤ M) ∧
    ∀ t l, boundedLetter m l →
      ‖(Z false (encode t l)).map σ - (Z true (encode t l)).map σ‖ ≤
        ((Fintype.card I : ℝ) * loss) * error := by
  intro loss error
  have hl : 0 ≤ loss := hc.trans (le_max_right _ _)
  have herr : 0 ≤ error := add_nonneg hd he
  refine earlyN5SampledLetters93 (m := m) (b := b) (s := s) σ encode Z B loss error cap
    hb hl herr hbase ?_ ?_
  · intro t v hv i j
    obtain ⟨hlen,ho,hn⟩ := hexpand t v hv
    have h := (wordApprox σ old changed (letters t v) hs he (hlocal t v hv) i j).2.2
    rw [hlen] at h
    change ‖σ (Z false (encode t (.inl v)) i j) - (Z true (encode t (.inl v))).map σ i j‖ ≤ _
    rw [ho,hn]
    exact h.trans (mul_le_mul (le_max_left _ _) (le_add_of_nonneg_left hd) he hl)
  · intro t a i j
    change ‖(Z false (encode t (.inr a))).map σ i j - (Z true (encode t (.inr a))).map σ i j‖ ≤ _
    rw [hchange t a, Matrix.sub_apply, Matrix.add_apply, norm_sub_rev]
    rw [show (Z false (encode t (.inr a))).map σ i j + ideal true t a i j -
        ideal false t a i j - (Z false (encode t (.inr a))).map σ i j =
        ideal true t a i j - ideal false t a i j by abel]
    exact (hideal t a i j).trans (mul_le_mul (le_max_right _ _) (le_add_of_nonneg_right he) hd hl)

end Q484.Smooth
