import U5SpectrumCoeff
import Q484.Smooth.GlobalBlocks
import Q484.Smooth.GlobalShiftJointField
import Q484.MovingCompare.WordSize

namespace Q484.Sampling
open Q484.Smooth Q484.MovingCompare
open scoped NumberField
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 8192

theorem u5SpectrumWordSize {F R G A Ξ Λ T : Type} [Field F] [NumberField F]
    [Fintype R] [DecidableEq R] [Fintype G] [DecidableEq G]
    [Fintype Λ] [DecidableEq Λ] [Fintype T] [DecidableEq T]
    {d J n m l : ℕ} [DecidableEq (JetIndex d J)]
    (ζ : F) (hn : 0 < n) (hz : ζ^n = 1)
    (s : Finset A)
    (c : Ξ → R → (JetIndex d J × G) → (JetIndex d J × G) → A → F)
    (phase : Ξ → R → (JetIndex d J × G) → (JetIndex d J × G) → A → ℕ)
    (den : R → Ideal (𝓞 F)) (hne : ∀ r, den r ≠ ⊥)
    (hc : ∀ z r i j a, a ∈ s → IdealClears (den r) (c z r i j a))
    (B : R → ℝ) (hB : ∀ r, 0 ≤ B r)
    (hb : ∀ z r i j (τ : F →+* ℂ), ∑ a ∈ s, ‖τ (c z r i j a)‖ ≤ B r)
    (x : ℝ) (digits : Fin (m*l) × Bool → ℤ → List Ξ) (len : ℕ)
    (hlen : ∀ t j, (digits t j).length ≤ len)
    (W : ℝ) (hw : (len : ℝ) * (∑ r, normalizedLogNorm (den r)) ≤ W * Real.log 2) :
    let U := fun z r => Matrix.of fun i j => ∑ a ∈ s, c z r i j a * ζ^(phase z r i j a)
    let raw := fun z => globalBlocks (fun _ : Λ => globalShiftJointField T (U z))
    let X := Λ × ((T × (R → G)) × (R → JetIndex d J))
    Nonempty (WordSize (n := m) (l := l) x raw digits W
      (((Fintype.card X : ℝ) * (∏ r, B r) + 1)^len)) := by
  intro U raw X
  have bounds (z : Ξ) (r : R) (i j : JetIndex d J × G) :=
    u5SpectrumCoeff ζ hn hz s (c z r i j) (phase z r i j) (den r)
      (hc z r i j) (B r) (hb z r i j)
  have pos : 0 ≤ ∏ r, B r := Finset.prod_nonneg (fun r _ => hB r)
  refine ⟨⟨∏ r, den r, ?_, len, ∏ r, B r, pos, fun t j _ => hlen t j,
    ?_, ?_, le_rfl, ?_⟩⟩
  · change (∏ r, den r) ≠ 0
    exact Finset.prod_ne_zero_iff.mpr (fun r _ => hne r)
  · rintro _ _ _ z _ ⟨a,i⟩ ⟨b,j⟩
    by_cases h : a = b
    · subst b
      simpa [raw, globalBlocks, Matrix.blockDiagonal_apply] using
        globalShiftJointField_clears T (U z) den (fun r i j => (bounds z r i j).1) i j
    · simp only [raw, globalBlocks, Matrix.submatrix_apply, Prod.swap_prod_mk,
        Matrix.blockDiagonal_apply, if_neg h]
      exact fun _ _ => ⟨0, by simp⟩
  · rintro _ _ _ z _ τ ⟨a,i⟩ ⟨b,j⟩
    by_cases h : a = b
    · subst b
      simpa [raw, globalBlocks, Matrix.blockDiagonal_apply] using
        globalShiftJointField_bound T (U z) τ B hB (fun r i j => (bounds z r i j).2 τ) i j
    · simpa [raw, globalBlocks, Matrix.blockDiagonal_apply, h] using pos
  · have he : normalizedLogNorm (∏ r, den r) = ∑ r, normalizedLogNorm (den r) := by
      simpa only [pow_one, Nat.cast_one, one_mul] using
        normalizedLogNorm_prod_pow den Finset.univ 1 (fun r _ => hne r)
    rw [he]
    exact hw

end Q484.Sampling
