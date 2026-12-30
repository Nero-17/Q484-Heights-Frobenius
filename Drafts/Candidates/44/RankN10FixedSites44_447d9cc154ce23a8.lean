import Q484.JointCrystal.ManyDyadicScale
import Q484.OnePlaceFull.Weight
import Q484.ExtensionsFull.Representatives

namespace Q484.ExtensionsFull
open Filter Q484.Scales Q484.Criterion Q484.Tensor Q484.Smooth Q484.Spectral Q484.Compression Q484.OnePlaceFull
open scoped Classical

theorem n10FixedSites44 :
    ∀ {seq deg : ℕ → ℕ} (paper : PaperScale seq deg)
      (L : Type) [Field L] [NumberField L] [Algebra L ℂ]
      (imag : L) (_himag : imag ^ 2 = -1) {η : ℝ} (_hη : 0 < η),
    ∀ᶠ j in atTop, ∀ (F : Type) [Field F] [NumberField F] [Algebra L F] [FiniteDimensional L F],
      (∀ σ ∈ fixedSet L F, conjEmbedding σ ∉ fixedSet L F) ∧
      smoothR (seq j) ^ (-η) * (Module.finrank ℚ F : ℝ) ≤ 2 * ((fixedSet L F).card : ℝ) ∧
      smoothR (seq j) ^ (-η) * (Module.finrank ℚ F : ℝ) ≤ ((paired (fixedSet L F)).card : ℝ) ∧
      ∀ (H m N s : ℕ)
        (sample : Matrix (sliceWords m s × sliceEndpoint H m N s) (sliceEndpoint H m N s) F)
        (Core Rep : Type) [Fintype Core] [DecidableEq Core] [Fintype Rep] [DecidableEq Rep]
        (copies digits width : ℕ) (entryBound budget tolerance : ℝ),
        (∀ φ : F →ₐ[L] ℂ, RegisterModel Core Rep H m N s copies digits width entryBound budget
          tolerance (sample.map (φ.restrictScalars ℚ))) →
        ∀ σ ∈ paired (fixedSet L F), RegisterModel Core Rep H m N s copies digits width
          entryBound budget tolerance (sample.map σ) := by
  intro seq deg paper L _ _ _ imag himag η hη
  have hx : star (algebraMap L ℂ imag) ≠ algebraMap L ℂ imag := by
    have h : algebraMap L ℂ imag ^ 2 = Complex.I ^ 2 := by
      rw [← map_pow, himag, map_neg, map_one, Complex.I_sq]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h | h <;>
      rw [h] <;> intro he <;> have := congrArg Complex.im he <;> norm_num at this
  filter_upwards [Q484.JointCrystal.manyDyadicMinor paper L hη] with j minor
  intro F _ _ _ _
  obtain ⟨sep, weight⟩ := fixed_weight (K := F) imag hx minor.le
  refine ⟨sep, weight, Q484.OnePlaceFull.paired_weight (fixedSet L F) sep weight, ?_⟩
  intro H m N s sample Core Rep _ _ _ _ copies digits width entryBound budget tolerance models σ hσ
  refine represented_register (fixedSet L F) sample ?_ σ ((mem_paired _ _).mp hσ)
  intro τ hτ
  obtain ⟨φ, _, rfl⟩ := Finset.mem_image.mp hτ
  exact models φ

end Q484.ExtensionsFull
