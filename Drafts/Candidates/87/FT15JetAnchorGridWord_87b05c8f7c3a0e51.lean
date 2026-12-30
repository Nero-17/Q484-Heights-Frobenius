import Q484.Quant.AnchorGrid
import FT15JetAnchorAction
import FT15JetAnchorWord

namespace Q484.Quant
open Matrix Q484.Main Q484.Criterion Q484.Readout MvPolynomial

theorem ft15JetAnchorGridWord {ι : Type} [Fintype ι] [DecidableEq ι]
    (f : MvPolynomial ι ℤ) {r : ℕ} (hr : f.totalDegree ≤ r) (hf : f ≠ 0) :
    ∃ a ∈ integerAnchorSet ι r, eval a f ≠ 0 ∧
      1 ≤ ‖aeval (fun i => (a i : ℂ)) (MvPolynomial.map (algebraMap ℤ ℚ) f)‖ ∧
      (∀ p : ℕ, p.Prime → (padicNorm p ((eval a f : ℤ) : ℚ) : ℝ)⁻¹ ≤
        ((r : ℝ) + 1) ^ Fintype.card ι * (r : ℝ) ^ r * coeffHeight f) ∧
      ∀ (K : Type) [Field K] [CharZero K] (k : ℕ) (Γ : ι → K) (w : Fin k → Letter ι),
        aeval Γ (jetTensor k (fun i => (a i : ℚ)) (jetDirection ι ℚ)
          (MvPolynomial.map (Int.castRingHom ℚ) f) w) =
        (∏ i, jetDirection ι K (w i)) -
          (aeval Γ (MvPolynomial.map (Int.castRingHom ℚ) f) /
           aeval (fun i => (a i : K)) (MvPolynomial.map (Int.castRingHom ℚ) f)) *
          ∏ i, blockColumns ((1 : K), Γ - (fun j => (a j : K)),
            fun j l : ι => (1 : Matrix ι ι K) l j) (w i) := by
  obtain ⟨a, ha, hz, hc, hp⟩ := finiteIntegerAnchor f hr hf
  refine ⟨a, ha, hz, hc, hp, ?_⟩
  intro K _ _ k Γ w
  exact ft15JetAnchorWord k a f Γ (fun z b => ft15JetAnchorAction z b) w

end Q484.Quant
