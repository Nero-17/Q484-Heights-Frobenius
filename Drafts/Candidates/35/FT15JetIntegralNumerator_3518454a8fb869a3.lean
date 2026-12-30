import FT15JetAnchorWord
import FT15JetIntegralFactors
import Mathlib.Algebra.MvPolynomial.Funext

namespace Q484.Readout
open Matrix Q484.Main Q484.Criterion MvPolynomial

theorem ft15JetIntegralNumerator {ι : Type} [Fintype ι] [DecidableEq ι]
    (k : ℕ) (a : ι → ℤ) (f : MvPolynomial ι ℤ) (ha : eval a f ≠ 0)
    (anchor : ∀ z b : ι → ℚ, (jetMatrix z).adjugate *ᵥ (jetMatrix b *ᵥ jetDirection ι ℚ) =
      blockColumns ((1 : ℚ), z - b, fun j i : ι => (1 : Matrix ι ι ℚ) i j)) :
    let H := jetTensor k (fun i => (a i : ℚ)) (jetDirection ι ℚ)
      (MvPolynomial.map (Int.castRingHom ℚ) f)
    (∀ w, ∃ g : MvPolynomial ι ℤ,
      C (eval a f : ℚ) * H w = MvPolynomial.map (Int.castRingHom ℚ) g) ∧
    (∀ w m, ∃ b : ℤ, (eval a f : ℚ) * (H w).coeff m = (b : ℚ)) := by
  intro H
  obtain ⟨B, hB⟩ := ft15JetIntegralFactors a f
  have atA (p : MvPolynomial ι ℤ) :
      eval (fun i => (a i : ℚ)) (MvPolynomial.map (Int.castRingHom ℚ) p) =
        (eval a p : ℚ) := by
    have h : (eval (fun i => (a i : ℚ))).comp (MvPolynomial.map (Int.castRingHom ℚ)) =
        (Int.castRingHom ℚ).comp (eval a) := by
      ext i <;> simp
    exact DFunLike.congr_fun h p
  have clear (w : Fin k → Letter ι) : ∃ g : MvPolynomial ι ℤ,
      C (eval a f : ℚ) * H w = MvPolynomial.map (Int.castRingHom ℚ) g := by
    refine ⟨C (eval a f) * (∏ i, C (eval a (B (w i)))) - f * ∏ i, B (w i), ?_⟩
    apply MvPolynomial.funext
    intro Γ
    obtain ⟨hz,he,hf,hd⟩ := hB ℚ Γ
    have eqE (j : Letter ι) : (eval a (B j) : ℚ) = jetDirection ι ℚ j :=
      (atA (B j)).symm.trans (he j)
    have val : eval Γ (H w) = _ := ft15JetAnchorWord k a f Γ anchor w
    rw [map_mul, eval_C, val, hf, hd]
    simp only [map_sub, map_mul, map_prod, map_C, eval_C, map_intCast, eqE, hz]
    have hn : (eval a f : ℚ) ≠ 0 := Int.cast_ne_zero.mpr ha
    field_simp
    <;> ring
  refine ⟨clear, ?_⟩
  intro w m
  obtain ⟨g,hg⟩ := clear w
  refine ⟨g.coeff m, ?_⟩
  have hc := congrArg (fun p : MvPolynomial ι ℚ => p.coeff m) hg
  simpa only [coeff_C_mul, coeff_map, map_intCast] using hc

end Q484.Readout
