import FT15JetIntegralNumerator
import FT15JetReducedDen
import FT15JetAnchorAction

namespace Q484.Readout

theorem ft15JetIntegralReducedDen {ι : Type} [Fintype ι] [DecidableEq ι]
    (k : ℕ) (a : ι → ℤ) (f : MvPolynomial ι ℤ)
    (ha : MvPolynomial.eval a f ≠ 0) :
    let H := jetTensor k (fun i => (a i : ℚ)) (jetDirection ι ℚ)
      (MvPolynomial.map (Int.castRingHom ℚ) f)
    0 < (MvPolynomial.eval a f).natAbs ∧
      ∀ w m, (∃ b : ℤ, ((MvPolynomial.eval a f).natAbs : ℚ) * (H w).coeff m = (b : ℚ)) ∧
        ((H w).coeff m).den ∣ (MvPolynomial.eval a f).natAbs := by
  exact ft15JetReducedDen k a f ha
    (ft15JetIntegralNumerator k a f ha (fun z b => ft15JetAnchorAction z b)).2

end Q484.Readout
