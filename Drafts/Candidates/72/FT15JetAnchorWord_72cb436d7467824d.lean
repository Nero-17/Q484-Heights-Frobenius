import Q484.Readout.JetBridge

namespace Q484.Readout
open Matrix Q484.Main Q484.Criterion MvPolynomial

theorem ft15JetAnchorWord {ι K : Type} [Fintype ι] [DecidableEq ι] [Field K] [CharZero K]
    (k : ℕ) (a₀ : ι → ℤ) (f : MvPolynomial ι ℤ) (Γ : ι → K)
    (anchor : ∀ z a : ι → K, (jetMatrix z).adjugate *ᵥ (jetMatrix a *ᵥ jetDirection ι K) =
      blockColumns ((1 : K), z - a, fun j i : ι => (1 : Matrix ι ι K) i j))
    (w : Fin k → Letter ι) :
    aeval Γ (jetTensor k (fun i => (a₀ i : ℚ)) (jetDirection ι ℚ)
      (MvPolynomial.map (Int.castRingHom ℚ) f) w) =
    (∏ i, jetDirection ι K (w i)) -
      (aeval Γ (MvPolynomial.map (Int.castRingHom ℚ) f) /
       aeval (fun i => (a₀ i : K)) (MvPolynomial.map (Int.castRingHom ℚ) f)) *
      ∏ i, blockColumns ((1 : K), Γ - (fun j => (a₀ j : K)),
        fun j l : ι => (1 : Matrix ι ι K) l j) (w i) := by
  have hw := congrFun (jetTensor_evaluate k a₀ (MvPolynomial.map (Int.castRingHom ℚ) f) Γ) w
  simp only [polyH, jetMatrix_det, one_pow, one_smul, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, anchor Γ (fun i => (a₀ i : K))] at hw
  exact hw

end Q484.Readout
