import Q484.Readout.JetSample
import Q484.Readout.JetTensor

namespace Q484.Readout
open MvPolynomial Q484.Main Q484.Criterion

theorem ft15JetIntegralFactors {ι : Type} [Fintype ι] [DecidableEq ι]
    (a : ι → ℤ) (f : MvPolynomial ι ℤ) :
    ∃ B : Letter ι → MvPolynomial ι ℤ,
      ∀ (K : Type) [Field K] [CharZero K] (Γ : ι → K),
      (∀ j, eval Γ (MvPolynomial.map (Int.castRingHom K) (B j)) =
        blockColumns ((1 : K), Γ - (fun i => (a i : K)),
          fun j i : ι => (1 : Matrix ι ι K) i j) j) ∧
      (∀ j, eval (fun i => (a i : K)) (MvPolynomial.map (Int.castRingHom K) (B j)) =
        jetDirection ι K j) ∧
      aeval Γ (MvPolynomial.map (Int.castRingHom ℚ) f) =
        eval Γ (MvPolynomial.map (Int.castRingHom K) f) ∧
      aeval (fun i => (a i : K)) (MvPolynomial.map (Int.castRingHom ℚ) f) =
        (eval a f : K) := by
  let B : Letter ι → MvPolynomial ι ℤ :=
    Sum.elim (fun _ => 1) (Sum.elim (fun i => X i - C (a i))
      (fun ij => C (if ij.1 = ij.2 then 1 else 0)))
  refine ⟨B, ?_⟩
  intro K instK instChar Γ
  have values (z : ι → K) (j : Letter ι) :
      eval z (MvPolynomial.map (Int.castRingHom K) (B j)) =
        blockColumns ((1 : K), z - (fun i => (a i : K)),
          fun j i : ι => (1 : Matrix ι ι K) i j) j := by
    rcases j with (_ | i | ij)
    · change eval z (MvPolynomial.map (Int.castRingHom K) 1) = 1
      simp
    · change eval z (MvPolynomial.map (Int.castRingHom K) (X i - C (a i))) =
        z i - (a i : K)
      simp
    · change eval z (MvPolynomial.map (Int.castRingHom K)
        (C (if ij.1 = ij.2 then (1 : ℤ) else 0))) = (1 : Matrix ι ι K) ij.1 ij.2
      by_cases h : ij.1 = ij.2 <;> simp [h, Matrix.one_apply]
  have castEval (z : ι → K) :
      aeval z (MvPolynomial.map (Int.castRingHom ℚ) f) =
        eval z (MvPolynomial.map (Int.castRingHom K) f) := by
    have h : (aeval z : MvPolynomial ι ℚ →ₐ[ℚ] K).toRingHom.comp
        (MvPolynomial.map (Int.castRingHom ℚ)) =
        (eval z).comp (MvPolynomial.map (Int.castRingHom K)) := by
      ext i <;> simp
    exact DFunLike.congr_fun h f
  refine ⟨values Γ, ?_, castEval Γ, ?_⟩
  · intro j
    rw [values, sub_self]
    rfl
  · rw [castEval]
    have h : (eval (fun i => (a i : K))).comp (MvPolynomial.map (Int.castRingHom K)) =
        (Int.castRingHom K).comp (eval a) := by
      ext i <;> simp
    exact DFunLike.congr_fun h f

end Q484.Readout
