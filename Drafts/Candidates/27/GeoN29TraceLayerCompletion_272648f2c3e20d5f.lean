import Mathlib

namespace Q484.Height.GeoN29

theorem traceLayerCompletion : ∀ {R : Type} [CommRing R] (I : Ideal R)
    (Z : ∀ n : ℕ, Matrix (Fin 2) (Fin 2) (R ⧸ I^(n+1)))
    (adjacent : ∀ n : ℕ, (Z (n+1)).map (Ideal.Quotient.factor
      (show I^(n+1+1) ≤ I^(n+1) from Ideal.pow_le_pow_right (Nat.le_succ (n+1)))) = Z n),
    (∀ n m : ℕ, ∀ hnm : n ≤ m, (Z m).map (Ideal.Quotient.factor
      (show I^(m+1) ≤ I^(n+1) from Ideal.pow_le_pow_right (Nat.succ_le_succ hnm))) = Z n) ∧
    (∀ [IsAdicComplete I R],
      (∀ A : ∀ n : ℕ, Matrix (Fin 2) (Fin 2) (R ⧸ I^(n+1)),
        (∀ n m : ℕ, ∀ hnm : n ≤ m, (A m).map (Ideal.Quotient.factor
          (show I^(m+1) ≤ I^(n+1) from Ideal.pow_le_pow_right (Nat.succ_le_succ hnm))) = A n) →
        ∃! M : Matrix (Fin 2) (Fin 2) R, ∀ n : ℕ, M.map (Ideal.Quotient.mk (I^(n+1))) = A n) →
      ∃! M : Matrix (Fin 2) (Fin 2) R, ∀ n : ℕ, M.map (Ideal.Quotient.mk (I^(n+1))) = Z n) := by
  intro R _ I Z adjacent
  have allLevels (n m : ℕ) (hnm : n ≤ m) : (Z m).map (Ideal.Quotient.factor
      (show I^(m+1) ≤ I^(n+1) from Ideal.pow_le_pow_right (Nat.succ_le_succ hnm))) = Z n := by
    induction hnm with
    | refl =>
      ext i j
      exact DFunLike.congr_fun (Ideal.Quotient.factor_eq (S := I^(n+1))) (Z n i j)
    | @step m h ih =>
      have upper : I^(m+1+1) ≤ I^(m+1) := Ideal.pow_le_pow_right (Nat.le_succ (m+1))
      have lower : I^(m+1) ≤ I^(n+1) := Ideal.pow_le_pow_right (Nat.succ_le_succ h)
      ext i j
      exact (Ideal.Quotient.factor_comp_apply upper lower (Z (m+1) i j)).symm.trans
        ((congrArg (Ideal.Quotient.factor lower)
          (congrFun (congrFun (adjacent m) i) j)).trans (congrFun (congrFun ih i) j))
  exact ⟨allLevels, fun _ completion => completion Z allLevels⟩

end Q484.Height.GeoN29
