import Mathlib

namespace Q484.Katz

theorem geoN28Sys {K S : Type} [Field K] [CommRing S] [Algebra K S]
    (D : S →+ S) (h e : K) (A R Binv : Matrix (Fin 2) (Fin 2) S)
    (R₀ : Matrix (Fin 2) (Fin 2) K)
    (prod : ∀ x y : S, D (x * y) = D x * y + x * D y)
    (dc : ∀ c : K, D (algebraMap K S c) = 0)
    (sys : (R * Binv).map D = algebraMap K S h • (A * (R * Binv))) :
    let T := R * Binv * (R₀⁻¹).map (algebraMap K S) *
      (!![1,0;e,1] : Matrix (Fin 2) (Fin 2) K).map (algebraMap K S)
    T.map D = algebraMap K S h • (A * T) := by
  have right (Y : Matrix (Fin 2) (Fin 2) S) (C : Matrix (Fin 2) (Fin 2) K)
      (eq : Y.map D = algebraMap K S h • (A * Y)) :
      (Y * C.map (algebraMap K S)).map D =
        algebraMap K S h • (A * (Y * C.map (algebraMap K S))) := by
    have deriv : (Y * C.map (algebraMap K S)).map D =
        Y.map D * C.map (algebraMap K S) := by
      apply Matrix.ext
      intro i j
      simp only [Matrix.map_apply, Matrix.mul_apply, Fin.sum_univ_two,
        map_add, prod, dc, mul_zero, add_zero]
    rw [deriv, eq, Matrix.smul_mul, Matrix.mul_assoc]
  intro T
  unfold T
  exact right _ _ (right _ _ sys)

end Q484.Katz
