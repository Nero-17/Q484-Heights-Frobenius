import GeoN28Sys

namespace Q484.Katz

theorem geoN28Gauge {K S : Type} [Field K] [CommRing S] [Algebra K S]
    (D : S →+ S) (h e : K) (A R Binv H : Matrix (Fin 2) (Fin 2) S)
    (R₀ : Matrix (Fin 2) (Fin 2) K)
    (prod : ∀ x y : S, D (x * y) = D x * y + x * D y)
    (dc : ∀ c : K, D (algebraMap K S c) = 0)
    (gauge : R.map D = algebraMap K S h • (A * R) - R * H)
    (horizontal : Binv.map D = H * Binv) :
    let T := R * Binv * (R₀⁻¹).map (algebraMap K S) *
      (!![1,0;e,1] : Matrix (Fin 2) (Fin 2) K).map (algebraMap K S)
    T.map D = algebraMap K S h • (A * T) := by
  apply geoN28Sys D h e A R Binv R₀ prod dc
  have deriv : (R * Binv).map D = R.map D * Binv + R * Binv.map D := by
    apply Matrix.ext
    intro i j
    simp only [Matrix.map_apply, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two,
      map_add, prod]
    ac_rfl
  rw [deriv, gauge, horizontal, sub_mul, Matrix.smul_mul, Matrix.mul_assoc A R Binv,
    Matrix.mul_assoc R H Binv, sub_add_cancel]

end Q484.Katz
