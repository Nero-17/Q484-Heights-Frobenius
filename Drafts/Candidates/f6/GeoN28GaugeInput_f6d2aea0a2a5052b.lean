import Q484.Katz.Entry77Gauge

namespace Q484.Katz

theorem geoN28GaugeInput {K S : Type} [Field K] [CommRing S] [CharZero S]
    [Algebra ℚ S] [Algebra K S]
    (D : S →+ S) (h : K) (x : S) (H : Matrix (Fin 2) (Fin 2) S)
    (prod : ∀ z w : S, D (z*w) = D z * w + z * D w)
    (dx : D x = algebraMap K S h * (2*x*(x-1)))
    (shortConnection : H = algebraMap K S h • entry77GaugeA x) :
    (entry77GaugeU x).map D =
      algebraMap K S h • ((!![0,1;-(x*(x-1)),0] : Matrix (Fin 2) (Fin 2) S) *
        entry77GaugeU x) - entry77GaugeU x * H := by
  have h3 : 3 * algebraMap ℚ S (1/3) = 1 := by
    simpa only [map_mul,map_ofNat,map_one] using
      congrArg (algebraMap ℚ S) (show (3:ℚ)*(1/3) = 1 by norm_num)
  have h1 : D 1 = 0 := by
    have he := prod 1 1
    rw [one_mul,mul_one,one_mul] at he
    exact left_eq_add.mp he
  have hr : 3 * entry77GaugeR x = 1 - 2*x := by
    unfold entry77GaugeR
    linear_combination (1-2*x) * h3
  have hd : 3 * D (entry77GaugeR x) = -(2 * (algebraMap K S h * (2*x*(x-1)))) := by
    have he := congrArg D hr
    simp only [show (3:S) = 1+1+1 by norm_num,show (2:S) = 1+1 by norm_num,
      add_mul,one_mul,map_add,map_sub,h1,dx] at he
    linear_combination he
  have hd' : D (entry77GaugeR x) =
      -(algebraMap K S h * (x*(x-1))) -
      algebraMap K S h * (x*(x-1)) * algebraMap ℚ S (1/3) := by
    linear_combination algebraMap ℚ S (1/3) * hd -
      (D (entry77GaugeR x) + algebraMap K S h * (x*(x-1))) * h3
  rw [shortConnection]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul,
      entry77GaugeU, entry77GaugeA, h1, hd'] <;> ring

end Q484.Katz
