import Q484.Katz.Entry77JetShort

namespace Q484.Katz
open Q484.Crystal Q484.CrystalFull PowerSeries Matrix
set_option maxHeartbeats 2000000

theorem geoN28ShortFlow {K : Type} [NormedField K] [CharZero K]
    (P W : Matrix (Fin 2) (Fin 2) (MvPowerSeries (Fin 5) K))
    (b v : Fin 5 → K) (a h : K) (c α β k : PowerSeries K)
    (H : Matrix (Fin 2) (Fin 2) (PowerSeries K))
    (flow : (jetShiftMatrix P b v).map derivative =
      jetShiftLongConnection c α β k * jetShiftMatrix P b v) :
    let x := C a + C h * X
    let L := jetShiftShort P W b v c
    let J := entry77JetJ (PowerSeries K)
    let Z := J * L * J
    let w := 2 * x * (x - 1)
    H = J * (w • (!![α,β;-k,-α] : Matrix (Fin 2) (Fin 2) (PowerSeries K))) * J →
    w • Z.map derivative = H * Z ∧
    H 0 0 = w * α ∧ H 0 1 = -(w * β) ∧ H 1 0 = w * k ∧ H 1 1 = -(w * α) := by
  intro x L J Z w actual
  have short : L.map derivative = !![α,β;-k,-α] * L :=
    jetShiftShort_flow P W b v c α β k flow
  have signs : Z.map derivative = J * L.map derivative * J := by
    unfold Z J
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [entry77JetJ, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct]
  constructor
  · rw [signs, short, actual]
    unfold Z J
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [entry77JetJ, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul] <;> ring
  · rw [actual]
    unfold J
    simp [entry77JetJ, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul]

end Q484.Katz
