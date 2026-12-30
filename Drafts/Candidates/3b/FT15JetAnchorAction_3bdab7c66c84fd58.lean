import Q484.Readout.JetSample

namespace Q484.Readout
open Matrix Q484.Main Q484.Criterion

theorem ft15JetAnchorAction {ι K : Type} [Fintype ι] [DecidableEq ι] [Field K]
    (Γ a₀ : ι → K) :
    (jetMatrix Γ).adjugate *ᵥ (jetMatrix a₀ *ᵥ jetDirection ι K) =
      blockColumns ((1 : K), Γ - a₀, fun j i : ι => (1 : Matrix ι ι K) i j) := by
  have h : jetMatrix Γ *ᵥ
      blockColumns ((1 : K), Γ - a₀, fun j i : ι => (1 : Matrix ι ι K) i j) =
      jetMatrix a₀ *ᵥ jetDirection ι K := by
    unfold jetMatrix jetDirection
    rw [LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec]
    change coordinateShear (-Γ) (blockColumns _) = coordinateShear (-a₀) (blockColumns _)
    rw [← blockColumns_jetShear, ← blockColumns_jetShear]
    change blockColumns ((1 : K), Γ - a₀ - (1 : K) • Γ,
      fun j i : ι => (1 : Matrix ι ι K) i j) =
      blockColumns ((1 : K), (0 : ι → K) - (1 : K) • a₀,
      fun j i : ι => (1 : Matrix ι ι K) i j)
    rw [one_smul, one_smul, sub_right_comm, sub_self]
  rw [← h, Matrix.mulVec_mulVec, Matrix.adjugate_mul, jetMatrix_det,
    one_smul, Matrix.one_mulVec]

end Q484.Readout
