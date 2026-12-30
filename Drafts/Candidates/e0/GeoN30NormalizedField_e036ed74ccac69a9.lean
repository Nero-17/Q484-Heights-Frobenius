import GeoN36Normalization
import GeoN30Field

namespace Q484.Height.GeoN30

theorem normalizedField {K L A : Type*} [Field K] [Field L] [Algebra K L]
    (P : Matrix (Fin 2) (Fin 2) L) (X : A → Matrix (Fin 2) (Fin 2) L)
    (betti : ∀ a i j, ∃ b : K, X a i j = algebraMap K L b)
    (hd : P.det ≠ 0)
    (line : ∃ (b : L) (a : Fin 2 → K), b ≠ 0 ∧ ∀ i, P i 0 = b * algebraMap K L (a i)) :
    ∃ v : Fin 2 → L, ∀ a i j,
      (P⁻¹ * X a * P) i j ∈ IntermediateField.adjoin K (Set.range v) := by
  exact commonPeriodField P X betti (geoN36Normalization P hd line)

end Q484.Height.GeoN30
