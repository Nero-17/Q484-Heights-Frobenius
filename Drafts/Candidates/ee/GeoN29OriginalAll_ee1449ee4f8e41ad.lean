import GeoN29OriginalTen
import GeoN32OriginalBound

namespace Q484.Height.GeoN29

theorem originalAll {E D H : Type} [Field E] [DivisionRing D]
    [Algebra ℚ E] [Algebra ℚ D] [Algebra.IsCentral ℚ D]
    (p : ℕ) [Fact p.Prime] [AddCommGroup H] [Module ℂ_[p] H]
    (e : AlgebraicClosure ℚ →+* ℂ_[p]) (χ : E →+* AlgebraicClosure ℚ)
    (dimE : Module.finrank ℚ E = 2) (dimD : Module.finrank ℚ D = 4)
    (ι : E →ₐ[ℚ] D) (σ : E ≃+* E) (nontriv : σ ≠ RingEquiv.refl E)
    (inv : Function.Involutive σ)
    (P : Dᵐᵒᵖ →+* Module.End ℂ_[p] H) (b : Module.Basis (Fin 2) ℂ_[p] H)
    (A : D →ₐ[ℚ] Matrix (Fin 2) (Fin 2) ℂ_[p])
    (rows : ∀ d : D, A d = (LinearMap.toMatrix b b (P (MulOpposite.op d))).transpose) :
    ∃ (u : E) (j : D) (q : ℚ), u ≠ 0 ∧ σ u = -u ∧ j ≠ 0 ∧
      (∀ x : E, j * ι x = ι (σ x) * j) ∧ q ≠ 0 ∧ j ^ 2 = algebraMap ℚ D q ∧
      (∀ d : D, ∃ x y : E, d = ι x + ι y * j) ∧
      ∀ a : ℂ_[p], P (MulOpposite.op (ι u)) (b 0) = a • b 0 →
        P (MulOpposite.op (ι u)) (b 1) = (-a) • b 1 →
        Algebra.trdeg (↥(algebraicClosure ℚ ℂ_[p]))
          (IntermediateField.adjoin (↥(algebraicClosure ℚ ℂ_[p]))
            (Set.range fun r : D × Fin 2 × Fin 2 =>
              LinearMap.toMatrix b b (P (MulOpposite.op r.1)) r.2.1 r.2.2)) ≤ 1 := by
  obtain ⟨u,j,q,hu,neg,hj,swap,hq,sq,decomp,field⟩ :=
    originalTen p e χ dimE dimD ι σ nontriv inv P b A rows
  refine ⟨u,j,q,hu,neg,hj,swap,hq,sq,decomp,?_⟩
  intro a h₀ h₁
  obtain ⟨entries,bound⟩ := field a h₀ h₁
  have one : (1 : Matrix (Fin 2) (Fin 2) (↥(algebraicClosure ℚ ℂ_[p]))).map
      (algebraMap (↥(algebraicClosure ℚ ℂ_[p])) ℂ_[p]) = 1 :=
    Matrix.map_one (algebraMap (↥(algebraicClosure ℚ ℂ_[p])) ℂ_[p]) (map_zero _) (map_one _)
  refine Q484.JointCrystal.geoN32OriginalBound
    (IntermediateField.adjoin (↥(algebraicClosure ℚ ℂ_[p]))
      {LinearMap.toMatrix b b (P (MulOpposite.op j)) 1 0})
    1 1 (fun d : D => LinearMap.toMatrix b b (P (MulOpposite.op d)))
    (by rw [one, Matrix.one_mul]) ?_ bound
  intro d i t
  rw [one, Matrix.one_mul, Matrix.mul_one]
  have h := entries d t i
  rw [rows d, Matrix.transpose_apply] at h
  exact h

end Q484.Height.GeoN29
