import GeoN29CharacterChoice
import GeoN29ActionProduct
import GeoN32JointWitness

namespace Q484.Height.GeoN29

theorem originalTen {E D H : Type} [Field E] [DivisionRing D]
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
        (∀ (d : D) (i t : Fin 2), A d i t ∈
          IntermediateField.adjoin (↥(algebraicClosure ℚ ℂ_[p]))
            {LinearMap.toMatrix b b (P (MulOpposite.op j)) 1 0}) ∧
        Algebra.trdeg (↥(algebraicClosure ℚ ℂ_[p]))
          (IntermediateField.adjoin (↥(algebraicClosure ℚ ℂ_[p]))
            {LinearMap.toMatrix b b (P (MulOpposite.op j)) 1 0}) ≤ 1 := by
  obtain ⟨u,j,q,hu,neg,hj,swap,hq,sq,decomp⟩ :=
    GeoN32.jointWitness dimE dimD ι σ nontriv inv
  refine ⟨u,j,q,hu,neg,hj,swap,hq,sq,decomp,?_⟩
  intro a h₀ h₁
  obtain ⟨τ,τ₀,_,_,restrict,sep,diag,entry⟩ :=
    characterChoice p e χ dimE ι σ u hu neg P b A rows j a h₀ h₁
  have ordered : A (ι u) = Matrix.diagonal ![τ u, -τ u] := by
    rw [diag u]
    apply congrArg Matrix.diagonal
    funext i
    fin_cases i
    · exact restrict u
    · have second : τ (σ u) = -τ u := by rw [neg, map_neg]
      exact (restrict (σ u)).trans second
  obtain ⟨entries,bound⟩ := actionProduct (↥(algebraicClosure ℚ ℂ_[p]))
    ι σ u j A (τ u) q swap neg ordered sep hq sq
  rw [← entry]
  refine ⟨?_,bound⟩
  intro d i t
  obtain ⟨x,y,hxy⟩ := decomp d
  rw [hxy, map_add, map_mul, diag x, diag y]
  exact entries ![τ₀ x, τ₀ (σ x)] ![τ₀ y, τ₀ (σ y)] i t

end Q484.Height.GeoN29
