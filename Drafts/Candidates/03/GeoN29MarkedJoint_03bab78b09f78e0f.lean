import GeoN32JointWitness
import GeoN29MarkedEigen
import GeoN29AlgebraicRows

namespace Q484.Height.GeoN29

theorem markedJoint : ∀ {E D H V O R : Type} [Field E] [DivisionRing D]
    [Algebra ℚ E] [Algebra ℚ D] [Algebra.IsCentral ℚ D] [Ring O] [Ring R]
    (p : ℕ) [Fact p.Prime] [AddCommGroup H] [Module ℂ_[p] H]
    [AddCommGroup V] [Module (↥(algebraicClosure ℚ ℂ_[p])) V]
    (κ : AlgebraicClosure ℚ →+* ℂ_[p]) (χ : E →+* AlgebraicClosure ℚ)
    (dimE : Module.finrank ℚ E = 2) (dimD : Module.finrank ℚ D = 4)
    (ι : E →ₐ[ℚ] D) (σ : E ≃+* E) (nontriv : σ ≠ RingEquiv.refl E)
    (inv : Function.Involutive σ)
    (sp : O →+* R) (inj : Function.Injective sp) (inclD : R →+* D)
    (embed : Function.Injective inclD) (π₀ : O) (β : R) (α : E)
    (chosen : inclD β = ι α)
    (T : O → Module.End (↥(algebraicClosure ℚ ℂ_[p])) V)
    (P : Dᵐᵒᵖ →+* Module.End ℂ_[p] H)
    (e : TensorProduct (↥(algebraicClosure ℚ ℂ_[p])) ℂ_[p] V ≃ₗ[ℂ_[p]] H)
    (v : ((↥(algebraicClosure ℚ ℂ_[p])) × (↥(algebraicClosure ℚ ℂ_[p]))) ≃ₗ[↥(algebraicClosure ℚ ℂ_[p])] V)
    (b : Module.Basis (Fin 2) (↥(algebraicClosure ℚ ℂ_[p])) V)
    (same : sp π₀ = β) (nonint : ∀ z : ℤ, π₀ ≠ (z : O))
    (compare : ∀ x, e ((T π₀).baseChange ℂ_[p] x) = P (MulOpposite.op (ι α)) (e x))
    (b₀ c : ℤ) (rel : π₀ ^ 2 + (b₀ : O) * π₀ + (c : O) = 0),
    ∃ (u : E) (j : D) (q : ℚ), u ≠ 0 ∧ σ u = -u ∧ j ≠ 0 ∧
      (∀ x : E, j * ι x = ι (σ x) * j) ∧ q ≠ 0 ∧ j ^ 2 = algebraMap ℚ D q ∧
      (∀ z : D, ∃ x y : E, z = ι x + ι y * j) ∧
      ((∃ r s : ℚ, α = algebraMap ℚ E r + algebraMap ℚ E s * u) →
      ∀ a : ↥(algebraicClosure ℚ ℂ_[p]), a ≠ -a →
      (∀ x : H, P (MulOpposite.op (ι u)) (P (MulOpposite.op (ι u)) x) =
        (algebraMap (↥(algebraicClosure ℚ ℂ_[p])) ℂ_[p] a) ^ 2 • x) →
      (∀ r : ℂ_[p], ¬ ∀ x : H, P (MulOpposite.op (ι u)) x = r • x) →
      (∀ z : ℚ, ι α ≠ algebraMap ℚ D z) ∧
      ∃ d : Module.Basis (Fin 2) (↥(algebraicClosure ℚ ℂ_[p])) V,
        P (MulOpposite.op (ι u)) (((d.baseChange ℂ_[p]).map e) 0) =
          algebraMap (↥(algebraicClosure ℚ ℂ_[p])) ℂ_[p] a • (((d.baseChange ℂ_[p]).map e) 0) ∧
        P (MulOpposite.op (ι u)) (((d.baseChange ℂ_[p]).map e) 1) =
          (-algebraMap (↥(algebraicClosure ℚ ℂ_[p])) ℂ_[p] a) • (((d.baseChange ℂ_[p]).map e) 1) ∧
        Algebra.trdeg (↥(algebraicClosure ℚ ℂ_[p]))
          (IntermediateField.adjoin (↥(algebraicClosure ℚ ℂ_[p]))
            (Set.range fun r : D × Fin 2 × Fin 2 =>
              LinearMap.toMatrix ((b.baseChange ℂ_[p]).map e) ((b.baseChange ℂ_[p]).map e)
                (P (MulOpposite.op r.1)) r.2.1 r.2.2)) ≤ 1) := by
  intro E D H V O R _ _ _ _ _ _ _ p _ _ _ _ _ κ χ dimE dimD ι σ nontriv inv
    sp inj inclD embed π₀ β α chosen T P e v b same nonint compare b₀ c rel
  obtain ⟨u,j,q,hu,neg,hj,swap,hq,sq,decomp⟩ :=
    GeoN32.jointWitness dimE dimD ι σ nontriv inv
  refine ⟨u,j,q,hu,neg,hj,swap,hq,sq,decomp,?_⟩
  intro coords a sep square ns
  obtain ⟨irr,d,h₀,h₁⟩ := markedEigen sp inj inclD embed ι π₀ β α u chosen
    T P e v same nonint compare b₀ c rel coords a sep square ns
  exact ⟨irr,d,h₀,h₁,algebraicRows p κ χ dimE ι σ u hu neg j q swap hq sq
    decomp P b d e (algebraMap (↥(algebraicClosure ℚ ℂ_[p])) ℂ_[p] a) h₀ h₁⟩

end Q484.Height.GeoN29
