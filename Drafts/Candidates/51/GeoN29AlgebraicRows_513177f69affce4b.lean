import GeoN35Opposite
import GeoN29CharacterChoice
import GeoN29ActionProduct
import GeoN29BasisReturn

namespace Q484.Height.GeoN29

theorem algebraicRows {E D V H : Type} [Field E] [DivisionRing D]
    [Algebra ℚ E] [Algebra ℚ D] (p : ℕ) [Fact p.Prime]
    [AddCommGroup V] [Module (↥(algebraicClosure ℚ ℂ_[p])) V]
    [AddCommGroup H] [Module ℂ_[p] H]
    (κ : AlgebraicClosure ℚ →+* ℂ_[p]) (χ : E →+* AlgebraicClosure ℚ)
    (dimE : Module.finrank ℚ E = 2) (ι : E →ₐ[ℚ] D) (σ : E ≃+* E)
    (u : E) (hu : u ≠ 0) (neg : σ u = -u) (j : D) (q : ℚ)
    (swap : ∀ x : E, j * ι x = ι (σ x) * j) (hq : q ≠ 0)
    (sq : j ^ 2 = algebraMap ℚ D q)
    (decomp : ∀ z : D, ∃ x y : E, z = ι x + ι y * j)
    (P : Dᵐᵒᵖ →+* Module.End ℂ_[p] H)
    (b d : Module.Basis (Fin 2) (↥(algebraicClosure ℚ ℂ_[p])) V)
    (e : TensorProduct (↥(algebraicClosure ℚ ℂ_[p])) ℂ_[p] V ≃ₗ[ℂ_[p]] H)
    (a : ℂ_[p])
    (h₀ : P (MulOpposite.op (ι u)) (((d.baseChange ℂ_[p]).map e) 0) =
      a • (((d.baseChange ℂ_[p]).map e) 0))
    (h₁ : P (MulOpposite.op (ι u)) (((d.baseChange ℂ_[p]).map e) 1) =
      (-a) • (((d.baseChange ℂ_[p]).map e) 1)) :
    Algebra.trdeg (↥(algebraicClosure ℚ ℂ_[p]))
      (IntermediateField.adjoin (↥(algebraicClosure ℚ ℂ_[p]))
        (Set.range fun r : D × Fin 2 × Fin 2 =>
          LinearMap.toMatrix ((b.baseChange ℂ_[p]).map e) ((b.baseChange ℂ_[p]).map e)
            (P (MulOpposite.op r.1)) r.2.1 r.2.2)) ≤ 1 := by
  letI : Algebra ℚ (Module.End ℂ_[p] H) :=
    Algebra.compHom (Module.End ℂ_[p] H) (algebraMap ℚ ℂ_[p])
  have rat : P.comp (algebraMap ℚ Dᵐᵒᵖ) = algebraMap ℚ (Module.End ℂ_[p] H) :=
    Subsingleton.elim _ _
  let ρ : Dᵐᵒᵖ →ₐ[ℚ] Module.End ℂ_[p] H :=
    { P with commutes' := fun r => DFunLike.congr_fun rat r }
  obtain ⟨A,rows,_⟩ := GeoN35.pullbackMatrix ((d.baseChange ℂ_[p]).map e) ρ
  obtain ⟨τ,τ₀,_,_,restrict,separate,diag,_⟩ :=
    characterChoice p κ χ dimE ι σ u hu neg P ((d.baseChange ℂ_[p]).map e) A rows j a h₀ h₁
  have ordered : A (ι u) = Matrix.diagonal ![τ u, -τ u] := by
    rw [diag u]
    apply congrArg Matrix.diagonal
    funext i
    fin_cases i
    · exact restrict u
    · have second : τ (σ u) = -τ u := by rw [neg, map_neg]
      exact (restrict (σ u)).trans second
  obtain ⟨entries,bound⟩ := actionProduct (↥(algebraicClosure ℚ ℂ_[p]))
    ι σ u j A (τ u) q swap neg ordered separate hq sq
  refine basisReturn b d e (fun z : D => P (MulOpposite.op z))
    (IntermediateField.adjoin (↥(algebraicClosure ℚ ℂ_[p])) {A j 0 1}) ?_ bound
  intro z i t
  have h : A z t i ∈ IntermediateField.adjoin (↥(algebraicClosure ℚ ℂ_[p])) {A j 0 1} := by
    obtain ⟨x,y,hxy⟩ := decomp z
    rw [hxy, map_add, map_mul, diag x, diag y]
    exact entries ![τ₀ x, τ₀ (σ x)] ![τ₀ y, τ₀ (σ y)] t i
  rw [rows z, Matrix.transpose_apply] at h
  exact h

end Q484.Height.GeoN29
