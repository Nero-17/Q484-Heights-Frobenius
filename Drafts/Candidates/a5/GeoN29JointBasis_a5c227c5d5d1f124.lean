import GeoN32JointWitness
import GeoN33Coordinates
import GeoN32EigenMatrix
import GeoN36Columns
import GeoN35Opposite
import GeoN29CharacterChoice
import GeoN29ActionProduct
import GeoN32OriginalBound

namespace Q484.Height.GeoN29

theorem jointBasis {E D H : Type} [Field E] [DivisionRing D]
    [Algebra ℚ E] [Algebra ℚ D] [Algebra.IsCentral ℚ D]
    (p : ℕ) [Fact p.Prime] [AddCommGroup H] [Module ℂ_[p] H]
    (e : AlgebraicClosure ℚ →+* ℂ_[p]) (χ : E →+* AlgebraicClosure ℚ)
    (dimE : Module.finrank ℚ E = 2) (dimD : Module.finrank ℚ D = 4)
    (ι : E →ₐ[ℚ] D) (σ : E ≃+* E) (nontriv : σ ≠ RingEquiv.refl E)
    (inv : Function.Involutive σ) (P : Dᵐᵒᵖ →+* Module.End ℂ_[p] H)
    (hd : Module.finrank ℂ_[p] H = 2) :
    ∃ (u : E) (j : D) (q : ℚ) (b : Module.Basis (Fin 2) ℂ_[p] H),
      u ≠ 0 ∧ σ u = -u ∧ j ≠ 0 ∧ (∀ x : E, j * ι x = ι (σ x) * j) ∧
      q ≠ 0 ∧ j ^ 2 = algebraMap ℚ D q ∧
      P (MulOpposite.op (ι u)) (b 0) = e (χ u) • b 0 ∧
      P (MulOpposite.op (ι u)) (b 1) = (-e (χ u)) • b 1 ∧
      Algebra.trdeg (↥(algebraicClosure ℚ ℂ_[p]))
        (IntermediateField.adjoin (↥(algebraicClosure ℚ ℂ_[p]))
          (Set.range fun r : D × Fin 2 × Fin 2 =>
            LinearMap.toMatrix b b (P (MulOpposite.op r.1)) r.2.1 r.2.2)) ≤ 1 := by
  obtain ⟨u,j,q,hu,neg,hj,swap,hq,sq,decomp⟩ :=
    GeoN32.jointWitness dimE dimD ι σ nontriv inv
  obtain ⟨c,_,hc⟩ := (GeoN33.coordinates dimE σ u hu neg).1
  letI : Algebra ℚ (Module.End ℂ_[p] H) :=
    Algebra.compHom (Module.End ℂ_[p] H) (algebraMap ℚ ℂ_[p])
  have rat : P.comp (algebraMap ℚ Dᵐᵒᵖ) = algebraMap ℚ (Module.End ℂ_[p] H) :=
    Subsingleton.elim _ _
  let ρ : Dᵐᵒᵖ →ₐ[ℚ] Module.End ℂ_[p] H :=
    { P with commutes' := fun r => DFunLike.congr_fun rat r }
  have commute (x y : E) : Commute (ι x) (ι y) := by
    change ι x * ι y = ι y * ι x
    rw [← map_mul, ← map_mul, mul_comm x y]
  have scalar : (e (χ u)) ^ 2 = algebraMap ℚ ℂ_[p] c := by
    have eq : (e.comp χ).comp (algebraMap ℚ E) = algebraMap ℚ ℂ_[p] :=
      Subsingleton.elim _ _
    rw [← map_pow, ← map_pow, hc]
    exact DFunLike.congr_fun eq c
  have square : ∀ x : H, P (MulOpposite.op (ι u)) (P (MulOpposite.op (ι u)) x) =
      (e (χ u)) ^ 2 • x := by
    intro x
    have h := (ρ.comp (ι.toOpposite commute)).commutes c
    rw [← hc, map_pow, pow_two] at h
    rw [scalar]
    exact DFunLike.congr_fun h x
  have sep : e (χ u) ≠ -(e (χ u)) := by
    intro he
    have hz : (2 : ℂ_[p]) * e (χ u) = 0 := by
      rw [two_mul]
      exact eq_neg_iff_add_eq_zero.mp he
    exact hu ((e.comp χ).injective
      (((mul_eq_zero.mp hz).resolve_left (by norm_num)).trans (map_zero (e.comp χ)).symm))
  have pos : 0 < Module.finrank ℂ_[p] H := by omega
  letI : Nontrivial H := Module.nontrivial_of_finrank_pos pos
  have ns : ∀ r : ℂ_[p], ¬ ∀ x : H, P (MulOpposite.op (ι u)) x = r • x := by
    intro r hr
    have comm : j * ι u = ι u * j := by
      apply MulOpposite.op_injective
      apply P.injective
      rw [MulOpposite.op_mul, MulOpposite.op_mul, map_mul, map_mul]
      ext x
      change P (MulOpposite.op (ι u)) (P (MulOpposite.op j) x) =
        P (MulOpposite.op j) (P (MulOpposite.op (ι u)) x)
      rw [hr, hr x, map_smul]
    have eq : σ u = u := ι.injective (mul_right_cancel₀ hj ((swap u).symm.trans comm))
    apply sep
    calc
      e (χ u) = e (χ (σ u)) := by rw [eq]
      _ = -e (χ u) := by rw [neg, map_neg, map_neg]
  obtain ⟨b,diagonal,_⟩ :=
    GeoN32EigenMatrix.eigenMatrix (P (MulOpposite.op (ι u))) (e (χ u)) hd square sep ns
  obtain ⟨h₀,h₁⟩ := GeoN36.columns (P (MulOpposite.op (ι u))) (e (χ u)) b diagonal
  refine ⟨u,j,q,b,hu,neg,hj,swap,hq,sq,h₀,h₁,?_⟩
  obtain ⟨A,rows,_⟩ := GeoN35.pullbackMatrix b ρ
  obtain ⟨τ,τ₀,_,_,restrict,separate,diag,entry⟩ :=
    characterChoice p e χ dimE ι σ u hu neg P b A rows j (e (χ u)) h₀ h₁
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
  have one : (1 : Matrix (Fin 2) (Fin 2) (↥(algebraicClosure ℚ ℂ_[p]))).map
      (algebraMap (↥(algebraicClosure ℚ ℂ_[p])) ℂ_[p]) = 1 :=
    Matrix.map_one (algebraMap (↥(algebraicClosure ℚ ℂ_[p])) ℂ_[p]) (map_zero _) (map_one _)
  refine Q484.JointCrystal.geoN32OriginalBound
    (IntermediateField.adjoin (↥(algebraicClosure ℚ ℂ_[p])) {A j 0 1})
    1 1 (fun d : D => LinearMap.toMatrix b b (P (MulOpposite.op d)))
    (by rw [one, Matrix.one_mul]) ?_ bound
  intro d i t
  rw [one, Matrix.one_mul, Matrix.mul_one]
  have h : A d t i ∈ IntermediateField.adjoin (↥(algebraicClosure ℚ ℂ_[p])) {A j 0 1} := by
    obtain ⟨x,y,hxy⟩ := decomp d
    rw [hxy, map_add, map_mul, diag x, diag y]
    exact entries ![τ₀ x, τ₀ (σ x)] ![τ₀ y, τ₀ (σ y)] t i
  rw [rows d, Matrix.transpose_apply] at h
  exact h

end Q484.Height.GeoN29
