import GeoN32ActionSwap
import GeoN32SwapProduct
import GeoN30RepresentedSpan

namespace Q484.Height.GeoN29

theorem actionProduct {E D L : Type} [Field E] [DivisionRing D] [Field L]
    [Algebra ℚ E] [Algebra ℚ D] [Algebra ℚ L]
    (k : Type) [Field k] [CharZero k] [Algebra k L]
    (ι : E →ₐ[ℚ] D) (σ : E ≃+* E) (u : E) (j : D)
    (R : D →ₐ[ℚ] Matrix (Fin 2) (Fin 2) L) (a : L) (q : ℚ)
    (swap : ∀ x : E, j * ι x = ι (σ x) * j) (neg : σ u = -u)
    (diag : R (ι u) = Matrix.diagonal ![a, -a]) (sep : a ≠ -a)
    (hq : q ≠ 0) (sq : j ^ 2 = algebraMap ℚ D q) :
    (∀ (X Y : Fin 2 → k) (i t : Fin 2),
      (Matrix.diagonal (fun r => algebraMap k L (X r)) +
        Matrix.diagonal (fun r => algebraMap k L (Y r)) * R j) i t ∈
        IntermediateField.adjoin k {R j 0 1}) ∧
    Algebra.trdeg k (IntermediateField.adjoin k {R j 0 1}) ≤ 1 := by
  obtain ⟨exchange, square⟩ := GeoN32.actionSwap k ι σ u j R a q swap neg diag sq
  exact GeoN32.swapProduct k (R j) a (-a) sep exchange q hq square

theorem sameBasisSpan {E D L V : Type} [Field E] [DivisionRing D] [Field L]
    [Algebra ℚ E] [Algebra ℚ D] [Algebra ℚ L]
    [AddCommGroup V] [Module L V] [Algebra ℚ (Module.End L V)]
    (dimE : Module.finrank ℚ E = 2) (τ : E →ₐ[ℚ] L) (ι : E →ₐ[ℚ] D)
    (σ : E ≃+* E) (j : D) (b : Module.Basis (Fin 2) L V)
    (ρ : D →ₐ[ℚ] Module.End L V) (R : D →ₐ[ℚ] Matrix (Fin 2) (Fin 2) L)
    (same : ∀ d : D, R d = LinearMap.toMatrix b b (ρ d))
    (columns : ∀ x : E, ρ (ι x) (b 0) = τ x • b 0 ∧
      ρ (ι x) (b 1) = τ (σ x) • b 1)
    (decomp : ∀ d : D, ∃ x y : E, d = ι x + ι y * j) :
    ∃ τ₀ : E →ₐ[ℚ] ↥(algebraicClosure ℚ L),
      (∀ x : E, (τ₀ x : L) = τ x) ∧
      (∀ x : E, R (ι x) = Matrix.diagonal
        (fun r : Fin 2 => algebraMap (↥(algebraicClosure ℚ L)) L (![τ₀ x, τ₀ (σ x)] r))) ∧
      ∀ d : D, ∃ X Y : Fin 2 → ↥(algebraicClosure ℚ L),
        R d = Matrix.diagonal (fun r => algebraMap (↥(algebraicClosure ℚ L)) L (X r)) +
          Matrix.diagonal (fun r => algebraMap (↥(algebraicClosure ℚ L)) L (Y r)) * R j := by
  letI : FiniteDimensional ℚ E := FiniteDimensional.of_finrank_pos
    (by omega : 0 < Module.finrank ℚ E)
  have mem (x : E) : τ x ∈ algebraicClosure ℚ L :=
    (map_mem_algebraicClosure_iff τ).mpr
      (mem_algebraicClosure_iff.mpr (Algebra.IsAlgebraic.isAlgebraic x))
  let τ₀ : E →ₐ[ℚ] ↥(algebraicClosure ℚ L) :=
    { toFun := fun x => ⟨τ x, mem x⟩
      map_one' := Subtype.ext (map_one τ)
      map_zero' := Subtype.ext (map_zero τ)
      map_add' := fun x y => Subtype.ext (map_add τ x y)
      map_mul' := fun x y => Subtype.ext (map_mul τ x y)
      commutes' := fun q => by
        apply Subtype.ext
        have rat : algebraMap ℚ L =
            (algebraMap (↥(algebraicClosure ℚ L)) L).comp
              (algebraMap ℚ (↥(algebraicClosure ℚ L))) := Subsingleton.elim _ _
        exact (τ.commutes q).trans (DFunLike.congr_fun rat q) }
  have diag (x : E) : R (ι x) = Matrix.diagonal
      (fun r : Fin 2 => algebraMap (↥(algebraicClosure ℚ L)) L (![τ₀ x, τ₀ (σ x)] r)) := by
    rw [same]
    obtain ⟨h₀,h₁⟩ := columns x
    ext i t
    fin_cases i <;> fin_cases t <;>
      simp [LinearMap.toMatrix_apply, Matrix.diagonal_apply, h₀, h₁, τ₀]
  refine ⟨τ₀, fun _ => rfl, diag, ?_⟩
  exact GeoN30.representedSpan (k := ↥(algebraicClosure ℚ L)) ι j R.toRingHom decomp
    (fun x => ⟨![τ₀ x, τ₀ (σ x)], diag x⟩)

end Q484.Height.GeoN29
