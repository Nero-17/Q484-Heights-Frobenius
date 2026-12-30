import Mathlib

namespace Q484.Height.GeoN38

theorem involution {E : Type} [Field E] [Algebra ℚ E] (dimE : Module.finrank ℚ E = 2) :
    ∃ σ : E ≃+* E, σ ≠ RingEquiv.refl E ∧ Function.Involutive σ ∧
      (∀ r : ℚ, σ (algebraMap ℚ E r) = algebraMap ℚ E r) ∧
      ∀ {D : Type} [DivisionRing D] [Algebra ℚ D] (ι : E →ₐ[ℚ] D) (j : D),
        (∀ x : E, j * ι x = ι (σ x) * j) →
        ∀ x : E, MulOpposite.op j * MulOpposite.op (ι x) =
          MulOpposite.op (ι (σ x)) * MulOpposite.op j := by
  letI : Algebra.IsQuadraticExtension ℚ E := ⟨dimE⟩
  have card : Nat.card (E ≃ₐ[ℚ] E) = 2 :=
    (IsGalois.card_aut_eq_finrank ℚ E).trans dimE
  have moved : ∃ σ : E ≃ₐ[ℚ] E, σ ≠ 1 := by
    by_contra! h
    have sub : Subsingleton (E ≃ₐ[ℚ] E) := ⟨fun x y => (h x).trans (h y).symm⟩
    have bound := Finite.card_le_one_iff_subsingleton.mpr sub
    omega
  obtain ⟨σ, hσ⟩ := moved
  have sq : σ ^ 2 = 1 := by
    rw [← card]
    exact pow_card_eq_one'
  have inv : Function.Involutive σ := by
    intro x
    rw [pow_two] at sq
    exact DFunLike.congr_fun sq x
  refine ⟨σ.toRingEquiv, ?_, inv, σ.commutes, ?_⟩
  · intro e
    apply hσ
    ext x
    exact DFunLike.congr_fun e x
  · intro D _ _ ι j swap x
    have h : j * ι (σ x) = ι x * j := by
      simpa only [inv x] using swap (σ x)
    exact congrArg MulOpposite.op h.symm

end Q484.Height.GeoN38
