import Q484.Readout.ActualGrid
import Q484.Readout.DivisionFixed

namespace Q484.Readout
set_option maxHeartbeats 3000000

open CategoryTheory AlgebraicGeometry Q484.Geometry Matrix
open scoped CategoryTheory.MonObj

theorem u3SameMarkActualGrid :
open CategoryTheory AlgebraicGeometry Q484.Readout Q484.Geometry Matrix in
open scoped CategoryTheory.MonObj in
∀ {K L Ω : Type} [Field K] [Field L] [Field Ω]
  [Algebra K L] [Algebra K Ω] [Algebra L Ω] [IsScalarTower K L Ω]
  [Algebra K ℂ] [Algebra Ω ℂ] [IsScalarTower K Ω ℂ]
  {A : AbelianVariety K} {I V : Type} [Fintype I] [DecidableEq I]
  [AddCommGroup V] [Module ℂ V] {N : ℕ} [NeZero N]
    (E : VectorExtension A)
    (e : (I → ℂ) ≃ₗ[ℂ] V) (exp : V →+ fieldRows E.total ℂ)
    (ker : ∀ z : I → ℂ, exp (e z) = 0 ↔ ∀ i, ∃ a : ℤ, z i = a)
    (t : V ≃ₗ[ℂ] (I → ℂ)) (u : V) (Q : fieldRows E.total L)
    (label : (I → ZMod N) →+ fieldRows E.total L)
    (x : E.points) (m : ℕ) (hm : 0 < m)
    (hdiv : N • towerPoints K L Ω E.total Q = restrictPoints E.total (fieldPointArrow K Ω) (m • x))
    (bij : Function.Bijective (gridPoint Q label))
    (hQ : towerPoints K Ω ℂ E.total (towerPoints K L Ω E.total Q) = exp ((N : ℂ)⁻¹ • u))
    (hl : ∀ v, towerPoints K Ω ℂ E.total (towerPoints K L Ω E.total (label v)) =
      periodValue (exp.comp e.toLinearMap.toAddMonoidHom) N v),
    ∃ (hi : Function.Injective label)
      (ho : ∀ y, N • y = 0 → ∃ v, label v = y)
      (hf : ∀ g : L ≃ₐ[K] L, g • (N • Q) = N • Q),
    ∀ (k : ℕ) (g : L ≃ₐ[K] L) (p : Fin k → FullGrid I N),
    let q := orderedGridPerm label hi ho Q hf k g p
    let P := gridPointEquiv Q label hi ho
    let σ := embeddingArrow (conjugateEmbedding K L Ω g)
    (∀ r, (q r).1 = (p r).1) ∧
    (∀ r, g • (P (p r)).val.2.1 = (P (q r)).val.2.1) ∧
    (∀ r j, g • (P (p r)).val.2.2 j = (P (q r)).val.2.2 j) ∧
    globalOrdered label hi ho Q hf k g
      (fun z => ∏ r, globalRow (p r).1.val (p r).2.1 (p r).2.2 (z r)) =
      (fun z => ∏ r, globalRow (q r).1.val (q r).2.1 (q r).2.2 (z r)) ∧
    (∀ r, restrictPoints E.total σ (P (p r)).val.2.1 =
      exp (t.symm ((N : ℂ)⁻¹ • (((q r).1.val : ℂ) • t u + periodMatrix e t *ᵥ
        (fun i => (((q r).2.1 i).val : ℂ)))))) ∧
    ∀ r j, restrictPoints E.total σ ((P (p r)).val.2.2 j) =
      exp (t.symm ((N : ℂ)⁻¹ • (periodMatrix e t *ᵥ (fun i => (((q r).2.2 j i).val : ℂ))))) := by
  intro K L Ω _ _ _ _ _ _ _ _ _ _ A I V _ _ _ _ N _ E e exp ker t u Q label x m hm hdiv bij hQ hl
  have hi : Function.Injective label := by
    intro v w hv
    have heq : gridPoint Q label (0, v, 0) = gridPoint Q label (0, w, 0) := by
      apply Subtype.ext
      change ((0 : Fin N), (0 : Fin N).val • Q + label v, fun j : I => label 0) =
        ((0 : Fin N), (0 : Fin N).val • Q + label w, fun j : I => label 0)
      rw [hv]
    exact congrArg (fun y : FullGrid I N => y.2.1) (bij.1 heq)
  have ho : ∀ y, N • y = 0 → ∃ v, label v = y := by
    intro y hy
    have hy' : N • y = (0 : Fin N).val • (N • Q) := by simp [hy]
    obtain ⟨⟨j, v, S⟩, h⟩ := bij.2 ⟨(0, y, 0), hy', by intro l; simp⟩
    have hrow : (j, j.val • Q + label v, fun l => label (S l)) =
        ((0 : Fin N), y, (0 : I → fieldRows E.total L)) := congrArg Subtype.val h
    obtain ⟨hj, hv⟩ := Prod.mk.inj hrow
    subst j
    exact ⟨v, by simpa using (Prod.mk.inj hv).1⟩
  have hf := divisionFixed E N (m • x) Q hdiv
  exact ⟨hi, ho, hf, fun k g p => actual_grid_action E e exp ker t u Q label hi ho hf hQ hl k g p⟩

end Q484.Readout
