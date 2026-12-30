import ShiftU3Scale
import ShiftU3Labels
import Q484.Readout.FullGridPerm

open CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj

namespace Q484.Readout
open Q484.Geometry

def u3Perm {I : Type} {N : ℕ} (w : I → ZMod N)
    (T : (I → ZMod N) ≃+ (I → ZMod N)) : Equiv.Perm (FullGrid I N) where
  toFun y := (y.1, T y.2.1 + y.1.val • w, fun i => T (y.2.2 i))
  invFun y := (y.1, T.symm (y.2.1 - y.1.val • w), fun i => T.symm (y.2.2 i))
  left_inv := by rintro ⟨j, v, S⟩; simp
  right_inv := by rintro ⟨j, v, S⟩; simp

set_option maxHeartbeats 2200000 in
theorem u3 {K Ω L F : Type} [Field K] [Field Ω] [Field L] [Algebra K Ω]
    [Algebra K L] [Algebra L Ω] [IsScalarTower K L Ω]
    [NontriviallyNormedField F] [Algebra K F] [CharZero F] [CompleteSpace F]
    [CharZero K] [Algebra.IsAlgebraic ℚ K]
    {A : AbelianVariety K} {I V C : Type}
    [AddCommGroup V] [Module ℂ V] [AddCommGroup C]
    (E : VectorExtension A) (x : E.points) {d : ℕ}
    (D : E.parameters (Fin d)) (good : E.goodParameters D)
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] F]
    (log : E.points →+ (Fin d → F)) (hn : E.normalizedLog p D log)
    {J : Type} [Finite J] (W : J → Set (Fin d → F)) (hW : ∀ j, W j ∈ 𝓝 0) :
    ∃ m : ℕ, 0 < m ∧ (∀ j, log (m • x) ∈ W j) ∧
      log x = (m : F)⁻¹ • log (m • x) ∧
      ∀ (N : ℕ), 0 < N →
      ∀ (k : fieldRows E.total Ω →+ C), Function.Injective k →
      ∀ (e : (I → ℂ) ≃ₗ[ℂ] V) (exp : V →+ C), Function.Surjective exp →
      (∀ z : I → ℂ, exp (e z) = 0 ↔ ∀ i, ∃ a : ℤ, z i = a) →
      ∀ u, exp u = k (restrictPoints E.total (fieldPointArrow K Ω) (m • x)) →
      (∀ b : fieldRows E.total Ω, N • b = 0 → ∃ a, towerPoints K L Ω E.total a = b) →
      (∀ c : C, N • c = 0 → ∃ b, k b = c) →
      (∃ q : fieldRows E.total L, N • towerPoints K L Ω E.total q =
        restrictPoints E.total (fieldPointArrow K Ω) (m • x)) →
      ∃ (Q : fieldRows E.total L) (a : (I → ZMod N) →+ fieldRows E.total L),
        N • towerPoints K L Ω E.total Q = restrictPoints E.total (fieldPointArrow K Ω) (m • x) ∧
        k (towerPoints K L Ω E.total Q) = exp ((N : ℂ)⁻¹ • u) ∧
        (∀ v, k (towerPoints K L Ω E.total (a v)) =
          periodValue (exp.comp e.toLinearMap.toAddMonoidHom) N v) ∧
        Function.Bijective (gridPoint Q a) ∧
        ∀ P : fieldRows E.total L, N • P = N • Q →
        ∀ b : (I → ZMod N) →+ fieldRows E.total L, Function.Injective b →
        (∀ t, N • t = 0 → ∃ v, b v = t) →
        ∃ (w : I → ZMod N) (T : (I → ZMod N) ≃+ (I → ZMod N)),
          (∀ y, (gridPoint P b y).val = (gridPoint Q a (u3Perm w T y)).val) ∧
          (∀ y, (gridPoint Q a y).val = (gridPoint P b ((u3Perm w T).symm y)).val) := by
  obtain ⟨_, _, _, _, _, m, hm, hw, _, hlog⟩ :=
    E.u3Scale D good p log hn x W hW
  refine ⟨m, hm, hw, hlog, ?_⟩
  intro N hN k hi e exp onto ker u hu cover alg div
  obtain ⟨Q, a, hQ, hq, ha, bij, changeBasis⟩ :=
    u3Labels E x m N hN k hi e exp onto ker u hu cover alg div
  refine ⟨Q, a, hQ, hq, ha, bij, ?_⟩
  intro P hP b hb ob
  obtain ⟨w, T, h⟩ := changeBasis P hP b hb ob
  have forward (y : FullGrid I N) :
      (gridPoint P b y).val = (gridPoint Q a (u3Perm w T y)).val := by
    obtain ⟨j, v, S⟩ := y
    exact Prod.ext rfl (Prod.ext (h j v S).1 (funext (h j v S).2))
  refine ⟨w, T, forward, fun y => ?_⟩
  rw [forward, Equiv.apply_symm_apply]

end Q484.Readout
