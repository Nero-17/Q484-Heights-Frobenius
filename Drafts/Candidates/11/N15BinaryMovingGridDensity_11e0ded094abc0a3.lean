import Q484.Quant.MovingStage
import Q484.Quant.Pool
import N15BinaryGroupCount
import N15BinaryOrbitDensity

namespace Q484.Quant
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

open Q484.Main Q484.Stopping Q484.Upper Q484.Readout Finset Filter
open scoped Classical

theorem n15BinaryMovingGridDensity :
∀ {I M : Type} [Fintype I] [DecidableEq I] [NormedField M] [CharZero M]
    {d u : ℕ} {E₀ : ℝ} {z₀ : I → M} (x : QuantitativeInput d u E₀ z₀)
    (hk : 1 ≤ ((Fintype.card I * d : ℕ) : ℝ)) {A β L a : ℝ}
    (hA : 1 ≤ A) (hb : 0 < β) (hl : 0 < L) (ha : 0 < a)
    (j : ℕ → ℕ) (hj : ∀ᶠ n in atTop, j n < u),
    ∀ᶠ n in atTop,
    let y := x.powerStage A n (j n)
    let r := ⌊Real.log 2 * y ^ β / Real.log y⌋₊
    let D := y ^ ((r : ℝ) / L)
    let pool := primeWindowSet ⌊y⌋₊
    0 < r ∧ Real.log 2 / 40 * y / Real.log y ≤ pool.card ∧ pool.Nonempty ∧
    (∀ p ∈ pool, y < p ∧ (p : ℝ) ≤ 2 * y ∧ Nat.Prime p) ∧
    ∀ {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]
    [Algebra F K] [IsScalarTower ℚ F K] [FiniteDimensional F K] [IsGalois F K]
    [Fintype (K ≃ₐ[F] K)] {E : Type}
    [AddCommGroup E] [DistribMulAction (K ≃ₐ[F] K) E]
    (k : ℕ) [∀ l : ↥pool, Fact l.val.Prime]
    {N q : ℕ} [NeZero N] (hq : q ∣ N) (hd : ∀ l : ↥pool, l.val ∣ N)
    (eqns : Set ((Fin k → Letter I) → ℤ))
    (B : ∀ l : ↥pool, Submodule (ZMod l.val) ((Fin k → Letter I) → ZMod l.val))
    (hc : ∀ l : ↥pool, IsCompl (reducedEquationLattice l.val eqns) (B l))
    (label : (I → ZMod N) →+ E) (hi : Function.Injective label)
    (ho : ∀ t : E, N • t = 0 → ∃ u, label u = t)
    (Q : E) (hf : ∀ g : K ≃ₐ[F] K, g • (N • Q) = N • Q),
    let e := fun _ : Fin k => (Sum.inl () : Letter I)
    let act := globalOrdered label hi ho Q hf k
    (∀ z : ∀ l : ↥pool, B l →ₗ[ZMod l.val] reducedEquationLattice l.val eqns,
      Nonempty (OrbitData e pool hq hd eqns B hc act r ⌈y⌉₊ z (D ^ (-a))) ∨
      Nonempty (NodeOrbitData e pool hq hd eqns B hc act r ⌈y⌉₊ z ((⌈D⌉₊ : ℝ) ^ (-a)))) →
    ∀ z : ∀ l : ↥pool, B l →ₗ[ZMod l.val] reducedEquationLattice l.val eqns,
      ((univ.filter (fun g : K ≃ₐ[F] K => complementEvent
        (fun l : ↥pool => reducedEquationLattice l.val eqns) B hc
        (fun l => galOrdered (hd l) label hi ho Q hf k) r g z)).card : ℝ) /
        (univ : Finset (K ≃ₐ[F] K)).card ≤
        (Module.finrank ℚ F : ℝ) * D ^ (-a) := by
  intro I M _ _ _ _ d u E₀ z₀ x hk A β L a hA hb hl ha j hj
  have hy := (x.moving_stage hk hA (show (0 : ℝ) ≤ 4 by norm_num) j hj).1
  filter_upwards [hy.eventually (n15BinaryGroupCount hb).1, hy.eventually real_prime_window] with n hr hp
  intro y r D pool
  refine ⟨hr.2.1, hp.1, hp.2.1, hp.2.2, ?_⟩
  intro K F _ _ _ _ _ _ _ _ _ E _ _ k _ N q _ hq hd eqns B hc label hi ho Q hf
  exact n15BinaryOrbitDensity (K := K) (F := F) (y := y) (β := β) (L := L) (a := a)
    k pool hq hd eqns B hc label hi ho Q hf (zero_lt_one.trans hr.1) hl ha
    (fun p h => (hp.2.2 p h).1.le) hr.2.1

end Q484.Quant
