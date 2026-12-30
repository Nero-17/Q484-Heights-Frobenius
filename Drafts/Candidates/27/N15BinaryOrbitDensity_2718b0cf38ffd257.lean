import Q484.Upper.Data
import Q484.Upper.NodeData
import Q484.Readout.GlobalOrdered

namespace Q484.Quant
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

open Q484.Main Q484.Stopping Q484.Upper Q484.Readout Finset
open scoped Classical

theorem n15BinaryOrbitDensity :
∀ {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]
    [Algebra F K] [IsScalarTower ℚ F K] [FiniteDimensional F K] [IsGalois F K]
    [Fintype (K ≃ₐ[F] K)] {I E : Type} [Fintype I] [DecidableEq I]
    [AddCommGroup E] [DistribMulAction (K ≃ₐ[F] K) E]
    (k : ℕ) (pool : Finset ℕ) [∀ l : ↥pool, Fact l.val.Prime]
    {N q : ℕ} [NeZero N] (hq : q ∣ N) (hd : ∀ l : ↥pool, l.val ∣ N)
    (eqns : Set ((Fin k → Letter I) → ℤ))
    (B : ∀ l : ↥pool, Submodule (ZMod l.val) ((Fin k → Letter I) → ZMod l.val))
    (hc : ∀ l : ↥pool, IsCompl (reducedEquationLattice l.val eqns) (B l))
    (label : (I → ZMod N) →+ E) (hi : Function.Injective label)
    (ho : ∀ t : E, N • t = 0 → ∃ u, label u = t)
    (Q : E) (hf : ∀ g : K ≃ₐ[F] K, g • (N • Q) = N • Q)
    {y β L a : ℝ} (hy : 0 < y) (hl : 0 < L) (ha : 0 < a)
    (hp : ∀ p ∈ pool, y ≤ (p : ℝ)),
    let r := ⌊Real.log 2 * y ^ β / Real.log y⌋₊
    let D := y ^ ((r : ℝ) / L)
    let e := fun _ : Fin k => (Sum.inl () : Letter I)
    let act := globalOrdered label hi ho Q hf k
    0 < r →
    (∀ z : ∀ l : ↥pool, B l →ₗ[ZMod l.val] reducedEquationLattice l.val eqns,
      Nonempty (OrbitData e pool hq hd eqns B hc act r ⌈y⌉₊ z (D ^ (-a))) ∨
      Nonempty (NodeOrbitData e pool hq hd eqns B hc act r ⌈y⌉₊ z ((⌈D⌉₊ : ℝ) ^ (-a)))) →
    ∀ z : ∀ l : ↥pool, B l →ₗ[ZMod l.val] reducedEquationLattice l.val eqns,
      ((univ.filter (fun g : K ≃ₐ[F] K => complementEvent
        (fun l : ↥pool => reducedEquationLattice l.val eqns) B hc
        (fun l => galOrdered (hd l) label hi ho Q hf k) r g z)).card : ℝ) /
        (univ : Finset (K ≃ₐ[F] K)).card ≤
        (Module.finrank ℚ F : ℝ) * D ^ (-a) := by
  intro K _ _ F _ _ _ _ _ _ _ I E _ _ _ _ k pool _ N q _ hq hd eqns B hc label hi ho Q hf y β L a hy hl ha hp
  intro r D e act hr models z
  have hpool : ∀ p ∈ pool, ⌈y⌉₊ ≤ p := fun p h => Nat.ceil_le.mpr (hp p h)
  rcases models z with ⟨cert⟩ | ⟨cert⟩
  · have h := OrbitData.upper e pool hq hd eqns B hc act r ⌈y⌉₊ z (D ^ (-a))
      hr (Nat.ceil_pos.mpr hy) hpool (Classical.choice cert)
    simpa only [act, globalOrdered_reduce] using h
  · have h := NodeOrbitData.upper e pool hq hd eqns B hc act r ⌈y⌉₊ z
      ((⌈D⌉₊ : ℝ) ^ (-a)) hr (Nat.ceil_pos.mpr hy) hpool (Classical.choice cert)
    simp only [act, globalOrdered_reduce] at h
    refine h.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    have hD : 0 < D := Real.rpow_pos_of_pos hy _
    rw [Real.rpow_neg (Nat.cast_nonneg _), Real.rpow_neg hD.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hD a)
      (Real.rpow_le_rpow hD.le (Nat.le_ceil _) ha.le)

end Q484.Quant
