import N7MixedGridPhaseBall
import Q484.JointCrystal.CurveBoxDual
namespace Q484.ChartPhysical
open Q484.Mixed Q484.Readout Q484.FourierCut Q484.Main Q484.ReceivingFull Q484.PositiveSection Q484.QuantTheta Q484.CompareFull Q484.Arch Q484.Smooth Q484.ChartPhysical Q484.Tubes Matrix
open scoped Classical Matrix
set_option maxHeartbeats 3500000
theorem n7TransportedGridError : open Q484.Mixed Q484.Readout Q484.FourierCut Q484.Main Q484.ReceivingFull Q484.PositiveSection Q484.QuantTheta Q484.CompareFull Q484.Arch Q484.Smooth Q484.ChartPhysical Q484.Tubes Matrix in
open scoped Classical Matrix in
∀ {n dim l m N : ℕ} [NeZero N] {T : Type} [Fintype T] [DecidableEq T]
    {V G : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup G]
    (e : Fin dim ≃ Fin n ⊕ T) (ιe : Fin l ≃ Letter (Fin n ⊕ T))
    (basis : (Fin n → ℂ) ≃ₗ[ℂ] V) (exp : V →+ G)
    (ker : ∀ a : Fin n → ℂ, exp (basis a) = 0 ↔ ∀ i, ∃ b : ℤ, a i = b)
    (mark : V) (z : Fin n ⊕ T → ℂ)
    (M : Matrix (Fin l) (Fin l) ℂ) (R : Matrix (Fin l) (Fin l) (ZMod N)) (hR : IsUnit R)
    (rad ε r η : ℝ) (Ω : Set (Fin l → ℝ))
    (bad : Finset (FullGrid (Fin n ⊕ T) N))
    (approx : BoundedFrequency l m → (Fin l → ℂ) → ℂ)
    (hsize : r * (∑ j, ‖symbolDirections M j‖) ≤ rad)
    (hdist : ∀ g ∉ bad, 3 * η ≤ Metric.infDist
      (Q484.FourierCut.gridPoint (fullGridEquiv _ N g ∘ ιe)) Ωᶜ)
    (happrox : ∀ u g, g ∉ bad → ∀ a ∈ Metric.closedBall
      (complexify (Q484.FourierCut.gridPoint (fullGridEquiv _ N g ∘ ιe))) rad,
      ‖approx u a - Complex.exp (sourceModeLinear u a)‖ ≤ ε),
    let perm := Q484.JointCrystal.curveBoxTransport R hR
    let grid := fun y : Multiplicative (Fin l → ZMod N) => torsionEquiv l N (perm y.toAdd)
    ∃ skipped : Finset (Multiplicative (Fin l → ZMod N)), skipped.card = bad.card ∧
      ∀ y ∉ skipped,
        3 * η ≤ Metric.infDist (Q484.FourierCut.gridPoint (grid y)) Ωᶜ ∧
        ∀ (u : BoundedFrequency l m) (ξ : Fin l → ℂ), ‖ξ‖ ≤ r →
          let center := complexify (Q484.FourierCut.gridPoint (grid y))
          let shift := ∑ j, ξ j • symbolDirections M j
          center + shift ∈ Metric.closedBall center rad ∧
          ‖approx u (center + shift) -
            (ZMod.stdAddChar (dotProduct (fun j => -(u.val j : ZMod N)) (perm y.toAdd) : ℂ) *
            Complex.exp (∑ j, (M *ᵥ (fun i => -(u.val i : ℂ))) j * ξ j)‖ ≤ ε := by
  classical
  intro n dim l m N _ T _ _ V G _ _ _ e ιe basis exp ker mark z M R hR rad ε r η Ω
  intro bad approx hsize hdist happrox perm grid
  let q : FullGrid (Fin n ⊕ T) N ≃ (Fin l → Fin N) :=
    (fullGridEquiv _ N).trans (Equiv.arrowCongr ιe.symm (Equiv.refl _))
  let t : Multiplicative (Fin l → ZMod N) ≃ FullGrid (Fin n ⊕ T) N :=
    (((Multiplicative.toAdd : Multiplicative (Fin l → ZMod N) ≃ (Fin l → ZMod N)).trans
      perm.toEquiv).trans (torsionEquiv l N)).trans q.symm
  refine ⟨bad.map t.symm.toEmbedding, Finset.card_map, ?_⟩
  intro y hy
  have hg : t y ∉ bad := fun h => hy (Finset.mem_map.mpr ⟨t y, h, t.symm_apply_apply y⟩)
  have hgrid : fullGridEquiv _ N (t y) ∘ ιe = grid y := q.apply_symm_apply (grid y)
  refine ⟨?_, ?_⟩
  · rw [← hgrid]
    exact hdist (t y) hg
  intro u ξ hξ center shift
  have hs : ∑ j, ‖ξ j‖ * ‖symbolDirections M j‖ ≤ rad := by
    refine le_trans ?_ hsize
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_right ((norm_le_pi_norm ξ j).trans hξ) (norm_nonneg _)
  have hi := n7MixedGridPhaseBall e ιe basis exp ker mark z u (t y) M ξ 0 rad ε hs
    (approx u) (happrox u (t y) hg)
  have hh := And.intro hi.1 hi.2.2
  change (complexify (Q484.FourierCut.gridPoint (fullGridEquiv _ N (t y) ∘ ιe)) + shift ∈
    Metric.closedBall (complexify (Q484.FourierCut.gridPoint (fullGridEquiv _ N (t y) ∘ ιe))) rad ∧
    ‖approx u (complexify (Q484.FourierCut.gridPoint (fullGridEquiv _ N (t y) ∘ ιe)) + shift) -
      (ZMod.stdAddChar (dotProduct (fun j => -(u.val j : ZMod N))
        ((torsionEquiv l N).symm (fullGridEquiv _ N (t y) ∘ ιe))) : ℂ) *
      Complex.exp (∑ j, (M *ᵥ (fun i => -(u.val i : ℂ))) j * ξ j)‖ ≤ ε) at hh
  rw [hgrid, show (torsionEquiv l N).symm (grid y) = perm y.toAdd from
    (torsionEquiv l N).symm_apply_apply _] at hh
  exact hh
end Q484.ChartPhysical
