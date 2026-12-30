import N7NegativePhaseTranslate
import Q484.ChartPhysical.MixedSourcePhase
namespace Q484.ChartPhysical
open Q484.Mixed Q484.Readout Q484.FourierCut Q484.Main Q484.ReceivingFull Q484.PositiveSection Q484.QuantTheta Q484.CompareFull Q484.Arch Q484.Smooth Q484.ChartPhysical Q484.Tubes Matrix
open scoped Classical Matrix
set_option maxHeartbeats 3500000
theorem n7MixedGridPhaseBall : open Q484.Mixed Q484.Readout Q484.FourierCut Q484.Main Q484.ReceivingFull Q484.PositiveSection Q484.QuantTheta Q484.CompareFull Q484.Arch Q484.Smooth Q484.ChartPhysical Q484.Tubes Matrix in
open scoped Classical Matrix in
∀ {n dim l m N : ℕ} [NeZero N] {T : Type} [Fintype T] [DecidableEq T]
    {V G : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup G]
    (e : Fin dim ≃ Fin n ⊕ T) (ιe : Fin l ≃ Letter (Fin n ⊕ T))
    (basis : (Fin n → ℂ) ≃ₗ[ℂ] V) (exp : V →+ G)
    (ker : ∀ a : Fin n → ℂ, exp (basis a) = 0 ↔ ∀ i, ∃ b : ℤ, a i = b)
    (mark : V) (z : Fin n ⊕ T → ℂ) (u : BoundedFrequency l m)
    (g : FullGrid (Fin n ⊕ T) N) (M : Matrix (Fin l) (Fin l) ℂ)
    (ξ : Fin l → ℂ) (period : Fin l → ℤ) (rad ε : ℝ)
    (hsize : ∑ j, ‖ξ j‖ * ‖symbolDirections M j‖ ≤ rad)
    (approx : (Fin l → ℂ) → ℂ),
    let label := (torsionEquiv l N).symm (fullGridEquiv _ N g ∘ ιe)
    let center := complexify (Q484.FourierCut.gridPoint (fullGridEquiv _ N g ∘ ιe))
    let shift := ∑ j, ξ j • symbolDirections M j
    let y := center + (fun j => (period j : ℂ)) + shift
    let dir := mixedDirectionIndex e ιe
    let s := y (dir.symm (.inl ()))
    let product := (∏ j : Option (Fin dim), character basis exp (sourceVectorFreq e ιe u j)
      (exp (basis (y ∘ mixedBlock e dir j) + if j = none then s • mark else 0))) *
      Complex.exp (sourceMarkCorrection e ιe basis mark z u * s) *
      Complex.exp (sourceTorusLinear ιe (sourceTorusFreq ιe u) z y) *
      Complex.exp (pureTorusPhase e ιe u y)
    let ideal := (ZMod.stdAddChar (dotProduct (fun j => -(u.val j : ZMod N)) label) : ℂ) *
      Complex.exp (∑ j, (M *ᵥ (fun i => -(u.val i : ℂ))) j * ξ j)
    (∀ a ∈ Metric.closedBall center rad, ‖approx a - Complex.exp (sourceModeLinear u a)‖ ≤ ε) →
    center + shift ∈ Metric.closedBall center rad ∧ product = ideal ∧
      ‖approx (center + shift) - ideal‖ ≤ ε := by
  classical
  intro n dim l m N _ T _ _ V G _ _ _ e ιe basis exp ker mark z u g M ξ period rad ε hsize approx
  intro label center shift y dir s product ideal happrox
  have hball : center + shift ∈ Metric.closedBall center rad := by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
    unfold shift
    refine (norm_sum_le _ _).trans ?_
    simpa only [norm_smul] using hsize
  have hphase (b : Fin l → ℤ) :
      Complex.exp (sourceModeLinear u (center + (fun j => (b j : ℂ)) + shift)) = ideal := by
    have h := Q484.MovingCompare.n7NegativePhaseTranslate u label M ξ b
    have hc : (fun j => (Q484.FourierCut.gridPoint (torsionEquiv l N label) j : ℂ)) = center := by
      unfold label
      rw [Equiv.apply_symm_apply]
      rfl
    dsimp only at h
    rw [hc] at h
    unfold ideal
    rw [← h, ← Complex.exp_add, sub_add_cancel] <;> rfl
  refine ⟨hball, ?_, ?_⟩
  · exact (mixedSourcePhase e ιe basis exp ker mark z u y).trans (hphase period)
  · have hzero : Complex.exp (sourceModeLinear u (center + shift)) = ideal := by
      simpa only [Pi.zero_apply, Int.cast_zero, show (fun _ : Fin l => (0 : ℂ)) =
        (0 : Fin l → ℂ) from rfl, add_zero] using hphase 0
    rw [← hzero]
    exact happrox _ hball
end Q484.ChartPhysical
