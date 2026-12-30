import Q484.Stopping.TargetSample
import Q484.Criterion.DiscPure
import Q484.CompareFull.AutoOrigin

open scoped Classical

theorem Q484.MixedSlots.u10JetOriginAction :
    ∀ {L K V : Type} [Field L] [NumberField L] [Field K] [Algebra L K]
    [AddCommGroup V] [Module ℂ V] {n d k : ℕ}
    (a : Fin d ≃ Unit ⊕ (Option (Fin n) × Fin n))
    (period : (Fin n → ℂ) ≃ₗ[ℂ] V) (t : V ≃ₗ[ℂ] (Fin n → ℂ)) (mark : V)
    (σ : K →+* ℂ),
    let e := Q484.Readout.jetDirection (Fin n) L ∘ Q484.Stopping.targetLetter a
    let h := Q484.Readout.periodVector (2 * Real.pi * Complex.I)
      (Q484.Readout.scaledPeriod period t (2 * Real.pi * Complex.I)) (t mark) ∘ Q484.Stopping.targetLetter a
    let U := Q484.Readout.shiftBasisMatrix a period t mark
    U.transpose.mulVec (fun j => σ (algebraMap L K (e j))) = h ∧
    Q484.Smooth.globalFullTransform (fun _ : Fin k => U)
      (fun j => σ (Q484.CompareFull.autoTensor K k e j)) = (fun x => ∏ i, h (x i)) := by
  intro L K V _ _ _ _ _ _ n d k a period t mark σ e h U
  have act : U.transpose.mulVec (fun j => σ (algebraMap L K (e j))) = h := by
    have move : (fun j => σ (algebraMap L K (e j))) =
        Q484.Readout.jetDirection (Fin n) ℂ ∘ Q484.Stopping.targetLetter a := by
      funext j
      exact Q484.Criterion.discJet_map (σ.comp (algebraMap L K)) (Q484.Stopping.targetLetter a j)
    rw [move]
    exact funext (Q484.Stopping.target_vector a period t mark)
  refine ⟨act, ?_⟩
  have pure : (fun j => σ (Q484.CompareFull.autoTensor K k e j)) =
      fun j : Fin k → Fin d => ∏ i, σ (algebraMap L K (e (j i))) := by
    funext j
    rw [Q484.CompareFull.autoTensor, map_prod, map_prod]
  rw [pure]
  funext x
  rw [Q484.Smooth.globalFullTransform_pure (fun _ : Fin k => U)
    (fun _ j => σ (algebraMap L K (e j))) x]
  exact Finset.prod_congr rfl fun i _ => congrFun act (x i)
