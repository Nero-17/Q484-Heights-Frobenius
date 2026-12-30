import Q484.Arch.GridEvaluation
import Q484.Arch.ShiftedJet
import Q484.Local.RegisterCost

namespace Q484.Local
open scoped Classical
set_option maxHeartbeats 2200000

theorem u7ShiftActual : ∀ {L V X Y : Type} [Field L] [NumberField L] [DecidableEq X]
    {d m₀ s₀ : ℕ} (y : ℝ) (S : Finset (Fin d → ℕ)) (idx : Y ≃ X × ↥S),
    let D := Q484.Tensor.waveDomain m₀ s₀ y
    ∀ (shift : D → Equiv.Perm X)
      (a : Bool → D → X → (Fin d → ℕ) → MvPolynomial V L) (H : ℝ),
    let move := fun (s : Bool) (u : D) => if s then shift u else (shift u).symm
    let U := fun (s : Bool) (u : D) (t : V →₀ ℕ) =>
      Q484.Arch.shiftedJet S idx (move s u) (fun x k => (a s u x k).coeff t)
    let raw := fun (s : Bool) (u : D) =>
      Q484.Arch.polyGridJet S (fun z => a s u ((move s u).symm z))
    (∀ x, Q484.Local.jointEnvelope (K := L)
      (fun q => ∃ s u t i j, (move s u).symm (idx i).1 = x ∧ U s u t i j = q) H) →
    (∀ s u (x : X) (k r : ↥S) (t : V →₀ ℕ),
      (move s u).symm (idx (idx.symm (move s u x,k))).1 = x ∧
      U s u t (idx.symm (move s u x,k)) (idx.symm (x,r)) =
        (raw s u (move s u x,k) (move s u x,r)).coeff t) ∧
    ∀ x, Q484.Local.jointEnvelope (K := L)
      (fun q => ∃ s u k r t, (raw s u (move s u x,k) (move s u x,r)).coeff t = q) H := by
  intro L V X Y _ _ _ d m₀ s₀ y S idx D shift a H move U raw h
  have read (s : Bool) (u : D) (x : X) (k r : ↥S) (t : V →₀ ℕ) :
      (move s u).symm (idx (idx.symm (move s u x,k))).1 = x ∧
      U s u t (idx.symm (move s u x,k)) (idx.symm (x,r)) =
        (raw s u (move s u x,k) (move s u x,r)).coeff t := by
    constructor
    · simp
    · by_cases hr : r.val ≤ k.val <;>
        simp [U, raw, Q484.Arch.shiftedJet, Q484.Arch.polyGridJet, hr]
  refine ⟨read, fun x => (h x).mono ?_ le_rfl⟩
  rintro z ⟨s,u,k,r,t,hz⟩
  exact ⟨s,u,t,idx.symm (move s u x,k),idx.symm (x,r),
    (read s u x k r t).1,(read s u x k r t).2.trans hz⟩

end Q484.Local
