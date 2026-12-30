import Q484.AddChange.LetterFamily
import Q484.Local.RegisterCost
import Q484.Smooth.GlobalShiftLetter
import Q484.Readout.GridComplete

namespace Q484.Local
open NumberField
open scoped Classical NumberField
set_option maxHeartbeats 2200000

theorem u7LetterShift : ∀ {L V W : Type} [Field L] [NumberField L] {n N d J m₀ s₀ : ℕ} [NeZero N]
    (y H : ℝ),
    let X := Q484.Readout.FullGrid (Fin n) N
    let R := Q484.Smooth.JetIndex d J
    let Y := R × X
    let idx := Q484.Smooth.globalJetOrder X d J
    let D := Q484.Tensor.waveDomain m₀ s₀ y
    ∀ (shift : D → Equiv.Perm X) (U : W → Matrix Y Y L)
      (raw : Bool → (Fin (m₀*s₀) × Bool) → ℤ → Matrix (X × R) (X × R) (MvPolynomial V L)),
    let move := fun (sign : Bool) (u : D) => if sign then shift u else (shift u).symm
    (∀ x, Q484.Local.jointEnvelope (K := L)
      (fun q => ∃ w i j, (idx i).1 = x ∧ U w i j = q) H) →
    (∀ sign (u : D) x k r t,
      (raw sign u.1.1 u.1.2 (x,k) (x,r)).coeff t = 0 ∨
      ∃ w i j, move sign u (idx i).1 = x ∧ U w i j =
        (raw sign u.1.1 u.1.2 (x,k) (x,r)).coeff t) →
    ∀ x, Q484.Local.jointEnvelope (K := L)
      (fun q => (∃ w i j, (idx i).1 = x ∧ U w i j = q) ∨
        ∃ sign, ∃ u : D, ∃ k r t,
          (raw sign u.1.1 u.1.2 (move sign u x,k) (move sign u x,r)).coeff t = q) H := by
  intro L V W _ _ n N d J m₀ s₀ _ y H X R Y idx D shift U raw move h read x
  have pull (q : L) (hq : (∃ w i j, (idx i).1 = x ∧ U w i j = q) ∨
        ∃ sign, ∃ u : D, ∃ k r t,
          (raw sign u.1.1 u.1.2 (move sign u x,k) (move sign u x,r)).coeff t = q) :
      q = 0 ∨ ∃ w i j, (idx i).1 = x ∧ U w i j = q := by
    rcases hq with hq | ⟨sign,u,k,r,t,hq⟩
    · exact Or.inr hq
    rcases read sign u (move sign u x) k r t with hz | ⟨w,i,j,hi,hij⟩
    · exact Or.inl (hq.symm.trans hz)
    · exact Or.inr ⟨w,i,j,(move sign u).injective hi,hij.trans hq⟩
  obtain ⟨f,a,hf,ha,fin,arch,cost⟩ := h x
  refine ⟨f,a,hf,ha,?_,?_,cost⟩
  · intro v q hq
    rcases pull q hq with rfl | hq'
    · simpa using (Real.exp_pos (f v)).le
    · exact fin v q hq'
  · intro v q hq
    rcases pull q hq with rfl | hq'
    · simpa using (Real.exp_pos (a v)).le
    · exact arch v q hq'

end Q484.Local
