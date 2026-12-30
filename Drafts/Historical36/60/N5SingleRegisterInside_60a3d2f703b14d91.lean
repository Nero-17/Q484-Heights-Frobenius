import N5LiftBlockZero
import Q484.Corners.SubboxInside

namespace Q484.Tensor
open Q484.Compression Q484.Corners
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000

variable {k N : ℕ}

def n5SinglePerm (r : Fin k) (σ : Equiv.Perm (Fin N)) :
    Equiv.Perm (Fin k → Fin N) where
  toFun x t := if t = r then σ (x t) else x t
  invFun x t := if t = r then σ.symm (x t) else x t
  left_inv x := by
    funext t
    by_cases h : t = r <;> simp [h]
  right_inv x := by
    funext t
    by_cases h : t = r <;> simp [h]

def n5SingleMatrix (σ : Equiv.Perm (Fin N)) (side : ℕ) (c : ℂ) :
    Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun i j => if i.val / side = j.val / side then
    (if i = σ j then c else 0) else 0

def n5SingleOrder (X Λ W : Type) (k N : ℕ) :
    N5Product X (Λ × W) (Fin k) (Fin N) ≃ X × Λ × W × (Fin k → Fin N) where
  toFun i := (i.1,i.2.1.1,i.2.1.2,i.2.2)
  invFun i := (i.1,(i.2.1,i.2.2.1),i.2.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

private theorem n5SingleIte {P Q : Prop} [Decidable P] [Decidable Q]
    (c : ℂ) (h : P ↔ Q) : (if P then c else 0) = (if Q then c else 0) := by
  by_cases hp : P
  · rw [if_pos hp,if_pos (h.mp hp)]
  · rw [if_neg hp,if_neg (mt h.mpr hp)]

theorem n5SingleRegisterInside (X Λ W : Type)
    [Fintype X] [Fintype Λ] [Fintype W] [DecidableEq X] [DecidableEq Λ] [DecidableEq W]
    (r : Fin k) (σ : Equiv.Perm (Fin N)) (side : ℕ) (c : ℂ) :
    let σr := n5SinglePerm r σ
    let M := n5SingleMatrix σ side c
    let e := n5SingleOrder X Λ W k N
    (∀ x t, σr x t = if t = r then σ (x t) else x t) ∧
    (∀ i j : Fin N, M i j = if i.val / side = j.val / side then
      (if i = σ j then c else 0) else 0) ∧
    (∀ i j : Fin N, i.val / side ≠ j.val / side → M i j = 0) ∧
    (registerShift X (registerShift Λ (subboxInside W σr side c))).submatrix e e =
      n5Lift X (Λ × W) r M := by
  intro σr M e
  have act (x : Fin k → Fin N) (t : Fin k) :
      σr x t = if t = r then σ (x t) else x t := rfl
  refine ⟨act,fun _ _ => rfl,fun i j h => if_neg h,?_⟩
  apply Matrix.ext
  rintro ⟨x,⟨l,w⟩,u⟩ ⟨y,⟨m,v⟩,b⟩
  let rest := fun a : Fin k → Fin N => fun t : {t : Fin k // t ≠ r} => a t.val
  simp only [n5Lift,Matrix.submatrix_apply,registerShift,subboxInside,
    insideMatrix,M,n5SingleMatrix,Matrix.of_apply,← ite_and]
  apply n5SingleIte
  change (x = y ∧ l = m ∧ (∀ t, (u t).val / side = (b t).val / side) ∧
      (w,u) = (v,σr b)) ↔
    ((x,(l,w),rest u) = (y,(m,v),rest b) ∧
      (u r).val / side = (b r).val / side ∧ u r = σ (b r))
  constructor
  · rintro ⟨hx,hl,boxes,hpair⟩
    obtain ⟨hw,hu⟩ := Prod.mk.inj hpair
    have hr : rest u = rest b := by
      funext t
      change u t.val = b t.val
      rw [hu,act,if_neg t.property]
    exact ⟨by rw [hx,hl,hw,hr],boxes r,by rw [hu,act,if_pos rfl]⟩
  · rintro ⟨he,hbox,hr⟩
    obtain ⟨hx,hrest⟩ := Prod.mk.inj he
    obtain ⟨hlw,hother⟩ := Prod.mk.inj hrest
    obtain ⟨hl,hw⟩ := Prod.mk.inj hlw
    have away (t : Fin k) (ht : t ≠ r) : u t = b t :=
      congrFun hother ⟨t,ht⟩
    refine ⟨hx,hl,?_,?_⟩
    · intro t
      by_cases ht : t = r
      · subst t
        exact hbox
      · rw [away t ht]
    · refine Prod.ext hw ?_
      change u = σr b
      funext t
      rw [act]
      split
      · next ht => subst t; exact hr
      · next ht => exact away t ht

end
end Q484.Tensor
