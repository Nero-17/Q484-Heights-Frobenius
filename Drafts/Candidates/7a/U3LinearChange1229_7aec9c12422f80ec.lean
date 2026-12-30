import ShiftU3

namespace Q484.Readout
noncomputable section
set_option maxHeartbeats 1500000
variable {I : Type} {N : ℕ} [NeZero N]
local notation "V" => (I → ZMod N)
local notation "G" => (ZMod N × V × (I → V))

def u3ResidueGrid1229 (I : Type) (N : ℕ) [NeZero N] :
    FullGrid I N ≃ (ZMod N × (I → ZMod N) × (I → I → ZMod N)) :=
  (gridResidueEquiv N).symm.prodCongr (Equiv.refl _)

def u3LinearChange1229 (w : V) (T : V ≃+ V) : G ≃ₗ[ZMod N] G where
  toFun y := (y.1, T y.2.1 + y.1 • w, fun i => T (y.2.2 i))
  invFun y := (y.1, T.symm (y.2.1 - y.1 • w), fun i => T.symm (y.2.2 i))
  left_inv := by
    rintro ⟨j,v,S⟩
    refine Prod.ext rfl (Prod.ext ?_ (funext fun i => T.symm_apply_apply (S i)))
    exact (congrArg T.symm (add_sub_cancel_right (T v) (j • w))).trans (T.symm_apply_apply v)
  right_inv := by
    rintro ⟨j,v,S⟩
    refine Prod.ext rfl (Prod.ext ?_ (funext fun i => T.apply_symm_apply (S i)))
    exact (congrArg (fun z => z + j • w) (T.apply_symm_apply (v - j • w))).trans
      (sub_add_cancel v (j • w))
  map_add' := by
    rintro ⟨j,v,S⟩ ⟨l,u,R⟩
    refine Prod.ext rfl (Prod.ext ?_ (funext fun i => map_add T (S i) (R i)))
    change T (v + u) + (j + l) • w = T v + j • w + (T u + l • w)
    rw [map_add,add_smul]
    abel
  map_smul' := by
    rintro c ⟨j,v,S⟩
    refine Prod.ext rfl (Prod.ext ?_ (funext fun i => ZMod.map_smul T c (S i)))
    change T (c • v) + (c * j) • w = c • (T v + j • w)
    rw [ZMod.map_smul T, mul_smul, smul_add]

theorem u3LinearConjugacy1229 (w : V) (T : V ≃+ V) (y : FullGrid I N) :
    u3LinearChange1229 w T (u3ResidueGrid1229 I N y) =
      u3ResidueGrid1229 I N (u3Perm w T y) ∧
    (u3LinearChange1229 w T).symm (u3ResidueGrid1229 I N y) =
      u3ResidueGrid1229 I N ((u3Perm w T).symm y) := by
  rcases y with ⟨j,v,S⟩
  constructor
  · refine Prod.ext rfl (Prod.ext ?_ rfl)
    change T v + (j.val : ZMod N) • w = T v + j.val • w
    rw [Nat.cast_smul_eq_nsmul]
  · refine Prod.ext rfl (Prod.ext ?_ rfl)
    change T.symm (v - (j.val : ZMod N) • w) = T.symm (v - j.val • w)
    rw [Nat.cast_smul_eq_nsmul]

theorem u3LinearRows1229 {M : Type} [AddCommGroup M] (Q P : M) (a b : V →+ M)
    (w : V) (T : V ≃+ V) (hw : a w = P - Q) (hT : ∀ v, a (T v) = b v) :
    let e := u3ResidueGrid1229 I N
    let L := u3LinearChange1229 w T
    (∀ y, (gridPoint P b y).val = (gridPoint Q a (e.symm (L (e y)))).val) ∧
    (∀ y, (gridPoint Q a y).val = (gridPoint P b (e.symm (L.symm (e y)))).val) := by
  intro e L
  have f (y : FullGrid I N) :
      (gridPoint P b y).val = (gridPoint Q a (u3Perm w T y)).val := by
    rcases y with ⟨j,v,S⟩
    refine Prod.ext rfl (Prod.ext ?_ (funext fun i => (hT (S i)).symm))
    change j.val • P + b v = j.val • Q + a (T v + j.val • w)
    rw [map_add,map_nsmul,hT,hw,smul_sub]
    abel
  constructor
  · intro y
    have h : L (e y) = e (u3Perm w T y) := (u3LinearConjugacy1229 w T y).1
    rw [h,e.symm_apply_apply]
    exact f y
  · intro y
    have h : L.symm (e y) = e ((u3Perm w T).symm y) := (u3LinearConjugacy1229 w T y).2
    rw [h,e.symm_apply_apply]
    exact (congrArg (fun z => (gridPoint Q a z).val)
      ((u3Perm w T).apply_symm_apply y).symm).trans (f _).symm

#print axioms u3LinearConjugacy1229
#print axioms u3LinearRows1229
end
end Q484.Readout
