import U3LinearChange1229

namespace Q484.Readout
noncomputable section

theorem u3LinearRowsOfPerm1229 {I M : Type} [AddCommGroup M] {N : ℕ} [NeZero N]
    (Q P : M) (a b : (I → ZMod N) →+ M)
    (w : I → ZMod N) (T : (I → ZMod N) ≃+ (I → ZMod N))
    (forward : ∀ y, (gridPoint P b y).val = (gridPoint Q a (u3Perm w T y)).val)
    (backward : ∀ y, (gridPoint Q a y).val = (gridPoint P b ((u3Perm w T).symm y)).val) :
    let e := u3ResidueGrid1229 I N
    let L := u3LinearChange1229 w T
    (∀ y, (gridPoint P b y).val = (gridPoint Q a (e.symm (L (e y)))).val) ∧
    (∀ y, (gridPoint Q a y).val = (gridPoint P b (e.symm (L.symm (e y)))).val) := by
  intro e L
  constructor
  · intro y
    have h : L (e y) = e (u3Perm w T y) := (u3LinearConjugacy1229 w T y).1
    rw [h,e.symm_apply_apply]
    exact forward y
  · intro y
    have h : L.symm (e y) = e ((u3Perm w T).symm y) := (u3LinearConjugacy1229 w T y).2
    rw [h,e.symm_apply_apply]
    exact backward y

#print axioms u3LinearRowsOfPerm1229
end
end Q484.Readout
