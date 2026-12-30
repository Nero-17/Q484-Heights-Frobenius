import ShiftU3
import U3SameLevelRelabel

open Q484.Readout
namespace Q484.U3Common

theorem u3PermBridge {I M : Type} [AddCommGroup M] {N : ℕ}
    (Q P : M) (a b : (I → ZMod N) →+ M)
    (bij : Function.Bijective (gridPoint Q a))
    (rel : GridRelabel Q P a b)
    (w : I → ZMod N) (T : (I → ZMod N) ≃+ (I → ZMod N))
    (rows : ∀ y, (gridPoint P b y).val = (gridPoint Q a (u3Perm w T y)).val) :
    ∃ (d : I → ZMod N) (U : (I → ZMod N) ≃+ (I → ZMod N)),
      a d = P - Q ∧ (∀ v, a (U v) = b v) ∧
      u3Perm w T = u3Perm d U ∧
      ∀ y, (gridPoint Q a y).val = (gridPoint P b ((u3Perm w T).symm y)).val := by
  obtain ⟨d, ⟨hd, U, hu, _, fwd, back⟩, _⟩ := rel
  have eq : u3Perm w T = u3Perm d U := by
    apply Equiv.ext
    rintro ⟨j,v,S⟩
    apply bij.1
    apply Subtype.ext
    exact (rows (j,v,S)).symm.trans (fwd j v S).symm
  refine ⟨d,U,hd,hu,eq,?_⟩
  rw [eq]
  rintro ⟨j,v,S⟩
  exact (back j v S).symm

end Q484.U3Common
