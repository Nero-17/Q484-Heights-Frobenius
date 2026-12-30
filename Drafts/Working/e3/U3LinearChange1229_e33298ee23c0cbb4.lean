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

end
end Q484.Readout
