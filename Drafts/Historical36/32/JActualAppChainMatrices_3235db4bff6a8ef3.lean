import JActualAppChainLegs
namespace Q484.Spectral
open scoped Classical
noncomputable section
set_option maxHeartbeats 1700000
variable {s d : ℕ} {C H : Type} [Fintype C] [Fintype H]

variable [DecidableEq C] [DecidableEq H]
theorem actualChainMatrices29 (t : ℕ) (hs : 0 < s)
    (M : (Fin s → Fin 2) → ℕ → Matrix (C × H) (C × H) ℂ)
    (R : Matrix (C × H) (EndIndex s d) ℂ) (L : Matrix (EndIndex s d) (C × H) ℂ)
    (U : Fin s → Bool → Matrix H H ℂ) (A B : Fin s → Matrix (C × H) (C × H) ℂ)
    (form : ∀ j : Fin s, ∀ w (u v : C × H), M w j.rev.val u v =
      wireEnd u.1 v.1 * U j (decide (w j.rev = 1)) u.2 v.2 +
      (if decide (w j.rev = 1) then A j else B j) u v) :
    ∃ P : ∀ i, Matrix (extendedBasis s d t i)
        (∀ k : Fin t × (Fin s ⊕ Bool), chainLegDim29 hs d C H k.2 i) ℂ,
      extendTensor (chainOutput M R L) = contractSites P
        (siteProduct (d := fun k : Fin t × (Fin s ⊕ Bool) => chainLegDim29 hs d C H k.2)
          (fun k => chainLegTensor29 hs U A B L k.2)) := by
  obtain ⟨Q,hQ⟩ := chainNetwork t M R L
  choose X hX using actualChainLegs29 hs M R L U A B form
  let F := fun i => Matrix.of (fun (x : Fin t × (Fin s ⊕ Bool) → transferInput s d C H i)
      (y : ∀ k : Fin t × (Fin s ⊕ Bool), chainLegDim29 hs d C H k.2 i) =>
    ∏ k, X k.2 i (x k) (y k))
  refine ⟨fun i => Q i * F i, ?_⟩
  rw [hQ, ← contractSites_comp]
  have h := contract_factorwise (J := Fin t × (Fin s ⊕ Bool))
    (d := fun k => chainLegDim29 hs d C H k.2)
    (b := fun _ => transferInput s d C H)
    (fun k => X k.2) (fun k => chainLegTensor29 hs U A B L k.2)
  simp only [← hX] at h
  exact congrArg (contractSites Q) h.symm

#print axioms actualChainMatrices29
end
end Q484.Spectral
