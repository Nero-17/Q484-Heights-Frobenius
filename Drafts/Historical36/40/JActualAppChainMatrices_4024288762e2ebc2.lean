import JActualAppChainLegs
namespace Q484.Spectral
open scoped Classical
noncomputable section
set_option maxHeartbeats 1700000
variable {s d : ℕ} {C H : Type} [Fintype C] [Fintype H]

private theorem attachLegMatrices29 {S K J : Type} [Fintype S] [Fintype K] [Fintype J]
    [DecidableEq K] [DecidableEq J]
    (out mid : S → Type) [∀ i, Fintype (out i)] [∀ i, Fintype (mid i)]
    (leg : J → S → Type) [∀ j i, Fintype (leg j i)]
    (T : ∀ j, (∀ i, leg j i) → ℂ) (V : J → (∀ i, mid i) → ℂ)
    (Z : (∀ i, out i) → ℂ)
    (net : ∃ Q : ∀ i, Matrix (out i) (K × J → mid i) ℂ,
      Z = contractSites Q (siteProduct (d := fun _ => mid) (fun k : K × J => V k.2)))
    (localMap : ∀ j, ∃ X : ∀ i, Matrix (mid i) (leg j i) ℂ,
      V j = contractSites X (T j)) :
    ∃ P : ∀ i, Matrix (out i) (∀ k : K × J, leg k.2 i) ℂ,
      Z = contractSites P (siteProduct (d := fun k : K × J => leg k.2) (fun k => T k.2)) := by
  obtain ⟨Q,hQ⟩ := net
  choose X hX using localMap
  let F := fun i => Matrix.of (fun (x : K × J → mid i) (y : ∀ k : K × J, leg k.2 i) =>
    ∏ k, X k.2 i (x k) (y k))
  refine ⟨fun i => Q i * F i, ?_⟩
  have h := contract_factorwise (J := K × J) (d := fun k => leg k.2) (b := fun _ => mid)
    (fun k => X k.2) (fun k => T k.2)
  simp only [← hX] at h
  exact hQ.trans ((congrArg (contractSites Q) h.symm).trans
    (contractSites_comp Q F _))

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
  letI : ∀ i, Fintype (extendedBasis s d t i) := by
    rintro (i | i)
    · exact inferInstanceAs (Fintype (siteBasis s d t i))
    · exact inferInstanceAs (Fintype Unit)
  exact attachLegMatrices29 (K := Fin t) (J := Fin s ⊕ Bool)
    (extendedBasis s d t) (transferInput s d C H) (chainLegDim29 hs d C H)
    (chainLegTensor29 hs U A B L) (chainFactor M R L) (extendTensor (chainOutput M R L))
    (chainNetwork t M R L) (actualChainLegs29 hs M R L U A B form)

#print axioms actualChainMatrices29
end
end Q484.Spectral
