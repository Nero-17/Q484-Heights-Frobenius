import Q484.Spectral.SystemZero
import Q484.Spectral.Padding
import Q484.Spectral.ContractCompose
namespace Q484.Spectral
open Matrix
open scoped Classical
noncomputable section
variable {S J : Type} [Fintype S] [Fintype J]

theorem OrdinarySystem.padValue (P : OrdinarySystem S)
    (d e : S → Type) [∀ i, Fintype (d i)] [∀ i, Fintype (e i)]
    [∀ i, DecidableEq (e i)] (u : ∀ i, d i ↪ e i) (V : (∀ i, d i) → ℂ) :
    P.value e (contractSites (fun i => paddingMatrix ℂ (u i)) V) = P.value d V := by
  refine le_antisymm (P.mono _ _ _ _) ?_
  have h := P.mono d e (fun i => (paddingMatrix ℂ (u i))ᵀ)
    (contractSites (fun i => paddingMatrix ℂ (u i)) V)
  rw [contractSites_comp] at h
  simp only [padding_retract] at h
  have hid : contractSites (fun i => (1 : Matrix (d i) (d i) ℂ)) V = V := by
    funext x
    unfold contractSites
    rw [Finset.sum_eq_single x]
    · simp
    · intro y _ hy
      obtain ⟨i,hi⟩ := not_forall.mp (mt funext hy)
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [Ne.symm hi]),zero_mul]
    · simp
  rw [hid] at h
  exact h

variable (d : J → S → Type) [∀ j i, Fintype (d j i)] (V : ∀ j, (∀ i, d j i) → ℂ)

def sigmaLegEmbedding (j : J) (i : S) : d j i ↪ (Σ k, d k i) where
  toFun := fun a => ⟨j,a⟩
  inj' := by intro a b hab; exact eq_of_heq (Sigma.mk.inj hab).2

def paddedBlocks (j : J) : (∀ i, Σ k, d k i) → ℂ :=
  contractSites (fun i => paddingMatrix ℂ (sigmaLegEmbedding d j i)) (V j)

def sigmaDirectTensor : (∀ i, Σ k, d k i) → ℂ := ∑ j, paddedBlocks d V j
end
end Q484.Spectral
