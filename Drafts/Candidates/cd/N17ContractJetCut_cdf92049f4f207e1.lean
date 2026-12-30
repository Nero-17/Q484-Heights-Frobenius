import Q484.HeightGrid.Contract
import Q484.HeightGrid.JetTail

namespace Q484.HeightGrid
open Q484.Height Q484.Crystal Q484.Readout Q484.Criterion MvPolynomial Matrix

theorem n17ContractJetCut {I J F : Type} [Field F] [CharZero F]
    [Finite I] [Fintype J] [DecidableEq J]
    [Fintype (Col I J)] [DecidableEq (Col I J)]
    (row col : J → I) (r : ℕ) (f : MvPolynomial (MarkIndex I J) ℚ)
    (a : MarkIndex I J → ℤ) (A₁ : ℕ)
    (P : Word I J r → ℕ → MvPolynomial (MarkParam I J) F) :
    jetCut (fun h => contract row col r f a (fun w => P w h)) A₁ =
      contract row col r f a (fun w => jetCut (P w) A₁) ∧
    ∀ {K : Type} [NormedField K] [CharZero K] (σ : F →ₐ[ℚ] K)
      (z : MarkParam I J → K), aeval (projectMarks z) f = 0 →
      eval z (MvPolynomial.map σ.toRingHom
        (jetCut (fun h => contract row col r f a (fun w => P w h)) A₁)) =
        ∑ w, eval z (MvPolynomial.map σ.toRingHom (jetCut (P w) A₁)) *
          pureCoordinates (2*r) (direction I J K) w := by
  have hcut : jetCut (fun h => contract row col r f a (fun w => P w h)) A₁ =
      contract row col r f a (fun w => jetCut (P w) A₁) := by
    unfold jetCut contract
    simp only [Finset.sum_mul]
    exact Finset.sum_comm
  refine ⟨hcut, ?_⟩
  intro K _ _ σ z hf
  rw [hcut]
  exact contract_true row col r f a σ z hf (fun w => jetCut (P w) A₁)

end Q484.HeightGrid
