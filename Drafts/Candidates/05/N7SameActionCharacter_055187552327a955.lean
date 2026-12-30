import Q484.Upper.NodeCharacter
import Q484.FourierCut.GridShiftPhase
namespace Q484.Upper
open Q484.Smooth Q484.FourierCut Q484.Main Q484.Stopping Q484.Readout Q484.General
open scoped Fin.CommRing
set_option maxHeartbeats 2400000
set_option quotPrecheck false
variable {n N : ℕ} [NeZero N] {Γ E K : Type} [Group Γ] [AddCommGroup E]
    [DistribMulAction Γ E] [Field K]
    (label : (Fin n → ZMod N) →+ E) (hi : Function.Injective label)
    (ho : ∀ t : E, N • t = 0 → ∃ v, label v = t)
    (Q : E) (hf : ∀ g : Γ, g • (N • Q) = N • Q)
local notation "d" => (Fintype.card (Fin 1 × Letter (Fin n)))
local notation "G" => Multiplicative (FullGrid (Fin n) N)

theorem n7SameActionCharacter (τ₀ : K →+* ℂ) (ζ : K) (hζ : ζ ^ N = 1)
    (h₀ : τ₀ ζ = Complex.exp (2 * Real.pi * Complex.I / N))
    (χ : G → G →* Kˣ)
    (hpair : ∀ (hq : Function.Bijective (fun x => (shiftQ (flattenShift n) N x).toAdd))
        (u : Fin d → ℤ) (y : G),
      τ₀ (globalShiftChar χ (fun x => (shiftQ (flattenShift n) N x).toAdd) hq
        (fun j => (u j : ZMod N)) y : K) = Complex.exp (2 * Real.pi * Complex.I *
          (gridCharacterResidue (shiftMark (shiftBaseMark (flattenShift n)) u)
            (shiftFreq (shiftBaseFreq (flattenShift n)) u) y.toAdd).val / N))
    (τ : K →+* ℂ) (g : Γ) (κ : (ZMod N)ˣ) (hκ : τ ζ = ZMod.stdAddChar κ.val)
    (e : G ≃* G)
    (u : Fin d → ℤ) (y : G) :
    τ (globalShiftChar (dualCharacter χ e) (dualGrid label hi ho Q hf g (flattenShift n) κ)
      (dualGrid_bijective label hi ho Q hf g (flattenShift n) κ)
      (fun j => (u j : ZMod N)) y : K) =
      ZMod.stdAddChar (dotProduct (fun j => (u j : ZMod N))
        (shiftRow (flattenShift n) (fullGridPerm label hi ho Q hf g (e.symm y).toAdd))) := by
  rw [nodeCharacter label hi ho Q hf τ₀ ζ hζ h₀ χ hpair τ g κ hκ e
    (dualGrid_bijective label hi ho Q hf g (flattenShift n) κ) u y, realPhase_shift]
  rw [gridCharacterResidue_sum (flattenShift n) (fun j => (u j : ZMod N)) _ _
    (by simp only [shiftMark_base]) (by intro j i; simp only [shiftFreq_base])]
  rw [← shiftStandard, ← Complex.exp_nat_mul]
  congr 1
  ring

end Q484.Upper
