import Q484.Corners.LatticePerturb

namespace Q484.Corners
open Q484.Compression Q484.Smooth MvPolynomial
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option quotPrecheck false

theorem earlyN5MaskTolerance130 {α β γ I X : Type} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq (α → β)]
    [Fintype I] [DecidableEq I] {N : ℕ} [NeZero N]
    (m J : ℕ) (s : ℤ) (c : I → ZMod N)
    (r : I → (α × (β × γ)) → ℂ) (h₀ h' : (α → γ) → ℂ)
    (v a P H ε tol : ℝ) (hP : 0 ≤ P) (hH : 1 ≤ H) (hε : 0 ≤ ε)
    (hr : ∀ i (q : ↥(allSelections α (β × γ))), ‖∏ j ∈ q.val, r i j‖ ≤ P)
    (hh : ∀ g, ‖h₀ g‖ ≤ H) (hh' : ∀ g, ‖h' g‖ ≤ H)
    (he : ∀ g, ‖h' g - h₀ g‖ ≤ ε) :
    let S := allSelections α (β × γ)
    let F := collapsedFull ↥((fullSelectionIndices α (β × γ))ᶜ) (α → β)
    let n := J + F.card * (m-1)
    let M := fun f : (α → γ) → ℂ => Matrix.blockDiagonal (fun i : I =>
      retainedMatrix F m J (polyMul
        (phaseCoupling n (fun j => ZMod.stdAddChar (c i) ^ s * expWeight j * (s : ℂ)^j)
          (phase S (rowForm (expandMatrix (fullSelectionIndices α (β × γ))
            (fullDirectionMatrix β f))) (r i)))))
    let L := max 1 (‖(s : ℂ)‖ * (Fintype.card ↥S * (P * H)))
    let η := ‖(s : ℂ)‖ * (Fintype.card ↥S * (P * ε))
    ∀ (V : Matrix X (RetainedBox F m J × I) ℂ) (A : Matrix (RetainedBox F m J × I) X ℂ),
    (∀ i j, ‖V i j‖ ≤ v) → (∀ i j, ‖A i j‖ ≤ a) →
    (Fintype.card (RetainedBox F m J × I) : ℝ)^2 * v * a *
      (1 * n * (max 1 ((Fintype.card (↥((fullSelectionIndices α (β × γ))ᶜ) ⊕ (α → β)) : ℝ) * L))^n * η) ≤ tol →
    ∀ i j, ‖(V * (M h' - M h₀) * A) i j‖ ≤ tol := by
  intro S F n M L η V A hV hA ht i j
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_apply]
  exact (latticePerturb m J s c r h₀ h' V A v a P H ε hV hA hP hH hε hr hh hh' he i j).trans ht

end Q484.Corners
