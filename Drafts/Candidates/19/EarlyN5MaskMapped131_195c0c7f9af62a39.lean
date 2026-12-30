import Q484.Corners.JointPerturb

namespace Q484.Corners
open Q484.Compression Q484.Smooth MvPolynomial
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option quotPrecheck false

theorem earlyN5MaskMapped131 {α β γ I X Y Ξ K : Type} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq (α → β)]
    [Fintype X] [Fintype Y] [Fintype I] [DecidableEq I] [Field K] {N : ℕ} [NeZero N]
    (τ : K →+* ℂ) (Z : Ξ → Matrix X X K) (l : Ξ) (T : Matrix X X ℂ)
    (row : Matrix Y X ℂ) (col : Matrix X Y ℂ) (R r₁ : ℕ) (hR : 0 < R)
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
    R^18 * (V * M h₀ * A - T).rank ≤ Fintype.card X →
    ((Z l).map τ - V * M h' * A).rank ≤ r₁ →
    let E := V * M h' * A - V * M h₀ * A
    ((Z l).map τ - E - T).rank ≤ r₁ + Fintype.card X / R^18 ∧
    (row * ((Z l).map τ - E) * col - row * T * col).rank ≤ r₁ + Fintype.card X / R^18 ∧
    ∀ i j, ‖E i j‖ ≤ tol := by
  intro S F n M L η V A hV hA ht hcenter hZ E
  have hc : (V * M h₀ * A - T).rank ≤ Fintype.card X / R^18 := by
    apply (Nat.le_div_iff_mul_le (pow_pos hR 18)).mpr
    rw [Nat.mul_comm]
    exact hcenter
  have hraw : ((Z l).map τ - E - T).rank ≤ r₁ + Fintype.card X / R^18 := by
    have eqn : (Z l).map τ - E - T =
        ((Z l).map τ - V * M h' * A) + (V * M h₀ * A - T) := by
      unfold E
      abel
    rw [eqn]
    exact (Q484.Tensor.rankSumBound _ _).trans (Nat.add_le_add hZ hc)
  refine ⟨hraw, ?_, ?_⟩
  · rw [← Matrix.sub_mul, ← Matrix.mul_sub]
    exact (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_mul_le_right _ _).trans hraw)
  · intro i j
    unfold E
    rw [Matrix.sub_apply]
    exact (latticePerturb m J s c r h₀ h' V A v a P H ε hV hA hP hH hε hr hh hh' he i j).trans ht

end Q484.Corners
