import Q484.Corners.JointPerturb
import Q484.Smooth.LetterWitness

namespace Q484.Corners
open Q484.Compression Q484.Smooth MvPolynomial
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option quotPrecheck false

theorem earlyN5FixedTable135 (table : ∀ (mapped : ∀ {α β γ I X Y Ξ K : Type} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq (α → β)]
    [Fintype X] [Fintype Y] [Fintype I] [DecidableEq I] [Field K] {N : ℕ} [NeZero N]
    (τ : K →+* ℂ) (Z : Ξ → Matrix X X K) (l : Ξ) (T : Matrix X X ℂ)
    (row : Matrix Y X ℂ) (col : Matrix X Y ℂ) (R r₁ : ℕ) (hR : 0 < R)
    (m J : ℕ) (s : ℤ) (c : I → ZMod N)
    (r : I → (α × (β × γ)) → ℂ) (h₀ h' : (α → γ) → ℂ)
    (v a P H ε tol : ℝ) (hP : 0 ≤ P) (hH : 1 ≤ H) (hε : 0 ≤ ε)
    (hr : ∀ i (q : ↥(allSelections α (β × γ))), ‖∏ j ∈ q.val, r i j‖ ≤ P)
    (hh : ∀ g, ‖h₀ g‖ ≤ H) (hh' : ∀ g, ‖h' g‖ ≤ H)
    (he : ∀ g, ‖h' g - h₀ g‖ ≤ ε),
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
    ∀ i j, ‖E i j‖ ≤ tol)
    {α β γ I X Y K : Type} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq (α → β)]
    [Fintype X] [Fintype Y] [Fintype I] [DecidableEq I] [Field K] {N : ℕ} [NeZero N]
    {k : ℕ} (τ : K →+* ℂ)
    (Z : ((Fin k → ℤ) ⊕ Finset (Fin k)) → Matrix X X K)
    (T : ((Fin k → ℤ) ⊕ Finset (Fin k)) → Matrix X X ℂ)
    (row : Matrix Y X ℂ) (col : Matrix X Y ℂ) (R : ℕ) (hR : 2 ≤ R)
    (m J : ℕ) (s : Finset (Fin k) → ℤ) (c : Finset (Fin k) → I → ZMod N)
    (r : Finset (Fin k) → I → (α × (β × γ)) → ℂ)
    (h₀ : (α → γ) → ℂ) (h' : Finset (Fin k) → (α → γ) → ℂ)
    (v a H tol : ℝ) (P ε : Finset (Fin k) → ℝ)
    (hh : ∀ g, ‖h₀ g‖ ≤ H),
    let S := allSelections α (β × γ)
    let F := collapsedFull ↥((fullSelectionIndices α (β × γ))ᶜ) (α → β)
    let n := J + F.card * (m-1)
    let M := fun (b : Finset (Fin k)) (f : (α → γ) → ℂ) => Matrix.blockDiagonal (fun i : I =>
      retainedMatrix F m J (polyMul
        (phaseCoupling n (fun j => ZMod.stdAddChar (c b i) ^ s b * expWeight j * (s b : ℂ)^j)
          (phase S (rowForm (expandMatrix (fullSelectionIndices α (β × γ))
            (fullDirectionMatrix β f))) (r b i)))))
    ∀ (V : Matrix X (RetainedBox F m J × I) ℂ) (A : Matrix (RetainedBox F m J × I) X ℂ),
    (∀ i j, ‖V i j‖ ≤ v) → (∀ i j, ‖A i j‖ ≤ a) →
    (∀ b, boundedLetter m (.inr b) →
      let L := max 1 (‖(s b : ℂ)‖ * (Fintype.card ↥S * (P b * H)))
      let η := ‖(s b : ℂ)‖ * (Fintype.card ↥S * (P b * ε b))
      0 ≤ P b ∧ 1 ≤ H ∧ 0 ≤ ε b ∧
      (∀ i (q : ↥S), ‖∏ j ∈ q.val, r b i j‖ ≤ P b) ∧
      (∀ g, ‖h' b g‖ ≤ H) ∧ (∀ g, ‖h' b g - h₀ g‖ ≤ ε b) ∧
      (Fintype.card (RetainedBox F m J × I) : ℝ)^2 * v * a *
        (1 * n * (max 1 ((Fintype.card (↥((fullSelectionIndices α (β × γ))ᶜ) ⊕ (α → β)) : ℝ) * L))^n * η) ≤ tol ∧
      R^18 * (V * M b h₀ * A - T (.inr b)).rank ≤ Fintype.card X ∧
      2 * R^3 * ((Z (.inr b)).map τ - V * M b (h' b) * A).rank ≤ Fintype.card X) →
    let E := fun b => V * M b (h' b) * A - V * M b h₀ * A
    ∀ b, boundedLetter m (.inr b) →
      ((Z (.inr b)).map τ - E b - T (.inr b)).rank ≤ Fintype.card X / R^3 ∧
      (row * ((Z (.inr b)).map τ - E b) * col - row * T (.inr b) * col).rank ≤ Fintype.card X / R^3 ∧
      ∀ i j, ‖E b i j‖ ≤ tol)
    (mapped : ∀ {α β γ I X Y Ξ K : Type} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq (α → β)]
    [Fintype X] [Fintype Y] [Fintype I] [DecidableEq I] [Field K] {N : ℕ} [NeZero N]
    (τ : K →+* ℂ) (Z : Ξ → Matrix X X K) (l : Ξ) (T : Matrix X X ℂ)
    (row : Matrix Y X ℂ) (col : Matrix X Y ℂ) (R r₁ : ℕ) (hR : 0 < R)
    (m J : ℕ) (s : ℤ) (c : I → ZMod N)
    (r : I → (α × (β × γ)) → ℂ) (h₀ h' : (α → γ) → ℂ)
    (v a P H ε tol : ℝ) (hP : 0 ≤ P) (hH : 1 ≤ H) (hε : 0 ≤ ε)
    (hr : ∀ i (q : ↥(allSelections α (β × γ))), ‖∏ j ∈ q.val, r i j‖ ≤ P)
    (hh : ∀ g, ‖h₀ g‖ ≤ H) (hh' : ∀ g, ‖h' g‖ ≤ H)
    (he : ∀ g, ‖h' g - h₀ g‖ ≤ ε),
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
    ∀ i j, ‖E i j‖ ≤ tol)
    {α β γ I X Y K : Type} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq (α → β)]
    [Fintype X] [Fintype Y] [Fintype I] [DecidableEq I] [Field K] {N : ℕ} [NeZero N]
    {k : ℕ} (τ : K →+* ℂ)
    (Z : ((Fin k → ℤ) ⊕ Finset (Fin k)) → Matrix X X K)
    (T : ((Fin k → ℤ) ⊕ Finset (Fin k)) → Matrix X X ℂ)
    (row : Matrix Y X ℂ) (col : Matrix X Y ℂ) (R : ℕ) (hR : 2 ≤ R)
    (m J : ℕ) (s : Finset (Fin k) → ℤ) (c : Finset (Fin k) → I → ZMod N)
    (r : Finset (Fin k) → I → (α × (β × γ)) → ℂ)
    (h₀ : (α → γ) → ℂ) (h' : Finset (Fin k) → (α → γ) → ℂ)
    (v a H tol : ℝ) (P ε : Finset (Fin k) → ℝ)
    (hh : ∀ g, ‖h₀ g‖ ≤ H)
    (shift : ∀ f : Fin k → ℤ, boundedLetter m (.inl f) →
      2 * R^3 * ((Z (.inl f)).map τ - T (.inl f)).rank ≤ Fintype.card X) :
    let S := allSelections α (β × γ)
    let F := collapsedFull ↥((fullSelectionIndices α (β × γ))ᶜ) (α → β)
    let n := J + F.card * (m-1)
    let M := fun (b : Finset (Fin k)) (f : (α → γ) → ℂ) => Matrix.blockDiagonal (fun i : I =>
      retainedMatrix F m J (polyMul
        (phaseCoupling n (fun j => ZMod.stdAddChar (c b i) ^ s b * expWeight j * (s b : ℂ)^j)
          (phase S (rowForm (expandMatrix (fullSelectionIndices α (β × γ))
            (fullDirectionMatrix β f))) (r b i)))))
    ∀ (V : Matrix X (RetainedBox F m J × I) ℂ) (A : Matrix (RetainedBox F m J × I) X ℂ),
    (∀ i j, ‖V i j‖ ≤ v) → (∀ i j, ‖A i j‖ ≤ a) →
    (∀ b, boundedLetter m (.inr b) →
      let L := max 1 (‖(s b : ℂ)‖ * (Fintype.card ↥S * (P b * H)))
      let η := ‖(s b : ℂ)‖ * (Fintype.card ↥S * (P b * ε b))
      0 ≤ P b ∧ 1 ≤ H ∧ 0 ≤ ε b ∧
      (∀ i (q : ↥S), ‖∏ j ∈ q.val, r b i j‖ ≤ P b) ∧
      (∀ g, ‖h' b g‖ ≤ H) ∧ (∀ g, ‖h' b g - h₀ g‖ ≤ ε b) ∧
      (Fintype.card (RetainedBox F m J × I) : ℝ)^2 * v * a *
        (1 * n * (max 1 ((Fintype.card (↥((fullSelectionIndices α (β × γ))ᶜ) ⊕ (α → β)) : ℝ) * L))^n * η) ≤ tol ∧
      R^18 * (V * M b h₀ * A - T (.inr b)).rank ≤ Fintype.card X ∧
      2 * R^3 * ((Z (.inr b)).map τ - V * M b (h' b) * A).rank ≤ Fintype.card X) →
    let E := fun b => V * M b (h' b) * A - V * M b h₀ * A
    let error : ((Fin k → ℤ) ⊕ Finset (Fin k)) → Matrix X X ℂ := Sum.elim (fun _ => 0) E
    (∀ l, boundedLetter m l → ∀ f, id l = .inl f →
      error l = 0 ∧ 2 * R^3 * ((Z l).map τ - T l).rank ≤ Fintype.card X) ∧
    (∀ l, boundedLetter m l → ∀ b, id l = .inr b →
      ((Z l).map τ - error l - T l).rank ≤ Fintype.card X / R^3 ∧
      ∀ x y, ‖error l x y‖ ≤ tol) ∧
    ∀ b, boundedLetter m (.inr b) →
      (row * ((Z (.inr b)).map τ - error (.inr b)) * col -
        row * T (.inr b) * col).rank ≤ Fintype.card X / R^3 := by
  intro S F n M V A hV hA data E error
  have out := table mapped τ Z T row col R hR m J s c r h₀ h' v a H tol P ε hh V A hV hA data
  refine ⟨?_, ?_, fun b hb => (out b hb).2.1⟩
  · intro l hl f he
    change l = Sum.inl f at he
    subst l
    exact ⟨rfl, shift f hl⟩
  · intro l hl b he
    change l = Sum.inr b at he
    subst l
    exact ⟨(out b hl).1, (out b hl).2.2⟩

end Q484.Corners
