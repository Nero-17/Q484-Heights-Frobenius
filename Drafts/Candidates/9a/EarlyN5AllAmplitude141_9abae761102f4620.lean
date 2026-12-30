import Q484.Upper.BoxInstalledLetter
noncomputable section
namespace Q484.Upper
open Q484.Corners Matrix
open Q484.Criterion Q484.Compression Q484.Smooth Q484.Readout
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option quotPrecheck false

theorem earlyN5AllAmplitude141 {α β γ W Ξ X D : Type} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq (α → β)]
    [Fintype W] [DecidableEq W] [Fintype X] [DecidableEq X]
    [Fintype D] [DecidableEq D]
    {N n₀ k m J d₀ : ℕ} [NeZero N] {q : Fin n₀ → ℕ} [∀ i, NeZero (N * q i)]
    (u : BoxInputs Ξ X D ↥(allSelections α (β × γ)) ((↥((fullSelectionIndices α (β × γ))ᶜ) → ZMod N) × W) k m J d₀ N (collapsedFull ↥((fullSelectionIndices α (β × γ))ᶜ) (α → β)) q)
    (A₀ : Matrix (α → γ) (Fin n₀) ℤ) (res : D → (α → γ) → ZMod N) (s : Ξ → ℤ)
    (d : Ξ → W × (Fin k → Fin N) → (α × (β × γ)) → ℤ)
    (Λ : Set ((α → γ) → ZMod N)) (label : u.Λ ≃ ↥Λ)
    (V : Matrix X (RetainedBox (collapsedFull ↥((fullSelectionIndices α (β × γ))ᶜ) (α → β)) m J × (Subtype (allowedLabels β Λ)) × W × (Fin k → Fin N)) ℂ) (A : Matrix (RetainedBox (collapsedFull ↥((fullSelectionIndices α (β × γ))ᶜ) (α → β)) m J × (Subtype (allowedLabels β Λ)) × W × (Fin k → Fin N)) X ℂ) (hAV : A * V = 1) (hVA : V * A = 1)
    {v a bound : ℝ} (hV : ∀ i j, ‖V i j‖ ≤ v) (hA : ∀ i j, ‖A i j‖ ≤ a)
    (C D' : Matrix (RetainedBox (collapsedFull ↥((fullSelectionIndices α (β × γ))ᶜ) (α → β)) m J × (Subtype (allowedLabels β Λ)) × W × (Fin k → Fin N)) (RetainedBox (collapsedFull ↥((fullSelectionIndices α (β × γ))ᶜ) (α → β)) m J × (Subtype (allowedLabels β Λ)) × W × (Fin k → Fin N)) ℂ) (cd : C * D' = 1) (dc : D' * C = 1)
    (cl : ∀ i j, ‖C i j‖ ≤ bound) (dl : ∀ i j, ‖D' i j‖ ≤ bound)
    {R z H : ℝ} (hR : 12 ≤ R) (hz : 0 ≤ z) (hv : 0 ≤ v) (hb : 0 ≤ bound) (ha : 0 ≤ a)
    (hletters : ∀ l T, u.letter l = Sum.inl T → ∀ i j, ‖T i j‖ ≤ 2^((m:ℝ)*R^z))
    (hX : (Fintype.card X : ℝ) ≤ 2^((m:ℝ)*R^z))
    (uv : v ≤ 2^((m:ℝ)*R^z)) (ub : bound ≤ 2^((m:ℝ)*R^z)) (ua : a ≤ 2^((m:ℝ)*R^z))
    (hs : (Fintype.card (↥((fullSelectionIndices α (β × γ))ᶜ) ⊕ (α → β)) : ℝ) ≤ 2^(R^z))
    (hκ : (Fintype.card ↥(allSelections α (β × γ)) : ℝ) ≤ 2^(R^z))
    (hH : 1 ≤ H) (hH' : H ≤ 2^(R^z))
    (hj : (J:ℝ) ≤ m*R^z) (hf : (((collapsedFull ↥((fullSelectionIndices α (β × γ))ᶜ) (α → β))).card:ℝ) ≤ R^z)
    (h : Fin n₀ → ℂ) (hu : ∀ j, u.B₀ j = h) (hh : ∀ g, ‖∑ i, (A₀ g i : ℂ) * h i‖ ≤ H)
    (B : ℕ) (hB : 1 ≤ B) (hB' : ((B^Fintype.card α:ℕ):ℝ) ≤ 2^(R^z))
    (M : Fin n₀ → ℕ) (hM : ∀ g i, (A₀ g i).natAbs ≤ M i)
    (hd : ∀ l i j, (d l i j).natAbs ≤ B) (hsign : ∀ l, (s l).natAbs ≤ 1)
    (r : ℕ) (hr : R ≤ r) (admissible : Ξ → Prop) :
    let b := matchingEquiv β Λ label W
    let t := installBoxBasis u b V A C D' hAV hVA dc cd hV hA cl dl
    let w := installBoxLattice t A₀ res s d
    (∀ l, admissible l → ∀ x y, ‖w.U₀ l x y‖ ≤ (2:ℝ)^((m:ℝ)*R^(2*(z+1)+1))) ∧
    ((Fintype.card X / r^3 : ℕ) : ℝ) * R^3 ≤ Fintype.card X := by
  intro b t w
  have hletter := boxInstalledLetter u A₀ res s d Λ label V A hAV hVA hV hA C D' cd dc cl dl
    hR hz hv hb ha hletters hX uv ub ua hs hκ hH hH' hj hf h hu hh B hB hB' M hM
  refine ⟨fun l _ => (hletter l (hd l) (hsign l)).2.2.2.2, ?_⟩
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith : 0 ≤ R) hr 3)
    (Nat.cast_nonneg (Fintype.card X / r^3))).trans ?_
  exact_mod_cast Nat.div_mul_le_self (Fintype.card X) (r^3)

end Q484.Upper
