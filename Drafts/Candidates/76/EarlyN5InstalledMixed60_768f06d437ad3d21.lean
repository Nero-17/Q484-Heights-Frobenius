import EarlyN5MixedCost127
import Q484.Corners.Install
import Q484.Corners.Bounded

namespace Q484.Compression.BoxInputs
open Q484.Compression Q484.Corners Q484.Smooth Q484.Tensor Q484.Readout
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 12000000
set_option maxRecDepth 8192

theorem earlyN5InstalledMixed60 {α β γ L₀ W₀ Ξ X D κ W : Type}
    [Fintype α] [Fintype β] [Fintype γ] [DecidableEq α] [DecidableEq β]
    [DecidableEq γ] [DecidableEq (α → β)]
    [Fintype W₀] [DecidableEq W₀] [Fintype X] [DecidableEq X]
    [Fintype D] [DecidableEq D] [Fintype κ] [DecidableEq κ]
    [Fintype W] [DecidableEq W] {N k m J n₀ d₀ : ℕ} [NeZero N]
    {q : Fin n₀ → ℕ} [∀ i, NeZero (N * q i)]
    (Λ : Set ((α → γ) → ZMod N)) (label : L₀ ≃ ↥Λ)
    (eγ : (α → γ) ≃ Fin n₀) (axis : α × (β × γ) ≃ Fin k)
    (origin : W₀ → Fin k → ℤ) (disjoint : Function.Injective (boxPosition (N := N) origin))
    (h : (α → γ) → ℂ) (scale : ℕ) (hJ : 0 < J)
    {U H₀ : ℝ} (hU : 1 ≤ U) (hρ : ∀ i x, ‖(origin i x : ℂ)‖ ≤ U)
    (hh : ∀ j, ‖h j‖ ≤ H₀) :
    let full := collapsedFull ↥((fullSelectionIndices α (β × γ))ᶜ) (α → β)
    let Λ₀ := Subtype (allowedLabels β Λ)
    let T := RetainedBox full m J
    let Y := T × Λ₀ × W₀ × (Fin k → Fin N)
    let bound := cornerEntryBound α β γ m J U H₀
    0 < (fullᶜ).card →
    scale ^ 18 * ((fullᶜ).card * (Fintype.card β ^ Fintype.card α * m)) ≤ J →
    ∀ (base : GlobalInputs Ξ X D κ W k m J d₀ N full q)
      (b₀ : (Λ₀ × W₀) ≃ ((↥full → base.Λ) × W))
      (V : Matrix X Y ℂ) (A : Matrix Y X ℂ) (hAV : A * V = 1) (hVA : V * A = 1)
      {v a : ℝ} (hV : ∀ i j, ‖V i j‖ ≤ v) (hA : ∀ i j, ‖A i j‖ ≤ a),
    ∃ (L B : Matrix Y Y ℂ) (lb : L * B = 1) (bl : B * L = 1)
      (cl : ∀ i j, ‖L i j‖ ≤ bound) (cb : ∀ i j, ‖B i j‖ ≤ bound),
    let g := installBasis base b₀ V A L B hAV hVA bl lb hV hA cl cb
    ∀ (u : Q484.Compression.BoxInputs Ξ X D κ W k m J d₀ N full q)
    {H : Type} {s : ℕ} (n : ℕ) (r : Fin s → ℕ) (d : Fin s → ℕ → Fin k → ℤ)
    (encode : Fin s → ((Fin k → ℤ) ⊕ Finset (Fin k)) → H)
    (digitsOf : Fin s → ℤ → List H)
    (hfreq : ∀ i, ∀ a ∈ Finset.range (2*n+1),
      digitsOf i ((2 : ℤ)^(r i) * kernelFreq n a) = (digitLetters m (d i a)).map (encode i))
    (code : Bool → H → Ξ) (correction : Bool → Fin s → Matrix X X ℂ) (loss : Fin s → ℕ),
    letI := u.finΛ
    letI := u.decΛ
    (∀ i, ∀ a ∈ Finset.range (2*n+1), ∀ j ∈ (digitLetters m (d i a)).map (encode i),
      ∀ b, g.letter (code true j) = .inl b →
        u.data.1 (code true j) = g.U₀ (code true j) ∧
        (u.data.1 (code false j) - V * registerShift T (registerShift Λ₀
          (globalMatrix N origin (-b) 1)) * A).rank * N +
          Fintype.card X * (∑ z, (b z).natAbs) ≤ loss i * N) →
    (∀ i, ∀ a ∈ Finset.range (2*n+1), ∀ j ∈ (digitLetters m (d i a)).map (encode i),
      ∀ mask, g.letter (code true j) = .inr mask →
        (u.R * u.data.1 (code false j) * u.C - u.R * u.data.1 (code true j) * u.C).rank ≤ loss i) →
    let p := List.ofFn (fun j : Fin s => j.rev)
    (p.map (fun i => (correction false i - correction true i).rank +
      ∑ a ∈ Finset.range (2*n+1), ((digitsOf i ((2 : ℤ)^(r i) * kernelFreq n a)).map
        (fun j => (u.data.1 (code false j) - u.data.1 (code true j)).rank)).sum)).sum ≤
    (p.map (fun i => (correction false i - correction true i).rank +
      (2*n+1) * (k * (3 * 2^k) * loss i))).sum := by
  intro full Λ₀ T Y bound hd budget base b₀ V A hAV hVA v a hV hA
  obtain ⟨L,B,lb,bl,cl,cb,hs,_⟩ := signed_boxes_bound (I := Fin k → Fin N)
    Λ label eγ (fun i j => origin i (axis j)) h m J scale hJ hd budget hU
    (fun i j => hρ i (axis j)) hh
  refine ⟨L,B,lb,bl,cl,cb,?_⟩
  intro g u H s n r d encode digitsOf hfreq code correction loss
  letI := u.finΛ
  letI := u.decΛ
  have left := installBasis_C base b₀ V A L B hAV hVA bl lb hV hA cl cb
  have right := installBasis_R base b₀ V A L B hAV hVA bl lb hV hA cl cb
  exact earlyN5MixedCost127 u g b₀ origin disjoint n r d encode digitsOf hfreq code
    correction loss V A L B left right lb hs

end Q484.Compression.BoxInputs
