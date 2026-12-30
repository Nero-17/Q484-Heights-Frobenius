import EarlyN5OrderedExpand25
import Q484.Compression.AssembleBox
noncomputable section
namespace Q484.Compression.BoxInputs
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
variable {σ : Type} [Fintype σ] [DecidableEq σ] {n₀ : ℕ}
    {Ξ X D κ W : Type} {k m J d₀ N : ℕ} {full : Finset σ} {q : Fin n₀ → ℕ}
    [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
    [Fintype κ] [DecidableEq κ] [Fintype W] [DecidableEq W] [NeZero N]
    [∀ i, NeZero (N * q i)] (u : BoxInputs Ξ X D κ W k m J d₀ N full q)

theorem recovery093CarriedExpansion {s : ℕ} {L : Fin s → Type} (terms : ∀ i, Finset (L i))
    (word : ∀ i, L i → List Ξ) (weight : ∀ i, L i → ℂ)
    (correction : Fin s → Matrix X X ℂ) :
    letI := u.finΛ
    letI := u.decΛ
    let T := fun j => u.R * u.data.1 j * u.C
    let carried := fun i => u.R * correction i * u.C
    let wrapped := fun i l => ((word i l).map T).prod
    (List.ofFn (fun i => carried i +
      ∑ l : ↥(terms i), weight i l.val • wrapped i l.val)).prod =
      ∑ p : ∀ i, Option (↥(terms i)),
        (List.ofFn (fun i => (p i).elim ((1 : ℂ) • carried i)
          (fun l => weight i l.val • wrapped i l.val))).prod := by
  letI := u.finΛ
  letI := u.decΛ
  intro T carried wrapped
  simpa only [one_smul] using
    Q484.Unnumbered20.earlyN5OrderedExpand25 terms carried wrapped weight
end Q484.Compression.BoxInputs
end
