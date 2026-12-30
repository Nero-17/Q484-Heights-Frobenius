import Q484RecoveryCorrected
import Q484Recovery101BoxRankFinal

namespace Q484.Compression.BoxInputs
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem recovery093BoxTransportFull {σ : Type} [Fintype σ] [DecidableEq σ] {n₀ : ℕ}
    {Ξ X D κ W : Type} {k m J d₀ N : ℕ} {full : Finset σ} {q : Fin n₀ → ℕ}
    [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
    [Fintype κ] [DecidableEq κ] [Fintype W] [DecidableEq W] [NeZero N]
    [∀ i, NeZero (N * q i)] (u : Q484.Compression.BoxInputs Ξ X D κ W k m J d₀ N full q)
    {E I L : Type} [AddCommGroup E] [Module ℂ E]
    (box : Submodule ℂ E) (basis : Module.Basis (((Q484.Compression.RetainedBox full m J × (↥full → u.Λ)) × W) × (Fin k → Fin N)) ℂ box)
    (terms : I → Finset L) (word : Bool → I → L → List Ξ)
    (weight : Bool → I → L → ℂ) (correction : Bool → I → Matrix X X ℂ)
    (p : List I) (A : Bool → Module.End ℂ box) :
    letI := u.finΛ
    letI := u.decΛ
    let T := fun j => u.R * u.data.1 j * u.C
    let physical := fun b i => correction b i +
      ∑ l ∈ terms i, weight b i l • ((word b i l).map u.data.1).prod
    let carried := fun b i => u.R * correction b i * u.C +
      ∑ l ∈ terms i, weight b i l • ((word b i l).map T).prod
    (∀ b, LinearMap.toMatrix basis basis (A b) = (p.map (carried b)).prod) →
    ((p.map (physical false)).prod - (p.map (physical true)).prod).rank =
      Module.finrank ℂ (LinearMap.range (A false - A true)) := by
  letI := u.finΛ
  letI := u.decΛ
  intro T physical carried coord
  have leg (b : Bool) : u.C * LinearMap.toMatrix basis basis (A b) * u.R =
      (p.map (physical b)).prod := by
    rw [coord b]
    exact recovery093Corrected u terms (word b) (weight b) (correction b) p
  exact Q484.Tensor.recovery101BoxRank box basis u.C u.R u.hrc
    (A false) (A true) _ _ (leg false) (leg true)

end Q484.Compression.BoxInputs
