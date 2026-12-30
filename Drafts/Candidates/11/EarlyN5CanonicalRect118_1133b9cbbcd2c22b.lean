import EarlyN5FiniteRect111
import EarlyN5CanonicalBox117

namespace Q484.Compression.BoxInputs
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem earlyN5CanonicalRect118 {σ : Type} [Fintype σ] [DecidableEq σ] {n₀ : ℕ}
    {Ξ X D κ W : Type} {k m J d₀ N : ℕ} {full : Finset σ} {q : Fin n₀ → ℕ}
    [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
    [Fintype κ] [DecidableEq κ] [Fintype W] [DecidableEq W] [NeZero N]
    [∀ i, NeZero (N * q i)] (u : Q484.Compression.BoxInputs Ξ X D κ W k m J d₀ N full q)
    {E Register Shift : Type} {s : ℕ} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    (box : Submodule ℂ E)
    (basis : Module.Basis (((Q484.Compression.RetainedBox full m J × (↥full → u.Λ)) × W) × (Fin k → Fin N)) ℂ box)
    (n : ℕ) (hm : 0 < m) (r : Fin s → ℕ) (hs : ∀ i, (2 : ℤ)^(r i) * n < (m : ℤ)^k)
    (d : Fin s → ℕ → Fin k → ℤ)
    (hd : ∀ i, ∀ a ∈ Finset.range (2*n+1),
      (∀ j p, (Q484.Smooth.digitFactor m (d i a j) j p).natAbs ≤ m) ∧
      (2 : ℤ)^(r i) * Q484.Smooth.kernelFreq n a = ∑ j, ∏ p, Q484.Smooth.digitFactor m (d i a j) j p)
    (encode : Fin s → ((Fin k → ℤ) ⊕ Finset (Fin k)) → Bool ⊕ (Register × Shift))
    (z : Fin s → Bool) (code : Bool → (Bool ⊕ (Register × Shift)) → Ξ)
    (correction : Bool → Fin s → Matrix X X ℂ)
    {O H : Type} [Fintype O] [Fintype H] (outMap : Matrix O X ℂ) (inMap : Matrix X H ℂ) :
    letI := u.finΛ
    letI := u.decΛ
    let act := fun A : Matrix X X ℂ => Matrix.toLin basis basis (u.R * A * u.C)
    let c := fun b j => act (u.data.1 (code b (.inl j)))
    let shift := fun b r z => act (u.data.1 (code b (.inr (r,z))))
    let letter := fun b => Sum.elim (c b) (fun t : Register × Shift => shift b t.1 t.2)
    let P := fun b i => Matrix.toLin basis basis (u.R * correction b i * u.C)
    ∃ digitsOf : Fin s → ℤ → List (Bool ⊕ (Register × Shift)),
      (∀ i, ∀ a ∈ Finset.range (2*n+1),
        digitsOf i ((2 : ℤ)^(r i) * Q484.Smooth.kernelFreq n a) =
          (Q484.Smooth.digitLetters m (d i a)).map (encode i)) ∧
      let terms := fun _ : Fin s => Finset.range (2*n+1)
      let word := fun (i : Fin s) (a : ℕ) => digitsOf i ((2 : ℤ)^(r i) * Q484.Smooth.kernelFreq n a)
      let w := fun (i : Fin s) (a : ℕ) => Q484.Smooth.bitWeight Q484.Smooth.centeredLength n a (Q484.Smooth.cosineMass n) (z i)
      let A := fun (b : Bool) (i : Fin s) => P b i + ∑ a ∈ terms i, w i a • ((word i a).map (letter b)).prod
      let physical := fun (b : Bool) (i : Fin s) => correction b i + ∑ a ∈ terms i, w i a • (((word i a).map (code b)).map u.data.1).prod
      let p := List.ofFn (fun j : Fin s => j.rev)
      let cost := fun i => (correction false i - correction true i).rank +
        ∑ a ∈ terms i, ((word i a).map (fun j =>
          (u.data.1 (code false j) - u.data.1 (code true j)).rank)).sum
      let readout := fun b => outMap * (u.C * LinearMap.toMatrix basis basis
        (p.map (A b)).prod * u.R) * inMap
      (∀ b, readout b = outMap * (p.map (physical b)).prod * inMap) ∧
      (readout false - readout true).rank ≤ (p.map cost).sum := by
  letI := u.finΛ
  letI := u.decΛ
  intro act c shift letter P
  obtain ⟨hl, hr⟩ := earlyN5CanonicalBox117 u box basis code
  obtain ⟨digitsOf,hfreq,hread⟩ :=
    earlyN5FiniteRect111 u box basis n hm r hs d hd encode z code c shift correction outMap inMap hl
  refine ⟨digitsOf,hfreq,?_⟩
  intro terms word w A physical p cost readout
  have hletter (j : Bool ⊕ (Register × Shift)) :
      Module.finrank ℂ (LinearMap.range (letter false j - letter true j)) =
        (u.data.1 (code false j) - u.data.1 (code true j)).rank := by
    cases j with
    | inl j => exact hr (u.data.1 (code false (.inl j))) (u.data.1 (code true (.inl j)))
    | inr t => exact hr (u.data.1 (code false (.inr t))) (u.data.1 (code true (.inr t)))
  have hcorr (i : Fin s) :
      Module.finrank ℂ (LinearMap.range (P false i - P true i)) =
        (correction false i - correction true i).rank := hr _ _
  refine ⟨hread.1, hread.2.trans ?_⟩
  change (p.map (fun i => Module.finrank ℂ (LinearMap.range (P false i - P true i)) +
        ∑ a ∈ terms i, ((word i a).map (fun j => Module.finrank ℂ
          (LinearMap.range (letter false j - letter true j)))).sum)).sum ≤ (p.map cost).sum
  simp only [hcorr, hletter, cost, le_refl]

end Q484.Compression.BoxInputs
