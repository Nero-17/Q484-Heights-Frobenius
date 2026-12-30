import EarlyN5DigitsLeg38
import EarlyN5CorrectionCoords38

namespace Q484.Compression.BoxInputs
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem earlyN5DigitsCoords39 {σ : Type} [Fintype σ] [DecidableEq σ] {n₀ : ℕ}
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
    (c : Bool → Bool → Module.End ℂ box)
    (shift : Bool → Register → Shift → Module.End ℂ box)
    (correction : Bool → Fin s → Matrix X X ℂ) :
    letI := u.finΛ
    letI := u.decΛ
    let letter := fun b => Sum.elim (c b) (fun t : Register × Shift => shift b t.1 t.2)
    let P := fun b i => Matrix.toLin basis basis (u.R * correction b i * u.C)
    (∀ b j, LinearMap.toMatrix basis basis (letter b j) = u.R * u.data.1 (code b j) * u.C) →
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
      (∀ b : Bool, u.C * LinearMap.toMatrix basis basis (p.map (A b)).prod * u.R =
        (p.map (physical b)).prod) ∧
      (∀ i, (physical false i - physical true i).rank ≤
        Module.finrank ℂ (LinearMap.range (P false i - P true i)) +
          ∑ a ∈ terms i, ((word i a).map (fun j => Module.finrank ℂ
            (LinearMap.range (letter false j - letter true j)))).sum) := by
  letI := u.finΛ
  letI := u.decΛ
  intro letter P hl
  have hp (b : Bool) (i : Fin s) :
      LinearMap.toMatrix basis basis (P b i) = u.R * correction b i * u.C := by
    simp [P]
  obtain ⟨digitsOf, _, _, hfreq, _, hleg⟩ :=
    earlyN5DigitsLeg38 u box basis n hm r hs d hd encode z code letter P correction hl hp
  refine ⟨digitsOf, hfreq, ?_⟩
  intro terms word w A physical p
  refine ⟨hleg, ?_⟩
  exact (earlyN5CorrectionCoords38 u box basis c shift terms w word code correction).2.2 hl

end Q484.Compression.BoxInputs
