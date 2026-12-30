import EarlyN5DigitsTransport36
import Q484.Spectral.GaugeChain

namespace Q484.Compression.BoxInputs
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

private theorem descendingGauge37 {X I : Type} [Fintype X] [DecidableEq X]
    (f : I → Matrix X X ℂ) (F : ℕ → Matrix X X ℂ) (s : ℕ)
    (station : Fin s → I) (h : ∀ j : Fin s, f (station j) = F j.val) :
    ((List.ofFn (fun j : Fin s => station j.rev)).map f).prod =
      Q484.Spectral.gaugeProduct F s := by
  induction s with
  | zero => simp [Q484.Spectral.gaugeProduct]
  | succ s ih =>
    have hr (j : Fin s) : j.succ.rev = j.rev.castSucc := by
      apply Fin.ext
      simp [Fin.rev]
    rw [List.ofFn_succ, List.map_cons, List.prod_cons, Q484.Spectral.gaugeProduct]
    simp only [Fin.rev_zero, hr, h (Fin.last s), Fin.val_last]
    exact congrArg (fun M => F s * M)
      (ih (fun j => station j.castSucc) (fun j => h j.castSucc))

theorem earlyN5Descending37 {σ : Type} [Fintype σ] [DecidableEq σ] {n₀ : ℕ}
    {Ξ X D κ W : Type} {k m J d₀ N : ℕ} {full : Finset σ} {q : Fin n₀ → ℕ}
    [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
    [Fintype κ] [DecidableEq κ] [Fintype W] [DecidableEq W] [NeZero N]
    [∀ i, NeZero (N * q i)] (u : Q484.Compression.BoxInputs Ξ X D κ W k m J d₀ N full q)
    {E I L : Type} [AddCommGroup E] [Module ℂ E]
    (box : Submodule ℂ E) (basis : Module.Basis (((Q484.Compression.RetainedBox full m J × (↥full → u.Λ)) × W) × (Fin k → Fin N)) ℂ box)
    (n : ℕ) (hm : 0 < m)
    (r : I → ℕ) (hs : ∀ i, (2 : ℤ)^(r i) * n < (m : ℤ)^k)
    (d : I → ℕ → Fin k → ℤ)
    (hd : ∀ i, ∀ a ∈ Finset.range (2*n+1),
      (∀ j p, (Q484.Smooth.digitFactor m (d i a j) j p).natAbs ≤ m) ∧
      (2 : ℤ)^(r i) * Q484.Smooth.kernelFreq n a = ∑ j, ∏ p, Q484.Smooth.digitFactor m (d i a j) j p)
    (encode : I → ((Fin k → ℤ) ⊕ Finset (Fin k)) → L)
    (bits : I → Bool) (code : Bool → L → Ξ) (letter : Bool → L → Module.End ℂ box)
    (P : Bool → I → Module.End ℂ box) (correction : Bool → I → Matrix X X ℂ)
    (s : ℕ) (station : Fin s → I) :
    letI := u.finΛ
    letI := u.decΛ
    (∀ b j, LinearMap.toMatrix basis basis (letter b j) = u.R * u.data.1 (code b j) * u.C) →
    (∀ b i, LinearMap.toMatrix basis basis (P b i) = u.R * correction b i * u.C) →
    ∃ digitsOf : I → ℤ → List L,
      (∀ i z, ∀ q ∈ digitsOf i z, ∃ l, Q484.Smooth.boundedLetter m l ∧ encode i l = q) ∧
      (∀ i z, |z| ≤ (2 : ℤ)^(r i) * n → ∃ v : Fin k → ℤ,
        (∀ j p, (Q484.Smooth.digitFactor m (v j) j p).natAbs ≤ m) ∧
        z = (∑ j, ∏ p, Q484.Smooth.digitFactor m (v j) j p) ∧
        digitsOf i z = (Q484.Smooth.digitLetters m v).map (encode i)) ∧
      (∀ i, ∀ a ∈ Finset.range (2*n+1),
        digitsOf i ((2 : ℤ)^(r i) * Q484.Smooth.kernelFreq n a) =
          (Q484.Smooth.digitLetters m (d i a)).map (encode i)) ∧
      (∀ i z, (2 : ℤ)^(r i) * n < |z| → digitsOf i z = []) ∧
      let terms := fun _ : I => Finset.range (2*n+1)
      let word := fun (i : I) (a : ℕ) => digitsOf i ((2 : ℤ)^(r i) * Q484.Smooth.kernelFreq n a)
      let w := fun (i : I) (a : ℕ) => Q484.Smooth.bitWeight Q484.Smooth.centeredLength n a (Q484.Smooth.cosineMass n) (bits i)
      let A := fun (b : Bool) (i : I) => P b i + ∑ a ∈ terms i, w i a • ((word i a).map (letter b)).prod
      let physical := fun (b : Bool) (i : I) => correction b i + ∑ a ∈ terms i, w i a • (((word i a).map (code b)).map u.data.1).prod
      let p := List.ofFn (fun j : Fin s => station j.rev)
      let F := fun (b : Bool) (j : ℕ) => if h : j < s then physical b (station ⟨j,h⟩) else 1
      (∀ b, (p.map (physical b)).prod = Q484.Spectral.gaugeProduct (F b) s) ∧
      (Q484.Spectral.gaugeProduct (F false) s - Q484.Spectral.gaugeProduct (F true) s).rank =
        Module.finrank ℂ (LinearMap.range ((p.map (A false)).prod - (p.map (A true)).prod)) := by
  letI := u.finΛ
  letI := u.decΛ
  intro hl hp
  obtain ⟨digitsOf,hmem,hrep,hfreq,hempty,rankEq⟩ :=
    earlyN5DigitsTransport36 u box basis n hm r hs d hd encode bits code letter P correction
      (List.ofFn (fun j : Fin s => station j.rev)) hl hp
  refine ⟨digitsOf,hmem,hrep,hfreq,hempty,?_⟩
  intro terms word w A physical p F
  have path (b : Bool) : (p.map (physical b)).prod = Q484.Spectral.gaugeProduct (F b) s := by
    apply descendingGauge37 (physical b) (F b) s station
    intro j
    simp [F, j.isLt]
  refine ⟨path, ?_⟩
  rw [← path false, ← path true]
  exact rankEq

end Q484.Compression.BoxInputs
