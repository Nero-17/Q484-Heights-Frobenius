import EarlyN5StationWitness34
import EarlyN5Descending37

namespace Q484.Compression.BoxInputs
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem earlyN5StationGauge43 {σ : Type} [Fintype σ] [DecidableEq σ] {n₀ : ℕ}
    {Ξ X D κ W : Type} {k m J d₀ N : ℕ} {full : Finset σ} {q : Fin n₀ → ℕ}
    [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
    [Fintype κ] [DecidableEq κ] [Fintype W] [DecidableEq W] [NeZero N]
    [∀ i, NeZero (N * q i)] (u : Q484.Compression.BoxInputs Ξ X D κ W k m J d₀ N full q)
    {E L : Type} [AddCommGroup E] [Module ℂ E]
    (box : Submodule ℂ E) (basis : Module.Basis (((Q484.Compression.RetainedBox full m J × (↥full → u.Λ)) × W) × (Fin k → Fin N)) ℂ box)
    (b s : ℕ) (R x : ℝ) (hm : 0 < m) (hN : N = m^k) (hR : 1 ≤ R) (hx : 0 ≤ x)
    (hscale : x^3 ≤ R) (hs : s = Nat.log 2 ⌊(N : ℝ) / R^20⌋₊)
    (encode : Fin (b*s) × Bool → ((Fin k → ℤ) ⊕ Finset (Fin k)) → L)
    (code : Bool → L → Ξ) (letter : Bool → L → Module.End ℂ box) :
    letI := u.finΛ
    letI := u.decΛ
    (∀ c j, LinearMap.toMatrix basis basis (letter c j) = u.R * u.data.1 (code c j) * u.C) →
    let n := ⌊x^3/2⌋₊
    ∃ d : Fin (b*s) × Bool → ℕ → Fin k → ℤ,
      ∀ (l : ℕ) (index : Fin l → Fin (b*s)) (z : Fin l → Bool)
        (P : Bool → Fin l → Module.End ℂ box) (correction : Bool → Fin l → Matrix X X ℂ),
      (∀ c i, LinearMap.toMatrix basis basis (P c i) = u.R * correction c i * u.C) →
      let t := fun j : Fin l => (index j,z j)
      let r := fun j : Fin l => ((finProdFinEquiv (m := b) (n := s)).symm (t j).1).2.val
      ∃ digitsOf : Fin l → ℤ → List L,
        (∀ i v, ∀ q ∈ digitsOf i v, ∃ a, Q484.Smooth.boundedLetter m a ∧ encode (t i) a = q) ∧
        (∀ i v, |v| ≤ (2 : ℤ)^(r i) * n → ∃ y : Fin k → ℤ,
          (∀ j p, (Q484.Smooth.digitFactor m (y j) j p).natAbs ≤ m) ∧
          v = (∑ j, ∏ p, Q484.Smooth.digitFactor m (y j) j p) ∧
          digitsOf i v = (Q484.Smooth.digitLetters m y).map (encode (t i))) ∧
        (∀ i v, (2 : ℤ)^(r i) * n < |v| → digitsOf i v = []) ∧
        let word := fun (i : Fin l) (a : ℕ) => digitsOf i ((2 : ℤ)^(r i) * Q484.Smooth.kernelFreq n a)
        (∀ i, ∀ a ∈ Finset.range (2*n+1),
          word i a = (Q484.Smooth.digitLetters m (d (t i) a)).map (encode (t i)) ∧
          word i a = (Q484.Smooth.digitLetters m (d (t i)
            (((2 : ℤ)^(r i) * Q484.Smooth.kernelFreq n a) / (2 : ℤ)^(r i) + n).toNat)).map (encode (t i)) ∧
          (word i a).length ≤ k * (3 * 2^k) ∧
          (2 : ℤ)^(r i) * ((a : ℤ) - n) =
            ∑ j, ∏ p, Q484.Smooth.digitFactor m (d (t i) a j) j p) ∧
        let w := fun (i : Fin l) (a : ℕ) => Q484.Smooth.bitWeight Q484.Smooth.centeredLength n a (Q484.Smooth.cosineMass n) (z i)
        let A := fun (c : Bool) (i : Fin l) => P c i + ∑ a ∈ Finset.range (2*n+1), w i a • ((word i a).map (letter c)).prod
        let physical := fun (c : Bool) (i : Fin l) => correction c i + ∑ a ∈ Finset.range (2*n+1), w i a • (((word i a).map (code c)).map u.data.1).prod
        let p := List.ofFn (fun j : Fin l => j.rev)
        let F := fun (c : Bool) (j : ℕ) => if h : j < l then physical c ⟨j,h⟩ else 1
        (∀ c, (p.map (physical c)).prod = Q484.Spectral.gaugeProduct (F c) l) ∧
        (Q484.Spectral.gaugeProduct (F false) l - Q484.Spectral.gaugeProduct (F true) l).rank =
          Module.finrank ℂ (LinearMap.range ((p.map (A false)).prod - (p.map (A true)).prod)) := by
  letI := u.finΛ
  letI := u.decΛ
  intro hl n
  obtain ⟨d,hsize,hd,hw⟩ := Q484.Unnumbered20.earlyN5StationWitness34 m k N b s R x hm hN hR hx hscale hs
  refine ⟨d,?_⟩
  intro l index z P correction hp t r
  obtain ⟨digitsOf,hmem,hrep,hfreq,hout,hprod⟩ :=
    earlyN5Descending37 u box basis n hm r (fun i => hsize (t i)) (fun i => d (t i))
      (fun i a ha => (hd (t i) a ha).2) (fun i => encode (t i)) z code letter P correction l id hl hp
  refine ⟨digitsOf,hmem,hrep,hout,?_⟩
  intro word
  refine ⟨?_,hprod⟩
  intro i a ha
  have h := hw L encode (t i) a ha
  have eq := (hfreq i a ha).trans h.1.symm
  exact ⟨hfreq i a ha,eq,eq.symm ▸ h.2,(hd (t i) a ha).2.2⟩

end Q484.Compression.BoxInputs
