import EarlyN5ActualDepth46
import EarlyN5StationWitness34
import EarlyN5Descending37

namespace Q484.Compression.BoxInputs
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem earlyN5SharedDigits48 {σ : Type} [Fintype σ] [DecidableEq σ] {n₀ : ℕ}
    {Ξ X D κ W : Type} {k m J d₀ N : ℕ} {full : Finset σ} {q : Fin n₀ → ℕ}
    [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
    [Fintype κ] [DecidableEq κ] [Fintype W] [DecidableEq W] [NeZero N]
    [∀ i, NeZero (N * q i)] (u : Q484.Compression.BoxInputs Ξ X D κ W k m J d₀ N full q)
    {E L : Type} [AddCommGroup E] [Module ℂ E]
    (box : Submodule ℂ E) (basis : Module.Basis (((Q484.Compression.RetainedBox full m J × (↥full → u.Λ)) × W) × (Fin k → Fin N)) ℂ box)
    (b₀ L₀ : ℕ) (hm : 0 < m) (hN : N = m^k)
    (encode : Fin (b₀ * L₀^k * Q484.Scales.gridS k m) × Bool → ((Fin k → ℤ) ⊕ Finset (Fin k)) → L)
    (code : Bool → L → Ξ) (letter : Bool → L → Module.End ℂ box) :
    letI := u.finΛ
    letI := u.decΛ
    (∀ c j, LinearMap.toMatrix basis basis (letter c j) = u.R * u.data.1 (code c j) * u.C) →
    let s := Q484.Scales.gridS k m
    let r₀ := fun i : Fin (b₀ * L₀^k * s) × Bool =>
      ((finProdFinEquiv (m := b₀ * L₀^k) (n := s)).symm i.1).2.val
    let n := ⌊Q484.Scales.smoothR m / 2⌋₊
    ∃ d : Fin (b₀ * L₀^k * s) × Bool → ℕ → Fin k → ℤ,
      (∀ i, (2 : ℤ)^(r₀ i) * n < (m : ℤ)^k) ∧
      (∀ i, ∀ a ∈ Finset.range (2*n+1),
        (∀ p, (d i a p).natAbs < m) ∧
        (∀ p q, (Q484.Smooth.digitFactor m (d i a p) p q).natAbs ≤ m) ∧
        (2 : ℤ)^(r₀ i) * Q484.Smooth.kernelFreq n a =
          ∑ p, ∏ q, Q484.Smooth.digitFactor m (d i a p) p q) ∧
      (∀ (X : Type) (encode : Fin (b₀ * L₀^k * s) × Bool → ((Fin k → ℤ) ⊕ Finset (Fin k)) → X),
        let digitsOf := fun (i : Fin (b₀ * L₀^k * s) × Bool) (z : ℤ) =>
          (Q484.Smooth.digitLetters m (d i (z / (2 : ℤ)^(r₀ i) + n).toNat)).map (encode i)
        ∀ i, ∀ a ∈ Finset.range (2*n+1),
          digitsOf i ((2 : ℤ)^(r₀ i) * Q484.Smooth.kernelFreq n a) =
            (Q484.Smooth.digitLetters m (d i a)).map (encode i) ∧
          (digitsOf i ((2 : ℤ)^(r₀ i) * Q484.Smooth.kernelFreq n a)).length ≤ k * (3 * 2^k)) ∧
      ∀ (l : ℕ) (index : Fin l → Fin (b₀ * L₀^k * s)) (z : Fin l → Bool)
        (P : Bool → Fin l → Module.End ℂ box) (correction : Bool → Fin l → Matrix X X ℂ),
      (∀ c i, LinearMap.toMatrix basis basis (P c i) = u.R * correction c i * u.C) →
      let t := fun j : Fin l => (index j,z j)
      let r := fun j : Fin l => ((finProdFinEquiv (m := b₀ * L₀^k) (n := s)).symm (t j).1).2.val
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
  intro hl s r₀ n
  have hr : 1 ≤ Q484.Scales.smoothR m := by
    unfold Q484.Scales.smoothR
    exact Real.one_le_rpow (by norm_num) (sq_nonneg _)
  have hy : 0 ≤ Q484.Scales.gridY m := by
    unfold Q484.Scales.gridY
    exact Real.rpow_nonneg (zero_le_one.trans hr) _
  have hs : s = Nat.log 2 ⌊(N : ℝ) / Q484.Scales.smoothR m ^ 20⌋₊ := by
    rw [hN]
    exact (Q484.Unnumbered20.earlyN5ActualDepth46 m k b₀ L₀).1
  have table := Q484.Unnumbered20.earlyN5StationWitness34 m k N (b₀ * L₀^k) s
    (Q484.Scales.smoothR m) (Q484.Scales.gridY m) hm hN hr hy
    (Q484.Scales.gridY_cube m).le hs
  rw [Q484.Scales.gridY_cube] at table
  obtain ⟨d,hsize,hd,hw⟩ := table
  refine ⟨d,hsize,hd,hw,?_⟩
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
  refine ⟨hfreq i a ha,eq,?_,(hd (t i) a ha).2.2⟩
  rw [eq]
  exact h.2

end Q484.Compression.BoxInputs
