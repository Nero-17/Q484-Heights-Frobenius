import EarlyN5ExtendDigits35
import Q484Recovery093BoxTransportFull
import Q484.Smooth.FourierTest

namespace Q484.Compression.BoxInputs
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem earlyN5DigitsTransport36 {σ : Type} [Fintype σ] [DecidableEq σ] {n₀ : ℕ}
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
    (p : List I) :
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
      ((p.map (physical false)).prod - (p.map (physical true)).prod).rank =
        Module.finrank ℂ (LinearMap.range ((p.map (A false)).prod - (p.map (A true)).prod)) := by
  letI := u.finΛ
  letI := u.decΛ
  intro hl hp
  obtain ⟨digitsOf,hmem,hrep,hfreq,hempty⟩ :=
    Q484.Unnumbered20.earlyN5ExtendDigits35 m k n hm r hs d hd encode
  refine ⟨digitsOf,hmem,hrep,hfreq,hempty,?_⟩
  intro terms word w A physical
  let T := fun j => u.R * u.data.1 j * u.C
  have coord (b : Bool) (v : List L) : LinearMap.toMatrix basis basis (v.map (letter b)).prod =
      ((v.map (code b)).map T).prod := by
    induction v with
    | nil => simp
    | cons j v ih =>
      simp only [List.map_cons,List.prod_cons,LinearMap.toMatrix_mul,hl b j,ih] <;> rfl
  let carried := fun (b : Bool) (i : I) => u.R * correction b i * u.C +
    ∑ a ∈ terms i, w i a • (((word i a).map (code b)).map T).prod
  have step (b : Bool) (i : I) : LinearMap.toMatrix basis basis (A b i) = carried b i := by
    simp only [A,carried,map_add,map_sum,map_smul,hp,coord]
  have allp (b : Bool) (v : List I) : LinearMap.toMatrix basis basis (v.map (A b)).prod =
      (v.map (carried b)).prod := by
    induction v with
    | nil => simp
    | cons j v ih => simp only [List.map_cons,List.prod_cons,LinearMap.toMatrix_mul,step b j,ih]
  exact recovery093BoxTransportFull u box basis terms (fun b i a => (word i a).map (code b))
    (fun _ => w) correction p (fun b => (p.map (A b)).prod) (fun b => allp b p)

end Q484.Compression.BoxInputs
