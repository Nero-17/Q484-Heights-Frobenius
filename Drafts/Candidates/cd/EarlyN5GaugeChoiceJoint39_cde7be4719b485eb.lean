import EarlyN5DescendingLegJoint38
import Q484Recovery101ChoiceRank
import Q484Recovery093PhysicalChoices

namespace Q484.Compression.BoxInputs
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem earlyN5GaugeChoiceJoint39 {σ : Type} [Fintype σ] [DecidableEq σ] {n₀ : ℕ}
    {Ξ X D κ W : Type} {k m J d₀ N : ℕ} {full : Finset σ} {q : Fin n₀ → ℕ}
    [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
    [Fintype κ] [DecidableEq κ] [Fintype W] [DecidableEq W] [NeZero N]
    [∀ i, NeZero (N * q i)] (u : Q484.Compression.BoxInputs Ξ X D κ W k m J d₀ N full q)
    {E L : Type} {s : ℕ} [AddCommGroup E] [Module ℂ E]
    (box : Submodule ℂ E) (basis : Module.Basis (((Q484.Compression.RetainedBox full m J × (↥full → u.Λ)) × W) × (Fin k → Fin N)) ℂ box)
    (n : ℕ) (hm : 0 < m)
    (r : Fin s → ℕ) (hs : ∀ i, (2 : ℤ)^(r i) * n < (m : ℤ)^k)
    (d : Fin s → ℕ → Fin k → ℤ)
    (hd : ∀ i, ∀ a ∈ Finset.range (2*n+1),
      (∀ j p, (Q484.Smooth.digitFactor m (d i a j) j p).natAbs ≤ m) ∧
      (2 : ℤ)^(r i) * Q484.Smooth.kernelFreq n a = ∑ j, ∏ p, Q484.Smooth.digitFactor m (d i a j) j p)
    (encode : Fin s → ((Fin k → ℤ) ⊕ Finset (Fin k)) → L)
    (z : Fin s → Bool) (code : Bool → L → Ξ) (letter : Bool → L → Module.End ℂ box)
    (P : Bool → Fin s → Module.End ℂ box) (correction : Bool → Fin s → Matrix X X ℂ)
    {Y Z : Type} [Fintype Y] [Fintype Z] [DecidableEq Y] [DecidableEq Z]
    (outMap : Matrix Y X ℂ) (inMap : Matrix X Z ℂ) :
    letI := u.finΛ
    letI := u.decΛ
    (∀ b j, LinearMap.toMatrix basis basis (letter b j) = u.R * u.data.1 (code b j) * u.C) →
    (∀ b i, LinearMap.toMatrix basis basis (P b i) = u.R * correction b i * u.C) →
    ∃ digitsOf : Fin s → ℤ → List L,
      (∀ i z, ∀ q ∈ digitsOf i z, ∃ l, Q484.Smooth.boundedLetter m l ∧ encode i l = q) ∧
      (∀ i z, |z| ≤ (2 : ℤ)^(r i) * n → ∃ v : Fin k → ℤ,
        (∀ j p, (Q484.Smooth.digitFactor m (v j) j p).natAbs ≤ m) ∧
        z = (∑ j, ∏ p, Q484.Smooth.digitFactor m (v j) j p) ∧
        digitsOf i z = (Q484.Smooth.digitLetters m v).map (encode i)) ∧
      (∀ i, ∀ a ∈ Finset.range (2*n+1),
        digitsOf i ((2 : ℤ)^(r i) * Q484.Smooth.kernelFreq n a) =
          (Q484.Smooth.digitLetters m (d i a)).map (encode i)) ∧
      (∀ i z, (2 : ℤ)^(r i) * n < |z| → digitsOf i z = []) ∧
      let terms := fun _ : Fin s => Finset.range (2*n+1)
      let word := fun (i : Fin s) (a : ℕ) => digitsOf i ((2 : ℤ)^(r i) * Q484.Smooth.kernelFreq n a)
      let w := fun (i : Fin s) (a : ℕ) => Q484.Smooth.bitWeight Q484.Smooth.centeredLength n a (Q484.Smooth.cosineMass n) (z i)
      let A := fun (b : Bool) (i : Fin s) => P b i + ∑ a ∈ terms i, w i a • ((word i a).map (letter b)).prod
      let physical := fun (b : Bool) (i : Fin s) => correction b i + ∑ a ∈ terms i, w i a • (((word i a).map (code b)).map u.data.1).prod
      let p := List.ofFn (fun j : Fin s => j.rev)
      let F := fun (b : Bool) (j : ℕ) => if h : j < s then physical b ⟨j,h⟩ else 1
      let T := fun j => u.R * u.data.1 j * u.C
      let paths := fun (b : Bool) (choice : ∀ j : Fin p.length, Option (↥(terms (p.get j)))) =>
        (List.ofFn (fun j =>
        (choice j).elim (1 : ℂ) (fun l => w (p.get j) l.val) •
        (choice j).elim (correction b (p.get j))
          (fun l => (((word (p.get j) l.val).map (code b)).map u.data.1).prod))).prod
      let carried := fun (b : Bool) (choice : ∀ j : Fin p.length, Option (↥(terms (p.get j)))) =>
        (List.ofFn (fun j =>
        (choice j).elim (1 : ℂ) (fun l => w (p.get j) l.val) •
        (choice j).elim (u.R * correction b (p.get j) * u.C)
          (fun l => (((word (p.get j) l.val).map (code b)).map T).prod))).prod
      (∀ b, (p.map (physical b)).prod = Q484.Spectral.gaugeProduct (F b) s) ∧
      (Q484.Spectral.gaugeProduct (F false) s - Q484.Spectral.gaugeProduct (F true) s).rank =
        Module.finrank ℂ (LinearMap.range ((p.map (A false)).prod - (p.map (A true)).prod)) ∧
      (∀ b : Bool, u.C * LinearMap.toMatrix basis basis (p.map (A b)).prod * u.R =
        (p.map (physical b)).prod) ∧
      (∀ b, outMap * (u.C * LinearMap.toMatrix basis basis (p.map (A b)).prod * u.R) * inMap =
        outMap * (∑ j, paths b j) * inMap) ∧
      (outMap * (p.map (physical false)).prod * inMap -
        outMap * (p.map (physical true)).prod * inMap).rank ≤
          ∑ j, (carried false j - carried true j).rank ∧
      ∀ j, (outMap * paths false j * inMap - outMap * paths true j * inMap).rank ≤
        (carried false j - carried true j).rank := by
  letI := u.finΛ
  letI := u.decΛ
  intro hl hp
  obtain ⟨digitsOf,hmem,hrep,hfreq,hempty,legs⟩ :=
    earlyN5DescendingLegJoint38 u box basis n hm r hs d hd encode z code letter P correction hl hp
  refine ⟨digitsOf,hmem,hrep,hfreq,hempty,?_⟩
  intro terms word w A physical p F T paths carried
  refine ⟨legs.1, legs.2.1, legs.2.2, ?_⟩
  have leg (b : Bool) : u.C * LinearMap.toMatrix basis basis (p.map (A b)).prod * u.R =
      (p.map (physical b)).prod := legs.2.2 b
  have expand (b : Bool) : (p.map (physical b)).prod = ∑ j, paths b j :=
    recovery093PhysicalChoices u terms word code w correction p b
  have project (M N : Matrix X X ℂ) :
      (outMap * M * inMap - outMap * N * inMap).rank ≤ (M - N).rank := by
    rw [← Matrix.sub_mul, ← Matrix.mul_sub]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  obtain ⟨_,total,each⟩ := recovery101ChoiceRank u terms word code w correction p
  refine ⟨?_, ?_, ?_⟩
  · intro b
    rw [leg b, expand b]
  · rw [expand false, expand true]
    exact (project _ _).trans total
  · intro j
    exact (project _ _).trans (each j).le

end Q484.Compression.BoxInputs
