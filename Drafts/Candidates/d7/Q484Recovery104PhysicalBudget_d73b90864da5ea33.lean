import EarlyN5OccurrenceCost124
import Q484.Tensor.Rank

namespace Q484.Compression.BoxInputs
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem recovery104PhysicalBudget {σ : Type} [Fintype σ] [DecidableEq σ] {n₀ : ℕ}
    {Ξ X D κ W : Type} {k m J d₀ N : ℕ} {full : Finset σ} {q : Fin n₀ → ℕ}
    [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
    [Fintype κ] [DecidableEq κ] [Fintype W] [DecidableEq W] [NeZero N]
    [∀ i, NeZero (N * q i)] (u : Q484.Compression.BoxInputs Ξ X D κ W k m J d₀ N full q)
    {L : Type} {s : ℕ} (n : ℕ) (r : Fin s → ℕ) (d : Fin s → ℕ → Fin k → ℤ)
    (encode : Fin s → ((Fin k → ℤ) ⊕ Finset (Fin k)) → L)
    (digitsOf : Fin s → ℤ → List L)
    (hfreq : ∀ i, ∀ a ∈ Finset.range (2*n+1),
      digitsOf i ((2 : ℤ)^(r i) * Q484.Smooth.kernelFreq n a) =
        (Q484.Smooth.digitLetters m (d i a)).map (encode i))
    (code : Bool → L → Ξ)
    {K : Type} [Field K] (τ : K →+* ℂ) (z : Fin s → Bool)
    (weight : Fin s → Bool → ℕ → K) (width : Fin s → Bool → ℕ)
    (left : ∀ i b, Matrix X (Fin (width i b)) K)
    (right : ∀ i b, Matrix (Fin (width i b)) X K)
    (loss : Fin s → ℕ) :
    letI := u.finΛ
    letI := u.decΛ
    (∀ i, ∀ a ∈ Finset.range (2*n+1),
      ∀ j ∈ (Q484.Smooth.digitLetters m (d i a)).map (encode i),
        ∃ P rect : Matrix (((Q484.Compression.RetainedBox full m J × (↥full → u.Λ)) × W) × (Fin k → Fin N))
          (((Q484.Compression.RetainedBox full m J × (↥full → u.Λ)) × W) × (Fin k → Fin N)) ℂ,
          u.R * u.data.1 (code false j) * u.C - u.R * u.data.1 (code true j) * u.C = P + rect ∧
          (P.rank + rect.rank) * N ≤ loss i * N) →
    let terms := fun _ : Fin s => Finset.range (2*n+1)
    let word := fun (i : Fin s) (a : ℕ) => digitsOf i ((2 : ℤ)^(r i) * Q484.Smooth.kernelFreq n a)
    let p := List.ofFn (fun j : Fin s => j.rev)
    let correction := fun i => (left i (z i) * right i (z i)).map τ
    let A := fun b i => correction i + ∑ a ∈ terms i,
      τ (weight i (z i) a) • (((word i a).map (code b)).map u.data.1).prod
    ((p.map (A false)).prod - (p.map (A true)).prod).rank ≤
      (p.map (fun i => (2*n+1) * (k * (3 * 2^k) * loss i))).sum := by
  letI := u.finΛ
  letI := u.decΛ
  intro h terms word p correction A
  let charge := fun j => (u.data.1 (code false j) - u.data.1 (code true j)).rank
  let fee := fun i => ∑ a ∈ terms i, ((word i a).map charge).sum
  have total : (p.map fee).sum ≤
      (p.map (fun i => (2*n+1) * (k * (3 * 2^k) * loss i))).sum := by
    simpa only [sub_self, Matrix.rank_zero, zero_add] using
      earlyN5OccurrenceCost124 u n r d encode digitsOf hfreq code
        (fun _ i => correction i) loss h
  have station (i : Fin s) : (A false i - A true i).rank ≤ fee i := by
    let M := fun b a => (((word i a).map (code b)).map u.data.1).prod
    let w := fun a => τ (weight i (z i) a)
    change (correction i + (∑ a ∈ terms i, w a • M false a) -
      (correction i + ∑ a ∈ terms i, w a • M true a)).rank ≤ _
    rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    suffices ∀ t : Finset ℕ, (∑ a ∈ t, (w a • M false a - w a • M true a)).rank ≤
        ∑ a ∈ t, ((word i a).map charge).sum from this (terms i)
    intro t
    induction t using Finset.induction_on with
    | empty => simp
    | @insert a t ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, ← smul_sub]
      refine (Q484.Tensor.rankSumBound _ _).trans (Nat.add_le_add ?_ ih)
      have scale : (w a • (M false a - M true a)).rank ≤ (M false a - M true a).rank := by
        simpa only [smul_mul_assoc, one_mul] using
          Matrix.rank_mul_le_right (w a • (1 : Matrix X X ℂ)) (M false a - M true a)
      refine scale.trans ?_
      simpa only [M, charge, List.map_map, Function.comp_def] using
        Q484.Tensor.wordCorrectionRank ((word i a).map
          (fun j => (u.data.1 (code false j), u.data.1 (code true j))))
  have prodBound : ((p.map (A false)).prod - (p.map (A true)).prod).rank ≤
      (p.map (fun i => (A false i - A true i).rank)).sum := by
    simpa only [List.map_map, Function.comp_def] using
      Q484.Tensor.wordCorrectionRank (p.map (fun i => (A false i, A true i)))
  refine prodBound.trans (le_trans ?_ total)
  suffices ∀ path : List (Fin s), (path.map (fun i => (A false i - A true i).rank)).sum ≤
      (path.map fee).sum from this p
  intro path
  induction path with
  | nil => exact le_rfl
  | cons i path ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (station i) ih

end Q484.Compression.BoxInputs
