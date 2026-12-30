import EarlyN5SampleCost119

namespace Q484.Compression.BoxInputs
open scoped Classical
set_option maxHeartbeats 6000000

theorem earlyN5WeightedError136 {X Ξ K : Type} [Fintype X] [DecidableEq X] [Field K]
    {s k : ℕ} (n R : ℕ) (r : Fin s → ℕ) (digitsOf : Fin s → ℤ → List Ξ)
    (τ : K →+* ℂ) (Z : Ξ → Matrix X X K) (E T : Ξ → Matrix X X ℂ)
    (correction : Bool → Fin s → Matrix X X ℂ) (z : Fin s → Bool) :
    let word := fun (i : Fin s) (a : ℕ) => digitsOf i ((2 : ℤ)^(r i) * Q484.Smooth.kernelFreq n a)
    let p := List.ofFn (fun j : Fin s => j.rev)
    let left := fun i a => ((word i a).map (fun l => (Z l).map τ - E l)).prod
    let right := fun i a => ((word i a).map T).prod
    let w := fun i a => Q484.Smooth.bitWeight Q484.Smooth.centeredLength n a (Q484.Smooth.cosineMass n) (z i)
    let bound := (p.map (fun i => (correction false i - correction true i).rank +
      (2*n+1) * (k * (3 * 2^k) * (Fintype.card X / R^3)))).sum
    (p.map (fun i => (correction false i - correction true i).rank +
      ∑ a ∈ Finset.range (2*n+1), (left i a - right i a).rank)).sum ≤ bound →
    ((p.map (fun i => correction false i + ∑ a ∈ Finset.range (2*n+1), w i a • left i a)).prod -
      (p.map (fun i => correction true i + ∑ a ∈ Finset.range (2*n+1), w i a • right i a)).prod).rank ≤ bound := by
  intro word p left right w bound h
  let A := fun i => correction false i + ∑ a ∈ Finset.range (2*n+1), w i a • left i a
  let B := fun i => correction true i + ∑ a ∈ Finset.range (2*n+1), w i a • right i a
  have station (i : Fin s) : (A i - B i).rank ≤ (correction false i - correction true i).rank +
      ∑ a ∈ Finset.range (2*n+1), (left i a - right i a).rank := by
    unfold A B
    rw [add_sub_add_comm, ← Finset.sum_sub_distrib]
    refine (Q484.Tensor.rankSumBound _ _).trans (Nat.add_le_add_left ?_ _)
    suffices ∀ t : Finset ℕ,
        (∑ a ∈ t, (w i a • left i a - w i a • right i a)).rank ≤
        ∑ a ∈ t, (left i a - right i a).rank from this _
    intro t
    induction t using Finset.induction_on with
    | empty => simp
    | @insert a t ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, ← smul_sub]
      refine (Q484.Tensor.rankSumBound _ _).trans (Nat.add_le_add ?_ ih)
      simpa only [smul_mul_assoc, one_mul] using
        Matrix.rank_mul_le_right (w i a • (1 : Matrix X X ℂ)) (left i a - right i a)
  have hp : ((p.map A).prod - (p.map B).prod).rank ≤
      (p.map (fun i => (A i - B i).rank)).sum := by
    simpa only [List.map_map, Function.comp_def] using
      Q484.Tensor.wordCorrectionRank (p.map (fun i => (A i, B i)))
  refine hp.trans (le_trans ?_ h)
  suffices ∀ path : List (Fin s), (path.map (fun i => (A i - B i).rank)).sum ≤
      (path.map (fun i => (correction false i - correction true i).rank +
        ∑ a ∈ Finset.range (2*n+1), (left i a - right i a).rank)).sum from this p
  intro path
  induction path with
  | nil => exact le_rfl
  | cons i p ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (station i) ih

end Q484.Compression.BoxInputs
