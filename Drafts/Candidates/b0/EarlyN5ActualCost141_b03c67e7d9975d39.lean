import EarlyN5MaskWord132
import Q484.Smooth.WordLocal

namespace Q484.Compression.BoxInputs
open scoped Classical
set_option maxHeartbeats 6000000

private theorem weightedActualCost141 {X Ξ K : Type} [Fintype X] [DecidableEq X] [Field K]
    {s k : ℕ} (n err : ℕ) (r : Fin s → ℕ) (digitsOf : Fin s → ℤ → List Ξ)
    (τ : K →+* ℂ) (Z : Ξ → Matrix X X K) (E T : Ξ → Matrix X X ℂ)
    (correction : Bool → Fin s → Matrix X X ℂ) (z : Fin s → Bool) :
    let word := fun (i : Fin s) (a : ℕ) => digitsOf i ((2 : ℤ)^(r i) * Q484.Smooth.kernelFreq n a)
    let p := List.ofFn (fun j : Fin s => j.rev)
    let left := fun i a => ((word i a).map (fun l => (Z l).map τ - E l)).prod
    let right := fun i a => ((word i a).map T).prod
    let w := fun i a => Q484.Smooth.bitWeight Q484.Smooth.centeredLength n a (Q484.Smooth.cosineMass n) (z i)
    let bound := (p.map (fun i => (correction false i - correction true i).rank +
      (2*n+1) * (k * (3 * 2^k) * err))).sum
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

theorem earlyN5ActualCost141 {X Ξ K : Type} [Fintype X] [DecidableEq X] [Field K]
    {s k : ℕ} (m n err : ℕ) (tol B : ℝ) (r : Fin s → ℕ)
    (d : Fin s → ℕ → Fin k → ℤ)
    (hd : ∀ i, ∀ a ∈ Finset.range (2*n+1), ∀ j p, (Q484.Smooth.digitFactor m (d i a j) j p).natAbs ≤ m)
    (encode : Fin s → ((Fin k → ℤ) ⊕ Finset (Fin k)) → Ξ)
    (digitsOf : Fin s → ℤ → List Ξ)
    (hfreq : ∀ i, ∀ a ∈ Finset.range (2*n+1),
      digitsOf i ((2 : ℤ)^(r i) * Q484.Smooth.kernelFreq n a) =
        (Q484.Smooth.digitLetters m (d i a)).map (encode i))
    (τ : K →+* ℂ) (Z : Ξ → Matrix X X K) (T : Ξ → Matrix X X ℂ)
    (correction : Bool → Fin s → Matrix X X ℂ) (z : Fin s → Bool)
    (L E : Ξ → Matrix X X ℂ)
    (table : ∀ i l, Q484.Smooth.boundedLetter m l → let j := encode i l
      (Z j).map τ = T j + L j + E j ∧ (L j).rank ≤ err ∧
      (∀ x y, ‖T j x y‖ ≤ B) ∧ ∀ x y, ‖E j x y‖ ≤ tol + tol) :
      let word := fun (i : Fin s) (a : ℕ) => digitsOf i ((2 : ℤ)^(r i) * Q484.Smooth.kernelFreq n a)
      let p := List.ofFn (fun j : Fin s => j.rev)
      let w := fun i a => Q484.Smooth.bitWeight Q484.Smooth.centeredLength n a (Q484.Smooth.cosineMass n) (z i)
      (∀ i, ∀ a ∈ Finset.range (2*n+1), ∀ j ∈ word i a, ∀ x y, ‖E j x y‖ ≤ tol + tol) ∧
      ((p.map (fun i => correction false i + ∑ a ∈ Finset.range (2*n+1),
        w i a • ((word i a).map (fun j => (Z j).map τ - E j)).prod)).prod -
        (p.map (fun i => correction true i + ∑ a ∈ Finset.range (2*n+1),
        w i a • ((word i a).map T).prod)).prod).rank ≤
      (p.map (fun i => (correction false i - correction true i).rank +
        (2*n+1) * (k * (3 * 2^k) * err))).sum := by
  intro word p w
  have q : ∀ i, ∀ a ∈ Finset.range (2*n+1),
      ∀ j ∈ (Q484.Smooth.digitLetters m (d i a)).map (encode i),
        ((Z j).map τ - E j - T j).rank ≤ err ∧ ∀ x y, ‖E j x y‖ ≤ tol + tol := by
    intro i a ha j hj
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hj
    obtain ⟨hz,hr,_,he⟩ := table i l (Q484.Smooth.digitLetters_bounded (d i a) (hd i a ha) l hl)
    rw [hz, add_sub_cancel_right, add_sub_cancel_left]
    exact ⟨hr,he⟩
  have h := earlyN5MaskWord132 m n r d encode digitsOf hfreq τ Z id E T (tol+tol)
    correction (fun _ => err) q
  exact ⟨h.1, weightedActualCost141 (k := k) n err r digitsOf τ Z E T correction z h.2⟩

end Q484.Compression.BoxInputs
