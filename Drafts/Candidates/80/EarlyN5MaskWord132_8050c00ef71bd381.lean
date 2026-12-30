import EarlyN5SampleCost119

namespace Q484.Compression.BoxInputs
open scoped Classical
set_option maxHeartbeats 6000000

theorem earlyN5MaskWord132 {X L Ξ K : Type} [Fintype X] [DecidableEq X] [Field K]
    {s k : ℕ} (m n : ℕ) (r : Fin s → ℕ) (d : Fin s → ℕ → Fin k → ℤ)
    (encode : Fin s → ((Fin k → ℤ) ⊕ Finset (Fin k)) → L)
    (digitsOf : Fin s → ℤ → List L)
    (hfreq : ∀ i, ∀ a ∈ Finset.range (2*n+1),
      digitsOf i ((2 : ℤ)^(r i) * Q484.Smooth.kernelFreq n a) =
        (Q484.Smooth.digitLetters m (d i a)).map (encode i))
    (τ : K →+* ℂ) (Z : Ξ → Matrix X X K) (mask : L → Ξ)
    (E T : Ξ → Matrix X X ℂ) (tol : ℝ)
    (correction : Bool → Fin s → Matrix X X ℂ) (loss : Fin s → ℕ)
    (hq : ∀ i, ∀ a ∈ Finset.range (2*n+1),
      ∀ j ∈ (Q484.Smooth.digitLetters m (d i a)).map (encode i),
        ((Z (mask j)).map τ - E (mask j) - T (mask j)).rank ≤ loss i ∧
        ∀ x y, ‖E (mask j) x y‖ ≤ tol) :
    let word := fun (i : Fin s) (a : ℕ) => digitsOf i ((2 : ℤ)^(r i) * Q484.Smooth.kernelFreq n a)
    let p := List.ofFn (fun j : Fin s => j.rev)
    (∀ i, ∀ a ∈ Finset.range (2*n+1), ∀ j ∈ word i a, ∀ x y, ‖E (mask j) x y‖ ≤ tol) ∧
    (p.map (fun i => (correction false i - correction true i).rank +
      ∑ a ∈ Finset.range (2*n+1),
        (((word i a).map (fun j => (Z (mask j)).map τ - E (mask j))).prod -
          ((word i a).map (fun j => T (mask j))).prod).rank)).sum ≤
    (p.map (fun i => (correction false i - correction true i).rank +
      (2*n+1) * (k * (3 * 2^k) * loss i))).sum := by
  intro word p
  constructor
  · intro i a ha j hj
    unfold word at hj
    rw [hfreq i a ha] at hj
    exact (hq i a ha j hj).2
  let data : Bool × L → Matrix X X ℂ := fun q =>
    if q.1 then T (mask q.2) else (Z (mask q.2)).map τ - E (mask q.2)
  refine le_trans ?_ (earlyN5SampleCost119 m n r d encode digitsOf hfreq data
    (fun b j => (b,j)) correction loss (fun i a ha j hj => (hq i a ha j hj).1))
  dsimp only [p]
  generalize (List.ofFn (fun j : Fin s => j.rev)) = path
  induction path with
  | nil => exact le_rfl
  | cons i path ih =>
    simp only [List.map_cons, List.sum_cons]
    refine Nat.add_le_add (Nat.add_le_add_left ?_ _) ih
    apply Finset.sum_le_sum
    intro a _
    simpa only [List.map_map, Function.comp_def, data, Bool.false_eq_true, if_false, if_true,
      word] using Q484.Tensor.wordCorrectionRank
        ((word i a).map (fun j => (data (false,j), data (true,j))))

end Q484.Compression.BoxInputs
