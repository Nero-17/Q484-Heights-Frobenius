import EarlyN5FiniteLeg110

namespace Q484.Compression.BoxInputs
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem earlyN5SampleCost119 {X L Ξ : Type} [Fintype X] [DecidableEq X]
    {s k : ℕ} (m n : ℕ) (r : Fin s → ℕ) (d : Fin s → ℕ → Fin k → ℤ)
    (encode : Fin s → ((Fin k → ℤ) ⊕ Finset (Fin k)) → L)
    (digitsOf : Fin s → ℤ → List L)
    (hfreq : ∀ i, ∀ a ∈ Finset.range (2*n+1),
      digitsOf i ((2 : ℤ)^(r i) * Q484.Smooth.kernelFreq n a) =
        (Q484.Smooth.digitLetters m (d i a)).map (encode i))
    (data : Ξ → Matrix X X ℂ) (code : Bool → L → Ξ)
    (correction : Bool → Fin s → Matrix X X ℂ) (loss : Fin s → ℕ)
    (hl : ∀ i, ∀ a ∈ Finset.range (2*n+1),
      ∀ j ∈ (Q484.Smooth.digitLetters m (d i a)).map (encode i),
        (data (code false j) - data (code true j)).rank ≤ loss i) :
    let terms := fun _ : Fin s => Finset.range (2*n+1)
    let word := fun (i : Fin s) (a : ℕ) => digitsOf i ((2 : ℤ)^(r i) * Q484.Smooth.kernelFreq n a)
    let p := List.ofFn (fun j : Fin s => j.rev)
    let cost := fun i => (correction false i - correction true i).rank +
      ∑ a ∈ terms i, ((word i a).map (fun j =>
        (data (code false j) - data (code true j)).rank)).sum
    (p.map cost).sum ≤ (p.map (fun i => (correction false i - correction true i).rank +
      (2*n+1) * (k * (3 * 2^k) * loss i))).sum := by
  intro terms word p cost
  let charge := fun j => (data (code false j) - data (code true j)).rank
  have one (i : Fin s) (v : List L) (hv : ∀ j ∈ v, charge j ≤ loss i) :
      (v.map charge).sum ≤ v.length * loss i := by
    induction v with
    | nil => simp
    | cons j v ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
      rw [Nat.add_comm (v.length * loss i)]
      exact Nat.add_le_add (hv j (List.mem_cons_self ..))
        (ih (fun l h => hv l (List.mem_cons_of_mem _ h)))
  have station (i : Fin s) : cost i ≤ (correction false i - correction true i).rank +
      (2*n+1) * (k * (3 * 2^k) * loss i) := by
    apply Nat.add_le_add_left
    calc
      _ ≤ ∑ _a ∈ terms i, k * (3 * 2^k) * loss i := by
        apply Finset.sum_le_sum
        intro a ha
        have h := one i ((Q484.Smooth.digitLetters m (d i a)).map (encode i)) (hl i a ha)
        rw [List.length_map, Q484.Smooth.digitLetters_length] at h
        unfold word
        rw [hfreq i a ha]
        exact h
      _ = _ := by simp [terms]
  suffices ∀ v : List (Fin s), (v.map cost).sum ≤
      (v.map (fun i => (correction false i - correction true i).rank +
        (2*n+1) * (k * (3 * 2^k) * loss i))).sum from this p
  intro v
  induction v with
  | nil => exact le_rfl
  | cons i v ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (station i) ih

end Q484.Compression.BoxInputs
