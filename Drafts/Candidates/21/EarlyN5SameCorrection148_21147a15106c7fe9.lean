import EarlyN5PhysicalError138
namespace Q484.Compression.BoxInputs
open scoped Classical
set_option maxHeartbeats 6000000

theorem earlyN5SameCorrection148 {X Ξ K : Type} [Fintype X] [DecidableEq X] [Field K]
    {s k : ℕ} (m n err : ℕ) (R₀ tol B : ℝ) (r : Fin s → ℕ)
    (d : Fin s → ℕ → Fin k → ℤ)
    (hd : ∀ i, ∀ a ∈ Finset.range (2*n+1), ∀ j p, (Q484.Smooth.digitFactor m (d i a j) j p).natAbs ≤ m)
    (encode : Fin s → ((Fin k → ℤ) ⊕ Finset (Fin k)) → Ξ)
    (digitsOf : Fin s → ℤ → List Ξ)
    (hfreq : ∀ i, ∀ a ∈ Finset.range (2*n+1),
      digitsOf i ((2 : ℤ)^(r i) * Q484.Smooth.kernelFreq n a) =
        (Q484.Smooth.digitLetters m (d i a)).map (encode i))
    (τ : K →+* ℂ) (Z : Ξ → Matrix X X K) (T : Ξ → Matrix X X ℂ)
    (corr : Fin s × Bool → Matrix X X K) (z : Fin s → Bool)
    (physical : ∀ i l, Q484.Smooth.boundedLetter m l → let j := encode i l
      ∃ L E : Matrix X X ℂ, (Z j).map τ = T j + L + E ∧
      L.rank ≤ err ∧ (∀ x y, ‖T j x y‖ ≤ B) ∧ ∀ x y, ‖E x y‖ ≤ tol + tol)
    (price : (err : ℝ) * R₀^3 ≤ Fintype.card X) :
    ∃ L E : Ξ → Matrix X X ℂ,
      (∀ i l, Q484.Smooth.boundedLetter m l → let j := encode i l
        (Z j).map τ = T j + L j + E j ∧ (L j).rank ≤ err ∧
        (∀ x y, ‖T j x y‖ ≤ B) ∧ ∀ x y, ‖E j x y‖ ≤ tol + tol) ∧
      let word := fun (i : Fin s) (a : ℕ) => digitsOf i ((2 : ℤ)^(r i) * Q484.Smooth.kernelFreq n a)
      let p := List.ofFn (fun j : Fin s => j.rev)
      let w := fun i a => Q484.Smooth.bitWeight Q484.Smooth.centeredLength n a (Q484.Smooth.cosineMass n) (z i)
      (∀ i, ∀ a ∈ Finset.range (2*n+1), ∀ j ∈ word i a, ∀ x y, ‖E j x y‖ ≤ tol + tol) ∧
      ∀ R : ℕ, 0 < R → (R : ℝ) ≤ R₀ →
      ((p.map (fun i => (corr (i,z i)).map τ + ∑ a ∈ Finset.range (2*n+1),
        w i a • ((word i a).map (fun j => (Z j).map τ - E j)).prod)).prod -
        (p.map (fun i => (corr (i,z i)).map τ + ∑ a ∈ Finset.range (2*n+1),
        w i a • ((word i a).map T).prod)).prod).rank ≤
      s * ((2*n+1) * (k * (3 * 2^k) * (Fintype.card X / R^3))) := by
  obtain ⟨L,E,table,rest⟩ := earlyN5PhysicalError138 m n err R₀ tol B r d hd encode digitsOf
    hfreq τ Z T (fun _ i => (corr (i,z i)).map τ) z physical price
  refine ⟨L,E,table,?_⟩
  intro word p w
  refine ⟨rest.1,?_⟩
  intro R hR hle
  refine (rest.2 R hR hle).trans_eq ?_
  have total (q : List (Fin s)) (fee : ℕ) :
      (q.map (fun i => ((corr (i,z i)).map τ - (corr (i,z i)).map τ).rank + fee)).sum =
        q.length * fee := by
    induction q with
    | nil => simp
    | cons i q ih =>
      rw [List.map_cons, List.sum_cons, ih, List.length_cons, Nat.succ_mul]
      simp only [sub_self, Matrix.rank_zero, zero_add]
      exact Nat.add_comm _ _
  exact (total p _).trans (by simp [p])

end Q484.Compression.BoxInputs
