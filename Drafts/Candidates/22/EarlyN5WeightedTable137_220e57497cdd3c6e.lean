import EarlyN5FixedError134
import EarlyN5WeightedError136
import Q484.Smooth.WordLocal

namespace Q484.Compression.BoxInputs
open scoped Classical
set_option maxHeartbeats 6000000

theorem earlyN5WeightedTable137 {X K : Type} [Fintype X] [DecidableEq X] [Field K]
    {s k : ℕ} (m n R : ℕ) (hR : 0 < R) (r : Fin s → ℕ)
    (d : Fin s → ℕ → Fin k → ℤ)
    (hd : ∀ i, ∀ a ∈ Finset.range (2*n+1), ∀ j p, (Q484.Smooth.digitFactor m (d i a j) j p).natAbs ≤ m)
    (digitsOf : Fin s → ℤ → List ((Fin k → ℤ) ⊕ Finset (Fin k)))
    (hfreq : ∀ i, ∀ a ∈ Finset.range (2*n+1),
      digitsOf i ((2 : ℤ)^(r i) * Q484.Smooth.kernelFreq n a) =
        Q484.Smooth.digitLetters m (d i a))
    (τ : K →+* ℂ) (Z : ((Fin k → ℤ) ⊕ Finset (Fin k)) → Matrix X X K)
    (T : ((Fin k → ℤ) ⊕ Finset (Fin k)) → Matrix X X ℂ)
    (E : Finset (Fin k) → Matrix X X ℂ)
    (tol : ℝ) (htol : 0 ≤ tol) (correction : Bool → Fin s → Matrix X X ℂ) (z : Fin s → Bool) :
    let error : ((Fin k → ℤ) ⊕ Finset (Fin k)) → Matrix X X ℂ := Sum.elim (fun _ => 0) E
    (∀ l, Q484.Smooth.boundedLetter m l → ∀ f, id l = .inl f →
      error l = 0 ∧ 2 * R^3 * ((Z l).map τ - T l).rank ≤ Fintype.card X) →
    (∀ l, Q484.Smooth.boundedLetter m l → ∀ b, id l = .inr b →
      ((Z l).map τ - error l - T l).rank ≤ Fintype.card X / R^3 ∧
      ∀ x y, ‖error l x y‖ ≤ tol) →
    let word := fun (i : Fin s) (a : ℕ) => digitsOf i ((2 : ℤ)^(r i) * Q484.Smooth.kernelFreq n a)
    let p := List.ofFn (fun j : Fin s => j.rev)
    let w := fun i a => Q484.Smooth.bitWeight Q484.Smooth.centeredLength n a (Q484.Smooth.cosineMass n) (z i)
    (∀ i, ∀ a ∈ Finset.range (2*n+1), ∀ l ∈ word i a, ∀ x y, ‖error l x y‖ ≤ tol) ∧
    ((p.map (fun i => correction false i + ∑ a ∈ Finset.range (2*n+1),
      w i a • ((word i a).map (fun l => (Z l).map τ - error l)).prod)).prod -
      (p.map (fun i => correction true i + ∑ a ∈ Finset.range (2*n+1),
      w i a • ((word i a).map T).prod)).prod).rank ≤
    (p.map (fun i => (correction false i - correction true i).rank +
      (2*n+1) * (k * (3 * 2^k) * (Fintype.card X / R^3)))).sum := by
  intro error hs hm word p w
  have h := earlyN5FixedError134 m n R hR r d (fun _ => id) digitsOf
    (by intro i a ha; simpa only [List.map_id] using hfreq i a ha)
    τ Z T id (Q484.Smooth.boundedLetter m) tol htol correction
    (by
      intro i a ha l hl
      rw [List.map_id] at hl
      exact Q484.Smooth.digitLetters_bounded (d i a) (hd i a ha) l hl)
    error hs hm
  exact ⟨h.1, earlyN5WeightedError136 (k := k) n R r digitsOf τ Z error T correction z h.2.2⟩

end Q484.Compression.BoxInputs
