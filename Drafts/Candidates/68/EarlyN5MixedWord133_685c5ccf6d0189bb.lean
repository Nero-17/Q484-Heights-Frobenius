import EarlyN5MaskWord132

namespace Q484.Compression.BoxInputs
open scoped Classical
set_option maxHeartbeats 6000000

theorem earlyN5MixedWord133 {X Ξ K Shift : Type} [Fintype X] [DecidableEq X] [Field K]
    {s k : ℕ} (m n R : ℕ) (hR : 0 < R) (r : Fin s → ℕ) (d : Fin s → ℕ → Fin k → ℤ)
    (encode : Fin s → ((Fin k → ℤ) ⊕ Finset (Fin k)) → Ξ)
    (digitsOf : Fin s → ℤ → List Ξ)
    (hfreq : ∀ i, ∀ a ∈ Finset.range (2*n+1),
      digitsOf i ((2 : ℤ)^(r i) * Q484.Smooth.kernelFreq n a) =
        (Q484.Smooth.digitLetters m (d i a)).map (encode i))
    (τ : K →+* ℂ) (Z : Ξ → Matrix X X K) (T : Ξ → Matrix X X ℂ)
    (letter : Ξ → Shift ⊕ Finset (Fin k)) (admissible : Ξ → Prop)
    (tol : ℝ) (htol : 0 ≤ tol) (correction : Bool → Fin s → Matrix X X ℂ)
    (ha : ∀ i, ∀ a ∈ Finset.range (2*n+1),
      ∀ l ∈ (Q484.Smooth.digitLetters m (d i a)).map (encode i), admissible l)
    (hs : ∀ l, admissible l → ∀ f, letter l = .inl f →
      2 * R^3 * ((Z l).map τ - T l).rank ≤ Fintype.card X)
    (hm : ∀ l, admissible l → ∀ b, letter l = .inr b →
      ∃ E : Matrix X X ℂ, ((Z l).map τ - E - T l).rank ≤ Fintype.card X / R^3 ∧
        ∀ x y, ‖E x y‖ ≤ tol) :
    ∃ E : Ξ → Matrix X X ℂ,
      (∀ l, admissible l → ∀ f, letter l = .inl f → E l = 0) ∧
      let word := fun (i : Fin s) (a : ℕ) => digitsOf i ((2 : ℤ)^(r i) * Q484.Smooth.kernelFreq n a)
      let p := List.ofFn (fun j : Fin s => j.rev)
      (∀ i, ∀ a ∈ Finset.range (2*n+1), ∀ l ∈ word i a, ∀ x y, ‖E l x y‖ ≤ tol) ∧
      (∀ i a, word i a = [] →
        (((word i a).map (fun l => (Z l).map τ - E l)).prod -
          ((word i a).map T).prod).rank = 0) ∧
      (p.map (fun i => (correction false i - correction true i).rank +
        ∑ a ∈ Finset.range (2*n+1),
          (((word i a).map (fun l => (Z l).map τ - E l)).prod -
            ((word i a).map T).prod).rank)).sum ≤
      (p.map (fun i => (correction false i - correction true i).rank +
        (2*n+1) * (k * (3 * 2^k) * (Fintype.card X / R^3)))).sum := by
  classical
  have localE : ∀ l, ∃ E : Matrix X X ℂ, admissible l →
      (∀ f, letter l = .inl f → E = 0) ∧
      ((Z l).map τ - E - T l).rank ≤ Fintype.card X / R^3 ∧ ∀ x y, ‖E x y‖ ≤ tol := by
    intro l
    by_cases hl : admissible l
    · cases he : letter l with
      | inl f =>
        refine ⟨0, fun _ => ⟨fun _ _ => rfl, ?_, by intro x y; simpa using htol⟩⟩
        rw [sub_zero]
        apply (Nat.le_div_iff_mul_le (pow_pos hR 3)).mpr
        rw [Nat.mul_comm]
        exact (Nat.mul_le_mul_right _ (by omega : R^3 ≤ 2 * R^3)).trans (hs l hl f he)
      | inr b =>
        obtain ⟨E,hr,ht⟩ := hm l hl b he
        exact ⟨E, fun _ => ⟨by simp [he],hr,ht⟩⟩
    · exact ⟨0, fun h => (hl h).elim⟩
  choose E hE using localE
  obtain ⟨ht,hcost⟩ := earlyN5MaskWord132 m n r d encode digitsOf hfreq τ Z id E T tol
    correction (fun _ => Fintype.card X / R^3)
    (fun i a h l hl => (hE l (ha i a h l hl)).2)
  refine ⟨E, fun l hl => (hE l hl).1, ?_⟩
  intro word p
  refine ⟨ht, ?_, hcost⟩
  intro i a h
  simp [h]

end Q484.Compression.BoxInputs
