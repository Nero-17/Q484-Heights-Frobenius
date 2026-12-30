import EarlyN5Stations25

namespace Q484.Unnumbered20

theorem earlyN5WeightCount25 {s : ℕ} (x R : ℝ) (hx : 0 ≤ x)
    (hR : 1 ≤ R) (hscale : x^3 ≤ R) (w : Fin s → ℕ → ℂ)
    (hw : ∀ j k, k ∈ Finset.range (2*⌊x^3/2⌋₊+1) → ‖w j k‖ ≤ 1) :
    let words := Finset.range (2*⌊x^3/2⌋₊+1)
    (words.card : ℝ) ≤ 3 * R ∧
    (Fintype.card (Fin s → Option (↥words)) : ℝ) ≤ (3 * R + 1)^s ∧
    ∀ p : Fin s → Option (↥words),
      ‖(List.ofFn (fun j => (p j).elim (1 : ℂ) (fun k => w j k.val))).prod‖ ≤ 1 := by
  intro words
  have count : (words.card : ℝ) ≤ 3 * R := by
    unfold words
    rw [Finset.card_range]
    push_cast
    have hf := Nat.floor_le (show 0 ≤ x^3 / 2 by positivity)
    linarith
  refine ⟨count, ?_, ?_⟩
  · exact (earlyN5Stations25 (s := s) (W := fun _ => ℕ) (fun _ => words)
      R (fun _ _ => 1) 1 (fun _ => count) (fun _ _ _ => le_rfl)).1
  · intro p
    have aux (l : List ℂ) (h : ∀ a ∈ l, ‖a‖ ≤ 1) : ‖l.prod‖ ≤ 1 := by
      induction l with
      | nil => simp
      | cons a l ih =>
        rw [List.prod_cons]
        exact (norm_mul_le _ _).trans ((mul_le_mul (h a (by simp))
          (ih (fun b hb => h b (List.mem_cons_of_mem _ hb))) (norm_nonneg _)
          zero_le_one).trans (by simp))
    apply aux
    intro a ha
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
    cases p j with
    | none => simp
    | some k => exact hw j k.val k.property

end Q484.Unnumbered20
