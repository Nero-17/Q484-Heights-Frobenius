import N5CommonBoxProjection

namespace Q484.Tensor
noncomputable section
open scoped Classical
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

private theorem u5ProductBound {A : Type} [Monoid A] (size : A → ℝ)
    (unit : size 1 ≤ 1) (nonneg : ∀ x, 0 ≤ size x)
    (mul : ∀ x y, size (x*y) ≤ size x * size y)
    (K : ℝ) (pos : 0 ≤ K) (l : List A) (h : ∀ x ∈ l, size x ≤ K) :
    size l.prod ≤ K^l.length := by
  induction l with
  | nil => simpa using unit
  | cons x l ih =>
    rw [List.prod_cons,List.length_cons,pow_succ']
    exact (mul _ _).trans (mul_le_mul (h x (by simp))
      (ih (fun y hy => h y (by simp [hy]))) (nonneg _) pos)

theorem u5FixedSampleJoin {Node R Shift Label I X Λ Direction : Type}
    [Fintype X] [Fintype Λ] [Fintype R] [Fintype I]
    (box : R → I → Label) (chosen : R → Label)
    (M : Node → R → Shift → Matrix I I ℂ)
    (zero : ∀ t r a i j, box r i ≠ box r j → M t r a i j = 0)
    (direction : Node → Direction)
    (couple : Direction → Bool → Module.End ℂ (N5Product X Λ R I → ℂ))
    (hc : ∀ t b, ∀ x ∈ n5CommonBox X Λ box chosen,
      couple (direction t) b x ∈ n5CommonBox X Λ box chosen)
    (budget s : ℕ) (count : Fin s → ℕ) (hn : ∀ i, count i ≤ 3 * budget)
    (word : ∀ i, Fin (count i) → List (Bool ⊕ (R × Shift)))
    (weight : ∀ i, Fin (count i) → ℂ)
    (D : Fin s → Module.End ℂ (N5Product X Λ R I → ℂ))
    (size : Module.End ℂ (N5Product X Λ R I → ℂ) → ℝ)
    (unit : size 1 ≤ 1) (nonneg : ∀ x, 0 ≤ size x)
    (mul : ∀ x y, size (x*y) ≤ size x * size y)
    (K : ℝ) (pos : 0 ≤ K)
    (hsz : ∀ t r a, size (n5Lift X Λ r (M t r a)).mulVecLin ≤ K)
    (hcz : ∀ t b, size (couple (direction t) b) ≤ K) :
    let B := n5CommonBox X Λ box chosen
    let letters := fun t => Sum.elim (couple (direction t))
      (fun u : R × Shift => (n5Lift X Λ u.1 (M t u.1 u.2)).mulVecLin)
    ∀ t, ∃ term : ∀ i, Option (Fin (count i)) → (B →ₗ[ℂ] (N5Product X Λ R I → ℂ)),
      (∀ i, term i none = (D i).comp B.subtype) ∧
      (∀ i (x : B), (∑ j, term i j) x = D i (B.subtype x) +
        ∑ j, weight i j • ((word i j).map (letters t)).prod (B.subtype x)) ∧
      (∀ i j, size ((word i j).map (letters t)).prod ≤ K^(word i j).length) ∧
      Fintype.card ((i : Fin s) → Option (Fin (count i))) ≤ (3 * budget + 1)^s := by
  intro B letters t
  obtain ⟨_, _, _, _, _, term, corr, _, _, _, act, _, _, total⟩ :=
    n5CommonBoxStation X Λ box chosen (M t) (zero t) (couple (direction t))
      (hc t) budget s count hn word weight D
  refine ⟨term, corr, act, ?_, total⟩
  intro i j
  have h : ∀ x ∈ (word i j).map (letters t), size x ≤ K := by
    intro x hx
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
    cases a with
    | inl b => exact hcz t b
    | inr u => exact hsz t u.1 u.2
  simpa only [List.length_map] using u5ProductBound size unit nonneg mul K pos _ h
end
end Q484.Tensor
