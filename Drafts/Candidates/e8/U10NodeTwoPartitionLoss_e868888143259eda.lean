import Q484.Local.WaveShear

theorem Q484.Mixed.u10NodeTwoPartitionLoss :
open scoped Classical in
∀ {D G V F : Type} [Fintype D] [Fintype G] [Field F]
    (L : V → Type) [∀ v, Field (L v)] (σ : ∀ v, F →+* L v)
    (Z : Matrix (D × G) (D × G) F)
    (original : ∀ v, Matrix (D × G) (D × G) (L v))
    (unused₀ : Finset (D × G)) (reject : V → Finset (D × G))
    (r₀ r₁ d₀ d₁ q : ℕ) (hq : 0 < q)
    (hr₀ : r₀ * d₀ < Fintype.card G) (hr₁ : r₁ * d₁ < Fintype.card G)
    (hu : unused₀.card = r₀ * Fintype.card D)
    (hr : ∀ v, (reject v).card * q ≤ Fintype.card (D × G) + r₁ * Fintype.card D * q)
    (he : ∀ v i, i ∉ unused₀ → i ∉ reject v → ∀ j, σ v (Z i j) = original v i j),
    let bad := fun v => unused₀ ∪ reject v
    let width := min d₀ d₁
    ∀ v, (∀ i, i ∉ bad v → ∀ j, σ v (Z i j) = original v i j) ∧
      (Z.map (σ v) - original v).rank ≤ (bad v).card ∧
      (bad v).card * width * q ≤ (2*q + width) * Fintype.card (D × G) := by
  classical
  intro D G V F _ _ _ L _ σ Z original unused₀ reject r₀ r₁ d₀ d₁ q _ hr₀ hr₁ hu hr he
  intro bad width v
  have rows : ∀ i, i ∉ bad v → ∀ j, σ v (Z i j) = original v i j := by
    intro i hi
    exact he v i (fun h => hi (Finset.mem_union_left _ h))
      (fun h => hi (Finset.mem_union_right _ h))
  refine ⟨rows, ?_, ?_⟩
  · apply Matrix.rank_le_card_of_support_subset
    rw [Function.support_subset_iff']
    intro i hi
    funext j
    change σ v (Z i j) - original v i j = 0
    exact sub_eq_zero.mpr (rows i hi j)
  · have h₀ : r₀ * width ≤ Fintype.card G :=
      (Nat.mul_le_mul_left r₀ (min_le_left d₀ d₁)).trans hr₀.le
    have h₁ : r₁ * width ≤ Fintype.card G :=
      (Nat.mul_le_mul_left r₁ (min_le_right d₀ d₁)).trans hr₁.le
    calc
      (bad v).card * width * q ≤ (unused₀.card + (reject v).card) * width * q :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Finset.card_union_le _ _))
      _ = r₀ * width * Fintype.card D * q + (reject v).card * q * width := by
        rw [hu]
        ring
      _ ≤ Fintype.card G * Fintype.card D * q +
          (Fintype.card (D × G) + r₁ * Fintype.card D * q) * width :=
        Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h₀))
          (Nat.mul_le_mul_right _ (hr v))
      _ = Fintype.card G * Fintype.card D * q + Fintype.card (D × G) * width +
          r₁ * width * Fintype.card D * q := by ring
      _ ≤ Fintype.card G * Fintype.card D * q + Fintype.card (D × G) * width +
          Fintype.card G * Fintype.card D * q :=
        Nat.add_le_add le_rfl (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h₁))
      _ = (2*q + width) * Fintype.card (D × G) := by
        rw [Fintype.card_prod]
        ring
