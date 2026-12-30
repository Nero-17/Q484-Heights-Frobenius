import C19PaperScale
import Q484.Local.GreedySize
import Q484.Local.GroupedExceptions

namespace Q484.Main
open Q484.Scales Q484.Local Finset
open scoped Classical

theorem c19BlockSquare {m : ℕ} {A₀ : ℝ} (hA : 40 < A₀) (hR : 4 ≤ smoothR m) :
    ⌈smoothR m ^ (A₀ + 2)⌉₊ ^ 2 ≤ c19PaperL A₀ m := by
  have hr := smoothR_pos m
  have h1 : 1 ≤ smoothR m ^ (A₀ + 2) :=
    Real.one_le_rpow (by linarith) (by linarith)
  have hu : (⌈smoothR m ^ (A₀ + 2)⌉₊ : ℝ) ≤ 2 * smoothR m ^ (A₀ + 2) := by
    have := Nat.ceil_lt_add_one (show 0 ≤ smoothR m ^ (A₀ + 2) by positivity)
    linarith
  apply (Nat.cast_le (α := ℝ)).mp
  rw [Nat.cast_pow]
  refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hu 2).trans ?_
  calc
    _ = 4 * (smoothR m ^ (A₀ + 2) * smoothR m ^ (A₀ + 2)) := by ring
    _ ≤ smoothR m * (smoothR m ^ (A₀ + 2) * smoothR m ^ (A₀ + 2)) :=
      mul_le_mul_of_nonneg_right hR (by positivity)
    _ = smoothR m ^ (2 * A₀ + 5) := by
      rw [← Real.rpow_add hr, show 2 * A₀ + 5 = 1 + (A₀ + 2 + (A₀ + 2)) by ring,
        Real.rpow_add hr 1, Real.rpow_one]
    _ ≤ (c19PaperL A₀ m : ℝ) := Nat.le_ceil _

/-- One permutation for every family of tests. A test may simultaneously
bound all coefficients and all symbols on its row. -/
theorem c19BlockScale {I : Type*} [AddCommGroup I] [Fintype I] [DecidableEq I]
    {m : ℕ} {A₀ : ℝ} (hA : 40 < A₀) (hR : 4 ≤ smoothR m)
    (S : Finset I) (hS : S.card = c19PaperL A₀ m) :
    let d := ⌈smoothR m ^ (A₀ + 2)⌉₊
    ∃ (R : Finset I) (blocks : Finset (Finset I))
      (idx : I ≃ Σ g : ↥blocks ⊕ ↥R, Fin (greedyWidth R blocks g)),
      d ^ 2 ≤ S.card ∧
      R.card * d < Fintype.card I ∧
      (R.card : ℝ) / Fintype.card I ≤ smoothR m ^ (-A₀ - 2) ∧
      (blocks.card + R.card) * d ≤ 2 * Fintype.card I ∧
      (∀ B : ↥blocks, S.card ≤ B.val.card * d ∧
        smoothR m ^ (A₀ + 2) ≤ (B.val.card : ℝ) ∧ B.val.card ≤ c19PaperL A₀ m) ∧
      (∀ g, greedyWidth R blocks g ≤ S.card) ∧
      (∀ g, ∃ (x : I) (emb : Fin (greedyWidth R blocks g) ↪ ↥S),
        ∀ i, x + (emb i).val = idx.symm ⟨g,i⟩) ∧
      ∀ (L : Type) (good : L → I → Prop) (c : ℕ),
        (∀ l x, (S.filter fun y => ¬ good l (x + y)).card ≤ c) →
        ∃ bad : ∀ g, L → Finset (Fin (greedyWidth R blocks g)),
          (∀ g l, (bad g l).card ≤ c) ∧
          ∀ g l i, i ∉ bad g l → good l (idx.symm ⟨g,i⟩) := by
  intro d
  have hr := smoothR_pos m
  have hp : 0 < smoothR m ^ (A₀ + 2) := Real.rpow_pos_of_pos hr _
  have hd : 0 < d := Nat.ceil_pos.mpr hp
  have hs : d ^ 2 ≤ S.card := hS.symm ▸ c19BlockSquare hA hR
  have hn : S.Nonempty := card_pos.mp ((pow_pos hd 2).trans_le hs)
  obtain ⟨R, blocks, idx, hrem, hl, hmax, repr⟩ := greedyIndexAll S hn d
  refine ⟨R, blocks, idx, hs, hrem, ?_, greedy_size R blocks idx S.card d hs hrem hl,
    ?_, hmax, repr, fun L good c hc => groupedExceptions S idx repr good c hc⟩
  · have hI : (0 : ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
    rw [show -A₀ - 2 = -(A₀ + 2) by ring, Real.rpow_neg hr.le, ← one_div]
    apply (div_le_div_iff₀ hI hp).mpr
    rw [one_mul]
    exact (mul_le_mul_of_nonneg_left (Nat.le_ceil _) (Nat.cast_nonneg R.card)).trans
      (by exact_mod_cast hrem.le)
  · intro B
    have hbd : d ≤ B.val.card := by
      apply Nat.le_of_mul_le_mul_right _ hd
      rw [← sq]
      exact hs.trans (hl B)
    exact ⟨hl B, (Nat.le_ceil _).trans (Nat.cast_le.mpr hbd),
      (hmax (.inl B)).trans hS.le⟩

#print axioms c19BlockSquare
#print axioms c19BlockScale
end Q484.Main
