import U5JetProperCardJoin
import U5CardLogJoin

namespace Q484.Sampling
open Filter Asymptotics Finset
open scoped Classical
noncomputable section

def U5ActualBasis (d k m : ℕ) : Type :=
  let X := Real.logb 2 m
  let R := (2 : ℝ) ^ (Real.logb 2 X ^ 2)
  let L := ⌈X ^ 3⌉₊
  let p := (univ.filter (fun f : Fin k → Option (Fin L × Fin d) => ∃ i, f i = none)).card
  (Fin (k * L) → ((Fin d → ZMod (m ^ k)) ×
    {a : Fin d → ℕ // (∑ i, a i) < ⌈(m : ℝ) * R ^ 40⌉₊})) ×
    ((Fin p → ZMod (m ^ k)) × {a : Fin p → ℕ // (∑ i, a i) < ⌈(m : ℝ) * R ^ 20⌉₊})

theorem u5ActualBasisCard (d k m : ℕ) (hk : 2 ≤ k) (hm : 0 < m) :
    Nat.card (U5ActualBasis d k m) = u5CardH0 d k m := by
  let X := Real.logb 2 m
  let R := (2 : ℝ) ^ (Real.logb 2 X ^ 2)
  have hR : 0 < R := Real.rpow_pos_of_pos (by norm_num) _
  have hj (n : ℕ) : 1 ≤ ⌈(m : ℝ) * R ^ n⌉₊ :=
    Nat.ceil_pos.mpr (mul_pos (by exact_mod_cast hm) (pow_pos hR _))
  exact (u5JetProperCardJoin k d ⌈X ^ 3⌉₊ (m ^ k) _ _ _ hk (pow_pos hm _)
    (hj 40) (hj 20) ⊤ rfl).2.2.1

theorem u5ActualBasisLog (d k : ℕ) (hk : 2 ≤ k) :
    (fun m : ℕ => Real.logb 2 (Nat.card (U5ActualBasis d k m))) =O[atTop]
      (fun m : ℕ => ((⌈Real.logb 2 m ^ 3⌉₊ : ℕ) : ℝ) ^ (k - 1) * Real.logb 2 m) := by
  refine (u5CardLogJoin d k hk).congr' ?_ (Filter.EventuallyEq.refl _ _)
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with m hm
  simp only [u5ActualBasisCard d k m hk hm]

def U5ActualState (d k m : ℕ) (S₀ : AddSubgroup (Fin (d ^ k) → ZMod (m ^ k))) : Type :=
  U5ActualBasis d k m × ((Fin k → Fin ⌈Real.logb 2 m ^ 3⌉₊) → (↥S₀ × Fin m))

theorem u5ActualStateCard (d k m : ℕ) (hk : 2 ≤ k) (hm : 0 < m)
    (S₀ : AddSubgroup (Fin (d ^ k) → ZMod (m ^ k))) (hS : S₀.index = m) :
    Nat.card (U5ActualState d k m S₀) =
      u5CardH0 d k m * (m ^ k) ^ (d ^ k * ⌈Real.logb 2 m ^ 3⌉₊ ^ k) := by
  unfold U5ActualState
  rw [Nat.card_prod, u5ActualBasisCard d k m hk hm,
    (Q484.Shift.u5FullLabelCard (m ^ k) d k ⌈Real.logb 2 m ^ 3⌉₊ m (pow_pos hm _) S₀ hS).2]

private theorem u5FunctionDimension (K : Type*) [Field K] (ι : Type)
    {n : ℕ} (hc : Nat.card ι = n) (hn : 0 < n) :
    Module.finrank K (ι → K) = n := by
  letI : Finite ι := (Nat.card_pos_iff.mp (hc.symm ▸ hn : 0 < Nat.card ι)).2
  letI := Fintype.ofFinite ι
  rw [Module.finrank_pi, ← Nat.card_eq_fintype_card, hc]

private theorem u5CardH0Positive (d k m : ℕ) (hm : 0 < m) : 0 < u5CardH0 d k m := by
  unfold u5CardH0
  dsimp only
  exact Nat.mul_pos (Nat.mul_pos (pow_pos (Nat.mul_pos (pow_pos (pow_pos hm _) _)
    (Nat.choose_pos (by omega))) _) (pow_pos (pow_pos hm _) _)) (Nat.choose_pos (by omega))

theorem u5ActualBasisFinrank (K : Type*) [Field K] (d k m : ℕ) (hk : 2 ≤ k) (hm : 0 < m) :
    Module.finrank K (U5ActualBasis d k m → K) = u5CardH0 d k m :=
  u5FunctionDimension K _ (u5ActualBasisCard d k m hk hm) (u5CardH0Positive d k m hm)

theorem u5ActualStateFinrank (K : Type*) [Field K] (d k m : ℕ) (hk : 2 ≤ k) (hm : 0 < m)
    (S₀ : AddSubgroup (Fin (d ^ k) → ZMod (m ^ k))) (hS : S₀.index = m) :
    Module.finrank K (U5ActualState d k m S₀ → K) =
      u5CardH0 d k m * (m ^ k) ^ (d ^ k * ⌈Real.logb 2 m ^ 3⌉₊ ^ k) :=
  u5FunctionDimension K _ (u5ActualStateCard d k m hk hm S₀ hS)
    (Nat.mul_pos (u5CardH0Positive d k m hm) (pow_pos (pow_pos hm _) _))

#print axioms u5ActualBasisCard
#print axioms u5ActualBasisLog
#print axioms u5ActualStateCard
#print axioms u5ActualBasisFinrank
#print axioms u5ActualStateFinrank
end
end Q484.Sampling
