import EarlyN5DigitTable25
import Q484.Compression.DistinguishedLift
import Q484.Compression.ProductRank

namespace Q484.Unnumbered20
open Q484.Smooth Q484.Compression

theorem earlyN5DigitRank25 {H : ℕ} {I Y : Type} [Fintype I] [Fintype Y] [DecidableEq Y]
    (e : I ≃ Fin H × Y) (m k r : ℕ) (x : ℝ) (hm : 0 < m)
    (hr : (2 : ℤ)^r * (⌊x^3/2⌋₊ : ℤ) < (m : ℤ)^k) :
    ∃ digits : ℕ → Fin k → ℤ,
      ∀ a ∈ Finset.range (2*⌊x^3/2⌋₊+1),
        (∀ j, (digits a j).natAbs < m) ∧
        (∀ j i, (digitFactor m (digits a j) j i).natAbs ≤ m) ∧
        (2 : ℤ)^r * kernelFreq ⌊x^3/2⌋₊ a =
          ∑ j, ∏ i, digitFactor m (digits a j) j i ∧
        ∀ (A B : ((Fin k → ℤ) ⊕ Finset (Fin k)) → Matrix Y Y ℂ) (b : ℕ),
          let w := digitLetters m (digits a)
          (∀ c ∈ w, (A c - B c).rank ≤ b) →
          ((w.map A).prod - (w.map B).prod).rank ≤ k * (3 * 2^k) * b ∧
          (distinguishedLift e (w.map A).prod - distinguishedLift e (w.map B).prod).rank ≤
            H * (k * (3 * 2^k) * b) := by
  obtain ⟨digits, table⟩ := earlyN5DigitTable25 m k r x hm hr
  refine ⟨digits, ?_⟩
  intro a ha
  obtain ⟨hd, hf, he, hl⟩ := table a ha
  refine ⟨hd, hf, he, ?_⟩
  intro A B b w h
  have aux (v : List ((Fin k → ℤ) ⊕ Finset (Fin k)))
      (hv : ∀ c ∈ v, (A c - B c).rank ≤ b) :
      ((v.map A).prod - (v.map B).prod).rank ≤ v.length * b := by
    induction v with
    | nil => simp
    | cons c v ih =>
      simp only [List.map_cons, List.prod_cons, List.length_cons, Nat.succ_mul]
      rw [← sub_add_sub_cancel (A c * (v.map A).prod) (A c * (v.map B).prod)
        (B c * (v.map B).prod), ← Matrix.mul_sub, ← Matrix.sub_mul]
      exact (Q484.Tensor.rankSumBound _ _).trans (Nat.add_le_add
        ((Matrix.rank_mul_le_right _ _).trans (ih (fun j hj => hv j (List.mem_cons_of_mem _ hj))))
        ((Matrix.rank_mul_le_left _ _).trans (hv c (List.mem_cons_self ..))))
  have hw := aux w h
  rw [show w.length = k * (3 * 2^k) from hl] at hw
  exact ⟨hw, (distinguishedLift_rank_sub e _ _).trans (Nat.mul_le_mul_left H hw)⟩

end Q484.Unnumbered20
