import Q484Recovery104ImageRound
import Q484Recovery104PadZeroStation

namespace Q484.Tensor
open Q484.Smooth
open scoped NumberField
set_option maxHeartbeats 3000000

theorem recovery104ZeroWord {X K U : Type} [Fintype X] [DecidableEq X]
    [Field K] [NumberField K] {s : ℕ}
    (σ : K →+* ℂ) (ii : K) (hi : σ ii = Complex.I)
    (n bits : ℕ) (w : (Fin s × Bool) → ℕ → ℂ)
    (correction : (Fin s × Bool) → Matrix X X ℂ)
    (bound : ℝ) (hc : ∀ i x y, ‖correction i x y‖ ≤ bound) :
    let D := Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 K)}
    let e := 2 / (2 : ℝ)^bits
    let terms := Finset.range (2*n+1)
    ∃ (v : (Fin s × Bool) → ℕ → K)
      (A : ∀ i, Matrix X (Fin (correction i).rank) K)
      (B : ∀ i, Matrix (Fin (correction i).rank) X K),
      (∀ i a, a ∈ terms → IdealClears D (v i a)) ∧
      (∀ i x j, IdealClears D (A i x j)) ∧
      (∀ i j x, IdealClears D (B i j x)) ∧
      (∀ i a, ‖w i a - σ (v i a)‖ ≤ e) ∧
      (∀ i (τ : K →+* ℂ), ((A i * B i).map τ).rank ≤ (correction i).rank) ∧
      ∀ i, (correction i).rank = 0 → ∀ ρ : ℕ,
        ∃ (left : Matrix X (Fin ρ) K) (right : Matrix (Fin ρ) X K),
          (∀ x j, IdealClears D (left x j)) ∧
          (∀ j x, IdealClears D (right j x)) ∧
          (∀ τ : K →+* ℂ, left.map τ * right.map τ = (A i * B i).map τ ∧
            left.map τ * right.map τ = 0) ∧
          ∀ (letters : ℕ → List U) (T : U → Matrix X X K) (E : ℕ → Matrix X X K) x y,
            ‖(∑ a ∈ terms, w i a * (((letters a).map (fun j => (T j).map σ)).prod *
              (E a).map σ) x y) -
              σ (∑ a ∈ terms, v i a * (((letters a).map T).prod * E a) x y)‖ ≤
              ∑ a ∈ terms, e * ‖(((letters a).map (fun j => (T j).map σ)).prod *
                (E a).map σ) x y‖ := by
  intro D e terms
  obtain ⟨basis, _, recover, v, A, B, hv, ha, hb, hw, _, _, hr, hWord⟩ :=
    recovery104ImageRound (U := U) σ ii hi bits (fun _ => terms) w correction bound hc
  refine ⟨v, A, B, hv, ha, hb, hw, hr, ?_⟩
  intro i hz ρ
  obtain ⟨left, right, _, hl, hright, hmap⟩ :=
    recovery104PadZeroStation correction v A B n bits hv ha hb i ρ (hz.le.trans (Nat.zero_le ρ))
  refine ⟨left, right, hl, hright, ?_, ?_⟩
  · intro τ
    exact ⟨(hmap τ).2.2.1, ((hmap τ).2.2.2 hz).2.1⟩
  intro letters T E x y
  have hab := ((hmap σ).2.2.2 hz).1
  have hcor : correction i = 0 := by
    letI : IsEmpty (Fin (correction i).rank) :=
      ⟨fun j => Nat.not_lt_zero j.val (j.isLt.trans_le hz.le)⟩
    exact (recover i).symm.trans (by
      ext a b
      simp only [Matrix.mul_apply, Finset.sum_empty, Matrix.zero_apply, Finset.univ_eq_empty])
  have hword := hWord i letters T E x y
  rw [hab, hcor, Fintype.card_fin, Matrix.rank_zero] at hword
  simpa only [weightedWords, Matrix.of_apply, Matrix.zero_apply, zero_add, Nat.cast_zero,
    zero_mul, e] using hword

end Q484.Tensor
