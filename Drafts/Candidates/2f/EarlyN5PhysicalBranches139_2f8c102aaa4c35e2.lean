import Q484.Corners.BoxExact
import Q484.Corners.JointPerturb
import Q484.Smooth.LetterWitness

noncomputable section
namespace Q484.Corners
open Q484.Compression Q484.Smooth
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1200000

theorem earlyN5PhysicalBranches139 {P W I T Y X Ξ K H : Type} [DecidableEq P] [DecidableEq T]
    [DecidableEq Y] [Fintype T] [Fintype Y] [Fintype W] [Fintype I] [Fintype X]
    [Field K] {k k₁ m s : ℕ} (τ : K →+* ℂ) (Z : Ξ → Matrix X X K)
    (letter : Ξ → (Fin k → ℤ) ⊕ Finset (Fin k))
    (encode : Fin s → ((Fin k₁ → ℤ) ⊕ Finset (Fin k₁)) → Ξ)
    (mat : Ξ → Matrix (W × I) (W × I) ℂ)
    (V : Matrix X (T × Y × W × I) ℂ) (A : Matrix (T × Y × W × I) X ℂ)
    (installed : Ξ → Matrix X X ℂ) (admissible : Ξ → Prop) (R : ℕ) (hR : 2 ≤ R)
    (tol B : ℝ) (htol : 0 ≤ tol)
    (M : Ξ → H → Matrix (T × Y × W × I) (T × Y × W × I) ℂ) (h₀ target : H)
    (henc : ∀ t l, boundedLetter m l → admissible (encode t l))
    (hb : ∀ j, admissible j → ∀ x y, ‖installed j x y‖ ≤ B)
    (left : ∀ j, admissible j → ∀ f, letter j = Sum.inl f →
      ∃ L E₀ : Matrix X X ℂ, (Z j).map τ - V * registerShift T
        (registerShift Y (mat j)) * A = L + E₀ ∧
      2 * R^3 * L.rank ≤ Fintype.card X ∧ ∀ x y, ‖E₀ x y‖ ≤ tol)
    (right : ∀ j, admissible j → ∀ b, letter j = Sum.inr b →
      2 * R^3 * ((Z j).map τ - V * M j target * A).rank ≤ Fintype.card X ∧
      ∀ x y, ‖(V * M j target * A - V * M j h₀ * A) x y‖ ≤ tol)
    (hs : ∀ j, Sum.map (fun _ => boxRegister P (mat j)) id (letter j) =
      Sum.inl (boxRegister P (mat j)) →
      installed j = V * registerShift T (registerShift Y (mat j)) * A)
    (hr : ∀ j b, Sum.map (fun _ => boxRegister P (mat j)) id (letter j) = Sum.inr b →
      R^18 * (V * M j h₀ * A - installed j).rank ≤ Fintype.card X) :
    ∀ i l, boundedLetter m l → let j := encode i l
      ∃ L E : Matrix X X ℂ, (Z j).map τ = installed j + L + E ∧
      L.rank ≤ Fintype.card X / R^3 ∧ (∀ x y, ‖installed j x y‖ ≤ B) ∧
      ∀ x y, ‖E x y‖ ≤ tol + tol := by
  intro i l hl j
  have ha : admissible j := henc i l hl
  have hp : 0 < R := by omega
  have hpow : 2 * R^3 ≤ R^18 := by
    calc
      _ ≤ R * R^3 := Nat.mul_le_mul_right _ hR
      _ = R^4 := by ring
      _ ≤ R^18 := Nat.pow_le_pow_right hp (by decide)
  cases h : letter j with
  | inl f =>
    obtain ⟨L,E,he,hd,ht⟩ := left j ha f h
    have eq := hs j (by rw [h] <;> rfl)
    rw [← eq] at he
    refine ⟨L,E,by rw [add_assoc, ← he] <;> abel,
      (Nat.le_div_iff_mul_le (pow_pos hp 3)).mpr ?_, hb j ha,
      fun x y => (ht x y).trans (le_add_of_nonneg_right htol)⟩
    rw [Nat.mul_assoc] at hd
    rw [Nat.mul_comm]
    omega
  | inr b =>
    obtain ⟨hd,ht⟩ := right j ha b h
    have hc := hr j b (by rw [h] <;> rfl)
    refine ⟨((Z j).map τ - V * M j target * A) + (V * M j h₀ * A - installed j),
      V * M j target * A - V * M j h₀ * A, by abel,
      (Nat.le_div_iff_mul_le (pow_pos hp 3)).mpr ?_, hb j ha,
      fun x y => (ht x y).trans (le_add_of_nonneg_right htol)⟩
    have hc' := (Nat.mul_le_mul_right (V * M j h₀ * A - installed j).rank hpow).trans hc
    apply le_trans (Nat.mul_le_mul_right _ (Q484.Tensor.rankSumBound _ _))
    rw [Nat.mul_comm, Nat.mul_add]
    rw [Nat.mul_assoc] at hd hc'
    omega

end Q484.Corners
