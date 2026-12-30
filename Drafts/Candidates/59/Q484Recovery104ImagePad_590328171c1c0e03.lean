import Q484Recovery104ImageRound
import Q484Recovery104PadDenominator

namespace Q484.Tensor
open Q484.Smooth
open scoped NumberField
set_option maxHeartbeats 4000000

theorem recovery104ImagePad {X K U : Type} [Fintype X] [DecidableEq X]
    [Field K] [NumberField K] {s : ℕ}
    (ι : K →+* ℂ) (ii : K) (hi : ι ii = Complex.I)
    (n precision : ℕ) (w : (Fin s × Bool) → ℕ → ℂ)
    (correction : (Fin s × Bool) → Matrix X X ℂ)
    (bound : ℝ) (hc : ∀ i x y, ‖correction i x y‖ ≤ bound) :
    let D := Ideal.span {(↑((2 : ℕ)^precision) : 𝓞 K)}
    let err := 2 / (2 : ℝ)^precision
    let terms := Finset.range (2*n+1)
    ∃ basis : ∀ i, Module.Basis (Fin (correction i).rank) ℂ
        (LinearMap.range (correction i).mulVecLin),
      (∀ i, Orthonormal ℂ (fun j =>
        (WithLp.toLp 2 ((basis i j).val) : EuclideanSpace ℂ X))) ∧
      let L := fun i => Matrix.of (fun x j => (basis i j).val x)
      let R := fun i => (L i).conjTranspose * correction i
      (∀ i, L i * R i = correction i) ∧
      ∃ (v : (Fin s × Bool) → ℕ → K)
        (A : ∀ i, Matrix X (Fin (correction i).rank) K)
        (B : ∀ i, Matrix (Fin (correction i).rank) X K),
        (∀ i a, a ∈ terms → IdealClears D (v i a)) ∧
        (∀ i x j, IdealClears D (A i x j)) ∧
        (∀ i j x, IdealClears D (B i j x)) ∧
        (∀ i a, ‖w i a - ι (v i a)‖ ≤ err) ∧
        (∀ i x j, ‖L i x j - ι (A i x j)‖ ≤ err) ∧
        (∀ i j x, ‖R i j x - ι (B i j x)‖ ≤ err) ∧
        (∀ i (letters : ℕ → List U) (T : U → Matrix X X K) (E : ℕ → Matrix X X K) x y,
          ‖weightedWords terms (w i) (correction i) letters
            (fun u => (T u).map ι) (fun a => (E a).map ι) x y -
            ι (weightedWords terms (v i) (A i * B i) letters T E x y)‖ ≤
            Fintype.card (Fin (correction i).rank) * (1 * err + err * ((Fintype.card X : ℝ) * bound + err)) +
            ∑ a ∈ terms, err * ‖(((letters a).map (fun u => (T u).map ι)).prod *
              (E a).map ι) x y‖) ∧
        ∀ ρ (h : ∀ i, (correction i).rank ≤ ρ),
          ∃ (left : (Fin s × Bool) → Matrix X (Fin ρ) K)
            (right : (Fin s × Bool) → Matrix (Fin ρ) X K),
            (∀ i x j, IdealClears D (left i x j)) ∧
            (∀ i j x, IdealClears D (right i j x)) ∧
            (∀ i, left i * right i = A i * B i) ∧
            ∀ i (τ : K →+* ℂ),
              (left i).map τ = embedCols (Fin.castLEEmb (h i)) ((A i).map τ) ∧
              (right i).map τ = embedRows (Fin.castLEEmb (h i)) ((B i).map τ) ∧
              (left i).map τ * (right i).map τ = (A i * B i).map τ ∧
              ((left i).map τ * (right i).map τ).rank ≤ (correction i).rank := by
  intro D err terms
  obtain ⟨basis, orth, restore, v, A, B, hv, ha, hb, hw, hA, hB, hrank, hword⟩ :=
    recovery104ImageRound (U := U) ι ii hi precision (fun _ => terms) w correction bound hc
  refine ⟨basis, orth, ?_⟩
  intro L R
  refine ⟨restore, v, A, B, hv, ha, hb, hw, hA, hB, hword, ?_⟩
  intro ρ h
  let e := fun i => Fin.castLEEmb (h i)
  let left := fun i => (Matrix.of (fun x j =>
    ∑ t, if j = e i t then A i x t else 0) : Matrix X (Fin ρ) K)
  let right := fun i => (Matrix.of (fun j x =>
    ∑ t, if j = e i t then B i t x else 0) : Matrix (Fin ρ) X K)
  have pad (i : Fin s × Bool) :=
    recovery104PadDenominator correction v A B n precision hv ha hb i ρ (h i)
  have prod (i : Fin s × Bool) (τ : K →+* ℂ) :
      (left i).map τ * (right i).map τ = (A i * B i).map τ := by
    have hl : (left i).map τ = embedCols (e i) ((A i).map τ) := ((pad i).2.2.2 τ).1
    have hr : (right i).map τ = embedRows (e i) ((B i).map τ) := ((pad i).2.2.2 τ).2
    rw [hl, hr, embed_mul]
    ext x y
    simp only [Matrix.map_apply, Matrix.mul_apply, map_sum, map_mul]
  refine ⟨left, right, fun i => (pad i).2.1, fun i => (pad i).2.2.1, ?_, ?_⟩
  · intro i
    ext x y
    apply ι.injective
    have eq := congrArg (fun M : Matrix X X ℂ => M x y) (prod i ι)
    simpa only [Matrix.map_apply, Matrix.mul_apply, map_sum, map_mul] using eq
  · intro i τ
    exact ⟨((pad i).2.2.2 τ).1, ((pad i).2.2.2 τ).2, prod i τ,
      by rw [prod i τ]; exact hrank i τ⟩

end Q484.Tensor
