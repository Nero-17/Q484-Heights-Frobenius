import Q484Recovery104ImagePad

namespace Q484.Tensor
open scoped NumberField
set_option maxHeartbeats 4000000

theorem recovery104SamePad {X K U : Type} [Fintype X] [DecidableEq X]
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
        (∀ i a, a ∈ terms → Q484.Smooth.IdealClears D (v i a)) ∧
        (∀ i x j, Q484.Smooth.IdealClears D (A i x j)) ∧
        (∀ i j x, Q484.Smooth.IdealClears D (B i j x)) ∧
        (∀ i a, ‖w i a - ι (v i a)‖ ≤ err) ∧
        (∀ i x j, ‖L i x j - ι (A i x j)‖ ≤ err) ∧
        (∀ i j x, ‖R i j x - ι (B i j x)‖ ≤ err) ∧
        (∀ i (letters : ℕ → List U) (T : U → Matrix X X K) (E : ℕ → Matrix X X K) x y,
          ‖Q484.Tensor.weightedWords terms (w i) (correction i) letters
            (fun u => (T u).map ι) (fun a => (E a).map ι) x y -
            ι (Q484.Tensor.weightedWords terms (v i) (A i * B i) letters T E x y)‖ ≤
            Fintype.card (Fin (correction i).rank) * (1 * err + err * ((Fintype.card X : ℝ) * bound + err)) +
            ∑ a ∈ terms, err * ‖(((letters a).map (fun u => (T u).map ι)).prod *
              (E a).map ι) x y‖) ∧
        ∀ ρ (h : ∀ i, (correction i).rank ≤ ρ),
          ∃ (left : (Fin s × Bool) → Matrix X (Fin ρ) K)
            (right : (Fin s × Bool) → Matrix (Fin ρ) X K),
            (∀ i x j, Q484.Smooth.IdealClears D (left i x j)) ∧
            (∀ i j x, Q484.Smooth.IdealClears D (right i j x)) ∧
            (∀ i, left i * right i = A i * B i) ∧
            (∀ i (τ : K →+* ℂ),
              (left i).map τ = Q484.Tensor.embedCols (Fin.castLEEmb (h i)) ((A i).map τ) ∧
              (right i).map τ = Q484.Tensor.embedRows (Fin.castLEEmb (h i)) ((B i).map τ) ∧
              (left i).map τ * (right i).map τ = (A i * B i).map τ ∧
              ((left i).map τ * (right i).map τ).rank ≤ (correction i).rank ) ∧
            ∀ i, (correction i).rank = 0 →
              left i * right i = 0 ∧
              (∀ τ : K →+* ℂ, (left i).map τ * (right i).map τ = 0) ∧
              ∀ (letters : ℕ → List U) (T : U → Matrix X X K) (E : ℕ → Matrix X X K) x y,
                ‖(∑ a ∈ terms, w i a * (((letters a).map (fun j => (T j).map ι)).prod *
                  (E a).map ι) x y) -
                  ι (∑ a ∈ terms, v i a * (((letters a).map T).prod * E a) x y)‖ ≤
                  ∑ a ∈ terms, err * ‖(((letters a).map (fun j => (T j).map ι)).prod *
                    (E a).map ι) x y‖ := by
  intro D err terms
  obtain ⟨basis, orth, restore, v, A, B, hv, ha, hb, hw, hA, hB, hword, pad⟩ :=
    recovery104ImagePad (U := U) ι ii hi n precision w correction bound hc
  refine ⟨basis, orth, ?_⟩
  intro L R
  refine ⟨restore, v, A, B, hv, ha, hb, hw, hA, hB, hword, ?_⟩
  intro ρ h
  obtain ⟨left, right, hl, hr, prod, mapped⟩ := pad ρ h
  refine ⟨left, right, hl, hr, prod, mapped, ?_⟩
  intro i hz
  have empty : IsEmpty (Fin (correction i).rank) :=
    ⟨fun j => Nat.not_lt_zero j.val (j.isLt.trans_le hz.le)⟩
  letI := empty
  have hab : A i * B i = 0 := by
    ext x y
    simp only [Matrix.mul_apply, Finset.univ_eq_empty, Finset.sum_empty, Matrix.zero_apply]
  have hcor : correction i = 0 := by
    exact (restore i).symm.trans (by
      ext x y
      simp only [Matrix.mul_apply, Finset.univ_eq_empty, Finset.sum_empty, Matrix.zero_apply])
  refine ⟨(prod i).trans hab, ?_, ?_⟩
  · intro τ
    rw [(mapped i τ).2.2.1, hab]
    ext x y
    simp only [Matrix.map_apply, Matrix.zero_apply, map_zero]
  intro letters T E x y
  have hw0 := hword i letters T E x y
  rw [hab, hcor, Fintype.card_fin, Matrix.rank_zero] at hw0
  simpa only [weightedWords, Matrix.of_apply, Matrix.zero_apply, zero_add, Nat.cast_zero,
    zero_mul, err] using hw0

end Q484.Tensor
