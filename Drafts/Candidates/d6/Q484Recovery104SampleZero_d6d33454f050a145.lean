import Q484Recovery104ZeroWidth
import Q484Recovery104ImageProjection

namespace Q484.Tensor

theorem recovery104SampleZero {X K L Ξ : Type} [Fintype X] [DecidableEq X]
    [Field K] {s : ℕ} (z : Fin s → Bool)
    (correction : (Fin s × Bool) → Matrix X X ℂ)
    (imageBasis : ∀ i, Module.Basis (Fin (correction i).rank) ℂ
      (LinearMap.range (correction i).mulVecLin))
    (orth : ∀ i, Orthonormal ℂ (fun j =>
      (WithLp.toLp 2 ((imageBasis i j).val) : EuclideanSpace ℂ X)))
    (v : (Fin s × Bool) → ℕ → K)
    (A : ∀ i, Matrix X (Fin (correction i).rank) K)
    (B : ∀ i, Matrix (Fin (correction i).rank) X K)
    (n precision : ℕ) (ι : K →+* ℂ) (bound : ℝ)
    (w : (Fin s × Bool) → ℕ → ℂ)
    (word sampled : (Fin s × Bool) → ℕ → List L)
    (code : Bool → L → Ξ) (data : Ξ → Matrix X X ℂ) :
    let terms := Finset.range (2*n+1)
    let err := 2 / (2 : ℝ)^precision
    let station := fun i => (i, z i)
    let words := fun b i a => (((word i a).map (code b)).map data).prod
    let samples := fun b i a => (((sampled i a).map (code b)).map data).prod
    (∀ i, ∀ a ∈ terms, word i a = sampled i a) →
    (∀ i b x y,
      ‖(correction (station i) + ∑ a ∈ terms, w (station i) a • words b (station i) a) x y -
       ((A (station i) * B (station i)).map ι +
          ∑ a ∈ terms, ι (v (station i) a) • words b (station i) a) x y‖ ≤
        Fintype.card (Fin (correction (station i)).rank) *
          (1 * err + err * ((Fintype.card X : ℝ) * bound + err)) +
        ∑ a ∈ terms, err * ‖words b (station i) a x y‖) →
    ∀ ρ (h : ∀ i, (correction (station i)).rank ≤ ρ) i,
      (correction (station i)).rank = 0 →
      correction (station i) = 0 ∧ A (station i) * B (station i) = 0 ∧
      (∀ τ : K →+* ℂ,
        embedCols (Fin.castLEEmb (h i)) ((A (station i)).map τ) *
          embedRows (Fin.castLEEmb (h i)) ((B (station i)).map τ) = 0) ∧
      ∀ b x y,
        ‖(∑ a ∈ terms, w (station i) a • samples b (station i) a) x y -
          (∑ a ∈ terms, ι (v (station i) a) • samples b (station i) a) x y‖ ≤
          ∑ a ∈ terms, err * ‖samples b (station i) a x y‖ := by
  intro terms err station words samples freq actual ρ h i hz
  have restore := recovery104ImageProjection (Z := Unit) (fun _ => correction (station i))
    (fun _ => imageBasis (station i)) (fun _ => orth (station i)) ()
  have hc : correction (station i) = 0 := by
    letI : IsEmpty (Fin (correction (station i)).rank) :=
      ⟨fun j => Nat.not_lt_zero j.val (j.isLt.trans_le hz.le)⟩
    exact restore.symm.trans (by
      ext x y
      simp only [Matrix.mul_apply, Finset.univ_eq_empty, Finset.sum_empty, Matrix.zero_apply])
  have zero := fun τ : K →+* ℂ =>
    recovery104ZeroWidth correction v A B (station i) hz ρ τ
  refine ⟨hc, (zero ι).1, fun τ => (zero τ).2.2.1, ?_⟩
  intro b x y
  have same (a : ℕ) (ha : a ∈ terms) : words b (station i) a = samples b (station i) a := by
    simp only [words, samples, freq (station i) a ha]
  have sums (c : ℕ → ℂ) :
      (∑ a ∈ terms, c a • words b (station i) a) =
      ∑ a ∈ terms, c a • samples b (station i) a := by
    apply Finset.sum_congr rfl
    intro a ha
    rw [same a ha]
  have costs : (∑ a ∈ terms, err * ‖words b (station i) a x y‖) =
      ∑ a ∈ terms, err * ‖samples b (station i) a x y‖ := by
    apply Finset.sum_congr rfl
    intro a ha
    rw [same a ha]
  have he := actual i b x y
  rw [(zero ι).2.1, hc, Fintype.card_fin, Matrix.rank_zero, sums (w (station i)),
    sums (fun a => ι (v (station i) a)), costs] at he
  simpa only [Nat.cast_zero, zero_mul, zero_add] using he

end Q484.Tensor
