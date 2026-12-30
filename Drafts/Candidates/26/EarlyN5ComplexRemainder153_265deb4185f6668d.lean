import EarlyN5SupportedFrob84
import EarlyN5RectEndpoints88
namespace Q484.Smooth
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

theorem earlyN5ComplexRemainder153 {K I E Ξ : Type} [Field K] [Fintype I] [DecidableEq I]
    [Fintype E] [DecidableEq E] {m k b s : ℕ} (σ : K →+* ℂ) (x : ℝ)
    (encode : Fin (b*s) × Bool → ((Fin k → ℤ) ⊕ Finset (Fin k)) → Ξ)
    (digits : Fin (b*s) × Bool → ℤ → List Ξ) (Z : Ξ → Matrix I I K)
    (err : Ξ → Matrix I I ℂ)
    (v : Fin (b*s) × Bool → ℕ → ℂ) (C : Fin (b*s) × Bool → Matrix I I K)
    (out : Matrix E I K) (input : Matrix I E K)
    (M B tol H : ℝ) (hm : 1 ≤ M) (hb : 0 ≤ B) (ht : 0 ≤ tol) (hh : 0 ≤ H)
    (cap : (Fintype.card I : ℝ) * (B + (tol + tol)) ≤ M)
    (hz : ∀ t l, boundedLetter m l → ∀ i j, ‖σ (Z (encode t l) i j)‖ ≤ B)
    (he : ∀ t l, boundedLetter m l → ∀ i j, ‖err (encode t l) i j‖ ≤ tol + tol)
    (hrep : ∀ t u, |u| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊ → ∃ v : Fin k → ℤ,
      (∀ p q, (digitFactor m (v p) p q).natAbs ≤ m) ∧
      u = (∑ p, ∏ q, digitFactor m (v p) p q) ∧
      digits t u = (digitLetters m v).map (encode t))
    (hc : ∀ t, ‖(C t).map σ‖ ≤ M)
    (hw : ∀ t a, a ∈ waveIndices x → ‖v t a‖ ≤ 2)
    (ho : ∀ i j, ‖σ (out i j)‖ ≤ H) (hi : ∀ i j, ‖σ (input i j)‖ ≤ H) :
    let n := ⌊x^3/2⌋₊
    let length := max 1 (k*(3*2^k))
    let letters := fun (c : Bool) j => if c then (Z j).map σ - err j else (Z j).map σ
    let A := fun c (t : Fin (b*s) × Bool) => ∑ a ∈ waveIndices x,
      v t a • ((digits t ((2 : ℤ)^(waveBit t) * kernelFreq n a)).map (letters c)).prod
    let correction := fun t => (C t).map σ
    Real.sqrt (∑ a, ‖sliceK (A false + correction) word (out.map σ) (input.map σ) a -
      sliceK (A true + correction) word (out.map σ) (input.map σ) a‖ ^ 2) ≤
      Real.sqrt (↑(2^(b*s) * (Fintype.card E * Fintype.card E) : ℕ) : ℝ) *
        ((↑((2*n+1+1)^(b*s) : ℕ) : ℝ) * ((Fintype.card E : ℝ) * Fintype.card I * H^2 *
          ((((b*s : ℕ) : ℝ)*(2*M^length)^(b*s)*(2*((length : ℝ)*M^length*Fintype.card I)))*(tol+tol)))) := by
  intro n length letters A correction
  have sq (D : Matrix I I ℂ) (u : ℝ) (hu : 0 ≤ u) (h : ∀ i j, ‖D i j‖ ≤ u) :
      ‖D‖ ≤ (Fintype.card I : ℝ) * u := by
    refine (Q484.Compression.earlyN5RectEntry88 D u hu h).trans_eq ?_
    rw [← mul_assoc, ← pow_two, Real.sq_sqrt (by positivity)]
  have idmap {U V : Type} (D : Matrix U V ℂ) : D.map (RingHom.id ℂ) = D := by
    ext i j : 1
    rfl
  have hu : ∀ c t l, boundedLetter m l →
      ‖(letters c (encode t l)).map (RingHom.id ℂ)‖ ≤ M := by
    intro c t l h
    rw [idmap]
    refine (sq _ (B + (tol+tol)) (by positivity) ?_).trans cap
    intro i j
    cases c
    · exact (hz t l h i j).trans (le_add_of_nonneg_right (by positivity))
    · exact (norm_sub_le _ _).trans (add_le_add (hz t l h i j) (he t l h i j))
  have hd : ∀ t l, boundedLetter m l →
      ‖(letters false (encode t l)).map (RingHom.id ℂ) -
        (letters true (encode t l)).map (RingHom.id ℂ)‖ ≤ (Fintype.card I : ℝ) * (tol+tol) := by
    intro t l h
    rw [idmap, idmap]
    change ‖(Z (encode t l)).map σ - ((Z (encode t l)).map σ - err (encode t l))‖ ≤ _
    rw [sub_sub_cancel]
    exact sq _ _ (by positivity) (he t l h)
  have bound := earlyN5SupportedFrob84 (m := m) (b := b) (s := s) (RingHom.id ℂ)
    x encode digits letters v correction (out.map σ) (input.map σ) M (Fintype.card I) (tol+tol)
    hm (by positivity) (by positivity) hu hd hrep
    (fun t => by rw [idmap]; exact hc t) hw
  simp only [idmap, RingHom.id_apply] at bound
  refine bound.trans ?_
  have h₁ := Q484.Compression.earlyN5RectEntry88 (out.map σ) H hh ho
  have h₂ := Q484.Compression.earlyN5RectEntry88 (input.map σ) H hh hi
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hM : 0 ≤ M := zero_le_one.trans hm
  have finish (loss : ℝ) (hl : 0 ≤ loss) :
      ‖out.map σ‖ * loss * ‖input.map σ‖ ≤
        (Fintype.card E : ℝ) * Fintype.card I * H^2 * loss := by
    refine (mul_le_mul (mul_le_mul_of_nonneg_right h₁ hl) h₂
      (norm_nonneg _) (by positivity)).trans ?_
    apply le_of_eq
    calc
      _ = (Real.sqrt (Fintype.card E))^2 * (Real.sqrt (Fintype.card I))^2 *
          H^2 * loss := by ring
      _ = _ := by rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  exact finish _ (by positivity)

end Q484.Smooth
