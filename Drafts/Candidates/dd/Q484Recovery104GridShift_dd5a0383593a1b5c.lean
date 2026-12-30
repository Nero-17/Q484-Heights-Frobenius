import Q484.Compression.FullBasis
import Q484.Compression.CorrectedApprox
import Q484.Compression.StationError
import Q484.Smooth.Normalize
import Q484.Smooth.Expansion

namespace Q484.Compression
open Q484.Smooth
set_option maxHeartbeats 4000000

theorem recovery104GridShift {H m N s : ℕ} [NeZero N] {Y F I L Ξ : Type}
    [Fintype I] [DecidableEq I] [Fintype Y] [Fintype F] [DecidableEq F]
    (e : I ≃ Fin H × Y) (f : (Fin m → Fin N) ↪ F)
    (A : Matrix Y F ℂ) (D : Matrix F Y ℂ) {B : ℝ}
    (hda : D * A = 1) (ha : ∀ i j, ‖A i j‖ ≤ B) (hd : ∀ i j, ‖D i j‖ ≤ B)
    (x : ℝ) (hx : 1024 ≤ x)
    (sampled : Fin (m*s) × Bool → ℕ → List L)
    (code : L → Ξ) (data : Ξ → Matrix I I ℂ)
    (removed ideal : Fin (m*s) × Bool → ℕ → L → Matrix I I ℂ)
    (M δ R ε : ℝ) (hm : 1 ≤ M) (hδ : 0 ≤ δ) (he : 0 ≤ ε)
    (hR : (Fintype.card (testGrid H m N) : ℝ)^2 * ((N:ℝ)^m * B) * 1 *
      ((N:ℝ)^m * B) + ε ≤ R) :
    let n := ⌊x^3/2⌋₊
    let terms := Finset.range (2*n+1)
    let w := fun (i : Fin (m*s) × Bool) (a : ℕ) =>
      bitWeight centeredLength n a (cosineMass n) i.2
    let intended := fun i => fullGridLeft e f A * Matrix.diagonal (gridValue N s m H x i) *
      fullGridRight e f D
    let original := fun i => ∑ a ∈ terms, w i a • (((sampled i a).map code).map data).prod
    let reduced := fun i => ∑ a ∈ terms, w i a • ((sampled i a).map (removed i a)).prod
    let target := fun i => ∑ a ∈ terms, w i a • ((sampled i a).map (ideal i a)).prod
    let correction := fun i => intended i - target i + (reduced i - original i)
    (∀ i, ∀ a ∈ terms, ∀ l u v, entryApprox M δ (removed i a l u v) (ideal i a l u v)) →
    (∀ i, ∑ a ∈ terms, ‖w i a‖ * ((Fintype.card I : ℝ)^(sampled i a).length *
      ((sampled i a).length + 1 : ℕ) * M^(sampled i a).length * δ) ≤ ε) →
    ∀ i u v, entryApprox R ε ((correction i + original i) u v) (intended i u v) := by
  intro n terms w intended original reduced target correction hletter hcost i u v
  obtain ⟨_,hl,hr⟩ := full_grid_basis e f A D hda ha hd
  have hn : 1 ≤ n := by
    apply Nat.le_floor
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1024) hx 3
    norm_num at h ⊢
    linarith
  have hg (p : testGrid H m N) : ‖gridValue N s m H x i p‖ ≤ 1 := by
    have aux (y : ℝ) (b : Bool) :
        ‖(correctedHalf centeredLength (cosineDensity n) (1/x) b y : ℂ)‖ ≤ 1 := by
      obtain ⟨ht,hb⟩ := corrected_cosine_bounds hn (one_div_nonneg.mpr (by linarith : 0 ≤ x)) y
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hb b).1]
      cases b <;> linarith [(hb false).1, (hb true).1]
    exact aux _ _
  have err (r c : I) : ‖(target i - reduced i + original i) r c - original i r c‖ ≤ ε := by
    rw [Matrix.add_apply, add_sub_cancel_right, Matrix.sub_apply]
    unfold target reduced
    rw [Matrix.sum_apply, Matrix.sum_apply, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum ?_).trans (hcost i))
    intro a ha'
    rw [Matrix.smul_apply, Matrix.smul_apply, ← smul_sub, norm_smul, norm_sub_rev]
    exact mul_le_mul_of_nonneg_left
      (rounded_word_error (removed i a) (ideal i a) M δ hm hδ (hletter i a ha')
        (sampled i a) r c) (norm_nonneg _)
  have eq : correction i + original i =
      original i + (intended i - (target i - reduced i + original i)) := by
    unfold correction
    abel
  rw [eq]
  exact corrected_entryApprox_diag _ (gridValue N s m H x i) _ _ _ hl hg
    (by norm_num) hr err he hR u v

end Q484.Compression
