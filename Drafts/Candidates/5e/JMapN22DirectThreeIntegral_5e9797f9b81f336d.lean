import JMapN22SingleOriginFiniteRow
import Q484.Local.LiftBall

namespace Q484.HeightFull
open NumberField IsDedekindDomain CategoryTheory AlgebraicGeometry Q484.Main Q484.Geometry Q484.AddSection Q484.AddGraph Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart
open scoped CategoryTheory.MonObj
set_option maxHeartbeats 2200000

theorem n22DirectThreeIntegral :
open NumberField CategoryTheory AlgebraicGeometry Q484.Main Q484.Geometry Q484.AddSection Q484.AddGraph Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.HeightFull in
open scoped CategoryTheory.MonObj in
∀ (K : Type) [Field K] [NumberField K] (A : AbelianVariety K)
  (E : VectorExtension A) (e : A.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e]
  (_ : e ≫ projection (Fin 3) K = A.variety.hom)
  (V : E.total.left.Opens) (hV : E.projection.left ⁻¹ᵁ (e ⁻¹ᵁ U K 2) ≤ V)
  (f : Fin 3 → Γ(E.total.left,V)) (A₀ : Fin 5 → K)
  (_ : Q484.HeightFull.VectorAffineModel e A₀) (D : ℕ) (_ : 0 < D),
  ∃ B k : ℕ, 0 < B ∧
  ∀ (F : Type) [Field F] [NumberField F] [Algebra K F]
    (N : ℕ) (_ : 0 < N) (Y : E.ambientPoints F) (_ : N • Y = 0),
    let y := E.project (Over.mk (fieldSpecMap K F)) Y
    ∀ hy : y.toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U K 2,
      IsIntegral ℤ (((D * N : ℕ) : F)^2 * pivotRatios e 2 y hy 0) →
      ∀ j : Fin 3, IsIntegral ℤ (((B * N^k : ℕ) : F) * ambientEval V Y.toMul (hV hy) (f j)) := by
  intro K _ _ A E e _ he V hV f A₀ model D hD
  obtain ⟨M,P,d,hM,hP,hd,row⟩ := n22SingleOriginFiniteRow K A E e he V hV f A₀ model
  obtain ⟨k,hk⟩ := exists_nat_gt (1 + 12*d)
  refine ⟨(M*P*D)^k,k,pow_pos (Nat.mul_pos (Nat.mul_pos hM hP) hD) _,?_⟩
  intro F _ _ _ N hN Y ht y hy hi j
  let X := pivotRatios e 2 y hy 0
  let Z := ambientEval V Y.toMul (hV hy) (f j)
  apply integral_of_height_one_bounds
  intro q
  let w : FinitePlace F := FinitePlace.mk q
  let L := fun b : ℕ => Real.log ((w (b : F))⁻¹)
  have pos (b : ℕ) (hb : 0 < b) : 0 < w (b : F) :=
    lt_of_le_of_ne (NonnegHomClass.apply_nonneg w _)
      (Ne.symm ((map_ne_zero w).mpr (Nat.cast_ne_zero.mpr hb.ne')))
  have small (z : F) (hz : IsIntegral ℤ z) : w z ≤ 1 := by
    rw [← FinitePlace.norm_embedding_eq]
    exact FinitePlace.norm_le_one F w.maximalIdeal (⟨z,hz⟩ : 𝓞 F)
  have natSmall (b : ℕ) : w (b : F) ≤ 1 := by
    apply small
    simpa only [map_natCast] using
      (isIntegral_algebraMap (R := ℤ) (A := F) (x := (b : ℤ)))
  have nonneg (b : ℕ) (hb : 0 < b) : 0 ≤ L b :=
    Real.log_nonneg (one_le_inv₀ (pos b hb) |>.mpr (natSmall b))
  have add (b c : ℕ) (hb : 0 < b) (hc : 0 < c) : L (b*c) = L b + L c := by
    simp only [L, Nat.cast_mul, map_mul, Real.log_inv,
      Real.log_mul (pos b hb).ne' (pos c hc).ne', neg_add]
  have power (b : ℕ) : L (b^k) = (k : ℝ) * L b := by
    simp only [L, Nat.cast_pow, map_pow, ← inv_pow, Real.log_pow]
  have hDN := Nat.mul_pos hD hN
  have hX : Real.log (max 1 (w X)) / 2 ≤ L D + L N := by
    have hsmall := small (((D*N : ℕ) : F)^2 * X) hi
    rw [map_mul, map_pow] at hsmall
    have hb : max 1 (w X) ≤ (w ((D*N : ℕ) : F))⁻¹ ^ 2 := by
      apply max_le
      · exact one_le_pow₀ ((one_le_inv₀ (pos _ hDN)).mpr (natSmall _))
      · rw [inv_pow, ← one_div, le_div_iff₀ (pow_pos (pos _ hDN) 2), mul_comm]
        exact hsmall
    have hlog := Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) hb
    rw [Real.log_pow, Nat.cast_ofNat] at hlog
    rw [← add D N hD hN]
    dsimp only [L]
    linarith
  have hrow : Real.log (max 1 (w Z)) ≤
      ((1+d)*L M + 2*d*L P) + (6*d)*(L N + Real.log (max 1 (w X))/2) :=
    row F Y N hN ht hy w j
  have hMP := Nat.mul_pos hM hP
  have hMPD := Nat.mul_pos hMP hD
  have htotal := Nat.mul_pos (pow_pos hMPD k) (pow_pos hN k)
  have hlog : Real.log (max 1 (w Z)) ≤ L ((M*P*D)^k*N^k) := by
    rw [add _ _ (pow_pos hMPD k) (pow_pos hN k), power, power,
      add _ _ hMP hD, add M P hM hP]
    have h₁ := mul_le_mul_of_nonneg_right (show 1+d ≤ (k:ℝ) by linarith) (nonneg M hM)
    have h₂ := mul_le_mul_of_nonneg_right (show 2*d ≤ (k:ℝ) by linarith) (nonneg P hP)
    have h₃ := mul_le_mul_of_nonneg_right (show 6*d ≤ (k:ℝ) by linarith) (nonneg D hD)
    have h₄ := mul_le_mul_of_nonneg_right (show 12*d ≤ (k:ℝ) by linarith) (nonneg N hN)
    have h₅ := mul_le_mul_of_nonneg_left hX (show 0 ≤ 6*d by positivity)
    linarith only [hrow,h₁,h₂,h₃,h₄,h₅]
  have hz : w Z ≤ (w (((M*P*D)^k*N^k : ℕ) : F))⁻¹ := by
    refine (le_max_right 1 _).trans ?_
    exact (Real.log_le_log_iff (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
      (inv_pos.mpr (pos _ htotal))).mp hlog
  have hfinal : w ((((M*P*D)^k*N^k : ℕ) : F) * Z) ≤ 1 := by
    rw [map_mul, mul_comm]
    rwa [← one_div, le_div_iff₀ (pos _ htotal)] at hz
  dsimp only [w] at hfinal
  rw [FinitePlace.mk_apply, FinitePlace.norm_embedding'] at hfinal
  exact (WithZeroMulInt.toNNReal_le_one_iff
    (HeightOneSpectrum.one_lt_absNorm_nnreal q)).mp (by exact_mod_cast hfinal)

end Q484.HeightFull
