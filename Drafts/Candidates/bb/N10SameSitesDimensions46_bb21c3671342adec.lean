import Q484.TraceFull.AsymDims
import Q484.TraceFull.AsymError
import Q484.TraceFull.AsymSample
import Q484.ExtensionsFull.Node
open Q484.TraceFull Q484.Scales Q484.ExtensionsFull Q484.Criterion Q484.Tensor Q484.Spectral Real Filter
open scoped Classical
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
theorem Q484.TraceFull.n10SameSitesDimensions46 :
    ∀ {seq deg : ℕ → ℕ} (paper : PaperScale seq deg) {k : ℕ} (hk : 0 < k)
    {a β η : ℝ} (ha : 0 < a) (hβ : 0 < β) (hη : 0 ≤ η),
    ∀ᶠ i in atTop,
    let u := auxU k (seq i)
    let P := precision a (seq i) (deg i)
    let R := smoothR (seq i)
    ∀ {H b N s copies rep ρ : ℕ} {t₀ : ℝ},
    let width := Fintype.card (sliceData H b N s)
    β + η + 5 ≤ t₀ →
    0 < copies → 0 < rep → 0 < H → 0 < width →
    ((b*s:ℕ):ℝ) + logb 2 width ≤ (u:ℝ)/2 →
    logb 2 ((copies:ℝ)*rep*H) ≤ ((b*s:ℕ):ℝ) + logb 2 width + 1/(u:ℝ)^201 →
    7 + 600*logb 2 u ≤ ((b*s:ℕ):ℝ)-logb 2 copies-2*logb 2 H →
    (ρ:ℝ)/((copies:ℝ)*rep*H) ≤ ((u:ℝ)^500)⁻¹ →
    ∃ (r : ℕ) (c h : ℝ), 0 < r ∧ 0 ≤ c ∧ 0 ≤ h ∧ c ≤ (u:ℝ) ∧
      c + h ≤ ((b*s:ℕ):ℝ) + log width / log 2 + ((u:ℝ)^100)⁻¹ ∧
      1 ≤ ((b*s:ℕ):ℝ) - 2*h ∧
      (Fintype.card (Fin r × Fin rep) : ℝ) ≤ exp (c * log 2) ∧
      (Fintype.card (Fin (packingBound copies r (b*s)) × Fin H) : ℝ) ≤ exp (h * log 2) ∧
      (ρ:ℝ) ≤ (Fintype.card (Fin r × Fin rep) : ℝ) *
        Fintype.card (Fin (packingBound copies r (b*s)) × Fin H) * ((u:ℝ)^500)⁻¹ ∧
      β + η + 3 < β + η + 4 ∧
      Real.sqrt (Fintype.card (ReadIndex H b N s)) * (2:ℝ)^(-(P * R^t₀)) ≤
        (2:ℝ)^(-(P * R^(β+η+4))) := by
  intro seq deg paper k hk a β η ha hβ hη
  filter_upwards [asymError paper hk ha hβ hη,
    (U_top hk |>.comp paper.m_top).eventually (eventually_ge_atTop 2),
    (smooth_top.comp paper.m_top).eventually (eventually_ge_atTop 4)] with i herror hu hR
  intro u P R H b N s copies rep ρ t₀ width ht₀ pa pr ph hw geometry hvol hgap hrank
  change 2 ≤ u at hu
  change (4:ℝ) ≤ R at hR
  obtain ⟨r,c,h,hr,hc,hh,hcu,hsum,hslack,hrep,hcore,hρ⟩ :=
    node_dimensions (I := Fin rep) (H := Fin H) (A := copies) (ρ := ρ)
      pa (by simpa only [Fintype.card_fin] using pr) (by simpa only [Fintype.card_fin] using ph)
      hw hu geometry (by simpa only [Fintype.card_fin] using hvol)
      (by simpa only [Fintype.card_fin] using hgap) (by simpa only [Fintype.card_fin] using hrank)
  refine ⟨r,c,h,hr,hc,hh,hcu,hsum,hslack,hrep,hcore,hρ,by linarith,?_⟩
  have hcard : Fintype.card (ReadIndex H b N s) ≤ 2^(3*u) := sampleEntryCard hw geometry
  refine le_trans ?_ (herror _ hcard)
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  apply neg_le_neg
  have hp : 0 ≤ P := by unfold P precision; positivity
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ R) ht₀) hp
