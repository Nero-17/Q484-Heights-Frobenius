import U10FullTaylorDiscPrice
import U10FullTaylorCommonRatio
import U10FullTaylorInitialPrice

open Q484.Scales Q484.Local Q484.ReceivingFull MvPolynomial Filter
open scoped Classical
set_option maxHeartbeats 2400000
theorem Q484.ReceivingFull.u10FullTaylorDirectionPrice :
open Q484.Scales Q484.Local Q484.ReceivingFull MvPolynomial Filter in
open scoped Classical in
∀ {m D : ℕ → ℕ} (paper : PaperScale m D) {α : ℝ}, 0 < α →
  ∀ (p : ℕ) [Fact p.Prime] (X₀ M N r : ℝ), 0 ≤ X₀ → 1 ≤ M → 1 ≤ N → 0 < r →
  ∃ δ : ℝ, 0 < δ ∧ δ ≤ r ∧ δ ≤ 1 ∧ (p : ℝ) * X₀ * M * δ ≤ 1 ∧
    0 < 1 / (N * (p : ℝ)) ∧ 1 / (N * (p : ℝ)) ≤ 1 ∧
    ∀ {Place E Vars : Type} [Field E] {b : ℕ}
      (slot : Fin b → Vars) (l : Vars → E)
      (L : Place → Type) [∀ v, NontriviallyNormedField (L v)]
      (ρ : ∀ v, E →+* L v) (B : ℝ), 0 ≤ B → B < δ →
      (∀ v i, ‖ρ v (l (slot i))‖ ≤ B) →
      ∃ (c C : ℝ) (z : ∀ v, L v) (dir : ∀ v, Vars → L v),
        0 < c ∧ 0 < C ∧ 41 ≤ c*C ∧
        (∀ v, ‖z v‖ < δ ∧ ‖z v‖ / δ ≤ (2:ℝ)^(-c) ∧
          (∀ i, ‖dir v (slot i)‖ ≤ 1) ∧
          ∀ i, ρ v (l (slot i)) = dir v (slot i) * z v) ∧
        ∀ H g : ℝ, 1 ≤ H →
        ∀ᶠ i in atTop,
          let scale := precision α (m i) (D i)
          let bound := (m i : ℝ) * smoothR (m i)^g
          ∀ {F I V U : Type} [Field F] [NumberField F]
            (q : U → MvPolynomial I F) (bits : U → ℕ) (bitsMax degree : ℕ)
            (root : F), root ^ 2 = -1 →
            (bitsMax : ℝ) ≤ bound → (degree : ℝ) ≤ bound →
            (∀ u, bits u ≤ bitsMax) → (∀ u, (q u).totalDegree ≤ degree) →
            (∀ u e, ∃ a h : ℤ, (2 : F)^bits u * (q u).coeff e =
              (a : F) + (h : F) * root) →
            ∀ v : Place, ∀ [CharZero (L v)] [IsUltrametricDist (L v)]
              [NormedAlgebra ℚ_[p] (L v)] (φ : F →+* L v)
              (e : I → V) (w : V → ℝ), (∀ a, w (e a) ≤ H) →
              ∀ u, let s := (2:ℝ)^bitsMax * H^degree
              ChartBound (K := L v) (X : V → MvPolynomial V (L v)) w
                (MvPolynomial.map φ (MvPolynomial.rename e (q u))) s ∧
              ∀ {d : ℕ} (j : Fin d → ℕ), (∑ a, j a) ≤ jetOrder (m i) →
                ∀ A : ℕ → L v,
                (∀ n, ‖A n‖ * δ^n ≤ s * (N * (p : ℝ))^(∑ a, j a)) →
                ∀ n, ‖A n‖ * δ^n ≤ (2:ℝ)^scale := by
  intro m D paper α hα p hp X₀ M N r hx hm hn hr
  have hp1 : 1 ≤ (p : ℝ) := by exact_mod_cast hp.out.one_le
  have hprod : 1 ≤ N * (p : ℝ) := one_le_mul_of_one_le_of_one_le hn hp1
  have hjet : 0 < 1 / (N * (p : ℝ)) := one_div_pos.mpr (zero_lt_one.trans_le hprod)
  have hjet1 : 1 / (N * (p : ℝ)) ≤ 1 := (div_le_iff₀ (zero_lt_one.trans_le hprod)).mpr (by simpa using hprod)
  have hm0 := zero_le_one.trans hm
  have hcost : 0 ≤ (p : ℝ) * X₀ * M := by positivity
  let δ := min r (1 / ((p : ℝ) * X₀ * M + 1))
  have hd : 0 < δ := lt_min hr (by positivity)
  have hmul : ((p : ℝ) * X₀ * M + 1) * δ ≤ 1 := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity : 0 < (p : ℝ) * X₀ * M + 1)).mp (min_le_right _ _)
  rw [add_mul, one_mul] at hmul
  have hδ1 : δ ≤ 1 := (le_add_of_nonneg_left (mul_nonneg hcost hd.le)).trans hmul
  refine ⟨δ,hd,min_le_left _ _,hδ1,(le_add_of_nonneg_right hd.le).trans hmul,hjet,hjet1,?_⟩
  intro Place E Vars instE b slot l L instL ρ B hB hBδ hl
  obtain ⟨_,_,hc,hC,hbudget,_,z,dir,hdir⟩ :=
    u10FullTaylorCommonRatio slot l L ρ B δ hB hBδ hl
  refine ⟨_,_,z,dir,hc,hC,hbudget,?_,?_⟩
  · intro v
    obtain ⟨_,hz,hratio,hunit,_,heq⟩ := hdir v
    refine ⟨hz,hratio,?_,heq⟩
    intro i
    exact (norm_le_pi_norm (fun a : Fin b => dir v (slot a)) i).trans hunit
  · intro H g hH
    filter_upwards [u10FullTaylorDiscPrice paper hα H (1 / (N * (p : ℝ))) g hjet hjet1] with i hi
    intro scale bound F I V U instF instNF q bits bitsMax degree root hroot hb hdg hbits hdegree hcoeff
    intro v instChar instUltra instAlg φ e w hw u s
    refine ⟨u10FullTaylorInitialPrice p φ q bits bitsMax degree root hroot hbits hdegree hcoeff e w H hH hw u, ?_⟩
    intro d j hj A hA n
    apply (hA n).trans
    have h := hi bitsMax degree hb hdg (∑ a, j a) hj
    rw [max_eq_right hH, one_div, inv_pow, div_inv_eq_mul] at h
    exact h
