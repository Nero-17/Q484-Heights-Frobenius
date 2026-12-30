import Q484.FourierCut.GridMargin
import Q484.JointCrystal.PairRealPolePeriod23
import Q484.JointCrystal.PairRealSiteChartN7
open Filter Q484 Q484.JointCrystal Q484.CrystalFull Q484.Height Q484.Height.MarkedProjection Q484.General Q484.FourierCut Q484.Smooth Q484.Scales Q484.Tubes WeierstrassCurve.Affine
open scoped Classical
set_option maxHeartbeats 3000000
theorem Q484.JointCrystal.pairPeriodScaleCountN7 :
∀ {ι K L : Type} [Fintype ι] [DecidableEq ι]
    [Field K] [Field L] [Algebra K L] [DecidableEq L] [Algebra L ℂ]
    {W : Option ι → WeierstrassCurve.Affine K}
    (betti : ∀ i, CurveBetti (W i) L)
    {d p : ℕ} (hd : 0 < d) (h : Fin d ≃ Letter ι)
    (A : Q484.CrystalFull.Frame ℂ) (U : ι → Q484.CrystalFull.Frame ℂ)
    (E : Option ι × Fin 2 → EllipticChart (fun _ : Option ι × Fin 2 => Empty))
    (hz : ∀ i z, (E i).S z = 0 ↔ (betti i.1).exp z = 0)
    (period : Option ι → Q484.CrystalFull.Frame ℂ)
    (hper : ∀ i, period i 0 0 = (betti i).Λ (1,0))
    (hdet : ∀ i : Option ι, IsUnit (i.elim A U).det)
    (hprod : ∀ i : Option ι, i.elim A U * period i =
      (2 * Real.pi * Complex.I : ℂ) • (1 : Q484.CrystalFull.Frame ℂ))
    (x : Fin p → Fin d → ℂ) {m heights : ℕ → ℕ} (scale : PaperScale m heights) (k : ℕ) (hk : 0 < k),
    let z := (manyPairForms h A U).z
    let f := fun a (y : Fin d → ℂ) => ∏ i,
      if (E i).S (z i (x a)) = 0 then z i y - z i (x a) else 1
    ∀ᶠ b : ℕ in atTop, ∀ᶠ i in atTop,
      let N := m i ^ k
      let η := 8 * (smoothR (m i) ^ b)⁻¹
      let Ω := siteDomain η (fun j => {u | ‖f j (complexify u)‖ < η})
      0 < N ∧ 0 < η ∧ η ≤ 1 ∧ 2 ≤ gridY (m i) ∧
      ∀ [NeZero N] (B : IntermediateField K L) [DecidableEq B]
        (P : (Fin d → ZMod N) → ManyNodePoints W B N),
      (∀ y i j, Point.map (W' := W i) (IsScalarTower.toAlgHom K B L) (P y i j).val =
        (manyNodeDecode betti N (y ∘ h.symm) i j).val) →
      ∃ bad : ℕ, bad * ⌈gridY (m i)⌉₊ ^ 8 ≤ Fintype.card (Multiplicative (Fin d → ZMod N)) ∧
        (Finset.univ.filter (fun y : Fin d → ZMod N => ¬ manyPairValid P y)).card +
        (Finset.univ.filter (fun z : Fin d → Fin N =>
          Metric.infDist (Q484.FourierCut.gridPoint z) Ωᶜ < 3 * η)).card ≤ bad ∧
        (∀ x ∈ Ω, ∀ j, η ≤ x j ∧ x j ≤ 1 - η) := by
  intro ι K L _ _ _ _ _ _ _ W betti d p hd h A U E hz period hper hdet hprod x m heights scale k hk z f
  obtain ⟨_,c,C,hc,_,ht⟩ := pairRealPolePeriod23 betti hd h A U E hz period hper hdet hprod x
  filter_upwards [Q484.FourierCut.grid_margin scale d (p + Fintype.card (Option ι × Fin 2)) k hk c C hc] with b hb
  filter_upwards [hb, (smooth_top.comp scale.m_top).eventually (eventually_ge_atTop (8 : ℝ))] with i hi hr
  intro N η Ω
  obtain ⟨M,D,hn,hm,hC,he,hmesh,hη,hle,_,hwidth,hw,hscale⟩ := hi
  change (8 : ℝ) ≤ smoothR (m i) at hr
  have hx : 2 ≤ gridY (m i) := by
    by_contra! hlt
    have hh := pow_lt_pow_left₀ hlt (show 0 ≤ gridY (m i) by unfold gridY; exact Real.rpow_nonneg (smoothR_pos _).le _) (show (3 : ℕ) ≠ 0 by decide)
    rw [gridY_cube] at hh
    norm_num at hh
    exact (not_lt.mpr hr) hh
  refine ⟨hn,hη,hle,hx,?_⟩
  intro inst B dec P hp
  have hy : gridY (m i) ≤ smoothR (m i) := by
    calc
      _ = gridY (m i) ^ 1 := (pow_one _).symm
      _ ≤ gridY (m i) ^ 3 := pow_le_pow_right₀ (by linarith) (by decide)
      _ = _ := gridY_cube _
  have hc' (n : ℕ) (hbound : n ≤ 2*d + (p + Fintype.card (Option ι × Fin 2))) :
      n * ⌊gridY (m i)⌋₊ ^ 40 ≤ M ^ 40 :=
    (Nat.mul_le_mul hbound (Nat.pow_le_pow_left (Nat.floor_mono hy) 40)).trans hscale
  change 0 < η at hη
  change 0 < N at hn
  have hdpos : 0 < D := by
    have hs : (0:ℝ) < (η + 3 * η) * N := by positivity
    exact_mod_cast hs.trans_le hwidth
  have hs : Fintype.card (Option ι × Fin 2) * ⌊gridY (m i)⌋₊ ^ 40 ≤ N ^ 2 := by
    calc
      _ ≤ M ^ 40 := hc' _ (by omega)
      _ ≤ D * M ^ 40 := Nat.le_mul_of_pos_left _ hdpos
      _ ≤ N := hw
      _ ≤ N ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left _ hn
  exact pairRealSiteChartN7 h N betti B P hp (fun j => {u | ‖f j (complexify u)‖ < η}) hd hx hs
    hη hwidth hw (hc' (2*d+p) (by omega)) (ht N M η hm hC he hmesh)
