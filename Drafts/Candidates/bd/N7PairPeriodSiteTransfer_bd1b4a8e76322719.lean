import Q484.JointCrystal.PairRealPolePeriod23
import Q484.JointCrystal.PairRealSiteChartN7
open Q484 Q484.JointCrystal Q484.CrystalFull Q484.Height Q484.Height.MarkedProjection Q484.General Q484.FourierCut Q484.Smooth Q484.Scales Q484.Tubes WeierstrassCurve.Affine
open scoped Classical
set_option maxHeartbeats 3000000
theorem Q484.JointCrystal.pairPeriodSiteTransferN7 :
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
    (x : Fin p → Fin d → ℂ),
    let z := (manyPairForms h A U).z
    let f := fun a (y : Fin d → ℂ) => ∏ i,
      if (E i).S (z i (x a)) = 0 then z i y - z i (x a) else 1
    (∀ a y, f a y = 0 ↔ ∃ i, (E i).S (z i (x a)) = 0 ∧ z i y = z i (x a)) ∧
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ (N M : ℕ) [NeZero N] (η : ℝ),
      1 ≤ (M : ℝ) → C ≤ M → 8 * η ≤ ((M : ℝ) ^ c)⁻¹ → 1 / (N : ℝ) ≤ 8 * η →
      ∀ (B : IntermediateField K L) [DecidableEq B]
        (P : (Fin d → ZMod N) → ManyNodePoints W B N),
      (∀ y i j, Point.map (W' := W i) (IsScalarTower.toAlgHom K B L) (P y i j).val =
        (manyNodeDecode betti N (y ∘ h.symm) i j).val) →
      ∀ (level D : ℕ) (δ : ℝ) (hx : 2 ≤ gridY level)
    (hs : Fintype.card (Option ι × Fin 2) * ⌊gridY level⌋₊ ^ 40 ≤ N ^ 2)
    (hδ : 0 < δ) (hwidth : (δ + 3 * η) * N ≤ D)
    (hw : D * M ^ 40 ≤ N) (hscale : (2 * d + p) * ⌊gridY level⌋₊ ^ 40 ≤ M ^ 40),
      let pole := fun j => {u | ‖f j (complexify u)‖ < η}
      ∃ bad : ℕ, bad * ⌈gridY level⌉₊ ^ 8 ≤ Fintype.card (Multiplicative (Fin d → ZMod N)) ∧
        (Finset.univ.filter (fun y : Fin d → ZMod N => ¬ manyPairValid P y)).card +
          (Finset.univ.filter (fun u : Fin d → Fin N =>
            Metric.infDist (Q484.FourierCut.gridPoint u) (siteDomain δ pole)ᶜ < 3 * η)).card ≤ bad ∧
        (∀ x ∈ siteDomain δ pole, ∀ i, δ ≤ x i ∧ x i ≤ 1 - δ) ∧
        ∀ (A : Matrix (Fin d) (Fin d) (ZMod N)) (hA : IsUnit A),
      let grid := fun y : Multiplicative (Fin d → ZMod N) => torsionEquiv d N (curveBoxTransport A hA y.toAdd)
      ∃ badSet : Finset (Multiplicative (Fin d → ZMod N)), badSet.card ≤ bad ∧
        (∀ y ∉ badSet, 3 * η ≤ Metric.infDist (Q484.FourierCut.gridPoint (grid y))
          (siteDomain δ pole)ᶜ) ∧ ∀ y ∉ badSet, manyPairValid P y.toAdd := by
  intro ι K L _ _ _ _ _ _ _ W betti d p hd h A U E hz period hper hdet hprod x z f
  obtain ⟨zero,c,C,hc,hC,ht⟩ := pairRealPolePeriod23 betti hd h A U E hz period hper hdet hprod x
  refine ⟨zero,c,C,hc,hC,?_⟩
  intro N M _ η hm hC' he hn B _ P hp level D δ hx hs hδ hwidth hw hscale pole
  obtain ⟨bad,hbad,hcount,hinside⟩ := pairRealSiteChartN7 h N betti B P hp pole hd hx hs
    hδ hwidth hw hscale (ht N M η hm hC' he hn)
  refine ⟨bad,hbad,hcount,hinside,?_⟩
  intro R hR
  exact pairRealBadN7 R hR (manyPairValid P) (siteDomain δ pole) η bad hcount
