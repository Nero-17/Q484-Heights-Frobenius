import Q484.JointCrystal.ManyPairBalls
import Q484.JointCrystal.PairRealEdgeN7
open scoped Classical
open Q484.CompareFull Q484.Scales Q484.Smooth Q484.FourierCut Filter
namespace Q484.JointCrystal
open Q484.CrystalFull Q484.Height Q484.Height.MarkedProjection Q484.Height.ComplexFactor Matrix
noncomputable section
set_option maxHeartbeats 2300000
variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}
  (h : Fin d ≃ Letter ι) (A : Q484.CrystalFull.Frame ℂ) (U : ι → Q484.CrystalFull.Frame ℂ)
local notation "τ" => (2*Real.pi*Complex.I : ℂ)

theorem n7SameChartDiscBudget {n b₀ : ℕ}
    (E : Option ι × Fin 2 → EllipticChart (fun _ : Option ι × Fin 2 => Empty))
    (periods : Option ι × Fin 2 → FW.Periods)
    (Λ η : Option ι × Fin 2 → ℤ × ℤ →+ ℂ)
    (hΛ : ∀ (i : Option ι × Fin 2) (r : Fin 2), τ * (i.1.elim A U)⁻¹ 0 r =
      Λ i (if r = 0 then (1,0) else (0,1)))
    (hη : ∀ (i : Option ι × Fin 2) (r : Fin 2), τ * (i.1.elim A U)⁻¹ 1 r =
      η i (if r = 0 then (1,0) else (0,1)))
    (sigma : ∀ i, SigmaPeriods (E i).S (Λ i) (η i))
    (period_eq : ∀ i k, Λ i k = FW.period (periods i) k)
    (zeros : ∀ i z, (E i).S z = 0 → ∃ k, z = FW.period (periods i) k)
    (hn : 1 ≤ n) (hv₀ : 154 ≤ b₀) :
    ∀ᶠ m : ℕ in atTop, ∀ [NeZero (m^(2*n))],
      ∃ (Ω : Set (Fin d → ℝ)) (margin δ : ℝ),
        0 < margin ∧ 0 < (smoothR m^((b₀:ℝ)+1))⁻¹ ∧
        (smoothR m^((b₀:ℝ)+1))⁻¹ ≤ margin ∧ 0 < δ ∧
        (∀ y ∈ Ω, ∀ j, δ ≤ y j ∧ y j ≤ 1-δ) ∧
        generatorBalls ((manyPairForms h A U).manyChart E) Ω margin
          (smoothR m^((b₀:ℝ)+1))⁻¹ ((2:ℝ)^⌈smoothR m^2⌉₊) ∧
        ∀ invalid : Finset (Fin d → ZMod (m^(2*n))),
          invalid.card * ⌊smoothR m⌋₊^40 ≤ Fintype.card (Fin d → ZMod (m^(2*n))) →
          invalid.card + (Finset.univ.filter (fun z : Fin d → Fin (m^(2*n)) =>
            Metric.infDist (Q484.FourierCut.gridPoint z) Ωᶜ < 3 * margin)).card ≤
            2 * (Fintype.card (Fin d → ZMod (m^(2*n))) / ⌊smoothR m⌋₊^40) := by
  filter_upwards [manyPairBalls h A U E periods Λ η hΛ hη sigma period_eq zeros hn hv₀,
    smooth_top.eventually (eventually_ge_atTop 1)] with m geom hr
  intro nz
  obtain ⟨bad,Ω,margin,hm,hlim,hbad,hpoint,⟨δ,hδ,hbox⟩,balls⟩ := geom
  have hpos : 0 < smoothR m := smoothR_pos m
  refine ⟨Ω,margin,δ,hm,by positivity,hlim,hδ,hbox,balls,?_⟩
  intro invalid hi
  change 1 ≤ smoothR m at hr
  have hfloor : 0 < ⌊smoothR m⌋₊ := Nat.floor_pos.mpr hr
  have hden : 0 < ⌊smoothR m⌋₊^40 := pow_pos hfloor _
  rw [two_mul]
  exact Nat.add_le_add ((Nat.le_div_iff_mul_le hden).mpr hi)
    ((pairRealEdgeN7 Ω bad hpoint).trans ((Nat.le_div_iff_mul_le hden).mpr hbad))
end
end Q484.JointCrystal
