import Q484.ChartPhysical.PaperBoxRank
import Q484.ChartPhysical.PaperOrderPair

namespace Q484.ChartPhysical
open Q484.Smooth Q484.Arch Q484.FourierCut Q484.TraceNext Q484.Local
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem earlyN5PaperBoxEndpoint47 {G K Y Z : Type} [Group G] [Fintype G] [DecidableEq G]
    [Field K] {d N J m L R H bits bad : ℕ} [NeZero N]
    (τ : K →+* ℂ) (point : G → Fin d → ℝ) (χ : G → G →* ℂˣ)
    (q : G → Fin d → ZMod N) (hq : Function.Bijective q) (hχ : Function.Injective χ)
    (hphase : ∀ x : JetIndex d J × G, ∀ g, (χ x.2 g : ℂ) = realPhase (point g) (singleFreq q x))
    (M D : Matrix (Fin d) (Fin d) ℂ) (hDM : D * M = 1)
    (hl : 0 < L) (hr : 0 < R) (hn : L * R ^ 40 ≤ N) (hm : L ≤ m^2)
    (raw corr : Matrix (JetIndex d J × G) (JetIndex d J × G) K)
    (coeff : (Fin d → ℤ) → ℂ) (hcoeff : ∀ u, ‖coeff u‖ ≤ (2:ℝ)^H)
    (errRank errNorm : Matrix (JetIndex d J × G) (JetIndex d J × G) ℂ)
    (heq : raw.map τ =
      shiftedJet (jetIndices d J) (globalJetOrder G d J) (Equiv.refl G)
        (gridFourier L (fun g u => coeff u * realPhase (point g) u)
          (complexSymbol (symbolDirections M) axisFrequency)) + errRank + errNorm)
    (hD : errRank.rank ≤ bad * (jetIndices d J).card)
    (hE : ∀ i j, ‖errNorm i j‖ ≤ (1/2:ℝ)^bits)
    (U : Matrix (JetIndex d J × (Fin d → Fin N)) (JetIndex d J × G) ℂ)
    (outMap : Matrix Y (JetIndex d J × G) ℂ) (inMap : Matrix (JetIndex d J × G) Z ℂ)
    {a u v : ℝ} (ha : 0 ≤ a) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    let A := (raw * corr).map τ
    let V := signedColumns J point (symbolDirections M)
      (frequency (N := N) (fun i : JetIndex d J => i.val))
    U * V = 1 → V * U = 1 →
    (∀ i j, ‖A i j‖ ≤ a) → (∀ i j, ‖U i j‖ ≤ u) → (∀ i j, ‖V i j‖ ≤ v) →
    let e := fun x : JetIndex d J × G => (x.1, fun j => Q484.Readout.gridResidueEquiv N (q x.2 j))
    let cell := fun x : JetIndex d J × G => frequencyBox L R (e x)
    (∀ B : Matrix (JetIndex d J × G) (JetIndex d J × G) ℂ,
      outMap * V * (U * B * V) * (U * inMap) = outMap * B * inMap) ∧
    (∀ x y, cell x = cell y → ∀ j,
      (singleFreq q x j - singleFreq q y j).natAbs ≤ 3*(L*R^40)) ∧
    ∃ mat F E : Matrix (JetIndex d J × G) (JetIndex d J × G) ℂ,
      (∀ i j, mat i j ≠ 0 → cell i = cell j) ∧
      (∀ i j, ‖mat i j‖ ≤ (2 * (m : ℝ)^2 + 1)^d * 2^H) ∧
      A - simplexSampleU (RingHom.id ℂ) χ J M q * mat *
        simplexSampleD (RingHom.id ℂ) χ J D q = F + E ∧
      F.rank ≤ 2 * d * Fintype.card (JetIndex d J × (Fin d → Fin N)) / R^40 +
        ((1-corr).rank + bad * (jetIndices d J).card) ∧
      ∀ i j, ‖E i j‖ ≤ (Fintype.card (JetIndex d J × G) : ℝ) * (1 / 2 : ℝ)^bits := by
  intro A V hUV hVU hA hU hV e cell
  have hbox := paperBoxRank τ point (symbolDirections M) hl hr hn hm raw corr coeff
    hcoeff errRank errNorm heq hD hE U hUV ha hu hv hA hU hV
  refine ⟨?_, paperOrderPair point χ q hq hχ hphase M D hDM hl hr hn A U hUV hVU hbox⟩
  intro B
  simp only [← Matrix.mul_assoc]
  rw [Matrix.mul_assoc outMap V U, hVU, Matrix.mul_one,
    Matrix.mul_assoc (outMap * B) V U, hVU, Matrix.mul_one]

end Q484.ChartPhysical
