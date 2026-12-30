import Q484.MixedFull.LiftFamily
import Q484.MixedFull.CommonRankBudget
namespace Q484.Mixed
open Q484.Local MvPolynomial IsDedekindDomain
open scoped NumberField Classical
set_option maxHeartbeats 3600000
set_option maxRecDepth 6000

theorem u10LiftFamilyAllRank {F I V Ω P : Type} [Field F] [NumberField F] [Fintype I]
    [DecidableEq I] [Nonempty I] (p : ℕ) [Fact p.Prime]
    (places : Finset P) (K : ↥places → Type) [∀ v, NormedField (K v)]
    [∀ v, IsUltrametricDist (K v)] [∀ v, NormedAlgebra ℚ_[p] (K v)]
    (embed : ∀ v, F →+* K v) (point : ∀ v, V → K v)
    (prime : ↥places → HeightOneSpectrum (𝓞 F))
    (compat : ∀ v a, ‖embed v a‖ ≤ 1 → (prime v).valuation F a ≤ 1)
    (dense : ∀ v, DenseRange (embed v)) (fw : complexBallApproximation F)
    (π : P → Equiv.Perm I) (raw : Ω → Matrix I I (MvPolynomial V F))
    (A : Ω → Matrix I I F) (R U : Matrix I I F)
    (original : ∀ v, Ω → Matrix I I (K v)) (deleted degree : ℕ) (H prec cost : ℝ)
    (radius δ : ℝ) (c s a₁ : ℕ) (hr : 0 < radius)
    (hdel : (deleted:ℝ) * radius^31 ≤ (Fintype.card I:ℝ) * δ)
    (hproj : ((1-R).rank:ℝ) * radius^31 ≤ (Fintype.card I:ℝ) * (2*(c:ℝ)))
    (htrim : ((1-U).rank:ℝ) * radius^31 ≤ (Fintype.card I:ℝ) * (2*(s:ℝ)))
    (ha : δ + 2*(c:ℝ) + 4*(s:ℝ) ≤ (a₁:ℝ))
    (hH : 0 ≤ H) (hp : 0 ≤ prec)
    (hd : ∀ u i j, (raw u i j).totalDegree ≤ degree)
    (hu : ∀ v u, ((A u).map (embed v) - original v u).rank ≤ deleted)
    (hZ : ∀ v u i j, ‖embed v ((A u * R) i j)‖ ≤ (2:ℝ)^H) :
    let sample := fun (v : ↥places) u => ((waveShear (π v.val) (raw u)).map
      (MvPolynomial.map (embed v))).map (eval (point v))
    let corrected := fun s : ↥places × Ω =>
      waveShear (π s.1.val) (raw s.2) * (waveShear (π s.1.val) U).map C
    let e := ⌈H / (Real.log p / Real.log 2)⌉₊
    let m := 2 * e + ⌈40 * prec / (Real.log p / Real.log 2)⌉₊ + 1
    (∀ v u i j, ‖(original v u - sample v u) i j‖ ≤ (2:ℝ)^(-40 * prec)) →
    (∀ v u i j, ‖(sample v u * (waveShear (π v.val) U).map (embed v)) i j‖ ≤ (2:ℝ)^H) →
    jointEnvelope (K := F) (fun z => ∃ s i j d, (corrected s i j).coeff d = z) cost →
    ∃ lift : P → Ω → Matrix I I F,
    let replacement := fun v u => rightGrid (π v) (raw u) U (lift v u)
    (∀ (v : ↥places) u i j (σ : F →+* ℂ), ‖σ (lift v.val u i j)‖ ≤
      (Fintype.card I : ℝ) * (Real.exp (ballThreshold F) * (p:ℝ)^m / (p:ℝ)^e)^2) ∧
    jointEnvelope (K := F) (fun z => ∃ s : ↥places × Ω, ∃ i j d,
      (replacement s.1.val s.2 i j).coeff d = z)
      (cost + (2 * (e:ℝ) * Real.log p + Real.log (max 1 ((Fintype.card I : ℝ) *
        (Real.exp (ballThreshold F) * (p:ℝ)^m / (p:ℝ)^e)^2))) + Real.log 2) ∧
    (∀ v ∈ places, ∀ u i j, (replacement v u i j).totalDegree ≤ degree) ∧
    (∀ v u i j, ‖embed v ((A u * R) i j) -
      eval (point v) (MvPolynomial.map (embed v) (replacement v.val u i j))‖ ≤ (2:ℝ)^(-40*prec)) ∧
    ((deleted + (1-R).rank + 2*(1-U).rank) * ⌊radius⌋₊^31 ≤ a₁ * Fintype.card I) ∧
    ∀ v ∈ places, ∀ u (x : V → F) (σ : F →+* ℂ),
      (((replacement v u).map (eval x)).map σ -
        ((waveShear (π v) (raw u)).map (eval x)).map σ).rank ≤
        deleted + (1 - R).rank + 2 * (1 - U).rank := by
  intro sample corrected e m ht hc hcost
  obtain ⟨lift, hnorm, hprice, hdegree, herr, hrank⟩ :=
    liftFamily p places K embed point prime compat dense fw π raw A R U original
      deleted degree H prec cost hH hp hd hu hZ ht hc hcost
  have haux : δ + 2*(c:ℝ) ≤ ((δ + 2*(c:ℝ))/radius)*radius :=
    le_of_eq (div_mul_cancel₀ _ hr.ne').symm
  exact ⟨lift, hnorm, hprice, hdegree, herr,
    (commonRankBudget hr hdel hproj htrim ha haux).1, hrank⟩
end Q484.Mixed
