import N15MixedLog
import Q484.Mixed.AnalyticMark
open Q484.Geometry CategoryTheory NormedSpace Topology Q484.Mixed MvPolynomial
open scoped CategoryTheory.MonObj Classical
namespace Q484.N15
set_option maxHeartbeats 3000000
theorem n15AnalyticLog {K F T I : Type} [Field K] [NumberField K]
    [NontriviallyNormedField F] [CharZero F] [IsUltrametricDist F] [Fintype T]
    {A : AbelianVariety K} (E : VectorExtension A) (milne : A.MilneFiniteFlat)
    (R : E.points) (dense : DenseRange (fun m : ℤ =>
      pointSupport A.variety (m • E.project (fieldSource K) R).toMul))
    {p : ℕ} [hp : Fact p.Prime] [CompleteSpace F]
    [NormedAlgebra ℚ_[p] F] [IsScalarTower ℚ ℚ_[p] F]
    (hsmall : ‖(p : F)‖ < 1)
    (embed : K →+* F)
    (u : Kˣ) (hu : (u : K) = p) (a : T → Kˣ)
    (hind : independentModP u a)
    (l : E.points →+ (I → F)) (logp : Kˣ →* Multiplicative F)
    (hl : NormalizedLog p embed logp) (d : ℕ) (hd : 0 < d) (V : Set F) (hv : V ∈ 𝓝 (0 : F)) :
    ∃ e k : ℕ, 0 < e ∧ 0 < k ∧ d ∣ k ∧ ∃ v : T → ℤ,
    ∃ M : E.points × Additive (T → Kˣ),
      M.1 = (e * k) • R ∧
      DenseRange (fun n : ℤ => pointSupport A.variety
        (n • E.project (fieldSource K) M.1).toMul) ∧
      (∀ i, u ^ v i ∈ Subgroup.zpowers u) ∧
      (∀ m : T → ℤ, (∏ i, (a i ^ e) ^ m i) ∈ (⊥ : Subgroup Kˣ) ⊔ Subgroup.zpowers u → m = 0) ∧
      M.2.toMul = (fun i => (a i ^ e / u ^ v i) ^ k) ∧
      (∀ i, (logp (M.2.toMul i)).toAdd ∈ V ∧
        exp (logp (M.2.toMul i)).toAdd = embed (M.2.toMul i : K) ∧
        logp (M.2.toMul i) = (logp (a i)) ^ (e * k)) ∧
      ∀ {r : ℕ} (f : MvPolynomial (I ⊕ T) ℤ), f ≠ 0 → f.totalDegree ≤ r →
      ∀ {H D : ℝ}, 2 ≤ H → (∀ m, |(f.coeff m : ℝ)| ≤ H) → 0 < D →
    let c := e*k
    let z := Sum.elim (l R) (fun i => (logp (a i)).toAdd)
    let marked := Sum.elim (l M.1) (fun i => (logp (M.2.toMul i)).toAdd)
    let p := clearMarked c r f
    0 < c ∧ marked = (fun i => (c : F) * z i) ∧
    p.support = f.support ∧ p ≠ 0 ∧ p.totalDegree = f.totalDegree ∧ p.totalDegree ≤ r ∧
    MvPolynomial.eval marked (MvPolynomial.map (algebraMap ℤ F) p) =
      (c : F)^r * MvPolynomial.eval z (MvPolynomial.map (algebraMap ℤ F) f) ∧
    (∀ m, |(p.coeff m : ℝ)| ≤ (c : ℝ)^r * H) ∧
    (Real.log ((c : ℝ)^r * H) ^ D ≤
      (1 + r * Real.log c / Real.log 2) ^ D * Real.log H ^ D) ∧
    (MvPolynomial.eval marked (MvPolynomial.map (algebraMap ℤ F) p) ≠ 0 ↔
      MvPolynomial.eval z (MvPolynomial.map (algebraMap ℤ F) f) ≠ 0) ∧
    (MvPolynomial.eval z (MvPolynomial.map (algebraMap ℤ F) f) ≠ 0 →
      Real.log ‖MvPolynomial.eval marked (MvPolynomial.map (algebraMap ℤ F) p)‖ -
      Real.log ‖MvPolynomial.eval z (MvPolynomial.map (algebraMap ℤ F) f)‖ =
      (r : ℝ) * Real.log ‖(c : F)‖) := by
  obtain ⟨g,hg,e,k,he,hk,hdv,v,M,hM,hDense,hu',hi,hm,hnear⟩ :=
    analytic_mark E milne R dense hsmall embed u hu a hind d hd V hv
  have heq := (normalized_log_exists_unique hsmall embed).unique hg hl
  subst g
  refine ⟨e,k,he,hk,hdv,v,M,hM,hDense,hu',hi,hm,hnear,?_⟩
  intro r f hf hr H D hH hcoeff hD
  exact n15MixedLog l logp he hk hM (fun i => (hnear i).2.2) f hf hr hH hcoeff hD
end Q484.N15
