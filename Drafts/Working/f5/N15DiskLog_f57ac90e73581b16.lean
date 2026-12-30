import Q484.QuantFull.MeasureRows
import N15AnalyticLog
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Spread Filter Topology
open scoped CategoryTheory.MonObj TensorProduct Classical
namespace Q484.N15
open Q484.Mixed
open Q484.QuantTheta Q484.Division Q484.Readout Q484.TangentBase MvPolynomial Q484.Main NormedSpace
attribute [local instance] VectorExtension.ambientTopology

open Q484.OneEquation Q484.Spectral Q484.Perimeter Q484.OnePlaceFull Q484.TraceNext Q484.CompareFull Q484.TraceComplex Q484.ExtensionsFull Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Corners Q484.Compression
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192

theorem n15DiskLog {K L T : Type} [Field K] [NumberField K]
    [NontriviallyNormedField L] [CharZero L] [Algebra K L] [Fintype T]
    {A : AbelianVariety K} (E : VectorExtension A) (milne : A.MilneFiniteFlat)
    (R : E.points) (dense : DenseRange (fun m : ℤ =>
      pointSupport A.variety (m • E.project (fieldSource K) R).toMul))
    {p : ℕ} [hp : Fact p.Prime] [CompleteSpace L]
    [NormedAlgebra ℚ_[p] L] [IsScalarTower ℚ ℚ_[p] L]
    {d : ℕ} (C : E.parameters (Fin d)) (good : E.goodParameters C)
    (l : E.points →+ (Fin d → L)) (hn : E.normalizedLog p C l)
    (expA : (Fin d → L) → E.ambientPoints L)
    (he : ContinuousAt expA 0) (h0 : expA 0 = 0)
    (ha : ∀ᶠ z in 𝓝 (0 : (Fin d → L) × (Fin d → L)), expA (z.1 + z.2) = expA z.1 + expA z.2)
    (hder : HasFDerivAt (E.ambientCoord C ∘ expA) (ContinuousLinearMap.id L (Fin d → L)) 0)
    (han : AnalyticAt L (E.ambientCoord C ∘ expA) 0)
    (u : Kˣ) (hu : (u : K) = p) (a : T → Kˣ)
    (hind : independentModP u a) (logp : Kˣ →* Multiplicative L)
    (hl : NormalizedLog p (algebraMap K L) logp) :
    letI : IsUltrametricDist L := (local_norm p L).1
    ∀ W ∈ 𝓝 (0 : Fin d → L), ∀ V ∈ 𝓝 (0 : L),
    ∃ e k : ℕ, 0 < e ∧ 0 < k ∧ ∃ v : T → ℤ,
    ∃ M : E.points × Additive (T → Kˣ),
      M.1 = (e * k) • R ∧
      DenseRange (fun n : ℤ => pointSupport A.variety
        (n • E.project (fieldSource K) M.1).toMul) ∧
      (∀ i, u ^ v i ∈ Subgroup.zpowers u) ∧
      (∀ m : T → ℤ, (∏ i, (a i ^ e) ^ m i) ∈ (⊥ : Subgroup Kˣ) ⊔ Subgroup.zpowers u → m = 0) ∧
      M.2.toMul = (fun i => (a i ^ e / u ^ v i) ^ k) ∧
      (∀ t : L, ‖t‖ ≤ 1 → t • l M.1 ∈ W) ∧
      (∀ i, (logp (M.2.toMul i)).toAdd ∈ V) ∧
      (∀ N : ℕ, ¬ p ∣ N → ∃ z : vectorPoints E T L,
        N • z = vectorMarked E T M ∧ ∀ j : ℕ,
        (j • z).1 = expA (((j : L) / (N : L)) • l M.1) ∧
        ∀ i, ((j • z).2.toMul i : L) =
          exp (((j : L) / (N : L)) * (logp (M.2.toMul i)).toAdd)) ∧
      (∀ i, exp (logp (M.2.toMul i)).toAdd = algebraMap K L (M.2.toMul i : K) ∧
        logp (M.2.toMul i) = (logp (a i)) ^ (e * k)) ∧
      (∀ z : T → ℤ, (∏ i, (M.2.toMul i : K) ^ z i) = 1 → z = 0) ∧
      ∀ {r : ℕ} (f : MvPolynomial (Fin d ⊕ T) ℤ), f ≠ 0 → f.totalDegree ≤ r →
      ∀ {H D : ℝ}, 2 ≤ H → (∀ m, |(f.coeff m : ℝ)| ≤ H) → 0 < D →
    let c := e*k
    let z := Sum.elim (l R) (fun i => (logp (a i)).toAdd)
    let marked := Sum.elim (l M.1) (fun i => (logp (M.2.toMul i)).toAdd)
    let p := clearMarked c r f
    0 < c ∧ marked = (fun i => (c : L) * z i) ∧
    p.support = f.support ∧ p ≠ 0 ∧ p.totalDegree = f.totalDegree ∧ p.totalDegree ≤ r ∧
    MvPolynomial.eval marked (MvPolynomial.map (algebraMap ℤ L) p) =
      (c : L)^r * MvPolynomial.eval z (MvPolynomial.map (algebraMap ℤ L) f) ∧
    (∀ m, |(p.coeff m : ℝ)| ≤ (c : ℝ)^r * H) ∧
    (Real.log ((c : ℝ)^r * H) ^ D ≤
      (1 + r * Real.log c / Real.log 2) ^ D * Real.log H ^ D) ∧
    (MvPolynomial.eval marked (MvPolynomial.map (algebraMap ℤ L) p) ≠ 0 ↔
      MvPolynomial.eval z (MvPolynomial.map (algebraMap ℤ L) f) ≠ 0) ∧
    (MvPolynomial.eval z (MvPolynomial.map (algebraMap ℤ L) f) ≠ 0 →
      Real.log ‖MvPolynomial.eval marked (MvPolynomial.map (algebraMap ℤ L) p)‖ -
      Real.log ‖MvPolynomial.eval z (MvPolynomial.map (algebraMap ℤ L) f)‖ =
      (r : ℝ) * Real.log ‖(c : L)‖) := by
  letI : IsUltrametricDist L := (local_norm p L).1
  intro W hw V hv
  have hs := (local_norm p L).2.2.1
  obtain ⟨m,hm,hmm⟩ := abelianDisk E p C good l hn R expA he h0 ha hder han _
    (Q484.Main.local_divisions (L := L) p expA h0 ha W hw)
  obtain ⟨e,k,he',hk,hdv,v,M,hM,hD,hu',hi,hmu,hnear,hlog⟩ :=
    n15AnalyticLog E milne R dense hs (algebraMap K L) u hu a hind l logp hl m hm
      _ (Filter.inter_mem hv (Metric.eball_mem_nhds (0 : L) (padic_exp_radius_pos p L)))
  have h := hmm (e*k) (dvd_mul_of_dvd_right hdv e)
  rw [← hM] at h
  refine ⟨e,k,he',hk,v,M,hM,hD,hu',hi,hmu,h.1.1,fun i => (hnear i).1.1,?_,
    fun i => (hnear i).2,?_,hlog⟩
  case refine_2 =>
    rw [hmu]
    exact normalized_characters ⊥ (Subgroup.zpowers u) (fun i => a i ^ e) (fun i => u ^ v i)
      hu' hi k hk
  intro N hN
  have hn0 : (N : L) ≠ 0 := Nat.cast_ne_zero.mpr (fun e => hN (by rw [e]; exact dvd_zero p))
  obtain ⟨x,hx⟩ := torus_rows hp.out (local_norm p L).2.2.1
    (fun i => (logp (M.2.toMul i)).toAdd)
    (fun i => by simpa only [Metric.mem_eball, edist_zero_right] using (hnear i).1.2) N hN
  obtain ⟨hd,ha'⟩ := h.1.2 N hN
  refine ⟨(expA ((N : L)⁻¹ • l M.1), x), Prod.ext (hd.trans h.2) ?_,
    fun j => ⟨(ha' j).symm,hx j⟩⟩
  change N • x = (vectorMarked E T (L := L) M).2
  apply Additive.toMul.injective
  funext i
  apply Units.ext
  change ((N • x).toMul i : L) = algebraMap K L (M.2.toMul i : K)
  rw [hx, div_self hn0, one_mul, (hnear i).2.1]

end Q484.N15
