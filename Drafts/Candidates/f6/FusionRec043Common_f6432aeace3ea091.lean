import U13ActualDenominatorValuation
import U13ActualShiftSigmaStrict
import U13ActualCommonMarks
import Q484Recovery043

namespace Q484.Height
open PowerSeries Q484.Signed Filter Topology
open scoped Classical
local instance fusionRec043Prime (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩
set_option maxHeartbeats 7000000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 8192

def FusionRec043Common (W : WeierstrassCurve.Affine ℤ) (p : Nat.Primes)
    {R : PowerSeries ℚ} (d : SigmaFormalChart (bernardiCurve W) R)
    {I : Type*} [Fintype I] (P : I → (W.map (Int.castRingHom ℚ)).Point) : Prop :=
  letI top : ∀ w, TopologicalSpace (bernardiFibre W w) := rankProjectiveTopology W
  let F := PowerSeries.map (algebraMap ℚ ℚ_[p.val]) R + C ((W.b₂ : ℚ_[p.val]) / 12)
  let σ := bernardiSum F
  let den := fun A : (W.map (Int.castRingHom ℚ)).Point => Nat.sqrt (bernardiX A).den
  let D := fun A => (den A : ℚ_[p.val])
  let z := fun A => bernardiActualLog W p.val d (bernardiActualPoint W p.val A)
  let valid := fun A => 0 < den A ∧ (bernardiX A).den = den A ^ 2 ∧
    D A ≠ 0 ∧ z A ≠ 0 ∧ σ (z A) ≠ 0 ∧
    (D A).valuation = (z A).valuation ∧ (z A).valuation = (σ (z A)).valuation ∧
    ‖σ (z A) / D A‖ = 1 ∧ (σ (z A) / D A).valuation = 0 ∧
    SeriesValue (z A) (bernardiSeries F) (σ (z A))
  let l := bernardiActualLog W p.val d
    ∃ (bad : Finset Nat.Primes) (H : AddSubgroup (bernardiFibre W p))
      (J : ∀ q : ↥bad, AddSubgroup (bernardiFibre W q.val)) (n : ℕ),
      (∀ q : Nat.Primes, q ∉ bad → (W.map (Int.castRingHom (ZMod q.val))).IsElliptic) ∧
      IsOpen (H : Set (bernardiFibre W p)) ∧
      (H : Set (bernardiFibre W p)).Infinite ∧ Finite (bernardiFibre W p ⧸ H) ∧ H.FiniteIndex ∧
      (∃ (e : ℚ_[p.val] → bernardiFibre W p) (r : ℝ), 0 < r ∧
        (H : Set (bernardiFibre W p)) = e '' Metric.ball 0 r ∧
        l '' (H : Set (bernardiFibre W p)) = Metric.ball 0 r ∧
        (∀ x ∈ H, ∀ y ∈ H, l (x+y) = l x + l y) ∧
        (∀ x ∈ H, e (l x) = x) ∧ (∀ z ∈ Metric.ball 0 r, l (e z) = z)) ∧
      (∀ q : ↥bad, IsOpen (J q : Set (bernardiFibre W q.val)) ∧
        (J q : Set (bernardiFibre W q.val)).Infinite ∧
        Finite (bernardiFibre W q.val ⧸ J q) ∧ (J q).FiniteIndex ∧
        ∀ A, A ≠ 0 → bernardiActualPoint W q.val.val A ∈ J q → U13MarkPole W q.val A) ∧
      0 < n ∧
      (∀ (a : I → ℤ) (m : ℤ), m ≠ 0 → m • (∑ i, a i • (n • P i)) = 0 → a = 0) ∧
      (∀ A, A ≠ 0 → bernardiActualPoint W p.val A ∈ H → valid A) ∧
      let marked := fun A : (W.map (Int.castRingHom ℚ)).Point =>
        A ≠ 0 ∧ bernardiActualPoint W p.val A ∈ H ∧ valid A ∧
        ∀ q : ↥bad, bernardiActualPoint W q.val.val A ∈ J q ∧ U13MarkPole W q.val A
      (∀ i, marked (n • P i)) ∧ (∀ i j, marked (n • P i + n • P j))

theorem fusionRec043CommonOf043
    (unit043 : ∀ {K : Type} [NormedField K],
      (∀ a b : K, ‖a+b‖ ≤ max ‖a‖ ‖b‖) →
      ∀ (q σ d : K → K) (t : K), t ≠ 0 →
      ‖q t - t‖ < ‖t‖ → ‖σ (q t) - q t‖ < ‖q t‖ →
      (∃ u : K, ‖u‖ = 1 ∧ d t = t * u) →
      ‖d t‖ = ‖t‖ ∧ ‖q t‖ = ‖t‖ ∧ ‖σ (q t)‖ = ‖q t‖ ∧
        d t ≠ 0 ∧ q t ≠ 0 ∧ σ (q t) ≠ 0 ∧ ‖σ (q t) / d t‖ = 1)
    (W : WeierstrassCurve.Affine ℤ) (p : Nat.Primes) (hW : W.Δ ≠ 0)
    {R : PowerSeries ℚ} (d : SigmaFormalChart (bernardiCurve W) R)
    {I : Type*} [Fintype I] (P : I → (W.map (Int.castRingHom ℚ)).Point)
    (hi : ∀ (a : I → ℤ) (m : ℤ), m ≠ 0 → m • (∑ i, a i • P i) = 0 → a = 0) :
    FusionRec043Common W p d P := by
  unfold FusionRec043Common
  letI top : ∀ w, TopologicalSpace (bernardiFibre W w) := rankProjectiveTopology W
  let F := PowerSeries.map (algebraMap ℚ ℚ_[p.val]) R + C ((W.b₂ : ℚ_[p.val]) / 12)
  let σ := bernardiSum F
  let den := fun A : (W.map (Int.castRingHom ℚ)).Point => Nat.sqrt (bernardiX A).den
  let D := fun A => (den A : ℚ_[p.val])
  let z := fun A => bernardiActualLog W p.val d (bernardiActualPoint W p.val A)
  let valid := fun A => 0 < den A ∧ (bernardiX A).den = den A ^ 2 ∧
    D A ≠ 0 ∧ z A ≠ 0 ∧ σ (z A) ≠ 0 ∧
    (D A).valuation = (z A).valuation ∧ (z A).valuation = (σ (z A)).valuation ∧
    ‖σ (z A) / D A‖ = 1 ∧ (σ (z A) / D A).valuation = 0 ∧
    SeriesValue (z A) (bernardiSeries F) (σ (z A))
  obtain ⟨B,oB,zB,base⟩ := u13_actual_denominator_valuation W p hW
  obtain ⟨V,oV,zV,strict⟩ := u13_actual_shift_sigma_strict W p hW d
  obtain ⟨bad,H,J,n,good,sub,opened,inf,fin,idx,ball,prop,hn,independent,single,pair⟩ :=
    u13_actual_common_marks W p hW d P hi (B ∩ V) ((oB.inter oV).mem_nhds ⟨zB,zV⟩)
  have val {a b : ℚ_[p.val]} (ha : a ≠ 0) (hb : b ≠ 0) (eq : ‖a‖ = ‖b‖) :
      a.valuation = b.valuation := by
    have hp : (0 : ℝ) < p.val := by exact_mod_cast p.property.pos
    have hp1 : (p.val : ℝ) ≠ 1 := by exact_mod_cast p.property.ne_one
    rwa [Padic.norm_eq_zpow_neg_valuation ha,Padic.norm_eq_zpow_neg_valuation hb,
      zpow_right_inj₀ hp hp1,neg_inj] at eq
  have point (A : (W.map (Int.castRingHom ℚ)).Point) (ha : A ≠ 0)
      (hA : bernardiActualPoint W p.val A ∈ H) : valid A := by
    obtain ⟨_,_,_,_,_,pos,sq,_,_,u,eq,hu⟩ := base A ha (sub hA).1
    obtain ⟨ht,hq,_,series,hs,_⟩ := strict A ha (sub hA).2
    let t := -(bernardiX A : ℚ_[p.val]) / (bernardiY A : ℚ_[p.val])
    obtain ⟨ed,ez,es,nd,nz,ns,un⟩ := unit043 (K := ℚ_[p.val]) Padic.nonarchimedean
      (fun _ => z A) σ (fun _ => D A) t ht hq hs ⟨u,hu,eq⟩
    have vd : (D A).valuation = (z A).valuation := val nd nz (ed.trans ez.symm)
    have vs : (z A).valuation = (σ (z A)).valuation := val nz ns es.symm
    refine ⟨pos,sq,nd,nz,ns,vd,vs,un,?_,series⟩
    rw [div_eq_mul_inv,Padic.valuation_mul ns (inv_ne_zero nd),Padic.valuation_inv,
      vd,vs,add_neg_cancel]
  refine ⟨bad,H,J,n,good,opened,inf,fin,idx,ball,prop,hn,independent,point,?_⟩
  intro marked
  exact ⟨fun i => ⟨(single i).1,(single i).2.1,point _ (single i).1 (single i).2.1,
            (single i).2.2⟩,
         fun i j => ⟨(pair i j).1,(pair i j).2.1,point _ (pair i j).1 (pair i j).2.1,
            (pair i j).2.2⟩⟩

theorem fusionRec043Common (W : WeierstrassCurve.Affine ℤ) (p : Nat.Primes)
    (hW : W.Δ ≠ 0) {R : PowerSeries ℚ} (d : SigmaFormalChart (bernardiCurve W) R)
    {I : Type*} [Fintype I] (P : I → (W.map (Int.castRingHom ℚ)).Point)
    (hi : ∀ (a : I → ℤ) (m : ℤ), m ≠ 0 → m • (∑ i, a i • P i) = 0 → a = 0) :
    FusionRec043Common W p d P :=
  fusionRec043CommonOf043 recovery043_unit W p hW d P hi

#print axioms fusionRec043CommonOf043
#print axioms fusionRec043Common
end Q484.Height
