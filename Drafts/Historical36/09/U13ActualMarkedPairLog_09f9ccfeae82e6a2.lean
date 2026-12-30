import U13ActualMarkedUnit
import Q484.Unnumbered20.ShortZero

namespace Q484.Height
open PowerSeries Q484.Signed Filter Topology
local instance u13PairPrime (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩
set_option maxHeartbeats 3500000
set_option maxRecDepth 8192

private theorem markedPairShrink {G K : Type} [AddCommGroup G] [TopologicalSpace G]
    [Add K] (l : G → K) (U : Set G) (oU : IsOpen U) (zU : 0 ∈ U)
    (cont : ContinuousAt (fun z : G × G => z.1 + z.2) 0)
    (law : ∀ᶠ z : G × G in 𝓝 0, l (z.1 + z.2) = l z.1 + l z.2) :
    ∃ V : Set G, IsOpen V ∧ 0 ∈ V ∧ V ⊆ U ∧
      ∀ x ∈ V, ∀ y ∈ V, x+y ∈ U ∧ l (x+y) = l x + l y := by
  have add : Tendsto (fun z : G × G => z.1 + z.2) (𝓝 0) (𝓝 0) := by
    change Tendsto (fun z : G × G => z.1 + z.2) (𝓝 0) (𝓝 ((0 : G)+0)) at cont
    rwa [zero_add] at cont
  have h : {z : G × G | z.1 + z.2 ∈ U ∧ l (z.1+z.2) = l z.1 + l z.2} ∈
      𝓝 ((0 : G),(0 : G)) := inter_mem (add (oU.mem_nhds zU)) law
  rw [nhds_prod_eq] at h
  obtain ⟨A,hA,B,hB,sub⟩ := Filter.mem_prod_iff.mp h
  obtain ⟨V,hV,oV,zV⟩ := mem_nhds_iff.mp (inter_mem (oU.mem_nhds zU) (inter_mem hA hB))
  exact ⟨V,oV,zV,fun _ h => (hV h).1,fun x hx y hy =>
    @sub (x,y) ⟨(hV hx).2.1,(hV hy).2.2⟩⟩

theorem u13_actual_marked_pair_log (W : WeierstrassCurve.Affine ℤ)
    (p : Nat.Primes) (hW : W.Δ ≠ 0)
    {R : PowerSeries ℚ} (d : SigmaFormalChart (bernardiCurve W) R) :
    letI top : ∀ w, TopologicalSpace (bernardiFibre W w) := rankProjectiveTopology W
    let F := PowerSeries.map (algebraMap ℚ ℚ_[p.val]) R + C ((W.b₂ : ℚ_[p.val]) / 12)
    let σ := bernardiSum F
    let den := fun A : (W.map (Int.castRingHom ℚ)).Point => Nat.sqrt (bernardiX A).den
    let D := fun A => (den A : ℚ_[p.val])
    let t := fun A : (W.map (Int.castRingHom ℚ)).Point =>
      -(bernardiX A : ℚ_[p.val]) / (bernardiY A : ℚ_[p.val])
    let q := fun A => bernardiActualLog W p.val d (bernardiActualPoint W p.val A)
    ∃ V : Set (bernardiFibre W p), IsOpen V ∧ 0 ∈ V ∧
      ∀ P Q : (W.map (Int.castRingHom ℚ)).Point,
        bernardiActualPoint W p.val P ∈ V →
        bernardiActualPoint W p.val Q ∈ V →
        q (P+Q) = q P + q Q ∧
        (P ≠ 0 → Q ≠ 0 → P+Q ≠ 0 →
          U13MarkedAt F (D P) (t P) (q P) ∧
          U13MarkedAt F (D Q) (t Q) (q Q) ∧
          U13MarkedAt F (D (P+Q)) (t (P+Q)) (q (P+Q)) ∧
          let r := D (P+Q) * σ (q P) * σ (q Q) / (D P * D Q * σ (q P + q Q))
          r ≠ 0 ∧ r.valuation = 0 ∧ ‖r‖ = 1) := by
  letI : ∀ w, TopologicalSpace (bernardiFibre W w) := rankProjectiveTopology W
  let F := PowerSeries.map (algebraMap ℚ ℚ_[p.val]) R + C ((W.b₂ : ℚ_[p.val]) / 12)
  let σ := bernardiSum F
  let den := fun A : (W.map (Int.castRingHom ℚ)).Point => Nat.sqrt (bernardiX A).den
  let D := fun A => (den A : ℚ_[p.val])
  let t := fun A : (W.map (Int.castRingHom ℚ)).Point =>
    -(bernardiX A : ℚ_[p.val]) / (bernardiY A : ℚ_[p.val])
  let q := fun A => bernardiActualLog W p.val d (bernardiActualPoint W p.val A)
  obtain ⟨U,oU,zU,point,ratio⟩ := u13_actual_marked_unit W p hW d
  obtain ⟨cont,law⟩ := rankShortZeroLaw W p hW d
  obtain ⟨V,oV,zV,sub,pair⟩ :=
    markedPairShrink (G := bernardiFibre W p) (bernardiActualLog W p.val d) U oU zU cont law
  refine ⟨V,oV,zV,?_⟩
  intro P Q hp hq
  obtain ⟨sum,eq⟩ := pair _ hp _ hq
  have hs : bernardiActualPoint W p.val (P+Q) ∈ U := by
    rw [map_add]
    exact sum
  have hlog : q (P+Q) = q P + q Q := by
    unfold q
    rw [map_add]
    exact eq
  refine ⟨hlog,?_⟩
  intro np nq ns
  refine ⟨(point P np (sub hp)).2.2.2,(point Q nq (sub hq)).2.2.2,
    (point (P+Q) ns hs).2.2.2,?_⟩
  change let r := D (P+Q) * σ (q P) * σ (q Q) / (D P * D Q * σ (q P + q Q));
         r ≠ 0 ∧ r.valuation = 0 ∧ ‖r‖ = 1
  rw [← hlog]
  exact ratio P Q np nq ns (sub hp) (sub hq) hs

#print axioms u13_actual_marked_pair_log
end Q484.Height
