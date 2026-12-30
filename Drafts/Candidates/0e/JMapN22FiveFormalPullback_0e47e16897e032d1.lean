import JMapN22FiveFormalUnit
import Q484.CrystalFull.JetModelUniversal
import Q484.Crystal.TraceTransportPowerSystem
import Q484.CrystalFull.TransportCrystalPullback
import Q484.Crystal.TraceTransportPowerComplete

open Q484.Crystal Q484.CrystalFull MvPowerSeries

set_option maxHeartbeats 8500000 in
theorem Q484.CrystalFull.n22FiveFormalPullback :
open Q484.Crystal Q484.CrystalFull MvPowerSeries in
∀ (R K : Type) [CommRing R] [NormedField K] [CharZero K]
  (p r : ℕ) [Fact p.Prime] [Algebra ℤ_[p] R]
  [IsAdicComplete (Ideal.span {(p:R)}) R]
  (J₀ : WeierstrassCurve R) [J₀.IsElliptic] (hq : 1 < p^r)
  (hc : ∀ x : R, x^(p^r)-x ∈ Ideal.span {(p:R)})
  (hu : ¬ IsUnit (p:MvPowerSeries (Fin 5) R)) (f : R →+* K) (_hf : Function.Injective f),
  letI : IsAdicComplete (Ideal.span {(p:MvPowerSeries (Fin 5) R)}) (MvPowerSeries (Fin 5) R) := trace_transport_power_complete R (Fin 5) p
  let A := jetModelUniversal J₀
  let φ := (MvPowerSeries.expand (σ := Fin 5) (R := R) (p^r) (Nat.ne_of_gt (Nat.zero_lt_one.trans hq))).toRingHom
  n22FiveFormalCurve J₀ 1 = A ∧ n22FiveFormalCurve J₀ (p^r) = A.map φ ∧
  IsUnit (n22FiveFormalCurve J₀ 1).Δ ∧ IsUnit (n22FiveFormalCurve J₀ (p^r)).Δ ∧
  ∃ F : Matrix (Fin 2) (Fin 2) (MvPowerSeries (Fin 5) R),
    (∀ G, CrystalFrobPullback p r A (A.map φ) G ↔ G = F) ∧
    let G := F.map (MvPowerSeries.map f)
    let M := fun i : Fin 5 => (traceCompleteConnection A hu
      ((pderiv i : Derivation R (MvPowerSeries (Fin 5) R) (MvPowerSeries (Fin 5) R)).restrictScalars ℤ_[p])).map
        (MvPowerSeries.map f)
    (∀ i, (M i).trace = 0) ∧
      ∀ i : Fin 5, G.map (pderiv i) =
        ((((p^r:ℕ) : MvPowerSeries (Fin 5) K)*X i^(p^r-1)) •
          (M i).map (expand (σ := Fin 5) (R := K) (p^r) (Nat.ne_of_gt (Nat.zero_lt_one.trans hq)))) * G - G * M i := by
  intro R K _ _ _ p r _ _ _ J₀ _ hq hc hu f hf
  letI : IsAdicComplete (Ideal.span {(p:MvPowerSeries (Fin 5) R)}) (MvPowerSeries (Fin 5) R) :=
    trace_transport_power_complete R (Fin 5) p
  have units := n22FiveFormalUnitPair J₀ (p^r) (Nat.zero_lt_one.trans hq)
  have rel := trace_transport_power_related (jetModelUniversal J₀) r hq hc
  refine ⟨?_, ?_, units.1, units.2, rel.matrix hu, ?_, ?_⟩
  · ext1 <;> simp [n22FiveFormalCurve, jetModelUniversal]
  · ext1 <;> simp [n22FiveFormalCurve, jetModelUniversal, WeierstrassCurve.map,
      MvPowerSeries.expand_C, MvPowerSeries.expand_X]
  · intro G
    exact crystalFrobPullback_iff rel hu G
  · exact trace_transport_power_system (jetModelUniversal J₀) hu r hq f hf hc
