import Q484.CrystalFull.TransportLineCrystal
open Filter IsLocalRing
namespace Q484.CrystalFull
open MvPowerSeries Matrix Q484.Crystal
variable {σ ι F R : Type*} [CommRing R] [Field F] [CharZero F]
    {K R₀ : Type} [CommRing R₀] [IsDomain R₀] [CharZero R₀] [NormedField K] [CharZero K] [IsUltrametricDist K] [CompleteSpace K]
    [Fintype σ] [Fintype ι]

    {ℓ r : ℕ} [Fact ℓ.Prime] [Algebra ℤ_[ℓ] R₀] [Algebra ℤ_[ℓ] (traceTransportBall K)]
    [IsAdicComplete (Ideal.span {(ℓ:R₀)}) R₀]
    [IsAdicComplete (Ideal.span {(ℓ:MvPowerSeries (Fin 5) R₀)}) (MvPowerSeries (Fin 5) R₀)]
    [IsAdicComplete (Ideal.span {(ℓ:traceTransportBall K)}) (traceTransportBall K)]
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 5500000
set_option maxRecDepth 12000
local notation "Ball" => traceTransportBall K
local notation "emb" => (traceTransportBall K).subtype

theorem actualIntrinsicFromCrystal
    (hq : 1 < ℓ^r) (hpow : ∀ x : R₀, x^(ℓ^r)-x ∈ Ideal.span {(ℓ:R₀)})
    (hx : ¬ IsUnit (ℓ:R₀))
    (hu : ¬ IsUnit (ℓ:MvPowerSeries (Fin 5) R₀)) (hball : ¬ IsUnit (ℓ:traceTransportBall K))
    (f : R₀ →+* K) (hf : ∀ x, ‖f x‖ ≤ 1) (inj : Function.Injective f)
    (hℓ : 1 < (ℓ:ℝ)) (hπ : ‖(ℓ:K)‖ = 1/(ℓ:ℝ))
    (L : WeierstrassCurve R₀) [L.IsElliptic]
    (H H' : WeierstrassCurve (traceTransportBall K)) [H.IsElliptic] [H'.IsElliptic]
    (hs : H.map (residue _) = L.map ((residue Ball).comp (f.codRestrict Ball hf)))
    (ht : H'.map (residue _) = L.map ((residue Ball).comp (f.codRestrict Ball hf))) :
    ∀ l : TraceFrobRelated ℓ 0 H H',
      TransportLineIntrinsic H H' (traceGauge (transportShortEntry H') *
        (l.matrix hball).map emb * traceGauge (-transportShortEntry H)) := by
  intro l
  obtain ⟨T,hT,det,event⟩ := transportLineCrystal hq hpow hx hu hball f hf inj hℓ hπ L H H' hs ht
  obtain ⟨n,a,b,ha,e⟩ := event.exists
  have ab : (a.matrix hball).map emb = (b.matrix hball).map emb * (l.matrix hball).map emb := by
    rw [l.compose b a hball (by omega), Matrix.map_mul]
  have du : IsUnit T.det := by
    by_contra h
    rw [Matrix.det_nonsing_inv, Ring.inverse_non_unit _ h] at det
    exact zero_ne_one det
  let S := traceGauge (transportShortEntry H') * (l.matrix hball).map emb *
    traceGauge (-transportShortEntry H)
  have cancel (x : K) (D : Matrix (Fin 2) (Fin 2) K) :
      traceGauge (-x) * (traceGauge x * D) = D := by
    rw [← mul_assoc, trace_gauge_neg_mul, one_mul]
  have eq : (a.matrix hball).map emb * traceGauge (-transportShortEntry H) =
      (a.matrix hball).map emb * traceGauge (-transportShortEntry H) * T⁻¹ * S := by
    rw [e, ab]
    unfold S
    simp only [mul_assoc, cancel]
  have gauge : IsUnit (traceGauge (-transportShortEntry H)) := by
    exact ⟨⟨_, traceGauge (transportShortEntry H), trace_gauge_neg_mul _, trace_gauge_mul_neg _⟩, rfl⟩
  obtain ⟨U,hU⟩ := ha.mul gauge
  rw [← hU] at eq
  have aux := congrArg (fun X => U.inv * X) eq
  simp only [← mul_assoc, U.inv_val, one_mul] at aux
  have final : T = S := by
    calc
      T = T * 1 := (mul_one _).symm
      _ = T * (T⁻¹ * S) := congrArg (T * ·) aux
      _ = S := by rw [← mul_assoc, Matrix.mul_nonsing_inv T du, one_mul]
  rw [final] at hT
  exact hT
end Q484.CrystalFull
