import Q484.HeightGrid.JetSeries
import Q484.JointCrystal.Entry75JinMarkedCut
namespace Q484.HeightGrid
open Q484.Height Q484.Tensor
open PowerSeries Q484.HeightGrid Q484.HeightDisk Q484.Crystal Q484.CrystalFull
open scoped Classical
variable {K L : Type} [NormedField K] [CharZero K] [NontriviallyNormedField L] [CharZero L]
  [CompleteSpace L] [IsUltrametricDist L]
set_option maxHeartbeats 2600000
variable {k : Type} [Field k] [DecidableEq k] [DecidableEq K]
theorem n17JinPointShift (D₀ : WeierstrassCurve k) (M : WeierstrassCurve K) {N : ℕ}
    (e : killedBy N M.toAffine.Point ≃+ killedBy N D₀.toAffine.Point)
    (β : D₀.toAffine.Point → K) (law : JetModelSlopeLaw D₀ M e β)
    (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    (f : K →+* ℂ) (g : K →+* L) (g₂ g₃ : K) (Λ : PeriodPair)
    {S A ζ : ℂ → ℂ} (d : SlopeDisc S A Λ.weierstrassP Λ.derivWeierstrassP ζ ⊤)
    (simple : ∀ w, S w = 0 → deriv S w ≠ 0)
    (zero : ∀ w ∈ Λ.lattice, S w = 0)
    (dz : ∀ w, S w ≠ 0 → HasDerivAt ζ (-Λ.weierstrassP w) w)
    (hf₂ : f g₂ = Λ.g₂) (hf₃ : f g₃ = Λ.g₃)
    (pos : 0 < N) (cop : ¬ p ∣ N) (card : Nat.card {P : D₀.toAffine.Point // N • P = 0} = N^2)
    (P : D₀.toAffine.Point) (kill : N • P = 0) (nz : P ≠ 0)
    (x y : K)
    (ex : x = affineCoords M.toAffine (jetLabelPoint e P) false + M.b₂/12)
    (ey : y = 2*affineCoords M.toAffine (jetLabelPoint e P) true +
      M.a₁*affineCoords M.toAffine (jetLabelPoint e P) false + M.a₃)
    [(M.map g).IsElliptic] (W T : PowerSeries L)
    (h1 : ‖g M.a₁‖ ≤ 1) (h2 : ‖g M.a₂‖ ≤ 1) (h3 : ‖g M.a₃‖ ≤ 1)
    (h4 : ‖g M.a₄‖ ≤ 1) (h6 : ‖g M.a₆‖ ≤ 1)
    (hw : LongWEquation (M.map g) W)
    (hflow : derivative (X*T) = PowerSeries.subst (X*T) (longField (M.map g) W))
    {I J : Type} (s : K) (i : MarkIndex I J) (pt : MarkParam I J → L) (hg₂ : g g₂ = (M.map g).c₄/12) (hg₃ : g g₃ = (M.map g).c₆/216)
    (hq : ‖g s * pt (.inl i)‖ ≤ ((p:ℝ)^6)⁻¹)
    (z t : ℂ) (hs : S z ≠ 0)
    (fx : f x = Λ.weierstrassP z) (fy : f y = Λ.derivWeierstrassP z)
    (fb : f (β P) = t - ζ z)
    (D : WeierstrassCurve.Affine ℂ) (u : ℂ →+ D.Point)
    (aff : ∀ w, S w ≠ 0 → ∃ he, u w = WeierstrassCurve.Affine.Point.some
      (Λ.weierstrassP w) (Λ.derivWeierstrassP w/2) he)
    (d1 : D.a₁ = 0) (d2 : D.a₂ = 0) (d3 : D.a₃ = 0)
    (Y : M.toAffine.Point)
    (move : jetPointMap M g Y = jetPointMap M g (jetLabelPoint e P) +
      longGroupPoint (M.map g) W T (g s * pt (.inl i))) :
    g ((p:K)^3 * (affineCoords M.toAffine Y false + M.b₂/12)) =
      (p:L)^3 * jetShift (initialX (g x) (g y) (g (β P)) (g g₂)) (g s * pt (.inl i)) 0 := by
  have label := (longShiftLabel D₀ M e β law p f g g₂ g₃ Λ d simple zero dz hf₂ hf₃
    pos cop card P kill nz x y ex ey W T h1 h2 h3 h4 h6 hw hflow (g s * pt (.inl i))
    hg₂ hg₃ hq z t hs fx fy fb D u aff d1 d2 d3).2.1
  rw [← move,jetPointMap_coords] at label
  have em : (M.map g).b₂ = g M.b₂ := by
    simp only [WeierstrassCurve.b₂,map_add,map_pow,map_mul,map_ofNat]
    <;> rfl
  rw [map_mul,map_pow,map_natCast,map_add,map_div₀,map_ofNat,← em,← label]

end Q484.HeightGrid
