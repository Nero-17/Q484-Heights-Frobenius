import Mathlib

namespace Q484.Height.GeoN29

theorem shortSign {k L R S : Type} [Field k] [Field L] [CommRing R] [Algebra k L]
    (E : WeierstrassCurve k) (W : S → WeierstrassCurve R) (f : R →+* L) (s : S)
    (same : (W s).map f = E.map (algebraMap k L)) :
    -(f (W s).a₁ ^ 2 + 4 * f (W s).a₂) / 12 = -(algebraMap k L (E.b₂ / 12)) := by
  have h := congrArg (fun C : WeierstrassCurve L => C.b₂) same
  change ((W s).map f).b₂ = (E.map (algebraMap k L)).b₂ at h
  rw [WeierstrassCurve.map_b₂, WeierstrassCurve.map_b₂] at h
  rw [map_div₀, map_ofNat, ← h, WeierstrassCurve.b₂, map_add, map_pow,
    map_mul, map_ofNat, neg_div]

end Q484.Height.GeoN29
