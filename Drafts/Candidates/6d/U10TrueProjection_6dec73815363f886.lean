import Q484.General.PolynomialH
import Q484.Local.PlaceIndex

namespace Q484.OneEquation

theorem u10TrueProjection :
  ∀ {K L F Vars V J : Type} [Field K] [Field L] [Algebra K L] [NormedField F] [Algebra K F]
  (Kv : V → Type) [∀ v, NormedField (Kv v)]
  (embed : ∀ v, L →+* Kv v) (point : ∀ v, Vars → Kv v)
  (Γp : Vars → F) (τ : V → L →ₐ[K] F) (lift : ∀ v, Kv v →+* F)
  (tensor : J → MvPolynomial Vars K) (h₀ : J → K),
  (∀ v, Isometry (lift v)) →
  (∀ v z, lift v (embed v z) = τ v z) →
  (∀ v, lift v ∘ point v = Γp) →
  (∀ j, MvPolynomial.eval₂Hom (algebraMap K F) Γp (tensor j) = algebraMap K F (h₀ j)) →
  (∀ v j, MvPolynomial.eval (point v)
    (MvPolynomial.map (embed v) (MvPolynomial.map (algebraMap K L) (tensor j))) =
    embed v (algebraMap K L (h₀ j))) ∧
  (∀ v (z : L) (P : MvPolynomial Vars L),
    ‖embed v z - MvPolynomial.eval (point v) (MvPolynomial.map (embed v) P)‖ =
    ‖τ v z - MvPolynomial.eval₂Hom (τ v).toRingHom Γp P‖) := by
  intro K L F Vars V J _ _ _ _ _ Kv _ embed point Γp τ lift tensor h₀ hi hl hp ht
  have transport (v : V) (P : MvPolynomial Vars L) :
      lift v (MvPolynomial.eval (point v) (MvPolynomial.map (embed v) P)) =
        MvPolynomial.eval₂Hom (τ v).toRingHom Γp P := by
    have hc : (lift v).comp (embed v) = (τ v).toRingHom := RingHom.ext (hl v)
    have hpoint : (fun i => lift v (point v i)) = Γp := hp v
    rw [MvPolynomial.eval_map (embed v) (point v) P]
    change lift v (MvPolynomial.eval₂Hom (embed v) (point v) P) = _
    rw [MvPolynomial.map_eval₂Hom (embed v) (point v) (lift v) P, hc, hpoint]
  constructor
  · intro v j
    apply (hi v).injective
    have hc : (τ v).toRingHom.comp (algebraMap K L) = algebraMap K F :=
      RingHom.ext (τ v).commutes
    rw [transport, MvPolynomial.eval₂Hom_map_hom, hc, ht, hl, (τ v).commutes]
  · intro v z P
    have hn (y : Kv v) : ‖lift v y‖ = ‖y‖ :=
      (hi v).norm_map_of_map_zero (map_zero _) y
    rw [← hn, map_sub, hl, transport]

end Q484.OneEquation
