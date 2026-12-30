import Q484.CrystalFull.TransportDoubleMatrixMap

namespace Q484.Height.GeoN42
open Q484.Crystal
set_option maxHeartbeats 5000000
set_option maxRecDepth 6000

theorem integralMarked : ∀ {R B C T V S U H : Type}
  [CommRing R] [CommRing B] [CommRing C] [CommRing T] [CommRing V] [CommRing S]
  [CommRing U] [CommRing H]
  [Algebra R B] [Algebra R C] [Algebra R T] [Algebra R V] [Algebra R S]
  [Algebra R U] [Algebra R H]
  [Algebra B T] [Algebra C T] [IsScalarTower R B T] [IsScalarTower R C T]
  [Algebra B S] [Algebra C S] [Algebra V S] [Algebra T S] [Algebra C V]
  [IsScalarTower R B S] [IsScalarTower R C S] [IsScalarTower R V S]
  [IsScalarTower R T S] [IsScalarTower R C V]
  [IsScalarTower B T S] [IsScalarTower C T S] [IsScalarTower C V S]
  [Algebra V H] [Algebra B H] [Algebra U H] [Algebra S H] [Algebra B U]
  [IsScalarTower R V H] [IsScalarTower R B H] [IsScalarTower R U H]
  [IsScalarTower R S H] [IsScalarTower R B U]
  [IsScalarTower V S H] [IsScalarTower B S H] [IsScalarTower B U H]
  (a b : C) (c d : B)
  [IsLocalization.Away a T] [IsLocalization.Away b V]
  [IsLocalization.Away (a*b) S] [IsLocalization.Away (algebraMap C V a) S]
  [IsLocalization.Away c S] [IsLocalization.Away d U]
  [IsLocalization.Away (c*d) H] [IsLocalization.Away (algebraMap B U c) H]
  {X Y Z : Type} [CommRing X] [CommRing Y] [CommRing Z] [Algebra R X] [Algebra R Y] [Algebra R Z] [Algebra X Z] [Algebra Y Z] [IsScalarTower R X Z] [IsScalarTower R Y Z]
{R' B' C' T' V' S' U' H' : Type}
  [CommRing R'] [CommRing B'] [CommRing C'] [CommRing T'] [CommRing V'] [CommRing S']
  [CommRing U'] [CommRing H']
  [Algebra R' B'] [Algebra R' C'] [Algebra R' T'] [Algebra R' V'] [Algebra R' S']
  [Algebra R' U'] [Algebra R' H']
  [Algebra B' T'] [Algebra C' T'] [IsScalarTower R' B' T'] [IsScalarTower R' C' T']
  [Algebra B' S'] [Algebra C' S'] [Algebra V' S'] [Algebra T' S'] [Algebra C' V']
  [IsScalarTower R' B' S'] [IsScalarTower R' C' S'] [IsScalarTower R' V' S']
  [IsScalarTower R' T' S'] [IsScalarTower R' C' V']
  [IsScalarTower B' T' S'] [IsScalarTower C' T' S'] [IsScalarTower C' V' S']
  [Algebra V' H'] [Algebra B' H'] [Algebra U' H'] [Algebra S' H'] [Algebra B' U']
  [IsScalarTower R' V' H'] [IsScalarTower R' B' H'] [IsScalarTower R' U' H']
  [IsScalarTower R' S' H'] [IsScalarTower R' B' U']
  [IsScalarTower V' S' H'] [IsScalarTower B' S' H'] [IsScalarTower B' U' H']
  (a' b' : C') (c' d' : B')
  [IsLocalization.Away a' T'] [IsLocalization.Away b' V']
  [IsLocalization.Away (a'*b') S'] [IsLocalization.Away (algebraMap C' V' a') S']
  [IsLocalization.Away c' S'] [IsLocalization.Away d' U']
  [IsLocalization.Away (c'*d') H'] [IsLocalization.Away (algebraMap B' U' c') H']
  {X' Y' Z' : Type} [CommRing X'] [CommRing Y'] [CommRing Z'] [Algebra R' X'] [Algebra R' Y'] [Algebra R' Z'] [Algebra X' Z'] [Algebra Y' Z'] [IsScalarTower R' X' Z'] [IsScalarTower R' Y' Z']
[Algebra R R']
  [Algebra R X'] [Algebra R Y'] [Algebra R Z'] [Algebra R B'] [Algebra R C'] [Algebra R T']
  [Algebra R U'] [Algebra R V'] [Algebra R H']
  [IsScalarTower R R' X'] [IsScalarTower R R' Y'] [IsScalarTower R R' Z']
  [IsScalarTower R R' B'] [IsScalarTower R R' C'] [IsScalarTower R R' T']
  [IsScalarTower R R' U'] [IsScalarTower R R' V'] [IsScalarTower R R' H']

    (hab : IsCoprime a b) (hcd : IsCoprime c d)
    (hab' : IsCoprime a' b') (hcd' : IsCoprime c' d')
    (f : X →ₐ[R] U) (g : Y →ₐ[R] V) (h : Z →ₐ[R] H)
    (hf : ∀ x, h (algebraMap X Z x) = algebraMap U H (f x))
    (hg : ∀ y, h (algebraMap Y Z y) = algebraMap V H (g y))
    (f' : X' →ₐ[R'] U') (g' : Y' →ₐ[R'] V') (h' : Z' →ₐ[R'] H')
    (hf' : ∀ x, h' (algebraMap X' Z' x) = algebraMap U' H' (f' x))
    (hg' : ∀ y, h' (algebraMap Y' Z' y) = algebraMap V' H' (g' y))
    (i : X →ₐ[R] X') (j : Y →ₐ[R] Y') (k : Z →ₐ[R] Z')
    (l : B →ₐ[R] B') (m : C →ₐ[R] C') (n : T →ₐ[R] T')
    (p : U →ₐ[R] U') (q : V →ₐ[R] V') (t : H →ₐ[R] H')
    (hi : ∀ x, k (algebraMap X Z x) = algebraMap X' Z' (i x))
    (hj : ∀ y, k (algebraMap Y Z y) = algebraMap Y' Z' (j y))
    (hl : ∀ x, n (algebraMap B T x) = algebraMap B' T' (l x))
    (hm : ∀ y, n (algebraMap C T y) = algebraMap C' T' (m y))
    (hp : ∀ x, t (algebraMap U H x) = algebraMap U' H' (p x))
    (hq : ∀ y, t (algebraMap V H y) = algebraMap V' H' (q y))
    (sf : ∀ x, f' (i x) = p (f x)) (sg : ∀ y, g' (j y) = q (g y))
    (sh : ∀ z, h' (k z) = t (h z))
    (sl : ∀ x, algebraMap B' U' (l x) = p (algebraMap B U x))
    (sm : ∀ y, algebraMap C' V' (m y) = q (algebraMap C V y))
    (sn : ∀ z, algebraMap S' H' (algebraMap T' S' (n z)) = t (algebraMap S H (algebraMap T S z)))
    {D : Type} (β : D)
    (action : D → ((curveCech R X Y Z).homology →ₗ[R] (curveCech R B C T).homology))
    (marked : action β = transportDoublePull R B C T V S U H a b c d hab hcd f g h hf hg),
    ∀ z : (curveCech R X Y Z).homology,
      (transportPureCover f' g' h' hf' hg').homologyMap PUnit.unit PUnit.unit
        (traceScalarHomologyOfMaps R' i j k hi hj z) =
      transportDoubleRefine R' B' C' T' V' S' U' H' a' b' c' d' hab' hcd'
        (traceScalarHomologyOfMaps R' l m n hl hm (action β z)) := by
  intro R B C T V S U H _ _ _ _ _ _ _ _
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  intro _ _ _ _ _ a b c d _ _ _ _ _ _ _
  intro _ X Y Z _ _ _ _ _ _ _ _ _ _ R' B'
  intro C' T' V' S' U' H' _ _ _ _ _ _ _ _ _ _
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  intro _ _ _ a' b' c' d' _ _ _ _ _ _ _ _ X'
  intro Y' Z' _ _ _ _ _ _ _ _ _ _ _ _ _ _
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hab
  intro hcd hab' hcd' f g h hf hg f' g' h' hf' hg' i j k
  intro l m n p q t hi hj hl hm hp hq sf sg sh sl
  intro sm sn D β action marked z
  have refines (x : (curveCech R B C T).homology) :
      transportDoubleRefine R' B' C' T' V' S' U' H' a' b' c' d' hab' hcd'
        (traceScalarHomologyOfMaps R' l m n hl hm x) =
      traceScalarHomologyOfMaps R' p q t hp hq
        (transportDoubleRefine R B C T V S U H a b c d hab hcd x) := by
    simp only [← LinearEquiv.coe_coe, ← transport_double_cover_eq]
    unfold transportDoubleCover
    exact transport_double_cover_map _ _ _ _ _ _ _ _ _ _ p q t l m n hp hq hl hm sl sm sn x
  rw [refines, marked]
  unfold transportDoublePull
  rw [transport_double_pure_eq]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
  exact transport_double_cover_map f g h hf hg f' g' h' hf' hg' p q t i j k hp hq hi hj sf sg sh z

end Q484.Height.GeoN42
