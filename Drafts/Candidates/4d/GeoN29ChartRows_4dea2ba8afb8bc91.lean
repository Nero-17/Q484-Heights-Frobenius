import Q484.Crystal.ExceptionNeroChartOriginUnique
import Q484.Crystal.ExceptionNeroOriginActual23
import Q484.Crystal.ExceptionNeroOriginKunneth23
import Q484.Crystal.ExceptionNeroFirstCrystalRing

open scoped TensorProduct
open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open WeierstrassCurve.Affine Q484.Geometry
namespace Q484.Crystal.NeroFirstCopy
set_option maxHeartbeats 3200000

theorem chartOriginUniqueCrystalRows {L K H : Type} [Field L] [DecidableEq L] [IsAlgClosed L] [Infinite L]
  [Field K] [AddCommGroup H] [Module K H]
  [CharP L 3] (W : WeierstrassCurve L) [W.IsElliptic] [Infinite W.toAffine.Point]
  {A : Over (Spec (CommRingCat.of L))} [GrpObj A] [LocallyOfFiniteType A.hom]
  [AlgebraicGeometry.IsReduced A.left] [IsSeparated A.hom]
    (hW : W = ⟨0,0,0,-1,0⟩) (u : L) (hu : u^2 = -1)
    (iso : Over.mk (Spec.algebraMap L W.toAffine.CoordinateRing) ≅
      Over.mk ((exceptionNeroOriginOpen A).ι ≫ A.hom))
    (formula : ∀ {x y u v : L} (p : W.toAffine.Nonsingular x y) (q : W.toAffine.Nonsingular u v),
      x ≠ u → ∀ r : W.toAffine.Nonsingular (W.toAffine.addX x u ((y - v) / (x - u)))
        (W.toAffine.addY x u y ((y - v) / (x - u))),
      traceSpecSome W.toAffine (exceptionNeroOriginChart W.toAffine iso) r =
        traceSpecSome W.toAffine (exceptionNeroOriginChart W.toAffine iso) p *
        traceSpecSome W.toAffine (exceptionNeroOriginChart W.toAffine iso) q)
    (F : (Over (Spec (.of L)))ᵒᵖ ⥤ ModuleCat.{0} K)
    (x : F.obj (Opposite.op A) ≃ₗ[K] H)
    (primitive : (F.map (MonObj.mul : A ⊗ A ⟶ A).op).hom =
      (F.map (fst A A).op).hom + (F.map (snd A A).op).hom)
    [CharZero K] [Nontrivial H] {D : Type} [DivisionRing D] [Algebra ℚ D] [FiniteDimensional ℚ D]
    (i : traceEndRing W.toAffine →+* D) (e : (traceEndRing W.toAffine ⊗[ℤ] ℚ) ≃+ D)
    (agree : ∀ s, e (s ⊗ₜ[ℤ] (1 : ℚ)) = i s)
    (dim : Module.finrank ℚ D = 4)
    (b : Module.Basis (Fin 2) K H) :
    ∃! p : Dᵐᵒᵖ →+* Module.End K H, (∃ pt : ((𝟙_ (Over (Spec (CommRingCat.of L)))) ⟶ A) ≃* Multiplicative W.toAffine.Point,
      Function.Injective p ∧
      (∀ (P : W.toAffine.Point) (hP : P ≠ 0),
        pt (exceptionNeroSpecPoints L W.toAffine.CoordinateRing (traceAffinePoints W.toAffine ⟨P,hP⟩) ≫ exceptionNeroOriginChart W.toAffine iso) =
          Multiplicative.ofAdd P) ∧
      ∀ s : traceEndRing W.toAffine, ∃ c : A ⟶ A,
        (∀ q : (𝟙_ (Over (Spec (CommRingCat.of L)))) ⟶ A, (pt (q ≫ c)).toAdd = s.val (pt q).toAdd) ∧
        specialN7Read F x x c = p (MulOpposite.op (i s))) ∧
      ∃ R : D →ₐ[ℚ] Matrix (Fin 2) (Fin 2) K, Function.Injective R ∧
        ∀ d, R d = (LinearMap.toMatrix b b (p (MulOpposite.op d))).transpose := by
  obtain ⟨p, hp, uniq⟩ := chartOriginUnique W hW u hu iso formula F x primitive i e agree dim
  refine ⟨p, ⟨hp, ?_⟩, fun q hq => uniq q hq.1⟩
  obtain ⟨pt, inj, _⟩ := hp
  exact firstCrystalRing b p inj

theorem chartOriginActual23CrystalRows {L K H : Type} [Field L] [DecidableEq L] [IsAlgClosed L] [Infinite L]
  [Field K] [AddCommGroup H] [Module K H]
  [CharP L 3] (W : WeierstrassCurve L) [W.IsElliptic] [Infinite W.toAffine.Point]
  {A : Over (Spec (CommRingCat.of L))} [GrpObj A] [LocallyOfFiniteType A.hom]
  [AlgebraicGeometry.IsReduced A.left] [IsSeparated A.hom]
    (hW : W = ⟨0,0,0,-1,0⟩) (u : L) (hu : u^2 = -1)
    (j : Over.mk (Spec.algebraMap L W.toAffine.CoordinateRing) ⟶ A) [IsOpenImmersion j.left]
    (image : ∀ g : (𝟙_ (Over (Spec (CommRingCat.of L)))) ⟶ A, pointSupport A g ∈ Set.range j.left ↔ g ≠ 1)
    (formula : ∀ {x y u v : L} (p : W.toAffine.Nonsingular x y) (q : W.toAffine.Nonsingular u v),
      x ≠ u → ∀ r : W.toAffine.Nonsingular (W.toAffine.addX x u ((y - v) / (x - u)))
        (W.toAffine.addY x u y ((y - v) / (x - u))),
      traceSpecSome W.toAffine (j) r =
        traceSpecSome W.toAffine (j) p *
        traceSpecSome W.toAffine (j) q)
    (F : (Over (Spec (.of L)))ᵒᵖ ⥤ ModuleCat.{0} K)
    (x : F.obj (Opposite.op A) ≃ₗ[K] H)
    (primitive : (F.map (MonObj.mul : A ⊗ A ⟶ A).op).hom =
      (F.map (fst A A).op).hom + (F.map (snd A A).op).hom)
    [CharZero K] [Nontrivial H] {D : Type} [DivisionRing D] [Algebra ℚ D] [FiniteDimensional ℚ D]
    (i : traceEndRing W.toAffine →+* D) (e : (traceEndRing W.toAffine ⊗[ℤ] ℚ) ≃+ D)
    (agree : ∀ s, e (s ⊗ₜ[ℤ] (1 : ℚ)) = i s)
    (dim : Module.finrank ℚ D = 4)
    (b : Module.Basis (Fin 2) K H) :
    ∃! p : Dᵐᵒᵖ →+* Module.End K H, (∃ pt : ((𝟙_ (Over (Spec (CommRingCat.of L)))) ⟶ A) ≃* Multiplicative W.toAffine.Point,
      Function.Injective p ∧
      (∀ (P : W.toAffine.Point) (hP : P ≠ 0),
        pt (exceptionNeroSpecPoints L W.toAffine.CoordinateRing (traceAffinePoints W.toAffine ⟨P,hP⟩) ≫ j) =
          Multiplicative.ofAdd P) ∧
      ∀ s : traceEndRing W.toAffine, ∃ c : A ⟶ A,
        (∀ q : (𝟙_ (Over (Spec (CommRingCat.of L)))) ⟶ A, (pt (q ≫ c)).toAdd = s.val (pt q).toAdd) ∧
        specialN7Read F x x c = p (MulOpposite.op (i s))) ∧
      ∃ R : D →ₐ[ℚ] Matrix (Fin 2) (Fin 2) K, Function.Injective R ∧
        ∀ d, R d = (LinearMap.toMatrix b b (p (MulOpposite.op d))).transpose := by
  obtain ⟨p, hp, uniq⟩ := chartOriginActual23 W hW u hu j image formula F x primitive i e agree dim
  refine ⟨p, ⟨hp, ?_⟩, fun q hq => uniq q hq.1⟩
  obtain ⟨pt, inj, _⟩ := hp
  exact firstCrystalRing b p inj

theorem chartOriginKunneth23CrystalRows {L K H : Type} [Field L] [DecidableEq L] [IsAlgClosed L] [Infinite L]
  [Field K] [AddCommGroup H] [Module K H]
  [CharP L 3] (W : WeierstrassCurve L) [W.IsElliptic] [Infinite W.toAffine.Point]
  {A : Over (Spec (CommRingCat.of L))} [GrpObj A] [LocallyOfFiniteType A.hom]
  [AlgebraicGeometry.IsReduced A.left] [IsSeparated A.hom]
    (hW : W = ⟨0,0,0,-1,0⟩) (u : L) (hu : u^2 = -1)
    (j : Over.mk (Spec.algebraMap L W.toAffine.CoordinateRing) ⟶ A) [IsOpenImmersion j.left]
    (image : ∀ g : (𝟙_ (Over (Spec (CommRingCat.of L)))) ⟶ A, pointSupport A g ∈ Set.range j.left ↔ g ≠ 1)
    (formula : ∀ {x y u v : L} (p : W.toAffine.Nonsingular x y) (q : W.toAffine.Nonsingular u v),
      x ≠ u → ∀ r : W.toAffine.Nonsingular (W.toAffine.addX x u ((y - v) / (x - u)))
        (W.toAffine.addY x u y ((y - v) / (x - u))),
      traceSpecSome W.toAffine (j) r =
        traceSpecSome W.toAffine (j) p *
        traceSpecSome W.toAffine (j) q)
    (F : (Over (Spec (.of L)))ᵒᵖ ⥤ ModuleCat.{0} K)
    (x : F.obj (Opposite.op A) ≃ₗ[K] H)
    (point : Subsingleton (F.obj (Opposite.op (𝟙_ (Over (Spec (.of L)))))))
    (span : LinearMap.range (F.map (fst A A).op).hom ⊔
      LinearMap.range (F.map (snd A A).op).hom = ⊤)
    [CharZero K] [Nontrivial H] {D : Type} [DivisionRing D] [Algebra ℚ D] [FiniteDimensional ℚ D]
    (i : traceEndRing W.toAffine →+* D) (e : (traceEndRing W.toAffine ⊗[ℤ] ℚ) ≃+ D)
    (agree : ∀ s, e (s ⊗ₜ[ℤ] (1 : ℚ)) = i s)
    (upper : Module.finrank ℚ D ≤ 4)
    (b : Module.Basis (Fin 2) K H) :
    ∃! p : Dᵐᵒᵖ →+* Module.End K H, (∃ pt : ((𝟙_ (Over (Spec (CommRingCat.of L)))) ⟶ A) ≃* Multiplicative W.toAffine.Point,
      Function.Injective p ∧
      (∀ (P : W.toAffine.Point) (hP : P ≠ 0),
        pt (exceptionNeroSpecPoints L W.toAffine.CoordinateRing (traceAffinePoints W.toAffine ⟨P,hP⟩) ≫ j) =
          Multiplicative.ofAdd P) ∧
      ∀ s : traceEndRing W.toAffine, ∃ c : A ⟶ A,
        (∀ q : (𝟙_ (Over (Spec (CommRingCat.of L)))) ⟶ A, (pt (q ≫ c)).toAdd = s.val (pt q).toAdd) ∧
        specialN7Read F x x c = p (MulOpposite.op (i s))) ∧
      ∃ R : D →ₐ[ℚ] Matrix (Fin 2) (Fin 2) K, Function.Injective R ∧
        ∀ d, R d = (LinearMap.toMatrix b b (p (MulOpposite.op d))).transpose := by
  obtain ⟨p, hp, uniq⟩ := chartOriginKunneth23 W hW u hu j image formula F x point span i e agree upper
  refine ⟨p, ⟨hp, ?_⟩, fun q hq => uniq q hq.1⟩
  obtain ⟨pt, inj, _⟩ := hp
  exact firstCrystalRing b p inj

end Q484.Crystal.NeroFirstCopy
