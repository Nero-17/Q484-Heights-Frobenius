import U8ActualVectorAcceptRows
import Q484.MixedFull.GridSectionJets
import Q484.MixedFull.CenterCharacter

open Q484.General
open CategoryTheory AlgebraicGeometry NumberField Finset IsDedekindDomain Q484.Readout Q484.Geometry Q484.Local Q484.Division Q484.Main Q484.Mixed Q484.Projection.ProjectiveChart
open scoped CategoryTheory.MonObj Classical NumberField Fin.CommRing
namespace Q484.Mixed
set_option maxHeartbeats 6000000

theorem u8SameOffsetGridCharacter :
open CategoryTheory AlgebraicGeometry NumberField Finset IsDedekindDomain Q484.General Q484.Readout Q484.Geometry Q484.Local Q484.Division Q484.Main Q484.Mixed Q484.Projection.ProjectiveChart in
open scoped CategoryTheory.MonObj Classical NumberField Fin.CommRing in
∀ {K I L : Type} [Field K] [NumberField K]
    [NontriviallyNormedField L] [CharZero L] [Algebra K L] [IsAlgClosed L]
    {A : AbelianVariety K} (E : VectorExtension A) [Fintype I]
    (f : A.variety.left ⟶ space I K) [IsClosedImmersion f]
    (fw : geometricIntersectionInput K L)
    (i : I) (hn : Nonempty (f ⁻¹ᵁ U K i)) (g : ℕ) (hg : 0 < g)
    (hdim : Module.finrank K (lieSpace A.variety A.origin) = g),
    ∃ c : ℕ, ∀ {n N : ℕ} [NeZero N] (_ : n = 2*g)
      {p : ℕ} [Fact p.Prime] [NormedAlgebra ℚ_[p] L] (_ : ¬ p ∣ N)
      {Ω T : Type} [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Fintype T]
      [Algebra K Ω] [Algebra Ω L] [IsScalarTower K Ω L]
      [Algebra K ℂ] [Algebra Ω ℂ] [IsScalarTower K Ω ℂ]
      (hM : A.MilneFiniteFlat) (F : IntermediateField K Ω) [NumberField F]
      {ρ : Type} [Fintype ρ] {base : fieldSource K ⟶ E.total}
      (C : RegularChart E.total base ρ)
      (R : E.points × Additive (T → Kˣ))
      (expE : (Fin n → ℂ) →+ fieldRows E.total ℂ) (_ : Function.Surjective expE)
      (_ : ∀ y, expE y = 0 ↔ ∀ i, ∃ a : ℤ, y i = a)
      (Q : vectorPoints E T F) (_ : N • Q = vectorMarked E T R)
      (label : (Fin n ⊕ T → ZMod N) →+ vectorPoints E T F)
      (_ : ∀ a, vectorEmbedding E T (towerPoints K Ω ℂ E.total) (algebraMap Ω ℂ)
        (vectorTower E T F Ω (label a)) = periodValue (complexProductExp expE) N a)
      (_ : Function.Injective label)
      (_ : ∀ y : vectorPoints E T F, N • y = 0 → ∃ a, label a = y)
      (pureLabel : (Fin n → ZMod N) →+ E.ambientPoints F)
      (_ : ∀ a, (label a).1 = pureLabel (fun i => a (.inl i)))
      (_ : Function.Injective pureLabel)
      (z : vectorPoints E T L) (_ : N • z = vectorMarked E T R)
      (ep : (Fin n → L) → E.ambientPoints L) (v : Fin n → L) (B : ℝ) (ww : T → L),
      (∀ j : ℕ, (j • z).1 = ep (((j : L) / (N : L)) • v)) →
      (∀ (j : Fin N) i, ((j.val • z).2.toMul i : L) = NormedSpace.exp (((j.val : L) / N) * ww i)) →
    (∀ Y : E.ambientPoints L, N • Y = 0 →
        inChart ((projectAmbient E L Y).toMul.left ≫ f) i →
        ∀ t : L, ‖t‖ ≤ 1 → rowBound E C.U C.coord B (Y + ep (t • v))) →
      ∀ (place : Ideal (𝓞 K)) [place.IsMaximal] [place.LiesOver (Ideal.span {(p : ℤ)})]
        (σ : ↥(primesOverFinset place (𝓞 F)) → (F →ₐ[K] L)),
      ∃ (offset : ↥(primesOverFinset place (𝓞 F)) → Fin n ⊕ T → ZMod N)
        (accept₁ : ↥(primesOverFinset place (𝓞 F)) → FullGrid (Fin n) N → Prop),
        let b := fun u (i : Fin n) => offset u (.inl i)
        (∀ u (j : ℕ) a, receivingVector E T (σ u) (j • Q + label a) =
          j • z + receivingVector E T (σ u) (label (a + j • offset u))) ∧
        (∀ u (x : FullGrid (Fin n ⊕ T) N) a,
          receivingVector E T (σ u) (gridBlock Q label x a) =
            mixedRowIndex x a • z + receivingVector E T (σ u)
              (gridBlock 0 label (markAddEquiv (offset u) x) a)) ∧
        (∀ u (y : FullGrid (Fin n ⊕ T) N) (i : T),
          (σ u).toRingHom (((y.1.val • Q + label y.2.1).2.toMul i) : F) =
            NormedSpace.exp ((((markAddEquiv (offset u) y).1.val : L) / N) * ww i) *
              (σ u).toRingHom ((label (markAddEquiv (offset u) y).2.1).2.toMul i : F)) ∧
        (∀ u, receivingPoints E (σ u) Q.1 - z.1 = receivingPoints E (σ u) (pureLabel (b u))) ∧
        (∀ q₁ : ℕ, (n+1)*(2*c)*q₁ ≤ N^2 → ∀ u (x : FullGrid (Fin n) N),
          (univ.filter fun a : Option (Fin n) → Fin n → ZMod N =>
            ¬ accept₁ u (x + gridTorsionEmbed (Fin n) N a)).card * q₁ ≤
            Fintype.card (Option (Fin n) → Fin n → ZMod N)) ∧
        (∀ u y, accept₁ u y → ∀ j, rowBound E C.U C.coord B
          (receivingPoints E (σ u) (gridBlock 0 pureLabel y j))) ∧
        ∀ u x, accept₁ u (discShear (b u) x) → ∀ j, rowBound E C.U C.coord B
          (receivingPoints E (σ u) (gridBlock Q.1 pureLabel x j)) := by
  intro K I L _ _ _ _ _ _ A E _ f _ fw i hn g hg hdim
  obtain ⟨c,rows⟩ := u8ActualVectorAcceptRows E f fw i hn g hg hdim
  refine ⟨c,?_⟩
  intro n N inst hd p prime normL hp Ω T _ _ _ _ _ _ _ _ _ _ hM F _ ρ _ base C
  intro R expE onto ker Q hQ label hl hi ho pureLabel hpure hip z hz ep v B ww hpow hexp bound place _ _ σ
  obtain ⟨offset,accept₁,shift,hsplit,hrate,ry,rx⟩ :=
    rows hd hp hM F C R expE onto ker Q hQ label hl hi ho pureLabel hpure hip z hz ep v B hpow bound place σ
  refine ⟨offset,accept₁,shift,?_,?_,hsplit,hrate,ry,rx⟩
  · exact fun u => mixed_grid_shift E (σ u) label Q z (offset u) (shift u)
  · exact fun u => centerCharacter (σ u) label Q z (offset u) ww (shift u) hexp
end Q484.Mixed
