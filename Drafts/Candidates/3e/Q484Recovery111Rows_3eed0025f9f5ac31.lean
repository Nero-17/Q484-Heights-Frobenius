import Q484Recovery097
import JAB12N9A3

open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain Filter Finset
open Q484.Geometry Q484.Division Q484.Readout Q484.Local
open scoped CategoryTheory.MonObj Classical Fin.CommRing
namespace Q484.Main
open Q484.Scales Q484.Criterion Q484.Projection.ProjectiveChart Q484.PositiveSection
open Q484.Projection Q484.AddSection Q484.AddGraph Q484.AddChange
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

theorem gridSelection.receivingRows111 {K F : Type} [Field K] [NumberField K]
    [Field F] [NumberField F] [Algebra K F]
    {A : AbelianVariety K} {E : VectorExtension A} {n N : ℕ} [NeZero N]
    {base : fieldSource K ⟶ E.total} {J : Type} [Fintype J]
    (C : RegularChart E.total base J)
    (Q : fieldRows E.total F) (label : (Fin n → ZMod N) →+ fieldRows E.total F)
    (place : Ideal (𝓞 K)) [place.IsMaximal] (p : ℕ) [Fact p.Prime]
    [place.LiesOver (Ideal.span {(p : ℤ)})]
    {L : Type} [NontriviallyNormedField L] [Algebra K L]
    (σ : ↥(receivingPlaces F place) → F →ₐ[K] L)
    (b : ↥(receivingPlaces F place) → Fin n → ZMod N)
    {I : Type} (f : A.variety.left ⟶ space I K) (i : I)
    (hV : E.projection.left ⁻¹ᵁ (f ⁻¹ᵁ U K i) ≤ C.U) (B : ℝ)
    (rows : ∀ accept : ↥(receivingPlaces F place) → FullGrid (Fin n) N → Prop,
      (∀ w y, accept w y → ∀ j, inChart ((projectAmbient E L
        (receivingPoints E (σ w) (gridBlock 0 label y j))).toMul.left ≫ f) i) →
      (∀ w x, accept w (discShear (b w) x) → ∀ j, rowBound E C.U C.coord B
        (receivingPoints E (σ w) (gridBlock Q label x j))) ∧
      (∀ w y, accept w y → ∀ j, rowBound E C.U C.coord B
        (receivingPoints E (σ w) (gridBlock 0 label y j))))
    (g s c e₀ height Cinc : ℕ) (H G : ℝ)
    (sel : gridSelection (E := E) C Q label place p g s c e₀ height Cinc H G) :
    ∃ (q : ℕ) (accept : ↥(receivingPlaces F place) → FullGrid (Fin n) N → Prop),
      ∀ w : ↥(receivingPlaces F place),
      1 < q ∧ 0 < c ∧
      (∀ j : Option (Fin n), Fintype.card (Option (Fin n) → Fin n → ZMod N) =
        N^n * Fintype.card ({k : Option (Fin n) // k ≠ j} → Fin n → ZMod N)) ∧
      (∀ x, (univ.filter fun a : Option (Fin n) → Fin n → ZMod N =>
        ¬ accept w (x + gridTorsionEmbed (Fin n) N a)).card * q ≤
          Fintype.card (Option (Fin n) → Fin n → ZMod N)) ∧
      let chart := fun y : FullGrid (Fin n) N => ∀ j,
        ((projectAmbient E F (gridBlock 0 label y j)).toMul.left ≫ f)
          (⊥ : PrimeSpectrum F) ∈ U K i
      let both := fun x : FullGrid (Fin n) N =>
        chartKeep C 0 label (discShear (b w) x) ∧ ∀ j,
        rowBound E C.U C.coord B (receivingPoints E (σ w) (gridBlock Q label x j)) ∧
        rowBound E C.U C.coord B
          (receivingPoints E (σ w) (gridBlock 0 label (discShear (b w) x) j))
      (∀ x, accept w x → chart (discShear (b w) x) → both x) ∧
      ∀ x : FullGrid (Fin n) N,
        (univ.filter fun a : Option (Fin n) → Fin n → ZMod N =>
          ¬ both (x + gridTorsionEmbed (Fin n) N a)).card * q ≤
        Fintype.card (Option (Fin n) → Fin n → ZMod N) +
        (univ.filter fun a : Option (Fin n) → Fin n → ZMod N =>
          ¬ chart (discShear (b w) x + gridTorsionEmbed (Fin n) N a)).card * q := by
  obtain ⟨q, accept, _, _, hcs, _, _, hcount, ha, _, _, _, hrows⟩ :=
    gridSelection.recovery097TranslatedRows C Q label place p σ b f i hV B rows
      g s c e₀ height Cinc H G sel
  refine ⟨q, accept, ?_⟩
  intro w
  have hp : 0 < (receivingPlaces F place).card := Finset.card_pos.mpr ⟨w.val,w.property⟩
  obtain ⟨hq, hc, hfree⟩ := selectionCountAB (n := n) (N := N) (q := q)
    (archPlaces := Fintype.card (InfinitePlace F)) hcs hp hcount
  exact ⟨hq, hc, hfree, ha w, hrows w⟩

end Q484.Main
