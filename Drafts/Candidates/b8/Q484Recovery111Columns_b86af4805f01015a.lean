import JG19Joint
import JF19Common
import JF19Numerator

open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain Filter Finset
open Q484.Geometry Q484.Division Q484.Readout Q484.Local
open scoped CategoryTheory.MonObj Classical Fin.CommRing
namespace Q484.Main
open Q484.Scales Q484.Criterion Q484.Projection.ProjectiveChart Q484.PositiveSection
open Q484.Projection Q484.AddSection Q484.AddGraph Q484.AddChange
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

theorem gridSelection.receivingColumns111 {K L : Type} [Field K] [NumberField K]
    [NontriviallyNormedField L] [CharZero L] [IsAlgClosed L] [Algebra K L]
    {A : AbelianVariety K} (E : VectorExtension A) (count : powerTorsionSource K L)
    {I : Type} (f : A.variety.left ⟶ space I K) (i : I) (g : ℕ) (hg : 0 < g)
    (hdim : topologicalKrullDim {x : A.variety.left | f x ∉ U K i} ≤ (g-1 : ℕ)) :
    ∃ C₀ : ℕ, ∀ (N n : ℕ) [NeZero N] (F : Type) [Field F] [NumberField F] [Algebra K F]
    {base : fieldSource K ⟶ E.total} {J : Type} [Fintype J]
    (C : RegularChart E.total base J)
    (Q : fieldRows E.total F) (label : (Fin n → ZMod N) →+ fieldRows E.total F)
    (place : Ideal (𝓞 K)) [place.IsMaximal] (p : ℕ) [Fact p.Prime]
    [place.LiesOver (Ideal.span {(p : ℤ)})]
    (σ : ↥(receivingPlaces F place) → F →ₐ[K] L)
    (b : ↥(receivingPlaces F place) → Fin n → ZMod N)
    (hV : E.projection.left ⁻¹ᵁ (f ⁻¹ᵁ U K i) ≤ C.U) (B : ℝ)
    (rows : ∀ accept : ↥(receivingPlaces F place) → FullGrid (Fin n) N → Prop,
      (∀ w y, accept w y → ∀ j, inChart ((projectAmbient E L
        (receivingPoints E (σ w) (gridBlock 0 label y j))).toMul.left ≫ f) i) →
      (∀ w x, accept w (discShear (b w) x) → ∀ j, rowBound E C.U C.coord B
        (receivingPoints E (σ w) (gridBlock Q label x j))) ∧
      (∀ w y, accept w y → ∀ j, rowBound E C.U C.coord B
        (receivingPoints E (σ w) (gridBlock 0 label y j))))
    (s c e₀ height Cinc : ℕ) (H G : ℝ),
    Function.Injective label → n = 2*g → g+1 ≤ s → C₀ ≤ Cinc →
    gridSelection (E := E) C Q label place p g s c e₀ height Cinc H G →
    ∃ q : ℕ, ∀ (w : ↥(receivingPlaces F place)) (x : FullGrid (Fin n) N),
      1 < q ∧ 0 < c ∧
      (∀ j : Option (Fin n), Fintype.card (Option (Fin n) → Fin n → ZMod N) =
        N^n * Fintype.card ({k : Option (Fin n) // k ≠ j} → Fin n → ZMod N)) ∧
      let both := fun y : FullGrid (Fin n) N => chartKeep C 0 label (discShear (b w) y) ∧
        ∀ j, rowBound E C.U C.coord B (receivingPoints E (σ w) (gridBlock Q label y j)) ∧
          rowBound E C.U C.coord B
            (receivingPoints E (σ w) (gridBlock 0 label (discShear (b w) y) j))
      let bad := univ.filter fun u : Fin n → ZMod N =>
        ((projectAmbient E F (label u)).toMul.left ≫ f) (⊥ : PrimeSpectrum F) ∉ U K i
      ((univ.filter fun a : Option (Fin n) → Fin n → ZMod N =>
        ¬ both (x + gridTorsionEmbed (Fin n) N a)).card * q * N^n ≤
        Fintype.card (Option (Fin n) → Fin n → ZMod N) * (N^n + (n+1)*bad.card*q)) ∧
      ∃ a : Option (Fin n) → Fin n → ZMod N, both (x + gridTorsionEmbed (Fin n) N a) := by
  obtain ⟨C₀, chooseShift⟩ := fixedCommonF19 E count f i (g-1) hdim
  refine ⟨C₀, ?_⟩
  intro N n nz F fld nf alg base J fin C Q label place mx p pr lies σ b hV B rows
    s c e₀ height Cinc H G hi hn hs hCinc sel
  obtain ⟨q, _, _, _, hcs, hinc, _, hcount, _, _, _, _, bound⟩ :=
    gridSelection.columnBudgetG19 C Q label place p σ b f i hV B rows
      g s c e₀ height Cinc H G sel
  refine ⟨q, ?_⟩
  intro w x
  have hp : 0 < (receivingPlaces F place).card := card_pos.mpr ⟨w.val,w.property⟩
  obtain ⟨hq, hc, hfree⟩ := selectionCountAB (n := n) (N := N) (q := q)
    (archPlaces := Fintype.card (InfinitePlace F)) hcs hp hcount
  refine ⟨hq, hc, hfree, ?_⟩
  intro both bad
  have budget := (bound w x).1
  refine ⟨budget, ?_⟩
  exact chooseShift N n F (σ w) label hi (by omega)
    (gridSelection_sizeF19 (Nat.choose_pos hs) hCinc hinc) q hq x both budget

end Q484.Main
