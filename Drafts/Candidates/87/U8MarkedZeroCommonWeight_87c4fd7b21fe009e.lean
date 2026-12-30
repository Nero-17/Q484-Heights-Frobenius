import Q484.Local.OtherAcceptance
import Q484.PositiveSection.LetterGoodFiniteRatio
open CategoryTheory AlgebraicGeometry NumberField Finset Module
open Q484.Geometry Q484.Division Q484.Readout
open scoped CategoryTheory.MonObj Classical Fin.CommRing

namespace Q484.Local
set_option maxHeartbeats 2500000

theorem u8MarkedZeroCommonWeight {K F P : Type} [Field K] [NumberField K] [Field F] [NumberField F]
    [Algebra K F] [Fintype P] [DecidableEq P]
    {A : AbelianVariety K} {E : VectorExtension A} {ρ : Type} [Fintype ρ]
    {n N : ℕ} [NeZero N] {x₀ : fieldSource K ⟶ E.total}
    (C : RegularChart E.total x₀ ρ) (Q : fieldRows E.total F)
    (label : (Fin n → ZMod N) →+ fieldRows E.total F)
    (recv : Finset (FinitePlace F)) (g : ℕ)
    (incidence : Finset (P → Option (Fin n) → Fin n → ZMod N))
    (H G Hf : ℝ)
    (budget : H + (Fintype.card (Option (Fin n)) : ℝ) * ((Fintype.card P).choose (g+1) : ℝ) * G
      ≤ Hf - Real.log N)
    (cert : ∀ f ∉ incidence, Function.Injective f →
      ∃ (base : FinitePlace F → ℝ) (cost : FinitePlace F → Option (Fin n) → Finset P → ℝ),
        (∀ v, 0 ≤ base v) ∧ (∀ q, coefficientCost q base (fun _ => 0) ≤ H) ∧
        (∀ v j (S : Finset P), S.card = g+1 → 0 ≤ cost v j S) ∧
        (∀ j (S : Finset P), S.card = g+1 → ∀ q : Finset (FinitePlace F),
          ∑ v ∈ q, cost v j S / finrank ℚ F ≤ G) ∧
        ∀ v ∉ recv, ∀ (x : FullGrid (Fin n) N) (j : Option (Fin n)) (S : Finset P),
          S.card = g+1 → ∃ i ∈ S,
          let y := x + gridTorsionEmbed (Fin n) N (f i)
          ∀ (h : chartKeep C Q label y) t,
            v (sectionValue C.U (C.coord t) (gridBlock Q label y j).toMul.left (h j)) ≤
              Real.exp (base v + cost v j S)) :
    ∃ good : (P → Option (Fin n) → Fin n → ZMod N) → FinitePlace F → FullGrid (Fin n) N → Prop,
    let proj := fun (s : Bool) (y : FullGrid (Fin n) N) => if s then ((0 : Fin N),y.2) else y
    (∀ f ∉ incidence, Function.Injective f → ∀ (s : Bool) v, v ∉ recv → ∀ x,
      (univ.filter fun i => ¬ good f v (proj s (x + gridTorsionEmbed (Fin n) N (f i)))).card ≤
        Fintype.card (Option (Fin n)) * g) ∧
    ∀ f ∉ incidence, Function.Injective f →
      ∃ weight paid : FinitePlace F → ℝ,
        (∀ v, 0 ≤ weight v) ∧
        (∀ q, coefficientCost q weight (fun _ => 0) ≤ Hf - Real.log N) ∧
        (∀ v, 0 ≤ paid v) ∧ (∀ q, coefficientCost q paid (fun _ => 0) ≤ Hf) ∧
        (∀ v, weight v ≤ paid v) ∧
        (∀ (v : FinitePlace F) (t : ℕ), v ((t : F) / N) ≤ Real.exp (paid v)) ∧
        ∀ (s : Bool) v, v ∉ recv → ∀ y, good f v (proj s y) →
          ∀ (h : chartKeep C (if s then 0 else Q) label y) j t,
            v (sectionValue C.U (C.coord t)
              (gridBlock (if s then 0 else Q) label y j).toMul.left (h j)) ≤ Real.exp (weight v) := by
  obtain ⟨good,hother,hfin⟩ := otherAcceptance C Q label recv g incidence H G Hf budget cert
  refine ⟨good, ?_⟩
  intro proj
  constructor
  · intro f hf hinj s v hv x
    cases s
    · exact hother f hf hinj v hv x
    · have eq (a : Option (Fin n) → Fin n → ZMod N) :
          proj true (x + gridTorsionEmbed (Fin n) N a) =
            ((0 : Fin N),x.2) + gridTorsionEmbed (Fin n) N a := by
        apply Prod.ext
        · change (0 : Fin N) = 0 + 0
          rw [zero_add]
        · rfl
      simp only [eq]
      exact hother f hf hinj v hv (0,x.2)
  · intro f hf hinj
    obtain ⟨weight,hpos,hcost,hval⟩ := hfin f hf hinj
    obtain ⟨paid,hpaid,hbudget,hboth,hratio⟩ :=
      Q484.PositiveSection.letterGoodFiniteRatio N weight (Hf - Real.log N) hpos hcost
    rw [sub_add_cancel] at hbudget
    refine ⟨weight,paid,hpos,hcost,hpaid,hbudget,hboth,hratio,?_⟩
    intro s v hv y hy
    have heq : gridBlock Q label (proj s y) = gridBlock (if s then 0 else Q) label y := by
      funext j
      cases s <;> cases j <;> simp [proj,gridBlock]
    have hh := hval v hv (proj s y) hy
    unfold chartKeep at hh ⊢
    rw [heq] at hh
    exact hh

end Q484.Local
