import Q484.Local.DiscReceivingRows
import Q484.Local.PlaceIndex
import Q484.Division.Receive
import Q484.Main.ReceivingKeep

open CategoryTheory AlgebraicGeometry NumberField Q484.Readout Q484.Geometry Q484.Local Q484.Division Q484.Main IsDedekindDomain
open scoped CategoryTheory.MonObj Classical NumberField Fin.CommRing
namespace Q484.Mixed
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
theorem u8MarkedZeroSigmaRows :
open CategoryTheory AlgebraicGeometry NumberField Q484.Readout Q484.Geometry Q484.Local Q484.Division Q484.Main IsDedekindDomain in
open scoped CategoryTheory.MonObj Classical NumberField Fin.CommRing in
∀ {K F Cp : Type} [Field K] [NumberField K] [Field F] [NumberField F] [Algebra K F]
    [NontriviallyNormedField Cp] [Algebra K Cp]
    (p : ℕ) [Fact p.Prime] (place : Ideal (𝓞 K)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(p : ℤ)})]
    (σ : ↥(primesOverFinset place (𝓞 F)) → (F →ₐ[K] Cp))
    (hσ : ∀ w a, ‖σ w a‖ = ‖algebraMap F (receiveField F p place w) a‖)
    {V : AbelianVariety K} {E : VectorExtension V}
    {J : Type} [Fintype J] {n N : ℕ} [NeZero N] {base : fieldSource K ⟶ E.total}
    (C : RegularChart E.total base J) (radius : ℝ)
    (Q : fieldRows E.total F) (label : (Fin n → ZMod N) →+ fieldRows E.total F)
    (b : ↥(primesOverFinset place (𝓞 F)) → Fin n → ZMod N)
    (accept : ↥(primesOverFinset place (𝓞 F)) → FullGrid (Fin n) N → Prop)
    (ry : ∀ w y, accept w y → ∀ j, rowBound E C.U C.coord radius
      (receivingPoints E (σ w) (gridBlock 0 label y j)))
    (rx : ∀ w x, accept w (discShear (b w) x) → ∀ j, rowBound E C.U C.coord radius
      (receivingPoints E (σ w) (gridBlock Q label x j))),
    ∀ (w : ↥(receivingPlaces F place)) (s : Bool) (y : FullGrid (Fin n) N),
      let u := (receivingIndex F place).symm w
      accept u (if s then y else discShear (b u) y) →
      chartKeep C (if s then 0 else Q) label y ∧
      ∀ (keep : chartKeep C (if s then 0 else Q) label y) j t,
        ‖algebraMap F (receiveField F p place u)
          (sectionValue C.U (C.coord t) (gridBlock (if s then 0 else Q) label y j).toMul.left
            (keep j))‖ ≤ radius := by
  intro K F Cp _ _ _ _ _ _ _ p _ place _ _ σ hσ V E J _ n N _ base C radius Q label b accept ry rx w s y u ha
  cases s
  · obtain ⟨hk,hbound⟩ := grid_sections C (σ u) Q label y (rx u y ha)
    refine ⟨hk, ?_⟩
    intro keep j t
    rw [← hσ u]
    exact hbound j t
  · obtain ⟨hk,hbound⟩ := grid_sections C (σ u) 0 label y (ry u y ha)
    refine ⟨hk, ?_⟩
    intro keep j t
    rw [← hσ u]
    exact hbound j t
end Q484.Mixed
