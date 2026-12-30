import Q484.MixedFull.TrueTowerFiniteBudget

open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj Classical NumberField
namespace Q484.Mixed
open Q484.Readout Q484.Geometry Q484.Local Q484.Division Q484.AddChange IsDedekindDomain
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false

theorem u8MarkedZeroPaidReceiving : (open CategoryTheory AlgebraicGeometry NumberField Q484.Readout Q484.Geometry Q484.Local Q484.Division Q484.AddChange IsDedekindDomain in
open scoped CategoryTheory.MonObj Classical NumberField in
∀ {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra K F]
    (p : ℕ) [Fact p.Prime] (place : Ideal (𝓞 K)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(p : ℤ)})]
    {n N : ℕ} [NeZero N] {ρ : Type} [Fintype ρ]
    {A : AbelianVariety K} {E : VectorExtension A} {base : fieldSource K ⟶ E.total}
    (C : RegularChart E.total base ρ) (Q : E.ambientPoints F)
    (label : (Fin n → ZMod N) →+ E.ambientPoints F)
    (ok : Bool × FinitePlace F → FullGrid (Fin n) N → Prop)
    (paid : FinitePlace F → ℝ) (Hf B : ℝ) (hB : 0 ≤ B)
    (hp : ∀ v, 0 ≤ paid v)
    (hc : ∀ r, coefficientCost r paid (fun _ => 0) ≤ Hf)
    (hratio : ∀ (v : FinitePlace F) (t : ℕ), v ((t : F) / N) ≤ Real.exp (paid v))
    (ho : ∀ s : Bool, ∀ v ∉ receivingPlaces F place, ∀ y, ok (s,v) y →
        ∀ (keep : chartKeep C (if s then 0 else Q) label y) j t,
          v (sectionValue C.U (C.coord t) (gridBlock (if s then 0 else Q) label y j).toMul.left
            (keep j)) ≤ Real.exp (paid v))
    (hr : ∀ (w : ↥(receivingPlaces F place)) (s : Bool) y, ok (s,w.val) y →
      ∀ (keep : chartKeep C (if s then 0 else Q) label y) j t,
        ‖algebraMap F (receiveField F p place ((receivingIndex F place).symm w))
          (sectionValue C.U (C.coord t) (gridBlock (if s then 0 else Q) label y j).toMul.left
            (keep j))‖ ≤ Real.exp B),
    let H₁ := fun v => paid v + receivingCost p B v
    (∀ v, 0 ≤ H₁ v) ∧
      (∀ v : FinitePlace F, (v (N : F))⁻¹ ≤ Real.exp (H₁ v)) ∧
      (∀ (v : FinitePlace F) (s : Bool) y, ok (s,v) y →
        ∀ (keep : chartKeep C (if s then 0 else Q) label y) j t,
          v (sectionValue C.U (C.coord t) (gridBlock (if s then 0 else Q) label y j).toMul.left
            (keep j)) ≤ Real.exp (H₁ v)) ∧
      (∀ r, coefficientCost r H₁ (fun _ => 0) ≤ Hf + B)) := by
  intro F K _ _ _ _ _ p _ place _ _ n N _ ρ _ A E base C Q label ok paid Hf B hB hp hc hratio ho hr H₁
  refine ⟨fun v => add_nonneg (hp v) (receivingCost_nonneg p hB v), ?_, ?_, ?_⟩
  · intro v
    have h : (v (N : F))⁻¹ ≤ Real.exp (paid v) := by
      simpa only [Nat.cast_one, one_div, map_inv₀] using hratio v 1
    exact h.trans (Real.exp_le_exp.mpr (le_add_of_nonneg_right (receivingCost_nonneg p hB v)))
  · intro v s y hy keep j t
    by_cases hv : v ∈ receivingPlaces F place
    · let w : ↥(receivingPlaces F place) := ⟨v,hv⟩
      have ht := trueTowerReceiveExp p place ((receivingIndex F place).symm w) _ B
        (hr w s y hy keep j t)
      rw [receivingIndex_val] at ht
      exact ht.trans (Real.exp_le_exp.mpr (le_add_of_nonneg_left (hp v)))
    · exact (ho s v hv y hy keep j t).trans
        (Real.exp_le_exp.mpr (le_add_of_nonneg_right (receivingCost_nonneg p hB v)))
  · intro r
    exact (receivingCost_add p hB r paid (fun _ => 0)).trans (add_le_add (hc r) le_rfl)
end Q484.Mixed
