import U4CommonBasis1229
import Q484.Unnumbered.Cost
open Module Filter Asymptotics Q484.Scales Q484.Main Q484.Stopping Q484.Unnumbered
namespace Q484.ShiftU4
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

theorem u4ChosenHadamard1229 {b : ℕ} (W : Submodule ℚ (Fin b → ℚ)) :
    ZLattice.covolume (realIntegerPoints W) ≤
      (Real.sqrt b) ^ finrank ℚ W * originalIntegerCost (u4Chosen1229 W) := by
  obtain ⟨hd,hL,_,e,he⟩ := standardIntersection W
  letI : DiscreteTopology (realIntegerPoints W) := hd
  letI : IsZLattice ℝ (realIntegerPoints W) := hL
  have h := covolume_le_basisCost (realHull W).subtypeₗᵢ ((u4Chosen1229 W).map e)
  have hc : basisCost (realHull W).subtypeₗᵢ ((u4Chosen1229 W).map e) =
      originalIntegerCost (u4Chosen1229 W) := by
    unfold basisCost originalIntegerCost
    apply Finset.prod_congr rfl
    intro j _
    apply congrArg (fun x : Fin b → ℝ => ‖x‖)
    funext i
    exact he (u4Chosen1229 W j) i
  rwa [hc] at h

theorem u4HadamardBudget1229 {b d k : ℕ} (hb : 0 < b) (hk : 0 < k)
    {ι : ℕ → Type} [∀ n, Nonempty (ι n)]
    (j m : ∀ n, ι n → ℕ) (W : ∀ n, ι n → Submodule ℚ (Fin b → ℚ))
    (S : ∀ n i, AddSubgroup ((Fin b → ℤ) ⧸ (reduceCoords b (m n i ^ k)).ker))
    (hj : ∀ᶠ n in atTop, ∀ i, j n i < d)
    (hB : ∀ f : ∀ n, ι n, (fun n => Real.log (u4Optimal1229 (W n (f n)))) =o[atTop]
      (fun n => Real.log (degree b n (j n (f n)) : ℝ)))
    (hi : ∀ᶠ n in atTop, ∀ i, degree b n (j n i) ≤
      (S n i ⊔ (integralPart (W n i)).map
        (QuotientAddGroup.mk' (reduceCoords b (m n i ^ k)).ker)).index) :
    ∀ᶠ n in atTop, ∀ i,
      let D := (degree b n (j n i) : ℝ)
      let N := m n i ^ k
      let shift := 2 * (1 / (100 * (b : ℝ) * k)) * k * finrank ℚ (W n i)
      let index := (S n i ⊔ (integralPart (W n i)).map
        (QuotientAddGroup.mk' (reduceCoords b N).ker)).index
      Nat.card ((Fin b → ZMod N) ⧸ ((S n i).map (coordEquiv b N).toAddMonoidHom ⊔
        (integralPart (W n i)).map (reduceCoords b N))) = index ∧
      D ^ ((1 : ℝ) / 2 + shift) * originalIntegerCost (u4Chosen1229 (W n i)) ≤
        (index : ℝ) ∧
      D ^ ((1 : ℝ) / 2 / 2 + shift) * ZLattice.covolume (realIntegerPoints (W n i))
        ≤ (index : ℝ) ∧
      D ^ ((1 : ℝ) / 2 + shift) * ZLattice.covolume (realIntegerPoints (W n i)) ≤
        (Real.sqrt b) ^ finrank ℚ (W n i) * (index : ℝ) := by
  filter_upwards [u4CommonBasis1229 hb hk j m W S hj hB hi] with n hn
  intro i D N shift index
  obtain ⟨hcard,hbasis,hcov⟩ := hn i
  refine ⟨hcard,hbasis,hcov,?_⟩
  have hd : 0 ≤ D := Nat.cast_nonneg _
  calc
    _ ≤ D ^ ((1 : ℝ) / 2 + shift) * ((Real.sqrt b) ^ finrank ℚ (W n i) *
          originalIntegerCost (u4Chosen1229 (W n i))) :=
      mul_le_mul_of_nonneg_left (u4ChosenHadamard1229 (W n i)) (Real.rpow_nonneg hd _)
    _ = (Real.sqrt b) ^ finrank ℚ (W n i) * (D ^ ((1 : ℝ) / 2 + shift) *
          originalIntegerCost (u4Chosen1229 (W n i))) := mul_left_comm _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hbasis (by positivity)

#print axioms u4ChosenHadamard1229
#print axioms u4HadamardBudget1229
end
end Q484.ShiftU4
