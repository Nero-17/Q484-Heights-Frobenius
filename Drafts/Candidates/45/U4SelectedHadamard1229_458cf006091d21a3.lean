import U4ChosenHadamard1229
import Q484.Scales.LeastBasis
import Q484.Stopping.RationalIndex
open Module Filter Asymptotics Q484.Scales Q484.Main Q484.Stopping Q484.Readout
namespace Q484.ShiftU4
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

variable {b : ℕ} {κ : Type} [Fintype κ]

def u4StageSpace1229 (ρ : Fin b ≃ κ) (F : Set (κ → ℤ)) : Submodule ℚ (Fin b → ℚ) :=
  (equationSpace ℚ F).comap
    { toFun := fun x y => x (ρ.symm y)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }

def u4StageEquiv1229 (ρ : Fin b ≃ κ) (F : Set (κ → ℤ)) :
    integralSolutions F ≃ₗ[ℤ] rationalIntegerPoints (u4StageSpace1229 ρ F) where
  toFun x := ⟨fun i => x.val (ρ i), by
    change (fun y => (x.val (ρ (ρ.symm y)) : ℚ)) ∈ equationSpace ℚ F
    have hx : x.val ∈ rationalLattice (equationSpace ℚ F) := by
      rw [rationalLattice_equations]
      exact x.property
    simp only [Equiv.apply_symm_apply]
    exact hx⟩
  invFun z := ⟨fun y => z.val (ρ.symm y), by
    rw [← rationalLattice_equations]
    exact z.property⟩
  left_inv x := by apply Subtype.ext; funext y; change x.val (ρ (ρ.symm y)) = x.val y; simp
  right_inv z := by apply Subtype.ext; funext i; change z.val (ρ.symm (ρ i)) = z.val i; simp
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

theorem u4StageRadius1229 (ρ : Fin b ≃ κ) (F : Set (κ → ℤ))
    {H : ℕ} (h : H ∈ basisBounds F) :
    u4Optimal1229 (u4StageSpace1229 ρ F) ≤ (H : ℝ) := by
  obtain ⟨r,B,hB⟩ := h
  let W := u4StageSpace1229 ρ F
  let v := B.map (u4StageEquiv1229 ρ F)
  have hr : r = finrank ℚ W := by
    have h1 : finrank ℤ (rationalIntegerPoints W) = r := by
      simpa using finrank_eq_card_basis v
    have h2 : finrank ℤ (rationalIntegerPoints W) = finrank ℚ W := by
      simpa using finrank_eq_card_basis (u4Chosen1229 W)
    exact h1.symm.trans h2
  apply (u4ChosenSpec1229 W).1.2
  refine ⟨Nat.cast_nonneg _,v.reindex (finCongr hr),fun j =>
    (pi_norm_le_iff_of_nonneg (Nat.cast_nonneg _)).2 ?_⟩
  intro i
  rw [Real.norm_eq_abs]
  change |((B ((finCongr hr).symm j)).val (ρ i) : ℝ)| ≤ (H : ℝ)
  exact_mod_cast hB ((finCongr hr).symm j) (ρ i)

variable {α : Type} [Fintype α] [DecidableEq α]
  {k p d : ℕ} {τ : ℂ} {U : Matrix α α ℂ} {v : α → ℂ}

theorem u4SelectedRadius1229 (ρ : Fin b ≃ (Fin k → Letter α))
    {j q : ℕ → ℕ} (hb : 0 < b)
    (h : ∀ᶠ n in atTop, SelectedAt k τ U v p b d n (j n) (q n)) :
    (fun n => Real.log (u4Optimal1229 (u4StageSpace1229 ρ
      (stageSystem k τ U v d (level b d) (cutoff b) n (j n))))) =o[atTop]
      (fun n => Real.log (degree b n (j n) : ℝ)) := by
  refine isLittleO_iff.mpr fun ε hε => ?_
  filter_upwards [h,(leastBasisHeight_littleO hb h).def hε] with n hn he
  refine le_trans ?_ he
  let F := stageSystem k τ U v d (level b d) (cutoff b) n (j n)
  have hle := u4StageRadius1229 ρ F (selected_leastBasisHeight hn).1
  change ‖Real.log (u4Optimal1229 (u4StageSpace1229 ρ F))‖ ≤ ‖Real.log (leastBasisHeight F : ℝ)‖
  unfold u4Optimal1229 at hle ⊢
  generalize (u4Min1229 (u4StageSpace1229 ρ F)).choose = H at hle ⊢
  by_cases hz : H = 0
  · rw [hz,Nat.cast_zero,Real.log_zero,norm_zero]
    exact norm_nonneg _
  have hp : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hz
  rw [Real.norm_eq_abs,abs_of_nonneg (Real.log_nonneg hp),Real.norm_eq_abs]
  exact (Real.log_le_log (zero_lt_one.trans_le hp) hle).trans (le_abs_self _)

theorem u4SelectedHadamard1229 (ρ : Fin b ≃ (Fin k → Letter α))
    (hb : 0 < b) (hk : 0 < k) {ι : ℕ → Type} [∀ n, Nonempty (ι n)]
    (j q m : ∀ n, ι n → ℕ)
    (S : ∀ n i, AddSubgroup ((Fin b → ℤ) ⧸ (reduceCoords b (m n i ^ k)).ker))
    (h : ∀ᶠ n in atTop, ∀ i, SelectedAt k τ U v p b d n (j n i) (q n i)) :
    let W := fun n i => u4StageSpace1229 ρ (stageSystem k τ U v d (level b d) (cutoff b) n (j n i))
    ∀ (hi : ∀ᶠ n in atTop, ∀ i, degree b n (j n i) ≤
      (S n i ⊔ (integralPart (W n i)).map
        (QuotientAddGroup.mk' (reduceCoords b (m n i ^ k)).ker)).index),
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
  intro W hi
  refine u4HadamardBudget1229 (d := d) hb hk j m W S
    (h.mono fun n hn i => (hn i).stage) ?_ hi
  intro f
  exact u4SelectedRadius1229 (p := p) (d := d) (τ := τ) (U := U) (v := v)
    (j := fun n => j n (f n)) (q := fun n => q n (f n)) ρ hb
    (h.mono fun n hn => hn (f n))

#print axioms u4SelectedHadamard1229
end
end Q484.ShiftU4
