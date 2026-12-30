import U4QuotientTransport1229
import U4SampleIndexOnly1229
open Module Filter Q484.Scales Q484.Main Q484.Stopping Q484.Readout
namespace Q484.ShiftU4
open scoped Classical
set_option maxHeartbeats 2600000
set_option maxRecDepth 4096

theorem u4CommonSample1229 {b d k p r : ℕ} {τ : ℂ}
    {U : Matrix (Fin r) (Fin r) ℂ} {v : Fin r → ℂ}
    (ρ : Fin b ≃ (Fin k → Letter (Fin r)))
    (hb : 0 < b) (hk : 0 < k) {ι : ℕ → Type} [∀ n, Nonempty (ι n)]
    (j q : ∀ n, ι n → ℕ)
    (h : ∀ᶠ n in atTop, ∀ i, SelectedAt k τ U v p b d n (j n i) (q n i)) :
    let F := fun n i => stageSystem k τ U v d (level b d) (cutoff b) n (j n i)
    let P := fun n i => primeWindowSet (window b n (j n i))
    let m := fun n i => sampledIndex (F n i) (P n i) (q n i)
    let W := fun n i => u4StageSpace1229 ρ (F n i)
    ∃ S₀ : ∀ n i, AddSubgroup ((Fin k → Letter (Fin r)) → ZMod (m n i ^ k)),
    let S := fun n i => (S₀ n i).map (u4QuotientEquiv1229 ρ (m n i ^ k)).toAddMonoidHom
    (∀ᶠ n in atTop, ∀ i, 0 < m n i ^ k ∧ (S₀ n i).index = m n i ∧
      ∃ (hq : q n i ∣ m n i ^ k) (hd : ∀ l : ↥(P n i), l.val ∣ m n i ^ k)
        (C : ∀ l : ↥(P n i), Submodule (ZMod l.val) ((Fin k → Letter (Fin r)) → ZMod l.val)),
        (∀ l, IsCompl (reducedEquationLattice l.val (F n i)) (C l)) ∧
        S₀ n i = samplingSubgroup (fun _ : Fin k => (Sum.inl () : Letter (Fin r)))
          (P n i) hq hd C) ∧
    ∀ (hi : ∀ᶠ n in atTop, ∀ i, degree b n (j n i) ≤
      (S n i ⊔ (integralPart (W n i)).map
        (QuotientAddGroup.mk' (reduceCoords b (m n i ^ k)).ker)).index),
    ∀ᶠ n in atTop, ∀ i,
      let D := (degree b n (j n i) : ℝ)
      let N := m n i ^ k
      let shift := 2 * (1 / (100 * (b : ℝ) * k)) * k * finrank ℚ (W n i)
      let index := (S n i ⊔ (integralPart (W n i)).map
        (QuotientAddGroup.mk' (reduceCoords b N).ker)).index
      (S₀ n i).index = m n i ∧ (S n i).index = m n i ∧
      Nat.card ((Fin b → ZMod N) ⧸ ((S n i).map (coordEquiv b N).toAddMonoidHom ⊔
        (integralPart (W n i)).map (reduceCoords b N))) = index ∧
      D ^ ((1 : ℝ) / 2 + shift) * originalIntegerCost (u4Chosen1229 (W n i)) ≤
        (index : ℝ) ∧
      D ^ ((1 : ℝ) / 2 / 2 + shift) * ZLattice.covolume (realIntegerPoints (W n i))
        ≤ (index : ℝ) ∧
      D ^ ((1 : ℝ) / 2 + shift) * ZLattice.covolume (realIntegerPoints (W n i)) ≤
        (Real.sqrt b) ^ finrank ℚ (W n i) * (index : ℝ) := by
  intro F P m W
  let A := fun n i => SelectedAt k τ U v p b d n (j n i) (q n i)
  have pointwise : ∀ n i, ∃ T : AddSubgroup ((Fin k → Letter (Fin r)) → ZMod (m n i ^ k)),
      A n i → 0 < m n i ^ k ∧ T.index = m n i ∧
      ∃ (hq : q n i ∣ m n i ^ k) (hd : ∀ l : ↥(P n i), l.val ∣ m n i ^ k)
        (C : ∀ l : ↥(P n i), Submodule (ZMod l.val) ((Fin k → Letter (Fin r)) → ZMod l.val)),
        (∀ l, IsCompl (reducedEquationLattice l.val (F n i)) (C l)) ∧
        T = samplingSubgroup (fun _ : Fin k => (Sum.inl () : Letter (Fin r)))
          (P n i) hq hd C := by
    intro n i
    by_cases ha : A n i
    · obtain ⟨hN,hq,hd,hm⟩ := u4SampleIndexOnly1229
        (show SelectedAt k τ U v p b d n (j n i) (q n i) from ha)
      choose C hC using fun l : ↥(P n i) =>
        Submodule.exists_isCompl (reducedEquationLattice l.val (F n i))
      exact ⟨samplingSubgroup (fun _ : Fin k => (Sum.inl () : Letter (Fin r)))
        (P n i) hq hd C, fun _ => ⟨hN,hm C hC,hq,hd,C,hC,rfl⟩⟩
    · exact ⟨⊥,fun hh => (ha hh).elim⟩
  choose S₀ hS using pointwise
  refine ⟨S₀,?_⟩
  intro S
  constructor
  · exact h.mono fun n hn i => hS n i (hn i)
  · intro hi
    refine u4QuotientTransport1229 ρ hb hk j q h S₀ ?_ hi
    exact h.mono fun n hn i => (hS n i (hn i)).2.2

#print axioms u4CommonSample1229
end Q484.ShiftU4
