import U4CommonSample1229
import U5LetterRegisterCard
import Q484.Stopping.TargetRegisterSize
open Q484.Compression Q484.Corners Q484.Smooth Q484.FourierCut
open Module Filter Q484.Scales Q484.Main Q484.Stopping Q484.Readout
namespace Q484.ShiftU4
open scoped Classical Fin.CommRing
set_option synthInstance.maxSize 8192
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem u5CommonRegisterSize1229 {b d k p r : ℕ} {τ : ℂ}
    {U : Matrix (Fin r) (Fin r) ℂ} {v : Fin r → ℂ}
    (ρ : Fin b ≃ (Fin k → Letter (Fin r)))
    (hb : 0 < b) (hk : 2 ≤ k) {ι : ℕ → Type} [∀ n, Nonempty (ι n)]
    (j q : ∀ n, ι n → ℕ)
    (h : ∀ᶠ n in atTop, ∀ i, SelectedAt k τ U v p b d n (j n i) (q n i)) :
    let F := fun n i => stageSystem k τ U v d (level b d) (cutoff b) n (j n i)
    let P := fun n i => primeWindowSet (window b n (j n i))
    let m := fun n i => sampledIndex (F n i) (P n i) (q n i)
    let W := fun n i => u4StageSpace1229 ρ (F n i)
    ∃ S₀ : ∀ n i, AddSubgroup ((Fin k → Letter (Fin r)) → ZMod (m n i ^ k)),
    let S := fun n i => (S₀ n i).map (u4QuotientEquiv1229 ρ (m n i ^ k)).toAddMonoidHom
    (∀ (pick : ∀ n, ι n) (deg : ℕ → ℕ),
      PaperScale (fun n => m n (pick n)) deg →
      ∀ᶠ n in atTop,
      let M := m n (pick n)
      let N := M^k
      let L := ⌈X M^3⌉₊
      let J := M * ⌈smoothR M⌉₊^(k+65)
      let J' := jetOrder M
      let D := Fintype.card (Fin 1 × Letter (Fin r))
      let P₂ := ↥((fullSelectionIndices (Fin k) (Fin L × Fin D))ᶜ)
      let F₁ := collapsedFull P₂ (Fin k → Fin L)
      let G := Multiplicative (FullGrid (Fin r) N)
      let Λ := (S₀ n (pick n)).map (targetEquiv N (targetWord k (flattenShift r))).toAddMonoidHom
      0 < L ∧ 0 < J ∧ 0 < J' ∧ ∃ hN : 0 < N,
      letI : NeZero N := ⟨hN.ne'⟩
      let I := Subtype (allowedLabels (Fin L) (Λ : Set _)) ×
        ((RetainedBox F₁ M J' × (Fin k × Fin L → G)) × (Fin k × Fin L → JetIndex D J))
      0 < Fintype.card I ∧ Fintype.card I ≤ 2^(auxU k M/2) ∧
      Fintype.card I =
        ((N^D * (J-1+D).choose D)^(k*L) * N^((1+D*L)^k-(D*L)^k) *
          (J'-1+((1+D*L)^k-(D*L)^k)).choose ((1+D*L)^k-(D*L)^k)) *
          N^(D^k * L^k)) ∧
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
  obtain ⟨S₀,hs,rest⟩ := u4CommonSample1229 ρ hb (by omega : 0 < k) j q h
  refine ⟨S₀, ?_⟩
  intro S
  refine ⟨?_, hs, rest⟩
  intro pick deg scale
  filter_upwards [hs, target_register_size scale hk r,
    scale.m_top.eventually (eventually_ge_atTop 2)] with n hn size hm
  intro M N L J J' D P₂ F₁ G Λ
  obtain ⟨hN,hi,_⟩ := hn (pick n)
  have hM : 1 < M := hm
  have hx : 0 < X M := Real.logb_pos (by norm_num : (1:ℝ) < 2)
    (show (1:ℝ) < M by exact_mod_cast hM)
  have hL : 0 < L := Nat.ceil_pos.mpr (pow_pos hx 3)
  have hm' : 0 < M := lt_trans Nat.zero_lt_one hM
  have hJ : 0 < J := Nat.mul_pos hm' (pow_pos (Nat.ceil_pos.mpr (smoothR_pos M)) _)
  have hJ' : 0 < J' := Nat.ceil_pos.mpr
    (mul_pos (show (0:ℝ) < M by exact_mod_cast hm') (pow_pos (smoothR_pos M) 40))
  refine ⟨hL,hJ,hJ',hN,?_⟩
  intro nz I
  have bounds := size (S₀ n (pick n))
  refine ⟨bounds.1,bounds.2,?_⟩
  rw [← Nat.card_eq_fintype_card]
  exact Q484.Sampling.u5LetterRegisterCard (L := L) (S₀ n (pick n)) hi hk hJ hJ'

end Q484.ShiftU4
