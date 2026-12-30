import U5LetterRegisterCard
import Q484.Stopping.TargetRegisterSize
namespace Q484.Sampling
open Q484.Main Q484.Stopping Q484.Readout Q484.FourierCut Q484.Scales
open Q484.Corners Q484.Compression Q484.Smooth Filter
open scoped Classical Fin.CommRing
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192
set_option backward.isDefEq.respectTransparency false

theorem u5PaperOrders (m k : ℕ) :
    ⌈(m:ℝ) * smoothR m ^ 40⌉₊ ≤ m * ⌈smoothR m⌉₊^(k+65) ∧
    ⌈(m:ℝ) * smoothR m ^ 20⌉₊ ≤ jetOrder m := by
  have hr : 1 ≤ smoothR m := Real.one_le_rpow (by norm_num : (1:ℝ) ≤ 2) (sq_nonneg _)
  constructor
  · apply Nat.ceil_le.mpr
    rw [Nat.cast_mul, Nat.cast_pow]
    exact mul_le_mul_of_nonneg_left ((pow_le_pow_right₀ hr (by omega : 40 ≤ k+65)).trans
      (pow_le_pow_left₀ (smoothR_pos m).le (Nat.le_ceil _) _)) (Nat.cast_nonneg _)
  · exact Nat.ceil_mono (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hr (by decide : 20 ≤ 40)) (Nat.cast_nonneg m))

private theorem u5CountMono {N D P L k J J' B B' : ℕ} (hj : J ≤ B) (hp : J' ≤ B') :
    ((N^D * (J-1+D).choose D)^(k*L) * N^P * (J'-1+P).choose P) * N^(D^k * L^k) ≤
    ((N^D * (B-1+D).choose D)^(k*L) * N^P * (B'-1+P).choose P) * N^(D^k * L^k) := by
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.mul_le_mul_left _
      (Nat.choose_le_choose D (by omega))) _))
    (Nat.choose_le_choose P (by omega)))

theorem u5PaperRegisterSize {seq deg : ℕ → ℕ} (scale : PaperScale seq deg)
    {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    ∀ᶠ i in atTop,
    let m := seq i
    let N := m^k
    let L := ⌈X m^3⌉₊
    let D := Fintype.card (Fin 1 × Letter (Fin n))
    let P := (1+D*L)^k-(D*L)^k
    let F := collapsedFull (↥((fullSelectionIndices (Fin k) (Fin L × Fin D))ᶜ)) (Fin k → Fin L)
    let G := Multiplicative (FullGrid (Fin n) N)
    let J := ⌈(m:ℝ) * smoothR m ^ 40⌉₊
    let J' := ⌈(m:ℝ) * smoothR m ^ 20⌉₊
    ∀ [NeZero N] (S : AddSubgroup ((Fin k → Letter (Fin n)) → ZMod N)), S.index = m →
    let Λ := S.map (targetEquiv N (targetWord k (flattenShift n))).toAddMonoidHom
    let I := fun a b : ℕ => Subtype (allowedLabels (Fin L) (Λ : Set _)) ×
      ((RetainedBox F m b × (Fin k × Fin L → G)) × (Fin k × Fin L → JetIndex D a))
    0 < Fintype.card (I J J') ∧
    Fintype.card (I J J') =
      ((N^D * (J-1+D).choose D)^(k*L) * N^P * (J'-1+P).choose P) * N^(D^k * L^k) ∧
    Fintype.card (I J J') ≤ Fintype.card (I (m * ⌈smoothR m⌉₊^(k+65)) (jetOrder m)) ∧
    Fintype.card (I (m * ⌈smoothR m⌉₊^(k+65)) (jetOrder m)) ≤ 2^(auxU k m/2) := by
  filter_upwards [target_register_size scale hk n, scale.m_top.eventually (eventually_ge_atTop 1)]
    with i bound hm
  intro m N L D P F G J J' nz S hi Λ I
  have hM : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m from hm)
  have hj : 0 < J := Nat.ceil_pos.mpr (mul_pos hM (pow_pos (smoothR_pos m) 40))
  have hp : 0 < J' := Nat.ceil_pos.mpr (mul_pos hM (pow_pos (smoothR_pos m) 20))
  obtain ⟨h₁,h₂⟩ := u5PaperOrders m k
  have card (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
      Fintype.card (I a b) =
        ((N^D * (a-1+D).choose D)^(k*L) * N^P * (b-1+P).choose P) * N^(D^k * L^k) := by
    rw [← Nat.card_eq_fintype_card]
    exact u5LetterRegisterCard (L := L) S hi hk ha hb
  refine ⟨?_,card J J' hj hp,?_,(bound S).2⟩
  · rw [card J J' hj hp]
    have hn : 0 < N := NeZero.pos N
    have hd : 0 < (J-1+D).choose D := Nat.choose_pos (by omega)
    have ht : 0 < (J'-1+P).choose P := Nat.choose_pos (by omega)
    positivity
  · rw [card J J' hj hp, card _ _ (hj.trans_le h₁) (hp.trans_le h₂)]
    exact u5CountMono h₁ h₂

end Q484.Sampling
