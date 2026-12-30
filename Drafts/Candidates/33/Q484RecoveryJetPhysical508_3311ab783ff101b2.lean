import Q484.Smooth.GlobalPhysical
import Q484RecoveryJetCeil
namespace Q484.Smooth
open Q484.Compression Q484.Corners
open scoped NumberField
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 6200000
theorem jetPhysical508 {α β σ K G : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    [Fintype σ] [DecidableEq σ] [Field K] [NumberField K]
    [Group G] [Fintype G] [DecidableEq G] {d N : ℕ} [NeZero N]
    (τ : K →+* ℂ) (hd : 0 < d) (full : Finset σ) (m L J : ℕ)
    (v : ↥(allSelections α (β × Fin d)) → σ → K)
    (χ : α × β → G → G →* Kˣ) (hχ : ∀ r, Function.Injective (χ r))
    (ζ : K) (hζ : ζ ^ N = 1)
    (M D : α × β → Matrix (Fin d) (Fin d) ℂ) (q : α × β → G → Fin d → ZMod N)
    (hDM : ∀ r, D r * M r = 1)
    {B H : ℝ} (hB : 1 ≤ B) (hM : ∀ r i j, ‖M r i j‖ ≤ B)
    (hD : ∀ r i j, ‖D r i j‖ ≤ B) (hH : 0 ≤ H)
    (hr : 1 + d * (B * (N + (N : ℝ) * J)) ≤ Real.exp H)
    (E : Matrix ↥(allSelections α (β × Fin d)) σ ℂ) (hv : ∀ c j, τ (v c j) = E c j)
    (den : ℕ) (hden : ∀ i j, (den : K) * v i j ∈ (integralClosure ℤ K).toSubring)
    {bound : ℝ} (hb : 0 ≤ bound) (hall : ∀ ψ : K →+* ℂ, ∀ i j, ‖ψ (v i j)‖ ≤ bound)
    (l : ↥(allSelections α (β × Fin d)) → ZMod N)
    (X S : ℝ) (hm : 0 < m) (hs : 1 ≤ S)
    (hβ : Fintype.card β = ⌈X ^ 3⌉₊)
    (hL : L = ⌈(m : ℝ) * S ^ 20⌉₊) (hJ : J = ⌈(m : ℝ) * S ^ 40⌉₊)
    (embed : (α → β) ↪ σ) (hfull : full = Finset.univ.map embed)
    (hcount : (⌈X ^ 3⌉₊ : ℝ) ^ Fintype.card α ≤ S ^ 20)
    (hcost : 3 * (Fintype.card α : ℝ) * ⌈X ^ 3⌉₊ * d ≤ S ^ 2) :
    let A := RetainedBox full m L
    let C := multiJointC A (fun r => simplexSampleU τ (χ r) J (M r) (q r))
    let R := multiJointD A (fun r => simplexSampleD τ (χ r) J (D r) (q r))
    let Z := globalJet full m L J v χ ζ q l
    let err := Z.map τ - C * Matrix.blockDiagonal (globalJetIdeal τ full m L J E ζ M q l) * R
    let dim := Fintype.card ((A × (α × β → G)) × (α × β → JetIndex d J))
    dim = Fintype.card A * Fintype.card G ^ (Fintype.card α * Fintype.card β) *
      Fintype.card (JetIndex d J) ^ (Fintype.card α * Fintype.card β) ∧
    (err.rank : ℝ) ≤ (S ^ 18)⁻¹ * dim ∧
    (err.rank : ℝ) / dim ≤ (S ^ 18)⁻¹ := by
  intro A C R Z err dim
  have raw : J * err.rank ≤ Fintype.card (α × β) * d * (L + full.card * (m-1)) * dim :=
    (globalPhysical τ hd full m L J v χ hχ ζ hζ M D q hDM hB hM hD hH hr E hv den hden hb hall l).2.2.2.2.2.2
  have hf : full.card = ⌈X ^ 3⌉₊ ^ Fintype.card α := by
    rw [hfull, Finset.card_map, Finset.card_univ, Fintype.card_fun, hβ]
  have hsp : 0 < S := zero_lt_one.trans_le hs
  have jp : 0 < (J : ℝ) := by
    rw [hJ]
    exact lt_of_lt_of_le (by positivity : 0 < (m : ℝ) * S ^ 40) (Nat.le_ceil _)
  have ratio := jetCeilRatio508 (Fintype.card α) d m X S hm hs hcount hcost
  let cost := Fintype.card α * ⌈X ^ 3⌉₊ * d * (L + ⌈X ^ 3⌉₊ ^ Fintype.card α * m)
  have bound : (cost : ℝ) / J ≤ (S ^ 18)⁻¹ := by
    dsimp only [cost]
    rw [hL, hJ]
    exact ratio
  rw [Fintype.card_prod, hβ, hf] at raw
  have natbound : J * err.rank ≤ cost * dim :=
    raw.trans (Nat.mul_le_mul_right dim (Nat.mul_le_mul_left _
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.sub_le m 1)) L)))
  have realbound : (J : ℝ) * err.rank ≤ (cost : ℝ) * dim := by exact_mod_cast natbound
  have finalBound : (err.rank : ℝ) ≤ (S ^ 18)⁻¹ * dim := by
    apply le_of_mul_le_mul_left _ jp
    calc
      _ ≤ (cost : ℝ) * dim := realbound
      _ ≤ ((S ^ 18)⁻¹ * J) * dim :=
        mul_le_mul_of_nonneg_right ((div_le_iff₀ jp).mp bound) (by positivity)
      _ = _ := by ring
  refine ⟨?_, finalBound, ?_⟩
  · simp only [dim, Fintype.card_prod, Fintype.card_fun]
  · by_cases hz : dim = 0
    · rw [hz, Nat.cast_zero, div_zero]
      positivity
    · exact (div_le_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero hz : 0 < (dim : ℝ))).mpr finalBound

end Q484.Smooth
