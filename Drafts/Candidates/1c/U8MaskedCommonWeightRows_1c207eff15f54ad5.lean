import U8SelectedCommonFiniteRows
import U8BlockMaskInputs
namespace Q484.Local
open NumberField
open scoped NumberField Classical
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
theorem u8MaskedCommonWeightRows : (open NumberField Q484.Local in open scoped NumberField Classical in
∀ {F I J A R₀ R₁ D₀ D₁ W₀ W₁ : Type} [Field F] [NumberField F]
    (incidence : Finset (I → J → A)) (f : I → J → A)
    (hf : f ∉ incidence) (hinj : Function.Injective f)
    (recv₀ recv₁ : Finset (FinitePlace F))
    (good₀ : (I → J → A) → FinitePlace F → R₀ → Prop)
    (good₁ : (I → J → A) → FinitePlace F → R₁ → Prop)
    (M₀ : (I → J → A) → W₀ → R₀ → Matrix D₀ D₀ F)
    (M₁ : (I → J → A) → W₁ → R₁ → Matrix D₁ D₁ F)
    (H₀ H₁ H : ℝ) (budget : H₀ + H₁ ≤ H * Real.log 2)
    (cert₀ : ∀ p ∉ incidence, Function.Injective p →
      ∃ weight : FinitePlace F → ℝ, (∀ v, 0 ≤ weight v) ∧
        (∀ s, coefficientCost s weight (fun _ => 0) ≤ H₀) ∧
        ∀ v ∉ recv₀, ∀ u r, good₀ p v r → ∀ k l,
          v (M₀ p u r k l) ≤ Real.exp (weight v))
    (cert₁ : ∀ p ∉ incidence, Function.Injective p →
      ∃ weight : FinitePlace F → ℝ, (∀ v, 0 ≤ weight v) ∧
        (∀ s, coefficientCost s weight (fun _ => 0) ≤ H₁) ∧
        ∀ v ∉ recv₁, ∀ u r, good₁ p v r → ∀ k l,
          v (M₁ p u r k l) ≤ Real.exp (weight v))
    [AddCommGroup R₀] [Fintype R₀] [DecidableEq R₀] [Fintype D₀] [DecidableEq D₀]
    (rem₀ : Finset R₀) (blocks₀ : Finset (Finset R₀))
    (idx₀ : R₀ ≃ Σ g : ↥blocks₀ ⊕ ↥rem₀, Fin (greedyWidth rem₀ blocks₀ g))
    (height₀ : ℝ)
    (row₀ : ∀ r, groupRankHeight (F := F) (fun z => ∃ u k l, M₀ f u r k l = z) height₀)
    (arch₀ : InfinitePlace F → R₀ → Prop)
    (fee₀ : FinitePlace F → ℝ) (a₀ : InfinitePlace F → ℝ)
    (hf₀ : ∀ v, 0 ≤ fee₀ v) (ha₀ : ∀ v, 0 ≤ a₀ v)
    (receiving₀ : ∀ v ∈ recv₀, ∀ u r, good₀ f v r → ∀ k l,
      max 1 (groupRankAbs v (M₀ f u r k l)) ≤ (2 : ℝ) ^ fee₀ v)
    (infinite₀ : ∀ v u r, arch₀ v r → ∀ k l,
      max 1 ‖v.embedding (M₀ f u r k l)‖ ≤ (2 : ℝ) ^ a₀ v)
    [AddCommGroup R₁] [Fintype R₁] [DecidableEq R₁] [Fintype D₁] [DecidableEq D₁]
    (rem₁ : Finset R₁) (blocks₁ : Finset (Finset R₁))
    (idx₁ : R₁ ≃ Σ g : ↥blocks₁ ⊕ ↥rem₁, Fin (greedyWidth rem₁ blocks₁ g))
    (height₁ : ℝ)
    (row₁ : ∀ r, groupRankHeight (F := F) (fun z => ∃ u k l, M₁ f u r k l = z) height₁)
    (arch₁ : InfinitePlace F → R₁ → Prop)
    (fee₁ : FinitePlace F → ℝ) (a₁ : InfinitePlace F → ℝ)
    (hf₁ : ∀ v, 0 ≤ fee₁ v) (ha₁ : ∀ v, 0 ≤ a₁ v)
    (receiving₁ : ∀ v ∈ recv₁, ∀ u r, good₁ f v r → ∀ k l,
      max 1 (groupRankAbs v (M₁ f u r k l)) ≤ (2 : ℝ) ^ fee₁ v)
    (infinite₁ : ∀ v u r, arch₁ v r → ∀ k l,
      max 1 ‖v.embedding (M₁ f u r k l)‖ ≤ (2 : ℝ) ^ a₁ v),
    let N₀ := fun u r => Sum.elim (fun _ : ↥blocks₀ => M₀ f u r)
      (fun _ : ↥rem₀ => (0 : Matrix D₀ D₀ F)) (idx₀ r).1
    let N₁ := fun u r => Sum.elim (fun _ : ↥blocks₁ => M₁ f u r)
      (fun _ : ↥rem₁ => (0 : Matrix D₁ D₁ F)) (idx₁ r).1
    ∃ b : FinitePlace F → ℝ, (∀ v, 0 ≤ b v) ∧
      (∀ s : Finset (FinitePlace F),
        (∑ v ∈ s, groupRankDegree v / Module.finrank ℚ F * b v) ≤ H) ∧
      (∀ u (r : ↥rem₀) i, N₀ u (idx₀.symm ⟨.inr r,i⟩) = 0) ∧
      (∀ u (g : ↥blocks₀) i, N₀ u (idx₀.symm ⟨.inl g,i⟩) = M₀ f u (idx₀.symm ⟨.inl g,i⟩)) ∧
      (∀ r, groupRankHeight (F := F) (fun z => ∃ u k l, N₀ u r k l = z) height₀) ∧
      (∀ v ∉ recv₀, ∀ u r, good₀ f v r → ∀ k l,
        max 1 (groupRankAbs v (N₀ u r k l)) ≤ (2 : ℝ) ^ b v) ∧
      (∀ v ∈ recv₀, ∀ u r, good₀ f v r → ∀ k l,
        max 1 (groupRankAbs v (N₀ u r k l)) ≤ (2 : ℝ) ^ fee₀ v) ∧
      (∀ v u r, arch₀ v r → ∀ k l,
        max 1 ‖v.embedding (N₀ u r k l)‖ ≤ (2 : ℝ) ^ a₀ v) ∧
      (∀ u (r : ↥rem₁) i, N₁ u (idx₁.symm ⟨.inr r,i⟩) = 0) ∧
      (∀ u (g : ↥blocks₁) i, N₁ u (idx₁.symm ⟨.inl g,i⟩) = M₁ f u (idx₁.symm ⟨.inl g,i⟩)) ∧
      (∀ r, groupRankHeight (F := F) (fun z => ∃ u k l, N₁ u r k l = z) height₁) ∧
      (∀ v ∉ recv₁, ∀ u r, good₁ f v r → ∀ k l,
        max 1 (groupRankAbs v (N₁ u r k l)) ≤ (2 : ℝ) ^ b v) ∧
      (∀ v ∈ recv₁, ∀ u r, good₁ f v r → ∀ k l,
        max 1 (groupRankAbs v (N₁ u r k l)) ≤ (2 : ℝ) ^ fee₁ v) ∧
      (∀ v u r, arch₁ v r → ∀ k l,
        max 1 ‖v.embedding (N₁ u r k l)‖ ≤ (2 : ℝ) ^ a₁ v)) := by
  intro F I J A R₀ R₁ D₀ D₁ W₀ W₁ _ _ incidence f hf hinj recv₀ recv₁
    good₀ good₁ M₀ M₁ H₀ H₁ H budget cert₀ cert₁
    _ _ _ _ _ rem₀ blocks₀ idx₀ height₀ row₀ arch₀ fee₀ a₀ hf₀ ha₀ receiving₀ infinite₀
    _ _ _ _ _ rem₁ blocks₁ idx₁ height₁ row₁ arch₁ fee₁ a₁ hf₁ ha₁ receiving₁ infinite₁
    N₀ N₁
  obtain ⟨b, hb, cost, off₀, off₁⟩ := u8SelectedCommonFiniteRows incidence f hf hinj
    recv₀ recv₁ good₀ good₁ M₀ M₁ H₀ H₁ H budget cert₀ cert₁
  obtain ⟨zero₀, keep₀, size₀, away₀, archBound₀⟩ :=
    u8BlockMaskInputs rem₀ blocks₀ idx₀ (M₀ f) height₀ row₀
      (fun v r => v ∉ recv₀ ∧ good₀ f v r) arch₀ b a₀ hb ha₀
      (fun v u r h => off₀ v h.1 u r h.2) infinite₀
  obtain ⟨_, _, _, near₀, _⟩ :=
    u8BlockMaskInputs rem₀ blocks₀ idx₀ (M₀ f) height₀ row₀
      (fun v r => v ∈ recv₀ ∧ good₀ f v r) arch₀ fee₀ a₀ hf₀ ha₀
      (fun v u r h => receiving₀ v h.1 u r h.2) infinite₀
  obtain ⟨zero₁, keep₁, size₁, away₁, archBound₁⟩ :=
    u8BlockMaskInputs rem₁ blocks₁ idx₁ (M₁ f) height₁ row₁
      (fun v r => v ∉ recv₁ ∧ good₁ f v r) arch₁ b a₁ hb ha₁
      (fun v u r h => off₁ v h.1 u r h.2) infinite₁
  obtain ⟨_, _, _, near₁, _⟩ :=
    u8BlockMaskInputs rem₁ blocks₁ idx₁ (M₁ f) height₁ row₁
      (fun v r => v ∈ recv₁ ∧ good₁ f v r) arch₁ fee₁ a₁ hf₁ ha₁
      (fun v u r h => receiving₁ v h.1 u r h.2) infinite₁
  exact ⟨b, hb, cost, zero₀, keep₀, size₀,
    fun v hv u r h => away₀ v u r ⟨hv, h⟩,
    fun v hv u r h => near₀ v u r ⟨hv, h⟩, archBound₀,
    zero₁, keep₁, size₁, fun v hv u r h => away₁ v u r ⟨hv, h⟩,
    fun v hv u r h => near₁ v u r ⟨hv, h⟩, archBound₁⟩
end Q484.Local
