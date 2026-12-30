import JMapSevenU8TwoRowSelection
namespace Q484.Local
open Finset
open scoped Classical
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
theorem u8WeightedTwoRowSelection : ∀ {I J A : Type} [Fintype I] [Nonempty I] [DecidableEq I] [Fintype J] [DecidableEq J] [AddCommGroup A] [Fintype A] [DecidableEq A] {R₀ R₁ L W₀ W₁ : Type} [AddCommGroup R₀] [Fintype R₀] [DecidableEq R₀] [AddCommGroup R₁] [Fintype R₁] [DecidableEq R₁] [Fintype W₀] [Fintype W₁] {N g C : ℕ} (hN : 0 < N) (hg : 0 < g)
    (hA : Fintype.card A = N ^ (2*g)) (e₀ : (J → A) ↪ R₀) (e₁ : (J → A) ↪ R₁)
    (loci : ∀ K : Finset I, J → Finset (↥K → A))
    (hbad : ∀ K : Finset I, K.card = g+1 → ∀ j,
      (loci K j).card ≤ C * N ^ (2 * (g + (g+1)*(g-1))))
    (recv₀ : Finset L) (recv₁ : Finset L) (c q : ℕ)
    (hq : 0 < q) (hc : c ≤ Fintype.card I) (hcg : Fintype.card J * g ≤ c)
    (hi : 3 * ((Fintype.card I).choose (g+1) * (Fintype.card J * C)) < N^2)
    (hp : 3 * (Fintype.card I * Fintype.card I) < Fintype.card (J → A))
    (ht : 3 * (((recv₀.card + Fintype.card W₀)*Fintype.card R₀ +
      (recv₁.card + Fintype.card W₁)*Fintype.card R₁) * (Fintype.card I).choose c) < q^c)
    (accept₀ : ↥recv₀ → R₀ → Prop) (arch₀ : W₀ → R₀ → Prop)
    (accept₁ : ↥recv₁ → R₁ → Prop) (arch₁ : W₁ → R₁ → Prop)
    (good₀ : (I → J → A) → L → R₀ → Prop)
    (good₁ : (I → J → A) → L → R₁ → Prop)
    (ha₀ : ∀ v x, (univ.filter fun a : J → A => ¬ accept₀ v (x + e₀ a)).card*q ≤ Fintype.card (J → A))
    (hw₀ : ∀ w x, (univ.filter fun a : J → A => ¬ arch₀ w (x + e₀ a)).card*q ≤ Fintype.card (J → A))
    (ha₁ : ∀ v x, (univ.filter fun a : J → A => ¬ accept₁ v (x + e₁ a)).card*q ≤ Fintype.card (J → A))
    (hw₁ : ∀ w x, (univ.filter fun a : J → A => ¬ arch₁ w (x + e₁ a)).card*q ≤ Fintype.card (J → A)),
    let incidence := (powersetCard (g+1) (univ : Finset I)).biUnion
      (fun K => incidenceSamples K (productLoci (loci K)))
    (∀ f ∉ incidence, Function.Injective f → ∀ (v : ↥recv₀) x, accept₀ v x → good₀ f v.val x) →
    (∀ f ∉ incidence, Function.Injective f → ∀ (v : ↥recv₁) x, accept₁ v x → good₁ f v.val x) →
    ∀ (ω : L → ℝ) (H₀ H₁ H : ℝ) (budget : H₀ + H₁ ≤ H)
      (cost₀ : L → R₀ → ℝ) (cost₁ : L → R₁ → ℝ),
    (∀ f ∉ incidence, Function.Injective f →
      ∃ b : L → ℝ, (∀ v, 0 ≤ b v) ∧
        (∀ s : Finset L, (∑ v ∈ s, ω v * b v) ≤ H₀) ∧
        (∀ v ∉ recv₀, ∀ x, (univ.filter fun i => ¬ good₀ f v (x + e₀ (f i))).card ≤ Fintype.card J * g) ∧
        ∀ v ∉ recv₀, ∀ y, good₀ f v y → cost₀ v y ≤ b v) →
    (∀ f ∉ incidence, Function.Injective f →
      ∃ b : L → ℝ, (∀ v, 0 ≤ b v) ∧
        (∀ s : Finset L, (∑ v ∈ s, ω v * b v) ≤ H₁) ∧
        (∀ v ∉ recv₁, ∀ x, (univ.filter fun i => ¬ good₁ f v (x + e₁ (f i))).card ≤ Fintype.card J * g) ∧
        ∀ v ∉ recv₁, ∀ y, good₁ f v y → cost₁ v y ≤ b v) →
    ∃ (f : I → J → A) (S₀ : Finset R₀) (S₁ : Finset R₁),
      f ∉ incidence ∧ Function.Injective f ∧
      S₀ = univ.image (fun i => e₀ (f i)) ∧ S₁ = univ.image (fun i => e₁ (f i)) ∧
      S₀.Nonempty ∧ S₁.Nonempty ∧ S₀.card = Fintype.card I ∧ S₁.card = Fintype.card I ∧
      (∀ l x, (S₀.filter fun y => ¬ good₀ f l (x+y)).card ≤ c) ∧
      (∀ w x, (S₀.filter fun y => ¬ arch₀ w (x+y)).card ≤ c) ∧
      (∀ l x, (S₁.filter fun y => ¬ good₁ f l (x+y)).card ≤ c) ∧
      (∀ w x, (S₁.filter fun y => ¬ arch₁ w (x+y)).card ≤ c) ∧
      U8BlockIndex S₀ c ∧ U8BlockIndex S₁ c ∧
      ∃ b : L → ℝ, (∀ v, 0 ≤ b v) ∧
        (∀ s : Finset L, (∑ v ∈ s, ω v * b v) ≤ H) ∧
        (∀ v ∉ recv₀, ∀ x, (S₀.filter fun y => b v < cost₀ v (x+y)).card ≤ c) ∧
        (∀ v ∉ recv₁, ∀ x, (S₁.filter fun y => b v < cost₁ v (x+y)).card ≤ c) := by
  intro I J A _ _ _ _ _ _ _ _ R₀ R₁ L W₀ W₁ _ _ _ _ _ _ _ _ N g C hN hg hA e₀ e₁
    loci hbad recv₀ recv₁ c q hq hc hcg hi hp ht accept₀ arch₀ accept₁ arch₁
    good₀ good₁ ha₀ hw₀ ha₁ hw₁ incidence recvGood₀ recvGood₁ ω H₀ H₁ H budget
    cost₀ cost₁ cert₀ cert₁
  obtain ⟨f, S₀, S₁, hf, inj, eq₀, eq₁, ne₀, ne₁, card₀, card₁, small₀,
      inf₀, small₁, inf₁, blocks₀, blocks₁⟩ :=
    u8TwoRowSelection hN hg hA e₀ e₁ loci hbad recv₀ recv₁ c q hq hc hcg hi hp ht
      accept₀ arch₀ accept₁ arch₁ good₀ good₁ ha₀ hw₀ ha₁ hw₁ recvGood₀ recvGood₁
      (fun f hf hinj v hv x =>
        ((cert₀ f hf hinj).choose_spec.2.2.1 v hv x).trans hcg)
      (fun f hf hinj v hv x =>
        ((cert₁ f hf hinj).choose_spec.2.2.1 v hv x).trans hcg)
  obtain ⟨b₀, pos₀, sum₀, _, reg₀⟩ := cert₀ f hf inj
  obtain ⟨b₁, pos₁, sum₁, _, reg₁⟩ := cert₁ f hf inj
  refine ⟨f, S₀, S₁, hf, inj, eq₀, eq₁, ne₀, ne₁, card₀, card₁, small₀,
    inf₀, small₁, inf₁, blocks₀, blocks₁, fun v => b₀ v + b₁ v,
    fun v => add_nonneg (pos₀ v) (pos₁ v), ?_, ?_, ?_⟩
  · intro s
    simp only [mul_add, Finset.sum_add_distrib]
    exact (add_le_add (sum₀ s) (sum₁ s)).trans budget
  · intro v hv x
    refine (Finset.card_le_card ?_).trans (small₀ v x)
    intro y hy
    obtain ⟨mem, large⟩ := Finset.mem_filter.mp hy
    exact Finset.mem_filter.mpr ⟨mem, fun good =>
      (not_lt_of_ge ((reg₀ v hv _ good).trans (le_add_of_nonneg_right (pos₁ v)))) large⟩
  · intro v hv x
    refine (Finset.card_le_card ?_).trans (small₁ v x)
    intro y hy
    obtain ⟨mem, large⟩ := Finset.mem_filter.mp hy
    exact Finset.mem_filter.mpr ⟨mem, fun good =>
      (not_lt_of_ge ((reg₁ v hv _ good).trans (le_add_of_nonneg_left (pos₀ v)))) large⟩

end Q484.Local
