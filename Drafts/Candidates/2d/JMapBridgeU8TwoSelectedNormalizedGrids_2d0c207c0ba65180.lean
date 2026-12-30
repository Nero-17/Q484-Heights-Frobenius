import JMapSevenU8TwoRowSelection
import JMapBridgeU8SelectedRowsNormalizedGrid

namespace Q484.Local
open scoped NumberField Classical
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192
theorem u8TwoSelectedNormalizedGrids : (open scoped NumberField Classical in
∀ {F : Type} [Field F] [NumberField F] (fw : Q484.Local.fullBallApproximation F)
    {I J A : Type} [Fintype I] [Nonempty I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [AddCommGroup A] [Fintype A] [DecidableEq A]
    {R₀ R₁ : Type}
    [AddCommGroup R₀] [Fintype R₀] [DecidableEq R₀]
    [AddCommGroup R₁] [Fintype R₁] [DecidableEq R₁]
    {N g C : ℕ} (hN : 0 < N) (hg : 0 < g)
    (hA : Fintype.card A = N ^ (2*g)) (e₀ : (J → A) ↪ R₀) (e₁ : (J → A) ↪ R₁)
    (loci : ∀ K : Finset I, J → Finset (↥K → A))
    (hbad : ∀ K : Finset I, K.card = g+1 → ∀ j,
      (loci K j).card ≤ C * N ^ (2 * (g + (g+1)*(g-1))))
    (recv₀ : Finset (NumberField.FinitePlace F)) (recv₁ : Finset (NumberField.FinitePlace F)) (c q : ℕ)
    (hq : 0 < q) (hc : c ≤ Fintype.card I) (hcg : Fintype.card J * g ≤ c)
    (hi : 3 * ((Fintype.card I).choose (g+1) * (Fintype.card J * C)) < N^2)
    (hp : 3 * (Fintype.card I * Fintype.card I) < Fintype.card (J → A))
    (ht : 3 * (((recv₀.card + Fintype.card (NumberField.InfinitePlace F))*Fintype.card R₀ +
      (recv₁.card + Fintype.card (NumberField.InfinitePlace F))*Fintype.card R₁) * (Fintype.card I).choose c) < q^c)
    (accept₀ : ↥recv₀ → R₀ → Prop) (arch₀ : (NumberField.InfinitePlace F) → R₀ → Prop)
    (accept₁ : ↥recv₁ → R₁ → Prop) (arch₁ : (NumberField.InfinitePlace F) → R₁ → Prop)
    (good₀ : (I → J → A) → (NumberField.FinitePlace F) → R₀ → Prop)
    (good₁ : (I → J → A) → (NumberField.FinitePlace F) → R₁ → Prop)
    (ha₀ : ∀ v x, (Finset.univ.filter fun a : J → A => ¬ accept₀ v (x + e₀ a)).card*q ≤ Fintype.card (J → A))
    (hw₀ : ∀ w x, (Finset.univ.filter fun a : J → A => ¬ arch₀ w (x + e₀ a)).card*q ≤ Fintype.card (J → A))
    (ha₁ : ∀ v x, (Finset.univ.filter fun a : J → A => ¬ accept₁ v (x + e₁ a)).card*q ≤ Fintype.card (J → A))
    (hw₁ : ∀ w x, (Finset.univ.filter fun a : J → A => ¬ arch₁ w (x + e₁ a)).card*q ≤ Fintype.card (J → A)),
    let incidence := (Finset.powersetCard (g+1) (Finset.univ : Finset I)).biUnion
      (fun K => Q484.Local.incidenceSamples K (Q484.Local.productLoci (loci K)))
    (∀ f ∉ incidence, Function.Injective f → ∀ (v : ↥recv₀) x, accept₀ v x → good₀ f v.val x) →
    (∀ f ∉ incidence, Function.Injective f → ∀ (v : ↥recv₁) x, accept₁ v x → good₁ f v.val x) →
    (∀ f ∉ incidence, Function.Injective f → ∀ l ∉ recv₀, ∀ x,
      (Finset.univ.filter fun i => ¬ good₀ f l (x + e₀ (f i))).card ≤ c) →
    (∀ f ∉ incidence, Function.Injective f → ∀ l ∉ recv₁, ∀ x,
      (Finset.univ.filter fun i => ¬ good₁ f l (x + e₁ (f i))).card ≤ c) →
    ∃ (f : I → J → A) (S₀ : Finset R₀) (S₁ : Finset R₁),
      f ∉ incidence ∧ Function.Injective f ∧
      S₀ = Finset.univ.image (fun i => e₀ (f i)) ∧ S₁ = Finset.univ.image (fun i => e₁ (f i)) ∧
      S₀.Nonempty ∧ S₁.Nonempty ∧ S₀.card = Fintype.card I ∧ S₁.card = Fintype.card I ∧
      (∀ l x, (S₀.filter fun y => ¬ good₀ f l (x+y)).card ≤ c) ∧
      (∀ w x, (S₀.filter fun y => ¬ arch₀ w (x+y)).card ≤ c) ∧
      (∀ l x, (S₁.filter fun y => ¬ good₁ f l (x+y)).card ≤ c) ∧
      (∀ w x, (S₁.filter fun y => ¬ arch₁ w (x+y)).card ≤ c) ∧
      (∀ d : ℕ, 1 ≤ d → d^2 ≤ S₀.card →
    ∃ (rem : Finset R₀) (blocks : Finset (Finset R₀))
      (idx : R₀ ≃ Σ g : ↥blocks ⊕ ↥rem, Fin (Q484.Local.greedyWidth rem blocks g)),
    rem.card * d < Fintype.card R₀ ∧
    (blocks.card + rem.card)*d ≤ 2*Fintype.card R₀ ∧
    (∀ B : ↥blocks, S₀.card ≤ B.val.card*d) ∧
    (∀ g, Q484.Local.greedyWidth rem blocks g ≤ S₀.card) ∧
    (∀ g, ∃ (x : R₀) (emb : Fin (Q484.Local.greedyWidth rem blocks g) ↪ ↥S₀),
      (∀ i, x + (emb i).val = idx.symm ⟨g,i⟩) ∧
      ∀ P : R₀ → Prop, (∀ a, (S₀.filter fun y => ¬ P (a+y)).card ≤ c) →
        (Finset.univ.filter fun i : Fin (Q484.Local.greedyWidth rem blocks g) => ¬ P (idx.symm ⟨g,i⟩)).card ≤ c) ∧
    ∀ {D W : Type} [Fintype D] [DecidableEq D]
    (M : W → R₀ → Matrix D D F)
    (discard : ∀ u (r : ↥rem) i, M u (idx.symm ⟨.inr r,i⟩) = 0)
    (H : ℝ) (hh : 0 ≤ H)
    (row : ∀ r, Q484.Local.groupRankHeight (F := F) (fun z => ∃ u k l, M u r k l = z) H)
    (b : NumberField.FinitePlace F → ℝ) (a : NumberField.InfinitePlace F → ℝ)
    (reg : ∀ v u r, good₀ f v r → ∀ k l, max 1 (Q484.Local.groupRankAbs v (M u r k l)) ≤ (2 : ℝ) ^ b v)
    (reg' : ∀ v u r, arch₀ v r → ∀ k l, max 1 ‖v.embedding (M u r k l)‖ ≤ (2 : ℝ) ^ a v)
    (H₀ : ℝ) (hb : ∀ v, 0 ≤ b v) (ha : ∀ v, 0 ≤ a v)
    (total : ∀ s : Finset (NumberField.FinitePlace F),
      (∑ v ∈ s, Q484.Local.groupRankDegree v / Module.finrank ℚ F * b v) +
        (∑ v : NumberField.InfinitePlace F, (v.mult : ℝ) / Module.finrank ℚ F * a v) ≤ H₀),
    let T := S₀.card
    let B := ⌈(T : ℝ) * H + Real.logb 2 ((Module.finrank ℚ F : ℝ) * Q484.Division.rootDiscr F)⌉₊ + 1
    let t := Q484.Local.greedyWidth rem blocks
    let bad := fun g v => Finset.univ.filter fun i : Fin (t g) => ¬ good₀ f v (idx.symm ⟨g,i⟩)
    let bad' := fun g v => Finset.univ.filter fun i : Fin (t g) => ¬ arch₀ v (idx.symm ⟨g,i⟩)
    let raw := fun u g => Matrix.of fun i j : Fin (t g) × D =>
      if i.1 = j.1 then M u (idx.symm ⟨g,j.1⟩) i.2 j.2 else 0
    let A := fun u => Q484.Local.u8RowMatrix (M u)
    (∀ g v, (bad g v).card ≤ c) ∧ (∀ g v, (bad' g v).card ≤ c) ∧
    (∀ u, A u = Q484.Local.sumGrid (Q484.Local.gridBlockIndex idx D) (raw u)) ∧
    (∀ u (r : ↥rem), raw u (.inr r) = 0) ∧
    ∃ C : Matrix (R₀ × D) (R₀ × D) F, ∃ P : ∀ g, Matrix (Fin (t g) × D) (Fin (t g) × D) F,
      C = Q484.Local.sumGrid (Q484.Local.gridBlockIndex idx D) P ∧
      (∀ g, (1 - P g).rank ≤ c * Fintype.card D) ∧
      (1 - C).rank * d ≤ 2 * c * Fintype.card (R₀ × D) ∧
      Q484.Local.groupRankHeight (F := F) (fun z => ∃ u i j, (A u * C) i j = z)
        (H₀ + B + c * Real.logb 2 T.factorial + ((3*c+2 : ℕ) : ℝ) * Real.logb 2 (2 * T)) ∧
      (∀ (v : NumberField.FinitePlace F) u i j, Q484.Local.groupRankAbs v ((A u * C) i j) ≤
        (2 : ℝ) ^ (b v + B + c * Real.logb 2 T.factorial)) ∧
      ∀ (s : Finset W) (x : W → F),
        ((∑ u ∈ s, x u • A u) - ∑ u ∈ s, x u • (A u * C)).rank * d ≤
          2 * c * Fintype.card (R₀ × D)) ∧
      (∀ d : ℕ, 1 ≤ d → d^2 ≤ S₁.card →
    ∃ (rem : Finset R₁) (blocks : Finset (Finset R₁))
      (idx : R₁ ≃ Σ g : ↥blocks ⊕ ↥rem, Fin (Q484.Local.greedyWidth rem blocks g)),
    rem.card * d < Fintype.card R₁ ∧
    (blocks.card + rem.card)*d ≤ 2*Fintype.card R₁ ∧
    (∀ B : ↥blocks, S₁.card ≤ B.val.card*d) ∧
    (∀ g, Q484.Local.greedyWidth rem blocks g ≤ S₁.card) ∧
    (∀ g, ∃ (x : R₁) (emb : Fin (Q484.Local.greedyWidth rem blocks g) ↪ ↥S₁),
      (∀ i, x + (emb i).val = idx.symm ⟨g,i⟩) ∧
      ∀ P : R₁ → Prop, (∀ a, (S₁.filter fun y => ¬ P (a+y)).card ≤ c) →
        (Finset.univ.filter fun i : Fin (Q484.Local.greedyWidth rem blocks g) => ¬ P (idx.symm ⟨g,i⟩)).card ≤ c) ∧
    ∀ {D W : Type} [Fintype D] [DecidableEq D]
    (M : W → R₁ → Matrix D D F)
    (discard : ∀ u (r : ↥rem) i, M u (idx.symm ⟨.inr r,i⟩) = 0)
    (H : ℝ) (hh : 0 ≤ H)
    (row : ∀ r, Q484.Local.groupRankHeight (F := F) (fun z => ∃ u k l, M u r k l = z) H)
    (b : NumberField.FinitePlace F → ℝ) (a : NumberField.InfinitePlace F → ℝ)
    (reg : ∀ v u r, good₁ f v r → ∀ k l, max 1 (Q484.Local.groupRankAbs v (M u r k l)) ≤ (2 : ℝ) ^ b v)
    (reg' : ∀ v u r, arch₁ v r → ∀ k l, max 1 ‖v.embedding (M u r k l)‖ ≤ (2 : ℝ) ^ a v)
    (H₀ : ℝ) (hb : ∀ v, 0 ≤ b v) (ha : ∀ v, 0 ≤ a v)
    (total : ∀ s : Finset (NumberField.FinitePlace F),
      (∑ v ∈ s, Q484.Local.groupRankDegree v / Module.finrank ℚ F * b v) +
        (∑ v : NumberField.InfinitePlace F, (v.mult : ℝ) / Module.finrank ℚ F * a v) ≤ H₀),
    let T := S₁.card
    let B := ⌈(T : ℝ) * H + Real.logb 2 ((Module.finrank ℚ F : ℝ) * Q484.Division.rootDiscr F)⌉₊ + 1
    let t := Q484.Local.greedyWidth rem blocks
    let bad := fun g v => Finset.univ.filter fun i : Fin (t g) => ¬ good₁ f v (idx.symm ⟨g,i⟩)
    let bad' := fun g v => Finset.univ.filter fun i : Fin (t g) => ¬ arch₁ v (idx.symm ⟨g,i⟩)
    let raw := fun u g => Matrix.of fun i j : Fin (t g) × D =>
      if i.1 = j.1 then M u (idx.symm ⟨g,j.1⟩) i.2 j.2 else 0
    let A := fun u => Q484.Local.u8RowMatrix (M u)
    (∀ g v, (bad g v).card ≤ c) ∧ (∀ g v, (bad' g v).card ≤ c) ∧
    (∀ u, A u = Q484.Local.sumGrid (Q484.Local.gridBlockIndex idx D) (raw u)) ∧
    (∀ u (r : ↥rem), raw u (.inr r) = 0) ∧
    ∃ C : Matrix (R₁ × D) (R₁ × D) F, ∃ P : ∀ g, Matrix (Fin (t g) × D) (Fin (t g) × D) F,
      C = Q484.Local.sumGrid (Q484.Local.gridBlockIndex idx D) P ∧
      (∀ g, (1 - P g).rank ≤ c * Fintype.card D) ∧
      (1 - C).rank * d ≤ 2 * c * Fintype.card (R₁ × D) ∧
      Q484.Local.groupRankHeight (F := F) (fun z => ∃ u i j, (A u * C) i j = z)
        (H₀ + B + c * Real.logb 2 T.factorial + ((3*c+2 : ℕ) : ℝ) * Real.logb 2 (2 * T)) ∧
      (∀ (v : NumberField.FinitePlace F) u i j, Q484.Local.groupRankAbs v ((A u * C) i j) ≤
        (2 : ℝ) ^ (b v + B + c * Real.logb 2 T.factorial)) ∧
      ∀ (s : Finset W) (x : W → F),
        ((∑ u ∈ s, x u • A u) - ∑ u ∈ s, x u • (A u * C)).rank * d ≤
          2 * c * Fintype.card (R₁ × D))) := by
  intro F _ _ fw I J A _ _ _ _ _ _ _ _ R₀ R₁ _ _ _ _ _ _ N g C hN hg hA e₀ e₁
    loci hbad recv₀ recv₁ c q hq hc hcg hi hp ht accept₀ arch₀ accept₁ arch₁
    good₀ good₁ ha₀ hw₀ ha₁ hw₁ incidence recvGood₀ recvGood₁ other₀ other₁
  obtain ⟨f, S₀, S₁, hf, inj, eq₀, eq₁, ne₀, ne₁, card₀, card₁, small₀,
      inf₀, small₁, inf₁, blocks₀, blocks₁⟩ :=
    u8TwoRowSelection hN hg hA e₀ e₁ loci hbad recv₀ recv₁ c q hq hc hcg hi hp ht
      accept₀ arch₀ accept₁ arch₁ good₀ good₁ ha₀ hw₀ ha₁ hw₁ recvGood₀ recvGood₁
      other₀ other₁
  refine ⟨f, S₀, S₁, hf, inj, eq₀, eq₁, ne₀, ne₁, card₀, card₁, small₀,
    inf₀, small₁, inf₁, ?_, ?_⟩

  · intro d hd hs
    obtain ⟨rem, blocks, idx, hr, count, hl, width, repr⟩ := blocks₀ d
    refine ⟨rem, blocks, idx, hr, count hs, hl, width, repr, ?_⟩
    intro D W _ _ M discard H hh row b a reg regArch H₀ hb ha total
    exact u8SelectedRowsNormalizedGrid fw S₀ c d (Finset.card_pos.mpr ne₀) hd hs
      rem blocks idx hr hl width repr M discard H hh row (good₀ f) arch₀ small₀ inf₀
      b a reg regArch H₀ hb ha total

  · intro d hd hs
    obtain ⟨rem, blocks, idx, hr, count, hl, width, repr⟩ := blocks₁ d
    refine ⟨rem, blocks, idx, hr, count hs, hl, width, repr, ?_⟩
    intro D W _ _ M discard H hh row b a reg regArch H₀ hb ha total
    exact u8SelectedRowsNormalizedGrid fw S₁ c d (Finset.card_pos.mpr ne₁) hd hs
      rem blocks idx hr hl width repr M discard H hh row (good₁ f) arch₁ small₁ inf₁
      b a reg regArch H₀ hb ha total

end Q484.Local
