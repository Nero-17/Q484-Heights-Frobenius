import Q484.ReceivingFull.BadRank
import Q484.MixedFull.CommonRankBudget

theorem Q484.Mixed.u10UniformDeletedRank :
open scoped Classical in
∀ {F D G V Ω : Type} [Field F] [Fintype D] [Fintype G]
    (L : V → Type) [∀ v, NormedField (L v)] (embed : ∀ v, F →+* L v)
    (Z : Ω → Matrix (D × G) (D × G) F)
    (original : ∀ v, Ω → Matrix (D × G) (D × G) (L v))
    (bad : V → Finset G) (deleted : ℕ)
    (he : ∀ v u (i : D × G), i.2 ∉ bad v → ∀ j, embed v (Z u i j) = original v u i j)
    (hd : ∀ v (u : Ω), Fintype.card D * (bad v).card ≤ deleted)
    (proj trim : Matrix (D × G) (D × G) F)
    (R : ℝ) (c s a₁ : ℕ) (hR : 0 < R)
    (hdel : (deleted:ℝ)*R^31 ≤ (Fintype.card (D × G):ℝ)*1)
    (hp : ((1-proj).rank:ℝ)*R^31 ≤ (Fintype.card (D × G):ℝ)*(2*(c:ℝ)))
    (ht : ((1-trim).rank:ℝ)*R^31 ≤ (Fintype.card (D × G):ℝ)*(2*(s:ℝ)))
    (ha : 1 + 2*(c:ℝ) + 4*(s:ℝ) ≤ (a₁:ℝ)),
    (∀ v u, ((Z u).map (embed v) - original v u).rank ≤ deleted) ∧
    (deleted + (1-proj).rank + 2*(1-trim).rank)*⌊R⌋₊^31 ≤ a₁ * Fintype.card (D × G) := by
  classical
  intro F D G V Ω _ _ _ L _ embed Z original bad deleted he hd proj trim R c s a₁ hR hdel hp ht ha
  constructor
  · intro v u
    refine (Q484.ReceivingFull.bad_rows (embed v) (Z u) (original v u)
      ((Finset.univ : Finset D) ×ˢ bad v) ?_).trans ?_
    · intro i hi j
      exact he v u i (fun h => hi (Finset.mem_product.mpr ⟨Finset.mem_univ _, h⟩)) j
    · simpa only [Finset.card_product, Finset.card_univ] using hd v u
  · have haux : 1 + 2*(c:ℝ) ≤ ((1 + 2*(c:ℝ))/R)*R :=
      le_of_eq (div_mul_cancel₀ _ hR.ne').symm
    exact (Q484.Mixed.commonRankBudget hR hdel hp ht ha haux).1
