import Q484.Criterion.DiscBadCount

theorem Q484.Mixed.u10NodeBadRows :
  ∀ {G T D Y W : Type} [AddGroup G] [Fintype G] [Fintype T] [Nonempty T]
    [Fintype D] [Fintype Y] (e : Y ≃ G × D) (shift : T → G)
    (accept : W → G → Prop) [∀ v, DecidablePred (accept v)]
    (Φ : W → Equiv.Perm G) (q : ℕ) (hq : 0 < q)
    (ha : ∀ v x, (Finset.univ.filter fun t => ¬ accept v (x + shift t)).card * q ≤ Fintype.card T),
    ∃ bad : W → Finset Y, ∀ v,
      (bad v).card ≤ Fintype.card Y / q ∧
      (∀ i, i ∈ bad v ↔ ¬ accept v (Φ v (e i).1)) ∧
      ∀ i ∉ bad v, accept v (Φ v (e i).1) := by
  intro G T D Y W _ _ _ _ _ _ e shift accept _ Φ q hq ha
  classical
  let rejected := fun v => Finset.univ.filter fun x => ¬ accept v (Φ v x)
  let bad := fun v => ((rejected v).product (Finset.univ : Finset D)).map e.symm.toEmbedding
  refine ⟨bad, ?_⟩
  intro v
  have mem (i : Y) : i ∈ bad v ↔ ¬ accept v (Φ v (e i).1) := by
    constructor
    · intro hi
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hi
      change ¬ accept v (Φ v (e (e.symm x)).1)
      rw [e.apply_symm_apply]
      exact (Finset.mem_filter.mp (Finset.mem_product.mp hx).1).2
    · intro hi
      exact Finset.mem_map.mpr ⟨e i, Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, Finset.mem_univ _⟩,
        e.symm_apply_apply i⟩
  refine ⟨?_, mem, fun i hi => Classical.byContradiction fun hn => hi ((mem i).mpr hn)⟩
  apply (Nat.le_div_iff_mul_le hq).mpr
  have bound : (rejected v).card * q ≤ Fintype.card G :=
    Q484.Criterion.translatedBadCount (accept v) shift (ha v) (Φ v)
  unfold bad
  rw [Finset.card_map, Finset.card_product, Finset.card_univ, Fintype.card_congr e,
    Fintype.card_prod, Nat.mul_right_comm]
  exact Nat.mul_le_mul_right _ bound
