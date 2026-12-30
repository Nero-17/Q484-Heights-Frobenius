import Mathlib

theorem Q484.Local.n9TerminalWeightSupport : ∀ {X Y H : Type} [TopologicalSpace Y] (ev : X → Y) (fs : List H)
    (W Z : Set Y) (cut : H → Set Y) (V : ℕ → Set Y)
    (P : ℕ → Finset Y) (m : ℕ → Y → ℕ) (l : ℕ → Y → Y → ℕ)
    (S T : Finset X) (hit : X → Prop)
    (hW : V 0 = W) (hZ : V fs.length = Z) (hc : IsClosed Z)
    (hV : ∀ i, ∀ hi : i < fs.length, V (i+1) = V i ∩ cut (fs.get ⟨i, hi⟩))
    (h0 : ∀ y, y ∈ W ↔ ∃ p ∈ P 0, y ∈ closure ({p} : Set Y))
    (hm : ∀ i ≤ fs.length, ∀ p, p ∈ P i ↔ 0 < m i p)
    (hrec : ∀ i < fs.length, ∀ q, m (i+1) q = ∑ p ∈ P i, m i p * l i p q)
    (hcut : ∀ i, ∀ hi : i < fs.length, ∀ p ∈ P i, ∀ y,
      y ∈ closure ({p} : Set Y) ∩ cut (fs.get ⟨i, hi⟩) ↔
        ∃ q, 0 < l i p q ∧ y ∈ closure ({q} : Set Y))
    (hclosed : ∀ p ∈ Z, IsClosed ({p} : Set Y))
    (hS : ∀ x, x ∈ S ↔ ev x ∈ Z) (hT : ∀ x, x ∈ T ↔ x ∈ S ∧ hit x),
    (∀ i ≤ fs.length, ∀ y, y ∈ V i ↔ ∃ p ∈ P i, y ∈ closure ({p} : Set Y)) ∧
    (↑(P fs.length) : Set Y) = Z ∧ IsClosed (Function.support (m fs.length)) ∧
    Function.support (m fs.length) = Z ∧
    (∀ x, x ∈ S ↔ ev x ∈ P fs.length) ∧ T ⊆ S ∧
    (∀ p ∈ P fs.length, 0 < m fs.length p) := by
  classical
  intro X Y H _ ev fs W Z cut V P m l S T hit hW hZ hc hV h0 hm hrec hcut hclosed hS hT
  have layers : ∀ i ≤ fs.length, ∀ y, y ∈ V i ↔ ∃ p ∈ P i, y ∈ closure ({p} : Set Y) := by
    intro i
    induction i with
    | zero =>
      intro _ y
      rw [hW]
      exact h0 y
    | succ i ih =>
      intro hi y
      have hi' : i < fs.length := hi
      rw [hV i hi']
      constructor
      · rintro ⟨hy, hcy⟩
        obtain ⟨p, hp, hyp⟩ := (ih hi'.le y).mp hy
        obtain ⟨q, hq, hyq⟩ := (hcut i hi' p hp y).mp ⟨hyp, hcy⟩
        refine ⟨q, (hm (i+1) hi q).mpr ?_, hyq⟩
        rw [hrec i hi' q]
        exact lt_of_lt_of_le (Nat.mul_pos ((hm i hi'.le p).mp hp) hq)
          (Finset.single_le_sum (f := fun r => m i r * l i r q) (fun _ _ => Nat.zero_le _) hp)
      · rintro ⟨q, hq, hyq⟩
        have hsum := (hm (i+1) hi q).mp hq
        rw [hrec i hi' q] at hsum
        have hex : ∃ p ∈ P i, 0 < l i p q := by
          by_contra! hn
          have he : (∑ p ∈ P i, m i p * l i p q) = 0 := by
            apply Finset.sum_eq_zero
            intro p hp
            have hz : l i p q = 0 := by have := hn p hp; omega
            rw [hz, mul_zero]
          exact (ne_of_gt hsum) he
        obtain ⟨p, hp, hpq⟩ := hex
        obtain ⟨hyp, hcy⟩ := (hcut i hi' p hp y).mpr ⟨q, hpq, hyq⟩
        exact ⟨(ih hi'.le y).mpr ⟨p, hp, hyp⟩, hcy⟩
  have incl : ∀ p ∈ P fs.length, p ∈ Z := by
    intro p hp
    rw [← hZ]
    exact (layers _ le_rfl p).mpr ⟨p, hp, subset_closure (Set.mem_singleton p)⟩
  have heq : (↑(P fs.length) : Set Y) = Z := by
    ext y
    constructor
    · exact incl y
    · intro hy
      rw [← hZ] at hy
      obtain ⟨p, hp, hyp⟩ := (layers _ le_rfl y).mp hy
      rw [(hclosed p (incl p hp)).closure_eq] at hyp
      exact (Set.mem_singleton_iff.mp hyp).symm ▸ hp
  have hsupp : Function.support (m fs.length) = Z := by
    rw [← heq]
    ext p
    exact Nat.pos_iff_ne_zero.symm.trans (hm _ le_rfl p).symm
  refine ⟨layers, heq, hsupp.symm ▸ hc, hsupp, ?_, ?_, fun p hp => (hm _ le_rfl p).mp hp⟩
  · intro x
    rw [hS x, ← heq]
    exact Iff.rfl
  · intro x hx
    exact ((hT x).mp hx).1
