import Mathlib
import N9TerminalWeightSupport
import N9SamePrefixGridBound

theorem Q484.Local.n9IndependentTupleGrid : ∀ {X Y H : Type} [TopologicalSpace Y] (ev : X → Y) (fs : List H) (a N : ℕ)
    (hlen : fs.length ≤ a) (hN : 0 < N) (W Z : Set Y) (η : Y)
    (cut : H → Set Y) (V : ℕ → Set Y)
    (P : ℕ → Finset Y) (m : ℕ → Y → ℕ) (l : ℕ → Y → Y → ℕ) (d : Y → ℕ)
    (S T : Finset X) (hit : X → Prop) (hinj : Function.Injective ev)
    (hW : V 0 = W) (hZ : V fs.length = Z) (hc : IsClosed Z)
    (hV : ∀ i, ∀ hi : i < fs.length, V (i+1) = V i ∩ cut (fs.get ⟨i, hi⟩))
    (h0 : ∀ y, y ∈ W ↔ ∃ p ∈ P 0, y ∈ closure ({p} : Set Y))
    (hm : ∀ i ≤ fs.length, ∀ p, p ∈ P i ↔ 0 < m i p)
    (hrec : ∀ i < fs.length, ∀ q, m (i+1) q = ∑ p ∈ P i, m i p * l i p q)
    (hcut : ∀ i, ∀ hi : i < fs.length, ∀ p ∈ P i, ∀ y,
      y ∈ closure ({p} : Set Y) ∩ cut (fs.get ⟨i, hi⟩) ↔
        ∃ q, 0 < l i p q ∧ y ∈ closure ({q} : Set Y))
    (hclosed : ∀ p ∈ Z, IsClosed ({p} : Set Y))
    (hS : ∀ x, x ∈ S ↔ ev x ∈ Z) (hT : ∀ x, x ∈ T ↔ x ∈ S ∧ hit x)
    (hkeep : ∀ x, hit x → (ev x ∈ Z ↔ ev x ∈ W))
    (hinit : (∑ p ∈ P 0, m 0 p * d p) = d η)
    (hpoint : ∀ p ∈ P fs.length, d p = 1)
    (hstep : ∀ i < fs.length, ∀ p ∈ P i,
      (∑ q ∈ P (i+1), l i p q * d q) = N^2 * d p),
    (∀ x, x ∈ T ↔ ev x ∈ W ∧ hit x) ∧ T.card ≤ d η * N^(2*a) := by
  intro X Y H _ ev fs a N hlen hN W Z η cut V P m l d S T hit hinj
    hW hZ hc hV h0 hm hrec hcut hclosed hS hT hkeep hinit hpoint hstep
  obtain ⟨_, _, _, _, hmem, hsub, hpos⟩ :=
    Q484.Local.n9TerminalWeightSupport ev fs W Z cut V P m l S T hit
      hW hZ hc hV h0 hm hrec hcut hclosed hS hT
  obtain ⟨hTS, _, hbound⟩ :=
    Q484.Local.n9SamePrefixGridBound ev fs a N hlen hN S T P m l d hinj hsub
      (fun x hx => (hmem x).mp hx) hpos hpoint (fun i hi q _ => hrec i hi q) hstep
  constructor
  · intro x
    rw [hT x, hS x]
    exact ⟨fun h => ⟨(hkeep x h.2).mp h.1, h.2⟩,
      fun h => ⟨(hkeep x h.2).mpr h.1, h.2⟩⟩
  · rw [hinit] at hbound
    exact hTS.trans hbound
