import Mathlib
import N9IndependentTupleGrid

open scoped Classical
set_option maxHeartbeats 1800000 in
theorem Q484.Local.n9UniformTupleSlices :
open scoped Classical in
∀ {X Y H B : Type} [TopologicalSpace Y] (ev : X → Y) (W : Set Y)
    (generic : Y) (a : ℕ) (d : Y → ℕ) (hit : ℕ → B → X → Prop)
    (hinj : Function.Injective ev) (hgeneric : closure ({generic} : Set Y) = W)
    (hslices : ∀ N : ℕ, 0 < N → ∀ b : B,
      ∃ (fs : List H) (Z : Set Y) (cut : H → Set Y) (V : ℕ → Set Y)
        (P : ℕ → Finset Y) (m : ℕ → Y → ℕ) (l : ℕ → Y → Y → ℕ) (S : Finset X),
        fs.length ≤ a ∧ V 0 = W ∧ V fs.length = Z ∧ IsClosed Z ∧
        (∀ i, ∀ hi : i < fs.length, V (i+1) = V i ∩ cut (fs.get ⟨i, hi⟩)) ∧
        P 0 = {generic} ∧ m 0 generic = 1 ∧
        (∀ i ≤ fs.length, ∀ p, p ∈ P i ↔ 0 < m i p) ∧
        (∀ i < fs.length, ∀ q, m (i+1) q = ∑ p ∈ P i, m i p * l i p q) ∧
        (∀ i, ∀ hi : i < fs.length, ∀ p ∈ P i, ∀ y,
          y ∈ closure ({p} : Set Y) ∩ cut (fs.get ⟨i, hi⟩) ↔
          ∃ q, 0 < l i p q ∧ y ∈ closure ({q} : Set Y)) ∧
        (∀ p ∈ Z, IsClosed ({p} : Set Y)) ∧
        (∀ x, x ∈ S ↔ ev x ∈ Z) ∧
        (∀ x, hit N b x → (ev x ∈ Z ↔ ev x ∈ W)) ∧
        (∀ p ∈ P fs.length, d p = 1) ∧
        (∀ i < fs.length, ∀ p ∈ P i, (∑ q ∈ P (i+1), l i p q * d q) = N^2 * d p)),
    ∃ C : ℕ, C = d generic ∧ ∀ N : ℕ, 0 < N → ∀ b : B, ∃ T : Finset X,
      (∀ x, x ∈ T ↔ ev x ∈ W ∧ hit N b x) ∧ T.card ≤ C * N^(2*a) := by
  intro X Y H B _ ev W generic a d hit hinj hgeneric hslices
  refine ⟨d generic, rfl, ?_⟩
  intro N hN b
  obtain ⟨fs, Z, cut, V, P, m, l, S, hlen, hW, hZ, hc, hV, hP, hm0,
    hm, hrec, hcut, hclosed, hS, hkeep, hpoint, hstep⟩ := hslices N hN b
  refine ⟨S.filter (hit N b), ?_⟩
  have h0 : ∀ y, y ∈ W ↔ ∃ p ∈ P 0, y ∈ closure ({p} : Set Y) := by
    intro y
    rw [hP, ← hgeneric]
    simp
  have hinit : (∑ p ∈ P 0, m 0 p * d p) = d generic := by
    rw [hP, Finset.sum_singleton, hm0, one_mul]
  exact Q484.Local.n9IndependentTupleGrid ev fs a N hlen hN W Z generic cut V P m l d
    S (S.filter (hit N b)) (hit N b) hinj hW hZ hc hV h0 hm hrec hcut hclosed hS
    (fun _ => Finset.mem_filter) hkeep hinit hpoint hstep
