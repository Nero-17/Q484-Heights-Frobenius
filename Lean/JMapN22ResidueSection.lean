import Mathlib

theorem Q484.n22ResidueSection :
    ∀ (S k : Type*) [CommRing S] [Field k] [Finite k]
      (p : ℕ) [Fact p.Prime] [CharP S p] [CharP k p]
      (ρ : S →+* k) (_ : Function.Surjective ρ)
      (e : ℕ) (_ : (RingHom.ker ρ) ^ e = ⊥),
      ∃! σ : k →+* S, ρ.comp σ = RingHom.id k ∧
        ∀ h : ℕ, e ≤ h → ∀ x : S, x ^ (Nat.card k ^ h) = σ (ρ x) := by
  classical
  intro S k _ _ _ p _ _ _ ρ hρ e he
  letI := Fintype.ofFinite k
  rw [Nat.card_eq_fintype_card]
  obtain ⟨n, _, hn⟩ := FiniteField.card k p
  let F := iterateFrobenius S p ((n : ℕ) * e)
  have hF (x : S) : F x = x ^ (Fintype.card k ^ e) := by
    rw [hn, ← pow_mul]
    rfl
  have bound : e ≤ Fintype.card k ^ e :=
    (e.lt_two_pow_self).le.trans
      (Nat.pow_le_pow_left (show 2 ≤ Fintype.card k from Fintype.one_lt_card) e)
  have eqF {x y : S} (h : ρ x = ρ y) : F x = F y := by
    have hm : x - y ∈ RingHom.ker ρ := by
      rw [RingHom.mem_ker, map_sub, h, sub_self]
    have hz : (x - y) ^ (Fintype.card k ^ e) ∈ (RingHom.ker ρ) ^ e :=
      Ideal.pow_le_pow_right bound (Ideal.pow_mem_pow hm _)
    rw [he, Ideal.mem_bot] at hz
    apply sub_eq_zero.mp
    rw [← map_sub, hF, hz]
  choose s hs using hρ
  have lift (x : S) : F (s (ρ x)) = F x := eqF (hs _)
  let σ : k →+* S :=
    { toFun := fun a => F (s a)
      map_one' := by
        change F (s 1) = 1
        exact (eqF ((hs 1).trans (map_one ρ).symm)).trans (map_one F)
      map_zero' := by
        change F (s 0) = 0
        exact (eqF ((hs 0).trans (map_zero ρ).symm)).trans (map_zero F)
      map_add' := by
        intro a b
        exact (eqF (show ρ (s (a + b)) = ρ (s a + s b) by simp only [map_add, hs])).trans
          (map_add F _ _)
      map_mul' := by
        intro a b
        exact (eqF (show ρ (s (a * b)) = ρ (s a * s b) by simp only [map_mul, hs])).trans
          (map_mul F _ _) }
  refine ⟨σ, ⟨?_, ?_⟩, ?_⟩
  · ext a
    change ρ (F (s a)) = a
    rw [hF, map_pow, hs, FiniteField.pow_card_pow]
  · intro h hh x
    rw [← Nat.sub_add_cancel hh, pow_add, pow_mul, ← hF]
    change F _ = F (s (ρ x))
    apply eqF
    rw [map_pow, FiniteField.pow_card_pow, hs]
  · intro τ hτ
    ext a
    have ht := hτ.2 e le_rfl (s a)
    rw [hs] at ht
    exact ht.symm.trans (hF (s a)).symm
