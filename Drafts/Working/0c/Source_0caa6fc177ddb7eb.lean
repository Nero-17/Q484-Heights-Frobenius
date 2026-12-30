import Mathlib
namespace Q484.JAppEarly

theorem bench18_B29 {N : ℕ} [NeZero N]
    (S : AddSubgroup (Fin 3 → Fin 3 → ZMod N)) (proper : S ≠ ⊤)
    (diagonal : ∀ i : Fin 3, Pi.single i (Pi.single i (1 : ZMod N)) ∈ S)
    (symmetric : ∀ i j : Fin 3,
      Pi.single i (Pi.single j (1 : ZMod N)) +
      Pi.single j (Pi.single i (1 : ZMod N)) ∈ S) :
    ∃ c : Fin 3 → Fin 3 → ZMod N, (∀ i, c i i = 0) ∧
      (∀ i j, c j i = -c i j) ∧ (∃ i j, c i j ≠ 0) ∧
      ∀ x ∈ S, (∑ i, ∑ j, c i j * x i j) = 0 := by
  classical
  let M := Fin 3 → Fin 3 → ZMod N
  let q : M →+ (M ⧸ S) := QuotientAddGroup.mk' S
  obtain ⟨ι, fi, n, hn, ⟨e⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite' (M ⧸ S)
  have hi : Nonempty ι := by
    by_contra he
    apply proper
    apply top_unique
    intro x _
    apply (QuotientAddGroup.eq_zero_iff x).mp
    apply e.injective
    ext i
    exact (he ⟨i⟩).elim
  obtain ⟨i⟩ := hi
  let p : M →+ ZMod (n i) :=
    { toFun := fun x => e (q x) i
      map_zero' := by simp
      map_add' := by intro x y; simp }
  obtain ⟨y, hy⟩ := e.surjective (DirectSum.of (fun j => ZMod (n j)) i 1)
  obtain ⟨z, hz⟩ := QuotientAddGroup.mk'_surjective S y
  have hp : p z = 1 := by
    change e (QuotientAddGroup.mk' S z) i = 1
    rw [hz, hy, DirectSum.of_eq_same]
  have hN : N • z = (0 : M) := by
    funext a b
    change N • (z a b) = 0
    simp [nsmul_eq_mul]
  have hd : n i ∣ N := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    have hh := congrArg p hN
    rw [map_nsmul, hp, map_zero, nsmul_eq_mul, mul_one] at hh
    exact hh
  obtain ⟨d, hd⟩ := hd
  have hpos : 0 < N := NeZero.pos N
  have dp : 0 < d := Nat.pos_of_ne_zero (by intro h; rw [h, mul_zero] at hd; omega)
  have dl : d < N := by
    rw [hd]
    exact lt_mul_of_one_lt_left dp (hn i)
  let l : ℤ →+ ZMod N := { toFun := fun a => (a : ZMod N) * d, map_zero' := by simp, map_add' := by intro a b; simp [add_mul] }
  have hl : l (n i) = 0 := by
    change (((n i : ℕ) : ℤ) : ZMod N) * d = 0
    rw [Int.cast_natCast, ← Nat.cast_mul, ← hd, ZMod.natCast_self]
  let g := (ZMod.lift (n i) ⟨l, hl⟩).comp p
  have gn : g z ≠ 0 := by
    change ZMod.lift (n i) ⟨l, hl⟩ (p z) ≠ 0
    rw [hp, ← Int.cast_one (R := ZMod (n i)), ZMod.lift_coe]
    change ((1 : ℤ) : ZMod N) * d ≠ 0
    rw [Int.cast_one, one_mul, Ne, ZMod.natCast_eq_zero_iff]
    exact fun h => (Nat.le_of_dvd dp h).not_gt dl
  have gs : ∀ x ∈ S, g x = 0 := by
    intro x hx
    have hq : q x = 0 := (QuotientAddGroup.eq_zero_iff x).mpr hx
    have px : p x = 0 := by change e (q x) i = 0; simp [hq]
    simp [g, px]
  let E : Fin 3 → Fin 3 → M := fun a b => Pi.single a (Pi.single b 1)
  have rep : ∀ x : M, (∑ a, ∑ b, g (E a b) * x a b) = g x := by
    intro x
    have dec : (∑ a, ∑ b, (x a b).val • E a b) = x := by
      funext u v
      simp only [E, M, Finset.sum_apply, Pi.smul_apply]
      simp [Pi.single_apply, nsmul_eq_mul, ite_apply]
    conv_rhs => rw [← dec]
    simp only [map_sum, map_nsmul]
    simp [nsmul_eq_mul, mul_comm]
  refine ⟨fun a b => g (E a b), fun a => gs _ (diagonal a), ?_, ?_, fun x hx => (rep x).trans (gs x hx)⟩
  · intro a b
    apply eq_neg_of_add_eq_zero_left
    rw [← map_add]
    exact gs _ (symmetric b a)
  · by_contra! h
    apply gn
    rw [← rep]
    simp [h]
end Q484.JAppEarly
