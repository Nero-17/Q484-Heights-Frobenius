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
  let q := QuotientAddGroup.mk' S
  obtain ⟨ι, _, n, hn, ⟨e⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite' (M ⧸ S)
  have hi : Nonempty ι := by
    by_contra! hempty
    apply proper
    apply eq_top_iff.mpr
    intro x _
    apply (QuotientAddGroup.eq_zero_iff x).mp
    apply e.injective
    ext i
    exact isEmptyElim i
  obtain ⟨i⟩ := hi
  let _ : NeZero (n i) := ⟨by have := hn i; omega⟩
  let g : M →+ ZMod (n i) := { toFun := fun x => e (q x) i, map_zero' := by simp, map_add' := by intros; simp }
  obtain ⟨y, hy⟩ := e.surjective (DirectSum.of (fun j => ZMod (n j)) i 1)
  obtain ⟨x, hx⟩ := QuotientAddGroup.mk'_surjective S y
  have gx : g x = 1 := by change e (q x) i = 1; rw [show q x = y from hx, hy, DirectSum.of_eq_same]
  have nx : N • x = 0 := by ext a b; simp [nsmul_eq_mul]
  have hd : n i ∣ N := by
    apply (ZMod.natCast_eq_zero_iff N (n i)).mp
    simpa [gx, nsmul_eq_mul] using (map_nsmul g N x).symm.trans (congrArg g nx)
  obtain ⟨d, hd⟩ := hd
  let z : ℤ →+ ZMod N := { toFun := fun a => (a : ZMod N) * d, map_zero' := by simp, map_add' := by intros; simp [add_mul] }
  have hz : z (n i) = 0 := by change ((↑(n i) : ℤ) : ZMod N) * d = 0; simp only [Int.cast_natCast, ← Nat.cast_mul, ← hd, ZMod.natCast_self]
  let F := (ZMod.lift (n i) ⟨z,hz⟩).comp g
  have fx : F x ≠ 0 := by
    change ZMod.lift (n i) ⟨z,hz⟩ (g x) ≠ 0
    rw [gx, ← Int.cast_one (R := ZMod (n i)), ZMod.lift_coe]
    change ((1 : ℤ) : ZMod N) * d ≠ 0
    rw [Int.cast_one, one_mul, Ne, ZMod.natCast_eq_zero_iff]
    have hp := NeZero.pos N
    have dp : 0 < d := Nat.pos_of_ne_zero (by intro h; simp [h] at hd; omega)
    exact Nat.not_dvd_of_pos_of_lt dp (by rw [hd]; exact (one_mul d).symm.trans_lt (Nat.mul_lt_mul_of_pos_right (hn i) dp))
  have kill : ∀ u ∈ S, F u = 0 := by
    intro u hu
    have qu : q u = 0 := (QuotientAddGroup.eq_zero_iff u).mpr hu
    have gu : g u = 0 := by change e (q u) i = 0; simp [qu]
    simp [F, gu]
  let E : Fin 3 → Fin 3 → (Fin 3 → Fin 3 → ZMod N) := fun a b => Pi.single a (Pi.single b (1 : ZMod N))
  have expand : ∀ u : M, (∑ a, ∑ b, F (E a b) * u a b) = F u := by
    intro u
    have hu : (∑ a, ∑ b, (u a b).val • E a b) = u := by
      ext r s
      simp only [Finset.sum_apply, Pi.smul_apply]
      rw [Finset.sum_eq_single r]
      · rw [Finset.sum_eq_single s]
        · simp [E, nsmul_eq_mul]
        · intro b _ hb
          simp [E, Pi.single_eq_of_ne (Ne.symm hb)]
        · simp
      · intro a _ ha
        apply Finset.sum_eq_zero
        intro b _
        simp [E, Pi.single_eq_of_ne (Ne.symm ha)]
      · simp
    conv => rhs; rw [← hu]
    simp only [map_sum, map_nsmul]
    simp [nsmul_eq_mul, mul_comm]
  refine ⟨fun a b => F (E a b), fun a => kill _ (diagonal a), ?_, ?_, fun u hu => (expand u).trans (kill u hu)⟩
  · intro a b
    apply eq_neg_of_add_eq_zero_left
    rw [← map_add]
    exact kill _ (symmetric b a)
  · by_contra! hzero
    apply fx
    rw [← expand x]
    simp [hzero]
end Q484.JAppEarly
