import Q484.Perimeter.ScalarTriangleNetwork

namespace Q484.Perimeter.Digits1513

def code (d : ℕ) : (n : ℕ) → (Fin n → ℕ) → ℕ
  | 0, _ => 0
  | n + 1, x => x 0 + 2 * d * code d n (fun i => x i.succ)

theorem code_lt (d n : ℕ) (x : Fin n → ℕ) (hx : ∀ i, x i < d) :
    code d n x < (2*d)^n := by
  induction n with
  | zero => simp [code]
  | succ n ih =>
    have ht := ih (fun i => x i.succ) (fun i => hx i.succ)
    have hm := Nat.mul_le_mul_left (2*d) (Nat.succ_le_of_lt ht)
    rw [Nat.mul_succ] at hm
    rw [code, pow_succ']
    have := hx 0
    omega

theorem noCarry (d n : ℕ) (x y z : Fin n → ℕ)
    (hx : ∀ i, x i < d) (hy : ∀ i, y i < d) (hz : ∀ i, z i < d)
    (he : code d n x + code d n z = code d n y + code d n y) :
    ∀ i, x i + z i = y i + y i := by
  induction n with
  | zero => intro i; exact Fin.elim0 i
  | succ n ih =>
    have hx0 := hx 0
    have hy0 := hy 0
    have hz0 := hz 0
    have h₁ : x 0 + z 0 < 2*d := by omega
    have h₂ : y 0 + y 0 < 2*d := by omega
    have hsplit :
        x 0 + z 0 + 2*d*(code d n (fun i => x i.succ) + code d n (fun i => z i.succ)) =
        y 0 + y 0 + 2*d*(code d n (fun i => y i.succ) + code d n (fun i => y i.succ)) := by
      simp only [code] at he
      simp only [mul_add]
      omega
    have hzero : x 0 + z 0 = y 0 + y 0 := by
      have hm := congrArg (fun a : ℕ => a % (2*d)) hsplit
      simpa only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h₁, Nat.mod_eq_of_lt h₂] using hm
    rw [hzero] at hsplit
    have ht := Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2*d) (Nat.add_left_cancel hsplit)
    intro i
    refine Fin.cases hzero ?_ i
    exact ih (fun i => x i.succ) (fun i => y i.succ) (fun i => z i.succ)
      (fun i => hx i.succ) (fun i => hy i.succ) (fun i => hz i.succ) ht

def encode {d : ℕ} (x : Fin d → Fin d) := code d d (fun i => (x i).val)
def energy {d : ℕ} (x : Fin d → Fin d) := ∑ i, (x i).val ^ 2
end Q484.Perimeter.Digits1513
