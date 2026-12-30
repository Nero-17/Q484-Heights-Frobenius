import EarlyN5CoordinateLoss47

namespace Q484.Compression
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem earlyN5WeightedStep64 {k N s n : ℕ} {L : Type}
    (r : Fin s → ℕ) (digitsOf : Fin s → ℤ → List L)
    (letter : Bool → L → Matrix (Fin k → Fin N) (Fin k → Fin N) ℂ)
    (correction : Bool → Fin s → Matrix (Fin k → Fin N) (Fin k → Fin N) ℂ)
    (K : ℕ) (M loss error : ℝ) (hk : 1 ≤ K) (hm : 1 ≤ M) (hl : 0 ≤ loss) (he : 0 ≤ error)
    (hlen : ∀ i t, t ∈ Finset.range (2*n+1) →
      (digitsOf i ((2 : ℤ)^(r i) * Q484.Smooth.kernelFreq n t)).length ≤ K)
    (hu : ∀ b l, ‖letter b l‖ ≤ M)
    (hd : ∀ l, ‖letter false l - letter true l‖ ≤ loss * error)
    (hc : ∀ b i, ‖correction b i‖ ≤ M)
    (hcd : ∀ i, ‖correction false i - correction true i‖ ≤ loss * error) :
    let p := List.ofFn (fun j : Fin s => j.rev)
    let factor := fun (z : Fin s → Bool) (b : Bool) (choice : Fin p.length → Option (↥(Finset.range (2*n+1))))
        (j : Fin p.length) =>
      (choice j).elim (1 : ℂ) (fun t => Q484.Smooth.bitWeight Q484.Smooth.centeredLength n t.val
        (Q484.Smooth.cosineMass n) (z (p.get j))) •
      (choice j).elim (correction b (p.get j)) (fun t =>
        ((digitsOf (p.get j) ((2 : ℤ)^(r (p.get j)) * Q484.Smooth.kernelFreq n t.val)).map
          (letter b)).prod)
    (∀ z b c j, ‖factor z b c j‖ ≤ M^K) ∧
    (∀ z c j, ‖factor z false c j - factor z true c j‖ ≤ ((K : ℝ)*M^K*loss)*error) := by
  classical
  intro p factor
  have hm0 : 0 ≤ M := zero_le_one.trans hm
  have one : ‖(1 : Matrix (Fin k → Fin N) (Fin k → Fin N) ℂ)‖ ≤ 1 := by
    have h := Matrix.l2_opNorm_conjTranspose_mul_self
      (1 : Matrix (Fin k → Fin N) (Fin k → Fin N) ℂ)
    rw [Matrix.conjTranspose_one, Matrix.one_mul] at h
    nlinarith
  have bounded (b : Bool) (w : List L) : ‖(w.map (letter b)).prod‖ ≤ M^w.length := by
    induction w with
    | nil => simpa using one
    | cons l w ih =>
      rw [List.map_cons, List.prod_cons, List.length_cons, pow_succ']
      exact (norm_mul_le _ _).trans (mul_le_mul (hu b l) ih (norm_nonneg _) hm0)
  have changed (w : List L) :
      ‖(w.map (letter false)).prod - (w.map (letter true)).prod‖ ≤
        ((w.length : ℝ)*M^w.length*loss)*error := by
    induction w with
    | nil => simp
    | cons l w ih =>
      rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, List.length_cons,
        pow_succ', Nat.cast_succ]
      let x := (w.map (letter false)).prod
      let y := (w.map (letter true)).prod
      change ‖letter false l * x - letter true l * y‖ ≤ _
      rw [show letter false l * x - letter true l * y =
          (letter false l - letter true l) * x + letter true l * (x - y) by
        rw [sub_mul, mul_sub, sub_add_sub_cancel]]
      refine (norm_add_le _ _).trans ((add_le_add
        ((norm_mul_le _ _).trans (mul_le_mul (hd l) (bounded false w) (norm_nonneg _) (by positivity)))
        ((norm_mul_le _ _).trans (mul_le_mul (hu true l) ih (norm_nonneg _) hm0))).trans ?_)
      have h := mul_le_mul_of_nonneg_left hm (show 0 ≤ loss * error * M^w.length by positivity)
      linarith
  have lift (t : ℕ) (ht : t ≤ K) :
      ((t : ℝ)*M^t*loss)*error ≤ ((K : ℝ)*M^K*loss)*error :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul (Nat.cast_le.mpr ht) (pow_le_pow_right₀ hm ht) (by positivity) (by positivity)) hl) he
  constructor
  · intro z b c j
    unfold factor
    cases h : c j with
    | none =>
      simp only [Option.elim_none, one_smul]
      exact (hc b (p.get j)).trans (by simpa using pow_le_pow_right₀ hm hk)
    | some t =>
      simp only [Option.elim_some, norm_smul]
      refine (mul_le_of_le_one_left (norm_nonneg _) (Q484.Smooth.cosineBitWeight_norm n t.val (z (p.get j)))).trans ?_
      exact (bounded b _).trans (pow_le_pow_right₀ hm (hlen (p.get j) t.val t.property))
  · intro z c j
    unfold factor
    cases h : c j with
    | none =>
      simp only [Option.elim_none, one_smul]
      refine (hcd (p.get j)).trans (le_trans ?_ (lift 1 hk))
      simp only [Nat.cast_one, pow_one, one_mul]
      exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hl hm) he
    | some t =>
      simp only [Option.elim_some, ← smul_sub, norm_smul]
      refine (mul_le_of_le_one_left (norm_nonneg _) (Q484.Smooth.cosineBitWeight_norm n t.val (z (p.get j)))).trans ?_
      exact (changed _).trans (lift _ (hlen (p.get j) t.val t.property))

end Q484.Compression
