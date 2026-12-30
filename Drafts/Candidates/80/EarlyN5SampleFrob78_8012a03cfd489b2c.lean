import EarlyN5RoundedPath65
import EarlyN5FrobReadout31

namespace Q484.Compression
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem earlyN5SampleFrob78 {X E L : Type} [Fintype X] [DecidableEq X] [Fintype E] [DecidableEq E] {s n : ℕ}
    (r : Fin s → ℕ) (digits : Fin s × Bool → ℤ → List L)
    (letter : Bool → L → Matrix X X ℂ)
    (v : Fin s → Bool → ℕ → ℂ) (C : Fin s → Bool → Matrix X X ℂ)
    (out : Matrix E X ℂ) (input : Matrix X E ℂ)
    (K : ℕ) (M loss error : ℝ) (hk : 1 ≤ K) (hm : 1 ≤ M) (hl : 0 ≤ loss) (he : 0 ≤ error)
    (hlen : ∀ i bit t, t ∈ Finset.range (2*n+1) →
      (digits (i,bit) ((2 : ℤ)^(r i) * Q484.Smooth.kernelFreq n t)).length ≤ K)
    (hu : ∀ b l, ‖letter b l‖ ≤ M)
    (hd : ∀ l, ‖letter false l - letter true l‖ ≤ loss * error)
    (hc : ∀ i b, ‖C i b‖ ≤ M)
    (hw : ∀ i b t, t ∈ Finset.range (2*n+1) → ‖v i b t‖ ≤ 2) :
    let p := List.ofFn (fun j : Fin s => j.rev)
    let path := fun (z : Fin s → Bool) (b : Bool) (choice : Fin p.length → Option (↥(Finset.range (2*n+1)))) =>
      (List.ofFn (fun j =>
        let i := (p.get j).rev
        (choice j).elim (1 : ℂ) (fun t => v i (z i) t.val) •
        (choice j).elim (C i (z i)) (fun t =>
          ((digits (i,z i) ((2 : ℤ)^(r i) * Q484.Smooth.kernelFreq n t.val)).map (letter b)).prod))).prod
    let value := fun (b : Bool) (a : (Fin s → Bool) × E × E) =>
      ∑ c, (out * path a.1 b c * input) a.2.1 a.2.2
    Real.sqrt (∑ a, ‖value false a - value true a‖ ^ 2) ≤
      Real.sqrt (↑(2^s * (Fintype.card E * Fintype.card E) : ℕ) : ℝ) *
        ((↑((2*n+1+1)^s : ℕ) : ℝ) * (‖out‖ *
          (((s : ℝ)*(2*M^K)^s*(2*((K : ℝ)*M^K*loss)))*error) * ‖input‖)) := by
  classical
  intro p path value
  have hm0 : 0 ≤ M := zero_le_one.trans hm
  let D := ((s : ℝ)*(2*M^K)^s*(2*((K : ℝ)*M^K*loss)))*error
  have hD : 0 ≤ D := by unfold D; positivity
  have step (z : Fin s → Bool) (c : Fin p.length → Option (↥(Finset.range (2*n+1)))) :
      ‖path z false c - path z true c‖ ≤ D := by
    exact (earlyN5RoundedPath65 (n := n) (fun i : Fin s => r i.rev)
      (fun i => digits (i.rev,z i.rev)) letter (fun i => v i.rev) (fun i => C i.rev)
      K M loss error hk hm hl he (fun i => hlen i.rev (z i.rev)) hu hd
      (fun i => hc i.rev) (fun i => hw i.rev)).2.2 (fun i => z i.rev) c
  have coord (T : Matrix E E ℂ) (i j : E) : ‖T i j‖ ≤ ‖T‖ := by
    let x : EuclideanSpace ℂ E := WithLp.toLp 2 (Pi.single j (1 : ℂ))
    have h := (PiLp.norm_apply_le ((EuclideanSpace.equiv E ℂ).symm
      (T.mulVec x)) i).trans (T.l2_opNorm_mulVec x)
    change ‖(T.mulVec (Pi.single j (1 : ℂ))) i‖ ≤ ‖T‖ * ‖x‖ at h
    rw [Matrix.mulVec_single_one] at h
    simpa [x] using h
  let bound := (↑((2*n+1+1)^s : ℕ) : ℝ) * (‖out‖ * D * ‖input‖)
  have per (a : (Fin s → Bool) × E × E) : ‖value false a - value true a‖ ≤ bound := by
    unfold value
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    refine le_trans (b := ∑ _c : Fin p.length → Option (↥(Finset.range (2*n+1))),
        ‖out‖ * D * ‖input‖) (Finset.sum_le_sum ?_) ?_
    · intro c _
      rw [← Matrix.sub_apply, ← Matrix.sub_mul, ← Matrix.mul_sub]
      exact (coord _ _ _).trans ((Matrix.l2_opNorm_mul _ _).trans
        (mul_le_mul_of_nonneg_right ((Matrix.l2_opNorm_mul _ _).trans
          (mul_le_mul_of_nonneg_left (step a.1 c) (norm_nonneg _))) (norm_nonneg _)))
    · have hcard : Fintype.card (Fin p.length → Option (↥(Finset.range (2*n+1)))) =
          (2*n+1+1)^s := by simp [p, Fintype.card_fun]
      rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
  have h := earlyN5FrobReadout31 (value false) (value true) (fun _ => bound)
    (fun _ => 0) bound (fun a => by simpa only [add_zero] using per a)
    (fun _ => by simp) (by unfold bound; positivity)
  have hcard : Fintype.card ((Fin s → Bool) × E × E) =
      2^s * (Fintype.card E * Fintype.card E) := by simp [Fintype.card_fun]
  rw [hcard] at h
  exact h

end Q484.Compression
