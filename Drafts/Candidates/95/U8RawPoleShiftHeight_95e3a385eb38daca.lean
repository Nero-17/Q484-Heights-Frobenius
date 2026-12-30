import U7ShiftActual
import U7JointBits
namespace Q484.Local
open Q484.Arch Q484.Tensor MvPolynomial
open scoped Classical
set_option maxHeartbeats 2800000
theorem u8RawPoleShiftHeight : (open Q484.Local Q484.Arch Q484.Tensor MvPolynomial in open scoped Classical in
∀ {F X R Y : Type} [Field F] [NumberField F] [DecidableEq R]
    {d m₀ s₀ : ℕ} (y : ℝ) (jets : Finset (Fin d → ℕ)) (e : Y ≃ R × ↥jets)
    (shift : waveDomain m₀ s₀ y → Equiv.Perm R)
    (pole : R → Prop)
    (b : (Fin (m₀*s₀) × Bool) → ℤ → R → (Fin d → ℕ) → (X →₀ ℕ) → MvPolynomial X F)
    (keep : Finset (X →₀ ℕ)) (H : ℝ),
    let move := fun (s : Bool) (u : waveDomain m₀ s₀ y) => if s then shift u else (shift u).symm
    let trunc := fun (u : waveDomain m₀ s₀ y) r k =>
      ∑ a ∈ keep, b u.1.1 u.1.2 r k a * monomial a (1 : F)
    let U := fun (s : Bool) (u : waveDomain m₀ s₀ y) (t : X →₀ ℕ) =>
      shiftedJet jets e (move s u) (fun r k => (trunc u r k).coeff t)
    let M := fun (z : waveDomain m₀ s₀ y × (X →₀ ℕ)) r => Matrix.of fun i j : ↥jets =>
      if j.val ≤ i.val then
        (if pole r then (0 : MvPolynomial X F) else trunc z.1 r (i.val - j.val)).coeff z.2 else 0
    (∀ r, ¬ pole r → jointEnvelope (K := F)
      (fun q => ∃ s u t i j, (move s u).symm (e i).1 = r ∧ U s u t i j = q) H) →
    0 ≤ H →
    (∀ r, pole r → ∀ z, M z r = 0) ∧
    (∀ r, ¬ pole r → ∀ s (z : waveDomain m₀ s₀ y × (X →₀ ℕ)) (i j : ↥jets),
      U s z.1 z.2 (e.symm (move s z.1 r,i)) (e.symm (r,j)) = M z r i j) ∧
    ∀ r, groupRankHeight (F := F) (fun q => ∃ z i j, M z r i j = q) (H / Real.log 2)) := by
  intro F X R Y _ _ _ d m₀ s₀ y jets e shift pole b keep H move trunc U M h hH
  have zero (r : R) (hp : pole r) (z : waveDomain m₀ s₀ y × (X →₀ ℕ)) : M z r = 0 := by
    ext i j
    simp [M, hp]
  have read (r : R) (hp : ¬ pole r) (s : Bool) (z : waveDomain m₀ s₀ y × (X →₀ ℕ))
      (i j : ↥jets) :
      U s z.1 z.2 (e.symm (move s z.1 r,i)) (e.symm (r,j)) = M z r i j := by
    simp [U, shiftedJet, M, hp]
  refine ⟨zero, read, ?_⟩
  intro r
  apply u7JointBits
  by_cases hp : pole r
  · refine ⟨fun _ => 0, fun _ => 0, fun _ => le_rfl, fun _ => le_rfl, ?_, ?_, ?_⟩
    · rintro v _ ⟨z,i,j,rfl⟩
      simp [zero r hp]
    · rintro v _ ⟨z,i,j,rfl⟩
      simp [zero r hp]
    · intro s
      simpa [coefficientCost] using hH
  · refine (h r hp).mono ?_ le_rfl
    rintro _ ⟨z,i,j,rfl⟩
    exact ⟨true,z.1,z.2,e.symm (move true z.1 r,i),e.symm (r,j),by simp,read r hp true z i j⟩
end Q484.Local
