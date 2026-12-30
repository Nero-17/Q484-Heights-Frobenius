import Q484Recovery104PhysicalBudget

namespace Q484.Compression.BoxInputs
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem recovery104EndpointBudget {σ : Type} [Fintype σ] [DecidableEq σ] {n₀ : ℕ}
    {Ξ X D κ W : Type} {k m J d₀ N : ℕ} {full : Finset σ} {q : Fin n₀ → ℕ}
    [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
    [Fintype κ] [DecidableEq κ] [Fintype W] [DecidableEq W] [NeZero N]
    [∀ i, NeZero (N * q i)] (u : Q484.Compression.BoxInputs Ξ X D κ W k m J d₀ N full q)
    {L : Type} {s : ℕ} (n : ℕ) (r : Fin s → ℕ) (d : Fin s → ℕ → Fin k → ℤ)
    (encode : Fin s → ((Fin k → ℤ) ⊕ Finset (Fin k)) → L)
    (digitsOf : Fin s → ℤ → List L)
    (hfreq : ∀ i, ∀ a ∈ Finset.range (2*n+1),
      digitsOf i ((2 : ℤ)^(r i) * Q484.Smooth.kernelFreq n a) =
        (Q484.Smooth.digitLetters m (d i a)).map (encode i))
    (code : Bool → L → Ξ)
    {K : Type} [Field K] (τ : K →+* ℂ) (z : Fin s → Bool)
    (weight : Fin s → Bool → ℕ → K) (width : Fin s → Bool → ℕ)
    (left : ∀ i b, Matrix X (Fin (width i b)) K)
    (right : ∀ i b, Matrix (Fin (width i b)) X K)
    (loss : Fin s → ℕ) :
    letI := u.finΛ
    letI := u.decΛ
    (∀ i, ∀ a ∈ Finset.range (2*n+1),
      ∀ j ∈ (Q484.Smooth.digitLetters m (d i a)).map (encode i),
        ∃ P rect : Matrix (((Q484.Compression.RetainedBox full m J × (↥full → u.Λ)) × W) × (Fin k → Fin N))
          (((Q484.Compression.RetainedBox full m J × (↥full → u.Λ)) × W) × (Fin k → Fin N)) ℂ,
          u.R * u.data.1 (code false j) * u.C - u.R * u.data.1 (code true j) * u.C = P + rect ∧
          (P.rank + rect.rank) * N ≤ loss i * N) →
    let terms := fun _ : Fin s => Finset.range (2*n+1)
    let word := fun (i : Fin s) (a : ℕ) => digitsOf i ((2 : ℤ)^(r i) * Q484.Smooth.kernelFreq n a)
    let p := List.ofFn (fun j : Fin s => j.rev)
    let correction := fun i => (left i (z i) * right i (z i)).map τ
    let A := fun b i => correction i + ∑ a ∈ terms i,
      τ (weight i (z i) a) • (((word i a).map (code b)).map u.data.1).prod
    let defect := ((p.map (A false)).prod - (p.map (A true)).prod).rank
    let worst := Finset.univ.sup loss
    defect ≤ s * ((2*n+1) * (k * (3 * 2^k) * worst)) ∧
    (n = 0 → defect ≤ s * (k * (3 * 2^k) * worst)) ∧
    (s = 0 ∨ (∀ i, loss i = 0) → defect = 0) := by
  letI := u.finΛ
  letI := u.decΛ
  intro h terms word p correction A defect worst
  have initial : defect ≤ (p.map (fun i => (2*n+1) * (k * (3 * 2^k) * loss i))).sum :=
    recovery104PhysicalBudget u n r d encode digitsOf hfreq code τ z weight width left right loss h
  have charge (l : List (Fin s)) :
      (l.map (fun i => (2*n+1) * (k * (3 * 2^k) * loss i))).sum ≤
        l.length * ((2*n+1) * (k * (3 * 2^k) * worst)) := by
    induction l with
    | nil => simp
    | cons i l ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
      rw [Nat.add_comm (l.length * _)]
      exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
        (Finset.le_sup (f := loss) (Finset.mem_univ i)))) ih
  have total : defect ≤ s * ((2*n+1) * (k * (3 * 2^k) * worst)) := by
    simpa only [p, List.length_ofFn] using initial.trans (charge p)
  refine ⟨total, ?_, ?_⟩
  · intro hn
    simpa only [hn, Nat.mul_zero, Nat.zero_add, Nat.one_mul] using total
  · intro hzero
    apply Nat.eq_zero_of_le_zero
    rcases hzero with hs | hl
    · exact total.trans (by rw [hs, Nat.zero_mul])
    · have hw : worst ≤ 0 := Finset.sup_le (fun i _ => (hl i).le)
      rw [Nat.eq_zero_of_le_zero hw, Nat.mul_zero, Nat.mul_zero, Nat.mul_zero] at total
      exact total

end Q484.Compression.BoxInputs
