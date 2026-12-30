import EarlyN5OccurrenceCost124
import EarlyN5PhysicalCenter125

namespace Q484.Compression.BoxInputs
open Q484.Corners Q484.Smooth Q484.Tensor Q484.Readout
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem earlyN5MixedCost127 {σ : Type} [Fintype σ] [DecidableEq σ] {n₀ : ℕ}
    {Ξ X D κ W : Type} {k m J d₀ N : ℕ} {full : Finset σ} {q : Fin n₀ → ℕ}
    [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
    [Fintype κ] [DecidableEq κ] [Fintype W] [DecidableEq W] [NeZero N]
    [∀ i, NeZero (N * q i)] (u : Q484.Compression.BoxInputs Ξ X D κ W k m J d₀ N full q)
    (g : GlobalInputs Ξ X D κ W k m J d₀ N full q)
    {Λ₀ W₀ : Type} [Fintype Λ₀] [DecidableEq Λ₀] [Fintype W₀] [DecidableEq W₀]
    (b₀ : (Λ₀ × W₀) ≃ ((↥full → g.Λ) × W)) (origin : W₀ → Fin k → ℤ)
    (disjoint : Function.Injective (boxPosition (N := N) origin))
    {H : Type} {s : ℕ} (n : ℕ) (r : Fin s → ℕ) (d : Fin s → ℕ → Fin k → ℤ)
    (encode : Fin s → ((Fin k → ℤ) ⊕ Finset (Fin k)) → H)
    (digitsOf : Fin s → ℤ → List H)
    (hfreq : ∀ i, ∀ a ∈ Finset.range (2*n+1),
      digitsOf i ((2 : ℤ)^(r i) * kernelFreq n a) = (digitLetters m (d i a)).map (encode i))
    (code : Bool → H → Ξ) (correction : Bool → Fin s → Matrix X X ℂ) (loss : Fin s → ℕ) :
    letI := u.finΛ
    letI := u.decΛ
    letI := g.finΛ
    letI := g.decΛ
    let e := reorderEquiv (RetainedBox full m J) (Fin k → Fin N) b₀
    let T := RetainedBox full m J
    let Y := T × Λ₀ × W₀ × (Fin k → Fin N)
    ∀ (V : Matrix X Y ℂ) (A : Matrix Y X ℂ) (L B : Matrix Y Y ℂ),
    g.C.submatrix id e = V * L → g.R.submatrix e id = B * A →
    L * B = 1 →
    (∀ Z : Matrix (W₀ × (Fin k → Fin N)) (W₀ × (Fin k → Fin N)) ℂ,
      (∀ i j, Z i j ≠ 0 → i.1 = j.1) →
      B * registerShift T (registerShift Λ₀ Z) * L = registerShift T (registerShift Λ₀ Z)) →
    (∀ i, ∀ a ∈ Finset.range (2*n+1), ∀ j ∈ (digitLetters m (d i a)).map (encode i),
      ∀ b, g.letter (code true j) = .inl b →
        u.data.1 (code true j) = g.U₀ (code true j) ∧
        (u.data.1 (code false j) - V * registerShift T (registerShift Λ₀
          (globalMatrix N origin (-b) 1)) * A).rank * N +
          Fintype.card X * (∑ z, (b z).natAbs) ≤ loss i * N) →
    (∀ i, ∀ a ∈ Finset.range (2*n+1), ∀ j ∈ (digitLetters m (d i a)).map (encode i),
      ∀ mask, g.letter (code true j) = .inr mask →
        (u.R * u.data.1 (code false j) * u.C - u.R * u.data.1 (code true j) * u.C).rank ≤ loss i) →
    let p := List.ofFn (fun j : Fin s => j.rev)
    (p.map (fun i => (correction false i - correction true i).rank +
      ∑ a ∈ Finset.range (2*n+1), ((digitsOf i ((2 : ℤ)^(r i) * kernelFreq n a)).map
        (fun j => (u.data.1 (code false j) - u.data.1 (code true j)).rank)).sum)).sum ≤
    (p.map (fun i => (correction false i - correction true i).rank +
      (2*n+1) * (k * (3 * 2^k) * loss i))).sum := by
  letI := u.finΛ
  letI := u.decΛ
  letI := g.finΛ
  letI := g.decΛ
  intro e T Y V A L B hL hB hLB hs shift mask
  refine earlyN5OccurrenceCost124 u n r d encode digitsOf hfreq code correction loss ?_
  intro i a ha j hj
  cases h : g.letter (code true j) with
  | inl b =>
    obtain ⟨hid, hb⟩ := shift i a ha j hj b h
    exact earlyN5PhysicalCenter125 u g (code false j) (code true j) b h hid b₀ origin
      disjoint (loss i) V A L B hL hB hLB hs hb
  | inr z =>
    refine ⟨_, 0, (add_zero _).symm, ?_⟩
    simpa only [Matrix.rank_zero, Nat.add_zero] using Nat.mul_le_mul_right N (mask i a ha j hj z h)

end Q484.Compression.BoxInputs
