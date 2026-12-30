import Q484.Scales.CoordinateGrid
import Q484.Smooth.WordLocal
namespace Q484.Smooth
open Filter Q484.Scales
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 6000000

theorem earlyN5SharedPayment146 (joint : ∀ (actual : ∀ {X Ξ K : Type} [Fintype X] [DecidableEq X] [Field K]
    {s k : ℕ} (m n err : ℕ) (tol B : ℝ) (r : Fin s → ℕ)
    (d : Fin s → ℕ → Fin k → ℤ)
    (hd : ∀ i, ∀ a ∈ Finset.range (2*n+1), ∀ j p, (Q484.Smooth.digitFactor m (d i a j) j p).natAbs ≤ m)
    (encode : Fin s → ((Fin k → ℤ) ⊕ Finset (Fin k)) → Ξ)
    (digitsOf : Fin s → ℤ → List Ξ)
    (hfreq : ∀ i, ∀ a ∈ Finset.range (2*n+1),
      digitsOf i ((2 : ℤ)^(r i) * Q484.Smooth.kernelFreq n a) =
        (Q484.Smooth.digitLetters m (d i a)).map (encode i))
    (τ : K →+* ℂ) (Z : Ξ → Matrix X X K) (T : Ξ → Matrix X X ℂ)
    (correction : Bool → Fin s → Matrix X X ℂ) (z : Fin s → Bool)
    (L E : Ξ → Matrix X X ℂ)
    (table : ∀ i l, Q484.Smooth.boundedLetter m l → let j := encode i l
      (Z j).map τ = T j + L j + E j ∧ (L j).rank ≤ err ∧
      (∀ x y, ‖T j x y‖ ≤ B) ∧ ∀ x y, ‖E j x y‖ ≤ tol + tol),
      let word := fun (i : Fin s) (a : ℕ) => digitsOf i ((2 : ℤ)^(r i) * Q484.Smooth.kernelFreq n a)
      let p := List.ofFn (fun j : Fin s => j.rev)
      let w := fun i a => Q484.Smooth.bitWeight Q484.Smooth.centeredLength n a (Q484.Smooth.cosineMass n) (z i)
      (∀ i, ∀ a ∈ Finset.range (2*n+1), ∀ j ∈ word i a, ∀ x y, ‖E j x y‖ ≤ tol + tol) ∧
      ((p.map (fun i => correction false i + ∑ a ∈ Finset.range (2*n+1),
        w i a • ((word i a).map (fun j => (Z j).map τ - E j)).prod)).prod -
        (p.map (fun i => correction true i + ∑ a ∈ Finset.range (2*n+1),
        w i a • ((word i a).map T).prod)).prod).rank ≤
      (p.map (fun i => (correction false i - correction true i).rank +
        (2*n+1) * (k * (3 * 2^k) * err))).sum)
    (station : ∀ (payment : ∀ {m D : ℕ → ℕ} (h : PaperScale m D) {k : ℕ} (hk : 0 < k),
    ∀ᶠ i in atTop, let U := auxU k (m i)
      let R₀ := smoothR (m i)
      let n := ⌊gridY (m i)^3/2⌋₊
      12 ≤ R₀ ∧ 2 ≤ ⌈R₀⌉₊ ∧ R₀ ≤ (⌈R₀⌉₊ : ℝ) ∧
      0 < ⌊R₀⌋₊ ∧ (⌊R₀⌋₊ : ℝ) ≤ R₀ ∧
      ∀ dim err : ℕ, (err : ℝ) * R₀^3 ≤ dim →
        err ≤ dim / ⌊R₀⌋₊^3 ∧
        (2*n+1)*(k*(3*2^k)*(dim / ⌊R₀⌋₊^3)) ≤ dim/(8*U^500))
    {m D : ℕ → ℕ} (h : PaperScale m D) {power : ℕ} (hp : 2 ≤ power),
    ∀ᶠ i in atTop,
      let M := m i
      let N := M^power
      let U := auxU power M
      let R₀ := smoothR M
      let n := ⌊gridY M^3/2⌋₊
      ∀ (total H dim err steps : ℕ) (correction : Fin steps → ℕ),
      dim = N^total * H → (err : ℝ) * R₀^3 ≤ dim →
      let p := List.ofFn (fun j : Fin steps => j.rev)
      let fee := (2*n+1)*(power*(3*2^power)*(dim / ⌊R₀⌋₊^3))
      0 < ⌊R₀⌋₊ ∧ (⌊R₀⌋₊ : ℝ) ≤ R₀ ∧ err ≤ dim / ⌊R₀⌋₊^3 ∧
      fee ≤ (N^total * H)/(8*U^500) ∧
      (p.map (fun j => correction j + fee)).sum ≤
        (p.map correction).sum + steps * ((N^total * H)/(8*U^500)))
    (payment : ∀ {m D : ℕ → ℕ} (h : PaperScale m D) {k : ℕ} (hk : 0 < k),
    ∀ᶠ i in atTop, let U := auxU k (m i)
      let R₀ := smoothR (m i)
      let n := ⌊gridY (m i)^3/2⌋₊
      12 ≤ R₀ ∧ 2 ≤ ⌈R₀⌉₊ ∧ R₀ ≤ (⌈R₀⌉₊ : ℝ) ∧
      0 < ⌊R₀⌋₊ ∧ (⌊R₀⌋₊ : ℝ) ≤ R₀ ∧
      ∀ dim err : ℕ, (err : ℝ) * R₀^3 ≤ dim →
        err ≤ dim / ⌊R₀⌋₊^3 ∧
        (2*n+1)*(k*(3*2^k)*(dim / ⌊R₀⌋₊^3)) ≤ dim/(8*U^500))
    {m D : ℕ → ℕ} (h : PaperScale m D) {power : ℕ} (hp : 2 ≤ power),
    ∀ᶠ idx in atTop,
      let M := m idx
      let N := M^power
      let U := auxU power M
      let n := ⌊gridY M^3/2⌋₊
      ∀ {X Ξ K : Type} [Fintype X] [DecidableEq X] [Field K]
        (steps total H err : ℕ) (hdim : Fintype.card X = N^total * H)
        (price : (err : ℝ) * (smoothR M)^3 ≤ Fintype.card X)
        (tol B : ℝ) (r : Fin steps → ℕ)
    (d : Fin steps → ℕ → Fin power → ℤ)
    (hd : ∀ i, ∀ a ∈ Finset.range (2*n+1), ∀ j p, (Q484.Smooth.digitFactor M (d i a j) j p).natAbs ≤ M)
    (encode : Fin steps → ((Fin power → ℤ) ⊕ Finset (Fin power)) → Ξ)
    (digitsOf : Fin steps → ℤ → List Ξ)
    (hfreq : ∀ i, ∀ a ∈ Finset.range (2*n+1),
      digitsOf i ((2 : ℤ)^(r i) * Q484.Smooth.kernelFreq n a) =
        (Q484.Smooth.digitLetters M (d i a)).map (encode i))
    (τ : K →+* ℂ) (Z : Ξ → Matrix X X K) (T : Ξ → Matrix X X ℂ)
    (correction : Bool → Fin steps → Matrix X X ℂ) (z : Fin steps → Bool)
    (L E : Ξ → Matrix X X ℂ)
    (table : ∀ i l, Q484.Smooth.boundedLetter M l → let j := encode i l
      (Z j).map τ = T j + L j + E j ∧ (L j).rank ≤ err ∧
      (∀ x y, ‖T j x y‖ ≤ B) ∧ ∀ x y, ‖E j x y‖ ≤ tol + tol),
      let word := fun (i : Fin steps) (a : ℕ) => digitsOf i ((2 : ℤ)^(r i) * Q484.Smooth.kernelFreq n a)
      let p := List.ofFn (fun j : Fin steps => j.rev)
      let w := fun i a => Q484.Smooth.bitWeight Q484.Smooth.centeredLength n a (Q484.Smooth.cosineMass n) (z i)
      (∀ i, ∀ a ∈ Finset.range (2*n+1), ∀ j ∈ word i a, ∀ x y, ‖E j x y‖ ≤ tol + tol) ∧
      ((p.map (fun i => correction false i + ∑ a ∈ Finset.range (2*n+1),
        w i a • ((word i a).map (fun j => (Z j).map τ - E j)).prod)).prod -
        (p.map (fun i => correction true i + ∑ a ∈ Finset.range (2*n+1),
        w i a • ((word i a).map T).prod)).prod).rank ≤
      (p.map (fun i => (correction false i - correction true i).rank)).sum +
        steps * ((N^total * H)/(8*U^500)))
    (actual : ∀ {X Ξ K : Type} [Fintype X] [DecidableEq X] [Field K]
    {s k : ℕ} (m n err : ℕ) (tol B : ℝ) (r : Fin s → ℕ)
    (d : Fin s → ℕ → Fin k → ℤ)
    (hd : ∀ i, ∀ a ∈ Finset.range (2*n+1), ∀ j p, (Q484.Smooth.digitFactor m (d i a j) j p).natAbs ≤ m)
    (encode : Fin s → ((Fin k → ℤ) ⊕ Finset (Fin k)) → Ξ)
    (digitsOf : Fin s → ℤ → List Ξ)
    (hfreq : ∀ i, ∀ a ∈ Finset.range (2*n+1),
      digitsOf i ((2 : ℤ)^(r i) * Q484.Smooth.kernelFreq n a) =
        (Q484.Smooth.digitLetters m (d i a)).map (encode i))
    (τ : K →+* ℂ) (Z : Ξ → Matrix X X K) (T : Ξ → Matrix X X ℂ)
    (correction : Bool → Fin s → Matrix X X ℂ) (z : Fin s → Bool)
    (L E : Ξ → Matrix X X ℂ)
    (table : ∀ i l, Q484.Smooth.boundedLetter m l → let j := encode i l
      (Z j).map τ = T j + L j + E j ∧ (L j).rank ≤ err ∧
      (∀ x y, ‖T j x y‖ ≤ B) ∧ ∀ x y, ‖E j x y‖ ≤ tol + tol),
      let word := fun (i : Fin s) (a : ℕ) => digitsOf i ((2 : ℤ)^(r i) * Q484.Smooth.kernelFreq n a)
      let p := List.ofFn (fun j : Fin s => j.rev)
      let w := fun i a => Q484.Smooth.bitWeight Q484.Smooth.centeredLength n a (Q484.Smooth.cosineMass n) (z i)
      (∀ i, ∀ a ∈ Finset.range (2*n+1), ∀ j ∈ word i a, ∀ x y, ‖E j x y‖ ≤ tol + tol) ∧
      ((p.map (fun i => correction false i + ∑ a ∈ Finset.range (2*n+1),
        w i a • ((word i a).map (fun j => (Z j).map τ - E j)).prod)).prod -
        (p.map (fun i => correction true i + ∑ a ∈ Finset.range (2*n+1),
        w i a • ((word i a).map T).prod)).prod).rank ≤
      (p.map (fun i => (correction false i - correction true i).rank +
        (2*n+1) * (k * (3 * 2^k) * err))).sum)
    (station : ∀ (payment : ∀ {m D : ℕ → ℕ} (h : PaperScale m D) {k : ℕ} (hk : 0 < k),
    ∀ᶠ i in atTop, let U := auxU k (m i)
      let R₀ := smoothR (m i)
      let n := ⌊gridY (m i)^3/2⌋₊
      12 ≤ R₀ ∧ 2 ≤ ⌈R₀⌉₊ ∧ R₀ ≤ (⌈R₀⌉₊ : ℝ) ∧
      0 < ⌊R₀⌋₊ ∧ (⌊R₀⌋₊ : ℝ) ≤ R₀ ∧
      ∀ dim err : ℕ, (err : ℝ) * R₀^3 ≤ dim →
        err ≤ dim / ⌊R₀⌋₊^3 ∧
        (2*n+1)*(k*(3*2^k)*(dim / ⌊R₀⌋₊^3)) ≤ dim/(8*U^500))
    {m D : ℕ → ℕ} (h : PaperScale m D) {power : ℕ} (hp : 2 ≤ power),
    ∀ᶠ i in atTop,
      let M := m i
      let N := M^power
      let U := auxU power M
      let R₀ := smoothR M
      let n := ⌊gridY M^3/2⌋₊
      ∀ (total H dim err steps : ℕ) (correction : Fin steps → ℕ),
      dim = N^total * H → (err : ℝ) * R₀^3 ≤ dim →
      let p := List.ofFn (fun j : Fin steps => j.rev)
      let fee := (2*n+1)*(power*(3*2^power)*(dim / ⌊R₀⌋₊^3))
      0 < ⌊R₀⌋₊ ∧ (⌊R₀⌋₊ : ℝ) ≤ R₀ ∧ err ≤ dim / ⌊R₀⌋₊^3 ∧
      fee ≤ (N^total * H)/(8*U^500) ∧
      (p.map (fun j => correction j + fee)).sum ≤
        (p.map correction).sum + steps * ((N^total * H)/(8*U^500)))
    (payment : ∀ {m D : ℕ → ℕ} (h : PaperScale m D) {k : ℕ} (hk : 0 < k),
    ∀ᶠ i in atTop, let U := auxU k (m i)
      let R₀ := smoothR (m i)
      let n := ⌊gridY (m i)^3/2⌋₊
      12 ≤ R₀ ∧ 2 ≤ ⌈R₀⌉₊ ∧ R₀ ≤ (⌈R₀⌉₊ : ℝ) ∧
      0 < ⌊R₀⌋₊ ∧ (⌊R₀⌋₊ : ℝ) ≤ R₀ ∧
      ∀ dim err : ℕ, (err : ℝ) * R₀^3 ≤ dim →
        err ≤ dim / ⌊R₀⌋₊^3 ∧
        (2*n+1)*(k*(3*2^k)*(dim / ⌊R₀⌋₊^3)) ≤ dim/(8*U^500))
    {m D : ℕ → ℕ} (h : PaperScale m D) {power : ℕ} (hp : 2 ≤ power) :
    ∀ᶠ idx in atTop,
      let M := m idx
      let N := M^power
      let U := auxU power M
      let n := ⌊gridY M^3/2⌋₊
      ∀ {X Ξ K : Type} [Fintype X] [DecidableEq X] [Field K]
        (steps total H err : ℕ) (hdim : Fintype.card X = N^total * H)
        (price : (err : ℝ) * (smoothR M)^3 ≤ Fintype.card X)
        (tol B : ℝ) (r : Fin steps → ℕ)
    (d : Fin steps → ℕ → Fin power → ℤ)
    (hd : ∀ i, ∀ a ∈ Finset.range (2*n+1), ∀ j p, (Q484.Smooth.digitFactor M (d i a j) j p).natAbs ≤ M)
    (encode : Fin steps → ((Fin power → ℤ) ⊕ Finset (Fin power)) → Ξ)
    (digitsOf : Fin steps → ℤ → List Ξ)
    (hfreq : ∀ i, ∀ a ∈ Finset.range (2*n+1),
      digitsOf i ((2 : ℤ)^(r i) * Q484.Smooth.kernelFreq n a) =
        (Q484.Smooth.digitLetters M (d i a)).map (encode i))
    (τ : K →+* ℂ) (Z : Ξ → Matrix X X K) (T : Ξ → Matrix X X ℂ)
    (correction : Bool → Fin steps → Matrix X X ℂ) (z : Fin steps → Bool)
    (keep : (Ξ → Matrix X X ℂ) → (Ξ → Matrix X X ℂ) → Prop)
    (selected : ∃ L E : Ξ → Matrix X X ℂ, keep L E ∧
      (∀ i l, Q484.Smooth.boundedLetter M l → let j := encode i l
      (Z j).map τ = T j + L j + E j ∧ (L j).rank ≤ err ∧
      (∀ x y, ‖T j x y‖ ≤ B) ∧ ∀ x y, ‖E j x y‖ ≤ tol + tol)),
    ∃ L E : Ξ → Matrix X X ℂ, keep L E ∧
      (∀ i l, Q484.Smooth.boundedLetter M l → let j := encode i l
      (Z j).map τ = T j + L j + E j ∧ (L j).rank ≤ err ∧
      (∀ x y, ‖T j x y‖ ≤ B) ∧ ∀ x y, ‖E j x y‖ ≤ tol + tol) ∧
      let word := fun (i : Fin steps) (a : ℕ) => digitsOf i ((2 : ℤ)^(r i) * Q484.Smooth.kernelFreq n a)
      let p := List.ofFn (fun j : Fin steps => j.rev)
      let w := fun i a => Q484.Smooth.bitWeight Q484.Smooth.centeredLength n a (Q484.Smooth.cosineMass n) (z i)
      (∀ i, ∀ a ∈ Finset.range (2*n+1), ∀ j ∈ word i a, ∀ x y, ‖E j x y‖ ≤ tol + tol) ∧
      ((p.map (fun i => correction false i + ∑ a ∈ Finset.range (2*n+1),
        w i a • ((word i a).map (fun j => (Z j).map τ - E j)).prod)).prod -
        (p.map (fun i => correction true i + ∑ a ∈ Finset.range (2*n+1),
        w i a • ((word i a).map T).prod)).prod).rank ≤
      (p.map (fun i => (correction false i - correction true i).rank)).sum +
        steps * ((N^total * H)/(8*U^500)) := by
  filter_upwards [joint actual station payment h hp] with idx hcost
  intro M N U n X Ξ K _ _ _ steps total H err hdim price tol B r d hd encode digitsOf hfreq τ Z T correction z keep selected
  obtain ⟨L,E,hkeep,table⟩ := selected
  exact ⟨L,E,hkeep,table,hcost steps total H err hdim price tol B r d hd encode digitsOf hfreq τ Z T correction z L E table⟩
end Q484.Smooth
