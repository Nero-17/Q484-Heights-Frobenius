import EarlyN5GridProduct63

namespace Q484.Compression
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 10000000
set_option maxRecDepth 8192

theorem earlyN5StationPaths64 (m k N b s : ℕ) (R x : ℝ)
    (hm : 0 < m) (hN : N = m^k) (hR : 1 ≤ R) (hx : 0 ≤ x)
    (hscale : x^3 ≤ R) (hs : s = Nat.log 2 ⌊(N : ℝ) / R^20⌋₊)
    {Y F E L : Type} [Fintype Y] [DecidableEq Y] [Fintype E]
    (encode : Fin (b*s) × Bool → ((Fin k → ℤ) ⊕ Finset (Fin k)) → L)
    (hgrid :
    let n := ⌊x^3/2⌋₊
    let shift := fun i : Fin (b*s) × Bool => ((finProdFinEquiv (m := b) (n := s)).symm i.1).2.val
    ∃ d : Fin (b*s) × Bool → ℕ → Fin k → ℤ,
      let digitsOf := fun (i : Fin (b*s) × Bool) (v : ℤ) =>
        (Q484.Smooth.digitLetters m (d i (v / (2 : ℤ)^(shift i) + n).toNat)).map (encode i)
      (∀ i, (2 : ℤ)^(shift i) * n < (m : ℤ)^k) ∧
      (∀ i, ∀ a ∈ Finset.range (2*n+1),
        (∀ p, (d i a p).natAbs < m) ∧
        (∀ p q, (Q484.Smooth.digitFactor m (d i a p) p q).natAbs ≤ m) ∧
        (2 : ℤ)^(shift i) * Q484.Smooth.kernelFreq n a =
          ∑ p, ∏ q, Q484.Smooth.digitFactor m (d i a p) p q) ∧
      (∀ i, ∀ a ∈ Finset.range (2*n+1),
        digitsOf i ((2 : ℤ)^(shift i) * Q484.Smooth.kernelFreq n a) =
          (Q484.Smooth.digitLetters m (d i a)).map (encode i) ∧
        (digitsOf i ((2 : ℤ)^(shift i) * Q484.Smooth.kernelFreq n a)).length ≤ k * (3 * 2^k)) ∧
      ∀ (l : ℕ) (index : Fin l → Fin (b*s)) (z : Fin l → Bool)
    (f : (Fin k → Fin N) ↪ F) (A : Matrix Y F ℂ) (D : Matrix F Y ℂ)
    (B : ℝ) (hb : 0 ≤ B) (ha : ∀ i j, ‖A i j‖ ≤ B) (hd : ∀ j i, ‖D j i‖ ≤ B)
    (readout : E → Matrix Y Y ℂ →L[ℂ] ℂ)
    (letter : Bool → L → Matrix (Fin k → Fin N) (Fin k → Fin N) ℂ)
    (correction : Bool → Fin l → Matrix (Fin k → Fin N) (Fin k → Fin N) ℂ),
    let t := fun j : Fin l => (index j, z j)
    let r := fun j : Fin l => ((finProdFinEquiv (m := b) (n := s)).symm (t j).1).2.val
    let p := List.ofFn (fun j : Fin l => j.rev)
    let paths := fun (w : Fin l → ℕ → List L) (side : Bool)
        (choice : Fin p.length → Option (↥(Finset.range (2*n+1)))) =>
      (List.ofFn (fun j =>
        (choice j).elim (1 : ℂ) (fun a => Q484.Smooth.bitWeight Q484.Smooth.centeredLength n a.val
          (Q484.Smooth.cosineMass n) (z (p.get j))) •
        (choice j).elim (correction side (p.get j)) (fun a =>
          ((w (p.get j) a.val).map (letter side)).prod))).prod
    let sampled := fun (j : Fin l) (a : ℕ) =>
      digitsOf (t j) ((2 : ℤ)^(r j) * Q484.Smooth.kernelFreq n a)
    let encoded := fun (j : Fin l) (a : ℕ) =>
      (Q484.Smooth.digitLetters m (d (t j) a)).map (encode (t j))
    (∀ side choice, paths sampled side choice = paths encoded side choice) ∧
      let cost := fun e => ∑ j, ‖readout e‖ * (‖ContinuousLinearMap.id ℂ (Matrix Y Y ℂ)‖ *
        ((Fintype.card Y : ℝ) * (N : ℝ)^k * B^2) * ‖paths encoded false j - paths encoded true j‖)
      ∃ bound : ℝ, 0 ≤ bound ∧ (∀ e, cost e ≤ bound) ∧
        (bound = 0 ∨ ∃ e, cost e = bound) ∧
        Real.sqrt (∑ e, ‖readout e (A.submatrix id f * (∑ j, paths encoded false j) * D.submatrix f id) -
          readout e (A.submatrix id f * (∑ j, paths encoded true j) * D.submatrix f id)‖ ^ 2) ≤
          Real.sqrt (Fintype.card E) * bound) :
    let n := ⌊x^3/2⌋₊
    let shift := fun i : Fin (b*s) × Bool => ((finProdFinEquiv (m := b) (n := s)).symm i.1).2.val
    ∃ d : Fin (b*s) × Bool → ℕ → Fin k → ℤ,
      let digitsOf := fun (i : Fin (b*s) × Bool) (v : ℤ) =>
        (Q484.Smooth.digitLetters m (d i (v / (2 : ℤ)^(shift i) + n).toNat)).map (encode i)
      (∀ i, (2 : ℤ)^(shift i) * n < (m : ℤ)^k) ∧
      (∀ i, ∀ a ∈ Finset.range (2*n+1),
        (∀ p, (d i a p).natAbs < m) ∧
        (∀ p q, (Q484.Smooth.digitFactor m (d i a p) p q).natAbs ≤ m) ∧
        (2 : ℤ)^(shift i) * Q484.Smooth.kernelFreq n a =
          ∑ p, ∏ q, Q484.Smooth.digitFactor m (d i a p) p q) ∧
      (∀ i, ∀ a ∈ Finset.range (2*n+1),
        digitsOf i ((2 : ℤ)^(shift i) * Q484.Smooth.kernelFreq n a) =
          (Q484.Smooth.digitLetters m (d i a)).map (encode i) ∧
        (digitsOf i ((2 : ℤ)^(shift i) * Q484.Smooth.kernelFreq n a)).length ≤ k * (3 * 2^k)) ∧
      ∀ (l : ℕ) (index : Fin l → Fin (b*s)) (z : Fin l → Bool)
    (f : (Fin k → Fin N) ↪ F) (A : Matrix Y F ℂ) (D : Matrix F Y ℂ)
    (B : ℝ) (hb : 0 ≤ B) (ha : ∀ i j, ‖A i j‖ ≤ B) (hd : ∀ j i, ‖D j i‖ ≤ B)
    (readout : E → Matrix Y Y ℂ →L[ℂ] ℂ)
    (letter : Bool → L → Matrix (Fin k → Fin N) (Fin k → Fin N) ℂ)
    (correction : Bool → Fin l → Matrix (Fin k → Fin N) (Fin k → Fin N) ℂ),
    let t := fun j : Fin l => (index j, z j)
    let r := fun j : Fin l => ((finProdFinEquiv (m := b) (n := s)).symm (t j).1).2.val
    let p := List.ofFn (fun j : Fin l => j.rev)
    let paths := fun (w : Fin l → ℕ → List L) (side : Bool)
        (choice : Fin p.length → Option (↥(Finset.range (2*n+1)))) =>
      (List.ofFn (fun j =>
        (choice j).elim (1 : ℂ) (fun a => Q484.Smooth.bitWeight Q484.Smooth.centeredLength n a.val
          (Q484.Smooth.cosineMass n) (z (p.get j))) •
        (choice j).elim (correction side (p.get j)) (fun a =>
          ((w (p.get j) a.val).map (letter side)).prod))).prod
    let sampled := fun (j : Fin l) (a : ℕ) =>
      digitsOf (t j) ((2 : ℤ)^(r j) * Q484.Smooth.kernelFreq n a)
    let encoded := fun (j : Fin l) (a : ℕ) =>
      (Q484.Smooth.digitLetters m (d (t j) a)).map (encode (t j))
    let weight := fun (i : Fin l) (a : ℕ) =>
      Q484.Smooth.bitWeight Q484.Smooth.centeredLength n a (Q484.Smooth.cosineMass n) (z i)
    let block := fun (side : Bool) (i : Fin l) =>
      correction side i + ∑ a ∈ Finset.range (2*n+1),
        weight i a • ((sampled i a).map (letter side)).prod
    let total := fun side => (p.map (block side)).prod
    (∀ side choice, paths sampled side choice = paths encoded side choice) ∧
    (∀ side, total side = ∑ choice, paths encoded side choice) := by
  intro n shift
  obtain ⟨d, hsize, hdigit, hw, hread⟩ := hgrid
  refine ⟨d, ?_⟩
  intro digitsOf
  refine ⟨hsize, hdigit, hw, ?_⟩
  intro l index z f A D B hb ha hd readout letter correction
  intro t r p paths sampled encoded weight block total
  exact ⟨(hread l index z f A D B hb ha hd readout letter correction).1,
    (earlyN5GridProduct63 m k N b s l n index z encode d digitsOf
      (fun i a h => (hw i a h).1) f A D B hb ha hd readout letter correction).1⟩

end Q484.Compression
