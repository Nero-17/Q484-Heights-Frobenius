import Q484.Scales.Dyadic
import EarlyN5StationWitness34
import EarlyN5GridProduct63

namespace Q484.Compression
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem earlyN5ActualGridProduct67 (m k b₀ L₀ : ℕ) (hm : 0 < m)
    (hdepth : Q484.Scales.gridS k m =
      Nat.log 2 ⌊((m^k : ℕ) : ℝ) / Q484.Scales.smoothR m ^ 20⌋₊ ∧
      (Nonempty (Fin (b₀ * L₀^k * Q484.Scales.gridS k m) × Bool) ↔
        0 < b₀ * L₀^k ∧ 2 * Q484.Scales.smoothR m ^ 20 ≤ (m : ℝ)^k))
    {Y F E L : Type} [Fintype Y] [DecidableEq Y] [Fintype E]
    (encode : Fin (b₀ * L₀^k * Q484.Scales.gridS k m) × Bool → ((Fin k → ℤ) ⊕ Finset (Fin k)) → L) :
    let N := m^k
    let b := b₀ * L₀^k
    let s := Q484.Scales.gridS k m
    let n := ⌊Q484.Scales.smoothR m / 2⌋₊
    (Nonempty (Fin (b*s) × Bool) ↔ 0 < b ∧ 2 * Q484.Scales.smoothR m ^ 20 ≤ (m : ℝ)^k) ∧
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
    (∀ side, total side = ∑ choice, paths encoded side choice) := by
  intro N b s n
  refine ⟨hdepth.2, ?_⟩
  intro shift
  have hr : 1 ≤ Q484.Scales.smoothR m := by
    unfold Q484.Scales.smoothR
    exact Real.one_le_rpow (by norm_num) (sq_nonneg _)
  have hy : 0 ≤ Q484.Scales.gridY m := by
    unfold Q484.Scales.gridY
    exact Real.rpow_nonneg (zero_le_one.trans hr) _
  have table := Q484.Unnumbered20.earlyN5StationWitness34 m k N b s
    (Q484.Scales.smoothR m) (Q484.Scales.gridY m) hm rfl hr hy
    (Q484.Scales.gridY_cube m).le hdepth.1
  rw [Q484.Scales.gridY_cube] at table
  exact Exists.elim table (fun d hd =>
    ⟨d, hd.1, hd.2.1, hd.2.2 L encode,
      fun l index z f A D B hb ha hdD readout letter correction =>
        (earlyN5GridProduct63 m k N b s l n index z encode d
          (fun i v => (Q484.Smooth.digitLetters m
            (d i (v / (2 : ℤ)^(shift i) + n).toNat)).map (encode i))
          (fun i a ha' => (hd.2.2 L encode i a ha').1)
          f A D B hb ha hdD readout letter correction).1⟩)

end Q484.Compression
