import EarlyN5GridProduct63
import EarlyN5GridReadout43

namespace Q484.Compression
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 10000000
set_option maxRecDepth 8192

theorem earlyN5LiftedStation67 (m k N b s l n : ℕ)
    (index : Fin l → Fin (b*s)) (z : Fin l → Bool)
    {Y F E L : Type} [Fintype Y] [DecidableEq Y] [Fintype E]
    (encode : Fin (b*s) × Bool → ((Fin k → ℤ) ⊕ Finset (Fin k)) → L)
    (d : Fin (b*s) × Bool → ℕ → Fin k → ℤ)
    (digitsOf : Fin (b*s) × Bool → ℤ → List L)
    (hfreq : ∀ i, ∀ a ∈ Finset.range (2*n+1),
      digitsOf i ((2 : ℤ)^(((finProdFinEquiv (m := b) (n := s)).symm i.1).2.val) *
        Q484.Smooth.kernelFreq n a) = (Q484.Smooth.digitLetters m (d i a)).map (encode i))
    (f : (Fin k → Fin N) ↪ F) (A : Matrix Y F ℂ) (D : Matrix F Y ℂ)
    (B : ℝ) (hb : 0 ≤ B) (ha : ∀ i j, ‖A i j‖ ≤ B) (hd : ∀ j i, ‖D j i‖ ≤ B)
    {I : Type} [Fintype I] [DecidableEq I]
    (lift : Matrix Y Y ℂ →L[ℂ] Matrix I I ℂ) (row col : E → I) (C C' : Matrix I I ℂ)
    (letter : Bool → L → Matrix (Fin k → Fin N) (Fin k → Fin N) ℂ)
    (correction : Bool → Fin l → Matrix (Fin k → Fin N) (Fin k → Fin N) ℂ) :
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
    let read := fun M : Matrix (Fin k → Fin N) (Fin k → Fin N) ℂ =>
      lift (A.submatrix id f * M * D.submatrix f id)
    (let output := fun side => ∑ j, (1 : ℂ) • read (paths sampled side j)
     Real.sqrt (∑ e : E, ‖(output false + C) (row e) (col e) -
       (output true + C') (row e) (col e)‖ ^ 2) ≤
       Real.sqrt (Fintype.card E) * ((∑ j, ‖(1 : ℂ)‖ *
         (‖lift‖ * ((Fintype.card Y : ℝ) * (N : ℝ)^k * B^2) *
           ‖paths sampled false j - paths sampled true j‖)) + ‖C - C'‖)) →
    (∀ side, read (total side) = ∑ j, read (paths sampled side j)) ∧
    Real.sqrt (∑ e : E, ‖(read (total false) + C) (row e) (col e) -
      (read (total true) + C') (row e) (col e)‖ ^ 2) ≤
      Real.sqrt (Fintype.card E) * ((∑ j, ‖lift‖ *
        ((Fintype.card Y : ℝ) * (N : ℝ)^k * B^2) *
          ‖paths encoded false j - paths encoded true j‖) + ‖C - C'‖) := by
  classical
  intro t r p paths sampled encoded weight block total read hcoord
  have path := (earlyN5GridReadout43 m k N b s l n index z encode d digitsOf hfreq
    f A D B hb ha hd (fun _ : E => 0) letter correction).1
  have hprod := (earlyN5GridProduct63 m k N b s l n index z encode d digitsOf hfreq
    f A D B hb ha hd (fun _ : E => 0) letter correction).1
  have heq : paths sampled = paths encoded := funext fun side => funext (path side)
  have hread (side : Bool) : read (total side) = ∑ j, read (paths sampled side j) := by
    rw [hprod side, heq]
    simp only [read, Matrix.mul_sum, Matrix.sum_mul, map_sum]
  refine ⟨hread, ?_⟩
  rw [hread false, hread true, ← heq]
  simpa only [one_smul, norm_one, one_mul] using hcoord

end Q484.Compression
