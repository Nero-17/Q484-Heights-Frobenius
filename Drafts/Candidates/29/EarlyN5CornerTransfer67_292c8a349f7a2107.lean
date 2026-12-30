import EarlyN5GridProduct63
import EarlyN5GridReadout43
import EarlyN5EmbeddedCorner64

namespace Q484.Compression
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 10000000
set_option maxRecDepth 8192

theorem earlyN5CornerTransfer67 (m k N b s l n : ℕ)
    (index : Fin l → Fin (b*s)) (z : Fin l → Bool)
    {O H F L : Type} [Fintype O] [DecidableEq O] [Fintype H] [DecidableEq H]
    (encode : Fin (b*s) × Bool → ((Fin k → ℤ) ⊕ Finset (Fin k)) → L)
    (d : Fin (b*s) × Bool → ℕ → Fin k → ℤ)
    (digitsOf : Fin (b*s) × Bool → ℤ → List L)
    (f : (Fin k → Fin N) ↪ F) (out : Matrix O F ℂ) (input : Matrix F H ℂ)
    (B : ℝ) (hb : 0 ≤ B)
    (letter : Bool → L → Matrix (Fin k → Fin N) (Fin k → Fin N) ℂ)
    (correction : Bool → Fin l → Matrix (Fin k → Fin N) (Fin k → Fin N) ℂ)
    (ho : ∀ i x, ‖out i x‖ ≤ B) (hi : ∀ x j, ‖input x j‖ ≤ B)
    (hfreq : ∀ i, ∀ a ∈ Finset.range (2*n+1),
      digitsOf i ((2 : ℤ)^(((finProdFinEquiv (m := b) (n := s)).symm i.1).2.val) *
        Q484.Smooth.kernelFreq n a) = (Q484.Smooth.digitLetters m (d i a)).map (encode i))
    (K : ℕ) (M loss error : ℝ) (hk : 1 ≤ K) (hm : 1 ≤ M) (hl : 0 ≤ loss) (he : 0 ≤ error)
    (hlen : ∀ i, ∀ a ∈ Finset.range (2*n+1),
      (digitsOf i ((2 : ℤ)^(((finProdFinEquiv (m := b) (n := s)).symm i.1).2.val) *
        Q484.Smooth.kernelFreq n a)).length ≤ K)
    (hu : ∀ side j, ‖letter side j‖ ≤ M)
    (hletter : ∀ j, ‖letter false j - letter true j‖ ≤ loss * error)
    (hc : ∀ side i, ‖correction side i‖ ≤ M)
    (hcd : ∀ i, ‖correction false i - correction true i‖ ≤ loss * error) :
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
    let A : Matrix (O ⊕ H) F ℂ :=
      Matrix.of (fun i x => Sum.elim (fun y => out y x) (fun _ => 0) i)
    let D : Matrix F (O ⊕ H) ℂ :=
      Matrix.of (fun x j => Sum.elim (fun _ => 0) (fun y => input x y) j)
    ((∀ side choice, paths sampled side choice = paths encoded side choice) →
    (∀ side, total side = ∑ choice, paths encoded side choice) →
    (∀ i x, ‖A i x‖ ≤ B) → (∀ x j, ‖D x j‖ ≤ B) →
    (∀ side y z, (A.submatrix id f * total side * D.submatrix f id) (.inl y) (.inr z) =
      (out.submatrix id f * total side * input.submatrix f id) y z) →
    Real.sqrt (∑ e : O × H,
      ‖(out.submatrix id f * total false * input.submatrix f id) e.1 e.2 -
        (out.submatrix id f * total true * input.submatrix f id) e.1 e.2‖ ^ 2) ≤
      Real.sqrt ((Fintype.card O : ℝ) * Fintype.card H) *
        ((((Fintype.card O : ℝ) + Fintype.card H) * (N : ℝ)^k * B^2) *
          ∑ j, ‖paths encoded false j - paths encoded true j‖)) →
    ((Real.sqrt (∑ e : O × H,
      ‖(out.submatrix id f * total false * input.submatrix f id) e.1 e.2 -
        (out.submatrix id f * total true * input.submatrix f id) e.1 e.2‖ ^ 2) ≤
      Real.sqrt ((Fintype.card O : ℝ) * Fintype.card H) *
        ((((Fintype.card O : ℝ) + Fintype.card H) * (N : ℝ)^k * B^2) *
          ∑ j, ‖paths encoded false j - paths encoded true j‖)) →
    Real.sqrt (∑ e : O × H,
      ‖(out.submatrix id f * total false * input.submatrix f id) e.1 e.2 -
        (out.submatrix id f * total true * input.submatrix f id) e.1 e.2‖ ^ 2) ≤
      Real.sqrt ((Fintype.card O : ℝ) * Fintype.card H) *
        ((((Fintype.card O : ℝ) + Fintype.card H) * (N : ℝ)^k * B^2) *
          (((↑((2*n+1+1)^l : ℕ) : ℝ) *
            (((l : ℝ) * (M^K)^l * ((K : ℝ) * M^K * loss)) * error))))) →
    (∀ side (z : H) j, (A.submatrix id f * total side * D.submatrix f id) (.inr z) j = 0) ∧
    (∀ side i (y : O), (A.submatrix id f * total side * D.submatrix f id) i (.inl y) = 0) ∧
    Real.sqrt (∑ e : O × H,
      ‖(out.submatrix id f * total false * input.submatrix f id) e.1 e.2 -
        (out.submatrix id f * total true * input.submatrix f id) e.1 e.2‖ ^ 2) ≤
      Real.sqrt ((Fintype.card O : ℝ) * Fintype.card H) *
        ((((Fintype.card O : ℝ) + Fintype.card H) * (N : ℝ)^k * B^2) *
          (((↑((2*n+1+1)^l : ℕ) : ℝ) *
            (((l : ℝ) * (M^K)^l * ((K : ℝ) * M^K * loss)) * error)))) := by
  classical
  intro t r p paths sampled encoded weight block total A D h64 h66
  obtain ⟨ha, hd, entry, bottom, first, _⟩ :=
    earlyN5EmbeddedCorner64 f out input B hb ho hi block
  let readout : O × H → Matrix (O ⊕ H) (O ⊕ H) ℂ →L[ℂ] ℂ := fun _ => 0
  have path := (earlyN5GridReadout43 m k N b s l n index z encode d digitsOf hfreq
    f A D B hb ha hd readout letter correction).1
  have prodEq := (earlyN5GridProduct63 m k N b s l n index z encode d digitsOf hfreq
    f A D B hb ha hd readout letter correction).1
  exact ⟨bottom, first, h66 (h64 path prodEq ha hd entry)⟩

end Q484.Compression
