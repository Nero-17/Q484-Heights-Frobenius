import EarlyN5GridReadout43
import EarlyN5OrderedExpand25

namespace Q484.Compression
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

theorem earlyN5GridProduct63 (m k N b s l n : ℕ)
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
    (readout : E → Matrix Y Y ℂ →L[ℂ] ℂ)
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
    (∀ side, total side = ∑ choice, paths encoded side choice) ∧
      let cost := fun e => ∑ j, ‖readout e‖ * (‖ContinuousLinearMap.id ℂ (Matrix Y Y ℂ)‖ *
        ((Fintype.card Y : ℝ) * (N : ℝ)^k * B^2) * ‖paths encoded false j - paths encoded true j‖)
      ∃ bound : ℝ, 0 ≤ bound ∧ (∀ e, cost e ≤ bound) ∧
        (bound = 0 ∨ ∃ e, cost e = bound) ∧
        Real.sqrt (∑ e, ‖readout e (A.submatrix id f * (total false) * D.submatrix f id) -
          readout e (A.submatrix id f * (total true) * D.submatrix f id)‖ ^ 2) ≤
          Real.sqrt (Fintype.card E) * bound := by
  classical
  intro t r p paths sampled encoded weight block total
  obtain ⟨hpath, hbound⟩ := earlyN5GridReadout43 m k N b s l n index z encode d digitsOf hfreq
    f A D B hb ha hd readout letter correction
  have prodEq (side : Bool) : total side = ∑ choice, paths encoded side choice := by
    unfold total
    rw [← List.ofFn_getElem_eq_map p (block side)]
    have step (i : Fin l) : block side i = correction side i +
        ∑ a : ↥(Finset.range (2*n+1)), weight i a.val • ((sampled i a.val).map (letter side)).prod := by
      exact congrArg (fun M => correction side i + M)
        (Finset.sum_coe_sort (Finset.range (2*n+1))
          (fun a => weight i a • ((sampled i a).map (letter side)).prod)).symm
    simp_rw [step]
    refine Eq.trans (Q484.Unnumbered20.earlyN5OrderedExpand25
      (W := fun _ : Fin p.length => ℕ) (fun _ => Finset.range (2*n+1))
      (fun j => correction side (p.get j))
      (fun j a => ((sampled (p.get j) a).map (letter side)).prod)
      (fun j => weight (p.get j))) ?_
    apply Finset.sum_congr rfl
    intro choice _
    refine Eq.trans ?_ (hpath side choice)
    change _ = paths sampled side choice
    unfold paths
    apply congrArg List.prod
    apply congrArg List.ofFn
    funext j
    cases choice j <;> simp [weight]
  refine ⟨prodEq, ?_⟩
  rw [prodEq false, prodEq true]
  exact hbound

end Q484.Compression
