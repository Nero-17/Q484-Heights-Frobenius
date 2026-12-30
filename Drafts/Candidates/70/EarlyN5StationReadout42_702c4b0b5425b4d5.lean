import EarlyN5StationDigits34
import EarlyN5DigitsReadout40

namespace Q484.Compression
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem earlyN5StationReadout42 (m k N b s l : ℕ) (R x : ℝ)
    (hm : 0 < m) (hN : N = m^k) (hR : 1 ≤ R) (hx : 0 ≤ x)
    (hscale : x^3 ≤ R) (hs : s = Nat.log 2 ⌊(N : ℝ) / R^20⌋₊)
    (index : Fin l → Fin (b*s)) (z : Fin l → Bool)
    {Y F E L : Type} [Fintype Y] [DecidableEq Y] [Fintype E]
    (encode : Fin (b*s) × Bool → ((Fin k → ℤ) ⊕ Finset (Fin k)) → L)
    (f : (Fin k → Fin N) ↪ F) (A : Matrix Y F ℂ) (D : Matrix F Y ℂ)
    (B : ℝ) (hb : 0 ≤ B) (ha : ∀ i j, ‖A i j‖ ≤ B) (hd : ∀ j i, ‖D j i‖ ≤ B)
    (readout : E → Matrix Y Y ℂ →L[ℂ] ℂ)
    (letter : Bool → L → Matrix (Fin k → Fin N) (Fin k → Fin N) ℂ)
    (correction : Bool → Fin l → Matrix (Fin k → Fin N) (Fin k → Fin N) ℂ) :
    let t := fun j : Fin l => (index j, z j)
    let r := fun j : Fin l => ((finProdFinEquiv (m := b) (n := s)).symm (t j).1).2.val
    let n := ⌊x^3/2⌋₊
    ∃ digits : Fin (b*s) × Bool → ℕ → Fin k → ℤ,
      ∃ digitsOf : Fin (b*s) × Bool → ℤ → List L,
        (∀ i, z i = (t i).2) ∧
        (∀ j : Fin l, ∀ a ∈ Finset.range (2*n+1),
          digitsOf (t j) ((2 : ℤ)^(r j) * Q484.Smooth.kernelFreq n a) =
            (Q484.Smooth.digitLetters m (digits (t j) a)).map (encode (t j)) ∧
          (digitsOf (t j) ((2 : ℤ)^(r j) * Q484.Smooth.kernelFreq n a)).length ≤ k * (3 * 2^k) ∧
          (2 : ℤ)^(r j) * ((a : ℤ) - n) =
            ∑ p, ∏ q, Q484.Smooth.digitFactor m (digits (t j) a p) p q) ∧
        let p := List.ofFn (fun j : Fin l => j.rev)
        let paths := fun (b : Bool) (choice : Fin p.length → Option (↥(Finset.range (2*n+1)))) =>
          (List.ofFn (fun j =>
            (choice j).elim (1 : ℂ) (fun a => Q484.Smooth.bitWeight Q484.Smooth.centeredLength n a.val
              (Q484.Smooth.cosineMass n) (z (p.get j))) •
            (choice j).elim (correction b (p.get j)) (fun a =>
              ((digitsOf (t (p.get j)) ((2 : ℤ)^(r (p.get j)) * Q484.Smooth.kernelFreq n a.val)).map
                (letter b)).prod))).prod
        let cost := fun e => ∑ j, ‖readout e‖ * (‖ContinuousLinearMap.id ℂ (Matrix Y Y ℂ)‖ *
          ((Fintype.card Y : ℝ) * (N : ℝ)^k * B^2) * ‖paths false j - paths true j‖)
        ∃ bound : ℝ, 0 ≤ bound ∧ (∀ e, cost e ≤ bound) ∧
          (bound = 0 ∨ ∃ e, cost e = bound) ∧
          Real.sqrt (∑ e, ‖readout e (A.submatrix id f * (∑ j, paths false j) * D.submatrix f id) -
            readout e (A.submatrix id f * (∑ j, paths true j) * D.submatrix f id)‖ ^ 2) ≤
            Real.sqrt (Fintype.card E) * bound := by
  classical
  intro t r n
  obtain ⟨digits,hwords⟩ := Q484.Unnumbered20.earlyN5StationDigits34 m k N b s l R x hm hN hR hx hscale hs t
  let digitsOf := fun (i : Fin (b*s) × Bool) (v : ℤ) =>
    (Q484.Smooth.digitLetters m (digits i
      (v / (2 : ℤ)^(((finProdFinEquiv (m := b) (n := s)).symm i.1).2.val) + n).toNat)).map (encode i)
  refine ⟨digits,digitsOf,fun i => rfl,hwords L encode,?_⟩
  exact earlyN5DigitsReadout40 (n := n) f A D B hb ha hd readout r z
    (fun j => digitsOf (t j)) letter correction

end Q484.Compression
