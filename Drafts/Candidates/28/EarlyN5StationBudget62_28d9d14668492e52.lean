import EarlyN5StationAbsorb58
import EarlyN5EndpointLoss59
import EarlyN5TwoTierCost61

namespace Q484.Compression
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 10000000
set_option maxRecDepth 8192

theorem earlyN5StationBudget62 {k N s n d₀ : ℕ} {Y F L : Type} [Fintype Y] [DecidableEq Y]
    (f : (Fin k → Fin N) ↪ F) (A : Matrix Y F ℂ) (D : Matrix F Y ℂ)
    (B : ℝ) (hb : 0 ≤ B) (ha : ∀ i k, ‖A i k‖ ≤ B) (hd : ∀ k i, ‖D k i‖ ≤ B)
    (row col : ((Fin s → Bool) × Fin d₀) → Y)
    (r : Fin s → ℕ) (digitsOf : Fin s → ℤ → List L)
    (letter : Bool → L → Matrix (Fin k → Fin N) (Fin k → Fin N) ℂ)
    (correction : Bool → Fin s → Matrix (Fin k → Fin N) (Fin k → Fin N) ℂ)
    (K : ℕ) (M loss error : ℝ) (hk : 1 ≤ K) (hm : 1 ≤ M) (hl : 0 ≤ loss) (he : 0 ≤ error)
    (hlen : ∀ i t, t ∈ Finset.range (2*n+1) →
      (digitsOf i ((2 : ℤ)^(r i) * Q484.Smooth.kernelFreq n t)).length ≤ K)
    (hu : ∀ b l, ‖letter b l‖ ≤ M)
    (hletter : ∀ l, ‖letter false l - letter true l‖ ≤ loss * error)
    (hc : ∀ b i, ‖correction b i‖ ≤ M)
    (hcd : ∀ i, ‖correction false i - correction true i‖ ≤ loss * error)
    (m : ℕ) (P R a : ℝ) (hp : 1 ≤ P) (hr : 2 ≤ R) :
    let p := List.ofFn (fun j : Fin s => j.rev)
    let paths := fun (z : Fin s → Bool) (b : Bool) (choice : Fin p.length → Option (↥(Finset.range (2*n+1)))) =>
      (List.ofFn (fun j =>
        (choice j).elim (1 : ℂ) (fun t => Q484.Smooth.bitWeight Q484.Smooth.centeredLength n t.val
          (Q484.Smooth.cosineMass n) (z (p.get j))) •
        (choice j).elim (correction b (p.get j)) (fun t =>
          ((digitsOf (p.get j) ((2 : ℤ)^(r (p.get j)) * Q484.Smooth.kernelFreq n t.val)).map
            (letter b)).prod))).prod
    let I := (Fin s → Bool) × Fin d₀
    let total := Real.sqrt (∑ z : Fin s → Bool, ∑ e : I × I,
      ‖(A.submatrix id f * (∑ j, paths z false j) * D.submatrix f id) (row e.1) (col e.2) -
        (A.submatrix id f * (∑ j, paths z true j) * D.submatrix f id) (row e.1) (col e.2)‖ ^ 2)
    let pathLoss := (↑((2*n+1+1)^s : ℕ) : ℝ) * ((s : ℝ) * (M^K)^s * ((K : ℝ) * M^K * loss))
    let fits := fun x : ℝ =>
      Real.sqrt ((2 : ℝ)^s) * (2^s * (d₀ : ℝ)) ≤ (2 : ℝ) ^ (x * R ^ a) ∧
      (Fintype.card Y : ℝ) * (N : ℝ)^k ≤ (2 : ℝ) ^ (x * R ^ a) ∧
      B^2 ≤ (2 : ℝ) ^ (x * R ^ a) ∧ pathLoss ≤ (2 : ℝ) ^ (x * R ^ a)
    (fits m → (m : ℝ) * R ^ (a + 2) + 2 ≤ P →
      ∀ distance perturbation : ℝ, distance ≤ (2 : ℝ)^(-2*P) →
        perturbation ≤ (2 : ℝ)^(-2*P) →
        error ≤ distance + perturbation + (2 : ℝ)^(-(P*R)) → total ≤ (2 : ℝ)^(-P)) ∧
    (fits P → total ≤ (2 : ℝ) ^ (P * R ^ (a + 2)) * error) := by
  classical
  intro p paths I total pathLoss fits
  have hm0 : 0 ≤ M := zero_le_one.trans hm
  have tiers := Q484.Unnumbered20.earlyN5TwoTierCost61 s d₀ N k n m (Y := Y)
    P R a B (M^K) ((K : ℝ) * M^K * loss) hp hr (one_le_pow₀ hm) (by positivity)
    (Q484.Unnumbered20.earlyN5EndpointLoss59 s d₀ N k (Y := Y))
  have station := earlyN5StationAbsorb58 (n := n) f A D B hb ha hd row col r digitsOf
    letter correction K M loss error hk hm hl he hlen hu hletter hc hcd
  constructor
  · intro hf gap distance perturbation hd₁ hd₂ he₁
    exact (station (P - 2) (tiers.1 hf gap)).2 P R distance perturbation
      (zero_le_one.trans hp) hr (by linarith) hd₁ hd₂ he₁
  · intro hf
    exact (station (P * R ^ (a + 2)) (tiers.2 hf)).1

end Q484.Compression
