import EarlyN5WeightedStep64
import EarlyN5PathTelescope60

namespace Q484.Compression
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem earlyN5StationPath57 {k N s n : ℕ} {L : Type}
    (r : Fin s → ℕ) (digitsOf : Fin s → ℤ → List L)
    (letter : Bool → L → Matrix (Fin k → Fin N) (Fin k → Fin N) ℂ)
    (correction : Bool → Fin s → Matrix (Fin k → Fin N) (Fin k → Fin N) ℂ)
    (K : ℕ) (M loss error : ℝ) (hk : 1 ≤ K) (hm : 1 ≤ M) (hl : 0 ≤ loss) (he : 0 ≤ error)
    (hlen : ∀ i t, t ∈ Finset.range (2*n+1) →
      (digitsOf i ((2 : ℤ)^(r i) * Q484.Smooth.kernelFreq n t)).length ≤ K)
    (hu : ∀ b l, ‖letter b l‖ ≤ M)
    (hd : ∀ l, ‖letter false l - letter true l‖ ≤ loss * error)
    (hc : ∀ b i, ‖correction b i‖ ≤ M)
    (hcd : ∀ i, ‖correction false i - correction true i‖ ≤ loss * error) :
    let p := List.ofFn (fun j : Fin s => j.rev)
    let factor := fun (z : Fin s → Bool) (b : Bool) (choice : Fin p.length → Option (↥(Finset.range (2*n+1))))
        (j : Fin p.length) =>
      (choice j).elim (1 : ℂ) (fun t => Q484.Smooth.bitWeight Q484.Smooth.centeredLength n t.val
        (Q484.Smooth.cosineMass n) (z (p.get j))) •
      (choice j).elim (correction b (p.get j)) (fun t =>
        ((digitsOf (p.get j) ((2 : ℤ)^(r (p.get j)) * Q484.Smooth.kernelFreq n t.val)).map
          (letter b)).prod)
    ∀ z c, ‖(List.ofFn (factor z false c)).prod - (List.ofFn (factor z true c)).prod‖ ≤
      ((s : ℝ) * (M^K)^s * ((K : ℝ) * M^K * loss)) * error := by
  classical
  have h := earlyN5WeightedStep64 (n := n) r digitsOf letter correction K M loss error
    hk hm hl he hlen hu hd hc hcd
  have hmK : 1 ≤ M^K := one_le_pow₀ hm
  have hm0 : 0 ≤ M := zero_le_one.trans hm
  exact earlyN5PathTelescope60 (n := n) r digitsOf letter correction (M^K)
    ((K : ℝ) * M^K * loss) error hmK (by positivity) he h.1 h.2

end Q484.Compression
