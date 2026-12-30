import Q484Recovery104Relative
import Q484Recovery104ReverseError

namespace Q484.Compression
open Q484.Smooth
set_option maxHeartbeats 4000000

theorem recovery104SingleChain {X K : Type} [Fintype X] [DecidableEq X] [Field K]
    (N s m H U : ℕ) [Nonempty (sliceData H m N s)]
    (ι : K →+* ℂ) (b : Bool)
    (original : Bool → Fin (m*s) × Bool → Matrix X X ℂ)
    (fixedRound : (K →+* ℂ) → Bool → Fin (m*s) × Bool → Matrix X X ℂ)
    (charge : Fin (m*s) × Bool → Bool → X → X → ℝ)
    (out roundedOut : Matrix (sliceEndpoint H m N s) X ℂ)
    (input roundedIn : Matrix X (sliceEndpoint H m N s) ℂ)
    (M δ R S endpoint residual : ℝ)
    (hR : 0 ≤ R)
    (ho : ∀ a x, ‖out a x‖ ≤ R) (hi : ∀ x b, ‖input x b‖ ≤ S) :
    let station := fun (z : sliceWords m s) (i : Fin (m*s)) => (i, z i)
    let physical := fun z => ((List.ofFn (fun j : Fin (m*s) => station z j.rev)).map
      (original b)).prod
    let rounded := fun z => ((List.ofFn (fun j : Fin (m*s) => j.rev)).map
      (fun i => fixedRound ι b (station z i))).prod
    let stationError := 2 * ((Fintype.card X : ℝ)^(m*s) * (m*s + 1 : ℕ) * M^(m*s) * δ)
    let ideal := fun p : sliceWords m s × sliceEndpoint H m N s × sliceEndpoint H m N s =>
      (out * physical p.1 * input) p.2.1 p.2.2
    let fixed := fun p : sliceWords m s × sliceEndpoint H m N s × sliceEndpoint H m N s =>
      (out * rounded p.1 * input) p.2.1 p.2.2
    let result := fun p : sliceWords m s × sliceEndpoint H m N s × sliceEndpoint H m N s =>
      (roundedOut * rounded p.1 * roundedIn) p.2.1 p.2.2
    let reference := Real.sqrt (∑ p, ‖exactTest N s m H p‖ ^ 2)
    let cost := endpoint + (((Fintype.card X : ℝ) *
      ((Fintype.card X : ℝ) * (R * stationError) * S)) + residual)
    1 ≤ M → 0 ≤ δ →
    (∀ t c x y, ‖original c t x y - fixedRound ι c t x y‖ ≤ charge t c x y) →
    (∀ t c x y, charge t c x y ≤ δ) →
    (∀ t c x y, ‖original c t x y‖ + δ ≤ M) →
    (∀ p, ‖result p - fixed p‖ ≤ endpoint) →
    (∀ p, ‖ideal p - exactTest N s m H p‖ ≤ residual) →
    (Fintype.card (sliceWords m s × sliceEndpoint H m N s × sliceEndpoint H m N s) : ℝ) *
      cost ^ 2 ≤ ((1 / (2 : ℝ)^(U^400)) * reference) ^ 2 →
    0 < reference ∧
    Real.sqrt (∑ p, ‖result p - exactTest N s m H p‖ ^ 2) ≤
      (1 / (2 : ℝ)^(U^400)) * reference ∧
    Real.sqrt (∑ p, ‖result p - exactTest N s m H p‖ ^ 2) / reference ≤
      1 / (2 : ℝ)^(U^400) := by
  intro station physical rounded stationError ideal fixed result reference cost
    hM hd actual hc hp hend hres hcost
  refine recovery104Relative N s m H U physical rounded out roundedOut input roundedIn
    M δ R S endpoint residual hR ho hi ?_ hend hres hcost
  intro z x y
  have single := (recovery104ReverseError (station z) original
    (fun τ c i => fixedRound τ c (station z i)) ι
    (fun i => charge (station z i)) (fun i => actual (station z i))
    M δ hM hd (fun i => hc (station z i)) (fun i => hp (station z i))).1 b x y
  exact single.trans (by rw [two_mul]; exact le_add_of_nonneg_right ((norm_nonneg _).trans single))

end Q484.Compression
