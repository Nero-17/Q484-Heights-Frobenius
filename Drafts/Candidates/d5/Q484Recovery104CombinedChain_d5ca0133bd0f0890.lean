import Q484Recovery104SingleChain
import Q484Recovery104EndpointRelative
import Q484Recovery104Residual
import Q484Recovery104RelativeFactor

namespace Q484.Compression
open Q484.Smooth
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

theorem recovery104CombinedChain {X L Ξ K : Type} [Fintype X] [DecidableEq X] [Field K]
    (N s m H U V : ℕ) [Nonempty (sliceData H m N s)]
    (x : ℝ) (hx : 1024 ≤ x) (hu : 2*((V:ℝ)^400 + 2*V + 2) ≤ x)
    (hc : 2^(m*s) * Fintype.card (sliceData H m N s) ≤ 2^V)
    (hs : m*s ≤ 2^V)
    (ι : K →+* ℂ) (b : Bool)
    (r : Fin (m*s) × Bool → ℕ)
    (digitsOf : Fin (m*s) × Bool → ℤ → List L)
    (sampled : Fin (m*s) × Bool → ℕ → List L)
    (code : Bool → L → Ξ) (data : Ξ → Matrix X X ℂ)
    (correction intended : Fin (m*s) × Bool → Matrix X X ℂ)
    (v : Fin (m*s) × Bool → ℕ → K)
    (A : ∀ t, Matrix X (Fin (correction t).rank) K)
    (B : ∀ t, Matrix (Fin (correction t).rank) X K)
    (out roundedOut : Matrix (sliceEndpoint H m N s) X ℂ)
    (input roundedIn : Matrix X (sliceEndpoint H m N s) ℂ)
    (precision : ℕ) (bound M δ R cap eo ei ε : ℝ)
    (hM : 1 ≤ M) (hd : 0 ≤ δ) (hR : 0 ≤ R) (he : 0 ≤ ε)
    (ho : ∀ i j, ‖out i j‖ ≤ R) (hi : ∀ i j, ‖input i j‖ ≤ R)
    (hout : ∀ a i, ‖roundedOut a i - out a i‖ ≤ eo)
    (hin : ∀ i a, ‖roundedIn i a - input i a‖ ≤ ei) :
    let n := ⌊x^3/2⌋₊
    let terms := Finset.range (2*n+1)
    let w := fun (t : Fin (m*s) × Bool) (a : ℕ) =>
      bitWeight centeredLength n a (cosineMass n) t.2
    let W := fun c t a =>
      (((digitsOf t ((2 : ℤ)^(r t) * kernelFreq n a)).map (code c)).map data).prod
    let original := fun c t => correction t + ∑ a ∈ terms, w t a • W c t a
    let fixedRound := fun (τ : K →+* ℂ) c t => (A t * B t).map τ +
      ∑ a ∈ terms, τ (v t a) • W c t a
    let err := 2 / (2 : ℝ)^precision
    let charge := fun t c i j =>
      Fintype.card (Fin (correction t).rank) *
        (1 * err + err * ((Fintype.card X : ℝ) * bound + err)) +
        ∑ a ∈ terms, err * ‖W c t a i j‖
    let sample := fun t => correction t + ∑ a ∈ terms, w t a •
      (((sampled t a).map (code b)).map data).prod
    let path := fun z : sliceWords m s => List.ofFn (fun j : Fin (m*s) => (j.rev,z j.rev))
    let rounded := fun z : sliceWords m s =>
      ((List.ofFn (fun j : Fin (m*s) => j.rev)).map (fun i => fixedRound ι b (i,z i))).prod
    let result := fun p : sliceWords m s × sliceEndpoint H m N s × sliceEndpoint H m N s =>
      (roundedOut * rounded p.1 * roundedIn) p.2.1 p.2.2
    let reference := Real.sqrt (∑ p, ‖exactTest N s m H p‖ ^ 2)
    let stationError := 2 * ((Fintype.card X : ℝ)^(m*s) * (m*s + 1 : ℕ) * M^(m*s) * δ)
    let endpoint := (Fintype.card X : ℝ) * ((Fintype.card X : ℝ) * (eo * cap) * (R + ei)) +
      (Fintype.card X : ℝ) * ((Fintype.card X : ℝ) * (R * cap) * ei)
    let residual := (Fintype.card X : ℝ) * R * ((Fintype.card X : ℝ)^(m*s) *
      (m*s+1 : ℕ) * R^(m*s)) * ε + 1 / (2 : ℝ)^(V^400+1)
    let cost := endpoint + ((Fintype.card X : ℝ) *
      ((Fintype.card X : ℝ) * (R * stationError) * R) + residual)
    (∀ t, ∀ a ∈ terms, digitsOf t ((2 : ℤ)^(r t) * kernelFreq n a) = sampled t a) →
    (∀ t c i j, ‖original c t i j - fixedRound ι c t i j‖ ≤ charge t c i j) →
    (∀ t c i j, charge t c i j ≤ δ) →
    (∀ t c i j, ‖original c t i j‖ + δ ≤ M) →
    (∀ z i j, ‖rounded z i j‖ ≤ cap) →
    (∀ t i j, entryApprox R ε (sample t i j) (intended t i j)) →
    (∀ p, slice intended path out input p = slice (testStation N s m H x) word 1 1 p) →
    0 ≤ cost →
    (2 : ℝ)^(m*s) * Real.sqrt (Fintype.card (sliceData H m N s) : ℝ) * cost ≤
      1 / (2 : ℝ)^(U^400) →
    0 < reference ∧
    Real.sqrt (∑ p, ‖result p - exactTest N s m H p‖ ^ 2) ≤
      (1 / (2 : ℝ)^(U^400)) * reference ∧
    Real.sqrt (∑ p, ‖result p - exactTest N s m H p‖ ^ 2) / reference ≤
      1 / (2 : ℝ)^(U^400) := by
  intro n terms w W original fixedRound err charge sample path rounded result reference
    stationError endpoint residual cost freq actual hcharge hp hb hshift hgrid hcost htarget
  have hend := recovery104EndpointError N s m H rounded out roundedOut input roundedIn
    R R cap eo ei ho hi hb hout hin
  have hres := recovery104Residual N s m H V x hx hu hc hs r digitsOf sampled
    (code b) data correction intended out input R ε ho hi he freq hshift hgrid
  have hsquare := (recovery104RelativeFactor N s m H).2.2 cost
    (1 / (2 : ℝ)^(U^400)) hcost htarget
  exact recovery104SingleChain N s m H U ι b original fixedRound charge
    out roundedOut input roundedIn M δ R R endpoint residual hR ho hi
    hM hd actual hcharge hp hend hres hsquare

end Q484.Compression
