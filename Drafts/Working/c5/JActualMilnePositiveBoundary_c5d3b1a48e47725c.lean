import JActualMilneBoundaryLoss
namespace Q484.Spectral
open Real Filter Topology

def milneBoundaryPositive : Prop :=
  ∀ (S W : Finset (ℝ × ℝ)), S.Nonempty → (∀ v ∈ W, v ≠ 0) →
    ∀ (N h : ℕ → ℕ) (rate M flux : ℕ → ℝ) (C : ℝ),
    StrictMono N → Tendsto N atTop atTop → Tendsto rate atTop atTop →
    Tendsto (fun R => (log (2 + (h R : ℝ)) / log 2) / N R) atTop (𝓝 0) →
    (∀ R, boundary25Sample S W (N R) (h R) (rate R) (M R) C (flux R)) → (∀ R, M R < flux R) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ R in atTop, flux R ≤ M R + ε * N R
