import JActualMilneRate
namespace Q484.Spectral
open Filter Real Topology

def milneIntegerFlux : Prop :=
  ∀ (S W : Finset (ℝ × ℝ)), S.Nonempty → (∀ v ∈ W, v ≠ 0) →
    ∀ (N h rate : ℕ → ℕ) (M flux : ℕ → ℝ) (C : ℝ),
    0 < C → (∀ R, 0 < N R) → StrictMono N → Tendsto N atTop atTop → Tendsto rate atTop atTop →
    Tendsto (fun R => (log (2 + (h R : ℝ)) / log 2) / N R) atTop (𝓝 0) →
    (∀ᶠ R in atTop, boundary25Sample S W (N R) (h R) (rate R) (M R) C (flux R)) → (∀ R, M R < flux R) →
    ∃ loss : ℕ → ℝ, Tendsto (fun R => loss R / N R) atTop (𝓝 0) ∧
      ∀ᶠ R in atTop, flux R ≤ M R + loss R
end Q484.Spectral
