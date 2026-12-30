import U5SpectrumWordSize
import Q484.Upper.LetterBlocks

namespace Q484.Sampling
open Q484.Smooth Q484.Compression Q484.Corners Q484.Upper Q484.MovingCompare
open scoped Classical NumberField
set_option maxHeartbeats 4500000
set_option synthInstance.maxSize 16384
set_option maxRecDepth 8192

theorem u5ActualLetterBounds {α β σ K G Ξ A : Type}
    [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    [Fintype σ] [DecidableEq σ] [Field K] [NumberField K]
    [Group G] [Fintype G] [DecidableEq G] {d N k n l : ℕ} [NeZero N]
    (P₀ : (↥(allSelections α (β × Fin d)) → ZMod N) → Prop)
    [Fintype (Subtype P₀)] [DecidableEq (Subtype P₀)]
    (full : Finset σ) (m J J₀ : ℕ) (letter : Ξ → (Fin k → ℤ) ⊕ Finset (Fin k))
    (sign : Ξ → ℤ) (w : ↥(allSelections α (β × Fin d)) → σ → K)
    (χ : α × β → G → G →* Kˣ) (ζ : K) (hz : ζ^N = 1)
    (Q : α × β → G → Fin d → ZMod N)
    (s : Finset A)
    (c : Ξ → α × β → (JetIndex d J₀ × G) → (JetIndex d J₀ × G) → A → K)
    (phase : Ξ → α × β → (JetIndex d J₀ × G) → (JetIndex d J₀ × G) → A → ℕ)
    (den : α × β → Ideal (𝓞 K)) (hne : ∀ r, den r ≠ ⊥)
    (hc : ∀ z r i j a, a ∈ s → IdealClears (den r) (c z r i j a))
    (B : α × β → ℝ) (hB : ∀ r, 0 ≤ B r)
    (hb : ∀ z r i j (τ : K →+* ℂ), ∑ a ∈ s, ‖τ (c z r i j a)‖ ≤ B r)
    (x : ℝ) (digits : Fin (n*l) × Bool → ℤ → List Ξ) (len : ℕ)
    (hlen : ∀ t j, (digits t j).length ≤ len)
    (left : ∀ t j, |j| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊ →
      ∀ z ∈ digits t j, ∃ f, letter z = Sum.inl f)
    (W : ℝ) (hw : (len : ℝ) * (∑ r, normalizedLogNorm (den r)) ≤ W * Real.log 2) :
    let Z₀ := fun zr : Ξ × (α × β) => Matrix.of fun i j =>
      ∑ a ∈ s, c zr.1 zr.2 i j a * ζ^(phase zr.1 zr.2 i j a)
    let raw := letterBlocks P₀ full m J J₀ letter sign Z₀ w χ ζ Q
    let X := Subtype P₀ × ((RetainedBox full m J × (α × β → G)) × (α × β → JetIndex d J₀))
    ∃ D : Ideal (𝓞 K), D ≠ ⊥ ∧
      (∀ t j, |j| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊ →
        ∀ i k, IdealClears D (((digits t j).map raw).prod i k)) ∧
      (∀ t j, |j| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊ →
        ∀ (τ : K →+* ℂ) i k, ‖τ (((digits t j).map raw).prod i k)‖ ≤
          ((Fintype.card X : ℝ) * (∏ r, B r) + 1)^len) ∧
      normalizedLogNorm D ≤ W * Real.log 2 := by
  intro Z₀ raw X
  obtain ⟨size⟩ := u5SpectrumWordSize (Λ := Subtype P₀) (T := RetainedBox full m J)
    (m := n) (l := l) ζ (NeZero.pos N) hz s c phase den hne hc B hB hb x digits len hlen W hw
  have actual : WordSize (n := n) (l := l) x raw digits W
      (((Fintype.card X : ℝ) * (∏ r, B r) + 1)^len) := by
    refine ⟨size.J, size.hJ, size.length, size.size, size.hsize, size.hlen, ?_, ?_,
      size.hB, size.hJlog⟩
    · intro t j hj z hmem
      obtain ⟨f, hf⟩ := left t j hj z hmem
      unfold raw
      rw [letterBlocks_left P₀ full m J J₀ letter sign Z₀ w χ ζ Q z f hf]
      exact size.hden t j hj z hmem
    · intro t j hj z hmem
      obtain ⟨f, hf⟩ := left t j hj z hmem
      unfold raw
      rw [letterBlocks_left P₀ full m J J₀ letter sign Z₀ w χ ζ Q z f hf]
      exact size.hall t j hj z hmem
  exact actual.bounds
end Q484.Sampling
