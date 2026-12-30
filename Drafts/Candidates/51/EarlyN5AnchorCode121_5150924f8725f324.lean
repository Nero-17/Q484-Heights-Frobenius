import EarlyN5CanonicalBox117

namespace Q484.Compression.BoxInputs
open Q484.Smooth Q484.Tensor Q484.Readout
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem earlyN5AnchorCode121 {σ : Type} [Fintype σ] [DecidableEq σ] {n₀ : ℕ}
    {Ξ X D κ W : Type} {k m J d₀ N : ℕ} {full : Finset σ} {q : Fin n₀ → ℕ}
    [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
    [Fintype κ] [DecidableEq κ] [Fintype W] [DecidableEq W] [NeZero N]
    [∀ i, NeZero (N * q i)] (u : Q484.Compression.BoxInputs Ξ X D κ W k m J d₀ N full q)
    {E Register Shift : Type} {s : ℕ} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    (box : Submodule ℂ E)
    (basis : Module.Basis (((Q484.Compression.RetainedBox full m J × (↥full → u.Λ)) × W) × (Fin k → Fin N)) ℂ box)
    (coupling : Bool → Bool → Ξ)
    (F : Bool → Fin s → Register × Shift →
      Matrix (W × (Fin k → Fin N)) (W × (Fin k → Fin N)) ℂ)
    (same : ∀ b j i a, F b j a = F b i a)
    (image : ∀ b j a, Sum.inl (F b j a) ∈ Set.range u.letter) :
    letI := u.finΛ
    letI := u.decΛ
    ∃ code : Bool → (Bool ⊕ (Register × Shift)) → Ξ,
      (∀ b a, code b (.inl a) = coupling b a) ∧
      (∀ b j a, u.letter (code b (.inr a)) = .inl (F b j a)) ∧
      ∀ b j a i t, LinearMap.toMatrix basis basis
        (Matrix.toLin basis basis (u.R * u.data.1 (code b (.inr a)) * u.C)) i t =
        if i.1.1 = t.1.1 then F b j a (i.1.2,i.2) (t.1.2,t.2) else 0 := by
  letI := u.finΛ
  letI := u.decΛ
  have pick : ∀ b a, ∃ l, ∀ j, u.letter l = .inl (F b j a) := by
    intro b a
    by_cases h : 0 < s
    · obtain ⟨l, hl⟩ := image b ⟨0,h⟩ a
      exact ⟨l, fun j => hl.trans (congrArg Sum.inl (same b ⟨0,h⟩ j a))⟩
    · exact ⟨coupling b false, fun j => (h (Nat.zero_lt_of_lt j.isLt)).elim⟩
  choose label hl using pick
  let code := fun b => Sum.elim (coupling b) (label b)
  refine ⟨code, fun _ _ => rfl, fun b j a => hl b a j, ?_⟩
  intro b j a i t
  have hcoord := (earlyN5CanonicalBox117 u box basis code).1 b (.inr a)
  change LinearMap.toMatrix basis basis
    (Matrix.toLin basis basis (u.R * u.data.1 (code b (.inr a)) * u.C)) =
    u.R * u.data.1 (code b (.inr a)) * u.C at hcoord
  rw [hcoord]
  let l := code b (.inr a)
  have he : u.letter l = .inl (F b j a) := hl b a j
  change (u.R * u.U₀ l * u.C) i t = _
  have hu := u.U₀_eq l
  dsimp only at hu
  rw [hu, ← Matrix.mul_assoc u.R, ← Matrix.mul_assoc u.R, u.hrc,
    Matrix.one_mul, Matrix.mul_assoc, u.hrc, Matrix.mul_one, he] <;> rfl

end Q484.Compression.BoxInputs
