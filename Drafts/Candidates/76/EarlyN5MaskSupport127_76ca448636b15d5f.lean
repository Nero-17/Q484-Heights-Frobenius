import EarlyN5PassiveMask121
import Q484.Compression.AssembleBox
namespace Q484.Compression.BoxInputs
open Q484.Smooth Q484.Tensor Q484.Readout
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem earlyN5MaskSupport127 {σ : Type} [Fintype σ] [DecidableEq σ] {n₀ : ℕ}
    {Ξ X D κ Q W Λ F : Type} {k m J d₀ N : ℕ} {full : Finset σ} {q : Fin n₀ → ℕ}
    [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
    [Fintype κ] [DecidableEq κ] [Fintype W] [DecidableEq W] [NeZero N]
    [Fintype Q] [DecidableEq Q] [∀ i, NeZero (N * q i)]
    (u : BoxInputs Ξ X D κ (Q × W) k m J d₀ N full q)
    (lab : Λ ≃ (↥full → u.Λ) × Q)
    (fr₀ : W × (Fin k → Fin N) ≃ F) (fr : W × (Fin k → Fin N) ≃ F)
    (l : Bool → Ξ) (mask : Bool → Finset (Fin k))
    (hl : ∀ b, u.letter (l b) = Sum.inr (mask b))
    (rows : ∀ (frames : Ξ → W × (Fin k → Fin N) ≃ F),
    letI := u.finΛ
    letI := u.decΛ
    let v := fun w a (t : ↥full → u.Λ) => atomPhase full (gridLabelA full u.v₀) (gridLabelB full u.B₀)
      (u.Δ w a) (u.proper w a) (u.scalar w a (fun j => (u.e (t j)).1)) t
    ∀ l mask, u.letter l = Sum.inr mask →
    let π := (globalPassiveCol lab fr₀ (RetainedBox full m J)).trans
      (globalPassiveCol lab (frames l) (RetainedBox full m J)).symm
    let ρ := fr₀.trans (frames l).symm
    (u.R * u.U₀ l * u.C).submatrix π π =
      boxAlphabet N (fun s i => spectatorAction (Q × W) (labelAction full m J)
        (fun w => ∑ a, (u.x l s (ρ (w.2,i)).2 (w.1,(ρ (w.2,i)).1) a : ℂ) •
          v (w.1,(ρ (w.2,i)).1) a)) (.inr mask)) :
    letI := u.finΛ
    letI := u.decΛ
    let v := fun w a (t : ↥full → u.Λ) => atomPhase full (gridLabelA full u.v₀) (gridLabelB full u.B₀)
      (u.Δ w a) (u.proper w a) (u.scalar w a (fun j => (u.e (t j)).1)) t
    let π := (globalPassiveCol lab fr₀ (RetainedBox full m J)).trans
      (globalPassiveCol lab fr (RetainedBox full m J)).symm
    let ρ := fr₀.trans fr.symm
    let B := fun b => boxAlphabet N (fun s i => spectatorAction (Q × W) (labelAction full m J)
        (fun w => ∑ a, (u.x (l b) s (ρ (w.2,i)).2 (w.1,(ρ (w.2,i)).1) a : ℂ) •
          v (w.1,(ρ (w.2,i)).1) a)) (.inr (mask b))
    let A := u.R * (u.data.1 (l false) - u.data.1 (l true)) * u.C
    A.submatrix π π = B false - B true ∧
      (Finset.univ.filter (fun y => A.col y ≠ 0)).card =
      (Finset.univ.filter (fun y => (B false - B true).col y ≠ 0)).card := by
  letI := u.finΛ
  letI := u.decΛ
  intro v π ρ B A
  have eqn (b : Bool) : (u.R * u.data.1 (l b) * u.C).submatrix π π = B b :=
    rows (fun _ => fr) (l b) (mask b) (hl b)
  have he : A.submatrix π π = B false - B true := by
    unfold A
    rw [Matrix.mul_sub, Matrix.sub_mul, ← eqn false, ← eqn true]
    rfl
  refine ⟨he, ?_⟩
  rw [← he]
  symm
  apply Finset.card_bij (fun y _ => π y)
  · intro y hy
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    intro h
    apply (Finset.mem_filter.mp hy).2
    funext j
    exact congrFun h (π j)
  · intro i _ j _ hij
    exact π.injective hij
  · intro y hy
    refine ⟨π.symm y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, π.apply_symm_apply _⟩
    intro h
    apply (Finset.mem_filter.mp hy).2
    funext j
    have ht : A (π (π.symm j)) (π (π.symm y)) = 0 := congrFun h (π.symm j)
    simpa only [Equiv.apply_symm_apply] using ht
end Q484.Compression.BoxInputs
