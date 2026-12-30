import Q484Recovery104ImageBasis
import Q484Recovery104AdjointStation
import Q484Recovery104ImageProjection

namespace Q484.Tensor
open scoped NumberField
set_option maxHeartbeats 3000000

theorem recovery104ImageRound {F Z I W U : Type} [Field F] [NumberField F]
    [Fintype I] [DecidableEq I]
    (σ : F →+* ℂ) (ii : F) (hi : σ ii = Complex.I)
    (bits : ℕ) (s : Z → Finset W) (w : Z → W → ℂ)
    (correction : Z → Matrix I I ℂ)
    (bound : ℝ) (hc : ∀ z x y, ‖correction z x y‖ ≤ bound) :
    ∃ basis : ∀ z, Module.Basis (Fin (correction z).rank) ℂ
        (LinearMap.range (correction z).mulVecLin),
      (∀ z, Orthonormal ℂ (fun j =>
        (WithLp.toLp 2 ((basis z j).val) : EuclideanSpace ℂ I))) ∧
      let L := fun z => Matrix.of (fun x j => (basis z j).val x)
      let R := fun z => (L z).conjTranspose * correction z
      let D := Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 F)}
      let e := 2 / (2 : ℝ)^bits
      (∀ z, L z * R z = correction z) ∧
      ∃ (v : Z → W → F) (A : ∀ z, Matrix I (Fin (correction z).rank) F)
        (B : ∀ z, Matrix (Fin (correction z).rank) I F),
      (∀ z k, k ∈ s z → Q484.Smooth.IdealClears D (v z k)) ∧
      (∀ z i j, Q484.Smooth.IdealClears D (A z i j)) ∧
      (∀ z i j, Q484.Smooth.IdealClears D (B z i j)) ∧
      (∀ z k, ‖w z k - σ (v z k)‖ ≤ e) ∧
      (∀ z i j, ‖L z i j - σ (A z i j)‖ ≤ e) ∧
      (∀ z i j, ‖R z i j - σ (B z i j)‖ ≤ e) ∧
      (∀ z (τ : F →+* ℂ), ((A z * B z).map τ).rank ≤ (correction z).rank) ∧
      (∀ z (letters : W → List U) (T : U → Matrix I I F) (E : W → Matrix I I F) i j,
        ‖Q484.Tensor.weightedWords (s z) (w z) (correction z) letters
          (fun u => (T u).map σ) (fun k => (E k).map σ) i j -
          σ (Q484.Tensor.weightedWords (s z) (v z) (A z * B z) letters T E i j)‖ ≤
          Fintype.card (Fin (correction z).rank) * (1 * e + e * ((Fintype.card I : ℝ) * bound + e)) +
          ∑ k ∈ s z, e * ‖(((letters k).map (fun u => (T u).map σ)).prod *
            (E k).map σ) i j‖) := by
  classical
  obtain ⟨basis, orth⟩ := recovery104ImageBasis correction
  refine ⟨basis, orth, ?_⟩
  intro L R D e
  have recover (z : Z) : L z * R z = correction z :=
    recovery104ImageProjection (Z := Unit) (fun _ => correction z)
      (fun _ => basis z) (fun _ => orth z) ()
  choose v A B h using fun z : Z =>
    recovery104AdjointStation (Z := Unit) (U := U) σ ii hi bits
      (fun _ => s z) (fun _ => w z) (fun _ => correction z)
      (fun _ => basis z) (fun _ => orth z) bound (fun _ => hc z)
  refine ⟨recover, (fun z => v z ()), (fun z => A z ()), (fun z => B z ()),
    (fun z => (h z).1 ()), (fun z => (h z).2.1 ()), (fun z => (h z).2.2.1 ()),
    (fun z => (h z).2.2.2.1 ()), (fun z => (h z).2.2.2.2.1 ()),
    (fun z => (h z).2.2.2.2.2.1 ()), (fun z => (h z).2.2.2.2.2.2.1 ()), ?_⟩
  intro z letters T E i j
  have hw := (h z).2.2.2.2.2.2.2 () letters T E i j
  exact (congrArg (fun M : Matrix I I ℂ =>
    ‖weightedWords (s z) (w z) M letters (fun u => (T u).map σ) (fun k => (E k).map σ) i j -
      σ (weightedWords (s z) (v z ()) (A z () * B z ()) letters T E i j)‖)
        (recover z)).symm.le.trans hw

end Q484.Tensor
