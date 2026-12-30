import U10SamePointUniformSample
import Q484.Scales.Absorption

namespace Q484.Mixed
open Q484.Local Q484.Smooth Q484.Tensor Q484.Scales Q484.MovingCompare Filter
open scoped Classical NumberField
set_option maxHeartbeats 5000000

theorem u10SamePointActualWindow (vcount : ℕ) {M aux : ℕ → ℕ}
    (paper : PaperScale M aux) (d k : ℕ) (cGrid b₀ z : ℝ) (hz : b₀ + 5 ≤ z) :
  ∀ᶠ n in atTop,
  let m := M n
  let radius := smoothR m
  let scale := precision (exponent d k) m (aux n)
  let sz := ⌊scale * radius^cGrid⌋₊ + 1
  Function.Injective (fun j : Fin sz => (j.val : ℤ)) ∧
  (∀ j : Fin sz, (j.val : ℤ).natAbs ≤ m^2) ∧
  ∀ {K L F Vars P J I R W : Type} [Field K] [Field L] [NumberField L] [Algebra K L]
    [NormedField F] [Algebra K F] [Fintype Vars] [DecidableEq Vars]
    (hcard : Fintype.card Vars = vcount) (places : Finset P) (Kv : ↥places → Type) [∀ v, NormedField (Kv v)]
    (embed : ∀ v, L →+* Kv v) (point : ∀ v, Vars → Kv v)
    (Γp : Vars → F) (τ : ↥places → L →ₐ[K] F) (lift : ∀ v, Kv v →+* F)
    (tensor : J → MvPolynomial Vars K) (h₀ : J → K)
    (poly : P → R → W → Matrix I I (MvPolynomial Vars L))
    (left : R → W → Matrix I I L),
    (∀ v, Isometry (lift v)) →
    (∀ v x, lift v (embed v x) = τ v x) →
    (∀ v, lift v ∘ point v = Γp) →
    (∀ j, MvPolynomial.eval₂Hom (algebraMap K F) Γp (tensor j) = algebraMap K F (h₀ j)) →
    (∀ v r w x y, ‖τ v (left r w x y) - MvPolynomial.eval₂Hom (τ v).toRingHom Γp
      (poly v.val r w x y)‖ ≤ (2:ℝ)^(-30*scale)) →
    (∀ v ∈ places, ∃ D : Ideal (NumberField.RingOfIntegers L), D ≠ ⊥ ∧
      normalizedLogNorm D ≤ scale*radius^b₀*Real.log 2 ∧
      ∀ r w x y d, IdealClears D ((poly v r w x y).coeff d)) →
    (∀ v ∈ places, ∀ r w x y, ((poly v r w x y).totalDegree : ℝ) ≤ scale * radius^b₀) →
    (∀ v ∈ places, ∀ (ψ : L →+* ℂ) r w x y d,
      ‖ψ ((poly v r w x y).coeff d)‖ ≤ (2:ℝ)^(scale*radius^b₀)) →
    (∀ v j, MvPolynomial.eval (point v)
      (MvPolynomial.map (embed v) (MvPolynomial.map (algebraMap K L) (tensor j))) =
        embed v (algebraMap K L (h₀ j))) ∧
    (∀ v r w x y, ‖embed v (left r w x y) -
      MvPolynomial.eval (point v) (MvPolynomial.map (embed v) (poly v.val r w x y))‖ ≤
        (2:ℝ)^(-30*scale)) ∧
    ∀ v ∈ places, ∃ D : Ideal (NumberField.RingOfIntegers L), D ≠ ⊥ ∧
      normalizedLogNorm D ≤ scale*radius^(z-1)*Real.log 2 ∧
      let grid := fun (_ : Vars) (j : Fin sz) => (j.val : ℤ)
      ∀ i : Vars → Fin sz,
      let left₁ := fun r w => (poly v r w).map (MvPolynomial.eval (fun a => (grid a (i a) : L)))
      (∀ r w x y, IdealClears D (left₁ r w x y)) ∧
      ∀ r w (ψ : L →+* ℂ) x y, ‖ψ (left₁ r w x y)‖ ≤ (2:ℝ)^(scale*radius^(z-1)) := by
  filter_upwards [u10SamePointUniformSample vcount M paper.m_top 2 b₀ z hz,
    paper.precision_square (exponent d k) cGrid] with n useSample hs
  intro m radius scale sz
  have hg (j : Fin sz) : (j.val : ℤ).natAbs ≤ m^2 := by
    change j.val ≤ m^2
    refine (Nat.le_of_lt_succ j.isLt).trans ?_
    exact Nat.floor_le_of_le (by push_cast; exact hs)
  refine ⟨fun _ _ h => Fin.ext (Int.natCast_inj.mp h), hg, ?_⟩
  intro K L F Vars P J I R W _ _ _ _ _ _ _ _ hcard places Kv _ embed point Γp τ lift
    tensor h₀ poly left hi hl hp ht he hpoly hd arch
  have hscale : 0 ≤ scale := by unfold scale precision; positivity
  have hd₁ : (⌊scale * radius^b₀⌋₊ : ℝ) ≤ scale * radius^b₀ :=
    Nat.floor_le (mul_nonneg hscale (Real.rpow_nonneg (smoothR_pos m).le _))
  obtain ⟨htrue, herr, samples⟩ := useSample hcard places Kv embed point Γp τ lift tensor h₀
    poly left ⌊scale * radius^b₀⌋₊ scale hscale hd₁ hi hl hp ht he hpoly
    (fun v hv r w x y => Nat.le_floor (hd v hv r w x y)) arch
  refine ⟨htrue, herr, ?_⟩
  intro v hv
  obtain ⟨D, hD, hcost, hsamples⟩ := samples v hv
  exact ⟨D, hD, hcost, hsamples sz (fun _ j => (j.val : ℤ)) (fun _ => hg)⟩

end Q484.Mixed
