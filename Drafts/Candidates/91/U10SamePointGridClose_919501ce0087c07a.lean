import U10SamePointUniformSample
import Q484.OneEquation.GridInteger
import Q484.CompareFull.WeightedGrid

namespace Q484.Mixed
set_option maxHeartbeats 8000000
open Q484.Local Q484.Smooth Q484.Tensor Q484.Scales Q484.MovingCompare Filter
open Q484.OneEquation Q484.CompareFull Q484.Readout
open scoped Classical NumberField Matrix

theorem u10SamePointGridClose :
open Q484 Q484.Local Q484.Tensor Q484.MovingCompare Q484.Mixed Q484.Scales Q484.Smooth Filter in
open scoped NumberField Classical in
∀ (vcount : ℕ) (M : ℕ → ℕ) (htop : Tendsto M atTop atTop) (gridPower : ℕ)
  (b₀ z : ℝ) (hz : b₀ + 5 ≤ z),
  ∀ᶠ n in atTop,
  let m := M n
  let radius := smoothR m
  ∀ {K L F Vars P I R W : Type} {k d : ℕ} [Field K] [NumberField K] [Algebra K ℂ] [Field L] [NumberField L] [Algebra K L] [IsScalarTower ℚ K L]
    [NormedField F] [Algebra K F] [Fintype Vars] [DecidableEq Vars]
    (hcard : Fintype.card Vars = vcount) (places : Finset P) (Kv : ↥places → Type) [∀ v, NormedField (Kv v)]
    (embed : ∀ v, L →+* Kv v) (point : ∀ v, Vars → Kv v)
    (Γp : Vars → F) (τ : ↥places → L →ₐ[K] F) (lift : ∀ v, Kv v →+* F)
    (tensor : (Fin k → Fin d) → MvPolynomial Vars K) (h₀ : (Fin k → Fin d) → K)
    (poly : P → R → W → Matrix I I (MvPolynomial Vars L))
    (left : R → W → Matrix I I L) (degree : ℕ) (scale : ℝ),
    0 ≤ scale → (degree : ℝ) ≤ scale * radius^b₀ →
    (∀ v, Isometry (lift v)) →
    (∀ v x, lift v (embed v x) = τ v x) →
    (∀ v, lift v ∘ point v = Γp) →
    (∀ j, MvPolynomial.eval₂Hom (algebraMap K F) Γp (tensor j) = algebraMap K F (h₀ j)) →
    (∀ v r w x y, ‖τ v (left r w x y) - MvPolynomial.eval₂Hom (τ v).toRingHom Γp
      (poly v.val r w x y)‖ ≤ (2:ℝ)^(-30*scale)) →
    (∀ v ∈ places, ∃ D : Ideal (NumberField.RingOfIntegers L), D ≠ ⊥ ∧
      normalizedLogNorm D ≤ scale*radius^b₀*Real.log 2 ∧
      ∀ r w x y d, IdealClears D ((poly v r w x y).coeff d)) →
    (∀ v ∈ places, ∀ r w x y, (poly v r w x y).totalDegree ≤ degree) →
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
      ∀ (sz : ℕ) (grid : Vars → Fin sz → ℤ), (∀ a j, (grid a j).natAbs ≤ m^gridPower) →
      ∀ i : Vars → Fin sz,
      let left₁ := fun r w => (poly v r w).map (MvPolynomial.eval (fun a => (grid a (i a) : L)))
      (∀ r w x y, IdealClears D (left₁ r w x y)) ∧
      (∀ r w (ψ : L →+* ℂ) x y, ‖ψ (left₁ r w x y)‖ ≤ (2:ℝ)^(scale*radius^(z-1))) ∧
      ∀ (matrix : Matrix (Fin d) (Fin d) (MvPolynomial Vars K))
        (tangent : Matrix (Fin d) (Fin d) ℂ)
        (deg : ℕ) (t : ℝ) (S : AddSubgroup ((Fin k → Fin d) → ZMod (m^k))),
        GridTest k matrix (algebraMap K ℂ) tangent tensor m deg gridPower t S →
        ∀ (g : (Matrix (Fin d) (Fin d) (ZMod (m^k)))ˣ) (φ : L →ₐ[ℚ] ℂ),
        (∃ ψ : L →ₐ[K] ℂ, ψ.restrictScalars ℚ = φ) →
        let x := fun a => grid a (i a)
        let U := fun _ : Fin k => (tangent * matrix.map
          (MvPolynomial.eval₂Hom (algebraMap K ℂ) (fun j => (x j : ℂ))))ᵀ
        Close (Q484.Tensor.relabelGroup g S) (deg:ℝ) (1/2)
          ((2:ℝ)^(-(((m:ℝ)*(deg:ℝ)^(2*exponent d k))*smoothR m^t)))
          (weightedSampleDirection φ tensor x U) := by
  intro vcount M htop gridPower b₀ z hz
  filter_upwards [u10SamePointUniformSample vcount M htop gridPower b₀ z hz] with n hall
  intro m radius K L F Vars P I R W k d _ _ _ _ _ _ _ _ _ _ _ hcard places Kv _ embed point Γp τ lift
    tensor h₀ poly left degree scale hscale hdegree hi hl hp ht he hpoly hd arch
  obtain ⟨htrue, herr, sample⟩ := hall hcard places Kv embed point Γp τ lift tensor h₀ poly left
    degree scale hscale hdegree hi hl hp ht he hpoly hd arch
  refine ⟨htrue, herr, ?_⟩
  intro v hv
  obtain ⟨D, hD, cost, values⟩ := sample v hv
  refine ⟨D, hD, cost, ?_⟩
  intro sz grid hgrid i left₁
  obtain ⟨clears, bounds⟩ := values sz grid hgrid i
  refine ⟨clears, bounds, ?_⟩
  intro matrix tangent deg t S test g φ hφ x U
  obtain ⟨ψ,rfl⟩ := hφ
  have heq : ∀ y : K, ψ.restrictScalars ℚ (algebraMap K L y) = algebraMap K ℂ y :=
    fun y => ψ.commutes y
  simp only [weightedSampleDirection, heq]
  exact test.integer g x (fun a => hgrid a (i a))

#print axioms u10SamePointGridClose
end Q484.Mixed
