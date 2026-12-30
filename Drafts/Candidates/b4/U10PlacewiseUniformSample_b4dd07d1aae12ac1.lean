import Q484.MixedFull.RealReceiveSample
import Q484.CompareFull.ReceivePoint

namespace Q484.Mixed
open Q484.Local Q484.Smooth Q484.Tensor Q484.Scales Q484.MovingCompare Filter
open scoped Classical NumberField
set_option maxHeartbeats 6000000
set_option maxRecDepth 4096

theorem u10PlacewiseUniformSample (uniform : (
open Q484 Q484.Local Q484.Tensor Q484.MovingCompare Q484.Mixed Q484.Scales Q484.Smooth Filter in
open scoped NumberField Classical in
∀ (vcount : ℕ) (M : ℕ → ℕ) (htop : Tendsto M atTop atTop) (gridPower : ℕ)
  (b₀ z : ℝ) (hz : b₀ + 5 ≤ z),
  ∀ᶠ n in atTop,
  let m := M n
  let radius := smoothR m
  ∀ {K L F Vars P J I R W : Type} [Field K] [Field L] [NumberField L] [Algebra K L]
    [NormedField F] [Algebra K F] [Fintype Vars] [DecidableEq Vars]
    (hcard : Fintype.card Vars = vcount) (places : Finset P) (Kv : ↥places → Type) [∀ v, NormedField (Kv v)]
    (embed : ∀ v, L →+* Kv v) (point : ∀ v, Vars → Kv v)
    (Γp : Vars → F) (τ : ↥places → L →ₐ[K] F) (lift : ∀ v, Kv v →+* F)
    (tensor : J → MvPolynomial Vars K) (h₀ : J → K)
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
      ∀ r w (ψ : L →+* ℂ) x y, ‖ψ (left₁ r w x y)‖ ≤ (2:ℝ)^(scale*radius^(z-1)))) :
∀ (vcount : ℕ) (M : ℕ → ℕ) (htop : Tendsto M atTop atTop) (gridPower : ℕ)
  (b₀ z : ℝ) (hz : b₀ + 5 ≤ z),
  ∀ᶠ n in atTop,
  let m := M n
  let radius := smoothR m
  ∀ {K L E Vars P J I R W : Type} [Field K] [Field L] [NumberField L] [Algebra K L]
    [Field E] [Fintype Vars] [DecidableEq Vars]
    (hcard : Fintype.card Vars = vcount) (places : Finset P) (Kv : ↥places → Type) [∀ v, NormedField (Kv v)]
    (embed : ∀ v, L →+* Kv v) (ι : K →+* E) (Γ : Vars → E)
    (ρ : ∀ v, E →+* Kv v)
    (hcompat : ∀ v x, ρ v (ι x) = embed v (algebraMap K L x))
    (tensor : J → MvPolynomial Vars K) (h₀ : J → K)
    (poly : P → R → W → Matrix I I (MvPolynomial Vars L))
    (left : R → W → Matrix I I L) (degree : ℕ) (scale : ℝ),
    0 ≤ scale → (degree : ℝ) ≤ scale * radius^b₀ →
    (∀ j, MvPolynomial.eval₂Hom ι Γ (tensor j) = ι (h₀ j)) →
    (∀ v r w x y, ‖embed v (left r w x y) -
      MvPolynomial.eval (fun a => ρ v (Γ a)) (MvPolynomial.map (embed v) (poly v.val r w x y))‖ ≤
        (2:ℝ)^(-30*scale)) →
    (∀ v ∈ places, ∃ D : Ideal (NumberField.RingOfIntegers L), D ≠ ⊥ ∧
      normalizedLogNorm D ≤ scale*radius^b₀*Real.log 2 ∧
      ∀ r w x y d, IdealClears D ((poly v r w x y).coeff d)) →
    (∀ v ∈ places, ∀ r w x y, (poly v r w x y).totalDegree ≤ degree) →
    (∀ v ∈ places, ∀ (ψ : L →+* ℂ) r w x y d,
      ‖ψ ((poly v r w x y).coeff d)‖ ≤ (2:ℝ)^(scale*radius^b₀)) →
    (∀ v j, MvPolynomial.eval (fun a => ρ v (Γ a))
      (MvPolynomial.map (embed v) (MvPolynomial.map (algebraMap K L) (tensor j))) =
        embed v (algebraMap K L (h₀ j))) ∧
    (∀ v r w x y, ‖embed v (left r w x y) -
      MvPolynomial.eval (fun a => ρ v (Γ a)) (MvPolynomial.map (embed v) (poly v.val r w x y))‖ ≤
        (2:ℝ)^(-30*scale)) ∧
    ∀ v ∈ places, ∃ D : Ideal (NumberField.RingOfIntegers L), D ≠ ⊥ ∧
      normalizedLogNorm D ≤ scale*radius^(z-1)*Real.log 2 ∧
      ∀ (sz : ℕ) (grid : Vars → Fin sz → ℤ), (∀ a j, (grid a j).natAbs ≤ m^gridPower) →
      ∀ i : Vars → Fin sz,
      let left₁ := fun r w => (poly v r w).map (MvPolynomial.eval (fun a => (grid a (i a) : L)))
      (∀ r w x y, IdealClears D (left₁ r w x y)) ∧
      ∀ r w (ψ : L →+* ℂ) x y, ‖ψ (left₁ r w x y)‖ ≤ (2:ℝ)^(scale*radius^(z-1)) := by
  intro vcount M htop gridPower b₀ z hz
  filter_upwards [uniform vcount M htop gridPower b₀ z hz] with n step
  intro m radius K L E Vars P J I R W _ _ _ _ _ _ _ hcard places Kv _ embed ι Γ ρ hcompat
    tensor h₀ poly left degree scale hscale hdegree hΓ he hpoly hd arch
  have ht := Q484.CompareFull.receivePointEval₂ ι Γ h₀ tensor hΓ embed ρ hcompat
  refine ⟨ht, he, ?_⟩
  intro v hv
  let w : ↥places := ⟨v,hv⟩
  letI : Algebra K (Kv w) := ((embed w).comp (algebraMap K L)).toAlgebra
  let τ : L →ₐ[K] Kv w := { toRingHom := embed w, commutes' := fun _ => rfl }
  let pt : Vars → Kv w := fun a => ρ w (Γ a)
  have hpt (j : J) :
      MvPolynomial.eval₂Hom (algebraMap K (Kv w)) pt (tensor j) =
        algebraMap K (Kv w) (h₀ j) := by
    have h := ht w j
    rw [MvPolynomial.map_map, MvPolynomial.eval_map] at h
    exact h
  have herr (r : R) (u : W) (x y : I) :
      ‖τ (left r u x y) - MvPolynomial.eval₂Hom τ.toRingHom pt (poly v r u x y)‖ ≤
        (2:ℝ)^(-30*scale) := by
    have h := he w r u x y
    rw [MvPolynomial.eval_map] at h
    exact h
  have localStep := step (K := K) (L := L) (F := Kv w) (Vars := Vars)
    hcard ({()} : Finset Unit) (fun _ => Kv w) (fun _ => embed w) (fun _ => pt)
    pt (fun _ => τ) (fun _ => RingHom.id (Kv w)) tensor h₀ (fun _ => poly v) left degree scale
    hscale hdegree (fun _ => isometry_id) (fun _ _ => rfl) (fun _ => rfl) hpt
    (fun _ => herr) (fun _ _ => hpoly v hv) (fun _ _ => hd v hv) (fun _ _ => arch v hv)
  exact localStep.2.2 () (Finset.mem_singleton_self ())

end Q484.Mixed
