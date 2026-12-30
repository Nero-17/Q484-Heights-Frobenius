import Q484.Readout.FWTotal
import U10DReadRoundJoint

open CategoryTheory AlgebraicGeometry Filter Q484.Geometry Q484.PositiveSection Q484.Projection Matrix MvPolynomial Q484.Readout Q484.ChartPhysical Q484.Local Q484.Smooth
open scoped CategoryTheory.MonObj Classical
set_option maxHeartbeats 12000000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
theorem Q484.ChartPhysical.u10DReadFWRound :
open CategoryTheory AlgebraicGeometry Filter Q484.Geometry Q484.PositiveSection Q484.Projection Matrix MvPolynomial Q484.Readout Q484.ChartPhysical Q484.Local Q484.Smooth in
open scoped CategoryTheory.MonObj Classical in
∀ {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K}
    (E : VectorExtension A) {V I BIdx CIdx : Type} [Fintype I] [AddCommGroup V] [Module ℂ V]
    {n g D d : ℕ} {P Q : ℝ}
    (e : (Fin n → ℂ) ≃ₗ[ℂ] V) (exp : V →+ E.ambientPoints ℂ)
    (onto : Function.Surjective exp)
    (ker : ∀ z : Fin n → ℂ, exp (e z) = 0 ↔ ∀ i, ∃ a : ℤ, z i = a)
    (t : V ≃ₗ[ℂ] (Fin n → ℂ))
    (u : (Fin E.degree → ℂ) →ₗ[ℂ] (Fin n → ℂ))
    (hu : ∀ w, exp (e (u w)) = E.ambientKernel ℂ w)
    {U : A.variety.left.Opens} (hU : IsAffineOpen U) (δ : Γ(A.variety.left,U))
    (s : U.toScheme ⟶ E.total.left) (hs : s ≫ E.projection.left = U.ι),
    letI := sectionAlgebra (A := A.variety) U
    ∀ (hbase : hU.isoSpec.inv ≫ U.ι ≫ A.variety.hom =
      Spec.map (CommRingCat.ofHom (algebraMap K Γ(A.variety.left, U))))
    (coord : I → Γ(A.variety.left,U)) (p : BIdx → Γ(A.variety.left,U)) (w : CIdx → Γ(A.variety.left,U))
    (hb : BoundAt K coord p w δ D d P Q)
    (hfw : section19 g coord (fun m φ => character e exp m (E.chartLiftPoint hU hbase s hs φ)))
    (hg : growth19 coord (fun m φ => character e exp m (E.chartLiftPoint hU hbase s hs φ))),
    ∃ (c a₀ a₁ : ℕ) (C₀ C₁ : ℝ), 0 ≤ C₀ ∧ 0 ≤ C₁ ∧ ∀ᶠ b : ℕ in atTop,
    ∀ (R : ℕ → ℝ) (M : ℕ → ℕ), Tendsto R atTop atTop →
    Tendsto (fun j => (M j : ℝ) * (R j ^ b)⁻¹) atTop atTop →
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ j in atTop,
    ∀ {J Vars «ι» Y Λ F : Type} [Fintype J] [Fintype Vars] [Fintype «ι»]
      [Field F] [NumberField F] [Algebra F ℂ] (i : F), algebraMap F ℂ i = Complex.I →
    ∀ (index : J → ((BIdx ⊕ CIdx ⊕ Unit) ⊕ Fin E.degree) → (Vars ⊕ («ι» × Fin 3)))
      (m : Λ → J → Fin n → ℤ) (L : ℝ), 1 ≤ L → (∀ a h k, ‖(m a h k : ℂ)‖ ≤ L) →
    ∀ (H : Λ → J → (Fin n → ℂ) →ₗ[ℂ] ℂ), (∀ a h y, H a h (periodMatrix e t *ᵥ y) =
      2 * Real.pi * Complex.I * ∑ l, (m a h l : ℂ) * y l) →
    let eta := (R j ^ b)⁻¹
    let B₀ := C * (M j : ℝ)^g * Real.exp (C * L * (eta ^ c)⁻¹)
    let T := Real.exp (C₀ * L * (eta ^ a₀)⁻¹) + B₀ * eta⁻¹ * (1/2 : ℝ)^(M j)
    let r := fun a => ∑ h, ∑ k, ‖(H a h).comp ((e.trans t).toLinearMap.comp u) (Pi.single k 1)‖
    ∀ (z : Y → (Vars ⊕ («ι» × Fin 3)) → ℂ) (y : Y → J → (Over.mk (fieldSpecMap K ℂ) ⟶ E.total))
      (hy : ∀ x h, (y x h).left (⊥ : PrimeSpectrum ℂ) ∈ E.projection.left ⁻¹ᵁ A.variety.left.basicOpen δ)
      (W : ℝ), 1 ≤ W →
      (∀ x h l, z x (index h l) = ambientEval _ (y x h) (hy x h)
        (totalCoords E hU δ s hs (localizedFamily δ p w) l)) →
      (∀ x h, 4 * eta ≤ ‖frame coord (ambientEval U (y x h ≫ E.projection)
        (A.variety.left.basicOpen_le δ (hy x h)))‖) →
      (∀ x l, ‖z x l‖ ≤ W) → (∀ a, 8 * (r a * W) ≤ (M j : ℝ)) →
    let f := fun a x => ∏ h, character e exp (m a h) (Additive.ofMul (y x h))
    let err := fun a => (Fintype.card J : ℝ) * (B₀ * eta⁻¹) * T ^ Fintype.card J * Real.exp (r a * W) +
      2 * Real.exp (C₁ * L * (eta ^ a₁)⁻¹) ^ Fintype.card J
    ∀ (Z : Λ → MvPolynomial (Vars ⊕ («ι» × Fin 3)) ℂ) (bits deg : ℕ) (cap phase : ℝ),
      0 ≤ cap →
      (∀ a, Fintype.card J * (D + d * (M j + 1) + 1 + 1) + M j + M j * (Z a).totalDegree ≤ deg) →
      (∀ a, (P * (B₀ * (1 + eta⁻¹) * Q^(M j))) ^ Fintype.card J * Real.exp (r a) ≤ cap) →
      (∀ a v, (∀ l, ‖v l‖ = 1) → ‖eval v (Z a)‖ ≤ phase) →
      (∀ a x, 8 * ‖eval (z x) (Z a)‖ ≤ (M j : ℝ)) →
      (∀ a x, 2 / (2 : ℝ) ^ bits * (((deg : ℝ) + 1) ^ Fintype.card (Vars ⊕ («ι» × Fin 3)) * W ^ deg) +
        (err a * Real.exp ‖eval (z x) (Z a)‖ + 2 * ‖f a x‖) * (1/2:ℝ)^(M j) ≤ (1/2:ℝ)^(M j/2)) →
    let D := deg
    let B := cap
    let R := phase
    let M := M j
    ∃ q : Λ → MvPolynomial (Vars ⊕ («ι» × Fin 3)) F, (∀ w, (q w).totalDegree ≤ D ∧
      (∀ e, ∃ l n : ℤ, (2 : F) ^ bits * (q w).coeff e = (l : F) + (n : F) * i) ∧
      (∀ τ : F →+* ℂ, (∑ e ∈ (q w).support, ‖τ ((q w).coeff e)‖) ≤
        ((D : ℝ) + 1) ^ Fintype.card (Vars ⊕ («ι» × Fin 3)) * (B * Real.exp R + 2 / (2 : ℝ) ^ bits)) ∧
      ∀ y, ‖eval (z y) (MvPolynomial.map (algebraMap F ℂ) (q w)) -
        f w y * Complex.exp (eval (z y) (Z w))‖ ≤ (1/2:ℝ)^(M/2)) ∧
    (∀ (τ : F →+* ℂ) t, simplexMass (MvPolynomial.map τ (q t)) ≤
      ((D : ℝ) + 1) ^ Fintype.card (Vars ⊕ («ι» × Fin 3)) * (B * Real.exp R + 2 / (2 : ℝ) ^ bits)) ∧
    (∀ {E V : Type} [NormedField E] [CharZero E] [IsUltrametricDist E]
      [Fact (Nat.Prime 3)] [NormedAlgebra ℚ_[3] E] (φ : F →+* E)
      (e : (Vars ⊕ («ι» × Fin 3)) → V) (w : V → ℝ) (H : ℝ), 1 ≤ H →
      (∀ a, w (e a) ≤ H) → ∀ t, ChartBound (K := E) (X : V → MvPolynomial V E) w
        (MvPolynomial.map φ (MvPolynomial.rename e (q t))) ((2:ℝ)^bits * H^D)) ∧
    ∀ {L : Type} [Field L] [Algebra F L] (sz b H r H₁ : ℕ) (radius : ℝ),
      (sz : ℝ) ≤ (2:ℝ)^b → 1 ≤ radius → radius ≤ (2:ℝ)^r →
      ((D : ℝ) + 1) ^ Fintype.card (Vars ⊕ («ι» × Fin 3)) * (B * Real.exp R + 2 / (2 : ℝ) ^ bits) ≤ (2:ℝ)^H →
      D * Fintype.card («ι» × Fin 3) + (D * Fintype.card (Vars ⊕ («ι» × Fin 3)) + H + b * D) + r * D ≤ H₁ →
      ∀ (j : Vars → Fin sz) t (φ : L →ₐ[F] ℂ),
        let x := fun a => ((j a).val : ℤ)
        let p := threeGridManySpecializeN6 L x (q t)
        p.totalDegree ≤ D ∧ (∑ a ∈ p.support, ‖φ (p.coeff a)‖) * radius ^ D ≤ (2:ℝ)^H₁ := by
  intro K _ _ A E V I BIdx CIdx _ _ _ n g D d P Q e exp onto ker t u hu U hU δ s hs
  intro sec hbase coord p w hb hfw hg
  obtain ⟨c,a₀,a₁,C₀,C₁,hC₀,hC₁,hall⟩ :=
    fwTotal E e exp onto ker t u hu hU δ s hs hbase coord p w hb hfw hg
  refine ⟨c,a₀,a₁,C₀,C₁,hC₀,hC₁,?_⟩
  filter_upwards [hall] with b hgrid
  intro R M hR hM
  obtain ⟨C,hC,hj⟩ := hgrid R M hR hM
  refine ⟨C,hC,?_⟩
  filter_upwards [hj] with j hj'
  intro J Vars «ι» Y Λ F _ _ _ _ _ _ i hi index m L hL hm H hH eta B₀ T r
  intro z y hy W hW hz hframe hw hsize f err Z bits deg cap phase hcap hd htor hZ hval hbudget
  choose polys hdeg hpoly happ using fun a =>
    hj' (σ := Vars ⊕ («ι» × Fin 3)) index (m a) L hL (hm a) (H a) (hH a)
      z y hy W hz hframe (fun x h k => hw x (index h (.inr k))) (hsize a)
  exact u10DReadRoundJoint i hi polys Z (M j) bits deg
    (fun a => (Nat.add_le_add_right (hdeg a) _).trans (hd a))
    hcap hW (fun a v hv => (hpoly a v hv).trans (htor a)) hZ z f err
    (fun a x => ⟨hw x, happ a x, hval a x, hbudget a x⟩)
