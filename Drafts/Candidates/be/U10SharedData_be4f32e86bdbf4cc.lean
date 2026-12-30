import Q484.MixedFull.Character
import Q484.MixedFull.CharacterFrequency
import Q484.MixedSlots.ThreeGridRepresentatives
import Q484.MixedSlots.ThreeGridFixed
import Q484.General.PolynomialH
import Q484.Local.PlaceIndex

namespace Q484.OneEquation
open Matrix Q484.Mixed
open scoped Classical NumberField

theorem u10SharedData :
  (∀ {L : Type} [Field L] {N : ℕ} [NeZero N] (k d : ℕ) (β : Type) (τ : L →+* ℂ) (ζ : L), τ ζ = ZMod.stdAddChar (1 : ZMod N) → ζ ^ N = 1 → let G := Multiplicative (Fin d → ZMod N); ∀ χ : Fin k × β → G → G →* Lˣ, (∀ r a y, (χ r a y : L) = ζ ^ (dotProduct (Q484.Mixed.divisionQ r a) y.toAdd).val) → (∀ r s a y, χ r a y = χ s a y) ∧ ∃ χ₀ : G → G →* Lˣ, Function.Injective χ₀ ∧ (∀ a b, χ₀ (a*b) = χ₀ a * χ₀ b) ∧ (∀ a y, (χ₀ a y : L) = ζ ^ (dotProduct a.toAdd y.toAdd).val) ∧ ∀ r, χ r = χ₀) →
(∀ {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [Algebra K ℂ] [FiniteDimensional K L] (reps : Finset (L →ₐ[ℚ] ℂ)) (complete : ∀ ρ, ρ ∈ reps ↔ ∃ ψ : L →ₐ[K] ℂ, ψ.restrictScalars ℚ = ρ) (σ₀ : L →ₐ[ℚ] ℂ) (hσ : σ₀ ∈ reps) (R : ↥reps → ↥reps → Prop) (rel : ∀ ρ τ : ↥reps, R ρ τ), reps = Finset.univ.image (fun ψ : L →ₐ[K] ℂ => ψ.restrictScalars ℚ) ∧ ∃! e : (L →ₐ[K] ℂ) ≃ ↥reps, (∀ ψ, (e ψ).val = ψ.restrictScalars ℚ) ∧ (∀ ρ : ↥reps, (e.symm ρ).restrictScalars ℚ = ρ.val) ∧ (∀ ψ : L →ₐ[K] ℂ, ψ.restrictScalars ℚ = σ₀ ↔ ψ = e.symm ⟨σ₀,hσ⟩) ∧ (∀ ψ : L →ₐ[K] ℂ, R ⟨σ₀,hσ⟩ (e ψ) ∧ R (e ψ) ⟨σ₀,hσ⟩)) →
(∀ {K L F Vars V J : Type} [Field K] [Field L] [Algebra K L] [NormedField F] [Algebra K F]
  (Kv : V → Type) [∀ v, NormedField (Kv v)]
  (embed : ∀ v, L →+* Kv v) (point : ∀ v, Vars → Kv v)
  (Γp : Vars → F) (τ : V → L →ₐ[K] F) (lift : ∀ v, Kv v →+* F)
  (tensor : J → MvPolynomial Vars K) (h₀ : J → K),
  (∀ v, Isometry (lift v)) →
  (∀ v z, lift v (embed v z) = τ v z) →
  (∀ v, lift v ∘ point v = Γp) →
  (∀ j, MvPolynomial.eval₂Hom (algebraMap K F) Γp (tensor j) = algebraMap K F (h₀ j)) →
  (∀ v j, MvPolynomial.eval (point v)
    (MvPolynomial.map (embed v) (MvPolynomial.map (algebraMap K L) (tensor j))) =
    embed v (algebraMap K L (h₀ j))) ∧
  (∀ v (z : L) (P : MvPolynomial Vars L),
    ‖embed v z - MvPolynomial.eval (point v) (MvPolynomial.map (embed v) P)‖ =
    ‖τ v z - MvPolynomial.eval₂Hom (τ v).toRingHom Γp P‖)) →
∀ {K L F Vars V : Type} [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [Algebra K ℂ] [FiniteDimensional K L] [NormedField F] [Algebra K F]
  (m k d : ℕ) [NeZero (m ^ k)] (β : Type)
  (reps : Finset (L →ₐ[ℚ] ℂ)) (complete : ∀ ρ, ρ ∈ reps ↔ ∃ ψ : L →ₐ[K] ℂ, ψ.restrictScalars ℚ = ρ)
  (σ₀ : L →ₐ[ℚ] ℂ) (hσ : σ₀ ∈ reps) (R : ↥reps → ↥reps → Prop) (rel : ∀ ρ τ : ↥reps, R ρ τ)
  (ζ : L) (hζ : σ₀ ζ = ZMod.stdAddChar (1 : ZMod (m ^ k))) (hr : ζ ^ (m ^ k) = 1),
  let G := Multiplicative (Fin d → ZMod (m ^ k))
  let q : Fin k × β → G → Fin d → ZMod (m ^ k) := Q484.Mixed.divisionQ
  ∀ (χ : Fin k × β → G → G →* Lˣ)
    (hc : ∀ r x y, (χ r x y : L) = ζ ^ (dotProduct (q r x) y.toAdd).val)
    (matrix : Matrix (Fin d) (Fin d) (MvPolynomial Vars K)) (e : Fin d → K)
    (f : MvPolynomial Vars K) (a : Vars → K) (Γp : Vars → F)
    (hdet : (matrix.map (MvPolynomial.eval₂Hom (algebraMap K F) Γp)).det = 1)
    (zero : MvPolynomial.eval₂Hom (algebraMap K F) Γp f = 0)
    (Kv : V → Type) [∀ v, NormedField (Kv v)] (embed : ∀ v, L →+* Kv v)
    (point : ∀ v, Vars → Kv v) (τ : V → L →ₐ[K] F) (lift : ∀ v, Kv v →+* F)
    (iso : ∀ v, Isometry (lift v)) (he : ∀ v z, lift v (embed v z) = τ v z)
    (hp : ∀ v, lift v ∘ point v = Γp),
    let tensor := Q484.General.polynomialH k matrix e f a
    let h₀ := Q484.Readout.pureCoordinates k e
    ∃ (idx : (L →ₐ[K] ℂ) ≃ ↥reps) (χ₀ : G → G →* Lˣ),
      (∀ ψ, (idx ψ).val = ψ.restrictScalars ℚ) ∧
      (∀ ψ : L →ₐ[K] ℂ, ψ.restrictScalars ℚ = σ₀ ↔ ψ = idx.symm ⟨σ₀,hσ⟩) ∧
      Function.Injective χ₀ ∧ (∀ x y, χ₀ (x*y) = χ₀ x * χ₀ y) ∧
      (∀ r, χ r = χ₀) ∧
      (∀ ψ : L →ₐ[K] ℂ, R ⟨σ₀,hσ⟩ (idx ψ) ∧ R (idx ψ) ⟨σ₀,hσ⟩ ∧
        (∀ r x y, (idx ψ).val (χ r x y : L) = ψ ζ ^ (dotProduct (q r x) y.toAdd).val) ∧
        (∀ x : Vars → ℂ, matrix.map (MvPolynomial.eval₂Hom ((idx ψ).val.toRingHom.comp (algebraMap K L)) x) =
          matrix.map (MvPolynomial.eval₂Hom (algebraMap K ℂ) x)) ∧
        (∀ (x : Vars → ℂ) j, MvPolynomial.eval₂Hom (idx ψ).val.toRingHom x
          (MvPolynomial.map (algebraMap K L) (tensor j)) = MvPolynomial.eval₂Hom (algebraMap K ℂ) x (tensor j))) ∧
      (∀ v j, MvPolynomial.eval (point v) (MvPolynomial.map (embed v)
        (MvPolynomial.map (algebraMap K L) (tensor j))) = embed v (algebraMap K L (h₀ j))) ∧
      (∀ v (z : L) (P : MvPolynomial Vars L),
        ‖embed v z - MvPolynomial.eval (point v) (MvPolynomial.map (embed v) P)‖ =
        ‖τ v z - MvPolynomial.eval₂Hom (τ v).toRingHom Γp P‖) := by
  intro hz hψ ht K L F Vars V _ _ _ _ _ _ _ _ _ m k d _ β reps complete σ₀ hσ R rel ζ hζ hr
  intro G q χ hc matrix e f a Γp hdet zero Kv _ embed point τ lift iso he hp tensor h₀
  obtain ⟨_, χ₀, hinj, hmul, hval, hrow⟩ :=
    hz (N := m ^ k) k d β σ₀.toRingHom ζ hζ hr χ hc
  obtain ⟨_, idx, ⟨hidx, _, hbase, hrel⟩, _⟩ :=
    hψ (K := K) (L := L) reps complete σ₀ hσ R rel
  have htrue : ∀ j, MvPolynomial.eval₂Hom (algebraMap K F) Γp (tensor j) =
      algebraMap K F (h₀ j) := by
    intro j
    have hj := congrFun (Q484.General.polynomialH_true k matrix e f a
      (algebraMap K F) Γp hdet zero) j
    exact hj.trans (by simp only [h₀, Q484.Readout.pureCoordinates, Function.comp_apply, map_prod])
  obtain ⟨hpoint, hnorm⟩ := ht Kv embed point Γp τ lift tensor h₀ iso he hp htrue
  refine ⟨idx, χ₀, hidx, hbase, hinj, hmul, hrow, ?_, hpoint, hnorm⟩
  intro ψ
  have hcomp : (idx ψ).val.toRingHom.comp (algebraMap K L) = algebraMap K ℂ := by
    rw [hidx ψ]
    exact RingHom.ext (fun z => ψ.commutes z)
  refine ⟨(hrel ψ).1, (hrel ψ).2, ?_, ?_, ?_⟩
  · intro r x y
    rw [hrow r, hval x y, hidx ψ, map_pow]
    rfl
  · intro x
    rw [hcomp]
  · intro x j
    rw [MvPolynomial.eval₂Hom_map_hom, hcomp]

end Q484.OneEquation
