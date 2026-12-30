import JMapBridgeU15MarkedPointAction
import JMapBridgeU15GeometricArrowComm

namespace Q484.CrystalFull
open Filter Q484.Crystal MvPolynomial IsLocalRing CategoryTheory
universe u v w
set_option maxHeartbeats 4800000

theorem fusionRec052Marked {R : Type*} [CommRing R] [IsLocalRing R]
    [DecidableEq (ResidueField R)]
    (D : WeierstrassCurve (ResidueField R)) [D.toAffine.IsElliptic]
    [Infinite D.toAffine.Point] (U : Bool × Bool → MvPolynomial Bool R)
    (b : AddMonoid.End D.toAffine.Point)
    (gb : represents D (MvPolynomial.map (residue R) ∘ U) b)
    {I : Type*} [Finite I] (marks : I → D.toAffine.Point)
    (σ : AddMonoid.End D.toAffine.Point) (inj : Function.Injective σ)
    (p n q : ℕ) [Fact p.Prime] [CharP (ResidueField R) p] (hq : q = p ^ n)
    (coords : ∀ z : D.toAffine.Point, z ≠ 0 → ∀ j,
      affineCoords D.toAffine (σ z) j = (affineCoords D.toAffine z j)^q)
    (fixed : ∀ t m, residue R ((U t).coeff m) = (residue R ((U t).coeff m))^q)
    {C : Type v} [Category.{w} C] {X : C} {L : Type u} [CommRing L]
    (β φ : X ⟶ X) (pts : (X ⟶ X) → (D.toAffine.Point →+ D.toAffine.Point))
    (hb : pts β = b) (hσ : pts φ = σ)
    (hβφ : pts (β ≫ φ) = (pts φ).comp (pts β))
    (hφβ : pts (φ ≫ β) = (pts β).comp (pts φ))
    (faithful : pts (β ≫ φ) = pts (φ ≫ β) → β ≫ φ = φ ≫ β)
    (F : Cᵒᵖ ⥤ ModuleCat.{u} L) (x : (L × L) ≃ₗ[L] F.obj (.op X))
    (Aα F₀ : Matrix (Fin 2) (Fin 2) L)
    (hα : arrowCrysMatrix F x x β = Aα) (h₀ : arrowCrysMatrix F x x φ = F₀) :
    let good := fun z : D.toAffine.Point => z ≠ 0 ∧ b z ≠ 0 ∧ ∀ j : Bool,
      MvPolynomial.eval (affineCoords D.toAffine z) (MvPolynomial.map (residue R) (U (true,j))) ≠ 0 ∧
      ∀ t : Bool → R, affineCoords D.toAffine z = residue R ∘ t →
        IsUnit (MvPolynomial.eval t (U (true,j)))
    let graph := fun z => onGraph D.toAffine
      (fun j => MvPolynomial.map (residue R) (U (false,j)))
      (fun j => MvPolynomial.map (residue R) (U (true,j))) z (b z)
    (∀ z, b (σ z) = σ (b z)) ∧
    (∃ y w : D.toAffine.Point, (good y ∧ graph y) ∧ (good w ∧ graph w) ∧
      (∀ i, good (marks i + w) ∧ graph (marks i + w)) ∧
      (∀ z, (good (z+y) ∧ graph (z+y)) ∨ (good (z+w) ∧ graph (z+w))) ∧
      (PrimeSpectrum.basicOpen (pdFx D.toAffine) : Set (PrimeSpectrum D.toAffine.CoordinateRing)) ∪
        (PrimeSpectrum.basicOpen (pdFy D.toAffine) : Set (PrimeSpectrum D.toAffine.CoordinateRing)) = Set.univ) ∧
    β ≫ φ = φ ≫ β ∧ Aα * F₀ = F₀ * Aα := by
  intro good graph
  subst q
  have dense : ∀ᶠ z in cofinite, graph z := gb
  have both : ∀ᶠ z in cofinite, graph (σ z) := inj.tendsto_cofinite.eventually dense
  have commute : ∀ᶠ z in cofinite, b (σ z) = σ (b z) := by
    filter_upwards [dense,both] with z hz hs
    have ne : σ (b z) ≠ 0 := fun h => (show b z ≠ 0 from hz.2.2.1) (inj (h.trans (map_zero σ).symm))
    apply affineCoords_inj D.toAffine hs.2.2.1 ne
    funext j
    rw [coords (b z) hz.2.2.1 j]
    have h₁ := (eq_div_iff (hz.2.1 j)).mp (hz.2.2.2 j)
    have h₂ := (eq_div_iff (hs.2.1 j)).mp (hs.2.2.2 j)
    have hd := isUnit_iff_ne_zero.mpr (hz.2.1 j)
    simp only [MvPolynomial.eval_map] at h₁ h₂ hd
    exact transport_power_kill_fraction_coeff (p := p) (r := n) (residue R)
      (affineCoords D.toAffine z) (affineCoords D.toAffine (σ z))
      (U (false,j)) (U (true,j)) (U (false,j)) (U (true,j))
      (fixed (false,j)) (fixed (true,j)) (coords z hz.1) _ _ h₁ h₂ hd
  have pointwise (z : D.toAffine.Point) : b (σ z) = σ (b z) := by
    have shift : Function.Injective (fun t : D.toAffine.Point => z + t) :=
      fun _ _ h => add_left_cancel h
    obtain ⟨t, ht, hzt⟩ := (commute.and (shift.tendsto_cofinite.eventually commute)).exists
    change b (σ (z + t)) = σ (b (z + t)) at hzt
    simp only [map_add,ht] at hzt
    exact add_right_cancel hzt
  have full : ∀ᶠ z in cofinite, good z ∧ graph z := by
    apply dense.mono
    intro z hz
    refine ⟨⟨hz.1,hz.2.2.1,fun j => ⟨hz.2.1 j,?_⟩⟩,hz⟩
    intro t ht
    have ne := hz.2.1 j
    change MvPolynomial.eval (affineCoords D.toAffine z)
      (MvPolynomial.map (residue R) (U (true,j))) ≠ 0 at ne
    rw [ht, MvPolynomial.eval_map, ← MvPolynomial.eval₂_comp] at ne
    exact (residue_ne_zero_iff_isUnit _).mp ne
  obtain ⟨y,hy⟩ := full.exists
  have translated (z : D.toAffine.Point) :
      ∀ᶠ w in cofinite, good (z+w) ∧ graph (z+w) :=
    (show Function.Injective (fun w : D.toAffine.Point => z+w) from
      fun _ _ h => add_left_cancel h).tendsto_cofinite.eventually full
  let bad := {z : D.toAffine.Point | ¬ (good (z+y) ∧ graph (z+y))}
  have fin : bad.Finite := by
    have h : ∀ᶠ z in cofinite, good (z+y) ∧ graph (z+y) :=
      (show Function.Injective (fun z : D.toAffine.Point => z+y) from
        fun _ _ h => add_right_cancel h).tendsto_cofinite.eventually full
    exact h
  letI : Fintype ↥bad := fin.fintype
  have allMarks : ∀ᶠ w in cofinite, ∀ i, good (marks i+w) ∧ graph (marks i+w) :=
    eventually_all.mpr fun i => translated (marks i)
  have allBad : ∀ᶠ w in cofinite, ∀ z : ↥bad, good (z.val+w) ∧ graph (z.val+w) :=
    eventually_all.mpr fun z => translated z.val
  obtain ⟨w,hw,hm,hbad⟩ := (full.and (allMarks.and allBad)).exists
  obtain ⟨_,_,_,_,_,_,opens⟩ := recovery052 D U b gb marks
  have cover : ∀ z, (good (z+y) ∧ graph (z+y)) ∨ (good (z+w) ∧ graph (z+w)) := by
    intro z
    by_cases h : good (z+y) ∧ graph (z+y)
    · exact Or.inl h
    · exact Or.inr (hbad ⟨z,h⟩)
  have marked : AddMonoidHom.comp b σ = AddMonoidHom.comp σ b :=
    AddMonoidHom.ext pointwise
  have geom : β ≫ φ = φ ≫ β := by
    apply faithful
    rw [hβφ,hφβ,hb,hσ,marked]
  refine ⟨pointwise,⟨y,w,hy,hw,hm,cover,opens⟩,geom,?_⟩
  rw [← hα,← h₀]
  exact u15GeometricArrowComm (P := D.toAffine.Point) β φ pts b σ
    hb hσ hβφ hφβ faithful marked F x

#print axioms fusionRec052Marked
end Q484.CrystalFull
