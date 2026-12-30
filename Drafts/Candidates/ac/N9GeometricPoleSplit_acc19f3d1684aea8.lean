import Q484.Local.ZeroGridLabel
import Q484.Mixed.UniformChart
import Q484.MixedFull.MarkGrid
import Q484.Local.DiscReceivingRows
import Q484.Local.ProjectiveDivisor
import Q484.Projection.VeroneseForms
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Division Q484.Readout Q484.Main Q484.Local Q484.Mixed Q484.Projection.ProjectiveChart
open scoped CategoryTheory.MonObj Classical
namespace Q484.Local
set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 5000000 in
theorem n9GeometricPoleSplit : open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Division Q484.Readout Q484.Main Q484.Local Q484.Mixed Q484.Projection.ProjectiveChart in
open scoped CategoryTheory.MonObj Classical in
∀ {K : Type} [Field K] {A : AbelianVariety K} (E : VectorExtension A)
    {m : ℕ} (f : A.variety.left ⟶ space (Q484.Projection.Veronese.Coord (Fin m)) K)
    [IsClosedImmersion f] (hn : Nonempty (f ⁻¹ᵁ U K none)),
    ∃ (D : Over (Spec (.of K))) (j : D ⟶ A.variety),
      EffectiveCartierImmersion j.left ∧
      Set.range j.left = (↑(f ⁻¹ᵁ U K none) : Set A.variety.left)ᶜ ∧
      ∀ {F L : Type} [Field F] [Algebra K F] [NormedField L] [Algebra K L]
    {n N : ℕ} [NeZero N]
    (label : (Fin n → ZMod N) →+ fieldRows E.total F)
    (σ : F →ₐ[K] L) (b : Fin n → ZMod N) (x : FullGrid (Fin n) N),
    let y := markGrid b x
    let bad := fun u : Fin n → ZMod N =>
      (projectAmbient E F (label u)).toMul.left (⊥ : PrimeSpectrum F) ∈ Set.range j.left
    let pole := fun z : FullGrid (Fin n) N => bad z.2.1 ∨ ∃ j, bad (z.2.2 j)
    y = discShear b x ∧
    (pole y ↔ bad (x.2.1 + x.1.val • b) ∨ ∃ j, bad (x.2.2 j)) ∧
    (∀ j : Option (Fin n), N • gridBlock 0 label y j = 0) ∧
    (¬pole y ↔ ∀ j : Option (Fin n),
      inChart ((projectAmbient E L (receivingPoints E σ (gridBlock 0 label y j))).toMul.left ≫ f) none) ∧
    ∀ {base : fieldSource K ⟶ E.total} {J : Type} [Fintype J] (C : RegularChart E.total base J),
      E.projection.left ⁻¹ᵁ (f ⁻¹ᵁ U K none) ≤ C.U → ¬pole y → chartKeep C 0 label y := by
  intro K field A E m f closed hn
  obtain ⟨D,j,hc,cut,_⟩ := projectiveDivisor A f none hn
  letI : IsClosedImmersion j.left := hc.1
  have hr := hyperplane_range f none j.left cut
  refine ⟨D,j,hc,hr,?_⟩
  intro F L fieldF algF normL algL n N nz label σ b x y bad pole
  have zeroChart : ∀ k : Option (Fin n), ¬bad (zeroGridLabel y k) ↔
      ((projectAmbient E F (gridBlock 0 label y k)).toMul.left ≫ f)
        (⊥ : PrimeSpectrum F) ∈ U K none := by
    intro k
    rw [gridBlockZero]
    dsimp only [bad]
    rw [hr, Set.mem_compl_iff, not_not]
    rfl
  have allCols : ¬pole y ↔ ∀ k : Option (Fin n), ¬bad (zeroGridLabel y k) := by
    constructor
    · intro h k
      cases k with
      | none => exact fun hb => h (Or.inl hb)
      | some l => exact fun hb => h (Or.inr ⟨l,hb⟩)
    · intro h hp
      rcases hp with hp | ⟨l,hp⟩
      · exact h none hp
      · exact h (some l) hp
  refine ⟨?_, ?_, gridBlockZeroKilled label y, ?_, ?_⟩
  · exact markGrid_apply b x
  · dsimp only [y]
    rw [markGrid_apply]
    rfl
  · rw [allCols]
    exact forall_congr' fun k => (zeroChart k).trans
      (receiving_chart_iff E f none σ (gridBlock 0 label y k)).symm
  · intro base J fj C incl hy k
    apply incl
    exact (zeroChart k).mp (allCols.mp hy k)

end Q484.Local
