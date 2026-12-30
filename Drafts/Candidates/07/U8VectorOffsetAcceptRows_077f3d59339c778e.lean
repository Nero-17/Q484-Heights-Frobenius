import U8ShearedSameSigmaRows
import Q484.Mixed.ReceivingVector
import Q484.Local.PlaceIndex

open CategoryTheory AlgebraicGeometry NumberField Finset IsDedekindDomain Q484.Readout Q484.Geometry Q484.Local Q484.Division Q484.Main Q484.Mixed Q484.Projection.ProjectiveChart
open scoped CategoryTheory.MonObj Classical NumberField Fin.CommRing
namespace Q484.Mixed
set_option maxHeartbeats 5000000
theorem u8VectorOffsetAcceptRows :
open CategoryTheory AlgebraicGeometry NumberField Finset IsDedekindDomain Q484.Readout Q484.Geometry Q484.Local Q484.Division Q484.Main Q484.Mixed Q484.Projection.ProjectiveChart in
open scoped CategoryTheory.MonObj Classical NumberField Fin.CommRing in
∀ {K I L : Type} [Field K] [NumberField K]
    [NontriviallyNormedField L] [CharZero L] [Algebra K L] [IsAlgClosed L]
    {A : AbelianVariety K} (E : VectorExtension A) [Fintype I]
    (f : A.variety.left ⟶ space I K) [IsClosedImmersion f]
    (fw : geometricIntersectionInput K L)
    (i : I) (hn : Nonempty (f ⁻¹ᵁ U K i)) (g : ℕ) (hg : 0 < g)
    (hdim : Module.finrank K (lieSpace A.variety A.origin) = g),
    ∃ c : ℕ, ∀ {n N : ℕ} [NeZero N] (_ : n = 2*g)
      {p : ℕ} [Fact p.Prime] [NormedAlgebra ℚ_[p] L] (_ : ¬ p ∣ N)
      {F : Type} [Field F] [NumberField F] [Algebra K F]
      {ρ : Type} [Fintype ρ] {base : fieldSource K ⟶ E.total}
      (C : RegularChart E.total base ρ) (Q : E.ambientPoints F)
      (label : (Fin n → ZMod N) →+ E.ambientPoints F) (_ : Function.Injective label)
      (R : E.points) (_ : N • Q = restrictPoints E.total (fieldPointArrow K F) R)
      (z : E.ambientPoints L) (_ : N • z = restrictPoints E.total (fieldPointArrow K L) R)
      (ep : (Fin n → L) → E.ambientPoints L) (v : Fin n → L) (B : ℝ),
      (∀ j : ℕ, j • z = ep (((j : L) / (N : L)) • v)) →
      (∀ Y : E.ambientPoints L, N • Y = 0 →
        inChart ((projectAmbient E L Y).toMul.left ≫ f) i →
        ∀ t : L, ‖t‖ ≤ 1 → rowBound E C.U C.coord B (Y + ep (t • v))) →
      ∀ {T : Type} (Qv : vectorPoints E T F) (zv : vectorPoints E T L)
        (labels : (Fin n ⊕ T → ZMod N) →+ vectorPoints E T F),
      Qv.1 = Q → zv.1 = z →
      (∀ a, (labels a).1 = label (fun i => a (.inl i))) →
      ∀ (place : Ideal (𝓞 K)) [place.IsMaximal] [place.LiesOver (Ideal.span {(p : ℤ)})]
        (σ : ↥(primesOverFinset place (𝓞 F)) → (F →ₐ[K] L))
        (offset : ↥(primesOverFinset place (𝓞 F)) → Fin n ⊕ T → ZMod N),
      (∀ u (j : ℕ) a, receivingVector E T (σ u) (j • Qv + labels a) =
        j • zv + receivingVector E T (σ u) (labels (a + j • offset u))) →
      let b := fun u (i : Fin n) => offset u (.inl i)
      ∃ accept₁ : ↥(primesOverFinset place (𝓞 F)) → FullGrid (Fin n) N → Prop,
        (∀ u, receivingPoints E (σ u) Q - z = receivingPoints E (σ u) (label (b u))) ∧
        (∀ q : ℕ, (n+1)*(2*c)*q ≤ N^2 → ∀ u (x : FullGrid (Fin n) N),
          (univ.filter fun a : Option (Fin n) → Fin n → ZMod N =>
            ¬ accept₁ u (x + gridTorsionEmbed (Fin n) N a)).card * q ≤
            Fintype.card (Option (Fin n) → Fin n → ZMod N)) ∧
        (∀ u y, accept₁ u y → ∀ j, rowBound E C.U C.coord B
          (receivingPoints E (σ u) (gridBlock 0 label y j))) ∧
        ∀ u x, accept₁ u (discShear (b u) x) → ∀ j, rowBound E C.U C.coord B
          (receivingPoints E (σ u) (gridBlock Q label x j)) := by
  intro K I L _ _ _ _ _ _ A E _ f _ fw i hn g hg hdim
  obtain ⟨c,rows⟩ := u8ShearedSameSigmaRows E f fw i hn g hg hdim
  refine ⟨c,?_⟩
  intro n N inst hd p prime normL hp F _ _ _ ρ _ base C Q label hi R hQ z hz ep v B hpow bound
  intro T Qv zv labels hQv hzv hpure place _ _ σ offset shift b
  have splitAt (u : ↥(primesOverFinset place (𝓞 F))) :
      receivingPoints E (σ u) Q - z = receivingPoints E (σ u) (label (b u)) := by
    have h := shift u 1 0
    rw [map_zero, add_zero, one_smul, one_smul, one_smul, zero_add] at h
    have he := congrArg Prod.fst h
    change receivingPoints E (σ u) Qv.1 =
      zv.1 + receivingPoints E (σ u) (labels (offset u)).1 at he
    rw [hQv, hzv, hpure, add_comm z] at he
    exact sub_eq_iff_eq_add.mpr he
  have result (u : ↥(primesOverFinset place (𝓞 F))) :=
    rows hd hp C Q label hi R hQ z hz ep v B hpow bound (σ u) (b u) (splitAt u)
  let fail := fun (u : ↥(primesOverFinset place (𝓞 F))) (j : ℕ) =>
    Finset.univ.filter fun a : Fin n → ZMod N =>
      ¬ inChart ((receivingTranslate E label (σ u)
        (j • (receivingPoints E (σ u) Q - z)) a).toMul.left ≫ f) i
  let ok := fun u (x : FullGrid (Fin n) N) =>
    ∀ j, gridLabel x j ∉ fail u 0 ∪ fail u x.1.val
  refine ⟨fun u y => ok u ((discShear (b u)).symm y), splitAt, ?_, ?_, ?_⟩
  · intro q hq u x
    refine le_trans ?_ ((result u).2.1 q hq x)
    apply Nat.mul_le_mul_right
    apply Finset.card_le_card
    intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ] at ha ⊢
    exact ha
  · intro u y hy
    exact (result u).2.2.2.1 y hy
  · intro u x hx
    exact (result u).2.2.2.2 x (((result u).2.2.1 x).mp hx)
end Q484.Mixed
