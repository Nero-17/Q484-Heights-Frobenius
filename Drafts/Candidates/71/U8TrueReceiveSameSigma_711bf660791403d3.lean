import Q484.Local.ReceivingAcceptance
import Q484.Local.ReceivingLabels
import Q484.Main.SelectedRows
import Q484.Main.ReceivingKeep
import Q484.Local.DiscReceivingRows
import Q484.Local.PlaceIndex

open CategoryTheory AlgebraicGeometry NumberField Finset IsDedekindDomain Q484.Readout Q484.Geometry Q484.Local Q484.Division Q484.Main Q484.Projection.ProjectiveChart
open scoped CategoryTheory.MonObj Classical NumberField Fin.CommRing
namespace Q484.Mixed
set_option maxHeartbeats 6000000
set_option backward.isDefEq.respectTransparency false
theorem u8TrueReceiveSameSigma :
open CategoryTheory AlgebraicGeometry NumberField Finset IsDedekindDomain Q484.Readout Q484.Geometry Q484.Local Q484.Division Q484.Main Q484.Projection.ProjectiveChart in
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
      (place : Ideal (𝓞 K)) [place.IsMaximal] [place.LiesOver (Ideal.span {(p : ℤ)})]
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
      let places := receivingPlaces F place
      let Kv := fun w : ↥places => receiveField F p place ((receivingIndex F place).symm w)
      let embed := fun w : ↥places => algebraMap F (Kv w)
      ∀ (φ : ∀ w, Kv w →+* L), (∀ w x, ‖φ w x‖ = ‖x‖) →
      (∀ w a, φ w (embed w (algebraMap K F a)) = algebraMap K L a) →
      ∃ (σ : ↥(primesOverFinset place (𝓞 F)) → (F →ₐ[K] L))
        (accept₁ : ↥(primesOverFinset place (𝓞 F)) → FullGrid (Fin n) N → Prop),
        (∀ (w : ↥places) a, σ ((receivingIndex F place).symm w) a = φ w (embed w a)) ∧
        (∀ u a, ‖σ u a‖ = ‖algebraMap F (receiveField F p place u) a‖) ∧
        (∀ q : ℕ, (n+1)*(2*c)*q ≤ N^2 → ∀ u (x : FullGrid (Fin n) N),
          (univ.filter fun a : Option (Fin n) → Fin n → ZMod N =>
            ¬ accept₁ u (x + gridTorsionEmbed (Fin n) N a)).card * q ≤
              Fintype.card (Option (Fin n) → Fin n → ZMod N)) ∧
        (∀ u y, accept₁ u y → ∀ j, rowBound E C.U C.coord B
          (receivingPoints E (σ u) (gridBlock 0 label y j))) ∧
        ∀ u x, accept₁ u (discShear (0 : Fin n → ZMod N) x) → ∀ j,
          rowBound E C.U C.coord B (receivingPoints E (σ u) (gridBlock Q label x j)) := by
  intro K I L _ _ _ _ _ _ A E _ f _ fw i hn g hg hdim
  obtain ⟨c,card⟩ := receivingLabels fw A f i hn g hg hdim
  refine ⟨c,?_⟩
  intro n N inst hd p prime normL hp F _ _ _ place _ _ ρ _ base C Q label hi R hQ z hz
  intro ep v B hpow bound places Kv embed φ isom hbase
  let σ : ↥places → F →ₐ[K] L := fun w =>
    { (φ w).comp (embed w) with commutes' := hbase w }
  let tors := fun (w : ↥places) (j : ℕ) => j • (receivingPoints E (σ w) Q - z)
  have ht (w : ↥places) (j : ℕ) : N • tors w j = 0 := by
    unfold tors
    rw [smul_comm,smul_sub,← map_nsmul,hQ,hz]
    change j • (restrictPoints E.total (receivingArrow (σ w))
      (restrictPoints E.total (fieldPointArrow K F) R) - _) = 0
    rw [restrict_base,sub_self,smul_zero]
  let fail := fun (w : ↥places) (j : ℕ) => univ.filter fun a =>
    ¬ inChart ((receivingTranslate E label (σ w) (tors w j) a).toMul.left ≫ f) i
  have hfail (w : ↥places) (j : ℕ) : (fail w j).card ≤ c*N^(2*(g-1)) :=
    by
    refine le_trans ?_ (card N E label (σ w) (tors w j) hi (by rw [← map_nsmul,ht,map_zero]))
    apply card_le_card
    intro x hx
    simp only [fail,Finset.mem_filter,Finset.mem_univ] at hx ⊢
    exact hx
  let bad := fun w (j : Fin N) => fail w 0 ∪ fail w j.val
  have hbad (w : ↥places) (j : Fin N) :
      (bad w j).card * N^2 ≤ 2*c * Nat.card (Fin n → ZMod N) := by
    apply discarded_fraction hg hd
    rw [two_mul]
    exact (card_union_le _ _).trans (Nat.add_le_add (hfail w 0) (hfail w j.val))
  let ok := fun (w : ↥places) (x : FullGrid (Fin n) N) =>
    ∀ j, gridLabel x j ∉ bad w x.1
  have row (w : ↥places) (j : ℕ) (a : Fin n → ZMod N) (ha : a ∉ fail w j) :
      rowBound E C.U C.coord B (receivingPoints E (σ w) (j • Q + label a)) := by
    have hc : inChart ((receivingTranslate E label (σ w) (tors w j) a).toMul.left ≫ f) i := by
      by_contra h
      exact ha (mem_filter.mpr ⟨mem_univ _,h⟩)
    have hn : ‖(N : L)‖ = 1 := by
      rw [← map_natCast (algebraMap ℚ_[p] L) N,norm_algebraMap']
      exact Padic.norm_natCast_eq_one_iff.mpr ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr hp)
    have hu : ‖(j : L) / (N : L)‖ ≤ 1 := by
      rw [norm_div,hn,div_one]
      exact (local_norm p L).2.2.2 j
    have hy := bound (tors w j + receivingPoints E (σ w) (label a))
      (by rw [smul_add,ht,← map_nsmul,kummer_label_torsion,map_zero,add_zero]) hc _ hu
    rw [← hpow] at hy
    have he : tors w j + receivingPoints E (σ w) (label a) + j • z =
        receivingPoints E (σ w) (j • Q + label a) := by
      unfold tors
      rw [map_add,map_nsmul,smul_sub]
      abel
    rwa [he] at hy
  have grid (w : ↥places) (s : Bool) (x : FullGrid (Fin n) N) (hx : ok w x) :
      ∀ j, rowBound E C.U C.coord B
        (receivingPoints E (σ w) (gridBlock (if s then 0 else Q) label x j)) := by
    rintro (_ | j)
    · have h := hx none
      cases s
      · exact row w x.1.val x.2.1 (fun h' => h (mem_union_right _ h'))
      · simpa [gridBlock] using row w 0 x.2.1 (fun h' => h (mem_union_left _ h'))
    · simpa [gridBlock] using row w 0 (x.2.2 j) (fun h' => hx (some j) (mem_union_left _ h'))
  let e := receivingIndex F place
  refine ⟨fun u => σ (e u), fun u => ok (e u), ?_, ?_, ?_, ?_, ?_⟩
  · intro w a
    change σ (e (e.symm w)) a = φ w (embed w a)
    rw [e.apply_symm_apply] <;> rfl
  · intro u a
    obtain ⟨w, rfl⟩ := e.symm.surjective u
    change ‖σ (e (e.symm w)) a‖ = ‖embed w a‖
    rw [e.apply_symm_apply]
    exact isom w (embed w a)
  · intro q hq u x
    refine le_trans ?_ (translationFiber (bad (e u)) (2*c) q (hbad (e u)) hq x)
    apply Nat.mul_le_mul_right
    apply card_le_card
    intro a ha
    simp only [Finset.mem_filter,Finset.mem_univ] at ha ⊢
    exact ha
  · intro u y hy
    exact grid (e u) true y hy
  · intro u x hx
    have hzero : discShear (0 : Fin n → ZMod N) x = x := by
      cases x
      simp [discShear]
    rw [hzero] at hx
    exact grid (e u) false x hx
end Q484.Mixed
