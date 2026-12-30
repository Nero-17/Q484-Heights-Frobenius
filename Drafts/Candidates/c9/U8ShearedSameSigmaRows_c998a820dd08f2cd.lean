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
theorem u8ShearedSameSigmaRows :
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
      ∀ (σ : F →ₐ[K] L) (b : Fin n → ZMod N),
      receivingPoints E σ Q - z = receivingPoints E σ (label b) →
      let fail := fun j : ℕ => Finset.univ.filter fun a : Fin n → ZMod N =>
        ¬ inChart ((receivingTranslate E label σ (j • (receivingPoints E σ Q - z)) a).toMul.left ≫ f) i
      let bad := fun j : Fin N => fail 0 ∪ fail j.val
      let ok := fun x : FullGrid (Fin n) N => ∀ j, gridLabel x j ∉ bad x.1
      let accept := fun y => ok ((discShear b).symm y)
      (∀ j, (bad j).card * N^2 ≤ 2*c * Nat.card (Fin n → ZMod N)) ∧
      (∀ q : ℕ, (n+1)*(2*c)*q ≤ N^2 → ∀ y,
        (univ.filter fun a : Option (Fin n) → Fin n → ZMod N =>
          ¬ accept (y + gridTorsionEmbed (Fin n) N a)).card * q ≤
          Fintype.card (Option (Fin n) → Fin n → ZMod N)) ∧
      (∀ x, accept (discShear b x) ↔ ok x) ∧
      (∀ y, accept y → ∀ j, rowBound E C.U C.coord B
        (receivingPoints E σ (gridBlock 0 label y j))) ∧
      ∀ x, ok x → ∀ j, rowBound E C.U C.coord B
        (receivingPoints E σ (gridBlock Q label x j)) := by
  intro K I L _ _ _ _ _ _ A E _ f _ fw i hn g hg hdim
  obtain ⟨c,card⟩ := receivingLabels fw A f i hn g hg hdim
  refine ⟨c,?_⟩
  intro n N inst hd p prime normL hp F _ _ _ ρ _ base C Q label hi R hQ z hz ep v B hpow bound
  intro σ b hsplit fail bad ok accept
  let tors := fun j : ℕ => j • (receivingPoints E σ Q - z)
  have ht (j : ℕ) : N • tors j = 0 := by
    unfold tors
    rw [hsplit, smul_comm, ← map_nsmul, kummer_label_torsion, map_zero, smul_zero]
  have hfail (j : ℕ) : (fail j).card ≤ c*N^(2*(g-1)) := by
    refine le_trans ?_ (card N E label σ (tors j) hi (by rw [← map_nsmul,ht,map_zero]))
    apply card_le_card
    intro x hx
    simp only [fail,Finset.mem_filter,Finset.mem_univ] at hx ⊢
    exact hx
  have hbad (j : Fin N) : (bad j).card * N^2 ≤ 2*c * Nat.card (Fin n → ZMod N) := by
    apply discarded_fraction hg hd
    rw [two_mul]
    exact (card_union_le _ _).trans (Nat.add_le_add (hfail 0) (hfail j.val))
  have row (j : ℕ) (a : Fin n → ZMod N) (ha : a ∉ fail j) :
      rowBound E C.U C.coord B (receivingPoints E σ (j • Q + label a)) ∧
      rowBound E C.U C.coord B (receivingPoints E σ (label (a + j • b))) := by
    have hc : inChart ((receivingTranslate E label σ (tors j) a).toMul.left ≫ f) i := by
      by_contra h
      exact ha (mem_filter.mpr ⟨mem_univ _,h⟩)
    have hn : ‖(N : L)‖ = 1 := by
      rw [← map_natCast (algebraMap ℚ_[p] L) N,norm_algebraMap']
      exact Padic.norm_natCast_eq_one_iff.mpr ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr hp)
    have hu (k : ℕ) : ‖(k : L) / (N : L)‖ ≤ 1 := by
      rw [norm_div,hn,div_one]
      exact (local_norm p L).2.2.2 k
    have hy (k : ℕ) := bound (tors j + receivingPoints E σ (label a))
      (by rw [smul_add,ht,← map_nsmul,kummer_label_torsion,map_zero,add_zero]) hc _ (hu k)
    constructor
    · have h := hy j
      rw [← hpow] at h
      have he : tors j + receivingPoints E σ (label a) + j • z =
          receivingPoints E σ (j • Q + label a) := by
        unfold tors
        rw [map_add,map_nsmul,smul_sub]
        abel
      rwa [he] at h
    · have h := hy 0
      rw [← hpow, zero_smul, add_zero] at h
      have he : tors j + receivingPoints E σ (label a) = receivingPoints E σ (label (a + j • b)) := by
        unfold tors
        rw [hsplit, map_add label, map_add, map_nsmul label, map_nsmul, add_comm]
      rwa [he] at h
  refine ⟨hbad,?_,?_,?_,?_⟩
  · intro q hq y
    refine le_trans ?_ (translationFiber bad (2*c) q hbad hq ((discShear b).symm y))
    apply Nat.mul_le_mul_right
    apply card_le_card
    intro a ha
    simp only [mem_filter,mem_univ,accept,discShear_translate] at ha ⊢
    exact ha
  · intro x
    simp only [accept,Equiv.symm_apply_apply]
  · intro y
    obtain ⟨x,rfl⟩ := (discShear b).surjective y
    intro hx
    change ok ((discShear b).symm (discShear b x)) at hx
    rw [Equiv.symm_apply_apply] at hx
    rintro (_ | j)
    · simpa [gridBlock,discShear] using (row x.1.val x.2.1 (fun h => hx none (mem_union_right _ h))).2
    · simpa [gridBlock,discShear] using (row 0 (x.2.2 j) (fun h => hx (some j) (mem_union_left _ h))).1
  · intro x hx
    rintro (_ | j)
    · exact (row x.1.val x.2.1 (fun h => hx none (mem_union_right _ h))).1
    · simpa [gridBlock] using (row 0 (x.2.2 j) (fun h => hx (some j) (mem_union_left _ h))).1
end Q484.Mixed
