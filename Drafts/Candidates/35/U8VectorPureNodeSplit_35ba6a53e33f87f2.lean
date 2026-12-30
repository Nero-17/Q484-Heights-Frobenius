import Q484.Mixed.ReceivingLevel
import Q484.Local.DiscReceivingRows

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Readout Q484.Division Q484.Local Q484.Mixed
open scoped CategoryTheory.MonObj Classical Fin.CommRing
namespace Q484.Mixed
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
theorem u8VectorPureNodeSplit :
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Readout Q484.Division Q484.Local Q484.Mixed in
open scoped CategoryTheory.MonObj Classical Fin.CommRing in
∀ {K Ω L T : Type} [Field K] [Field Ω] [NontriviallyNormedField L]
    [CharZero L] [Algebra K Ω] [Algebra K L] [Algebra Ω L] [IsScalarTower K Ω L]
    [Algebra K ℂ] [Algebra Ω ℂ] [IsScalarTower K Ω ℂ]
    [CharZero Ω] [IsAlgClosed Ω] {n : ℕ} [Fintype T]
    {A : AbelianVariety K} (E : VectorExtension A) (hM : A.MilneFiniteFlat)
    (R : E.points × Additive (T → Kˣ)) (D : IntermediateField K Ω)
    (expE : (Fin n → ℂ) →+ fieldRows E.total ℂ) (onto : Function.Surjective expE)
    (ker : ∀ z, expE z = 0 ↔ ∀ i, ∃ a : ℤ, z i = a)
    {N : ℕ} [NeZero N] (Q : vectorPoints E T D) (hQ : N • Q = vectorMarked E T R)
    (label : (Fin n ⊕ T → ZMod N) →+ vectorPoints E T D)
    (hl : ∀ w, vectorEmbedding E T (towerPoints K Ω ℂ E.total) (algebraMap Ω ℂ)
      (vectorTower E T D Ω (label w)) = periodValue (complexProductExp expE) N w)
    (hi : Function.Injective label) (ho : ∀ y, N • y = 0 → ∃ w, label w = y)
    (pureLabel : (Fin n → ZMod N) →+ E.ambientPoints D)
    (hpure : ∀ a, (label a).1 = pureLabel (fun i => a (.inl i)))
    (z : vectorPoints E T L) (hz : N • z = vectorMarked E T R)
    (ep : (Fin n → L) → E.ambientPoints L) (v : Fin n → L)
    (hpow : ∀ j : ℕ, (j • z).1 = ep (((j : L) / (N : L)) • v))
    (σ : D →ₐ[K] L),
    ∃ b : Fin n ⊕ T → ZMod N,
      (∀ (j : ℕ) a, receivingVector E T σ (j • Q + label a) =
        j • z + receivingVector E T σ (label (a + j • b))) ∧
      ∀ x : FullGrid (Fin n) N, receivingPoints E σ (gridBlock Q.1 pureLabel x none) =
        receivingPoints E σ (gridBlock 0 pureLabel
          (discShear (fun i => b (.inl i)) x) none) +
        ep (((x.1.val : L) / (N : L)) • v) := by
  intro K Ω L T _ _ _ _ _ _ _ _ _ _ _ _ _ n _ A E hM R D expE onto ker N _ Q hQ label hl hi ho pureLabel hpure z hz ep v hpow σ
  obtain ⟨fin,avail,availμ⟩ := avail_components E T D label
    (avail_from_labels E D expE onto ker label hl)
  obtain ⟨b,_,shift,_⟩ := receiving_vector_rows E T Ω hM (NeZero.pos N) avail availμ σ
    R Q hQ label hi ho z hz
  refine ⟨b,fun j a => (shift j a).1,?_⟩
  intro x
  let a : Fin n ⊕ T → ZMod N := Sum.elim x.2.1 0
  have h := congrArg Prod.fst (shift x.1.val a).1
  change receivingPoints E σ (x.1.val • Q.1 + (label a).1) =
    (x.1.val • z).1 + receivingPoints E σ (label (a + x.1.val • b)).1 at h
  rw [hpure a, hpure (a + x.1.val • b), hpow, add_comm (ep _)] at h
  change receivingPoints E σ (x.1.val • Q.1 + pureLabel x.2.1) =
    receivingPoints E σ (x.1.val • (0 : E.ambientPoints D) +
      pureLabel (x.2.1 + x.1.val • (fun i => b (.inl i)))) + _
  rw [smul_zero, zero_add]
  exact h
end Q484.Mixed
