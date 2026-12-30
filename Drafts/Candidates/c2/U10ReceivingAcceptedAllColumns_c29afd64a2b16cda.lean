import Q484.Local.DiscSpecializedTransfer
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
namespace Q484.Local
open Q484.Main Q484.Division Q484.Readout Q484.Geometry Q484.Arch Q484.Spread Q484.TangentBase MvPolynomial

set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false

open Q484.PositiveSection


theorem u10ReceivingAcceptedAllColumns {K F L : Type} [Field K] [Algebra K ℂ] [Field F] [CharZero F] [Algebra K F]
    [NontriviallyNormedField L] [CompleteSpace L] [IsUltrametricDist L] [CharZero L] [Algebra K L]
    {V : AbelianVariety K} {E : VectorExtension V}
    {ρ : Type} [Fintype ρ] {n N l : ℕ} [NeZero N] {base : fieldSource K ⟶ E.total}
    {params : E.parameters (Fin n)} {good : chartGood params}
    {ep : (Fin n → L) → E.ambientPoints L}
    {C : RegularChart E.total base ρ} {H δ M : ℝ}
    {D : Fin n → Γ(E.total.left,C.U) → Γ(E.total.left,C.U)}
    (ctrl : jetControl E params good ep C H δ)
    (hD : SectionDirectionsL (E := E) C params good D)
    (τ : F →ₐ[K] ℂ) (σ : F →ₐ[K] L)
    (h : Fin l ≃ Unit ⊕ (Option (Fin n) × Fin n))
    (Q : fieldRows E.total F) (label : (Fin n → ZMod N) →+ fieldRows E.total F)
    (b : Fin n → ZMod N) (accept : FullGrid (Fin n) N → Prop) (v : Fin n → L)
    (zero : ep 0 = 0)
    (marked : ∀ x, receivingPoints E σ (gridBlock Q label x none) =
      receivingPoints E σ (gridBlock 0 label (discShear b x) none) + ep (((x.1.val : L)/N) • v))
    (add : ∀ a b : Fin n → L, ‖a‖ ≤ δ → ‖b‖ ≤ δ → ep (a+b) = ep a + ep b)
    (ultra : ∀ a b : L, ‖a+b‖ ≤ max ‖a‖ ‖b‖)
    (hd : 0 < δ) (hd1 : δ ≤ 1) (ht : ∀ i : Fin N, ‖(i.val : L)/N‖ ≤ 1)
    (hv : ∀ u, ‖v u‖ ≤ δ/2)
    (ry : ∀ y, accept y → ∀ j, rowBound E C.U C.coord H (receivingPoints E σ (gridBlock 0 label y j)))
    (rx : ∀ x, accept (discShear b x) → ∀ j, rowBound E C.U C.coord H (receivingPoints E σ (gridBlock Q label x j)))
    (q : MvPolynomial (Unit ⊕ (Option (Fin n) × ρ)) F)
    (hq : ∀ m, ‖σ (q.coeff m)‖ ≤ M)
    (A J : ℕ) (S : Finset (Fin l → ℕ)) (hj : ∀ j ∈ S, (∑ u, j u) ≤ J)
    {Y : Type} (idx : Y ≃ FullGrid (Fin n) N × ↥S) :
    let Φ := discShear b
    let a := fun x j => zeroSpecialize (discLetter h C label (h.symm (.inl ())) (shiftBlock h) D q A J x j)
    let B := M * (max 1 H) ^ q.totalDegree / δ ^ J
    ∀ i, accept (Φ (idx i).1) → ∀ j,
      ‖σ (shiftedJet S idx 1
        (fun x r => letterCoeff q (letterCoordinates C Q label (h.symm (.inl ())) (shiftBlock h) D x) r) i j) -
        (((waveShear (shiftPerm S idx Φ) (shiftedJet S idx 1 a)).map
          (MvPolynomial.map σ.toRingHom)).map (eval v)) i j‖ ≤ B * (1/2 : ℝ)^(A+1) := by
  intro Φ a B i hi j
  let original := shiftedJet S idx (Φ.trans ((1 : Equiv.Perm (FullGrid (Fin n) N)).trans Φ.symm))
      (fun x j => if accept (Φ x) then
        σ (letterCoeff q (letterCoordinates C Q label (h.symm (.inl ())) (shiftBlock h) D x) j)
        else eval v (MvPolynomial.map σ.toRingHom (a (Φ x) j)))
  have bound := (discSpecializedTransfer ctrl hD τ σ h Q label b accept v zero marked add
    ultra hd hd1 ht hv ry rx q hq A J S hj idx).1 i j
  rw [Matrix.sub_apply] at bound
  have hid : Φ.trans ((1 : Equiv.Perm (FullGrid (Fin n) N)).trans Φ.symm) =
      (1 : Equiv.Perm (FullGrid (Fin n) N)) := by
    apply Equiv.ext
    intro x
    simp
  have heq : σ (shiftedJet S idx 1
        (fun x r => letterCoeff q (letterCoordinates C Q label (h.symm (.inl ())) (shiftBlock h) D x) r) i j) =
      original i j := by
    unfold original
    rw [hid]
    simp only [shiftedJet, Matrix.of_apply, Equiv.Perm.one_apply]
    split
    · rename_i hpair
      have hj' : accept (Φ (idx j).1) := hpair.1 ▸ hi
      rw [if_pos hj']
    · exact map_zero σ
  rw [heq]
  exact bound

end Q484.Local
