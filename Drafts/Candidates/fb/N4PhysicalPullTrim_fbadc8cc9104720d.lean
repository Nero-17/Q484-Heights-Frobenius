import Q484.MixedFull.NodeRaw

open Q484.Mixed Q484.Smooth Q484.Arch
set_option backward.isDefEq.respectTransparency false in
theorem Q484.Mixed.n4PhysicalPullTrim :
open Q484.Mixed Q484.Smooth in
open scoped Classical in
∀ {A G F Vars : Type} [DecidableEq A] [DecidableEq G] [Fintype A] [Fintype G] [Field F]
  {d J : ℕ} (hJ : 0 < J) (e : G ≃ A)
  (a : A → (Fin d → ℕ) → MvPolynomial Vars F)
  (trim : Matrix (JetIndex d J × A) (JetIndex d J × A) F),
  let re := Equiv.prodCongr (Equiv.refl (JetIndex d J)) e
  let raw := physicalRegister J a
  let sample := pullNode e raw
  let trim' := trim.submatrix re re
  physicalize hJ sample = sample ∧
  physicalize hJ sample * trim'.map (MvPolynomial.C : F →+* MvPolynomial Vars F) =
    (raw * trim.map (MvPolynomial.C : F →+* MvPolynomial Vars F)).submatrix re re ∧
  (1 - trim').rank = (1 - trim).rank := by
  intro A G F Vars _ _ _ _ _ d J hJ e a trim re raw sample trim'
  have fixed : physicalize hJ sample = sample := by
    apply Matrix.ext
    rintro ⟨i,x⟩ ⟨j,y⟩
    have h : jetDegree (i.val - j.val) < J := by
      unfold jetDegree
      exact lt_of_le_of_lt (Finset.sum_le_sum (fun k _ => Nat.sub_le (i.val k) (j.val k))) i.property
    simp [sample, raw, pullNode, physicalize, physicalRegister, shiftedJet, globalJetOrder,
      physicalColumn, h]
  refine ⟨fixed, ?_, ?_⟩
  · rw [fixed]
    apply Matrix.ext
    intro i j
    exact Equiv.sum_comp re (fun x => raw (re i) x * MvPolynomial.C (trim x (re j)))
  · have h : 1 - trim' = (1 - trim).submatrix re re := by
      apply Matrix.ext
      intro i j
      simp [trim', Matrix.one_apply]
    rw [h, Matrix.rank_submatrix]
