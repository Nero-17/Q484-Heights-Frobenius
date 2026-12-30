import Q484.MixedFull.MixedDiscWordEnvelope

open Q484.Mixed Q484.ReceivingFull Q484.Local Q484.Readout Q484.PositiveSection MvPolynomial
open scoped Classical
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
theorem Q484.Mixed.n4PhysicalDiscWordRaw :
open Q484.Mixed Q484.ReceivingFull Q484.Local Q484.Readout Q484.PositiveSection MvPolynomial in
open scoped Classical in
∀ {dim l : ℕ} {ρ U F Y : Type} [Field F] [NumberField F] [Fintype ρ]
    (h : Fin l ≃ Unit ⊕ (Option (Fin dim) × Fin dim))
    (A J : ℕ) (q : U → MvPolynomial (Unit ⊕ (Option (Fin dim) × ρ)) F)
    (W : Fin l → (Unit ⊕ (Option (Fin dim) × ρ)) → MvPolynomial (Unit ⊕ (Option (Fin dim) × ρ)) F)
    (d b : ℕ) (H G B : ℝ)
    (hd : ∀ u, (q u).totalDegree ≤ d)
    (he : ∀ t j, (W t j).totalDegree ≤ b)
    (hc : jointEnvelope (K := F) (fun z => ∃ u a, (q u).coeff a = z) H)
    (hw : jointEnvelope (K := F) (fun z => ∃ t j a, (W t j).coeff a = z) G)
    (coord : Y → (Unit ⊕ (Option (Fin dim) × ρ)) → F)
    (hx : jointEnvelope (K := F) (fun z => ∃ y i, coord y i = z) B)
    (a : Y → (Unit ⊕ (Option (Fin dim) × ρ)) → (Fin l → ℕ) → F)
    (ha : ∀ y i, algebraicJet (fun t => zeroWordD W t) (aeval (coord y)) (X i) = a y i),
    let raw := fun u y j => discJet h (coord y (.inl ())) A J (letterCoeff (q u) (a y)) j
    jointEnvelope (K := F) (fun z => ∃ u y j m, (raw u y j).coeff m = z)
      (zeroDiscHeight ρ dim l A J (zeroWordHeight (Unit ⊕ (Option (Fin dim) × ρ)) l (A+J) d b H G) +
       B * ((A+J+(d+(A+J)*b) : ℕ) : ℝ) +
       Real.log ((((A+J+(d+(A+J)*b) : ℕ) : ℝ)+1)^Fintype.card (Unit ⊕ (Option (Fin dim) × ρ)))) ∧
    ∀ u y j, (raw u y j).totalDegree ≤ 2*(A+J)+A := by
  intro dim l ρ U F Y _ _ _ h A J q W d b H G B hd he hc hw coord hx a ha raw
  obtain ⟨P,hdP,hcP,hp⟩ := zeroWordSection W q (A+J) d b H G hd he hc hw
  obtain ⟨W₁,hw₁,hwdeg,hwcost⟩ := zeroOtherDiscWeight ρ F h A J
  obtain ⟨hdeg,hcost⟩ := zeroDiscCost h A J Sum.inl P _ _ _ hdP hcP W₁ hw₁ hwdeg hwcost
  let R := fun t : U × ((Fin l → ℕ) × ((Fin dim ⊕ (Fin dim × Fin dim)) →₀ ℕ)) =>
    zeroDiscPoly h A J Sum.inl (P t.1) t.2.1 t.2.2
  let jet := fun t : U × Y × (Fin l → ℕ) =>
    discJet h (coord t.2.1 (.inl ())) A J (letterCoeff (q t.1) (a t.2.1)) t.2.2
  have hh : jointEnvelope (K := F) (fun z => ∃ t m, (jet t).coeff m = z)
      (zeroDiscHeight ρ dim l A J (zeroWordHeight (Unit ⊕ (Option (Fin dim) × ρ)) l (A+J) d b H G) + B * ((A+J+(d+(A+J)*b) : ℕ) : ℝ) +
        Real.log ((((A+J+(d+(A+J)*b) : ℕ) : ℝ)+1)^Fintype.card (Unit ⊕ (Option (Fin dim) × ρ)))) := by
    refine mixedFamilyEval R coord _ (A+J+(d+(A+J)*b)) (zeroDiscHeight ρ dim l A J (zeroWordHeight (Unit ⊕ (Option (Fin dim) × ρ)) l (A+J) d b H G)) B
      hdeg hcost hx ?_
    rintro _ ⟨⟨u,y,j⟩,m,rfl⟩
    refine ⟨y,(u,j,m),?_⟩
    have he := zeroDiscEval h A J Sum.inl (P u) j m (coord y) _ (fun k => hp u k (coord y) (a y) (ha y))
    exact he
  constructor
  · refine hh.mono ?_ le_rfl
    rintro _ ⟨u,y,j,m,rfl⟩
    exact ⟨(u,y,j),m,rfl⟩
  · intro u y j
    exact discParameterDegree h _ A J _ _
