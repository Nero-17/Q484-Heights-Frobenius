import Q484.Unnumbered20.SecondCompletionN6



namespace Q484.ExtensionsFull
open Q484.Criterion
variable {F I J : Type*} [Field F] [NumberField F]

noncomputable def orientImaginary (e : (F →ₐ[ℚ] ℂ) ≃ Fin (Fintype.card (F →ₐ[ℚ] ℂ))) (Z : (F →ₐ[ℚ] ℂ) → Matrix I J ℂ)
    (σ : F →ₐ[ℚ] ℂ) : Matrix I J ℂ :=
  if e σ < e (conjEmbedding σ) then Z σ else (Z (conjEmbedding σ)).map (starRingEnd ℂ)

theorem orient_casesImaginary (e : (F →ₐ[ℚ] ℂ) ≃ Fin (Fintype.card (F →ₐ[ℚ] ℂ))) (Z : (F →ₐ[ℚ] ℂ) → Matrix I J ℂ) (σ : F →ₐ[ℚ] ℂ) :
    orientImaginary e Z σ = Z σ ∨ orientImaginary e Z σ = (Z (conjEmbedding σ)).map (starRingEnd ℂ) := by
  unfold orientImaginary
  split
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem orient_conjImaginary (e : (F →ₐ[ℚ] ℂ) ≃ Fin (Fintype.card (F →ₐ[ℚ] ℂ))) (imaginary : ∀ σ : F →ₐ[ℚ] ℂ, conjEmbedding σ ≠ σ)
    (Z : (F →ₐ[ℚ] ℂ) → Matrix I J ℂ) (σ : F →ₐ[ℚ] ℂ) (i : I) (j : J) :
    orientImaginary e Z (conjEmbedding σ) i j = star (orientImaginary e Z σ i j) := by
  have hn := e.injective.ne (imaginary σ)
  unfold orientImaginary
  rw [conjEmbedding_twice]
  rcases lt_or_gt_of_ne hn with h | h
  · rw [if_pos h, if_neg (not_lt.mpr h.le)]
    exact (star_star _).symm
  · rw [if_neg (not_lt.mpr h.le), if_pos h]
    rfl
end Q484.ExtensionsFull


section
namespace Q484.ExtensionsFull
open NumberField Q484.Upper Q484.Criterion Q484.Quant Q484.Spectral Q484.Tensor
open Q484.Readout Q484.Division Q484.Smooth Q484.TraceFull
open scoped NumberField Classical

variable {F L Core Rep : Type} [Field F] [NumberField F] [Fintype L]
  [Fintype Core] [DecidableEq Core] [Fintype Rep] [DecidableEq Rep]
  {H m N s copies digits width : ℕ} {entryBound budget : ℝ}
set_option maxHeartbeats 4500000 in
theorem register_traceImaginary (fw : Q484.Local.complexBallApproximation F)
    (imaginary : ∀ σ : F →ₐ[ℚ] ℂ, conjEmbedding σ ≠ σ)
    (q t : ℕ) (places : Finset (Ideal (𝓞 F))) (hs : ∀ v ∈ places, v.IsMaximal)
    (ξ : F) (A : ((Fin t → Row m s) × (Fin t → Col H m N s)) → F)
    (sample : Ideal (𝓞 F) → L → SliceArray H m N s F)
    (T : Ideal (𝓞 F) → L → ((Fin t → Row m s) × (Fin t → Col H m N s)) → F)
    (hT : ∀ v ∈ places, ∀ i r c, T v i (r,c) =
      ∏ k : Fin t, readMatrix (sample v i) (r k,c k))
    (c : Ideal (𝓞 F) → L → F)
    (res : ∀ M ∈ places, M.IsMaximal → ∀ j,
      localMultiple (2 ^ q) (nodeRing F M : Set F)
        (ξ * (A j - ∑ i, c M i * T M i j)))
    (out : ∀ M : Ideal (𝓞 F), M.IsMaximal → M ∉ places → ∀ j,
      localMultiple (2 ^ q) (nodeRing F M : Set F) (ξ * A j))
    (P R B C : ℝ) (hp : 0 < P) (hr : 2 ≤ R)
    (good : Ideal (𝓞 F) → L → (F →ₐ[ℚ] ℂ) → Prop)
    (hconj : ∀ v ∈ places, ∀ i σ, good v i σ → good v i (conjEmbedding σ))
    (hweight : ∀ v ∈ places, ∀ i, R ^ (-C) * (Module.finrank ℚ F : ℝ) ≤
        ((Finset.univ.filter (good v i)).card : ℝ))
    (hdisc : ∀ v ∈ places, ∀ i, ∀ ht : ∃ j, T v i j ≠ 0,
      discCost (shiftFraction q (T v i) ht) ≤ P * R ^ (B - 1))
    (M : ℝ) (hm : 0 ≤ M)
    (hx : ∀ v ∈ places, ∀ i (σ : F →ₐ[ℚ] ℂ) a b, ‖σ (sample v i a b)‖ ≤ M)
    (hsize : Real.logb 2 (1 + (Fintype.card (F →ₐ[ℚ] ℂ) : ℝ)) +
      Real.logb 2 (1 + Real.sqrt (Fintype.card ((Fin t → Row m s) × (Fin t → Col H m N s)))) +
      (t : ℝ) * Real.logb 2 (2 + M) ≤ P * R ^ (B - 1))
    (D : ℝ)
    (model : ∀ v ∈ places, ∀ i (σ : F →ₐ[ℚ] ℂ), good v i σ →
      RegisterModel Core Rep H m N s copies digits width entryBound budget
        ((2 : ℝ) ^ (-(P * R ^ D))) ((sample v i).map σ)) :
    ∃ Y : Ideal (𝓞 F) → L → (F →ₐ[ℚ] ℂ) → SliceArray H m N s ℂ,
      (∀ v i σ a b, Y v i (conjEmbedding σ) a b = star (Y v i σ a b)) ∧
      (∀ v ∈ places, ∀ i σ, good v i σ →
        RegisterModel Core Rep H m N s copies digits width entryBound budget 0 (Y v i σ)) ∧
    ∃ lift : Ideal (𝓞 F) → L → F,
      (∀ j, ∃ n : ℤ, (Algebra.trace ℚ F
        (rawTraceArray places (fun _ => Finset.univ) ξ A lift T j) : ℝ) = 2 ^ q * (n : ℝ)) ∧
      (∀ v ∈ places, ∀ i, ‖rawVector (lift v i) (T v i) -
        ∑ σ ∈ Finset.univ.filter (good v i), σ (lift v i) •
          sampleTensorFrob (stationRead (H := H) (m := m) (N := N) (s := s) entryRead)
            t (fun ab => Y v i σ ab.1 ab.2)‖ ≤ discTraceError P R B C D) ∧
      ∀ v ∈ places, ∀ i, ∀ σ ∈ Finset.univ.filter (good v i),
        ‖σ (lift v i)‖ ≤ (2 : ℝ) ^ (P * R ^ (B + C + 2)) := by
  let V := Ideal (𝓞 F) × L × (F →ₐ[ℚ] ℂ)
  obtain ⟨Z,hZ⟩ := select_exact (fun z : V => z.1 ∈ places ∧ good z.1 z.2.1 z.2.2)
    (fun z => (sample z.1 z.2.1).map z.2.2) _
    (fun z hz => model z.1 hz.1 z.2.1 z.2.2 hz.2)
  let enumeration := Fintype.equivFin (F →ₐ[ℚ] ℂ)
  let Y := fun v i => orientImaginary enumeration (fun σ => Z (v,i,σ))
  have hY (v) (hv : v ∈ places) (i σ) (hσ : good v i σ) :
      RegisterModel Core Rep H m N s copies digits width entryBound budget 0 (Y v i σ) ∧
      ∀ a b, ‖σ (sample v i a b) - Y v i σ a b‖ ≤ (2 : ℝ) ^ (-(P * R ^ D)) := by
    unfold Y
    rcases orient_casesImaginary enumeration (fun τ => Z (v,i,τ)) σ with eq | eq
    · rw [eq]
      exact hZ (v,i,σ) ⟨hv,hσ⟩
    · rw [eq]
      obtain ⟨h₁,h₂⟩ := hZ (v,i,conjEmbedding σ) ⟨hv,hconj v hv i σ hσ⟩
      refine ⟨registerModel_conj h₁,fun a b => ?_⟩
      have hh := h₂ a b
      change ‖star (σ (sample v i a b)) - Z (v,i,conjEmbedding σ) a b‖ ≤ _ at hh
      change ‖σ (sample v i a b) - star (Z (v,i,conjEmbedding σ) a b)‖ ≤ _
      rw [← norm_star, star_sub, star_star]
      exact hh
  refine ⟨Y,fun v i => orient_conjImaginary enumeration imaginary _,fun v hv i σ hσ => (hY v hv i σ hσ).1, ?_⟩
  refine weightedTrace fw q t places hs ξ A T c res out P R B C hp hr good hconj
    hweight hdisc (stationRead (H := H) (m := m) (N := N) (s := s) entryRead)
    (fun r a => entryRead_norm _ _) (fun v i σ ab => σ (sample v i ab.1 ab.2))
    ?_ M hm ?_ hsize D (fun v i σ ab => Y v i σ ab.1 ab.2) ?_
  · intro v hv i σ r a
    rw [hT v hv i r a]
    exact read_site (sample v i) σ r a
  · intro v hv i σ
    apply (pi_norm_le_iff_of_nonneg hm).mpr
    intro j
    exact hx v hv i σ j.1 j.2
  · intro v hv i σ hσ
    exact (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ (2 : ℝ) ^ (-(P * R ^ D)))).mpr
      fun j => (hY v hv i σ hσ).2 j.1 j.2

end Q484.ExtensionsFull
end

section
namespace Q484.Unnumbered20
open Q484.ExtensionsFull
open NumberField Q484.Upper Q484.Criterion Q484.Quant Q484.Spectral Q484.Tensor
open Q484.Readout Q484.Division Q484.Smooth Q484.TraceFull
open scoped NumberField Classical

variable {F L Core Rep : Type} [Field F] [NumberField F] [Fintype L]
  [Fintype Core] [DecidableEq Core] [Fintype Rep] [DecidableEq Rep]
  {H m N s copies digits width : ℕ} {entryBound budget : ℝ}
set_option maxHeartbeats 4500000 in
theorem normal_register_traceImaginary (fw : Q484.Local.complexBallApproximation F)
    (imaginary : ∀ σ : F →ₐ[ℚ] ℂ, conjEmbedding σ ≠ σ)
    (q t : ℕ) (places : Finset (Ideal (𝓞 F))) (hs : ∀ v ∈ places, v.IsMaximal)
    (ξ : F) (A : ((Fin t → Row m s) × (Fin t → Col H m N s)) → F)
    (sample : Ideal (𝓞 F) → L → SliceArray H m N s F)
    (T : Ideal (𝓞 F) → L → ((Fin t → Row m s) × (Fin t → Col H m N s)) → F)
    (hT : ∀ v ∈ places, ∀ i r c, T v i (r,c) =
      ∏ k : Fin t, readMatrix (sample v i) (r k,c k))
    (c : Ideal (𝓞 F) → L → F)
    (res : ∀ M ∈ places, M.IsMaximal → ∀ j,
      localMultiple (2 ^ q) (nodeRing F M : Set F)
        (ξ * (A j - ∑ i, c M i * T M i j)))
    (out : ∀ M : Ideal (𝓞 F), M.IsMaximal → M ∉ places → ∀ j,
      localMultiple (2 ^ q) (nodeRing F M : Set F) (ξ * A j))
    (P R B C : ℝ) (hp : 0 < P) (hr : 2 ≤ R)
    (good : Ideal (𝓞 F) → L → (F →ₐ[ℚ] ℂ) → Prop)
    (hconj : ∀ v ∈ places, ∀ i σ, good v i σ → good v i (conjEmbedding σ))
    (hweight : ∀ v ∈ places, ∀ i, R ^ (-C) * (Module.finrank ℚ F : ℝ) ≤
        ((Finset.univ.filter (good v i)).card : ℝ))
    (hdisc : ∀ v ∈ places, ∀ i, ∀ ht : ∃ j, T v i j ≠ 0,
      discCost (shiftFraction q (T v i) ht) ≤ P * R ^ (B - 1))
    (M : ℝ) (hm : 0 ≤ M)
    (hx : ∀ v ∈ places, ∀ i (σ : F →ₐ[ℚ] ℂ) a b, ‖σ (sample v i a b)‖ ≤ M)
    (hsize : Real.logb 2 (1 + (Fintype.card (F →ₐ[ℚ] ℂ) : ℝ)) +
      Real.logb 2 (1 + Real.sqrt (Fintype.card ((Fin t → Row m s) × (Fin t → Col H m N s)))) +
      (t : ℝ) * Real.logb 2 (2 + M) ≤ P * R ^ (B - 1))
    (D : ℝ)
    (model : ∀ v ∈ places, ∀ i (σ : F →ₐ[ℚ] ℂ), good v i σ →
      RegisterModel Core Rep H m N s copies digits width entryBound budget
        ((2 : ℝ) ^ (-(P * R ^ D))) ((sample v i).map σ))
    (u a₀ : ℝ)
    (orig : ‖traceVector (identityPower (m*s) (Fintype.card (sliceData H m N s)) t ∘
      streamEntries (m*s) (Fintype.card (sliceData H m N s)) t) - rawVector ξ A‖ ≤ a₀)
    (herr : (∑ _v ∈ places, ∑ _i : L, discTraceError P R B C D) ≤ (2 : ℝ)^(-(u^390))) :
    ∃ Y : Ideal (𝓞 F) → L → (F →ₐ[ℚ] ℂ) → SliceArray H m N s ℂ,
      (∀ v i σ a b, Y v i (conjEmbedding σ) a b = star (Y v i σ a b)) ∧
      (∀ v ∈ places, ∀ i σ, good v i σ →
        RegisterModel Core Rep H m N s copies digits width entryBound budget 0 (Y v i σ)) ∧
      TraceConclusion q t places P R B C u a₀ good
        (stationRead (H := H) (m := m) (N := N) (s := s) entryRead)
        (fun v i σ ab => Y v i σ ab.1 ab.2)
        (identityPower (m*s) (Fintype.card (sliceData H m N s)) t ∘
          streamEntries (m*s) (Fintype.card (sliceData H m N s)) t) := by
  obtain ⟨Y,hy,hmodel,lift,hG,he,hl⟩ :=
    register_traceImaginary fw imaginary q t places hs ξ A sample T hT c res out
      P R B C hp hr good hconj hweight hdisc M hm hx hsize D model
  refine ⟨Y,hy,hmodel,lift,fun j => (Algebra.trace ℚ F
    (rawTraceArray places (fun _ => Finset.univ) ξ A lift T j) : ℝ),hl,hG,?_⟩
  intro rounded
  let value := fun v i => ∑ σ ∈ Finset.univ.filter (good v i),
    σ (lift v i) • sampleTensorFrob (stationRead (H := H) (m := m) (N := N) (s := s) entryRead)
      t (fun ab => Y v i σ ab.1 ab.2)
  exact rawApprox places (fun _ => Finset.univ) ξ A lift T _ rounded value
    (fun _ _ => discTraceError P R B C D) orig (fun v hv i _ => he v hv i)
    le_rfl (add_le_add (add_le_add le_rfl herr) le_rfl)


end Q484.Unnumbered20
end

section
namespace Q484.Unnumbered20
open Q484.ExtensionsFull
open NumberField Q484.Upper Q484.Criterion Q484.Quant Q484.Spectral Q484.Tensor
open Q484.Readout Q484.Division Q484.Smooth Q484.TraceFull
open scoped NumberField Classical

variable {F L Core Rep : Type} [Field F] [NumberField F] [Fintype L]
  [Fintype Core] [DecidableEq Core] [Fintype Rep] [DecidableEq Rep]
  {H m N s copies digits width : ℕ} {entryBound budget : ℝ}
set_option maxHeartbeats 4500000 in
theorem normal_secondImaginaryN6 (fw : Q484.Local.complexBallApproximation F)
    (imaginary : ∀ σ : F →ₐ[ℚ] ℂ, conjEmbedding σ ≠ σ)
    (q t : ℕ) (places : Finset (Ideal (𝓞 F))) (hs : ∀ v ∈ places, v.IsMaximal)
    (ξ : F) (A : ((Fin t → Row m s) × (Fin t → Col H m N s)) → F)
    (sample : Ideal (𝓞 F) → L → SliceArray H m N s F)
    (c : Ideal (𝓞 F) → L → F)
    (res : ∀ M ∈ places, M.IsMaximal → ∀ j,
      localMultiple (2 ^ q) (nodeRing F M : Set F)
        (ξ * (A j - ∑ i, c M i * (fun j : ((Fin t → Row m s) × (Fin t → Col H m N s)) => ∏ k : Fin t, readMatrix (sample M i) (j.1 k, j.2 k)) j)))
    (out : ∀ M : Ideal (𝓞 F), M.IsMaximal → M ∉ places → ∀ j,
      localMultiple (2 ^ q) (nodeRing F M : Set F) (ξ * A j))
    (P R B C : ℝ) (hp : 0 < P) (hr : 2 ≤ R)
    (hweight : R ^ (-C) * (Module.finrank ℚ F : ℝ) ≤
      (Fintype.card (F →ₐ[ℚ] ℂ) : ℝ))
    (hdisc : ∀ v ∈ places, ∀ i, ∀ ht : ∃ j, (fun j : ((Fin t → Row m s) × (Fin t → Col H m N s)) => ∏ k : Fin t, readMatrix (sample v i) (j.1 k, j.2 k)) j ≠ 0,
      discCost (shiftFraction q ((fun j : ((Fin t → Row m s) × (Fin t → Col H m N s)) => ∏ k : Fin t, readMatrix (sample v i) (j.1 k, j.2 k))) ht) ≤ P * R ^ (B - 1))
    (M : ℝ) (hm : 0 ≤ M)
    (hx : ∀ v ∈ places, ∀ i (σ : F →ₐ[ℚ] ℂ) a b, ‖σ (sample v i a b)‖ ≤ M)
    (hsize : Real.logb 2 (1 + (Fintype.card (F →ₐ[ℚ] ℂ) : ℝ)) +
      Real.logb 2 (1 + Real.sqrt (Fintype.card ((Fin t → Row m s) × (Fin t → Col H m N s)))) +
      (t : ℝ) * Real.logb 2 (2 + M) ≤ P * R ^ (B - 1))
    (D : ℝ)
    (model : ∀ v ∈ places, ∀ i (σ : F →ₐ[ℚ] ℂ), 
      RegisterModel Core Rep H m N s copies digits width entryBound budget
        ((2 : ℝ) ^ (-(P * R ^ D))) ((sample v i).map σ))
    (u a₀ : ℝ)
    (orig : ‖traceVector (identityPower (m*s) (Fintype.card (sliceData H m N s)) t ∘
      streamEntries (m*s) (Fintype.card (sliceData H m N s)) t) - rawVector ξ A‖ ≤ a₀)
    (herr : (places.card : ℝ) * ((Fintype.card L : ℝ) * discTraceError P R B C D) ≤ (2 : ℝ)^(-(u^390))) :
    ∃ Y : Ideal (𝓞 F) → L → (F →ₐ[ℚ] ℂ) → SliceArray H m N s ℂ,
      (∀ v i σ a b, Y v i (conjEmbedding σ) a b = star (Y v i σ a b)) ∧
      (∀ v ∈ places, ∀ i σ, True →
        RegisterModel Core Rep H m N s copies digits width entryBound budget 0 (Y v i σ)) ∧
      TraceConclusion q t places P R B C u a₀ (fun _ _ _ => True)
        (stationRead (H := H) (m := m) (N := N) (s := s) entryRead)
        (fun v i σ ab => Y v i σ ab.1 ab.2)
        (identityPower (m*s) (Fintype.card (sliceData H m N s)) t ∘
          streamEntries (m*s) (Fintype.card (sliceData H m N s)) t) := by

  let T := fun (v : Ideal (𝓞 F)) (i : L)
      (j : ((Fin t → Row m s) × (Fin t → Col H m N s))) =>
    ∏ k : Fin t, readMatrix (sample v i) (j.1 k, j.2 k)
  refine normal_register_traceImaginary (Core := Core) (Rep := Rep)
    fw imaginary q t places hs ξ A sample T (fun _ _ _ _ _ => rfl) c res out
    P R B C hp hr (fun _ _ _ => True) (fun _ _ _ _ _ => trivial) ?_
    hdisc M hm hx hsize D (fun v hv i σ _ => model v hv i σ) u a₀ orig ?_
  · intro v hv i
    simpa using hweight
  · simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using herr


end Q484.Unnumbered20
end

section
open Filter Q484.MovingCompare Q484.Scales
namespace Q484.Unnumbered20
open Q484.ExtensionsFull
open scoped NumberField
open Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper
open Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Real
open scoped Classical
set_option maxHeartbeats 9500000
set_option maxRecDepth 8192


open Q484.Perimeter
open NumberField Q484.Division
theorem second_boundary_obstructionImaginaryN6
    {seq D : ℕ → ℕ} (paper : PaperScale seq D) {k : ℕ} (hk : 0 < k) {a : ℝ} (ha : 0 < a) (C : ℕ) :
    ∀ᶠ i in atTop,
    let stage := auxU k (seq i)
    let t := stage^100
    let q := upperQ a (seq i) (D i)

    let digits : ℕ := 2^stage
    let B := (2:ℝ)^((seq i)^C)
    let u := (stage : ℝ)
    ∀ {F L I H : Type} [Field F] [NumberField F] [Fintype L] [Fintype I] [DecidableEq I] [Fintype H] [DecidableEq H] (A ρ m n N ℓ : ℕ)
    (hs : 0 < m*ℓ) (hu : 40 ≤ (stage : ℝ))
    (targets : Set ImageTarget) (data : ∀ T ∈ targets, InjectivePlacementN6 T)
    (plane : Q484.HeightFull.N6Plane) (complete : Set ImageTarget)
    (extend : ∀ T ∈ complete, ∀ (S : Type) [Fintype S] (q : S → T.Y),
      ∃ U ∈ targets, ∃ p : S → U.Y,
        (∀ i j, U.dist (p i) (p j) = T.dist (q i) (q j)) ∧
        ∀ (D : S → Type) (fin : ∀ i, Fintype (D i)) (V : (∀ i, D i) → ℂ),
          V ≠ 0 → @ImageTarget.cost U S _ p D fin V = @ImageTarget.cost T S _ q D fin V)
    (cat : ∀ T ∈ targets, ∃ _m : MetricSpace T.Y, CompleteSpace T.Y ∧ Nonempty T.Y ∧
      (∀ u v, T.dist u v = dist u v) ∧
      ∀ u v : T.Y, ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∃ w : T.Y, ∀ a : T.Y,
        dist w a ^ 2 ≤ (1-t)*dist u a ^ 2 + t*dist v a ^ 2 - t*(1-t)*dist u v ^ 2) (terminal : n6BoundaryIntegral complete)
    (sizes : PackedWidths A (Fintype.card I) (Fintype.card H) (m*ℓ)
      (Fintype.card (sliceData n m N ℓ)) stage)
    (hwidth : ρ ≤ ⌊(A:ℝ)*Fintype.card I*Fintype.card H*((stage : ℝ)^500)⁻¹⌋₊)
    (hn : 0 < n) (hN : 2^ℓ ≤ N) (hgrid : n * N^m ≤ 2^(stage/2))
    (budget : ℝ) (hC : 1 ≤ budget) (hB : budget + 2 / (2 : ℝ)^digits ≤ B)
    (hd : budget ≤ 2^digits)
    (places : Finset (Ideal (𝓞 F))) [Nonempty (↥places × L × (F →ₐ[ℚ] ℂ))]
    (scale radius β γ : ℝ)
    (hw : (2 : ℝ)^(scale * radius^(β + γ + 2)) + 2 / (2 : ℝ)^digits ≤ B)
    (hw' : (2 : ℝ)^(scale * radius^(β + γ + 2)) ≤ 2^digits)
    (fw : Q484.Local.complexBallApproximation F)
    (imaginary : ∀ σ : F →ₐ[ℚ] ℂ, conjEmbedding σ ≠ σ)
    (hplaces : ∀ v ∈ places, v.IsMaximal)
    (ξ : F) (raw : ((Fin t → Row m ℓ) × (Fin t → Col n m N ℓ)) → F)
    (sample : Ideal (𝓞 F) → L → SliceArray n m N ℓ F)
    (c : Ideal (𝓞 F) → L → F)
    (res : ∀ M ∈ places, M.IsMaximal → ∀ j,
      localMultiple (2 ^ q) (nodeRing F M : Set F)
        (ξ * (raw j - ∑ i, c M i * (fun j : ((Fin t → Row m ℓ) × (Fin t → Col n m N ℓ)) => ∏ k : Fin t, readMatrix (sample M i) (j.1 k, j.2 k)) j)))
    (out : ∀ M : Ideal (𝓞 F), M.IsMaximal → M ∉ places → ∀ j,
      localMultiple (2 ^ q) (nodeRing F M : Set F) (ξ * raw j))
    (hp : 0 < scale) (hr : 2 ≤ radius)
    (hweight : radius ^ (-γ) * (Module.finrank ℚ F : ℝ) ≤
      (Fintype.card (F →ₐ[ℚ] ℂ) : ℝ))
    (hdisc : ∀ v ∈ places, ∀ i, ∀ ht : ∃ j, (fun j : ((Fin t → Row m ℓ) × (Fin t → Col n m N ℓ)) => ∏ k : Fin t, readMatrix (sample v i) (j.1 k, j.2 k)) j ≠ 0,
      discCost (shiftFraction q ((fun j : ((Fin t → Row m ℓ) × (Fin t → Col n m N ℓ)) => ∏ k : Fin t, readMatrix (sample v i) (j.1 k, j.2 k))) ht) ≤ scale * radius ^ (β - 1))
    (M : ℝ) (hm : 0 ≤ M)
    (hx : ∀ v ∈ places, ∀ i (σ : F →ₐ[ℚ] ℂ) a b, ‖σ (sample v i a b)‖ ≤ M)
    (hsize : Real.logb 2 (1 + (Fintype.card (F →ₐ[ℚ] ℂ) : ℝ)) +
      Real.logb 2 (1 + Real.sqrt (Fintype.card ((Fin t → Row m ℓ) × (Fin t → Col n m N ℓ)))) +
      (t : ℝ) * Real.logb 2 (2 + M) ≤ scale * radius ^ (β - 1))
    (exponent : ℝ)
    (model : ∀ v ∈ places, ∀ i (σ : F →ₐ[ℚ] ℂ), 
      RegisterModel H I n m N ℓ A digits ρ B budget
        ((2 : ℝ) ^ (-(scale * radius ^ exponent))) ((sample v i).map σ))
    (a₀ : ℝ)
    (orig : ‖traceVector (identityPower (m*ℓ) (Fintype.card (sliceData n m N ℓ)) t ∘
      streamEntries (m*ℓ) (Fintype.card (sliceData n m N ℓ)) t) - rawVector ξ raw‖ ≤ a₀)
    (herr : (places.card : ℝ) * ((Fintype.card L : ℝ) * discTraceError scale radius β γ exponent) ≤ (2 : ℝ)^(-(u^390)))     (ha₀ : a₀ ≤ (2:ℝ)^(-(u^380)))
    (hc : Fintype.card (↥places × L × (F →ₐ[ℚ] ℂ)) ≤ 2^(stage^2)), False := by
  filter_upwards [boundary_paper_obstructionN6 paper hk ha C] with i source
  intro stage t q digits B u F L I H fF nf fL fI dI fH dH A ρ m n N ℓ hs hu targets data plane complete extend cat terminal
    sizes hwidth hn hN hgrid budget hC hB hd places ne scale radius β γ hw hw'
    fw imaginary hplaces ξ raw sample c res out hp hr hweight hdisc M hm hx hsize exponent model a₀ orig herr ha₀ hc
  obtain ⟨Y,hy,exactModel,trace⟩ := normal_secondImaginaryN6 fw imaginary q t places hplaces ξ raw sample c res out
    scale radius β γ hp hr hweight hdisc M hm hx hsize exponent model u a₀ orig herr
  exact source (F:=F) (L:=L) (I:=I) (H:=H) A ρ m n N ℓ hs hu targets data plane complete extend cat terminal
    sizes hwidth hn hN hgrid budget hC hB hd (fun _ _ _ => True) places Y (fun _ _ _ _ _ => trivial) hy exactModel scale radius β γ hw hw' a₀ ha₀ hc trace


end Q484.Unnumbered20
end

section
open Filter Q484.MovingCompare Q484.Scales
namespace Q484.Unnumbered20
open Q484.ExtensionsFull
open scoped NumberField
open Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper
open Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Real
open scoped Classical
set_option maxHeartbeats 9500000
set_option maxRecDepth 8192


open Q484.Perimeter
open NumberField Q484.Division Q484.Local
theorem second_envelopeImaginaryN6
    {seq D : ℕ → ℕ} (paper : PaperScale seq D) {k : ℕ} (hk : 0 < k) {a : ℝ} (ha : 0 < a) (C e : ℕ)
    (fieldBound E countBound : ℝ) (hE : 0 ≤ E) :
    ∃ β : ℝ, 0 < β ∧
    ∀ᶠ i in atTop,
    let stage := auxU k (seq i)
    let t := stage^100
    let q := upperQ a (seq i) (D i)

    let digits : ℕ := 2^stage
    let B := (2:ℝ)^((seq i)^C)
    let u := (stage : ℝ)
    ∀ {F L I H : Type} [Field F] [NumberField F] [Fintype L] [Fintype I] [DecidableEq I] [Fintype H] [DecidableEq H] (A ρ m n N ℓ : ℕ)
    (hs : 0 < m*ℓ) (hu : 40 ≤ (stage : ℝ))
    (targets : Set ImageTarget) (data : ∀ T ∈ targets, InjectivePlacementN6 T)
    (plane : Q484.HeightFull.N6Plane) (complete : Set ImageTarget)
    (extend : ∀ T ∈ complete, ∀ (S : Type) [Fintype S] (q : S → T.Y),
      ∃ U ∈ targets, ∃ p : S → U.Y,
        (∀ i j, U.dist (p i) (p j) = T.dist (q i) (q j)) ∧
        ∀ (D : S → Type) (fin : ∀ i, Fintype (D i)) (V : (∀ i, D i) → ℂ),
          V ≠ 0 → @ImageTarget.cost U S _ p D fin V = @ImageTarget.cost T S _ q D fin V)
    (cat : ∀ T ∈ targets, ∃ _m : MetricSpace T.Y, CompleteSpace T.Y ∧ Nonempty T.Y ∧
      (∀ u v, T.dist u v = dist u v) ∧
      ∀ u v : T.Y, ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∃ w : T.Y, ∀ a : T.Y,
        dist w a ^ 2 ≤ (1-t)*dist u a ^ 2 + t*dist v a ^ 2 - t*(1-t)*dist u v ^ 2) (terminal : n6BoundaryIntegral complete)
    (sizes : PackedWidths A (Fintype.card I) (Fintype.card H) (m*ℓ)
      (Fintype.card (sliceData n m N ℓ)) stage)
    (hwidth : ρ ≤ ⌊(A:ℝ)*Fintype.card I*Fintype.card H*((stage : ℝ)^500)⁻¹⌋₊)
    (hn : 0 < n) (hN : 2^ℓ ≤ N) (hgrid : n * N^m ≤ 2^(stage/2))
    (budget : ℝ) (hC : 1 ≤ budget) (hB : budget + 2 / (2 : ℝ)^digits ≤ B)
    (hd : budget ≤ 2^digits)
    (places : Finset (Ideal (𝓞 F))) [Nonempty (↥places × L × (F →ₐ[ℚ] ℂ))]
    (scale : ℝ)
    (prime : ℕ) [Fact prime.Prime]
    (hover : ∀ v ∈ places, v.LiesOver (Ideal.span {(prime : ℤ)}))
    (hf : (Module.finrank ℚ F:ℝ) + Q484.Division.rootDiscr F ≤ fieldBound*(seq i:ℝ)^e)
    (hl : (Fintype.card L:ℝ) ≤ (2:ℝ)^(countBound*u))
    (hc : Fintype.card (Row m ℓ × Col n m N ℓ) ≤ 2^(3*stage))
    (htall : (seq i:ℝ) ≤ scale) (hq : (q:ℝ) ≤ scale)
    (height : ℝ) (hh : height ≤ scale * smoothR (seq i)^E)
    (radius : ℝ) (heqr : radius = smoothR (seq i))
    (hw : (2 : ℝ)^(scale * radius^(β + 0 + 2)) + 2 / (2 : ℝ)^digits ≤ B)
    (hw' : (2 : ℝ)^(scale * radius^(β + 0 + 2)) ≤ 2^digits)
    (fw : Q484.Local.complexBallApproximation F)
    (imaginary : ∀ σ : F →ₐ[ℚ] ℂ, conjEmbedding σ ≠ σ)
    (hplaces : ∀ v ∈ places, v.IsMaximal)
    (ξ : F) (raw : ((Fin t → Row m ℓ) × (Fin t → Col n m N ℓ)) → F)
    (sample : Ideal (𝓞 F) → L → SliceArray n m N ℓ F)
    (c : Ideal (𝓞 F) → L → F)
    (res : ∀ M ∈ places, M.IsMaximal → ∀ j,
      localMultiple (2 ^ q) (nodeRing F M : Set F)
        (ξ * (raw j - ∑ i, c M i * (fun j : ((Fin t → Row m ℓ) × (Fin t → Col n m N ℓ)) => ∏ k : Fin t, readMatrix (sample M i) (j.1 k, j.2 k)) j)))
    (out : ∀ M : Ideal (𝓞 F), M.IsMaximal → M ∉ places → ∀ j,
      localMultiple (2 ^ q) (nodeRing F M : Set F) (ξ * raw j))
    (env : ∀ v ∈ places, ∀ i, jointEnvelope
      (fun z => ∃ j, readMatrix (sample v i) j = z) (height * Real.log 2))
    (M : ℝ) (hm : M = Real.sqrt (Fintype.card (Row m ℓ × Col n m N ℓ)) * (2:ℝ)^height)
    (hx : ∀ v ∈ places, ∀ i (σ : F →ₐ[ℚ] ℂ) a b, ‖σ (sample v i a b)‖ ≤ M)
    (exponent : ℝ) (higher : β + 0 + 3 < exponent)
    (model : ∀ v ∈ places, ∀ i (σ : F →ₐ[ℚ] ℂ), 
      RegisterModel H I n m N ℓ A digits ρ B budget
        ((2 : ℝ) ^ (-(scale * radius ^ exponent))) ((sample v i).map σ))
    (a₀ : ℝ)
    (orig : ‖traceVector (identityPower (m*ℓ) (Fintype.card (sliceData n m N ℓ)) t ∘
      streamEntries (m*ℓ) (Fintype.card (sliceData n m N ℓ)) t) - rawVector ξ raw‖ ≤ a₀)
    (ha₀ : a₀ ≤ (2:ℝ)^(-(u^380))), False := by
  obtain ⟨β,hβ,sampleBound⟩ := asymSample paper hk e fieldBound E countBound hE
  refine ⟨β,hβ,?_⟩
  filter_upwards [second_boundary_obstructionImaginaryN6 paper hk ha C, sampleBound,
    asymTerms paper hk e fieldBound countBound, paper.m_top.eventually (eventually_ge_atTop 1),
    (smooth_top.comp paper.m_top).eventually (eventually_ge_atTop 8)] with i source sb terms pos large
  intro stage t q digits B u F L I H fF nf fL fI dI fH dH A ρ m n N ℓ hs hu targets data plane complete extend cat terminal
    sizes hwidth hn hN hgrid budget hC hB hd places ne scale prime hprime hover hf hl hc htall hq height hh radius heqr hw hw'
    fw imaginary hplaces ξ raw sample c res out env M hm hx exponent higher model a₀ orig ha₀
  subst radius M
  obtain ⟨card,termsBound⟩ := terms F L prime places hplaces hover hf hl
  obtain ⟨discBound,sizeBound,y,hy,hy'⟩ := sb (Row m ℓ) (Col n m N ℓ) L F places q t scale height htall hq le_rfl hh hf hc card hl
  have hp : 0 < scale := lt_of_lt_of_le (by exact_mod_cast (show 0 < seq i from pos)) htall
  change 8 ≤ smoothR (seq i) at large
  have err := totalDiscExplicit (L:=L) places hp.le large (le_refl (0:ℝ)) higher hy hy'
  refine source (F:=F) (L:=L) (I:=I) (H:=H) A ρ m n N ℓ hs hu targets data plane complete extend cat terminal
    sizes hwidth hn hN hgrid budget hC hB hd places scale (smoothR (seq i)) β 0 hw hw'
    fw imaginary hplaces ξ raw sample c res out hp (by linarith only [large]) ?_ ?_ _ (by positivity) hx sizeBound
    exponent model a₀ orig ?_ ha₀ termsBound
  · simp [AlgHom.card]
  · intro v hv j ht
    exact secondNodeCostN6 q t (sample v j) height _ (env v hv j) discBound ht
  · simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using err


end Q484.Unnumbered20
end

section
open Q484.Local
open Filter Q484.MovingCompare Q484.Scales
namespace Q484.Unnumbered20
open Q484.ExtensionsFull
open scoped NumberField
open Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper
open Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Real
open scoped Classical
set_option maxHeartbeats 9500000
set_option maxRecDepth 8192


open Q484.Perimeter
open NumberField Q484.Division
theorem second_paper_envImaginaryN6
    {seq D : ℕ → ℕ} (paper : PaperScale seq D) {k : ℕ} (hk : 0 < k) {a : ℝ} (ha : 0 < a) (C e : ℕ)
    (fieldBound E countBound : ℝ) (hE : 0 ≤ E) :
    ∃ β : ℝ, 0 < β ∧
    ∀ᶠ i in atTop,
    let stage := auxU k (seq i)
    let t := stage^100
    let q := upperQ a (seq i) (D i)

    let digits : ℕ := 2^stage
    let B := (2:ℝ)^((seq i)^C)
    let u := (stage : ℝ)
    ∀ {F L I H : Type} [Field F] [NumberField F] [Fintype L] [Fintype I] [DecidableEq I] [Fintype H] [DecidableEq H] (A ρ m n N ℓ : ℕ)
    (hs : 0 < m*ℓ) (hu : 40 ≤ (stage : ℝ))
    (targets : Set ImageTarget) (data : ∀ T ∈ targets, InjectivePlacementN6 T)
    (plane : Q484.HeightFull.N6Plane) (complete : Set ImageTarget)
    (extend : ∀ T ∈ complete, ∀ (S : Type) [Fintype S] (q : S → T.Y),
      ∃ U ∈ targets, ∃ p : S → U.Y,
        (∀ i j, U.dist (p i) (p j) = T.dist (q i) (q j)) ∧
        ∀ (D : S → Type) (fin : ∀ i, Fintype (D i)) (V : (∀ i, D i) → ℂ),
          V ≠ 0 → @ImageTarget.cost U S _ p D fin V = @ImageTarget.cost T S _ q D fin V)
    (cat : ∀ T ∈ targets, ∃ _m : MetricSpace T.Y, CompleteSpace T.Y ∧ Nonempty T.Y ∧
      (∀ u v, T.dist u v = dist u v) ∧
      ∀ u v : T.Y, ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∃ w : T.Y, ∀ a : T.Y,
        dist w a ^ 2 ≤ (1-t)*dist u a ^ 2 + t*dist v a ^ 2 - t*(1-t)*dist u v ^ 2) (terminal : n6BoundaryIntegral complete)
    (sizes : PackedWidths A (Fintype.card I) (Fintype.card H) (m*ℓ)
      (Fintype.card (sliceData n m N ℓ)) stage)
    (hwidth : ρ ≤ ⌊(A:ℝ)*Fintype.card I*Fintype.card H*((stage : ℝ)^500)⁻¹⌋₊)
    (hn : 0 < n) (hN : 2^ℓ ≤ N) (hgrid : n * N^m ≤ 2^(stage/2))
    (budget : ℝ) (hC : 1 ≤ budget) (hB : budget + 2 / (2 : ℝ)^digits ≤ B)
    (hd : budget ≤ 2^digits)
    (places : Finset (Ideal (𝓞 F))) [Nonempty (↥places × L × (F →ₐ[ℚ] ℂ))]
    (scale : ℝ)
    (prime : ℕ) [Fact prime.Prime]
    (hover : ∀ v ∈ places, v.LiesOver (Ideal.span {(prime : ℤ)}))
    (hf : (Module.finrank ℚ F:ℝ) + Q484.Division.rootDiscr F ≤ fieldBound*(seq i:ℝ)^e)
    (hl : (Fintype.card L:ℝ) ≤ (2:ℝ)^(countBound*u))
    (hc : Fintype.card (Row m ℓ × Col n m N ℓ) ≤ 2^(3*stage))
    (htall : (seq i:ℝ) ≤ scale) (hq : (q:ℝ) ≤ scale)
    (height : ℝ) (hh : height ≤ scale * smoothR (seq i)^E)
    (radius : ℝ) (heqr : radius = smoothR (seq i))
    (hw : (2 : ℝ)^(scale * radius^(β + 0 + 2)) + 2 / (2 : ℝ)^digits ≤ B)
    (hw' : (2 : ℝ)^(scale * radius^(β + 0 + 2)) ≤ 2^digits)
    (fw : Q484.Local.complexBallApproximation F)
    (imaginary : ∀ σ : F →ₐ[ℚ] ℂ, conjEmbedding σ ≠ σ)
    (hplaces : ∀ v ∈ places, v.IsMaximal)
    (raw : ((Fin t → Row m ℓ) × (Fin t → Col n m N ℓ)) → F)
    (sample : Ideal (𝓞 F) → L → SliceArray n m N ℓ F)
    (sampleEnv : ∀ v ∈ places, ∀ i, jointEnvelope
      (fun z => ∃ j, readMatrix (sample v i) j = z) (height * Real.log 2))
    (M : ℝ) (hm : M = Real.sqrt (Fintype.card (Row m ℓ × Col n m N ℓ)) * (2:ℝ)^height)
    (hx : ∀ v ∈ places, ∀ i (σ : F →ₐ[ℚ] ℂ) a b, ‖σ (sample v i a b)‖ ≤ M)
    (exponent : ℝ) (higher : β + 0 + 3 < exponent)
    (model : ∀ v ∈ places, ∀ i (σ : F →ₐ[ℚ] ℂ), 
      RegisterModel H I n m N ℓ A digits ρ B budget
        ((2 : ℝ) ^ (-(scale * radius ^ exponent))) ((sample v i).map σ))
    (a₀ : ℝ)
    (powers : Ideal (𝓞 F) → ℕ) (nonzero : ∀ v ∈ places, v ≠ ⊥)
    (K : ↥places → Type) [∀ v, NormedField (K v)] (embed : ∀ v, F →+* K v)
    (hint : ∀ v, ∀ z : 𝓞 F, ‖embed v (algebraMap (𝓞 F) F z)‖ ≤ 1)
    (hunit : ∀ v, ∀ z : 𝓞 F, z ∉ v.val → ‖embed v (algebraMap (𝓞 F) F z)‖ = 1)
    (b : ↥places → 𝓞 F) (hb : ∀ v, b v ∈ v.val ^ powers v.val)
    (hP : ∀ v, 1 ≤ ‖embed v (algebraMap (𝓞 F) F (b v))‖ * (2 : ℝ) ^ (scale / 3))
    (original : Matrix (Row m ℓ) (Col n m N ℓ) F)
    (hA : ∀ j, raw j = ∏ k, original (j.1 k) (j.2 k)) (H₀ : ℝ)
    (env : Q484.Local.jointEnvelope (fun z => ∃ i j, original i j = z) H₀)
    (cost : discCost (enlargedIdeal q places powers) + t * (H₀ / Real.log 2) ≤ -(q : ℝ))
    (σ₀ : F →ₐ[ℚ] ℂ) (hne : conjEmbedding σ₀ ≠ σ₀)
    (target : Matrix (Row m ℓ) (Col n m N ℓ) ℝ)
    (href : ∀ j : ((Fin t → Row m ℓ) × (Fin t → Col n m N ℓ)),
      (identityPower (m*ℓ) (Fintype.card (sliceData n m N ℓ)) t ∘
        streamEntries (m*ℓ) (Fintype.card (sliceData n m N ℓ)) t) j =
        ∏ k, target (j.1 k) (j.2 k))
    (hentry : ∀ r d, ‖(target r d : ℂ)‖ ≤ 1)
    (X : (F →ₐ[ℚ] ℂ) → EuclideanSpace ℂ (Row m ℓ × Col n m N ℓ))
    (hX : ∀ σ r d, X σ (r,d) = σ (original r d))
    (Z : EuclideanSpace ℂ (Row m ℓ × Col n m N ℓ))
    (hZ : ∀ r d, Z (r,d) = (target r d : ℂ))
    (B₀ : ℝ) (hB₀ : 1 ≤ B₀) (size : ∀ σ, ‖X σ‖ ≤ B₀)
    (approx : ‖X σ₀ - Z‖ ≤ (2:ℝ)^(-(u^400)) * ‖Z‖)
    (charge : Real.sqrt (Fintype.card ((Fin t → Row m ℓ) × (Fin t → Col n m N ℓ))) *
        (t * ((2:ℝ)^(-(u^400)) * ‖Z‖) * (1 + (2:ℝ)^(-(u^400)) * ‖Z‖) ^ t) +
      Fintype.card (F →ₐ[ℚ] ℂ) * (2 : ℝ) ^ (-(q : ℤ)) *
        (Real.sqrt (Fintype.card ((Fin t → Row m ℓ) × (Fin t → Col n m N ℓ))) * B₀ ^ t) ≤ a₀)
    (hdense : ∀ v, DenseRange (embed v))
    (ultra : ∀ v, ∀ x y : K v, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (inside : ∀ v, ∀ x : F, ‖embed v x‖ ≤ 1 → x ∈ nodeRing F v.val)
    (hqP : (q : ℝ) ≤ 2 * scale / 3)
    (htwo : ∀ v, (2 : ℝ) ^ (-(q : ℝ)) ≤ ‖embed v ((2 : F) ^ q)‖)
    (coeff : ∀ v, L → K v)
    (fit : ∀ v j, ‖embed v (raw j) - ∑ i, coeff v i * embed v
      (∏ k : Fin t, readMatrix (sample v.val i) (j.1 k, j.2 k))‖ ≤ (2 : ℝ) ^ (-scale))
    (ha₀ : a₀ ≤ (2:ℝ)^(-(u^380))), False := by

  obtain ⟨β,hβ,run⟩ := second_envelopeImaginaryN6 paper hk ha C e fieldBound E countBound hE
  refine ⟨β,hβ,?_⟩
  filter_upwards [run] with i source
  intro stage t q digits B u F L I H fF nf fL fI dI fH dH A ρ m n N ℓ hs hu targets data plane complete extend cat terminal
    sizes hwidth hn hN hgrid budget hC hB hd places ne scale prime hprime hover hf hl hc htall hq height hh radius heqr hw hw'
    fw imaginary hplaces raw sample sampleEnv M hm hx exponent higher model a₀
    powers nonzero K nK embed hint hunit b hb hP original hA H₀ env cost σ₀ hne
    target href hentry X hX Z hZ B₀ hB₀ size approx charge hdense ultra inside hqP htwo coeff fit ha₀
  obtain ⟨realErr,hsize⟩ := original_frob t original raw hA σ₀ target
    (identityPower (m*ℓ) (Fintype.card (sliceData n m N ℓ)) t ∘
      streamEntries (m*ℓ) (Fintype.card (sliceData n m N ℓ)) t)
    href hentry X hX Z hZ hB₀ (ε := (2:ℝ)^(-(u^400))) (by positivity) size approx
  obtain ⟨ξ,hξ,out,orig⟩ := original_select fw q t places powers hplaces nonzero K embed hint hunit
    b hb scale hP original raw hA env cost σ₀ hne
    (identityPower (m*ℓ) (Fintype.card (sliceData n m N ℓ)) t ∘
      streamEntries (m*ℓ) (Fintype.card (sliceData n m N ℓ)) t) realErr hsize
  obtain ⟨c,res⟩ := all_fit_residual places (nodeRing F) K embed hdense ultra inside raw
    (fun v i j => ∏ k : Fin t, readMatrix (sample v i) (j.1 k, j.2 k))
    q ξ scale hqP hξ htwo coeff fit
  exact source (F:=F) (L:=L) (I:=I) (H:=H) A ρ m n N ℓ hs hu targets data plane complete extend cat terminal
    sizes hwidth hn hN hgrid budget hC hB hd places scale prime hover hf hl hc htall hq height hh radius heqr hw hw'
    fw imaginary hplaces ξ raw sample c res out sampleEnv M hm hx exponent higher model a₀ (orig.trans charge) ha₀


end Q484.Unnumbered20
end

section
open Q484.Local
open Filter Q484.MovingCompare Q484.Scales
namespace Q484.Unnumbered20
open Q484.ExtensionsFull
open scoped NumberField
open Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper
open Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Real
open scoped Classical
set_option maxHeartbeats 9500000
set_option maxRecDepth 8192


open Q484.Perimeter
open NumberField Q484.Division
theorem second_relativeImaginaryN6
    {seq D : ℕ → ℕ} (paper : PaperScale seq D) {k : ℕ} (hk : 0 < k) {a : ℝ} (ha : 0 < a) (C e : ℕ)
    (fieldBound E countBound origExponent : ℝ) (hE : 0 ≤ E) :
    ∃ β : ℝ, 0 < β ∧
    ∀ᶠ i in atTop,
    let stage := auxU k (seq i)
    let t := stage^100
    let q := upperQ a (seq i) (D i)

    let digits : ℕ := 2^stage
    let B := (2:ℝ)^((seq i)^C)
    let u := (stage : ℝ)
    ∀ {F L I H : Type} [Field F] [NumberField F] [Fintype L] [Fintype I] [DecidableEq I] [Fintype H] [DecidableEq H] (A ρ m n N ℓ : ℕ)
    (hs : 0 < m*ℓ) (hu : 40 ≤ (stage : ℝ))
    (targets : Set ImageTarget) (data : ∀ T ∈ targets, InjectivePlacementN6 T)
    (plane : Q484.HeightFull.N6Plane) (complete : Set ImageTarget)
    (extend : ∀ T ∈ complete, ∀ (S : Type) [Fintype S] (q : S → T.Y),
      ∃ U ∈ targets, ∃ p : S → U.Y,
        (∀ i j, U.dist (p i) (p j) = T.dist (q i) (q j)) ∧
        ∀ (D : S → Type) (fin : ∀ i, Fintype (D i)) (V : (∀ i, D i) → ℂ),
          V ≠ 0 → @ImageTarget.cost U S _ p D fin V = @ImageTarget.cost T S _ q D fin V)
    (cat : ∀ T ∈ targets, ∃ _m : MetricSpace T.Y, CompleteSpace T.Y ∧ Nonempty T.Y ∧
      (∀ u v, T.dist u v = dist u v) ∧
      ∀ u v : T.Y, ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∃ w : T.Y, ∀ a : T.Y,
        dist w a ^ 2 ≤ (1-t)*dist u a ^ 2 + t*dist v a ^ 2 - t*(1-t)*dist u v ^ 2) (terminal : n6BoundaryIntegral complete)
    (sizes : PackedWidths A (Fintype.card I) (Fintype.card H) (m*ℓ)
      (Fintype.card (sliceData n m N ℓ)) stage)
    (hwidth : ρ ≤ ⌊(A:ℝ)*Fintype.card I*Fintype.card H*((stage : ℝ)^500)⁻¹⌋₊)
    (hn : 0 < n) (hN : 2^ℓ ≤ N) (hgrid : n * N^m ≤ 2^(stage/2))
    (budget : ℝ) (hC : 1 ≤ budget) (hB : budget + 2 / (2 : ℝ)^digits ≤ B)
    (hd : budget ≤ 2^digits)
    (places : Finset (Ideal (𝓞 F))) [Nonempty (↥places × L × (F →ₐ[ℚ] ℂ))]
    (scale : ℝ)
    (prime : ℕ) [Fact prime.Prime]
    (hover : ∀ v ∈ places, v.LiesOver (Ideal.span {(prime : ℤ)}))
    (hf : (Module.finrank ℚ F:ℝ) + Q484.Division.rootDiscr F ≤ fieldBound*(seq i:ℝ)^e)
    (hl : (Fintype.card L:ℝ) ≤ (2:ℝ)^(countBound*u))
    (hc : Fintype.card (Row m ℓ × Col n m N ℓ) ≤ 2^(3*stage))
    (htall : (seq i:ℝ) ≤ scale) (hq : (q:ℝ) ≤ scale)
    (height : ℝ) (hh : height ≤ scale * smoothR (seq i)^E)
    (radius : ℝ) (heqr : radius = smoothR (seq i))
    (hw : (2 : ℝ)^(scale * radius^(β + 0 + 2)) + 2 / (2 : ℝ)^digits ≤ B)
    (hw' : (2 : ℝ)^(scale * radius^(β + 0 + 2)) ≤ 2^digits)
    (fw : Q484.Local.complexBallApproximation F)
    (imaginary : ∀ σ : F →ₐ[ℚ] ℂ, conjEmbedding σ ≠ σ)
    (hplaces : ∀ v ∈ places, v.IsMaximal)
    (raw : ((Fin t → Row m ℓ) × (Fin t → Col n m N ℓ)) → F)
    (sample : Ideal (𝓞 F) → L → SliceArray n m N ℓ F)
    (sampleEnv : ∀ v ∈ places, ∀ i, jointEnvelope
      (fun z => ∃ j, readMatrix (sample v i) j = z) (height * Real.log 2))
    (M : ℝ) (hm : M = Real.sqrt (Fintype.card (Row m ℓ × Col n m N ℓ)) * (2:ℝ)^height)
    (hx : ∀ v ∈ places, ∀ i (σ : F →ₐ[ℚ] ℂ) a b, ‖σ (sample v i a b)‖ ≤ M)
    (exponent : ℝ) (higher : β + 0 + 3 < exponent)
    (model : ∀ v ∈ places, ∀ i (σ : F →ₐ[ℚ] ℂ), 
      RegisterModel H I n m N ℓ A digits ρ B budget
        ((2 : ℝ) ^ (-(scale * radius ^ exponent))) ((sample v i).map σ))
    (hdim : 0 < Fintype.card (sliceData n m N ℓ))
    (hdims : ((m*ℓ : ℕ):ℝ) + logb 2 (Fintype.card (sliceData n m N ℓ)) ≤ (stage:ℝ)/2)
    (powers : Ideal (𝓞 F) → ℕ) (nonzero : ∀ v ∈ places, v ≠ ⊥)
    (K : ↥places → Type) [∀ v, NormedField (K v)] (embed : ∀ v, F →+* K v)
    (hint : ∀ v, ∀ z : 𝓞 F, ‖embed v (algebraMap (𝓞 F) F z)‖ ≤ 1)
    (hunit : ∀ v, ∀ z : 𝓞 F, z ∉ v.val → ‖embed v (algebraMap (𝓞 F) F z)‖ = 1)
    (b : ↥places → 𝓞 F) (hb : ∀ v, b v ∈ v.val ^ powers v.val)
    (hP : ∀ v, 1 ≤ ‖embed v (algebraMap (𝓞 F) F (b v))‖ * (2 : ℝ) ^ (scale / 3))
    (original : Matrix (Row m ℓ) (Col n m N ℓ) F)
    (hA : ∀ j, raw j = ∏ k, original (j.1 k) (j.2 k)) (H₀ : ℝ)
    (origDen : Ideal (𝓞 F)) (hneDen : origDen ≠ ⊥)
    (clear : ∀ i j, IdealClears origDen (original i j))
    (origHeight : ∀ (σ : F →ₐ[ℚ] ℂ) i j, normalizedLogNorm origDen / Real.log 2 +
      Real.logb 2 (max 1 ‖σ (original i j)‖) ≤ H₀)
    (hH : normalizedLogNorm origDen / Real.log 2 ≤ H₀)
    (hOrig : H₀ ≤ (seq i:ℝ) * smoothR (seq i)^origExponent)
    (cost : discCost (enlargedIdeal q places powers) + t * H₀ ≤ -(q : ℝ))
    (σ₀ : F →ₐ[ℚ] ℂ) (hne : conjEmbedding σ₀ ≠ σ₀)
    (X : (F →ₐ[ℚ] ℂ) → EuclideanSpace ℂ (Row m ℓ × Col n m N ℓ))
    (hX : ∀ σ r d, X σ (r,d) = σ (original r d))
    (Z : EuclideanSpace ℂ (Row m ℓ × Col n m N ℓ))
    (hZ : ∀ r d, Z (r,d) = stationIdentity r d)
    (approx : ‖X σ₀ - Z‖ ≤ (2:ℝ)^(-(u^400)) * ‖Z‖)
    (hdense : ∀ v, DenseRange (embed v))
    (ultra : ∀ v, ∀ x y : K v, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (inside : ∀ v, ∀ x : F, ‖embed v x‖ ≤ 1 → x ∈ nodeRing F v.val)
    (hqP : (q : ℝ) ≤ 2 * scale / 3)
    (htwo : ∀ v, (2 : ℝ) ^ (-(q : ℝ)) ≤ ‖embed v ((2 : F) ^ q)‖)
    (coeff : ∀ v, L → K v)
    (fit : ∀ v j, ‖embed v (raw j) - ∑ i, coeff v i * embed v
      (∏ k : Fin t, readMatrix (sample v.val i) (j.1 k, j.2 k))‖ ≤ (2 : ℝ) ^ (-scale)), False := by
  obtain ⟨β,hβ,run⟩ := second_paper_envImaginaryN6 paper hk ha C e fieldBound E countBound hE
  refine ⟨β,hβ,?_⟩
  filter_upwards [run, asymCharge paper hk ha origExponent (e+1),
    (tendsto_natCast_atTop_atTop.comp paper.m_top).eventually (eventually_ge_atTop fieldBound)]
    with i source charge hField
  intro stage t q digits B u F L I H fF nf fL fI dI fH dH A ρ m n N ℓ hs hu targets data plane complete extend cat terminal
    sizes hwidth hn hN hgrid budget hC hB hd places ne scale prime hprime hover hf hl hc htall hq height hh radius heqr hw hw'
    fw imaginary hplaces raw sample sampleEnv M hm hx exponent higher model hdim hdims
    powers nonzero K nK embed hint hunit b hb hP original hA H₀ origDen hneDen clear origHeight hH hOrig cost σ₀ hne
    X hX Z hZ approx hdense ultra inside hqP htwo coeff fit
  have hfield : (Module.finrank ℚ F:ℝ) + Q484.Division.rootDiscr F ≤ (seq i:ℝ)^(e+1) := by
    rw [pow_succ, mul_comm]
    exact hf.trans (mul_le_mul_of_nonneg_right hField (by positivity))
  let d := Fintype.card (sliceData n m N ℓ)
  have hU : 40 ≤ stage := by exact_mod_cast hu
  obtain ⟨hbits,hd',_⟩ := widthExtras hdims hdim hU
  have hcharge := charge (m*ℓ) d (Fintype.card (F →ₐ[ℚ] ℂ)) H₀ Z hbits hd'
    (fieldExtras hfield) hOrig (by intro r l; rw [hZ,stationIdentity]; split <;> simp)
  let target : Matrix (Row m ℓ) (Col n m N ℓ) ℝ := Matrix.of fun r l => (stationIdentity r l).re
  have entry (r l) : (target r l : ℂ) = stationIdentity r l := by
    simp only [target,Matrix.of_apply,stationIdentity]
    split <;> simp
  have hentry (r l) : ‖(target r l : ℂ)‖ ≤ 1 := by
    rw [entry,stationIdentity]
    split <;> simp
  have href (j : StationStreams (m*ℓ) d t) :
      (identityPower (m*ℓ) d t ∘ streamEntries (m*ℓ) d t) j =
        ∏ k, target (j.1 k) (j.2 k) := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_prod]
    simpa only [Function.comp_apply,entry] using stream_identity_prod j
  obtain ⟨env,size⟩ := joint_sample original origDen hneDen clear H₀ origHeight hH X hX
  have hl₂ : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne'
  have h1 : 1 ≤ u := by unfold u; exact_mod_cast (by omega : 1 ≤ stage)
  exact source (F:=F) (L:=L) (I:=I) (H:=H) A ρ m n N ℓ hs hu targets data plane complete extend cat terminal
    sizes hwidth hn hN hgrid budget hC hB hd places scale prime hover hf hl hc htall hq height hh radius heqr hw hw'
    fw imaginary hplaces raw sample sampleEnv M hm hx exponent higher model ((2:ℝ)^(-(u^390)))
    powers nonzero K embed hint hunit b hb hP original hA (H₀ * Real.log 2) env
    (by simpa only [mul_div_cancel_right₀ _ hl₂] using cost) σ₀ hne
    target href hentry X hX Z (fun r l => (hZ r l).trans (entry r l).symm)
    (1 + Real.sqrt (Fintype.card (Row m ℓ × Col n m N ℓ)) * (2 : ℝ)^H₀)
    (le_add_of_nonneg_right (by positivity)) (fun σ => (size σ).trans (le_add_of_nonneg_left zero_le_one))
    approx hcharge hdense ultra inside hqP htwo coeff fit
    (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (neg_le_neg (pow_le_pow_right₀ h1 (by decide : 380 ≤ 390))))


end Q484.Unnumbered20
end

section
open Q484.Local
open Filter Q484.MovingCompare Q484.Scales
namespace Q484.Unnumbered20
open Q484.ExtensionsFull
open scoped NumberField
open Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper
open Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Real
open scoped Classical
set_option maxHeartbeats 9500000
set_option maxRecDepth 8192


open Q484.Perimeter
open NumberField Q484.Division
theorem second_bothImaginaryN6
    {seq D : ℕ → ℕ} (paper : PaperScale seq D) {k : ℕ} (hk : 0 < k) {a : ℝ} (ha : 0 < a) (C e : ℕ)
    (fieldBound E countBound : ℝ) (hE : 0 ≤ E) (prime : ℕ) [Fact prime.Prime] (E₀ : ℝ) :
    ∃ β : ℝ, 0 < β ∧
    ∀ᶠ i in atTop,
    let stage := auxU k (seq i)
    let t := stage^100
    let q := upperQ a (seq i) (D i)

    let digits : ℕ := 2^stage
    let B := (2:ℝ)^((seq i)^C)
    let u := (stage : ℝ)
    ∀ {F L I H : Type} [Field F] [NumberField F] [Fintype L] [Fintype I] [DecidableEq I] [Fintype H] [DecidableEq H] (A ρ m n N ℓ : ℕ)
    (hs : 0 < m*ℓ) (hu : 40 ≤ (stage : ℝ))
    (targets : Set ImageTarget) (data : ∀ T ∈ targets, InjectivePlacementN6 T)
    (plane : Q484.HeightFull.N6Plane) (complete : Set ImageTarget)
    (extend : ∀ T ∈ complete, ∀ (S : Type) [Fintype S] (q : S → T.Y),
      ∃ U ∈ targets, ∃ p : S → U.Y,
        (∀ i j, U.dist (p i) (p j) = T.dist (q i) (q j)) ∧
        ∀ (D : S → Type) (fin : ∀ i, Fintype (D i)) (V : (∀ i, D i) → ℂ),
          V ≠ 0 → @ImageTarget.cost U S _ p D fin V = @ImageTarget.cost T S _ q D fin V)
    (cat : ∀ T ∈ targets, ∃ _m : MetricSpace T.Y, CompleteSpace T.Y ∧ Nonempty T.Y ∧
      (∀ u v, T.dist u v = dist u v) ∧
      ∀ u v : T.Y, ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∃ w : T.Y, ∀ a : T.Y,
        dist w a ^ 2 ≤ (1-t)*dist u a ^ 2 + t*dist v a ^ 2 - t*(1-t)*dist u v ^ 2) (terminal : n6BoundaryIntegral complete)
    (sizes : PackedWidths A (Fintype.card I) (Fintype.card H) (m*ℓ)
      (Fintype.card (sliceData n m N ℓ)) stage)
    (hwidth : ρ ≤ ⌊(A:ℝ)*Fintype.card I*Fintype.card H*((stage : ℝ)^500)⁻¹⌋₊)
    (hn : 0 < n) (hN : 2^ℓ ≤ N) (hgrid : n * N^m ≤ 2^(stage/2))
    (budget : ℝ) (hC : 1 ≤ budget) (hB : budget + 2 / (2 : ℝ)^digits ≤ B)
    (hd : budget ≤ 2^digits)
    (places : Finset (Ideal (𝓞 F))) [Nonempty (↥places × L × (F →ₐ[ℚ] ℂ))]
    (scale : ℝ)
    (scaleEq : scale = precision a (seq i) (D i))
    (hover : ∀ v ∈ places, v.LiesOver (Ideal.span {(prime : ℤ)}))
    (hf : (Module.finrank ℚ F:ℝ) + Q484.Division.rootDiscr F ≤ fieldBound*(seq i:ℝ)^e)
    (hl : (Fintype.card L:ℝ) ≤ (2:ℝ)^(countBound*u))
    (hc : Fintype.card (Row m ℓ × Col n m N ℓ) ≤ 2^(3*stage))
    (htall : (seq i:ℝ) ≤ scale) (hq : (q:ℝ) ≤ scale)
    (height : ℝ) (hh : height ≤ scale * smoothR (seq i)^E)
    (radius : ℝ) (heqr : radius = smoothR (seq i))
    (hw : (2 : ℝ)^(scale * radius^(β + 0 + 2)) + 2 / (2 : ℝ)^digits ≤ B)
    (hw' : (2 : ℝ)^(scale * radius^(β + 0 + 2)) ≤ 2^digits)
    (fw : Q484.Local.complexBallApproximation F)
    (imaginary : ∀ σ : F →ₐ[ℚ] ℂ, conjEmbedding σ ≠ σ)
    (hplaces : ∀ v ∈ places, v.IsMaximal)
    (raw : ((Fin t → Row m ℓ) × (Fin t → Col n m N ℓ)) → F)
    (sample : Ideal (𝓞 F) → L → SliceArray n m N ℓ F)
    (sampleEnv : ∀ v ∈ places, ∀ i, jointEnvelope
      (fun z => ∃ j, readMatrix (sample v i) j = z) (height * Real.log 2))
    (M : ℝ) (hm : M = Real.sqrt (Fintype.card (Row m ℓ × Col n m N ℓ)) * (2:ℝ)^height)
    (hx : ∀ v ∈ places, ∀ i (σ : F →ₐ[ℚ] ℂ) a b, ‖σ (sample v i a b)‖ ≤ M)
    (exponent : ℝ) (higher : β + 0 + 3 < exponent)
    (model : ∀ v ∈ places, ∀ i (σ : F →ₐ[ℚ] ℂ), 
      RegisterModel H I n m N ℓ A digits ρ B budget
        ((2 : ℝ) ^ (-(scale * radius ^ exponent))) ((sample v i).map σ))
    (hdim : 0 < Fintype.card (sliceData n m N ℓ))
    (hdims : ((m*ℓ : ℕ):ℝ) + logb 2 (Fintype.card (sliceData n m N ℓ)) ≤ (stage:ℝ)/2)
    (nonzero : ∀ v ∈ places, v ≠ ⊥)
    (K : ↥places → Type) [∀ v, NormedField (K v)] (embed : ∀ v, F →+* K v)
    (hint : ∀ v, ∀ z : 𝓞 F, ‖embed v (algebraMap (𝓞 F) F z)‖ ≤ 1)
    (hunit : ∀ v, ∀ z : 𝓞 F, z ∉ v.val → ‖embed v (algebraMap (𝓞 F) F z)‖ = 1)
    (hnorm : ∀ v, ‖embed v (prime : F)‖ = (prime : ℝ)⁻¹)
    (weight : (D i : ℝ)^(-a) ≤ ∑ v ∈ places, (((Ideal.span {(prime : ℤ)}).ramificationIdx' v *
      (Ideal.span {(prime : ℤ)}).inertiaDeg' v : ℕ) : ℝ) / (Module.finrank ℚ F : ℝ))
    (original : Matrix (Row m ℓ) (Col n m N ℓ) F)
    (hA : ∀ j, raw j = ∏ k, original (j.1 k) (j.2 k)) (H₀ : ℝ)
    (origDen : Ideal (𝓞 F)) (hneDen : origDen ≠ ⊥)
    (clear : ∀ i j, IdealClears origDen (original i j))
    (origHeight : ∀ (σ : F →ₐ[ℚ] ℂ) i j, normalizedLogNorm origDen / Real.log 2 +
      Real.logb 2 (max 1 ‖σ (original i j)‖) ≤ H₀)
    (hH : normalizedLogNorm origDen / Real.log 2 ≤ H₀)
    (hOrig : H₀ ≤ (seq i:ℝ) * smoothR (seq i)^E₀)

    (σ₀ : F →ₐ[ℚ] ℂ) (hne : conjEmbedding σ₀ ≠ σ₀)
    (X : (F →ₐ[ℚ] ℂ) → EuclideanSpace ℂ (Row m ℓ × Col n m N ℓ))
    (hX : ∀ σ r d, X σ (r,d) = σ (original r d))
    (Z : EuclideanSpace ℂ (Row m ℓ × Col n m N ℓ))
    (hZ : ∀ r d, Z (r,d) = stationIdentity r d)
    (approx : ‖X σ₀ - Z‖ ≤ (2:ℝ)^(-(u^400)) * ‖Z‖)
    (hdense : ∀ v, DenseRange (embed v))
    (ultra : ∀ v, ∀ x y : K v, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (inside : ∀ v, ∀ x : F, ‖embed v x‖ ≤ 1 → x ∈ nodeRing F v.val)

    (htwo : ∀ v, (2 : ℝ) ^ (-(q : ℝ)) ≤ ‖embed v ((2 : F) ^ q)‖)
    (coeff : ∀ v, L → K v)
    (fit : ∀ v j, ‖embed v (raw j) - ∑ i, coeff v i * embed v
      (∏ k : Fin t, readMatrix (sample v.val i) (j.1 k, j.2 k))‖ ≤ (2 : ℝ) ^ (-scale)), False := by
  obtain ⟨β,hβ,run⟩ := second_relativeImaginaryN6 paper hk ha C e fieldBound E countBound E₀ hE
  refine ⟨β,hβ,?_⟩
  filter_upwards [run, asymOriginal paper hk ha prime (e+1) E₀,
    (tendsto_natCast_atTop_atTop.comp paper.m_top).eventually (eventually_ge_atTop fieldBound)]
    with i source bound large
  intro stage t q digits B u F L I H fF nf fL fI dI fH dH A ρ m n N ℓ hs hu targets data plane complete extend cat terminal
    sizes hwidth hn hN hgrid budget hC hB hd places ne scale scaleEq hover hf hl hc htall hq height hh radius heqr hw hw'
    fw imaginary hplaces raw sample sampleEnv M hm hx exponent higher model hdim hdims
    nonzero K nK embed hint hunit hnorm weight original hA H₀ origDen hneDen clear origHeight hH hOrig σ₀ hne
    X hX Z hZ approx hdense ultra inside htwo coeff fit
  subst scale
  change fieldBound ≤ (seq i : ℝ) at large
  have hfield := hf.trans (mul_le_mul_of_nonneg_right large (pow_nonneg (Nat.cast_nonneg _) e))
  rw [← pow_succ'] at hfield
  obtain ⟨hp,hqP,base⟩ := bound F H₀ ((D i : ℝ)^(-a)) hfield hOrig le_rfl
  have hl₂ : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne'
  obtain ⟨powers,b,hb,hP,cost⟩ := original_prime_data prime q t places hplaces nonzero hover
    K embed hnorm (precision a (seq i) (D i)) (H₀ * Real.log 2) ((D i : ℝ)^(-a)) hp weight
    (by simpa only [mul_div_cancel_right₀ _ hl₂] using base)
  rw [mul_div_cancel_right₀ _ hl₂] at cost
  exact source (F:=F) (L:=L) (I:=I) (H:=H) A ρ m n N ℓ hs hu targets data plane complete extend cat terminal
    sizes hwidth hn hN hgrid budget hC hB hd places (precision a (seq i) (D i)) prime hover hf hl hc htall hq height hh radius heqr hw hw'
    fw imaginary hplaces raw sample sampleEnv M hm hx exponent higher model hdim hdims
    powers nonzero K embed hint hunit b hb hP original hA H₀ origDen hneDen clear origHeight hH hOrig cost σ₀ hne
    X hX Z hZ approx hdense ultra inside hqP htwo coeff fit


end Q484.Unnumbered20
end

section
open Q484.Local
open Filter Q484.MovingCompare Q484.Scales
namespace Q484.Unnumbered20
open Q484.ExtensionsFull
open scoped NumberField
open Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper
open Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Real
open scoped Classical
set_option maxHeartbeats 9500000
set_option maxRecDepth 8192


open Q484.Perimeter
open NumberField Q484.Division
theorem second_symbolsImaginaryN6
    {seq D : ℕ → ℕ} (paper : PaperScale seq D) {k : ℕ} (hk : 0 < k) {a : ℝ} (ha : 0 < a) (power e : ℕ)
    (fieldBound E countBound : ℝ) (hE : 0 ≤ E) (prime : ℕ) [Fact prime.Prime] (E₀ : ℝ) :
    ∃ C : ℕ, ∃ β : ℝ, 0 < β ∧
    ∀ᶠ i in atTop,
    let stage := auxU k (seq i)
    let t := stage^100
    let q := upperQ a (seq i) (D i)

    let digits : ℕ := 2^stage
    let B := (2:ℝ)^((seq i)^C)
    let u := (stage : ℝ)
    ∀ {F L I H : Type} [Field F] [NumberField F] [Fintype L] [Fintype I] [DecidableEq I] [Fintype H] [DecidableEq H] (A ρ m n N ℓ : ℕ)
    (hs : 0 < m*ℓ) (hu : 40 ≤ (stage : ℝ))
    (targets : Set ImageTarget) (data : ∀ T ∈ targets, InjectivePlacementN6 T)
    (plane : Q484.HeightFull.N6Plane) (complete : Set ImageTarget)
    (extend : ∀ T ∈ complete, ∀ (S : Type) [Fintype S] (q : S → T.Y),
      ∃ U ∈ targets, ∃ p : S → U.Y,
        (∀ i j, U.dist (p i) (p j) = T.dist (q i) (q j)) ∧
        ∀ (D : S → Type) (fin : ∀ i, Fintype (D i)) (V : (∀ i, D i) → ℂ),
          V ≠ 0 → @ImageTarget.cost U S _ p D fin V = @ImageTarget.cost T S _ q D fin V)
    (cat : ∀ T ∈ targets, ∃ _m : MetricSpace T.Y, CompleteSpace T.Y ∧ Nonempty T.Y ∧
      (∀ u v, T.dist u v = dist u v) ∧
      ∀ u v : T.Y, ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∃ w : T.Y, ∀ a : T.Y,
        dist w a ^ 2 ≤ (1-t)*dist u a ^ 2 + t*dist v a ^ 2 - t*(1-t)*dist u v ^ 2) (terminal : n6BoundaryIntegral complete)
    (sizes : PackedWidths A (Fintype.card I) (Fintype.card H) (m*ℓ)
      (Fintype.card (sliceData n m N ℓ)) stage)
    (hwidth : ρ ≤ ⌊(A:ℝ)*Fintype.card I*Fintype.card H*((stage : ℝ)^500)⁻¹⌋₊)
    (hn : 0 < n) (hN : 2^ℓ ≤ N) (hgrid : n * N^m ≤ 2^(stage/2))
    (budget : ℝ) (hC : 1 ≤ budget) (hcap : budget ≤ (2:ℝ)^((seq i)^power))
    (places : Finset (Ideal (𝓞 F))) [Nonempty (↥places × L × (F →ₐ[ℚ] ℂ))]
    (scale : ℝ)
    (scaleEq : scale = precision a (seq i) (D i))
    (hover : ∀ v ∈ places, v.LiesOver (Ideal.span {(prime : ℤ)}))
    (hf : (Module.finrank ℚ F:ℝ) + Q484.Division.rootDiscr F ≤ fieldBound*(seq i:ℝ)^e)
    (hl : (Fintype.card L:ℝ) ≤ (2:ℝ)^(countBound*u))
    (height : ℝ) (hh : height ≤ scale * smoothR (seq i)^E)
    (radius : ℝ) (heqr : radius = smoothR (seq i))
    (fw : Q484.Local.complexBallApproximation F)
    (imaginary : ∀ σ : F →ₐ[ℚ] ℂ, conjEmbedding σ ≠ σ)
    (hplaces : ∀ v ∈ places, v.IsMaximal)
    (raw : ((Fin t → Row m ℓ) × (Fin t → Col n m N ℓ)) → F)
    (sample : Ideal (𝓞 F) → L → SliceArray n m N ℓ F)
    (sampleEnv : ∀ v ∈ places, ∀ i, jointEnvelope
      (fun z => ∃ j, readMatrix (sample v i) j = z) (height * Real.log 2))
    (M : ℝ) (hm : M = Real.sqrt (Fintype.card (Row m ℓ × Col n m N ℓ)) * (2:ℝ)^height)
    (hx : ∀ v ∈ places, ∀ i (σ : F →ₐ[ℚ] ℂ) a b, ‖σ (sample v i a b)‖ ≤ M)
    (exponent : ℝ) (higher : β + 0 + 3 < exponent)
    (model : ∀ v ∈ places, ∀ i (σ : F →ₐ[ℚ] ℂ), 
      RegisterModel H I n m N ℓ A digits ρ B budget
        ((2 : ℝ) ^ (-(scale * radius ^ exponent))) ((sample v i).map σ))
    (hdim : 0 < Fintype.card (sliceData n m N ℓ))
    (hdims : ((m*ℓ : ℕ):ℝ) + logb 2 (Fintype.card (sliceData n m N ℓ)) ≤ (stage:ℝ)/2)
    (nonzero : ∀ v ∈ places, v ≠ ⊥)
    (K : ↥places → Type) [∀ v, NormedField (K v)] (embed : ∀ v, F →+* K v)
    (hint : ∀ v, ∀ z : 𝓞 F, ‖embed v (algebraMap (𝓞 F) F z)‖ ≤ 1)
    (hunit : ∀ v, ∀ z : 𝓞 F, z ∉ v.val → ‖embed v (algebraMap (𝓞 F) F z)‖ = 1)
    (hnorm : ∀ v, ‖embed v (prime : F)‖ = (prime : ℝ)⁻¹)
    (weight : (D i : ℝ)^(-a) ≤ ∑ v ∈ places, (((Ideal.span {(prime : ℤ)}).ramificationIdx' v *
      (Ideal.span {(prime : ℤ)}).inertiaDeg' v : ℕ) : ℝ) / (Module.finrank ℚ F : ℝ))
    (original : Matrix (Row m ℓ) (Col n m N ℓ) F)
    (hA : ∀ j, raw j = ∏ k, original (j.1 k) (j.2 k)) (H₀ : ℝ)
    (origDen : Ideal (𝓞 F)) (hneDen : origDen ≠ ⊥)
    (clear : ∀ i j, IdealClears origDen (original i j))
    (origHeight : ∀ (σ : F →ₐ[ℚ] ℂ) i j, normalizedLogNorm origDen / Real.log 2 +
      Real.logb 2 (max 1 ‖σ (original i j)‖) ≤ H₀)
    (hH : normalizedLogNorm origDen / Real.log 2 ≤ H₀)
    (hOrig : H₀ ≤ (seq i:ℝ) * smoothR (seq i)^E₀)

    (σ₀ : F →ₐ[ℚ] ℂ) (hne : conjEmbedding σ₀ ≠ σ₀)
    (X : (F →ₐ[ℚ] ℂ) → EuclideanSpace ℂ (Row m ℓ × Col n m N ℓ))
    (hX : ∀ σ r d, X σ (r,d) = σ (original r d))
    (Z : EuclideanSpace ℂ (Row m ℓ × Col n m N ℓ))
    (hZ : ∀ r d, Z (r,d) = stationIdentity r d)
    (approx : ‖X σ₀ - Z‖ ≤ (2:ℝ)^(-(u^400)) * ‖Z‖)
    (hdense : ∀ v, DenseRange (embed v))
    (ultra : ∀ v, ∀ x y : K v, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (inside : ∀ v, ∀ x : F, ‖embed v x‖ ≤ 1 → x ∈ nodeRing F v.val)

    (htwo : ∀ v, (2 : ℝ) ^ (-(q : ℝ)) ≤ ‖embed v ((2 : F) ^ q)‖)
    (coeff : ∀ v, L → K v)
    (fit : ∀ v j, ‖embed v (raw j) - ∑ i, coeff v i * embed v
      (∏ k : Fin t, readMatrix (sample v.val i) (j.1 k, j.2 k))‖ ≤ (2 : ℝ) ^ (-scale)), False := by
  obtain ⟨C,symbols⟩ := asymSymbols paper hk a 0 0 (max 2 power)
  obtain ⟨β,hβ,run⟩ := second_bothImaginaryN6 paper hk ha C e fieldBound E countBound hE prime E₀
  refine ⟨C,β,hβ,?_⟩
  filter_upwards [run, symbols, paper.precision_square a (β + 0 + 2),
    paper.upper_envelope hk ha E₀, paper.m_top.eventually (eventually_gt_atTop 0),
    paper.D_top.eventually (eventually_gt_atTop 0)] with i source sym hsq upper hm₀ hd₀
  intro stage t q digits B u F L I H fF nf fL fI dI fH dH A ρ m n N ℓ hs hu targets data plane complete extend cat terminal
    sizes hwidth hn hN hgrid budget hC hcap places ne scale scaleEq hover hf hl height hh radius heqr
    fw imaginary hplaces raw sample sampleEnv M hm hx exponent higher model hdim hdims
    nonzero K nK embed hint hunit hnorm weight original hA H₀ origDen hneDen clear origHeight hH hOrig σ₀ hne
    X hX Z hZ approx hdense ultra inside htwo coeff fit
  subst scale radius
  have hc := sampleEntryCard hdim hdims
  have hq₀ := upperQ_precision hm₀ hd₀ ha upper.2.1
  have hq : (q:ℝ) ≤ precision a (seq i) (D i) := by
    change 3 * (q:ℝ) ≤ _ at hq₀
    linarith only [hq₀, Nat.cast_nonneg (α := ℝ) q]
  have htall : (seq i:ℝ) ≤ precision a (seq i) (D i) :=
    le_mul_of_one_le_right (Nat.cast_nonneg _) (Real.one_le_rpow
      (by exact_mod_cast (show 1 ≤ D i from hd₀)) (by positivity))
  obtain ⟨_,_,_,_,cap⟩ := sym
  have hm₁ : 1 ≤ seq i := hm₀
  obtain ⟨hB,hd⟩ := cap budget (hcap.trans (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
    (pow_le_pow_right₀ hm₁ (le_max_right 2 power))))
  have htrace : (2 : ℝ)^(precision a (seq i) (D i) * smoothR (seq i)^(β + 0 + 2)) ≤
      (2 : ℝ)^(seq i ^ max 2 power) := by
    rw [← Real.rpow_natCast (2 : ℝ) (seq i ^ max 2 power), Nat.cast_pow]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (hsq.trans (pow_le_pow_right₀ (by exact_mod_cast hm₁) (le_max_left 2 power)))
  obtain ⟨hw,hw'⟩ := cap _ htrace
  exact source (F:=F) (L:=L) (I:=I) (H:=H) A ρ m n N ℓ hs hu targets data plane complete extend cat terminal
    sizes hwidth hn hN hgrid budget hC hB hd places (precision a (seq i) (D i)) rfl hover hf hl hc htall hq height hh
    (smoothR (seq i)) rfl hw hw' fw imaginary hplaces raw sample sampleEnv M hm hx exponent higher model hdim hdims
    nonzero K embed hint hunit hnorm weight original hA H₀ origDen hneDen clear origHeight hH hOrig σ₀ hne
    X hX Z hZ approx hdense ultra inside htwo coeff fit


end Q484.Unnumbered20
end

section
open Q484.Local
open Filter Q484.MovingCompare Q484.Scales
namespace Q484.Unnumbered20
open Q484.ExtensionsFull
open scoped NumberField
open Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper
open Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Real
open scoped Classical
set_option maxHeartbeats 9500000
set_option maxRecDepth 8192


open Q484.Perimeter
open NumberField Q484.Division
theorem second_samplesImaginaryN6
    {seq D : ℕ → ℕ} (paper : PaperScale seq D) {k : ℕ} (hk : 0 < k) {a : ℝ} (ha : 0 < a) (power e : ℕ)
    (fieldBound E countBound : ℝ) (hE : 0 ≤ E) (prime : ℕ) [Fact prime.Prime] (E₀ : ℝ) :
    ∃ C : ℕ, ∃ β : ℝ, 0 < β ∧
    ∀ᶠ i in atTop,
    let stage := auxU k (seq i)
    let t := stage^100
    let q := upperQ a (seq i) (D i)

    let digits : ℕ := 2^stage
    let B := (2:ℝ)^((seq i)^C)
    let u := (stage : ℝ)
    ∀ {F L I H : Type} [Field F] [NumberField F] [Fintype L] [Fintype I] [DecidableEq I] [Fintype H] [DecidableEq H] (A ρ m n N ℓ : ℕ)
    (hs : 0 < m*ℓ) (hu : 40 ≤ (stage : ℝ))
    (targets : Set ImageTarget) (data : ∀ T ∈ targets, InjectivePlacementN6 T)
    (plane : Q484.HeightFull.N6Plane) (complete : Set ImageTarget)
    (extend : ∀ T ∈ complete, ∀ (S : Type) [Fintype S] (q : S → T.Y),
      ∃ U ∈ targets, ∃ p : S → U.Y,
        (∀ i j, U.dist (p i) (p j) = T.dist (q i) (q j)) ∧
        ∀ (D : S → Type) (fin : ∀ i, Fintype (D i)) (V : (∀ i, D i) → ℂ),
          V ≠ 0 → @ImageTarget.cost U S _ p D fin V = @ImageTarget.cost T S _ q D fin V)
    (cat : ∀ T ∈ targets, ∃ _m : MetricSpace T.Y, CompleteSpace T.Y ∧ Nonempty T.Y ∧
      (∀ u v, T.dist u v = dist u v) ∧
      ∀ u v : T.Y, ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∃ w : T.Y, ∀ a : T.Y,
        dist w a ^ 2 ≤ (1-t)*dist u a ^ 2 + t*dist v a ^ 2 - t*(1-t)*dist u v ^ 2) (terminal : n6BoundaryIntegral complete)
    (sizes : PackedWidths A (Fintype.card I) (Fintype.card H) (m*ℓ)
      (Fintype.card (sliceData n m N ℓ)) stage)
    (hwidth : ρ ≤ ⌊(A:ℝ)*Fintype.card I*Fintype.card H*((stage : ℝ)^500)⁻¹⌋₊)
    (hn : 0 < n) (hN : 2^ℓ ≤ N) (hgrid : n * N^m ≤ 2^(stage/2))
    (budget : ℝ) (hC : 1 ≤ budget) (hcap : budget ≤ (2:ℝ)^((seq i)^power))
    (places : Finset (Ideal (𝓞 F))) [Nonempty (↥places × L × (F →ₐ[ℚ] ℂ))]
    (scale : ℝ)
    (scaleEq : scale = precision a (seq i) (D i))
    (hover : ∀ v ∈ places, v.LiesOver (Ideal.span {(prime : ℤ)}))
    (hf : (Module.finrank ℚ F:ℝ) + Q484.Division.rootDiscr F ≤ fieldBound*(seq i:ℝ)^e)
    (hl : (Fintype.card L:ℝ) ≤ (2:ℝ)^(countBound*u))
    (height : ℝ) (hh : height ≤ scale * smoothR (seq i)^E)
    (radius : ℝ) (heqr : radius = smoothR (seq i))
    (fw : Q484.Local.complexBallApproximation F)
    (imaginary : ∀ σ : F →ₐ[ℚ] ℂ, conjEmbedding σ ≠ σ)
    (hplaces : ∀ v ∈ places, v.IsMaximal)
    (raw : ((Fin t → Row m ℓ) × (Fin t → Col n m N ℓ)) → F)
    (sample : Ideal (𝓞 F) → L → SliceArray n m N ℓ F)
    (den : Ideal (𝓞 F) → L → Ideal (𝓞 F))
    (den_ne : ∀ v ∈ places, ∀ i, den v i ≠ ⊥)
    (den_clear : ∀ v ∈ places, ∀ i a b, IdealClears (den v i) (sample v i a b))
    (arch : ∀ v ∈ places, ∀ i (σ : F →ₐ[ℚ] ℂ) a b, normalizedLogNorm (den v i) / Real.log 2 +
      Real.logb 2 (max 1 ‖σ (sample v i a b)‖) ≤ height)
    (den_bound : ∀ v ∈ places, ∀ i, normalizedLogNorm (den v i) / Real.log 2 ≤ height)
    (exponent : ℝ) (higher : β + 0 + 3 < exponent)
    (model : ∀ v ∈ places, ∀ i (σ : F →ₐ[ℚ] ℂ), 
      RegisterModel H I n m N ℓ A digits ρ B budget
        ((2 : ℝ) ^ (-(scale * radius ^ exponent))) ((sample v i).map σ))
    (hdim : 0 < Fintype.card (sliceData n m N ℓ))
    (hdims : ((m*ℓ : ℕ):ℝ) + logb 2 (Fintype.card (sliceData n m N ℓ)) ≤ (stage:ℝ)/2)
    (nonzero : ∀ v ∈ places, v ≠ ⊥)
    (K : ↥places → Type) [∀ v, NormedField (K v)] (embed : ∀ v, F →+* K v)
    (hint : ∀ v, ∀ z : 𝓞 F, ‖embed v (algebraMap (𝓞 F) F z)‖ ≤ 1)
    (hunit : ∀ v, ∀ z : 𝓞 F, z ∉ v.val → ‖embed v (algebraMap (𝓞 F) F z)‖ = 1)
    (hnorm : ∀ v, ‖embed v (prime : F)‖ = (prime : ℝ)⁻¹)
    (weight : (D i : ℝ)^(-a) ≤ ∑ v ∈ places, (((Ideal.span {(prime : ℤ)}).ramificationIdx' v *
      (Ideal.span {(prime : ℤ)}).inertiaDeg' v : ℕ) : ℝ) / (Module.finrank ℚ F : ℝ))
    (original : Matrix (Row m ℓ) (Col n m N ℓ) F)
    (hA : ∀ j, raw j = ∏ k, original (j.1 k) (j.2 k)) (H₀ : ℝ)
    (origDen : Ideal (𝓞 F)) (hneDen : origDen ≠ ⊥)
    (clear : ∀ i j, IdealClears origDen (original i j))
    (origHeight : ∀ (σ : F →ₐ[ℚ] ℂ) i j, normalizedLogNorm origDen / Real.log 2 +
      Real.logb 2 (max 1 ‖σ (original i j)‖) ≤ H₀)
    (hH : normalizedLogNorm origDen / Real.log 2 ≤ H₀)
    (hOrig : H₀ ≤ (seq i:ℝ) * smoothR (seq i)^E₀)

    (σ₀ : F →ₐ[ℚ] ℂ) (hne : conjEmbedding σ₀ ≠ σ₀)
    (X : (F →ₐ[ℚ] ℂ) → EuclideanSpace ℂ (Row m ℓ × Col n m N ℓ))
    (hX : ∀ σ r d, X σ (r,d) = σ (original r d))
    (Z : EuclideanSpace ℂ (Row m ℓ × Col n m N ℓ))
    (hZ : ∀ r d, Z (r,d) = stationIdentity r d)
    (approx : ‖X σ₀ - Z‖ ≤ (2:ℝ)^(-(u^400)) * ‖Z‖)
    (hdense : ∀ v, DenseRange (embed v))
    (ultra : ∀ v, ∀ x y : K v, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (inside : ∀ v, ∀ x : F, ‖embed v x‖ ≤ 1 → x ∈ nodeRing F v.val)

    (htwo : ∀ v, (2 : ℝ) ^ (-(q : ℝ)) ≤ ‖embed v ((2 : F) ^ q)‖)
    (coeff : ∀ v, L → K v)
    (fit : ∀ v j, ‖embed v (raw j) - ∑ i, coeff v i * embed v
      (∏ k : Fin t, readMatrix (sample v.val i) (j.1 k, j.2 k))‖ ≤ (2 : ℝ) ^ (-scale)), False := by

  obtain ⟨C,β,hβ,run⟩ := second_symbolsImaginaryN6 paper hk ha power e fieldBound E countBound hE prime E₀
  refine ⟨C,β,hβ,?_⟩
  filter_upwards [run] with i source
  intro stage t q digits B u F L I H fF nf fL fI dI fH dH A ρ m n N ℓ hs hu targets data plane complete extend cat terminal
    sizes hwidth hn hN hgrid budget hC hcap places ne scale scaleEq hover hf hl height hh radius heqr
    fw imaginary hplaces raw sample den den_ne den_clear arch den_bound exponent higher model hdim hdims
    nonzero K nK embed hint hunit hnorm weight original hA H₀ origDen hneDen clear origHeight hH hOrig σ₀ hne
    X hX Z hZ approx hdense ultra inside htwo coeff fit

  have hsample (v) (hv : v ∈ places) (j : L) :=
    second_sample_heightN6 (sample v j) (den v j) (den_ne v hv j) (den_clear v hv j)
      height (arch v hv j) (den_bound v hv j)
  exact source (F:=F) (L:=L) (I:=I) (H:=H) A ρ m n N ℓ hs hu targets data plane complete extend cat terminal
    sizes hwidth hn hN hgrid budget hC hcap places scale scaleEq hover hf hl height hh radius heqr
    fw imaginary hplaces raw sample (fun v hv j => (hsample v hv j).1) _ rfl
    (fun v hv j => (hsample v hv j).2) exponent higher model hdim hdims
    nonzero K embed hint hunit hnorm weight original hA H₀ origDen hneDen clear origHeight hH hOrig σ₀ hne
    X hX Z hZ approx hdense ultra inside htwo coeff fit


end Q484.Unnumbered20
end

section
open Q484.Local
open Filter Q484.MovingCompare Q484.Scales
namespace Q484.Unnumbered20
open Q484.ExtensionsFull
open scoped NumberField
open Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper
open Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Real
open scoped Classical
set_option maxHeartbeats 9500000
set_option maxRecDepth 8192


open Q484.Perimeter
open NumberField Q484.Division
theorem secondCanonicalImaginaryN6
    {seq D : ℕ → ℕ} (paper : PaperScale seq D) {k : ℕ} (hk : 0 < k) {a : ℝ} (ha : 0 < a) (power e : ℕ)
    (fieldBound E countBound : ℝ) (hE : 0 ≤ E) (prime : ℕ) [Fact prime.Prime] (E₀ : ℝ) :
    ∃ C : ℕ, ∃ β : ℝ, 0 < β ∧
    ∀ᶠ i in atTop,
    let stage := auxU k (seq i)
    let t := stage^100
    let q := upperQ a (seq i) (D i)

    let digits : ℕ := 2^stage
    let B := (2:ℝ)^((seq i)^C)
    let u := (stage : ℝ)
    ∀ {F L I H : Type} [Field F] [NumberField F] [Fintype L] [Fintype I] [DecidableEq I] [Fintype H] [DecidableEq H] (A ρ m n N ℓ : ℕ)
    (hs : 0 < m*ℓ) (hu : 40 ≤ (stage : ℝ))
    (ext : n6InjectiveExtension) (priced : n6PricedBoundary n6CompleteTargets)
    (flat : ∃ T ∈ n6CompleteTargets, ∃ f : ℝ × ℝ → T.Y,
      ∀ x y, T.dist (f x) (f y) = cartesianLength x y)
    (sizes : PackedWidths A (Fintype.card I) (Fintype.card H) (m*ℓ)
      (Fintype.card (sliceData n m N ℓ)) stage)
    (hwidth : ρ ≤ ⌊(A:ℝ)*Fintype.card I*Fintype.card H*((stage : ℝ)^500)⁻¹⌋₊)
    (hn : 0 < n) (hN : 2^ℓ ≤ N) (hgrid : n * N^m ≤ 2^(stage/2))
    (budget : ℝ) (hC : 1 ≤ budget) (hcap : budget ≤ (2:ℝ)^((seq i)^power))
    (places : Finset (Ideal (𝓞 F))) [Nonempty (↥places × L × (F →ₐ[ℚ] ℂ))]
    (scale : ℝ)
    (scaleEq : scale = precision a (seq i) (D i))
    (hover : ∀ v ∈ places, v.LiesOver (Ideal.span {(prime : ℤ)}))
    (hf : (Module.finrank ℚ F:ℝ) + Q484.Division.rootDiscr F ≤ fieldBound*(seq i:ℝ)^e)
    (hl : (Fintype.card L:ℝ) ≤ (2:ℝ)^(countBound*u))
    (height : ℝ) (hh : height ≤ scale * smoothR (seq i)^E)
    (radius : ℝ) (heqr : radius = smoothR (seq i))
    (fw : Q484.Local.complexBallApproximation F)
    (imaginary : ∀ σ : F →ₐ[ℚ] ℂ, conjEmbedding σ ≠ σ)
    (hplaces : ∀ v ∈ places, v.IsMaximal)
    (raw : ((Fin t → Row m ℓ) × (Fin t → Col n m N ℓ)) → F)
    (sample : Ideal (𝓞 F) → L → SliceArray n m N ℓ F)
    (den : Ideal (𝓞 F) → L → Ideal (𝓞 F))
    (den_ne : ∀ v ∈ places, ∀ i, den v i ≠ ⊥)
    (den_clear : ∀ v ∈ places, ∀ i a b, IdealClears (den v i) (sample v i a b))
    (arch : ∀ v ∈ places, ∀ i (σ : F →ₐ[ℚ] ℂ) a b, normalizedLogNorm (den v i) / Real.log 2 +
      Real.logb 2 (max 1 ‖σ (sample v i a b)‖) ≤ height)
    (den_bound : ∀ v ∈ places, ∀ i, normalizedLogNorm (den v i) / Real.log 2 ≤ height)
    (exponent : ℝ) (higher : β + 0 + 3 < exponent)
    (model : ∀ v ∈ places, ∀ i (σ : F →ₐ[ℚ] ℂ), 
      RegisterModel H I n m N ℓ A digits ρ B budget
        ((2 : ℝ) ^ (-(scale * radius ^ exponent))) ((sample v i).map σ))
    (hdim : 0 < Fintype.card (sliceData n m N ℓ))
    (hdims : ((m*ℓ : ℕ):ℝ) + logb 2 (Fintype.card (sliceData n m N ℓ)) ≤ (stage:ℝ)/2)
    (nonzero : ∀ v ∈ places, v ≠ ⊥)
    (K : ↥places → Type) [∀ v, NormedField (K v)] (embed : ∀ v, F →+* K v)
    (hint : ∀ v, ∀ z : 𝓞 F, ‖embed v (algebraMap (𝓞 F) F z)‖ ≤ 1)
    (hunit : ∀ v, ∀ z : 𝓞 F, z ∉ v.val → ‖embed v (algebraMap (𝓞 F) F z)‖ = 1)
    (hnorm : ∀ v, ‖embed v (prime : F)‖ = (prime : ℝ)⁻¹)
    (weight : (D i : ℝ)^(-a) ≤ ∑ v ∈ places, (((Ideal.span {(prime : ℤ)}).ramificationIdx' v *
      (Ideal.span {(prime : ℤ)}).inertiaDeg' v : ℕ) : ℝ) / (Module.finrank ℚ F : ℝ))
    (original : Matrix (Row m ℓ) (Col n m N ℓ) F)
    (hA : ∀ j, raw j = ∏ k, original (j.1 k) (j.2 k)) (H₀ : ℝ)
    (origDen : Ideal (𝓞 F)) (hneDen : origDen ≠ ⊥)
    (clear : ∀ i j, IdealClears origDen (original i j))
    (origHeight : ∀ (σ : F →ₐ[ℚ] ℂ) i j, normalizedLogNorm origDen / Real.log 2 +
      Real.logb 2 (max 1 ‖σ (original i j)‖) ≤ H₀)
    (hH : normalizedLogNorm origDen / Real.log 2 ≤ H₀)
    (hOrig : H₀ ≤ (seq i:ℝ) * smoothR (seq i)^E₀)

    (σ₀ : F →ₐ[ℚ] ℂ) (hne : conjEmbedding σ₀ ≠ σ₀)
    (X : (F →ₐ[ℚ] ℂ) → EuclideanSpace ℂ (Row m ℓ × Col n m N ℓ))
    (hX : ∀ σ r d, X σ (r,d) = σ (original r d))
    (Z : EuclideanSpace ℂ (Row m ℓ × Col n m N ℓ))
    (hZ : ∀ r d, Z (r,d) = stationIdentity r d)
    (approx : ‖X σ₀ - Z‖ ≤ (2:ℝ)^(-(u^400)) * ‖Z‖)
    (hdense : ∀ v, DenseRange (embed v))
    (ultra : ∀ v, ∀ x y : K v, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (inside : ∀ v, ∀ x : F, ‖embed v x‖ ≤ 1 → x ∈ nodeRing F v.val)

    (htwo : ∀ v, (2 : ℝ) ^ (-(q : ℝ)) ≤ ‖embed v ((2 : F) ^ q)‖)
    (coeff : ∀ v, L → K v)
    (fit : ∀ v j, ‖embed v (raw j) - ∑ i, coeff v i * embed v
      (∏ k : Fin t, readMatrix (sample v.val i) (j.1 k, j.2 k))‖ ≤ (2 : ℝ) ^ (-scale)), False := by
  obtain ⟨C,β,hβ,run⟩ := second_samplesImaginaryN6 paper hk ha power e fieldBound E countBound hE prime E₀
  refine ⟨C,β,hβ,?_⟩
  filter_upwards [run] with i source
  intro stage t q digits B u F L I H fF nf fL fI dI fH dH A ρ m n N ℓ hs hu ext priced flat
  obtain ⟨data,_,terminal⟩ := n6SharedBoundary n6CompleteTargets n6CatTargets n6CatSubset n6CompleteData (n6CanonicalExtension ext) priced
  obtain ⟨plane⟩ := Q484.HeightFull.n6PlanePullback n6CompleteTargets n6CompleteData flat
  refine source (F:=F) (L:=L) (I:=I) (H:=H) A ρ m n N ℓ hs hu n6CatTargets data plane n6CatTargets ?_ (fun _ h => h.2) terminal
  intro T hT S fin q
  exact ⟨T,hT,q,fun _ _ => rfl,fun _ _ _ _ => rfl⟩


end Q484.Unnumbered20
end

section
open Q484.Local
open Filter Q484.MovingCompare Q484.Scales
namespace Q484.Unnumbered20
open Q484.ExtensionsFull
open scoped NumberField
open Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper
open Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Real
open scoped Classical
set_option maxHeartbeats 9500000
set_option maxRecDepth 8192


open Q484.Perimeter
open NumberField Q484.Division
open IsDedekindDomain

theorem secondCompletionImaginaryN6
    {seq D : ℕ → ℕ} (paper : PaperScale seq D) {k : ℕ} (hk : 0 < k) {a : ℝ} (ha : 0 < a) (power e : ℕ)
    (fieldBound E countBound : ℝ) (hE : 0 ≤ E) (prime : ℕ) [Fact prime.Prime] (E₀ : ℝ) :
    ∃ C : ℕ, ∃ β : ℝ, 0 < β ∧
    ∀ᶠ i in atTop,
    let stage := auxU k (seq i)
    let t := stage^100
    let q := upperQ a (seq i) (D i)

    let digits : ℕ := 2^stage
    let B := (2:ℝ)^((seq i)^C)
    let u := (stage : ℝ)
    ∀ {F L I H : Type} [Field F] [NumberField F] [Fintype L] [Fintype I] [DecidableEq I] [Fintype H] [DecidableEq H] (A ρ m n N ℓ : ℕ)
    (hs : 0 < m*ℓ) (hu : 40 ≤ (stage : ℝ))
    (ext : n6InjectiveExtension) (priced : n6PricedBoundary n6CompleteTargets)
    (flat : ∃ T ∈ n6CompleteTargets, ∃ f : ℝ × ℝ → T.Y,
      ∀ x y, T.dist (f x) (f y) = cartesianLength x y)
    (sizes : PackedWidths A (Fintype.card I) (Fintype.card H) (m*ℓ)
      (Fintype.card (sliceData n m N ℓ)) stage)
    (hwidth : ρ ≤ ⌊(A:ℝ)*Fintype.card I*Fintype.card H*((stage : ℝ)^500)⁻¹⌋₊)
    (hn : 0 < n) (hN : 2^ℓ ≤ N) (hgrid : n * N^m ≤ 2^(stage/2))
    (budget : ℝ) (hC : 1 ≤ budget) (hcap : budget ≤ (2:ℝ)^((seq i)^power))
    (places : Finset (Ideal (𝓞 F))) [Nonempty (↥places × L × (F →ₐ[ℚ] ℂ))]
    (scale : ℝ)
    (scaleEq : scale = precision a (seq i) (D i))
    (hover : ∀ v ∈ places, v.LiesOver (Ideal.span {(prime : ℤ)}))
    (hf : (Module.finrank ℚ F:ℝ) + Q484.Division.rootDiscr F ≤ fieldBound*(seq i:ℝ)^e)
    (hl : (Fintype.card L:ℝ) ≤ (2:ℝ)^(countBound*u))
    (height : ℝ) (hh : height ≤ scale * smoothR (seq i)^E)
    (radius : ℝ) (heqr : radius = smoothR (seq i))
    (fw : Q484.Local.complexBallApproximation F)
    (imaginary : ∀ σ : F →ₐ[ℚ] ℂ, conjEmbedding σ ≠ σ)
    (hplaces : ∀ v ∈ places, v.IsMaximal)
    (raw : ((Fin t → Row m ℓ) × (Fin t → Col n m N ℓ)) → F)
    (sample : Ideal (𝓞 F) → L → SliceArray n m N ℓ F)
    (den : Ideal (𝓞 F) → L → Ideal (𝓞 F))
    (den_ne : ∀ v ∈ places, ∀ i, den v i ≠ ⊥)
    (den_clear : ∀ v ∈ places, ∀ i a b, IdealClears (den v i) (sample v i a b))
    (arch : ∀ v ∈ places, ∀ i (σ : F →ₐ[ℚ] ℂ) a b, normalizedLogNorm (den v i) / Real.log 2 +
      Real.logb 2 (max 1 ‖σ (sample v i a b)‖) ≤ height)
    (den_bound : ∀ v ∈ places, ∀ i, normalizedLogNorm (den v i) / Real.log 2 ≤ height)
    (exponent : ℝ) (higher : β + 0 + 3 < exponent)
    (model : ∀ v ∈ places, ∀ i (σ : F →ₐ[ℚ] ℂ), 
      RegisterModel H I n m N ℓ A digits ρ B budget
        ((2 : ℝ) ^ (-(scale * radius ^ exponent))) ((sample v i).map σ))
    (hdim : 0 < Fintype.card (sliceData n m N ℓ))
    (hdims : ((m*ℓ : ℕ):ℝ) + logb 2 (Fintype.card (sliceData n m N ℓ)) ≤ (stage:ℝ)/2)
    (nonzero : ∀ v ∈ places, v ≠ ⊥)
    (weight : (D i : ℝ)^(-a) ≤ ∑ v ∈ places, (((Ideal.span {(prime : ℤ)}).ramificationIdx' v *
      (Ideal.span {(prime : ℤ)}).inertiaDeg' v : ℕ) : ℝ) / (Module.finrank ℚ F : ℝ))
    (original : Matrix (Row m ℓ) (Col n m N ℓ) F)
    (hA : ∀ j, raw j = ∏ k, original (j.1 k) (j.2 k)) (H₀ : ℝ)
    (origDen : Ideal (𝓞 F)) (hneDen : origDen ≠ ⊥)
    (clear : ∀ i j, IdealClears origDen (original i j))
    (origHeight : ∀ (σ : F →ₐ[ℚ] ℂ) i j, normalizedLogNorm origDen / Real.log 2 +
      Real.logb 2 (max 1 ‖σ (original i j)‖) ≤ H₀)
    (hH : normalizedLogNorm origDen / Real.log 2 ≤ H₀)
    (hOrig : H₀ ≤ (seq i:ℝ) * smoothR (seq i)^E₀)

    (σ₀ : F →ₐ[ℚ] ℂ) (hne : conjEmbedding σ₀ ≠ σ₀)
    (X : (F →ₐ[ℚ] ℂ) → EuclideanSpace ℂ (Row m ℓ × Col n m N ℓ))
    (hX : ∀ σ r d, X σ (r,d) = σ (original r d))
    (Z : EuclideanSpace ℂ (Row m ℓ × Col n m N ℓ))
    (hZ : ∀ r d, Z (r,d) = stationIdentity r d)
    (approx : ‖X σ₀ - Z‖ ≤ (2:ℝ)^(-(u^400)) * ‖Z‖)
    (primePlace : ↥places → HeightOneSpectrum (𝓞 F))
    (placeEq : ∀ v, (primePlace v).asIdeal = v.val)
    (mem : ∀ v, (prime : 𝓞 F) ∈ (primePlace v).asIdeal)
    (coeff : ∀ v, L → ValuedCompletion (pNorm prime (primePlace v) Fact.out (mem v)))
    (fit : ∀ v j, let e := algebraMap F (ValuedCompletion (pNorm prime (primePlace v) Fact.out (mem v)))
                  ‖e (raw j) - ∑ i, coeff v i * e
                    (∏ k : Fin t, readMatrix (sample v.val i) (j.1 k, j.2 k))‖ ≤ (2 : ℝ) ^ (-scale)), False := by
  obtain ⟨C,β,hβ,run⟩ := secondCanonicalImaginaryN6 paper hk ha power e fieldBound E countBound hE prime E₀
  refine ⟨C,β,hβ,?_⟩
  filter_upwards [run] with i source
  intro stage t digits B u F L I H fF nf fL fI dI fH dH A ρ m n N ℓ hs hu ext priced flat
    sizes hwidth hn hN hgrid budget hC hcap places ne scale scaleEq hover hf hl height hh radius heqr
    fw imaginary hplaces raw sample den den_ne den_clear arch den_bound exponent higher model hdim hdims
    nonzero weight original hA H₀ origDen hneDen clear origHeight hH hOrig σ₀ hne
    X hX Z hZ approx primePlace placeEq mem coeff fit
  let q := upperQ a (seq i) (D i)
  let K := fun v => ValuedCompletion (pNorm prime (primePlace v) Fact.out (mem v))
  let embed := fun v => algebraMap F (K v)
  letI inst (v : ↥places) : IsUltrametricDist (K v) :=
    valuedCompletion_ultra _ (pNorm_nonarch prime _ Fact.out (mem v))
  have hnorm (v) : ‖embed v (prime : F)‖ = (prime : ℝ)⁻¹ := by
    unfold embed K
    rw [norm_valuedCompletion]
    exact pNorm_prime prime _ Fact.out (mem v)
  refine source (F:=F) (L:=L) (I:=I) (H:=H) A ρ m n N ℓ hs hu ext priced flat
    sizes hwidth hn hN hgrid budget hC hcap places scale scaleEq hover hf hl height hh radius heqr
    fw imaginary hplaces raw sample den den_ne den_clear arch den_bound exponent higher model hdim hdims
    nonzero K embed (fun v => integral_norm_le_one (embed v)) ?_ hnorm weight original hA H₀ origDen hneDen clear origHeight hH hOrig σ₀ hne
    X hX Z hZ approx (fun v => denseRange_valuedCompletion _)
    (fun v x y => IsUltrametricDist.norm_add_le_max x y) ?_ ?_ coeff fit
  · intro v z hz
    unfold embed K
    rw [norm_valuedCompletion]
    exact pNorm_unit prime _ Fact.out (mem v) z (by rwa [placeEq])
  · intro v x hx
    rw [← placeEq v]
    refine nodeRing_hr (primePlace v) (embed v) ?_ x hx
    intro y hy
    unfold embed K at hy
    rw [norm_valuedCompletion] at hy
    exact (pNorm_le_one_iff prime _ Fact.out (mem v) y).mp hy
  · intro v
    have h := jointBits prime (embed v) (hnorm v) (bits := q) (m := (q : ℝ)) le_rfl
    rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), map_pow, norm_pow]
    rw [inv_pow] at h
    have hz : ‖embed v (2 : F)‖ ≠ 0 := norm_ne_zero_iff.mpr ((map_ne_zero_iff _ (embed v).injective).mpr (by norm_num))
    simpa only [inv_inv] using inv_anti₀ (by positivity) h


end Q484.Unnumbered20
end
