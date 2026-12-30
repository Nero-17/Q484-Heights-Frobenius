import Q484.Local.DiscOffsetSeries
import Q484.Local.DiscRowControl
import Q484.Local.DiscSubstitution
import Q484.Local.DiscCoordinateEval

open CategoryTheory AlgebraicGeometry Q484.Local Q484.Geometry Q484.Readout Q484.Division Q484.Spread Q484.TangentBase MvPolynomial
open scoped CategoryTheory.MonObj Classical

theorem Q484.Local.u10FullTaylorDiscShearTuple :
(open CategoryTheory AlgebraicGeometry Q484.Local Q484.Geometry Q484.Readout Q484.Division Q484.Spread Q484.TangentBase MvPolynomial in
open scoped CategoryTheory.MonObj Classical in
∀ {K F L : Type} [Field K] [Field F] [Algebra K F]
  [NontriviallyNormedField L] [CompleteSpace L] [Algebra K L]
  {A : AbelianVariety K} {E : VectorExtension A} {n l : ℕ}
  {base : fieldSource K ⟶ E.total} {ρ : Type} [Fintype ρ]
  (C : RegularChart E.total base ρ)
  (D : Fin n → Γ(E.total.left,C.U) → Γ(E.total.left,C.U))
  (σ : F →ₐ[K] L) (ep : (Fin n → L) → E.ambientPoints L)
  (Y : E.ambientPoints F) (hy : Y.toMul.left (⊥ : PrimeSpectrum F) ∈ C.U)
  (H δ : ℝ) (h : Fin l ≃ Unit ⊕ (Option (Fin n) × Fin n))
  (x : L) (v dir : Fin n → L),
  discSectionSeries E C D σ ep H δ Y hy →
  (∀ a b : L, ‖a + b‖ ≤ max ‖a‖ ‖b‖) →
  0 < δ → δ ≤ 1 → ‖x‖ ≤ 1 → (∀ u, ‖v u‖ ≤ δ/2) → ‖dir‖ ≤ 1 →
  (∀ a b : Fin n → L, ‖a‖ ≤ δ → ‖b‖ ≤ δ → ep (a+b) = ep a + ep b) →
  ∀ (ξ : Fin l → L) (t : L), ‖ξ‖ ≤ δ/2 → ‖t‖ ≤ δ/2 →
  ∀ j : Option (Fin n),
  let ξ₀ := ξ (h.symm (.inl ()))
  let s := fun u => ξ (shiftBlock h j u) - (if j = none then v u * ξ₀ else 0)
  let w := if j = none then (x + ξ₀) • (t • dir) else 0
  let a := fun u => eval (Sum.elim ξ (t • dir)) (discAtIdentity h x v (shiftBlock h j u))
  a = s + w ∧ ‖s‖ ≤ δ/2 ∧ ‖w‖ ≤ δ/2 ∧ ‖a‖ ≤ δ/2 ∧
  ∃ hm : ((receivingPoints E σ Y + ep s) + ep w).toMul.left (⊥ : PrimeSpectrum L) ∈ C.U,
    ∀ i, HasSum (fun k => σ (sectionJet C D Y hy (C.coord i) k) * ∏ u, a u ^ k u)
      (sectionValue C.U (C.coord i) ((receivingPoints E σ Y + ep s) + ep w).toMul.left hm)) →
open CategoryTheory AlgebraicGeometry Q484.Local Q484.Geometry Q484.Readout Q484.Division Q484.Spread Q484.TangentBase MvPolynomial in
open scoped CategoryTheory.MonObj Classical in
∀ {K F L : Type} [Field K] [Field F] [Algebra K F]
  [NontriviallyNormedField L] [CompleteSpace L] [IsUltrametricDist L] [Algebra K L]
  {A : AbelianVariety K} {E : VectorExtension A} {n l N : ℕ} [NeZero N]
  {base : fieldSource K ⟶ E.total} {ρ : Type} [Fintype ρ]
  (C : RegularChart E.total base ρ)
  (D : Fin n → Γ(E.total.left,C.U) → Γ(E.total.left,C.U))
  (σ : F →ₐ[K] L) (ep : (Fin n → L) → E.ambientPoints L)
  (label : (Fin n → ZMod N) →+ fieldRows E.total F)
  (y : FullGrid (Fin n) N) (hy : chartKeep C 0 label y)
  (H δ : ℝ) (h : Fin l ≃ Unit ⊕ (Option (Fin n) × Fin n))
  (v dir : Fin n → L),
  (∀ j, discSectionSeries E C D σ ep H δ (gridBlock 0 label y j) (hy j)) →
  (∀ a b : L, ‖a + b‖ ≤ max ‖a‖ ‖b‖) →
  0 < δ → δ ≤ 1 → ‖σ ((y.1.val : F)/N)‖ ≤ 1 → (∀ u, ‖v u‖ ≤ δ/2) → ‖dir‖ ≤ 1 →
  (∀ a b : Fin n → L, ‖a‖ ≤ δ → ‖b‖ ≤ δ → ep (a+b) = ep a + ep b) →
  ∀ (ξ : Fin l → L) (t : L), ‖ξ‖ ≤ δ/2 → ‖t‖ ≤ δ/2 →
  let x := σ ((y.1.val : F)/N)
  let ξ₀ := ξ (h.symm (.inl ()))
  let Y := fun j : Option (Fin n) =>
    (receivingPoints E σ (gridBlock 0 label y j) +
      ep (fun u => ξ (shiftBlock h j u) - (if j = none then v u * ξ₀ else 0))) +
      ep (if j = none then (x + ξ₀) • (t • dir) else 0)
  let w := fun i => eval (Sum.elim ξ (t • dir)) (discAtIdentity h x v i)
  ∃ hm : ∀ j, (Y j).toMul.left (⊥ : PrimeSpectrum L) ∈ C.U,
    ∀ q : MvPolynomial (Unit ⊕ (Option (Fin n) × ρ)) F,
      HasSum (fun k => σ (letterCoeff q (letterCoordinates C 0 label
        (h.symm (.inl ())) (shiftBlock h) D y) k) * ∏ i, w i ^ k i)
        (eval (Sum.elim (fun _ : Unit => x + ξ₀)
          (fun ji : Option (Fin n) × ρ =>
            sectionValue C.U (C.coord ji.2) (Y ji.1).toMul.left (hm ji.1)))
          (MvPolynomial.map σ.toRingHom q)) := by
  intro hsection K F L _ _ _ _ _ _ _ A E n l N _ base ρ _ C D σ ep label y hy H δ h v dir
  intro hs ultra hd hd1 hx hv hdir hadd ξ t hξ ht x ξ₀ Y w
  have hall : ∀ j, ∃ hm : (Y j).toMul.left (⊥ : PrimeSpectrum L) ∈ C.U,
      ∀ i, HasSum (fun k => σ (sectionJet C D (gridBlock 0 label y j) (hy j) (C.coord i) k) *
        ∏ u, w (shiftBlock h j u) ^ k u)
        (sectionValue C.U (C.coord i) (Y j).toMul.left hm) := by
    intro j
    exact (hsection C D σ ep (gridBlock 0 label y j) (hy j) H δ h x v dir
      (hs j) ultra hd hd1 hx hv hdir hadd ξ t hξ ht j).2.2.2.2
  choose hm hsum using hall
  refine ⟨hm, ?_⟩
  intro q
  let z := Sum.elim (fun _ : Unit => x + ξ₀)
    (fun ji : Option (Fin n) × ρ =>
      sectionValue C.U (C.coord ji.2) (Y ji.1).toMul.left (hm ji.1))
  refine discCoordinateEval_one h C label D σ.toRingHom q z 0 y hy w ?_ hsum
  simp [z, x, ξ₀, w, discAtIdentity]
