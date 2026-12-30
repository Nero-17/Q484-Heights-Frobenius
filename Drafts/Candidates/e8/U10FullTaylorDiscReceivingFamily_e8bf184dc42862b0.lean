import Q484.Local.DiscDouble
import Q484.Local.DiscFubini
import Q484.Local.DiscGauss
import Q484.Mixed.AbelianLayer
import Q484.Local.FlowBall
import Q484.Criterion.SpecializeEval
import Q484.Local.DiscExpansion
import U10FullTaylorFixedDisc
import U10FullTaylorDiscLayers
import U10FullTaylorDiscLayerEval
import Q484.Local.DiscGridTransfer
import Q484.Local.DiscRowControl
import Q484.Local.DiscLetterTransfer
import U10FullTaylorDiscJoint
import Q484.Local.DiscLogFamily
import Q484.Local.ReceiveRatio
import Q484.PositiveSection.ZeroQEnvelope
import Q484.ReceivingFull.Taylor
import U10FullTaylorCommonRatio
import U10FullTaylorDiscEndpoint

open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain Q484.Local Q484.Main Q484.Division Q484.Readout Q484.Geometry Q484.Arch Q484.Spread Q484.TangentBase Q484.PositiveSection Q484.Mixed MvPolynomial
open scoped CategoryTheory.MonObj Classical
set_option maxHeartbeats 4000000
theorem Q484.Local.u10FullTaylorDiscReceivingFamily :
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain Q484.Local Q484.Main Q484.Division Q484.Readout Q484.Geometry Q484.Arch Q484.Spread Q484.TangentBase Q484.PositiveSection Q484.Mixed MvPolynomial in
open scoped CategoryTheory.MonObj Classical in
∀ {K F L : Type} [Field K] [NumberField K] [Algebra K ℂ]
    [Field F] [NumberField F] [Algebra K F]
    [NontriviallyNormedField L] [CompleteSpace L] [IsUltrametricDist L] [CharZero L] [Algebra K L]
    (p : ℕ) [Fact p.Prime] (place : Ideal (𝓞 K)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(p : ℤ)})] [NormedAlgebra ℚ_[p] L]
    (σ : ↥(primesOverFinset place (𝓞 F)) → (F →ₐ[K] L))
    (hs : ∀ w a, ‖σ w a‖ = ‖algebraMap F (receiveField F p place w) a‖)
    {V : AbelianVariety K} {E : VectorExtension V}
    {ρ : Type} [Fintype ρ] {n N l : ℕ} [NeZero N] {base : fieldSource K ⟶ E.total}
    {params : E.parameters (Fin n)} {good : chartGood params}
    {ep : (Fin n → L) → E.ambientPoints L}
    {C : RegularChart E.total base ρ} {H δ : ℝ}
    {D : Fin n → Γ(E.total.left,C.U) → Γ(E.total.left,C.U)}
    (ctrl : jetControl E params good ep C H δ)
    (hD : SectionDirectionsL (E := E) C params good D)
    (τ : F →ₐ[K] ℂ)
    (h : Fin l ≃ Unit ⊕ (Option (Fin n) × Fin n))
    (Q : fieldRows E.total F) (label : (Fin n → ZMod N) →+ fieldRows E.total F)
    (log : E.points →+ (Fin n → L)) (hlog : E.normalizedLog p params log) (R : E.points)
    (b : ↥(primesOverFinset place (𝓞 F)) → Fin n → ZMod N)
    (accept : ↥(primesOverFinset place (𝓞 F)) → FullGrid (Fin n) N → Prop)
    (zero : ep 0 = 0)
    (marked : ∀ w x, receivingPoints E (σ w) (gridBlock Q label x none) =
      receivingPoints E (σ w) (gridBlock 0 label (discShear (b w) x) none) +
        ep (((x.1.val : L)/N) • log R))
    (add : ∀ a b : Fin n → L, ‖a‖ ≤ δ → ‖b‖ ≤ δ → ep (a+b) = ep a + ep b)
    (ultra : ∀ a b : L, ‖a+b‖ ≤ max ‖a‖ ‖b‖)
    (hd : 0 < δ) (hd1 : δ ≤ 1) (hn : ¬p ∣ N) (hv : ‖log R‖ < δ/2)
    (ry : ∀ w y, accept w y → ∀ j, rowBound E C.U C.coord H
      (receivingPoints E (σ w) (gridBlock 0 label y j)))
    (rx : ∀ w x, accept w (discShear (b w) x) → ∀ j, rowBound E C.U C.coord H
      (receivingPoints E (σ w) (gridBlock Q label x j))),
    ∃ (z : L) (dir : Fin n → L), ‖z‖ ≤ δ/2 ∧ ‖z‖ < δ ∧ ‖dir‖ ≤ 1 ∧
      (∀ i, log R i = dir i * z) ∧
      ∀ (w : ↥(primesOverFinset place (𝓞 F)))
        (φ : receiveField F p place w →+* L) (v : Fin n → receiveField F p place w),
        Isometry φ → (∀ a, φ (algebraMap F (receiveField F p place w) a) = σ w a) →
        φ ∘ v = log R →
        ∀ (U : Type) (q : U → MvPolynomial (Unit ⊕ (Option (Fin n) × ρ)) F)
          (bits : U → ℕ) (bitsMax : ℕ) (root : F), root ^ 2 = -1 →
          (∀ u, bits u ≤ bitsMax) →
          (∀ u m, ∃ a c : ℤ, (2:F)^(bits u) * (q u).coeff m = (a:F) + (c:F) * root) →
          ∀ u x, accept w (discShear (b w) x) → ∀ (J : ℕ) (j : Fin l → ℕ), (∑ i, j i) ≤ J →
          let y := discShear (b w) x
          let P := letterCoeff (q u) (letterCoordinates C 0 label (h.symm (.inl ())) (shiftBlock h) D y)
          let A := abelianLayer (discExpansion h (σ w ((y.1.val : F)/N)) (log R)
            ((σ w).toRingHom ∘ P) j) dir
          (∀ r : ℕ, ‖A r‖ * δ ^ r ≤ (2:ℝ)^bitsMax * (max 1 H)^(q u).totalDegree / δ ^ (∑ i, j i)) ∧
          HasSum (fun r : ℕ => A r * z ^ r) (σ w (letterCoeff (q u)
            (letterCoordinates C Q label (h.symm (.inl ())) (shiftBlock h) D x) j)) ∧
          ∀ cut : ℕ, φ (eval v (MvPolynomial.map (algebraMap F (receiveField F p place w))
            (zeroSpecialize (discLetter h C label (h.symm (.inl ())) (shiftBlock h) D (q u) cut J y j)))) =
            ∑ r ∈ Finset.range (cut + 1), A r * z ^ r := by
  classical
  intro K F L _ _ _ _ _ _ _ _ _ _ _ p _ place _ _ _ σ hs
    V E ρ _ n N l _ base params good ep C H δ D ctrl hD τ h Q label log hlog R b
    accept zero marked add ultra hd hd1 hn hv ry rx
  have hsmall (i) : ‖log R i‖ ≤ δ/2 := (norm_le_pi_norm (log R) i).trans hv.le
  obtain ⟨_,_,_,_,_,_,z,dir,hspec⟩ :=
    Q484.ReceivingFull.u10FullTaylorCommonRatio (Place := Unit) (id : Fin n → Fin n)
      (log R) (fun _ => L) (fun _ => RingHom.id L) (δ/2) δ
      (by positivity) (by linarith) (fun _ i => hsmall i)
  obtain ⟨hz,hlt,_,hdirection,_,heq⟩ := hspec ()
  refine ⟨z (),dir (),hz,hlt,hdirection,heq,?_⟩
  intro w φ v iso compat hcomp U q bits bitsMax root hr hb hden u x hx J j hj y P A
  have ht : ‖(x.1.val : L)/N‖ ≤ 1 := by
    have hh : ‖σ w ((x.1.val : F)/N)‖ ≤ 1 := by
      rw [hs]
      exact receiveRatio F p place w _ _ hn
    simpa only [map_div₀,map_natCast] using hh
  obtain ⟨hbound, hsum, hfinite⟩ := u10FullTaylorDiscEndpoint ctrl hD τ (σ w) h Q label
    x y (log R) rfl (fun _ => rfl) zero (marked w x) add ultra hd hd1 ht hsmall
    (rx w x hx) (ry w y hx) (q u) (zeroQReceiving p place σ hs q bits bitsMax root hr hb hden w u)
    J j hj (z ()) (dir ()) hlt hdirection heq
  refine ⟨hbound,hsum,?_⟩
  intro cut
  have hc : φ.comp (algebraMap F (receiveField F p place w)) = (σ w).toRingHom :=
    RingHom.ext compat
  rw [MvPolynomial.eval_map, eval₂_comp_left, hc, hcomp, ← MvPolynomial.eval_map]
  exact hfinite cut
