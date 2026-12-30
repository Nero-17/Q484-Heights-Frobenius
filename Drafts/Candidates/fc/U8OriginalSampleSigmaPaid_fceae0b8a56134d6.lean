import U8OriginalSampleReceivingPaid
import U8MarkedZeroSigmaRows
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain Finset
open Q484.Geometry Q484.Division Q484.Readout Q484.Local Q484.Main Q484.PositiveSection Q484.AddChange
open scoped CategoryTheory.MonObj Classical Fin.CommRing
namespace Q484.Mixed
set_option maxHeartbeats 4500000
set_option backward.isDefEq.respectTransparency false
theorem u8OriginalSampleSigmaPaid :
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain Finset Q484.AddChange Q484.Geometry Q484.Division Q484.Readout Q484.Local Q484.Main Q484.PositiveSection in
open scoped CategoryTheory.MonObj Classical Fin.CommRing in
∀ {K F : Type} [Field K] [NumberField K]
    [Field F] [NumberField F] [Algebra K F]
    {A : AbelianVariety K} {E : VectorExtension A} {n N : ℕ} [NeZero N]
    {base : fieldSource K ⟶ E.total} {J : Type} [Fintype J]
    (C : RegularChart E.total base J)
    (Q : fieldRows E.total F) (label : (Fin n → ZMod N) →+ fieldRows E.total F)
    (place : Ideal (𝓞 K)) [place.IsMaximal] (p : ℕ) [Fact p.Prime]
    [place.LiesOver (Ideal.span {(p : ℤ)})]
    {g s c e₀ height Cinc : ℕ} {H₀ G : ℝ}
    (sel : gridSelection (E := E) C Q label place p g s c e₀ height Cinc H₀ G)
    {T : Type} [Fintype T] [DecidableEq T] [Nonempty T]
    (hsize : Fintype.card T = s) (hg : 0 < g)
    (hTor : Fintype.card (Fin n → ZMod N) = N^(2*g))
    (hcg : Fintype.card (Option (Fin n)) * g ≤ c)
    (q₁ : ℕ) (accept₁ : ↥(primesOverFinset place (𝓞 F)) → FullGrid (Fin n) N → Prop)
    (hq₁ : 0 < q₁)
    (ht₁ : 3 * ((((receivingPlaces F place).card + Fintype.card (InfinitePlace F)) *
      Fintype.card (FullGrid (Fin n) N)) * s.choose c) < q₁^c)
    (ha₁ : ∀ w x, (univ.filter fun a : Option (Fin n) → Fin n → ZMod N =>
      ¬ accept₁ w (x + gridTorsionEmbed (Fin n) N a)).card * q₁ ≤
        Fintype.card (Option (Fin n) → Fin n → ZMod N))
    (Hf : ℝ)
    (budget : H₀ * (1 + Real.log N) + (Fintype.card (Option (Fin n)) : ℝ) *
      ((Fintype.card T).choose (g+1) : ℝ) * G ≤ Hf - Real.log N)
    (radius : ℝ) (b : ↥(primesOverFinset place (𝓞 F)) → Fin n → ZMod N)
    {Cp : Type} [NontriviallyNormedField Cp] [Algebra K Cp]
    (σ : ↥(primesOverFinset place (𝓞 F)) → (F →ₐ[K] Cp))
    (hσ : ∀ w a, ‖σ w a‖ = ‖algebraMap F (receiveField F p place w) a‖)
    (ry : ∀ w y, accept₁ w y → ∀ j, rowBound E C.U C.coord radius
      (receivingPoints E (σ w) (gridBlock 0 label y j)))
    (rx : ∀ w x, accept₁ w (discShear (b w) x) → ∀ j, rowBound E C.U C.coord radius
      (receivingPoints E (σ w) (gridBlock Q label x j))),
    ∃ (t :  T → Option (Fin n) → Fin n → ZMod N) (S : Finset (FullGrid (Fin n) N))
      (archQ : InfinitePlace F → FullGrid (Fin n) N → Prop)
      (good : FinitePlace F → FullGrid (Fin n) N → Prop),
      let proj := fun (s : Bool) (y : FullGrid (Fin n) N) => if s then ((0 : Fin N),y.2) else y
      Function.Injective t ∧ S = univ.image (fun i => gridTorsionEmbed (Fin n) N (t i)) ∧
      S.Nonempty ∧ S.card = Fintype.card T ∧
      (∀ w x, (S.filter fun y => ¬ accept₁ w (x+y)).card ≤ c) ∧
      (∀ w x, (S.filter fun y => ¬ archQ w (x+y)).card ≤ c) ∧
      (∀ w x, archQ w x → rowHeight C Q label x w.embedding ≤ (N:ℝ)^height) ∧
      (∀ (s : Bool) v, v ∉ receivingPlaces F place → ∀ x : FullGrid (Fin n) N,
        (univ.filter fun i => ¬ good v (proj s (x + gridTorsionEmbed (Fin n) N (t i)))).card ≤
          Fintype.card (Option (Fin n)) * g) ∧
      ∃ weight paid : FinitePlace F → ℝ,
        (∀ v, 0 ≤ weight v) ∧
        (∀ q, coefficientCost q weight (fun _ => 0) ≤ Hf - Real.log N) ∧
        (∀ v, 0 ≤ paid v) ∧ (∀ q, coefficientCost q paid (fun _ => 0) ≤ Hf) ∧
        (∀ v, weight v ≤ paid v) ∧
        (∀ (v : FinitePlace F) (t : ℕ), v ((t : F) / N) ≤ Real.exp (paid v)) ∧
        (∀ (s : Bool) v, v ∉ receivingPlaces F place → ∀ y, good v (proj s y) →
          ∀ (h : chartKeep C (if s then 0 else Q) label y) j t,
            v (sectionValue C.U (C.coord t)
              (gridBlock (if s then 0 else Q) label y j).toMul.left (h j)) ≤ Real.exp (weight v)) ∧
        let ac := fun (s : Bool) (w : ↥(receivingPlaces F place)) (y : FullGrid (Fin n) N) =>
          let u := (receivingIndex F place).symm w
          accept₁ u (if s then y else discShear (b u) y)
        let ok := fun sv : Bool × FinitePlace F =>
          jointGood place (ac sv.1) (fun v y => good v (proj sv.1 y)) sv.2
        (∀ s (w : ↥(receivingPlaces F place)) y, ok (s,w.val) y →
          chartKeep C (if s then 0 else Q) label y) ∧
        let H₁ := fun v => paid v + receivingCost p (Real.log (max 1 radius)) v
        (∀ v, 0 ≤ H₁ v) ∧
          (∀ v : FinitePlace F, (v (N : F))⁻¹ ≤ Real.exp (H₁ v)) ∧
          (∀ (v : FinitePlace F) (s : Bool) y, ok (s,v) y →
            ∀ (keep : chartKeep C (if s then 0 else Q) label y) j t,
              v (sectionValue C.U (C.coord t) (gridBlock (if s then 0 else Q) label y j).toMul.left
                (keep j)) ≤ Real.exp (H₁ v)) ∧
          (∀ r, coefficientCost r H₁ (fun _ => 0) ≤ Hf + Real.log (max 1 radius)) := by
  intro K F _ _ _ _ _ A E n N _ base J _ C Q label place _ p _ _ g s c e₀ height Cinc H₀ G
  intro sel T _ _ _ hsize hg hTor hcg q₁ accept₁ hq₁ ht₁ ha₁ Hf budget radius b Cp _ _ σ hσ ry rx
  exact u8OriginalSampleReceivingPaid (E := E) (T := T) C Q label place p sel
    hsize hg hTor hcg q₁ accept₁ hq₁ ht₁ ha₁ Hf budget radius b
    (u8MarkedZeroSigmaRows (E := E) p place σ hσ C radius Q label b accept₁ ry rx)
end Q484.Mixed
