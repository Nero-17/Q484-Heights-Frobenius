import U8OriginalSampleIncidenceCertificate
import U8MarkedZeroCommonWeight
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain Finset
open Q484.Geometry Q484.Division Q484.Readout Q484.Local Q484.Main
open scoped CategoryTheory.MonObj Classical Fin.CommRing

namespace Q484.PositiveSection
set_option maxHeartbeats 3500000
set_option maxRecDepth 4096

theorem u8OriginalSampleCommonPaid : (open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain Finset Q484.Geometry Q484.Division Q484.Readout Q484.Local Q484.Main Q484.PositiveSection in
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
      ((Fintype.card T).choose (g+1) : ℝ) * G ≤ Hf - Real.log N),
    ∃ (t : T → Option (Fin n) → Fin n → ZMod N) (S : Finset (FullGrid (Fin n) N))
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
        ∀ (s : Bool) v, v ∉ receivingPlaces F place → ∀ y, good v (proj s y) →
          ∀ (h : chartKeep C (if s then 0 else Q) label y) j t,
            v (sectionValue C.U (C.coord t)
              (gridBlock (if s then 0 else Q) label y j).toMul.left (h j)) ≤ Real.exp (weight v)) := by
  intro K F _ _ _ _ _ A E n N _ base J _ C Q label place _ p _ _ g s c e₀ height Cinc H₀ G
  intro sel T _ _ _ hsize hg hTor hcg q₁ accept₁ hq₁ ht₁ ha₁ Hf budget
  obtain ⟨loci,t,S,archQ,ht₀,hinj,himage,hne,hcard,haccept,harch,hh,cert⟩ :=
    u8OriginalSampleIncidenceCertificate (E := E) (T := T) C Q label place p sel
      hsize hg hTor hcg q₁ accept₁ hq₁ ht₁ ha₁
  let incidence := (powersetCard (g+1) (univ : Finset T)).biUnion
    (fun D => incidenceSamples D (productLoci (loci D)))
  obtain ⟨good,hgood⟩ :=
    Q484.Local.u8MarkedZeroCommonWeight (E := E) C Q label (receivingPlaces F place)
      g incidence (H₀ * (1 + Real.log N)) G Hf budget cert
  exact ⟨t,S,archQ,good t,hinj,himage,hne,hcard,haccept,harch,hh,
    hgood.1 t ht₀ hinj,hgood.2 t ht₀ hinj⟩
end Q484.PositiveSection
