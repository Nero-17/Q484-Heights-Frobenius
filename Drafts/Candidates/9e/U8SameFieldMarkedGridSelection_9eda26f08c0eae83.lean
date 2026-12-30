import U8MarkedZeroSigmaRows
import Q484.Main.GridSelection
import Q484.Local.OtherShiftData
import Q484.MixedFull.MarkedSampleEventually
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain Filter Finset Q484.Geometry Q484.Division Q484.Readout Q484.Local Q484.Main Q484.Scales Q484.Projection.ProjectiveChart Q484.PositiveSection Q484.Projection Q484.AddSection Q484.AddGraph Q484.AddChange Q484.Mixed
open scoped CategoryTheory.MonObj Classical NumberField Fin.CommRing
namespace Q484.Mixed
set_option maxHeartbeats 7000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

theorem u8SameFieldMarkedGridSelection : (open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain Filter Finset Q484.Geometry Q484.Division Q484.Readout Q484.Local Q484.Main Q484.Scales Q484.Projection.ProjectiveChart Q484.PositiveSection Q484.Projection Q484.AddSection Q484.AddGraph Q484.AddChange Q484.Mixed in
open scoped CategoryTheory.MonObj Classical NumberField Fin.CommRing in
∀ {K Ω I ρ : Type} [Field K] [NumberField K] [Field Ω] [CharZero Ω]
    [IsAlgClosed Ω] [Algebra K Ω] [Fintype I] [Fintype ρ]
    {A : AbelianVariety K} (E : VectorExtension A)
    (f : A.variety.left ⟶ space I K) [IsClosedImmersion f]
    (he : f ≫ projection I K = A.variety.hom) (i : I)
    {base : fieldSource K ⟶ E.total} (C : RegularChart E.total base ρ)
    (hU : C.U = E.projection.left ⁻¹ᵁ (f ⁻¹ᵁ U K i))
    (count : powerTorsionSource K Ω) (R : E.points) (hn : Nonempty (f ⁻¹ᵁ U K i))
    (g : ℕ) (hg : 0 < g) (hdim : Module.finrank K (lieSpace A.variety A.origin) = g)
    (hggk : GGKComparison (K := K) A)
    (place : Ideal (𝓞 K)) [place.IsMaximal] (p : ℕ) [Fact p.Prime]
    [place.LiesOver (Ideal.span {(p : ℤ)})]
    {n k : ℕ} (hn' : 0 < n) (hk : 0 < k) {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1)
    (fieldPower height Crec : ℕ) (B : ℝ),
    ∃ (Cinc e₀ : ℕ) (H G : ℝ), 0 ≤ H ∧ 0 ≤ G ∧
    ∀ᶠ m : ℕ in atTop,
    let N := m^k
    let q := ⌊(N:ℝ)^ε⌋₊
    let s := ⌈smoothR m^31⌉₊^2
    let M := markedSampleCount n g fieldPower ε
    ∀ [NeZero N] (F : IntermediateField K Ω) [NumberField F]
      (hF : Module.finrank ℚ F ≤ N^fieldPower)
      (Q : fieldRows E.total F) (pureLabel : (Fin n → ZMod N) →+ fieldRows E.total F)
      (hip : Function.Injective pureLabel)
      (hQ : N • Q = restrictPoints E.total (fieldPointArrow K F) R)
      (arch : InfinitePlace F → FullGrid (Fin n) N → Prop)
      (har : ∀ w (x : FullGrid (Fin n) N), (univ.filter fun a : Option (Fin n) → Fin n → ZMod N =>
        ¬ arch w (x + gridTorsionEmbed (Fin n) N a)).card * q ≤
          Fintype.card (Option (Fin n) → Fin n → ZMod N))
      (hh : ∀ w x, arch w x → rowHeight C Q pureLabel x w.embedding ≤ (N:ℝ)^height)
      {L : Type} [NontriviallyNormedField L] [Algebra K L]
      (σ : ↥(primesOverFinset place (𝓞 F)) → (F →ₐ[K] L))
      (hσ : ∀ u a, ‖σ u a‖ = ‖algebraMap F (receiveField F p place u) a‖)
      (accept₁ : ↥(primesOverFinset place (𝓞 F)) → FullGrid (Fin n) N → Prop)
      (rate : ∀ q' : ℕ, (n+1)*(2*Crec)*q' ≤ N^2 → ∀ u (x : FullGrid (Fin n) N),
        (univ.filter fun a : Option (Fin n) → Fin n → ZMod N =>
          ¬ accept₁ u (x + gridTorsionEmbed (Fin n) N a)).card * q' ≤
          Fintype.card (Option (Fin n) → Fin n → ZMod N))
      (ry : ∀ u y, accept₁ u y → ∀ j, rowBound E C.U C.coord B
        (receivingPoints E (σ u) (gridBlock 0 pureLabel y j)))
      (rx : ∀ u x, accept₁ u (discShear (0 : Fin n → ZMod N) x) → ∀ j, rowBound E C.U C.coord B
        (receivingPoints E (σ u) (gridBlock Q pureLabel x j))),
      gridSelection (E := E) C Q pureLabel place p g s M e₀ height Cinc H G ∧
      Fintype.card (Option (Fin n))*g ≤ M ∧ M ≤ 2*M ∧ 0 < q ∧
      3 * ((((receivingPlaces F place).card + Fintype.card (InfinitePlace F)) *
        Fintype.card (FullGrid (Fin n) N)) * s.choose M) < q^M ∧
      (∀ u (x : FullGrid (Fin n) N), (univ.filter fun a : Option (Fin n) → Fin n → ZMod N =>
        ¬ accept₁ u (x + gridTorsionEmbed (Fin n) N a)).card * q ≤
          Fintype.card (Option (Fin n) → Fin n → ZMod N)) ∧
      (N:ℝ)^height ≤ Real.exp (smoothR m^2)) := by
  intro K Ω I ρ fk nk fo co ao ak fi fr A E f fc he i base C hU count R hn g hg hdim hggk
  intro place hmax p prime hover n k hn' hk ε hε hε' fieldPower height Crec B
  obtain ⟨Cinc,H,G,hH,hG,other⟩ := otherShiftData E f he i C hU count R hn g hg hdim hggk
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨e₀,he₀⟩ := pow_unbounded_of_one_lt B hp
  refine ⟨Cinc,e₀,H,G,hH,hG,?_⟩
  filter_upwards [markedSampleEventually place hn' hk hε hε' g fieldPower Cinc height,
    eventually_ge_atTop ((n+1)*(2*Crec))] with m hs hsize
  intro N q s M nz F nf hF Q pureLabel hip hQ arch har hh L fl al σ hσ accept₁ rate ry rx
  obtain ⟨hq,hc,_,hi,hpair,ht,hB⟩ := hs (F:=F) hF
  have hqN : q ≤ N := by
    have hN : (1:ℝ) ≤ N := by exact_mod_cast NeZero.pos N
    apply Nat.le_of_lt_succ
    apply Nat.floor_lt (by positivity : 0 ≤ (N:ℝ)^ε) |>.mpr
    have aux := Real.rpow_le_rpow_of_exponent_le hN hε'
    rw [Real.rpow_one] at aux
    exact aux.trans_lt (by push_cast; linarith)
  have hprod : (n+1)*(2*Crec)*q ≤ N^2 := by
    rw [sq]
    exact Nat.mul_le_mul (hsize.trans (Nat.le_self_pow hk.ne' _)) hqN
  have hcg : Fintype.card (Option (Fin n))*g ≤ M := by
    rw [Fintype.card_option,Fintype.card_fin]
    unfold M markedSampleCount
    exact Nat.le_add_left _ _
  have hsel : M ≤ 2*M := by omega
  have hc' : 2*M ≤ s := hc
  have hr := u8MarkedZeroSigmaRows (E:=E) p place σ hσ C B Q pureLabel (fun _ => 0)
    accept₁ ry rx
  let ac := fun w : ↥(receivingPlaces F place) => accept₁ ((receivingIndex F place).symm w)
  refine ⟨?_,hcg,hsel,hq,ht,rate q hprod,hB⟩
  refine ⟨q,ac,arch,hq,hsel.trans hc',hi,hpair,ht,?_,har,hh,?_,?_⟩
  · intro w x
    exact rate q hprod ((receivingIndex F place).symm w) x
  · intro w x hx keep j t
    have heq : discShear (0 : Fin n → ZMod N) x = x := by
      simp [discShear]
    have hx' : accept₁ ((receivingIndex F place).symm w) (discShear (0 : Fin n → ZMod N) x) := by
      rw [heq]
      exact hx
    exact ((hr w false x hx').2 keep j t).trans he₀.le
  · intro P _ _
    exact other (P := P) F.val Q pureLabel hip hQ (receivingPlaces F place)

end Q484.Mixed
