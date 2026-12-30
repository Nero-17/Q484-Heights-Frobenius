import Q484.MixedFull.JetRowCosts
import Q484.MixedFull.PolyGridMeasured

open Q484.Mixed Q484.Local Q484.PositiveSection NumberField

theorem Q484.Mixed.n4PhysicalDiscRowCost :
open Q484.Mixed Q484.Local Q484.Division Q484.PositiveSection NumberField IsDedekindDomain in
open scoped NumberField Classical in
∀ {S F Base I : Type} [Field F] [NumberField F] [Field Base] [NumberField Base] [Algebra Base F]
  [AddCommGroup I] [DecidableEq I] {n d J : ℕ}
  (p : ℕ) [Fact p.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
  [place.LiesOver (Ideal.span {(p : ℤ)})]
  (a : S → I → (Fin d → ℕ) → MvPolynomial (Fin n ⊕ (Fin n × Fin n)) F)
  (sample : Finset I) (bad : FinitePlace F → Finset I) (bad' : InfinitePlace F → Finset I)
  (R : ℝ) (s cut : ℕ) (height bound finiteBudget recvHeight cost H limit : ℝ)
  (b : FinitePlace F → ℝ),
  let D := 2 * (cut + J) + cut
  let aa := polyGridBits (((D:ℝ)+1)^Fintype.card (Fin n ⊕ (Fin n × Fin n)) * bound)
  let B := ⌈(ballThreshold F + sample.card * height) / Real.log 2⌉₊
  let A := (2*(s:ℝ)+2)*((sample.card:ℝ)+s+1)
  sample.Nonempty → ⌈R^31⌉₊^2 ≤ sample.card →
  (∀ l (x : I), (sample.filter fun y => x+y ∈ bad l).card ≤ s) →
  (∀ l (x : I), (sample.filter fun y => x+y ∈ bad' l).card ≤ s) →
  0 ≤ height → 0 ≤ bound →
  (∀ i, jointEnvelope (K := F) (fun z => ∃ u k, (∑ j, k j) ≤ J ∧ ∃ m, (zeroSpecialize (a u i k)).coeff m = z) height) →
  (∀ (l : FinitePlace F) u i, i ∉ bad l → ∀ k, (∑ j, k j) ≤ J → ∀ m,
    l ((zeroSpecialize (a u i k)).coeff m) ≤ (2:ℝ)^b l) →
  (∀ u i k, (∑ j, k j) ≤ J → (a u i k).totalDegree ≤ D) →
  (∀ (l : InfinitePlace F) u i, i ∉ bad' l → ∀ k, (∑ j, k j) ≤ J → ∀ m,
    ‖l.embedding ((a u i k).coeff m)‖ ≤ bound) →
  (∀ w, 0 ≤ b w) →
  (∀ t, coefficientCost t b (fun _ => 0) ≤ finiteBudget) →
  (∀ v : ↥(primesOverFinset place (𝓞 F)), b (FinitePlace.mk (vPrime (NeZero.ne place) v)) ≤
    receivingCost p recvHeight (FinitePlace.mk (vPrime (NeZero.ne place) v))) →
  ((B:ℝ) + (finiteBudget + aa) + s*(sample.card:ℝ)^2 + A) * Real.log 2 ≤ cost →
  max (B:ℝ) (recvHeight+s*(sample.card:ℝ)^2) ≤ H →
  aa + A ≤ limit →
  jetRowCosts p place J (fun u y k t => (zeroSpecialize (a u y k)).coeff t) R s cost H limit := by
  intro S F Base I _ _ _ _ _ _ _ n d J p _ place _ _ a sample bad bad' R s cut height bound finiteBudget recvHeight cost H limit b
  intro D aa B A hs hp hf ha hh hb hrow reg hd harch hnon hbudget hrate hc hr hu
  have haa : 0 ≤ aa := polyGridBits_nonneg _
  obtain ⟨hball,hA,hscalar,hcost,hrecv,hmax⟩ :=
    sampleNumerics sample.card s (ballThreshold F + sample.card * height)
      (finiteBudget + aa) recvHeight aa cost H limit haa hc hr hu
  refine ⟨sample,⌈R^31⌉₊,B,bad,bad',height,b,fun _ => aa,A,finiteBudget + aa,recvHeight,aa,
    hs,hp,Nat.le_ceil _,hf,ha,hh,hball,hrow,reg,?_,hA,hscalar,hnon,fun _ => haa,?_,hrate,
    fun _ => le_rfl,hcost,hrecv,hmax⟩
  · intro l u i hi k hk t
    exact (zeroSpecializeArch (l.embedding : F →+* ℂ) (a u i k) D bound
      (hd u i k hk) hb (harch l u i hi k hk) t).trans (polyGridBits_le _)
  · intro t
    have h := hbudget t
    simp only [coefficientCost, mul_zero, Finset.sum_const_zero, add_zero] at h
    unfold coefficientCost
    rw [← Finset.sum_mul, infinite_weight_normalized, one_mul]
    exact add_le_add h le_rfl
