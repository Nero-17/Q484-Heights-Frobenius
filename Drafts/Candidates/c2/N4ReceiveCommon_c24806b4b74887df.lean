import Q484.Division.Receive
import N4ReceiveLocalIsometry

open Q484.Division

theorem Q484.Division.n4ReceiveCommon :
  ∀ {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
  (p : ℕ) [hp : Fact p.Prime]
  (w : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F))
  [w.asIdeal.IsMaximal] [w.asIdeal.LiesOver (Ideal.span {(p : ℤ)})]
  (hw : (p : NumberField.RingOfIntegers F) ∈ w.asIdeal),
  let P := ↥(IsDedekindDomain.primesOverFinset w.asIdeal (NumberField.RingOfIntegers K))
  let L := Q484.Division.ValuedCompletion (Q484.Division.pNorm p w hp.out hw)
  let B := Q484.Division.receiveField K p w.asIdeal
  ∃ ι : ∀ v : P, L →+* B v,
    (∀ v, Isometry (ι v) ∧ ∀ z : F, ι v (algebraMap F L z) =
      algebraMap K (B v) (algebraMap F K z)) ∧
    ∀ {C : Type} [NormedField C] [Algebra F C]
      (E : ∀ v : P, B v →+* C) (_ : ∀ v, Continuous (E v))
      (_ : ∀ v (z : F), E v (algebraMap K (B v) (algebraMap F K z)) = algebraMap F C z)
      (r : P),
      (∀ v (y : L), E v (ι v y) = E r (ι r y)) ∧
      ∀ {V : Type} (Γ : V → L) (x : ∀ v : P, V → B v),
        ((∀ v a, E v (x v a) = E r (ι r (Γ a))) ↔
          ∀ v a, x v a = ι v (Γ a)) := by
  intro F K _ _ _ _ _ p hp w _ _ hw P L B
  have lift (v : P) : ∃ u : L →+* B v, Isometry u ∧
      ∀ z : F, u (algebraMap F L z) = algebraMap K (B v) (algebraMap F K z) :=
    (n4ReceiveLocalIsometry (K := K) p w hw v).2
  let ι : ∀ v : P, L →+* B v := fun v => Classical.choose (lift v)
  have hι (v : P) : Isometry (ι v) ∧ ∀ z : F, ι v (algebraMap F L z) =
      algebraMap K (B v) (algebraMap F K z) := Classical.choose_spec (lift v)
  refine ⟨ι, hι, ?_⟩
  intro C _ _ E cont base r
  have same (v : P) (y : L) : E v (ι v y) = E r (ι r y) := by
    have eq : (fun z : L => E v (ι v z)) = (fun z : L => E r (ι r z)) := by
      apply (denseRange_valuedCompletion (pNorm p w hp.out hw)).equalizer
        ((cont v).comp (hι v).1.continuous) ((cont r).comp (hι r).1.continuous)
      funext z
      change E v (ι v (algebraMap F L z)) = E r (ι r (algebraMap F L z))
      rw [(hι v).2, (hι r).2, base v, base r]
    exact congrFun eq y
  refine ⟨same, ?_⟩
  intro V Γ x
  constructor
  · intro h v a
    exact (E v).injective ((h v a).trans (same v (Γ a)).symm)
  · intro h v a
    rw [h v a]
    exact same v (Γ a)
