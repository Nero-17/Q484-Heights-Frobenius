import Q484.Division.Receive
import N4ReceiveLocalIsometry
import Q484.Mixed.ClosureField
import N4ReceiveCommon
import N4ReferenceGamma

namespace Q484.Division

theorem n4AcrossLevelsGamma : ∀ {F C V : Type} [Field F] [NumberField F] [NormedField C] [Algebra F C]
  (p : ℕ) [hp : Fact p.Prime]
  (w : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F))
  [w.asIdeal.IsMaximal] [w.asIdeal.LiesOver (Ideal.span {(p : ℤ)})]
  (hw : (p : NumberField.RingOfIntegers F) ∈ w.asIdeal),
  let L := Q484.Division.ValuedCompletion (Q484.Division.pNorm p w hp.out hw)
  ∀ (point : V → C) (_ : ∀ i, point i ∈ closure (Set.range (algebraMap F C)))
    (_ : ∃ φ : L →+* C, Isometry φ ∧ ∀ z : F, φ (algebraMap F L z) = algebraMap F C z),
    ∃! Γ : V → L,
      (∀ φ : L →+* C, Isometry φ → (∀ z : F, φ (algebraMap F L z) = algebraMap F C z) →
        ∀ i, φ (Γ i) = point i) ∧
      ∀ {K : Type} [Field K] [NumberField K] [Algebra F K],
        let P := ↥(IsDedekindDomain.primesOverFinset w.asIdeal (NumberField.RingOfIntegers K))
        let B := Q484.Division.receiveField K p w.asIdeal
        ∃ ι : ∀ v : P, L →+* B v,
          (∀ v, Isometry (ι v) ∧ ∀ z : F, ι v (algebraMap F L z) =
            algebraMap K (B v) (algebraMap F K z)) ∧
          ∀ (σ : P → K →ₐ[F] C) (e : ∀ v : P, B v ≃+* Q484.Mixed.closureField (σ v))
            (x : ∀ v : P, V → B v),
            (∀ v, Isometry (e v) ∧
              (∀ z : K, e v (algebraMap K (B v) z) = Q484.Mixed.closureFieldMap (σ v) z) ∧
              (Q484.Mixed.closureField (σ v)).val ∘ (e v ∘ x v) = point) →
            ∀ v i, x v i = ι v (Γ i) := by
  intro F C V _ _ _ _ p hp w _ _ hw L point mem hex
  obtain ⟨φ, hφ, base⟩ := hex
  obtain ⟨Γ, image, unique⟩ := n4ReferenceGamma φ hφ base point mem
  have universal (ψ : L →+* C) (hψ : Isometry ψ)
      (hbase : ∀ z : F, ψ (algebraMap F L z) = algebraMap F C z) (i : V) :
      ψ (Γ i) = point i := by
    have same : (fun y : L => ψ y) = (fun y : L => φ y) := by
      apply (denseRange_valuedCompletion (pNorm p w hp.out hw)).equalizer
        hψ.continuous hφ.continuous
      funext z
      exact (hbase z).trans (base z).symm
    exact (congrFun same (Γ i)).trans (congrFun image i)
  refine ⟨Γ, ⟨universal, ?_⟩, ?_⟩
  · intro K _ _ _ P B
    obtain ⟨ι, hi, _⟩ := n4ReceiveCommon (K := K) p w hw
    refine ⟨ι, hi, ?_⟩
    intro σ e x hx v i
    let E : B v →+* C :=
      (Q484.Mixed.closureField (σ v)).val.toRingHom.comp (e v).toRingHom
    have he : Isometry E :=
      (Q484.Mixed.closureField_isometry (σ v)).comp (hx v).1
    have hb (z : F) : E (ι v (algebraMap F L z)) = algebraMap F C z := by
      rw [(hi v).2 z]
      change (Q484.Mixed.closureField (σ v)).val
        (e v (algebraMap K (B v) (algebraMap F K z))) = _
      rw [(hx v).2.1]
      exact (σ v).commutes z
    apply E.injective
    exact (congrFun (hx v).2.2 i).trans
      (universal (E.comp (ι v)) (he.comp (hi v).1) hb i).symm
  · intro other hother
    apply unique other
    funext i
    exact hother.1 φ hφ base i

end Q484.Division
