import N9SpecifiedComponentPrime

open Topology TopologicalSpace PrimeSpectrum

theorem Q484.Local.n9ChartComponentPrime : ∀ {Y : Type} [TopologicalSpace Y] {X : AlgebraicGeometry.Scheme.{0}}
    (j : X → Y) (hj : Topology.IsEmbedding j)
    (T D : Set Y) (hT : IsClosed T) (hDT : D ⊆ T)
    (hmax : ∀ S : Set Y, IsIrreducible S → D ⊆ S → S ⊆ T → S ⊆ D)
    {V : X.Opens} (hV : AlgebraicGeometry.IsAffineOpen V) (x : V)
    (hx : closure ({j x.val} : Set Y) = D)
    (a : X.presheaf.obj (Opposite.op V))
    (hcut : ∀ y : X, y ∈ V → (j y ∈ T ↔ y ∈ X.zeroLocus ({a} : Set ↥(X.presheaf.obj (Opposite.op V))))),
    let A := ↥(X.presheaf.obj (Opposite.op V))
    let I := Ideal.span ({a} : Set A)
    let p := hV.primeIdealOf x
    let Z := PrimeSpectrum.zeroLocus (I : Set A)
    let E : Set ↥Z := {q | j (hV.fromSpec q.val) ∈ D}
    E ∈ irreducibleComponents ↥Z ∧
      p.asIdeal ∈ I.minimalPrimes ∧
      (Subtype.val : ↥Z → PrimeSpectrum A) '' E = PrimeSpectrum.zeroLocus (p.asIdeal : Set A) := by
  intro Y inst X j hj T D hT hDT hmax V hV x hx a hcut A I p Z E
  let φ : PrimeSpectrum A → Y := fun q => j (hV.fromSpec q)
  have hφ : IsEmbedding φ := hj.comp hV.fromSpec.isOpenEmbedding.isEmbedding
  have hp : φ p = j x.val := congrArg j (hV.fromSpec_primeIdealOf x)
  have hz : Z = φ ⁻¹' T := by
    change zeroLocus (Ideal.span ({a} : Set A) : Set A) = _
    rw [zeroLocus_span, ← hV.fromSpec_preimage_zeroLocus]
    ext q
    have hv : hV.fromSpec q ∈ V := by
      change hV.fromSpec q ∈ (V : Set X)
      rw [← hV.range_fromSpec]
      exact ⟨q, rfl⟩
    exact (hcut _ hv).symm
  have hd : closure ({p} : Set (PrimeSpectrum A)) = φ ⁻¹' D := by
    rw [hφ.closure_eq_preimage_closure_image, Set.image_singleton, hp, hx]
  have hsub : φ ⁻¹' D ⊆ Z := by
    rw [hz]
    exact Set.preimage_mono hDT
  have hpd : φ p ∈ D := by
    rw [hp, ← hx]
    exact subset_closure (Set.mem_singleton _)
  let z : ↥Z := ⟨p, hsub hpd⟩
  let ψ : ↥Z → Y := fun q => φ q.val
  have hψ : IsEmbedding ψ := hφ.comp IsEmbedding.subtypeVal
  have hzη : ψ z = j x.val := hp
  have he : closure ({z} : Set ↥Z) = E := by
    rw [hψ.closure_eq_preimage_closure_image, Set.image_singleton, hzη, hx]
    rfl
  have hE : E ∈ irreducibleComponents ↥Z := by
    refine ⟨he ▸ isIrreducible_singleton.closure, ?_⟩
    intro S hS hES
    have hηS : j x.val ∈ ψ '' S := ⟨z, hES hpd, hzη⟩
    have hDS : D ⊆ closure (ψ '' S) := by
      rw [← hx]
      exact closure_mono (Set.singleton_subset_iff.mpr hηS)
    have hST : closure (ψ '' S) ⊆ T := by
      apply closure_minimal _ hT
      rintro _ ⟨q, _, rfl⟩
      exact (show q.val ∈ φ ⁻¹' T from hz ▸ q.property)
    have hSD := hmax _ (hS.image ψ hψ.continuous.continuousOn).closure hDS hST
    intro q hq
    exact hSD (subset_closure (Set.mem_image_of_mem ψ hq))
  have him : (Subtype.val : ↥Z → PrimeSpectrum A) '' E =
      zeroLocus (p.asIdeal : Set A) := by
    rw [← PrimeSpectrum.closure_singleton p, hd]
    apply Set.Subset.antisymm
    · rintro _ ⟨q, hq, rfl⟩
      exact hq
    · intro q hq
      exact ⟨⟨q, hsub hq⟩, hq, rfl⟩
  obtain ⟨r, ⟨hr, er, _⟩, _⟩ := Q484.Local.n9SpecifiedComponentPrime I E hE
  have hv := (zeroLocus_eq_iff (I := r) (J := p.asIdeal)).mp (er.symm.trans him)
  have hrp : r = p.asIdeal := hr.1.1.radical.symm.trans (hv.trans p.isPrime.radical)
  exact ⟨hE, hrp ▸ hr, him⟩
