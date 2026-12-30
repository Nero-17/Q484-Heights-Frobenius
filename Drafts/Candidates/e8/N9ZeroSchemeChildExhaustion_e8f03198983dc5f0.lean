import Mathlib
import N9CutComponentAmbientMax

open CategoryTheory AlgebraicGeometry in
theorem Q484.Local.n9ZeroSchemeChildExhaustion :
    ∀ {Z R B : Scheme.{0}} (t : Z ⟶ R) (j : R ⟶ B)
      [IsClosedImmersion t] [IsClosedImmersion j]
      (T : Set B) (C : Finset B) (z : ↥C → Z)
      (hr : Set.range (fun w : Z => j (t w)) = T)
      (hz : ∀ q : ↥C, j (t (z q)) = q.val)
      (hmem : ∀ q : B, q ∈ C ↔ ∃ D ∈ irreducibleComponents ↥T,
        closure ({q} : Set B) = Set.image (Subtype.val : ↥T → B) D)
      (hcover : ∀ y : B, y ∈ T ↔ ∃ q ∈ C, y ∈ closure ({q} : Set B)),
      ∀ w : Z, closure ({w} : Set Z) ∈ irreducibleComponents Z ↔
        ∃! q : ↥C, z q = w := by
  intro Z R B t j _ _ T C z hr hz hmem hcover
  let F : Z → B := fun w => j (t w)
  have hf : Topology.IsClosedEmbedding F :=
    j.isClosedEmbedding.comp t.isClosedEmbedding
  have hc : ∀ w : Z, closure ({w} : Set Z) = Set.preimage F (closure ({F w} : Set B)) := by
    intro w
    rw [hf.toIsEmbedding.closure_eq_preimage_closure_image, Set.image_singleton]
  have hT : ∀ w : Z, F w ∈ T := by
    intro w
    rw [← hr]
    exact ⟨w, rfl⟩
  have hq : ∀ q : ↥C, F (z q) = q.val := hz
  intro w
  constructor
  · intro hw
    obtain ⟨q, h, hy⟩ := (hcover (F w)).mp (hT w)
    let a : ↥C := ⟨q,h⟩
    have hwa : w ∈ closure ({z a} : Set Z) := by
      rw [hc, hq]
      exact hy
    have sub := closure_minimal (Set.singleton_subset_iff.mpr hwa) isClosed_closure
    have haw : z a ∈ closure ({w} : Set Z) :=
      hw.2 isIrreducible_singleton.closure sub (subset_closure (Set.mem_singleton _))
    have eq : z a = w := ((specializes_iff_mem_closure.mpr hwa).antisymm
      (specializes_iff_mem_closure.mpr haw)).eq
    refine ⟨a, eq, ?_⟩
    intro b hb
    exact Subtype.ext ((hq b).symm.trans ((congrArg F (hb.trans eq.symm)).trans (hq a)))
  · rintro ⟨q, rfl, _⟩
    refine ⟨isIrreducible_singleton.closure, ?_⟩
    intro S hS hs
    obtain ⟨D, hD, hd⟩ := (hmem q.val).mp q.property
    have hsclosed : closure ({q.val} : Set B) ⊆ Set.image F (closure ({z q} : Set Z)) := by
      apply closure_minimal
      · exact Set.singleton_subset_iff.mpr ⟨z q, subset_closure (Set.mem_singleton _), hq q⟩
      · exact hf.isClosedMap _ isClosed_closure
    have forward : closure ({q.val} : Set B) ⊆ Set.image F S := by
      exact hsclosed.trans (Set.image_mono hs)
    rw [hd] at forward
    have back := Q484.Local.n9CutComponentAmbientMax T D hD (Set.image F S)
      (hS.image F hf.continuous.continuousOn) forward
      (by rintro _ ⟨u, _, rfl⟩; exact hT u)
    intro u hu
    rw [hc, hq, hd]
    exact back ⟨u,hu,rfl⟩
