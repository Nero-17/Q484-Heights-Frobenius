import Q484.Geometry.Density
import JMapTowerN18endo

namespace Q484.Height
open Q484.Geometry TopologicalSpace

set_option maxHeartbeats 1000000 in
theorem n18_geometric_detector {I E : Type} [Fintype I] [DecidableEq I] [AddCommGroup E]
    [TopologicalSpace (I → E)] [NoetherianSpace (I → E)]
    (tr : ∀ a : I → E, Continuous (fun x : I → E => a + x))
    (inv : Continuous (fun x : I → E => -x)) (P : I → E)
    (independent : ∀ (a : I → ℤ) (m : ℤ), m ≠ 0 →
      m • (∑ i, a i • P i) = 0 → a = 0)
    (θ θbar conjugation : E →+ E) (t d : ℤ)
    (order : (θ = 0) ∨
      (t^2 - 4*d ≠ 0 ∧ (∀ y, θbar y = t • y - θ y) ∧
      (∀ y, θ (θ y) = t • θ y - d • y) ∧
      (∀ i, conjugation (P i) = P i) ∧
      (∀ i, conjugation (θ (P i)) = θbar (P i))))
    (maps : AddSubgroup ((I → E) →+ E))
    (projections : ∀ i, Q484.Geometry.detectorProjection i ∈ maps)
    (div : ∀ n : ℕ, 0 < n → Function.Surjective (fun y : E => n • y))
    (rows : ∀ f ∈ maps, ∀ i, ∃ a b : ℤ, (θ = 0 → b = 0) ∧
      ∀ y, Q484.Geometry.rowComponent f i y = a • y + b • θ y)
    (split : let B := Q484.Geometry.componentIn
                (Q484.Geometry.pointClosure (AddSubgroup.zmultiples P) tr inv) tr inv
             B ≠ ⊤ → ∃ (n : ℕ) (e : (I → E) →+ (I → E)), 0 < n ∧
               (∀ i, (Q484.Geometry.detectorProjection i).comp e ∈ maps) ∧
               (∀ y, e y ∈ B) ∧ (∀ y ∈ B, e y = n • y)) :
    DenseRange (fun n : ℤ => n • P) := by
  refine (n18_endo_dense P (fun y => y) independent θ θbar conjugation t d order ?_).2
  intro Z closed proper contains
  let H := pointClosure (AddSubgroup.zmultiples P) tr inv
  let K := identityComponentSubgroup (subgroup_translate H tr) (subgroup_invert H inv)
  let B := componentIn H tr inv
  have below : (H : Set (I → E)) ⊆ Z := by
    apply closure_minimal _ closed
    rintro _ ⟨n,rfl⟩
    exact contains n
  have smaller : B ≠ ⊤ := by
    intro eq
    apply proper
    apply Set.eq_univ_of_forall
    intro y
    have mem : y ∈ B := by rw [eq]; trivial
    obtain ⟨z,_,rfl⟩ := mem
    exact below z.property
  obtain ⟨f,hf,ne,kill⟩ := detector_of_quasiProjection B maps projections div split smaller
  choose a b hb formula using rows f hf
  have expansion (y : I → E) : f y = ∑ i, (a i • y i + b i • θ (y i)) := by
    rw [row_expansion f y]
    exact Finset.sum_congr rfl (fun i _ => formula i (y i))
  have hne : a ≠ 0 ∨ b ≠ 0 := by
    by_contra! h
    apply ne
    apply AddMonoidHom.ext
    intro y
    rw [expansion]
    simp [h.1,h.2]
  letI : NoetherianSpace H := Topology.IsInducing.noetherianSpace (i := H.subtype) ⟨rfl⟩
  letI : Finite (H ⧸ K) :=
    finite_identityComponent_quotient (subgroup_translate H tr) (subgroup_invert H inv)
  letI : K.FiniteIndex := AddSubgroup.finiteIndex_iff_finite_quotient.mpr inferInstance
  have hp : P ∈ H := subset_closure (AddSubgroup.mem_zmultiples P)
  have hm : K.index • P ∈ B :=
    ⟨K.index • (⟨P,hp⟩ : H), K.nsmul_index_mem _, rfl⟩
  refine ⟨a,b,(K.index : ℤ),Int.natCast_ne_zero.mpr
    (show 0 < K.index from AddSubgroup.index_pos).ne',fun h => funext (fun i => hb i h),hne,?_⟩
  rw [← expansion P, natCast_zsmul, ← map_nsmul]
  exact kill _ hm

end Q484.Height
