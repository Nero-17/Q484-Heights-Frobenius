import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.MeasureTheory.Measure.Restrict

namespace Q484.PackSeven
open MeasureTheory

/- N6Kodaira 在连续代表由几乎处处相等转为逐点相等时，
以 n6AtlasGlobalAdjoint 同一图册及体积实例化本引理，取得 μ.IsOpenPosMeasure。
原几何须给出覆盖、图映射及双逆、连续可测性、push 和 μ₀ 的开集正性。
此步只用到左逆和逆图的连续性，保留同一双向图接口。 -/
theorem n6AtlasFullSupport {X V α : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace V] [MeasurableSpace V] [BorelSpace V]
    (μ : Measure X) (μ₀ : Measure V) [μ₀.IsOpenPosMeasure]
    (Ω : α → Set V) (U : α → Set X) (e : α → X → V) (p : α → V → X)
    (cover : ∀ x, ∃ k, x ∈ U k)
    (maps : ∀ k x, x ∈ U k → e k x ∈ Ω k)
    (_back : ∀ k y, y ∈ Ω k → p k y ∈ U k)
    (_rightInv : ∀ k y, y ∈ Ω k → e k (p k y) = y)
    (leftInv : ∀ k x, x ∈ U k → p k (e k x) = x)
    (hΩ : ∀ k, IsOpen (Ω k)) (_hU : ∀ k, IsOpen (U k))
    (_ce : ∀ k, ContinuousOn (e k) (U k)) (cp : ∀ k, ContinuousOn (p k) (Ω k))
    (he : ∀ k, Measurable (e k))
    (push : ∀ k, (μ.restrict (U k)).map (e k) = μ₀.restrict (Ω k)) :
    μ.IsOpenPosMeasure := by
  constructor
  rintro S hS ⟨x, hx⟩
  obtain ⟨k, hk⟩ := cover x
  let A := Ω k ∩ p k ⁻¹' S
  have ha : IsOpen A := (cp k).isOpen_inter_preimage (hΩ k) hS
  have ne : A.Nonempty := by
    refine ⟨e k x, maps k x hk, ?_⟩
    change p k (e k x) ∈ S
    rwa [leftInv k x hk]
  have sub : A ⊆ Ω k := Set.inter_subset_left
  have le : μ₀ A ≤ μ S := by
    calc
      μ₀ A = (μ₀.restrict (Ω k)) A := by
        rw [Measure.restrict_apply ha.measurableSet, Set.inter_eq_self_of_subset_left sub]
      _ = μ ((e k ⁻¹' A) ∩ U k) := by
        rw [← push k, Measure.map_apply (he k) ha.measurableSet,
          Measure.restrict_apply ((he k) ha.measurableSet)]
      _ ≤ μ S := by
        apply measure_mono
        rintro y ⟨hy, hyU⟩
        have h : p k (e k y) ∈ S := hy.2
        rwa [leftInv k y hyU] at h
  exact ((ha.measure_pos μ₀ ne).trans_le le).ne'

#print axioms n6AtlasFullSupport
end Q484.PackSeven
