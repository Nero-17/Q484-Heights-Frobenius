import Mathlib

namespace Q484.Crystal

/-- Correct an arbitrary lift in the vector extension by the unique
kernel element with the prescribed N-multiple. -/
theorem n22UniqueCorrection {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (f : G →+ H) (N : ℕ)
    (hN : Function.Bijective (fun k : f.ker => N • k))
    (a : H) (ha : N • a = 0) (lift : ∃ x, f x = a) :
    ∃! x, f x = a ∧ N • x = 0 := by
  obtain ⟨x,hx⟩ := lift
  let k : f.ker := ⟨N • x, by change f (N • x) = 0; rw [map_nsmul,hx,ha]⟩
  obtain ⟨z,hz⟩ := hN.2 k
  have ez : N • (z : G) = N • x := congrArg Subtype.val hz
  have h0 : f (z : G) = 0 := z.property
  refine ⟨x - z.val, ⟨by rw [map_sub,hx,h0,sub_zero],
    by rw [smul_sub,ez,sub_self]⟩, ?_⟩
  rintro y ⟨hy,ht⟩
  let w : f.ker := ⟨x-y, by change f (x-y) = 0; rw [map_sub,hx,hy,sub_self]⟩
  have hw : N • w = k := by
    apply Subtype.ext
    change N • (x-y) = N • x
    rw [smul_sub,ht,sub_zero]
  have he : x-y = z.val := congrArg Subtype.val (hN.1 (hw.trans hz.symm))
  rw [← he, sub_sub_cancel]

/-- Both specializations of the same corrected section, including
unramified base change when supplied as one of the maps. -/
theorem n22Specializations {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (f : G →+ H) (N : ℕ) (x : G) (ht : N • x = 0)
    (hne : f x ≠ 0) {I : Type*} (ev : I → G →+ G)
    (same : ∀ i, f (ev i x) = f x)
    (hN : Function.Injective (fun k : f.ker => N • k))
    (y : I → G) (hy : ∀ i, f (y i) = f x) (ty : ∀ i, N • y i = 0) :
    ∀ i, ev i x = y i ∧ y i ≠ 0 := by
  intro i
  let k : f.ker := ⟨ev i x - y i, by
    change f (ev i x - y i) = 0
    rw [map_sub,same,hy,sub_self]⟩
  have hk : N • k = N • (0 : f.ker) := by
    rw [smul_zero]
    apply Subtype.ext
    change N • (ev i x - y i) = (0 : G)
    rw [smul_sub,← map_nsmul,ht,map_zero,ty,sub_self]
  refine ⟨sub_eq_zero.mp (show ev i x - y i = 0 from congrArg Subtype.val (hN hk)), ?_⟩
  intro hi
  exact hne (by rw [← hy i,hi,map_zero])

/-- Coefficient bounds with the same a₁ and translation for every label.
No odd-residue-characteristic assumption is needed. -/
theorem n22CorrectedBounds {K : Type*} [NormedField K]
    (ultra : ∀ a b : K, ‖a + b‖ ≤ max ‖a‖ ‖b‖)
    (half : ‖(2 : K)⁻¹‖ ≤ 2)
    {I : Type*} (a₁ c : ℕ → K) (x Y b : I → ℕ → K) (C : ℝ)
    (ha : ∀ n, ‖a₁ n‖ ≤ 1) (hc : ∀ n, ‖c n‖ ≤ C)
    (hx : ∀ i n, ‖x i n‖ ≤ 1) (hY : ∀ i n, ‖Y i n‖ ≤ 1)
    (hb : ∀ i n, ‖b i n - a₁ n / 2‖ ≤ 1) :
    ∀ i n, ‖x i n + c n‖ ≤ max 1 C ∧ ‖Y i n‖ ≤ 1 ∧ ‖b i n‖ ≤ 2 := by
  intro i n
  refine ⟨(ultra _ _).trans (max_le_max (hx i n) (hc n)),hY i n,?_⟩
  have hh : ‖a₁ n / 2‖ ≤ 2 := by
    rw [div_eq_mul_inv,norm_mul]
    exact (mul_le_mul (ha n) half (norm_nonneg _) zero_le_one).trans (by norm_num)
  have h := (ultra (b i n - a₁ n / 2) (a₁ n / 2)).trans
    (max_le ((hb i n).trans (by norm_num : (1 : ℝ) ≤ 2)) hh)
  rwa [sub_add_cancel] at h

end Q484.Crystal
