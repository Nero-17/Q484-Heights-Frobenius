import Q484.Height.Quadratic
import Q484.Height.BernardiExtend

namespace Q484.Height

theorem n20_unique_pairing {G K : Type} [AddCommGroup G] [Field K] [CharZero K]
    (S : AddSubgroup G) [S.FiniteIndex] [Module.IsTorsionFree ℤ S]
    (h : S → K) (h0 : h 0 = 0) (even : ∀ x, h (-x) = h x)
    (regular : ∀ x y, x ≠ 0 → y ≠ 0 → x ≠ y → x ≠ -y →
      h (x+y) + h (x-y) = 2*h x + 2*h y) :
    ∃! B : G →+ G →+ K, (∀ x y, B x y = B y x) ∧
      ∀ x : S, B x.val x.val = h x := by
  have quad := quadratic_all h h0 even regular
  let f : G →+ S := (nsmulAddMonoidHom (α := G) S.index).codRestrict S
    (fun x => S.nsmul_index_mem x)
  have hi : 0 < S.index := AddSubgroup.index_pos
  let q := bernardiExtend h f S.index
  have zero : q 0 = 0 := by simp [q, bernardiExtend, h0]
  obtain ⟨symm,left,right,diag⟩ := heightPolar_bilinear q zero
    (bernardiExtend_quadratic h f S.index quad)
  let B : G →+ G →+ K :=
    { toFun := fun x =>
        { toFun := heightPolar q x
          map_zero' := by simp [heightPolar,zero]
          map_add' := right x }
      map_zero' := by
        apply AddMonoidHom.ext
        intro z
        change heightPolar q 0 z = 0
        simp [heightPolar,zero]
      map_add' := fun x y => AddMonoidHom.ext (left x y) }
  have agree (x : S) : B x.val x.val = h x := by
    change heightPolar q x.val x.val = h x
    rw [diag]
    have e := bernardiExtend_nat_eq S h f S.index quad (fun _ => rfl)
      hi.ne' x.val 1 one_ne_zero (by simpa using x.property)
    simpa [q] using e
  refine ⟨B,⟨symm,agree⟩,?_⟩
  rintro C ⟨cs,ca⟩
  have same (x : G) : C x x = B x x := by
    have e := (ca (f x)).trans (agree (f x)).symm
    change C (S.index • x) (S.index • x) = B (S.index • x) (S.index • x) at e
    have hn : (S.index : K) ≠ 0 := Nat.cast_ne_zero.mpr hi.ne'
    rw [map_nsmul, map_nsmul B] at e
    change S.index • C x (S.index • x) = S.index • B x (S.index • x) at e
    rw [map_nsmul, map_nsmul, nsmul_eq_mul, nsmul_eq_mul, nsmul_eq_mul, nsmul_eq_mul] at e
    exact mul_left_cancel₀ hn (mul_left_cancel₀ hn e)
  apply AddMonoidHom.ext
  intro x
  apply AddMonoidHom.ext
  intro y
  have e := same (x+y)
  have bs : B y x = B x y := symm y x
  simp only [map_add, AddMonoidHom.add_apply, same x, same y, cs y x, bs] at e
  apply mul_left_cancel₀ (show (2 : K) ≠ 0 by norm_num)
  linear_combination e

end Q484.Height
