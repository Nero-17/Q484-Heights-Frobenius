import N9PulledChartCocycle
import N9ActualChartCoordinateFrame

open CategoryTheory AlgebraicGeometry MvPolynomial Q484.Projection.ProjectiveChart
open scoped Classical
set_option backward.isDefEq.respectTransparency false in
theorem Q484.Local.n9CompatibleChartFrame
    {I L : Type} [Field L] {R : Scheme.{0}} (G : R ⟶ space I L)
    (W : R.Opens) (i : I) (hi : W ≤ G ⁻¹ᵁ U L i) :
    let H := {j : I // W ≤ G ⁻¹ᵁ U L j}
    let c := fun (j : H) (k : I) => (R.presheaf.map (homOfLE j.property).op).hom
      ((G.app (U L j.val)).hom (chartEquiv L j.val (specialize L j.val (X k))))
    ∃ M : Submodule Γ(R, W) (H → Γ(R, W)),
      (∀ s, s ∈ M ↔ ∀ j k : H, s j = c j k.val * s k) ∧
      (∀ k : I, (fun j => c j k) ∈ M) ∧
      ∃ e : M ≃ₗ[Γ(R, W)] Γ(R, W),
        (∀ s : M, e s = s.val ⟨i, hi⟩) ∧
        (∀ a : Γ(R, W), ∀ j : H, (e.symm a).val j = c j i * a) := by
  intro H c
  have hc (j k : H) (l : I) : c j k.val * c k l = c j l := by
    have hj := (n9ActualChartCoordinateFrame G j.val W j.property).1
    have hk := (n9ActualChartCoordinateFrame G k.val W k.property).1
    unfold c
    rw [hj k.val, hk l, hj l]
    exact n9PulledChartCocycle G j.val k.val l W j.property k.property
  let M : Submodule Γ(R, W) (H → Γ(R, W)) :=
    { carrier := {s | ∀ j k : H, s j = c j k.val * s k}
      zero_mem' := by intro j k; exact (mul_zero _).symm
      add_mem' := by
        intro x y hx hy j k
        change x j + y j = c j k.val * (x k + y k)
        rw [mul_add, ← hx j k, ← hy j k]
      smul_mem' := by
        intro a x hx j k
        change a * x j = c j k.val * (a * x k)
        rw [hx j k, mul_left_comm] }
  let e : M ≃ₗ[Γ(R, W)] Γ(R, W) :=
    { toFun := fun s => s.val ⟨i, hi⟩
      invFun := fun a => ⟨fun j => c j i * a, by
        intro j k
        change c j i * a = c j k.val * (c k i * a)
        rw [← mul_assoc, hc]⟩
      left_inv := by
        intro s
        apply Subtype.ext
        funext j
        exact (s.property j ⟨i, hi⟩).symm
      right_inv := by
        intro a
        change c ⟨i, hi⟩ i * a = a
        have h : c ⟨i, hi⟩ i = 1 := (n9ActualChartCoordinateFrame G i W hi).2.1
        rw [h, one_mul]
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  exact ⟨M, fun _ => Iff.rfl, fun k j l => (hc j l k).symm, e,
    fun _ => rfl, fun _ _ => rfl⟩
