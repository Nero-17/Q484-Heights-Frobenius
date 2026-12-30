import Mathlib

theorem Q484.Local.n9OverlapRatioLength : ∀ {X : AlgebraicGeometry.Scheme.{0}} (x : X),
    let S := ↥(X.presheaf.stalk x)
    ∀ (Xi Xj : Sˣ) (a b : S), (Xi : S) * a = (Xj : S) * b →
      let v : Sˣ := Xi * Xj⁻¹
      b = (v : S) * a ∧
      Ideal.span ({b} : Set S) = Ideal.span ({a} : Set S) ∧
      Module.length S (S ⧸ Ideal.span ({a} : Set S)) =
        Module.length S (S ⧸ Ideal.span ({b} : Set S)) := by
  intro X x
  dsimp only
  intro Xi Xj a b hab
  dsimp only
  have h : b = (↑(Xi * Xj⁻¹) : ↥(X.presheaf.stalk x)) * a := by
    calc
      b = ((Xj : ↥(X.presheaf.stalk x)) * b) * ↑(Xj⁻¹) := by
        rw [mul_comm (Xj : ↥(X.presheaf.stalk x)) b, mul_assoc]
        simp
      _ = ((Xi : ↥(X.presheaf.stalk x)) * a) * ↑(Xj⁻¹) := by rw [hab]
      _ = _ := by rw [Units.val_mul, mul_right_comm]
  have he : Ideal.span ({b} : Set ↥(X.presheaf.stalk x)) =
      Ideal.span ({a} : Set ↥(X.presheaf.stalk x)) := by
    rw [h]
    exact Ideal.span_singleton_mul_left_unit (Xi * Xj⁻¹).isUnit a
  exact ⟨h, he, by rw [he]⟩
