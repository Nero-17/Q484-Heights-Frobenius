import Q484.ExtensionsFull.GridFit
import Q484.Tensor.FieldGrid
import N4GridCoeffDescent

namespace Q484.ExtensionsFull

theorem n4GridCommonFit :
∀ {F L V P J : Type} [Field F] [CharZero F] [Field L]
  [Fintype V] [DecidableEq V] [Fintype J] {size t d : ℕ}
  (K : P → Type) [∀ v, NormedField (K v)]
  (embed : ∀ v, F →+* K v) (ι : ∀ v, L →+* K v) (Γ : V → L)
  (ultra : ∀ v, ∀ x y : K v, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
  (enum : J ≃ (V → Fin size)) (hsz : t * d < size)
  (grid : P → V → Fin size → ℤ) (inj : ∀ v a, Function.Injective (grid v a))
  (p : P → Fin t → MvPolynomial V F) (degree : ∀ v k, (p v k).totalDegree ≤ d)
  (M : Fin t → F) (sample : P → J → Fin t → F)
  (nodes : ∀ v j k, sample v j k = MvPolynomial.eval (fun a => (grid v a (enum j a) : F)) (p v k))
  (B δ : P → ℝ) (hB : ∀ v, 1 ≤ B v) (hd : ∀ v, 0 ≤ δ v) (hle : ∀ v, δ v ≤ B v)
  (entry : ∀ v k, ‖embed v (M k)‖ ≤ B v)
  (localFit : ∀ v k, ‖embed v (M k) -
    MvPolynomial.eval (fun a => ι v (Γ a)) (MvPolynomial.map (embed v) (p v k))‖ ≤ δ v),
  ∀ v, ‖embed v (∏ k, M k) - ∑ j, ι v (∏ a, (Lagrange.basis Finset.univ
    (fun k => (grid v a k : L)) (enum j a)).eval (Γ a)) *
    embed v (∏ k, sample v j k)‖ ≤ δ v * B v ^ t := by
  intro F L V P J _ _ _ _ _ _ size t d K _ embed ι Γ ultra enum hsz grid inj p degree M sample nodes B δ hB hd hle entry localFit v
  have fit := gridFit (embed v) (ultra v) (grid v) (inj v) hsz
    (fun a => ι v (Γ a)) (p v) (degree v) M (hB v) (hd v) (hle v)
    (entry v) (localFit v)
  rw [← Equiv.sum_comp enum] at fit
  simp only [n4GridCoeffDescent (embed v) (ι v) (grid v) Γ] at fit
  simp only [nodes]
  exact fit

end Q484.ExtensionsFull
