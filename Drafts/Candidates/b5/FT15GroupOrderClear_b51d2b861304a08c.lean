import Mathlib

namespace Q484.Tensor
open scoped Classical NumberField

theorem ft15GroupOrderClear :
  ∀ {β G : Type} [Fintype β] [Fintype G] (k d N : ℕ) [NeZero N]
  (q : Fin k × β → G → Fin d → ZMod N),
  (∀ j, Function.Bijective (q j)) →
  Fintype.card (Fin k × β → G) = N ^ (d * k * Fintype.card β) ∧
  ∀ c₀ T : ℕ,
  (Fintype.card (Fin k × β → G) * c₀ ^ T * T.factorial ∣
    N ^ (d * k * Fintype.card β) * T.factorial * c₀ ^ T) ∧
  ∀ {F J : Type} [Field F] [NumberField F] (p : MvPolynomial J F),
    (∃ b : MvPolynomial J (𝓞 F),
      MvPolynomial.C ((Fintype.card (Fin k × β → G) * c₀ ^ T * T.factorial : ℕ) : F) * p =
        MvPolynomial.map (algebraMap (𝓞 F) F) b) →
    ∃ b : MvPolynomial J (𝓞 F),
      MvPolynomial.map (algebraMap (𝓞 F) F) b =
        MvPolynomial.C ((N ^ (d * k * Fintype.card β) * T.factorial * c₀ ^ T : ℕ) : F) * p := by
  classical
  intro β G _ _ k d N _ q hq
  have hcard : Fintype.card (Fin k × β → G) = N ^ (d * k * Fintype.card β) := by
    let e : (Fin k × β → G) ≃ (Fin k × β → Fin d → ZMod N) :=
      Equiv.piCongrRight (fun j => Equiv.ofBijective (q j) (hq j))
    rw [Fintype.card_congr e, Fintype.card_fun, Fintype.card_fun, ZMod.card,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, ← pow_mul, Nat.mul_assoc]
  refine ⟨hcard, ?_⟩
  intro c₀ T
  have hd : Fintype.card (Fin k × β → G) * c₀ ^ T * T.factorial =
      N ^ (d * k * Fintype.card β) * T.factorial * c₀ ^ T := by
    rw [hcard, mul_right_comm]
  refine ⟨dvd_of_eq hd, ?_⟩
  intro F J _ _ p hp
  obtain ⟨b,hb⟩ := hp
  exact ⟨b, by rw [← hd]; exact hb.symm⟩

end Q484.Tensor
