import Mathlib

namespace Q484.Mixed

theorem n14PrimeLift :
    ∀ {G A : Type} [Group G] [AddCommGroup A]
      (ρ : G → A →+ A) (x : A),
      (∀ y, ρ 1 y = y) →
      (∀ g h y, ρ (g * h) y = ρ g (ρ h y)) →
      (∀ g, ρ g x = x) →
      (∃ c : ℕ, 0 < c ∧ ∀ N ℓ : ℕ, 0 < N → ℓ.Prime → ℓ ∣ N → ¬ ℓ ∣ c →
        ∀ q : A, N • q = x → ∀ z : A, ℓ • z = 0 →
          ∃ g : G, (N / ℓ) • (ρ g q - q) = z ∧
            ∀ y : A, N • y = 0 → ρ g y = y) →
      ∃ bound : ℕ, 0 < bound ∧ ∀ N : ℕ, 0 < N →
        ∃ H : Subgroup G, (∀ g : G, g ∈ H ↔ ∀ y : A, N • y = 0 → ρ g y = y) ∧
          ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ N → bound < ℓ →
            ∀ q : A, N • q = x →
              Set.range (fun g : H => (N / ℓ) • (ρ g.val q - q)) = {z : A | ℓ • z = 0} := by
  intro G A _ _ ρ x hone hmul hx proj
  obtain ⟨c, hc, cover⟩ := proj
  refine ⟨c, hc, ?_⟩
  intro N hN
  let H : Subgroup G :=
    { carrier := {g | ∀ y : A, N • y = 0 → ρ g y = y}
      one_mem' := fun y _ => hone y
      mul_mem' := by
        intro g h hg hh y hy
        exact (hmul g h y).trans ((congrArg (ρ g) (hh y hy)).trans (hg y hy))
      inv_mem' := by
        intro g hg y hy
        calc
          ρ g⁻¹ y = ρ g⁻¹ (ρ g y) := congrArg (ρ g⁻¹) (hg y hy).symm
          _ = ρ (g⁻¹ * g) y := (hmul _ _ _).symm
          _ = y := by rw [inv_mul_cancel, hone] }
  refine ⟨H, fun _ => Iff.rfl, ?_⟩
  intro ℓ hp hd hlarge q hq
  ext z
  constructor
  · rintro ⟨g, rfl⟩
    change ℓ • ((N / ℓ) • (ρ g.val q - q)) = 0
    rw [← mul_smul, Nat.mul_div_cancel' hd, smul_sub, ← map_nsmul, hq, hx, sub_self]
  · intro hz
    obtain ⟨g, he, hf⟩ := cover N ℓ hN hp hd
      (fun h => (Nat.not_le_of_gt hlarge) (Nat.le_of_dvd hc h)) q hq z hz
    exact ⟨⟨g, hf⟩, he⟩

#print axioms n14PrimeLift
end Q484.Mixed
