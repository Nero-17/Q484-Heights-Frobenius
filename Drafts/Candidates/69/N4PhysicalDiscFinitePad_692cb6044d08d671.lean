import Q484.PositiveSection.ZeroSpecializeFin
import Q484.MixedFull.JetRowCosts

theorem Q484.Mixed.n4PhysicalDiscFinitePad :
open Q484.Mixed Q484.Smooth Q484.PositiveSection NumberField in
open scoped Classical in
∀ {F S I : Type} [Field F] [NumberField F] [DecidableEq I] {n d J : ℕ}
  (a : S → I → (Fin d → ℕ) → MvPolynomial (Fin n ⊕ (Fin n × Fin n)) F)
  (bad : FinitePlace F → Finset I) (b : FinitePlace F → ℝ),
  (∀ (v : FinitePlace F) u i, i ∉ bad v → ∀ k ∈ jetIndices d J, ∀ t,
    v ((a u i k).coeff t) ≤ (2:ℝ)^b v) →
  let padded := fun u i (k : Fin d → ℕ) => if (∑ j, k j) < J then a u i k else 0
  (∀ u, productJet J (fun i k => zeroSpecialize (padded u i k)) =
    productJet J (fun i k => zeroSpecialize (a u i k))) ∧
  ∀ (v : FinitePlace F) u i, i ∉ bad v → ∀ k, (∑ j, k j) ≤ J → ∀ t,
    v ((zeroSpecialize (padded u i k)).coeff t) ≤ (2:ℝ)^b v := by
  intro F S I _ _ _ n d J a bad b h padded
  constructor
  · intro u
    apply Matrix.ext
    intro i j
    have hlt : (∑ t, (i.1.val - j.1.val) t) < J :=
      lt_of_le_of_lt (Finset.sum_le_sum (fun t _ => Nat.sub_le (i.1.val t) (j.1.val t))) i.1.property
    have he : padded u j.2 (i.1.val - j.1.val) = a u j.2 (i.1.val - j.1.val) :=
      ite_eq_left hlt
    simp only [Q484.Mixed.productJet, Q484.Arch.shiftedJet, Matrix.of_apply,
      Q484.Smooth.globalJetOrder, Equiv.coe_fn_mk]
    split_ifs <;> first | rfl | rw [he]
  · intro v u i hi k _ t
    apply Q484.PositiveSection.zeroSpecializeFin v _ (by positivity : 0 ≤ (2:ℝ)^b v)
    intro m
    by_cases hk : (∑ j, k j) < J
    · have he : padded u i k = a u i k := ite_eq_left hk
      rw [he]
      exact h v u i hi k ((Q484.Smooth.mem_jetIndices d J k).mpr hk) m
    · have he : padded u i k = 0 := ite_eq_right hk
      rw [he]
      change v (0 : F) ≤ (2:ℝ)^b v
      rw [map_zero]
      positivity
