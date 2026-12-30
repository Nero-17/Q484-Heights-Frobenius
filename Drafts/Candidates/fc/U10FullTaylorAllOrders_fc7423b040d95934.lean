import Q484.MixedSlots.ThreeGridExpansion
import Q484.HeightComplex.TaylorGenerators
import Q484.Readout.DirectionalJet
import U10FullTaylorMarkedFactors
import U10FullTaylorMarkedWords
import U10FullTaylorEmptySlots

open Q484.ChartPhysical Q484.Readout Q484.PositiveSection MvPolynomial
open scoped Classical
set_option maxHeartbeats 3200000
theorem Q484.ChartPhysical.u10FullTaylorAllOrders :
open Q484.ChartPhysical Q484.Readout Q484.PositiveSection MvPolynomial in
open scoped Classical in
∀ {K F E Vars ι G Place : Type} [Field K] [CharZero K] [Field F] [Field E]
  [Fintype Vars] [Fintype ι] {m d : ℕ}
  (B : Fin m → ι → MvPolynomial (Vars ⊕ ι) K)
  (W : Fin d → ι → MvPolynomial (Vars ⊕ ι) K)
  (q x : MvPolynomial (Vars ⊕ ι) K) (slot : Fin m → Vars)
  (values : G → ι → F) (π : Place → Equiv.Perm G)
  (L : Place → Type) [∀ v, Field (L v)] (σ : ∀ v, F →+* L v)
  (u : K →+* E) (ρ : ∀ v, E →+* L v) (Γ : Vars → E)
  (z : ∀ v, L v) (dir : ∀ v, Vars → L v),
  (∀ v i, ρ v (Γ (slot i)) = dir v (slot i) * z v) →
  let D := zeroWordD (threeGridField B)
  (∀ i, D i x = 0) →
  let step := fun f : MvPolynomial (Vars ⊕ ι) K =>
    ∑ i : Fin m, x * X (Sum.inl (slot i)) * D i f
  let Q := fun n : ℕ => C ((n.factorial : K)⁻¹) * step^[n] q
  let read := fun v y => eval₂Hom (eval₂Hom ((ρ v).comp u)
    (fun i => σ v (values (π v y) i))) (fun a => ρ v (Γ a))
  let A := fun v y (j : Fin d → ℕ) (n : ℕ) => ∑ a : Fin n → Fin m,
    read v y (threeGridTaylor W
      (C ((n.factorial : K)⁻¹) * x ^ n * wordDeriv (fun i => D i) a q) j) *
      ∏ k : Fin n, dir v (slot (a k))
  ∀ v y (j : Fin d → ℕ) (n : ℕ),
    read v y (threeGridTaylor W (Q n) j) = A v y j n * z v ^ n := by
  intro K F E Vars ι G Place _ _ _ _ _ _ m d B W q x slot values π L _ σ u ρ Γ z dir hslot D hx step Q read A
  rcases isEmpty_or_nonempty Vars with he | he
  · intro v y j n
    exact ((u10FullTaylorEmptySlots B W q x slot values π L σ u ρ Γ z dir he).2.2.2 v y j n).2
  obtain ⟨v₀⟩ := he
  intro v y j n
  let S : ℕ → Finset (Fin n → Fin m) := fun r => if r = n then Finset.univ else ∅
  let R : ℕ → (Fin n → Fin m) → MvPolynomial (Vars ⊕ ι) K :=
    fun _ a => C ((n.factorial : K)⁻¹) * x ^ n * wordDeriv (fun i => D i) a q
  let slots : ∀ r, (Fin n → Fin m) → Fin r → Vars :=
    fun r a k => if h : r = n then slot (a (Fin.cast h k)) else v₀
  have hsn : S n = Finset.univ := if_pos rfl
  have hln : slots n = fun a k => slot (a k) := by
    funext a k
    simp [slots]
  have hrel : ∀ w r, r ≤ n → ∀ a ∈ S r, ∀ k : Fin r,
      ρ w (Γ (slots r a k)) = dir w (slots r a k) * z w := by
    intro w r _ a ha k
    by_cases hr : r = n
    · subst r
      rw [hln]
      exact hslot w (a k)
    · simp [S, hr] at ha
  have hout := u10FullTaylorMarkedFactors (∑ i, j i) n W S R slots values π L σ u ρ Γ z dir
    hrel v y j le_rfl n le_rfl
  have hword : Q n = ∑ a : Fin n → Fin m, R n a *
      ∏ k : Fin n, (X (Sum.inl (slot (a k))) : MvPolynomial (Vars ⊕ ι) K) :=
    u10FullTaylorMarkedWords B q x slot hx n
  rw [hword]
  simp only [hsn, hln] at hout
  exact hout
