import Q484.MixedSlots.ThreeGridExpansion
import Q484.MixedSlots.ThreeGridPlaceReadN6
import Q484.MixedFull.SampleTransport

open Q484.ChartPhysical Q484.Local Q484.Smooth Q484.Mixed Q484.Arch MvPolynomial Q484.Readout
open scoped Classical
theorem Q484.ChartPhysical.u10FullTaylorRawLayers :
open Q484.ChartPhysical Q484.Local Q484.Smooth Q484.Mixed Q484.Arch MvPolynomial in
open scoped Classical in
∀ {K F Vars ι G Ω Place I : Type} [Field K] [Field F] [Algebra K F]
  [Fintype Vars] [Fintype ι] [DecidableEq G] {d : ℕ} (J H : ℕ)
  (W : Fin d → ι → MvPolynomial (Vars ⊕ ι) K)
  (Q : Ω → ℕ → MvPolynomial (Vars ⊕ ι) K)
  (values : G → ι → F) (π : Place → Equiv.Perm G)
  (L : Place → Type) [∀ v, Field (L v)] (σ : ∀ v, F →+* L v)
  (point : ∀ v, Vars → L v) (e : I ≃ JetIndex d J × G),
  let q := fun t => ∑ n ∈ Finset.range (H+1), Q t n
  let P := fun t j => ∑ n ∈ Finset.range (H+1), threeGridTaylor W (Q t n) j
  let raw := fun t => productJet J (fun y j =>
    MvPolynomial.map (eval₂Hom (algebraMap K F) (values y)) (threeGridTaylor W (q t) j))
  (∀ t (j : Fin d → ℕ), (∑ i, j i) ≤ J → threeGridTaylor W (q t) j = P t j) ∧
  (∀ t, raw t = productJet J (fun y j =>
    MvPolynomial.map (eval₂Hom (algebraMap K F) (values y)) (P t j))) ∧
  ∀ v t,
    ((waveShear ((e.trans (productPerm d J (π v))).trans e.symm)
      ((raw t).submatrix e e)).map (MvPolynomial.map (σ v))).map (eval (point v)) =
    (productJet J (fun y j => eval₂Hom (eval₂Hom ((σ v).comp (algebraMap K F))
      (fun i => σ v (values (π v y) i))) (point v) (P t j))).submatrix e e := by
  intro K F Vars ι G Ω Place I _ _ _ _ _ _ d J H W Q values π L _ σ point e q P raw
  have layer (t : Ω) (j : Fin d → ℕ) : threeGridTaylor W (q t) j = P t j := by
    let D := Q484.PositiveSection.zeroWordD (threeGridField W)
    have hw {n : ℕ} (a : Fin n → Fin d)
        (f : ℕ → MvPolynomial (Vars ⊕ ι) K) :
        wordDeriv (fun i => D i) a (∑ l ∈ Finset.range (H+1), f l) =
        ∑ l ∈ Finset.range (H+1), wordDeriv (fun i => D i) a (f l) := by
      induction n generalizing f with
      | zero => simp only [wordDeriv]
      | succ n ih =>
        simp only [wordDeriv, map_sum]
        exact ih (Fin.tail a) (fun l => D (a 0) (f l))
    unfold P q threeGridTaylor
    rw [← map_sum]
    apply congrArg threeGridPack
    unfold nodeDerivativePolynomial wordCoefficient
    rw [Finset.sum_comm (s := Finset.range (H+1))]
    apply Finset.sum_congr rfl
    intro a _
    by_cases ha : wordIndex ⟨∑ i, j i, a⟩ = j
    · simp only [ha, if_true, ← Finset.mul_sum]
      exact congrArg (fun b => C (((∑ i, j i).factorial : K)⁻¹) * b) (hw a (Q t))
    · simp [ha]
  have hr (t : Ω) : raw t = productJet J (fun y j =>
      MvPolynomial.map (eval₂Hom (algebraMap K F) (values y)) (P t j)) := by
    simp only [raw, layer]
  refine ⟨fun t j _ => layer t j, hr, ?_⟩
  intro v t
  rw [sampleTransport, hr t]
  exact congrArg (fun A => A.submatrix e e)
    (threeGridPlaceReadN6 J values (P t) (π v) (σ v) (point v))
