import JMapN22LocalWeight
import JMapN22PowBridgeNat

namespace Q484.Crystal

theorem n22LocalJoinActual (K : Type) [Field K] [NumberField K]
    (J : Type) [Fintype J] (b : J → Kˣ) (C : ℝ) (I : ℕ → Type)
    (x : (N : ℕ) → NumberField.FinitePlace K → I N → Fin 3 → ℝ)
    (bound : ∀ N, 0 < N → ∀ w i j, x N w i j ≤
      (∑ t, max 0 (Real.log (w (b t : K)))) + C * (-Real.log (w (N : K)))) :
    ∃ M k : ℕ, 0 < M ∧ ∀ N, 0 < N → ∀ w,
      (∀ i j, x N w i j ≤ -Real.log (w ((M*N^k : ℕ) : K))) ∧
      ∀ D : ℕ, ∀ a : Fin D → I N × Fin 3,
        (∑ r, x N w (a r).1 (a r).2) ≤ -Real.log (w (((M*N^k)^D : ℕ) : K)) := by
  classical
  obtain ⟨mul, nn, pos⟩ := n22LocalWeight K
  have hu : ∀ t, ∀ᶠ w : NumberField.FinitePlace K in Filter.cofinite, w (b t : K) = 1 :=
    fun t => NumberField.FinitePlace.hasFiniteMulSupport (b t).ne_zero
  have hf : {w : NumberField.FinitePlace K | ¬ (∀ t, w (b t : K) = 1)}.Finite :=
    Filter.eventually_all.mpr hu
  refine n22FiniteDenominatorOfMulNat
    (fun (w : NumberField.FinitePlace K) (m : ℕ) => -Real.log (w (m : K)))
    mul nn pos
    (fun w => ∑ t, max 0 (Real.log (w (b t : K)))) hf.toFinset ?_ C I x bound
  intro w hw
  have h : ∀ t, w (b t : K) = 1 := by
    by_contra hn
    exact hw (hf.mem_toFinset.mpr hn)
  simp [h]

end Q484.Crystal
