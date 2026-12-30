import N7ShiftNeighborhoodPhase
import Q484.Readout.ShiftTransport
import Q484.CompareFull.ExpandAlphabet
namespace Q484.Readout
open Q484.PositiveSection Q484.Smooth Q484.CompareFull Matrix MvPolynomial
open scoped Classical Matrix
set_option maxHeartbeats 2200000 in
theorem n7PermutedGeneratorPhase : (open Q484.Readout Q484.PositiveSection Q484.Smooth Q484.CompareFull Matrix MvPolynomial in
open scoped Classical Matrix in
∀ {n N d m : ℕ} [NeZero N] {V G σ A E : Type}
    [AddCommGroup V] [Module ℂ V] [AddCommGroup G] [Group A] [AddCommGroup E] [DistribMulAction A E]
    (label : (Fin n → ZMod N) →+ E) (hi : Function.Injective label)
    (ho : ∀ t : E, N • t = 0 → ∃ v, label v = t)
    (Q : E) (hf : ∀ g : A, g • (N • Q) = N • Q) (g : A)
    (h : Fin d ≃ Unit ⊕ (Option (Fin n) × Fin n))
    (period : (Fin n → ℂ) ≃ₗ[ℂ] V) (exp : V →+ G)
    (ker : ∀ y : Fin n → ℂ, exp (period y) = 0 ↔ ∀ i, ∃ a : ℤ, y i = a)
    (t : V ≃ₗ[ℂ] (Fin n → ℂ)) (mark : V)
    (x : Multiplicative (FullGrid (Fin n) N) → ℂ)
    (coord : Multiplicative (FullGrid (Fin n) N) → (Fin d → ℂ) → σ → ℂ)
    (skipped : Finset (Multiplicative (FullGrid (Fin n) N))),
    let move := fullGridPerm label hi ho Q hf g
    let row := ((shiftQ h N).toEquiv.trans Multiplicative.toAdd).trans
      (shiftTransport label hi ho Q hf g h).toEquiv
    let z := fun (a : Multiplicative (FullGrid (Fin n) N)) (ξ : Fin d → ℂ) =>
      Sum.elim (fun _ : Unit => x a + ξ (h.symm (.inl ()))) (coord a ξ)
    (∀ a b, row (a*b) = row a + row b) ∧
    (∀ a, row a = shiftRow h (move a.toAdd)) ∧
    ((∀ a ∉ skipped, x a = (a.toAdd.1.val : ℂ) / N) →
      ∀ u : BoundedFrequency d m, ∀ a ∉ skipped, ∀ ξ : Fin d → ℂ,
        let b := fun j => -u.val j
        let freq := shiftFreq (shiftBaseFreq h) b
        let δ := shiftDelta (shiftBasisDelta h period t mark) b
        (∏ j, character period exp (freq j) (exp (t.symm (gridLog period t mark (move a.toAdd) j)) +
          exp (t.symm (fun l => ξ (shiftBlock h j l))))) *
          Complex.exp (eval (z a ξ) (additiveCorrection δ) -
            ∑ j, (shiftBasisMatrix h period t mark *ᵥ (fun l => -(u.val l : ℂ))) j * ξ j) =
          ZMod.stdAddChar (dotProduct (fun j => -(u.val j : ZMod N)) (row a)))) := by
  intro n N d m _ V G σ A E _ _ _ _ _ _ label hi ho Q hf g h period exp ker t mark x coord skipped move row z
  have hr (a : Multiplicative (FullGrid (Fin n) N)) :
      row a = shiftRow h (move a.toAdd) :=
    shiftTransport_apply label hi ho Q hf g h a.toAdd
  refine ⟨?_, hr, ?_⟩
  · intro a b
    rw [hr, hr, hr]
    change shiftRow h (fullGridPerm label hi ho Q hf g (a.toAdd + b.toAdd)) = _
    rw [fullGridPerm_add]
    exact funext (shiftRow_add h (move a.toAdd) (move b.toAdd))
  · intro hx u a ha ξ b freq δ
    have hz : z a ξ (.inl ()) = ((move a.toAdd).1.val : ℂ) / N +
        ((1 : ℝ) : ℂ) * ξ (h.symm (.inl ())) := by
      change x a + ξ (h.symm (.inl ())) = (a.toAdd.1.val : ℂ) / N + _
      rw [hx a ha, Complex.ofReal_one, one_mul]
    rw [hr a]
    simpa only [Complex.ofReal_one, one_mul] using
      n7ShiftNeighborhoodPhase h period exp ker t mark u.val (move a.toAdd) 1 ξ (z a ξ) hz

end Q484.Readout
