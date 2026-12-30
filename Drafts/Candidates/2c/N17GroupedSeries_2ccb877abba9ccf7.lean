import Q484.HeightGrid.JetSeries

namespace Q484.HeightGrid
open Q484.Crystal MvPolynomial
noncomputable section
open scoped Classical
variable {I J F T : Type} [Field F] [Nonempty I]

/-- Each occurrence contributes one to the degree, including repeated reciprocal coordinates. -/
def MarkSeries.groupedWords (s : Finset T) (w : T → List (MarkParam I J))
    (p : T → MvPolynomial (MarkParam I J) F) : MarkSeries I J F T where
  terms n := s.filter fun b => (w b).length = n
  jet _ b := p b
  index n b j :=
    if h : (w b).length = n then (w b).get ⟨j.val, h.symm ▸ j.isLt⟩
    else .inr (Classical.choice (inferInstance : Nonempty I))

theorem MarkSeries.groupedWords_layer (s : Finset T) (w : T → List (MarkParam I J))
    (p : T → MvPolynomial (MarkParam I J) F) (c : I → F) (n : ℕ) :
    (MarkSeries.groupedWords s w p).layer c n =
      ∑ b ∈ s.filter (fun b => (w b).length = n),
        p b * ∏ j : Fin (w b).length, smallCoordinate c ((w b).get j) := by
  unfold MarkSeries.layer markedLayer
  refine Finset.sum_congr rfl ?_
  intro b hb
  have h : (w b).length = n := (Finset.mem_filter.mp hb).2
  subst n
  simp [MarkSeries.groupedWords]

end
end Q484.HeightGrid
