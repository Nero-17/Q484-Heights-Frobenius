import U28ActualBoundary
namespace Q484.Unnumbered20
open Q484.Tensor Q484.Spectral Real
open scoped Classical
noncomputable section

def u28ExtendedCost (T : ImageTarget) {S : Type} [Fintype S] (x : S → T.Y)
    (D : S → Type) [∀ i, Fintype (D i)] (V : (∀ i, D i) → ℂ) : WithBot ℝ :=
  if V = 0 then ⊥ else ↑(T.cost S x D V)
end
end Q484.Unnumbered20
