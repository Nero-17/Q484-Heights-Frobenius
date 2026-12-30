import JOrdinaryAppSigma
import JOrdinaryAppInsert
import Q484.Spectral.N6CanonicalFlux

namespace Q484.Spectral
open Q484.ExtensionsFull Q484.Unnumbered20 Q484.Tensor Q484.Perimeter Real
open scoped Classical

noncomputable def ordinaryLogCost (T : ImageTarget) {S : Type} [Fintype S]
    (x : S → T.Y) (D : S → Type) [∀ i, Fintype (D i)] (V : (∀ i, D i) → ℂ) :
    WithBot ℝ := if V = 0 then ⊥ else ↑(T.cost S x D V)
