import JOrdinaryAppPad
namespace Q484.Spectral
open scoped Classical
noncomputable section
variable {S J : Type} [Fintype S] [Fintype J]
variable (d : J → S → Type) [∀ j i, Fintype (d j i)] (V : ∀ j, (∀ i, d j i) → ℂ)

def repeatBlockTag (i : S) : (Σ k, d k i) ↪ J × (Σ k, d k i) where
  toFun := fun x => (x.1,x)
  inj' := fun _ _ h => congrArg Prod.snd h
