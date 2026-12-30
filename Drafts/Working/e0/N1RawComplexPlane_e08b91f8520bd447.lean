import N50_Plane
import N51
import Q484.Perimeter.FlatLaw
import Q484.Spectral.SubsetDiagonal

namespace Q484.Perimeter
open Q484.Spectral Q484.Tensor Q484.OneEquation
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000

def n1RawCoords (z : ℂ) : ℝ × ℝ := (z.re,z.im)
def n1RawMap (x : ℝ × ℝ) : ℂ := x.1 + x.2 * Complex.I
def n1RawPrice (V : Set ℂ) := δ (n1RawCoords '' V)
def n1RawCost (raw : ProbeGlobalCost) (S : Type) [Fintype S] (p : S → ℂ)
    (D : S → Type) [∀ i, Fintype (D i)] (V : (∀ i, D i) → ℂ) :=
  raw S (fun i => n1RawCoords (p i)) D V
