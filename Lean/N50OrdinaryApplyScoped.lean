import Q484.Unnumbered.AppBTreeInputN7
import Q484.Spectral.ATGTriangle25
import Q484.Boundary25.Flux
import Q484.Spectral.UnitTerminalFlux
import Q484.Spectral.SJActualInjective23

namespace Q484.Unnumbered
open Q484.Perimeter Q484.Spectral Q484.Tensor Q484.OneEquation Real
open scoped Classical
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192

theorem n50OrdinaryApplyScoped : ∀ {S J : Type} [Fintype S] [Fintype J]
    (p : S → ℝ × ℝ) (hp : Function.Injective p)
    (support : J → Set S) (A : J → Type) [∀ j, Fintype (A j)]
    (ha : ∀ j, 0 < Fintype.card (A j)) (hs : ∀ j, (support j).Nontrivial)
    (D : S → Type) [∀ i, Fintype (D i)] (read : ∀ i, D i ≃ (∀ j, i ∈ support j → A j))
    (Z G : (∀ i, D i) → ℝ) (b q : ℕ)
    (hZ : ∀ z, ∃ a : ℤ, Z z = (a : ℝ) / 2 ^ b)
    (hG : ∀ z, ∃ a : ℤ, G z = 2 ^ q * (a : ℝ)) (hq : 0 < q)
    (extension : atg33Placement25) (comparison : atg34Comparison25)
    (boundary : ATG58Boundary71Plane25)
    (M : ℝ) {V : Type} [Fintype V] (e : S ↪ V) (x : V → ℝ × ℝ)
    (coord : ∀ i, x (e i) = p i)
    (v : ℕ → V) (parent : ℕ → ℕ) (n : ℕ)
    (prior : ∀ k < n, parent k ≤ k)
    (fresh : ∀ k < n, ∀ i ≤ k, v i ≠ v (k+1))
    (cover : ∀ a, ∃ i ≤ n, v i = a)
    (hM : 0 ≤ M)
    (bound : ∀ T ∈ ordinaryTargets, ∀ a : ℝ, 0 < a → ∀ y : S → T.Y,
      (∀ i j, a * T.dist (y i) (y j) ≤ cartesianLength (p i) (p j)) →
      a * T.cost S y D (fun i => (Z i : ℂ)) ≤ M),
    let L := ∑ k ∈ Finset.range n, cartesianLength (x (v (parent k))) (x (v (k+1)))
    let Y := originalIndicator support A D read
    let ρ := log (1+3*(frob (Y-Z-G) / frob Y)) / log 2 + (b : ℝ) / (b + (q : ℝ))
    let w := ∑ j, (log (Fintype.card (A j)) / log 2) * δ (p '' support j)
    ∀ U K gap : ℝ, 2 ≤ U → L ≤ K →
      siteDiameter p * (log (Fintype.card (∀ i, D i)) / log 2) ≤ K * U^101 →
      ρ * U^101 ≤ 1 → M ≤ w - gap + K * U → K * U + 3*K < gap → False := by
  intro S J _ _ p hp support A _ ha hs D _ read Z G b q hZ hG hq
    extension comparison boundary M V _ e x coord v parent n prior fresh cover hM bound
  have sub : n6CatTargets ⊆ ordinaryTargets := by
    intro T ht
    obtain ⟨_, _, _, metric, geo⟩ := ht.2
    exact ⟨ht.1, planeExtensionN6 T metric (catPlaneN6 geo)⟩
  have flux : fixedTerminalFlux ordinaryTargets := terminalFlux_of_unit n6CatTargets sub
    (n6CanonicalFlux (n6CanonicalExtension (n7GeometrySourceExtension
      (n7ATGExtension (extensionFromATG25 extension comparison))))
      (sjBoundaryOfATG71N7 (sjATG71_of_plane25 boundary)))
  exact uniform_chain_tree_inputN7 p hp support A ha hs D read Z G b q hZ hG hq
    ordinaryTargets (fun _ ht => ht.1) (fun _ ht => ht.2) flux M e x coord v parent n
    prior fresh cover hM bound

end Q484.Unnumbered
