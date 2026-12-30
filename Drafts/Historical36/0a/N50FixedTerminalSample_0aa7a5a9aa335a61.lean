import JOrdinaryAppLift
import N50_FluxLemma
import N50_MeshFlux
import N50_MeshCost
import N50_Entropy
import N50FixedDrawErrors
import Q484.Spectral.LatticeHeightRate
import Q484.Spectral.LatticeMeshBits
import Q484.Spectral.LatticeInputSize
import Q484.Spectral.SweepOrder
import Q484.Spectral.DirectionChoice
import Q484.Spectral.GridUniformNonneg
import Q484.Tensor.ProbeOriginalNatural
import Q484.Tensor.ProbeOriginalData

namespace Q484.Spectral
open Q484.Unnumbered20 Q484.Tensor Q484.Perimeter Real Finset Filter
open scoped Classical Topology
attribute [local instance] FixedPorts.positive LatticePorts.positive
set_option maxHeartbeats 10000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192
set_option backward.isDefEq.respectTransparency false
noncomputable section

private theorem n50_apply_price (ext : atg33Placement25) (comparison : atg34Comparison25)
    {S : Type} [Fintype S] (x : S → ℝ × ℝ)
    (D : S → Type) [∀ i, Fintype (D i)] (V : (∀ i, D i) → ℂ)
    (B : ℝ) (hb : geodesicCostBound x D V B) :
    ∀ T ∈ n6CompleteTargets, ∀ y : S → T.Y,
      (∀ i j, T.dist (y i) (y j) ≤ cartesianLength (x i) (x j)) →
      T.cost S y D V ≤ B := by
  let d := fun i j => cartesianLength (x i) (x j)
  apply (ordinaryUniformBoundIff ext comparison d D V B).mpr
  exact (geodesicUniformBoundIff ext comparison d D V B).mp hb

private theorem n50_apply_reindex {X Y : Type} (e : X ≃ Y) (f : X → ℂ) (g : Y → ℂ)
    (h : ∀ x, g (e x) = f x) : g = fun y => f (e.symm y) := by
  funext y
  obtain ⟨x,rfl⟩ := e.surjective y
  rw [e.symm_apply_apply]
  exact h x

theorem n50_apply_sample {r R : ℕ} {J : Type} [Fintype J]
    (P : ∀ R, J → FixedPorts r R) {g : Fin r → ℝ} (c : PortChoice (P R) g)
    (E Z G : CellArray c ℝ) (b q : ℕ) (ε l u : ℝ) (hR : 0 < R)
    (split : ∀ x y, latticeCellMatrix c x y = ((E x y + (Z x y + G x y) : ℝ) : ℂ))
    (he : Real.sqrt (frobeniusSq (fun x y => (E x y : ℂ))) /
      Real.sqrt (frobeniusSq (latticeCellMatrix c)) = ε)
    (hq : 0 < q) (hu : (b : ℝ) / (b + (q : ℝ)) < u) (hl : log (1+3*ε) / log 2 < l)
    (hZ : ∀ x y, ∃ a : ℤ, Z x y = (a : ℝ) / 2 ^ b)
    (hG : ∀ x y, ∃ a : ℤ, G x y = 2 ^ q * (a : ℝ))
    (extension : atg33Placement25) (comparison : atg34Comparison25)
    {U : Type} [Fintype U] (p : Fin r → ℝ × ℝ) (o : Fin r)
    (j : Fin r ↪ U) (x : U → ℝ × ℝ) (hj : ∀ i, x (j i) = p i)
    {L M : ℝ} (tree : TreeSpan x Set.univ L) (hM : 0 ≤ M)
    (hz : geodesicLogBound p (latticeSiteAlphabet (P R)) (latticeCellArray c Z) M)
    (origin : ℝ × ℝ) {δ T C₀ : ℝ} (hδ : 0 < δ) (hc : 0 ≤ C₀)
    (meshTree : TreeSpan (fun i : ↥(sweepMesh (‖origin‖ + ∑ j, ‖p j‖) δ) => i.val)
      Set.univ T)
    (mass : (∑ y : ↥(latticeLocations (P R)), log (Fintype.card (latticeBoundaryAlphabet (P R) y)) /
          log 2) ≤ C₀ * (R:ℝ)^(r+2))
    {star : J → Bool × ℝ → Fin r} (H : MeshChamberData P p direction star)
    (B : ℝ) (hB : 0 ≤ B)
    (major : ∀ t : GridProfile r R l u, ((R^(r+2) : ℕ) : ℝ) *
      (M + (l+u)*(siteDiameter p * (log (Fintype.card (∀ i, latticeSiteAlphabet (P R) i)) / log 2)) +
        L*patternEntropy (gridCorrection r R l u t)) ≤ B) :
    let N := R^(r+2)
    let C := ∑ a, ((P R a).sites.card : ℝ) * r * Real.logb 2 (P R a).m
    let rate := sweepCommonRate (u*q-(1-u)*b) ((2 : ℝ)^(-l)*(1+3*ε)) C
    0 < rate R * N →
    unitTerminalSample n6CompleteTargets H Subtype.val R
      (latticeMeshMap (P R) p origin hR hδ) N (b*(R*N)) (rate R)
      (B + 2*δ*(C₀*(R:ℝ)^(r+2)) + n50Charge r T R) C₀ := by
  intro N C rate ha
  let snap := latticeMeshMap (P R) p origin hR hδ
  let D := latticeBoundaryAlphabet (P R)
  have bits : (∑ s, log (Fintype.card (incidenceBasis snap D s)) / log 2) ≤ C₀ * N := by
    letI : ∀ i, Nonempty (D i) := fun _ => ⟨fun _ _ _ _ => 0⟩
    refine le_trans (incidenceBasisBits snap D).le ?_
    rw [show (N : ℝ) = (R : ℝ)^(r+2) from Nat.cast_pow _ _]
    exact mass
  have charge : 0 ≤ n50Charge r T R := by
    have h1 : (1:ℝ) ≤ ((R:ℝ)^3 + 1) ^ (3 * R^r) :=
      one_le_pow₀ (le_add_of_nonneg_left (by positivity))
    exact mul_nonneg meshTree.nonneg (div_nonneg (log_nonneg h1) (log_nonneg (by norm_num)))
  obtain ⟨seq,ord⟩ := sweepOrder c
  let e := latticeBoxEquiv R r
  obtain ⟨_,w,hw,entry,_,_,_,price⟩ := n50_mesh_cost c seq ord e E Z G b q ε l u hR
    split he hq hu hl hZ hG extension comparison p o j x hj tree hM hz origin hδ hc meshTree mass
  let Y := latticeMeshExact c seq w (latticeSignBits c seq w) snap
  let kept := latticeKeptMatrix c seq e E Z G l u w
  let V := gridReindex (latticeMeshEquiv c snap) kept
  obtain ⟨hy,hv,sign,bij,errors⟩ := n50_fixed_draw_errors c seq e E Z G b q ε l u w
    ha (fun a b => (hw a b).2) snap
  refine ⟨add_nonneg (add_nonneg hB (by positivity)) charge,bits,Y,V,hy,hv,sign,
    fun d hd => H.support (R := R) (snap := snap) Y bij d hd,errors,?_⟩
  let W := ∑ t : GridProfile r R l u,
    incidenceTensor snap D (profileAtChecks c seq e E Z G l u w t)
  have identify : W = V :=
    n50_apply_reindex (incidenceEquiv snap D) (gridReindex (latticeLocatedEquiv c) kept) W entry
  let pts := fun i : ↥(sweepMesh (‖origin‖ + ∑ j, ‖p j‖) δ) => i.val
  let total := B + 2*δ*(C₀*(R:ℝ)^(r+2)) + n50Charge r T R
  have bound : geodesicCostBound pts (incidenceBasis snap D) W total := price B hB major
  exact n50_apply_price extension comparison pts (incidenceBasis snap D) V total
    (identify ▸ bound)

#print axioms n50_apply_sample
end
end Q484.Spectral
