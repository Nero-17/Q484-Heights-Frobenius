import JActualAppMeshSelector
import Q484.Spectral.SweepProbeSelector
namespace Q484.Spectral
open Real Finset Q484.Tensor Q484.OneEquation
noncomputable section
open scoped Classical
attribute [local instance] FixedPorts.positive LatticePorts.positive

variable {r R : ℕ} {J : Type} [Fintype J] {P : J → FixedPorts r R}
  {g : Fin r → ℝ} (c : PortChoice P g)
  (E Z G : CellArray c ℝ)
  (split : ∀ x y, latticeCellMatrix c x y = ((E x y + (Z x y + G x y) : ℝ) : ℂ))

include split in
set_option maxHeartbeats 3200000 in
theorem actualMeshSingle29 [Nontrivial (Fin r)] (b q : ℕ) (ε l u : ℝ)
    (he : Real.sqrt (frobeniusSq (fun x y => (E x y : ℂ))) /
      Real.sqrt (frobeniusSq (latticeCellMatrix c)) = ε)
    (hq : 0 < q) (hu : (b : ℝ) / (b + (q : ℝ)) < u) (hl : log (1+3*ε) / log 2 < l)
    (hZ : ∀ x y, ∃ a : ℤ, Z x y = (a : ℝ) / 2 ^ b)
    (hG : ∀ x y, ∃ a : ℤ, G x y = 2 ^ q * (a : ℝ))
    (x : Fin r → ℝ × ℝ) (origin : ℝ × ℝ) (hR : 0 < R) {δ : ℝ} (hδ : 0 < δ)
    (M W A L T : ℝ) (hl0 : 0 ≤ l) (hu0 : 0 ≤ u)
    (hx : Function.Injective x)
    (scale : ∀ K d, terminalImage (targetImages ordinaryTargets)
      (Subtype.val : ↥(sweepMesh (‖origin‖ + ∑ j, ‖x j‖) δ) → ℝ × ℝ) K d → d ≤ T)
    (ha : M ≤ A) (hL : 0 ≤ L)
    (hM : 0 ≤ M)
    (single : ∀ f : ProbeImage, targetImages ordinaryTargets f →
      ∃ D H : ℝ, 0 ≤ D ∧ 0 ≤ H ∧ D = W-H ∧
      f.cost (Fin r) x (fun i => i ∈ (Set.univ : Set (Fin r)) → ZMod 2)
        (fullDiagonal Set.univ (ZMod 2)) ≤ L+D ∧
      ∀ o i j, latticeCellFamily c E Z G o i j ≠ 0 →
        f.cost (Fin r) x (latticeSiteAlphabet P) (latticeCellFamily c E Z G o i j) ≤
          if j = 0 then M+D else A+D)
    (hpos : 0 < sweepCommonRate (u*q-(1-u)*b) ((2 : ℝ)^(-l)*(1+3*ε))
      (∑ a, ((P a).sites.card : ℝ) * r * (P a).m) R * (↑(R^(r+2) : ℕ) : ℝ)) :
    let N := R^(r+2)
    let rate := sweepCommonRate (u*q-(1-u)*b) ((2 : ℝ)^(-l)*(1+3*ε))
      (∑ a, ((P a).sites.card : ℝ) * r * (P a).m) R
    let snap := latticeMeshMap P x origin hR hδ
    MeshBoundarySample P snap (terminalImage (targetImages ordinaryTargets) Subtype.val) N (b * (R*N)) rate
      (gridUniformCost r R (M+3*W) (A-M) L l u
        (2 * ∑ j, ((P j).sites.card : ℝ) * r * (P j).m) δ T) := by
  refine actualMeshSelector29 c E Z G split b q ε l u he hq hu hl hZ hG x origin hR hδ
    M W A L T hl0 hu0 hx scale ha hL ?_ hpos
  rintro Q t ⟨f,hf,normal⟩
  obtain ⟨D,H,hD,hH,hDH,hs,hcell⟩ := single f hf
  have ht := (normal.selector rfl).trans_le hs
  have ht0 := normal.nonneg
  have hA := hM.trans ha
  refine ⟨D,H,hD,hDH,?_⟩
  intro p o
  letI : NeZero R := ⟨hR.ne'⟩
  unfold sweepCellValue
  refine le_add_of_le_of_nonneg ?_ (by positivity)
  by_cases hn : ∑ z ∈ sweepLocalWords (Fin (R^3)) (p.val o),
      sweepCellTensor (latticeSiteAlphabet P) (latticeCellFamily c E Z G o) z = 0
  · rw [hn, Q.zero, Real.log_zero, zero_div, mul_zero]
    have hlog := (sweepProbeLog p o).1
    exact add_nonneg (by positivity) (mul_nonneg (by positivity) hlog)
  · refine sweepCellSelector Q (latticeSiteAlphabet P) (latticeCellFamily c E Z G o)
      _ (p.val o) t (L+D) (M+D) (A+D) ht0 ht
      (fun _ hz => (mem_filter.mp hz).2) ?_ hn
    intro i j hne
    exact (normal.value _ _ hne).symm.trans_le (hcell o i j hne)

#print axioms actualMeshSingle29
end
end Q484.Spectral
