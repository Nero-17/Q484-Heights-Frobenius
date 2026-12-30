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

private theorem n50_apply_price (ext : atg33Placement25)
    {S : Type} [Fintype S] (x : S → ℝ × ℝ)
    (D : S → Type) [∀ i, Fintype (D i)] (V : (∀ i, D i) → ℂ) (hv : V ≠ 0)
    (B : ℝ) (hb : geodesicCostBound x D V B) :
    ∀ T ∈ n6CompleteTargets, ∀ y : S → T.Y,
      (∀ i j, T.dist (y i) (y j) ≤ cartesianLength (x i) (x j)) →
      T.cost S y D V ≤ B := by
  intro T ht y hy
  obtain ⟨U,prices,⟨m,complete,metric⟩,segments,e,preserves⟩ :=
    ext T ht (n6CompleteData T ht).full
  obtain ⟨_,_,⟨a⟩,_⟩ := ht.2
  have ordinary : U.ordinary := by
    apply prices.ordinary
    intro I _ _
    obtain ⟨Q,_⟩ := ht.1.normal I (fun _ => a)
    exact ⟨Q⟩
  have member : U ∈ n6CompleteTargets := ⟨ordinary,m,complete,⟨e a⟩,metric⟩
  have iso (i j : T.Y) : U.dist (e i) (e j) = T.dist i j := by
    let z : Fin 2 → T.Y := ![i,j]
    let F := fun k : Fin 2 => k ∈ ({0,1} : Finset (Fin 2)) → ZMod 2
    let W : (∀ k, F k) → ℂ :=
      fullDiagonal (({0,1} : Finset (Fin 2)) : Set (Fin 2)) (ZMod 2)
    have hw : U.cost (Fin 2) (e ∘ z) F W = T.cost (Fin 2) z F W := by
      by_cases h : W = 0
      · rw [h,ordinary.zero,ht.1.zero]
      exact preserves _ z F W h
    exact (ordinary.wire (e ∘ z) 0 1 (by decide)).symm.trans
      (hw.trans (ht.1.wire z 0 1 (by decide)))
  rw [← preserves S y D V hv]
  exact hb U member segments (e ∘ y) (fun i j => (iso _ _).trans_le (hy i j))

private theorem n50_apply_original {r R : ℕ} [Nontrivial (Fin r)]
    {S J : Type} [Fintype S] [Fintype J] (e : S ↪ Fin r)
    (support : J → Set S) (A : J → Type) [∀ j, Fintype (A j)]
    (ha : ∀ j, 0 < Fintype.card (A j))
    (D : S → Type) [∀ i, Fintype (D i)] (read : ∀ i, D i ≃ (∀ j, i ∈ support j → A j))
    {g : Fin r → ℝ} (c : PortChoice (originalPorts R e support A ha) g)
    (p : Fin r → ℝ × ℝ) (hp : Function.Injective p) (Z : (∀ i, D i) → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hz : geodesicLogBound (p ∘ e) D (fun i => (Z i : ℂ)) M) :
    geodesicLogBound p (latticeSiteAlphabet (originalPorts R e support A ha))
      (latticeCellArray c (probeOriginal c (originalMatrixEquiv R e support A ha D read c) Z)) M := by
  apply (geodesicLogBound_iff _ _ _ hM).mpr
  intro T ht geo y hy
  have he : latticeCellArray c (probeOriginal c (originalMatrixEquiv R e support A ha D read c) Z) =
      fun z => (Z ((originalEquiv R e support A ha D read).symm z) : ℂ) := by
    funext z
    change (Z ((originalEquiv R e support A ha D read).symm
      ((latticeCellEquiv c).symm (latticeCellEquiv c z))) : ℂ) = _
    rw [Equiv.symm_apply_apply]
  rw [he]
  by_cases hn : Z = 0
  · subst Z
    simp only [Pi.zero_apply,Complex.ofReal_zero]
    exact (ht.1.zero _ y _).trans_le hM
  obtain ⟨Q,t,ht0,val,placed⟩ := ht.1.normal (Fin r) y
  let f := y ∘ Function.invFun p
  have hf : f ∘ p = y := funext fun i => congrArg y (Function.leftInverse_invFun hp i)
  let cost : ProbeGlobalCost := fun I _ x F _ V => T.cost I (f ∘ x) F V
  have norm : ProbeNormal cost p Q t := by
    refine ⟨ht0,?_,?_⟩
    · intro F _ V hV
      change T.cost _ (f ∘ p) F V = _
      rw [hf]
      exact val F V hV
    · intro I _ k F _ V hV
      change T.cost I ((f ∘ p) ∘ k) F V = _
      rw [hf]
      exact placed I k F V hV
  have nat := probeOriginalNatural R e support A ha D read
    (p := p ∘ e) (x := p) (fun _ => rfl) norm Z hn
  simp only [cost, ← Function.comp_assoc, hf] at nat
  exact nat.trans_le ((geodesicLogBound_iff _ _ _ hM).mp hz T ht geo (y ∘ e)
    (fun i j => hy _ _))

private theorem n50_apply_sample {r R : ℕ} {J : Type} [Fintype J]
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
  obtain ⟨seq,ord⟩ := sweepOrder c
  let e := latticeBoxEquiv R r
  obtain ⟨_,w,hw,entry,_,_,_,price⟩ := n50_mesh_cost c seq ord e E Z G b q ε l u hR
    split he hq hu hl hZ hG extension comparison p o j x hj tree hM hz origin hδ hc meshTree mass
  let snap := latticeMeshMap (P R) p origin hR hδ
  let D := latticeBoundaryAlphabet (P R)
  let Y := latticeMeshExact c seq w (latticeSignBits c seq w) snap
  let V := gridReindex (latticeMeshEquiv c snap) (latticeKeptMatrix c seq e E Z G l u w)
  obtain ⟨hy,hv,sign,bij,errors⟩ := n50_fixed_draw_errors c seq e E Z G b q ε l u w
    ha (fun a b => (hw a b).2) snap
  have hn : 0 ≤ n50Charge r T R := by
    have h1 : (1:ℝ) ≤ ((R:ℝ)^3 + 1) ^ (3 * R^r) :=
      one_le_pow₀ (le_add_of_nonneg_left (by positivity))
    exact mul_nonneg meshTree.nonneg (div_nonneg (log_nonneg h1) (log_nonneg (by norm_num)))
  have bits : (∑ s, log (Fintype.card (incidenceBasis snap D s)) / log 2) ≤ C₀ * N := by
    letI : ∀ i, Nonempty (D i) := fun _ => ⟨fun _ _ _ _ => 0⟩
    rw [incidenceBasisBits, show (N : ℝ) = (R : ℝ)^(r+2) from Nat.cast_pow _ _]
    exact mass
  refine ⟨add_nonneg (add_nonneg hB (by positivity)) hn,bits,Y,V,hy,hv,sign,
    fun d hd => H.support Y bij d hd,errors,?_⟩
  apply n50_apply_price extension _ _ V hv
  have eq : (∑ t : GridProfile r R l u,
      incidenceTensor snap D (profileAtChecks c seq e E Z G l u w t)) = V := by
    funext z
    obtain ⟨a,rfl⟩ := (incidenceEquiv snap D).surjective z
    refine (entry a).trans ?_
    change _ = latticeKeptMatrix c seq e E Z G l u w
      (latticeLocatedEquiv c ((incidenceEquiv snap D).symm (incidenceEquiv snap D a))).1
      (latticeLocatedEquiv c ((incidenceEquiv snap D).symm (incidenceEquiv snap D a))).2
    rw [Equiv.symm_apply_apply] <;> rfl
  rw [← eq]
  exact price B hB major

/-- The mesh error coefficient is chosen before the spacing. The terminal
family stays fixed at all scales, and the two tails use the priced draw. -/
theorem n50_apply (extension : atg33Placement25) (comparison : atg34Comparison25)
    (boundary : ATG58Boundary71Plane25)
    {r : ℕ} [Nontrivial (Fin r)] {S J U : Type} [Fintype S] [Fintype J] [Fintype U]
    (e : S ≃ Fin r) (support : J → Set S) (A : J → Type) [∀ j, Fintype (A j)]
    (ha : ∀ j, 0 < Fintype.card (A j)) (hs : ∀ j, (support j).Nonempty)
    (D : S → Type) [∀ i, Fintype (D i)] (read : ∀ i, D i ≃ (∀ j, i ∈ support j → A j))
    (Z G : (∀ i, D i) → ℝ) (b q : ℕ) (hq : 0 < q)
    (hZ : ∀ z, ∃ a : ℤ, Z z = (a : ℝ) / 2 ^ b)
    (hG : ∀ z, ∃ a : ℤ, G z = 2 ^ q * (a : ℝ))
    (p : Fin r → ℝ × ℝ) (hp : Function.Injective p)
    (j : Fin r ↪ U) (x : U → ℝ × ℝ) (hj : ∀ i, x (j i) = p i)
    {L M : ℝ} (tree : TreeSpan x Set.univ L) (hM : 0 ≤ M)
    (hz : geodesicLogBound (p ∘ e) D (fun i => (Z i : ℂ)) M) (l u : ℝ) :
    let Y := originalIndicator support A D read
    let ε := frob (Y-Z-G) / frob Y
    let w := ∑ a, Real.logb 2 (Fintype.card (A a)) * Q484.Tensor.δ ((p ∘ e) '' support a)
    let B := M + (l+u)*(siteDiameter p * (log (Fintype.card (∀ i, D i)) / log 2)) +
      L * patternEntropy (min (l+u) (2/3))
    log (1+3*ε) / log 2 < l → (b : ℝ) / (b + (q : ℝ)) < u →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ δ : ℝ, 0 < δ →
      ∃ loss : ℕ → ℝ, Tendsto (fun R => loss R / (R:ℝ)^(r+2)) atTop (𝓝 0) ∧
        ∀ᶠ R : ℕ in atTop, (R:ℝ)^(r+2) * w ≤
          (R:ℝ)^(r+2) * (B + C * δ) + loss R := by
  intro Y ε w B hl hu
  let P := fun R => originalPorts R e.toEmbedding support A ha
  let origin := ∑ i, p i
  let N := fun R : ℕ => R^(r+2)
  let h := fun R => b * (R*N R)
  let g : Fin r → ℝ := fun i => i.val
  have hg : Function.Injective g := by
    intro i k he
    apply Fin.ext
    exact_mod_cast (show (i.val : ℝ) = k.val from he)
  have sites : ∀ R a, (P R a).sites = (P 0 a).sites := fun _ _ => rfl
  have dims : ∀ R a, (P R a).m = (P 0 a).m := fun _ _ => rfl
  have ne := originalPorts_nonempty 0 e.toEmbedding support A ha hs
  choose star meas mem largest using fun a => directionChoice
    (fun d i => direction d (p i)) (fun i => direction_measurable (p i)) (P 0 a).sites (ne a)
  have H : MeshChamberData P p direction star := ⟨sites,hp,mem,largest⟩
  have weight : (∑ a, Real.logb 2 (P 0 a).m * Q484.Tensor.δ ((P 0 a).sites.image p)) = w := by
    refine sum_congr rfl fun a _ => ?_
    unfold P
    rw [Finset.coe_image,originalPorts_coordinates 0 e.toEmbedding support A ha
      (p ∘ e) p (fun _ => rfl) a] <;> rfl
  obtain ⟨C₀,hc,mass⟩ := n50_boundary (fun a => (P 0 a).sites) (fun a => (P 0 a).m)
  obtain ⟨C₁,hc₁,mesh⟩ := n50_mesh_flux P sites dims p origin star meas mem largest
  have he : 0 ≤ ε := div_nonneg (sqrt_nonneg _) (sqrt_nonneg _)
  have hl0 : 0 ≤ l := le_trans (div_nonneg (log_nonneg (by linarith))
    (log_nonneg (by norm_num))) hl.le
  have hu0 : 0 ≤ u := le_trans (div_nonneg (Nat.cast_nonneg _) (by positivity)) hu.le
  let o : Fin r := Classical.arbitrary _
  have diam : 0 ≤ siteDiameter p := (sqrt_nonneg _).trans (length_le_siteDiameter p o o)
  have dpos : 0 < Fintype.card (∀ i, D i) := by
    let a := fun k => Classical.choice (Fintype.card_pos_iff.mp (ha k))
    exact Fintype.card_pos_iff.mpr ⟨fun i => (read i).symm (fun k _ => a k)⟩
  have logs : 0 ≤ log (Fintype.card (∀ i, D i)) / log 2 :=
    div_nonneg (log_nonneg (by exact_mod_cast (show 1 ≤ _ from dpos))) (log_nonneg (by norm_num))
  have ent := patternEntropy_nonneg (x := min (l+u) (2/3))
    ⟨le_min (by positivity) (by norm_num), (min_le_right _ _).trans (by norm_num)⟩
  have hB : 0 ≤ B := add_nonneg (add_nonneg hM (mul_nonneg (add_nonneg hl0 hu0)
    (mul_nonneg diam logs))) (mul_nonneg tree.nonneg ent)
  let C := ∑ a, ((P 0 a).sites.card : ℝ) * r * Real.logb 2 (P 0 a).m
  let rate := sweepCommonRate (u*q-(1-u)*b) ((2 : ℝ)^(-l)*(1+3*ε)) C
  obtain ⟨_,_,rates,_,_,den⟩ := sweep_threshold_rates r b q ε l u C hq he hl hu
  have dr : Tendsto rate atTop atTop := rates
  have dh : Tendsto (fun R => (log (2 + (h R : ℝ)) / log 2) / N R) atTop (𝓝 0) := by
    refine den.congr' (Eventually.of_forall fun R => ?_)
    simp only [h,N,Nat.cast_mul,Nat.cast_pow]
    rw [show r+3 = (r+2)+1 by omega, pow_succ, mul_comm ((R:ℝ)^(r+2)) _]
  refine ⟨2*C₀+C₁,by positivity,?_⟩
  intro δ hδ
  obtain ⟨T,_,_,meshTree,_,charge,_⟩ := n50_fixed_mesh P (fun a => (P 0 a).sites)
    (fun a => (P 0 a).m) sites dims ne g hg p origin δ hδ
  let cost := fun R => (N R : ℝ)*B + 2*δ*(C₀*(R:ℝ)^(r+2)) + n50Charge r T R
  have sq : unitTerminalSequence n6CompleteTargets H origin hδ N h rate cost C₀ := by
    refine ⟨latticeScale_strictMono r,latticeScale_atTop r,dr,dh,?_⟩
    filter_upwards [eventually_gt_atTop (0 : ℕ),dr.eventually (eventually_gt_atTop 0)]
      with R hR hrate
    refine ⟨hR,?_⟩
    let c := originalPortChoice R e.toEmbedding support A ha hs g hg
    let a := originalMatrixEquiv R e.toEmbedding support A ha D read c
    have hY (z : ∀ i, D i) : latticeCellMatrix c (a z).1 (a z).2 = (Y z : ℂ) :=
      originalMatrix R e.toEmbedding support A ha D read c z
    have mb := mass R hR (P R) (sites R) (dims R)
    rw [(n50_counts r R hR).2,Nat.cast_pow] at mb
    have zbound := n50_apply_original e.toEmbedding support A ha D read c p hp Z hM hz
    have maj (t : GridProfile r R l u) :
        (N R : ℝ) * (M + (l+u)*(siteDiameter p *
          (log (Fintype.card (∀ i, latticeSiteAlphabet (P R) i)) / log 2)) +
          L * patternEntropy (gridCorrection r R l u t)) ≤ (N R : ℝ)*B := by
      have card : Fintype.card (∀ i, latticeSiteAlphabet (P R) i) = Fintype.card (∀ i, D i) :=
        Fintype.card_congr (originalEquiv R e.toEmbedding support A ha D read).symm
      rw [card]
      obtain ⟨hx,hxu⟩ := gridValid r R l u hR t
      exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (n50_max119 _ _ hx hxu) tree.nonneg)) (Nat.cast_nonneg _)
    exact n50_apply_sample P c (probeOriginal c a (Y-Z-G)) (probeOriginal c a Z)
      (probeOriginal c a G) b q ε l u hR (probeOriginal_split c a Y Z G hY)
      (probeOriginal_error c a Y Z G hY) hq hu hl (probeOriginal_den c a Z b hZ)
      (probeOriginal_divisible c a G q hG) extension comparison p o j x hj tree hM
      zbound origin hδ hc meshTree mb H ((N R : ℝ)*B)
      (mul_nonneg (Nat.cast_nonneg _) hB) maj
      (show 0 < rate R * N R from mul_pos hrate (by unfold N; positivity))
  have terminal : unitTerminalFlux n6CompleteTargets :=
    n6FluxBoundary (n6PriceBoundary (fun T ht => (n6CompleteData T ht).full)
      (n50_recovery114 extension comparison boundary).1)
  obtain ⟨loss,small,bound⟩ := terminal P p origin star hδ H meas
    (directionWalls_ne_zero p hp) H.sameStar N h rate cost C₀ sq
  refine ⟨fun R => n50Charge r T R + loss R,?_,?_⟩
  · simp only [N,Nat.cast_pow] at small
    simpa only [add_div,add_zero] using charge.add small
  filter_upwards [bound,mesh δ hδ,eventually_gt_atTop (0 : ℕ)] with R bd hm hR
  have err := hm.2
  rw [(n50_counts r R hR).2,Nat.cast_pow,weight,
    chamberLegFlux_eq P p origin star δ R (sites R) (dims R)] at err
  have low := (abs_le.mp err).1
  simp only [cost,N,Nat.cast_pow] at bd
  linarith only [low,bd]

#print axioms n50_apply
end
end Q484.Spectral
