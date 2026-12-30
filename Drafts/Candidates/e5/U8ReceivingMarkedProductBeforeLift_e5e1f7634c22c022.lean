import U8ReceivingOffsetExtension
import Q484.Division.Receive
import Q484.MixedFull.MarkedProductBeforeLift

namespace Q484.Mixed
set_option maxHeartbeats 12000000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false

theorem u8ReceivingMarkedProductBeforeLift :
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain Q484.Geometry Q484.Readout Q484.General Q484.Local Q484.Smooth Q484.Division Q484.Mixed MvPolynomial in
open scoped CategoryTheory.MonObj Classical NumberField Fin.CommRing in
∀ {K₀ F I U T Ω L : Type} [Fintype U] [Fintype T] [Field F] [NumberField F]
    [Fintype I] [DecidableEq I] [Field K₀] [NumberField K₀] [Algebra K₀ F]
    [NontriviallyNormedField L] [CompleteSpace L] [CharZero L] [IsUltrametricDist L] [Algebra K₀ L]
    {A₀ : AbelianVariety K₀} (E : VectorExtension A₀) {N : ℕ} [NeZero N] [DecidableEq (FullGrid (U ⊕ T) N)]
    (p : ℕ) [Fact p.Prime] (hN : ¬p ∣ N)
    (place : Ideal (𝓞 K₀)) [place.IsMaximal] [place.LiesOver (Ideal.span {(p : ℤ)})]
    (σ₀ : ↥(primesOverFinset place (𝓞 F)) → (F →ₐ[K₀] L))
    (label : (U ⊕ T → ZMod N) →+ vectorPoints E T F)
    (q : vectorPoints E T F) (z₀ : vectorPoints E T L)
    (offset₀ : ↥(primesOverFinset place (𝓞 F)) → U ⊕ T → ZMod N)
    (vec₀ : U → L) (ww : T → L) (_ : ∀ i, ‖ww i‖ ≤ (p:ℝ)⁻¹/2)
    (_ : ∀ u (j : ℕ) x, receivingVector E T (σ₀ u) (j • q + label x) =
       j • z₀ + receivingVector E T (σ₀ u) (label (x + j • offset₀ u)))
    (_ : ∀ (j : Fin N) i, ((j.val • z₀).2.toMul i : L) =
       NormedSpace.exp (((j.val : L) / N) * ww i)),
    let places := receivingPlaces F place
    let Kv := fun w : ↥places => receiveField F p place ((receivingIndex F place).symm w)
    ∀ (ι : ∀ w, Kv w →+* L) (_ : ∀ w x, ‖ι w x‖ = ‖x‖)
      (_ : ∀ (w : ↥places) a, σ₀ ((receivingIndex F place).symm w) a = ι w (algebraMap F (Kv w) a)),
    ∃ offset : FinitePlace F → U ⊕ T → ZMod N,
      (∀ w : ↥places, offset w.val = offset₀ ((receivingIndex F place).symm w)) ∧
      (∀ w, w ∉ places → offset w = 0) ∧
      (∀ (w : ↥places) x, ‖σ₀ ((receivingIndex F place).symm w) x‖ = ‖algebraMap F (Kv w) x‖) ∧
      let K := fun _ : ↥places => L
      let σ := fun w : ↥places => σ₀ ((receivingIndex F place).symm w)
      let vec := fun _ : ↥places => vec₀
      let logT := fun _ : ↥places => ww
      ∀ {d J : ℕ} (e : I ≃ JetIndex d J × (FullGrid (U ⊕ T) N))
    (a : Ω → (FullGrid (U ⊕ T) N) → (Fin d → ℕ) → F)
    (P : Ω → (FullGrid (U ⊕ T) N) → (Fin d → ℕ) → MvPolynomial (U ⊕ T) F)
    (cut : ℕ)
    (χ : Ω → T → ℤ) (w : Ω → (FullGrid (U ⊕ T) N) → Fin d → F)
    (W : Ω → (FullGrid (U ⊕ T) N) → Fin d → MvPolynomial (U ⊕ T) F)
    (proj trim : Matrix (JetIndex d J × (FullGrid (U ⊕ T) N)) (JetIndex d J × (FullGrid (U ⊕ T) N)) F)
    (except : ↥places → Ω → Finset (FullGrid (U ⊕ T) N)) (deleted degree D₁ D₂ : ℕ)
    (H prec cost limit A B ε H₁ H₂ H₃ : ℝ)
    (hD : D₁+(cut+J*D₂) ≤ degree) (herr : max (ε*B) (A*(B*(1/2:ℝ)^(cut+1))) ≤ (2:ℝ)^(-40*prec))
    (hp : ∀ u y j, (∑ i, j i) ≤ J → (P u y j).totalDegree ≤ D₁)
    (hw : ∀ u y i, (W u y i).totalDegree ≤ D₂)
    (hbad : ∀ v u, Fintype.card (JetIndex d J) * (except v u).card ≤ deleted),
    let embed := fun v => (σ v).toRingHom
    let shift := fun s => (markAddEquiv (offset s)).toEquiv
    let row := fun y : (FullGrid (U ⊕ T) N) => y.1.val
    let ζ := fun y : (FullGrid (U ⊕ T) N) => (label y.2.1).2.toMul
    let y₀ := fun y : (FullGrid (U ⊕ T) N) => (y.1.val • q + label y.2.1).2.toMul
    let point := fun v => Sum.elim (vec v) (logT v)
    let b := fun u y => torusJet (y₀ y) (χ u) (w u y)
    let Q := fun u y j => torusJetPolynomial U (row y) N (ζ y) (χ u) (W u y) j cut
    let Y := JetIndex d J × (FullGrid (U ⊕ T) N)
    let π := fun v => productPerm d J (shift v)
    let Z := fun u => productJet J (fun y => jetConvolution (a u y) (b u y))
    let raw := fun u => productJet J (fun y => jetConvolution (P u y) (Q u y))
    let φ := fun v => (eval (point v)).comp (MvPolynomial.map (embed v))
    let sample := fun (v : ↥places) u => ((waveShear (π v.val) (raw u)).map
      (MvPolynomial.map (embed v))).map (eval (point v))
    (∀ v u y, y ∉ except v u → ∀ j, (∑ i, j i) ≤ J →
      ‖embed v (a u y j) - φ v (P u (shift v.val y) j)‖ ≤ ε ∧
      ‖φ v (P u (shift v.val y) j)‖ ≤ A) →
    (∀ v u y i, φ v (W u (shift v.val y) i) = embed v (w u y i)) →
    (∀ v u y (j : Fin d → ℕ), (∑ i, j i) ≤ J →
      ‖∏ i, ((embed v (w u y i)) ^ j i / ((j i).factorial : K v))‖ ≤ B) →
    (∀ v u i j, ‖embed v ((Z u * proj) i j)‖ ≤ (2:ℝ)^H) →
    (∀ u (σ : F →+* ℂ) i j d,
      ‖σ (((raw u * trim.map (C : F →+* MvPolynomial (U ⊕ T) F) : Matrix Y Y (MvPolynomial (U ⊕ T) F)) i j).coeff d)‖ ≤ (2:ℝ)^limit) →
    jointEnvelope (K := F) (fun z => ∃ u y j, (∑ i, j i) ≤ J ∧ ∃ m, (P u y j).coeff m = z) H₁ →
    jointEnvelope (K := F) (fun z => ∃ u y j, (∑ i, j i) ≤ J ∧ ∃ m, (Q u y j).coeff m = z) H₂ →
    jointEnvelope (K := F) (fun z => ∃ i j, trim i j = z) H₃ →
    H₁ + H₂ + Real.log (((Fintype.card (JetIndex d (J+1)) : ℝ) + 1) *
      ((D₁ : ℝ) + 1) ^ Fintype.card (U ⊕ T)) + H₃ + Real.log ((Fintype.card Y : ℝ) + 1) ≤ cost →
    (∀ v u i j, ‖(sample v u * (waveShear (π v.val) trim).map (embed v)) i j‖ ≤ (2:ℝ)^H) →
    let perm := fun v => (e.trans (π v)).trans e.symm
    let raw' := fun u => (raw u).submatrix e e
    let Z' := fun u => (Z u).submatrix e e
    let proj' := proj.submatrix e e
    let trim' := trim.submatrix e e
    let sample' := fun (v : ↥places) u => ((waveShear (perm v.val) (raw' u)).map
      (MvPolynomial.map (embed v))).map (eval (point v))
    let corrected := fun s : ↥places × Ω =>
      waveShear (perm s.1.val) (raw' s.2) * (waveShear (perm s.1.val) trim').map (C : F →+* MvPolynomial (U ⊕ T) F)
    ∃ original : ∀ v, Ω → Matrix I I (K v),
    (∀ u, (Z u * proj).submatrix e e = Z' u * proj') ∧
    (∀ u i j, (raw' u i j).totalDegree ≤ degree) ∧
    (∀ v u, ((Z' u).map (embed v) - original v u).rank ≤ deleted) ∧
    (∀ v u i j, ‖embed v ((Z' u * proj') i j)‖ ≤ (2:ℝ)^H) ∧
    (∀ u (σ : F →+* ℂ) i j d,
      ‖σ (((raw' u * trim'.map (C : F →+* MvPolynomial (U ⊕ T) F) : Matrix I I (MvPolynomial (U ⊕ T) F)) i j).coeff d)‖ ≤ (2:ℝ)^limit) ∧
    (∀ v u i j, ‖(original v u - sample' v u) i j‖ ≤ (2:ℝ)^(-40*prec)) ∧
    (∀ v u i j, ‖(sample' v u * (waveShear (perm v.val) trim').map (embed v)) i j‖ ≤ (2:ℝ)^H) ∧
    jointEnvelope (K := F) (fun z => ∃ s i j d, (corrected s i j).coeff d = z) cost ∧
    (1-proj').rank = (1-proj).rank ∧ (1-trim').rank = (1-trim).rank := by
  classical
  intro K₀ F I U T Ω L _ _ _ _ _ _ _ _ _ _ _ _ _ _ A₀ E N _ _ p hpPrime hN
  intro place _ _ σ₀ label q z₀ offset₀ vec₀ ww hww shift hexp places Kv ι isom hφ
  obtain ⟨offset, hon, hoff, rows⟩ :=
    u8ReceivingOffsetExtension E place σ₀ label q z₀ offset₀ ww shift hexp
  refine ⟨offset, hon, hoff, ?_, ?_⟩
  · intro v x
    rw [hφ v x, isom]
  intro K σ vec logT d J e a P cut χ w W proj trim except deleted degree D₁ D₂
  intro H prec cost limit A B ε H₁ H₂ H₃ hD herr hp hw hbad
  have prime : p.Prime := hpPrime.out
  have hpone : (1 : ℝ) < p := by exact_mod_cast prime.one_lt
  have hr : 0 < (p : ℝ)⁻¹ := inv_pos.mpr (by linarith)
  have hrlt : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hpone
  have hnorm (v : ↥places) : ‖(p : L)‖ = (p : ℝ)⁻¹ := by
    have he := isom v (p : Kv v)
    rw [map_natCast] at he
    exact he.trans (Q484.Division.receive_norm_cast F p place
      ((Q484.Local.receivingIndex F place).symm v))
  have hpow : (p : ℝ)⁻¹ ^ (p - 1) ≤ (p : ℝ)⁻¹ := by
    have hn := prime.two_le
    calc
      _ ≤ (p : ℝ)⁻¹ ^ (1 : ℕ) :=
        pow_le_pow_of_le_one hr.le hrlt.le (by omega)
      _ = _ := pow_one _
  exact markedProductBeforeLift (E := E) places (fun _ => L) σ vec logT e offset
    label q (fun _ => z₀) a P p cut prime hN (p : ℝ)⁻¹ hr hrlt.le
    (fun v => (hnorm v).trans_lt hrlt) (fun v => hpow.trans_eq (hnorm v).symm)
    (fun _ => hww) (fun v => (rows v).1) (fun _ => hexp)
    χ w W proj trim except deleted degree D₁ D₂ H prec cost limit A B ε H₁ H₂ H₃
    hD herr hp hw hbad

end Q484.Mixed
