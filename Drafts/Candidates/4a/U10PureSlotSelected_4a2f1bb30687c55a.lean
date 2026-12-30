import Q484.MixedSlots.SelectedWitness
import Q484.OneEquation.SelectedWitness
import U10PureSlotOrbit
import U10PureSlotStopped

open Q484.Main Q484.OneEquation Q484.General Q484.Stopping Q484.Criterion Q484.Readout Q484.NodeVary
open Q484.Scales Q484.MovingCompare Q484.Upper Q484.MixedSlots Filter Module MvPolynomial
open scoped Classical
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000

theorem Q484.MixedSlots.u10PureSlotSelected :
    ∀ {ι θ F : Type} [Fintype θ] [DecidableEq θ] [Fintype ι] [DecidableEq ι] [Field F] {d : ℕ} {L : Type} [Field L] (k : ℕ) (K : Matrix (Fin d) (Fin d) (MvPolynomial ι F))
    (e : Fin d → F) (σ : F →+* ℂ) (D : Matrix (Fin d) (Fin d) ℂ)
    (T : Matrix (Fin d) (Fin d) (MvPolynomial θ ℚ))
    (w : Fin d → ℂ) (C : ℝ) (s : ℕ)
    (orbit : ∀ z, ∃ u : θ → ℂ, direction K e σ D z =
      (T.map (eval₂Hom (Rat.castHom ℂ) u)).mulVec w ∧ ‖u‖ ≤ C*(1+‖z‖)^s)
    (f : MvPolynomial ι F) (hf : f ≠ 0) (c : (Fin (k+1) → Fin d) → ℚ)
    (b : ℂ) (hb : b ≠ 0)
    (read : ∀ z, continuousRationalFunctional ℂ c (polynomialSample (k+1) K e σ D z) =
      b * eval₂Hom σ z f)
    (v₁ v₂ : ι → ℂ) (hi : LinearIndependent ℂ ![direction K e σ D v₁, direction K e σ D v₂])
    {p h dim : ℕ} {j q m : ℕ → ℕ} {P : ℕ → Finset ℕ} {i₀ : Fin d}
    (hd : dim = d^(k+1)) (hh : 0 < h)
    (hn : Tendsto (fun r => stageSize dim (level h dim r) (j r)) atTop atTop)
    (sel : ∀ᶠ r in atTop, DenseSelectedAt (fun _ => i₀) (fun x => ∏ i, w (x i))
      (symmetryForms (Fin d) (k+1)) (k+1) p h dim r (j r) (q r) (P r))
    (scale : PaperScale m (fun r => Q484.Scales.degree h r (j r)))
    {R : ℕ → ℕ} (hR : Tendsto R atTop atTop)
    (stop : ∀ᶠ r in atTop, StoppedAt T w (k+1) p (stageSize dim (level h dim (R r)) (j (R r)))
      (Q484.Scales.degree h (R r) (j (R r))) (m (R r)) (Q484.General.stageSystem (fun x => ∏ i, w (x i))
        (symmetryForms (Fin d) (k+1)) dim (level h dim) (cutoff h) (R r) (j (R r))))
    (τ : F →+* L) (Γ : ι → L) (hdet : (K.map (eval₂Hom τ Γ)).det = 1)
    (zero : eval₂Hom τ Γ f = 0),
    ∃ A : (Fin (k+1) → Fin d) → MvPolynomial ι F,
      (fun w => eval₂Hom τ Γ (A w)) = pureCoordinates (k+1) (τ ∘ e) ∧
      ∀ (B : ℕ) (t : ℝ), ∃ᶠ r in atTop, ¬ p ∣ m r ∧
        ∃ S : AddSubgroup ((Fin (k+1) → Fin d) → ZMod ((m r)^(k+1))), S.index = m r ∧
          (∀ [NeZero ((m r)^(k+1))] [Fintype S],
            sampledBounds (fun x => ∏ i, w (x i)) (m r) (k+1) ((m r)^(k+1)) S) ∧
          GridTest (k+1) K σ D A (m r) (Q484.Scales.degree h r (j r)) B t S := by
  intro ι θ F _ _ _ _ _ d L _ k K e σ D T w C s orbit f hf c b hb read v₁ v₂ hi
    p h dim j q m P i₀ hd hh hn sel scale R hR stop τ Γ hdet zero
  obtain ⟨_, horbit, hread, hpair⟩ :=
    u10PureSlotOrbit (k := k) K e σ D T w C s f c b v₁ v₂ orbit read hi
  obtain ⟨A, hA, test⟩ := slotSelectedWitness (i₀ := fun _ => i₀)
    k K (pureCoordinates (k+1) e) σ D T (pureCoordinates (k+1) w) C s
    (fun z => by
      obtain ⟨u, _, hu, hbound⟩ := horbit z
      exact ⟨u, hu, hbound⟩)
    f hf c b hb hread v₁ v₂ hpair (symmetryForms (Fin d) (k+1))
    hd hh hn sel scale hR
    (stop.mono fun r hr => (u10PureSlotStopped T w (k+1) p _ _ _ _).mp hr)
    τ Γ hdet zero
  refine ⟨A, hA.trans ?_, test⟩
  funext x
  simp only [Function.comp_apply, pureCoordinates, map_prod]
