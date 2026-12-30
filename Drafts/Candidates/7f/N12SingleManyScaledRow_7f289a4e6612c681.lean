import Q484.HeightFull.RankStopSectionTaylor
import Q484.HeightComplex.PointManyGrid
open Q484 Q484.Height Q484.QuantTheta Q484.Mixed Q484.CompareFull Q484.Main Q484.Arch Q484.Smooth Q484.Readout Q484.FourierCut Q484.ChartPhysical
open Q484.HeightFull MvPolynomial Filter Topology
open scoped Classical Matrix
open Q484.Height.MarkedProjection Q484.Height.ComplexFactor Q484.Signed.Direct Q484.Crystal
set_option maxHeartbeats 14000000
set_option maxRecDepth 16384
set_option synthInstance.maxSize 8192
set_option backward.isDefEq.respectTransparency true
theorem Q484.Height.singleManyScaledRowN12 :
∀ {I K F A B : Type} [Fintype I] {L : I → Type} [∀ i, Fintype (L i)]
    [Field K] [Field F] [Algebra K F] {d N J m : ℕ} [NeZero N]
    (n : ℕ) (hn : 1 ≤ n) (ix : Fin d ≃ Col A B) (τ : F →+* ℂ)
    (Z : FrameForms L d) (E : I → EllipticChart L) (M : Matrix (Fin d) (Fin d) ℂ)
    (g₂ : K) (Y : ∀ i, L i → K) (a : Fin d → Frame L K)
    (q : BoundedFrequency d m → MvPolynomial (Unit × P L) K)
    (w : BoundedFrequency d m) (y : Fin d → ZMod N) (ok : Prop) (ho : ok)
    (v : Values (F:=F) L) (ρ V ε : ℝ),
    let p := fun i => (Q484.FourierCut.gridPoint (residuePoint y) i : ℂ)
    let b := Z.manyChart E
    let σ := τ.comp (algebraMap K F)
    (∀ i, σ g₂ = (E i).g₂) →
    (∀ i j, σ (Y i j) = (E i).Y ((E i).q i j)) →
    (∀ l, Z.x (symbolDirections M l) = σ (a l).scalar) →
    (∀ i l, Z.z i (symbolDirections M l) = σ ((a l).z i)) →
    (∀ i l, Z.t i (symbolDirections M l) = σ ((a l).t i)) →
    (∀ i j l, Z.γ i j (symbolDirections M l) =
      σ ((a l).alpha i j) - (E i).ζ ((E i).q i j) * σ ((a l).z i) + (E i).q i j * σ ((a l).t i)) →
    GridManyValues τ v Z E p →
    0 < ρ → 1 ≤ V → (∀ i, (J : ℝ)*‖symbolDirections M i‖ ≤ ρ*V) →
    (∀ i, AnalyticOnNhd ℂ (fun z => b z i) (Metric.closedBall p ρ)) →
    (∀ z ∈ Metric.closedBall p ρ, ‖eval (b z) (MvPolynomial.map σ (q w)) -
      Complex.exp (sourceModeLinear w z)‖ ≤ ε) →
    ∀ j : Fin d → ℕ, (∑ i, j i) < J →
    ‖τ ((∏ i, chosenColumnFactor (n:F) (ix i) ^ j i) *
      jetAtPoint (denom L) (fun i => frameW g₂ Y (a i)) q (point ok v) w j) -
      hpMode (sectionMatrix n ix M) w y j‖ ≤ ε * ((n:ℝ)*V)^J := by
  intro I K F A B _ L _ _ _ _ d N J m _ n hn ix τ Z E M g₂ Y a q w y ok ho v ρ V ε p b σ
    h₂ hY hx hz ht hg H hρ hV hv hana hsmall j hj
  have hok := (valid ok v).mpr ho
  have he := affine_map τ v (Z.manyValues E p) hok H.scalar H.second H.wp H.wp' H.mark H.torus
  have hd := frameManyGrid σ (fun _ => g₂) Y a Z E M h₂ hY hx hz ht hg p H.regular H.plus H.separated
  have hw (i : Fin d) : frameManyW (fun _ => g₂) Y (a i) = frameW g₂ Y (a i) := by
    funext c
    rcases c with ⟨_, _ | (_ | (⟨l,t⟩ | ⟨⟨l,u⟩,t⟩))⟩ <;> rfl
  simp only [hw] at hd
  have hev (Q : MvPolynomial (Unit × P L) K) :
      τ (orbitBaseJet (denom L) (point ok v) Q) = eval (b p) (MvPolynomial.map σ Q) := by
    unfold orbitBaseJet
    induction Q using MvPolynomial.induction_on with
    | C c => simp [σ]
    | add c e ic ie => simp only [map_add,ic,ie]
    | mul_X c i ic => rw [map_mul,map_mul,map_mul,map_mul,ic,map_X,eval_X]; congr 1; exact he i
  have hfac (x : Col A B) : τ (chosenColumnFactor (n:F) x) = chosenColumnFactor (n:ℂ) x := by
    cases x <;> simp [chosenColumnFactor]
  rw [map_mul,jetAtPoint_on _ _ _ _ hok,hev,sectionMode,map_prod]
  simp only [map_pow,hfac,← mul_sub,norm_mul]
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hnorm (x : Col A B) : ‖chosenColumnFactor (n:ℂ) x‖ ≤ (n:ℝ) := by
    cases x <;> simp [chosenColumnFactor,hn']
  have hbnd : ‖∏ i, chosenColumnFactor (n:ℂ) (ix i) ^ j i‖ ≤ (n:ℝ)^J := by
    rw [norm_prod]
    simp only [norm_pow]
    calc
      _ ≤ ∏ i, (n:ℝ)^j i := Finset.prod_le_prod₀ (fun _ _ => by positivity)
        (fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hnorm (ix i)) _)
      _ ≤ _ := by rw [Finset.prod_pow_eq_pow_sum]; exact pow_le_pow_right₀ hn' hj.le
  have happ := taylorResidueJet M w y σ (fun i => frameW g₂ Y (a i)) q b w
    hρ hV hv (le_refl (ε * V^J)) hana hd hsmall j hj
  refine (mul_le_mul hbnd happ (norm_nonneg _) (by positivity)).trans ?_
  rw [mul_pow]
  exact le_of_eq (by ring)
