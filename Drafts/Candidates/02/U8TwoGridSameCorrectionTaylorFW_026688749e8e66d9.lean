import U8TwoGridFullMatrixOffset
import U8FixedOffsetTaylorFW

namespace Q484.Local
open scoped NumberField Classical
open MvPolynomial

set_option maxHeartbeats 12000000 in
theorem u8TwoGridSameCorrectionTaylorFW :
open scoped NumberField Classical in
∀ {F : Type} [Field F] [NumberField F] (fw : Q484.Local.fullBallApproximation F)
    {I J A : Type} [Fintype I] [Nonempty I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [AddCommGroup A] [Fintype A] [DecidableEq A]
    {R₀ R₁ : Type}
    [AddCommGroup R₀] [Fintype R₀] [DecidableEq R₀]
    [AddCommGroup R₁] [Fintype R₁] [DecidableEq R₁]
    {N g C : ℕ} (hN : 0 < N) (hg : 0 < g)
    (hA : Fintype.card A = N ^ (2*g)) (e₀ : (J → A) ↪ R₀) (e₁ : (J → A) ↪ R₁)
    (loci : ∀ K : Finset I, J → Finset (↥K → A))
    (hbad : ∀ K : Finset I, K.card = g+1 → ∀ j,
      (loci K j).card ≤ C * N ^ (2 * (g + (g+1)*(g-1))))
    (recv₀ : Finset (NumberField.FinitePlace F)) (recv₁ : Finset (NumberField.FinitePlace F)) (c q : ℕ)
    (hq : 0 < q) (hc : c ≤ Fintype.card I) (hcg : Fintype.card J * g ≤ c)
    (hi : 3 * ((Fintype.card I).choose (g+1) * (Fintype.card J * C)) < N^2)
    (hp : 3 * (Fintype.card I * Fintype.card I) < Fintype.card (J → A))
    (ht : 3 * (((recv₀.card + Fintype.card (NumberField.InfinitePlace F))*Fintype.card R₀ +
      (recv₁.card + Fintype.card (NumberField.InfinitePlace F))*Fintype.card R₁) * (Fintype.card I).choose c) < q^c)
    (accept₀ : ↥recv₀ → R₀ → Prop) (arch₀ : (NumberField.InfinitePlace F) → R₀ → Prop)
    (accept₁ : ↥recv₁ → R₁ → Prop) (arch₁ : (NumberField.InfinitePlace F) → R₁ → Prop)
    (good₀ : (I → J → A) → (NumberField.FinitePlace F) → R₀ → Prop)
    (good₁ : (I → J → A) → (NumberField.FinitePlace F) → R₁ → Prop)
    (ha₀ : ∀ v x, (Finset.univ.filter fun a : J → A => ¬ accept₀ v (x + e₀ a)).card*q ≤ Fintype.card (J → A))
    (hw₀ : ∀ w x, (Finset.univ.filter fun a : J → A => ¬ arch₀ w (x + e₀ a)).card*q ≤ Fintype.card (J → A))
    (ha₁ : ∀ v x, (Finset.univ.filter fun a : J → A => ¬ accept₁ v (x + e₁ a)).card*q ≤ Fintype.card (J → A))
    (hw₁ : ∀ w x, (Finset.univ.filter fun a : J → A => ¬ arch₁ w (x + e₁ a)).card*q ≤ Fintype.card (J → A)),
    let incidence := (Finset.powersetCard (g+1) (Finset.univ : Finset I)).biUnion
      (fun K => Q484.Local.incidenceSamples K (Q484.Local.productLoci (loci K)))
    (∀ f ∉ incidence, Function.Injective f → ∀ (v : ↥recv₀) x, accept₀ v x → good₀ f v.val x) →
    (∀ f ∉ incidence, Function.Injective f → ∀ (v : ↥recv₁) x, accept₁ v x → good₁ f v.val x) →
    (∀ f ∉ incidence, Function.Injective f → ∀ l ∉ recv₀, ∀ x,
      (Finset.univ.filter fun i => ¬ good₀ f l (x + e₀ (f i))).card ≤ c) →
    (∀ f ∉ incidence, Function.Injective f → ∀ l ∉ recv₁, ∀ x,
      (Finset.univ.filter fun i => ¬ good₁ f l (x + e₁ (f i))).card ≤ c) →
    ∃ (f : I → J → A) (S₀ : Finset R₀) (S₁ : Finset R₁),
      f ∉ incidence ∧ Function.Injective f ∧
      S₀ = Finset.univ.image (fun i => e₀ (f i)) ∧ S₁ = Finset.univ.image (fun i => e₁ (f i)) ∧
      S₀.Nonempty ∧ S₁.Nonempty ∧ S₀.card = Fintype.card I ∧ S₁.card = Fintype.card I ∧
      (∀ l x, (S₀.filter fun y => ¬ good₀ f l (x+y)).card ≤ c) ∧
      (∀ w x, (S₀.filter fun y => ¬ arch₀ w (x+y)).card ≤ c) ∧
      (∀ l x, (S₁.filter fun y => ¬ good₁ f l (x+y)).card ≤ c) ∧
      (∀ w x, (S₁.filter fun y => ¬ arch₁ w (x+y)).card ≤ c) ∧
    ∀ d₀ d₁ : ℕ, 1 ≤ d₀ → d₀^2 ≤ S₀.card → 1 ≤ d₁ → d₁^2 ≤ S₁.card →
    ∃ (rem₀ : Finset R₀) (blocks₀ : Finset (Finset R₀))
      (idx₀ : R₀ ≃ Σ g : ↥blocks₀ ⊕ ↥rem₀, Fin (Q484.Local.greedyWidth rem₀ blocks₀ g)),
    rem₀.card * d₀ < Fintype.card R₀ ∧
    (blocks₀.card + rem₀.card)*d₀ ≤ 2*Fintype.card R₀ ∧
    (∀ B : ↥blocks₀, S₀.card ≤ B.val.card*d₀) ∧
    (∀ g, Q484.Local.greedyWidth rem₀ blocks₀ g ≤ S₀.card) ∧
    (∀ g, ∃ (x : R₀) (emb : Fin (Q484.Local.greedyWidth rem₀ blocks₀ g) ↪ ↥S₀),
      (∀ i, x + (emb i).val = idx₀.symm ⟨g,i⟩) ∧
      ∀ P : R₀ → Prop, (∀ a, (S₀.filter fun y => ¬ P (a+y)).card ≤ c) →
        (Finset.univ.filter fun i : Fin (Q484.Local.greedyWidth rem₀ blocks₀ g) => ¬ P (idx₀.symm ⟨g,i⟩)).card ≤ c) ∧
    ∃ (rem₁ : Finset R₁) (blocks₁ : Finset (Finset R₁))
      (idx₁ : R₁ ≃ Σ g : ↥blocks₁ ⊕ ↥rem₁, Fin (Q484.Local.greedyWidth rem₁ blocks₁ g)),
    rem₁.card * d₁ < Fintype.card R₁ ∧
    (blocks₁.card + rem₁.card)*d₁ ≤ 2*Fintype.card R₁ ∧
    (∀ B : ↥blocks₁, S₁.card ≤ B.val.card*d₁) ∧
    (∀ g, Q484.Local.greedyWidth rem₁ blocks₁ g ≤ S₁.card) ∧
    (∀ g, ∃ (x : R₁) (emb : Fin (Q484.Local.greedyWidth rem₁ blocks₁ g) ↪ ↥S₁),
      (∀ i, x + (emb i).val = idx₁.symm ⟨g,i⟩) ∧
      ∀ P : R₁ → Prop, (∀ a, (S₁.filter fun y => ¬ P (a+y)).card ≤ c) →
        (Finset.univ.filter fun i : Fin (Q484.Local.greedyWidth rem₁ blocks₁ g) => ¬ P (idx₁.symm ⟨g,i⟩)).card ≤ c) ∧
    ∀ (b r₀ r₁ : NumberField.FinitePlace F → ℝ) (Hfinite fee₀ fee₁ : ℝ)
      (hb : ∀ v, 0 ≤ b v) (hr₀ : ∀ v, 0 ≤ r₀ v) (hr₁ : ∀ v, 0 ≤ r₁ v)
      (base : ∀ s : Finset (NumberField.FinitePlace F), (∑ v ∈ s, Q484.Local.groupRankDegree v / Module.finrank ℚ F * b v) ≤ Hfinite)
      (pay₀ : ∀ s : Finset (NumberField.FinitePlace F), (∑ v ∈ s, Q484.Local.groupRankDegree v / Module.finrank ℚ F * r₀ v) ≤ fee₀)
      (pay₁ : ∀ s : Finset (NumberField.FinitePlace F), (∑ v ∈ s, Q484.Local.groupRankDegree v / Module.finrank ℚ F * r₁ v) ≤ fee₁),
    (∀ v, 0 ≤ b v + r₀ v + r₁ v) ∧
    (∀ s : Finset (NumberField.FinitePlace F), (∑ v ∈ s, Q484.Local.groupRankDegree v / Module.finrank ℚ F * (b v + r₀ v + r₁ v)) ≤ Hfinite + fee₀ + fee₁) ∧
    (∀ {D W : Type} [Fintype D] [DecidableEq D]
    (M : W → R₀ → Matrix D D F)
    (H : ℝ) (hh : 0 ≤ H)
    (row : ∀ r, Q484.Local.groupRankHeight (F := F) (fun z => ∃ u k l, M u r k l = z) H)
    (a : NumberField.InfinitePlace F → ℝ) (archFee : ℝ)
    (ha : ∀ v, 0 ≤ a v)
    (archTotal : (∑ v : NumberField.InfinitePlace F, (v.mult : ℝ) / Module.finrank ℚ F * a v) ≤ archFee)
    (off : ∀ v ∉ recv₀, ∀ u r, good₀ f v r → ∀ k l, max 1 (Q484.Local.groupRankAbs v (M u r k l)) ≤ (2 : ℝ) ^ b v)
    (receiving : ∀ v ∈ recv₀, ∀ u r, good₀ f v r → ∀ k l, max 1 (Q484.Local.groupRankAbs v (M u r k l)) ≤ (2 : ℝ) ^ r₀ v)
    (infinite : ∀ v u r, arch₀ v r → ∀ k l, max 1 ‖v.embedding (M u r k l)‖ ≤ (2 : ℝ) ^ a v),
    let masked := fun u r => Sum.elim (fun _ : ↥blocks₀ => M u r) (fun _ : ↥rem₀ => (0 : Matrix D D F)) (idx₀ r).1
    let T := S₀.card
    let B := ⌈(T : ℝ) * H + Real.logb 2 ((Module.finrank ℚ F : ℝ) * Q484.Division.rootDiscr F)⌉₊ + 1
    let t := Q484.Local.greedyWidth rem₀ blocks₀
    let bad := fun g v => Finset.univ.filter fun i : Fin (t g) => ¬ good₀ f v (idx₀.symm ⟨g,i⟩)
    let bad' := fun g v => Finset.univ.filter fun i : Fin (t g) => ¬ arch₀ v (idx₀.symm ⟨g,i⟩)
    let raw := fun u g => Matrix.of fun i j : Fin (t g) × D =>
      if i.1 = j.1 then masked u (idx₀.symm ⟨g,j.1⟩) i.2 j.2 else 0
    let A := fun u => Q484.Local.u8RowMatrix (masked u)
    (∀ g v, (bad g v).card ≤ c) ∧ (∀ g v, (bad' g v).card ≤ c) ∧
    (∀ u, A u = Q484.Local.sumGrid (Q484.Local.gridBlockIndex idx₀ D) (raw u)) ∧
    (∀ u (r : ↥rem₀), raw u (.inr r) = 0) ∧
    ∃ C : Matrix (R₀ × D) (R₀ × D) F, ∃ P : ∀ g, Matrix (Fin (t g) × D) (Fin (t g) × D) F,
      C = Q484.Local.sumGrid (Q484.Local.gridBlockIndex idx₀ D) P ∧
      (∀ g, (1 - P g).rank ≤ c * Fintype.card D) ∧
      (1 - C).rank * d₀ ≤ 2 * c * Fintype.card (R₀ × D) ∧
      Q484.Local.groupRankHeight (F := F) (fun z => ∃ u i j, (A u * C) i j = z)
        (Hfinite + fee₀ + fee₁ + archFee + B + c * Real.logb 2 T.factorial + ((3*c+2 : ℕ) : ℝ) * Real.logb 2 (2 * T)) ∧
      (∀ (v : NumberField.FinitePlace F) u i j, Q484.Local.groupRankAbs v ((A u * C) i j) ≤
        (2 : ℝ) ^ (b v + r₀ v + r₁ v + B + c * Real.logb 2 T.factorial)) ∧
      (∀ (s : Finset W) (x : W → F),
        ((∑ u ∈ s, x u • A u) - ∑ u ∈ s, x u • (A u * C)).rank * d₀ ≤
          2 * c * Fintype.card (R₀ × D)) ∧
      (∀ (s : Finset W) (x : W → F),
        ((∑ u ∈ s, x u • Q484.Local.u8RowMatrix (M u)) - ∑ u ∈ s, x u • (A u * C)).rank * d₀ ≤
          (2 * c + 1) * Fintype.card (R₀ × D)) ∧
      ∀ {V E : Type} {n Nmark : ℕ} [NeZero Nmark]
        (e : Q484.Readout.FullGrid (Fin n) Nmark ≃ R₀ × D)
        (ρ₀ : E) (v₀ : V) (offset : V → E → Fin n → ZMod Nmark)
        (pole unused : Q484.Readout.FullGrid (Fin n) Nmark → Prop)
        (hz : ∀ u i, pole i ∨ unused i → ∀ j, A u (e i) (e j) = 0),
    let π := fun v => (Q484.Mixed.markGrid (offset v ρ₀)).toEquiv
    let rows := fun u => (A u).submatrix e e
    let corrected := fun v u => Q484.Local.waveShear (π v) (rows u) *
      Q484.Local.waveShear (π v) (C.submatrix e e)
    let original := fun z : F => ∃ u i j, (A u * C) i j = z
    let joint := fun z : F => ∃ v u i j, corrected v u i j = z
    (∀ v u i j, corrected v u i j =
      (A u * C) (e (π v i)) (e (π v j))) ∧
    (∀ v u i, pole (π v i) ∨ unused (π v i) → ∀ j, corrected v u i j = 0) ∧
    (∀ v u i j, corrected v u i j =
      corrected v₀ u ((π v₀).symm (π v i)) ((π v₀).symm (π v j))) ∧
    joint = original ∧
    (∀ B : ℝ, Q484.Local.groupRankHeight (F := F) joint B ↔
      Q484.Local.groupRankHeight (F := F) original B) ∧
    Q484.Local.groupRankHeight (F := F) joint (Hfinite + fee₀ + fee₁ + archFee + B + c * Real.logb 2 T.factorial + ((3*c+2 : ℕ) : ℝ) * Real.logb 2 (2 * T)) ∧
    (∀ w z, joint z → Q484.Local.groupRankAbs w z ≤ (2 : ℝ) ^ (b w + r₀ w + r₁ w + B + c * Real.logb 2 T.factorial)) ∧
    let fixedCorrection := C.submatrix e e
    let bound := fun w => b w + r₀ w + r₁ w + B + c * Real.logb 2 T.factorial
    open scoped NumberField in
    open IsDedekindDomain MvPolynomial Q484.Smooth Q484.Arch Q484.Local in
    ∀ {TaylorVar : Type} (Completion : V → Type)
    [∀ v, NormedField (Completion v)] [∀ v, Algebra F (Completion v)]
    (ultra : ∀ v, ∀ x y : Completion v, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (p : ℕ) [hp : Fact p.Prime] [∀ v, NormedAlgebra ℚ_[p] (Completion v)] (heightCap precision : ℝ)
    (prime : V → HeightOneSpectrum (NumberField.RingOfIntegers F))
    (compatible : ∀ v (x : F), ‖algebraMap F (Completion v) x‖ ≤ 1 →
      (prime v).valuation F x ≤ 1)
    (Lop original : ∀ v, Matrix (Q484.Readout.FullGrid (Fin n) Nmark) (Q484.Readout.FullGrid (Fin n) Nmark) (Completion v))
    (sample : ∀ v, Matrix (Q484.Readout.FullGrid (Fin n) Nmark) (Q484.Readout.FullGrid (Fin n) Nmark) (MvPolynomial TaylorVar (Completion v))) (x : ∀ v, TaylorVar → Completion v)
    (size : ℝ) (hs : (2 : ℝ) ^ (-40 * precision) ≤ size)
    (hl : ∀ v i j, ‖Lop v i j‖ ≤ size)
    (errorMatrix : ∀ v, Matrix (Q484.Readout.FullGrid (Fin n) Nmark) (Q484.Readout.FullGrid (Fin n) Nmark) (Completion v))
    (he : ∀ v, errorMatrix v = Lop v - original v + (sample v).map (eval (x v)) * (1 - (Q484.Local.waveShear (π v) fixedCorrection).map (algebraMap F (Completion v))))
    (hH : 0 ≤ heightCap) (hsize : size ≤ (2 : ℝ) ^ heightCap)
    (places : V → NumberField.FinitePlace F)
    (localBound : ∀ v, bound (places v) ≤ heightCap)
    (normCompat : ∀ v z, ‖algebraMap F (Completion v) z‖ ≤ Q484.Local.groupRankAbs (places v) z)
    (support : V → Finset W) (weight : ∀ v, W → Completion v)
    (small : ∀ v s, s ∈ support v → ‖weight v s‖ ≤ 1)
    (sample_eq : ∀ v, (sample v).map (eval (x v)) =
      ∑ s ∈ support v, weight v s • (Q484.Local.waveShear (π v) (rows s)).map (algebraMap F (Completion v)))
    {JetRow : Type} [DecidableEq JetRow] {d J : ℕ} (jets : Finset (Fin d → ℕ))
    (hj : ∀ k ∈ jets, (∑ i, k i) ≤ J) (idx : (Q484.Readout.FullGrid (Fin n) Nmark) ≃ JetRow × ↥jets)
    (av : ∀ v, JetRow → (Fin d → ℕ) → Completion v)
    (coeff : JetRow → (Fin d → ℕ) → (TaylorVar →₀ ℕ) → MvPolynomial TaylorVar F)
    (r δ m decay truncScale : ℝ) (hr : 0 ≤ r) (hz : ∀ v i, ‖x v i‖ ≤ r) (margin : r < δ)
    (ratio : r / δ ≤ (2 : ℝ) ^ (-decay)) (hp₀ : 0 ≤ precision) (hc : 0 < decay)
    (smallM : m ≤ precision) (scale : 41 ≤ decay * truncScale)
    (keep : Finset (TaylorVar →₀ ℕ))
    (trunc : ∀ u : TaylorVar →₀ ℕ, (∑ k ∈ u.support, u k) ≤ ⌈truncScale * precision⌉₊ → u ∈ keep)
    (gauss : ∀ v i (k : Fin d → ℕ), (∑ j, k j) ≤ J → ∀ u,
      ‖eval (x v) (MvPolynomial.map (algebraMap F (Completion v)) (coeff i k u))‖ *
        δ ^ (∑ l ∈ u.support, u l) ≤ (2 : ℝ) ^ m)
    (series : ∀ v i (k : Fin d → ℕ), (∑ j, k j) ≤ J →
      HasSum (fun u => eval (x v) (MvPolynomial.map (algebraMap F (Completion v)) (coeff i k u)) *
        ∏ l ∈ u.support, x v l ^ u l) (av v i k))
    (horig : ∀ v, original v = waveShear (π v) ((localGridJet jets (av v)).submatrix idx idx))
    (hsample : ∀ v, sample v = (waveShear (π v)
      ((polyGridJet jets (fun i k => ∑ u ∈ keep, coeff i k u * monomial u (1 : F))).submatrix idx idx)).map
        (MvPolynomial.map (algebraMap F (Completion v))))
    (dense : ∀ v, DenseRange (algebraMap F (Completion v))),
    let L := Real.log p / Real.log 2
    let denExp := ⌈heightCap / L⌉₊
    let u := 2 * denExp + ⌈40 * precision / L⌉₊ + 1
    (∀ l s i j, Q484.Local.groupRankAbs l ((rows s * fixedCorrection) i j) ≤ (2 : ℝ) ^ bound l) ∧
    (∀ v i j, ‖original v i j‖ ≤ (2 : ℝ) ^ m) ∧
    ∃ lift : V → Matrix (Q484.Readout.FullGrid (Fin n) Nmark) (Q484.Readout.FullGrid (Fin n) Nmark) F,
      ∃ D : Ideal (𝓞 F), D = Ideal.span {(↑(p ^ (2 * denExp)) : 𝓞 F)} ∧ D ≠ ⊥ ∧ normalizedLogNorm D = (2 * (denExp : ℝ)) * Real.log p ∧
      (∀ v i j, IdealClears D (lift v i j)) ∧
      (∀ v i j (σ : F →+* ℂ), ‖σ (lift v i j)‖ ≤
        ((errorMatrix v).rank : ℝ) * (Real.exp (ballThreshold F) * (p : ℝ) ^ u / (p : ℝ) ^ denExp) ^ 2) ∧
      ∀ v, ((lift v).map (algebraMap F (Completion v))).rank ≤ (errorMatrix v).rank ∧
        let shifted := sample v * ((Q484.Local.waveShear (π v) fixedCorrection).map (algebraMap F (Completion v))).map MvPolynomial.C + ((lift v).map (algebraMap F (Completion v))).map MvPolynomial.C
        (∀ i j, ‖Lop v i j - eval (x v) (shifted i j)‖ ≤ (2 : ℝ) ^ (-40 * precision)) ∧
        ∀ i j, ‖eval (x v) (shifted i j)‖ ≤ size) ∧
    (∀ {D W : Type} [Fintype D] [DecidableEq D]
    (M : W → R₁ → Matrix D D F)
    (H : ℝ) (hh : 0 ≤ H)
    (row : ∀ r, Q484.Local.groupRankHeight (F := F) (fun z => ∃ u k l, M u r k l = z) H)
    (a : NumberField.InfinitePlace F → ℝ) (archFee : ℝ)
    (ha : ∀ v, 0 ≤ a v)
    (archTotal : (∑ v : NumberField.InfinitePlace F, (v.mult : ℝ) / Module.finrank ℚ F * a v) ≤ archFee)
    (off : ∀ v ∉ recv₁, ∀ u r, good₁ f v r → ∀ k l, max 1 (Q484.Local.groupRankAbs v (M u r k l)) ≤ (2 : ℝ) ^ b v)
    (receiving : ∀ v ∈ recv₁, ∀ u r, good₁ f v r → ∀ k l, max 1 (Q484.Local.groupRankAbs v (M u r k l)) ≤ (2 : ℝ) ^ r₁ v)
    (infinite : ∀ v u r, arch₁ v r → ∀ k l, max 1 ‖v.embedding (M u r k l)‖ ≤ (2 : ℝ) ^ a v),
    let masked := fun u r => Sum.elim (fun _ : ↥blocks₁ => M u r) (fun _ : ↥rem₁ => (0 : Matrix D D F)) (idx₁ r).1
    let T := S₁.card
    let B := ⌈(T : ℝ) * H + Real.logb 2 ((Module.finrank ℚ F : ℝ) * Q484.Division.rootDiscr F)⌉₊ + 1
    let t := Q484.Local.greedyWidth rem₁ blocks₁
    let bad := fun g v => Finset.univ.filter fun i : Fin (t g) => ¬ good₁ f v (idx₁.symm ⟨g,i⟩)
    let bad' := fun g v => Finset.univ.filter fun i : Fin (t g) => ¬ arch₁ v (idx₁.symm ⟨g,i⟩)
    let raw := fun u g => Matrix.of fun i j : Fin (t g) × D =>
      if i.1 = j.1 then masked u (idx₁.symm ⟨g,j.1⟩) i.2 j.2 else 0
    let A := fun u => Q484.Local.u8RowMatrix (masked u)
    (∀ g v, (bad g v).card ≤ c) ∧ (∀ g v, (bad' g v).card ≤ c) ∧
    (∀ u, A u = Q484.Local.sumGrid (Q484.Local.gridBlockIndex idx₁ D) (raw u)) ∧
    (∀ u (r : ↥rem₁), raw u (.inr r) = 0) ∧
    ∃ C : Matrix (R₁ × D) (R₁ × D) F, ∃ P : ∀ g, Matrix (Fin (t g) × D) (Fin (t g) × D) F,
      C = Q484.Local.sumGrid (Q484.Local.gridBlockIndex idx₁ D) P ∧
      (∀ g, (1 - P g).rank ≤ c * Fintype.card D) ∧
      (1 - C).rank * d₁ ≤ 2 * c * Fintype.card (R₁ × D) ∧
      Q484.Local.groupRankHeight (F := F) (fun z => ∃ u i j, (A u * C) i j = z)
        (Hfinite + fee₀ + fee₁ + archFee + B + c * Real.logb 2 T.factorial + ((3*c+2 : ℕ) : ℝ) * Real.logb 2 (2 * T)) ∧
      (∀ (v : NumberField.FinitePlace F) u i j, Q484.Local.groupRankAbs v ((A u * C) i j) ≤
        (2 : ℝ) ^ (b v + r₀ v + r₁ v + B + c * Real.logb 2 T.factorial)) ∧
      (∀ (s : Finset W) (x : W → F),
        ((∑ u ∈ s, x u • A u) - ∑ u ∈ s, x u • (A u * C)).rank * d₁ ≤
          2 * c * Fintype.card (R₁ × D)) ∧
      (∀ (s : Finset W) (x : W → F),
        ((∑ u ∈ s, x u • Q484.Local.u8RowMatrix (M u)) - ∑ u ∈ s, x u • (A u * C)).rank * d₁ ≤
          (2 * c + 1) * Fintype.card (R₁ × D)) ∧
      ∀ {V E : Type} {n Nmark : ℕ} [NeZero Nmark]
        (e : Q484.Readout.FullGrid (Fin n) Nmark ≃ R₁ × D)
        (ρ₀ : E) (v₀ : V) (offset : V → E → Fin n → ZMod Nmark)
        (pole unused : Q484.Readout.FullGrid (Fin n) Nmark → Prop)
        (hz : ∀ u i, pole i ∨ unused i → ∀ j, A u (e i) (e j) = 0),
    let π := fun v => (Q484.Mixed.markGrid (offset v ρ₀)).toEquiv
    let rows := fun u => (A u).submatrix e e
    let corrected := fun v u => Q484.Local.waveShear (π v) (rows u) *
      Q484.Local.waveShear (π v) (C.submatrix e e)
    let original := fun z : F => ∃ u i j, (A u * C) i j = z
    let joint := fun z : F => ∃ v u i j, corrected v u i j = z
    (∀ v u i j, corrected v u i j =
      (A u * C) (e (π v i)) (e (π v j))) ∧
    (∀ v u i, pole (π v i) ∨ unused (π v i) → ∀ j, corrected v u i j = 0) ∧
    (∀ v u i j, corrected v u i j =
      corrected v₀ u ((π v₀).symm (π v i)) ((π v₀).symm (π v j))) ∧
    joint = original ∧
    (∀ B : ℝ, Q484.Local.groupRankHeight (F := F) joint B ↔
      Q484.Local.groupRankHeight (F := F) original B) ∧
    Q484.Local.groupRankHeight (F := F) joint (Hfinite + fee₀ + fee₁ + archFee + B + c * Real.logb 2 T.factorial + ((3*c+2 : ℕ) : ℝ) * Real.logb 2 (2 * T)) ∧
    (∀ w z, joint z → Q484.Local.groupRankAbs w z ≤ (2 : ℝ) ^ (b w + r₀ w + r₁ w + B + c * Real.logb 2 T.factorial)) ∧
    let fixedCorrection := C.submatrix e e
    let bound := fun w => b w + r₀ w + r₁ w + B + c * Real.logb 2 T.factorial
    open scoped NumberField in
    open IsDedekindDomain MvPolynomial Q484.Smooth Q484.Arch Q484.Local in
    ∀ {TaylorVar : Type} (Completion : V → Type)
    [∀ v, NormedField (Completion v)] [∀ v, Algebra F (Completion v)]
    (ultra : ∀ v, ∀ x y : Completion v, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (p : ℕ) [hp : Fact p.Prime] [∀ v, NormedAlgebra ℚ_[p] (Completion v)] (heightCap precision : ℝ)
    (prime : V → HeightOneSpectrum (NumberField.RingOfIntegers F))
    (compatible : ∀ v (x : F), ‖algebraMap F (Completion v) x‖ ≤ 1 →
      (prime v).valuation F x ≤ 1)
    (Lop original : ∀ v, Matrix (Q484.Readout.FullGrid (Fin n) Nmark) (Q484.Readout.FullGrid (Fin n) Nmark) (Completion v))
    (sample : ∀ v, Matrix (Q484.Readout.FullGrid (Fin n) Nmark) (Q484.Readout.FullGrid (Fin n) Nmark) (MvPolynomial TaylorVar (Completion v))) (x : ∀ v, TaylorVar → Completion v)
    (size : ℝ) (hs : (2 : ℝ) ^ (-40 * precision) ≤ size)
    (hl : ∀ v i j, ‖Lop v i j‖ ≤ size)
    (errorMatrix : ∀ v, Matrix (Q484.Readout.FullGrid (Fin n) Nmark) (Q484.Readout.FullGrid (Fin n) Nmark) (Completion v))
    (he : ∀ v, errorMatrix v = Lop v - original v + (sample v).map (eval (x v)) * (1 - (Q484.Local.waveShear (π v) fixedCorrection).map (algebraMap F (Completion v))))
    (hH : 0 ≤ heightCap) (hsize : size ≤ (2 : ℝ) ^ heightCap)
    (places : V → NumberField.FinitePlace F)
    (localBound : ∀ v, bound (places v) ≤ heightCap)
    (normCompat : ∀ v z, ‖algebraMap F (Completion v) z‖ ≤ Q484.Local.groupRankAbs (places v) z)
    (support : V → Finset W) (weight : ∀ v, W → Completion v)
    (small : ∀ v s, s ∈ support v → ‖weight v s‖ ≤ 1)
    (sample_eq : ∀ v, (sample v).map (eval (x v)) =
      ∑ s ∈ support v, weight v s • (Q484.Local.waveShear (π v) (rows s)).map (algebraMap F (Completion v)))
    {JetRow : Type} [DecidableEq JetRow] {d J : ℕ} (jets : Finset (Fin d → ℕ))
    (hj : ∀ k ∈ jets, (∑ i, k i) ≤ J) (idx : (Q484.Readout.FullGrid (Fin n) Nmark) ≃ JetRow × ↥jets)
    (av : ∀ v, JetRow → (Fin d → ℕ) → Completion v)
    (coeff : JetRow → (Fin d → ℕ) → (TaylorVar →₀ ℕ) → MvPolynomial TaylorVar F)
    (r δ m decay truncScale : ℝ) (hr : 0 ≤ r) (hz : ∀ v i, ‖x v i‖ ≤ r) (margin : r < δ)
    (ratio : r / δ ≤ (2 : ℝ) ^ (-decay)) (hp₀ : 0 ≤ precision) (hc : 0 < decay)
    (smallM : m ≤ precision) (scale : 41 ≤ decay * truncScale)
    (keep : Finset (TaylorVar →₀ ℕ))
    (trunc : ∀ u : TaylorVar →₀ ℕ, (∑ k ∈ u.support, u k) ≤ ⌈truncScale * precision⌉₊ → u ∈ keep)
    (gauss : ∀ v i (k : Fin d → ℕ), (∑ j, k j) ≤ J → ∀ u,
      ‖eval (x v) (MvPolynomial.map (algebraMap F (Completion v)) (coeff i k u))‖ *
        δ ^ (∑ l ∈ u.support, u l) ≤ (2 : ℝ) ^ m)
    (series : ∀ v i (k : Fin d → ℕ), (∑ j, k j) ≤ J →
      HasSum (fun u => eval (x v) (MvPolynomial.map (algebraMap F (Completion v)) (coeff i k u)) *
        ∏ l ∈ u.support, x v l ^ u l) (av v i k))
    (horig : ∀ v, original v = waveShear (π v) ((localGridJet jets (av v)).submatrix idx idx))
    (hsample : ∀ v, sample v = (waveShear (π v)
      ((polyGridJet jets (fun i k => ∑ u ∈ keep, coeff i k u * monomial u (1 : F))).submatrix idx idx)).map
        (MvPolynomial.map (algebraMap F (Completion v))))
    (dense : ∀ v, DenseRange (algebraMap F (Completion v))),
    let L := Real.log p / Real.log 2
    let denExp := ⌈heightCap / L⌉₊
    let u := 2 * denExp + ⌈40 * precision / L⌉₊ + 1
    (∀ l s i j, Q484.Local.groupRankAbs l ((rows s * fixedCorrection) i j) ≤ (2 : ℝ) ^ bound l) ∧
    (∀ v i j, ‖original v i j‖ ≤ (2 : ℝ) ^ m) ∧
    ∃ lift : V → Matrix (Q484.Readout.FullGrid (Fin n) Nmark) (Q484.Readout.FullGrid (Fin n) Nmark) F,
      ∃ D : Ideal (𝓞 F), D = Ideal.span {(↑(p ^ (2 * denExp)) : 𝓞 F)} ∧ D ≠ ⊥ ∧ normalizedLogNorm D = (2 * (denExp : ℝ)) * Real.log p ∧
      (∀ v i j, IdealClears D (lift v i j)) ∧
      (∀ v i j (σ : F →+* ℂ), ‖σ (lift v i j)‖ ≤
        ((errorMatrix v).rank : ℝ) * (Real.exp (ballThreshold F) * (p : ℝ) ^ u / (p : ℝ) ^ denExp) ^ 2) ∧
      ∀ v, ((lift v).map (algebraMap F (Completion v))).rank ≤ (errorMatrix v).rank ∧
        let shifted := sample v * ((Q484.Local.waveShear (π v) fixedCorrection).map (algebraMap F (Completion v))).map MvPolynomial.C + ((lift v).map (algebraMap F (Completion v))).map MvPolynomial.C
        (∀ i j, ‖Lop v i j - eval (x v) (shifted i j)‖ ≤ (2 : ℝ) ^ (-40 * precision)) ∧
        ∀ i j, ‖eval (x v) (shifted i j)‖ ≤ size) := by
  classical
  intro F _ _ fw I J A _ _ _ _ _ _ _ _ R₀ R₁ _ _ _ _ _ _ N g C hN hg hA e₀ e₁
    loci hbad recv₀ recv₁ c q hq hc hcg hi hp ht accept₀ arch₀ accept₁ arch₁
    good₀ good₁ ha₀ hw₀ ha₁ hw₁ incidence recvGood₀ recvGood₁ other₀ other₁
  obtain ⟨f, S₀, S₁, hf, inj, eq₀, eq₁, ne₀, ne₁, card₀, card₁, small₀,
      inf₀, small₁, inf₁, grids⟩ :=
    u8TwoGridFullMatrixOffset fw hN hg hA e₀ e₁ loci hbad recv₀ recv₁ c q hq hc hcg hi hp ht
      accept₀ arch₀ accept₁ arch₁ good₀ good₁ ha₀ hw₀ ha₁ hw₁ recvGood₀ recvGood₁
      other₀ other₁
  refine ⟨f, S₀, S₁, hf, inj, eq₀, eq₁, ne₀, ne₁, card₀, card₁, small₀,
    inf₀, small₁, inf₁, ?_⟩
  intro d₀ d₁ hd₀ hs₀ hd₁ hs₁
  obtain ⟨rem₀, blocks₀, idx₀, left₀, count₀, len₀, width₀, repr₀,
    rem₁, blocks₁, idx₁, left₁, count₁, len₁, width₁, repr₁, both⟩ :=
      grids d₀ d₁ hd₀ hs₀ hd₁ hs₁
  refine ⟨rem₀, blocks₀, idx₀, left₀, count₀, len₀, width₀, repr₀,
    rem₁, blocks₁, idx₁, left₁, count₁, len₁, width₁, repr₁, ?_⟩
  intro b r₀ r₁ Hfinite fee₀ fee₁ hb hr₀ hr₁ base pay₀ pay₁
  obtain ⟨nn, total, grid₀, grid₁⟩ := both b r₀ r₁ Hfinite fee₀ fee₁ hb hr₀ hr₁ base pay₀ pay₁
  refine ⟨nn, total, ?_, ?_⟩
  · intro D W _ _ M H hh row a archFee ha archTotal off receiving infinite masked
    obtain ⟨fcount, acount, reorder, zeroRows, correction, P, assembly, blockRank,
      loss, height, places, compareMasked, compareFull, moveGrid⟩ :=
        grid₀ M H hh row a archFee ha archTotal off receiving infinite
    intro T B t bad bad' raw mat
    refine ⟨fcount, acount, reorder, zeroRows, correction, P, assembly, blockRank,
      loss, height, places, compareMasked, compareFull, ?_⟩
    intro V E n Nmark _ e ρ₀ v₀ offset pole unused hz
    obtain ⟨entry, vanish, recover, same, iffHeight, jointHeight, jointFinite⟩ :=
      moveGrid e ρ₀ v₀ offset pole unused hz
    intro π rows corrected originalSet joint
    refine ⟨entry, vanish, recover, same, iffHeight, jointHeight, jointFinite, ?_⟩
    intro fixedCorrection bound TaylorVar Completion norms algebras ultra p hp normAlg
      heightCap precision prime compatible Lop original sample x size hs hl errorMatrix he hH hsize
      localPlaces localBound normCompat support weight small sample_eq
      JetRow decJet d Jdegree jets hj idx av coeff r δ m decay truncScale hr hx margin ratio hp₀ hc
      smallM scale keep trunc gauss series horig hsample dense
    exact u8FixedOffsetTaylorFW (K := F) Completion ultra p heightCap precision prime compatible
      Lop original (fun v => (waveShear (π v) fixedCorrection).map (algebraMap F (Completion v)))
      sample x size hs hl errorMatrix he hH hsize rows fixedCorrection π localPlaces bound v₀
      jointFinite localBound normCompat support weight small sample_eq (fun _ => rfl)
      jets hj idx av coeff r δ m decay truncScale hr hx margin ratio hp₀ hc smallM scale keep trunc
      gauss series horig hsample dense fw
  · intro D W _ _ M H hh row a archFee ha archTotal off receiving infinite masked
    obtain ⟨fcount, acount, reorder, zeroRows, correction, P, assembly, blockRank,
      loss, height, places, compareMasked, compareFull, moveGrid⟩ :=
        grid₁ M H hh row a archFee ha archTotal off receiving infinite
    intro T B t bad bad' raw mat
    refine ⟨fcount, acount, reorder, zeroRows, correction, P, assembly, blockRank,
      loss, height, places, compareMasked, compareFull, ?_⟩
    intro V E n Nmark _ e ρ₀ v₀ offset pole unused hz
    obtain ⟨entry, vanish, recover, same, iffHeight, jointHeight, jointFinite⟩ :=
      moveGrid e ρ₀ v₀ offset pole unused hz
    intro π rows corrected originalSet joint
    refine ⟨entry, vanish, recover, same, iffHeight, jointHeight, jointFinite, ?_⟩
    intro fixedCorrection bound TaylorVar Completion norms algebras ultra p hp normAlg
      heightCap precision prime compatible Lop original sample x size hs hl errorMatrix he hH hsize
      localPlaces localBound normCompat support weight small sample_eq
      JetRow decJet d Jdegree jets hj idx av coeff r δ m decay truncScale hr hx margin ratio hp₀ hc
      smallM scale keep trunc gauss series horig hsample dense
    exact u8FixedOffsetTaylorFW (K := F) Completion ultra p heightCap precision prime compatible
      Lop original (fun v => (waveShear (π v) fixedCorrection).map (algebraMap F (Completion v)))
      sample x size hs hl errorMatrix he hH hsize rows fixedCorrection π localPlaces bound v₀
      jointFinite localBound normCompat support weight small sample_eq (fun _ => rfl)
      jets hj idx av coeff r δ m decay truncScale hr hx margin ratio hp₀ hc smallM scale keep trunc
      gauss series horig hsample dense fw

end Q484.Local
