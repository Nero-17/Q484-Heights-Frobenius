import Q484.QuantFull.MovingPolyByTest
import N15BinaryReceiver
import N15BinaryIntegerPolyGrid

namespace Q484.QuantTheta
set_option maxHeartbeats 30000000
set_option maxRecDepth 16384
set_option synthInstance.maxSize 8192
set_option backward.isDefEq.respectTransparency false

section
open Q484.CompareFull Q484.Main
open Q484.TraceNext Q484.OnePlaceFull
open Q484.TraceComplex
open Q484.ExtensionsFull
open Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper
open Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Real
open scoped Classical NumberField
open IsDedekindDomain
set_option maxHeartbeats 14000000
set_option maxRecDepth 8192
open Filter Q484.Scales

open Q484.Perimeter Asymptotics

open Q484.Corners Q484.Compression Q484.General Q484.MovingCompare
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000
set_option maxRecDepth 16384


open NumberField

open Q484.Stopping

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 30000000
open Q484.PositiveSection

variable {ι L₀ : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [NormedField L₀] [CharZero L₀] [IsUltrametricDist L₀] {r t : ℕ} {E : ℝ} {x₀ : ι → L₀}


omit [Fintype ι] [Nonempty ι] in
private theorem binaryLocalZeroOrOne {K : Type} [Field K] {k : ℕ}
    (j : Fin k → Letter ι) :
    pureCoordinates k (jetDirection ι K) j = 0 ∨ pureCoordinates k (jetDirection ι K) j = 1 := by
  unfold pureCoordinates
  by_cases h : ∃ i, jetDirection ι K (j i) = 0
  · obtain ⟨i,hi⟩ := h
    exact Or.inl (Finset.prod_eq_zero (Finset.mem_univ i) hi)
  right
  apply Finset.prod_eq_one
  intro i _
  have hn : jetDirection ι K (j i) ≠ 0 := fun hi => h ⟨i,hi⟩
  generalize j i = v at hn ⊢
  rcases v with (_ | a | ab)
  · rfl
  · exact False.elim (hn rfl)
  · change (1 : Matrix ι ι K) ab.1 ab.2 ≠ 0 at hn
    change (1 : Matrix ι ι K) ab.1 ab.2 = 1
    by_cases he : ab.1 = ab.2 <;> simp [Matrix.one_apply,he] at *

private theorem binaryLocalRaw (hmodel : open Q484.QuantTheta in
open Q484.Corners Q484.Compression Q484.General Q484.Smooth Q484.TraceNext Q484.Upper Q484.Quant Q484.Main Q484.Readout Q484.CompareFull Q484.Scales Q484.MovingCompare Filter in
open scoped NumberField Classical in
∀ {ι L : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [NormedField L] [CharZero L] [IsUltrametricDist L] {r u : ℕ} {E : ℝ} {z : ι → L} {seq : QuantitativeInput r u E z}
    (hs : seq.SmallValue) (hr : 0 < r)
    {A C γ lam : ℝ} {b : ℕ} (hA : 1 ≤ A) (hb : 1 ≤ b) (hC : ScaleBound b u C)
    (hγ : 0 < γ) (hγ' : γ < 1) (hl : 0 < lam)
    {stage M aux : ℕ → ℕ} {τ : ℂ} {U : Matrix ι ι ℂ} {v₀ : ι → ℂ} {p : ℕ}
    (stop : Stopped seq A C τ U v₀ p stage aux M)
    (B : Type) [Field B] [CharZero B] {d : ℕ} (e : Fin d ≃ Letter ι)
    (hk : 2 ≤ Fintype.card ι * r) (hdim : 0 < d) [Fact p.Prime],
    let k := Fintype.card ι * r
    let D := fun i => ⌈(seq.powerStage A i (stage i)) ^ ((⌊Real.log 2 * (seq.powerStage A i (stage i)) ^ γ / Real.log (seq.powerStage A i (stage i))⌋₊ : ℝ) / lam)⌉₊
    let a := (1+seq.θ)*exponent d k
    ∀ᶠ i in atTop,
    let m := M i
    let N := m ^ k
    let β := Fin ⌈X m^3⌉₊
    let R := smoothR m
    let J := ⌈(m:ℝ)*R^20⌉₊
    let J₀ := jetOrder m
    let P₁ := ↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)
    let full := collapsedFull P₁ (Fin k → β)
    let ε := (2:ℝ)^(-30*((m:ℝ)*(D i:ℝ)^a))
    ∀ [NeZero N] [Nonempty β] {G K : Type} [Group G] [Fintype G] [DecidableEq G]
    [Field K] [NumberField K] [Algebra B K]
    (q : Fin k × β → G → Fin d → ZMod N) (hq : ∀ r, Function.Bijective (q r))
    (χ : (Fin k × β) → G → G →* Kˣ) (ζ : K)
    (hχ : ∀ r, Function.Injective (χ r)) (hζ : ζ^N = 1)
    (places : Finset (Ideal (𝓞 K)))
    (Kv : ↥places → Type) [∀ v, NormedField (Kv v)] [∀ v, IsUltrametricDist (Kv v)]
    (embed : ∀ v, K →+* Kv v)
    (hover : ∀ v ∈ places, v.LiesOver (Ideal.span {(p : ℤ)}))
    (hnorm : ∀ v, ‖embed v (p : K)‖ = (p : ℝ)⁻¹)
    (hint : ∀ v, ∀ y : 𝓞 K, ‖embed v (algebraMap (𝓞 K) K y)‖ ≤ 1)
    (hunit : ∀ v, ∀ y : 𝓞 K, y ∉ v.val → ‖embed v (algebraMap (𝓞 K) K y)‖ = 1)
    (v : ↥places) (point : ι → Kv v) (lift : Kv v →+* L)
    (isom : ∀ x, ‖lift x‖ = ‖x‖) (hp : ∀ j, lift (point j) = z j)
    (P : (↥(allSelections (Fin k) (β × Fin d)) → ZMod N) → Prop)
    [Fintype (Subtype P)] [DecidableEq (Subtype P)]
    (left : (Fin k × β) → BoundedFrequency d m → Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) K)
    (poly : (Fin k × β) → BoundedFrequency d m →
      Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) (MvPolynomial ι K))
    (he : ∀ r t l j, ‖embed v (left r t l j) -
      MvPolynomial.eval point (MvPolynomial.map (embed v) (poly r t l j))‖ ≤ ε),
    let h₀ := fun j => pureCoordinates k (jetDirection ι K) (wordEquiv k e j)
    let tens := fun j => MvPolynomial.map (algebraMap B K) (gridJets B seq i e j)
    let single := singleLetters (RetainedBox full m J) (Subtype P) left
      (jetRight χ q full J J₀ (movingDirection β h₀) ζ P m)
    ∀ l x y, ‖embed v (single l x y) - MvPolynomial.eval point (MvPolynomial.map (embed v)
      (modelReplacement P full m J J₀ poly tens χ ζ q l x y))‖ ≤ ε) {seq : QuantitativeInput r t E x₀}
    (hs : seq.SmallValue) (hr : 0 < r)
    {A₁ C₁ γ lam : ℝ} {b : ℕ} (hA : 1 ≤ A₁) (hb : 1 ≤ b) (hC : ScaleBound b t C₁)
    (hγ : 0 < γ) (hγ' : γ < 1) (hl : 0 < lam)
    {stage M aux : ℕ → ℕ} {τ : ℂ} {U₀ : Matrix ι ι ℂ} {v₀ : ι → ℂ} {p : ℕ}
    (stop : Stopped seq A₁ C₁ τ U₀ v₀ p stage aux M)
    (L : Type) [Field L] [NumberField L] [Algebra L ℂ] {d : ℕ} (ιe : Fin d ≃ Letter ι)
    (hk : 2 ≤ Fintype.card ι * r) (hdim : 0 < d) [Fact p.Prime]
    {e₁ power : ℕ} {E₀ z K₀ C₀ accuracy : ℝ}
    (a bound : ℕ) (u T A C : ℝ) (hu : 45 ≤ u) (huz : u+3 ≤ z) {b₀ cGrid : ℝ} :
    let k := Fintype.card ι * r
    let D := fun i => ((⌈(seq.powerStage A₁ i (stage i)) ^ ((⌊Real.log 2 * (seq.powerStage A₁ i (stage i)) ^ γ / Real.log (seq.powerStage A₁ i (stage i))⌋₊ : ℝ) / lam)⌉₊:ℕ):ℝ)
    ∀ᶠ i in atTop, ∀ test,
    Q484.QuantTheta.RawGrid seq.θ L M D k d p e₁ power E₀ z K₀ C₀ accuracy
      (Fintype.card ι) b₀ cGrid a (u+1) T A C i test →
    MovingPoly seq L M D d p e₁ power ιe E₀ z K₀ C₀ accuracy bound b₀ cGrid a u T A C i test := by
  intro k D
  obtain ⟨scale,recv⟩ := n15BinaryReceiver hs hr hA hb hC hγ hγ' hl stop.range
  have hk' : 0 < k := by unfold k; omega
  filter_upwards [modelFinite (p:=p) scale hk hdim (show 0 < (1:ℕ) by decide) hu huz,
    hmodel hs hr hA hb hC hγ hγ' hl stop L ιe hk hdim,
    singleBudget scale hk hdim (show 0 < (1:ℕ) by decide) A u hu,
    gridJetBudget seq bound scale hk hdim (z-1) (by linarith),
    recv 1 (by norm_num), scale.D_top.eventually (eventually_ge_atTop 1)]
    with i finite receive orig sample hheight hd test est
  unfold MovingPoly
  intro k' m N β R J₀ J slots P₁ full W₀ nz nb G K _ _ _ _ _ _ _
    σ₀ S hindex q hq χ hχ hqmul hχmul idx U V hDM h₀ hsampled ζ hζ hroot
    B hB hB' hU hV left bad hbad hleft S' P T₁ right single
    den hne hlog hden hsize I scale' radius sz d₁ hfield fw places hnePlaces
    hs₁ Kv _ embed hdense _ prime hprime compat hn0 hover hnorm hint hunit w hw₀ hweight₀
    poly hbudget grid hinj hgrid hdegree degree point lift isom hp hZ he tensor tens h₁ left₁ hsample node
  have hd₀ : ∀ j, ((1:ℕ):K)*h₀ j ∈ (integralClosure ℤ K).toSubring := by
    intro j
    rcases binaryLocalZeroOrOne (K:=K) (wordEquiv k' ιe j) with h|h <;> simp [h₀,h]
  have ha₀ : ∀ ψ : K →+* ℂ, ∀ j, ‖ψ (h₀ j)‖ ≤ 1 := by
    intro ψ j
    rcases binaryLocalZeroOrOne (K:=K) (wordEquiv k' ιe j) with h|h <;> simp [h₀,h]
  obtain ⟨hv,hdv,hall⟩ := movingHeight β σ₀.toRingHom h₀ (fun j => σ₀ (h₀ j)) (fun _ => rfl)
    le_rfl hd₀ ha₀
  have hlocal := finite S' q hq χ hχ ζ hroot (movingDirection β h₀) zero_le_one
    hdv hall left places Kv embed hover hnorm hint hunit hZ
  obtain ⟨D₀,hne₀,hlog₀,hden₀,hsize₀⟩ := orig S' q hq χ hχ ζ hroot
    (movingDirection β h₀) zero_le_one (hB.trans hB') hdv hall left den hne hlog hden hsize
  have hD : 1 ≤ D i := by unfold D; exact_mod_cast hd
  have ht := seq.ht
  have hscale : (m:ℝ) ≤ scale' := le_mul_of_one_le_right (Nat.cast_nonneg _)
    (Real.one_le_rpow hD (by unfold exponent; positivity))
  have hindex' : S'.index = m := (congrArg AddSubgroup.index (principalRowMap S)).trans hindex
  let replacement := fun v => modelReplacement P full m J J₀ (poly v) tens χ ζ q
  refine est σ₀ S hindex q hq χ hχ hqmul hχmul idx U V hDM (fun j => σ₀ (h₀ j)) hsampled ζ hζ hroot
    (movingDirection β h₀) hv hB hB' zero_le_one (hB.trans hB') hU hV hdv hall left hbad hleft
    D₀ hne₀ hlog₀ hden₀ hsize₀ ι d₁ hfield rfl fw places hnePlaces hs₁ Kv embed hdense prime hprime
    compat hn0 hover hnorm hint hunit w hw₀ hweight₀ replacement grid hinj
    hdegree ?_ point hlocal ?_ ?_ tensor ?_
  · intro v hv₁
    exact modelReplacement_degree P full m J J₀ (poly v) tens χ ζ q (degree v hv₁)
      (gridJets_map_degree L K seq i ιe) hbudget
  · intro v
    exact receive q hq χ ζ hχ hroot places Kv embed hover hnorm hint hunit v (point v)
      (lift v) (isom v) (hp v) P left (poly v.val) (he v)
  · intro v hv₁ i₁
    obtain ⟨D₁,hne₁,hlog₁,hden₁,hsize₁⟩ := hsample v hv₁ i₁
    obtain ⟨D₂,hne₂,hlog₂,hden₂,hsize₂⟩ := sample i hheight.1 ιe (fun j => grid v j (i₁ j))
      (fun j => hgrid v hv₁ j _) L σ₀.toRingHom S' q hq χ hχ ζ hroot (left₁ v i₁)
      scale' hscale D₁ hne₁ hlog₁ hden₁ hsize₁
    rw [sub_add_cancel] at hlog₂ hsize₂
    refine ⟨D₂,hne₂,hlog₂,?_,?_⟩
    · intro l a b
      dsimp only [replacement]
      rw [modelReplacement_eval]
      exact hden₂ l a b
    · intro φ l a b
      dsimp only [replacement]
      rw [modelReplacement_eval]
      exact hsize₂ l φ.toRingHom a b
  · intro v hv₁ i₁ φ
    obtain ⟨g,U',model,htest⟩ := node v hv₁ i₁ φ
    exact ⟨g,U',model.localizedTheta (θ:=seq.θ) (D:=D i) (zero_le_one.trans hD) hk'
      S' hindex' idx hq hχ _ (modelReplacement_eval P full m J J₀ (poly v) tens χ ζ q
        (fun j => (grid v j (i₁ j) : K))),htest⟩


end
open Filter Q484.Main Q484.Scales Q484.Quant

theorem n15BinaryConditionalIntegerPoly :
(open Q484.QuantTheta in
open Q484.Corners Q484.Compression Q484.General Q484.Smooth Q484.TraceNext Q484.Upper Q484.Quant Q484.Main Q484.Readout Q484.CompareFull Q484.Scales Q484.MovingCompare Filter in
open scoped NumberField Classical in
∀ {ι L : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [NormedField L] [CharZero L] [IsUltrametricDist L] {r u : ℕ} {E : ℝ} {z : ι → L} {seq : QuantitativeInput r u E z}
    (hs : seq.SmallValue) (hr : 0 < r)
    {A C γ lam : ℝ} {b : ℕ} (hA : 1 ≤ A) (hb : 1 ≤ b) (hC : ScaleBound b u C)
    (hγ : 0 < γ) (hγ' : γ < 1) (hl : 0 < lam)
    {stage M aux : ℕ → ℕ} {τ : ℂ} {U : Matrix ι ι ℂ} {v₀ : ι → ℂ} {p : ℕ}
    (stop : Stopped seq A C τ U v₀ p stage aux M)
    (B : Type) [Field B] [CharZero B] {d : ℕ} (e : Fin d ≃ Letter ι)
    (hk : 2 ≤ Fintype.card ι * r) (hdim : 0 < d) [Fact p.Prime],
    let k := Fintype.card ι * r
    let D := fun i => ⌈(seq.powerStage A i (stage i)) ^ ((⌊Real.log 2 * (seq.powerStage A i (stage i)) ^ γ / Real.log (seq.powerStage A i (stage i))⌋₊ : ℝ) / lam)⌉₊
    let a := (1+seq.θ)*exponent d k
    ∀ᶠ i in atTop,
    let m := M i
    let N := m ^ k
    let β := Fin ⌈X m^3⌉₊
    let R := smoothR m
    let J := ⌈(m:ℝ)*R^20⌉₊
    let J₀ := jetOrder m
    let P₁ := ↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)
    let full := collapsedFull P₁ (Fin k → β)
    let ε := (2:ℝ)^(-30*((m:ℝ)*(D i:ℝ)^a))
    ∀ [NeZero N] [Nonempty β] {G K : Type} [Group G] [Fintype G] [DecidableEq G]
    [Field K] [NumberField K] [Algebra B K]
    (q : Fin k × β → G → Fin d → ZMod N) (hq : ∀ r, Function.Bijective (q r))
    (χ : (Fin k × β) → G → G →* Kˣ) (ζ : K)
    (hχ : ∀ r, Function.Injective (χ r)) (hζ : ζ^N = 1)
    (places : Finset (Ideal (𝓞 K)))
    (Kv : ↥places → Type) [∀ v, NormedField (Kv v)] [∀ v, IsUltrametricDist (Kv v)]
    (embed : ∀ v, K →+* Kv v)
    (hover : ∀ v ∈ places, v.LiesOver (Ideal.span {(p : ℤ)}))
    (hnorm : ∀ v, ‖embed v (p : K)‖ = (p : ℝ)⁻¹)
    (hint : ∀ v, ∀ y : 𝓞 K, ‖embed v (algebraMap (𝓞 K) K y)‖ ≤ 1)
    (hunit : ∀ v, ∀ y : 𝓞 K, y ∉ v.val → ‖embed v (algebraMap (𝓞 K) K y)‖ = 1)
    (v : ↥places) (point : ι → Kv v) (lift : Kv v →+* L)
    (isom : ∀ x, ‖lift x‖ = ‖x‖) (hp : ∀ j, lift (point j) = z j)
    (P : (↥(allSelections (Fin k) (β × Fin d)) → ZMod N) → Prop)
    [Fintype (Subtype P)] [DecidableEq (Subtype P)]
    (left : (Fin k × β) → BoundedFrequency d m → Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) K)
    (poly : (Fin k × β) → BoundedFrequency d m →
      Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) (MvPolynomial ι K))
    (he : ∀ r t l j, ‖embed v (left r t l j) -
      MvPolynomial.eval point (MvPolynomial.map (embed v) (poly r t l j))‖ ≤ ε),
    let h₀ := fun j => pureCoordinates k (jetDirection ι K) (wordEquiv k e j)
    let tens := fun j => MvPolynomial.map (algebraMap B K) (gridJets B seq i e j)
    let single := singleLetters (RetainedBox full m J) (Subtype P) left
      (jetRight χ q full J J₀ (movingDirection β h₀) ζ P m)
    ∀ l x y, ‖embed v (single l x y) - MvPolynomial.eval point (MvPolynomial.map (embed v)
      (modelReplacement P full m J J₀ poly tens χ ζ q l x y))‖ ≤ ε) →
(open Q484.QuantTheta Q484.CompareFull Q484.OnePlaceFull Q484.Main Q484.TraceNext Q484.TraceComplex Q484.ExtensionsFull Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Real IsDedekindDomain Filter Q484.Scales Q484.Perimeter Asymptotics Q484.Corners Q484.Compression Q484.General Q484.MovingCompare Q484.Stopping in
open scoped Classical NumberField Matrix in
∀ {ι K : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [NormedField K] [CharZero K] [IsUltrametricDist K] {r u₁ : ℕ} {E₁ : ℝ} {l₀ : ι → K}
    {seq : QuantitativeInput r u₁ E₁ l₀} {A C₁ β lam : ℝ}
    {stage M aux : ℕ → ℕ} {τ : ℂ} {U : Matrix ι ι ℂ} {v : ι → ℂ} {p : ℕ}
    (hs : seq.SmallValue) (hr : 0 < r) {b₁ : ℕ} (hA : 1 ≤ A) (hb₁ : 1 ≤ b₁)
    (hC : ScaleBound b₁ u₁ C₁) (hβ : 0 < β) (hβ' : β < 1) (hl : 0 < lam)
    (stop : Stopped seq A C₁ τ U v p stage aux M)
    (B : Type) [Field B] [NumberField B] [Algebra B ℂ] (imag : B) (himag : imag^2 = -1)
    {d : ℕ} (hk : 2 ≤ Fintype.card ι * r) (hdim : 0 < d) [Fact p.Prime]
    (e : ℕ) (z : ℝ) (hz : 41 ≤ z)
    (a : ℕ) (u T A₀ C : ℝ) (hT : 49 ≤ T) (hu₀ : 45 ≤ u) (huz : u+3 ≤ z)
    (ιe : Fin d ≃ Letter ι) (j : ℕ),
    let k := Fintype.card ι * r
    let y := fun n => seq.powerStage A n (stage n)
    let prec := fun n => ⌈y n ^ ((⌊Real.log 2 * y n ^ β / Real.log (y n)⌋₊ : ℝ) / lam)⌉₊
    let D := fun n => (prec n : ℝ)
    PaperScale M prec →
    ∀ (accuracy η : ℝ) (power : ℕ) (E₀ K₀ C₀ : ℝ) (bound : ℕ) (b cGrid : ℝ),
    (∀ᶠ n in atTop, stage n = j →
      let y := seq.powerStage A n
      let F := powerForms k τ U v C₁ (y (u₁-1)) y j
      (∀ w : ι → ℂ, ∀ l ∈ equationSpace ℂ F, tensorShear k w l ∈ equationSpace ℂ F) →
      letterGridExcluded seq.θ B M D k (exponent d k) p e (z+1) (z+1) accuracy d
        (k*(k*(3*2^k))) power η E₀ z K₀ C₀ (fun i => (gridZ (M i))⁻¹)
        (Fintype.card ι) b cGrid n (integerTest seq B ιe τ U v A C₁ j n (M n) bound)) →
    ∀ᶠ n in atTop, stage n = j →
      let y := seq.powerStage A n
      let F := powerForms k τ U v C₁ (y (u₁-1)) y j
      (∀ w : ι → ℂ, ∀ l ∈ equationSpace ℂ F, tensorShear k w l ∈ equationSpace ℂ F) →
      MovingPoly seq B M D d p e power ιe E₀ z K₀ C₀ accuracy bound b cGrid a u T A₀ C n
        (integerTest seq B ιe τ U v A C₁ j n (M n) bound)) := by
  intro hmodel ι K _ _ _ _ _ _ r u₁ E₁ l₀ seq A C₁ β lam stage M aux τ U v p
  intro hs hr b₁ hA hb₁ hC hβ hβ' hl stop B _ _ _ imag himag d hk hdim hpPrime e z hz
  intro a u T A₀ C hT hu₀ huz ιe j k y prec D scale accuracy η power E₀ K₀ C₀ bound b cGrid letters
  have poly := binaryLocalRaw hmodel hs hr hA hb₁ hC hβ hβ' hl stop B ιe hk hdim
    (e₁:=e) (power:=power) (E₀:=E₀) (K₀:=K₀) (C₀:=C₀)
    (accuracy:=accuracy) (b₀:=b) (cGrid:=cGrid) a bound u T A₀ C hu₀ huz
  exact n15BinaryIntegerPolyGrid (seq:=seq) (A:=A) (C₁:=C₁) (β:=β) (lam:=lam)
    (stage:=stage) (M:=M) (τ:=τ) (U:=U) (v:=v) (p:=p)
    B imag himag hk hdim e z hz a u T A₀ C hT hu₀ huz ιe j scale accuracy η power E₀ K₀ C₀ bound b cGrid letters poly

end Q484.QuantTheta
