import Q484.PositiveSection.ZeroDiscFactors
import Q484.PositiveSection.ZeroReceiveRates

open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain Finset Q484.Geometry Q484.Division Q484.Readout Q484.Local Q484.Main Q484.Arch Q484.Smooth Q484.PositiveSection Q484.TangentBase Q484.Spread
open scoped CategoryTheory.MonObj Classical Fin.CommRing
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
theorem Q484.Mixed.n4PhysicalDiscRatesColumn :
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain Finset Q484.Geometry Q484.Division Q484.Readout Q484.Local Q484.Main Q484.Arch Q484.Smooth Q484.PositiveSection Q484.TangentBase Q484.Spread in
open scoped CategoryTheory.MonObj Classical Fin.CommRing in
∀ {K F L : Type} [Field K] [NumberField K] [Algebra K ℂ]
    [NontriviallyNormedField L] [CharZero L] [Algebra K L]
    [Field F] [NumberField F] [Algebra K F]
    {A : AbelianVariety K} {E : VectorExtension A} {n N : ℕ} [NeZero N]
    {base : fieldSource K ⟶ E.total} {J : Type} [Fintype J]
    (C : RegularChart E.total base J)
    (Q : fieldRows E.total F) (label : (Fin n → ZMod N) →+ fieldRows E.total F)
    (place : Ideal (𝓞 K)) [place.IsMaximal] (p : ℕ) [Fact p.Prime]
    [place.LiesOver (Ideal.span {(p : ℤ)})]
    {g s c e₀ height Cinc : ℕ} {H₀ G : ℝ}
    (sel : gridSelection (E := E) C Q label place p g s c e₀ height Cinc H₀ G)
    {T : Type} [Fintype T] [DecidableEq T] [Nonempty T]
    (hsize : Fintype.card T = s) (hg : 0 < g)
    (hTor : Fintype.card (Fin n → ZMod N) = N^(2*g))
    (hcg : Fintype.card (Option (Fin n)) * g ≤ c) (B : ℝ)
    (budget : H₀ * (1 + Real.log N) + (Fintype.card (Option (Fin n)) : ℝ) *
      ((Fintype.card T).choose (g+1) : ℝ) * G ≤ B - Real.log N)
    {U : Type} {l : ℕ} (order : ℕ)
    (h : Fin l ≃ Unit ⊕ (Option (Fin n) × Fin n)) (cut : ℕ)
    (i : Fin l) (e : Option (Fin n) → Fin n ↪ Fin l)
    (Δ : Fin n → Γ(E.total.left,C.U) → Γ(E.total.left,C.U))
    (q : U → MvPolynomial (Unit ⊕ (Option (Fin n) × J)) F)
    (W : Fin l → (Unit ⊕ (Option (Fin n) × J)) →
      MvPolynomial (Unit ⊕ (Option (Fin n) × J)) F)
    (d₀ b₀ : ℕ) (Hq Hw : ℝ)
    (hd : ∀ u, (q u).totalDegree ≤ d₀)
    (he : ∀ t j, (W t j).totalDegree ≤ b₀)
    (hc : jointEnvelope (K := F) (fun z => ∃ u a, (q u).coeff a = z) Hq)
    (hw : jointEnvelope (K := F) (fun z => ∃ t j a, (W t j).coeff a = z) Hw)
    (hpA : ∀ (ψ : F →+* ℂ) u m, ‖ψ ((q u).coeff m)‖ ≤ Real.exp Hq)
    (hwA : ∀ (ψ : F →+* ℂ) t j m, ‖ψ ((W t j).coeff m)‖ ≤ Real.exp Hw)
    (hG : 0 ≤ Hw)
    (hjet : ∀ x, chartKeep C 0 label x → ∀ j,
      algebraicJet (fun t => zeroWordD W t) (MvPolynomial.aeval (zeroTupleCoord C label x)) (MvPolynomial.X j) =
        letterCoordinates C 0 label i e Δ x j)
    (Hpoint : ℝ) (hH : 0 ≤ Hpoint)
    (hpoint : ∀ x (hx : chartKeep C 0 label x), jointEnvelope (K := F)
      (fun z => ∃ j u, sectionValue C.U (C.coord u)
        (gridBlock 0 label x j).toMul.left (hx j) = z) Hpoint)
    (σ : ↥(primesOverFinset place (𝓞 F)) → (F →ₐ[K] L))
    (hs : ∀ t a, ‖σ t a‖ = ‖algebraMap F (receiveField F p place t) a‖)
    (τ : F →ₐ[K] ℂ)
    (bits : U → ℕ) (bitsMax : ℕ) (δ Hlocal : ℝ)
    (ultra : ∀ a b : L, ‖a+b‖ ≤ max ‖a‖ ‖b‖)
    (hδ : 0 < δ) (hd1 : δ ≤ 1) (hL : 1 ≤ Hlocal) (hheight : (p:ℝ)^e₀ ≤ Hlocal)
    (hn : ¬p ∣ N) {params : E.parameters (Fin n)} {good₀ : chartGood params}
    {ep : (Fin n → L) → E.ambientPoints L}
    (ctrl : jetControl E params good₀ ep C Hlocal δ) (hΔ : SectionDirectionsL (E := E) C params good₀ Δ)
    (root : F) (hr : root ^ 2 = -1) (hb : ∀ u, bits u ≤ bitsMax)
    (hden : ∀ u m, ∃ a c : ℤ, (2:F)^(bits u) * (q u).coeff m = (a:F) + (c:F) * root),
    let Hrecv := (bitsMax:ℝ)*Real.log 2 + (d₀:ℝ)*Real.log Hlocal + ((cut+order:ℕ):ℝ)*Real.log (1/δ)
    let d := cut + order + (d₀ + (cut + order)*b₀)
    let H := zeroDiscHeight J n l cut order
      (zeroWordHeight (Unit ⊕ (Option (Fin n) × J)) l (cut+order) d₀ b₀ Hq Hw)
    let degree := 2*(cut+order)+cut
    let jet := fun u => discLetter h C label i e Δ (q u) cut order
    let logSize := Real.log (((d : ℝ)+1)^Fintype.card (Unit ⊕ (Option (Fin n) × J)))
    ∃ (S : Finset (FullGrid (Fin n) N))
      (good : FinitePlace F → FullGrid (Fin n) N → Prop)
      (arch : InfinitePlace F → FullGrid (Fin n) N → Prop)
      (b : FinitePlace F → ℝ) (aa : InfinitePlace F → ℝ),
      S.Nonempty ∧ S.card = Fintype.card T ∧
      (∀ v x, (S.filter fun y => ¬ good v (x+y)).card ≤ c) ∧
      (∀ w x, (S.filter fun y => ¬ arch w (x+y)).card ≤ c) ∧
      (∀ x, jointEnvelope (K := F) (fun z => ∃ u, ∃ j ∈ jetIndices l order, ∃ m, (jet u x j).coeff m = z)
        (H + (Hpoint + Real.log N)*d + logSize)) ∧
      (∀ (v : FinitePlace F) u x, good v x → ∀ j ∈ jetIndices l order, ∀ m, v ((jet u x j).coeff m) ≤ (2:ℝ)^b v) ∧
      (∀ (w : InfinitePlace F) u x, arch w x → ∀ j ∈ jetIndices l order, ∀ m,
        ‖w.embedding ((jet u x j).coeff m)‖ ≤ (2:ℝ)^aa w) ∧
      (∀ u x j, (jet u x j).totalDegree ≤ degree) ∧
      (∀ v, 0 ≤ b v) ∧ (∀ w, 0 ≤ aa w) ∧
      (∀ t, coefficientCost t b aa ≤ (H + (B + height*Real.log N)*d + logSize + Hrecv) / Real.log 2) ∧
      (∀ w, aa w ≤ (H + height*Real.log N*d + logSize) / Real.log 2) ∧
      ∀ v ∈ receivingPlaces F place, b v = receivingCost p Hrecv v / Real.log 2 := by
  intro K F L _ _ _ _ _ _ _ _ _ A E n N _ base J _ C Q label place _ p _ _ g s c e₀ height Cinc H₀ G sel T _ _ _ hsize hg hTor hcg B budget U l order h cut i e Δ q W d₀ b₀ Hq Hw hd he hc hw hpA hwA hG hjet Hpoint hH hpoint σ hs τ bits bitsMax δ Hlocal ultra hδ hd1 hL hheight hn params good₀ ep ctrl hΔ root hr hb hden Hrecv d H degree jet logSize
  obtain ⟨hrate, hsum, hrecv⟩ := zeroReceiveRates p place σ hs τ h C label i e Δ q cut order bits bitsMax d₀ e₀ δ Hlocal ultra hδ hd1 hL hheight hn ctrl hΔ root hr hb hden hd
  let idx : ↥(jetIndices l order) × FullGrid (Fin n) N ≃ FullGrid (Fin n) N × ↥(jetIndices l order) := Equiv.prodComm _ _
  obtain ⟨S,good,arch,b,aa,hS,hcard,hf,ha,hrow,_,reg,reg',_,hbn,han,hcost,hmax,hrfinal⟩ :=
    Q484.PositiveSection.zeroDiscFactors C Q label place p sel hsize hg hTor hcg B budget order h cut i e Δ q W d₀ b₀ Hq Hw hd he hc hw hpA hwA hG hjet idx (fun _ _ => rfl) Hpoint Hrecv hH hpoint (receivingCost p Hrecv) hrate hsum hrecv
  have column (u : U) (x : FullGrid (Fin n) N) (j : Fin l → ℕ) (hj : j ∈ jetIndices l order) :
      ∃ k t : ↥(jetIndices l order), shiftedJet (jetIndices l order) idx 1 (jet u) (k,x) (t,x) = jet u x j := by
    have hz : (0 : Fin l → ℕ) ∈ jetIndices l order := by
      rw [mem_jetIndices]
      simpa using (lt_of_le_of_lt (Nat.zero_le _) ((mem_jetIndices _ _ _).mp hj))
    refine ⟨⟨j,hj⟩,⟨0,hz⟩,?_⟩
    have hle : (0 : Fin l → ℕ) ≤ j := fun z => Nat.zero_le _
    unfold shiftedJet
    rw [Matrix.of_apply]
    split
    · change jet u x (j - 0) = jet u x j
      rw [tsub_zero]
    · rename_i heq
      exact (heq ⟨rfl,hle⟩).elim
  refine ⟨S,good,arch,b,aa,hS,hcard,hf,ha,?_,?_,?_,?_,hbn,han,hcost,hmax,hrfinal⟩
  · intro x
    refine (hrow x).mono ?_ le_rfl
    rintro _ ⟨u,j,hj,m,rfl⟩
    obtain ⟨k,t,eq⟩ := column u x j hj
    exact ⟨u,k,t,m,congrArg (fun P => MvPolynomial.coeff m P) eq⟩
  · intro v u x hx j hj m
    obtain ⟨k,t,eq⟩ := column u x j hj
    rw [← eq]
    exact reg v u m x hx k t
  · intro w u x hx j hj m
    obtain ⟨k,t,eq⟩ := column u x j hj
    rw [← eq]
    exact reg' w u m x hx k t
  · intro u x j
    unfold jet discLetter
    split
    · exact discParameterDegree h _ cut order _ j
    · simp
