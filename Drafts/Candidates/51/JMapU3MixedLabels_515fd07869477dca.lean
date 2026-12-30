import JMapU3MixedDescent

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Readout Q484.U3Common
open scoped CategoryTheory.MonObj Classical

namespace Q484.OneEquation

set_option maxHeartbeats 4800000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 8192

theorem u3MixedLabels {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
    {A : AbelianVariety K} (E : VectorExtension A)
    (Ω : Type) [Field Ω] [Algebra K Ω] [CharZero Ω] [IsAlgClosure K Ω]
    [IsAlgClosed Ω] [IsGalois K Ω] {n : ℕ} (R : E.points) (D : Periods E R n)
    (N : ℕ) [NeZero N] (L : IntermediateField K Ω)
    (roots : ∀ z : Ω, z ^ N = 1 → z ∈ L)
    (reps : Finset (L →ₐ[ℚ] ℂ))
    (Q : ↥reps → fieldRows E.total L)
    (a : ↥reps → (Fin n → ZMod N) →+ fieldRows E.total L)
    (rows : ∀ ρ : ↥reps, U10PeriodRow E Ω R D N L ρ.val (Q ρ) (a ρ))
    (ρ τ : ↥reps) :
    ∃ (w : Fin n → ZMod N) (T : (Fin n → ZMod N) ≃+ (Fin n → ZMod N)),
      a ρ w = Q τ - Q ρ ∧ (∀ u, a ρ (T u) = a τ u) ∧
      ∀ (j : ℕ) (Y : fieldRows E.total Ω),
        N • Y = j • restrictPoints E.total (fieldPointArrow K Ω) R →
        ∀ (I : Type) (z : I → Ω), (∀ i, z i ^ N = 1) →
        ∃ p : fieldRows E.total L × (I → L),
          towerPoints K L Ω E.total p.1 = Y ∧ (∀ i, (p.2 i : Ω) = z i) ∧
          ∃! v : ↥reps → Fin n → ZMod N,
            (∀ σ, p.1 = j • Q σ + a σ (v σ)) ∧
            v ρ = T (v τ) + j • w ∧ v τ = T.symm (v ρ - j • w) := by
  have inj (σ : ↥reps) : Function.Injective (a σ) := by
    intro v u h
    have eq : gridPoint (Q σ) (a σ) (0,v,0) = gridPoint (Q σ) (a σ) (0,u,0) := by
      apply Subtype.ext
      simp only [gridPoint,h]
    exact congrArg (fun y : FullGrid (Fin n) N => y.2.1) ((rows σ).2.1.1 eq)
  have onto (σ : ↥reps) (X : fieldRows E.total L) (hx : N • X = 0) :
      ∃ v, a σ v = X := by
    let row : GridPoints (Fin n) N (Q σ) := ⟨(0,X,0), by
      change N • X = (0 : ℕ) • (N • Q σ)
      rw [hx,zero_smul], by intro i; exact smul_zero N⟩
    obtain ⟨⟨k,v,S⟩,he⟩ := (rows σ).2.1.2 row
    have hk : k = 0 := congrArg (fun t : GridPoints (Fin n) N (Q σ) => t.val.1) he
    have hv : k.val • Q σ + a σ v = X := congrArg
      (fun t : GridPoints (Fin n) N (Q σ) => t.val.2.1) he
    subst k
    exact ⟨v,by simpa using hv⟩
  have same : N • Q τ = N • Q ρ := by
    apply towerPoints_injective K L Ω E.total
    rw [map_nsmul,map_nsmul,(rows τ).1,(rows ρ).1]
  obtain ⟨w,hw⟩ := onto ρ (Q τ - Q ρ) (by rw [smul_sub,same,sub_self])
  have killed (σ : ↥reps) (v : Fin n → ZMod N) : N • a σ v = 0 := by
    have h : N • v = 0 := by funext i; simp [Pi.smul_apply,nsmul_eq_mul]
    rw [← map_nsmul,h,map_zero]
  choose t ht using fun v => onto ρ (a τ v) (killed τ v)
  let f : (Fin n → ZMod N) →+ (Fin n → ZMod N) := {
    toFun := t
    map_zero' := inj ρ (by rw [ht,map_zero,map_zero])
    map_add' := fun v u => inj ρ (by rw [ht,map_add,map_add,ht,ht]) }
  have bij : Function.Bijective f := by
    constructor
    · intro v u h
      exact inj τ ((ht v).symm.trans ((congrArg (a ρ) h).trans (ht u)))
    · intro v
      obtain ⟨u,hu⟩ := onto τ (a ρ v) (killed ρ v)
      exact ⟨u,inj ρ ((ht u).trans hu)⟩
  let T := AddEquiv.ofBijective f bij
  have act (u) : a ρ (T u) = a τ u := ht u
  refine ⟨w,T,hw,act,?_⟩
  intro j Y hy I z hz
  obtain ⟨p,⟨hp,hz',_,_⟩,_⟩ := u3MixedDescent E Ω R D N L roots reps Q a rows ρ τ j Y hy z hz
  have labels (σ : ↥reps) : ∃ u, p.1 = j • Q σ + a σ u := by
    have h : N • (p.1 - j • Q σ) = 0 := by
      apply towerPoints_injective K L Ω E.total
      rw [smul_sub,smul_comm N j,map_sub,map_nsmul,map_nsmul,map_nsmul,hp,(rows σ).1,hy,sub_self,map_zero]
    obtain ⟨u,hu⟩ := onto σ _ h
    exact ⟨u,by rw [hu,add_comm,sub_add_cancel]⟩
  choose v hv using labels
  have fw : v ρ = T (v τ) + j • w := by
    apply inj ρ
    apply add_left_cancel (a := j • Q ρ)
    rw [← hv ρ,map_add,act,map_nsmul,hw,smul_sub,hv τ]
    abel
  refine ⟨p,hp,hz',v,⟨hv,fw,?_⟩,?_⟩
  · rw [fw,add_sub_cancel_right,T.symm_apply_apply]
  · intro u hu
    funext σ
    exact inj σ (add_left_cancel ((hu.1 σ).symm.trans (hv σ)))

end Q484.OneEquation
