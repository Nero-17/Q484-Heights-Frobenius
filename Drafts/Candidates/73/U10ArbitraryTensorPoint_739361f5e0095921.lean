import Q484.CompareFull.AutoOrigin
import Q484.Readout.Functional

theorem Q484.OneEquation.u10ArbitraryTensorPoint :
∀ {L L₀ Vars : Type} [Field L] [NumberField L] [Field L₀]
    {k d : ℕ} (e : Fin d → L) (τ : L →+* L₀) (Γ : Vars → L₀)
    (A : (Fin k → Fin d) → MvPolynomial Vars L),
    (fun w => MvPolynomial.eval₂Hom τ Γ (A w)) = Q484.Readout.pureCoordinates k (τ ∘ e) →
    ∃ deg : ℕ, ∀ {K : Type} [Field K] [Algebra L K],
      (∀ j, (MvPolynomial.map (algebraMap L K) (A j)).totalDegree ≤ deg) ∧
      ∀ {V Ω : Type} [Field Ω] (ι : L₀ →+* Ω)
        (Kv : V → Type) [∀ v, Field (Kv v)]
        (embed : ∀ v, K →+* Kv v) (point : ∀ v, Vars → Kv v)
        (lift : ∀ v, Kv v →+* Ω),
        (∀ v a, lift v (embed v (algebraMap L K a)) = ι (τ a)) →
        (∀ v i, lift v (point v i) = ι (Γ i)) →
        ∀ v j, MvPolynomial.eval (point v)
          (MvPolynomial.map (embed v) (MvPolynomial.map (algebraMap L K) (A j))) =
          embed v (Q484.CompareFull.autoTensor K k e j) := by
  classical
  intro L L₀ Vars _ _ _ k d e τ Γ A hA
  refine ⟨Finset.univ.sup (fun j => (A j).totalDegree), ?_⟩
  intro K _ _
  constructor
  · intro j
    have eq : (MvPolynomial.map (algebraMap L K) (A j)).totalDegree = (A j).totalDegree := by
      unfold MvPolynomial.totalDegree
      rw [MvPolynomial.support_map_of_injective (A j) (algebraMap L K).injective]
    rw [eq]
    exact Finset.le_sup (f := fun j => (A j).totalDegree) (Finset.mem_univ j)
  · intro V Ω _ ι Kv _ embed point lift hc hp v j
    apply (lift v).injective
    have comp : ((lift v).comp (embed v)).comp (algebraMap L K) = ι.comp τ :=
      RingHom.ext (hc v)
    have coord : (fun i => lift v (point v i)) = fun i => ι (Γ i) := funext (hp v)
    have truth := congrArg ι (congrFun hA j)
    rw [MvPolynomial.map_eval₂Hom τ Γ ι (A j)] at truth
    rw [MvPolynomial.eval_map]
    change lift v (MvPolynomial.eval₂Hom (embed v) (point v)
      (MvPolynomial.map (algebraMap L K) (A j))) =
      lift v (embed v (Q484.CompareFull.autoTensor K k e j))
    rw [MvPolynomial.map_eval₂Hom (embed v) (point v) (lift v),
      MvPolynomial.eval₂Hom_map_hom, comp, coord, truth]
    unfold Q484.CompareFull.autoTensor
    rw [hc v]
    simp only [Q484.Readout.pureCoordinates, Function.comp_apply, map_prod]
