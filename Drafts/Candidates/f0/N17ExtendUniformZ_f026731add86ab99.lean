import Q484.JointCrystal.Entry75JinShiftedDeleted
namespace Q484.HeightGrid
open Q484.Upper Q484.JointCrystal Q484.Height Q484.Tensor Q484.HeightFull Q484.Signed.Direct
open Q484.HeightDisk Q484.Crystal Q484.CrystalFull Q484.Scales Filter Q484.Smooth
open scoped Classical
set_option maxHeartbeats 2200000

section
variable {K I : Type} [NormedField K] [CharZero K] [DecidableEq K] [LinearOrder I] [Fintype I]
    (Ds : Bool → WeierstrassCurve.Affine K) (Bs : Bool → Type) [∀ b, AddCommGroup (Bs b)]
    {N : ℕ} [NeZero N] (labs : ∀ b, killedBy N (Bs b) ≃+ ZMod N × ZMod N)
    (φs : ∀ b, Bs b ≃+ (Ds b).Point) {d : ℕ} (idx : Fin d ≃ Col I (PairIndex I)) (p : ℕ)


theorem n17ExtendUniformZ {V A W : Type} [Field A] {L : W → Type}
    [∀ v, NormedField (L v)] (β : (Ds true).Point → K) (g₂ : K)
    (ix : I → V) (inj : Function.Injective ix) (cut : ℕ)
    (σ : ∀ v, K →+* L v) (incl : ∀ v, A →+* L v)
    (pt : ∀ v, I → L v) (z₀ : I → A)
    (common : ∀ v i, pt v i = incl v (z₀ i)) :
    ∃ z : V → A, (∀ i, z (ix i) = z₀ i) ∧
      ∀ v (w : Multiplicative (Fin d → ZMod N)) (j : CurveBoxBlock I),
      MvPolynomial.eval (Function.extend ix (pt v) (fun _ => 0))
        (MvPolynomial.map (σ v) (entry75JinAtomicApprox Ds Bs labs φs idx p β g₂ ix cut w j)) =
      MvPolynomial.eval (incl v ∘ z)
        (MvPolynomial.map (σ v) (entry75JinAtomicApprox Ds Bs labs φs idx p β g₂ ix cut w j)) := by
  let z : V → A := Function.extend ix z₀ (fun _ => 0)
  have hz : ∀ i, z (ix i) = z₀ i := fun i => inj.extend_apply _ _ i
  refine ⟨z, hz, ?_⟩
  intro v w j
  have agree : ∀ i, Function.extend ix (pt v) (fun _ => 0) (ix i) = (incl v ∘ z) (ix i) := by
    intro i
    rw [inj.extend_apply, Function.comp_apply, hz, common]
  rcases j with i | (a | b)
  · simp [entry75JinAtomicApprox, jetCut, jinMarkedLayer, agree]
  · simp [entry75JinAtomicApprox]
  · simp [entry75JinAtomicApprox]

#print axioms n17ExtendUniformZ
end
end Q484.HeightGrid
