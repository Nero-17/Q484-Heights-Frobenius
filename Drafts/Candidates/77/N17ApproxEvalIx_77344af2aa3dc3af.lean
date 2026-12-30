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


theorem n17ApproxEvalIx {V L : Type} [CommSemiring L]
    (β : (Ds true).Point → K) (g₂ : K) (ix : I → V) (cut : ℕ)
    (w : Multiplicative (Fin d → ZMod N)) (g : K →+* L)
    (x z : V → L) (agree : ∀ i, x (ix i) = z (ix i)) (j : CurveBoxBlock I) :
    MvPolynomial.eval x (MvPolynomial.map g (entry75JinAtomicApprox Ds Bs labs φs idx p β g₂ ix cut w j)) =
    MvPolynomial.eval z (MvPolynomial.map g (entry75JinAtomicApprox Ds Bs labs φs idx p β g₂ ix cut w j)) := by
  rcases j with i | (a | b)
  · simp [entry75JinAtomicApprox, jetCut, jinMarkedLayer, agree]
  · simp [entry75JinAtomicApprox]
  · simp [entry75JinAtomicApprox]

#print axioms n17ApproxEvalIx
end
end Q484.HeightGrid
