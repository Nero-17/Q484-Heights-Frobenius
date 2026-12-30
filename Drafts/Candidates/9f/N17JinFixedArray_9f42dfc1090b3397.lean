import Q484.JointCrystal.Entry75JinShiftedDeleted
import Q484.HeightGrid.MarkConstant
namespace Q484.HeightGrid
open Q484.Upper Q484.JointCrystal Q484.Height Q484.Tensor Q484.HeightFull Q484.Signed.Direct
open Q484.HeightDisk Q484.Crystal Q484.CrystalFull Q484.Scales Filter Q484.Smooth
open scoped Classical

theorem n17JinFixedArray {K I J L : Type} [NormedField K] [CharZero K] [DecidableEq K]
    [LinearOrder I] [Fintype I] [CommSemiring L]
    (Ds : Bool → WeierstrassCurve.Affine K) (Bs : Bool → Type) [∀ b, AddCommGroup (Bs b)]
    {N : ℕ} [NeZero N] (labs : ∀ b, killedBy N (Bs b) ≃+ ZMod N × ZMod N)
    (φs : ∀ b, Bs b ≃+ (Ds b).Point) {d : ℕ} (idx : Fin d ≃ Col I (PairIndex I)) (p : ℕ)
    (β : (Ds true).Point → K) (g₂ : K) (ix : I → MarkParam I J) (cut : ℕ)
    (w : Multiplicative (Fin d → ZMod N)) (c : I → K) (g : K →+* L)
    (pt : MarkParam I J → L) (j : Fin 2 ⊕ Fin 2)
    [Nonempty (MarkParam I J)] :
    let a := entry75JinAtomicPure Ds Bs labs φs idx p 0 w (.inr j)
    jetCut ((MarkSeries.constant (I := I) (J := J) a).layer c) cut =
      entry75JinAtomicApprox Ds Bs labs φs idx p β g₂ ix cut w (.inr j) ∧
    MvPolynomial.eval pt (MvPolynomial.map g
      (jetCut ((MarkSeries.constant (I := I) (J := J) a).layer c) cut)) = g a := by
  intro a
  have h : jetCut ((MarkSeries.constant (I := I) (J := J) a).layer c) cut =
      MvPolynomial.C a := by
    simp [jetCut, MarkSeries.constant_layer]
  rw [h]
  constructor
  · cases j <;> rfl
  · simp

end Q484.HeightGrid
