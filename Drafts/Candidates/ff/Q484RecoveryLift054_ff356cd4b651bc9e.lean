import FusionRec052Marked
import U15FixedMarkedFraction

namespace Q484.CrystalFull
open Q484.Crystal MvPolynomial IsLocalRing Q484.U15FixedMarkedFraction

theorem markedLift054 {R : Type*} [CommRing R] [IsLocalRing R]
    [DecidableEq (ResidueField R)]
    (D : WeierstrassCurve (ResidueField R)) [D.toAffine.IsElliptic]
    (U : Bool × Bool → MvPolynomial Bool R)
    (b : AddMonoid.End D.toAffine.Point)
    {I : Type*} (marks : I → D.toAffine.Point) (w : D.toAffine.Point)
    (hg : ∀ i, onGraph D.toAffine
      (fun j => MvPolynomial.map (residue R) (U (false,j)))
      (fun j => MvPolynomial.map (residue R) (U (true,j)))
      (marks i + w) (b (marks i + w))) :
    ∃ t : I → Bool → R,
      (∀ i, affineCoords D.toAffine (marks i + w) = residue R ∘ t i) ∧
      ∃ h : ∀ i j, IsUnit (eval (t i) (U (true,j))),
        ∀ i j, residue R (fraction U (t i) (h i) j) =
          affineCoords D.toAffine (b (marks i + w)) j := by
  classical
  have lift (i : I) (j : Bool) :
      ∃ a : R, residue R a = affineCoords D.toAffine (marks i + w) j :=
    residue_surjective _
  choose t ht using lift
  have he (i : I) : affineCoords D.toAffine (marks i + w) = residue R ∘ t i :=
    funext fun j => (ht i j).symm
  have hu (i : I) (j : Bool) : IsUnit (eval (t i) (U (true,j))) := by
    have hn := (hg i).2.1 j
    rw [he i, MvPolynomial.eval_map, ← MvPolynomial.eval₂_comp] at hn
    exact (residue_ne_zero_iff_isUnit _).mp hn
  refine ⟨t, he, hu, ?_⟩
  intro i j
  have eq := (eq_div_iff ((hg i).2.1 j)).mp ((hg i).2.2.2 j)
  rw [he i, MvPolynomial.eval_map, ← MvPolynomial.eval₂_comp,
    MvPolynomial.eval_map, ← MvPolynomial.eval₂_comp] at eq
  have val := congrArg (residue R) ((fixedMarkedFraction U (t i) (hu i)).1 j)
  rw [map_mul] at val
  exact ((hu i j).map (residue R)).mul_left_inj.mp (val.trans eq.symm)

#print axioms markedLift054
end Q484.CrystalFull
