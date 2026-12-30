import JMapN22TransportTripleMonomial

set_option maxHeartbeats 2200000

theorem Q484.HeightFull.n22TransportTriplePolynomialEval :
open NumberField CategoryTheory AlgebraicGeometry Q484.Main Q484.Geometry Q484.AddSection Q484.AddGraph Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.HeightFull in
open scoped CategoryTheory.MonObj in
∀ (K : Type) [Field K] [NumberField K] (A : AbelianVariety K)
  (E : VectorExtension A) (e : A.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e]
  (_ : e ≫ projection (Fin 3) K = A.variety.hom)
  (V : E.total.left.Opens) (hV : E.projection.left ⁻¹ᵁ (e ⁻¹ᵁ U K 2) ≤ V)
  (f : Fin 3 → Γ(E.total.left,V)) (A₀ : Fin 5 → K)
  (_ : Q484.HeightFull.VectorAffineModel e A₀) (W : WeierstrassCurve K),
  ∃ B k : ℕ, 0 < B ∧
  ∀ (F : Type) [Field F] [NumberField F] [Algebra K F] [DecidableEq F]
    [(W.baseChange F).IsElliptic]
    (u : A.pointsOver F ≃+ (W.baseChange F).toAffine.Point) (_ : VectorCubicRep e u)
    (N : ℕ) (_ : 0 < N) (Y : E.ambientPoints F) (_ : N • Y = 0) (_ : Y ≠ 0),
    let y := E.project (Over.mk (fieldSpecMap K F)) Y
    ∃ hy : y.toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U K 2,
      ∀ X Ycoord b : F,
        ambientEval V Y.toMul (hV hy) (f 0) = X →
        ambientEval V Y.toMul (hV hy) (f 1) = Ycoord →
        ambientEval V Y.toMul (hV hy) (f 2) = b →
        ∀ (d₀ H : ℕ) (R : MvPolynomial (Fin 3) F) (a : F),
          R.totalDegree ≤ d₀ + 2 * H →
          (∀ m ∈ R.support, IsIntegral ℤ (a * MvPolynomial.coeff m R)) →
          IsIntegral ℤ (a * (((B * N^k : ℕ) : F) ^ (d₀ + 2 * H)) *
            MvPolynomial.eval ![X, Ycoord, b] R) := by
  classical
  intro K _ _ A E e _ he V hV f A₀ hmodel W
  obtain ⟨B, k, hB, bound⟩ :=
    Q484.HeightFull.n22TransportTripleMonomial K A E e he V hV f A₀ hmodel W
  refine ⟨B, k, hB, ?_⟩
  intro F _ _ _ _ _ u hrep N hN Y hNY hY
  obtain ⟨hy, h⟩ := bound F u hrep N hN Y hNY hY
  refine ⟨hy, ?_⟩
  intro X Ycoord b hx hyc hb d₀ H R a hdeg ha
  rw [MvPolynomial.eval_eq', Finset.mul_sum]
  refine IsIntegral.sum _ (fun m hm => ?_)
  have hd : m 0 + m 1 + m 2 ≤ d₀ + 2 * H := by
    have ht : m.sum (fun _ n => n) ≤ d₀ + 2 * H :=
      (MvPolynomial.le_totalDegree hm).trans hdeg
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_three] at ht
    exact ht
  have hi := (ha m hm).mul (h X Ycoord b hx hyc hb d₀ H (m 0) (m 1) (m 2) hd)
  rw [Fin.prod_univ_three]
  change IsIntegral ℤ (a * (((B * N^k : ℕ) : F) ^ (d₀ + 2 * H)) *
    (MvPolynomial.coeff m R * (X ^ m 0 * Ycoord ^ m 1 * b ^ m 2)))
  convert hi using 1 <;> ac_rfl
