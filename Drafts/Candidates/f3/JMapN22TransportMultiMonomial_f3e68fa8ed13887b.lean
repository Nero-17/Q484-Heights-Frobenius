import JMapN22TransportTripleMonomial

set_option maxHeartbeats 3000000

theorem Q484.HeightFull.n22TransportMultiMonomial :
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
    (N : ℕ) (_ : 0 < N) (ι : Type) [Fintype ι]
    (Y : ι → E.ambientPoints F) (_ : ∀ s, N • Y s = 0) (_ : ∀ s, Y s ≠ 0),
    let y := fun s => E.project (Over.mk (fieldSpecMap K F)) (Y s)
    ∃ hy : ∀ s, (y s).toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U K 2,
      ∀ X Ycoord b : ι → F,
        (∀ s, ambientEval V (Y s).toMul (hV (hy s)) (f 0) = X s) →
        (∀ s, ambientEval V (Y s).toMul (hV (hy s)) (f 1) = Ycoord s) →
        (∀ s, ambientEval V (Y s).toMul (hV (hy s)) (f 2) = b s) →
        ∀ (d₀ H : ℕ) (i j l : ι → ℕ), (∑ s, (i s + j s + l s)) ≤ d₀ + 2 * H →
          IsIntegral ℤ ((((B * N^k : ℕ) : F) ^ (d₀ + 2 * H)) *
            ∏ s, (X s ^ i s * Ycoord s ^ j s * b s ^ l s)) := by
  classical
  intro K _ _ A E e _ he V hV f A₀ model W
  obtain ⟨B,k,hB,point⟩ := Q484.HeightFull.n22TransportTripleMonomial K A E e he V hV f A₀ model W
  refine ⟨B,k,hB,?_⟩
  intro F _ _ _ _ _ u rep N hN ι _ Y ht hn y
  choose hy hp using fun s => point F u rep N hN (Y s) (ht s) (hn s)
  refine ⟨hy,?_⟩
  intro X Ycoord b hx hyc hb d₀ H i j l hdeg
  have hprod : IsIntegral ℤ (∏ s : ι, (((B * N^k : ℕ) : F) ^ (i s + j s + l s)) *
      (X s ^ i s * Ycoord s ^ j s * b s ^ l s)) := by
    apply IsIntegral.prod
    intro s _
    simpa only [Nat.mul_zero, Nat.add_zero] using
      hp s (X s) (Ycoord s) (b s) (hx s) (hyc s) (hb s) (i s + j s + l s) 0
        (i s) (j s) (l s) (by simp)
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum] at hprod
  have hbase : IsIntegral ℤ ((B * N^k : ℕ) : F) := by apply isIntegral_natCast
  have h := hprod.mul (hbase.pow (d₀ + 2 * H - ∑ s, (i s + j s + l s)))
  rw [mul_right_comm, ← pow_add, Nat.add_sub_of_le hdeg] at h
  exact h
