import JMapN22GlobalLongThreeIntegral

theorem Q484.HeightFull.n22TransportTripleMonomial :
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
        ∀ d₀ H i j l : ℕ, i + j + l ≤ d₀ + 2 * H →
          IsIntegral ℤ ((((B * N^k : ℕ) : F) ^ (d₀ + 2 * H)) *
            (X ^ i * Ycoord ^ j * b ^ l)) := by
  intro K _ _ A E e _ he V hV f A₀ hmodel W
  obtain ⟨B, k, hB, bound⟩ :=
    Q484.HeightFull.n22GlobalLongThreeIntegral K A E e he V hV f A₀ hmodel W
  refine ⟨B, k, hB, ?_⟩
  intro F _ _ _ _ _ u hrep N hN Y hNY hY
  obtain ⟨hy, h⟩ := bound F u hrep N hN Y hNY hY
  refine ⟨hy, ?_⟩
  intro X Ycoord b hx hyc hb d₀ H i j l hdeg
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  rw [hx] at h0
  rw [hyc] at h1
  rw [hb] at h2
  have hbase : IsIntegral ℤ ((B * N^k : ℕ) : F) := by
    apply isIntegral_natCast
  have hprod := (((h0.pow i).mul (h1.pow j)).mul (h2.pow l)).mul
    (hbase.pow (d₀ + 2 * H - (i + j + l)))
  simp only [mul_pow] at hprod
  have eqpow : ((B * N^k : ℕ) : F) ^ (d₀ + 2 * H) =
      ((B * N^k : ℕ) : F) ^ i * ((B * N^k : ℕ) : F) ^ j *
      ((B * N^k : ℕ) : F) ^ l * ((B * N^k : ℕ) : F) ^ (d₀ + 2 * H - (i + j + l)) := by
    rw [← pow_add, ← pow_add, ← pow_add, Nat.add_sub_of_le hdeg]
  rw [eqpow]
  convert hprod using 1 <;> ac_rfl
