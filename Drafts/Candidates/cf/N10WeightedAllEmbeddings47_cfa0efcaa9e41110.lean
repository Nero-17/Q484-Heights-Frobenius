import Q484.SingleCrystal.StreamArchOpBound
import Q484.JointCrystal.ManyArithmeticSignedNorm
open Q484.SingleCrystal Q484.JointCrystal Q484.CrystalFull Q484.Crystal Q484.HeightGrid Q484.Tensor Q484.Smooth Q484.Compression Q484.Spectral Q484.Criterion Q484.Readout MvPolynomial
open scoped Classical
set_option maxHeartbeats 5000000
set_option maxRecDepth 10000
theorem Q484.JointCrystal.n10WeightedAllEmbeddings47 :
    ∀ {F X V Z S : Type} [Field F] [NumberField F] [Fintype X] [DecidableEq X]
      [Fintype V] [Fintype S] [DecidableEq S]
      {H rows N len bits U M T rank p d n h : ℕ}
      (P : Z → Matrix X X (MvPolynomial V F)) (y : ℝ)
      (digits : Fin (rows*len) × Bool → ℤ → List Z)
      (shift : Fin (rows*len) × Bool → ℕ → ℤ)
      {weight : Fin (rows*len) × Bool → ℕ → F} {corr : Fin (rows*len) × Bool → Matrix X X F}
      {out : Matrix (sliceEndpoint H rows N len) X F}
      {input : Matrix X (sliceEndpoint H rows N len) F}
      (slot : Option (Letter S) → V) (scalar : F) {mass A : ℝ},
    0 ≤ mass →
    (∀ l i j, (P l i j).totalDegree ≤ d) →
    (∀ (τ : F →ₐ[ℚ] ℂ) l i, ∑ j, nodeMass τ 1 (P l i j) ≤ mass) →
    (∀ r j, j ∈ waveIndices y → (digits r (shift r j)).length ≤ p) →
    WholeHeight bits U M T rank weight corr out input →
    (∀ τ : F →ₐ[ℚ] ℂ, ‖τ scalar‖ ≤ A) →
    ∀ (node : V → Fin n) (τ : F →ₐ[ℚ] ℂ),
    let B := (1 + (Fintype.card X:ℝ)*mass)^p * (max 1 (n:ℝ))^(p*d)
    let poly := rawPoly P (fun r j => digits r (shift r j)) weight corr (waveIndices y)
    ∀ i j, ‖τ ((scalar • sliceMatrix (fun z => (poly z).map (eval fun a => ((node a).val : F))) word
      (((manyWordWeight (node ∘ slot) (fun _ : Fin (2*h) => (none,0,0))) : F) • out) input) i j)‖ ≤
      A * (1 + (n:ℝ)*n^(2*h)) * ((Fintype.card X:ℝ)^(rows*len+1) * (2^M + 2 / (2:ℝ)^bits)^2 *
        (((waveIndices y).card:ℝ) * ((1 + 2 / (2:ℝ)^bits) * B) +
         (rank:ℝ) * (1 + 2 / (2:ℝ)^bits) * (2^(2*U+2*M+T+1) + 2 / (2:ℝ)^bits))^(rows*len)) := by
  intro F X V Z S _ _ _ _ _ _ _ H rows N len bits U M T rank p d n h P y digits shift weight corr out input slot scalar mass A hm hd hr hl hw hs node τ B poly i j
  have hp : ∀ l i j, (P l i j).totalDegree ≤ d ∧ ∀ σ : F →ₐ[ℚ] ℂ,
      ∑ e ∈ (P l i j).support, ‖σ ((P l i j).coeff e)‖ ≤ mass := by
    intro l r s
    refine ⟨hd l r s, fun σ => ?_⟩
    have b := (Finset.single_le_sum (f := fun a => nodeMass σ 1 (P l r a))
      (fun a _ => nodeMass_pos₀ _ _ _) (Finset.mem_univ s)).trans (hr σ l r)
    simpa [nodeMass] using b
  have hb := streamArchOpBound P y digits shift hm hp hl hw node τ
  dsimp only at hb
  let z := fun a => ((node a).val : F)
  let term := sliceMatrix poly word (out.map C) (input.map C)
  have hentry := (norm_le_pi_norm (fun ab : (sliceWords rows len × sliceEndpoint H rows N len) × sliceEndpoint H rows N len =>
    τ (eval z (term ab.1 ab.2))) (i,j)).trans (le_of_add_le_add_right hb)
  have heval : term.map (eval z) = sliceMatrix (fun t => (poly t).map (eval z)) word out input := by
    unfold term
    rw [sliceMatrix_map]
    congr 1 <;> ext a b <;> simp
  change ‖τ (term.map (eval z) i j)‖ ≤ _ at hentry
  rw [heval] at hentry
  let w := manyWordWeight (node ∘ slot) (fun _ : Fin (2*h) => (none,0,0))
  let ops := fun t => (poly t).map (eval z)
  have he : sliceMatrix ops word ((w:F) • out) input = (w:F) • sliceMatrix ops word out input := by
    ext a b : 1
    simp [sliceMatrix,Matrix.smul_mul]
  change ‖τ ((scalar • sliceMatrix ops word ((w:F) • out) input) i j)‖ ≤ _
  rw [he, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul,
    map_mul, map_mul, map_intCast, norm_mul, norm_mul, ← mul_assoc]
  exact mul_le_mul (mul_le_mul (hs τ) (manyWordWeight_bound (node ∘ slot) _) (norm_nonneg _)
    ((norm_nonneg _).trans (hs τ))) hentry (norm_nonneg _) (mul_nonneg ((norm_nonneg _).trans (hs τ)) (by positivity))
