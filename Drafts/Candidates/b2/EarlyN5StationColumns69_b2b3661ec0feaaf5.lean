import EarlyN5GridReadout43
namespace Q484.Compression
set_option maxHeartbeats 10000000
set_option maxRecDepth 8192
theorem earlyN5StationColumns69 (b s l n : ℕ)
    (index : Fin l → Fin (b*s)) (z : Fin l → Bool)
    {X V L : Type} [Fintype X] [DecidableEq X] [Fintype V] [DecidableEq V]
    (e : X → V) (digitsOf : Fin (b*s) × Bool → ℤ → List L)
    (large : Bool → L → Matrix V V ℂ) (small : Bool → L → Matrix X X ℂ)
    (bigC : Bool → Fin l → Matrix V V ℂ) (smallC : Bool → Fin l → Matrix X X ℂ) :
    let J := (1 : Matrix V V ℂ).submatrix id e
    let t := fun j : Fin l => (index j, z j)
    let r := fun j : Fin l => ((finProdFinEquiv (m := b) (n := s)).symm (t j).1).2.val
    let sampled := fun (j : Fin l) (a : ℕ) =>
      digitsOf (t j) ((2 : ℤ)^(r j) * Q484.Smooth.kernelFreq n a)
    let weight := fun (j : Fin l) (a : ℕ) =>
      Q484.Smooth.bitWeight Q484.Smooth.centeredLength n a (Q484.Smooth.cosineMass n) (z j)
    let blockV := fun (side : Bool) (j : Fin l) =>
      bigC side j + ∑ a ∈ Finset.range (2*n+1), weight j a • ((sampled j a).map (large side)).prod
    let blockX := fun (side : Bool) (j : Fin l) =>
      smallC side j + ∑ a ∈ Finset.range (2*n+1), weight j a • ((sampled j a).map (small side)).prod
    let order := List.ofFn (fun j : Fin l => j.rev)
    (∀ side a, (large side a).submatrix id e = J * small side a) →
    (∀ side j, (bigC side j).submatrix id e = J * smallC side j) →
    (∀ side j, (blockV side j).submatrix id e = J * blockX side j) ∧
    (∀ side, (order.map (blockV side)).prod * J = J * (order.map (blockX side)).prod) := by
  intro J t r sampled weight blockV blockX order hl hc
  have restrictCols (M : Matrix V V ℂ) : M * J = M.submatrix id e := by
    have h := Matrix.submatrix_mul M (1 : Matrix V V ℂ) id id e Function.bijective_id
    simpa only [Matrix.mul_one, Matrix.submatrix_id_id, J] using h.symm
  have transport {T : Type} (A : T → Matrix V V ℂ) (B : T → Matrix X X ℂ)
      (h : ∀ a, A a * J = J * B a) (w : List T) :
      (w.map A).prod * J = J * (w.map B).prod := by
    induction w with
    | nil => simp
    | cons j w ih =>
      simp only [List.map_cons, List.prod_cons]
      rw [Matrix.mul_assoc, ih, ← Matrix.mul_assoc, h j, Matrix.mul_assoc]
  have station (side : Bool) (j : Fin l) : blockV side j * J = J * blockX side j := by
    dsimp only [blockV, blockX]
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.sum_mul, Matrix.mul_sum]
    refine congrArg₂ (· + ·) ((restrictCols (bigC side j)).trans (hc side j)) ?_
    apply Finset.sum_congr rfl
    intro a _
    rw [Matrix.smul_mul, Matrix.mul_smul]
    exact congrArg (fun M : Matrix V X ℂ => weight j a • M)
      (transport (large side) (small side)
        (fun x => (restrictCols (large side x)).trans (hl side x)) (sampled j a))
  exact ⟨fun side j => (restrictCols (blockV side j)).symm.trans (station side j),
    fun side => transport (blockV side) (blockX side) (station side) order⟩
end Q484.Compression
