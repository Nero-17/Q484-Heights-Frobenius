import Q484.HeightGrid.OrbitSampled

open Q484.HeightGrid Q484.Height Q484.Crystal Q484.Readout Q484.Criterion Q484.Upper Q484.Tensor Q484.Compression Q484.Quant Q484.Smooth Q484.Spectral Q484.MovingCompare Q484.General Matrix MvPolynomial

theorem Q484.HeightGrid.n4MarkedContractSlice :
∀ {I J F X : Type} [Field F] [CharZero F] [Finite I] [Fintype J] [DecidableEq J] [Fintype (Col I J)] [DecidableEq (Col I J)] [Fintype X] [DecidableEq X] {m s H N : ℕ} (row col : J → I) (r : ℕ) (f : MvPolynomial (MarkIndex I J) ℚ) (a : MarkIndex I J → ℤ) (node : MarkParam I J → F) (scale : F) (poly : Fin (m*s) × Bool → Matrix X X (MvPolynomial (MarkParam I J) F)) (out : Q484.HeightGrid.Word I J r → Matrix (sliceEndpoint H m N s) X F) (input : Matrix X (sliceEndpoint H m N s) F) (l : sliceWords m s × sliceEndpoint H m N s) (k : sliceEndpoint H m N s),
 (scale • Q484.Tensor.sliceMatrix (fun z => (poly z).map (eval node)) word (∑ w, eval node (Q484.HeightGrid.coefficients row col r f a F w) • out w) input) l k = eval node (Q484.HeightGrid.contract row col r f a (fun w => C scale * Q484.Tensor.sliceMatrix poly word ((out w).map C) (input.map C) l k)) := by
  intro I J F X _ _ _ _ _ _ _ _ _ m s H N row col r f a node scale poly out input l k
  have fixed {U V : Type} (M : Matrix U V F) :
      (M.map (C : F →+* MvPolynomial (MarkParam I J) F)).map (eval node) = M := by
    ext i j : 1
    simp only [Matrix.map_apply, eval_C]
  have h := Q484.HeightGrid.sampled_out_expansion node scale poly out
    (fun w => eval node (Q484.HeightGrid.coefficients row col r f a F w)) input l k
  rw [Q484.Tensor.sliceMatrix_map, fixed, fixed] at h
  rw [h]
  unfold Q484.HeightGrid.contract
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro w _
  exact (map_mul (eval node) _ _).symm
