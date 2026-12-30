import EarlyN5EndpointCorner40

namespace Q484.Compression

theorem earlyN5FixedFiber69 {S X O H F : Type} {l : ℕ}
    [Fintype S] [DecidableEq S] [Fintype X] [DecidableEq X]
    (s : S) (f : (S × X) ↪ F) (out : Matrix O F ℂ) (input : Matrix F H ℂ)
    (full : Bool → Fin l → Matrix (S × X) (S × X) ℂ)
    (small : Bool → Fin l → Matrix X X ℂ) :
    let fiber := fun x : X => (s, x)
    let J := (1 : Matrix (S × X) (S × X) ℂ).submatrix id fiber
    let order := List.ofFn (fun j : Fin l => j.rev)
    let largeProd := fun side => (order.map (full side)).prod
    let smallProd := fun side => (order.map (small side)).prod
    let A : Matrix (O ⊕ H) (S × X) ℂ :=
      Matrix.of (fun a x => Sum.elim (fun y => out y (f x)) (fun _ => 0) a)
    let D : Matrix (S × X) (O ⊕ H) ℂ :=
      Matrix.of (fun x a => Sum.elim (fun _ => 0) (fun z => input (f x) z) a)
    (∀ side j, (full side j).submatrix id fiber = J * small side j) →
    input.submatrix f id = J * input.submatrix (f ∘ fiber) id →
    (∀ side, largeProd side * J = J * smallProd side) ∧
    (∀ side, out.submatrix id f * largeProd side * input.submatrix f id =
      out.submatrix id (f ∘ fiber) * smallProd side * input.submatrix (f ∘ fiber) id) ∧
    (A * largeProd false * D - A * largeProd true * D).submatrix Sum.inl Sum.inr =
      out.submatrix id (f ∘ fiber) * (smallProd false - smallProd true) *
        input.submatrix (f ∘ fiber) id := by
  intro fiber J order largeProd smallProd A D columns supported
  have restrictCols (I : Type) (M : Matrix I (S × X) ℂ) :
      M * J = M.submatrix id fiber := by
    have h := Matrix.submatrix_mul M (1 : Matrix (S × X) (S × X) ℂ)
      id id fiber Function.bijective_id
    simpa only [Matrix.mul_one, Matrix.submatrix_id_id, J] using h.symm
  have transport (side : Bool) (w : List (Fin l)) :
      (w.map (full side)).prod * J = J * (w.map (small side)).prod := by
    induction w with
    | nil => simp
    | cons j w ih =>
      simp only [List.map_cons, List.prod_cons]
      rw [Matrix.mul_assoc, ih, ← Matrix.mul_assoc, restrictCols, columns, Matrix.mul_assoc]
  have read (side : Bool) : out.submatrix id f * largeProd side * input.submatrix f id =
      out.submatrix id (f ∘ fiber) * smallProd side * input.submatrix (f ∘ fiber) id := by
    rw [supported, ← Matrix.mul_assoc, Matrix.mul_assoc (out.submatrix id f),
      show largeProd side * J = J * smallProd side from transport side order,
      ← Matrix.mul_assoc (out.submatrix id f), restrictCols]
    rfl
  refine ⟨fun side => transport side order, read, ?_⟩
  have corner := (earlyN5EndpointCorner40 (out.submatrix id f)
    (input.submatrix f id) largeProd).2.2.2.1
  rw [read false, read true, ← Matrix.sub_mul, ← Matrix.mul_sub] at corner
  exact corner

end Q484.Compression
