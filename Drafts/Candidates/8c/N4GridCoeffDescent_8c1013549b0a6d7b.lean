import Q484.ExtensionsFull.GridFit
import Q484.Tensor.FieldGrid

namespace Q484.ExtensionsFull

theorem n4GridCoeffDescent :
∀ {F L K V : Type} [Field F] [CharZero F] [Field L] [NormedField K]
  [Fintype V] [DecidableEq V] {size : ℕ} (σ : F →+* K) (ι : L →+* K)
  (grid : V → Fin size → ℤ) (x : V → L) (node : V → Fin size),
  Q484.ExtensionsFull.gridCoeff σ grid (fun a => ι (x a)) node =
    ι (∏ a, (Lagrange.basis Finset.univ (fun k => (grid a k : L)) (node a)).eval (x a)) := by
  intro F L K V _ _ _ _ _ _ size σ ι grid x node
  classical
  unfold gridCoeff
  rw [map_prod]
  apply Finset.prod_congr rfl
  intro a _
  rw [Q484.Tensor.mapSampleBasis]
  simp only [map_intCast]

end Q484.ExtensionsFull
