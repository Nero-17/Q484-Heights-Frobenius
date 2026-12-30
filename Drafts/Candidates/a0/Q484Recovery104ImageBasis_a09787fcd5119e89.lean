import Q484.Tensor.RoundStation
import Mathlib.Analysis.InnerProductSpace.PiL2

namespace Q484.Tensor

theorem recovery104ImageBasis {Z X : Type} [Fintype X] [DecidableEq X]
    (correction : Z → Matrix X X ℂ) :
    ∃ basis : ∀ z, Module.Basis (Fin (correction z).rank) ℂ
        (LinearMap.range (correction z).mulVecLin),
      ∀ z, Orthonormal ℂ (fun j =>
        (WithLp.toLp 2 ((basis z j).val) : EuclideanSpace ℂ X)) := by
  classical
  suffices h : ∀ z, ∃ b : Module.Basis (Fin (correction z).rank) ℂ
      (LinearMap.range (correction z).mulVecLin),
      Orthonormal ℂ (fun j => (WithLp.toLp 2 ((b j).val) : EuclideanSpace ℂ X)) by
    choose basis orth using h
    exact ⟨basis, orth⟩
  intro z
  let e := (WithLp.linearEquiv 2 ℂ (X → ℂ)).symm
  let image := LinearMap.range (correction z).mulVecLin
  let euclidean : Submodule ℂ (EuclideanSpace ℂ X) := image.map e.toLinearMap
  let transport : image ≃ₗ[ℂ] euclidean := e.submoduleMap image
  have dim : Module.finrank ℂ euclidean = (correction z).rank :=
    transport.finrank_eq.symm
  let b : OrthonormalBasis (Fin (correction z).rank) ℂ euclidean :=
    (stdOrthonormalBasis ℂ euclidean).reindex (finCongr dim)
  refine ⟨b.toBasis.map transport.symm, ?_⟩
  have h : (fun j => (WithLp.toLp 2 (((b.toBasis.map transport.symm) j).val) :
      EuclideanSpace ℂ X)) = euclidean.subtypeₗᵢ ∘ b := by
    funext j
    rw [Module.Basis.map_apply, OrthonormalBasis.coe_toBasis]
    exact congrArg (fun v : euclidean => v.val) (transport.apply_symm_apply (b j))
  rw [h]
  exact b.orthonormal.comp_linearIsometry euclidean.subtypeₗᵢ

end Q484.Tensor
