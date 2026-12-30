import JMapSevenN6ChartTensorPower
import Q484.Projection.VeroneseTransition

open CategoryTheory AlgebraicGeometry
namespace Q484.Projection
open ProjectiveChart
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4800000
set_option maxRecDepth 6000

theorem atlasN6TensorTriv {K I : Type} [Field K] {X : Scheme.{0}} (e : X ⟶ space I K)
    [closed : IsClosedImmersion e] (i : I) (a : ℕ)
    (L : X.Modules)
    (frame : ∀ j, Γ(L, (e ⁻¹ᵁ U K j)))
    (identify : ∀ j k, L.presheaf.map (homOfLE (inf_le_right :
        (e ⁻¹ᵁ U K j) ⊓ (e ⁻¹ᵁ U K k) ≤ (e ⁻¹ᵁ U K k))).op (frame k) =
      X.presheaf.map (homOfLE (inf_le_left : (e ⁻¹ᵁ U K j) ⊓ (e ⁻¹ᵁ U K k) ≤ (e ⁻¹ᵁ U K j))).op (e.app (U K j) (sectionEquiv K j (ratio K j k))) •
        L.presheaf.map (homOfLE (inf_le_left : (e ⁻¹ᵁ U K j) ⊓ (e ⁻¹ᵁ U K k) ≤ (e ⁻¹ᵁ U K j))).op (frame j))
    (oneBasis : ∀ (V : X.Opens) (h : V ≤ (e ⁻¹ᵁ U K i)),
      Function.Bijective (fun r : Γ(X,V) =>
        r • L.presheaf.map (homOfLE h).op (frame i)))
    (sectionTriv : ∀ (_closed : IsClosedImmersion e) (M : X.Modules)
    (frame : ∀ j, Γ(L, (e ⁻¹ᵁ U K j)))
    (_identify : ∀ j k, L.presheaf.map (homOfLE (inf_le_right :
        (e ⁻¹ᵁ U K j) ⊓ (e ⁻¹ᵁ U K k) ≤ (e ⁻¹ᵁ U K k))).op (frame k) =
      X.presheaf.map (homOfLE (inf_le_left : (e ⁻¹ᵁ U K j) ⊓ (e ⁻¹ᵁ U K k) ≤ (e ⁻¹ᵁ U K j))).op (e.app (U K j) (sectionEquiv K j (ratio K j k))) •
        L.presheaf.map (homOfLE (inf_le_left : (e ⁻¹ᵁ U K j) ⊓ (e ⁻¹ᵁ U K k) ≤ (e ⁻¹ᵁ U K j))).op (frame j))
    (power : ∀ W : X.Opens, MultilinearMap (RingHom.id ↥Γ(X,W)) (fun _ : Fin a => Γ(L,W)) Γ(M,W))
    (restrictPower : ∀ (V W : X.Opens) (h : W ≤ V) (s : Γ(L,V)),
      M.presheaf.map (homOfLE h).op (power V (fun _ => s)) =
        power W (fun _ => L.presheaf.map (homOfLE h).op s))
    (basis : Function.Bijective (fun r : Γ(X, (e ⁻¹ᵁ U K i)) =>
      r • power ((e ⁻¹ᵁ U K i)) (fun _ => frame i))),
    ∃ (pull : {p : MvPolynomial I K // p.IsHomogeneous a} → Γ(M, ⊤))
      (triv : Γ(M, ⊤) → Γ(X, (e ⁻¹ᵁ U K i))),
      (∀ p j, M.presheaf.map (homOfLE (le_top : (e ⁻¹ᵁ U K j) ≤ ⊤)).op (pull p) =
        e.app (U K j) (chartEquiv K j (specialize K j p.val)) • power ((e ⁻¹ᵁ U K j)) (fun _ => frame j)) ∧
      (∀ s, triv s • power ((e ⁻¹ᵁ U K i)) (fun _ => frame i) =
        M.presheaf.map (homOfLE (le_top : (e ⁻¹ᵁ U K i) ≤ ⊤)).op s) ∧
      ∀ p, triv (pull p) = e.app (U K i) (chartEquiv K i (specialize K i p.val)))
    {n : ℕ} (P : Fin n → MvPolynomial I K)
    (w : Fin n → Γ(X, (e ⁻¹ᵁ U K i)))
    (hw : ∀ j, (P j).IsHomogeneous a ∧
      e.app (U K i) (chartEquiv K i (specialize K i (P j))) = w j) :
    ∃ (pull : {p : MvPolynomial I K // p.IsHomogeneous a} → Γ(N6Power.tensorPower L a, ⊤))
      (triv : Γ(N6Power.tensorPower L a, ⊤) → Γ(X, (e ⁻¹ᵁ U K i))),
      (∀ p j, (N6Power.tensorPower L a).presheaf.map (homOfLE (le_top : (e ⁻¹ᵁ U K j) ≤ ⊤)).op (pull p) =
        e.app (U K j) (chartEquiv K j (specialize K j p.val)) • N6Power.power L a ((e ⁻¹ᵁ U K j)) (fun _ => frame j)) ∧
      (∀ s, triv s • N6Power.power L a ((e ⁻¹ᵁ U K i)) (fun _ => frame i) =
        (N6Power.tensorPower L a).presheaf.map (homOfLE (le_top : (e ⁻¹ᵁ U K i) ≤ ⊤)).op s) ∧
      (∀ p, triv (pull p) = e.app (U K i) (chartEquiv K i (specialize K i p.val))) ∧
      ∃ W : Fin n → Γ(N6Power.tensorPower L a, ⊤),
        (∀ j, W j = pull ⟨P j,(hw j).1⟩) ∧ ∀ j, triv (W j) = w j := by
  obtain ⟨pull,triv,hpull,htriv,formula⟩ := sectionTriv closed
    (N6Power.tensorPower L a) frame identify (N6Power.power L a)
    (fun V W h s => N6Power.power_restrict L a (homOfLE h) (fun _ => s))
    (N6Power.power_basis L a _ (frame i) oneBasis)
  refine ⟨pull,triv,hpull,htriv,formula,(fun j => pull ⟨P j,(hw j).1⟩),fun _ => rfl,?_⟩
  intro j
  exact (formula ⟨P j,(hw j).1⟩).trans (hw j).2

#print axioms atlasN6TensorTriv
end Q484.Projection
