import JActualAppPositiveSum
import JActualAppProbeTransport
import Q484.Spectral.StationLast
namespace Q484.Spectral
open Q484.Tensor Q484.Unnumbered20 Real
open scoped Classical
set_option maxHeartbeats 1700000
theorem actualProbeNodeWire29 (f : ProbeImage) (hf : targetImages completeOrdinaryTargetsN6 f)
    (p : Bool → ℝ × ℝ) (D : Type) [Fintype D] :
    f.cost Bool p (fun _ => D) (fun y => wireEnd (y false) (y true)) =
      f.metric (p false) (p true) * (log (Fintype.card D) / log 2) := by
  have net := targetGeometry completeOrdinaryTargetsN6 (fun _ ht => ht.1)
  obtain ⟨Q,t,hn⟩ := net.normal f hf Bool p
  have hselector (I : Set Bool) (hI : I = Set.univ)
      (F : ∀ i : Bool, Fintype (i ∈ I → ZMod 2)) :
      @f.cost Bool _ p (fun i => i ∈ I → ZMod 2) F (fullDiagonal I (ZMod 2)) = t := by
    subst I
    have hh : t = f.cost Bool p (fun i => i ∈ (Set.univ : Set Bool) → ZMod 2)
        (fullDiagonal Set.univ (ZMod 2)) := hn.selector rfl
    exact (congrArg (fun G => @f.cost Bool _ p (fun i => i ∈ (Set.univ : Set Bool) → ZMod 2)
      G (fullDiagonal Set.univ (ZMod 2))) (Subsingleton.elim F _)).trans hh.symm
  have ht : t = f.metric (p false) (p true) :=
    (hselector (↑({false,true} : Finset Bool)) (by ext i; cases i <;> simp)
      (fun i => inferInstanceAs (Fintype (i ∈ ({false,true} : Finset Bool) → ZMod 2)))).symm.trans
        (net.wire f hf p false true (by decide))
  let e : ∀ i : Bool, D ≃ (i ∈ (Set.univ : Set Bool) → D) := fun i =>
    { toFun := fun a _ => a
      invFun := fun y => y (Set.mem_univ i)
      left_inv := fun _ => rfl
      right_inv := fun _ => by funext h; rfl }
  have he : (fun y : Bool → D => wireEnd (y false) (y true)) =
      fun y => fullDiagonal (Set.univ : Set Bool) D (fun i => e i (y i)) := by
    funext y
    unfold wireEnd fullDiagonal
    split
    · rename_i h
      symm
      apply ite_eq_left
      refine ⟨y true,?_⟩
      intro i _
      cases i
      · exact h
      · rfl
    · rename_i h
      symm
      apply ite_eq_right
      rintro ⟨a,ha⟩
      exact h ((ha false (Set.mem_univ _)).trans (ha true (Set.mem_univ _)).symm)
  rw [actualImageLog29 f hf p Q t hn _ _, he,
    Q.relabel (D := fun _ => D) (E := fun i => i ∈ (Set.univ : Set Bool) → D) e _,
    probe_univ_diagonal_value, ht, logb]
#print axioms actualProbeNodeWire29
end Q484.Spectral
