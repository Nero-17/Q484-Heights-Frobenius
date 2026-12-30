import Q484.JointCrystal.Entry75JinMasked
namespace Q484.HeightGrid
open Q484.Upper Q484.JointCrystal Q484.Height Q484.Tensor Q484.HeightFull Q484.Signed.Direct
open Q484.HeightDisk Q484.Crystal Q484.CrystalFull Q484.Scales Filter Q484.Smooth
open scoped Classical
set_option maxHeartbeats 2200000

theorem n17UniformRows {I : Type} [LinearOrder I] [Fintype I]
    {d : ℕ} (idx : Fin d ≃ Col I (PairIndex I)) :
    ∀ᶠ m : ℕ in atTop, ∀ k : ℕ, 1 ≤ k →
    let N := m^k
    let R := smoothR m
    let G := Multiplicative (Fin d → ZMod N)
    ∀ [NeZero N] {W U K V : Type} [NormedField K] [CharZero K] [DecidableEq K]
      (Ds : Bool → WeierstrassCurve.Affine K) (Bs : Bool → Type) [∀ b, AddCommGroup (Bs b)]
      (labs : ∀ b, killedBy N (Bs b) ≃+ ZMod N × ZMod N)
      (φs : ∀ b, Bs b ≃+ (Ds b).Point) (p : ℕ) (Q poles : I → Bs true)
      (β : (Ds true).Point → K) (g₂ : K) (ix : I → V) (cut : ℕ)
      {L : W → Type} [∀ v, NormedField (L v)]
      (g : ∀ v, K →+* L v) (pt : ∀ v, V → L v)
      (compatible : W → (I → ZMod N × ZMod N) → Prop),
      let pure := entry75JinAtomicPure Ds Bs labs φs idx p Q
      let approx := entry75JinAtomicApprox Ds Bs labs φs idx p β g₂ ix cut
      let δ := (((p:ℝ)^2)⁻¹)^(cut+1)
      (∀ v, ∃ r, compatible v r ∧
        ∀ (c : PairIndex I → ZMod N) (b : (I → ZMod N × ZMod N) → PairIndex I → ZMod N)
          (y : G),
        let w := rankArchShift idx r c (fun _ a _ => b a) y
        curveBoxPointKeep idx (labs false) (labs true) Q poles y.toAdd →
        curveBoxPointKeep idx (labs false) (labs true) 0 0 w.toAdd →
        ∀ j, localPair 1 δ (g v (pure y j))
          (MvPolynomial.eval (pt v) (MvPolynomial.map (g v) (approx w j)))) →
      ∃ r : W → I → ZMod N × ZMod N, (∀ v, compatible v (r v)) ∧
      ∀ (c : W → PairIndex I → ZMod N)
        (b : W → (I → ZMod N × ZMod N) → PairIndex I → ZMod N),
      let shift := fun v => rankArchShift idx (r v) (c v) (fun _ a _ => b v a)
      ∃ except : W → U → Finset G,
        (∀ v u y, y ∉ except v u →
          curveBoxPointKeep idx (labs false) (labs true) Q poles y.toAdd ∧
          curveBoxPointKeep idx (labs false) (labs true) 0 0 (shift v y).toAdd ∧
          entry75JinMaskedPure Ds Bs labs φs idx p Q poles y = pure y ∧
          ∀ w, ‖g v (pure y w)‖ ≤ 1) ∧
        (∀ v u y, y ∉ except v u → ∀ w, localPair 1 δ (g v (entry75JinMaskedPure Ds Bs labs φs idx p Q poles y w))
          (MvPolynomial.eval (pt v) (MvPolynomial.map (g v) (approx (shift v y) w)))) ∧
        ∀ J : ℕ,
        let deleted := Fintype.card (JetIndex d J) * (Fintype.card G / ⌊R⌋₊^40)
        (∀ v u, Fintype.card (JetIndex d J) * (except v u).card ≤ deleted) ∧
        (deleted:ℝ) * R^31 ≤ Fintype.card (JetIndex d J × G) := by
  filter_upwards [entry75JinAtomicDeletedTorsion idx 0] with m h
  intro k hk N R G _ W U K V _ _ _ Ds Bs _ labs φs p Q poles β g₂ ix cut L _ g pt compatible pure approx δ rows
  choose r hr ok using rows
  refine ⟨r,hr,?_⟩
  intro c b shift
  obtain ⟨except,keep,size⟩ := h k hk (U:=U) Multiplicative.toAdd shift (labs false)
    (labs true) Q poles (fun _ _ _ _ => ∅) (by simp)
  refine ⟨except,?_,?_,size⟩
  · intro v u y hy
    have hkrow := keep v u y hy
    refine ⟨hkrow.1,hkrow.2.1,?_,?_⟩
    · rw [entry75JinMaskedPure,if_pos hkrow.1]
      <;> rfl
    · intro w
      exact (ok v (c v) (b v) y hkrow.1 hkrow.2.1 w).1
  intro v u y hy w
  have hkeep := keep v u y hy
  rw [entry75JinMaskedPure,if_pos hkeep.1]
  exact ok v (c v) (b v) y hkeep.1 hkeep.2.1 w
#print axioms n17UniformRows
end Q484.HeightGrid
