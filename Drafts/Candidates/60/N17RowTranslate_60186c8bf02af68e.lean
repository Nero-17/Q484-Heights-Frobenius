import Q484.HeightFull.RankArchShift
import Q484.JointCrystal.CurveBoxChartPoints

namespace Q484.HeightGrid
open Q484.JointCrystal

theorem n17RowTranslate : ∀ {I : Type} [LinearOrder I] [Fintype I] {d N : ℕ} [NeZero N]
    (idx : Fin d ≃ Q484.Crystal.Col I (Q484.Height.PairIndex I))
    (r : I → ZMod N × ZMod N) (c : Q484.Height.PairIndex I → ZMod N)
    (b : (I → ZMod N × ZMod N) → Q484.Height.PairIndex I → ZMod N)
    (y : Multiplicative (Fin d → ZMod N))
    (bad : Q484.JointCrystal.CurveBoxBlock I → ZMod N → Finset (Fin 2 → ZMod N)),
    let w := Q484.HeightGrid.rankArchShift idx r c (fun _ a _ => b a) y
    let s := y.toAdd (idx.symm .scalar)
    let delta : Q484.JointCrystal.CurveBoxBlock I → Fin 2 → ZMod N :=
      Sum.elim (fun i => ![s * (r i).1, s * (r i).2]) (fun _ => 0)
    w.toAdd (idx.symm .scalar) = s ∧
    (∀ j, Q484.JointCrystal.curveBoxPair idx j w.toAdd =
      Q484.JointCrystal.curveBoxPair idx j y.toAdd - delta j) ∧
    (Q484.JointCrystal.curveBoxChartKeep idx bad w.toAdd ↔
      ∀ j, Q484.JointCrystal.curveBoxPair idx j y.toAdd - delta j ∉ bad j s) := by
  intro I _ _ d N _ idx r c b y bad w s delta
  have hs := rankArchShift_split idx r c (fun _ a _ => b a) y
  have hscalar : w.toAdd (idx.symm .scalar) = s :=
    congrArg (fun t => t.1.1) hs
  have hp : ∀ j, curveBoxPair idx j w.toAdd =
      curveBoxPair idx j y.toAdd - delta j := by
    intro j
    funext a
    rcases j with i | (i | i)
    · fin_cases a
      · have h := congrArg (fun t => (t.1.2.1 i).1) hs
        change -w.toAdd (idx.symm (.log i 0)) =
          -y.toAdd (idx.symm (.log i 0)) + s * (r i).1 at h
        change w.toAdd (idx.symm (.log i 0)) =
          y.toAdd (idx.symm (.log i 0)) - s * (r i).1
        rw [← neg_inj, h]
        abel
      · have h := congrArg (fun t => (t.1.2.1 i).2) hs
        change -w.toAdd (idx.symm (.log i 1)) =
          -y.toAdd (idx.symm (.log i 1)) + s * (r i).2 at h
        change w.toAdd (idx.symm (.log i 1)) =
          y.toAdd (idx.symm (.log i 1)) - s * (r i).2
        rw [← neg_inj, h]
        abel
    · change w.toAdd (idx.symm (.moving a i)) = y.toAdd (idx.symm (.moving a i)) - 0
      rw [sub_zero]
      exact congrArg (fun t => t.2.2 a i) hs
    · change w.toAdd (idx.symm (.fixed a i)) = y.toAdd (idx.symm (.fixed a i)) - 0
      rw [sub_zero]
      exact congrArg (fun t => t.2.1 a i) hs
  refine ⟨hscalar, hp, ?_⟩
  unfold curveBoxChartKeep
  simp only [hp, hscalar]

end Q484.HeightGrid
