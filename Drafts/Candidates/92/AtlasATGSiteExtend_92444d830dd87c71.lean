import Q484.Spectral.TargetKirszbraun

namespace Q484.Spectral

theorem atlasATGSiteExtend : ∀ (T U : ImageTarget) (e : T.Y → U.Y),
    U.kirszbraun → (∀ u v, U.dist (e u) (e v) = T.dist u v) →
    ∀ (S : Set (ℝ × ℝ)) (I : Type) [Fintype I] (site : I → S) (y : I → T.Y),
    (∀ i j, T.dist (y i) (y j) ≤ cartesianLength (site i).val (site j).val) →
    ∃ q : S → U.Y, q ∘ site = e ∘ y ∧
      ∀ u v : S, U.dist (q u) (q v) ≤ cartesianLength u.val v.val := by
  intro T U e hk he S I _ site y hy
  obtain ⟨p, hp, hshort⟩ := hk I (fun i => (site i).val) (e ∘ y)
    (fun i j => (he (y i) (y j)).le.trans (hy i j))
  refine ⟨fun u => p u.val, ?_, fun u v => hshort u.val v.val⟩
  funext i
  exact congrFun hp i

end Q484.Spectral
