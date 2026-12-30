import U27_Large

namespace Q484.Tensor

theorem u27NoLargeImpliesNoEqual :
    ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (b : ℂ) (m : ℕ) (z : ℤ),
      U27Large.NoLarge κ b m z → U26.NoEqual κ b m z := by
  intro κ _ _ b m z hlarge
  dsimp only [U26.NoEqual]
  intro N n B _ e he a lin S T _ hT U hU g M hg hi hb hidx ha s h
  have hrows : AddSubgroup.closure
      (Set.range fun j i => (a j (e.symm i) : ZMod N)) ≤ T := by
    apply AddSubgroup.closure_le.mpr
    rintro _ ⟨j, rfl⟩
    apply hT (a j)
    refine ⟨1, one_ne_zero, ?_⟩
    rw [one_smul]
    exact Submodule.subset_span (Set.mem_range_self j)
  exact hlarge e he a lin S T hT U hU g M hg hi
    (hb.trans (AddSubgroup.index_antitone (sup_le_sup_left hrows _))) hidx ha s h

end Q484.Tensor
