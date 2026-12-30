# Q484 · SIL-01 SilvermanComparison audit

## Complete fields of `SilvermanComparison`

For every finite type `J`, closed immersion `g : A.variety.left ⟶ space J K`, and compatibility `g ≫ projection J K = A.variety.hom`, it requires witnesses `H W h` over all finite extensions `F/K`, constants `C₁ C₂ : ℝ`, and:

1. `0 ≤ C₁` and `0 ≤ C₂`.

2. `∀ y, 0 ≤ H F y`.

3. Chart identity `H F y = affineHeight (pivotRatios g a y hy)`.

4. `|W F y - (H F y + H F (-y))| ≤ C₁`.

5. `|h F y - W F y| ≤ C₂`.

## Construction theorem

`s​​ilvermanHeight_of_comparison` consumes the comparison witness and returns `SilvermanHeight`. It combines the two comparison constants as `C₁ + C₂`, proves nonnegativity by scaling, and transfers the chart bound.
