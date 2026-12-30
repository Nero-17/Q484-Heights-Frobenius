# Q484 · HeightSilvermanGeometric dependency map

`Q484.AddChange.HeightSilvermanGeometric.lean` defines `SilvermanGeometric A` and proves `SilvermanGeometric.symmetric : SilvermanGeometric A -> SymmetricHeight A`.

The witness is `(n,e,h,C)` with

- `h : A.pointsOver (AlgebraicClosure K) → ℝ`

1. `GeometricSymmetricHeight.symmetric` converts the normalized Silverman witness to `SymmetricHeight`.

2. `heightJointField σ τ` supplies a common number field `T`, embeddings `f : F →ₐ[K] T`, `g : G →ₐ[K] T`, and equality of images.

3. `HeightExtension.abscissaBaseChange` proves affine height invariance under field extension.

6. `Algebra.IsAlgebraic`/embedding injectivity discharges `y b = 1` from the pivot equation.

## GeometricAssembly interface

`Q484.Refs25.GeometricAssembly` exports

`GeometricSources.toSources (r : GeometricSources) : Sources`.

## External theorem/version obligations

- `HeightJointField.lean` must provide the exact common-field theorem used by `heightJointField`.

- `HeightExtension.lean` must expose `abscissaBaseChange` for `[Field] [NumberField] [Algebra K M]`.

- `HeightPivotChange.lean` must expose `pivotRatios_diag`, `pivotRatios_change`, and `pivotRatios_ne_zero` with matching chart hypotheses.

- `HeightGeometricSymmetric.lean` must retain the exact `GeometricSymmetricHeight` declaration and `GeometricSymmetricHeight.symmetric` proof.

- `Q484.Refs25.GeometricSources`, `TorsionClosed`, and `TorsionConcrete` are required by `GeometricAssembly.toSources`.

- Confirm all imported theorem names and namespaces match the frozen Q484 tree.
