import JScaleTargetActual
import JScaleTargetLog
import U30_extract
import JATGPerimeterAndNetwork
import JActualSort51
import JTree1616Assembly
import U30_empty
import Lean
set_option autoImplicit false
set_option linter.unusedVariables false
theorem Joint0Frozen0 : (open Q484.Unnumbered20 in
open Q484.Spectral Q484.Tensor in
∀  {S : Type} [Fintype S]
    (p : S → ℝ × ℝ) (D : S → Type) [∀ i, Fintype (D i)] (V : (∀ i, D i) → ℂ)
    {M c : ℝ} (hc : 0 < c)
    (bound : ∀ T ∈ completeOrdinaryTargetsN6, ∀ y : S → T.Y,
      (∀ i j, T.dist (y i) (y j) ≤ cartesianLength (p i) (p j)) →
      T.cost S y D V ≤ M),
    ∀ T ∈ completeOrdinaryTargetsN6, ∀ y : S → T.Y,
      (∀ i j, T.dist (y i) (y j) ≤ cartesianLength (c • p i) (c • p j)) →
      T.cost S y D V ≤ c * M) := @Q484.Unnumbered20.completePositiveScaleActual1606
run_cmd do
  let env ← Lean.getEnv
  unless (env.getModuleIdx? `JScaleTargetActual).isSome && env.getModuleIdxFor? `Q484.Unnumbered20.completePositiveScaleActual1606 == env.getModuleIdx? `JScaleTargetActual do
    throwError "wrong declaration origin"
  let some (.thmInfo actual) := env.find? `Q484.Unnumbered20.completePositiveScaleActual1606 | throwError "wrong declaration kind"
  let some (.thmInfo expected) := env.find? `Joint0Frozen0 | throwError "missing contract"
  unless actual.type == expected.type do
    throwError "frozen declaration mismatch"
theorem Joint0Frozen1 : (open Q484.Unnumbered20 in
open Q484.Spectral Q484.Tensor in
∀  {S : Type} [Fintype S]
    (p : S → ℝ × ℝ) (D : S → Type) [∀ i, Fintype (D i)] (V : (∀ i, D i) → ℂ)
    {M : ℝ}
    (bound : ∀ T ∈ completeOrdinaryTargetsN6, ∀ y : S → T.Y,
      (∀ i j, T.dist (y i) (y j) ≤ cartesianLength (p i) (p j)) →
      T.cost S y D V ≤ M),
    ∀ T ∈ completeOrdinaryTargetsN6, ∀ a : ℝ, 0 < a → ∀ y : S → T.Y,
      (∀ i j, a * T.dist (y i) (y j) ≤ cartesianLength (p i) (p j)) →
      a * T.cost S y D V ≤ M) := @Q484.Unnumbered20.scaleTargetBound1606
run_cmd do
  let env ← Lean.getEnv
  unless (env.getModuleIdx? `JScaleTargetActual).isSome && env.getModuleIdxFor? `Q484.Unnumbered20.scaleTargetBound1606 == env.getModuleIdx? `JScaleTargetActual do
    throwError "wrong declaration origin"
  let some (.thmInfo actual) := env.find? `Q484.Unnumbered20.scaleTargetBound1606 | throwError "wrong declaration kind"
  let some (.thmInfo expected) := env.find? `Joint0Frozen1 | throwError "missing contract"
  unless actual.type == expected.type do
    throwError "frozen declaration mismatch"
set_option format.width 100000
#print axioms Q484.Unnumbered20.scaleTargetBound1606
#print axioms Q484.Unnumbered20.completePositiveScaleActual1606
set_option autoImplicit false
set_option linter.unusedVariables false
theorem Joint1Frozen0 : (open Q484.Unnumbered20 in
open Q484.Spectral Q484.Tensor Filter Topology in
∀  (T : ImageTarget) (ht : T ∈ completeOrdinaryTargetsN6)
    {a : ℝ} (ha : 0 < a),
scaleTarget1606 T a ∈ completeOrdinaryTargetsN6) := @Q484.Unnumbered20.scaleTargetComplete1606
run_cmd do
  let env ← Lean.getEnv
  unless (env.getModuleIdx? `JScaleTargetComplete).isSome && env.getModuleIdxFor? `Q484.Unnumbered20.scaleTargetComplete1606 == env.getModuleIdx? `JScaleTargetComplete do
    throwError "wrong declaration origin"
  let some (.thmInfo actual) := env.find? `Q484.Unnumbered20.scaleTargetComplete1606 | throwError "wrong declaration kind"
  let some (.thmInfo expected) := env.find? `Joint1Frozen0 | throwError "missing contract"
  unless actual.type == expected.type do
    throwError "frozen declaration mismatch"
theorem Joint1Frozen1 : (open Q484.Unnumbered20 in
open Q484.Spectral Q484.Tensor Filter Topology in
∀  (T : ImageTarget) (ht : T.ordinary) {a : ℝ} (ha : 0 < a),
    (scaleTarget1606 T a).ordinary) := @Q484.Unnumbered20.scaleTargetOrdinary1606
run_cmd do
  let env ← Lean.getEnv
  unless (env.getModuleIdx? `JScaleTargetComplete).isSome && env.getModuleIdxFor? `Q484.Unnumbered20.scaleTargetOrdinary1606 == env.getModuleIdx? `JScaleTargetComplete do
    throwError "wrong declaration origin"
  let some (.thmInfo actual) := env.find? `Q484.Unnumbered20.scaleTargetOrdinary1606 | throwError "wrong declaration kind"
  let some (.thmInfo expected) := env.find? `Joint1Frozen1 | throwError "missing contract"
  unless actual.type == expected.type do
    throwError "frozen declaration mismatch"
set_option format.width 100000
#print axioms Q484.Unnumbered20.scaleTargetOrdinary1606
#print axioms Q484.Unnumbered20.scaleTargetComplete1606
set_option autoImplicit false
set_option linter.unusedVariables false
theorem Joint2Frozen0 : (open Q484.Unnumbered20 in
open Q484.Spectral Q484.Tensor in
∀  {S : Type} [Fintype S]
    (p : S → ℝ × ℝ) (D : S → Type) [∀ i, Fintype (D i)] (V : (∀ i, D i) → ℂ)
    {M c : ℝ} (hc : 0 < c)
    (bound : ∀ T ∈ completeOrdinaryTargetsN6, ∀ a : ℝ, 0 < a → ∀ y : S → T.Y,
      (∀ i j, a * T.dist (y i) (y j) ≤ cartesianLength (p i) (p j)) →
      a * T.cost S y D V ≤ M),
    ∀ T ∈ completeOrdinaryTargetsN6, ∀ a : ℝ, 0 < a → ∀ y : S → T.Y,
      (∀ i j, a * T.dist (y i) (y j) ≤ cartesianLength (c • p i) (c • p j)) →
      a * T.cost S y D V ≤ c * M) := @Q484.Unnumbered20.completePositiveScale1606
run_cmd do
  let env ← Lean.getEnv
  unless (env.getModuleIdx? `JTree1606Scale).isSome && env.getModuleIdxFor? `Q484.Unnumbered20.completePositiveScale1606 == env.getModuleIdx? `JTree1606Scale do
    throwError "wrong declaration origin"
  let some (.thmInfo actual) := env.find? `Q484.Unnumbered20.completePositiveScale1606 | throwError "wrong declaration kind"
  let some (.thmInfo expected) := env.find? `Joint2Frozen0 | throwError "missing contract"
  unless actual.type == expected.type do
    throwError "frozen declaration mismatch"
set_option format.width 100000
#print axioms Q484.Unnumbered20.completePositiveScale1606
set_option autoImplicit false
set_option linter.unusedVariables false
theorem Joint3Frozen0 : (open Q484.Spectral in
∀  {T : ImageTarget} (ht : T.ordinary)
    {S : Type} [Fintype S] (y : S → T.Y) (D : S → Type) [∀ i, Fintype (D i)]
    (V : (∀ i, D i) → ℂ) {M : ℝ} (hM : 0 ≤ M),
    ordinaryLogCost T y D V ≤ (M : WithBot ℝ) ↔ T.cost S y D V ≤ M) := @Q484.Spectral.scaleTargetLogBound
run_cmd do
  let env ← Lean.getEnv
  unless (env.getModuleIdx? `JScaleTargetLog).isSome && env.getModuleIdxFor? `Q484.Spectral.scaleTargetLogBound == env.getModuleIdx? `JScaleTargetLog do
    throwError "wrong declaration origin"
  let some (.thmInfo actual) := env.find? `Q484.Spectral.scaleTargetLogBound | throwError "wrong declaration kind"
  let some (.thmInfo expected) := env.find? `Joint3Frozen0 | throwError "missing contract"
  unless actual.type == expected.type do
    throwError "frozen declaration mismatch"
set_option format.width 100000
#print axioms Q484.Spectral.scaleTargetLogBound
set_option autoImplicit false
set_option linter.unusedVariables false
theorem Joint4Frozen0 : (open Q484.Spectral in
open Q484.ExtensionsFull Q484.Unnumbered20 Q484.Tensor Q484.Perimeter Real in
open scoped Classical in
∀  (T : ImageTarget) (ht : T ∈ n6CompleteTargets)
    {S I : Type} [Fintype S] [Fintype I] (x : S → T.Y) (e : I → S)
    (D : I → Type) [∀ i, Fintype (D i)] (V : (∀ i, D i) → ℂ),
    ordinaryLogCost T x (incidenceBasis e D) (incidenceTensor e D V) =
      ordinaryLogCost T (x ∘ e) D V) := @Q484.Spectral.completeLogInsertion
run_cmd do
  let env ← Lean.getEnv
  unless (env.getModuleIdx? `JOrdinaryAppTarget).isSome && env.getModuleIdxFor? `Q484.Spectral.completeLogInsertion == env.getModuleIdx? `JOrdinaryAppTarget do
    throwError "wrong declaration origin"
  let some (.thmInfo actual) := env.find? `Q484.Spectral.completeLogInsertion | throwError "wrong declaration kind"
  let some (.thmInfo expected) := env.find? `Joint4Frozen0 | throwError "missing contract"
  unless actual.type == expected.type do
    throwError "frozen declaration mismatch"
theorem Joint4Frozen1 : (open Q484.Spectral in
open Q484.ExtensionsFull Q484.Unnumbered20 Q484.Tensor Q484.Perimeter Real in
open scoped Classical in
∀  (T : ImageTarget) (ht : T ∈ n6CompleteTargets)
    {S : Type} [Fintype S] (x : S → T.Y) (pos : ∃ i j, 0 < T.dist (x i) (x j)),
    ∃ (Q : OrdinarySystem S) (t : ℝ), 0 < t ∧
      (∀ (D : S → Type) [∀ i, Fintype (D i)] (V : (∀ i, D i) → ℂ),
        ordinaryLogCost T x D V =
          if V = 0 then ⊥ else ↑(t * (log (Q.value D V) / log 2))) ∧
      (∀ (J : Type) [Fintype J] (d : J → S → Type) [∀ j i, Fintype (d j i)]
        (V : ∀ j, (∀ i, d j i) → ℂ),
        Q.value (fun i => Σ j, d j i) (sigmaDirectTensor d V) = ∑ j, Q.value (d j) (V j)) ∧
      (∀ (D : S → Type) [∀ i, Fintype (D i)], Q.value D 0 = 0)) := @Q484.Spectral.completeOrdinarySpectrum
run_cmd do
  let env ← Lean.getEnv
  unless (env.getModuleIdx? `JOrdinaryAppTarget).isSome && env.getModuleIdxFor? `Q484.Spectral.completeOrdinarySpectrum == env.getModuleIdx? `JOrdinaryAppTarget do
    throwError "wrong declaration origin"
  let some (.thmInfo actual) := env.find? `Q484.Spectral.completeOrdinarySpectrum | throwError "wrong declaration kind"
  let some (.thmInfo expected) := env.find? `Joint4Frozen1 | throwError "missing contract"
  unless actual.type == expected.type do
    throwError "frozen declaration mismatch"
set_option format.width 100000
#print axioms Q484.Spectral.completeLogInsertion
#print axioms Q484.Spectral.completeOrdinarySpectrum
set_option autoImplicit false
set_option linter.unusedVariables false
theorem Joint5Frozen0 : (open Q484.Spectral in
open scoped Classical in
∀ {S J : Type} [Fintype S] [Fintype J] (d : J → S → Type) [∀ j i, Fintype (d j i)] (V : ∀ j, (∀ i, d j i) → ℂ) (P : OrdinarySystem S),
    P.value (fun i => Σ j, d j i) (sigmaDirectTensor d V) = ∑ j, P.value (d j) (V j)) := @Q484.Spectral.OrdinarySystem.sigmaAdd
run_cmd do
  let env ← Lean.getEnv
  unless (env.getModuleIdx? `JOrdinaryAppSigma).isSome && env.getModuleIdxFor? `Q484.Spectral.OrdinarySystem.sigmaAdd == env.getModuleIdx? `JOrdinaryAppSigma do
    throwError "wrong declaration origin"
  let some (.thmInfo actual) := env.find? `Q484.Spectral.OrdinarySystem.sigmaAdd | throwError "wrong declaration kind"
  let some (.thmInfo expected) := env.find? `Joint5Frozen0 | throwError "missing contract"
  unless actual.type == expected.type do
    throwError "frozen declaration mismatch"
theorem Joint5Frozen1 : (open Q484.Spectral in
open scoped Classical in
∀ {S J : Type} [Fintype S] [Fintype J] (d : J → S → Type) [∀ j i, Fintype (d j i)] (V : ∀ j, (∀ i, d j i) → ℂ) (j : J) (x : ∀ i, Σ k, d k i) (i : S)
    (hi : (x i).1 ≠ j),
paddedBlocks d V j x = 0) := @Q484.Spectral.paddedBlocks_support
run_cmd do
  let env ← Lean.getEnv
  unless (env.getModuleIdx? `JOrdinaryAppSigma).isSome && env.getModuleIdxFor? `Q484.Spectral.paddedBlocks_support == env.getModuleIdx? `JOrdinaryAppSigma do
    throwError "wrong declaration origin"
  let some (.thmInfo actual) := env.find? `Q484.Spectral.paddedBlocks_support | throwError "wrong declaration kind"
  let some (.thmInfo expected) := env.find? `Joint5Frozen1 | throwError "missing contract"
  unless actual.type == expected.type do
    throwError "frozen declaration mismatch"
theorem Joint5Frozen2 : (open Q484.Spectral in
open scoped Classical in
∀ {S J : Type} [Fintype S] [Fintype J] (d : J → S → Type) [∀ j i, Fintype (d j i)] (V : ∀ j, (∀ i, d j i) → ℂ) ,

    contractSites (fun i => paddingMatrix ℂ (repeatBlockTag d i)) (sigmaDirectTensor d V) =
      blockTensor (paddedBlocks d V)) := @Q484.Spectral.repeatBlockTag_eq
run_cmd do
  let env ← Lean.getEnv
  unless (env.getModuleIdx? `JOrdinaryAppSigma).isSome && env.getModuleIdxFor? `Q484.Spectral.repeatBlockTag_eq == env.getModuleIdx? `JOrdinaryAppSigma do
    throwError "wrong declaration origin"
  let some (.thmInfo actual) := env.find? `Q484.Spectral.repeatBlockTag_eq | throwError "wrong declaration kind"
  let some (.thmInfo expected) := env.find? `Joint5Frozen2 | throwError "missing contract"
  unless actual.type == expected.type do
    throwError "frozen declaration mismatch"
set_option format.width 100000
#print axioms Q484.Spectral.paddedBlocks_support
#print axioms Q484.Spectral.repeatBlockTag_eq
#print axioms Q484.Spectral.OrdinarySystem.sigmaAdd
set_option autoImplicit false
set_option linter.unusedVariables false
theorem Joint6Frozen0 : (open Q484.Spectral in
open scoped Classical in
open Q484.ExtensionsFull Q484.Unnumbered20 Q484.Tensor Q484.Perimeter in
∀ (T : ImageTarget) (ht : T ∈ completeOrdinaryTargetsN6)
    {S I : Type} [Fintype S] [Fintype I] (x : S → T.Y) (e : I → S)
    (D : I → Type) [∀ i, Fintype (D i)] (V : (∀ i, D i) → ℂ),
    T.cost S x (incidenceBasis e D) (incidenceTensor e D V) = T.cost I (x ∘ e) D V) := @Q484.Spectral.completeOrdinaryInsertion
run_cmd do
  let env ← Lean.getEnv
  unless (env.getModuleIdx? `JOrdinaryAppInsert).isSome && env.getModuleIdxFor? `Q484.Spectral.completeOrdinaryInsertion == env.getModuleIdx? `JOrdinaryAppInsert do
    throwError "wrong declaration origin"
  let some (.thmInfo actual) := env.find? `Q484.Spectral.completeOrdinaryInsertion | throwError "wrong declaration kind"
  let some (.thmInfo expected) := env.find? `Joint6Frozen0 | throwError "missing contract"
  unless actual.type == expected.type do
    throwError "frozen declaration mismatch"
theorem Joint6Frozen1 : (open Q484.Spectral in
open scoped Classical in
∀ (T : ImageTarget) (hn : T.ordinary) [Nonempty T.Y]
    {S I : Type} [Fintype S] [Fintype I] (x : S → T.Y) (e : I → S)
    (D : I → Type) [∀ i, Fintype (D i)] (V : (∀ i, D i) → ℂ),
    T.cost S x (incidenceBasis e D) (incidenceTensor e D V) = T.cost I (x ∘ e) D V) := @Q484.Spectral.ordinaryInsertion
run_cmd do
  let env ← Lean.getEnv
  unless (env.getModuleIdx? `JOrdinaryAppInsert).isSome && env.getModuleIdxFor? `Q484.Spectral.ordinaryInsertion == env.getModuleIdx? `JOrdinaryAppInsert do
    throwError "wrong declaration origin"
  let some (.thmInfo actual) := env.find? `Q484.Spectral.ordinaryInsertion | throwError "wrong declaration kind"
  let some (.thmInfo expected) := env.find? `Joint6Frozen1 | throwError "missing contract"
  unless actual.type == expected.type do
    throwError "frozen declaration mismatch"
set_option format.width 100000
#print axioms Q484.Spectral.ordinaryInsertion
#print axioms Q484.Spectral.completeOrdinaryInsertion
set_option autoImplicit false
set_option linter.unusedVariables false
theorem Joint7Frozen0 : (open Q484.Spectral in
open Matrix in
open scoped Classical in
∀ {S : Type} [Fintype S] (P : OrdinarySystem S)
    (d e : S → Type) [∀ i, Fintype (d i)] [∀ i, Fintype (e i)]
    [∀ i, DecidableEq (e i)] (u : ∀ i, d i ↪ e i) (V : (∀ i, d i) → ℂ),
    P.value e (contractSites (fun i => paddingMatrix ℂ (u i)) V) = P.value d V) := @Q484.Spectral.OrdinarySystem.padValue
run_cmd do
  let env ← Lean.getEnv
  unless (env.getModuleIdx? `JOrdinaryAppPad).isSome && env.getModuleIdxFor? `Q484.Spectral.OrdinarySystem.padValue == env.getModuleIdx? `JOrdinaryAppPad do
    throwError "wrong declaration origin"
  let some (.thmInfo actual) := env.find? `Q484.Spectral.OrdinarySystem.padValue | throwError "wrong declaration kind"
  let some (.thmInfo expected) := env.find? `Joint7Frozen0 | throwError "missing contract"
  unless actual.type == expected.type do
    throwError "frozen declaration mismatch"
theorem Joint7Frozen1 : (open Q484.Spectral in
open Matrix in
open scoped Classical in
∀ {S J : Type} [Fintype S] [Fintype J] (d : J → S → Type) [∀ j i, Fintype (d j i)] (V : ∀ j, (∀ i, d j i) → ℂ) (P : OrdinarySystem S),
    P.value (fun i => J × (Σ k, d k i)) (blockTensor (paddedBlocks d V)) =
      ∑ j, P.value (d j) (V j)) := @Q484.Spectral.paddedBlockValue
run_cmd do
  let env ← Lean.getEnv
  unless (env.getModuleIdx? `JOrdinaryAppPad).isSome && env.getModuleIdxFor? `Q484.Spectral.paddedBlockValue == env.getModuleIdx? `JOrdinaryAppPad do
    throwError "wrong declaration origin"
  let some (.thmInfo actual) := env.find? `Q484.Spectral.paddedBlockValue | throwError "wrong declaration kind"
  let some (.thmInfo expected) := env.find? `Joint7Frozen1 | throwError "missing contract"
  unless actual.type == expected.type do
    throwError "frozen declaration mismatch"
theorem Joint7Frozen2 : (open Q484.Spectral in
open Matrix in
open scoped Classical in
∀ {S J : Type} [Fintype S] [Fintype J] (d : J → S → Type) [∀ j i, Fintype (d j i)] (V : ∀ j, (∀ i, d j i) → ℂ) [IsEmpty J],
    sigmaDirectTensor d V = 0) := @Q484.Spectral.sigmaDirectTensor_empty
run_cmd do
  let env ← Lean.getEnv
  unless (env.getModuleIdx? `JOrdinaryAppPad).isSome && env.getModuleIdxFor? `Q484.Spectral.sigmaDirectTensor_empty == env.getModuleIdx? `JOrdinaryAppPad do
    throwError "wrong declaration origin"
  let some (.thmInfo actual) := env.find? `Q484.Spectral.sigmaDirectTensor_empty | throwError "wrong declaration kind"
  let some (.thmInfo expected) := env.find? `Joint7Frozen2 | throwError "missing contract"
  unless actual.type == expected.type do
    throwError "frozen declaration mismatch"
theorem Joint7Frozen3 : (open Q484.Spectral in
open Matrix in
open scoped Classical in
∀ {S J : Type} [Fintype S] [Fintype J] (d : J → S → Type) [∀ j i, Fintype (d j i)] (V : ∀ j, (∀ i, d j i) → ℂ) [IsEmpty J] (P : OrdinarySystem S),
    P.value (fun i => Σ j, d j i) (sigmaDirectTensor d V) = 0) := @Q484.Spectral.sigmaDirectTensor_empty_value
run_cmd do
  let env ← Lean.getEnv
  unless (env.getModuleIdx? `JOrdinaryAppPad).isSome && env.getModuleIdxFor? `Q484.Spectral.sigmaDirectTensor_empty_value == env.getModuleIdx? `JOrdinaryAppPad do
    throwError "wrong declaration origin"
  let some (.thmInfo actual) := env.find? `Q484.Spectral.sigmaDirectTensor_empty_value | throwError "wrong declaration kind"
  let some (.thmInfo expected) := env.find? `Joint7Frozen3 | throwError "missing contract"
  unless actual.type == expected.type do
    throwError "frozen declaration mismatch"
set_option format.width 100000
#print axioms Q484.Spectral.OrdinarySystem.padValue
#print axioms Q484.Spectral.sigmaDirectTensor_empty
#print axioms Q484.Spectral.sigmaDirectTensor_empty_value
#print axioms Q484.Spectral.paddedBlockValue
set_option autoImplicit false
set_option linter.unusedVariables false
theorem Joint8Frozen0 : (open Q484.Perimeter in
open Q484.Perimeter.Digits1513 in
∀  (d : ℕ),
    ∃ F : Finset ℕ, F ⊆ Finset.Icc 1 ((2*d)^d) ∧
      d^d ≤ (1 + d * (d-1)^2) * F.card ∧ ThreeAPFree (F : Set ℕ) ∧
      TriangleMatching (4*(2*d)^d) (2*(2*d)^d*F.card)) := @Q484.Perimeter.Digits1513.u30_extract
run_cmd do
  let env ← Lean.getEnv
  unless (env.getModuleIdx? `U30_extract).isSome && env.getModuleIdxFor? `Q484.Perimeter.Digits1513.u30_extract == env.getModuleIdx? `U30_extract do
    throwError "wrong declaration origin"
  let some (.thmInfo actual) := env.find? `Q484.Perimeter.Digits1513.u30_extract | throwError "wrong declaration kind"
  let some (.thmInfo expected) := env.find? `Joint8Frozen0 | throwError "missing contract"
  unless actual.type == expected.type do
    throwError "frozen declaration mismatch"
theorem Joint8Frozen1 : (open Q484.Perimeter in
open Q484.Perimeter.Digits1513 in
∀  {N : ℕ} {F : Finset ℕ}
    (hF : F ⊆ Finset.Icc 1 N) (hf : ThreeAPFree (F : Set ℕ)),
    TriangleMatching (4 * N) (2 * N * F.card)) := @Q484.Perimeter.Digits1513.u30_matching_positive_differences
run_cmd do
  let env ← Lean.getEnv
  unless (env.getModuleIdx? `U30_extract).isSome && env.getModuleIdxFor? `Q484.Perimeter.Digits1513.u30_matching_positive_differences == env.getModuleIdx? `U30_extract do
    throwError "wrong declaration origin"
  let some (.thmInfo actual) := env.find? `Q484.Perimeter.Digits1513.u30_matching_positive_differences | throwError "wrong declaration kind"
  let some (.thmInfo expected) := env.find? `Joint8Frozen1 | throwError "missing contract"
  unless actual.type == expected.type do
    throwError "frozen declaration mismatch"
set_option format.width 100000
#print axioms Q484.Perimeter.Digits1513.u30_matching_positive_differences
#print axioms Q484.Perimeter.Digits1513.u30_extract
set_option autoImplicit false
set_option linter.unusedVariables false
theorem Joint9Frozen0 : (open Q484.Perimeter in
open Q484.Perimeter.Digits1513 in
open scoped Classical in
∀  (d : ℕ),
    ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 ((2*d)^d) ∧
      d^d ≤ (1 + d * (d-1)^2) * S.card ∧ ThreeAPFree (S : Set ℕ)) := @Q484.Perimeter.Digits1513.u30_shifted_layer_free
run_cmd do
  let env ← Lean.getEnv
  unless (env.getModuleIdx? `U30_carry).isSome && env.getModuleIdxFor? `Q484.Perimeter.Digits1513.u30_shifted_layer_free == env.getModuleIdx? `U30_carry do
    throwError "wrong declaration origin"
  let some (.thmInfo actual) := env.find? `Q484.Perimeter.Digits1513.u30_shifted_layer_free | throwError "wrong declaration kind"
  let some (.thmInfo expected) := env.find? `Joint9Frozen0 | throwError "missing contract"
  unless actual.type == expected.type do
    throwError "frozen declaration mismatch"
set_option format.width 100000
#print axioms Q484.Perimeter.Digits1513.u30_shifted_layer_free
set_option autoImplicit false
set_option linter.unusedVariables false
theorem Joint10Frozen0 : (open Q484.Perimeter in
open Q484.Perimeter.Digits1513 in
open scoped Classical in
∀  (d : ℕ),
    let layers := Finset.range (1 + d * (d-1)^2)
    let fiber := fun k : ℕ => Finset.univ.filter (fun x : Fin d → Fin d => energy x = k)
    ∃ k ∈ layers, (∀ j ∈ layers, (fiber j).card ≤ (fiber k).card) ∧
      d^d ≤ (1 + d * (d-1)^2) * (fiber k).card ∧
      Set.InjOn (fun x : Fin d → Fin d => encode x + 1) (fiber k : Set (Fin d → Fin d)) ∧
      ∀ x ∈ fiber k, 1 ≤ encode x + 1 ∧ encode x + 1 ≤ (2*d)^d) := @Q484.Perimeter.Digits1513.u30_largest_layer
run_cmd do
  let env ← Lean.getEnv
  unless (env.getModuleIdx? `U30_digits).isSome && env.getModuleIdxFor? `Q484.Perimeter.Digits1513.u30_largest_layer == env.getModuleIdx? `U30_digits do
    throwError "wrong declaration origin"
  let some (.thmInfo actual) := env.find? `Q484.Perimeter.Digits1513.u30_largest_layer | throwError "wrong declaration kind"
  let some (.thmInfo expected) := env.find? `Joint10Frozen0 | throwError "missing contract"
  unless actual.type == expected.type do
    throwError "frozen declaration mismatch"
set_option format.width 100000
#print axioms Q484.Perimeter.Digits1513.u30_largest_layer
set_option autoImplicit false
set_option linter.unusedVariables false
theorem Joint11Frozen0 : (open Q484.Perimeter in
open Q484.Perimeter.Digits1513 in
∀  (d n : ℕ) (x : Fin n → ℕ) (hx : ∀ i, x i < d),
    code d n x < (2*d)^n) := @Q484.Perimeter.Digits1513.code_lt
run_cmd do
  let env ← Lean.getEnv
  unless (env.getModuleIdx? `JATGAppDigits).isSome && env.getModuleIdxFor? `Q484.Perimeter.Digits1513.code_lt == env.getModuleIdx? `JATGAppDigits do
    throwError "wrong declaration origin"
  let some (.thmInfo actual) := env.find? `Q484.Perimeter.Digits1513.code_lt | throwError "wrong declaration kind"
  let some (.thmInfo expected) := env.find? `Joint11Frozen0 | throwError "missing contract"
  unless actual.type == expected.type do
    throwError "frozen declaration mismatch"
theorem Joint11Frozen1 : (open Q484.Perimeter in
open Q484.Perimeter.Digits1513 in
∀  (d : ℕ),
    ∃ m : ℕ, TriangleMatching (4 * (2*d)^d) (2 * (2*d)^d * m) ∧
      d^d ≤ (1 + d * (d-1)^2) * m) := @Q484.Perimeter.Digits1513.layerMatching
run_cmd do
  let env ← Lean.getEnv
  unless (env.getModuleIdx? `JATGAppDigits).isSome && env.getModuleIdxFor? `Q484.Perimeter.Digits1513.layerMatching == env.getModuleIdx? `JATGAppDigits do
    throwError "wrong declaration origin"
  let some (.thmInfo actual) := env.find? `Q484.Perimeter.Digits1513.layerMatching | throwError "wrong declaration kind"
  let some (.thmInfo expected) := env.find? `Joint11Frozen1 | throwError "missing contract"
  unless actual.type == expected.type do
    throwError "frozen declaration mismatch"
theorem Joint11Frozen2 : (open Q484.Perimeter in
open Q484.Perimeter.Digits1513 in
∀  {𝕜 : Type} [Field 𝕜] [CharZero 𝕜]
    {Δ : Set (ℝ × ℝ) → ℝ} (G : Scalar.WholePlane 𝕜 Δ) (diag : G.diagonals)
    {a b x : ℝ × ℝ} (hab : a ≠ b) (hax : a ≠ x) (hbx : b ≠ x)
    (hp : 0 < Δ {a,b,x}) (d : ℕ) (hd : 0 < d),
    ∃ m : ℕ, 0 < m ∧ d^d ≤ (1 + d * (d-1)^2) * m ∧
      Real.log (↑(2 * (2*d)^d * m : ℕ)) * Δ {a,b,x} ≤
        Real.log (↑(4 * (2*d)^d : ℕ)) * (Δ {a,b} + Δ {a,x} + Δ {b,x})) := @Q484.Perimeter.Digits1513.layerPrice
run_cmd do
  let env ← Lean.getEnv
  unless (env.getModuleIdx? `JATGAppDigits).isSome && env.getModuleIdxFor? `Q484.Perimeter.Digits1513.layerPrice == env.getModuleIdx? `JATGAppDigits do
    throwError "wrong declaration origin"
  let some (.thmInfo actual) := env.find? `Q484.Perimeter.Digits1513.layerPrice | throwError "wrong declaration kind"
  let some (.thmInfo expected) := env.find? `Joint11Frozen2 | throwError "missing contract"
  unless actual.type == expected.type do
    throwError "frozen declaration mismatch"
theorem Joint11Frozen3 : (open Q484.Perimeter in
open Q484.Perimeter.Digits1513 in
∀  (d n : ℕ) (x y z : Fin n → ℕ)
    (hx : ∀ i, x i < d) (hy : ∀ i, y i < d) (hz : ∀ i, z i < d)
    (he : code d n x + code d n z = code d n y + code d n y),
    ∀ i, x i + z i = y i + y i) := @Q484.Perimeter.Digits1513.noCarry
run_cmd do
  let env ← Lean.getEnv
  unless (env.getModuleIdx? `JATGAppDigits).isSome && env.getModuleIdxFor? `Q484.Perimeter.Digits1513.noCarry == env.getModuleIdx? `JATGAppDigits do
    throwError "wrong declaration origin"
  let some (.thmInfo actual) := env.find? `Q484.Perimeter.Digits1513.noCarry | throwError "wrong declaration kind"
  let some (.thmInfo expected) := env.find? `Joint11Frozen3 | throwError "missing contract"
  unless actual.type == expected.type do
    throwError "frozen declaration mismatch"
theorem Joint11Frozen4 : (open Q484.Perimeter in
open Q484.Perimeter.Digits1513 in
∀  {d : ℕ} (x y z : Fin d → Fin d)
    (hxy : energy x = energy y) (hzy : energy z = energy y)
    (he : encode x + encode z = encode y + encode y),
x = y) := @Q484.Perimeter.Digits1513.strictLayer
run_cmd do
  let env ← Lean.getEnv
  unless (env.getModuleIdx? `JATGAppDigits).isSome && env.getModuleIdxFor? `Q484.Perimeter.Digits1513.strictLayer == env.getModuleIdx? `JATGAppDigits do
    throwError "wrong declaration origin"
  let some (.thmInfo actual) := env.find? `Q484.Perimeter.Digits1513.strictLayer | throwError "wrong declaration kind"
  let some (.thmInfo expected) := env.find? `Joint11Frozen4 | throwError "missing contract"
  unless actual.type == expected.type do
    throwError "frozen declaration mismatch"
set_option format.width 100000
#print axioms Q484.Perimeter.Digits1513.code_lt
#print axioms Q484.Perimeter.Digits1513.noCarry
#print axioms Q484.Perimeter.Digits1513.strictLayer
#print axioms Q484.Perimeter.Digits1513.layerMatching
#print axioms Q484.Perimeter.Digits1513.layerPrice
set_option autoImplicit false
set_option linter.unusedVariables false
theorem Joint12Frozen0 : (open Q484.Perimeter in
open Q484.Spectral Q484.Tensor in
open scoped Classical in
∀  {𝕜 X : Type} [Field 𝕜] [CharZero 𝕜] [MetricSpace X]
    (f : ℝ × ℝ → X) (iso : ∀ a b, dist (f a) (f b) = cartesianLength a b)
    (price : Set X → ℝ)
    (cost : ∀ (S : Type) [Fintype S] (p : S → X) (D : S → Type)
      [∀ i, Fintype (D i)], ((∀ i, D i) → 𝕜) → ℝ)
    (full : ∀ (S : Type) [Fintype S] [Nonempty S] (p : S → X), Function.Injective p →
      cost S p (fun i => i ∈ (Set.univ : Set S) → Fin 2)
        (Scalar.fullDiagonal Set.univ (Fin 2)) = price (Set.range p))
    (insertTrivial : ∀ (S : Type) [Fintype S] (p : S → X), Function.Injective p →
      ∀ I : Set S, I.Nonempty → cost S p (fun i => i ∈ I → Fin 2)
        (Scalar.fullDiagonal I (Fin 2)) =
        cost I (fun i : I => p i.val) (fun i => i ∈ (Set.univ : Set I) → Fin 2)
          (Scalar.fullDiagonal Set.univ (Fin 2)))
    (wire : ∀ a b : X, a ≠ b →
      cost (Fin 2) ![a,b] (fun i => i ∈ (Set.univ : Set (Fin 2)) → Fin 2)
        (Scalar.fullDiagonal Set.univ (Fin 2)) = dist a b)
    (collapse : ∀ (S : Type) [Fintype S] [Subsingleton S] (p : S → X)
      (D : S → Type) [∀ i, Fintype (D i)] (V : (∀ i, D i) → 𝕜), V ≠ 0 → cost S p D V = 0)
    (systems : ∀ (S : Type) [Fintype S] (p : S → X), Function.Injective p →
      (∃ i j, 0 < dist (p i) (p j)) →
      0 < price (Set.range p) ∧ ∃ Q : Scalar.OrdinarySystem 𝕜 S,
        ∀ (D : S → Type) [∀ i, Fintype (D i)] (V : (∀ i, D i) → 𝕜), V ≠ 0 →
          cost S p D V = price (Set.range p) * (Real.log (Q.value D V) / Real.log 2)),
    (∀ V : Set (ℝ × ℝ), V.Finite → V.Nonempty →
      ∃! l, FanPerimeter1513 V l ∧ price (f '' V) = l / 2) ∧
    (∀ (S : Type) [Fintype S] [DecidableEq S] (p : S → ℝ × ℝ)
    (hp : Function.Injective p) (J : Type) [Fintype J] (I : J → Set S)
    (D : J → Type) [∀ j, Fintype (D j)] [∀ j, Nonempty (D j)],
    (∑ j, cost S (f ∘ p) (fun i => i ∈ I j → D j) (Scalar.fullDiagonal (I j) (D j))) =
      ∑ j, δ (p '' I j) * (Real.log (Fintype.card (D j)) / Real.log 2))) := @Q484.Perimeter.atgPerimeterAndNetwork
run_cmd do
  let env ← Lean.getEnv
  unless (env.getModuleIdx? `JATGPerimeterAndNetwork).isSome && env.getModuleIdxFor? `Q484.Perimeter.atgPerimeterAndNetwork == env.getModuleIdx? `JATGPerimeterAndNetwork do
    throwError "wrong declaration origin"
  let some (.thmInfo actual) := env.find? `Q484.Perimeter.atgPerimeterAndNetwork | throwError "wrong declaration kind"
  let some (.thmInfo expected) := env.find? `Joint12Frozen0 | throwError "missing contract"
  unless actual.type == expected.type do
    throwError "frozen declaration mismatch"
set_option format.width 100000
#print axioms Q484.Perimeter.atgPerimeterAndNetwork
set_option autoImplicit false
set_option linter.unusedVariables false
theorem Joint13Frozen0 : (open Q484.Perimeter in
open Q484.Tensor Q484.Spectral in
∀  {s t : Set (ℝ × ℝ)} (h : Expansion s t),
    (∃ l, FanPerimeter1513 s l) → ∃ l, FanPerimeter1513 t l) := @Q484.Perimeter.Expansion.fanLength1513
run_cmd do
  let env ← Lean.getEnv
  unless (env.getModuleIdx? `JATGAppFan).isSome && env.getModuleIdxFor? `Q484.Perimeter.Expansion.fanLength1513 == env.getModuleIdx? `JATGAppFan do
    throwError "wrong declaration origin"
  let some (.thmInfo actual) := env.find? `Q484.Perimeter.Expansion.fanLength1513 | throwError "wrong declaration kind"
  let some (.thmInfo expected) := env.find? `Joint13Frozen0 | throwError "missing contract"
  unless actual.type == expected.type do
    throwError "frozen declaration mismatch"
theorem Joint13Frozen1 : (open Q484.Perimeter in
open Q484.Tensor Q484.Spectral in
∀  {s : Set (ℝ × ℝ)} {l : ℝ}
    (h : FanPerimeter1513 s l),
l = 2 * δ s) := @Q484.Perimeter.FanPerimeter1513.integral
run_cmd do
  let env ← Lean.getEnv
  unless (env.getModuleIdx? `JATGAppFan).isSome && env.getModuleIdxFor? `Q484.Perimeter.FanPerimeter1513.integral == env.getModuleIdx? `JATGAppFan do
    throwError "wrong declaration origin"
  let some (.thmInfo actual) := env.find? `Q484.Perimeter.FanPerimeter1513.integral | throwError "wrong declaration kind"
  let some (.thmInfo expected) := env.find? `Joint13Frozen1 | throwError "missing contract"
  unless actual.type == expected.type do
    throwError "frozen declaration mismatch"
theorem Joint13Frozen2 : (open Q484.Perimeter in
open Q484.Tensor Q484.Spectral in
∀  {X : Type} (price : Set X → ℝ) (f : ℝ × ℝ → X)
    (hper : ∀ V : Set (ℝ × ℝ), V.Finite → V.Nonempty → price (f '' V) = δ V)
    (V : Set (ℝ × ℝ)) (hv : V.Finite) (hn : V.Nonempty),
    ∃! l, FanPerimeter1513 V l ∧ price (f '' V) = l / 2) := @Q484.Perimeter.fanPrice1513
run_cmd do
  let env ← Lean.getEnv
  unless (env.getModuleIdx? `JATGAppFan).isSome && env.getModuleIdxFor? `Q484.Perimeter.fanPrice1513 == env.getModuleIdx? `JATGAppFan do
    throwError "wrong declaration origin"
  let some (.thmInfo actual) := env.find? `Q484.Perimeter.fanPrice1513 | throwError "wrong declaration kind"
  let some (.thmInfo expected) := env.find? `Joint13Frozen2 | throwError "missing contract"
  unless actual.type == expected.type do
    throwError "frozen declaration mismatch"
set_option format.width 100000
#print axioms Q484.Perimeter.FanPerimeter1513.integral
#print axioms Q484.Perimeter.Expansion.fanLength1513
#print axioms Q484.Perimeter.fanPrice1513
set_option autoImplicit false
set_option linter.unusedVariables false
theorem Joint14Frozen0 : (open Q484.Perimeter in
open Q484.Spectral Q484.Tensor in
open scoped Classical in
∀  {𝕜 X : Type} [Field 𝕜] [CharZero 𝕜] [MetricSpace X]
    (f : ℝ × ℝ → X) (iso : ∀ a b, dist (f a) (f b) = cartesianLength a b)
    (price : Set X → ℝ)
    (cost : ∀ (S : Type) [Fintype S] (p : S → X) (D : S → Type)
      [∀ i, Fintype (D i)], ((∀ i, D i) → 𝕜) → ℝ)
    (full : ∀ (S : Type) [Fintype S] [Nonempty S] (p : S → X), Function.Injective p →
      cost S p (fun i => i ∈ (Set.univ : Set S) → Fin 2)
        (Scalar.fullDiagonal Set.univ (Fin 2)) = price (Set.range p))
    (insertTrivial : ∀ (S : Type) [Fintype S] (p : S → X), Function.Injective p →
      ∀ I : Set S, I.Nonempty → cost S p (fun i => i ∈ I → Fin 2)
        (Scalar.fullDiagonal I (Fin 2)) =
        cost I (fun i : I => p i.val) (fun i => i ∈ (Set.univ : Set I) → Fin 2)
          (Scalar.fullDiagonal Set.univ (Fin 2)))
    (wire : ∀ a b : X, a ≠ b →
      cost (Fin 2) ![a,b] (fun i => i ∈ (Set.univ : Set (Fin 2)) → Fin 2)
        (Scalar.fullDiagonal Set.univ (Fin 2)) = dist a b)
    (collapse : ∀ (S : Type) [Fintype S] [Subsingleton S] (p : S → X)
      (D : S → Type) [∀ i, Fintype (D i)] (V : (∀ i, D i) → 𝕜), V ≠ 0 → cost S p D V = 0)
    (systems : ∀ (S : Type) [Fintype S] (p : S → X), Function.Injective p →
      (∃ i j, 0 < dist (p i) (p j)) →
      0 < price (Set.range p) ∧ ∃ Q : Scalar.OrdinarySystem 𝕜 S,
        ∀ (D : S → Type) [∀ i, Fintype (D i)] (V : (∀ i, D i) → 𝕜), V ≠ 0 →
          cost S p D V = price (Set.range p) * (Real.log (Q.value D V) / Real.log 2)) 
    (S : Type) [Fintype S] [DecidableEq S] (p : S → ℝ × ℝ)
    (hp : Function.Injective p) (J : Type) [Fintype J] (I : J → Set S)
    (D : J → Type) [∀ j, Fintype (D j)] [∀ j, Nonempty (D j)],
    (∑ j, cost S (f ∘ p) (fun i => i ∈ I j → D j) (Scalar.fullDiagonal (I j) (D j))) =
      ∑ j, δ (p '' I j) * (Real.log (Fintype.card (D j)) / Real.log 2)) := @Q484.Perimeter.atgAllSupports1513
run_cmd do
  let env ← Lean.getEnv
  unless (env.getModuleIdx? `JATGAppAllSupports).isSome && env.getModuleIdxFor? `Q484.Perimeter.atgAllSupports1513 == env.getModuleIdx? `JATGAppAllSupports do
    throwError "wrong declaration origin"
  let some (.thmInfo actual) := env.find? `Q484.Perimeter.atgAllSupports1513 | throwError "wrong declaration kind"
  let some (.thmInfo expected) := env.find? `Joint14Frozen0 | throwError "missing contract"
  unless actual.type == expected.type do
    throwError "frozen declaration mismatch"
set_option format.width 100000
#print axioms Q484.Perimeter.atgAllSupports1513
set_option autoImplicit false
set_option linter.unusedVariables false
theorem Joint15Frozen0 : (open Q484.Perimeter in
open Q484.Tensor Q484.Spectral in
open scoped Classical in
∀  {𝕜 : Type} [Field 𝕜] [CharZero 𝕜]
    {Δ : Set (ℝ × ℝ) → ℝ} (R : Raw 𝕜 Δ)
    (pair : ∀ a b, Δ {a,b} = cartesianLength a b)
    {S : Type} [Fintype S] (p : S → ℝ × ℝ) (hp : Function.Injective p)
    (i j : S),
cartesianLength (p i) (p j) ≤ Δ (Set.range p)) := @Q484.Perimeter.Raw.diameter1509
run_cmd do
  let env ← Lean.getEnv
  unless (env.getModuleIdx? `JATGAppHull).isSome && env.getModuleIdxFor? `Q484.Perimeter.Raw.diameter1509 == env.getModuleIdx? `JATGAppHull do
    throwError "wrong declaration origin"
  let some (.thmInfo actual) := env.find? `Q484.Perimeter.Raw.diameter1509 | throwError "wrong declaration kind"
  let some (.thmInfo expected) := env.find? `Joint15Frozen0 | throwError "missing contract"
  unless actual.type == expected.type do
    throwError "frozen declaration mismatch"
theorem Joint15Frozen1 : (open Q484.Perimeter in
open Q484.Tensor Q484.Spectral in
open scoped Classical in
∀  {X : Type} (price : Set X → ℝ) (f : ℝ × ℝ → X)
    (hper : ∀ V : Set (ℝ × ℝ), V.Finite → V.Nonempty → price (f '' V) = δ V)
    (V : Set (ℝ × ℝ)) (hv : V.Finite),
emptyPrice1509 price (f '' V) = δ V) := @Q484.Perimeter.emptyPriceImage1509
run_cmd do
  let env ← Lean.getEnv
  unless (env.getModuleIdx? `JATGAppHull).isSome && env.getModuleIdxFor? `Q484.Perimeter.emptyPriceImage1509 == env.getModuleIdx? `JATGAppHull do
    throwError "wrong declaration origin"
  let some (.thmInfo actual) := env.find? `Q484.Perimeter.emptyPriceImage1509 | throwError "wrong declaration kind"
  let some (.thmInfo expected) := env.find? `Joint15Frozen1 | throwError "missing contract"
  unless actual.type == expected.type do
    throwError "frozen declaration mismatch"
theorem Joint15Frozen2 : (open Q484.Perimeter in
open Q484.Tensor Q484.Spectral in
open scoped Classical in
∀  (V : Set (ℝ × ℝ)) (hv : V.Finite) (hn : V.Nonempty),
    width (convexHull ℝ V) = width V) := @Q484.Perimeter.hullWidth1509
run_cmd do
  let env ← Lean.getEnv
  unless (env.getModuleIdx? `JATGAppHull).isSome && env.getModuleIdxFor? `Q484.Perimeter.hullWidth1509 == env.getModuleIdx? `JATGAppHull do
    throwError "wrong declaration origin"
  let some (.thmInfo actual) := env.find? `Q484.Perimeter.hullWidth1509 | throwError "wrong declaration kind"
  let some (.thmInfo expected) := env.find? `Joint15Frozen2 | throwError "missing contract"
  unless actual.type == expected.type do
    throwError "frozen declaration mismatch"
theorem Joint15Frozen3 : (open Q484.Perimeter in
open Q484.Tensor Q484.Spectral in
open scoped Classical in
∀  {X : Type} (price : Set X → ℝ) (f : ℝ × ℝ → X)
    (hper : ∀ V : Set (ℝ × ℝ), V.Finite → V.Nonempty → price (f '' V) = δ V)
    (V : Set (ℝ × ℝ)) (hv : V.Finite) (hn : V.Nonempty),
    2 * price (f '' V) = ∫ θ in (0 : ℝ)..Real.pi, width (convexHull ℝ V) θ) := @Q484.Perimeter.priceConvexHullIntegral1509
run_cmd do
  let env ← Lean.getEnv
  unless (env.getModuleIdx? `JATGAppHull).isSome && env.getModuleIdxFor? `Q484.Perimeter.priceConvexHullIntegral1509 == env.getModuleIdx? `JATGAppHull do
    throwError "wrong declaration origin"
  let some (.thmInfo actual) := env.find? `Q484.Perimeter.priceConvexHullIntegral1509 | throwError "wrong declaration kind"
  let some (.thmInfo expected) := env.find? `Joint15Frozen3 | throwError "missing contract"
  unless actual.type == expected.type do
    throwError "frozen declaration mismatch"
set_option format.width 100000
#print axioms Q484.Perimeter.emptyPriceImage1509
#print axioms Q484.Perimeter.Raw.diameter1509
#print axioms Q484.Perimeter.hullWidth1509
#print axioms Q484.Perimeter.priceConvexHullIntegral1509
set_option autoImplicit false
set_option linter.unusedVariables false
theorem Joint16Frozen0 : (open Q484.Perimeter in
open Q484.Spectral Q484.Tensor in
open scoped Classical in
∀  {𝕜 X : Type} [Field 𝕜] [CharZero 𝕜] [MetricSpace X]
    (f : ℝ × ℝ → X) (iso : ∀ a b, dist (f a) (f b) = cartesianLength a b)
    (price : Set X → ℝ)
    (cost : ∀ (S : Type) [Fintype S] (p : S → X) (D : S → Type)
      [∀ i, Fintype (D i)], ((∀ i, D i) → 𝕜) → ℝ)
    (full : ∀ (S : Type) [Fintype S] [Nonempty S] (p : S → X), Function.Injective p →
      cost S p (fun i => i ∈ (Set.univ : Set S) → Fin 2)
        (Scalar.fullDiagonal Set.univ (Fin 2)) = price (Set.range p))
    (insertTrivial : ∀ (S : Type) [Fintype S] (p : S → X), Function.Injective p →
      ∀ I : Set S, I.Nonempty → cost S p (fun i => i ∈ I → Fin 2)
        (Scalar.fullDiagonal I (Fin 2)) =
        cost I (fun i : I => p i.val) (fun i => i ∈ (Set.univ : Set I) → Fin 2)
          (Scalar.fullDiagonal Set.univ (Fin 2)))
    (wire : ∀ a b : X, a ≠ b →
      cost (Fin 2) ![a,b] (fun i => i ∈ (Set.univ : Set (Fin 2)) → Fin 2)
        (Scalar.fullDiagonal Set.univ (Fin 2)) = dist a b)
    (collapse : ∀ (S : Type) [Fintype S] [Subsingleton S] (p : S → X)
      (D : S → Type) [∀ i, Fintype (D i)] (V : (∀ i, D i) → 𝕜), V ≠ 0 → cost S p D V = 0)
    (systems : ∀ (S : Type) [Fintype S] (p : S → X), Function.Injective p →
      (∃ i j, 0 < dist (p i) (p j)) →
      0 < price (Set.range p) ∧ ∃ Q : Scalar.OrdinarySystem 𝕜 S,
        ∀ (D : S → Type) [∀ i, Fintype (D i)] (V : (∀ i, D i) → 𝕜), V ≠ 0 →
          cost S p D V = price (Set.range p) * (Real.log (Q.value D V) / Real.log 2)),
    (∀ V : Set (ℝ × ℝ), V.Finite → V.Nonempty → price (f '' V) = δ V) ∧
    (∀ (S : Type) [Fintype S] [DecidableEq S]
      (p : S → ℝ × ℝ), Function.Injective p →
      ∀ (I : Set S), I.Nonempty → ∀ (D : Type) [Fintype D] [Nonempty D],
        cost S (f ∘ p) (fun i => i ∈ I → D) (Scalar.fullDiagonal I D) =
          δ (p '' I) * (Real.log (Fintype.card D) / Real.log 2))) := @Q484.Perimeter.atgPlaneField1500
run_cmd do
  let env ← Lean.getEnv
  unless (env.getModuleIdx? `JATGAppDefinition).isSome && env.getModuleIdxFor? `Q484.Perimeter.atgPlaneField1500 == env.getModuleIdx? `JATGAppDefinition do
    throwError "wrong declaration origin"
  let some (.thmInfo actual) := env.find? `Q484.Perimeter.atgPlaneField1500 | throwError "wrong declaration kind"
  let some (.thmInfo expected) := env.find? `Joint16Frozen0 | throwError "missing contract"
  unless actual.type == expected.type do
    throwError "frozen declaration mismatch"
set_option format.width 100000
#print axioms Q484.Perimeter.atgPlaneField1500
set_option autoImplicit false
set_option linter.unusedVariables false
theorem Joint17Frozen0 : (open Q484.Perimeter in
open Q484.Spectral Q484.Tensor in
open scoped Classical in
∀ {𝕜 X : Type} [Field 𝕜] [CharZero 𝕜]
    (d : X → X → ℝ) (diag : ∀ x, d x x = 0)
    (f : ℝ × ℝ → X) (iso : ∀ a b, d (f a) (f b) = cartesianLength a b)
    (price : Set X → ℝ) (metric : ∀ a b, price {a,b} = d a b)
    (cost : ∀ (S : Type) [Fintype S] (p : S → X) (D : S → Type)
      [∀ i, Fintype (D i)], ((∀ i, D i) → 𝕜) → ℝ)
    (binary : ∀ (S : Type) [Fintype S] (p : S → X), Function.Injective p →
      ∀ I : Set S, I.Nonempty → cost S p (fun i => i ∈ I → Fin 2)
        (Scalar.fullDiagonal I (Fin 2)) = price (p '' I))
    (collapse : ∀ (S : Type) [Fintype S] [Subsingleton S] (p : S → X)
      (D : S → Type) [∀ i, Fintype (D i)] (V : (∀ i, D i) → 𝕜), V ≠ 0 → cost S p D V = 0)
    (systems : ∀ (S : Type) [Fintype S] [Nontrivial S] (p : S → X), Function.Injective p →
      ∃ (Q : Scalar.OrdinarySystem 𝕜 S) (t : ℝ), 0 ≤ t ∧
        Q.value (fun i => i ∈ (Set.univ : Set S) → Fin 2)
          (Scalar.fullDiagonal Set.univ (Fin 2)) = 2 ∧
        ∀ (D : S → Type) [∀ i, Fintype (D i)] (V : (∀ i, D i) → 𝕜), V ≠ 0 →
          cost S p D V = t * (Real.log (Q.value D V) / Real.log 2)),
    (∀ V : Set (ℝ × ℝ), V.Finite → V.Nonempty → price (f '' V) = δ V) ∧
    (∀ (S : Type) [Fintype S] [DecidableEq S]
      (p : S → ℝ × ℝ), Function.Injective p →
      ∀ (I : Set S), I.Nonempty → ∀ (D : Type) [Fintype D] [Nonempty D],
        cost S (f ∘ p) (fun i => i ∈ I → D) (Scalar.fullDiagonal I D) =
          δ (p '' I) * (Real.log (Fintype.card D) / Real.log 2))) := @Q484.Perimeter.ordinaryFieldPlane1454
run_cmd do
  let env ← Lean.getEnv
  unless (env.getModuleIdx? `JAmbientAppField).isSome && env.getModuleIdxFor? `Q484.Perimeter.ordinaryFieldPlane1454 == env.getModuleIdx? `JAmbientAppField do
    throwError "wrong declaration origin"
  let some (.thmInfo actual) := env.find? `Q484.Perimeter.ordinaryFieldPlane1454 | throwError "wrong declaration kind"
  let some (.thmInfo expected) := env.find? `Joint17Frozen0 | throwError "missing contract"
  unless actual.type == expected.type do
    throwError "frozen declaration mismatch"
theorem Joint17Frozen1 : (open Q484.Perimeter in
open Q484.Spectral Q484.Tensor in
open scoped Classical in
∀ {𝕜 : Type} [Field 𝕜] {S : Type} [Fintype S] (Q : Scalar.OrdinarySystem 𝕜 S)
    (D : S → Type) [∀ i, Fintype (D i)] (V : (∀ i, D i) → 𝕜) (hn : V ≠ 0),
    0 < Q.value D V) := @Q484.Perimeter.scalarValuePositive1454
run_cmd do
  let env ← Lean.getEnv
  unless (env.getModuleIdx? `JAmbientAppField).isSome && env.getModuleIdxFor? `Q484.Perimeter.scalarValuePositive1454 == env.getModuleIdx? `JAmbientAppField do
    throwError "wrong declaration origin"
  let some (.thmInfo actual) := env.find? `Q484.Perimeter.scalarValuePositive1454 | throwError "wrong declaration kind"
  let some (.thmInfo expected) := env.find? `Joint17Frozen1 | throwError "missing contract"
  unless actual.type == expected.type do
    throwError "frozen declaration mismatch"
set_option format.width 100000
#print axioms Q484.Perimeter.scalarValuePositive1454
#print axioms Q484.Perimeter.ordinaryFieldPlane1454
set_option autoImplicit false
set_option linter.unusedVariables false
theorem Joint18Frozen0 : (open Q484.Perimeter in
open Q484.Spectral in
open scoped Classical in
∀ {𝕜 S : Type} [Field 𝕜] [Fintype S] [Subsingleton S]
    {Δ : Set (ℝ × ℝ) → ℝ} (R : Raw 𝕜 Δ) (p : S → ℝ × ℝ)
    (hp : Function.Injective p) (I : Set S) (hi : I.Nonempty)
    (D : Type) [Fintype D] [Nonempty D],
    R.cost S p (fun i => i ∈ I → D) (Scalar.fullDiagonal I D) = Δ (p '' I)) := @Q484.Perimeter.singleCost1444
run_cmd do
  let env ← Lean.getEnv
  unless (env.getModuleIdx? `JIsometricAppSingleton).isSome && env.getModuleIdxFor? `Q484.Perimeter.singleCost1444 == env.getModuleIdx? `JIsometricAppSingleton do
    throwError "wrong declaration origin"
  let some (.thmInfo actual) := env.find? `Q484.Perimeter.singleCost1444 | throwError "wrong declaration kind"
  let some (.thmInfo expected) := env.find? `Joint18Frozen0 | throwError "missing contract"
  unless actual.type == expected.type do
    throwError "frozen declaration mismatch"
set_option format.width 100000
#print axioms Q484.Perimeter.singleCost1444
set_option autoImplicit false
set_option linter.unusedVariables false
theorem Joint19Frozen0 : (open Q484.Perimeter in
∀  (S : Finset (ℝ × ℝ)) (f : ℝ × ℝ → ℝ) (O : ℝ × ℝ)
    (hf : Set.InjOn f (↑S : Set (ℝ × ℝ))),
    ∃ p : ℕ → ℝ × ℝ, p 0 = O ∧ boundarySites51 p S.card = insert O (↑S : Set (ℝ × ℝ)) ∧
      (∀ i : ℕ, 0 < i → i ≤ S.card → p i ∈ S) ∧
      ∀ i j : ℕ, 0 < i → i < j → j ≤ S.card → f (p i) < f (p j)) := @Q484.Perimeter.enumerate51
run_cmd do
  let env ← Lean.getEnv
  unless (env.getModuleIdx? `JActualSort51).isSome && env.getModuleIdxFor? `Q484.Perimeter.enumerate51 == env.getModuleIdx? `JActualSort51 do
    throwError "wrong declaration origin"
  let some (.thmInfo actual) := env.find? `Q484.Perimeter.enumerate51 | throwError "wrong declaration kind"
  let some (.thmInfo expected) := env.find? `Joint19Frozen0 | throwError "missing contract"
  unless actual.type == expected.type do
    throwError "frozen declaration mismatch"
set_option format.width 100000
#print axioms Q484.Perimeter.enumerate51
set_option autoImplicit false
set_option linter.unusedVariables false
theorem Joint20Frozen0 : (open Q484.Perimeter in
open Q484.Tensor Q484.Spectral in
∀  (p : ℕ → ℝ × ℝ) (n : ℕ) (h : boundaryOrder51 p n),
    closedSum51 cartesianLength p n = 2 * δ (boundarySites51 p n) ∧
    ∀ θ, closedSum51 (fun a b => |proj θ a - proj θ b|) p n =
      2 * width (boundarySites51 p n) θ) := @Q484.Perimeter.orderedBoundary51
run_cmd do
  let env ← Lean.getEnv
  unless (env.getModuleIdx? `JActualOrdered51).isSome && env.getModuleIdxFor? `Q484.Perimeter.orderedBoundary51 == env.getModuleIdx? `JActualOrdered51 do
    throwError "wrong declaration origin"
  let some (.thmInfo actual) := env.find? `Q484.Perimeter.orderedBoundary51 | throwError "wrong declaration kind"
  let some (.thmInfo expected) := env.find? `Joint20Frozen0 | throwError "missing contract"
  unless actual.type == expected.type do
    throwError "frozen declaration mismatch"
theorem Joint20Frozen1 : (open Q484.Perimeter in
open Q484.Tensor Q484.Spectral in
∀  (p : ℕ → ℝ × ℝ) (n : ℕ) (h : boundaryOrder51 p n)
    (V : Set (ℝ × ℝ)) (eq : convexHull ℝ (boundarySites51 p n) = convexHull ℝ V),
    closedSum51 cartesianLength p n =
      ∫ θ in (0 : ℝ)..Real.pi, width (convexHull ℝ V) θ) := @Q484.Perimeter.orderedHullIntegral51
run_cmd do
  let env ← Lean.getEnv
  unless (env.getModuleIdx? `JActualOrdered51).isSome && env.getModuleIdxFor? `Q484.Perimeter.orderedHullIntegral51 == env.getModuleIdx? `JActualOrdered51 do
    throwError "wrong declaration origin"
  let some (.thmInfo actual) := env.find? `Q484.Perimeter.orderedHullIntegral51 | throwError "wrong declaration kind"
  let some (.thmInfo expected) := env.find? `Joint20Frozen1 | throwError "missing contract"
  unless actual.type == expected.type do
    throwError "frozen declaration mismatch"
set_option format.width 100000
#print axioms Q484.Perimeter.orderedBoundary51
#print axioms Q484.Perimeter.orderedHullIntegral51
set_option autoImplicit false
set_option linter.unusedVariables false
theorem Joint21Frozen0 : (open Q484.Unnumbered20 in
open Q484.Spectral Q484.Tensor Q484.Perimeter Real in
open scoped Classical in
∀  {S J I U : Type}
    [Fintype S] [Fintype J] [DecidableEq J] [Fintype I] [Fintype U]
    (p : S → ℝ × ℝ) (e : S ↪ U) (x : U → ℝ × ℝ) (he : ∀ i, x (e i) = p i)
    {L M : ℝ} (tree : TreeSpan x Set.univ L) (hM : 0 ≤ M)
    (D : J → S → Type) [∀ j i, Fintype (D j i)]
    (V : I → ∀ j, (∀ i, D j i) → ℂ) (E : S → Type) [∀ i, Fintype (E i)]
    (A : I → ∀ i, Matrix (E i) (∀ j, D j i) ℂ)
    (B : I → J → ℝ) (hb : ∀ k j, 0 ≤ B k j) (budget : ∀ k, (∑ j, B k j) ≤ M)
    (bound : ∀ f : ProbeImage, targetImages completeOrdinaryTargetsN6 f →
      ∀ k j, f.cost S p (D j) (V k j) ≤ B k j),
    ∀ f : ProbeImage, targetImages completeOrdinaryTargetsN6 f →
      f.cost S p E (∑ k, contractSites (A k) (siteProduct (V k))) ≤
        M + L * (log (Fintype.card I) / log 2)) := @Q484.Unnumbered20.completeContractedSum1616
run_cmd do
  let env ← Lean.getEnv
  unless (env.getModuleIdx? `JTree1616Assembly).isSome && env.getModuleIdxFor? `Q484.Unnumbered20.completeContractedSum1616 == env.getModuleIdx? `JTree1616Assembly do
    throwError "wrong declaration origin"
  let some (.thmInfo actual) := env.find? `Q484.Unnumbered20.completeContractedSum1616 | throwError "wrong declaration kind"
  let some (.thmInfo expected) := env.find? `Joint21Frozen0 | throwError "missing contract"
  unless actual.type == expected.type do
    throwError "frozen declaration mismatch"
set_option format.width 100000
#print axioms Q484.Unnumbered20.completeContractedSum1616
set_option autoImplicit false
set_option linter.unusedVariables false
theorem Joint22Frozen0 : (open Q484.Unnumbered20 in
open Q484.Spectral Q484.Tensor Q484.Perimeter Real in
open scoped Classical in
∀  {S J : Type} [Fintype S] [Fintype J] [DecidableEq J]
    (f : ProbeImage) (hf : targetImages completeOrdinaryTargetsN6 f)
    (p : S → ℝ × ℝ) (D : J → S → Type) [∀ j i, Fintype (D j i)]
    (V : ∀ j, (∀ i, D j i) → ℂ) (E : S → Type) [∀ i, Fintype (E i)]
    (A : ∀ i, Matrix (E i) (∀ j, D j i) ℂ)
    (M : J → ℝ) (hm : ∀ j, 0 ≤ M j) (bound : ∀ j, f.cost S p (D j) (V j) ≤ M j),
    f.cost S p E (contractSites A (siteProduct V)) ≤ ∑ j, M j) := @Q484.Unnumbered20.completeContractProduct1616
run_cmd do
  let env ← Lean.getEnv
  unless (env.getModuleIdx? `JTree1616Product).isSome && env.getModuleIdxFor? `Q484.Unnumbered20.completeContractProduct1616 == env.getModuleIdx? `JTree1616Product do
    throwError "wrong declaration origin"
  let some (.thmInfo actual) := env.find? `Q484.Unnumbered20.completeContractProduct1616 | throwError "wrong declaration kind"
  let some (.thmInfo expected) := env.find? `Joint22Frozen0 | throwError "missing contract"
  unless actual.type == expected.type do
    throwError "frozen declaration mismatch"
set_option format.width 100000
#print axioms Q484.Unnumbered20.completeContractProduct1616
set_option autoImplicit false
set_option linter.unusedVariables false
theorem Joint23Frozen0 : (open Q484.Unnumbered20 in
open Q484.Spectral Q484.Tensor Q484.Perimeter Real in
open scoped Classical in
∀  {S : Type} [Fintype S] [Subsingleton S]
    (f : ProbeImage) (hf : targetImages completeOrdinaryTargetsN6 f)
    (p : S → ℝ × ℝ) (D : S → Type) [∀ i, Fintype (D i)] (V : (∀ i, D i) → ℂ),
    f.cost S p D V = 0) := @Q484.Unnumbered20.completeCollapsed1616
run_cmd do
  let env ← Lean.getEnv
  unless (env.getModuleIdx? `JTree1616Degenerate).isSome && env.getModuleIdxFor? `Q484.Unnumbered20.completeCollapsed1616 == env.getModuleIdx? `JTree1616Degenerate do
    throwError "wrong declaration origin"
  let some (.thmInfo actual) := env.find? `Q484.Unnumbered20.completeCollapsed1616 | throwError "wrong declaration kind"
  let some (.thmInfo expected) := env.find? `Joint23Frozen0 | throwError "missing contract"
  unless actual.type == expected.type do
    throwError "frozen declaration mismatch"
theorem Joint23Frozen1 : (open Q484.Unnumbered20 in
open Q484.Spectral Q484.Tensor Q484.Perimeter Real in
open scoped Classical in
∀  {S J : Type} [Fintype S]
    [Fintype J] (f : ProbeImage) (hf : targetImages completeOrdinaryTargetsN6 f)
    (p : S → ℝ × ℝ) {L M : ℝ} {U : Type} [Fintype U] (e : S ↪ U)
    (x : U → ℝ × ℝ) (he : ∀ i, x (e i) = p i) (tree : TreeSpan x Set.univ L) (hM : 0 ≤ M)
    (D : S → Type) [∀ i, Fintype (D i)] (V : J → (∀ i, D i) → ℂ)
    (bound : ∀ j, f.cost S p D (V j) ≤ M),
    f.cost S p D (∑ j, V j) ≤ M + L * (log (Fintype.card J) / log 2)) := @Q484.Unnumbered20.completeOrdinarySumAll1616
run_cmd do
  let env ← Lean.getEnv
  unless (env.getModuleIdx? `JTree1616Degenerate).isSome && env.getModuleIdxFor? `Q484.Unnumbered20.completeOrdinarySumAll1616 == env.getModuleIdx? `JTree1616Degenerate do
    throwError "wrong declaration origin"
  let some (.thmInfo actual) := env.find? `Q484.Unnumbered20.completeOrdinarySumAll1616 | throwError "wrong declaration kind"
  let some (.thmInfo expected) := env.find? `Joint23Frozen1 | throwError "missing contract"
  unless actual.type == expected.type do
    throwError "frozen declaration mismatch"
set_option format.width 100000
#print axioms Q484.Unnumbered20.completeCollapsed1616
#print axioms Q484.Unnumbered20.completeOrdinarySumAll1616
set_option autoImplicit false
set_option linter.unusedVariables false
theorem Joint24Frozen0 : (open Q484.Unnumbered20 in
open Q484.Spectral Q484.Tensor Q484.Perimeter Real in
open scoped Classical in
∀  {S J : Type} [Fintype S] [Nontrivial S]
    [Fintype J] [Nonempty J] (f : ProbeImage) (hf : targetImages completeOrdinaryTargetsN6 f)
    (p : S → ℝ × ℝ) {L M : ℝ} {U : Type} [Fintype U] (e : S ↪ U)
    (x : U → ℝ × ℝ) (he : ∀ i, x (e i) = p i) (tree : TreeSpan x Set.univ L) (hM : 0 ≤ M)
    (D : S → Type) [∀ i, Fintype (D i)] (V : J → (∀ i, D i) → ℂ)
    (bound : ∀ j, f.cost S p D (V j) ≤ M),
    f.cost S p D (∑ j, V j) ≤ M + L * (log (Fintype.card J) / log 2)) := @Q484.Unnumbered20.completeOrdinarySum1606
run_cmd do
  let env ← Lean.getEnv
  unless (env.getModuleIdx? `JTree1606Sum).isSome && env.getModuleIdxFor? `Q484.Unnumbered20.completeOrdinarySum1606 == env.getModuleIdx? `JTree1606Sum do
    throwError "wrong declaration origin"
  let some (.thmInfo actual) := env.find? `Q484.Unnumbered20.completeOrdinarySum1606 | throwError "wrong declaration kind"
  let some (.thmInfo expected) := env.find? `Joint24Frozen0 | throwError "missing contract"
  unless actual.type == expected.type do
    throwError "frozen declaration mismatch"
set_option format.width 100000
#print axioms Q484.Unnumbered20.completeOrdinarySum1606
set_option autoImplicit false
set_option linter.unusedVariables false
theorem Joint25Frozen0 : (open Q484.Unnumbered20 in
open Q484.Perimeter in
open Q484.Spectral Q484.Tensor Real in
open scoped Classical in
∀ {S T : Type} [Fintype S] [Fintype T] [Nontrivial S]
    (f : ProbeImage) (hf : targetImages completeOrdinaryTargetsN6 f)
    (e : S ↪ T) (x : T → ℝ × ℝ) (p : S → ℝ × ℝ) (he : ∀ i, x (e i) = p i)
    {L : ℝ} (h : TreeSpan x Set.univ L),
    f.cost S p (fun i => i ∈ (Set.univ : Set S) → ZMod 2)
      (fullDiagonal Set.univ (ZMod 2)) ≤ L) := @Q484.Unnumbered20.completeAuxCopy1606
run_cmd do
  let env ← Lean.getEnv
  unless (env.getModuleIdx? `JTree1606Aux).isSome && env.getModuleIdxFor? `Q484.Unnumbered20.completeAuxCopy1606 == env.getModuleIdx? `JTree1606Aux do
    throwError "wrong declaration origin"
  let some (.thmInfo actual) := env.find? `Q484.Unnumbered20.completeAuxCopy1606 | throwError "wrong declaration kind"
  let some (.thmInfo expected) := env.find? `Joint25Frozen0 | throwError "missing contract"
  unless actual.type == expected.type do
    throwError "frozen declaration mismatch"
theorem Joint25Frozen1 : (open Q484.Unnumbered20 in
open Q484.Perimeter in
open Q484.Spectral Q484.Tensor Real in
open scoped Classical in
∀ {S T : Type} [Fintype S] [Fintype T] {ok : ProbeImage → Prop} [Nontrivial S]
    (net : ImageGeometry ok) (f : ProbeImage) (hf : ok f)
    (e : S ↪ T) (x : T → ℝ × ℝ) (p : S → ℝ × ℝ) (he : ∀ i, x (e i) = p i)
    {L : ℝ} (h : TreeSpan x Set.univ L),
    f.cost S p (fun i => i ∈ (Set.univ : Set S) → ZMod 2)
      (fullDiagonal Set.univ (ZMod 2)) ≤ L) := @Q484.Unnumbered20.treeAux1606
run_cmd do
  let env ← Lean.getEnv
  unless (env.getModuleIdx? `JTree1606Aux).isSome && env.getModuleIdxFor? `Q484.Unnumbered20.treeAux1606 == env.getModuleIdx? `JTree1606Aux do
    throwError "wrong declaration origin"
  let some (.thmInfo actual) := env.find? `Q484.Unnumbered20.treeAux1606 | throwError "wrong declaration kind"
  let some (.thmInfo expected) := env.find? `Joint25Frozen1 | throwError "missing contract"
  unless actual.type == expected.type do
    throwError "frozen declaration mismatch"
set_option format.width 100000
#print axioms Q484.Unnumbered20.treeAux1606
#print axioms Q484.Unnumbered20.completeAuxCopy1606
set_option autoImplicit false
set_option linter.unusedVariables false
theorem Joint26Frozen0 : (open Q484.Unnumbered20 in
open Q484.Perimeter Q484.Spectral Q484.Tensor Real in
open scoped Classical in
∀  {S : Type} [Fintype S] [Nontrivial S]
    (f : ProbeImage) (hf : targetImages completeOrdinaryTargetsN6 f)
    (p : S → ℝ × ℝ) {L : ℝ} (tree : TreeSpan p Set.univ L),
    f.cost S p (fun i => i ∈ (Set.univ : Set S) → ZMod 2)
      (fullDiagonal Set.univ (ZMod 2)) ≤ L) := @Q484.Unnumbered20.completeTreeCopy1606
run_cmd do
  let env ← Lean.getEnv
  unless (env.getModuleIdx? `JTree1606Copy).isSome && env.getModuleIdxFor? `Q484.Unnumbered20.completeTreeCopy1606 == env.getModuleIdx? `JTree1606Copy do
    throwError "wrong declaration origin"
  let some (.thmInfo actual) := env.find? `Q484.Unnumbered20.completeTreeCopy1606 | throwError "wrong declaration kind"
  let some (.thmInfo expected) := env.find? `Joint26Frozen0 | throwError "missing contract"
  unless actual.type == expected.type do
    throwError "frozen declaration mismatch"
theorem Joint26Frozen1 : (open Q484.Unnumbered20 in
open Q484.Perimeter Q484.Spectral Q484.Tensor Real in
open scoped Classical in
∀ {ok : ProbeImage → Prop} {r : ℕ} [Nontrivial (Fin r)] (net : ImageGeometry ok)
    (f : ProbeImage) (hf : ok f) (p : Fin r → ℝ × ℝ) {L : ℝ}
    (h : TreeSpan p Set.univ L),
    f.cost (Fin r) p (fun i => i ∈ (Set.univ : Set (Fin r)) → ZMod 2)
      (fullDiagonal Set.univ (ZMod 2)) ≤ L) := @Q484.Unnumbered20.treeFin1606
run_cmd do
  let env ← Lean.getEnv
  unless (env.getModuleIdx? `JTree1606Copy).isSome && env.getModuleIdxFor? `Q484.Unnumbered20.treeFin1606 == env.getModuleIdx? `JTree1606Copy do
    throwError "wrong declaration origin"
  let some (.thmInfo actual) := env.find? `Q484.Unnumbered20.treeFin1606 | throwError "wrong declaration kind"
  let some (.thmInfo expected) := env.find? `Joint26Frozen1 | throwError "missing contract"
  unless actual.type == expected.type do
    throwError "frozen declaration mismatch"
theorem Joint26Frozen2 : (open Q484.Unnumbered20 in
open Q484.Perimeter Q484.Spectral Q484.Tensor Real in
open scoped Classical in
∀ {S : Type} [Fintype S] {ok : ProbeImage → Prop} [Nontrivial S]
    (net : ImageGeometry ok) (f : ProbeImage) (hf : ok f)
    (p : S → ℝ × ℝ) {L : ℝ} (h : TreeSpan p Set.univ L),
    f.cost S p (fun i => i ∈ (Set.univ : Set S) → ZMod 2)
      (fullDiagonal Set.univ (ZMod 2)) ≤ L) := @Q484.Unnumbered20.treeSites1606
run_cmd do
  let env ← Lean.getEnv
  unless (env.getModuleIdx? `JTree1606Copy).isSome && env.getModuleIdxFor? `Q484.Unnumbered20.treeSites1606 == env.getModuleIdx? `JTree1606Copy do
    throwError "wrong declaration origin"
  let some (.thmInfo actual) := env.find? `Q484.Unnumbered20.treeSites1606 | throwError "wrong declaration kind"
  let some (.thmInfo expected) := env.find? `Joint26Frozen2 | throwError "missing contract"
  unless actual.type == expected.type do
    throwError "frozen declaration mismatch"
set_option format.width 100000
#print axioms Q484.Unnumbered20.treeFin1606
#print axioms Q484.Unnumbered20.treeSites1606
#print axioms Q484.Unnumbered20.completeTreeCopy1606
set_option autoImplicit false
set_option linter.unusedVariables false
theorem Joint27Frozen0 : (open Q484.Perimeter in
open Q484.Spectral Q484.Tensor in
open scoped Classical in
∀  {𝕜 X : Type} [Field 𝕜] [CharZero 𝕜] [MetricSpace X]
    (f : ℝ × ℝ → X) (iso : ∀ a b, dist (f a) (f b) = cartesianLength a b)
    (cost : ∀ (S : Type) [Fintype S] (p : S → X) (D : S → Type)
      [∀ i, Fintype (D i)], ((∀ i, D i) → 𝕜) → ℝ)
    (collapse : ∀ (S : Type) [Fintype S] [Subsingleton S] [Nonempty S] (p : S → X)
      (D : S → Type) [∀ i, Fintype (D i)] (V : (∀ i, D i) → 𝕜), V ≠ 0 → cost S p D V = 0)
    (systems : ∀ (S : Type) [Fintype S] (p : S → X), Function.Injective p →
      (∃ i j, 0 < dist (p i) (p j)) →
      ∃ t : ℝ, 0 < t ∧ ∃ Q : Scalar.OrdinarySystem 𝕜 S,
        Q.value (fun i => i ∈ (Set.univ : Set S) → Fin 2) (Scalar.fullDiagonal Set.univ (Fin 2)) = 2 ∧
        ∀ (D : S → Type) [∀ i, Fintype (D i)] (V : (∀ i, D i) → 𝕜), V ≠ 0 →
          cost S p D V = t * (Real.log (Q.value D V) / Real.log 2))
    (S : Type) [Fintype S] [Nonempty S] [DecidableEq S] (p : S → ℝ × ℝ)
    (hp : Function.Injective p) (D : Type) [Fintype D] [Nonempty D],
    Scalar.fullDiagonal (𝕜 := 𝕜) (∅ : Set S) D = (fun _ => 1) ∧
    cost S (f ∘ p) (fun i => i ∈ (∅ : Set S) → D) (Scalar.fullDiagonal ∅ D) = 0) := @Q484.Perimeter.u30_empty
run_cmd do
  let env ← Lean.getEnv
  unless (env.getModuleIdx? `U30_empty).isSome && env.getModuleIdxFor? `Q484.Perimeter.u30_empty == env.getModuleIdx? `U30_empty do
    throwError "wrong declaration origin"
  let some (.thmInfo actual) := env.find? `Q484.Perimeter.u30_empty | throwError "wrong declaration kind"
  let some (.thmInfo expected) := env.find? `Joint27Frozen0 | throwError "missing contract"
  unless actual.type == expected.type do
    throwError "frozen declaration mismatch"
set_option format.width 100000
#print axioms Q484.Perimeter.u30_empty
set_option autoImplicit false
set_option linter.unusedVariables false
theorem Joint28Frozen0 : (open Q484.Perimeter in
open Q484.Spectral Q484.Tensor in
open scoped Classical in
∀  {𝕜 X : Type} [Field 𝕜] [CharZero 𝕜] [MetricSpace X]
    (f : ℝ × ℝ → X) (iso : ∀ a b, dist (f a) (f b) = cartesianLength a b)
    (price : Set X → ℝ)
    (cost : ∀ (S : Type) [Fintype S] (p : S → X) (D : S → Type)
      [∀ i, Fintype (D i)], ((∀ i, D i) → 𝕜) → ℝ)
    (full : ∀ (S : Type) [Fintype S] [Nonempty S] (p : S → X), Function.Injective p →
      cost S p (fun i => i ∈ (Set.univ : Set S) → Fin 2)
        (Scalar.fullDiagonal Set.univ (Fin 2)) = price (Set.range p))
    (insertTrivial : ∀ (S : Type) [Fintype S] (p : S → X), Function.Injective p →
      ∀ I : Set S, I.Nonempty → cost S p (fun i => i ∈ I → Fin 2)
        (Scalar.fullDiagonal I (Fin 2)) =
        cost I (fun i : I => p i.val) (fun i => i ∈ (Set.univ : Set I) → Fin 2)
          (Scalar.fullDiagonal Set.univ (Fin 2)))
    (wire : ∀ a b : X, a ≠ b →
      cost (Fin 2) ![a,b] (fun i => i ∈ (Set.univ : Set (Fin 2)) → Fin 2)
        (Scalar.fullDiagonal Set.univ (Fin 2)) = dist a b)
    (collapse : ∀ (S : Type) [Fintype S] [Subsingleton S] (p : S → X)
      (D : S → Type) [∀ i, Fintype (D i)] (V : (∀ i, D i) → 𝕜), V ≠ 0 → cost S p D V = 0)
    (systems : ∀ (S : Type) [Fintype S] (p : S → X), Function.Injective p →
      (∃ i j, 0 < dist (p i) (p j)) →
      ∃ t : ℝ, 0 < t ∧ ∃ Q : Scalar.OrdinarySystem 𝕜 S,
        Q.value (fun i => i ∈ (Set.univ : Set S) → Fin 2) (Scalar.fullDiagonal Set.univ (Fin 2)) = 2 ∧
        ∀ (D : S → Type) [∀ i, Fintype (D i)] (V : (∀ i, D i) → 𝕜), V ≠ 0 →
          cost S p D V = t * (Real.log (Q.value D V) / Real.log 2)),
    (∀ V : Set (ℝ × ℝ), V.Finite → V.Nonempty → price (f '' V) = δ V) ∧
    (∀ (S : Type) [Fintype S] [DecidableEq S]
      (p : S → ℝ × ℝ), Function.Injective p →
      ∀ (I : Set S), I.Nonempty → ∀ (D : Type) [Fintype D] [Nonempty D],
        cost S (f ∘ p) (fun i => i ∈ I → D) (Scalar.fullDiagonal I D) =
          δ (p '' I) * (Real.log (Fintype.card D) / Real.log 2))) := @Q484.Perimeter.u30_atg_normalized
run_cmd do
  let env ← Lean.getEnv
  unless (env.getModuleIdx? `U30_atg).isSome && env.getModuleIdxFor? `Q484.Perimeter.u30_atg_normalized == env.getModuleIdx? `U30_atg do
    throwError "wrong declaration origin"
  let some (.thmInfo actual) := env.find? `Q484.Perimeter.u30_atg_normalized | throwError "wrong declaration kind"
  let some (.thmInfo expected) := env.find? `Joint28Frozen0 | throwError "missing contract"
  unless actual.type == expected.type do
    throwError "frozen declaration mismatch"
set_option format.width 100000
#print axioms Q484.Perimeter.u30_atg_normalized