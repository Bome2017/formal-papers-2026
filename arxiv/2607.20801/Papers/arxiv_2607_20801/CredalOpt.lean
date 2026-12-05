module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jack Liell-Cock, Sam Staton, "Imprecise
   Probabilistic Programming, Precisely: Credal Sets via Graded Monads, BDDs, and
   Semiring-Parametric Inference (Functional Pearl)", arXiv:2607.20801 (v1),
   https://arxiv.org/abs/2607.20801v1, DOI: https://doi.org/10.1145/3828698. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_20801.Examples
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Credal Optimization via Forward-Mode Automatic Differentiation (§2.1.2, §5.2)

Formalizes single-pass forward-mode AD expected-score evaluation over compiled BDDs and projected
gradient ascent/descent optimization (`credalOptimizeExpectation`) over the credal hypercube
`[0, 1]^|g|` from `pearl.tex` §2.1.2 and §5.2:

1. **Single-pass dual-number expected score and gradient (`§5.2`)**:
   `compiledExpectedScore`, `compiledExpectedScoreDual`, agreement of primal value with real WMC
   (`compiledExpectedScoreDual_fst`), exact finite-difference characterization of tangent
   derivatives (`compiledExpectedScoreDual_snd_eq_diff`), analytic differentiability on `(0, 1)`
   (`hasDerivAt_compiledExpectedScore`) and boundary-inclusive `[0, 1]`
   (`hasDerivWithinAt_compiledExpectedScore`), and single-coordinate affine linearity
   (`compiledExpectedScore_affine`).
2. **Projected gradient ascent/descent (`§2.1.2`, `§5.2`)**:
   `credalOptimizeStep`, `credalOptimizeIter`, `credalOptimizeExpectation` (initialized at
   `θ₀ = fun _ ↦ 1 / 2`), `[0, 1]` feasibility (`credalOptimizeIter_mem_Icc`,
   `credalOptimizeExpectation_params_mem_Icc`), hypercube-vertex bounding
   (`credalOptimizeExpectation_bounds_by_vertices`), single-variable step monotonicity
   (`credalOptimizeStep_single_var_monotone`), the global lower bound on `complexRobot`
   (`complexRobot_compiledExpectedScore_ge`), and an exact concrete witness on `ellsberg`
   (`credalOptimizeExpectation_ellsberg_green`).

## Main declarations

- `Papers.arxiv_2607_20801.compiledExpectedScore`,
  `Papers.arxiv_2607_20801.compiledExpectedScoreDual`: compiled real and dual-number expected
  scores.
- `Papers.arxiv_2607_20801.compiledExpectedScoreDual_fst`,
  `Papers.arxiv_2607_20801.compiledExpectedScoreDual_snd_eq_diff`,
  `Papers.arxiv_2607_20801.hasDerivAt_compiledExpectedScore`,
  `Papers.arxiv_2607_20801.hasDerivWithinAt_compiledExpectedScore`,
  `Papers.arxiv_2607_20801.compiledExpectedScore_affine`: AD soundness and multilinearity.
- `Papers.arxiv_2607_20801.credalOptimizeStep`,
  `Papers.arxiv_2607_20801.credalOptimizeIter`,
  `Papers.arxiv_2607_20801.credalOptimizeExpectation`: projected gradient optimizer.
- `Papers.arxiv_2607_20801.credalOptimizeExpectation_bounds_by_vertices`,
  `Papers.arxiv_2607_20801.credalOptimizeStep_single_var_monotone`,
  `Papers.arxiv_2607_20801.complexRobot_compiledExpectedScore_ge`,
  `Papers.arxiv_2607_20801.credalOptimizeExpectation_ellsberg_green`: soundness, monotonicity,
  and concrete exactness.

## Source correspondence

- `pearl.tex` §2.1.2 (`credalOptimizeExpectation`, lines 389–396) and §5.2 (`\label{sec:ad}`,
  seeding partials at `0.5` and learning optimal scores, lines 1021–1036).

## Formalization notes

None (for the printed `complexRobot` table value in §2.1.2, see
`Papers.arxiv_2607_20801.complexRobot_score_counterexample`).
-/

public section

namespace Papers.arxiv_2607_20801

/-! ### 1. Single-Pass Dual-Number Expected Score and Gradient (§5.2) -/

/-- Compiled real expected score of `m : Imp g α` under continuous Knightian bias assignment
`θ : KnightName → ℝ` (`§5.2`). -/
def compiledExpectedScore {α : Type} {g : List KnightName} (m : Imp g α)
    (score : α → ℝ) (θ : KnightName → ℝ) : ℝ :=
  let (worlds, st) := compile m
  (worlds.map fun w ↦ score w.1 * wmc (continuousRealWeights st θ) st.mgr w.2).sum

theorem compiledExpectedScore_def {α : Type} {g : List KnightName} (m : Imp g α)
    (score : α → ℝ) (θ : KnightName → ℝ) :
    compiledExpectedScore m score θ =
      let (worlds, st) := compile m
      (worlds.map fun w ↦ score w.1 * wmc (continuousRealWeights st θ) st.mgr w.2).sum := by
  rfl

/-- Single-pass forward-mode AD expected score and gradient of `m : Imp g α` in the dual-number
semiring `DualS KnightName` (`§5.2`). -/
def compiledExpectedScoreDual {α : Type} {g : List KnightName} (m : Imp g α)
    (score : α → ℝ) (θ : KnightName → ℝ) : DualS KnightName :=
  let (worlds, st) := compile m
  (worlds.map fun w ↦ TrivSqZeroExt.inl (score w.1) * wmc (dualSeedWeights st θ) st.mgr w.2).sum

theorem compiledExpectedScoreDual_def {α : Type} {g : List KnightName} (m : Imp g α)
    (score : α → ℝ) (θ : KnightName → ℝ) :
    compiledExpectedScoreDual m score θ =
      let (worlds, st) := compile m
      (worlds.map fun w ↦
        TrivSqZeroExt.inl (score w.1) * wmc (dualSeedWeights st θ) st.mgr w.2).sum := by
  rfl

private lemma dualListSum_fst {α : Type} (st : CompileState) (score : α → ℝ)
    (θ : KnightName → ℝ) (worlds : List (World α)) :
    ((worlds.map fun (w : World α) ↦
        TrivSqZeroExt.inl (score w.1) * wmc (dualSeedWeights st θ) st.mgr w.2).sum).fst =
      (worlds.map fun w ↦ score w.1 * wmc (continuousRealWeights st θ) st.mgr w.2).sum := by
  induction worlds with
  | nil => simp
  | cons w ws ih =>
    simp only [List.map_cons, List.sum_cons, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_mul,
      TrivSqZeroExt.fst_inl, wmc_dual_fst, ih]

private lemma dualListSum_snd {α : Type} (st : CompileState) (score : α → ℝ)
    (θ : KnightName → ℝ) (k : KnightName) (worlds : List (World α)) :
    ((worlds.map fun (w : World α) ↦
        TrivSqZeroExt.inl (score w.1) * wmc (dualSeedWeights st θ) st.mgr w.2).sum).snd k =
      (worlds.map fun w ↦ score w.1 * (wmc (dualSeedWeights st θ) st.mgr w.2).snd k).sum := by
  induction worlds with
  | nil => simp
  | cons w ws ih =>
    simp only [List.map_cons, List.sum_cons, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_mul,
      TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl, Pi.add_apply, Pi.smul_apply,
      MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, smul_eq_mul, Pi.zero_apply,
      zero_mul, add_zero, ih]

/-- Primal soundness of `compiledExpectedScoreDual` (`§5.2`): the primal part equals the exact
real compiled expected score. -/
theorem compiledExpectedScoreDual_fst {α : Type} {g : List KnightName} (m : Imp g α)
    (score : α → ℝ) (θ : KnightName → ℝ) :
    (compiledExpectedScoreDual m score θ).fst = compiledExpectedScore m score θ := by
  rw [compiledExpectedScoreDual_def, compiledExpectedScore_def]
  exact dualListSum_fst (compile m).2 score θ (compile m).1

private lemma compiled_worlds_isOrderedAbove {α : Type} {g : List KnightName} (m : Imp g α) :
    let (worlds, st) := compile m
    ∃ hinv : CompileStateInv st,
      ∀ w ∈ worlds, IsOrderedAbove st.mgr hinv.validMgr 0 st.nextVar w.2 := by
  have hwf := compile_isOrderedBDD m
  dsimp only at hwf ⊢
  refine ⟨hwf.1, fun w hw ↦ ?_⟩
  rcases (hwf.2 w hw).2 with ⟨_, hbdd⟩
  exact isOrderedAbove_of_isOrderedBDD hbdd

private lemma map_score_dual_snd_eq_diff {α : Type} {st : CompileState}
    (hinv : CompileStateInv st) (score : α → ℝ) (θ : KnightName → ℝ) (k : KnightName)
    (worlds : List (World α))
    (hord : ∀ w ∈ worlds, IsOrderedAbove st.mgr hinv.validMgr 0 st.nextVar w.2) :
    (worlds.map fun w ↦ score w.1 * (wmc (dualSeedWeights st θ) st.mgr w.2).snd k).sum =
      (worlds.map fun w ↦
        score w.1 * wmc (continuousRealWeights st (Function.update θ k 1)) st.mgr w.2).sum -
      (worlds.map fun w ↦
        score w.1 * wmc (continuousRealWeights st (Function.update θ k 0)) st.mgr w.2).sum := by
  induction worlds with
  | nil => simp
  | cons w ws ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [wmc_dual_snd_eq_diff hinv θ k (hord w List.mem_cons_self),
        ih (fun w' hw' ↦ hord w' (List.mem_cons_of_mem w hw'))]
    ring

/-- Gradient finite-difference soundness (`§5.2`): the `k`-th tangent coordinate of
`compiledExpectedScoreDual` equals `E[score | θ[k ↦ 1]] - E[score | θ[k ↦ 0]]`. -/
theorem compiledExpectedScoreDual_snd_eq_diff {α : Type} {g : List KnightName} (m : Imp g α)
    (score : α → ℝ) (θ : KnightName → ℝ) (k : KnightName) :
    (compiledExpectedScoreDual m score θ).snd k =
      compiledExpectedScore m score (Function.update θ k 1) -
        compiledExpectedScore m score (Function.update θ k 0) := by
  rw [compiledExpectedScoreDual_def, compiledExpectedScore_def, compiledExpectedScore_def]
  dsimp only
  rcases compiled_worlds_isOrderedAbove m with ⟨hinv, hord⟩
  rw [dualListSum_snd, map_score_dual_snd_eq_diff hinv score θ k _ hord]

/-- Analytic differentiability of `compiledExpectedScore` (`§5.2`): for every interior point
`t ∈ (0, 1)`, the dual tangent coordinate equals the genuine calculus derivative with respect to
Knightian bias `θ k`. -/
theorem hasDerivAt_compiledExpectedScore {α : Type} {g : List KnightName} (m : Imp g α)
    (score : α → ℝ) (θ : KnightName → ℝ) (k : KnightName) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt
      (fun x ↦ compiledExpectedScore m score (Function.update θ k x))
      ((compiledExpectedScoreDual m score (Function.update θ k t)).snd k) t := by
  rcases compiled_worlds_isOrderedAbove m with ⟨hinv, hord⟩
  have hderiv := hasDerivAt_expected_wmc hinv (compile m).1 hord score θ k ht
  have hsnd : (compiledExpectedScoreDual m score (Function.update θ k t)).snd k =
      ((compile m).1.map fun w ↦
        score w.1 * (wmc (dualSeedWeights (compile m).2 (Function.update θ k t))
          (compile m).2.mgr w.2).snd k).sum := by
    rw [compiledExpectedScoreDual_def]
    exact dualListSum_snd (compile m).2 score (Function.update θ k t) k (compile m).1
  rw [hsnd]
  simpa only [compiledExpectedScore_def] using hderiv

/-- Boundary-inclusive analytic differentiability of `compiledExpectedScore` (`§5.2`): for every
`t ∈ [0, 1]` (including endpoints `0` and `1`), the dual tangent coordinate equals the genuine
within-interval calculus derivative on `Set.Icc (0 : ℝ) 1` with respect to Knightian bias
`θ k`. -/
theorem hasDerivWithinAt_compiledExpectedScore {α : Type} {g : List KnightName} (m : Imp g α)
    (score : α → ℝ) (θ : KnightName → ℝ) (k : KnightName) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivWithinAt
      (fun x ↦ compiledExpectedScore m score (Function.update θ k x))
      ((compiledExpectedScoreDual m score (Function.update θ k t)).snd k)
      (Set.Icc (0 : ℝ) 1) t := by
  rcases compiled_worlds_isOrderedAbove m with ⟨hinv, hord⟩
  have hderiv := hasDerivWithinAt_expected_wmc hinv (compile m).1 hord score θ k ht
  have hsnd : (compiledExpectedScoreDual m score (Function.update θ k t)).snd k =
      ((compile m).1.map fun w ↦
        score w.1 * (wmc (dualSeedWeights (compile m).2 (Function.update θ k t))
          (compile m).2.mgr w.2).snd k).sum := by
    rw [compiledExpectedScoreDual_def]
    exact dualListSum_snd (compile m).2 score (Function.update θ k t) k (compile m).1
  rw [hsnd]
  simpa only [compiledExpectedScore_def] using hderiv

private lemma map_score_affine_aux {α : Type} {st : CompileState} (hinv : CompileStateInv st)
    (score : α → ℝ) (θ : KnightName → ℝ) (k : KnightName) (worlds : List (World α))
    (hord : ∀ w ∈ worlds, IsOrderedAbove st.mgr hinv.validMgr 0 st.nextVar w.2) :
    (worlds.map fun w ↦ score w.1 * wmc (continuousRealWeights st θ) st.mgr w.2).sum =
      (1 - clamp01 (θ k)) *
        (worlds.map fun w ↦
          score w.1 * wmc (continuousRealWeights st (Function.update θ k 0)) st.mgr w.2).sum +
      clamp01 (θ k) *
        (worlds.map fun w ↦
          score w.1 * wmc (continuousRealWeights st (Function.update θ k 1)) st.mgr w.2).sum := by
  induction worlds with
  | nil => simp
  | cons w ws ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [wmc_continuousRealWeights_affine hinv θ k (hord w List.mem_cons_self),
        ih (fun w' hw' ↦ hord w' (List.mem_cons_of_mem w hw'))]
    ring

/-- Single-coordinate affine decomposition of `compiledExpectedScore` (`§5.2`): holding all other
Knightian weights fixed, the expected score is affine in `clamp01 (θ k)`. -/
theorem compiledExpectedScore_affine {α : Type} {g : List KnightName} (m : Imp g α)
    (score : α → ℝ) (θ : KnightName → ℝ) (k : KnightName) :
    compiledExpectedScore m score θ =
      (1 - clamp01 (θ k)) * compiledExpectedScore m score (Function.update θ k 0) +
        clamp01 (θ k) * compiledExpectedScore m score (Function.update θ k 1) := by
  rw [compiledExpectedScore_def, compiledExpectedScore_def, compiledExpectedScore_def]
  dsimp only
  rcases compiled_worlds_isOrderedAbove m with ⟨hinv, hord⟩
  exact map_score_affine_aux hinv score θ k (compile m).1 hord

/-! ### 2. Projected Gradient Ascent/Descent Optimizer (§2.1.2, §5.2) -/

/-- Single projected gradient step updating every Knightian bias `θ k` along the dual-number
tangent gradient and projecting back onto `[0, 1]` via `clamp01` (`§5.2`). -/
def credalOptimizeStep {α : Type} {g : List KnightName} (m : Imp g α) (lr : ℝ)
    (score : α → ℝ) (θ : KnightName → ℝ) : KnightName → ℝ :=
  fun k ↦ clamp01 (θ k + lr * (compiledExpectedScoreDual m score θ).snd k)

theorem credalOptimizeStep_def {α : Type} {g : List KnightName} (m : Imp g α) (lr : ℝ)
    (score : α → ℝ) (θ : KnightName → ℝ) :
    credalOptimizeStep m lr score θ =
      fun k ↦ clamp01 (θ k + lr * (compiledExpectedScoreDual m score θ).snd k) := by
  rfl

@[simp]
theorem credalOptimizeStep_apply {α : Type} {g : List KnightName} (m : Imp g α) (lr : ℝ)
    (score : α → ℝ) (θ : KnightName → ℝ) (k : KnightName) :
    credalOptimizeStep m lr score θ k =
      clamp01 (θ k + lr * (compiledExpectedScoreDual m score θ).snd k) := by
  rfl

/-- Iterated projected gradient optimizer running `credalOptimizeStep` for `n` steps (`§5.2`). -/
def credalOptimizeIter {α : Type} {g : List KnightName} (m : Imp g α) (lr : ℝ)
    (score : α → ℝ) : ℕ → (KnightName → ℝ) → (KnightName → ℝ)
  | 0, θ => θ
  | n + 1, θ => credalOptimizeIter m lr score n (credalOptimizeStep m lr score θ)

@[simp]
theorem credalOptimizeIter_zero {α : Type} {g : List KnightName} (m : Imp g α) (lr : ℝ)
    (score : α → ℝ) (θ : KnightName → ℝ) :
    credalOptimizeIter m lr score 0 θ = θ := by
  rfl

@[simp]
theorem credalOptimizeIter_succ {α : Type} {g : List KnightName} (m : Imp g α) (lr : ℝ)
    (score : α → ℝ) (n : ℕ) (θ : KnightName → ℝ) :
    credalOptimizeIter m lr score (n + 1) θ =
      credalOptimizeIter m lr score n (credalOptimizeStep m lr score θ) := by
  rfl

/-- Projected gradient ascent/descent optimizer over the credal set (`credalOptimizeExpectation` in
`§2.1.2` and `§5.2`), initializing all Knightian weights to `1 / 2` and returning the grade-ordered
parameter assignment paired with the achieved expected score. -/
noncomputable def credalOptimizeExpectation {α : Type} {g : List KnightName} (nSteps : ℕ) (lr : ℝ)
    (score : α → ℝ) (m : Imp g α) : List (KnightName × ℝ) × ℝ :=
  let θ₀ : KnightName → ℝ := fun _ ↦ (1 / 2 : ℝ)
  let θFinal := credalOptimizeIter m lr score nSteps θ₀
  (g.map fun k ↦ (k, θFinal k), compiledExpectedScore m score θFinal)

theorem credalOptimizeExpectation_def {α : Type} {g : List KnightName} (nSteps : ℕ) (lr : ℝ)
    (score : α → ℝ) (m : Imp g α) :
    credalOptimizeExpectation nSteps lr score m =
      let θ₀ : KnightName → ℝ := fun _ ↦ (1 / 2 : ℝ)
      let θFinal := credalOptimizeIter m lr score nSteps θ₀
      (g.map fun k ↦ (k, θFinal k), compiledExpectedScore m score θFinal) := by
  rfl

/-- Hypercube invariance of `credalOptimizeIter`: starting in `[0, 1]`, all iterates remain in
`[0, 1]`. -/
theorem credalOptimizeIter_mem_Icc {α : Type} {g : List KnightName} (m : Imp g α) (lr : ℝ)
    (score : α → ℝ) (n : ℕ) {θ : KnightName → ℝ} (hθ : ∀ k, θ k ∈ Set.Icc (0 : ℝ) 1) :
    ∀ k, credalOptimizeIter m lr score n θ k ∈ Set.Icc (0 : ℝ) 1 := by
  induction n generalizing θ with
  | zero => exact hθ
  | succ n ih =>
    intro k
    rw [credalOptimizeIter_succ]
    exact ih (fun j ↦ ⟨clamp01_nonneg _, clamp01_le_one _⟩) k

/-- Every parameter pair `(k, p)` returned by `credalOptimizeExpectation` satisfies
`0 ≤ p ∧ p ≤ 1`. -/
theorem credalOptimizeExpectation_params_mem_Icc {α : Type} {g : List KnightName}
    (nSteps : ℕ) (lr : ℝ) (score : α → ℝ) (m : Imp g α) {k : KnightName} {p : ℝ}
    (hp : (k, p) ∈ (credalOptimizeExpectation nSteps lr score m).1) :
    0 ≤ p ∧ p ≤ 1 := by
  rw [credalOptimizeExpectation_def] at hp
  rcases List.mem_map.mp hp with ⟨k', _, heq⟩
  cases heq
  exact credalOptimizeIter_mem_Icc m lr score nSteps
    (fun _ ↦ ⟨by norm_num, by norm_num⟩) k

/-- The score component returned by `credalOptimizeExpectation` is the compiled expected score at
the final iterate starting from `fun _ ↦ 1 / 2`. -/
theorem credalOptimizeExpectation_snd_eq {α : Type} {g : List KnightName}
    (nSteps : ℕ) (lr : ℝ) (score : α → ℝ) (m : Imp g α) :
    (credalOptimizeExpectation nSteps lr score m).2 =
      compiledExpectedScore m score (credalOptimizeIter m lr score nSteps (fun _ ↦ 1 / 2)) := by
  rfl

/-- Vertex-bounding soundness of `credalOptimizeExpectation` (`§5.2`): the expected score achieved
by projected gradient optimization always lies between two extreme Boolean-vertex expectations in
`allValuations g`. -/
theorem credalOptimizeExpectation_bounds_by_vertices {α : Type} {g : List KnightName}
    (nSteps : ℕ) (lr : ℝ) (score : α → ℝ) (m : Imp g α) :
    ∃ vMin ∈ allValuations g, ∃ vMax ∈ allValuations g,
      ((weightedOutcomes m vMin).map fun p ↦ p.2 * score p.1).sum ≤
        (credalOptimizeExpectation nSteps lr score m).2 ∧
      (credalOptimizeExpectation nSteps lr score m).2 ≤
        ((weightedOutcomes m vMax).map fun p ↦ p.2 * score p.1).sum := by
  let θFinal := credalOptimizeIter m lr score nSteps (fun _ ↦ 1 / 2)
  rcases exists_knightValuation_le_compiledScore m score θFinal with ⟨vMin, hvMin, hleMin⟩
  rcases exists_compiledScore_le_knightValuation m score θFinal with ⟨vMax, hvMax, hleMax⟩
  have hMinEq : ((compile m).1.map fun w ↦
        score w.1 * wmc (inducedRealWeights (compile m).2 vMin) (compile m).2.mgr w.2).sum =
      ((weightedOutcomes m vMin).map fun p ↦ p.2 * score p.1).sum := by
    have h := worlds_map_score_compile_eq m vMin score
    dsimp only at h
    simpa [mul_comm] using h
  have hMaxEq : ((compile m).1.map fun w ↦
        score w.1 * wmc (inducedRealWeights (compile m).2 vMax) (compile m).2.mgr w.2).sum =
      ((weightedOutcomes m vMax).map fun p ↦ p.2 * score p.1).sum := by
    have h := worlds_map_score_compile_eq m vMax score
    dsimp only at h
    simpa [mul_comm] using h
  refine ⟨vMin, hvMin, vMax, hvMax, ?_, ?_⟩
  · rw [credalOptimizeExpectation_snd_eq, compiledExpectedScore_def]
    dsimp only
    rw [← hMinEq]
    exact hleMin
  · rw [credalOptimizeExpectation_snd_eq, compiledExpectedScore_def]
    dsimp only
    rw [← hMaxEq]
    exact hleMax

/-- Global lower bound on the continuous compiled expected score of `complexRobot` (`§2.1.2`):
under every Knightian bias assignment `θ : KnightName → ℝ`, the compiled expected road-crossing
score is at least `-5 / 2`. -/
theorem complexRobot_compiledExpectedScore_ge (θ : KnightName → ℝ) :
    -5 / 2 ≤ compiledExpectedScore complexRobot robotScore θ := by
  rcases exists_knightValuation_le_compiledScore complexRobot robotScore θ with ⟨v, _, hle⟩
  have hscore := worlds_map_score_compile_eq complexRobot v robotScore
  dsimp only at hscore
  have hcomp_eq :
      ((compile complexRobot).1.map fun w ↦
        robotScore w.1 * wmc (inducedRealWeights (compile complexRobot).2 v)
          (compile complexRobot).2.mgr w.2).sum =
      expectedScore complexRobot v robotScore := by
    rw [expectedScore_def, totalMassOfImp_complexRobot]
    simp only [one_ne_zero, ↓reduceIte, div_one]
    simpa [mul_comm] using hscore
  rw [compiledExpectedScore_def]
  dsimp only
  have hmin : -5 / 2 ≤ expectedScore complexRobot v robotScore :=
    complexRobot_score_counterexample.2.2.2.2.2.2 v
  linarith [hle, hcomp_eq, hmin]

/-! ### 3. Grade-Scoped Knightian Dependence and Single-Variable Monotonicity -/

private lemma foldl_innerStep_knightVars {γ : Type} (g1 : BDD) (ws : List (World γ))
    (acc0 : List (World γ)) (st0 : CompileState) :
    (ws.foldl (fun (acc2, stInner) (b, g2) ↦
        let (gAnd, mgr') := andBDD stInner.mgr stInner.nextVar g1 g2
        (acc2 ++ [(b, gAnd)], ⟨mgr', stInner.nextVar, stInner.probWeights, stInner.knightVars⟩))
      (acc0, st0)).2.knightVars = st0.knightVars := by
  induction ws generalizing acc0 st0 with
  | nil => rfl
  | cons w ws ih =>
    simp only [List.foldl_cons]
    exact ih _ _

private lemma foldl_outerStep_knightVars_subset {α β : Type} (P : KnightName → Prop)
    (step : CompileState → α → List (World β) × CompileState)
    (hstep : ∀ a st0, (∀ q ∈ st0.knightVars, P q.1) →
      ∀ q ∈ (step st0 a).2.knightVars, P q.1)
    (ws : List (World α)) (acc0 : List (World β)) (st0 : CompileState)
    (h0 : ∀ q ∈ st0.knightVars, P q.1) :
    ∀ q ∈ (ws.foldl (fun (acc, stCur) (a, g1) ↦
        let (fWorlds, st2) := step stCur a
        let (mapped, st3) := fWorlds.foldl (fun (acc2, stInner) (b, g2) ↦
          let (gAnd, mgr') := andBDD stInner.mgr stInner.nextVar g1 g2
          (acc2 ++ [(b, gAnd)], ⟨mgr', stInner.nextVar, stInner.probWeights, stInner.knightVars⟩))
          ([], st2)
        (acc ++ mapped, st3))
      (acc0, st0)).2.knightVars, P q.1 := by
  induction ws generalizing acc0 st0 with
  | nil => exact h0
  | cons w ws ih =>
    simp only [List.foldl_cons]
    refine ih _ _ fun q hq ↦ ?_
    rw [foldl_innerStep_knightVars] at hq
    exact hstep w.1 st0 h0 q hq

private lemma compileImp_knightVars_subset :
    ∀ {α : Type} {g : List KnightName} (m : Imp g α) (tagPrefix : Option KnightName)
      {st : CompileState} {P : KnightName → Prop},
      (∀ q ∈ st.knightVars, P q.1) →
      (∀ n ∈ g, P (applyTagPrefix tagPrefix n)) →
      ∀ q ∈ (compileImp tagPrefix st m).2.knightVars, P q.1 := by
  intro α g m
  induction m with
  | impReturn _ =>
    intro tagPrefix st P hst _ q hq
    rw [compileImp_impReturn] at hq
    exact hst q hq
  | impObserve _ =>
    intro tagPrefix st P hst _ q hq
    rw [compileImp_impObserve] at hq
    exact hst q hq
  | impFlip _ =>
    intro tagPrefix st P hst _ q hq
    simp only [compileImp_impFlip, flipVar_knightVars] at hq
    exact hst q hq
  | impKnight n =>
    intro tagPrefix st P hst hg q hq
    rw [compileImp_impKnight] at hq
    dsimp only at hq
    rw [knightVar_def] at hq
    cases hfind : st.knightVars.find? fun p ↦ decide (p.1 = _) with
    | some _ =>
      rw [hfind] at hq
      exact hst q hq
    | none =>
      rw [hfind] at hq
      rcases List.mem_cons.mp hq with rfl | hq'
      · have hn := hg n List.mem_cons_self
        cases tagPrefix <;> simpa [applyTagPrefix_def] using hn
      · exact hst q hq'
  | impTag t m ihm =>
    intro tagPrefix st P hst hg q hq
    rw [compileImp_impTag] at hq
    refine ihm _ hst (fun n hn ↦ ?_) q hq
    have hn' := hg (tagName t n) (by rw [tagGrade_def]; exact List.mem_map.mpr ⟨n, hn, rfl⟩)
    cases tagPrefix <;> simpa [applyTagPrefix_def, tagName_tagName] using hn'
  | impBind hmerge m f ihm ihf =>
    intro tagPrefix st P hst hg q hq
    rw [compileImp_impBind] at hq
    have hg1 : ∀ n ∈ _, P (applyTagPrefix tagPrefix n) :=
      fun n hn ↦ hg n ((mem_mergeGrades_iff hmerge n).mpr (Or.inl hn))
    have hg2 : ∀ n ∈ _, P (applyTagPrefix tagPrefix n) :=
      fun n hn ↦ hg n ((mem_mergeGrades_iff hmerge n).mpr (Or.inr hn))
    have hst1 := ihm tagPrefix hst hg1
    exact foldl_outerStep_knightVars_subset P (fun s a ↦ compileImp tagPrefix s (f a))
      (fun a s hs ↦ ihf a tagPrefix hs hg2) _ [] _ hst1 q hq

private lemma compile_knightVars_mem_grade {α : Type} {g : List KnightName} (m : Imp g α)
    {q : KnightName × VarLabel} (hq : q ∈ (compile m).2.knightVars) : q.1 ∈ g := by
  rw [compile_def] at hq
  exact compileImp_knightVars_subset m none (P := fun n ↦ n ∈ g)
    (fun p hp ↦ by simp [initCompileState_knightVars] at hp)
    (fun n hn ↦ by simpa [applyTagPrefix_none] using hn) q hq

private lemma compiledExpectedScore_congr_on_grade {α : Type} {g : List KnightName}
    (m : Imp g α) (score : α → ℝ) {θ₁ θ₂ : KnightName → ℝ}
    (hagree : ∀ n ∈ g, θ₁ n = θ₂ n) :
    compiledExpectedScore m score θ₁ = compiledExpectedScore m score θ₂ := by
  rw [compiledExpectedScore_def, compiledExpectedScore_def]
  dsimp only
  have hw : continuousRealWeights (compile m).2 θ₁ = continuousRealWeights (compile m).2 θ₂ := by
    funext u
    rw [continuousRealWeights_def, continuousRealWeights_def]
    cases (compile m).2.probWeights.find? fun p ↦ decide (p.1 = u) with
    | some _ => rfl
    | none =>
      cases hfind : (compile m).2.knightVars.find? fun p ↦ decide (p.2 = u) with
      | none => rfl
      | some kv =>
        have hmem := compile_knightVars_mem_grade m (List.mem_of_find?_eq_some hfind)
        simp [hagree kv.1 hmem]
  rw [hw]

private lemma clamp01_mono_le {x y : ℝ} (hxy : x ≤ y) : clamp01 x ≤ clamp01 y := by
  rw [clamp01_def, clamp01_def]
  exact max_le_max_left 0 (min_le_min_left 1 hxy)

/-- Single-variable projected gradient monotonicity (`§5.2`): for any singleton-grade program
`m : Imp [k] α` and any bias vector `θ` with `θ k ∈ [0, 1]`, a nonnegative learning rate step
never decreases the expected score and a nonpositive learning rate step never increases it. -/
theorem credalOptimizeStep_single_var_monotone {α : Type} {k : KnightName} (m : Imp [k] α)
    (lr : ℝ) (score : α → ℝ) {θ : KnightName → ℝ} (hθ : θ k ∈ Set.Icc (0 : ℝ) 1) :
    (0 ≤ lr →
      compiledExpectedScore m score θ ≤
        compiledExpectedScore m score (credalOptimizeStep m lr score θ)) ∧
    (lr ≤ 0 →
      compiledExpectedScore m score (credalOptimizeStep m lr score θ) ≤
        compiledExpectedScore m score θ) := by
  set c0 := compiledExpectedScore m score (Function.update θ k 0)
  set c1 := compiledExpectedScore m score (Function.update θ k 1)
  set d := c1 - c0
  have hgrad : (compiledExpectedScoreDual m score θ).snd k = d :=
    compiledExpectedScoreDual_snd_eq_diff m score θ k
  have hcur : compiledExpectedScore m score θ = (1 - θ k) * c0 + θ k * c1 := by
    have haff := compiledExpectedScore_affine m score θ k
    rw [clamp01_eq_of_mem_Icc hθ.1 hθ.2] at haff
    exact haff
  let θ' := Function.update θ k (clamp01 (θ k + lr * d))
  have hstep_eq : compiledExpectedScore m score (credalOptimizeStep m lr score θ) =
      compiledExpectedScore m score θ' := by
    refine compiledExpectedScore_congr_on_grade m score fun n hn ↦ ?_
    simp only [List.mem_singleton] at hn
    subst hn
    simp [θ', credalOptimizeStep_apply, hgrad]
  have hnext : compiledExpectedScore m score θ' =
      (1 - clamp01 (θ k + lr * d)) * c0 + clamp01 (θ k + lr * d) * c1 := by
    have haff := compiledExpectedScore_affine m score θ' k
    have hcl : clamp01 (θ' k) = clamp01 (θ k + lr * d) := by
      simp only [θ', Function.update_self]
      exact clamp01_eq_of_mem_Icc (clamp01_nonneg _) (clamp01_le_one _)
    have h0 : Function.update θ' k 0 = Function.update θ k 0 := by
      simp [θ']
    have h1 : Function.update θ' k 1 = Function.update θ k 1 := by
      simp [θ']
    rw [hcl, h0, h1] at haff
    exact haff
  have hclamp_self : clamp01 (θ k) = θ k := clamp01_eq_of_mem_Icc hθ.1 hθ.2
  rw [hstep_eq, hcur, hnext]
  constructor
  · intro hlr
    rcases le_total 0 d with hd | hd
    · have hle : θ k ≤ clamp01 (θ k + lr * d) := by
        rw [← hclamp_self]
        exact clamp01_mono_le (by nlinarith)
      nlinarith
    · have hle : clamp01 (θ k + lr * d) ≤ θ k := by
        rw [← hclamp_self]
        exact clamp01_mono_le (by nlinarith)
      nlinarith
  · intro hlr
    rcases le_total 0 d with hd | hd
    · have hle : clamp01 (θ k + lr * d) ≤ θ k := by
        rw [← hclamp_self]
        exact clamp01_mono_le (by nlinarith)
      nlinarith
    · have hle : θ k ≤ clamp01 (θ k + lr * d) := by
        rw [← hclamp_self]
        exact clamp01_mono_le (by nlinarith)
      nlinarith

/-! ### 4. Concrete Exactness Witness on Ellsberg's Urn -/

private lemma compiledExpectedScore_bool {α : Type} {g : List KnightName}
    (m : Imp g α) (score : α → ℝ) (v : KnightValuation) :
    compiledExpectedScore m score (fun n ↦ if v n then 1 else 0) =
      ((weightedOutcomes m v).map fun p ↦ p.2 * score p.1).sum := by
  rw [compiledExpectedScore_def]
  dsimp only
  rw [continuousRealWeights_bool_eq_inducedRealWeights]
  have h := worlds_map_score_compile_eq m v score
  dsimp only at h
  simpa [mul_comm] using h

private lemma sum_ball_map_mul (xs : List (Ball × ℝ)) (F : Ball → ℝ) :
    (xs.map fun p ↦ p.2 * F p.1).sum =
      ((xs.filter fun p ↦ decide (p.1 = .red)).map Prod.snd).sum * F .red +
      ((xs.filter fun p ↦ decide (p.1 = .green)).map Prod.snd).sum * F .green +
      ((xs.filter fun p ↦ decide (p.1 = .blue)).map Prod.snd).sum * F .blue := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rcases x with ⟨b, w⟩
    cases b <;> simp [ih] <;> ring

private lemma compiledExpectedScore_ellsberg_green_at (θ : KnightName → ℝ) :
    let score : Ball → ℝ := fun b ↦ if b = .green then 1 else 0
    compiledExpectedScore ellsberg score θ = clamp01 (θ "split") * (2 / 3) := by
  intro score
  have h0 : compiledExpectedScore ellsberg score (Function.update θ "split" 0) = 0 := by
    have hcongr : compiledExpectedScore ellsberg score (Function.update θ "split" 0) =
        compiledExpectedScore ellsberg score (fun _ ↦ if false then 1 else 0) :=
      compiledExpectedScore_congr_on_grade ellsberg score fun n hn ↦ by
        simp only [List.mem_singleton] at hn
        subst hn
        simp
    rw [hcongr, compiledExpectedScore_bool, sum_ball_map_mul]
    simp only [← massOfImp_def, massOfImp_ellsberg, score]
    norm_num
  have h1 : compiledExpectedScore ellsberg score (Function.update θ "split" 1) = 2 / 3 := by
    have hcongr : compiledExpectedScore ellsberg score (Function.update θ "split" 1) =
        compiledExpectedScore ellsberg score (fun n ↦ if decide (n = "split") then 1 else 0) :=
      compiledExpectedScore_congr_on_grade ellsberg score fun n hn ↦ by
        simp only [List.mem_singleton] at hn
        subst hn
        simp
    rw [hcongr, compiledExpectedScore_bool, sum_ball_map_mul]
    simp only [← massOfImp_def, massOfImp_ellsberg, score]
    norm_num
  rw [compiledExpectedScore_affine ellsberg score θ "split", h0, h1]
  ring

/-- Concrete non-vacuity and exactness witness for `credalOptimizeExpectation` on `ellsberg`:
one gradient ascent step with learning rate `1` reaches `([("split", 1)], 2 / 3)` and one gradient
descent step with learning rate `-1` reaches `([("split", 0)], 0)`. -/
theorem credalOptimizeExpectation_ellsberg_green :
    let score : Ball → ℝ := fun b ↦ if b = .green then 1 else 0
    credalOptimizeExpectation 1 1 score ellsberg = ([("split", 1)], 2 / 3) ∧
      credalOptimizeExpectation 1 (-1) score ellsberg = ([("split", 0)], 0) := by
  intro score
  let θ₀ : KnightName → ℝ := fun _ ↦ (1 / 2 : ℝ)
  have hgrad : (compiledExpectedScoreDual ellsberg score θ₀).snd "split" = 2 / 3 := by
    rw [compiledExpectedScoreDual_snd_eq_diff,
        compiledExpectedScore_ellsberg_green_at,
        compiledExpectedScore_ellsberg_green_at]
    simp [clamp01_one, clamp01_zero]
  have hup : clamp01 ((1 / 2 : ℝ) + 1 * (2 / 3)) = 1 := by
    rw [clamp01_def]
    norm_num
  have hdn : clamp01 ((1 / 2 : ℝ) + (-1) * (2 / 3)) = 0 := by
    rw [clamp01_def]
    norm_num
  constructor
  · rw [credalOptimizeExpectation_def]
    simp only [credalOptimizeIter_succ, credalOptimizeIter_zero, List.map_cons, List.map_nil]
    rw [compiledExpectedScore_ellsberg_green_at]
    simp only [credalOptimizeStep_apply, θ₀] at hgrad ⊢
    rw [hgrad, hup, clamp01_one]
    norm_num
  · rw [credalOptimizeExpectation_def]
    simp only [credalOptimizeIter_succ, credalOptimizeIter_zero, List.map_cons, List.map_nil]
    rw [compiledExpectedScore_ellsberg_green_at]
    simp only [credalOptimizeStep_apply, θ₀] at hgrad ⊢
    rw [hgrad, hdn, clamp01_zero]
    norm_num

end Papers.arxiv_2607_20801
