module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunhui He, Leo Rebholz, "On a blended
   Anderson / NGMRES acceleration for the Navier-Stokes Picard iteration: convergence analysis
   and adaptive depth selection", arXiv:2605.17664, https://arxiv.org/abs/2605.17664. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_17664.AccelerationAlgorithms

/-!
# Blended Nonlinear-Residual Anderson Acceleration (`AAg` and Constrained `AAg`)

Unconstrained (`AAg`) and unit-sum constrained (`AAg-cons`) nonlinear-residual Anderson
acceleration residual combinations, update steps, optimality predicates, trajectory predicates,
unconstrained-to-constrained equivalence, and existence of least-squares minimizers in arbitrary
inner-product, finite-dimensional dual, and Hilbert dual norms, proved under standard Lean axioms.

## Main declarations

- **Residual combinations & steps**: `aagUnconstrainedResidualComb`,
  `aagConstrainedResidualComb`, `aagConstrainedResidualComb_single_zero`,
  `aagConstrainedResidualComb_aaUnconstrainedToWeight`, `aagStep`, `aagConsStep`,
  `aagStep_eq_andersonStep`, `aagConsStep_eq_andersonStep`, `aagConsStep_aaUnconstrainedToWeight`.
- **Minimizers & existence**: `IsAAgMinimizerWith`, `IsAAgConsMinimizerWith`, `IsAAgMinimizer`,
  `IsAAgConsMinimizer`, `IsAAgDualMinimizer`, `IsAAgConsDualMinimizer`,
  `exists_isAAgConsMinimizer`, `exists_isAAgMinimizer`,
  `exists_isAAgConsDualMinimizer_of_finiteDimensional`,
  `exists_isAAgDualMinimizer_of_finiteDimensional`,
  `exists_isAAgConsDualMinimizer_hilbert`, `exists_isAAgDualMinimizer_hilbert`.
- **Trajectories & witnesses**: `IsAAgTrajectory`, `IsAAgConsTrajectory`, `IsAAgDualTrajectory`,
  `IsAAgConsDualTrajectory`, `isAAgTrajectory_iff_isAAgConsTrajectory`,
  `isAAgDualTrajectory_iff_isAAgConsDualTrajectory`, `exists_isAAgTrajectory_real`,
  `not_isAAg_real_examples`.

## Source correspondence

- `Modified_AA_NSE.tex` (`arXiv:2605.17664`, Sections 1 and 3):
  - Algorithm 3 (`\label{alg:AAg}`, eq. `\eqref{eq:min-AAg}`): `aagUnconstrainedResidualComb`,
    `aagStep`, `IsAAgMinimizerWith`, `IsAAgMinimizer`, `IsAAgDualMinimizer`, `IsAAgTrajectory`,
    `IsAAgDualTrajectory`.
  - Algorithm 4 (`\label{alg:AAg-cons}`, eq. `\eqref{eq:min-AAg-cons}`):
    `aagConstrainedResidualComb`, `aagConsStep`, `IsAAgConsMinimizerWith`, `IsAAgConsMinimizer`,
    `IsAAgConsDualMinimizer`, `IsAAgConsTrajectory`, `IsAAgConsDualTrajectory`.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_17664

open TauCeti.PDE

section AlgorithmsThreeAndFour

section AAgResidualAndMinimizers

variable {E G : Type*} [AddCommGroup G] [Module ℝ G]

/-- Unconstrained nonlinear residual combination in `AAg`:
`g(q(u_k)) + ∑_{i=1}^{m_k} ξ_i (g(q(u_k)) - g(q(u_{k-i})))`. -/
def aagUnconstrainedResidualComb (g : E → G) (q : E → E) (u : ℕ → E) (m k : ℕ)
    (ξ : Fin (min k m) → ℝ) : G :=
  g (q (u k)) + ∑ i : Fin (min k m), ξ i • (g (q (u k)) - g (q (u (k - (i.1 + 1)))))

/-- Explicit formula unfolding `aagUnconstrainedResidualComb`. -/
theorem aagUnconstrainedResidualComb_def (g : E → G) (q : E → E) (u : ℕ → E) (m k : ℕ) :
    aagUnconstrainedResidualComb g q u m k = fun ξ : Fin (min k m) → ℝ ↦
      g (q (u k)) + ∑ i : Fin (min k m), ξ i • (g (q (u k)) - g (q (u (k - (i.1 + 1))))) := by
  rfl

/-- Pointwise evaluation formula for `aagUnconstrainedResidualComb`. -/
@[simp, grind =]
theorem aagUnconstrainedResidualComb_apply (g : E → G) (q : E → E) (u : ℕ → E) (m k : ℕ)
    (ξ : Fin (min k m) → ℝ) :
    aagUnconstrainedResidualComb g q u m k ξ =
      g (q (u k)) + ∑ i : Fin (min k m), ξ i • (g (q (u k)) - g (q (u (k - (i.1 + 1))))) := by
  rfl

/-- Constrained nonlinear residual combination in unit-sum `AAg`:
`∑_{j=0}^{m_k} α_j g(q(u_{k-j}))`. -/
def aagConstrainedResidualComb (g : E → G) (q : E → E) (u : ℕ → E) (m k : ℕ)
    (α : Fin (min k m + 1) → ℝ) : G :=
  affineComb (fun j : Fin (min k m + 1) ↦ g (q (u (k - j.1)))) α

/-- Explicit formula unfolding `aagConstrainedResidualComb`. -/
theorem aagConstrainedResidualComb_def (g : E → G) (q : E → E) (u : ℕ → E) (m k : ℕ)
    (α : Fin (min k m + 1) → ℝ) :
    aagConstrainedResidualComb g q u m k α =
      affineComb (fun j : Fin (min k m + 1) ↦ g (q (u (k - j.1)))) α := by rfl

/-- Pointwise evaluation formula for `aagConstrainedResidualComb`. -/
@[simp, grind =]
theorem aagConstrainedResidualComb_apply (g : E → G) (q : E → E) (u : ℕ → E) (m k : ℕ)
    (α : Fin (min k m + 1) → ℝ) :
    aagConstrainedResidualComb g q u m k α =
      ∑ j : Fin (min k m + 1), α j • g (q (u (k - j.1))) := by
  rw [aagConstrainedResidualComb_def, affineComb_def]

/-- Evaluating `aagConstrainedResidualComb` at `Pi.single 0 1` yields `g (q (u k))`. -/
theorem aagConstrainedResidualComb_single_zero (g : E → G) (q : E → E) (u : ℕ → E) (m k : ℕ) :
    aagConstrainedResidualComb g q u m k (Pi.single (0 : Fin (min k m + 1)) (1 : ℝ)) =
      g (q (u k)) := by
  rw [aagConstrainedResidualComb_def, affineComb_single_zero]
  rfl

/-- Exact bridge between `aagConstrainedResidualComb` and `aagUnconstrainedResidualComb`. -/
theorem aagConstrainedResidualComb_aaUnconstrainedToWeight (g : E → G) (q : E → E) (u : ℕ → E)
    (m k : ℕ) (ξ : Fin (min k m) → ℝ) :
    aagConstrainedResidualComb g q u m k (aaUnconstrainedToWeight ξ) =
      aagUnconstrainedResidualComb g q u m k ξ := by
  rw [aagConstrainedResidualComb_def, affineComb_aaUnconstrainedToWeight]
  rfl

/-- Generic unconstrained `AAg` optimality predicate parameterized by `n : G → ℝ`. -/
def IsAAgMinimizerWith (n : G → ℝ) (g : E → G) (q : E → E) (u : ℕ → E) (m k : ℕ)
    (ξ : Fin (min k m) → ℝ) : Prop :=
  ∀ ξ' : Fin (min k m) → ℝ,
    n (aagUnconstrainedResidualComb g q u m k ξ) ^ 2 ≤
      n (aagUnconstrainedResidualComb g q u m k ξ') ^ 2

/-- Defining equivalence unfolding `IsAAgMinimizerWith`. -/
@[simp, grind =]
theorem isAAgMinimizerWith_iff {n : G → ℝ} {g : E → G} {q : E → E} {u : ℕ → E} {m k : ℕ}
    {ξ : Fin (min k m) → ℝ} :
    IsAAgMinimizerWith n g q u m k ξ ↔
      ∀ ξ' : Fin (min k m) → ℝ,
        n (aagUnconstrainedResidualComb g q u m k ξ) ^ 2 ≤
          n (aagUnconstrainedResidualComb g q u m k ξ') ^ 2 := by rfl

/-- Generic constrained `AAg` optimality predicate parameterized by `n : G → ℝ`. -/
def IsAAgConsMinimizerWith (n : G → ℝ) (g : E → G) (q : E → E) (u : ℕ → E) (m k : ℕ)
    (α : Fin (min k m + 1) → ℝ) : Prop :=
  IsAffineWeight α ∧
    ∀ α' : Fin (min k m + 1) → ℝ, IsAffineWeight α' →
      n (aagConstrainedResidualComb g q u m k α) ^ 2 ≤
        n (aagConstrainedResidualComb g q u m k α') ^ 2

/-- Defining equivalence unfolding `IsAAgConsMinimizerWith`. -/
@[simp, grind =]
theorem isAAgConsMinimizerWith_iff {n : G → ℝ} {g : E → G} {q : E → E} {u : ℕ → E} {m k : ℕ}
    {α : Fin (min k m + 1) → ℝ} :
    IsAAgConsMinimizerWith n g q u m k α ↔
      IsAffineWeight α ∧
        ∀ α' : Fin (min k m + 1) → ℝ, IsAffineWeight α' →
          n (aagConstrainedResidualComb g q u m k α) ^ 2 ≤
            n (aagConstrainedResidualComb g q u m k α') ^ 2 := by rfl

/-- Every constrained `AAg` minimizer is a unit-sum affine weight. -/
theorem IsAAgConsMinimizerWith.isAffineWeight {n : G → ℝ} {g : E → G} {q : E → E} {u : ℕ → E}
    {m k : ℕ} {α : Fin (min k m + 1) → ℝ} (hα : IsAAgConsMinimizerWith n g q u m k α) :
    IsAffineWeight α := hα.1

/-- Unsquared norm comparison when `n` is nonnegative. -/
theorem IsAAgConsMinimizerWith.le_of_nonneg {n : G → ℝ} (hn : ∀ y : G, 0 ≤ n y) {g : E → G}
    {q : E → E} {u : ℕ → E} {m k : ℕ} {α α' : Fin (min k m + 1) → ℝ}
    (hα : IsAAgConsMinimizerWith n g q u m k α) (hα' : IsAffineWeight α') :
    n (aagConstrainedResidualComb g q u m k α) ≤ n (aagConstrainedResidualComb g q u m k α') :=
  (sq_le_sq₀ (hn _) (hn _)).mp (hα.2 α' hα')

/-- A constrained `AAg` minimizer beats `g (q (u k))` when `n` is nonnegative. -/
theorem IsAAgConsMinimizerWith.le_zero_of_nonneg {n : G → ℝ} (hn : ∀ y : G, 0 ≤ n y) {g : E → G}
    {q : E → E} {u : ℕ → E} {m k : ℕ} {α : Fin (min k m + 1) → ℝ}
    (hα : IsAAgConsMinimizerWith n g q u m k α) :
    n (aagConstrainedResidualComb g q u m k α) ≤ n (g (q (u k))) := by
  have hle := hα.le_of_nonneg hn (isAffineWeight_single_zero (min k m))
  rwa [aagConstrainedResidualComb_single_zero] at hle

/-- Exact equivalence between unconstrained (`IsAAgMinimizerWith`) and constrained
(`IsAAgConsMinimizerWith`) optimality for any `n : G → ℝ`. -/
theorem isAAgMinimizerWith_iff_isAAgConsMinimizerWith (n : G → ℝ) (g : E → G) (q : E → E)
    (u : ℕ → E) (m k : ℕ) (ξ : Fin (min k m) → ℝ) :
    IsAAgMinimizerWith n g q u m k ξ ↔
      IsAAgConsMinimizerWith n g q u m k (aaUnconstrainedToWeight ξ) := by
  rw [isAAgMinimizerWith_iff, isAAgConsMinimizerWith_iff]
  constructor
  · intro h
    refine ⟨isAffineWeight_aaUnconstrainedToWeight ξ, fun α' hα' ↦ ?_⟩
    have hα'_eq : α' = aaUnconstrainedToWeight (aaWeightToUnconstrained α') :=
      (aaUnconstrainedToWeight_aaWeightToUnconstrained hα').symm
    rw [hα'_eq, aagConstrainedResidualComb_aaUnconstrainedToWeight,
      aagConstrainedResidualComb_aaUnconstrainedToWeight]
    exact h (aaWeightToUnconstrained α')
  · intro ⟨_, h⟩ ξ'
    rw [← aagConstrainedResidualComb_aaUnconstrainedToWeight,
      ← aagConstrainedResidualComb_aaUnconstrainedToWeight]
    exact h (aaUnconstrainedToWeight ξ') (isAffineWeight_aaUnconstrainedToWeight ξ')

/-- Unconstrained `AAg` optimality predicate specialized to `formNorm Bg`. -/
def IsAAgMinimizer (Bg : G →ₗ[ℝ] G →ₗ[ℝ] ℝ) (g : E → G) (q : E → E) (u : ℕ → E) (m k : ℕ)
    (ξ : Fin (min k m) → ℝ) : Prop :=
  IsAAgMinimizerWith (formNorm Bg) g q u m k ξ

/-- Defining equivalence unfolding `IsAAgMinimizer`. -/
@[simp, grind =]
theorem isAAgMinimizer_iff {Bg : G →ₗ[ℝ] G →ₗ[ℝ] ℝ} {g : E → G} {q : E → E} {u : ℕ → E}
    {m k : ℕ} {ξ : Fin (min k m) → ℝ} :
    IsAAgMinimizer Bg g q u m k ξ ↔
      ∀ ξ' : Fin (min k m) → ℝ,
        formNorm Bg (aagUnconstrainedResidualComb g q u m k ξ) ^ 2 ≤
          formNorm Bg (aagUnconstrainedResidualComb g q u m k ξ') ^ 2 := by rfl

/-- Constrained `AAg` optimality predicate specialized to `formNorm Bg`. -/
def IsAAgConsMinimizer (Bg : G →ₗ[ℝ] G →ₗ[ℝ] ℝ) (g : E → G) (q : E → E) (u : ℕ → E) (m k : ℕ)
    (α : Fin (min k m + 1) → ℝ) : Prop :=
  IsAAgConsMinimizerWith (formNorm Bg) g q u m k α

/-- Defining equivalence unfolding `IsAAgConsMinimizer`. -/
@[simp, grind =]
theorem isAAgConsMinimizer_iff {Bg : G →ₗ[ℝ] G →ₗ[ℝ] ℝ} {g : E → G} {q : E → E} {u : ℕ → E}
    {m k : ℕ} {α : Fin (min k m + 1) → ℝ} :
    IsAAgConsMinimizer Bg g q u m k α ↔
      IsAffineWeight α ∧
        ∀ α' : Fin (min k m + 1) → ℝ, IsAffineWeight α' →
          formNorm Bg (aagConstrainedResidualComb g q u m k α) ^ 2 ≤
            formNorm Bg (aagConstrainedResidualComb g q u m k α') ^ 2 := by rfl

/-- Equivalence between `IsAAgMinimizer` and `IsAAgConsMinimizer`. -/
theorem isAAgMinimizer_iff_isAAgConsMinimizer (Bg : G →ₗ[ℝ] G →ₗ[ℝ] ℝ) (g : E → G) (q : E → E)
    (u : ℕ → E) (m k : ℕ) (ξ : Fin (min k m) → ℝ) :
    IsAAgMinimizer Bg g q u m k ξ ↔
      IsAAgConsMinimizer Bg g q u m k (aaUnconstrainedToWeight ξ) :=
  isAAgMinimizerWith_iff_isAAgConsMinimizerWith (formNorm Bg) g q u m k ξ

/-- Equivalence between constrained `AAg` minimization in `formNorm Bg` and
`IsAndersonMinimizer` on `j ↦ g (q (u (k - j.1)))`. -/
theorem isAAgConsMinimizer_iff_isAndersonMinimizer (Bg : G →ₗ[ℝ] G →ₗ[ℝ] ℝ) (g : E → G)
    (q : E → E) (u : ℕ → E) (m k : ℕ) (α : Fin (min k m + 1) → ℝ) :
    IsAAgConsMinimizer Bg g q u m k α ↔
      IsAndersonMinimizer Bg (fun j : Fin (min k m + 1) ↦ g (q (u (k - j.1)))) α := by
  rw [isAAgConsMinimizer_iff, isAndersonMinimizer_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun α' _ ↦ ?_
  rw [aagConstrainedResidualComb_def]
  exact sq_le_sq₀ (formNorm_nonneg Bg _) (formNorm_nonneg Bg _)

/-- Unconditional existence of a constrained `AAg` minimizer for any inner-product form `Bg`. -/
theorem exists_isAAgConsMinimizer {Bg : G →ₗ[ℝ] G →ₗ[ℝ] ℝ} (hBg : IsInnerProductForm Bg)
    (g : E → G) (q : E → E) (u : ℕ → E) (m k : ℕ) :
    ∃ α : Fin (min k m + 1) → ℝ, IsAAgConsMinimizer Bg g q u m k α := by
  obtain ⟨α, hα⟩ :=
    exists_isAndersonMinimizer hBg (fun j : Fin (min k m + 1) ↦ g (q (u (k - j.1))))
  exact ⟨α, (isAAgConsMinimizer_iff_isAndersonMinimizer Bg g q u m k α).mpr hα⟩

/-- Unconditional existence of an unconstrained `AAg` minimizer for any inner-product form `Bg`. -/
theorem exists_isAAgMinimizer {Bg : G →ₗ[ℝ] G →ₗ[ℝ] ℝ} (hBg : IsInnerProductForm Bg) (g : E → G)
    (q : E → E) (u : ℕ → E) (m k : ℕ) :
    ∃ ξ : Fin (min k m) → ℝ, IsAAgMinimizer Bg g q u m k ξ := by
  obtain ⟨α, hα⟩ := exists_isAAgConsMinimizer hBg g q u m k
  refine ⟨aaWeightToUnconstrained α,
    (isAAgMinimizer_iff_isAAgConsMinimizer Bg g q u m k _).mpr ?_⟩
  rwa [aaUnconstrainedToWeight_aaWeightToUnconstrained hα.1]

end AAgResidualAndMinimizers

section AAgSteps

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Iterate update formula in unconstrained `AAg`, identical to `aaStep`. -/
def aagStep (q : E → E) (u : ℕ → E) (m k : ℕ) (ξ : Fin (min k m) → ℝ) : E := aaStep q u m k ξ

/-- Explicit formula unfolding `aagStep` to `aaStep`. -/
theorem aagStep_def (q : E → E) (u : ℕ → E) (m k : ℕ) :
    aagStep q u m k = aaStep q u m k := by rfl

/-- Pointwise evaluation formula for `aagStep`. -/
@[simp, grind =]
theorem aagStep_apply (q : E → E) (u : ℕ → E) (m k : ℕ) (ξ : Fin (min k m) → ℝ) :
    aagStep q u m k ξ =
      q (u k) + ∑ i : Fin (min k m), ξ i • (q (u k) - q (u (k - (i.1 + 1)))) := by
  rw [aagStep_def, aaStep_apply]

/-- Equivalence between `aagStep` and `andersonStep`. -/
theorem aagStep_eq_andersonStep (q : E → E) (u : ℕ → E) (m k : ℕ) (ξ : Fin (min k m) → ℝ) :
    aagStep q u m k ξ = andersonStep q (andersonWindow u m k) (aaUnconstrainedToWeight ξ) 1 := by
  rw [aagStep_def]
  exact aaStep_eq_andersonStep q u m k ξ

/-- Iterate update formula in unit-sum constrained `AAg`: `∑_{j=0}^{m_k} α_j q(u_{k-j})`. -/
def aagConsStep (q : E → E) (u : ℕ → E) (m k : ℕ) (α : Fin (min k m + 1) → ℝ) : E :=
  affineComb (fun j : Fin (min k m + 1) ↦ q (u (k - j.1))) α

/-- Explicit formula unfolding `aagConsStep`. -/
theorem aagConsStep_def (q : E → E) (u : ℕ → E) (m k : ℕ) (α : Fin (min k m + 1) → ℝ) :
    aagConsStep q u m k α = affineComb (fun j : Fin (min k m + 1) ↦ q (u (k - j.1))) α := by rfl

/-- Pointwise evaluation formula for `aagConsStep`. -/
@[simp, grind =]
theorem aagConsStep_apply (q : E → E) (u : ℕ → E) (m k : ℕ) (α : Fin (min k m + 1) → ℝ) :
    aagConsStep q u m k α = ∑ j : Fin (min k m + 1), α j • q (u (k - j.1)) := by
  rw [aagConsStep_def, affineComb_def]

/-- Equivalence between `aagConsStep` and undamped `andersonStep`. -/
theorem aagConsStep_eq_andersonStep (q : E → E) (u : ℕ → E) (m k : ℕ)
    (α : Fin (min k m + 1) → ℝ) :
    aagConsStep q u m k α = andersonStep q (andersonWindow u m k) α 1 := by
  rw [aagConsStep_def, andersonStep_one_eq_affineComb]
  rfl

/-- Exact bridge between constrained (`aagConsStep`) and unconstrained (`aagStep`) updates. -/
theorem aagConsStep_aaUnconstrainedToWeight (q : E → E) (u : ℕ → E) (m k : ℕ)
    (ξ : Fin (min k m) → ℝ) :
    aagConsStep q u m k (aaUnconstrainedToWeight ξ) = aagStep q u m k ξ := by
  rw [aagConsStep_def, affineComb_aaUnconstrainedToWeight, aagStep_apply]
  rfl

end AAgSteps

section AAgDualMinimizers

variable {E Vh : Type*} [AddCommGroup Vh] [Module ℝ Vh]

/-- Unconstrained `AAg` optimality predicate specialized to `dualFormNorm A`. -/
def IsAAgDualMinimizer (A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ) (g : E → Vh →ₗ[ℝ] ℝ) (q : E → E) (u : ℕ → E)
    (m k : ℕ) (ξ : Fin (min k m) → ℝ) : Prop :=
  IsAAgMinimizerWith (dualFormNorm A) g q u m k ξ

/-- Defining equivalence unfolding `IsAAgDualMinimizer`. -/
@[simp, grind =]
theorem isAAgDualMinimizer_iff {A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} {g : E → Vh →ₗ[ℝ] ℝ} {q : E → E}
    {u : ℕ → E} {m k : ℕ} {ξ : Fin (min k m) → ℝ} :
    IsAAgDualMinimizer A g q u m k ξ ↔
      ∀ ξ' : Fin (min k m) → ℝ,
        dualFormNorm A (aagUnconstrainedResidualComb g q u m k ξ) ^ 2 ≤
          dualFormNorm A (aagUnconstrainedResidualComb g q u m k ξ') ^ 2 := by rfl

/-- Constrained `AAg` optimality predicate specialized to `dualFormNorm A`. -/
def IsAAgConsDualMinimizer (A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ) (g : E → Vh →ₗ[ℝ] ℝ) (q : E → E)
    (u : ℕ → E) (m k : ℕ) (α : Fin (min k m + 1) → ℝ) : Prop :=
  IsAAgConsMinimizerWith (dualFormNorm A) g q u m k α

/-- Defining equivalence unfolding `IsAAgConsDualMinimizer`. -/
@[simp, grind =]
theorem isAAgConsDualMinimizer_iff {A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} {g : E → Vh →ₗ[ℝ] ℝ} {q : E → E}
    {u : ℕ → E} {m k : ℕ} {α : Fin (min k m + 1) → ℝ} :
    IsAAgConsDualMinimizer A g q u m k α ↔
      IsAffineWeight α ∧
        ∀ α' : Fin (min k m + 1) → ℝ, IsAffineWeight α' →
          dualFormNorm A (aagConstrainedResidualComb g q u m k α) ^ 2 ≤
            dualFormNorm A (aagConstrainedResidualComb g q u m k α') ^ 2 := by rfl

/-- Every dual-norm constrained `AAg` minimizer has unit sum. -/
theorem IsAAgConsDualMinimizer.isAffineWeight {A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} {g : E → Vh →ₗ[ℝ] ℝ}
    {q : E → E} {u : ℕ → E} {m k : ℕ} {α : Fin (min k m + 1) → ℝ}
    (hα : IsAAgConsDualMinimizer A g q u m k α) : IsAffineWeight α := hα.1

/-- Unsquared `dualFormNorm` optimality of a constrained `AAg` dual minimizer. -/
theorem IsAAgConsDualMinimizer.dualFormNorm_le {A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} {g : E → Vh →ₗ[ℝ] ℝ}
    {q : E → E} {u : ℕ → E} {m k : ℕ} {α : Fin (min k m + 1) → ℝ}
    (hα : IsAAgConsDualMinimizer A g q u m k α) {α' : Fin (min k m + 1) → ℝ}
    (hα' : IsAffineWeight α') :
    dualFormNorm A (aagConstrainedResidualComb g q u m k α) ≤
      dualFormNorm A (aagConstrainedResidualComb g q u m k α') :=
  IsAAgConsMinimizerWith.le_of_nonneg (dualFormNorm_nonneg A) hα hα'

/-- A constrained `AAg` dual minimizer achieves dual norm at most `‖g(q(u_k))‖_{A⁻¹}`. -/
theorem IsAAgConsDualMinimizer.dualFormNorm_le_picard {A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ}
    {g : E → Vh →ₗ[ℝ] ℝ} {q : E → E} {u : ℕ → E} {m k : ℕ} {α : Fin (min k m + 1) → ℝ}
    (hα : IsAAgConsDualMinimizer A g q u m k α) :
    dualFormNorm A (aagConstrainedResidualComb g q u m k α) ≤ dualFormNorm A (g (q (u k))) :=
  IsAAgConsMinimizerWith.le_zero_of_nonneg (dualFormNorm_nonneg A) hα

/-- Equivalence between `IsAAgDualMinimizer` and `IsAAgConsDualMinimizer`. -/
theorem isAAgDualMinimizer_iff_isAAgConsDualMinimizer (A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ)
    (g : E → Vh →ₗ[ℝ] ℝ) (q : E → E) (u : ℕ → E) (m k : ℕ) (ξ : Fin (min k m) → ℝ) :
    IsAAgDualMinimizer A g q u m k ξ ↔
      IsAAgConsDualMinimizer A g q u m k (aaUnconstrainedToWeight ξ) :=
  isAAgMinimizerWith_iff_isAAgConsMinimizerWith (dualFormNorm A) g q u m k ξ

/-- Existence of a constrained `AAg` minimizer in `dualFormNorm A` when `Vh` is
finite-dimensional. -/
theorem exists_isAAgConsDualMinimizer_of_finiteDimensional [FiniteDimensional ℝ Vh]
    {A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} (hA : IsInnerProductForm A) (g : E → Vh →ₗ[ℝ] ℝ) (q : E → E)
    (u : ℕ → E) (m k : ℕ) :
    ∃ α : Fin (min k m + 1) → ℝ, IsAAgConsDualMinimizer A g q u m k α := by
  obtain ⟨α, hα⟩ := exists_isAAgConsMinimizer (isInnerProductForm_finiteDimDualForm hA) g q u m k
  refine ⟨α, hα.1, fun α' hα' ↦ ?_⟩
  have h := hα.2 α' hα'
  rwa [formNorm_finiteDimDualForm_eq hA, formNorm_finiteDimDualForm_eq hA] at h

/-- Existence of an unconstrained `AAg` minimizer in `dualFormNorm A` when `Vh` is
finite-dimensional. -/
theorem exists_isAAgDualMinimizer_of_finiteDimensional [FiniteDimensional ℝ Vh]
    {A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} (hA : IsInnerProductForm A) (g : E → Vh →ₗ[ℝ] ℝ) (q : E → E)
    (u : ℕ → E) (m k : ℕ) :
    ∃ ξ : Fin (min k m) → ℝ, IsAAgDualMinimizer A g q u m k ξ := by
  obtain ⟨α, hα⟩ := exists_isAAgConsDualMinimizer_of_finiteDimensional hA g q u m k
  refine ⟨aaWeightToUnconstrained α,
    (isAAgDualMinimizer_iff_isAAgConsDualMinimizer A g q u m k _).mpr ?_⟩
  rwa [aaUnconstrainedToWeight_aaWeightToUnconstrained hα.1]

end AAgDualMinimizers

private theorem aagConstrainedResidualComb_toLinearMap {E H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] (g : E → StrongDual ℝ H) (q : E → E) (u : ℕ → E) (m k : ℕ)
    (α : Fin (min k m + 1) → ℝ) :
    aagConstrainedResidualComb (fun x ↦ (g x).toLinearMap) q u m k α =
      (aagConstrainedResidualComb g q u m k α).toLinearMap := by
  ext v
  simp only [aagConstrainedResidualComb_apply, ContinuousLinearMap.coe_coe,
    LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, sum_apply, smul_apply]

/-- Existence of a constrained `AAg` minimizer in `dualFormNorm A` for continuous dual residuals
`g : E → StrongDual ℝ H` on a Hilbert space `H` with `A`-equivalent norm. -/
theorem exists_isAAgConsDualMinimizer_hilbert {E H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {A : H →ₗ[ℝ] H →ₗ[ℝ] ℝ} (hA : IsInnerProductForm A)
    {c C : ℝ} (hc : 0 < c) (hlo : ∀ v : H, c * ‖v‖ ≤ formNorm A v)
    (hhi : ∀ v : H, formNorm A v ≤ C * ‖v‖) (g : E → StrongDual ℝ H) (q : E → E) (u : ℕ → E)
    (m k : ℕ) :
    ∃ α : Fin (min k m + 1) → ℝ,
      IsAAgConsDualMinimizer A (fun x ↦ (g x).toLinearMap) q u m k α := by
  obtain ⟨α, hα⟩ :=
    exists_isAAgConsMinimizer (isInnerProductForm_hilbertDualForm hA hc hlo hhi) g q u m k
  refine ⟨α, hα.1, fun α' hα' ↦ ?_⟩
  have h := hα.2 α' hα'
  rw [formNorm_hilbertDualForm_eq hA hc hlo hhi, formNorm_hilbertDualForm_eq hA hc hlo hhi,
    ← aagConstrainedResidualComb_toLinearMap, ← aagConstrainedResidualComb_toLinearMap] at h
  exact h

/-- Existence of an unconstrained `AAg` minimizer in `dualFormNorm A` for continuous dual
residuals `g : E → StrongDual ℝ H` on a Hilbert space `H` with `A`-equivalent norm. -/
theorem exists_isAAgDualMinimizer_hilbert {E H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {A : H →ₗ[ℝ] H →ₗ[ℝ] ℝ} (hA : IsInnerProductForm A)
    {c C : ℝ} (hc : 0 < c) (hlo : ∀ v : H, c * ‖v‖ ≤ formNorm A v)
    (hhi : ∀ v : H, formNorm A v ≤ C * ‖v‖) (g : E → StrongDual ℝ H) (q : E → E) (u : ℕ → E)
    (m k : ℕ) :
    ∃ ξ : Fin (min k m) → ℝ,
      IsAAgDualMinimizer A (fun x ↦ (g x).toLinearMap) q u m k ξ := by
  obtain ⟨α, hα⟩ := exists_isAAgConsDualMinimizer_hilbert hA hc hlo hhi g q u m k
  refine ⟨aaWeightToUnconstrained α,
    (isAAgDualMinimizer_iff_isAAgConsDualMinimizer A _ q u m k _).mpr ?_⟩
  rwa [aaUnconstrainedToWeight_aaWeightToUnconstrained hα.1]

section AAgTrajectories

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Full unconstrained `AAg(m)` trajectory predicate under `formNorm Bg`. -/
def IsAAgTrajectory {G : Type*} [AddCommGroup G] [Module ℝ G] (Bg : G →ₗ[ℝ] G →ₗ[ℝ] ℝ)
    (g : E → G) (q : E → E) (m : ℕ) (u : ℕ → E) (ξ : ∀ k : ℕ, Fin (min k m) → ℝ) : Prop :=
  ∀ k : ℕ, IsAAgMinimizer Bg g q u m k (ξ k) ∧ u (k + 1) = aagStep q u m k (ξ k)

/-- Defining equivalence unfolding `IsAAgTrajectory`. -/
@[simp, grind =]
theorem isAAgTrajectory_iff {G : Type*} [AddCommGroup G] [Module ℝ G] {Bg : G →ₗ[ℝ] G →ₗ[ℝ] ℝ}
    {g : E → G} {q : E → E} {m : ℕ} {u : ℕ → E} {ξ : ∀ k : ℕ, Fin (min k m) → ℝ} :
    IsAAgTrajectory Bg g q m u ξ ↔
      ∀ k : ℕ, IsAAgMinimizer Bg g q u m k (ξ k) ∧ u (k + 1) = aagStep q u m k (ξ k) := by rfl

/-- Full constrained `AAg(m)` trajectory predicate under `formNorm Bg`. -/
def IsAAgConsTrajectory {G : Type*} [AddCommGroup G] [Module ℝ G] (Bg : G →ₗ[ℝ] G →ₗ[ℝ] ℝ)
    (g : E → G) (q : E → E) (m : ℕ) (u : ℕ → E)
    (α : ∀ k : ℕ, Fin (min k m + 1) → ℝ) : Prop :=
  ∀ k : ℕ, IsAAgConsMinimizer Bg g q u m k (α k) ∧ u (k + 1) = aagConsStep q u m k (α k)

/-- Defining equivalence unfolding `IsAAgConsTrajectory`. -/
@[simp, grind =]
theorem isAAgConsTrajectory_iff {G : Type*} [AddCommGroup G] [Module ℝ G]
    {Bg : G →ₗ[ℝ] G →ₗ[ℝ] ℝ} {g : E → G} {q : E → E} {m : ℕ} {u : ℕ → E}
    {α : ∀ k : ℕ, Fin (min k m + 1) → ℝ} :
    IsAAgConsTrajectory Bg g q m u α ↔
      ∀ k : ℕ, IsAAgConsMinimizer Bg g q u m k (α k) ∧ u (k + 1) = aagConsStep q u m k (α k) := by
  rfl

/-- Full unconstrained `AAg(m)` trajectory predicate under `dualFormNorm A`. -/
def IsAAgDualTrajectory {Vh : Type*} [AddCommGroup Vh] [Module ℝ Vh]
    (A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ) (g : E → Vh →ₗ[ℝ] ℝ) (q : E → E) (m : ℕ) (u : ℕ → E)
    (ξ : ∀ k : ℕ, Fin (min k m) → ℝ) : Prop :=
  ∀ k : ℕ, IsAAgDualMinimizer A g q u m k (ξ k) ∧ u (k + 1) = aagStep q u m k (ξ k)

/-- Defining equivalence unfolding `IsAAgDualTrajectory`. -/
@[simp, grind =]
theorem isAAgDualTrajectory_iff {Vh : Type*} [AddCommGroup Vh] [Module ℝ Vh]
    {A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} {g : E → Vh →ₗ[ℝ] ℝ} {q : E → E} {m : ℕ} {u : ℕ → E}
    {ξ : ∀ k : ℕ, Fin (min k m) → ℝ} :
    IsAAgDualTrajectory A g q m u ξ ↔
      ∀ k : ℕ, IsAAgDualMinimizer A g q u m k (ξ k) ∧ u (k + 1) = aagStep q u m k (ξ k) := by
  rfl

/-- Full constrained `AAg(m)` trajectory predicate under `dualFormNorm A`. -/
def IsAAgConsDualTrajectory {Vh : Type*} [AddCommGroup Vh] [Module ℝ Vh]
    (A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ) (g : E → Vh →ₗ[ℝ] ℝ) (q : E → E) (m : ℕ) (u : ℕ → E)
    (α : ∀ k : ℕ, Fin (min k m + 1) → ℝ) : Prop :=
  ∀ k : ℕ, IsAAgConsDualMinimizer A g q u m k (α k) ∧ u (k + 1) = aagConsStep q u m k (α k)

/-- Defining equivalence unfolding `IsAAgConsDualTrajectory`. -/
@[simp, grind =]
theorem isAAgConsDualTrajectory_iff {Vh : Type*} [AddCommGroup Vh] [Module ℝ Vh]
    {A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} {g : E → Vh →ₗ[ℝ] ℝ} {q : E → E} {m : ℕ} {u : ℕ → E}
    {α : ∀ k : ℕ, Fin (min k m + 1) → ℝ} :
    IsAAgConsDualTrajectory A g q m u α ↔
      ∀ k : ℕ,
        IsAAgConsDualMinimizer A g q u m k (α k) ∧ u (k + 1) = aagConsStep q u m k (α k) := by
  rfl

/-- Exact trajectory equivalence between unconstrained (`IsAAgTrajectory`) and constrained
(`IsAAgConsTrajectory`) `AAg`. -/
theorem isAAgTrajectory_iff_isAAgConsTrajectory {G : Type*} [AddCommGroup G] [Module ℝ G]
    (Bg : G →ₗ[ℝ] G →ₗ[ℝ] ℝ) (g : E → G) (q : E → E) (m : ℕ) (u : ℕ → E)
    (ξ : ∀ k : ℕ, Fin (min k m) → ℝ) :
    IsAAgTrajectory Bg g q m u ξ ↔
      IsAAgConsTrajectory Bg g q m u (fun k ↦ aaUnconstrainedToWeight (ξ k)) := by
  refine forall_congr' fun k ↦ and_congr ?_ ?_
  · exact isAAgMinimizer_iff_isAAgConsMinimizer Bg g q u m k (ξ k)
  · rw [aagConsStep_aaUnconstrainedToWeight]

/-- Exact trajectory equivalence between unconstrained (`IsAAgDualTrajectory`) and constrained
(`IsAAgConsDualTrajectory`) `AAg` in `dualFormNorm A`. -/
theorem isAAgDualTrajectory_iff_isAAgConsDualTrajectory {Vh : Type*} [AddCommGroup Vh]
    [Module ℝ Vh] (A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ) (g : E → Vh →ₗ[ℝ] ℝ) (q : E → E) (m : ℕ)
    (u : ℕ → E) (ξ : ∀ k : ℕ, Fin (min k m) → ℝ) :
    IsAAgDualTrajectory A g q m u ξ ↔
      IsAAgConsDualTrajectory A g q m u (fun k ↦ aaUnconstrainedToWeight (ξ k)) := by
  refine forall_congr' fun k ↦ and_congr ?_ ?_
  · exact isAAgDualMinimizer_iff_isAAgConsDualMinimizer A g q u m k (ξ k)
  · rw [aagConsStep_aaUnconstrainedToWeight]

end AAgTrajectories

end AlgorithmsThreeAndFour

/-! ### Non-vacuity positive and negative witnesses on `ℝ` for `AAg` -/

section AAgRealWitnesses

private def realAAgWeights : ∀ k : ℕ, Fin (min k 1) → ℝ
  | 0 => Fin.elim0
  | 1 => fun _ ↦ 1
  | _ + 2 => 0

private theorem formNorm_mul_real_aag (c : ℝ) : formNorm (LinearMap.mul ℝ ℝ) c = |c| := by
  rw [formNorm_def]; change Real.sqrt (c * c) = |c|; rw [← sq, Real.sqrt_sq_eq_abs]

private theorem aagUnconstrainedResidualComb_mul_real (g₀ : ℝ → ℝ) (q : ℝ → ℝ) (u : ℕ → ℝ)
    (m k : ℕ) (ξ : Fin (min k m) → ℝ) :
    aagUnconstrainedResidualComb (fun x ↦ LinearMap.mul ℝ ℝ (g₀ x)) q u m k ξ =
      LinearMap.mul ℝ ℝ (aagUnconstrainedResidualComb g₀ q u m k ξ) := by
  simp only [aagUnconstrainedResidualComb_apply, map_add, map_sum, map_smul, map_sub]

private theorem sum_fin_min_zero_aag {M : Type*} [AddCommMonoid M] (f : Fin (min 0 1) → M) :
    ∑ i : Fin (min 0 1), f i = 0 :=
  Finset.sum_eq_zero fun i _ ↦
    False.elim (Nat.not_lt_zero i.1 (lt_of_lt_of_eq i.2 (Nat.zero_min 1)))

private theorem sum_fin_min_one_aag {M : Type*} [AddCommMonoid M] (f : Fin (min 1 1) → M) :
    ∑ i : Fin (min 1 1), f i = f ⟨0, by decide⟩ := by
  have h : Finset.univ = ({⟨0, by decide⟩} : Finset (Fin (min 1 1))) := by
    ext i
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff, Fin.ext_iff]
    have hi := i.2
    have hm : min 1 1 = 1 := by decide
    omega
  rw [h, Finset.sum_singleton]

private theorem realAAg_step_eq : ∀ k : ℕ,
    halvingTrajectorySeq (k + 1) =
      aagStep (fun x : ℝ ↦ x / 2) halvingTrajectorySeq 1 k (realAAgWeights k)
  | 0 => by
    rw [aagStep_apply, sum_fin_min_zero_aag, add_zero, halvingTrajectorySeq_zero,
      halvingTrajectorySeq_one]; norm_num
  | 1 => by
    rw [aagStep_apply, sum_fin_min_one_aag]
    simp only [halvingTrajectorySeq_add_two, halvingTrajectorySeq_one, realAAgWeights, one_smul]
    norm_num [halvingTrajectorySeq_zero]
  | k + 2 => by
    simp only [aagStep_apply, halvingTrajectorySeq_add_two, realAAgWeights, Pi.zero_apply,
      zero_smul, Finset.sum_const_zero, add_zero]; norm_num

private theorem realAAg_residual_eq_zero : ∀ k : ℕ,
    aagUnconstrainedResidualComb (fun x : ℝ ↦ x) (fun x : ℝ ↦ x / 2) halvingTrajectorySeq 1
      (k + 1) (realAAgWeights (k + 1)) = 0
  | 0 => by
    rw [aagUnconstrainedResidualComb_apply, sum_fin_min_one_aag]
    simp only [realAAgWeights, one_smul]
    norm_num [halvingTrajectorySeq_zero, halvingTrajectorySeq_one]
  | k + 1 => by
    simp only [aagUnconstrainedResidualComb_apply, halvingTrajectorySeq_add_two, realAAgWeights,
      Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero]; norm_num

private theorem isAAgTrajectory_real_halving :
    IsAAgTrajectory (LinearMap.mul ℝ ℝ) (fun x : ℝ ↦ x) (fun x : ℝ ↦ x / 2) 1
      halvingTrajectorySeq realAAgWeights := by
  intro k; refine ⟨?_, realAAg_step_eq k⟩
  cases k with
  | zero =>
    intro ξ'
    rw [aagUnconstrainedResidualComb_apply, aagUnconstrainedResidualComb_apply,
      sum_fin_min_zero_aag, sum_fin_min_zero_aag]
  | succ k =>
    intro ξ'; rw [realAAg_residual_eq_zero k, formNorm_zero]; norm_num; exact sq_nonneg _

private theorem isAAgDualTrajectory_real_halving :
    IsAAgDualTrajectory (LinearMap.mul ℝ ℝ) (fun x : ℝ ↦ LinearMap.mul ℝ ℝ x)
      (fun x : ℝ ↦ x / 2) 1 halvingTrajectorySeq realAAgWeights := by
  intro k; refine ⟨?_, realAAg_step_eq k⟩
  cases k with
  | zero =>
    intro ξ'
    rw [aagUnconstrainedResidualComb_apply, aagUnconstrainedResidualComb_apply,
      sum_fin_min_zero_aag, sum_fin_min_zero_aag]
  | succ k =>
    intro ξ'
    rw [aagUnconstrainedResidualComb_mul_real, realAAg_residual_eq_zero k, map_zero,
      dualFormNorm_zero]
    norm_num; exact sq_nonneg _

/-- Positive non-vacuity witness for `IsAAgTrajectory`, `IsAAgConsTrajectory`, and
`IsAAgConsDualTrajectory` on `ℝ`. -/
theorem exists_isAAgTrajectory_real :
    ∃ (u : ℕ → ℝ) (ξ : ∀ k : ℕ, Fin (min k 1) → ℝ),
      IsAAgTrajectory (LinearMap.mul ℝ ℝ) (fun x : ℝ ↦ x) (fun x : ℝ ↦ x / 2) 1 u ξ ∧
        IsAAgConsTrajectory (LinearMap.mul ℝ ℝ) (fun x : ℝ ↦ x) (fun x : ℝ ↦ x / 2) 1 u
          (fun k ↦ aaUnconstrainedToWeight (ξ k)) ∧
        IsAAgConsDualTrajectory (LinearMap.mul ℝ ℝ) (fun x : ℝ ↦ LinearMap.mul ℝ ℝ x)
          (fun x : ℝ ↦ x / 2) 1 u (fun k ↦ aaUnconstrainedToWeight (ξ k)) :=
  ⟨halvingTrajectorySeq, realAAgWeights, isAAgTrajectory_real_halving,
    (isAAgTrajectory_iff_isAAgConsTrajectory _ _ _ _ _ _).mp isAAgTrajectory_real_halving,
    (isAAgDualTrajectory_iff_isAAgConsDualTrajectory _ _ _ _ _ _).mp
      isAAgDualTrajectory_real_halving⟩

/-- Negative non-vacuity witness: `0` is not an `AAg` minimizer on `halvingTrajectorySeq` at
`k = 1`, and constant `2` is never a constrained `AAg(1)` trajectory for `x ↦ x / 2`. -/
theorem not_isAAg_real_examples (α : ∀ k : ℕ, Fin (min k 1 + 1) → ℝ) :
    ¬ IsAAgMinimizer (LinearMap.mul ℝ ℝ) (fun x : ℝ ↦ x) (fun x : ℝ ↦ x / 2)
        halvingTrajectorySeq 1 1 0 ∧
      ¬ IsAAgConsTrajectory (LinearMap.mul ℝ ℝ) (fun x : ℝ ↦ x) (fun x : ℝ ↦ x / 2) 1
        (fun _ : ℕ ↦ (2 : ℝ)) α := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hle := h (realAAgWeights 1)
    have hlhs : aagUnconstrainedResidualComb (fun x : ℝ ↦ x) (fun x : ℝ ↦ x / 2)
        halvingTrajectorySeq 1 1 0 = 1 / 2 := by
      simp only [aagUnconstrainedResidualComb_apply, halvingTrajectorySeq_one, Pi.zero_apply,
        zero_smul, Finset.sum_const_zero, add_zero]
    rw [hlhs, realAAg_residual_eq_zero 0, formNorm_mul_real_aag, formNorm_zero] at hle
    norm_num at hle
  · have hstep := (h 0).2
    rw [aagConsStep_apply] at hstep
    simp only [show (2 : ℝ) / 2 = 1 by norm_num, smul_eq_mul, mul_one,
      isAffineWeight_iff.mp (h 0).1.1] at hstep
    norm_num at hstep

end AAgRealWitnesses

end Papers.arxiv_2605_17664

end
