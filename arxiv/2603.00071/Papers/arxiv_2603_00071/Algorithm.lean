module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manohar Choudhary, Triloki Nath, Ram K.
   Pandey, "A Generalized Heron-Waist Problem: Optimality Conditions and Convergence Analysis",
   arXiv:2603.00071, https://arxiv.org/abs/2603.00071. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.ProjectedSubgradient
public import Papers.arxiv_2603_00071.Optimality

import PaperLib.Optimization.FirstOrder.QuasiFejer
import Mathlib.Analysis.PSeries
import Papers.arxiv_2603_00071.Existence

/-!
# Projected Subgradient Algorithm and Convergence Analysis for the GHWP

This module formalizes Section 4 (Computational Algorithms: Remark 4.1, Theorem 4.2, and
Algorithm 1, lines 1222–1431 of `Heron_Waist_Final.tex`,
`arXiv:2603.00071v1`) for the Generalized Heron–Waist Problem (GHWP).

## Main declarations

- **Explicit subgradient & uniform bound**: `Papers.arxiv_2603_00071.ghwpChainSubgrad`,
  `Papers.arxiv_2603_00071.ghwpChainSubgrad_def`,
  `Papers.arxiv_2603_00071.ghwpChainSubgrad_apply`, `Papers.arxiv_2603_00071.ghwpHubSubgrad`,
  `Papers.arxiv_2603_00071.ghwpHubSubgrad_def`, `Papers.arxiv_2603_00071.ghwpHubSubgrad_apply`,
  `Papers.arxiv_2603_00071.ghwpSubgrad`, `Papers.arxiv_2603_00071.ghwpSubgrad_def`,
  `Papers.arxiv_2603_00071.ghwpSubgrad_fst_apply`,
  `Papers.arxiv_2603_00071.ghwpSubgrad_withLp_fst_apply`,
  `Papers.arxiv_2603_00071.ghwpSubgrad_snd`, `Papers.arxiv_2603_00071.ghwpSubgrad_withLp_snd`,
  `Papers.arxiv_2603_00071.ghwpSubgradBound`, `Papers.arxiv_2603_00071.ghwpSubgradBound_def`,
  `Papers.arxiv_2603_00071.ghwpSubgradBound_nonneg`,
  `Papers.arxiv_2603_00071.norm_ghwpChainSubgrad_le_add`,
  `Papers.arxiv_2603_00071.norm_ghwpChainSubgrad_le`,
  `Papers.arxiv_2603_00071.norm_ghwpHubSubgrad_le`,
  `Papers.arxiv_2603_00071.norm_ghwpSubgrad_le`,
  `Papers.arxiv_2603_00071.lipschitzWith_ghwpObj`,
  `Papers.arxiv_2603_00071.hasBoundedSubgradOn_ghwpObj`,
  `Papers.arxiv_2603_00071.ghwpSubgrad_eq_ghwpGrad_of_ne`,
  `Papers.arxiv_2603_00071.ghwpSubgrad_eq_ghwpGrad`,
  `Papers.arxiv_2603_00071.ghwpSubgrad_mem_hilbertSubdiff_of_ne`,
  `Papers.arxiv_2603_00071.ghwpSubgrad_mem_hilbertSubdiff`.
- **Projected Subgradient Algorithm & convergence**: `Papers.arxiv_2603_00071.psaIter`,
  `Papers.arxiv_2603_00071.psaIter_zero`, `Papers.arxiv_2603_00071.psaIter_succ`,
  `Papers.arxiv_2603_00071.psaBestVal`, `Papers.arxiv_2603_00071.psaBestVal_def`,
  `Papers.arxiv_2603_00071.psaBestVal_zero`, `Papers.arxiv_2603_00071.psaBestVal_of_pos`,
  `Papers.arxiv_2603_00071.psaBestVal_le`, `Papers.arxiv_2603_00071.exists_lt_eq_psaBestVal`,
  `Papers.arxiv_2603_00071.psaBestVal_antitone`,
  `Papers.arxiv_2603_00071.psaIter_mem_ghwpFeasible`,
  `Papers.arxiv_2603_00071.psa_one_step_ineq`, `Papers.arxiv_2603_00071.sum_mul_sub_opt_le`,
  `Papers.arxiv_2603_00071.tendsto_norm_sq_of_quasiFejer`,
  `Papers.arxiv_2603_00071.psa_convergence`.
- **Harmonic step size & Algorithm 1**: `Papers.arxiv_2603_00071.harmonicStep`,
  `Papers.arxiv_2603_00071.harmonicStep_def`, `Papers.arxiv_2603_00071.harmonicStep_apply`,
  `Papers.arxiv_2603_00071.harmonicStep_pos`,
  `Papers.arxiv_2603_00071.not_summable_harmonicStep`,
  `Papers.arxiv_2603_00071.summable_harmonicStep_sq`,
  `Papers.arxiv_2603_00071.psa_convergence_harmonic`, `Papers.arxiv_2603_00071.psaLoop`,
  `Papers.arxiv_2603_00071.psaLoop_zero`, `Papers.arxiv_2603_00071.psaLoop_succ`,
  `Papers.arxiv_2603_00071.psaRun`, `Papers.arxiv_2603_00071.psaRun_def`,
  `Papers.arxiv_2603_00071.psaRun_eq_psaIter`,
  `Papers.arxiv_2603_00071.psaRun_mem_ghwpFeasible`, `Papers.arxiv_2603_00071.psaRun_obj_eq`,
  `Papers.arxiv_2603_00071.psaRun_obj_le_init`,
  `Papers.arxiv_2603_00071.psaBestVal_le_psaRun_obj`.

## Source correspondence

Anchored to Section 4 (`\label{algorithms}`, lines 1222–1431) of
`Heron_Waist_Final.tex`:
- `\label{rem:subgrad_bound}` (`\eqref{eq:ga}`–`\eqref{eq:gx}`):
  `Papers.arxiv_2603_00071.ghwpChainSubgrad`, `Papers.arxiv_2603_00071.ghwpHubSubgrad`,
  `Papers.arxiv_2603_00071.ghwpSubgrad`, `Papers.arxiv_2603_00071.ghwpSubgradBound`,
  `Papers.arxiv_2603_00071.norm_ghwpChainSubgrad_le`,
  `Papers.arxiv_2603_00071.norm_ghwpHubSubgrad_le`,
  `Papers.arxiv_2603_00071.norm_ghwpSubgrad_le`,
  `Papers.arxiv_2603_00071.lipschitzWith_ghwpObj`,
  `Papers.arxiv_2603_00071.hasBoundedSubgradOn_ghwpObj`,
  `Papers.arxiv_2603_00071.ghwpSubgrad_eq_ghwpGrad_of_ne`,
  `Papers.arxiv_2603_00071.ghwpSubgrad_mem_hilbertSubdiff`.
- `\eqref{eq:psa_update}`, `\eqref{eq:sum_bound}`, and `\label{thm:psa_convergence}` (Theorem 4.2):
  `Papers.arxiv_2603_00071.psaIter`, `Papers.arxiv_2603_00071.psaBestVal`,
  `Papers.arxiv_2603_00071.psa_one_step_ineq`, `Papers.arxiv_2603_00071.sum_mul_sub_opt_le`,
  `Papers.arxiv_2603_00071.tendsto_norm_sq_of_quasiFejer`,
  `Papers.arxiv_2603_00071.psa_convergence`.
- `\label{alg:psa_ghwp}` (Algorithm 1, lines 1377–1430):
  `Papers.arxiv_2603_00071.harmonicStep`, `Papers.arxiv_2603_00071.psa_convergence_harmonic`,
  `Papers.arxiv_2603_00071.psaLoop`, `Papers.arxiv_2603_00071.psaRun`,
  `Papers.arxiv_2603_00071.psaRun_mem_ghwpFeasible`, `Papers.arxiv_2603_00071.psaRun_obj_eq`,
  `Papers.arxiv_2603_00071.psaRun_obj_le_init`,
  `Papers.arxiv_2603_00071.psaBestVal_le_psaRun_obj`.

## Formalization notes

- **Boundary case `m = 1` in `\eqref{eq:ga}` and `\label{thm:psa_convergence}`**: Because cyclic
  indexing identifies `i + 1 = i` when `m = 1`, the nondegeneracy condition
  `a_i ≠ a_{i-1} ∧ a_i ≠ a_{i+1} ∧ a_i ≠ x` in `\eqref{eq:ga}` fails identically for `m = 1`,
  forcing `ghwpChainSubgrad ρ ω u 0 = 0`, which is not a subgradient of `ghwpObj` when `ω 0 > 0`.
  Making `hm : 2 ≤ m` explicit ensures `i ≠ i + 1` in `Fin m`, so pairwise disjointness implies
  `ghwpSubgrad ρ ω u ∈ Optimization.hilbertSubdiff (ghwpObj ρ ω) u` on `ghwpFeasible C S`.
- **Feasible initialization in `\label{thm:psa_convergence}`**: The source statement of
  Theorem 4.2 leaves `u₀ ∈ Ω` tacit (whereas Algorithm 1 specifies `u^(0) ∈ Ω` explicitly);
  `hu₀ : u₀ ∈ ghwpFeasible C S` is made explicit here so `u₀` has no colliding coordinates for
  `ghwpSubgrad` and cannot fall below `ghwpOptVal` in `psaBestVal`.
- **Weight nonnegativity**: Theorem 4.2 states `ρ_i > 0` and
  `ω_i > 0`; `Papers.arxiv_2603_00071.psa_convergence` generalizes `0 < ρ` to `hρ : ∀ i, 0 ≤ ρ i`,
  matching the existence corollary `Papers.arxiv_2603_00071.exists_isGHWPOptimal_of_pos_omega`.
- **Algorithm 1 indexing**: Algorithm 1 initializes `u_best ← u^(0)` and iterates
  `k = 1, ..., K_max` over `u^(k)` with `α_k = 1 / k` without computing `u^(1)` before the loop,
  and omits an explicit return after loop exhaustion. `Papers.arxiv_2603_00071.psaLoop` and
  `Papers.arxiv_2603_00071.psaRun` formalize the 0-based loop (`k = 0, ..., K_max - 1`) starting
  at `u₀` with `harmonicStep k = 1 / (k + 1)` and return `(u_best, J_best)` on both early
  stopping and loop completion.
-/

public section

open Filter Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2603_00071

/-! ### Explicit subgradient and uniform bound -/

section ExplicitSubgradient

/-- Explicit chain-coordinate subgradient formula matching the piecewise rule for `g_{a_i}`:
returns `ghwpChainForce ρ ω u i` when `a_i ≠ a_{i-1}`, `a_i ≠ a_{i+1}`, and `a_i ≠ x`, and `0`
otherwise. -/
@[expose] noncomputable def ghwpChainSubgrad {m : ℕ} [NeZero m] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (ρ ω : Fin m → ℝ) (u : GHWPPoint m E) (i : Fin m) : E :=
  @ite E
    (u.ofLp.1 i ≠ u.ofLp.1 (i - 1) ∧ u.ofLp.1 i ≠ u.ofLp.1 (i + 1) ∧ u.ofLp.1 i ≠ u.ofLp.2)
    (Classical.propDecidable _) (ghwpChainForce ρ ω u i) 0

/-- Definitional unfolding of `Papers.arxiv_2603_00071.ghwpChainSubgrad`. -/
theorem ghwpChainSubgrad_def {m : ℕ} [NeZero m] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (ρ ω : Fin m → ℝ) (u : GHWPPoint m E) (i : Fin m) :
    ghwpChainSubgrad ρ ω u i =
      @ite E
        (u.ofLp.1 i ≠ u.ofLp.1 (i - 1) ∧ u.ofLp.1 i ≠ u.ofLp.1 (i + 1) ∧ u.ofLp.1 i ≠ u.ofLp.2)
        (Classical.propDecidable _) (ghwpChainForce ρ ω u i) 0 := rfl

/-- Evaluation formula for `Papers.arxiv_2603_00071.ghwpChainSubgrad` on `ghwpMk a x`. -/
@[simp, grind =]
theorem ghwpChainSubgrad_apply {m : ℕ} [NeZero m] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (ρ ω : Fin m → ℝ) (a : Fin m → E) (x : E) (i : Fin m) :
    ghwpChainSubgrad ρ ω (ghwpMk a x) i =
      @ite E (a i ≠ a (i - 1) ∧ a i ≠ a (i + 1) ∧ a i ≠ x) (Classical.propDecidable _)
        (ghwpChainForce ρ ω (ghwpMk a x) i) 0 := by
  rw [ghwpChainSubgrad_def, ghwpMk_fst_apply, ghwpMk_fst_apply, ghwpMk_fst_apply, ghwpMk_snd]

/-- Explicit hub-coordinate subgradient formula:
`∑ i, (if x ≠ a_i then ω_i • (‖x - a_i‖⁻¹ • (x - a_i)) else 0)`. -/
@[expose] noncomputable def ghwpHubSubgrad {m : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (ω : Fin m → ℝ) (u : GHWPPoint m E) : E :=
  ∑ i : Fin m, @ite E (u.ofLp.2 ≠ u.ofLp.1 i) (Classical.propDecidable _)
    (ω i • (‖u.ofLp.2 - u.ofLp.1 i‖⁻¹ • (u.ofLp.2 - u.ofLp.1 i))) 0

/-- Definitional unfolding of `Papers.arxiv_2603_00071.ghwpHubSubgrad`. -/
theorem ghwpHubSubgrad_def {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ω : Fin m → ℝ) (u : GHWPPoint m E) :
    ghwpHubSubgrad ω u =
      ∑ i : Fin m, @ite E (u.ofLp.2 ≠ u.ofLp.1 i) (Classical.propDecidable _)
        (ω i • (‖u.ofLp.2 - u.ofLp.1 i‖⁻¹ • (u.ofLp.2 - u.ofLp.1 i))) 0 := rfl

/-- Evaluation formula for `Papers.arxiv_2603_00071.ghwpHubSubgrad` on `ghwpMk a x`. -/
@[simp, grind =]
theorem ghwpHubSubgrad_apply {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ω : Fin m → ℝ) (a : Fin m → E) (x : E) :
    ghwpHubSubgrad ω (ghwpMk a x) =
      ∑ i : Fin m, @ite E (x ≠ a i) (Classical.propDecidable _)
        (ω i • (‖x - a i‖⁻¹ • (x - a i))) 0 := by
  rw [ghwpHubSubgrad_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ghwpMk_fst_apply, ghwpMk_snd]

/-- Composite explicit subgradient vector of `ghwpObj ρ ω` in `GHWPPoint m E`, assembling
`ghwpChainSubgrad ρ ω u` and `ghwpHubSubgrad ω u`. -/
@[expose] noncomputable def ghwpSubgrad {m : ℕ} [NeZero m] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (ρ ω : Fin m → ℝ) (u : GHWPPoint m E) : GHWPPoint m E :=
  ghwpMk (ghwpChainSubgrad ρ ω u) (ghwpHubSubgrad ω u)

/-- Definitional unfolding of `Papers.arxiv_2603_00071.ghwpSubgrad`. -/
theorem ghwpSubgrad_def {m : ℕ} [NeZero m] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ρ ω : Fin m → ℝ) (u : GHWPPoint m E) :
    ghwpSubgrad ρ ω u = ghwpMk (ghwpChainSubgrad ρ ω u) (ghwpHubSubgrad ω u) := rfl

/-- Evaluating the `i`-th chain coordinate of `ghwpSubgrad ρ ω u`. -/
@[grind =]
theorem ghwpSubgrad_fst_apply {m : ℕ} [NeZero m] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (ρ ω : Fin m → ℝ) (u : GHWPPoint m E) (i : Fin m) :
    (ghwpSubgrad ρ ω u).ofLp.1 i = ghwpChainSubgrad ρ ω u i := by
  rw [ghwpSubgrad_def, ghwpMk_fst_apply]

/-- Evaluating the `i`-th chain coordinate of `ghwpSubgrad ρ ω u` via `WithLp.fst`. -/
@[simp, grind =]
theorem ghwpSubgrad_withLp_fst_apply {m : ℕ} [NeZero m] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (ρ ω : Fin m → ℝ) (u : GHWPPoint m E) (i : Fin m) :
    (WithLp.fst (ghwpSubgrad ρ ω u)) i = ghwpChainSubgrad ρ ω u i := by
  rw [ghwpSubgrad_def, ghwpMk_withLp_fst_apply]

/-- Evaluating the hub coordinate of `ghwpSubgrad ρ ω u`. -/
@[grind =]
theorem ghwpSubgrad_snd {m : ℕ} [NeZero m] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (ρ ω : Fin m → ℝ) (u : GHWPPoint m E) :
    (ghwpSubgrad ρ ω u).ofLp.2 = ghwpHubSubgrad ω u := by
  rw [ghwpSubgrad_def, ghwpMk_snd]

/-- Evaluating the hub coordinate of `ghwpSubgrad ρ ω u` via `WithLp.snd`. -/
@[simp, grind =]
theorem ghwpSubgrad_withLp_snd {m : ℕ} [NeZero m] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (ρ ω : Fin m → ℝ) (u : GHWPPoint m E) :
    WithLp.snd (ghwpSubgrad ρ ω u) = ghwpHubSubgrad ω u := by
  rw [ghwpSubgrad_def, ghwpMk_withLp_snd]

/-- Uniform explicit upper bound on `‖ghwpSubgrad ρ ω u‖` for nonnegative weights `ρ` and `ω`. -/
@[expose] noncomputable def ghwpSubgradBound {m : ℕ} [NeZero m] (ρ ω : Fin m → ℝ) : ℝ :=
  √((m : ℝ) * (Finset.univ.sup' Finset.univ_nonempty (fun j : Fin m ↦ ρ j + ρ (j + 1)) +
    Finset.univ.sup' Finset.univ_nonempty ω) ^ 2 + (∑ i : Fin m, ω i) ^ 2)

/-- Definitional unfolding of `Papers.arxiv_2603_00071.ghwpSubgradBound`. -/
theorem ghwpSubgradBound_def {m : ℕ} [NeZero m] (ρ ω : Fin m → ℝ) :
    ghwpSubgradBound ρ ω =
      √((m : ℝ) * (Finset.univ.sup' Finset.univ_nonempty (fun j : Fin m ↦ ρ j + ρ (j + 1)) +
        Finset.univ.sup' Finset.univ_nonempty ω) ^ 2 + (∑ i : Fin m, ω i) ^ 2) := rfl

/-- `Papers.arxiv_2603_00071.ghwpSubgradBound ρ ω` is always nonnegative. -/
theorem ghwpSubgradBound_nonneg {m : ℕ} [NeZero m] (ρ ω : Fin m → ℝ) :
    0 ≤ ghwpSubgradBound ρ ω :=
  Real.sqrt_nonneg _

private lemma norm_inv_norm_smul_le_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : E) : ‖‖v‖⁻¹ • v‖ ≤ 1 := by
  by_cases hv : v = 0
  · subst hv; simp
  · have hpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']

private lemma norm_smul_inv_norm_smul_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c : ℝ} (hc : 0 ≤ c) (v : E) : ‖c • (‖v‖⁻¹ • v)‖ ≤ c := by
  rw [norm_smul, Real.norm_of_nonneg hc]
  exact mul_le_of_le_one_right hc (norm_inv_norm_smul_le_one v)

/-- Under nonnegative weights, the `i`-th chain subgradient component is bounded in norm by
`ρ (i - 1) + ρ i + ω i`. -/
theorem norm_ghwpChainSubgrad_le_add {m : ℕ} [NeZero m] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {ρ ω : Fin m → ℝ} (hρ : ∀ j, 0 ≤ ρ j) (hω : ∀ j, 0 ≤ ω j)
    (u : GHWPPoint m E) (i : Fin m) :
    ‖ghwpChainSubgrad ρ ω u i‖ ≤ ρ (i - 1) + ρ i + ω i := by
  rw [ghwpChainSubgrad_def]
  split_ifs
  · rw [ghwpChainForce_def]
    have h1 := norm_smul_inv_norm_smul_le (hρ (i - 1)) (u.ofLp.1 i - u.ofLp.1 (i - 1))
    have h2 := norm_smul_inv_norm_smul_le (hρ i) (u.ofLp.1 i - u.ofLp.1 (i + 1))
    have h3 := norm_smul_inv_norm_smul_le (hω i) (u.ofLp.1 i - u.ofLp.2)
    have htri : ‖ρ (i - 1) • (‖u.ofLp.1 i - u.ofLp.1 (i - 1)‖⁻¹ •
          (u.ofLp.1 i - u.ofLp.1 (i - 1))) +
        ρ i • (‖u.ofLp.1 i - u.ofLp.1 (i + 1)‖⁻¹ • (u.ofLp.1 i - u.ofLp.1 (i + 1))) +
        ω i • (‖u.ofLp.1 i - u.ofLp.2‖⁻¹ • (u.ofLp.1 i - u.ofLp.2))‖ ≤
        ‖ρ (i - 1) • (‖u.ofLp.1 i - u.ofLp.1 (i - 1)‖⁻¹ • (u.ofLp.1 i - u.ofLp.1 (i - 1)))‖ +
        ‖ρ i • (‖u.ofLp.1 i - u.ofLp.1 (i + 1)‖⁻¹ • (u.ofLp.1 i - u.ofLp.1 (i + 1)))‖ +
        ‖ω i • (‖u.ofLp.1 i - u.ofLp.2‖⁻¹ • (u.ofLp.1 i - u.ofLp.2))‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    linarith
  · rw [norm_zero]
    linarith [hρ (i - 1), hρ i, hω i]

/-- Under nonnegative weights, every chain subgradient component is bounded uniformly by
`sup'_j (ρ j + ρ (j + 1)) + sup'_j ω j`. -/
theorem norm_ghwpChainSubgrad_le {m : ℕ} [NeZero m] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {ρ ω : Fin m → ℝ} (hρ : ∀ j, 0 ≤ ρ j) (hω : ∀ j, 0 ≤ ω j)
    (u : GHWPPoint m E) (i : Fin m) :
    ‖ghwpChainSubgrad ρ ω u i‖ ≤
      Finset.univ.sup' Finset.univ_nonempty (fun j : Fin m ↦ ρ j + ρ (j + 1)) +
        Finset.univ.sup' Finset.univ_nonempty ω := by
  have h1 := norm_ghwpChainSubgrad_le_add hρ hω u i
  have hsup₁ : ρ (i - 1) + ρ i ≤
      Finset.univ.sup' Finset.univ_nonempty (fun j : Fin m ↦ ρ j + ρ (j + 1)) := by
    have heq : ρ (i - 1) + ρ i = ρ (i - 1) + ρ ((i - 1) + 1) := by rw [sub_add_cancel]
    rw [heq]
    exact Finset.le_sup' (fun j : Fin m ↦ ρ j + ρ (j + 1)) (Finset.mem_univ (i - 1))
  have hsup₂ : ω i ≤ Finset.univ.sup' Finset.univ_nonempty ω :=
    Finset.le_sup' ω (Finset.mem_univ i)
  linarith

/-- Under nonnegative weights `ω`, the hub subgradient component `ghwpHubSubgrad ω u` is bounded
in norm by `∑ i, ω i`. -/
theorem norm_ghwpHubSubgrad_le {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ω : Fin m → ℝ} (hω : ∀ i, 0 ≤ ω i) (u : GHWPPoint m E) :
    ‖ghwpHubSubgrad ω u‖ ≤ ∑ i : Fin m, ω i := by
  rw [ghwpHubSubgrad_def]
  refine (norm_sum_le Finset.univ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  split_ifs
  · exact norm_smul_inv_norm_smul_le (hω i) (u.ofLp.2 - u.ofLp.1 i)
  · rw [norm_zero]; exact hω i

/-- Under nonnegative weights `ρ` and `ω`, `‖ghwpSubgrad ρ ω u‖ ≤ ghwpSubgradBound ρ ω` holds
uniformly for all `u : GHWPPoint m E`. -/
theorem norm_ghwpSubgrad_le {m : ℕ} [NeZero m] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {ρ ω : Fin m → ℝ} (hρ : ∀ i, 0 ≤ ρ i) (hω : ∀ i, 0 ≤ ω i)
    (u : GHWPPoint m E) :
    ‖ghwpSubgrad ρ ω u‖ ≤ ghwpSubgradBound ρ ω := by
  set M : ℝ :=
    Finset.univ.sup' Finset.univ_nonempty (fun j : Fin m ↦ ρ j + ρ (j + 1)) +
      Finset.univ.sup' Finset.univ_nonempty ω
  have hsq : ‖ghwpSubgrad ρ ω u‖ ^ 2 ≤ (m : ℝ) * M ^ 2 + (∑ i : Fin m, ω i) ^ 2 := by
    rw [norm_sq_ghwpPoint]
    refine add_le_add ?_ ?_
    · have hsum : ∑ i : Fin m, ‖(ghwpSubgrad ρ ω u).ofLp.1 i‖ ^ 2 ≤ ∑ _ : Fin m, M ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [ghwpSubgrad_fst_apply]
        have hi := norm_ghwpChainSubgrad_le hρ hω u i
        exact sq_le_sq' (by linarith [norm_nonneg (ghwpChainSubgrad ρ ω u i)]) hi
      simpa [Finset.sum_const, Finset.card_fin, nsmul_eq_mul] using hsum
    · rw [ghwpSubgrad_snd]
      have hhub := norm_ghwpHubSubgrad_le hω u
      exact sq_le_sq' (by linarith [norm_nonneg (ghwpHubSubgrad ω u)]) hhub
  rw [ghwpSubgradBound_def]
  exact Real.le_sqrt_of_sq_le hsq

/-- Under nonnegative weights `ρ` and `ω`, the objective functional `ghwpObj ρ ω` is globally
Lipschitz with constant `⟨ghwpSubgradBound ρ ω, ghwpSubgradBound_nonneg ρ ω⟩`. -/
theorem lipschitzWith_ghwpObj {m : ℕ} [NeZero m] {E : Type*} [NormedAddCommGroup E]
    {ρ ω : Fin m → ℝ} (hρ : ∀ i, 0 ≤ ρ i) (hω : ∀ i, 0 ≤ ω i) :
    LipschitzWith ⟨ghwpSubgradBound ρ ω, ghwpSubgradBound_nonneg ρ ω⟩
      (ghwpObj (E := E) ρ ω) := by
  refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
  set w : GHWPPoint m E := u - v
  set M : ℝ :=
    Finset.univ.sup' Finset.univ_nonempty (fun j : Fin m ↦ ρ j + ρ (j + 1)) +
      Finset.univ.sup' Finset.univ_nonempty ω
  have hM_nonneg : 0 ≤ M := by
    have h0 : 0 ≤ ρ (0 - 1) + ρ 0 + ω 0 := by linarith [hρ (0 - 1), hρ 0, hω 0]
    have hsup₁ : ρ (0 - 1) + ρ 0 ≤
        Finset.univ.sup' Finset.univ_nonempty (fun j : Fin m ↦ ρ j + ρ (j + 1)) := by
      rw [show ρ (0 - 1) + ρ 0 = ρ (0 - 1) + ρ ((0 - 1) + 1) by rw [sub_add_cancel]]
      exact Finset.le_sup' (fun j : Fin m ↦ ρ j + ρ (j + 1)) (Finset.mem_univ _)
    have hsup₂ : ω 0 ≤ Finset.univ.sup' Finset.univ_nonempty ω :=
      Finset.le_sup' ω (Finset.mem_univ _)
    linarith
  have hwaist_lip :
      |∑ i : Fin m, ρ i * ‖u.ofLp.1 i - u.ofLp.1 (i + 1)‖ -
        ∑ i : Fin m, ρ i * ‖v.ofLp.1 i - v.ofLp.1 (i + 1)‖| ≤
        ∑ i : Fin m, (ρ (i - 1) + ρ i) * ‖w.ofLp.1 i‖ := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm :
        ∑ i : Fin m, |ρ i * ‖u.ofLp.1 i - u.ofLp.1 (i + 1)‖ -
          ρ i * ‖v.ofLp.1 i - v.ofLp.1 (i + 1)‖| ≤
          (∑ i : Fin m, ρ i * ‖w.ofLp.1 i‖) +
            ∑ i : Fin m, ρ i * ‖w.ofLp.1 (i + 1)‖ := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [← mul_sub, abs_mul, abs_of_nonneg (hρ i), ← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ (hρ i)
      have hrev : |‖u.ofLp.1 i - u.ofLp.1 (i + 1)‖ - ‖v.ofLp.1 i - v.ofLp.1 (i + 1)‖| ≤
          ‖(u.ofLp.1 i - u.ofLp.1 (i + 1)) - (v.ofLp.1 i - v.ofLp.1 (i + 1))‖ :=
        abs_norm_sub_norm_le _ _
      have hdiff : (u.ofLp.1 i - u.ofLp.1 (i + 1)) - (v.ofLp.1 i - v.ofLp.1 (i + 1)) =
          w.ofLp.1 i - w.ofLp.1 (i + 1) := by
        dsimp only [w]
        rw [WithLp.ofLp_sub, Prod.fst_sub, PiLp.sub_apply, PiLp.sub_apply]
        abel
      rw [hdiff] at hrev
      exact hrev.trans (norm_sub_le _ _)
    have hshift :
        ∑ i : Fin m, ρ i * ‖w.ofLp.1 (i + 1)‖ = ∑ i : Fin m, ρ (i - 1) * ‖w.ofLp.1 i‖ := by
      refine Fintype.sum_bijective (· + 1) (Equiv.addRight (1 : Fin m)).bijective _ _ fun i ↦ ?_
      rw [add_sub_cancel_right]
    rw [hshift, ← Finset.sum_add_distrib] at hterm
    refine hterm.trans (Finset.sum_le_sum fun i _ ↦ ?_)
    linarith
  have hheron_lip :
      |∑ i : Fin m, ω i * ‖u.ofLp.1 i - u.ofLp.2‖ -
        ∑ i : Fin m, ω i * ‖v.ofLp.1 i - v.ofLp.2‖| ≤
        (∑ i : Fin m, ω i * ‖w.ofLp.1 i‖) + (∑ i : Fin m, ω i) * ‖w.ofLp.2‖ := by
    rw [← Finset.sum_sub_distrib, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [← mul_sub, abs_mul, abs_of_nonneg (hω i), ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (hω i)
    have hrev : |‖u.ofLp.1 i - u.ofLp.2‖ - ‖v.ofLp.1 i - v.ofLp.2‖| ≤
        ‖(u.ofLp.1 i - u.ofLp.2) - (v.ofLp.1 i - v.ofLp.2)‖ :=
      abs_norm_sub_norm_le _ _
    have hdiff : (u.ofLp.1 i - u.ofLp.2) - (v.ofLp.1 i - v.ofLp.2) =
        w.ofLp.1 i - w.ofLp.2 := by
      dsimp only [w]
      rw [WithLp.ofLp_sub, Prod.fst_sub, Prod.snd_sub, PiLp.sub_apply]
      abel
    rw [hdiff] at hrev
    exact hrev.trans (norm_sub_le _ _)
  have hdist_le :
      dist (ghwpObj ρ ω u) (ghwpObj ρ ω v) ≤
        M * (∑ i : Fin m, ‖w.ofLp.1 i‖) + (∑ i : Fin m, ω i) * ‖w.ofLp.2‖ := by
    rw [Real.dist_eq, ghwpObj_apply, ghwpObj_apply]
    have hsplit :
        ((∑ i : Fin m, ρ i * ‖u.ofLp.1 i - u.ofLp.1 (i + 1)‖) +
          ∑ i : Fin m, ω i * ‖u.ofLp.1 i - u.ofLp.2‖) -
        ((∑ i : Fin m, ρ i * ‖v.ofLp.1 i - v.ofLp.1 (i + 1)‖) +
          ∑ i : Fin m, ω i * ‖v.ofLp.1 i - v.ofLp.2‖) =
        (∑ i : Fin m, ρ i * ‖u.ofLp.1 i - u.ofLp.1 (i + 1)‖ -
          ∑ i : Fin m, ρ i * ‖v.ofLp.1 i - v.ofLp.1 (i + 1)‖) +
        (∑ i : Fin m, ω i * ‖u.ofLp.1 i - u.ofLp.2‖ -
          ∑ i : Fin m, ω i * ‖v.ofLp.1 i - v.ofLp.2‖) := by ring
    rw [hsplit]
    have hcoeff :
        (∑ i : Fin m, (ρ (i - 1) + ρ i) * ‖w.ofLp.1 i‖) +
          ∑ i : Fin m, ω i * ‖w.ofLp.1 i‖ ≤ M * ∑ i : Fin m, ‖w.ofLp.1 i‖ := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hsup₁ : ρ (i - 1) + ρ i ≤
          Finset.univ.sup' Finset.univ_nonempty (fun j : Fin m ↦ ρ j + ρ (j + 1)) := by
        rw [show ρ (i - 1) + ρ i = ρ (i - 1) + ρ ((i - 1) + 1) by rw [sub_add_cancel]]
        exact Finset.le_sup' (fun j : Fin m ↦ ρ j + ρ (j + 1)) (Finset.mem_univ (i - 1))
      have hsup₂ : ω i ≤ Finset.univ.sup' Finset.univ_nonempty ω :=
        Finset.le_sup' ω (Finset.mem_univ i)
      have hle_M : ρ (i - 1) + ρ i + ω i ≤ M := by dsimp only [M]; linarith
      nlinarith [norm_nonneg (w.ofLp.1 i)]
    linarith [abs_add_le
      (∑ i : Fin m, ρ i * ‖u.ofLp.1 i - u.ofLp.1 (i + 1)‖ -
        ∑ i : Fin m, ρ i * ‖v.ofLp.1 i - v.ofLp.1 (i + 1)‖)
      (∑ i : Fin m, ω i * ‖u.ofLp.1 i - u.ofLp.2‖ -
        ∑ i : Fin m, ω i * ‖v.ofLp.1 i - v.ofLp.2‖)]
  have hcs_fin : (∑ i : Fin m, ‖w.ofLp.1 i‖) ^ 2 ≤ (m : ℝ) * ∑ i : Fin m, ‖w.ofLp.1 i‖ ^ 2 := by
    have hnonneg : 0 ≤ ∑ i : Fin m, ∑ j : Fin m, (‖w.ofLp.1 i‖ - ‖w.ofLp.1 j‖) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
      at hnonneg
    linarith
  set S₁ : ℝ := ∑ i : Fin m, ‖w.ofLp.1 i‖
  set Q₁ : ℝ := ∑ i : Fin m, ‖w.ofLp.1 i‖ ^ 2
  set B : ℝ := ∑ i : Fin m, ω i
  set Y : ℝ := ‖w.ofLp.2‖
  have hS₁_le : S₁ ≤ √(m : ℝ) * √Q₁ := by
    rw [← Real.sqrt_mul (Nat.cast_nonneg m)]
    exact Real.le_sqrt_of_sq_le hcs_fin
  have hlin : M * S₁ + B * Y ≤ (M * √(m : ℝ)) * √Q₁ + B * Y := by
    nlinarith [mul_le_mul_of_nonneg_left hS₁_le hM_nonneg]
  have hcs_r2 :
      ((M * √(m : ℝ)) * √Q₁ + B * Y) ^ 2 ≤
        ((m : ℝ) * M ^ 2 + B ^ 2) * (Q₁ + Y ^ 2) := by
    have hsq_m : √(m : ℝ) ^ 2 = (m : ℝ) := Real.sq_sqrt (Nat.cast_nonneg m)
    have hsq_Q : √Q₁ ^ 2 = Q₁ := Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hlag :
        ((M * √(m : ℝ)) ^ 2 + B ^ 2) * (√Q₁ ^ 2 + Y ^ 2) -
          ((M * √(m : ℝ)) * √Q₁ + B * Y) ^ 2 =
          ((M * √(m : ℝ)) * Y - B * √Q₁) ^ 2 := by ring
    have hnn_lag : 0 ≤ ((M * √(m : ℝ)) * Y - B * √Q₁) ^ 2 := sq_nonneg _
    rw [mul_pow, hsq_m, hsq_Q] at hlag
    linarith
  have hQ_eq : Q₁ + Y ^ 2 = ‖w‖ ^ 2 := (norm_sq_ghwpPoint w).symm
  have hB_nn : 0 ≤ B := Finset.sum_nonneg fun i _ ↦ hω i
  have hS₁_nn : 0 ≤ S₁ := Finset.sum_nonneg fun i _ ↦ norm_nonneg (w.ofLp.1 i)
  have hlin_nn : 0 ≤ M * S₁ + B * Y := by positivity
  have hfinal_sq :
      (M * S₁ + B * Y) ^ 2 ≤ (ghwpSubgradBound ρ ω * dist u v) ^ 2 := by
    have hsq1 : (M * S₁ + B * Y) ^ 2 ≤ ((M * √(m : ℝ)) * √Q₁ + B * Y) ^ 2 :=
      sq_le_sq' (by linarith) hlin
    rw [ghwpSubgradBound_def, mul_pow,
      Real.sq_sqrt (by positivity), dist_eq_norm, ← hQ_eq]
    exact hsq1.trans hcs_r2
  have hprod_nn : 0 ≤ ghwpSubgradBound ρ ω * dist u v :=
    mul_nonneg (ghwpSubgradBound_nonneg ρ ω) dist_nonneg
  have hbound : M * S₁ + B * Y ≤ ghwpSubgradBound ρ ω * dist u v := by
    nlinarith
  exact hdist_le.trans hbound

/-- Under nonnegative weights `ρ` and `ω`, every Hilbert subgradient
`g ∈ Optimization.hilbertSubdiff (ghwpObj ρ ω) u` at any point `u : GHWPPoint m E` satisfies
`‖g‖ ≤ ghwpSubgradBound ρ ω` (Remark 4.1). -/
theorem hasBoundedSubgradOn_ghwpObj {m : ℕ} [NeZero m] {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {ρ ω : Fin m → ℝ} (hρ : ∀ i, 0 ≤ ρ i) (hω : ∀ i, 0 ≤ ω i) :
    Optimization.HasBoundedSubgradOn Set.univ (ghwpObj (E := E) ρ ω)
      (ghwpSubgradBound ρ ω) :=
  Optimization.hasBoundedSubgradOn_univ_of_lipschitzWith
    (K := ⟨ghwpSubgradBound ρ ω, ghwpSubgradBound_nonneg ρ ω⟩) (lipschitzWith_ghwpObj hρ hω)

/-- Away from adjacent chain collisions (`a_i ≠ a_{i+1}`) and chain-hub collisions (`a_i ≠ x`),
`ghwpSubgrad ρ ω u` coincides with `ghwpGrad ρ ω u`. -/
theorem ghwpSubgrad_eq_ghwpGrad_of_ne {m : ℕ} [NeZero m] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (ρ ω : Fin m → ℝ) {u : GHWPPoint m E}
    (hne_chain : ∀ i : Fin m, u.ofLp.1 i ≠ u.ofLp.1 (i + 1))
    (hne_hub : ∀ i : Fin m, u.ofLp.1 i ≠ u.ofLp.2) :
    ghwpSubgrad ρ ω u = ghwpGrad ρ ω u := by
  refine ghwpMk_ext (fun i ↦ ?_) ?_
  · rw [ghwpSubgrad_fst_apply, ghwpGrad_fst_apply, ghwpChainSubgrad_def]
    have hprev : u.ofLp.1 i ≠ u.ofLp.1 (i - 1) := by
      have h := (hne_chain (i - 1)).symm
      rwa [sub_add_cancel] at h
    exact ite_eq_left ⟨hprev, hne_chain i, hne_hub i⟩
  · rw [ghwpSubgrad_snd, ghwpGrad_snd, ghwpHubSubgrad_def, ghwpHubForce_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact ite_eq_left (hne_hub i).symm

private lemma ne_add_one_of_two_le {m : ℕ} [NeZero m] (hm : 2 ≤ m) (i : Fin m) : i ≠ i + 1 := by
  intro heq
  have h01 : (1 : Fin m) = 0 := by simpa using heq.symm
  have hval := congrArg Fin.val h01
  rw [Fin.val_one' m, Nat.mod_eq_of_lt (by omega), Fin.val_zero] at hval
  omega

private lemma ne_of_mem_ghwpFeasible_disjoint {m : ℕ} [NeZero m] (hm : 2 ≤ m) {E : Type*}
    {C : Fin m → Set E} {S : Set E}
    (hdisjC : ∀ i j : Fin m, i ≠ j → Disjoint (C i) (C j))
    (hdisjS : ∀ i : Fin m, Disjoint (C i) S)
    {u : GHWPPoint m E} (hu : u ∈ ghwpFeasible C S) :
    (∀ i : Fin m, u.ofLp.1 i ≠ u.ofLp.1 (i + 1)) ∧ (∀ i : Fin m, u.ofLp.1 i ≠ u.ofLp.2) := by
  rw [mem_ghwpFeasible_iff] at hu
  refine ⟨fun i heq ↦ ?_, fun i heq ↦ ?_⟩
  · exact (hdisjC i (i + 1) (ne_add_one_of_two_le hm i)).notMem_of_mem_left
      (hu.1 i) (heq ▸ hu.1 (i + 1))
  · exact (hdisjS i).notMem_of_mem_left (hu.1 i) (heq ▸ hu.2)

/-- Under `2 ≤ m`, pairwise disjointness of `C_1, ..., C_m, S`, and feasibility
`u ∈ ghwpFeasible C S`, `ghwpSubgrad ρ ω u` coincides with `ghwpGrad ρ ω u`. -/
theorem ghwpSubgrad_eq_ghwpGrad {m : ℕ} [NeZero m] (hm : 2 ≤ m) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {C : Fin m → Set E} {S : Set E}
    (hdisjC : ∀ i j : Fin m, i ≠ j → Disjoint (C i) (C j))
    (hdisjS : ∀ i : Fin m, Disjoint (C i) S) (ρ ω : Fin m → ℝ)
    {u : GHWPPoint m E} (hu : u ∈ ghwpFeasible C S) :
    ghwpSubgrad ρ ω u = ghwpGrad ρ ω u := by
  obtain ⟨hne_chain, hne_hub⟩ := ne_of_mem_ghwpFeasible_disjoint hm hdisjC hdisjS hu
  exact ghwpSubgrad_eq_ghwpGrad_of_ne ρ ω hne_chain hne_hub

/-- Under nonnegative weights and away from adjacent chain and chain-hub collisions,
`ghwpSubgrad ρ ω u` belongs to `Optimization.hilbertSubdiff (ghwpObj ρ ω) u`. -/
theorem ghwpSubgrad_mem_hilbertSubdiff_of_ne {m : ℕ} [NeZero m] {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {ρ ω : Fin m → ℝ} (hρ : ∀ i, 0 ≤ ρ i) (hω : ∀ i, 0 ≤ ω i) {u : GHWPPoint m E}
    (hne_chain : ∀ i : Fin m, u.ofLp.1 i ≠ u.ofLp.1 (i + 1))
    (hne_hub : ∀ i : Fin m, u.ofLp.1 i ≠ u.ofLp.2) :
    ghwpSubgrad ρ ω u ∈ Optimization.hilbertSubdiff (ghwpObj ρ ω) u := by
  rw [ghwpSubgrad_eq_ghwpGrad_of_ne ρ ω hne_chain hne_hub,
    hilbertSubdiff_ghwpObj_eq_singleton hρ hω hne_chain hne_hub, Set.mem_singleton_iff]

/-- Under `2 ≤ m`, pairwise disjointness of `C_1, ..., C_m, S`, nonnegative weights `ρ` and `ω`,
and feasibility `u ∈ ghwpFeasible C S`, `ghwpSubgrad ρ ω u` belongs to
`Optimization.hilbertSubdiff (ghwpObj ρ ω) u`. -/
theorem ghwpSubgrad_mem_hilbertSubdiff {m : ℕ} [NeZero m] (hm : 2 ≤ m) {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {C : Fin m → Set E} {S : Set E}
    (hdisjC : ∀ i j : Fin m, i ≠ j → Disjoint (C i) (C j))
    (hdisjS : ∀ i : Fin m, Disjoint (C i) S)
    {ρ ω : Fin m → ℝ} (hρ : ∀ i, 0 ≤ ρ i) (hω : ∀ i, 0 ≤ ω i)
    {u : GHWPPoint m E} (hu : u ∈ ghwpFeasible C S) :
    ghwpSubgrad ρ ω u ∈ Optimization.hilbertSubdiff (ghwpObj ρ ω) u := by
  obtain ⟨hne_chain, hne_hub⟩ := ne_of_mem_ghwpFeasible_disjoint hm hdisjC hdisjS hu
  exact ghwpSubgrad_mem_hilbertSubdiff_of_ne hρ hω hne_chain hne_hub

end ExplicitSubgradient

/-! ### Projected subgradient iteration, best values, and convergence -/

section ProjectedSubgradient

/-- Projected Subgradient Algorithm (PSA) iterate sequence:
`u^{(0)} = u₀`, `u^{(k+1)} = proj_Ω(u^{(k)} - α_k g^{(k)})` with
`g^{(k)} = ghwpSubgrad ρ ω u^{(k)}`. -/
@[expose] noncomputable def psaIter {m : ℕ} [NeZero m] {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (C : Fin m → Set E) (S : Set E)
    (ρ ω : Fin m → ℝ) (u₀ : GHWPPoint m E) (α : ℕ → ℝ) : ℕ → GHWPPoint m E
  | 0 => u₀
  | k + 1 =>
    Optimization.projSubgradStep (ghwpFeasible C S) (α k)
      (ghwpSubgrad ρ ω (psaIter C S ρ ω u₀ α k)) (psaIter C S ρ ω u₀ α k)

/-- Base-case evaluation `psaIter ... 0 = u₀`. -/
@[simp, grind =]
theorem psaIter_zero {m : ℕ} [NeZero m] {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (C : Fin m → Set E) (S : Set E)
    (ρ ω : Fin m → ℝ) (u₀ : GHWPPoint m E) (α : ℕ → ℝ) :
    psaIter C S ρ ω u₀ α 0 = u₀ := rfl

/-- Step-case evaluation for `psaIter ... (k + 1)`. -/
@[simp, grind =]
theorem psaIter_succ {m : ℕ} [NeZero m] {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (C : Fin m → Set E) (S : Set E)
    (ρ ω : Fin m → ℝ) (u₀ : GHWPPoint m E) (α : ℕ → ℝ) (k : ℕ) :
    psaIter C S ρ ω u₀ α (k + 1) =
      Optimization.metricProj (ghwpFeasible C S)
        (psaIter C S ρ ω u₀ α k - α k • ghwpSubgrad ρ ω (psaIter C S ρ ω u₀ α k)) := rfl

/-- Running minimum `min_{0 ≤ k < N} f k` for `0 < N`, defaulting to `f 0` at `N = 0`. -/
@[expose] noncomputable def psaBestVal (f : ℕ → ℝ) (N : ℕ) : ℝ :=
  if h : 0 < N then (Finset.range N).inf' (Finset.nonempty_range_iff.mpr h.ne') f else f 0

/-- Definitional unfolding of `Papers.arxiv_2603_00071.psaBestVal`. -/
theorem psaBestVal_def (f : ℕ → ℝ) (N : ℕ) :
    psaBestVal f N =
      if h : 0 < N then (Finset.range N).inf' (Finset.nonempty_range_iff.mpr h.ne') f
      else f 0 := rfl

/-- At `N = 0`, `psaBestVal f 0 = f 0`. -/
@[simp, grind =]
theorem psaBestVal_zero (f : ℕ → ℝ) : psaBestVal f 0 = f 0 := by
  rw [psaBestVal_def, dite_eq_right (lt_irrefl 0)]

/-- For `0 < N`, `psaBestVal f N` equals the finite minimum over `Finset.range N`. -/
theorem psaBestVal_of_pos (f : ℕ → ℝ) {N : ℕ} (hN : 0 < N) :
    psaBestVal f N = (Finset.range N).inf' (Finset.nonempty_range_iff.mpr hN.ne') f := by
  rw [psaBestVal_def, dite_eq_left hN]

/-- For every `k < N`, `psaBestVal f N ≤ f k`. -/
theorem psaBestVal_le (f : ℕ → ℝ) {k N : ℕ} (hk : k < N) : psaBestVal f N ≤ f k := by
  rw [psaBestVal_of_pos f (Nat.zero_lt_of_lt hk)]
  exact Finset.inf'_le f (Finset.mem_range.mpr hk)

/-- For every `0 < N`, the value `psaBestVal f N` is attained at some index `k < N`. -/
theorem exists_lt_eq_psaBestVal (f : ℕ → ℝ) {N : ℕ} (hN : 0 < N) :
    ∃ k < N, f k = psaBestVal f N := by
  obtain ⟨k, hk_mem, hk_eq⟩ :=
    Finset.exists_mem_eq_inf' (Finset.nonempty_range_iff.mpr hN.ne') f
  exact ⟨k, Finset.mem_range.mp hk_mem, hk_eq.symm.trans (psaBestVal_of_pos f hN).symm⟩

/-- `N ↦ psaBestVal f N` is antitone on `ℕ`. -/
theorem psaBestVal_antitone (f : ℕ → ℝ) : Antitone (psaBestVal f) := by
  refine antitone_nat_of_succ_le fun N ↦ ?_
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · rw [psaBestVal_zero]
    exact psaBestVal_le f zero_lt_one
  · obtain ⟨k, hk_lt, hk_eq⟩ := exists_lt_eq_psaBestVal f hN
    rw [← hk_eq]
    exact psaBestVal_le f (Nat.lt_succ_of_lt hk_lt)

/-- When the constraint sets are closed and convex and `u₀ ∈ ghwpFeasible C S`, every iterate
`psaIter C S ρ ω u₀ α k` remains in `ghwpFeasible C S`. -/
theorem psaIter_mem_ghwpFeasible {m : ℕ} [NeZero m] {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {C : Fin m → Set E} {S : Set E}
    (hclosedC : ∀ i, IsClosed (C i)) (hclosedS : IsClosed S)
    (hconvC : ∀ i, Convex ℝ (C i)) (hconvS : Convex ℝ S)
    {ρ ω : Fin m → ℝ} {u₀ : GHWPPoint m E} (hu₀ : u₀ ∈ ghwpFeasible C S) (α : ℕ → ℝ) (k : ℕ) :
    psaIter C S ρ ω u₀ α k ∈ ghwpFeasible C S := by
  induction k with
  | zero => simpa using hu₀
  | succ k _ =>
    rw [psaIter_succ]
    exact Optimization.metricProj_mem ⟨u₀, hu₀⟩
      (isClosed_ghwpFeasible hclosedC hclosedS) (convex_ghwpFeasible hconvC hconvS) _

/-- Single-step distance inequality for the Projected Subgradient Algorithm:
`‖u^{(k+1)} - u^*‖^2 ≤ ‖u^{(k)} - u^*‖^2 - 2 α_k (J(u^{(k)}) - J(u^*)) + α_k^2 ‖g^{(k)}‖^2`. -/
theorem psa_one_step_ineq {m : ℕ} [NeZero m] (hm : 2 ≤ m) {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {C : Fin m → Set E} {S : Set E}
    (hclosedC : ∀ i, IsClosed (C i)) (hclosedS : IsClosed S)
    (hconvC : ∀ i, Convex ℝ (C i)) (hconvS : Convex ℝ S)
    (hdisjC : ∀ i j : Fin m, i ≠ j → Disjoint (C i) (C j))
    (hdisjS : ∀ i : Fin m, Disjoint (C i) S)
    {ρ ω : Fin m → ℝ} (hρ : ∀ i, 0 ≤ ρ i) (hω : ∀ i, 0 ≤ ω i)
    {u₀ u_star : GHWPPoint m E} (hu₀ : u₀ ∈ ghwpFeasible C S)
    (hu_star : u_star ∈ ghwpFeasible C S) {α : ℕ → ℝ} {k : ℕ} (hα : 0 ≤ α k) :
    ‖psaIter C S ρ ω u₀ α (k + 1) - u_star‖ ^ 2 ≤
      ‖psaIter C S ρ ω u₀ α k - u_star‖ ^ 2 -
        2 * α k * (ghwpObj ρ ω (psaIter C S ρ ω u₀ α k) - ghwpObj ρ ω u_star) +
        α k ^ 2 * ‖ghwpSubgrad ρ ω (psaIter C S ρ ω u₀ α k)‖ ^ 2 := by
  set u_k := psaIter C S ρ ω u₀ α k
  set g_k := ghwpSubgrad ρ ω u_k
  have hu_k : u_k ∈ ghwpFeasible C S :=
    psaIter_mem_ghwpFeasible hclosedC hclosedS hconvC hconvS hu₀ α k
  have hdist : ‖psaIter C S ρ ω u₀ α (k + 1) - u_star‖ ≤ ‖(u_k - u_star) - α k • g_k‖ := by
    rw [psaIter_succ, ← Optimization.projSubgradStep_def,
      show (u_k - u_star) - α k • g_k = u_k - α k • g_k - u_star by abel]
    exact Optimization.norm_projSubgradStep_sub_le (α k) g_k u_k hu_star
  have hsq : ‖psaIter C S ρ ω u₀ α (k + 1) - u_star‖ ^ 2 ≤ ‖(u_k - u_star) - α k • g_k‖ ^ 2 :=
    sq_le_sq' (by linarith [norm_nonneg (psaIter C S ρ ω u₀ α (k + 1) - u_star)]) hdist
  have hexp : ‖(u_k - u_star) - α k • g_k‖ ^ 2 =
      ‖u_k - u_star‖ ^ 2 - 2 * α k * ⟪g_k, u_k - u_star⟫_ℝ + α k ^ 2 * ‖g_k‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm (u_k - u_star) g_k,
      norm_smul, Real.norm_of_nonneg hα, mul_pow]
    ring
  have hsub := Optimization.mem_hilbertSubdiff_iff.mp
    (ghwpSubgrad_mem_hilbertSubdiff hm hdisjC hdisjS hρ hω hu_k) u_star
  have hsub_ineq : ghwpObj ρ ω u_k - ghwpObj ρ ω u_star ≤ ⟪g_k, u_k - u_star⟫_ℝ := by
    rw [show u_star - u_k = -(u_k - u_star) by abel, inner_neg_right] at hsub
    linarith
  have hmul : 2 * α k * (ghwpObj ρ ω u_k - ghwpObj ρ ω u_star) ≤ 2 * α k * ⟪g_k, u_k - u_star⟫_ℝ :=
    mul_le_mul_of_nonneg_left hsub_ineq (by positivity)
  linarith

/-- Telescoped weighted regret bound for PSA iterates over `k = 0, ..., N - 1`:
`∑ k < N, α_k (J(u^{(k)}) - J(u^*)) ≤ (1 / 2) ‖u₀ - u^*‖^2 + (G^2 / 2) ∑ k < N, α_k^2`. -/
theorem sum_mul_sub_opt_le {m : ℕ} [NeZero m] (hm : 2 ≤ m) {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {C : Fin m → Set E} {S : Set E}
    (hclosedC : ∀ i, IsClosed (C i)) (hclosedS : IsClosed S)
    (hconvC : ∀ i, Convex ℝ (C i)) (hconvS : Convex ℝ S)
    (hdisjC : ∀ i j : Fin m, i ≠ j → Disjoint (C i) (C j))
    (hdisjS : ∀ i : Fin m, Disjoint (C i) S)
    {ρ ω : Fin m → ℝ} (hρ : ∀ i, 0 ≤ ρ i) (hω : ∀ i, 0 ≤ ω i)
    {u₀ u_star : GHWPPoint m E} (hu₀ : u₀ ∈ ghwpFeasible C S)
    (hu_star : u_star ∈ ghwpFeasible C S) {α : ℕ → ℝ} (hα : ∀ k, 0 ≤ α k) (N : ℕ) :
    ∑ k ∈ Finset.range N,
        α k * (ghwpObj ρ ω (psaIter C S ρ ω u₀ α k) - ghwpObj ρ ω u_star) ≤
      (1 / 2 : ℝ) * ‖u₀ - u_star‖ ^ 2 +
        (ghwpSubgradBound ρ ω ^ 2 / 2) * ∑ k ∈ Finset.range N, α k ^ 2 := by
  cases N with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, mul_zero, add_zero]
    positivity
  | succ M =>
    let x : ℕ → GHWPPoint m E := fun k ↦ psaIter C S ρ ω u₀ α (k - 1)
    let g : ℕ → GHWPPoint m E := fun k ↦ ghwpSubgrad ρ ω (x k)
    let h : ℕ → ℝ := fun k ↦ α (k - 1)
    have htraj : Optimization.IsProjSubgradTraj (ghwpFeasible C S) (ghwpObj ρ ω) M h x g := by
      refine ⟨hu₀, fun k hk ↦ ?_, fun k hk ↦ ?_⟩
      · exact ghwpSubgrad_mem_hilbertSubdiff hm hdisjC hdisjS hρ hω
          (psaIter_mem_ghwpFeasible hclosedC hclosedS hconvC hconvS hu₀ α (k - 1))
      · have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
        have hidx : (k + 1) - 1 = (k - 1) + 1 := by omega
        dsimp only [x, g, h]
        rw [hidx, psaIter_succ, Optimization.projSubgradStep_def]
    have hg_last : g (M + 1) ∈ Optimization.hilbertSubdiff (ghwpObj ρ ω) (x (M + 1)) :=
      ghwpSubgrad_mem_hilbertSubdiff hm hdisjC hdisjS hρ hω
        (psaIter_mem_ghwpFeasible hclosedC hclosedS hconvC hconvS hu₀ α M)
    have hconv_obj : ConvexOn ℝ (ghwpFeasible C S) (ghwpObj ρ ω) :=
      (convexOn_ghwpObj hρ hω).subset (Set.subset_univ _) (convex_ghwpFeasible hconvC hconvS)
    have htel := Optimization.sum_mul_sub_le_of_isProjSubgradTraj
      (isClosed_ghwpFeasible hclosedC hclosedS) hconv_obj hu_star htraj hg_last
      (fun k _ ↦ hα (k - 1))
    have hshift : ∀ F : ℕ → ℝ,
        ∑ k ∈ Finset.Icc 1 (M + 1), F (k - 1) = ∑ j ∈ Finset.range (M + 1), F j := by
      intro F
      refine Finset.sum_bij (fun k _ ↦ k - 1) (fun k hk ↦ ?_) (fun k₁ hk₁ k₂ hk₂ heq ↦ ?_)
        (fun j hj ↦ ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by
          have := Finset.mem_range.mp hj; omega⟩, Nat.add_sub_cancel j 1⟩)
        (fun _ _ ↦ rfl)
      · have hk' := Finset.mem_Icc.mp hk
        exact Finset.mem_range.mpr (by omega)
      · have hk₁' := Finset.mem_Icc.mp hk₁
        have hk₂' := Finset.mem_Icc.mp hk₂
        omega
    have hlhs :
        ∑ k ∈ Finset.Icc 1 (M + 1), h k * (ghwpObj ρ ω (x k) - ghwpObj ρ ω u_star) =
          ∑ j ∈ Finset.range (M + 1),
            α j * (ghwpObj ρ ω (psaIter C S ρ ω u₀ α j) - ghwpObj ρ ω u_star) :=
      hshift fun j ↦ α j * (ghwpObj ρ ω (psaIter C S ρ ω u₀ α j) - ghwpObj ρ ω u_star)
    have hrhs :
        ∑ k ∈ Finset.Icc 1 (M + 1), (h k) ^ 2 * ‖g k‖ ^ 2 =
          ∑ j ∈ Finset.range (M + 1),
            α j ^ 2 * ‖ghwpSubgrad ρ ω (psaIter C S ρ ω u₀ α j)‖ ^ 2 :=
      hshift fun j ↦ α j ^ 2 * ‖ghwpSubgrad ρ ω (psaIter C S ρ ω u₀ α j)‖ ^ 2
    have hx1 : x 1 = u₀ := rfl
    rw [hlhs, hrhs, hx1] at htel
    have hgb_sum :
        ∑ j ∈ Finset.range (M + 1),
            α j ^ 2 * ‖ghwpSubgrad ρ ω (psaIter C S ρ ω u₀ α j)‖ ^ 2 ≤
          ghwpSubgradBound ρ ω ^ 2 * ∑ j ∈ Finset.range (M + 1), α j ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hgb : ‖ghwpSubgrad ρ ω (psaIter C S ρ ω u₀ α j)‖ ^ 2 ≤ ghwpSubgradBound ρ ω ^ 2 := by
        have hg := norm_ghwpSubgrad_le hρ hω (psaIter C S ρ ω u₀ α j)
        exact sq_le_sq' (by linarith [norm_nonneg (ghwpSubgrad ρ ω (psaIter C S ρ ω u₀ α j))]) hg
      rw [mul_comm (ghwpSubgradBound ρ ω ^ 2)]
      exact mul_le_mul_of_nonneg_left hgb (sq_nonneg _)
    linarith

/-- Quasi-Fejér convergence lemma: if `‖u (k + 1) - z‖^2 ≤ ‖u k - z‖^2 - e k + c k` with
`0 ≤ e k` and `Summable c`, then `e` is summable and `‖u k - z‖^2` converges to a nonnegative
limit `l : ℝ`. -/
theorem tendsto_norm_sq_of_quasiFejer {H : Type*} [SeminormedAddCommGroup H]
    (u : ℕ → H) (z : H) (e c : ℕ → ℝ)
    (hrec : ∀ k, ‖u (k + 1) - z‖ ^ 2 ≤ ‖u k - z‖ ^ 2 - e k + c k)
    (he : ∀ k, 0 ≤ e k) (hc : Summable c) :
    Summable e ∧ ∃ l : ℝ, 0 ≤ l ∧ Tendsto (fun k ↦ ‖u k - z‖ ^ 2) atTop (𝓝 l) := by
  let η : ℕ → ℝ := fun k ↦ max (c k) 0
  have hη_nonneg : ∀ k, 0 ≤ η k := fun _ ↦ le_max_right _ _
  have hη_sum : Summable η :=
    Summable.of_nonneg_of_le hη_nonneg (fun k ↦ max_le (le_abs_self _) (abs_nonneg _)) hc.abs
  have hstep_sq : ∀ k, ‖u (k + 1) - z‖ ^ 2 ≤ ‖u k - z‖ ^ 2 + η k := fun k ↦ by
    have hc_le : c k ≤ η k := le_max_left _ _
    linarith [hrec k, he k]
  have hstep_cum : ∀ k,
      ‖u (k + 1) - z‖ ^ 2 + ∑ j ∈ Finset.range (k + 1), e j ≤
        (‖u k - z‖ ^ 2 + ∑ j ∈ Finset.range k, e j) + η k := fun k ↦ by
    rw [Finset.sum_range_succ]
    have hc_le : c k ≤ η k := le_max_left _ _
    linarith [hrec k]
  obtain ⟨B, hB⟩ := Optimization.bddAbove_of_quasiFejer
    (α := fun k ↦ ‖u k - z‖ ^ 2 + ∑ j ∈ Finset.range k, e j) hη_nonneg hη_sum hstep_cum
  have he_sum : Summable e := by
    refine summable_of_sum_range_le he (c := B) fun N ↦ ?_
    have hBN := hB (Set.mem_range_self N)
    linarith [sq_nonneg ‖u N - z‖]
  exact ⟨he_sum, Optimization.tendsto_of_nonneg_quasiFejer
    (fun _ ↦ sq_nonneg _) hη_nonneg hη_sum hstep_sq⟩

private lemma exists_ge_obj_sub_lt {m : ℕ} [NeZero m] {E : Type*} [NormedAddCommGroup E]
    {ρ ω : Fin m → ℝ} (J_star : ℝ) {u : ℕ → GHWPPoint m E} {α : ℕ → ℝ}
    (hα_pos : ∀ k, 0 < α k) (hα_div : ¬ Summable α)
    (he_sum : Summable (fun k ↦ 2 * α k * (ghwpObj ρ ω (u k) - J_star)))
    {δ : ℝ} (hδ : 0 < δ) (K : ℕ) :
    ∃ k ≥ K, ghwpObj ρ ω (u k) - J_star < δ := by
  by_contra hno
  push Not at hno
  have hle : ∀ j : ℕ, 0 ≤ 2 * δ * α (j + K) ∧
      2 * δ * α (j + K) ≤ 2 * α (j + K) * (ghwpObj ρ ω (u (j + K)) - J_star) := fun j ↦ by
    have hj : K ≤ j + K := Nat.le_add_left K j
    refine ⟨by positivity [hα_pos (j + K)], ?_⟩
    have hmul : δ * α (j + K) ≤ α (j + K) * (ghwpObj ρ ω (u (j + K)) - J_star) := by
      rw [mul_comm δ]
      exact mul_le_mul_of_nonneg_left (hno (j + K) hj) (hα_pos (j + K)).le
    linarith
  have hsum_shift : Summable (fun j ↦ 2 * α (j + K) * (ghwpObj ρ ω (u (j + K)) - J_star)) :=
    (summable_nat_add_iff K).mpr he_sum
  have hsum_mul : Summable (fun j ↦ 2 * δ * α (j + K)) :=
    Summable.of_nonneg_of_le (fun j ↦ (hle j).1) (fun j ↦ (hle j).2) hsum_shift
  have hsum_α_shift : Summable (fun j ↦ α (j + K)) := by
    have heq : (fun j ↦ α (j + K)) = fun j ↦ (2 * δ)⁻¹ * (2 * δ * α (j + K)) := by
      ext j; field_simp [hδ.ne']
    rw [heq]
    exact hsum_mul.mul_left _
  exact hα_div ((summable_nat_add_iff K).mp hsum_α_shift)

private lemma exists_strictMono_tendsto_optVal {m : ℕ} [NeZero m] {E : Type*}
    [NormedAddCommGroup E] {ρ ω : Fin m → ℝ} (J_star : ℝ) {u : ℕ → GHWPPoint m E}
    (hJ_ge : ∀ k, J_star ≤ ghwpObj ρ ω (u k)) {α : ℕ → ℝ}
    (hα_pos : ∀ k, 0 < α k) (hα_div : ¬ Summable α)
    (he_sum : Summable (fun k ↦ 2 * α k * (ghwpObj ρ ω (u k) - J_star))) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      Tendsto (fun n ↦ ghwpObj ρ ω (u (ψ n))) atTop (𝓝 J_star) := by
  classical
  have hex : ∀ (n K : ℕ), ∃ k ≥ K, ghwpObj ρ ω (u k) - J_star < 1 / ((n : ℝ) + 1) :=
    fun n K ↦ exists_ge_obj_sub_lt J_star hα_pos hα_div he_sum (by positivity) K
  let ψ : ℕ → ℕ := Nat.rec
    (Classical.choose (hex 0 0))
    (fun n prev ↦ Classical.choose (hex (n + 1) (prev + 1)))
  have hψ_spec : ∀ n : ℕ, ghwpObj ρ ω (u (ψ n)) - J_star < 1 / ((n : ℝ) + 1) := by
    intro n
    cases n with
    | zero => exact (Classical.choose_spec (hex 0 0)).2
    | succ n => exact (Classical.choose_spec (hex (n + 1) (ψ n + 1))).2
  have hψ_lt : ∀ n : ℕ, ψ n < ψ (n + 1) := fun n ↦
    Nat.lt_of_succ_le (Classical.choose_spec (hex (n + 1) (ψ n + 1))).1
  have hψ_mono : StrictMono ψ := strictMono_nat_of_lt_succ hψ_lt
  have hlim_sub : Tendsto (fun n ↦ ghwpObj ρ ω (u (ψ n)) - J_star) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat
      (Eventually.of_forall fun n ↦ sub_nonneg.mpr (hJ_ge (ψ n)))
      (Eventually.of_forall fun n ↦ (hψ_spec n).le)
  refine ⟨ψ, hψ_mono, ?_⟩
  simpa using hlim_sub.add_const J_star

/-- **Convergence of the Projected Subgradient Algorithm**: under `2 ≤ m`, nonempty closed convex
pairwise disjoint constraint sets `C_1, ..., C_m, S` in a finite-dimensional real inner product
space with at least one set bounded, `0 ≤ ρ`, `0 < ω`, feasible initialization
`u₀ ∈ ghwpFeasible C S`, and diminishing square-summable non-summable step sizes (`0 < α_k`,
`¬ Summable α`, `Summable (α · ^ 2)`), the best objective value `psaBestVal` converges to
`ghwpOptVal` and the iterate sequence `psaIter` converges to an optimal solution. -/
theorem psa_convergence {m : ℕ} [NeZero m] (hm : 2 ≤ m) {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {C : Fin m → Set E} {S : Set E}
    (hneC : ∀ i, (C i).Nonempty) (hneS : S.Nonempty)
    (hclosedC : ∀ i, IsClosed (C i)) (hclosedS : IsClosed S)
    (hconvC : ∀ i, Convex ℝ (C i)) (hconvS : Convex ℝ S)
    (hdisjC : ∀ i j : Fin m, i ≠ j → Disjoint (C i) (C j))
    (hdisjS : ∀ i : Fin m, Disjoint (C i) S)
    {ρ ω : Fin m → ℝ} (hρ : ∀ i, 0 ≤ ρ i) (hω : ∀ i, 0 < ω i)
    (hbdd : Bornology.IsBounded S ∨ ∃ i : Fin m, Bornology.IsBounded (C i))
    {u₀ : GHWPPoint m E} (hu₀ : u₀ ∈ ghwpFeasible C S)
    {α : ℕ → ℝ} (hα_pos : ∀ k, 0 < α k) (hα_div : ¬ Summable α)
    (hα_sq : Summable (fun k ↦ α k ^ 2)) :
    Tendsto (fun N ↦ psaBestVal (fun k ↦ ghwpObj ρ ω (psaIter C S ρ ω u₀ α k)) N)
        atTop (𝓝 (ghwpOptVal ρ ω C S)) ∧
      ∃ u_star : GHWPPoint m E, IsGHWPOptimal ρ ω C S u_star ∧
        Tendsto (psaIter C S ρ ω u₀ α) atTop (𝓝 u_star) := by
  have hω0 : ∀ i, 0 ≤ ω i := fun i ↦ (hω i).le
  have hα0 : ∀ k, 0 ≤ α k := fun k ↦ (hα_pos k).le
  have hne_feas : (ghwpFeasible C S).Nonempty := (nonempty_ghwpFeasible_iff C S).mpr ⟨hneC, hneS⟩
  obtain ⟨u₀_star, hu₀_opt⟩ :=
    exists_isGHWPOptimal_of_pos_omega hneC hneS hclosedC hclosedS hρ hω hbdd
  have hu₀_star_eq := (isGHWPOptimal_iff_eq_ghwpOptVal hρ hω0 hne_feas).mp hu₀_opt
  set u := psaIter C S ρ ω u₀ α
  set f := fun k ↦ ghwpObj ρ ω (u k)
  set J_star := ghwpOptVal ρ ω C S
  have hu_feas : ∀ k, u k ∈ ghwpFeasible C S :=
    psaIter_mem_ghwpFeasible hclosedC hclosedS hconvC hconvS hu₀ α
  have hf_ge : ∀ k, J_star ≤ f k := fun k ↦ ghwpOptVal_le_of_mem hρ hω0 (hu_feas k)
  have hbest_lim : Tendsto (fun N ↦ psaBestVal f N) atTop (𝓝 J_star) := by
    set C₀ : ℝ := ‖u₀ - u₀_star‖ ^ 2 + ghwpSubgradBound ρ ω ^ 2 * ∑' k, α k ^ 2
    have hsum_α_top : Tendsto (fun N ↦ ∑ k ∈ Finset.range N, α k) atTop atTop :=
      (not_summable_iff_tendsto_nat_atTop_of_nonneg hα0).mp hα_div
    have hbound_lim : Tendsto (fun N ↦ C₀ / (2 * ∑ k ∈ Finset.range N, α k)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (hsum_α_top.const_mul_atTop zero_lt_two)
    have hsub_lim : Tendsto (fun N ↦ psaBestVal f N - J_star) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound_lim ?_ ?_
      · filter_upwards [eventually_gt_atTop 0] with N hN
        obtain ⟨k, _, hk_eq⟩ := exists_lt_eq_psaBestVal f hN
        exact sub_nonneg.mpr (hk_eq ▸ hf_ge k)
      · filter_upwards [eventually_gt_atTop 0] with N hN
        have hpos_sum : 0 < ∑ k ∈ Finset.range N, α k :=
          Finset.sum_pos (fun k _ ↦ hα_pos k) (Finset.nonempty_range_iff.mpr hN.ne')
        have hreg := sum_mul_sub_opt_le hm hclosedC hclosedS hconvC hconvS hdisjC hdisjS
          hρ hω0 hu₀ hu₀_star_eq.1 hα0 N
        rw [hu₀_star_eq.2] at hreg
        have hlow_sum : (∑ k ∈ Finset.range N, α k) * (psaBestVal f N - J_star) ≤
            ∑ k ∈ Finset.range N, α k * (f k - J_star) := by
          rw [Finset.sum_mul]
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hle := sub_le_sub_right (psaBestVal_le f (Finset.mem_range.mp hk)) J_star
          exact mul_le_mul_of_nonneg_left hle (hα0 k)
        have hsq_le : ∑ k ∈ Finset.range N, α k ^ 2 ≤ ∑' k, α k ^ 2 :=
          hα_sq.sum_le_tsum (Finset.range N) fun k _ ↦ sq_nonneg (α k)
        have hC₀_le : (1 / 2 : ℝ) * ‖u₀ - u₀_star‖ ^ 2 +
            (ghwpSubgradBound ρ ω ^ 2 / 2) * ∑ k ∈ Finset.range N, α k ^ 2 ≤ C₀ / 2 := by
          dsimp only [C₀]
          linarith [mul_le_mul_of_nonneg_left hsq_le (sq_nonneg (ghwpSubgradBound ρ ω))]
        have hdiv : (∑ k ∈ Finset.range N, α k) * (psaBestVal f N - J_star) ≤ C₀ / 2 :=
          hlow_sum.trans (hreg.trans hC₀_le)
        rw [le_div_iff₀ (mul_pos zero_lt_two hpos_sum)]
        linarith
    simpa using hsub_lim.add_const J_star
  refine ⟨hbest_lim, ?_⟩
  have hrec_opt : ∀ (z : GHWPPoint m E), z ∈ ghwpFeasible C S → ghwpObj ρ ω z = J_star →
      Summable (fun k ↦ 2 * α k * (f k - J_star)) ∧
        ∃ l : ℝ, 0 ≤ l ∧ Tendsto (fun k ↦ ‖u k - z‖ ^ 2) atTop (𝓝 l) := by
    intro z hz hz_val
    refine tendsto_norm_sq_of_quasiFejer u z
      (fun k ↦ 2 * α k * (f k - J_star))
      (fun k ↦ ghwpSubgradBound ρ ω ^ 2 * α k ^ 2) ?_ ?_ (hα_sq.mul_left _)
    · intro k
      have hone := psa_one_step_ineq hm hclosedC hclosedS hconvC hconvS hdisjC hdisjS
        hρ hω0 hu₀ hz (hα0 k)
      rw [hz_val] at hone
      have hgb : ‖ghwpSubgrad ρ ω (u k)‖ ^ 2 ≤ ghwpSubgradBound ρ ω ^ 2 := by
        have hg := norm_ghwpSubgrad_le hρ hω0 (u k)
        exact sq_le_sq' (by linarith [norm_nonneg (ghwpSubgrad ρ ω (u k))]) hg
      have hmul : α k ^ 2 * ‖ghwpSubgrad ρ ω (u k)‖ ^ 2 ≤
          ghwpSubgradBound ρ ω ^ 2 * α k ^ 2 := by
        rw [mul_comm (ghwpSubgradBound ρ ω ^ 2)]
        exact mul_le_mul_of_nonneg_left hgb (sq_nonneg _)
      linarith
    · intro k
      exact mul_nonneg (mul_nonneg zero_le_two (hα0 k)) (sub_nonneg.mpr (hf_ge k))
  obtain ⟨he_sum, l₀, _, hl₀_lim⟩ := hrec_opt u₀_star hu₀_star_eq.1 hu₀_star_eq.2
  obtain ⟨ψ, hψ_mono, hψ_lim⟩ :=
    exists_strictMono_tendsto_optVal J_star hf_ge hα_pos hα_div he_sum
  obtain ⟨M₀, hM₀⟩ := hl₀_lim.bddAbove_range
  let R : ℝ := √(max M₀ 0) + ‖u₀_star‖
  have hu_ball : ∀ k : ℕ, u k ∈ Metric.closedBall (0 : GHWPPoint m E) R := by
    intro k
    rw [Metric.mem_closedBall, dist_zero_right]
    have hk_sq : ‖u k - u₀_star‖ ^ 2 ≤ max M₀ 0 :=
      (hM₀ (Set.mem_range_self k)).trans (le_max_left _ _)
    have hk_norm : ‖u k - u₀_star‖ ≤ √(max M₀ 0) := Real.le_sqrt_of_sq_le hk_sq
    calc ‖u k‖ = ‖(u k - u₀_star) + u₀_star‖ := by abel_nf
      _ ≤ ‖u k - u₀_star‖ + ‖u₀_star‖ := norm_add_le _ _
      _ ≤ R := by dsimp only [R]; linarith
  have hcompact : IsCompact (Metric.closedBall (0 : GHWPPoint m E) R) :=
    isCompact_closedBall 0 R
  obtain ⟨u_star, _, σ, hσ_mono, hσ_lim⟩ :=
    hcompact.tendsto_subseq (fun n ↦ hu_ball (ψ n))
  let φ : ℕ → ℕ := ψ ∘ σ
  have hφ_mono : StrictMono φ := hψ_mono.comp hσ_mono
  have hu_star_feas : u_star ∈ ghwpFeasible C S :=
    (isClosed_ghwpFeasible hclosedC hclosedS).mem_of_tendsto hσ_lim
      (Eventually.of_forall fun n ↦ hu_feas (φ n))
  have hJ_lim₁ : Tendsto (fun n ↦ f (φ n)) atTop (𝓝 (ghwpObj ρ ω u_star)) :=
    (continuous_ghwpObj ρ ω).continuousAt.tendsto.comp hσ_lim
  have hJ_lim₂ : Tendsto (fun n ↦ f (φ n)) atTop (𝓝 J_star) :=
    hψ_lim.comp hσ_mono.tendsto_atTop
  have hu_star_val : ghwpObj ρ ω u_star = J_star := tendsto_nhds_unique hJ_lim₁ hJ_lim₂
  have hu_star_opt : IsGHWPOptimal ρ ω C S u_star :=
    (isGHWPOptimal_iff_eq_ghwpOptVal hρ hω0 hne_feas).mpr ⟨hu_star_feas, hu_star_val⟩
  obtain ⟨_, L, _, hL_lim⟩ := hrec_opt u_star hu_star_feas hu_star_val
  have hsub_sq_zero : Tendsto (fun n ↦ ‖u (φ n) - u_star‖ ^ 2) atTop (𝓝 0) := by
    have hnorm_zero : Tendsto (fun n ↦ ‖u (φ n) - u_star‖) atTop (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp hσ_lim
    simpa using hnorm_zero.pow 2
  have hL_zero : L = 0 :=
    tendsto_nhds_unique (hL_lim.comp hφ_mono.tendsto_atTop) hsub_sq_zero
  have hsq_zero : Tendsto (fun k ↦ ‖u k - u_star‖ ^ 2) atTop (𝓝 0) := hL_zero ▸ hL_lim
  have hu_lim : Tendsto u atTop (𝓝 u_star) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_zero
    simpa [Real.sqrt_zero, Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using hsqrt
  exact ⟨u_star, hu_star_opt, hu_lim⟩

end ProjectedSubgradient

/-! ### Harmonic step size and Algorithm 1 -/

section HarmonicAndAlgorithm

/-- Harmonic step-size rule `α_k = 1 / (k + 1)` (`1/1, 1/2, 1/3, ...`) for `k : ℕ`. -/
@[expose] noncomputable def harmonicStep (k : ℕ) : ℝ :=
  1 / ((k : ℝ) + 1)

/-- Definitional unfolding of `Papers.arxiv_2603_00071.harmonicStep`. -/
theorem harmonicStep_def : harmonicStep = fun k : ℕ ↦ 1 / ((k : ℝ) + 1) := rfl

/-- Evaluation formula for `Papers.arxiv_2603_00071.harmonicStep`. -/
@[simp, grind =]
theorem harmonicStep_apply (k : ℕ) : harmonicStep k = 1 / ((k : ℝ) + 1) := rfl

/-- Positivity of `harmonicStep k` for all `k : ℕ`. -/
theorem harmonicStep_pos (k : ℕ) : 0 < harmonicStep k := by
  rw [harmonicStep_apply]
  positivity

/-- Divergence of the harmonic step-size series `∑ k, harmonicStep k`. -/
theorem not_summable_harmonicStep : ¬ Summable harmonicStep := by
  have heq : harmonicStep = fun k : ℕ ↦ 1 / ((k + 1 : ℕ) : ℝ) := by
    ext k; rw [harmonicStep_apply, Nat.cast_add, Nat.cast_one]
  rw [heq, summable_nat_add_iff (f := fun n : ℕ ↦ 1 / (n : ℝ)) 1]
  exact Real.not_summable_one_div_natCast

/-- Square-summability of the harmonic step-size sequence `∑ k, (harmonicStep k)^2`. -/
theorem summable_harmonicStep_sq : Summable (fun k ↦ harmonicStep k ^ 2) := by
  have heq : (fun k : ℕ ↦ harmonicStep k ^ 2) = fun k : ℕ ↦ 1 / ((k + 1 : ℕ) : ℝ) ^ 2 := by
    ext k; rw [harmonicStep_apply, div_pow, one_pow, Nat.cast_add, Nat.cast_one]
  rw [heq, summable_nat_add_iff (f := fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) 1]
  exact Real.summable_one_div_nat_pow.mpr one_lt_two

/-- Convergence of the Projected Subgradient Algorithm under the harmonic step-size rule
`harmonicStep k = 1 / (k + 1)`. -/
theorem psa_convergence_harmonic {m : ℕ} [NeZero m] (hm : 2 ≤ m) {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {C : Fin m → Set E} {S : Set E}
    (hneC : ∀ i, (C i).Nonempty) (hneS : S.Nonempty)
    (hclosedC : ∀ i, IsClosed (C i)) (hclosedS : IsClosed S)
    (hconvC : ∀ i, Convex ℝ (C i)) (hconvS : Convex ℝ S)
    (hdisjC : ∀ i j : Fin m, i ≠ j → Disjoint (C i) (C j))
    (hdisjS : ∀ i : Fin m, Disjoint (C i) S)
    {ρ ω : Fin m → ℝ} (hρ : ∀ i, 0 ≤ ρ i) (hω : ∀ i, 0 < ω i)
    (hbdd : Bornology.IsBounded S ∨ ∃ i : Fin m, Bornology.IsBounded (C i))
    {u₀ : GHWPPoint m E} (hu₀ : u₀ ∈ ghwpFeasible C S) :
    Tendsto (fun N ↦ psaBestVal (fun k ↦ ghwpObj ρ ω (psaIter C S ρ ω u₀ harmonicStep k)) N)
        atTop (𝓝 (ghwpOptVal ρ ω C S)) ∧
      ∃ u_star : GHWPPoint m E, IsGHWPOptimal ρ ω C S u_star ∧
        Tendsto (psaIter C S ρ ω u₀ harmonicStep) atTop (𝓝 u_star) :=
  psa_convergence hm hneC hneS hclosedC hclosedS hconvC hconvS hdisjC hdisjS hρ hω hbdd hu₀
    harmonicStep_pos not_summable_harmonicStep summable_harmonicStep_sq

/-- Bounded iterative loop of Algorithm 1 (PSA) starting at iteration `k` with `rem` steps
remaining, tracking `(u_cur, u_best, J_best)` and returning `(u_best, J_best)` upon meeting the
stopping condition `‖g^(k)‖ < ε ∨ |J^(k+1) - J^(k)| < ε` or exhausting `rem` iterations. -/
@[expose] noncomputable def psaLoop {m : ℕ} [NeZero m] {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (C : Fin m → Set E) (S : Set E)
    (ρ ω : Fin m → ℝ) (ε : ℝ) :
    ℕ → ℕ → GHWPPoint m E × GHWPPoint m E × ℝ → GHWPPoint m E × ℝ
  | _, 0, (_, u_best, J_best) => (u_best, J_best)
  | k, rem + 1, (u_cur, u_best, J_best) =>
    let g := ghwpSubgrad ρ ω u_cur
    let α := harmonicStep k
    let u_next := Optimization.projSubgradStep (ghwpFeasible C S) α g u_cur
    let J_cur := ghwpObj ρ ω u_cur
    let J_next := ghwpObj ρ ω u_next
    let best := @ite (GHWPPoint m E × ℝ) (J_next < J_best) (Classical.propDecidable _)
      (u_next, J_next) (u_best, J_best)
    @ite (GHWPPoint m E × ℝ) (‖g‖ < ε ∨ |J_next - J_cur| < ε) (Classical.propDecidable _)
      best (psaLoop C S ρ ω ε (k + 1) rem (u_next, best.1, best.2))

/-- Base-case evaluation `psaLoop ... k 0 state = (state.2.1, state.2.2)`. -/
@[simp, grind =]
theorem psaLoop_zero {m : ℕ} [NeZero m] {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (C : Fin m → Set E) (S : Set E)
    (ρ ω : Fin m → ℝ) (ε : ℝ) (k : ℕ) (state : GHWPPoint m E × GHWPPoint m E × ℝ) :
    psaLoop C S ρ ω ε k 0 state = (state.2.1, state.2.2) := rfl

/-- Step-case evaluation for `psaLoop ... k (rem + 1) (u_cur, u_best, J_best)`. -/
theorem psaLoop_succ {m : ℕ} [NeZero m] {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (C : Fin m → Set E) (S : Set E)
    (ρ ω : Fin m → ℝ) (ε : ℝ) (k rem : ℕ) (u_cur u_best : GHWPPoint m E) (J_best : ℝ) :
    psaLoop C S ρ ω ε k (rem + 1) (u_cur, u_best, J_best) =
      let g := ghwpSubgrad ρ ω u_cur
      let α := harmonicStep k
      let u_next := Optimization.metricProj (ghwpFeasible C S) (u_cur - α • g)
      let J_cur := ghwpObj ρ ω u_cur
      let J_next := ghwpObj ρ ω u_next
      let best := @ite (GHWPPoint m E × ℝ) (J_next < J_best) (Classical.propDecidable _)
        (u_next, J_next) (u_best, J_best)
      @ite (GHWPPoint m E × ℝ) (‖g‖ < ε ∨ |J_next - J_cur| < ε) (Classical.propDecidable _)
        best (psaLoop C S ρ ω ε (k + 1) rem (u_next, best.1, best.2)) := rfl

/-- Complete execution of Algorithm 1 (PSA) for up to `K_max` iterations from `u₀` with stopping
tolerance `ε`, returning `(u_best, J_best)`. -/
@[expose] noncomputable def psaRun {m : ℕ} [NeZero m] {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (C : Fin m → Set E) (S : Set E)
    (ρ ω : Fin m → ℝ) (u₀ : GHWPPoint m E) (ε : ℝ) (K_max : ℕ) : GHWPPoint m E × ℝ :=
  psaLoop C S ρ ω ε 0 K_max (u₀, u₀, ghwpObj ρ ω u₀)

/-- Definitional unfolding of `Papers.arxiv_2603_00071.psaRun`. -/
theorem psaRun_def {m : ℕ} [NeZero m] {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (C : Fin m → Set E) (S : Set E)
    (ρ ω : Fin m → ℝ) (u₀ : GHWPPoint m E) (ε : ℝ) (K_max : ℕ) :
    psaRun C S ρ ω u₀ ε K_max = psaLoop C S ρ ω ε 0 K_max (u₀, u₀, ghwpObj ρ ω u₀) := rfl

private lemma psaLoop_invariant {m : ℕ} [NeZero m] {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (C : Fin m → Set E) (S : Set E)
    (ρ ω : Fin m → ℝ) (u₀ : GHWPPoint m E) (ε : ℝ) (rem : ℕ) :
    ∀ (k : ℕ) (u_best : GHWPPoint m E) (J_best : ℝ),
      J_best = ghwpObj ρ ω u_best →
      (∃ j ≤ k, u_best = psaIter C S ρ ω u₀ harmonicStep j) →
      let res := psaLoop C S ρ ω ε k rem
        (psaIter C S ρ ω u₀ harmonicStep k, u_best, J_best)
      (∃ j ≤ k + rem, res.1 = psaIter C S ρ ω u₀ harmonicStep j) ∧
        res.2 = ghwpObj ρ ω res.1 ∧ res.2 ≤ J_best := by
  induction rem with
  | zero =>
    intro k u_best J_best hJ hj
    dsimp only
    rw [psaLoop_zero, Nat.add_zero]
    exact ⟨hj, hJ, le_rfl⟩
  | succ rem ih =>
    intro k u_best J_best hJ hj
    dsimp only
    rw [psaLoop_succ]
    dsimp only
    set u_cur := psaIter C S ρ ω u₀ harmonicStep k
    set u_next := Optimization.metricProj (ghwpFeasible C S)
      (u_cur - harmonicStep k • ghwpSubgrad ρ ω u_cur)
    have hu_next_eq : u_next = psaIter C S ρ ω u₀ harmonicStep (k + 1) :=
      (psaIter_succ C S ρ ω u₀ harmonicStep k).symm
    set J_next := ghwpObj ρ ω u_next
    set best := @ite (GHWPPoint m E × ℝ) (J_next < J_best) (Classical.propDecidable _)
      (u_next, J_next) (u_best, J_best)
    have hbest_eq : best.2 = ghwpObj ρ ω best.1 := by
      dsimp only [best]
      split_ifs
      · rfl
      · exact hJ
    have hbest_le : best.2 ≤ J_best := by
      dsimp only [best]
      split_ifs with hlt
      · exact hlt.le
      · exact le_rfl
    have hbest_iter : ∃ j ≤ k + 1, best.1 = psaIter C S ρ ω u₀ harmonicStep j := by
      dsimp only [best]
      split_ifs
      · exact ⟨k + 1, le_rfl, hu_next_eq⟩
      · obtain ⟨j, hj_le, hj_eq⟩ := hj
        exact ⟨j, Nat.le_succ_of_le hj_le, hj_eq⟩
    split_ifs
    · refine ⟨?_, hbest_eq, hbest_le⟩
      obtain ⟨j, hj_le, hj_eq⟩ := hbest_iter
      exact ⟨j, hj_le.trans (by omega), hj_eq⟩
    · rw [hu_next_eq]
      have hih := ih (k + 1) best.1 best.2 hbest_eq hbest_iter
      rw [show k + 1 + rem = k + (rem + 1) by omega] at hih
      exact ⟨hih.1, hih.2.1, hih.2.2.trans hbest_le⟩

/-- The solution point `(psaRun ...).1` returned by Algorithm 1 equals `psaIter` at some
iteration index `j ≤ K_max`. -/
theorem psaRun_eq_psaIter {m : ℕ} [NeZero m] {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (C : Fin m → Set E) (S : Set E)
    (ρ ω : Fin m → ℝ) (u₀ : GHWPPoint m E) (ε : ℝ) (K_max : ℕ) :
    ∃ j ≤ K_max, (psaRun C S ρ ω u₀ ε K_max).1 = psaIter C S ρ ω u₀ harmonicStep j := by
  have hinv := psaLoop_invariant C S ρ ω u₀ ε K_max 0 u₀ (ghwpObj ρ ω u₀) rfl ⟨0, le_rfl, rfl⟩
  rw [psaRun_def]
  simpa [psaIter_zero] using hinv.1

/-- Under closed convex constraints and feasible initialization `u₀ ∈ ghwpFeasible C S`, the
point `(psaRun ...).1` returned by Algorithm 1 remains feasible in `ghwpFeasible C S`. -/
theorem psaRun_mem_ghwpFeasible {m : ℕ} [NeZero m] {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {C : Fin m → Set E} {S : Set E}
    (hclosedC : ∀ i, IsClosed (C i)) (hclosedS : IsClosed S)
    (hconvC : ∀ i, Convex ℝ (C i)) (hconvS : Convex ℝ S)
    (ρ ω : Fin m → ℝ) {u₀ : GHWPPoint m E} (hu₀ : u₀ ∈ ghwpFeasible C S)
    (ε : ℝ) (K_max : ℕ) :
    (psaRun C S ρ ω u₀ ε K_max).1 ∈ ghwpFeasible C S := by
  obtain ⟨j, _, hj_eq⟩ := psaRun_eq_psaIter C S ρ ω u₀ ε K_max
  rw [hj_eq]
  exact psaIter_mem_ghwpFeasible hclosedC hclosedS hconvC hconvS hu₀ harmonicStep j

/-- The objective value `(psaRun ...).2` returned by Algorithm 1 equals `ghwpObj ρ ω` evaluated
at the returned point `(psaRun ...).1`. -/
theorem psaRun_obj_eq {m : ℕ} [NeZero m] {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (C : Fin m → Set E) (S : Set E)
    (ρ ω : Fin m → ℝ) (u₀ : GHWPPoint m E) (ε : ℝ) (K_max : ℕ) :
    (psaRun C S ρ ω u₀ ε K_max).2 = ghwpObj ρ ω (psaRun C S ρ ω u₀ ε K_max).1 := by
  have hinv := psaLoop_invariant C S ρ ω u₀ ε K_max 0 u₀ (ghwpObj ρ ω u₀) rfl ⟨0, le_rfl, rfl⟩
  rw [psaRun_def]
  simpa [psaIter_zero] using hinv.2.1

/-- The objective value `(psaRun ...).2` returned by Algorithm 1 never exceeds the initial
objective value `ghwpObj ρ ω u₀`. -/
theorem psaRun_obj_le_init {m : ℕ} [NeZero m] {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (C : Fin m → Set E) (S : Set E)
    (ρ ω : Fin m → ℝ) (u₀ : GHWPPoint m E) (ε : ℝ) (K_max : ℕ) :
    (psaRun C S ρ ω u₀ ε K_max).2 ≤ ghwpObj ρ ω u₀ := by
  have hinv := psaLoop_invariant C S ρ ω u₀ ε K_max 0 u₀ (ghwpObj ρ ω u₀) rfl ⟨0, le_rfl, rfl⟩
  rw [psaRun_def]
  simpa [psaIter_zero] using hinv.2.2

/-- The best objective value `psaBestVal` over the first `K_max + 1` iterates `0, ..., K_max` is
bounded above by the objective value `(psaRun ...).2` returned by Algorithm 1 (which may stop early
before `K_max` iterations). -/
theorem psaBestVal_le_psaRun_obj {m : ℕ} [NeZero m] {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (C : Fin m → Set E) (S : Set E)
    (ρ ω : Fin m → ℝ) (u₀ : GHWPPoint m E) (ε : ℝ) (K_max : ℕ) :
    psaBestVal (fun k ↦ ghwpObj ρ ω (psaIter C S ρ ω u₀ harmonicStep k)) (K_max + 1) ≤
      (psaRun C S ρ ω u₀ ε K_max).2 := by
  obtain ⟨j, hj_le, hj_eq⟩ := psaRun_eq_psaIter C S ρ ω u₀ ε K_max
  rw [psaRun_obj_eq, hj_eq]
  exact psaBestVal_le _ (Nat.lt_succ_of_le hj_le)

end HarmonicAndAlgorithm

end Papers.arxiv_2603_00071
