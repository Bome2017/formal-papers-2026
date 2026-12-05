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

public import PaperLib.Optimization.FirstOrder.BregmanIteration
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Papers.arxiv_2603_00071.Formulation

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Papers.arxiv_2603_00071.SubdifferentialCalculus

/-!
# First-Order Optimality Conditions for the Generalized Heron–Waist Problem

This module formalizes Section 3.3 (Optimality Conditions: `(O1)`–`(O3)` and Theorem 3.7, lines
995–1219) of *A Generalized Heron--Waist Problem:
Optimality Conditions and Convergence Analysis*
(`Heron_Waist_Final.tex`, `arXiv:2603.00071v1`).

## Main declarations

- **Gradient force vectors**: `Papers.arxiv_2603_00071.ghwpChainForce`,
  `Papers.arxiv_2603_00071.ghwpChainForce_def`, `Papers.arxiv_2603_00071.ghwpChainForce_apply`,
  `Papers.arxiv_2603_00071.ghwpHubForce`, `Papers.arxiv_2603_00071.ghwpHubForce_def`,
  `Papers.arxiv_2603_00071.ghwpHubForce_apply`, `Papers.arxiv_2603_00071.ghwpGrad`,
  `Papers.arxiv_2603_00071.ghwpGrad_def`, `Papers.arxiv_2603_00071.ghwpGrad_fst_apply`,
  `Papers.arxiv_2603_00071.ghwpGrad_withLp_fst_apply`, `Papers.arxiv_2603_00071.ghwpGrad_snd`,
  `Papers.arxiv_2603_00071.ghwpGrad_withLp_snd`,
  `Papers.arxiv_2603_00071.ghwpChainForce_eq_zero_of_degenerate`.
- **Fréchet gradient, subdifferential & convex Fermat characterization**:
  `Papers.arxiv_2603_00071.hasGradientAt_ghwpObj`,
  `Papers.arxiv_2603_00071.hasGradientAt_ghwpObj_of_ne`,
  `Papers.arxiv_2603_00071.hilbertSubdiff_ghwpObj_eq_singleton`,
  `Papers.arxiv_2603_00071.isGHWPOptimal_iff_neg_mem_normalCone`.
- **Cyclic force cancellation & global normal balance**:
  `Papers.arxiv_2603_00071.sum_ghwpChainForce_add_ghwpHubForce`,
  `Papers.arxiv_2603_00071.globalNormalBalance_of_chain_hub_equilibrium`.
- **Equilibrium characterization & interior corollaries**:
  `Papers.arxiv_2603_00071.isGHWPOptimal_iff_equilibrium`,
  `Papers.arxiv_2603_00071.isGHWPOptimal_iff_equilibrium_of_ne`,
  `Papers.arxiv_2603_00071.isGHWPOptimal_iff_equilibrium_one`,
  `Papers.arxiv_2603_00071.chainForce_eq_zero_of_isGHWPOptimal_of_mem_interior`,
  `Papers.arxiv_2603_00071.hubForce_eq_zero_of_isGHWPOptimal_of_mem_interior`.

## Source correspondence

Anchored to Section 3.3 (`\label{subsec:optimality_conditions}`, lines 995–1219) of
`Heron_Waist_Final.tex`:
- `\label{eq:chain_equilibrium}` (`(O1)`): `Papers.arxiv_2603_00071.ghwpChainForce` and the chain
  equilibrium equations in `Papers.arxiv_2603_00071.isGHWPOptimal_iff_equilibrium`.
- `\label{eq:hub_equilibrium}` (`(O2)`): `Papers.arxiv_2603_00071.ghwpHubForce` and the hub
  equilibrium equation in `Papers.arxiv_2603_00071.isGHWPOptimal_iff_equilibrium`.
- `\label{eq:global_balance}` (`(O3)`), `\label{eq:radial_cancel}`:
  `Papers.arxiv_2603_00071.sum_ghwpChainForce_add_ghwpHubForce` and
  `Papers.arxiv_2603_00071.globalNormalBalance_of_chain_hub_equilibrium`.
- `\label{eq:unconstrained_form}`–`\label{eq:optimality_equation}`:
  `Papers.arxiv_2603_00071.hasGradientAt_ghwpObj`,
  `Papers.arxiv_2603_00071.hilbertSubdiff_ghwpObj_eq_singleton`, and
  `Papers.arxiv_2603_00071.isGHWPOptimal_iff_neg_mem_normalCone`.
- `\label{thm:optimality_conditions}` (Theorem 3.7):
  `Papers.arxiv_2603_00071.isGHWPOptimal_iff_equilibrium` (together with the pointwise-distinct
  variant `Papers.arxiv_2603_00071.isGHWPOptimal_iff_equilibrium_of_ne` and the `m = 1` variant
  `Papers.arxiv_2603_00071.isGHWPOptimal_iff_equilibrium_one`).
- Interior normal-cone vanishing (`\label{GHWPzerosum}`, Section 3.2):
  `Papers.arxiv_2603_00071.chainForce_eq_zero_of_isGHWPOptimal_of_mem_interior` and
  `Papers.arxiv_2603_00071.hubForce_eq_zero_of_isGHWPOptimal_of_mem_interior`.
- Remark 1 item (4) (`\label{rem:nondegeneracy_necessity}`, lines 285–287):
  `Papers.arxiv_2603_00071.ghwpChainForce_eq_zero_of_degenerate`.

## Formalization notes

- **Boundary case `m = 1`**: In `\label{thm:optimality_conditions}` and
  `\eqref{eq:chain_equilibrium}`, the source assumes pairwise disjointness `C_i ∩ C_j = ∅`
  (`i ≠ j`) and deduces `a_i* ≠ a_{i+1}*` for every `i = 1, ..., m` (line 1089 of
  `Heron_Waist_Final.tex`). For `m = 1`, cyclic indexing identifies `a_2* = a_1* = a_0*`, so
  normalized perimeter vectors in `(O1)` have zero denominator. Requiring `2 ≤ m` ensures
  `i ≠ i + 1` in `Fin m` and hence `a_i* ≠ a_{i+1}*`
  (`Papers.arxiv_2603_00071.isGHWPOptimal_iff_equilibrium`); at `m = 1`, the waist perimeter
  term vanishes identically and the `(O1)`–`(O3)` equivalence holds under `C_0 ∩ S = ∅` alone
  (`Papers.arxiv_2603_00071.isGHWPOptimal_iff_equilibrium_one`, under `0⁻¹ • 0 = 0`).
- **Redundant closedness, nonemptiness, and finite-dimensionality hypotheses**: The source
  statement of Theorem 3.7 assumes `C_1, ..., C_m, S ⊂ ℝ^n`
  are nonempty and closed. In `Papers.arxiv_2603_00071.isGHWPOptimal_iff_equilibrium`, membership
  `u ∈ ghwpFeasible C S` (implied by both optimality and normal-cone membership) already witnesses
  nonemptiness of every constraint set, convex Moreau–Rockafellar calculus does not require
  closedness of the sets or finite dimensionality of `E`, and the full equivalence holds in any
  complete real inner product space for arbitrary convex sets.
- **Indexing convention**: `1`-based cyclic indices `1, ..., m` (`a_0 := a_m`, `a_{m+1} := a_1`)
  are formalized via `0`-based modular arithmetic on `Fin m` (`i - 1` and `i + 1`).
-/

public section

open Filter Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2603_00071

/-! ### Gradient force vectors matching (O1)–(O3) -/

section ForceVectors

/-- Chain-vertex gradient force vector at index `i : Fin m`:
`ρ (i - 1) • u_{i,i-1} + ρ i • u_{i,i+1} + ω i • u_{i,x}`, where `u_{i,y}` denotes the
normalized difference `(a_i - y) / ‖a_i - y‖`. -/
@[expose] noncomputable def ghwpChainForce {m : ℕ} [NeZero m] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (ρ ω : Fin m → ℝ) (u : GHWPPoint m E) (i : Fin m) : E :=
  ρ (i - 1) • (‖u.ofLp.1 i - u.ofLp.1 (i - 1)‖⁻¹ • (u.ofLp.1 i - u.ofLp.1 (i - 1))) +
    ρ i • (‖u.ofLp.1 i - u.ofLp.1 (i + 1)‖⁻¹ • (u.ofLp.1 i - u.ofLp.1 (i + 1))) +
    ω i • (‖u.ofLp.1 i - u.ofLp.2‖⁻¹ • (u.ofLp.1 i - u.ofLp.2))

/-- Definitional unfolding of `Papers.arxiv_2603_00071.ghwpChainForce`. -/
theorem ghwpChainForce_def {m : ℕ} [NeZero m] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (ρ ω : Fin m → ℝ) (u : GHWPPoint m E) (i : Fin m) :
    ghwpChainForce ρ ω u i =
      ρ (i - 1) • (‖u.ofLp.1 i - u.ofLp.1 (i - 1)‖⁻¹ • (u.ofLp.1 i - u.ofLp.1 (i - 1))) +
        ρ i • (‖u.ofLp.1 i - u.ofLp.1 (i + 1)‖⁻¹ • (u.ofLp.1 i - u.ofLp.1 (i + 1))) +
        ω i • (‖u.ofLp.1 i - u.ofLp.2‖⁻¹ • (u.ofLp.1 i - u.ofLp.2)) := rfl

/-- Evaluation formula for `Papers.arxiv_2603_00071.ghwpChainForce` on `ghwpMk a x`. -/
@[simp, grind =]
theorem ghwpChainForce_apply {m : ℕ} [NeZero m] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (ρ ω : Fin m → ℝ) (a : Fin m → E) (x : E) (i : Fin m) :
    ghwpChainForce ρ ω (ghwpMk a x) i =
      ρ (i - 1) • (‖a i - a (i - 1)‖⁻¹ • (a i - a (i - 1))) +
        ρ i • (‖a i - a (i + 1)‖⁻¹ • (a i - a (i + 1))) +
        ω i • (‖a i - x‖⁻¹ • (a i - x)) := rfl

/-- Hub-variable gradient force vector `∑ i, ω i • (‖x - a_i‖⁻¹ • (x - a_i))`. -/
@[expose] noncomputable def ghwpHubForce {m : ℕ} {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E]
    (ω : Fin m → ℝ) (u : GHWPPoint m E) : E :=
  ∑ i : Fin m, ω i • (‖u.ofLp.2 - u.ofLp.1 i‖⁻¹ • (u.ofLp.2 - u.ofLp.1 i))

/-- Definitional unfolding of `Papers.arxiv_2603_00071.ghwpHubForce`. -/
theorem ghwpHubForce_def {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ω : Fin m → ℝ) (u : GHWPPoint m E) :
    ghwpHubForce ω u =
      ∑ i : Fin m, ω i • (‖u.ofLp.2 - u.ofLp.1 i‖⁻¹ • (u.ofLp.2 - u.ofLp.1 i)) := rfl

/-- Evaluation formula for `Papers.arxiv_2603_00071.ghwpHubForce` on `ghwpMk a x`. -/
@[simp, grind =]
theorem ghwpHubForce_apply {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ω : Fin m → ℝ) (a : Fin m → E) (x : E) :
    ghwpHubForce ω (ghwpMk a x) = ∑ i : Fin m, ω i • (‖x - a i‖⁻¹ • (x - a i)) := rfl

/-- Composite gradient vector of `ghwpObj ρ ω` in `GHWPPoint m E`, assembling the chain forces
`ghwpChainForce ρ ω u` and the hub force `ghwpHubForce ω u`. -/
@[expose] noncomputable def ghwpGrad {m : ℕ} [NeZero m] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (ρ ω : Fin m → ℝ) (u : GHWPPoint m E) : GHWPPoint m E :=
  ghwpMk (ghwpChainForce ρ ω u) (ghwpHubForce ω u)

/-- Definitional unfolding of `Papers.arxiv_2603_00071.ghwpGrad`. -/
theorem ghwpGrad_def {m : ℕ} [NeZero m] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ρ ω : Fin m → ℝ) (u : GHWPPoint m E) :
    ghwpGrad ρ ω u = ghwpMk (ghwpChainForce ρ ω u) (ghwpHubForce ω u) := rfl

/-- Evaluating the `i`-th chain coordinate of `ghwpGrad ρ ω u`. -/
@[grind =]
theorem ghwpGrad_fst_apply {m : ℕ} [NeZero m] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (ρ ω : Fin m → ℝ) (u : GHWPPoint m E) (i : Fin m) :
    (ghwpGrad ρ ω u).ofLp.1 i = ghwpChainForce ρ ω u i := by
  rw [ghwpGrad_def, ghwpMk_fst_apply]

/-- Evaluating the `i`-th chain coordinate of `ghwpGrad ρ ω u` via `WithLp.fst`. -/
@[simp, grind =]
theorem ghwpGrad_withLp_fst_apply {m : ℕ} [NeZero m] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (ρ ω : Fin m → ℝ) (u : GHWPPoint m E) (i : Fin m) :
    (WithLp.fst (ghwpGrad ρ ω u)) i = ghwpChainForce ρ ω u i := by
  rw [ghwpGrad_def, ghwpMk_withLp_fst_apply]

/-- Evaluating the hub coordinate of `ghwpGrad ρ ω u`. -/
@[grind =]
theorem ghwpGrad_snd {m : ℕ} [NeZero m] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ρ ω : Fin m → ℝ) (u : GHWPPoint m E) :
    (ghwpGrad ρ ω u).ofLp.2 = ghwpHubForce ω u := by
  rw [ghwpGrad_def, ghwpMk_snd]

/-- Evaluating the hub coordinate of `ghwpGrad ρ ω u` via `WithLp.snd`. -/
@[simp, grind =]
theorem ghwpGrad_withLp_snd {m : ℕ} [NeZero m] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (ρ ω : Fin m → ℝ) (u : GHWPPoint m E) :
    WithLp.snd (ghwpGrad ρ ω u) = ghwpHubForce ω u := by
  rw [ghwpGrad_def, ghwpMk_withLp_snd]

/-- Under nonnegative weights, if `ρ (k - 1) + ρ k + ω k = 0` at index `k`, then the chain
force vector `ghwpChainForce ρ ω u k` vanishes identically for every `u`. -/
theorem ghwpChainForce_eq_zero_of_degenerate {m : ℕ} [NeZero m] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {ρ ω : Fin m → ℝ}
    (hρ : ∀ i, 0 ≤ ρ i) (hω : ∀ i, 0 ≤ ω i) {k : Fin m}
    (hdeg : ρ (k - 1) + ρ k + ω k = 0) (u : GHWPPoint m E) :
    ghwpChainForce ρ ω u k = 0 := by
  have h1 : ρ (k - 1) = 0 := by linarith [hρ (k - 1), hρ k, hω k]
  have h2 : ρ k = 0 := by linarith [hρ (k - 1), hρ k, hω k]
  have h3 : ω k = 0 := by linarith [hρ (k - 1), hρ k, hω k]
  simp [ghwpChainForce_def, h1, h2, h3]

end ForceVectors

/-! ### Fréchet gradient, subdifferential, and convex Fermat characterization -/

section GradientAndFermat

private noncomputable def chainCoordCLM {m : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (i : Fin m) : GHWPPoint m E →L[ℝ] E :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ u.ofLp.1 i
      map_add' := fun u v ↦ by simp only [WithLp.ofLp_add, Prod.fst_add, PiLp.add_apply]
      map_smul' := fun c u ↦ by
        simp only [WithLp.ofLp_smul, Prod.smul_fst, PiLp.smul_apply, RingHom.id_apply] }
    1 fun u ↦ by
      have hsq : ‖u.ofLp.1 i‖ ^ 2 ≤ ‖u‖ ^ 2 := by
        rw [norm_sq_ghwpPoint]
        have hle := Finset.single_le_sum (f := fun j : Fin m ↦ ‖u.ofLp.1 j‖ ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
        linarith [sq_nonneg ‖u.ofLp.2‖]
      rw [one_mul, ← Real.sqrt_sq (norm_nonneg u)]
      exact Real.le_sqrt_of_sq_le hsq

private lemma chainCoordCLM_apply {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (i : Fin m) (u : GHWPPoint m E) : chainCoordCLM i u = u.ofLp.1 i := rfl

private noncomputable def hubCoordCLM {m : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] : GHWPPoint m E →L[ℝ] E :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ u.ofLp.2
      map_add' := fun u v ↦ by simp only [WithLp.ofLp_add, Prod.snd_add]
      map_smul' := fun c u ↦ by
        simp only [WithLp.ofLp_smul, Prod.smul_snd, RingHom.id_apply] }
    1 fun u ↦ by
      have hsq : ‖u.ofLp.2‖ ^ 2 ≤ ‖u‖ ^ 2 := by
        rw [norm_sq_ghwpPoint]
        have hsum : 0 ≤ ∑ j : Fin m, ‖u.ofLp.1 j‖ ^ 2 :=
          Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        linarith
      rw [one_mul, ← Real.sqrt_sq (norm_nonneg u)]
      exact Real.le_sqrt_of_sq_le hsq

private lemma hubCoordCLM_apply {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : GHWPPoint m E) : hubCoordCLM u = u.ofLp.2 := rfl

private lemma hasFDerivAt_norm_comp_clm {H E : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (L : H →L[ℝ] E) {u : H} (hu : L u ≠ 0) :
    HasFDerivAt (fun v : H ↦ ‖L v‖) (‖L u‖⁻¹ • (innerSL ℝ (L u)).comp L) u := by
  have hpos : 0 < ‖L u‖ := norm_pos_iff.2 hu
  have hsq : HasFDerivAt (fun v : H ↦ ‖L v‖ ^ 2)
      (2 • (innerSL ℝ (L u)).comp L) u := L.hasFDerivAt.norm_sq
  have hsqrt := hsq.sqrt (sq_pos_of_pos hpos).ne'
  have hnorm_eq : (fun v : H ↦ Real.sqrt (‖L v‖ ^ 2)) = fun v : H ↦ ‖L v‖ :=
    funext fun v ↦ Real.sqrt_sq (norm_nonneg _)
  rw [hnorm_eq] at hsqrt
  refine hsqrt.congr_fderiv ?_
  ext w
  rw [smul_apply, two_smul, add_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    Real.sqrt_sq hpos.le, smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    smul_eq_mul, smul_eq_mul]
  field_simp [hpos.ne']
  ring

private lemma hasFDerivAt_ghwpHeron {m : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (ω : Fin m → ℝ) {u : GHWPPoint m E}
    (hne_hub : ∀ i : Fin m, u.ofLp.1 i ≠ u.ofLp.2) :
    HasFDerivAt (ghwpHeron (E := E) ω)
      (∑ i : Fin m, (ω i * ‖u.ofLp.1 i - u.ofLp.2‖⁻¹) •
        (innerSL ℝ (u.ofLp.1 i - u.ofLp.2)).comp (chainCoordCLM i - hubCoordCLM)) u := by
  rw [ghwpHeron_def]
  refine HasFDerivAt.fun_sum fun i _ ↦ ?_
  let L : GHWPPoint m E →L[ℝ] E := chainCoordCLM i - hubCoordCLM
  have hL : L u ≠ 0 := sub_ne_zero.2 (hne_hub i)
  have hEq : (fun v : GHWPPoint m E ↦ ω i * ‖v.ofLp.1 i - v.ofLp.2‖) =
      ω i • fun v ↦ ‖L v‖ := by
    ext v
    simp [L, chainCoordCLM_apply, hubCoordCLM_apply]
  rw [hEq]
  have hterm := (hasFDerivAt_norm_comp_clm L hL).const_smul (ω i)
  simpa only [L, smul_smul, sub_apply, chainCoordCLM_apply, hubCoordCLM_apply,
    smul_eq_mul] using hterm

private lemma hasFDerivAt_ghwpWaist {m : ℕ} [NeZero m] {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (ρ : Fin m → ℝ) {u : GHWPPoint m E}
    (hne_chain : ∀ i : Fin m, u.ofLp.1 i ≠ u.ofLp.1 (i + 1)) :
    HasFDerivAt (ghwpWaist (E := E) ρ)
      (∑ i : Fin m, (ρ i * ‖u.ofLp.1 i - u.ofLp.1 (i + 1)‖⁻¹) •
        (innerSL ℝ (u.ofLp.1 i - u.ofLp.1 (i + 1))).comp
          (chainCoordCLM i - chainCoordCLM (i + 1))) u := by
  rw [ghwpWaist_def]
  refine HasFDerivAt.fun_sum fun i _ ↦ ?_
  let L : GHWPPoint m E →L[ℝ] E := chainCoordCLM i - chainCoordCLM (i + 1)
  have hL : L u ≠ 0 := sub_ne_zero.2 (hne_chain i)
  have hEq : (fun v : GHWPPoint m E ↦ ρ i * ‖v.ofLp.1 i - v.ofLp.1 (i + 1)‖) =
      ρ i • fun v ↦ ‖L v‖ := by
    ext v
    simp [L, chainCoordCLM_apply]
  rw [hEq]
  have hterm := (hasFDerivAt_norm_comp_clm L hL).const_smul (ρ i)
  simpa only [L, smul_smul, sub_apply, chainCoordCLM_apply, smul_eq_mul] using hterm

private lemma ne_add_one_of_two_le {m : ℕ} [NeZero m] (hm : 2 ≤ m) (i : Fin m) : i ≠ i + 1 := by
  intro heq
  have h01 : (1 : Fin m) = 0 := by simpa using heq.symm
  have hval := congrArg Fin.val h01
  rw [Fin.val_one' m, Nat.mod_eq_of_lt (by omega), Fin.val_zero] at hval
  omega

private lemma inner_ghwpGrad_eq_fderiv {m : ℕ} [NeZero m] {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (ρ ω : Fin m → ℝ) (u w : GHWPPoint m E) :
    ⟪ghwpGrad ρ ω u, w⟫_ℝ =
      (∑ i : Fin m, ρ i * ‖u.ofLp.1 i - u.ofLp.1 (i + 1)‖⁻¹ *
          ⟪u.ofLp.1 i - u.ofLp.1 (i + 1), w.ofLp.1 i - w.ofLp.1 (i + 1)⟫_ℝ) +
        ∑ i : Fin m, ω i * ‖u.ofLp.1 i - u.ofLp.2‖⁻¹ *
          ⟪u.ofLp.1 i - u.ofLp.2, w.ofLp.1 i - w.ofLp.2⟫_ℝ := by
  let a : Fin m → E := fun i ↦ u.ofLp.1 i
  let x : E := u.ofLp.2
  let b : Fin m → E := fun i ↦ w.ofLp.1 i
  let y : E := w.ofLp.2
  rw [inner_ghwpPoint]
  simp only [ghwpGrad_fst_apply, ghwpGrad_snd, ghwpChainForce_def, ghwpHubForce_def]
  change (∑ i : Fin m,
      ⟪ρ (i - 1) • (‖a i - a (i - 1)‖⁻¹ • (a i - a (i - 1))) +
        ρ i • (‖a i - a (i + 1)‖⁻¹ • (a i - a (i + 1))) +
        ω i • (‖a i - x‖⁻¹ • (a i - x)), b i⟫_ℝ) +
      ⟪∑ i : Fin m, ω i • (‖x - a i‖⁻¹ • (x - a i)), y⟫_ℝ =
    (∑ i : Fin m, ρ i * ‖a i - a (i + 1)‖⁻¹ * ⟪a i - a (i + 1), b i - b (i + 1)⟫_ℝ) +
      ∑ i : Fin m, ω i * ‖a i - x‖⁻¹ * ⟪a i - x, b i - y⟫_ℝ
  simp only [inner_add_left, Finset.sum_add_distrib, sum_inner, real_inner_smul_left]
  have hshift :
      (∑ i : Fin m, ρ (i - 1) * (‖a i - a (i - 1)‖⁻¹ * ⟪a i - a (i - 1), b i⟫_ℝ)) =
        ∑ i : Fin m, -(ρ i * (‖a i - a (i + 1)‖⁻¹ * ⟪a i - a (i + 1), b (i + 1)⟫_ℝ)) := by
    rw [← Equiv.sum_comp (Equiv.addRight (1 : Fin m))
      (fun j : Fin m ↦ ρ (j - 1) * (‖a j - a (j - 1)‖⁻¹ * ⟪a j - a (j - 1), b j⟫_ℝ))]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Equiv.coe_addRight, add_sub_cancel_right]
    rw [norm_sub_rev (a (i + 1)) (a i),
      show a (i + 1) - a i = -(a i - a (i + 1)) by abel, inner_neg_left]
    ring
  have hwaist_sum :
      (∑ i : Fin m, ρ (i - 1) * (‖a i - a (i - 1)‖⁻¹ * ⟪a i - a (i - 1), b i⟫_ℝ)) +
        (∑ i : Fin m, ρ i * (‖a i - a (i + 1)‖⁻¹ * ⟪a i - a (i + 1), b i⟫_ℝ)) =
      ∑ i : Fin m, ρ i * ‖a i - a (i + 1)‖⁻¹ * ⟪a i - a (i + 1), b i - b (i + 1)⟫_ℝ := by
    rw [hshift, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sub_right]
    ring
  have hheron_sum :
      (∑ i : Fin m, ω i * (‖a i - x‖⁻¹ * ⟪a i - x, b i⟫_ℝ)) +
        (∑ i : Fin m, ω i * (‖x - a i‖⁻¹ * ⟪x - a i, y⟫_ℝ)) =
      ∑ i : Fin m, ω i * ‖a i - x‖⁻¹ * ⟪a i - x, b i - y⟫_ℝ := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [norm_sub_rev x (a i), show x - a i = -(a i - x) by abel, inner_neg_left, inner_sub_right]
    ring
  linarith

/-- Away from chain collisions (`a_i ≠ a_{i+1}`) and chain-hub collisions (`a_i ≠ x`),
`ghwpObj ρ ω` is Fréchet differentiable at `u` with gradient `ghwpGrad ρ ω u`. -/
theorem hasGradientAt_ghwpObj {m : ℕ} [NeZero m] {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {ρ ω : Fin m → ℝ} {u : GHWPPoint m E}
    (hne_chain : ∀ i : Fin m, u.ofLp.1 i ≠ u.ofLp.1 (i + 1))
    (hne_hub : ∀ i : Fin m, u.ofLp.1 i ≠ u.ofLp.2) :
    HasGradientAt (ghwpObj ρ ω) (ghwpGrad ρ ω u) u := by
  have hw := hasFDerivAt_ghwpWaist ρ hne_chain
  have hh := hasFDerivAt_ghwpHeron ω hne_hub
  have hsum : HasFDerivAt (ghwpObj (E := E) ρ ω)
      ((∑ i : Fin m, (ρ i * ‖u.ofLp.1 i - u.ofLp.1 (i + 1)‖⁻¹) •
          (innerSL ℝ (u.ofLp.1 i - u.ofLp.1 (i + 1))).comp
            (chainCoordCLM i - chainCoordCLM (i + 1))) +
        ∑ i : Fin m, (ω i * ‖u.ofLp.1 i - u.ofLp.2‖⁻¹) •
          (innerSL ℝ (u.ofLp.1 i - u.ofLp.2)).comp (chainCoordCLM i - hubCoordCLM)) u := by
    have hfun : ghwpObj (E := E) ρ ω = fun v ↦ ghwpWaist ρ v + ghwpHeron ω v :=
      funext fun v ↦ ghwpObj_def ρ ω v
    rw [hfun]
    exact hw.add hh
  rw [hasGradientAt_iff_hasFDerivAt]
  refine hsum.congr_fderiv ?_
  ext w
  rw [InnerProductSpace.toDual_apply_apply, inner_ghwpGrad_eq_fderiv]
  simp only [add_apply, sum_apply, smul_apply, ContinuousLinearMap.comp_apply, sub_apply,
    innerSL_apply_apply, smul_eq_mul, chainCoordCLM_apply, hubCoordCLM_apply, mul_assoc]

/-- Variant of `hasGradientAt_ghwpObj` requiring `a_i ≠ a_{i+1}` only when `i ≠ i + 1`
(which is vacuous for `m = 1`, where `ghwpWaist` vanishes identically). -/
theorem hasGradientAt_ghwpObj_of_ne {m : ℕ} [NeZero m] {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {ρ ω : Fin m → ℝ} {u : GHWPPoint m E}
    (hne_chain : ∀ i : Fin m, i ≠ i + 1 → u.ofLp.1 i ≠ u.ofLp.1 (i + 1))
    (hne_hub : ∀ i : Fin m, u.ofLp.1 i ≠ u.ofLp.2) :
    HasGradientAt (ghwpObj ρ ω) (ghwpGrad ρ ω u) u := by
  rcases Nat.lt_trichotomy m 1 with hm0 | rfl | hm2
  · exact absurd (NeZero.pos m) (by omega)
  · have hw0 : ghwpWaist (E := E) ρ = fun _ ↦ 0 := by
      ext v
      rw [ghwpWaist_apply]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hi : i + 1 = i := Subsingleton.elim (i + 1) i
      rw [hi, sub_self, norm_zero, mul_zero]
    have hfun : ghwpObj (E := E) ρ ω = ghwpHeron ω := by
      ext v
      rw [ghwpObj_def, hw0, zero_add]
    have hh := hasFDerivAt_ghwpHeron ω hne_hub
    rw [hfun, hasGradientAt_iff_hasFDerivAt]
    refine hh.congr_fderiv ?_
    ext w
    rw [InnerProductSpace.toDual_apply_apply, inner_ghwpGrad_eq_fderiv]
    have hzero : (∑ i : Fin 1, ρ i * ‖u.ofLp.1 i - u.ofLp.1 (i + 1)‖⁻¹ *
        ⟪u.ofLp.1 i - u.ofLp.1 (i + 1), w.ofLp.1 i - w.ofLp.1 (i + 1)⟫_ℝ) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        have hi : i + 1 = i := Subsingleton.elim (i + 1) i
        rw [hi, sub_self, norm_zero, inv_zero, mul_zero, zero_mul]
    rw [hzero, zero_add]
    simp only [sum_apply, smul_apply, ContinuousLinearMap.comp_apply, sub_apply,
      innerSL_apply_apply, smul_eq_mul, chainCoordCLM_apply, hubCoordCLM_apply, mul_assoc]
  · exact hasGradientAt_ghwpObj (fun i ↦ hne_chain i (ne_add_one_of_two_le hm2 i)) hne_hub

private lemma hasDerivAt_line_of_hasGradientAt {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f : H → ℝ} {u g : H}
    (hg : HasGradientAt f g u) (w : H) :
    HasDerivAt (fun s : ℝ ↦ f (u + s • w)) ⟪g, w⟫_ℝ 0 := by
  have hline : HasDerivAt (fun s : ℝ ↦ u + s • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add u
  have hfd : HasFDerivAt f (InnerProductSpace.toDual ℝ H g) (u + (0 : ℝ) • w) := by
    simpa using hg.hasFDerivAt
  have hcomp := hfd.comp_hasDerivAt (0 : ℝ) hline
  simp only [InnerProductSpace.toDual_apply_apply] at hcomp
  exact hcomp

private lemma hilbertSubdiff_eq_singleton_of_hasGradientAt {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {f : H → ℝ}
    (hf : ConvexOn ℝ Set.univ f) {u g : H} (hg : HasGradientAt f g u) :
    Optimization.hilbertSubdiff f u = {g} := by
  ext v
  rw [Optimization.mem_hilbertSubdiff_iff, Set.mem_singleton_iff]
  refine ⟨fun hv ↦ ?_, fun hv y ↦ ?_⟩
  · refine ext_inner_right ℝ fun w ↦ ?_
    have hmin : IsLocalMin (fun s : ℝ ↦ f (u + s • w) - s * ⟪v, w⟫_ℝ) 0 := by
      refine Filter.Eventually.of_forall fun s ↦ ?_
      have h1 := hv (u + s • w)
      rw [add_sub_cancel_left, real_inner_smul_right] at h1
      dsimp only
      rw [zero_smul, add_zero, zero_mul, sub_zero]
      linarith
    have hsub := IsLocalMin.hasDerivAt_eq_zero hmin
      ((hasDerivAt_line_of_hasGradientAt hg w).sub ((hasDerivAt_id (0 : ℝ)).mul_const ⟪v, w⟫_ℝ))
    simp only [one_mul, sub_eq_zero] at hsub
    exact hsub.symm
  · subst hv
    have hslope := (hasDerivAt_line_of_hasGradientAt hg (y - u)).tendsto_slope_zero_right
    have hev : ∀ᶠ t : ℝ in 𝓝[>] 0,
        t⁻¹ • (f (u + (0 + t) • (y - u)) - f (u + (0 : ℝ) • (y - u))) ≤ f y - f u := by
      refine Filter.mem_of_superset (Ioc_mem_nhdsGT zero_lt_one) fun t ht ↦ ?_
      change t⁻¹ • (f (u + (0 + t) • (y - u)) - f (u + (0 : ℝ) • (y - u))) ≤ f y - f u
      rw [zero_add, zero_smul, add_zero, smul_eq_mul]
      have hconv : f (u + t • (y - u)) ≤ (1 - t) * f u + t * f y := by
        have hcomb : u + t • (y - u) = (1 - t) • u + t • y := by
          rw [sub_smul, one_smul, smul_sub]; abel
        rw [hcomb]
        simpa only [smul_eq_mul] using hf.2 (Set.mem_univ u) (Set.mem_univ y)
          (sub_nonneg.2 ht.2) ht.1.le (sub_add_cancel 1 t)
      rw [← div_eq_inv_mul]
      exact (div_le_iff₀ ht.1).2 (by linarith)
    have hle := le_of_tendsto hslope hev
    linarith

/-- Under nonnegative weights and away from chain and hub collisions, the Hilbert-space
subdifferential of `ghwpObj ρ ω` at `u` reduces to the singleton `{ghwpGrad ρ ω u}`. -/
theorem hilbertSubdiff_ghwpObj_eq_singleton {m : ℕ} [NeZero m] {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {ρ ω : Fin m → ℝ} (hρ : ∀ i, 0 ≤ ρ i) (hω : ∀ i, 0 ≤ ω i)
    {u : GHWPPoint m E} (hne_chain : ∀ i : Fin m, u.ofLp.1 i ≠ u.ofLp.1 (i + 1))
    (hne_hub : ∀ i : Fin m, u.ofLp.1 i ≠ u.ofLp.2) :
    Optimization.hilbertSubdiff (ghwpObj ρ ω) u = {ghwpGrad ρ ω u} :=
  hilbertSubdiff_eq_singleton_of_hasGradientAt (convexOn_ghwpObj hρ hω)
    (hasGradientAt_ghwpObj hne_chain hne_hub)

private lemma convex_epigraph_erealIndicator {H : Type*} [AddCommGroup H] [Module ℝ H]
    {Ω : Set H} (hΩ : Convex ℝ Ω) :
    Convex ℝ {p : H × ℝ | Optimization.erealIndicator Ω p.1 ≤ (p.2 : EReal)} := by
  rintro ⟨x₁, r₁⟩ hx₁ ⟨x₂, r₂⟩ hx₂ a b ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hx₁ hx₂ ⊢
  have hx₁_mem : x₁ ∈ Ω := by
    by_contra hnot
    rw [Optimization.erealIndicator_of_notMem hnot] at hx₁
    exact (EReal.coe_lt_top r₁).not_ge hx₁
  have hx₂_mem : x₂ ∈ Ω := by
    by_contra hnot
    rw [Optimization.erealIndicator_of_notMem hnot] at hx₂
    exact (EReal.coe_lt_top r₂).not_ge hx₂
  rw [Optimization.erealIndicator_of_mem hx₁_mem, ← EReal.coe_zero,
    EReal.coe_le_coe_iff] at hx₁
  rw [Optimization.erealIndicator_of_mem hx₂_mem, ← EReal.coe_zero,
    EReal.coe_le_coe_iff] at hx₂
  rw [Optimization.erealIndicator_of_mem (hΩ hx₁_mem hx₂_mem ha hb hab),
    ← EReal.coe_zero, EReal.coe_le_coe_iff]
  nlinarith

/-- Convex-gradient Fermat optimality condition for GHWP via the unconstrained indicator
reformulation `Φ = J + δ_Ω` and the Moreau–Rockafellar finite-sum rule: at any point `u` where
`ghwpObj ρ ω` admits gradient `g`, `u` is globally optimal if and only if
`-g ∈ Optimization.normalCone (ghwpFeasible C S) u`. -/
theorem isGHWPOptimal_iff_neg_mem_normalCone {m : ℕ} [NeZero m] {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {C : Fin m → Set E} {S : Set E} (hconvC : ∀ i, Convex ℝ (C i)) (hconvS : Convex ℝ S)
    {ρ ω : Fin m → ℝ} (hρ : ∀ i, 0 ≤ ρ i) (hω : ∀ i, 0 ≤ ω i)
    {u g : GHWPPoint m E} (hg : HasGradientAt (ghwpObj ρ ω) g u) :
    IsGHWPOptimal ρ ω C S u ↔ -g ∈ Optimization.normalCone (ghwpFeasible C S) u := by
  by_cases hu : u ∈ ghwpFeasible C S
  · let Ω : Set (GHWPPoint m E) := ghwpFeasible C S
    let Φ : GHWPPoint m E → EReal :=
      fun v ↦ (ghwpObj ρ ω v : EReal) + Optimization.erealIndicator Ω v
    have hfermat : IsGHWPOptimal ρ ω C S u ↔
        (0 : GHWPPoint m E) ∈ Optimization.erealSubdifferential Φ u := by
      rw [isGHWPOptimal_iff, Optimization.mem_erealSubdifferential_iff]
      have hΦ_bot : Φ u ≠ ⊥ := by
        dsimp only [Φ]
        rw [EReal.add_ne_bot_iff]
        exact ⟨EReal.coe_ne_bot _, Optimization.erealIndicator_ne_bot Ω u⟩
      have hΦ_top : Φ u ≠ ⊤ := by
        dsimp only [Φ]
        rw [Optimization.erealIndicator_of_mem hu, add_zero]
        exact EReal.coe_ne_top _
      have hΦ_u : Φ u = (ghwpObj ρ ω u : EReal) := by
        dsimp only [Φ]
        rw [Optimization.erealIndicator_of_mem hu, add_zero]
      refine ⟨fun ⟨_, hmin⟩ ↦ ⟨hΦ_bot, hΦ_top, fun y ↦ ?_⟩,
        fun ⟨_, _, hsub⟩ ↦ ⟨hu, fun y hy ↦ ?_⟩⟩
      · rw [inner_zero_left, EReal.coe_zero, add_zero, hΦ_u]
        by_cases hy : y ∈ Ω
        · dsimp only [Φ]
          rw [Optimization.erealIndicator_of_mem hy, add_zero, EReal.coe_le_coe_iff]
          exact hmin y hy
        · dsimp only [Φ]
          rw [Optimization.erealIndicator_of_notMem hy,
            EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
          exact le_top
      · have hy' := hsub y
        rw [inner_zero_left, EReal.coe_zero, add_zero, hΦ_u] at hy'
        dsimp only [Φ] at hy'
        rw [Optimization.erealIndicator_of_mem hy, add_zero, EReal.coe_le_coe_iff] at hy'
        exact hy'
    let ψ : Fin 2 → GHWPPoint m E → EReal := fun i ↦
      if i = 0 then (fun v ↦ (ghwpObj ρ ω v : EReal)) else Optimization.erealIndicator Ω
    have hsum_eq : (fun v ↦ ∑ i : Fin 2, ψ i v) = Φ := by
      ext v
      rw [Fin.sum_univ_two]
      simp [ψ, Φ]
    have hconv_epi : ∀ i ∈ Finset.univ,
        Convex ℝ {p : GHWPPoint m E × ℝ | ψ i p.1 ≤ (p.2 : EReal)} := by
      intro i _
      fin_cases i
      · exact (show {p : GHWPPoint m E × ℝ | ψ 0 p.1 ≤ (p.2 : EReal)} =
            {p : GHWPPoint m E × ℝ | p.1 ∈ Set.univ ∧ ghwpObj ρ ω p.1 ≤ p.2} from
          Set.ext fun p ↦ by
            simp only [Set.mem_ofPred_eq, Set.mem_univ, true_and]
            dsimp only [ψ]
            rw [ite_eq_left rfl, EReal.coe_le_coe_iff]) ▸
          (convexOn_ghwpObj (E := E) hρ hω).convex_epigraph
      · simpa [ψ] using convex_epigraph_erealIndicator (convex_ghwpFeasible hconvC hconvS)
    have hbot : ∀ i ∈ Finset.univ, ∀ y : GHWPPoint m E, ψ i y ≠ ⊥ := by
      intro i _ y
      fin_cases i
      · simp [ψ]
      · simp [ψ]
    have hmr := erealSubdifferential_finset_sum_of_all_but_one_continuous Finset.univ
      hconv_epi hbot
      ⟨u, fun i _ ↦ by
          rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl
          · dsimp only [ψ]
            rw [ite_eq_left rfl]
            exact EReal.coe_ne_top _
          · dsimp only [ψ]
            rw [ite_eq_right (by decide : (1 : Fin 2) ≠ 0),
              Optimization.erealIndicator_of_mem hu]
            exact EReal.zero_ne_top,
        1, Finset.mem_univ 1, fun i _ hi ↦ by
          have hi0 : i = 0 := by omega
          subst hi0
          have hψ0 : ψ 0 = fun y : GHWPPoint m E ↦ (ghwpObj ρ ω y : EReal) := by
            ext y
            dsimp only [ψ]
            simp
          rw [hψ0]
          exact continuous_coe_real_ereal.continuousAt.comp hg.continuousAt⟩ u
    rw [hsum_eq] at hmr
    have hsub_J : Optimization.erealSubdifferential (ψ 0) u = {g} := by
      have hψ0 : ψ 0 = fun v ↦ (ghwpObj ρ ω v : EReal) := rfl
      rw [hψ0, Optimization.erealSubdifferential_def, ← Optimization.hilbertSubdiff_def]
      exact hilbertSubdiff_eq_singleton_of_hasGradientAt (convexOn_ghwpObj hρ hω) hg
    have hsub_ind : Optimization.erealSubdifferential (ψ 1) u = Optimization.normalCone Ω u := by
      have hψ1 : ψ 1 = Optimization.erealIndicator Ω := rfl
      rw [hψ1, Optimization.erealSubdifferential_erealIndicator_eq_normalCone]
    rw [hfermat, hmr]
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨w, hw, hsum0⟩
      have hw0 : w 0 = g := by
        have hmem := hw 0 (Finset.mem_univ 0)
        rwa [hsub_J, Set.mem_singleton_iff] at hmem
      have hw1 : w 1 ∈ Optimization.normalCone Ω u := by
        have hmem := hw 1 (Finset.mem_univ 1)
        rwa [hsub_ind] at hmem
      rw [Fin.sum_univ_two, hw0] at hsum0
      have heq : -g = w 1 := (eq_neg_of_add_eq_zero_right hsum0.symm).symm
      exact heq ▸ hw1
    · intro hneg
      refine ⟨fun i ↦ if i = 0 then g else -g, fun i _ ↦ ?_, ?_⟩
      · rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl
        · dsimp only
          rw [ite_eq_left rfl, hsub_J, Set.mem_singleton_iff]
        · dsimp only
          rw [ite_eq_right (by decide : (1 : Fin 2) ≠ 0), hsub_ind]
          exact hneg
      · rw [Fin.sum_univ_two]
        simp
  · constructor
    · intro hopt
      exact absurd hopt.1 hu
    · intro hcone
      exact absurd (Optimization.mem_normalCone_iff.1 hcone).1 hu

end GradientAndFermat

/-! ### Cyclic force cancellation and global normal balance (O3) -/

section GlobalBalance

/-- Exact cancellation of all perimeter and radial forces when summed across the chain and hub:
`(∑ i, ghwpChainForce ρ ω u i) + ghwpHubForce ω u = 0` unconditionally in `E`. -/
theorem sum_ghwpChainForce_add_ghwpHubForce {m : ℕ} [NeZero m] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (ρ ω : Fin m → ℝ) (u : GHWPPoint m E) :
    (∑ i : Fin m, ghwpChainForce ρ ω u i) + ghwpHubForce ω u = 0 := by
  let a : Fin m → E := fun i ↦ u.ofLp.1 i
  let x : E := u.ofLp.2
  simp only [ghwpChainForce_def, ghwpHubForce_def]
  change (∑ i : Fin m,
      (ρ (i - 1) • (‖a i - a (i - 1)‖⁻¹ • (a i - a (i - 1))) +
        ρ i • (‖a i - a (i + 1)‖⁻¹ • (a i - a (i + 1))) +
        ω i • (‖a i - x‖⁻¹ • (a i - x)))) +
      ∑ i : Fin m, ω i • (‖x - a i‖⁻¹ • (x - a i)) = 0
  simp only [Finset.sum_add_distrib]
  have hperim_shift :
      (∑ i : Fin m, ρ (i - 1) • (‖a i - a (i - 1)‖⁻¹ • (a i - a (i - 1)))) =
        ∑ i : Fin m, -(ρ i • (‖a i - a (i + 1)‖⁻¹ • (a i - a (i + 1)))) := by
    rw [← Equiv.sum_comp (Equiv.addRight (1 : Fin m))
      (fun j : Fin m ↦ ρ (j - 1) • (‖a j - a (j - 1)‖⁻¹ • (a j - a (j - 1))))]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Equiv.coe_addRight, add_sub_cancel_right]
    rw [norm_sub_rev (a (i + 1)) (a i),
      show a (i + 1) - a i = -(a i - a (i + 1)) by abel, smul_neg, smul_neg]
  have hperim :
      (∑ i : Fin m, ρ (i - 1) • (‖a i - a (i - 1)‖⁻¹ • (a i - a (i - 1)))) +
        (∑ i : Fin m, ρ i • (‖a i - a (i + 1)‖⁻¹ • (a i - a (i + 1)))) = 0 := by
    rw [hperim_shift, ← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun i _ ↦ neg_add_cancel _
  have hradial :
      (∑ i : Fin m, ω i • (‖a i - x‖⁻¹ • (a i - x))) +
        (∑ i : Fin m, ω i • (‖x - a i‖⁻¹ • (x - a i))) = 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [norm_sub_rev x (a i), show x - a i = -(a i - x) by abel, smul_neg, smul_neg,
      add_neg_cancel]
  calc ((∑ i : Fin m, ρ (i - 1) • (‖a i - a (i - 1)‖⁻¹ • (a i - a (i - 1)))) +
        (∑ i : Fin m, ρ i • (‖a i - a (i + 1)‖⁻¹ • (a i - a (i + 1)))) +
        ∑ i : Fin m, ω i • (‖a i - x‖⁻¹ • (a i - x))) +
      ∑ i : Fin m, ω i • (‖x - a i‖⁻¹ • (x - a i))
      = ((∑ i : Fin m, ρ (i - 1) • (‖a i - a (i - 1)‖⁻¹ • (a i - a (i - 1)))) +
          (∑ i : Fin m, ρ i • (‖a i - a (i + 1)‖⁻¹ • (a i - a (i + 1))))) +
        ((∑ i : Fin m, ω i • (‖a i - x‖⁻¹ • (a i - x))) +
          (∑ i : Fin m, ω i • (‖x - a i‖⁻¹ • (x - a i)))) := by abel
    _ = 0 + 0 := by rw [hperim, hradial]
    _ = 0 := add_zero 0

/-- Global normal balance `(O3)`: summing the chain equilibrium equations `(O1)` and the hub
equilibrium equation `(O2)` cancels all perimeter and radial forces, leaving
`(∑ i, nC i) + nS = 0`. -/
theorem globalNormalBalance_of_chain_hub_equilibrium {m : ℕ} [NeZero m] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {ρ ω : Fin m → ℝ} {u : GHWPPoint m E}
    {nC : Fin m → E} {nS : E}
    (hchain : ∀ i : Fin m, ghwpChainForce ρ ω u i + nC i = 0)
    (hhub : ghwpHubForce ω u + nS = 0) :
    (∑ i : Fin m, nC i) + nS = 0 := by
  have hsum : (∑ i : Fin m, (ghwpChainForce ρ ω u i + nC i)) + (ghwpHubForce ω u + nS) = 0 := by
    rw [Finset.sum_eq_zero (fun i _ ↦ hchain i), hhub, zero_add]
  rw [Finset.sum_add_distrib] at hsum
  have hrearr :
      ((∑ i : Fin m, ghwpChainForce ρ ω u i) + ghwpHubForce ω u) +
        ((∑ i : Fin m, nC i) + nS) = 0 := by
    calc ((∑ i : Fin m, ghwpChainForce ρ ω u i) + ghwpHubForce ω u) +
          ((∑ i : Fin m, nC i) + nS)
        = (∑ i : Fin m, ghwpChainForce ρ ω u i) + (∑ i : Fin m, nC i) +
            (ghwpHubForce ω u + nS) := by abel
      _ = 0 := hsum
  rwa [sum_ghwpChainForce_add_ghwpHubForce, zero_add] at hrearr

end GlobalBalance

/-! ### Equilibrium characterization and interior corollaries -/

section OptimalityTheorem

private lemma isGHWPOptimal_iff_equilibrium_of_grad {m : ℕ} [NeZero m] {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {C : Fin m → Set E} {S : Set E} (hconvC : ∀ i, Convex ℝ (C i)) (hconvS : Convex ℝ S)
    {ρ ω : Fin m → ℝ} (hρ : ∀ i, 0 ≤ ρ i) (hω : ∀ i, 0 ≤ ω i) {u : GHWPPoint m E}
    (hg : HasGradientAt (ghwpObj ρ ω) (ghwpGrad ρ ω u) u) :
    IsGHWPOptimal ρ ω C S u ↔
      ∃ (nC : Fin m → E) (nS : E),
        (∀ i : Fin m, nC i ∈ Optimization.normalCone (C i) (u.ofLp.1 i)) ∧
        nS ∈ Optimization.normalCone S u.ofLp.2 ∧
        (∀ i : Fin m, ghwpChainForce ρ ω u i + nC i = 0) ∧
        (ghwpHubForce ω u + nS = 0) ∧
        ((∑ i : Fin m, nC i) + nS = 0) := by
  rw [isGHWPOptimal_iff_neg_mem_normalCone hconvC hconvS hρ hω hg,
    mem_normalCone_ghwpFeasible_iff]
  simp only [WithLp.ofLp_neg, Prod.fst_neg, PiLp.neg_apply, ghwpGrad_fst_apply,
    Prod.snd_neg, ghwpGrad_snd]
  constructor
  · rintro ⟨hnC, hnS⟩
    have hO1 : ∀ i : Fin m, ghwpChainForce ρ ω u i + (-ghwpChainForce ρ ω u i) = 0 :=
      fun i ↦ add_neg_cancel _
    have hO2 : ghwpHubForce ω u + (-ghwpHubForce ω u) = 0 := add_neg_cancel _
    exact ⟨fun i ↦ -ghwpChainForce ρ ω u i, -ghwpHubForce ω u, hnC, hnS, hO1, hO2,
      globalNormalBalance_of_chain_hub_equilibrium hO1 hO2⟩
  · rintro ⟨nC, nS, hnC, hnS, hO1, hO2, _⟩
    refine ⟨fun i ↦ ?_, ?_⟩
    · have heq : -ghwpChainForce ρ ω u i = nC i := by
        rw [← add_zero (-ghwpChainForce ρ ω u i), ← hO1 i, neg_add_cancel_left]
      exact heq ▸ hnC i
    · have heq : -ghwpHubForce ω u = nS := by
        rw [← add_zero (-ghwpHubForce ω u), ← hO2, neg_add_cancel_left]
      exact heq ▸ hnS

/-- Pointwise-distinct version of the first-order optimality conditions: under convex constraints
and nonnegative weights, at any point `u` with `a_i ≠ a_{i+1}` and `a_i ≠ x`, `u` is globally
optimal if and only if there exist normal vectors satisfying `(O1)`–`(O3)`. -/
theorem isGHWPOptimal_iff_equilibrium_of_ne {m : ℕ} [NeZero m] {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {C : Fin m → Set E} {S : Set E} (hconvC : ∀ i, Convex ℝ (C i)) (hconvS : Convex ℝ S)
    {ρ ω : Fin m → ℝ} (hρ : ∀ i, 0 ≤ ρ i) (hω : ∀ i, 0 ≤ ω i) {u : GHWPPoint m E}
    (hne_chain : ∀ i : Fin m, u.ofLp.1 i ≠ u.ofLp.1 (i + 1))
    (hne_hub : ∀ i : Fin m, u.ofLp.1 i ≠ u.ofLp.2) :
    IsGHWPOptimal ρ ω C S u ↔
      ∃ (nC : Fin m → E) (nS : E),
        (∀ i : Fin m, nC i ∈ Optimization.normalCone (C i) (u.ofLp.1 i)) ∧
        nS ∈ Optimization.normalCone S u.ofLp.2 ∧
        (∀ i : Fin m, ghwpChainForce ρ ω u i + nC i = 0) ∧
        (ghwpHubForce ω u + nS = 0) ∧
        ((∑ i : Fin m, nC i) + nS = 0) :=
  isGHWPOptimal_iff_equilibrium_of_grad hconvC hconvS hρ hω
    (hasGradientAt_ghwpObj hne_chain hne_hub)

/-- First-order necessary and sufficient optimality conditions (`(O1)`–`(O3)`) for the
Generalized Heron–Waist Problem with `2 ≤ m` pairwise disjoint convex constraint sets and
nonnegative weights in a complete real inner product space. -/
theorem isGHWPOptimal_iff_equilibrium {m : ℕ} [NeZero m] (hm : 2 ≤ m) {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {C : Fin m → Set E} {S : Set E} (hconvC : ∀ i, Convex ℝ (C i)) (hconvS : Convex ℝ S)
    (hdisjC : ∀ i j : Fin m, i ≠ j → Disjoint (C i) (C j))
    (hdisjS : ∀ i : Fin m, Disjoint (C i) S)
    {ρ ω : Fin m → ℝ} (hρ : ∀ i, 0 ≤ ρ i) (hω : ∀ i, 0 ≤ ω i) (u : GHWPPoint m E) :
    IsGHWPOptimal ρ ω C S u ↔
      ∃ (nC : Fin m → E) (nS : E),
        (∀ i : Fin m, nC i ∈ Optimization.normalCone (C i) (u.ofLp.1 i)) ∧
        nS ∈ Optimization.normalCone S u.ofLp.2 ∧
        (∀ i : Fin m, ghwpChainForce ρ ω u i + nC i = 0) ∧
        (ghwpHubForce ω u + nS = 0) ∧
        ((∑ i : Fin m, nC i) + nS = 0) := by
  by_cases hu : u ∈ ghwpFeasible C S
  · have hne_chain : ∀ i : Fin m, u.ofLp.1 i ≠ u.ofLp.1 (i + 1) := fun i heq ↦
      (hdisjC i (i + 1) (ne_add_one_of_two_le hm i)).notMem_of_mem_left
        (hu.1 i) (heq ▸ hu.1 (i + 1))
    have hne_hub : ∀ i : Fin m, u.ofLp.1 i ≠ u.ofLp.2 := fun i heq ↦
      (hdisjS i).notMem_of_mem_left (hu.1 i) (heq ▸ hu.2)
    exact isGHWPOptimal_iff_equilibrium_of_ne hconvC hconvS hρ hω hne_chain hne_hub
  · constructor
    · intro hopt
      exact absurd hopt.1 hu
    · rintro ⟨nC, nS, hnC, hnS, _⟩
      exact absurd ⟨fun i ↦ (Optimization.mem_normalCone_iff.1 (hnC i)).1,
        (Optimization.mem_normalCone_iff.1 hnS).1⟩ hu

/-- First-order optimality conditions (`(O1)`–`(O3)`) in the `1`-chain case (`m = 1`), where the
perimeter force vanishes identically and only `Disjoint (C 0) S` is needed. -/
theorem isGHWPOptimal_iff_equilibrium_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {C : Fin 1 → Set E} {S : Set E}
    (hconvC : ∀ i, Convex ℝ (C i)) (hconvS : Convex ℝ S)
    (hdisjS : ∀ i : Fin 1, Disjoint (C i) S)
    {ρ ω : Fin 1 → ℝ} (hρ : ∀ i, 0 ≤ ρ i) (hω : ∀ i, 0 ≤ ω i) (u : GHWPPoint 1 E) :
    IsGHWPOptimal ρ ω C S u ↔
      ∃ (nC : Fin 1 → E) (nS : E),
        (∀ i : Fin 1, nC i ∈ Optimization.normalCone (C i) (u.ofLp.1 i)) ∧
        nS ∈ Optimization.normalCone S u.ofLp.2 ∧
        (∀ i : Fin 1, ghwpChainForce ρ ω u i + nC i = 0) ∧
        (ghwpHubForce ω u + nS = 0) ∧
        ((∑ i : Fin 1, nC i) + nS = 0) := by
  by_cases hu : u ∈ ghwpFeasible C S
  · have hne_chain : ∀ i : Fin 1, i ≠ i + 1 → u.ofLp.1 i ≠ u.ofLp.1 (i + 1) :=
      fun i hi ↦ absurd (Subsingleton.elim i (i + 1)) hi
    have hne_hub : ∀ i : Fin 1, u.ofLp.1 i ≠ u.ofLp.2 := fun i heq ↦
      (hdisjS i).notMem_of_mem_left (hu.1 i) (heq ▸ hu.2)
    exact isGHWPOptimal_iff_equilibrium_of_grad hconvC hconvS hρ hω
      (hasGradientAt_ghwpObj_of_ne hne_chain hne_hub)
  · constructor
    · intro hopt
      exact absurd hopt.1 hu
    · rintro ⟨nC, nS, hnC, hnS, _⟩
      exact absurd ⟨fun i ↦ (Optimization.mem_normalCone_iff.1 (hnC i)).1,
        (Optimization.mem_normalCone_iff.1 hnS).1⟩ hu

/-- At an optimal solution `u` whose `k`-th chain coordinate lies in `interior (C k)`, the
`k`-th chain force vector `ghwpChainForce ρ ω u k` vanishes. -/
theorem chainForce_eq_zero_of_isGHWPOptimal_of_mem_interior {m : ℕ} [NeZero m] {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {C : Fin m → Set E} {S : Set E} (hconvC : ∀ i, Convex ℝ (C i)) (hconvS : Convex ℝ S)
    (hdisjC : ∀ i j : Fin m, i ≠ j → Disjoint (C i) (C j))
    (hdisjS : ∀ i : Fin m, Disjoint (C i) S)
    {ρ ω : Fin m → ℝ} (hρ : ∀ i, 0 ≤ ρ i) (hω : ∀ i, 0 ≤ ω i)
    {u : GHWPPoint m E} (hopt : IsGHWPOptimal ρ ω C S u) {k : Fin m}
    (hk : u.ofLp.1 k ∈ interior (C k)) :
    ghwpChainForce ρ ω u k = 0 := by
  have hu := hopt.1
  have hne_chain : ∀ i : Fin m, i ≠ i + 1 → u.ofLp.1 i ≠ u.ofLp.1 (i + 1) :=
    fun i hi heq ↦ (hdisjC i (i + 1) hi).notMem_of_mem_left (hu.1 i) (heq ▸ hu.1 (i + 1))
  have hne_hub : ∀ i : Fin m, u.ofLp.1 i ≠ u.ofLp.2 :=
    fun i heq ↦ (hdisjS i).notMem_of_mem_left (hu.1 i) (heq ▸ hu.2)
  have hg := hasGradientAt_ghwpObj_of_ne (E := E) (ρ := ρ) (ω := ω) hne_chain hne_hub
  have hnc := (isGHWPOptimal_iff_neg_mem_normalCone hconvC hconvS hρ hω hg).1 hopt
  rw [mem_normalCone_ghwpFeasible_iff] at hnc
  have hnk : -ghwpChainForce ρ ω u k ∈ Optimization.normalCone (C k) (u.ofLp.1 k) := by
    simpa [ghwpGrad_fst_apply] using hnc.1 k
  rw [Optimization.normalCone_eq_singleton_zero_of_mem_interior hk, Set.mem_singleton_iff,
    neg_eq_zero] at hnk
  exact hnk

/-- At an optimal solution `u` whose hub coordinate lies in `interior S`, the hub force vector
`ghwpHubForce ω u` vanishes. -/
theorem hubForce_eq_zero_of_isGHWPOptimal_of_mem_interior {m : ℕ} [NeZero m] {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {C : Fin m → Set E} {S : Set E} (hconvC : ∀ i, Convex ℝ (C i)) (hconvS : Convex ℝ S)
    (hdisjC : ∀ i j : Fin m, i ≠ j → Disjoint (C i) (C j))
    (hdisjS : ∀ i : Fin m, Disjoint (C i) S)
    {ρ ω : Fin m → ℝ} (hρ : ∀ i, 0 ≤ ρ i) (hω : ∀ i, 0 ≤ ω i)
    {u : GHWPPoint m E} (hopt : IsGHWPOptimal ρ ω C S u) (hS : u.ofLp.2 ∈ interior S) :
    ghwpHubForce ω u = 0 := by
  have hu := hopt.1
  have hne_chain : ∀ i : Fin m, i ≠ i + 1 → u.ofLp.1 i ≠ u.ofLp.1 (i + 1) :=
    fun i hi heq ↦ (hdisjC i (i + 1) hi).notMem_of_mem_left (hu.1 i) (heq ▸ hu.1 (i + 1))
  have hne_hub : ∀ i : Fin m, u.ofLp.1 i ≠ u.ofLp.2 :=
    fun i heq ↦ (hdisjS i).notMem_of_mem_left (hu.1 i) (heq ▸ hu.2)
  have hg := hasGradientAt_ghwpObj_of_ne (E := E) (ρ := ρ) (ω := ω) hne_chain hne_hub
  have hnc := (isGHWPOptimal_iff_neg_mem_normalCone hconvC hconvS hρ hω hg).1 hopt
  rw [mem_normalCone_ghwpFeasible_iff] at hnc
  have hnS : -ghwpHubForce ω u ∈ Optimization.normalCone S u.ofLp.2 := by
    simpa [ghwpGrad_snd] using hnc.2
  rw [Optimization.normalCone_eq_singleton_zero_of_mem_interior hS, Set.mem_singleton_iff,
    neg_eq_zero] at hnS
  exact hnS

end OptimalityTheorem

end Papers.arxiv_2603_00071
