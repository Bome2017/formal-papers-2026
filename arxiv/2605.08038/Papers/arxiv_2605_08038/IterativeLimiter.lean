module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bartolomeo Fanizza, Florent Renac,
   "Invariant domain preserving limiting of time explicit and time implicit discretizations for
   systems of conservation laws", arXiv:2605.08038, https://arxiv.org/abs/2605.08038. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_08038.Defs
public import TauCeti.AlgebraicTopology.Singular.BrouwerFixedPoint
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.LinearAlgebra.Matrix.Notation

import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Compact

/-!
# Iterative Invariant Domain Preserving Limiter and Accelerated Variant

Formalization of the iterative invariant domain preserving (IDP) flux limiter, its fixed-point
and convergence theory, discrete `L²` stopping-criterion flowchart, and accelerated `β ≥ 1`
variant from Fanizza and Renac (`arXiv:2605.08038`).

## Source correspondence

* `article_FCT_limiter_for_systems.tex` (`arXiv:2605.08038`):
  - Section 2.3 (`sec:iterative_limiter`, `\label{eq:iterative-limiter-b}`): `iterNextFlux`,
    `iterPair`, `iterSol`, `iterFlux`, `iterCoeff`, `safeCoeffSel`, `iterFlux_eq_prod_smul`,
    `iterFlux_skew`, `ho_sub_iterSol_eq_sum_iterFlux`, `iterSol_mem_domain`,
    `sum_mass_smul_iterSol_eq`, `norm_ho_sub_iterSol_le`.
  - Section 2.3, Proposition 2.1 (Existence of a fixed point): counterexamples
    `counterexample_fixedPoint_openDomain`, `counterexample_maximalLimitCoeff_not_continuousAt`;
    repaired theorems `exists_fixedPoint_of_isClosed`,
    `exists_fixedPoint_maximalLimitCoeff_of_isClosed_convex`, `exists_fixedPoint_brouwer`.
  - Section 2.3, Proposition 2.2 (Recovering IDP HO solutions): counterexamples
    `counterexample_prop22_twoCell_not_tendsto`, `counterexample_prop22_twoCell_stalls`,
    `counterexample_prop22_nonuniform_decay`; repaired theorems
    `tendsto_ho_of_uniform_lower_bound`, `tendsto_ho_of_uniform_interior_margin`.
  - Section 2.3, Corollary 2.1 (Maximum convergence speed):
    `ho_sub_iterSol_succ_eq_of_uniform_unit`, `norm_ho_sub_iterSol_succ_eq_of_uniform_unit`,
    `norm_ho_sub_iterSol_eq_pow_of_uniform_unit`.
  - Section 2.3, Algorithm 1 (`\label{algo:iterative_IDP_limiter}`): `l2SqDist`,
    `algoStepResidual`, `algoRun`, `algoRun_invariant`.
  - Section 2.4 (`sec:acc_iterative_limiter`): `accCoeffSel`, `accIterSol_mem_domain`,
    `sum_mass_smul_accIterSol_eq`, `accIter_ho_sub_succ_eq`, `accIter_norm_ho_sub_succ_eq`,
    `accIter_exact_one_step_recovery`, `accIter_contraction_le_standard`,
    `accIter_tendsto_ho_of_uniform_lower_bound`.

## Formalization notes

* Section 2.3, Proposition 2.1: on an open domain `D`, positive step selectors need not admit a
  fixed point in `D` when `uHO ∉ D` (`counterexample_fixedPoint_openDomain`), and on closed
  convex `D`, `maximalLimitCoeff` is not continuous
  (`counterexample_maximalLimitCoeff_not_continuousAt`). Repaired unconditionally on closed
  convex `D` (`exists_fixedPoint_of_isClosed`,
  `exists_fixedPoint_maximalLimitCoeff_of_isClosed_convex`) and via Brouwer's theorem for
  continuous maps (`exists_fixedPoint_brouwer`).
* Section 2.3, Proposition 2.2: `uHO ∈ D` with `ε`-ball admissibility does not imply convergence
  when `uHO` is within `ε` of `∂D` (`counterexample_prop22_twoCell_stalls`,
  `counterexample_prop22_twoCell_not_tendsto`), and iteration-dependent `ε_k > 0` does not force
  the flux product to vanish (`counterexample_prop22_nonuniform_decay`). Repaired under a uniform
  lower bound `k₀ > 0` (`tendsto_ho_of_uniform_lower_bound`) and under a uniform `ε + δ` interior
  margin (`tendsto_ho_of_uniform_interior_margin`).
-/

@[expose] public section

namespace Papers.arxiv_2605_08038

section IterativeSequence

variable {ι E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Residual antidiffusive flux after one limiting step:
`A^{(k+1)}_{i,j} = (1 - l_{i,j}) • A^{(k)}_{i,j}`. -/
def iterNextFlux (l : ι → ι → ℝ) (A : ι → ι → E) (i j : ι) : E := (1 - l i j) • A i j

/-- Definitional unfolding of `iterNextFlux`. -/
lemma iterNextFlux_def (l : ι → ι → ℝ) (A : ι → ι → E) :
    iterNextFlux l A = fun i j ↦ (1 - l i j) • A i j := rfl

/-- Evaluation formula for `iterNextFlux`. -/
@[simp, grind =]
lemma iterNextFlux_apply (l : ι → ι → ℝ) (A : ι → ι → E) (i j : ι) :
    iterNextFlux l A i j = (1 - l i j) • A i j := rfl

/-- Iterative limiter state pair `(u^{(k)}, A^{(k)})` initialized at `(uLO, A0)` and updated by
`lSel k u^{(k)} A^{(k)}` at each iteration `k`. -/
noncomputable def iterPair (mass : ι → ℝ) (dt : ℝ) (stencil : ι → Finset ι)
    (uLO : ι → E) (A0 : ι → ι → E)
    (lSel : ℕ → (ι → E) → (ι → ι → E) → ι → ι → ℝ) : ℕ → (ι → E) × (ι → ι → E)
  | 0 => (uLO, A0)
  | k + 1 =>
    let st := iterPair mass dt stencil uLO A0 lSel k
    let l := lSel k st.1 st.2
    (limitedUpdate mass dt stencil st.1 st.2 l, iterNextFlux l st.2)

/-- Iterative limited solution `u^{(k)}` at iteration `k`. -/
noncomputable def iterSol (mass : ι → ℝ) (dt : ℝ) (stencil : ι → Finset ι)
    (uLO : ι → E) (A0 : ι → ι → E)
    (lSel : ℕ → (ι → E) → (ι → ι → E) → ι → ι → ℝ) (k : ℕ) : ι → E :=
  (iterPair mass dt stencil uLO A0 lSel k).1

/-- Iterative residual antidiffusive flux `A^{(k)}` at iteration `k`. -/
noncomputable def iterFlux (mass : ι → ℝ) (dt : ℝ) (stencil : ι → Finset ι)
    (uLO : ι → E) (A0 : ι → ι → E)
    (lSel : ℕ → (ι → E) → (ι → ι → E) → ι → ι → ℝ) (k : ℕ) : ι → ι → E :=
  (iterPair mass dt stencil uLO A0 lSel k).2

/-- Limiting coefficients `l^{(k)}` selected at iteration `k`. -/
noncomputable def iterCoeff (mass : ι → ℝ) (dt : ℝ) (stencil : ι → Finset ι)
    (uLO : ι → E) (A0 : ι → ι → E)
    (lSel : ℕ → (ι → E) → (ι → ι → E) → ι → ι → ℝ) (k : ℕ) : ι → ι → ℝ :=
  lSel k (iterSol mass dt stencil uLO A0 lSel k) (iterFlux mass dt stencil uLO A0 lSel k)

/-- Definitional unfolding of `iterSol`. -/
lemma iterSol_def (mass : ι → ℝ) (dt : ℝ) (stencil : ι → Finset ι) (uLO : ι → E)
    (A0 : ι → ι → E) (lSel : ℕ → (ι → E) → (ι → ι → E) → ι → ι → ℝ) (k : ℕ) :
    iterSol mass dt stencil uLO A0 lSel k = (iterPair mass dt stencil uLO A0 lSel k).1 := rfl

/-- Definitional unfolding of `iterFlux`. -/
lemma iterFlux_def (mass : ι → ℝ) (dt : ℝ) (stencil : ι → Finset ι) (uLO : ι → E)
    (A0 : ι → ι → E) (lSel : ℕ → (ι → E) → (ι → ι → E) → ι → ι → ℝ) (k : ℕ) :
    iterFlux mass dt stencil uLO A0 lSel k = (iterPair mass dt stencil uLO A0 lSel k).2 := rfl

/-- Definitional unfolding of `iterCoeff`. -/
lemma iterCoeff_def (mass : ι → ℝ) (dt : ℝ) (stencil : ι → Finset ι) (uLO : ι → E)
    (A0 : ι → ι → E) (lSel : ℕ → (ι → E) → (ι → ι → E) → ι → ι → ℝ) (k : ℕ) :
    iterCoeff mass dt stencil uLO A0 lSel k =
      lSel k (iterSol mass dt stencil uLO A0 lSel k)
        (iterFlux mass dt stencil uLO A0 lSel k) := rfl

/-- Initial iterative solution is `uLO`. -/
@[simp, grind =]
lemma iterSol_zero (mass : ι → ℝ) (dt : ℝ) (stencil : ι → Finset ι) (uLO : ι → E)
    (A0 : ι → ι → E) (lSel : ℕ → (ι → E) → (ι → ι → E) → ι → ι → ℝ) :
    iterSol mass dt stencil uLO A0 lSel 0 = uLO := rfl

/-- Initial iterative flux is `A0`. -/
@[simp, grind =]
lemma iterFlux_zero (mass : ι → ℝ) (dt : ℝ) (stencil : ι → Finset ι) (uLO : ι → E)
    (A0 : ι → ι → E) (lSel : ℕ → (ι → E) → (ι → ι → E) → ι → ι → ℝ) :
    iterFlux mass dt stencil uLO A0 lSel 0 = A0 := rfl

/-- Successor step for `iterSol`. -/
@[simp, grind =]
lemma iterSol_succ (mass : ι → ℝ) (dt : ℝ) (stencil : ι → Finset ι) (uLO : ι → E)
    (A0 : ι → ι → E) (lSel : ℕ → (ι → E) → (ι → ι → E) → ι → ι → ℝ) (k : ℕ) :
    iterSol mass dt stencil uLO A0 lSel (k + 1) =
      limitedUpdate mass dt stencil (iterSol mass dt stencil uLO A0 lSel k)
        (iterFlux mass dt stencil uLO A0 lSel k) (iterCoeff mass dt stencil uLO A0 lSel k) := rfl

/-- Successor step for `iterFlux`. -/
@[simp, grind =]
lemma iterFlux_succ (mass : ι → ℝ) (dt : ℝ) (stencil : ι → Finset ι) (uLO : ι → E)
    (A0 : ι → ι → E) (lSel : ℕ → (ι → E) → (ι → ι → E) → ι → ι → ℝ) (k : ℕ) :
    iterFlux mass dt stencil uLO A0 lSel (k + 1) =
      iterNextFlux (iterCoeff mass dt stencil uLO A0 lSel k)
        (iterFlux mass dt stencil uLO A0 lSel k) := rfl

/-- Symmetric harmonic limiting-coefficient selector induced by a tentative selector `kSel`. -/
noncomputable def safeCoeffSel (stencil : ι → Finset ι)
    (kSel : ℕ → (ι → E) → (ι → ι → E) → ι → ι → ℝ) :
    ℕ → (ι → E) → (ι → ι → E) → ι → ι → ℝ :=
  fun k u A ↦ safeSymmetricCoeff stencil (kSel k u A)

omit [AddCommGroup E] [Module ℝ E] in
/-- Definitional unfolding of `safeCoeffSel`. -/
lemma safeCoeffSel_def (stencil : ι → Finset ι)
    (kSel : ℕ → (ι → E) → (ι → ι → E) → ι → ι → ℝ) :
    safeCoeffSel stencil kSel = fun k u A ↦ safeSymmetricCoeff stencil (kSel k u A) := rfl

omit [AddCommGroup E] [Module ℝ E] in
/-- Evaluation formula for `safeCoeffSel`. -/
@[simp, grind =]
lemma safeCoeffSel_apply (stencil : ι → Finset ι)
    (kSel : ℕ → (ι → E) → (ι → ι → E) → ι → ι → ℝ)
    (k : ℕ) (u : ι → E) (A : ι → ι → E) (i j : ι) :
    safeCoeffSel stencil kSel k u A i j = safeSymmetricCoeff stencil (kSel k u A) i j := rfl

omit [AddCommGroup E] [Module ℝ E] in
/-- `safeCoeffSel` produces symmetric limiting coefficients at every step. -/
theorem safeCoeffSel_symm (stencil : ι → Finset ι)
    (kSel : ℕ → (ι → E) → (ι → ι → E) → ι → ι → ℝ)
    (k : ℕ) (u : ι → E) (A : ι → ι → E) (i j : ι) :
    safeCoeffSel stencil kSel k u A i j = safeCoeffSel stencil kSel k u A j i :=
  safeSymmetricCoeff_symm stencil (kSel k u A) i j

/-- Explicit product formula for iterative residual fluxes:
`A^{(k)}_{i,j} = (∏ m < k, (1 - l^{(m)}_{i,j})) • A^{(0)}_{i,j}`. -/
theorem iterFlux_eq_prod_smul (mass : ι → ℝ) (dt : ℝ) (stencil : ι → Finset ι)
    (uLO : ι → E) (A0 : ι → ι → E)
    (lSel : ℕ → (ι → E) → (ι → ι → E) → ι → ι → ℝ) (k : ℕ) (i j : ι) :
    iterFlux mass dt stencil uLO A0 lSel k i j =
      (∏ m ∈ Finset.range k, (1 - iterCoeff mass dt stencil uLO A0 lSel m i j)) • A0 i j := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iterFlux_succ, iterNextFlux_apply, ih, Finset.prod_range_succ, smul_smul, mul_comm]

/-- Skew-symmetry invariance of iterative residual fluxes when `A0` is skew-symmetric and
the coefficient selector is symmetric at every step. -/
theorem iterFlux_skew {mass : ι → ℝ} {dt : ℝ} {stencil : ι → Finset ι}
    {uLO : ι → E} {A0 : ι → ι → E} {lSel : ℕ → (ι → E) → (ι → ι → E) → ι → ι → ℝ}
    (hA0 : ∀ i j : ι, A0 i j = -A0 j i)
    (hlSymm : ∀ k u A i j, lSel k u A i j = lSel k u A j i) (k : ℕ) (i j : ι) :
    iterFlux mass dt stencil uLO A0 lSel k i j = -iterFlux mass dt stencil uLO A0 lSel k j i := by
  induction k with
  | zero => exact hA0 i j
  | succ k ih =>
    rw [iterFlux_succ, iterNextFlux_apply, iterNextFlux_apply, ih,
      iterCoeff_def, hlSymm, smul_neg]

/-- Exact HO residual relation at every iteration `k`:
`(mass i / dt) • (uHO i - u^{(k)} i) = ∑ j ∈ stencil i, A^{(k)}_{i,j}`. -/
theorem ho_sub_iterSol_eq_sum_iterFlux {mass : ι → ℝ} {dt : ℝ} {stencil : ι → Finset ι}
    {uLO uHO : ι → E} {A0 : ι → ι → E}
    (lSel : ℕ → (ι → E) → (ι → ι → E) → ι → ι → ℝ)
    (hdecomp : IsAntidiffusiveDecomp mass dt stencil uLO uHO A0)
    (hm : ∀ i : ι, mass i ≠ 0) (hdt : dt ≠ 0) (k : ℕ) (i : ι) :
    (mass i / dt) • (uHO i - iterSol mass dt stencil uLO A0 lSel k i) =
      ∑ j ∈ stencil i, iterFlux mass dt stencil uLO A0 lSel k i j := by
  induction k with
  | zero => exact hdecomp.1 i
  | succ k ih =>
    have hstep := mass_div_dt_smul_limitedUpdate_sub stencil
      (iterSol mass dt stencil uLO A0 lSel k) (iterFlux mass dt stencil uLO A0 lSel k)
      (iterCoeff mass dt stencil uLO A0 lSel k) (hm i) hdt
    have hsub : (mass i / dt) • (uHO i - iterSol mass dt stencil uLO A0 lSel (k + 1) i) =
        (mass i / dt) • (uHO i - iterSol mass dt stencil uLO A0 lSel k i) -
          (mass i / dt) • (iterSol mass dt stencil uLO A0 lSel (k + 1) i -
            iterSol mass dt stencil uLO A0 lSel k i) := by rw [← smul_sub]; congr 1; abel
    rw [hsub, ih, iterSol_succ, hstep, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [iterFlux_succ, iterNextFlux_apply, sub_smul, one_smul]

/-- Explicit form of `uHO i - u^{(k)} i` as `(dt / mass i) • ∑ j ∈ stencil i, A^{(k)}_{i,j}`. -/
private lemma ho_sub_iterSol_eq_dt_div_mass_smul {mass : ι → ℝ} {dt : ℝ}
    {stencil : ι → Finset ι} {uLO uHO : ι → E} {A0 : ι → ι → E}
    (lSel : ℕ → (ι → E) → (ι → ι → E) → ι → ι → ℝ)
    (hdecomp : IsAntidiffusiveDecomp mass dt stencil uLO uHO A0)
    (hm : ∀ i : ι, mass i ≠ 0) (hdt : dt ≠ 0) (k : ℕ) (i : ι) :
    uHO i - iterSol mass dt stencil uLO A0 lSel k i =
      (dt / mass i) • ∑ j ∈ stencil i, iterFlux mass dt stencil uLO A0 lSel k i j := by
  have hres := ho_sub_iterSol_eq_sum_iterFlux lSel hdecomp hm hdt k i
  have hcoef : (dt / mass i) * (mass i / dt) = 1 := by field_simp [hm i, hdt]
  rw [← hres, smul_smul, hcoef, one_smul]

/-- Linear residual update when all stencil limiting coefficients at step `k` equal `c`. -/
private lemma ho_sub_iterSol_succ_of_const_coeff {mass : ι → ℝ} {dt : ℝ}
    {stencil : ι → Finset ι} {uLO uHO : ι → E} {A0 : ι → ι → E}
    (lSel : ℕ → (ι → E) → (ι → ι → E) → ι → ι → ℝ)
    (hdecomp : IsAntidiffusiveDecomp mass dt stencil uLO uHO A0)
    (hm : ∀ i : ι, mass i ≠ 0) (hdt : dt ≠ 0) {k : ℕ} {i : ι} {c : ℝ}
    (hl : ∀ j ∈ stencil i, iterCoeff mass dt stencil uLO A0 lSel k i j = c) :
    uHO i - iterSol mass dt stencil uLO A0 lSel (k + 1) i =
      (1 - c) • (uHO i - iterSol mass dt stencil uLO A0 lSel k i) := by
  rw [ho_sub_iterSol_eq_dt_div_mass_smul lSel hdecomp hm hdt (k + 1) i,
    ho_sub_iterSol_eq_dt_div_mass_smul lSel hdecomp hm hdt k i, smul_comm]
  congr 1
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun j hj ↦ by rw [iterFlux_succ, iterNextFlux_apply, hl j hj]

/-- Every iterate `(u^{(k)}, A^{(k)})` forms an antidiffusive decomposition of `uHO`. -/
theorem isAntidiffusiveDecomp_iter {mass : ι → ℝ} {dt : ℝ} {stencil : ι → Finset ι}
    {uLO uHO : ι → E} {A0 : ι → ι → E} {lSel : ℕ → (ι → E) → (ι → ι → E) → ι → ι → ℝ}
    (hdecomp : IsAntidiffusiveDecomp mass dt stencil uLO uHO A0)
    (hlSymm : ∀ k u A i j, lSel k u A i j = lSel k u A j i)
    (hm : ∀ i : ι, mass i ≠ 0) (hdt : dt ≠ 0) (k : ℕ) :
    IsAntidiffusiveDecomp mass dt stencil (iterSol mass dt stencil uLO A0 lSel k) uHO
      (iterFlux mass dt stencil uLO A0 lSel k) :=
  ⟨ho_sub_iterSol_eq_sum_iterFlux lSel hdecomp hm hdt k, iterFlux_skew hdecomp.2 hlSymm k⟩

/-- Invariant domain preservation for every iterate of the `safeCoeffSel` iterative limiter. -/
theorem iterSol_mem_domain {D : Set E} (hD : Convex ℝ D)
    {mass : ι → ℝ} {dt : ℝ} {stencil : ι → Finset ι} {uLO : ι → E} {A0 : ι → ι → E}
    {kSel : ℕ → (ι → E) → (ι → ι → E) → ι → ι → ℝ}
    (hne : ∀ i : ι, (stencil i).Nonempty) (huLO : ∀ i : ι, uLO i ∈ D)
    (htent : ∀ k i, ∀ j ∈ stencil i,
      tentativeContribution mass dt
        (iterSol mass dt stencil uLO A0 (safeCoeffSel stencil kSel) k)
        (iterFlux mass dt stencil uLO A0 (safeCoeffSel stencil kSel) k)
        (kSel k (iterSol mass dt stencil uLO A0 (safeCoeffSel stencil kSel) k)
          (iterFlux mass dt stencil uLO A0 (safeCoeffSel stencil kSel) k)) i j ∈ D) :
    ∀ k i, iterSol mass dt stencil uLO A0 (safeCoeffSel stencil kSel) k i ∈ D := by
  intro k; induction k with
  | zero => exact huLO
  | succ k ih =>
    intro i; rw [iterSol_succ, iterCoeff_def, safeCoeffSel_def]
    exact limitedUpdate_safeSymmetricCoeff_mem_domain hD (hne i) (ih i) (htent k i)

/-- Global mass conservation across all iterations `k` for any symmetric coefficient selector. -/
theorem sum_mass_smul_iterSol_eq [Fintype ι] {mass : ι → ℝ} {dt : ℝ}
    {stencil : ι → Finset ι} {uLO : ι → E} {A0 : ι → ι → E}
    {lSel : ℕ → (ι → E) → (ι → ι → E) → ι → ι → ℝ}
    (hm : ∀ i : ι, mass i ≠ 0) (hstencil : ∀ i j : ι, j ∈ stencil i ↔ i ∈ stencil j)
    (hA0 : ∀ i j : ι, A0 i j = -A0 j i)
    (hlSymm : ∀ k u A i j, lSel k u A i j = lSel k u A j i) (k : ℕ) :
    ∑ i : ι, mass i • iterSol mass dt stencil uLO A0 lSel k i = ∑ i : ι, mass i • uLO i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iterSol_succ]
    exact (sum_mass_smul_limitedUpdate_eq _ hm hstencil (iterFlux_skew hA0 hlSymm k)
      (fun i j ↦ hlSymm k _ _ i j)).trans ih

end IterativeSequence

section NormBoundsAndAlgorithm

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Geometric upper bound on finite products `∏ m < k, (1 - l_m) ≤ (1 - q)^k` when
`q ≤ l_m ≤ 1` and `0 ≤ 1 - q`. -/
private lemma prod_one_sub_le_pow {f : ℕ → ℝ} {q : ℝ} (hq : 0 ≤ 1 - q)
    (hf : ∀ m, q ≤ f m ∧ f m ≤ 1) (k : ℕ) :
    ∏ m ∈ Finset.range k, (1 - f m) ≤ (1 - q) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, pow_succ]
    exact mul_le_mul ih (sub_le_sub_left (hf k).1 1)
      (sub_nonneg.mpr (hf k).2) (pow_nonneg hq k)

/-- Geometric flux decay bound when `q ≤ iterCoeff m i j ≤ 1` for all `m`. -/
private lemma norm_iterFlux_le_geom {mass : ι → ℝ} {dt : ℝ} {stencil : ι → Finset ι}
    {uLO : ι → E} {A0 : ι → ι → E} {lSel : ℕ → (ι → E) → (ι → ι → E) → ι → ι → ℝ}
    {i j : ι} {q : ℝ} (hq : 0 ≤ 1 - q)
    (hl : ∀ m, q ≤ iterCoeff mass dt stencil uLO A0 lSel m i j ∧
      iterCoeff mass dt stencil uLO A0 lSel m i j ≤ 1) (k : ℕ) :
    ‖iterFlux mass dt stencil uLO A0 lSel k i j‖ ≤ (1 - q) ^ k * ‖A0 i j‖ := by
  rw [iterFlux_eq_prod_smul, norm_smul, Real.norm_eq_abs]
  have h0 : 0 ≤ ∏ m ∈ Finset.range k, (1 - iterCoeff mass dt stencil uLO A0 lSel m i j) :=
    Finset.prod_nonneg fun m _ ↦ sub_nonneg.mpr (hl m).2
  rw [abs_of_nonneg h0]
  exact mul_le_mul_of_nonneg_right (prod_one_sub_le_pow hq hl k) (norm_nonneg _)

/-- Geometric HO residual bound and convergence when `0 < q ≤ l^{(m)} i j ≤ 1` on `stencil i`. -/
private lemma norm_ho_sub_iterSol_le_geom {mass : ι → ℝ} {dt : ℝ} {stencil : ι → Finset ι}
    {uLO uHO : ι → E} {A0 : ι → ι → E} {lSel : ℕ → (ι → E) → (ι → ι → E) → ι → ι → ℝ}
    (hdecomp : IsAntidiffusiveDecomp mass dt stencil uLO uHO A0)
    (hm : ∀ i : ι, 0 < mass i) (hdt : 0 < dt) {i : ι} {q : ℝ} (hq : 0 ≤ 1 - q)
    (hl : ∀ m, ∀ j ∈ stencil i, q ≤ iterCoeff mass dt stencil uLO A0 lSel m i j ∧
      iterCoeff mass dt stencil uLO A0 lSel m i j ≤ 1) (k : ℕ) :
    ‖uHO i - iterSol mass dt stencil uLO A0 lSel k i‖ ≤
      (1 - q) ^ k * ((dt / mass i) * ∑ j ∈ stencil i, ‖A0 i j‖) := by
  rw [ho_sub_iterSol_eq_dt_div_mass_smul lSel hdecomp (fun a ↦ (hm a).ne') hdt.ne' k i,
    norm_smul, Real.norm_of_nonneg (div_nonneg hdt.le (hm i).le)]
  calc
    dt / mass i * ‖∑ j ∈ stencil i, iterFlux mass dt stencil uLO A0 lSel k i j‖
        ≤ dt / mass i * ∑ j ∈ stencil i, ‖iterFlux mass dt stencil uLO A0 lSel k i j‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (div_nonneg hdt.le (hm i).le)
    _ ≤ dt / mass i * ∑ j ∈ stencil i, (1 - q) ^ k * ‖A0 i j‖ :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun j hj ↦ norm_iterFlux_le_geom hq (fun m ↦ hl m j hj) k)
            (div_nonneg hdt.le (hm i).le)
    _ = (1 - q) ^ k * ((dt / mass i) * ∑ j ∈ stencil i, ‖A0 i j‖) := by
          rw [← Finset.mul_sum]; ring

omit [NormedSpace ℝ E] in
/-- Convergence to `uHO` from a geometric residual bound `(1 - q)^k * C` with `q > 0`. -/
private lemma tendsto_of_geom_bound {f : ℕ → E} {uHO : E} {q C : ℝ}
    (hq0 : 0 ≤ 1 - q) (hq1 : 1 - q < 1) (hbd : ∀ k, ‖uHO - f k‖ ≤ (1 - q) ^ k * C) :
    Filter.Tendsto f Filter.atTop (nhds uHO) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hzero : Filter.Tendsto (fun k ↦ (1 - q) ^ k * C) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const C
  exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ by rw [norm_sub_rev]; exact hbd k) hzero

/-- When all limiting coefficients lie in `[0, 1]`, each residual flux is non-expanding in norm:
`‖A^{(k)}_{i,j}‖ ≤ ‖A^{(0)}_{i,j}‖`. -/
theorem norm_iterFlux_le {mass : ι → ℝ} {dt : ℝ} {stencil : ι → Finset ι}
    {uLO : ι → E} {A0 : ι → ι → E} {lSel : ℕ → (ι → E) → (ι → ι → E) → ι → ι → ℝ}
    (hl : ∀ k i j, iterCoeff mass dt stencil uLO A0 lSel k i j ∈ Set.Icc (0 : ℝ) 1)
    (k : ℕ) (i j : ι) :
    ‖iterFlux mass dt stencil uLO A0 lSel k i j‖ ≤ ‖A0 i j‖ := by
  simpa using norm_iterFlux_le_geom (q := 0) (by norm_num) (fun m ↦ hl m i j) k

/-- Uniform ball containment centered at `uHO`: every iterate satisfies
`‖uHO i - u^{(k)} i‖ ≤ (dt / mass i) * ∑ j ∈ stencil i, ‖A0 i j‖`. -/
theorem norm_ho_sub_iterSol_le {mass : ι → ℝ} {dt : ℝ} {stencil : ι → Finset ι}
    {uLO uHO : ι → E} {A0 : ι → ι → E} {lSel : ℕ → (ι → E) → (ι → ι → E) → ι → ι → ℝ}
    (hdecomp : IsAntidiffusiveDecomp mass dt stencil uLO uHO A0)
    (hm : ∀ i : ι, 0 < mass i) (hdt : 0 < dt)
    (hl : ∀ k i j, iterCoeff mass dt stencil uLO A0 lSel k i j ∈ Set.Icc (0 : ℝ) 1)
    (k : ℕ) (i : ι) :
    ‖uHO i - iterSol mass dt stencil uLO A0 lSel k i‖ ≤
      (dt / mass i) * ∑ j ∈ stencil i, ‖A0 i j‖ := by
  simpa using norm_ho_sub_iterSol_le_geom (q := 0) hdecomp hm hdt (by norm_num)
    (fun m j _ ↦ hl m i j) k

end NormBoundsAndAlgorithm

section L2Distance

variable {ι E : Type*} [NormedAddCommGroup E]

/-- Mass-weighted discrete squared `L²` distance `∑ i, mass i * ‖u i - v i‖ ^ 2`. -/
def l2SqDist [Fintype ι] (mass : ι → ℝ) (u v : ι → E) : ℝ :=
  ∑ i : ι, mass i * ‖u i - v i‖ ^ 2

/-- Definitional unfolding of `l2SqDist`. -/
lemma l2SqDist_def [Fintype ι] (mass : ι → ℝ) (u v : ι → E) :
    l2SqDist mass u v = ∑ i : ι, mass i * ‖u i - v i‖ ^ 2 := rfl

/-- Nonnegativity of `l2SqDist` for nonnegative masses. -/
theorem l2SqDist_nonneg [Fintype ι] {mass : ι → ℝ} (hm : ∀ i : ι, 0 ≤ mass i)
    (u v : ι → E) : 0 ≤ l2SqDist mass u v :=
  Finset.sum_nonneg fun i _ ↦ mul_nonneg (hm i) (sq_nonneg _)

/-- `l2SqDist mass u v = 0` iff `u = v` when every mass entry is strictly positive. -/
theorem l2SqDist_eq_zero_iff [Fintype ι] {mass : ι → ℝ} (hm : ∀ i : ι, 0 < mass i)
    {u v : ι → E} : l2SqDist mass u v = 0 ↔ u = v := by
  rw [l2SqDist_def, Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ mul_nonneg (hm i).le (sq_nonneg _)]
  refine ⟨fun h ↦ funext fun i ↦ ?_, by rintro rfl i _; simp⟩
  have hsq : ‖u i - v i‖ ^ 2 = 0 :=
    (mul_eq_zero.mp (h i (Finset.mem_univ i))).resolve_left (hm i).ne'
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))

end L2Distance

section AlgorithmFlowchart

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Consecutive-step squared `L²` residual `r_k = ∑ i, mass i * ‖u^{(k+1)} i - u^{(k)} i‖ ^ 2`. -/
noncomputable def algoStepResidual [Fintype ι] (mass : ι → ℝ) (dt : ℝ) (stencil : ι → Finset ι)
    (uLO : ι → E) (A0 : ι → ι → E) (lSel : ℕ → (ι → E) → (ι → ι → E) → ι → ι → ℝ) (k : ℕ) : ℝ :=
  l2SqDist mass (iterSol mass dt stencil uLO A0 lSel (k + 1))
    (iterSol mass dt stencil uLO A0 lSel k)

/-- Definitional unfolding of `algoStepResidual`. -/
lemma algoStepResidual_def [Fintype ι] (mass : ι → ℝ) (dt : ℝ) (stencil : ι → Finset ι)
    (uLO : ι → E) (A0 : ι → ι → E) (lSel : ℕ → (ι → E) → (ι → ι → E) → ι → ι → ℝ) (k : ℕ) :
    algoStepResidual mass dt stencil uLO A0 lSel k =
      l2SqDist mass (iterSol mass dt stencil uLO A0 lSel (k + 1))
        (iterSol mass dt stencil uLO A0 lSel k) := rfl

/-- Auxiliary loop state implementing the iterative IDP limiter flowchart with iteration budget
`fuel` and relative residual threshold `thresh = tol * r₀`. -/
noncomputable def algoLoop [Fintype ι] (mass : ι → ℝ) (dt : ℝ) (stencil : ι → Finset ι)
    (uLO : ι → E) (A0 : ι → ι → E) (lSel : ℕ → (ι → E) → (ι → ι → E) → ι → ι → ℝ)
    (thresh : ℝ) : ℕ → ℕ → ℝ → ℕ
  | 0, k, _ => k
  | fuel + 1, k, r =>
    if r > thresh then
      algoLoop mass dt stencil uLO A0 lSel thresh fuel (k + 1)
        (algoStepResidual mass dt stencil uLO A0 lSel k)
    else k

/-- Stopping iteration index produced by the iterative IDP limiter algorithm starting from
`k = 0`, `r = r₀ = l2SqDist mass uHO uLO`, and running while `k ≤ kMax` and `r > tol * r₀`. -/
noncomputable def algoStopIndex [Fintype ι] (mass : ι → ℝ) (dt : ℝ) (stencil : ι → Finset ι)
    (uLO uHO : ι → E) (A0 : ι → ι → E) (lSel : ℕ → (ι → E) → (ι → ι → E) → ι → ι → ℝ)
    (kMax : ℕ) (tol : ℝ) : ℕ :=
  let r0 := l2SqDist mass uHO uLO
  algoLoop mass dt stencil uLO A0 lSel (tol * r0) (kMax + 1) 0 r0

/-- Final solution returned by the iterative IDP limiter flowchart. -/
noncomputable def algoRun [Fintype ι] (mass : ι → ℝ) (dt : ℝ) (stencil : ι → Finset ι)
    (uLO uHO : ι → E) (A0 : ι → ι → E) (lSel : ℕ → (ι → E) → (ι → ι → E) → ι → ι → ℝ)
    (kMax : ℕ) (tol : ℝ) : ι → E :=
  iterSol mass dt stencil uLO A0 lSel (algoStopIndex mass dt stencil uLO uHO A0 lSel kMax tol)

/-- The loop index never exceeds `k + fuel`. -/
private lemma algoLoop_le [Fintype ι] (mass : ι → ℝ) (dt : ℝ) (stencil : ι → Finset ι)
    (uLO : ι → E) (A0 : ι → ι → E) (lSel : ℕ → (ι → E) → (ι → ι → E) → ι → ι → ℝ)
    (thresh : ℝ) : ∀ fuel k r, algoLoop mass dt stencil uLO A0 lSel thresh fuel k r ≤ k + fuel
  | 0, k, _ => le_rfl
  | fuel + 1, k, r => by
    simp only [algoLoop]; split_ifs
    · exact (algoLoop_le mass dt stencil uLO A0 lSel thresh fuel (k + 1) _).trans (by omega)
    · omega

/-- Loop invariant for the iterative IDP limiter flowchart: the returned state agrees with an
iterate `u^{(k)}` for `k ≤ kMax + 1`, remains in `D` at every DOF, and preserves global mass. -/
theorem algoRun_invariant [Fintype ι] {D : Set E} (hD : Convex ℝ D)
    {mass : ι → ℝ} {dt : ℝ} {stencil : ι → Finset ι} {uLO uHO : ι → E} {A0 : ι → ι → E}
    {kSel : ℕ → (ι → E) → (ι → ι → E) → ι → ι → ℝ}
    (hm : ∀ i : ι, mass i ≠ 0) (hne : ∀ i : ι, (stencil i).Nonempty)
    (hstencil : ∀ i j : ι, j ∈ stencil i ↔ i ∈ stencil j)
    (hA0 : ∀ i j : ι, A0 i j = -A0 j i) (huLO : ∀ i : ι, uLO i ∈ D)
    (htent : ∀ k i, ∀ j ∈ stencil i,
      tentativeContribution mass dt
        (iterSol mass dt stencil uLO A0 (safeCoeffSel stencil kSel) k)
        (iterFlux mass dt stencil uLO A0 (safeCoeffSel stencil kSel) k)
        (kSel k (iterSol mass dt stencil uLO A0 (safeCoeffSel stencil kSel) k)
          (iterFlux mass dt stencil uLO A0 (safeCoeffSel stencil kSel) k)) i j ∈ D)
    (kMax : ℕ) (tol : ℝ) :
    let uOut := algoRun mass dt stencil uLO uHO A0 (safeCoeffSel stencil kSel) kMax tol
    (∃ k ≤ kMax + 1, uOut = iterSol mass dt stencil uLO A0 (safeCoeffSel stencil kSel) k) ∧
      (∀ i : ι, uOut i ∈ D) ∧
      ∑ i : ι, mass i • uOut i = ∑ i : ι, mass i • uLO i := by
  intro uOut
  set kStop := algoStopIndex mass dt stencil uLO uHO A0 (safeCoeffSel stencil kSel) kMax tol
  have hk_le : kStop ≤ kMax + 1 := by
    have hle := algoLoop_le mass dt stencil uLO A0 (safeCoeffSel stencil kSel)
      (tol * l2SqDist mass uHO uLO) (kMax + 1) 0 (l2SqDist mass uHO uLO)
    simpa [kStop, algoStopIndex] using hle
  exact ⟨⟨kStop, hk_le, rfl⟩, iterSol_mem_domain hD hne huLO htent kStop,
    sum_mass_smul_iterSol_eq hm hstencil hA0 (safeCoeffSel_symm stencil kSel) kStop⟩

end AlgorithmFlowchart

section FixedPointTheory

variable {ι E : Type*}

/-- Fixed point `(u, A)` of a limiting step with coefficients `l`: both the solution and the
residual antidiffusive flux remain unchanged. -/
def IsLimiterFixedPoint [AddCommGroup E] [Module ℝ E]
    (mass : ι → ℝ) (dt : ℝ) (stencil : ι → Finset ι) (l : ι → ι → ℝ)
    (u : ι → E) (A : ι → ι → E) : Prop :=
  limitedUpdate mass dt stencil u A l = u ∧ iterNextFlux l A = A

/-- Definitional unfolding of `IsLimiterFixedPoint`. -/
lemma isLimiterFixedPoint_def [AddCommGroup E] [Module ℝ E]
    (mass : ι → ℝ) (dt : ℝ) (stencil : ι → Finset ι) (l : ι → ι → ℝ)
    (u : ι → E) (A : ι → ι → E) :
    IsLimiterFixedPoint mass dt stencil l u A =
      (limitedUpdate mass dt stencil u A l = u ∧ iterNextFlux l A = A) := rfl

/-- Characterization of `IsLimiterFixedPoint`. -/
@[simp, grind =]
lemma isLimiterFixedPoint_iff [AddCommGroup E] [Module ℝ E]
    {mass : ι → ℝ} {dt : ℝ} {stencil : ι → Finset ι} {l : ι → ι → ℝ}
    {u : ι → E} {A : ι → ι → E} :
    IsLimiterFixedPoint mass dt stencil l u A ↔
      limitedUpdate mass dt stencil u A l = u ∧ iterNextFlux l A = A := Iff.rfl

/-- Two-cell stencil on `Fin 2`: cell `0` neighbors `{1}` and cell `1` neighbors `{0}`. -/
def twoCellStencil : Fin 2 → Finset (Fin 2)
  | 0 => {1}
  | 1 => {0}

/-- Evaluation of `twoCellStencil` at `0`. -/
@[simp, grind =] lemma twoCellStencil_zero : twoCellStencil 0 = {1} := rfl

/-- Evaluation of `twoCellStencil` at `1`. -/
@[simp, grind =] lemma twoCellStencil_one : twoCellStencil 1 = {0} := rfl

/-- Nonemptiness of `twoCellStencil`. -/
lemma twoCellStencil_nonempty (i : Fin 2) : (twoCellStencil i).Nonempty := by fin_cases i <;> simp

/-- Symmetry of `twoCellStencil`. -/
lemma twoCellStencil_symm (i j : Fin 2) : j ∈ twoCellStencil i ↔ i ∈ twoCellStencil j := by
  fin_cases i <;> fin_cases j <;> simp

/-- Open-domain counterexample to unconditional fixed-point existence: on `D = (-2, 2)`,
`uLO = ![0, 0]`, `uHO = ![3, -3]`, `A0 = !![0, 3; -3, 0]`, no state `(u, A)` in `D` decomposing
`uHO` can be a fixed point under any interior-preserving positive step selector. -/
theorem counterexample_fixedPoint_openDomain :
    let D : Set ℝ := Set.Ioo (-2 : ℝ) 2
    let mass : Fin 2 → ℝ := fun _ ↦ 1
    let dt : ℝ := 1
    let uLO : Fin 2 → ℝ := ![0, 0]
    let uHO : Fin 2 → ℝ := ![3, -3]
    let A0 : Fin 2 → Fin 2 → ℝ := !![0, 3; -3, 0]
    Convex ℝ D ∧ IsOpen D ∧
      IsAntidiffusiveDecomp mass dt twoCellStencil uLO uHO A0 ∧ (∀ i, uLO i ∈ D) ∧
      (∀ (u : Fin 2 → ℝ) (A : Fin 2 → Fin 2 → ℝ) (k : Fin 2 → Fin 2 → ℝ),
        (∀ i, u i ∈ D) → IsAntidiffusiveDecomp mass dt twoCellStencil u uHO A →
        (∀ i, ∀ j ∈ twoCellStencil i, 0 < k i j) →
        ¬ IsLimiterFixedPoint mass dt twoCellStencil
            (safeSymmetricCoeff twoCellStencil k) u A) := by
  refine ⟨convex_Ioo (-2) 2, isOpen_Ioo,
    ⟨fun i ↦ by fin_cases i <;> norm_num [twoCellStencil],
     fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num⟩,
    fun i ↦ by fin_cases i <;> norm_num, fun u A k hu hdecomp hk hfix ↦ ?_⟩
  have hA01_pos : 0 < A 0 1 := by
    have hA01 : A 0 1 = 3 - u 0 := by simpa [twoCellStencil] using (hdecomp.1 0).symm
    linarith [(hu 0).2]
  have hl01_pos : 0 < safeSymmetricCoeff twoCellStencil k 0 1 := by
    rw [safeSymmetricCoeff_def]
    exact lt_min (harmonicProd_pos (twoCellStencil_nonempty 0) (hk 0))
      (harmonicProd_pos (twoCellStencil_nonempty 1) (hk 1))
  have hupd0 := congrFun hfix.1 0
  rw [limitedUpdate_apply] at hupd0
  simp only [twoCellStencil_zero, Finset.sum_singleton, div_one, smul_eq_mul] at hupd0
  linarith [mul_pos hl01_pos hA01_pos]

/-- Discontinuity counterexample for `maximalLimitCoeff` on the closed unit square `[-1, 1]²`:
at `u = (1, 0)`, along `A_n = (1 / (n + 1), 1) → (0, 1)`, `maximalLimitCoeff D u (A_n) = 0` for
all `n` whereas `maximalLimitCoeff D u (0, 1) = 1`. -/
theorem counterexample_maximalLimitCoeff_not_continuousAt :
    let D : Set (ℝ × ℝ) := Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1
    let u : ℝ × ℝ := (1, 0)
    let v : ℕ → ℝ × ℝ := fun n ↦ (1 / ((n : ℝ) + 1), 1)
    let vLim : ℝ × ℝ := (0, 1)
    IsClosed D ∧ Convex ℝ D ∧ u ∈ D ∧ Filter.Tendsto v Filter.atTop (nhds vLim) ∧
      (∀ n : ℕ, maximalLimitCoeff D u (v n) = 0) ∧ maximalLimitCoeff D u vLim = 1 ∧
      ¬ ContinuousAt (maximalLimitCoeff D u) vLim := by
  intro D u v vLim
  have hu : u ∈ D := ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
  have hv_tendsto : Filter.Tendsto v Filter.atTop (nhds vLim) :=
    Filter.Tendsto.prodMk_nhds (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      tendsto_const_nhds
  have hmax_n : ∀ n : ℕ, maximalLimitCoeff D u (v n) = 0 := fun n ↦ by
    rw [maximalLimitCoeff_def]
    have hset : {k ∈ Set.Icc (0 : ℝ) 1 | u + k • v n ∈ D} = {0} := by
      ext k; simp only [Set.mem_ofPred_eq, Set.mem_Icc, Set.mem_singleton_iff]
      refine ⟨fun ⟨⟨hk0, _⟩, hmem⟩ ↦ le_antisymm (nonpos_of_mul_nonpos_left
        (by simpa [u, v] using hmem.1.2) (by positivity)) hk0,
        fun h ↦ by subst h; exact ⟨⟨le_rfl, zero_le_one⟩, by simpa using hu⟩⟩
    rw [hset, csSup_singleton]
  have hmax_lim : maximalLimitCoeff D u vLim = 1 :=
    maximalLimitCoeff_eq_one_of_mem u vLim
      ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
  have hnot_cont : ¬ ContinuousAt (maximalLimitCoeff D u) vLim := fun hcont ↦ by
    have h01 : (0 : ℝ) = 1 := tendsto_nhds_unique
      ((tendsto_const_nhds (x := (0 : ℝ))).congr fun n ↦ (hmax_n n).symm)
      (by rw [← hmax_lim]; exact hcont.tendsto.comp hv_tendsto)
    norm_num at h01
  exact ⟨isClosed_Icc.prod isClosed_Icc, (convex_Icc (-1 : ℝ) 1).prod (convex_Icc (-1 : ℝ) 1),
    hu, hv_tendsto, hmax_n, hmax_lim, hnot_cont⟩

/-- Unconditional fixed-point existence on any closed invariant domain `D` (without requiring
continuity of the step selector): minimizing the total remaining flux fraction
`∑ i, ∑ j ∈ stencil i, s i j` over symmetric `s : ι → ι → [0, 1]` yields a state `(u*, A*)`
in `D` that is a simultaneous fixed point of every symmetric IDP-preserving limiting step. -/
theorem exists_fixedPoint_of_isClosed [Finite ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : Set E} (hD : IsClosed D) {mass : ι → ℝ} {dt : ℝ} {stencil : ι → Finset ι}
    {uLO uHO : ι → E} {A0 : ι → ι → E}
    (hdecomp : IsAntidiffusiveDecomp mass dt stencil uLO uHO A0)
    (hm : ∀ i : ι, mass i ≠ 0) (hdt : dt ≠ 0)
    (hstencil : ∀ i j : ι, j ∈ stencil i ↔ i ∈ stencil j) (huLO : ∀ i : ι, uLO i ∈ D) :
    ∃ (uStar : ι → E) (AStar : ι → ι → E),
      (∀ i : ι, uStar i ∈ D) ∧
      IsAntidiffusiveDecomp mass dt stencil uStar uHO AStar ∧
      (∀ (l : ι → ι → ℝ),
        (∀ i j, l i j ∈ Set.Icc (0 : ℝ) 1) → (∀ i j, l i j = l j i) →
        (∀ i, limitedUpdate mass dt stencil uStar AStar l i ∈ D) →
        IsLimiterFixedPoint mass dt stencil l uStar AStar) := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  let uOf : (ι → ι → ℝ) → ι → E := fun s i ↦
    uLO i + (dt / mass i) • ∑ j ∈ stencil i, (1 - s i j) • A0 i j
  let K : Set (ι → ι → ℝ) :=
    ({s | ∀ i j, s i j ∈ Set.Icc (0 : ℝ) 1} ∩ {s | ∀ i j, s i j = s j i}) ∩
      {s | ∀ i, uOf s i ∈ D}
  have h1_mem : (fun _ _ : ι ↦ (1 : ℝ)) ∈ K :=
    ⟨⟨fun _ _ ↦ ⟨zero_le_one, le_rfl⟩, fun _ _ ↦ rfl⟩, fun i ↦ by simpa [uOf] using huLO i⟩
  have hK_compact : IsCompact K := by
    have hbox : IsCompact (Set.pi Set.univ fun _ : ι ↦
        Set.pi Set.univ fun _ : ι ↦ Set.Icc (0 : ℝ) 1) :=
      isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
    have h1 : IsClosed {s : ι → ι → ℝ | ∀ i j, s i j ∈ Set.Icc (0 : ℝ) 1} := by
      simp_rw [Set.ofPred_forall]
      exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_Icc.preimage (by fun_prop)
    have h2 : IsClosed {s : ι → ι → ℝ | ∀ i j, s i j = s j i} := by
      simp_rw [Set.ofPred_forall]
      exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
        isClosed_eq (by fun_prop) (by fun_prop)
    have h3 : IsClosed {s : ι → ι → ℝ | ∀ i, uOf s i ∈ D} := by
      simp_rw [Set.ofPred_forall]; exact isClosed_iInter fun i ↦ hD.preimage (by fun_prop)
    exact hbox.of_isClosed_subset ((h1.inter h2).inter h3) fun s hs i _ j _ ↦ hs.1.1 i j
  let obj : (ι → ι → ℝ) → ℝ := fun s ↦ ∑ i : ι, ∑ j ∈ stencil i, s i j
  obtain ⟨sMin, hsMin_mem, hsMin_le⟩ :=
    hK_compact.exists_isMinOn ⟨fun _ _ ↦ 1, h1_mem⟩ (by fun_prop : Continuous obj).continuousOn
  let s0 : ι → ι → ℝ := fun i j ↦ if j ∈ stencil i then sMin i j else 0
  have hs0_uOf : ∀ i, uOf s0 i = uOf sMin i := fun i ↦ by
    simp only [uOf]; congr 2; exact Finset.sum_congr rfl fun j hj ↦ by simp [s0, hj]
  have hs0_mem : s0 ∈ K := by
    refine ⟨⟨fun i j ↦ ?_, fun i j ↦ ?_⟩, fun i ↦ by rw [hs0_uOf]; exact hsMin_mem.2 i⟩
    · simp only [s0]; split_ifs
      · exact hsMin_mem.1.1 i j
      · exact ⟨le_rfl, zero_le_one⟩
    · simp only [s0]; by_cases hij : j ∈ stencil i
      · simp [hij, (hstencil i j).mp hij, hsMin_mem.1.2 i j]
      · simp [hij, mt (hstencil i j).mpr hij]
  have hs0_obj : obj s0 = obj sMin :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j hj ↦ by simp [s0, hj]
  let uStar : ι → E := uOf s0
  let AStar : ι → ι → E := fun i j ↦ s0 i j • A0 i j
  refine ⟨uStar, AStar, hs0_mem.2, ?_, ?_⟩
  · refine ⟨fun i ↦ ?_, fun i j ↦ by simp [AStar, hs0_mem.1.2 i j, hdecomp.2 i j, smul_neg]⟩
    have hcoef : (mass i / dt) * (dt / mass i) = 1 := by field_simp [hm i, hdt]
    have hsub : (mass i / dt) • (uHO i - uStar i) =
        (mass i / dt) • (uHO i - uLO i) - (mass i / dt) • (uStar i - uLO i) := by
      rw [← smul_sub]; congr 1; abel
    have hstep : (mass i / dt) • (uStar i - uLO i) = ∑ j ∈ stencil i, (1 - s0 i j) • A0 i j := by
      simp only [uStar, uOf, add_sub_cancel_left]; rw [smul_smul, hcoef, one_smul]
    rw [hsub, hdecomp.1 i, hstep, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [sub_smul, one_smul]; simp [AStar]
  · intro l hl_Icc hl_symm hl_mem
    let s1 : ι → ι → ℝ := fun i j ↦ (1 - l i j) * s0 i j
    have hs1_uOf : ∀ i, uOf s1 i = limitedUpdate mass dt stencil uStar AStar l i := fun i ↦ by
      rw [limitedUpdate_apply]; simp only [uStar, uOf, AStar, s1]
      rw [add_assoc, ← smul_add, ← Finset.sum_add_distrib]; congr 2
      exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_smul, ← add_smul]; congr 1; ring
    have hs1_mem : s1 ∈ K :=
      ⟨⟨fun i j ↦ ⟨mul_nonneg (sub_nonneg.mpr (hl_Icc i j).2) (hs0_mem.1.1 i j).1,
        (mul_le_mul (sub_le_self 1 (hl_Icc i j).1) (hs0_mem.1.1 i j).2
          (hs0_mem.1.1 i j).1 zero_le_one).trans_eq (one_mul 1)⟩,
        fun i j ↦ by simp [s1, hl_symm i j, hs0_mem.1.2 i j]⟩,
       fun i ↦ by rw [hs1_uOf]; exact hl_mem i⟩
    have hs1_le : ∀ i j, s1 i j ≤ s0 i j := fun i j ↦ by
      simp only [s1]; nlinarith [(hl_Icc i j).1, (hs0_mem.1.1 i j).1]
    have hdiff_zero : ∑ i : ι, ∑ j ∈ stencil i, (s0 i j - s1 i j) = 0 := by
      refine le_antisymm ?_ (Finset.sum_nonneg fun i _ ↦
        Finset.sum_nonneg fun j _ ↦ sub_nonneg.mpr (hs1_le i j))
      simp_rw [Finset.sum_sub_distrib]
      exact sub_nonpos.mpr (by change obj s0 ≤ obj s1; rw [hs0_obj]; exact hsMin_le hs1_mem)
    have hmul_zero : ∀ i j, l i j * s0 i j = 0 := fun i j ↦ by
      by_cases hij : j ∈ stencil i
      · have hrow := (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦
          Finset.sum_nonneg fun b _ ↦ sub_nonneg.mpr (hs1_le a b)).mp hdiff_zero i
          (Finset.mem_univ i)
        have hent := (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦
          sub_nonneg.mpr (hs1_le i b)).mp hrow j hij
        simp only [s1] at hent; linarith
      · simp [s0, hij]
    refine ⟨funext fun i ↦ ?_, funext fun i ↦ funext fun j ↦ ?_⟩
    · rw [limitedUpdate_apply, Finset.sum_eq_zero fun j _ ↦ by
        simp only [AStar, smul_smul, hmul_zero i j, zero_smul], smul_zero, add_zero]
    · rw [iterNextFlux_apply]; simp only [AStar, smul_smul]; congr 1; linarith [hmul_zero i j]

/-- Unconditional fixed-point existence on closed convex `D` for the canonical maximal-step
limiter `maximalLimitCoeff` paired with `safeSymmetricCoeff`. -/
theorem exists_fixedPoint_maximalLimitCoeff_of_isClosed_convex
    [Finite ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : Set E} (hD_closed : IsClosed D) (hD_conv : Convex ℝ D)
    {mass : ι → ℝ} {dt : ℝ} {stencil : ι → Finset ι} {uLO uHO : ι → E} {A0 : ι → ι → E}
    (hdecomp : IsAntidiffusiveDecomp mass dt stencil uLO uHO A0)
    (hm : ∀ i : ι, mass i ≠ 0) (hdt : dt ≠ 0) (hne : ∀ i : ι, (stencil i).Nonempty)
    (hstencil : ∀ i j : ι, j ∈ stencil i ↔ i ∈ stencil j) (huLO : ∀ i : ι, uLO i ∈ D) :
    ∃ (uStar : ι → E) (AStar : ι → ι → E),
      (∀ i : ι, uStar i ∈ D) ∧ IsAntidiffusiveDecomp mass dt stencil uStar uHO AStar ∧
      IsLimiterFixedPoint mass dt stencil
        (safeSymmetricCoeff stencil
          (fun i j ↦ maximalLimitCoeff D (uStar i) ((dt / mass i) • AStar i j))) uStar AStar := by
  obtain ⟨uStar, AStar, huStar, hdecStar, hfix⟩ :=
    exists_fixedPoint_of_isClosed hD_closed hdecomp hm hdt hstencil huLO
  let kMax : ι → ι → ℝ := fun i j ↦ maximalLimitCoeff D (uStar i) ((dt / mass i) • AStar i j)
  refine ⟨uStar, AStar, huStar, hdecStar, hfix (safeSymmetricCoeff stencil kMax)
    (fun i _ ↦ safeSymmetricCoeff_mem_Icc (hne i) fun m _ ↦
      (maximalLimitCoeff_mem_Icc (uStar i) _ (huStar i)).2)
    (safeSymmetricCoeff_symm stencil kMax) fun i ↦
    limitedUpdate_safeSymmetricCoeff_mem_domain hD_conv (hne i) (huStar i) fun j _ ↦ ?_⟩
  rw [tentativeContribution_apply]
  exact add_maximalLimitCoeff_smul_mem_of_isClosed hD_closed (huStar i)

/-- Bounded invariant subset of `ι → E` obtained by intersecting the invariant domain `D` at each
DOF with the closed ball around `uHO i` of radius `(dt / mass i) * ∑ j ∈ stencil i, ‖A0 i j‖`. -/
def limiterInvariantSet [NormedAddCommGroup E]
    (D : Set E) (mass : ι → ℝ) (dt : ℝ) (stencil : ι → Finset ι)
    (uHO : ι → E) (A0 : ι → ι → E) : Set (ι → E) :=
  { u | ∀ i : ι, u i ∈ D ∧ ‖uHO i - u i‖ ≤ (dt / mass i) * ∑ j ∈ stencil i, ‖A0 i j‖ }

/-- Definitional unfolding of `limiterInvariantSet`. -/
lemma limiterInvariantSet_def [NormedAddCommGroup E]
    (D : Set E) (mass : ι → ℝ) (dt : ℝ) (stencil : ι → Finset ι)
    (uHO : ι → E) (A0 : ι → ι → E) :
    limiterInvariantSet D mass dt stencil uHO A0 =
      { u | ∀ i : ι, u i ∈ D ∧
        ‖uHO i - u i‖ ≤ (dt / mass i) * ∑ j ∈ stencil i, ‖A0 i j‖ } := rfl

/-- Membership characterization of `limiterInvariantSet`. -/
@[simp, grind =]
lemma mem_limiterInvariantSet_iff [NormedAddCommGroup E]
    {D : Set E} {mass : ι → ℝ} {dt : ℝ} {stencil : ι → Finset ι}
    {uHO : ι → E} {A0 : ι → ι → E} {u : ι → E} :
    u ∈ limiterInvariantSet D mass dt stencil uHO A0 ↔
      ∀ i : ι, u i ∈ D ∧ ‖uHO i - u i‖ ≤ (dt / mass i) * ∑ j ∈ stencil i, ‖A0 i j‖ := Iff.rfl

/-- Fixed-point existence via Brouwer's fixed-point theorem
(`TauCeti.brouwerFixedPoint_compactConvex`) for any continuous self-map `T` of the bounded
closed convex invariant set `limiterInvariantSet` in finite dimension. -/
theorem exists_fixedPoint_brouwer [Finite ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {D : Set E} (hD_closed : IsClosed D) (hD_conv : Convex ℝ D)
    {mass : ι → ℝ} {dt : ℝ} {stencil : ι → Finset ι} {uLO uHO : ι → E} {A0 : ι → ι → E}
    (hdecomp : IsAntidiffusiveDecomp mass dt stencil uLO uHO A0)
    (hm : ∀ i : ι, 0 < mass i) (hdt : 0 < dt) (huLO : ∀ i : ι, uLO i ∈ D)
    {T : (ι → E) → (ι → E)}
    (hT_cont : ContinuousOn T (limiterInvariantSet D mass dt stencil uHO A0))
    (hT_maps : Set.MapsTo T (limiterInvariantSet D mass dt stencil uHO A0)
      (limiterInvariantSet D mass dt stencil uHO A0)) :
    ∃ u ∈ limiterInvariantSet D mass dt stencil uHO A0, Function.IsFixedPt T u := by
  have : Fintype ι := Fintype.ofFinite ι
  set C := limiterInvariantSet D mass dt stencil uHO A0
  have hC_eq : C = Set.pi Set.univ fun i : ι ↦
      D ∩ Metric.closedBall (uHO i) ((dt / mass i) * ∑ j ∈ stencil i, ‖A0 i j‖) := by
    ext u; simp only [C, mem_limiterInvariantSet_iff, Set.mem_univ_pi, Set.mem_inter_iff,
      Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]
  have hC_compact : IsCompact C :=
    hC_eq ▸ isCompact_univ_pi fun i ↦ (isCompact_closedBall _ _).inter_left hD_closed
  have hC_conv : Convex ℝ C :=
    hC_eq ▸ convex_pi fun i _ ↦ hD_conv.inter (convex_closedBall _ _)
  have huLO_mem : uLO ∈ C := fun i ↦ ⟨huLO i, by
    simpa using norm_ho_sub_iterSol_le (lSel := fun _ _ _ _ _ ↦ (0 : ℝ)) hdecomp hm hdt
      (fun _ _ _ ↦ ⟨le_rfl, zero_le_one⟩) 0 i⟩
  let f : C(C, C) := ⟨hT_maps.restrict T C C, hT_cont.mapsToRestrict hT_maps⟩
  obtain ⟨u, hu⟩ := TauCeti.brouwerFixedPoint_compactConvex hC_compact hC_conv ⟨uLO, huLO_mem⟩ f
  exact ⟨u.1, u.2, congrArg Subtype.val hu⟩

end FixedPointTheory

section HighOrderRecovery

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Translating a convex set inward by closed balls of radius `r` preserves convexity. -/
theorem convex_closedBall_subset_domain {D : Set E} (hD : Convex ℝ D) (r : ℝ) :
    Convex ℝ {x : E | Metric.closedBall x r ⊆ D} := by
  intro x hx y hy a b ha hb hab z hz
  set v := z - (a • x + b • y)
  have hv : ‖v‖ ≤ r := by rwa [Metric.mem_closedBall, dist_eq_norm] at hz
  have hcomb : a • (x + v) + b • (y + v) = z := by
    rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hab, one_smul]; simp [v]
  exact hcomb ▸ hD (hx (by simpa [Metric.mem_closedBall, dist_eq_norm] using hv))
    (hy (by simpa [Metric.mem_closedBall, dist_eq_norm] using hv)) ha hb hab

/-- Translating a convex set inward by open balls of radius `r` preserves convexity. -/
theorem convex_ball_subset_domain {D : Set E} (hD : Convex ℝ D) (r : ℝ) :
    Convex ℝ {x : E | Metric.ball x r ⊆ D} := by
  intro x hx y hy a b ha hb hab z hz
  set v := z - (a • x + b • y)
  have hv : ‖v‖ < r := by rwa [Metric.mem_ball, dist_eq_norm] at hz
  have hcomb : a • (x + v) + b • (y + v) = z := by
    rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hab, one_smul]; simp [v]
  exact hcomb ▸ hD (hx (by simpa [Metric.mem_ball, dist_eq_norm] using hv))
    (hy (by simpa [Metric.mem_ball, dist_eq_norm] using hv)) ha hb hab

/-- Inductive preservation of `r`-ball containment in a convex domain `D` across all iterations
of the `safeCoeffSel` limiter. -/
theorem iterSol_ball_subset {D : Set E} (hD : Convex ℝ D) (r : ℝ)
    {mass : ι → ℝ} {dt : ℝ} {stencil : ι → Finset ι} {uLO : ι → E} {A0 : ι → ι → E}
    {kSel : ℕ → (ι → E) → (ι → ι → E) → ι → ι → ℝ}
    (hne : ∀ i : ι, (stencil i).Nonempty) (huLO : ∀ i : ι, Metric.ball (uLO i) r ⊆ D)
    (htent : ∀ k i, ∀ j ∈ stencil i,
      Metric.ball (tentativeContribution mass dt
        (iterSol mass dt stencil uLO A0 (safeCoeffSel stencil kSel) k)
        (iterFlux mass dt stencil uLO A0 (safeCoeffSel stencil kSel) k)
        (kSel k (iterSol mass dt stencil uLO A0 (safeCoeffSel stencil kSel) k)
          (iterFlux mass dt stencil uLO A0 (safeCoeffSel stencil kSel) k)) i j) r ⊆ D) :
    ∀ k i, Metric.ball (iterSol mass dt stencil uLO A0 (safeCoeffSel stencil kSel) k i) r ⊆ D :=
  iterSol_mem_domain (convex_ball_subset_domain hD r) hne huLO htent

/-- Characterization of half-radius open balls inside `(0, ∞)`: `ball x (1/2) ⊆ (0, ∞)` iff
`1/2 ≤ x`. -/
private lemma ball_half_subset_Ioi_zero_iff (x : ℝ) :
    Metric.ball x (1 / 2) ⊆ Set.Ioi (0 : ℝ) ↔ (1 / 2 : ℝ) ≤ x := by
  refine ⟨fun h ↦ by_contra fun hlt ↦ ?_, fun hx y hy ↦ ?_⟩
  · push Not at hlt
    by_cases hx : x ≤ 0
    · exact absurd (h (Metric.mem_ball_self (by norm_num))) (by simp; linarith)
    · push Not at hx
      have h0 : (0 : ℝ) ∈ Metric.ball x (1 / 2) := by
        rw [Metric.mem_ball, Real.dist_eq, zero_sub, abs_neg, abs_of_pos hx]; exact hlt
      exact lt_irrefl (0 : ℝ) (h h0)
  · rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hy; change (0 : ℝ) < y; linarith

/-- Exhaustive case split on `Fin 2`. -/
private lemma fin_two_cases (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> simp

/-- Two-cell literal counterexample to HO recovery under `ε`-ball admissibility alone: on
`D = (0, ∞)`, `ε = 1/2`, `uLO = ![1, 1]`, `uHO = ![1/5, 9/5] ∈ D`, `A0 = !![0, -4/5; 4/5, 0]`,
every admissible selector keeps `u^{(k)} 0 ≥ 1/2` for all `k` and thus cannot converge to
`uHO 0 = 1/5`. -/
theorem counterexample_prop22_twoCell_not_tendsto :
    let D : Set ℝ := Set.Ioi (0 : ℝ)
    let mass : Fin 2 → ℝ := fun _ ↦ 1
    let dt : ℝ := 1
    let uLO : Fin 2 → ℝ := ![1, 1]
    let uHO : Fin 2 → ℝ := ![1 / 5, 9 / 5]
    let A0 : Fin 2 → Fin 2 → ℝ := !![0, -4 / 5; 4 / 5, 0]
    Convex ℝ D ∧ (∀ i, uHO i ∈ D) ∧
      IsAntidiffusiveDecomp mass dt twoCellStencil uLO uHO A0 ∧
      (∀ i, Metric.ball (uLO i) (1 / 2) ⊆ D) ∧
      (∀ kSel : ℕ → (Fin 2 → ℝ) → (Fin 2 → Fin 2 → ℝ) → Fin 2 → Fin 2 → ℝ,
        (∀ k i, ∀ j ∈ twoCellStencil i,
          Metric.ball (tentativeContribution mass dt
            (iterSol mass dt twoCellStencil uLO A0 (safeCoeffSel twoCellStencil kSel) k)
            (iterFlux mass dt twoCellStencil uLO A0 (safeCoeffSel twoCellStencil kSel) k)
            (kSel k (iterSol mass dt twoCellStencil uLO A0 (safeCoeffSel twoCellStencil kSel) k)
              (iterFlux mass dt twoCellStencil uLO A0 (safeCoeffSel twoCellStencil kSel) k))
            i j) (1 / 2) ⊆ D) →
        (∀ k, (1 / 2 : ℝ) ≤
          iterSol mass dt twoCellStencil uLO A0 (safeCoeffSel twoCellStencil kSel) k 0) ∧
        ¬ Filter.Tendsto
            (fun k ↦ iterSol mass dt twoCellStencil uLO A0 (safeCoeffSel twoCellStencil kSel) k 0)
            Filter.atTop (nhds (uHO 0))) := by
  intro D mass dt uLO uHO A0
  have hLO_ball : ∀ i, Metric.ball (uLO i) (1 / 2) ⊆ D := fun i ↦ by
    rw [ball_half_subset_Ioi_zero_iff]; fin_cases i <;> norm_num [uLO]
  refine ⟨convex_Ioi 0, fun i ↦ by fin_cases i <;> norm_num [D, uHO],
    ⟨fun i ↦ by fin_cases i <;> norm_num [mass, dt, twoCellStencil, uLO, uHO, A0],
     fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [A0]⟩, hLO_ball, fun kSel htent ↦ ?_⟩
  have hball := iterSol_ball_subset (convex_Ioi (0 : ℝ)) (1 / 2)
    twoCellStencil_nonempty hLO_ball htent
  have hge : ∀ k, (1 / 2 : ℝ) ≤
      iterSol mass dt twoCellStencil uLO A0 (safeCoeffSel twoCellStencil kSel) k 0 :=
    fun k ↦ (ball_half_subset_Ioi_zero_iff _).mp (hball k 0)
  exact ⟨hge, fun htend ↦ by have hlim := ge_of_tendsto' htend hge; norm_num [uHO] at hlim⟩

/-- Exact stalling trajectory for the maximal `ε`-ball-admissible selector on the two-cell
counterexample `uLO = ![1, 1]`, `uHO = ![1/5, 9/5]`: after one step `u^{(1)} = ![1/2, 3/2]`,
and `u^{(k)} = ![1/2, 3/2]` for all `k ≥ 1`. -/
theorem counterexample_prop22_twoCell_stalls :
    let D : Set ℝ := Set.Ioi (0 : ℝ)
    let Dhalf : Set ℝ := {x : ℝ | Metric.ball x (1 / 2) ⊆ D}
    let mass : Fin 2 → ℝ := fun _ ↦ 1
    let dt : ℝ := 1
    let uLO : Fin 2 → ℝ := ![1, 1]
    let uHO : Fin 2 → ℝ := ![1 / 5, 9 / 5]
    let A0 : Fin 2 → Fin 2 → ℝ := !![0, -4 / 5; 4 / 5, 0]
    let kSel : ℕ → (Fin 2 → ℝ) → (Fin 2 → Fin 2 → ℝ) → Fin 2 → Fin 2 → ℝ :=
      fun _ u A i j ↦ maximalLimitCoeff Dhalf (u i) ((dt / mass i) • A i j)
    let lSel := safeCoeffSel twoCellStencil kSel
    (∀ k i, ∀ j ∈ twoCellStencil i,
      Metric.ball (tentativeContribution mass dt
        (iterSol mass dt twoCellStencil uLO A0 lSel k)
        (iterFlux mass dt twoCellStencil uLO A0 lSel k)
        (kSel k (iterSol mass dt twoCellStencil uLO A0 lSel k)
          (iterFlux mass dt twoCellStencil uLO A0 lSel k)) i j) (1 / 2) ⊆ D) ∧
    (∀ k ≥ 1, iterSol mass dt twoCellStencil uLO A0 lSel k = ![(1 / 2 : ℝ), 3 / 2]) ∧
    ¬ Filter.Tendsto (fun k ↦ iterSol mass dt twoCellStencil uLO A0 lSel k 0)
        Filter.atTop (nhds (uHO 0)) := by
  intro D Dhalf mass dt uLO uHO A0 kSel lSel
  have hDhalf_eq : Dhalf = Set.Ici (1 / 2 : ℝ) := Set.ext ball_half_subset_Ioi_zero_iff
  have hDhalf_closed : IsClosed Dhalf := hDhalf_eq ▸ isClosed_Ici
  have hk0_01 : maximalLimitCoeff Dhalf 1 (-4 / 5 : ℝ) = 5 / 8 := by
    rw [maximalLimitCoeff_def, hDhalf_eq]
    have hset : {k ∈ Set.Icc (0 : ℝ) 1 | (1 : ℝ) + k • (-4 / 5 : ℝ) ∈ Set.Ici (1 / 2 : ℝ)} =
        Set.Icc (0 : ℝ) (5 / 8) := Set.ext fun k ↦ by
      simp only [Set.mem_ofPred_eq, Set.mem_Icc, Set.mem_Ici, smul_eq_mul]
      exact ⟨fun ⟨⟨h0, _⟩, _⟩ ↦ ⟨h0, by linarith⟩, fun ⟨h0, _⟩ ↦ ⟨⟨h0, by linarith⟩, by linarith⟩⟩
    rw [hset, csSup_Icc (by norm_num)]
  have hk0_10 : maximalLimitCoeff Dhalf 1 (4 / 5 : ℝ) = 1 :=
    maximalLimitCoeff_eq_one_of_mem 1 (4 / 5 : ℝ) (by rw [hDhalf_eq]; norm_num)
  have hl0_01 : iterCoeff mass dt twoCellStencil uLO A0 lSel 0 0 1 = 5 / 8 := by
    rw [iterCoeff_def]; dsimp only [lSel]
    rw [safeCoeffSel_apply, safeSymmetricCoeff_def, harmonicProd_def, harmonicProd_def]
    simp only [iterSol_zero, iterFlux_zero, twoCellStencil_zero, twoCellStencil_one,
      Finset.mem_singleton, forall_eq, Finset.sum_singleton, kSel, mass, dt, div_one, one_smul]
    change min (if 0 < maximalLimitCoeff Dhalf 1 (-4 / 5 : ℝ) then
        (maximalLimitCoeff Dhalf 1 (-4 / 5 : ℝ))⁻¹⁻¹ else 0)
      (if 0 < maximalLimitCoeff Dhalf 1 (4 / 5 : ℝ) then
        (maximalLimitCoeff Dhalf 1 (4 / 5 : ℝ))⁻¹⁻¹ else 0) = 5 / 8
    rw [hk0_01, hk0_10]; norm_num
  have hl0_10 : iterCoeff mass dt twoCellStencil uLO A0 lSel 0 1 0 = 5 / 8 := by
    rw [iterCoeff_def]; dsimp only [lSel]; rw [safeCoeffSel_symm]; exact hl0_01
  have hstep1 : iterSol mass dt twoCellStencil uLO A0 lSel 1 = ![(1 / 2 : ℝ), 3 / 2] ∧
      iterFlux mass dt twoCellStencil uLO A0 lSel 1 = !![(0 : ℝ), -3 / 10; 3 / 10, 0] := by
    refine ⟨funext fun i ↦ ?_, funext fun i ↦ funext fun j ↦ ?_⟩
    · rw [iterSol_succ, limitedUpdate_apply, iterSol_zero, iterFlux_zero]
      rcases fin_two_cases i with rfl | rfl <;>
        (simp only [twoCellStencil_zero, twoCellStencil_one, Finset.sum_singleton, mass, dt,
          div_one, smul_eq_mul, hl0_01, hl0_10, uLO, A0]; norm_num)
    · rw [iterFlux_succ, iterNextFlux_apply, iterFlux_zero]
      rcases fin_two_cases i with rfl | rfl <;> rcases fin_two_cases j with rfl | rfl <;>
        (simp only [smul_eq_mul, hl0_01, hl0_10, A0]; norm_num)
  have hk_stall : maximalLimitCoeff Dhalf (1 / 2 : ℝ) (-3 / 10 : ℝ) = 0 := by
    rw [maximalLimitCoeff_def, hDhalf_eq]
    have hset : {k ∈ Set.Icc (0 : ℝ) 1 |
        (1 / 2 : ℝ) + k • (-3 / 10 : ℝ) ∈ Set.Ici (1 / 2 : ℝ)} = {0} := Set.ext fun k ↦ by
      simp only [Set.mem_ofPred_eq, Set.mem_Icc, Set.mem_Ici, Set.mem_singleton_iff, smul_eq_mul]
      exact ⟨fun h ↦ by linarith, fun h ↦ by subst h; norm_num⟩
    rw [hset, csSup_singleton]
  have hstall : ∀ k ≥ 1, iterSol mass dt twoCellStencil uLO A0 lSel k = ![(1 / 2 : ℝ), 3 / 2] ∧
      iterFlux mass dt twoCellStencil uLO A0 lSel k = !![(0 : ℝ), -3 / 10; 3 / 10, 0] := by
    intro k hk; induction k with
    | zero => omega
    | succ m ih =>
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · exact hstep1
      · obtain ⟨hu_m, hA_m⟩ := ih hm
        have hhp0 : harmonicProd twoCellStencil
            (kSel m (iterSol mass dt twoCellStencil uLO A0 lSel m)
              (iterFlux mass dt twoCellStencil uLO A0 lSel m)) 0 = 0 := by
          rw [harmonicProd_def]; split_ifs with h
          · have h1 := h 1 (by simp)
            simp only [kSel, hu_m, hA_m, mass, dt, div_one, one_smul] at h1
            change 0 < maximalLimitCoeff Dhalf (1 / 2 : ℝ) (-3 / 10 : ℝ) at h1
            rw [hk_stall] at h1; exact (lt_irrefl 0 h1).elim
          · rfl
        have hl_01 : iterCoeff mass dt twoCellStencil uLO A0 lSel m 0 1 = 0 := by
          rw [iterCoeff_def]; dsimp only [lSel]
          rw [safeCoeffSel_apply, safeSymmetricCoeff_def, hhp0]
          exact min_eq_left (harmonicProd_nonneg _ _ _)
        have hl_10 : iterCoeff mass dt twoCellStencil uLO A0 lSel m 1 0 = 0 := by
          rw [iterCoeff_def]; dsimp only [lSel]; rw [safeCoeffSel_symm]; exact hl_01
        refine ⟨funext fun i ↦ ?_, funext fun i ↦ funext fun j ↦ ?_⟩
        · rw [iterSol_succ, limitedUpdate_apply]
          rcases fin_two_cases i with rfl | rfl <;>
            simp [twoCellStencil_zero, twoCellStencil_one, hl_01, hl_10, hu_m]
        · rw [iterFlux_succ, iterNextFlux_apply]
          rcases fin_two_cases i with rfl | rfl <;> rcases fin_two_cases j with rfl | rfl <;>
            simp [hl_01, hl_10, hA_m]
  have hmem_Dhalf : ∀ k i, iterSol mass dt twoCellStencil uLO A0 lSel k i ∈ Dhalf := fun k i ↦ by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [iterSol_zero, hDhalf_eq]; fin_cases i <;> norm_num [uLO]
    · rw [(hstall k hk).1, hDhalf_eq]; fin_cases i <;> norm_num
  refine ⟨fun k i j _ ↦ ?_, fun k hk ↦ (hstall k hk).1, fun htend ↦ ?_⟩
  · rw [tentativeContribution_apply]
    exact add_maximalLimitCoeff_smul_mem_of_isClosed hDhalf_closed (hmem_Dhalf k i)
  · have hlim : (1 / 2 : ℝ) ≤ uHO 0 :=
      ge_of_tendsto' htend fun k ↦ by have h := hmem_Dhalf k 0; rwa [hDhalf_eq] at h
    norm_num [uHO] at hlim

/-- Elementary lower bound on the finite product `∏_{m < k} (1 - 1 / 2^(m+2))`. -/
private lemma half_add_inv_pow_le_prod (k : ℕ) :
    (1 / 2 : ℝ) + 1 / (2 : ℝ) ^ (k + 1) ≤
      ∏ m ∈ Finset.range k, (1 - 1 / (2 : ℝ) ^ (m + 2)) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [Finset.prod_range_succ]
    have hfac : (0 : ℝ) ≤ 1 - 1 / (2 : ℝ) ^ (k + 2) :=
      sub_nonneg.mpr (div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity))
    have hmul := mul_le_mul_of_nonneg_right ih hfac
    have hinv_le : 1 / (2 : ℝ) ^ (2 * k + 3) ≤ 1 / (2 : ℝ) ^ (k + 3) :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
    have halg : ((1 / 2 : ℝ) + 1 / (2 : ℝ) ^ (k + 1)) * (1 - 1 / (2 : ℝ) ^ (k + 2)) -
        ((1 / 2 : ℝ) + 1 / (2 : ℝ) ^ (k + 2)) =
        1 / (2 : ℝ) ^ (k + 3) - 1 / (2 : ℝ) ^ (2 * k + 3) := by
      have hne : (2 : ℝ) ^ (k + 1) ≠ 0 := by positivity
      have h1 : (2 : ℝ) ^ (k + 2) = 2 * (2 : ℝ) ^ (k + 1) := by ring
      have h2 : (2 : ℝ) ^ (k + 3) = 4 * (2 : ℝ) ^ (k + 1) := by ring
      have h3 : (2 : ℝ) ^ (2 * k + 3) = 2 * ((2 : ℝ) ^ (k + 1)) ^ 2 := by ring
      rw [h1, h2, h3]; field_simp [hne]; ring
    linarith

/-- Non-uniform decay counterexample illustrating the proof gap in HO recovery: even when
`closedBall (uHO i) (1/2) ⊆ (0, ∞)` and every step chooses a strictly positive admissible
`k^{(m)} = 1 / 2^(m+2) > 0`, the infinite product stays bounded below by `1/2` and `u^{(k)}`
fails to converge to `uHO`. -/
theorem counterexample_prop22_nonuniform_decay :
    let D : Set ℝ := Set.Ioi (0 : ℝ)
    let mass : Fin 2 → ℝ := fun _ ↦ 1
    let dt : ℝ := 1
    let uLO : Fin 2 → ℝ := ![1, 1]
    let uHO : Fin 2 → ℝ := ![3 / 4, 5 / 4]
    let A0 : Fin 2 → Fin 2 → ℝ := !![0, -1 / 4; 1 / 4, 0]
    let kSel : ℕ → (Fin 2 → ℝ) → (Fin 2 → Fin 2 → ℝ) → Fin 2 → Fin 2 → ℝ :=
      fun m _ _ _ _ ↦ 1 / (2 : ℝ) ^ (m + 2)
    let lSel := safeCoeffSel twoCellStencil kSel
    (∀ i, Metric.closedBall (uHO i) (1 / 2) ⊆ D) ∧
    (∀ i, Metric.ball (uLO i) (1 / 2) ⊆ D) ∧
    IsAntidiffusiveDecomp mass dt twoCellStencil uLO uHO A0 ∧
    (∀ m u A i j, 0 < kSel m u A i j ∧ kSel m u A i j ≤ 1) ∧
    (∀ m i, ∀ j ∈ twoCellStencil i,
      Metric.ball (tentativeContribution mass dt
        (iterSol mass dt twoCellStencil uLO A0 lSel m)
        (iterFlux mass dt twoCellStencil uLO A0 lSel m)
        (kSel m (iterSol mass dt twoCellStencil uLO A0 lSel m)
          (iterFlux mass dt twoCellStencil uLO A0 lSel m)) i j) (1 / 2) ⊆ D) ∧
    (∀ k, (7 / 8 : ℝ) ≤ iterSol mass dt twoCellStencil uLO A0 lSel k 0) ∧
    ¬ Filter.Tendsto (fun k ↦ iterSol mass dt twoCellStencil uLO A0 lSel k 0)
        Filter.atTop (nhds (uHO 0)) := by
  intro D mass dt uLO uHO A0 kSel lSel
  have hdecomp : IsAntidiffusiveDecomp mass dt twoCellStencil uLO uHO A0 :=
    ⟨fun i ↦ by fin_cases i <;> norm_num [mass, dt, twoCellStencil, uLO, uHO, A0],
     fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [A0]⟩
  have hk_bounds : ∀ m u A i j, 0 < kSel m u A i j ∧ kSel m u A i j ≤ 1 := fun m _ _ _ _ ↦
    ⟨by positivity, div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity)⟩
  have hl_eq : ∀ m i j, iterCoeff mass dt twoCellStencil uLO A0 lSel m i j =
      1 / (2 : ℝ) ^ (m + 2) := fun m i j ↦ by
    rw [iterCoeff_def]; dsimp only [lSel]; rw [safeCoeffSel_apply, safeSymmetricCoeff_def]
    have hhp : ∀ a : Fin 2, harmonicProd twoCellStencil
        (kSel m (iterSol mass dt twoCellStencil uLO A0 lSel m)
          (iterFlux mass dt twoCellStencil uLO A0 lSel m)) a = 1 / (2 : ℝ) ^ (m + 2) := fun a ↦ by
      rw [harmonicProd_def]; split_ifs with h
      · rcases fin_two_cases a with rfl | rfl <;> simp [twoCellStencil, kSel]
      · exact (h fun _ _ ↦ by dsimp only [kSel]; positivity).elim
    rw [hhp i, hhp j, min_self]
  let p : ℕ → ℝ := fun k ↦ ∏ m ∈ Finset.range k, (1 - 1 / (2 : ℝ) ^ (m + 2))
  have hp_ge : ∀ k, (1 / 2 : ℝ) ≤ p k := fun k ↦ by
    have : (0 : ℝ) < 1 / (2 : ℝ) ^ (k + 1) := by positivity
    linarith [half_add_inv_pow_le_prod k]
  have hp_le : ∀ k, p k ≤ 1 := fun k ↦ by
    simpa [p, kSel] using prod_one_sub_le_pow (q := 0) (by norm_num)
      (fun m ↦ ⟨(hk_bounds m uLO A0 0 1).1.le, (hk_bounds m uLO A0 0 1).2⟩) k
  have hA01 : ∀ k, iterFlux mass dt twoCellStencil uLO A0 lSel k 0 1 = -(p k / 4) := fun k ↦ by
    rw [iterFlux_eq_prod_smul]; simp_rw [hl_eq]; change p k * (-1 / 4 : ℝ) = -(p k / 4); ring
  have hA10 : ∀ k, iterFlux mass dt twoCellStencil uLO A0 lSel k 1 0 = p k / 4 := fun k ↦ by
    rw [iterFlux_eq_prod_smul]; simp_rw [hl_eq]; change p k * (1 / 4 : ℝ) = p k / 4; ring
  have hu0 : ∀ k, iterSol mass dt twoCellStencil uLO A0 lSel k 0 = 3 / 4 + p k / 4 := fun k ↦ by
    have hres := ho_sub_iterSol_eq_sum_iterFlux lSel hdecomp (fun _ ↦ one_ne_zero) one_ne_zero k 0
    simp only [mass, dt, div_one, one_smul, twoCellStencil_zero, Finset.sum_singleton, hA01,
      uHO, Matrix.cons_val_zero] at hres; linarith
  have hu1 : ∀ k, iterSol mass dt twoCellStencil uLO A0 lSel k 1 = 5 / 4 - p k / 4 := fun k ↦ by
    have hres := ho_sub_iterSol_eq_sum_iterFlux lSel hdecomp (fun _ ↦ one_ne_zero) one_ne_zero k 1
    simp only [mass, dt, div_one, one_smul, twoCellStencil_one, Finset.sum_singleton, hA10,
      uHO, Matrix.cons_val_one, Matrix.cons_val_zero] at hres; linarith
  have hge78 : ∀ k, (7 / 8 : ℝ) ≤ iterSol mass dt twoCellStencil uLO A0 lSel k 0 := fun k ↦ by
    rw [hu0 k]; linarith [hp_ge k]
  refine ⟨fun i x hx ↦ ?_, fun i ↦ by rw [ball_half_subset_Ioi_zero_iff]; fin_cases i <;>
      norm_num [uLO], hdecomp, hk_bounds, fun m i j hj ↦ ?_, hge78, fun htend ↦ ?_⟩
  · rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at hx
    rcases fin_two_cases i with rfl | rfl <;> (change (0 : ℝ) < x; norm_num [uHO] at hx; linarith)
  · rw [ball_half_subset_Ioi_zero_iff, tentativeContribution_apply]
    have hp0 := hp_ge m; have hp1 := hp_le m
    have hk0 := (hk_bounds m uLO A0 i j).1; have hk1 := (hk_bounds m uLO A0 i j).2
    rcases fin_two_cases i with rfl | rfl
    · simp only [twoCellStencil_zero, Finset.mem_singleton] at hj; subst hj
      rw [hu0 m, hA01 m]; simp only [mass, dt, div_one, smul_eq_mul]; nlinarith
    · simp only [twoCellStencil_one, Finset.mem_singleton] at hj; subst hj
      rw [hu1 m, hA10 m]; simp only [mass, dt, div_one, smul_eq_mul]; nlinarith
  · have hlim := ge_of_tendsto' htend hge78; norm_num [uHO] at hlim

/-- Lower bound `k₀ / Nmax ≤ harmonicProd stencil k a` from `k₀ ≤ k a b` and `card ≤ Nmax`. -/
private lemma div_Nmax_le_harmonicProd {stencil : ι → Finset ι} {k : ι → ι → ℝ} {Nmax : ℕ}
    {k0 : ℝ} (hne : ∀ a : ι, (stencil a).Nonempty) (hcard : ∀ a : ι, (stencil a).card ≤ Nmax)
    (hk0_pos : 0 < k0) (hk : ∀ a, ∀ b ∈ stencil a, k0 ≤ k a b) (a : ι) :
    k0 / (Nmax : ℝ) ≤ harmonicProd stencil k a :=
  (div_le_div_of_nonneg_left hk0_pos.le (Nat.cast_pos.mpr (hne a).card_pos)
    (by exact_mod_cast hcard a)).trans (div_card_le_harmonicProd (hne a) hk0_pos (hk a))

/-- Repaired high-order recovery theorem under a uniform positive lower bound `0 < k₀ ≤ k^{(m)}`:
every limiting coefficient satisfies `k₀ / Nmax ≤ l^{(m)} ≤ 1`, residual fluxes decay
geometrically at rate `(1 - k₀ / Nmax)^k`, and `u^{(k)} i → uHO i` as the unique limit. -/
theorem tendsto_ho_of_uniform_lower_bound {mass : ι → ℝ} {dt : ℝ} {stencil : ι → Finset ι}
    {uLO uHO : ι → E} {A0 : ι → ι → E}
    {kSel : ℕ → (ι → E) → (ι → ι → E) → ι → ι → ℝ} {Nmax : ℕ} {k0 : ℝ}
    (hdecomp : IsAntidiffusiveDecomp mass dt stencil uLO uHO A0)
    (hm : ∀ i : ι, 0 < mass i) (hdt : 0 < dt)
    (hne : ∀ i : ι, (stencil i).Nonempty) (hN_pos : 0 < Nmax)
    (hcard : ∀ i : ι, (stencil i).card ≤ Nmax) (hk0_pos : 0 < k0) (hk0_le : k0 ≤ 1)
    (hk_bounds : ∀ m i, ∀ j ∈ stencil i,
      k0 ≤ kSel m (iterSol mass dt stencil uLO A0 (safeCoeffSel stencil kSel) m)
        (iterFlux mass dt stencil uLO A0 (safeCoeffSel stencil kSel) m) i j ∧
      kSel m (iterSol mass dt stencil uLO A0 (safeCoeffSel stencil kSel) m)
        (iterFlux mass dt stencil uLO A0 (safeCoeffSel stencil kSel) m) i j ≤ 1) :
    let lSel := safeCoeffSel stencil kSel
    (∀ m i j, k0 / (Nmax : ℝ) ≤ iterCoeff mass dt stencil uLO A0 lSel m i j ∧
      iterCoeff mass dt stencil uLO A0 lSel m i j ≤ 1) ∧
    (∀ k i j, ‖iterFlux mass dt stencil uLO A0 lSel k i j‖ ≤
      (1 - k0 / (Nmax : ℝ)) ^ k * ‖A0 i j‖) ∧
    (∀ k i, ‖uHO i - iterSol mass dt stencil uLO A0 lSel k i‖ ≤
      (1 - k0 / (Nmax : ℝ)) ^ k * ((dt / mass i) * ∑ j ∈ stencil i, ‖A0 i j‖)) ∧
    (∀ i, Filter.Tendsto (fun k ↦ iterSol mass dt stencil uLO A0 lSel k i)
      Filter.atTop (nhds (uHO i))) ∧
    (∀ i v, Filter.Tendsto (fun k ↦ iterSol mass dt stencil uLO A0 lSel k i)
      Filter.atTop (nhds v) → v = uHO i) := by
  intro lSel
  have hN_real_pos : (0 : ℝ) < Nmax := Nat.cast_pos.mpr hN_pos
  have hN_ge_one : (1 : ℝ) ≤ Nmax := by exact_mod_cast Nat.succ_le_of_lt hN_pos
  have hq0 : 0 ≤ 1 - k0 / (Nmax : ℝ) :=
    sub_nonneg.mpr ((div_le_one hN_real_pos).mpr (hk0_le.trans hN_ge_one))
  have hq1 : 1 - k0 / (Nmax : ℝ) < 1 := sub_lt_self 1 (div_pos hk0_pos hN_real_pos)
  have hl_bounds : ∀ m i j, k0 / (Nmax : ℝ) ≤ iterCoeff mass dt stencil uLO A0 lSel m i j ∧
      iterCoeff mass dt stencil uLO A0 lSel m i j ≤ 1 := fun m i j ↦ by
    have hhp := div_Nmax_le_harmonicProd hne hcard hk0_pos fun a b hb ↦ (hk_bounds m a b hb).1
    refine ⟨?_, ?_⟩
    · rw [iterCoeff_def]; dsimp only [lSel]; rw [safeCoeffSel_apply, safeSymmetricCoeff_def]
      exact le_min (hhp i) (hhp j)
    · rw [iterCoeff_def]; dsimp only [lSel]; rw [safeCoeffSel_apply]
      exact (safeSymmetricCoeff_mem_Icc (hne i) fun b hb ↦ (hk_bounds m i b hb).2).2
  have hsol : ∀ k i, ‖uHO i - iterSol mass dt stencil uLO A0 lSel k i‖ ≤
      (1 - k0 / (Nmax : ℝ)) ^ k * ((dt / mass i) * ∑ j ∈ stencil i, ‖A0 i j‖) :=
    fun k i ↦ norm_ho_sub_iterSol_le_geom hdecomp hm hdt hq0 (fun m j _ ↦ hl_bounds m i j) k
  have htend : ∀ i, Filter.Tendsto (fun k ↦ iterSol mass dt stencil uLO A0 lSel k i)
      Filter.atTop (nhds (uHO i)) := fun i ↦ tendsto_of_geom_bound hq0 hq1 (fun k ↦ hsol k i)
  exact ⟨hl_bounds, fun k i j ↦ norm_iterFlux_le_geom hq0 (fun m ↦ hl_bounds m i j) k,
    hsol, htend, fun i v hv ↦ tendsto_nhds_unique hv (htend i)⟩

/-- Repaired high-order recovery theorem under a uniform interior margin `δ > 0`: if every
iterate satisfies `Metric.closedBall (u^{(k)} i) (ε + δ) ⊆ D` and step fractions use
`maximalLimitCoeff` on `{x | Metric.closedBall x ε ⊆ D}`, then a uniform `k₀ > 0` holds via
`min_one_div_le_maximalLimitCoeff` and `u^{(k)} i → uHO i`. -/
theorem tendsto_ho_of_uniform_interior_margin [Finite ι] {D : Set E} {ε δ : ℝ} (hδ : 0 < δ)
    {mass : ι → ℝ} {dt : ℝ} {stencil : ι → Finset ι} {uLO uHO : ι → E} {A0 : ι → ι → E}
    {Nmax : ℕ} (hdecomp : IsAntidiffusiveDecomp mass dt stencil uLO uHO A0)
    (hm : ∀ i : ι, 0 < mass i) (hdt : 0 < dt)
    (hne : ∀ i : ι, (stencil i).Nonempty) (hN_pos : 0 < Nmax)
    (hcard : ∀ i : ι, (stencil i).card ≤ Nmax)
    (hmargin : ∀ k i, Metric.closedBall
      (iterSol mass dt stencil uLO A0
        (safeCoeffSel stencil fun _ u A i j ↦
          maximalLimitCoeff {x : E | Metric.closedBall x ε ⊆ D} (u i) ((dt / mass i) • A i j))
        k i) (ε + δ) ⊆ D) :
    let Dε : Set E := {x : E | Metric.closedBall x ε ⊆ D}
    let kSel : ℕ → (ι → E) → (ι → ι → E) → ι → ι → ℝ :=
      fun _ u A i j ↦ maximalLimitCoeff Dε (u i) ((dt / mass i) • A i j)
    ∀ i, Filter.Tendsto
      (fun k ↦ iterSol mass dt stencil uLO A0 (safeCoeffSel stencil kSel) k i)
      Filter.atTop (nhds (uHO i)) := by
  have : Fintype ι := Fintype.ofFinite ι
  intro Dε kSel; set lSel := safeCoeffSel stencil kSel
  have hball_Dε : ∀ k i, Metric.closedBall (iterSol mass dt stencil uLO A0 lSel k i) δ ⊆ Dε :=
    fun k i x hx y hy ↦ hmargin k i (by
      rw [Metric.mem_closedBall] at hx hy ⊢; exact (dist_triangle _ _ _).trans (add_le_add hy hx))
  have hu_mem : ∀ k i, iterSol mass dt stencil uLO A0 lSel k i ∈ Dε :=
    fun k i ↦ hball_Dε k i (Metric.mem_closedBall_self hδ.le)
  have hl_Icc : ∀ k i j, iterCoeff mass dt stencil uLO A0 lSel k i j ∈ Set.Icc (0 : ℝ) 1 := by
    intro k i j; rw [iterCoeff_def]; dsimp only [lSel]; rw [safeCoeffSel_apply]
    exact safeSymmetricCoeff_mem_Icc (hne i) fun m _ ↦
      (maximalLimitCoeff_mem_Icc _ _ (hu_mem k i)).2
  set M : ℝ := ∑ i : ι, ∑ j ∈ stencil i, ‖(dt / mass i) • A0 i j‖
  have hM_nonneg : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  set k0 : ℝ := min 1 (δ / (M + 1))
  have hk0_pos : 0 < k0 := lt_min zero_lt_one (div_pos hδ (by positivity))
  have hk_bounds : ∀ m i, ∀ j ∈ stencil i,
      k0 ≤ kSel m (iterSol mass dt stencil uLO A0 lSel m)
        (iterFlux mass dt stencil uLO A0 lSel m) i j ∧
      kSel m (iterSol mass dt stencil uLO A0 lSel m)
        (iterFlux mass dt stencil uLO A0 lSel m) i j ≤ 1 := fun m i j hj ↦ by
    refine ⟨?_, (maximalLimitCoeff_mem_Icc _ _ (hu_mem m i)).2⟩
    have hnorm_le : ‖(dt / mass i) • iterFlux mass dt stencil uLO A0 lSel m i j‖ ≤ M := by
      have h1 : ‖(dt / mass i) • iterFlux mass dt stencil uLO A0 lSel m i j‖ ≤
          ‖(dt / mass i) • A0 i j‖ := by
        rw [norm_smul, norm_smul]
        exact mul_le_mul_of_nonneg_left (norm_iterFlux_le hl_Icc m i j) (norm_nonneg _)
      exact h1.trans <| (Finset.single_le_sum (f := fun b ↦ ‖(dt / mass i) • A0 i b‖)
        (fun _ _ ↦ norm_nonneg _) hj).trans <| Finset.single_le_sum
        (f := fun a ↦ ∑ b ∈ stencil a, ‖(dt / mass a) • A0 a b‖)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i)
    have hdiv_le : δ / (M + 1) ≤
        δ / (‖(dt / mass i) • iterFlux mass dt stencil uLO A0 lSel m i j‖ + 1) :=
      div_le_div_of_nonneg_left hδ.le (by positivity) (by linarith)
    exact (min_le_min_left 1 hdiv_le).trans (min_one_div_le_maximalLimitCoeff hδ (hball_Dε m i))
  exact (tendsto_ho_of_uniform_lower_bound hdecomp hm hdt hne hN_pos hcard hk0_pos
    (min_le_left _ _) hk_bounds).2.2.2.1

end HighOrderRecovery

section MaximumSpeedAndAcceleration

variable {ι E : Type*}

/-- For unit tentative step fractions `k = 1` on a uniform-cardinality stencil `card = Nmax`,
`safeSymmetricCoeff` equals `1 / Nmax`. -/
theorem safeSymmetricCoeff_ones_of_uniform_card {stencil : ι → Finset ι} {Nmax : ℕ}
    (hcard : ∀ i : ι, (stencil i).card = Nmax) (i j : ι) :
    safeSymmetricCoeff stencil (fun _ _ ↦ (1 : ℝ)) i j = 1 / (Nmax : ℝ) := by
  have hhp : ∀ a : ι, harmonicProd stencil (fun _ _ ↦ (1 : ℝ)) a = 1 / (Nmax : ℝ) := fun a ↦ by
    rw [harmonicProd_def, ite_eq_left_iff.mpr fun h ↦ absurd (fun _ _ ↦ zero_lt_one) h]
    simp [hcard a, one_div]
  rw [safeSymmetricCoeff_def, hhp i, hhp j, min_self]

/-- Exact linear residual contraction when `k = 1` everywhere on a uniform stencil of size `Nmax`:
`uHO i - u^{(k+1)} i = (1 - 1 / Nmax) • (uHO i - u^{(k)} i)`. -/
theorem ho_sub_iterSol_succ_eq_of_uniform_unit [AddCommGroup E] [Module ℝ E]
    {mass : ι → ℝ} {dt : ℝ} {stencil : ι → Finset ι} {uLO uHO : ι → E} {A0 : ι → ι → E}
    {Nmax : ℕ} (hdecomp : IsAntidiffusiveDecomp mass dt stencil uLO uHO A0)
    (hm : ∀ i : ι, mass i ≠ 0) (hdt : dt ≠ 0)
    (hcard : ∀ i : ι, (stencil i).card = Nmax) (k : ℕ) (i : ι) :
    let lSel := safeCoeffSel stencil (fun _ _ _ _ _ ↦ (1 : ℝ))
    uHO i - iterSol mass dt stencil uLO A0 lSel (k + 1) i =
      (1 - 1 / (Nmax : ℝ)) • (uHO i - iterSol mass dt stencil uLO A0 lSel k i) := by
  intro lSel
  refine ho_sub_iterSol_succ_of_const_coeff lSel hdecomp hm hdt fun j _ ↦ ?_
  rw [iterCoeff_def]; dsimp only [lSel]; rw [safeCoeffSel_apply]
  exact safeSymmetricCoeff_ones_of_uniform_card hcard i j

/-- Maximum convergence speed corollary: under `k = 1` and uniform stencil size `Nmax ≥ 1`,
`‖uHO i - u^{(k+1)} i‖ = (1 - 1 / Nmax) * ‖uHO i - u^{(k)} i‖`. -/
theorem norm_ho_sub_iterSol_succ_eq_of_uniform_unit [NormedAddCommGroup E] [NormedSpace ℝ E]
    {mass : ι → ℝ} {dt : ℝ} {stencil : ι → Finset ι} {uLO uHO : ι → E} {A0 : ι → ι → E}
    {Nmax : ℕ} (hdecomp : IsAntidiffusiveDecomp mass dt stencil uLO uHO A0)
    (hm : ∀ i : ι, mass i ≠ 0) (hdt : dt ≠ 0)
    (hN_pos : 0 < Nmax) (hcard : ∀ i : ι, (stencil i).card = Nmax) (k : ℕ) (i : ι) :
    let lSel := safeCoeffSel stencil (fun _ _ _ _ _ ↦ (1 : ℝ))
    ‖uHO i - iterSol mass dt stencil uLO A0 lSel (k + 1) i‖ =
      (1 - 1 / (Nmax : ℝ)) * ‖uHO i - iterSol mass dt stencil uLO A0 lSel k i‖ := by
  intro lSel
  have hN_ge : (1 : ℝ) ≤ Nmax := by exact_mod_cast Nat.succ_le_of_lt hN_pos
  have hnonneg : 0 ≤ 1 - 1 / (Nmax : ℝ) :=
    sub_nonneg.mpr (div_le_one_of_le₀ hN_ge (by positivity))
  rw [ho_sub_iterSol_succ_eq_of_uniform_unit hdecomp hm hdt hcard k i, norm_smul,
    Real.norm_of_nonneg hnonneg]

/-- Exact geometric decay formula under `k = 1` and uniform stencil size `Nmax ≥ 1`:
`‖uHO i - u^{(k)} i‖ = (1 - 1 / Nmax) ^ k * ‖uHO i - uLO i‖`. -/
theorem norm_ho_sub_iterSol_eq_pow_of_uniform_unit [NormedAddCommGroup E] [NormedSpace ℝ E]
    {mass : ι → ℝ} {dt : ℝ} {stencil : ι → Finset ι} {uLO uHO : ι → E} {A0 : ι → ι → E}
    {Nmax : ℕ} (hdecomp : IsAntidiffusiveDecomp mass dt stencil uLO uHO A0)
    (hm : ∀ i : ι, mass i ≠ 0) (hdt : dt ≠ 0)
    (hN_pos : 0 < Nmax) (hcard : ∀ i : ι, (stencil i).card = Nmax) (k : ℕ) (i : ι) :
    let lSel := safeCoeffSel stencil (fun _ _ _ _ _ ↦ (1 : ℝ))
    ‖uHO i - iterSol mass dt stencil uLO A0 lSel k i‖ =
      (1 - 1 / (Nmax : ℝ)) ^ k * ‖uHO i - uLO i‖ := by
  intro lSel; induction k with
  | zero => simp
  | succ k ih =>
    rw [norm_ho_sub_iterSol_succ_eq_of_uniform_unit hdecomp hm hdt hN_pos hcard k i, ih,
      pow_succ', mul_assoc]

/-- Accelerated symmetric limiting-coefficient selector with acceleration factor `β`:
`l^{(k)}_{i,j} = β * min (α_{i,j} * k_{i,j}, α_{j,i} * k_{j,i})`. -/
noncomputable def accCoeffSel (β : ℝ) (stencil : ι → Finset ι)
    (kSel : ℕ → (ι → E) → (ι → ι → E) → ι → ι → ℝ) :
    ℕ → (ι → E) → (ι → ι → E) → ι → ι → ℝ :=
  fun k u A ↦ accSymmetricCoeff β (optimalAlpha stencil (kSel k u A)) (kSel k u A)

/-- Definitional unfolding of `accCoeffSel`. -/
lemma accCoeffSel_def (β : ℝ) (stencil : ι → Finset ι)
    (kSel : ℕ → (ι → E) → (ι → ι → E) → ι → ι → ℝ) :
    accCoeffSel β stencil kSel =
      fun k u A ↦ accSymmetricCoeff β (optimalAlpha stencil (kSel k u A)) (kSel k u A) := rfl

/-- Evaluation formula for `accCoeffSel`. -/
@[simp, grind =]
lemma accCoeffSel_apply (β : ℝ) (stencil : ι → Finset ι)
    (kSel : ℕ → (ι → E) → (ι → ι → E) → ι → ι → ℝ) (k : ℕ) (u : ι → E) (A : ι → ι → E)
    (i j : ι) :
    accCoeffSel β stencil kSel k u A i j =
      accSymmetricCoeff β (optimalAlpha stencil (kSel k u A)) (kSel k u A) i j := rfl

/-- `accCoeffSel` produces symmetric limiting coefficients at every step. -/
theorem accCoeffSel_symm (β : ℝ) (stencil : ι → Finset ι)
    (kSel : ℕ → (ι → E) → (ι → ι → E) → ι → ι → ℝ) (k : ℕ) (u : ι → E) (A : ι → ι → E)
    (i j : ι) :
    accCoeffSel β stencil kSel k u A i j = accCoeffSel β stencil kSel k u A j i :=
  accSymmetricCoeff_symm β _ _ i j

/-- Invariant domain preservation for every iterate of the accelerated `β ≥ 0` iterative limiter
when the `β`-scaled tentative contributions remain in the convex domain `D`. -/
theorem accIterSol_mem_domain [AddCommGroup E] [Module ℝ E]
    {D : Set E} (hD : Convex ℝ D) {β : ℝ} (hβ : 0 ≤ β)
    {mass : ι → ℝ} {dt : ℝ} {stencil : ι → Finset ι} {uLO : ι → E} {A0 : ι → ι → E}
    {kSel : ℕ → (ι → E) → (ι → ι → E) → ι → ι → ℝ}
    (hne : ∀ i : ι, (stencil i).Nonempty) (hstencil : ∀ i j : ι, j ∈ stencil i ↔ i ∈ stencil j)
    (huLO : ∀ i : ι, uLO i ∈ D)
    (hk_pos : ∀ m i, ∀ j ∈ stencil i,
      0 < kSel m (iterSol mass dt stencil uLO A0 (accCoeffSel β stencil kSel) m)
        (iterFlux mass dt stencil uLO A0 (accCoeffSel β stencil kSel) m) i j)
    (htent : ∀ m i, ∀ j ∈ stencil i,
      tentativeContribution mass dt
        (iterSol mass dt stencil uLO A0 (accCoeffSel β stencil kSel) m)
        (iterFlux mass dt stencil uLO A0 (accCoeffSel β stencil kSel) m)
        (fun a b ↦ β * kSel m
          (iterSol mass dt stencil uLO A0 (accCoeffSel β stencil kSel) m)
          (iterFlux mass dt stencil uLO A0 (accCoeffSel β stencil kSel) m) a b) i j ∈ D) :
    ∀ k i, iterSol mass dt stencil uLO A0 (accCoeffSel β stencil kSel) k i ∈ D := by
  intro k; induction k with
  | zero => exact huLO
  | succ k ih =>
    intro i; rw [iterSol_succ, iterCoeff_def, accCoeffSel_def]
    exact limitedUpdate_accSymmetricCoeff_mem_domain hD hβ (hne i) (ih i) (hk_pos k i)
      (fun j hj ↦ (hk_pos k j i ((hstencil i j).mp hj)).le)
      (fun j hj ↦ (optimalAlpha_pos (hne j) (hk_pos k j) ((hstencil i j).mp hj)).le) (htent k i)

/-- Global mass conservation across all iterations of the accelerated iterative limiter. -/
theorem sum_mass_smul_accIterSol_eq [Fintype ι] [AddCommGroup E] [Module ℝ E]
    (β : ℝ) {mass : ι → ℝ} {dt : ℝ} {stencil : ι → Finset ι} {uLO : ι → E} {A0 : ι → ι → E}
    {kSel : ℕ → (ι → E) → (ι → ι → E) → ι → ι → ℝ}
    (hm : ∀ i : ι, mass i ≠ 0) (hstencil : ∀ i j : ι, j ∈ stencil i ↔ i ∈ stencil j)
    (hA0 : ∀ i j : ι, A0 i j = -A0 j i) (k : ℕ) :
    ∑ i : ι, mass i • iterSol mass dt stencil uLO A0 (accCoeffSel β stencil kSel) k i =
      ∑ i : ι, mass i • uLO i :=
  sum_mass_smul_iterSol_eq hm hstencil hA0 (accCoeffSel_symm β stencil kSel) k

/-- For unit `k = 1` on a uniform stencil of cardinality `Nmax`, `accSymmetricCoeff` equals
`β / Nmax`. -/
theorem accSymmetricCoeff_ones_of_uniform_card (β : ℝ) {stencil : ι → Finset ι} {Nmax : ℕ}
    (hcard : ∀ i : ι, (stencil i).card = Nmax) (i j : ι) :
    accSymmetricCoeff β (optimalAlpha stencil (fun _ _ ↦ (1 : ℝ)))
      (fun _ _ ↦ (1 : ℝ)) i j = β / (Nmax : ℝ) := by
  rw [accSymmetricCoeff_apply, optimalAlpha_apply, optimalAlpha_apply]
  simp [hcard i, hcard j, div_eq_mul_inv]

/-- Exact linear residual update for the accelerated `β` iterative limiter when `k = 1` on a
uniform stencil of size `Nmax`: `uHO i - u^{(k+1)} i = (1 - β / Nmax) • (uHO i - u^{(k)} i)`. -/
theorem accIter_ho_sub_succ_eq [AddCommGroup E] [Module ℝ E]
    (β : ℝ) {mass : ι → ℝ} {dt : ℝ} {stencil : ι → Finset ι} {uLO uHO : ι → E} {A0 : ι → ι → E}
    {Nmax : ℕ} (hdecomp : IsAntidiffusiveDecomp mass dt stencil uLO uHO A0)
    (hm : ∀ i : ι, mass i ≠ 0) (hdt : dt ≠ 0)
    (hcard : ∀ i : ι, (stencil i).card = Nmax) (k : ℕ) (i : ι) :
    let lSel := accCoeffSel β stencil (fun _ _ _ _ _ ↦ (1 : ℝ))
    uHO i - iterSol mass dt stencil uLO A0 lSel (k + 1) i =
      (1 - β / (Nmax : ℝ)) • (uHO i - iterSol mass dt stencil uLO A0 lSel k i) := by
  intro lSel
  refine ho_sub_iterSol_succ_of_const_coeff lSel hdecomp hm hdt fun j _ ↦ ?_
  rw [iterCoeff_def]; dsimp only [lSel]; rw [accCoeffSel_apply]
  exact accSymmetricCoeff_ones_of_uniform_card β hcard i j

/-- Norm contraction identity for the accelerated `β` iterative limiter when `k = 1` on a uniform
stencil of size `Nmax`: `‖uHO i - u^{(k+1)} i‖ = |1 - β / Nmax| * ‖uHO i - u^{(k)} i‖`. -/
theorem accIter_norm_ho_sub_succ_eq [NormedAddCommGroup E] [NormedSpace ℝ E]
    (β : ℝ) {mass : ι → ℝ} {dt : ℝ} {stencil : ι → Finset ι} {uLO uHO : ι → E} {A0 : ι → ι → E}
    {Nmax : ℕ} (hdecomp : IsAntidiffusiveDecomp mass dt stencil uLO uHO A0)
    (hm : ∀ i : ι, mass i ≠ 0) (hdt : dt ≠ 0)
    (hcard : ∀ i : ι, (stencil i).card = Nmax) (k : ℕ) (i : ι) :
    let lSel := accCoeffSel β stencil (fun _ _ _ _ _ ↦ (1 : ℝ))
    ‖uHO i - iterSol mass dt stencil uLO A0 lSel (k + 1) i‖ =
      |1 - β / (Nmax : ℝ)| * ‖uHO i - iterSol mass dt stencil uLO A0 lSel k i‖ := by
  intro lSel
  rw [accIter_ho_sub_succ_eq β hdecomp hm hdt hcard k i, norm_smul, Real.norm_eq_abs]

/-- Exact one-step recovery of `uHO` by the accelerated limiter when `β = Nmax` and `k = 1`. -/
theorem accIter_exact_one_step_recovery [AddCommGroup E] [Module ℝ E]
    {mass : ι → ℝ} {dt : ℝ} {stencil : ι → Finset ι} {uLO uHO : ι → E} {A0 : ι → ι → E}
    {Nmax : ℕ} (hdecomp : IsAntidiffusiveDecomp mass dt stencil uLO uHO A0)
    (hm : ∀ i : ι, mass i ≠ 0) (hdt : dt ≠ 0)
    (hN_pos : 0 < Nmax) (hcard : ∀ i : ι, (stencil i).card = Nmax) :
    iterSol mass dt stencil uLO A0
      (accCoeffSel (Nmax : ℝ) stencil (fun _ _ _ _ _ ↦ (1 : ℝ))) 1 = uHO := by
  ext i
  have hsub := accIter_ho_sub_succ_eq (Nmax : ℝ) hdecomp hm hdt hcard 0 i
  dsimp only at hsub
  rw [div_self (Nat.cast_ne_zero.mpr hN_pos.ne'), sub_self, zero_smul] at hsub
  exact (sub_eq_zero.mp hsub).symm

/-- Accelerated contraction factor strictly improves upon the standard `β = 1` factor whenever
`1 < β ≤ Nmax` (and weakly improves for `1 ≤ β ≤ Nmax`). -/
theorem accIter_contraction_le_standard {β : ℝ} {Nmax : ℕ}
    (hN_pos : 0 < Nmax) (hβ_ge : 1 ≤ β) (hβ_le : β ≤ (Nmax : ℝ)) :
    |1 - β / (Nmax : ℝ)| = 1 - β / (Nmax : ℝ) ∧
      |1 - β / (Nmax : ℝ)| ≤ 1 - 1 / (Nmax : ℝ) ∧
      (1 < β → |1 - β / (Nmax : ℝ)| < 1 - 1 / (Nmax : ℝ)) := by
  have hN_pos' : (0 : ℝ) < Nmax := Nat.cast_pos.mpr hN_pos
  rw [abs_of_nonneg (sub_nonneg.mpr ((div_le_one hN_pos').mpr hβ_le))]
  exact ⟨rfl, sub_le_sub_left (div_le_div_of_nonneg_right hβ_ge hN_pos'.le) 1,
    fun hlt ↦ sub_lt_sub_left (div_lt_div_of_pos_right hlt hN_pos') 1⟩

/-- Accelerated geometric convergence under a uniform positive lower bound `0 < k₀ ≤ k^{(m)} ≤ 1`
and `1 ≤ β ≤ (stencil i).card ≤ Nmax`: every iterate converges geometrically to `uHO` at the
improved rate `(1 - β * k₀ / Nmax)^k`. -/
theorem accIter_tendsto_ho_of_uniform_lower_bound [NormedAddCommGroup E] [NormedSpace ℝ E]
    {β : ℝ} (hβ_ge : 1 ≤ β) {mass : ι → ℝ} {dt : ℝ} {stencil : ι → Finset ι}
    {uLO uHO : ι → E} {A0 : ι → ι → E}
    {kSel : ℕ → (ι → E) → (ι → ι → E) → ι → ι → ℝ} {Nmax : ℕ} {k0 : ℝ}
    (hdecomp : IsAntidiffusiveDecomp mass dt stencil uLO uHO A0)
    (hm : ∀ i : ι, 0 < mass i) (hdt : 0 < dt)
    (hne : ∀ i : ι, (stencil i).Nonempty) (hstencil : ∀ i j : ι, j ∈ stencil i ↔ i ∈ stencil j)
    (hN_pos : 0 < Nmax) (hcard : ∀ i : ι, (stencil i).card ≤ Nmax)
    (hβ_le : ∀ i : ι, β ≤ (stencil i).card) (hk0_pos : 0 < k0) (hk0_le : k0 ≤ 1)
    (hk_bounds : ∀ m i, ∀ j ∈ stencil i,
      k0 ≤ kSel m (iterSol mass dt stencil uLO A0 (accCoeffSel β stencil kSel) m)
        (iterFlux mass dt stencil uLO A0 (accCoeffSel β stencil kSel) m) i j ∧
      kSel m (iterSol mass dt stencil uLO A0 (accCoeffSel β stencil kSel) m)
        (iterFlux mass dt stencil uLO A0 (accCoeffSel β stencil kSel) m) i j ≤ 1) :
    let lSel := accCoeffSel β stencil kSel
    (∀ k i, ‖uHO i - iterSol mass dt stencil uLO A0 lSel k i‖ ≤
      (1 - β * k0 / (Nmax : ℝ)) ^ k * ((dt / mass i) * ∑ j ∈ stencil i, ‖A0 i j‖)) ∧
    (∀ i, Filter.Tendsto (fun k ↦ iterSol mass dt stencil uLO A0 lSel k i)
      Filter.atTop (nhds (uHO i))) := by
  intro lSel
  have hβ_pos : 0 < β := lt_of_lt_of_le zero_lt_one hβ_ge
  have hN_pos' : (0 : ℝ) < Nmax := Nat.cast_pos.mpr hN_pos
  have hl_bounds : ∀ m i, ∀ j ∈ stencil i,
      β * k0 / (Nmax : ℝ) ≤ iterCoeff mass dt stencil uLO A0 lSel m i j ∧
      iterCoeff mass dt stencil uLO A0 lSel m i j ≤ 1 := fun m i j hj ↦ by
    have hcoeff_eq : iterCoeff mass dt stencil uLO A0 lSel m i j =
        β * safeSymmetricCoeff stencil
          (kSel m (iterSol mass dt stencil uLO A0 lSel m)
            (iterFlux mass dt stencil uLO A0 lSel m)) i j := by
      rw [iterCoeff_def]; dsimp only [lSel]
      rw [accCoeffSel_apply, accSymmetricCoeff_apply, ← symmetricCoeff_apply,
        ← safeSymmetricCoeff_eq_symmetricCoeff hj ((hstencil i j).mp hj)
          (fun b hb ↦ hk0_pos.trans_le (hk_bounds m i b hb).1)
          (fun b hb ↦ hk0_pos.trans_le (hk_bounds m j b hb).1)]
    rw [hcoeff_eq, safeSymmetricCoeff_def]
    have hhp_ge := div_Nmax_le_harmonicProd hne hcard hk0_pos fun a b hb ↦ (hk_bounds m a b hb).1
    refine ⟨?_, ?_⟩
    · rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (le_min (hhp_ge i) (hhp_ge j)) hβ_pos.le
    · have hhi := harmonicProd_le_inv_card (hne i) fun b hb ↦ (hk_bounds m i b hb).2
      calc
        β * min _ _ ≤ β * ((stencil i).card : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_left ((min_le_left _ _).trans hhi) hβ_pos.le
        _ = β / ((stencil i).card : ℝ) := (div_eq_mul_inv _ _).symm
        _ ≤ 1 := (div_le_one (Nat.cast_pos.mpr (hne i).card_pos)).mpr (hβ_le i)
  have hq0 : ∀ _i : ι, 0 ≤ 1 - β * k0 / (Nmax : ℝ) := fun i0 ↦ by
    have h1 : β ≤ (Nmax : ℝ) := (hβ_le i0).trans (by exact_mod_cast hcard i0)
    have h2 : β * k0 ≤ (Nmax : ℝ) :=
      (mul_le_mul_of_nonneg_left hk0_le hβ_pos.le).trans (by simpa using h1)
    exact sub_nonneg.mpr ((div_le_one hN_pos').mpr h2)
  have hq1 : 1 - β * k0 / (Nmax : ℝ) < 1 :=
    sub_lt_self 1 (div_pos (mul_pos hβ_pos hk0_pos) hN_pos')
  have hsol : ∀ k i, ‖uHO i - iterSol mass dt stencil uLO A0 lSel k i‖ ≤
      (1 - β * k0 / (Nmax : ℝ)) ^ k * ((dt / mass i) * ∑ j ∈ stencil i, ‖A0 i j‖) := fun k i ↦
    norm_ho_sub_iterSol_le_geom hdecomp hm hdt (hq0 i) (fun m j hj ↦ hl_bounds m i j hj) k
  exact ⟨hsol, fun i ↦ tendsto_of_geom_bound (hq0 i) hq1 (fun k ↦ hsol k i)⟩

end MaximumSpeedAndAcceleration

end Papers.arxiv_2605_08038
