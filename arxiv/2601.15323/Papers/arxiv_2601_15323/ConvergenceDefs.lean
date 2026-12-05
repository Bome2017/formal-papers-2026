module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlos E. Cadenas R., Yorman J. Mendoza N,
   "A new iterative three-point method for solving systems of nonlinear equations",
   arXiv:2601.15323 (v1), https://arxiv.org/abs/2601.15323. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.TrustRegion.ConvergenceRate
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.Multilinear.Basic
public import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap

import Mathlib.Analysis.Asymptotics.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Convergence Orders and Error Equations for Fixed-Point Iterations

Formalizes the fixed-point iteration sequence, approximation error, linear, quadratic, and
order-`p` convergence rates, and the error equation over general real normed spaces (without
finite-dimensionality assumptions), with specializations to `EuclideanSpace ℝ (Fin n)` and
strict separation witnesses on `ℝ`.

## Main declarations

- `fixedPointIter`, `fixedPointIter_def`, `fixedPointIter_zero`, `fixedPointIter_succ`:
  iterated fixed-point process `Φ^[k] x₀`.
- `approxError`, `approxError_def`, `approxError_apply`, `norm_approxError`,
  `tendsto_approxError_zero_iff`: approximation error `x k - α`.
- `ConvergesLinearlyTo`, `convergesLinearlyTo_def`, `convergesLinearlyTo_iff`,
  `convergesLinearlyTo_iff_exists_convergesQLinearlyTo`, `ConvergesLinearlyTo.unique_limit`:
  linear convergence and equivalence with `Optimization.ConvergesQLinearlyTo`.
- `ConvergesQuadraticallyTo`, `convergesQuadraticallyTo_def`, `convergesQuadraticallyTo_iff`,
  `ConvergesQuadraticallyTo.convergesQSuperlinearlyTo`,
  `ConvergesQuadraticallyTo.convergesLinearlyTo`: quadratic convergence and bridge to
  `Optimization.ConvergesQSuperlinearlyTo`.
- `ConvergesOfOrder`, `convergesOfOrder_def`, `convergesOfOrder_iff`,
  `convergesOfOrder_of_eventually_norm_le`, `convergesQuadraticallyTo_iff_convergesOfOrder_two`,
  `ConvergesLinearlyTo.convergesOfOrder_one`, `ConvergesOfOrder.mono`, `ConvergesOfOrder.congr`,
  `ConvergesOfOrder.unique_limit`, `ConvergesOfOrder.convergesQuadraticallyTo`,
  `ConvergesOfOrder.convergesQSuperlinearlyTo`, `ConvergesOfOrder.convergesLinearlyTo`,
  `convergesOfOrder_euclidean`: order-`p` convergence (`p : ℕ`), monotonicity in order, and
  Euclidean specialization.
- `HasErrorEquation`, `hasErrorEquation_def`, `hasErrorEquation_iff`,
  `HasErrorEquation.convergesOfOrder`, `HasErrorEquation.congr`,
  `HasErrorEquation.diagonal_isBigO_of_convergesOfOrder_succ`,
  `HasErrorEquation.apply_eq_zero_of_convergesOfOrder_succ`,
  `HasErrorEquation.eq_zero_of_convergesOfOrder_succ`, `hasErrorEquation_euclidean`:
  error equation `e_{k+1} = L(e_k, …, e_k) + O(‖e_k‖^(p+1))`, transfer to `ConvergesOfOrder`,
  vanishing of higher-order operators, and Euclidean specialization.
- `geomDoubleExpSeq`, `geomDoubleExpSeq_def`, `geomDoubleExpSeq_apply`, `geomDoubleExpSeq_succ`,
  `tendsto_geomDoubleExpSeq_zero`, `convergesOfOrder_geomDoubleExpSeq`,
  `not_convergesOfOrder_succ_geomDoubleExpSeq`, `convergesOfOrder_five_witness`,
  `not_convergesOfOrder_six_witness`: double-exponential witness `(1 / 2 : ℝ) ^ (p ^ k)`
  establishing order-`p` convergence and strict separation between orders `5` and `6`.

## Source correspondence

- `ARTICULO_YORMAN__CARLOSARXIV.tex` (`arXiv:2601.15323v1`):
  - Section 1, eq. `\label{Equapuntfijo}`: `fixedPointIter`.
  - Section 2, Definition 2.1(a)–(c) (lines 112–125): `ConvergesLinearlyTo`,
    `ConvergesQuadraticallyTo`, `ConvergesOfOrder`.
  - Section 2, Definition 2.2 (lines 127–134) and eq. `\label{error}`: `approxError`,
    `HasErrorEquation`.

## Formalization notes

None for Section 2 definitions.
-/

@[expose] public section

open Filter Set Asymptotics
open scoped Topology

namespace Papers.arxiv_2601_15323

/-! ### Fixed-point iteration -/

section FixedPointIter

variable {E : Type*}

/-- The `k`-th iterate of a fixed-point iteration `x^{(k+1)} = Φ(x^{(k)})` starting at `x₀`. -/
def fixedPointIter (Φ : E → E) (x₀ : E) (k : ℕ) : E :=
  Φ^[k] x₀

/-- Definitional equality unfolding `fixedPointIter`. -/
lemma fixedPointIter_def (Φ : E → E) (x₀ : E) (k : ℕ) :
    fixedPointIter Φ x₀ k = Φ^[k] x₀ :=
  rfl

@[simp, grind =]
lemma fixedPointIter_zero (Φ : E → E) (x₀ : E) :
    fixedPointIter Φ x₀ 0 = x₀ :=
  rfl

@[simp, grind =]
lemma fixedPointIter_succ (Φ : E → E) (x₀ : E) (k : ℕ) :
    fixedPointIter Φ x₀ (k + 1) = Φ (fixedPointIter Φ x₀ k) :=
  Function.iterate_succ_apply' Φ k x₀

end FixedPointIter

/-! ### Approximation error and convergence rates -/

section ConvergenceRates

variable {E : Type*} [NormedAddCommGroup E]

/-- Approximation error `e_k = x^{(k)} - α` at step `k` relative to a limit point `α`. -/
def approxError (x : ℕ → E) (α : E) (k : ℕ) : E :=
  x k - α

/-- Definitional equality unfolding `approxError`. -/
lemma approxError_def (x : ℕ → E) (α : E) (k : ℕ) :
    approxError x α k = x k - α :=
  rfl

@[simp, grind =]
lemma approxError_apply (x : ℕ → E) (α : E) (k : ℕ) :
    approxError x α k = x k - α :=
  rfl

/-- Norm of the approximation error equals the distance to `α`. -/
lemma norm_approxError (x : ℕ → E) (α : E) (k : ℕ) :
    ‖approxError x α k‖ = dist (x k) α := by
  rw [approxError_apply, dist_eq_norm]

/-- Convergence of `x` to `α` is equivalent to the approximation error tending to `0`. -/
lemma tendsto_approxError_zero_iff (x : ℕ → E) (α : E) :
    Tendsto (approxError x α) atTop (𝓝 0) ↔ Tendsto x atTop (𝓝 α) :=
  tendsto_sub_nhds_zero_iff

private lemma tendsto_norm_sub_zero_of_tendsto {x : ℕ → E} {α : E}
    (hlim : Tendsto x atTop (𝓝 α)) :
    Tendsto (fun k ↦ ‖x k - α‖) atTop (𝓝 0) := by
  simpa only [approxError_apply, norm_zero] using ((tendsto_approxError_zero_iff x α).mpr hlim).norm

/-- A sequence `x : ℕ → E` converges linearly to `α` if `x` converges to `α` and there exist
`M ∈ (0, 1)` and `k₀ : ℕ` such that `‖x (k + 1) - α‖ ≤ M * ‖x k - α‖` for all `k ≥ k₀`. -/
def ConvergesLinearlyTo (x : ℕ → E) (α : E) : Prop :=
  Tendsto x atTop (𝓝 α) ∧
    ∃ M : ℝ, 0 < M ∧ M < 1 ∧ ∃ k₀ : ℕ, ∀ k ≥ k₀, ‖x (k + 1) - α‖ ≤ M * ‖x k - α‖

/-- Definitional equality unfolding `ConvergesLinearlyTo`. -/
lemma convergesLinearlyTo_def (x : ℕ → E) (α : E) :
    ConvergesLinearlyTo x α =
      (Tendsto x atTop (𝓝 α) ∧
        ∃ M : ℝ, 0 < M ∧ M < 1 ∧ ∃ k₀ : ℕ, ∀ k ≥ k₀, ‖x (k + 1) - α‖ ≤ M * ‖x k - α‖) :=
  rfl

@[simp, grind =]
lemma convergesLinearlyTo_iff {x : ℕ → E} {α : E} :
    ConvergesLinearlyTo x α ↔
      Tendsto x atTop (𝓝 α) ∧
        ∃ M : ℝ, 0 < M ∧ M < 1 ∧ ∃ k₀ : ℕ, ∀ k ≥ k₀, ‖x (k + 1) - α‖ ≤ M * ‖x k - α‖ :=
  Iff.rfl

/-- Equivalence between linear convergence and existence of a Q-linear contraction factor
`M ∈ (0, 1)` in `Optimization.ConvergesQLinearlyTo`. -/
theorem convergesLinearlyTo_iff_exists_convergesQLinearlyTo {x : ℕ → E} {α : E} :
    ConvergesLinearlyTo x α ↔ ∃ M : ℝ, Optimization.ConvergesQLinearlyTo x α M := by
  constructor
  · rintro ⟨_, M, hM0, hM1, k₀, hk⟩
    refine ⟨M, ?_⟩
    rw [Optimization.convergesQLinearlyTo_iff]
    refine ⟨hM0, hM1, eventually_atTop.mpr ⟨k₀, fun l hl ↦ ?_⟩⟩
    simpa only [dist_eq_norm] using hk l hl
  · rintro ⟨M, hM⟩
    have hlim : Tendsto x atTop (𝓝 α) := hM.tendsto
    rw [Optimization.convergesQLinearlyTo_iff] at hM
    rcases hM with ⟨hM0, hM1, hev⟩
    obtain ⟨k₀, hk⟩ := eventually_atTop.mp hev
    refine ⟨hlim, M, hM0, hM1, k₀, fun k hk0 ↦ ?_⟩
    simpa only [dist_eq_norm] using hk k hk0

/-- Uniqueness of limits for linearly convergent sequences. -/
theorem ConvergesLinearlyTo.unique_limit {x : ℕ → E} {α₁ α₂ : E}
    (h₁ : ConvergesLinearlyTo x α₁) (h₂ : ConvergesLinearlyTo x α₂) : α₁ = α₂ :=
  tendsto_nhds_unique h₁.1 h₂.1

/-- A sequence `x : ℕ → E` converges quadratically to `α` if `x` converges to `α` and there
exist `M > 0` and `k₀ : ℕ` such that `‖x (k + 1) - α‖ ≤ M * ‖x k - α‖ ^ 2` for all `k ≥ k₀`.
-/
def ConvergesQuadraticallyTo (x : ℕ → E) (α : E) : Prop :=
  Tendsto x atTop (𝓝 α) ∧
    ∃ M : ℝ, 0 < M ∧ ∃ k₀ : ℕ, ∀ k ≥ k₀, ‖x (k + 1) - α‖ ≤ M * ‖x k - α‖ ^ 2

/-- Definitional equality unfolding `ConvergesQuadraticallyTo`. -/
lemma convergesQuadraticallyTo_def (x : ℕ → E) (α : E) :
    ConvergesQuadraticallyTo x α =
      (Tendsto x atTop (𝓝 α) ∧
        ∃ M : ℝ, 0 < M ∧ ∃ k₀ : ℕ, ∀ k ≥ k₀, ‖x (k + 1) - α‖ ≤ M * ‖x k - α‖ ^ 2) :=
  rfl

@[simp, grind =]
lemma convergesQuadraticallyTo_iff {x : ℕ → E} {α : E} :
    ConvergesQuadraticallyTo x α ↔
      Tendsto x atTop (𝓝 α) ∧
        ∃ M : ℝ, 0 < M ∧ ∃ k₀ : ℕ, ∀ k ≥ k₀, ‖x (k + 1) - α‖ ≤ M * ‖x k - α‖ ^ 2 :=
  Iff.rfl

/-- Quadratic convergence implies Q-superlinear convergence in `Optimization`. -/
theorem ConvergesQuadraticallyTo.convergesQSuperlinearlyTo {x : ℕ → E} {α : E}
    (hx : ConvergesQuadraticallyTo x α) :
    Optimization.ConvergesQSuperlinearlyTo x α := by
  rcases hx with ⟨hlim, M, _, k₀, hk⟩
  refine Optimization.convergesQSuperlinearlyTo_of_eventually_le_mul_sq (C := M) hlim
    (eventually_atTop.mpr ⟨k₀, fun l hl ↦ ?_⟩)
  simpa only [dist_eq_norm] using hk l hl

/-- Quadratic convergence implies linear convergence. -/
theorem ConvergesQuadraticallyTo.convergesLinearlyTo {x : ℕ → E} {α : E}
    (hx : ConvergesQuadraticallyTo x α) : ConvergesLinearlyTo x α :=
  convergesLinearlyTo_iff_exists_convergesQLinearlyTo.mpr
    ⟨1 / 2, hx.convergesQSuperlinearlyTo.convergesQLinearlyTo (by norm_num) (by norm_num)⟩

/-- A sequence `x : ℕ → E` converges of order `p : ℕ` to `α` if `x` converges to `α` and there
exist `M > 0` and `k₀ : ℕ` such that `‖x (k + 1) - α‖ ≤ M * ‖x k - α‖ ^ p` for all `k ≥ k₀`.
-/
def ConvergesOfOrder (x : ℕ → E) (α : E) (p : ℕ) : Prop :=
  Tendsto x atTop (𝓝 α) ∧
    ∃ M : ℝ, 0 < M ∧ ∃ k₀ : ℕ, ∀ k ≥ k₀, ‖x (k + 1) - α‖ ≤ M * ‖x k - α‖ ^ p

/-- Definitional equality unfolding `ConvergesOfOrder`. -/
lemma convergesOfOrder_def (x : ℕ → E) (α : E) (p : ℕ) :
    ConvergesOfOrder x α p =
      (Tendsto x atTop (𝓝 α) ∧
        ∃ M : ℝ, 0 < M ∧ ∃ k₀ : ℕ, ∀ k ≥ k₀, ‖x (k + 1) - α‖ ≤ M * ‖x k - α‖ ^ p) :=
  rfl

@[simp, grind =]
lemma convergesOfOrder_iff {x : ℕ → E} {α : E} {p : ℕ} :
    ConvergesOfOrder x α p ↔
      Tendsto x atTop (𝓝 α) ∧
        ∃ M : ℝ, 0 < M ∧ ∃ k₀ : ℕ, ∀ k ≥ k₀, ‖x (k + 1) - α‖ ≤ M * ‖x k - α‖ ^ p :=
  Iff.rfl

/-- Construct `ConvergesOfOrder x α p` from convergence to `α` and an eventual bound
`‖x (k + 1) - α‖ ≤ C * ‖x k - α‖ ^ p` for some `C : ℝ` (possibly `C ≤ 0`). -/
theorem convergesOfOrder_of_eventually_norm_le {x : ℕ → E} {α : E} {p : ℕ} {C : ℝ}
    (hlim : Tendsto x atTop (𝓝 α))
    (hle : ∀ᶠ k in atTop, ‖x (k + 1) - α‖ ≤ C * ‖x k - α‖ ^ p) :
    ConvergesOfOrder x α p := by
  obtain ⟨k₀, hk⟩ := eventually_atTop.mp hle
  refine ⟨hlim, max C 1, zero_lt_one.trans_le (le_max_right C 1), k₀, fun k hk0 ↦ ?_⟩
  exact (hk k hk0).trans (mul_le_mul_of_nonneg_right (le_max_left C 1) (by positivity))

/-- Quadratic convergence is equivalent to convergence of order `2`. -/
theorem convergesQuadraticallyTo_iff_convergesOfOrder_two {x : ℕ → E} {α : E} :
    ConvergesQuadraticallyTo x α ↔ ConvergesOfOrder x α 2 :=
  Iff.rfl

/-- Linear convergence implies convergence of order `1`. -/
theorem ConvergesLinearlyTo.convergesOfOrder_one {x : ℕ → E} {α : E}
    (hx : ConvergesLinearlyTo x α) : ConvergesOfOrder x α 1 := by
  rcases hx with ⟨hlim, M, hM0, _, k₀, hk⟩
  refine ⟨hlim, M, hM0, k₀, fun k hk0 ↦ ?_⟩
  simpa only [pow_one] using hk k hk0

/-- Monotonicity of convergence order downwards: if `q ≤ p` and `x` converges to `α` of order
`p`, then `x` converges to `α` of order `q` (since `‖x k - α‖ ≤ 1` eventually). -/
theorem ConvergesOfOrder.mono {x : ℕ → E} {α : E} {p q : ℕ}
    (hqp : q ≤ p) (hx : ConvergesOfOrder x α p) :
    ConvergesOfOrder x α q := by
  rcases hx with ⟨hlim, M, hM0, k₀, hk⟩
  have hle_one : ∀ᶠ k in atTop, ‖x k - α‖ ≤ 1 :=
    (tendsto_norm_sub_zero_of_tendsto hlim).eventually (Iic_mem_nhds zero_lt_one)
  obtain ⟨k₁, hk₁⟩ := eventually_atTop.mp hle_one
  refine ⟨hlim, M, hM0, max k₀ k₁, fun k hkmax ↦ ?_⟩
  have hk_step := hk k (le_trans (le_max_left k₀ k₁) hkmax)
  have hk_one := hk₁ k (le_trans (le_max_right k₀ k₁) hkmax)
  have hpow : ‖x k - α‖ ^ p ≤ ‖x k - α‖ ^ q :=
    pow_le_pow_of_le_one (norm_nonneg _) hk_one hqp
  exact hk_step.trans (mul_le_mul_of_nonneg_left hpow hM0.le)

/-- Order-`p` convergence is invariant under eventual equality of sequences. -/
theorem ConvergesOfOrder.congr {x y : ℕ → E} {α : E} {p : ℕ} (hxy : x =ᶠ[atTop] y) :
    ConvergesOfOrder x α p ↔ ConvergesOfOrder y α p := by
  have hxy1 : (fun k ↦ x (k + 1)) =ᶠ[atTop] (fun k ↦ y (k + 1)) :=
    (tendsto_add_atTop_nat 1).eventually hxy
  constructor <;> rintro ⟨hlim, M, hM0, k₀, hk⟩
  · have hlim' : Tendsto y atTop (𝓝 α) := hlim.congr' hxy
    obtain ⟨k₁, hk₁⟩ := eventually_atTop.mp (hxy.and hxy1)
    refine ⟨hlim', M, hM0, max k₀ k₁, fun k hkm ↦ ?_⟩
    have heq := hk₁ k (le_trans (le_max_right k₀ k₁) hkm)
    simpa only [← heq.1, ← heq.2] using hk k (le_trans (le_max_left k₀ k₁) hkm)
  · have hlim' : Tendsto x atTop (𝓝 α) := hlim.congr' hxy.symm
    obtain ⟨k₁, hk₁⟩ := eventually_atTop.mp (hxy.and hxy1)
    refine ⟨hlim', M, hM0, max k₀ k₁, fun k hkm ↦ ?_⟩
    have heq := hk₁ k (le_trans (le_max_right k₀ k₁) hkm)
    simpa only [heq.1, heq.2] using hk k (le_trans (le_max_left k₀ k₁) hkm)

/-- Uniqueness of limits for order-`p` convergent sequences. -/
theorem ConvergesOfOrder.unique_limit {x : ℕ → E} {α₁ α₂ : E} {p : ℕ}
    (h₁ : ConvergesOfOrder x α₁ p) (h₂ : ConvergesOfOrder x α₂ p) : α₁ = α₂ :=
  tendsto_nhds_unique h₁.1 h₂.1

/-- Any sequence converging of order `p ≥ 2` converges quadratically. -/
theorem ConvergesOfOrder.convergesQuadraticallyTo {x : ℕ → E} {α : E} {p : ℕ}
    (hp : 2 ≤ p) (hx : ConvergesOfOrder x α p) : ConvergesQuadraticallyTo x α :=
  convergesQuadraticallyTo_iff_convergesOfOrder_two.mpr (hx.mono hp)

/-- Any sequence converging of order `p ≥ 2` converges Q-superlinearly. -/
theorem ConvergesOfOrder.convergesQSuperlinearlyTo {x : ℕ → E} {α : E} {p : ℕ}
    (hp : 2 ≤ p) (hx : ConvergesOfOrder x α p) :
    Optimization.ConvergesQSuperlinearlyTo x α :=
  (hx.convergesQuadraticallyTo hp).convergesQSuperlinearlyTo

/-- Any sequence converging of order `p ≥ 2` converges linearly. -/
theorem ConvergesOfOrder.convergesLinearlyTo {x : ℕ → E} {α : E} {p : ℕ}
    (hp : 2 ≤ p) (hx : ConvergesOfOrder x α p) : ConvergesLinearlyTo x α :=
  (hx.convergesQuadraticallyTo hp).convergesLinearlyTo

end ConvergenceRates

/-! ### Error equation and bridge to convergence order -/

section ErrorEquation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The sequence `x : ℕ → E` satisfies the error equation of order `p` with bounded
`p`-linear operator `L : ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ E) E` at `α` if
`x k → α` and `e_{k+1} - L(e_k, …, e_k) = O(‖e_k‖^(p+1))` as `k → ∞`. -/
def HasErrorEquation (x : ℕ → E) (α : E) (p : ℕ)
    (L : ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ E) E) : Prop :=
  Tendsto x atTop (𝓝 α) ∧
    (fun k ↦ approxError x α (k + 1) - L (fun _ ↦ approxError x α k))
      =O[atTop] (fun k ↦ ‖approxError x α k‖ ^ (p + 1))

/-- Definitional equality unfolding `HasErrorEquation`. -/
lemma hasErrorEquation_def (x : ℕ → E) (α : E) (p : ℕ)
    (L : ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ E) E) :
    HasErrorEquation x α p L =
      (Tendsto x atTop (𝓝 α) ∧
        (fun k ↦ approxError x α (k + 1) - L (fun _ ↦ approxError x α k))
          =O[atTop] (fun k ↦ ‖approxError x α k‖ ^ (p + 1))) :=
  rfl

@[simp, grind =]
lemma hasErrorEquation_iff {x : ℕ → E} {α : E} {p : ℕ}
    {L : ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ E) E} :
    HasErrorEquation x α p L ↔
      Tendsto x atTop (𝓝 α) ∧
        (fun k ↦ approxError x α (k + 1) - L (fun _ ↦ approxError x α k))
          =O[atTop] (fun k ↦ ‖approxError x α k‖ ^ (p + 1)) :=
  Iff.rfl

/-- Central bridge theorem: if `x` satisfies an error equation of order `p` with bounded
`p`-linear operator `L`, then `x` converges to `α` of order `p`. -/
theorem HasErrorEquation.convergesOfOrder {x : ℕ → E} {α : E} {p : ℕ}
    {L : ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ E) E}
    (h : HasErrorEquation x α p L) :
    ConvergesOfOrder x α p := by
  rcases h with ⟨hlim, hbigO⟩
  obtain ⟨C, hC0, hC⟩ := hbigO.exists_nonneg
  have hle_one : ∀ᶠ k in atTop, ‖x k - α‖ ≤ 1 :=
    (tendsto_norm_sub_zero_of_tendsto hlim).eventually (Iic_mem_nhds zero_lt_one)
  refine convergesOfOrder_of_eventually_norm_le (C := ‖L‖ + C) hlim ?_
  filter_upwards [hC.bound, hle_one] with k hk_bigO hk_one
  have hL : ‖L (fun _ ↦ approxError x α k)‖ ≤ ‖L‖ * ‖x k - α‖ ^ p := by
    have hprod := L.le_opNorm (fun _ ↦ approxError x α k)
    simpa only [Finset.prod_const, Finset.card_fin, approxError_apply] using hprod
  have hrem : ‖approxError x α (k + 1) - L (fun _ ↦ approxError x α k)‖ ≤
      C * ‖x k - α‖ ^ (p + 1) := by
    rw [norm_pow, norm_norm] at hk_bigO
    simpa only [approxError_apply] using hk_bigO
  have hpow_le : ‖x k - α‖ ^ (p + 1) ≤ ‖x k - α‖ ^ p := by
    rw [pow_succ]
    exact mul_le_of_le_one_right (by positivity) hk_one
  calc
    ‖x (k + 1) - α‖
        = ‖(approxError x α (k + 1) - L (fun _ ↦ approxError x α k)) +
            L (fun _ ↦ approxError x α k)‖ := by
          simp only [approxError_apply, sub_add_cancel]
    _ ≤ ‖approxError x α (k + 1) - L (fun _ ↦ approxError x α k)‖ +
          ‖L (fun _ ↦ approxError x α k)‖ := norm_add_le _ _
    _ ≤ C * ‖x k - α‖ ^ (p + 1) + ‖L‖ * ‖x k - α‖ ^ p := add_le_add hrem hL
    _ ≤ C * ‖x k - α‖ ^ p + ‖L‖ * ‖x k - α‖ ^ p :=
          add_le_add (mul_le_mul_of_nonneg_left hpow_le hC0) le_rfl
    _ = (‖L‖ + C) * ‖x k - α‖ ^ p := by ring

/-- The error equation of order `p` is invariant under eventual equality of sequences. -/
theorem HasErrorEquation.congr {x y : ℕ → E} {α : E} {p : ℕ}
    {L : ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ E) E} (hxy : x =ᶠ[atTop] y) :
    HasErrorEquation x α p L ↔ HasErrorEquation y α p L := by
  have hxy1 : (fun k ↦ x (k + 1)) =ᶠ[atTop] (fun k ↦ y (k + 1)) :=
    (tendsto_add_atTop_nat 1).eventually hxy
  have hlhs :
      (fun k ↦ approxError x α (k + 1) - L (fun _ ↦ approxError x α k)) =ᶠ[atTop]
        (fun k ↦ approxError y α (k + 1) - L (fun _ ↦ approxError y α k)) :=
    (hxy.and hxy1).mono fun _ hk ↦ by simp only [approxError_apply, hk.1, hk.2]
  have hrhs :
      (fun k ↦ ‖approxError x α k‖ ^ (p + 1)) =ᶠ[atTop]
        (fun k ↦ ‖approxError y α k‖ ^ (p + 1)) :=
    hxy.mono fun _ hk ↦ by simp only [approxError_apply, hk]
  exact and_congr (tendsto_congr' hxy) (isBigO_congr hlhs hrhs)

/-- If a sequence satisfies an error equation of order `p` with operator `L` and also converges
of order `p + 1`, then the diagonal values `L (fun _ ↦ approxError x α k)` are
`O(‖approxError x α k‖ ^ (p + 1))`. -/
theorem HasErrorEquation.diagonal_isBigO_of_convergesOfOrder_succ
    {x : ℕ → E} {α : E} {p : ℕ}
    {L : ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ E) E}
    (h : HasErrorEquation x α p L) (hsucc : ConvergesOfOrder x α (p + 1)) :
    (fun k ↦ L (fun _ ↦ approxError x α k))
      =O[atTop] (fun k ↦ ‖approxError x α k‖ ^ (p + 1)) := by
  obtain ⟨_, M, _, k₀, hk⟩ := hsucc
  have hnext : (fun k ↦ approxError x α (k + 1))
      =O[atTop] (fun k ↦ ‖approxError x α k‖ ^ (p + 1)) := by
    refine IsBigO.of_bound M (eventually_atTop.mpr ⟨k₀, fun k hk0 ↦ ?_⟩)
    rw [norm_pow, norm_norm]
    simpa only [approxError_apply] using hk k hk0
  have hsub := hnext.sub h.2
  simpa only [sub_sub_cancel] using hsub

/-- If `x` satisfies an error equation of order `p` with operator `L` and converges of order
`p + 1`, and the approximation error eventually aligns with `r k • v` for `r k → 0` (`r k ≠ 0`
eventually) and `v ≠ 0`, then `L (fun _ ↦ v) = 0`. -/
theorem HasErrorEquation.apply_eq_zero_of_convergesOfOrder_succ
    {x : ℕ → E} {α : E} {p : ℕ}
    {L : ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ E) E}
    (h : HasErrorEquation x α p L) (hsucc : ConvergesOfOrder x α (p + 1))
    {v : E} (hv : v ≠ 0) {r : ℕ → ℝ}
    (hr_lim : Tendsto r atTop (𝓝 0))
    (hr_ne : ∀ᶠ k in atTop, r k ≠ 0)
    (he : ∀ᶠ k in atTop, approxError x α k = r k • v) :
    L (fun _ ↦ v) = 0 := by
  have hO := h.diagonal_isBigO_of_convergesOfOrder_succ hsucc
  obtain ⟨C, hC⟩ := hO.bound
  have hnorm_v : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hev : ∀ᶠ k in atTop, ‖L (fun _ ↦ v)‖ ≤ C * ‖v‖ ^ (p + 1) * |r k| := by
    filter_upwards [hC, hr_ne, he] with k hk hne hke
    have hsmul : L (fun _ ↦ approxError x α k) = r k ^ p • L (fun _ ↦ v) := by
      rw [hke]
      simpa only [Finset.prod_const, Finset.card_fin] using
        L.map_smul_univ (fun _ ↦ r k) (fun _ ↦ v)
    have hnorm_lhs : ‖L (fun _ ↦ approxError x α k)‖ = |r k| ^ p * ‖L (fun _ ↦ v)‖ := by
      rw [hsmul, norm_smul, Real.norm_eq_abs, abs_pow]
    have hnorm_rhs : ‖‖approxError x α k‖ ^ (p + 1)‖ = |r k| ^ p * (|r k| * ‖v‖ ^ (p + 1)) := by
      rw [norm_pow, norm_norm, hke, norm_smul, Real.norm_eq_abs, mul_pow, pow_succ]
      ring
    rw [hnorm_lhs, hnorm_rhs] at hk
    have hrp_pos : 0 < |r k| ^ p := pow_pos (abs_pos.mpr hne) p
    have hmul : |r k| ^ p * ‖L (fun _ ↦ v)‖ ≤ |r k| ^ p * (C * ‖v‖ ^ (p + 1) * |r k|) := by
      linarith
    exact le_of_mul_le_mul_left hmul hrp_pos
  have hlim_rhs : Tendsto (fun k ↦ C * ‖v‖ ^ (p + 1) * |r k|) atTop (𝓝 0) := by
    simpa only [abs_zero, mul_zero] using (hr_lim.abs.const_mul (C * ‖v‖ ^ (p + 1)))
  have hle_zero : ‖L (fun _ ↦ v)‖ ≤ 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds hlim_rhs hev
  exact norm_le_zero_iff.mp hle_zero

/-- In one real dimension, if `x : ℕ → ℝ` satisfies an error equation of order `p` with
`p`-linear operator `L`, converges of order `p + 1` to `α`, and has `x k ≠ α` eventually,
then `L = 0`. -/
theorem HasErrorEquation.eq_zero_of_convergesOfOrder_succ
    {x : ℕ → ℝ} {α : ℝ} {p : ℕ}
    {L : ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ ℝ) ℝ}
    (h : HasErrorEquation x α p L) (hsucc : ConvergesOfOrder x α (p + 1))
    (hne : ∀ᶠ k in atTop, x k ≠ α) :
    L = 0 := by
  have hr_lim : Tendsto (approxError x α) atTop (𝓝 0) :=
    (tendsto_approxError_zero_iff x α).mpr h.1
  have hr_ne : ∀ᶠ k in atTop, approxError x α k ≠ 0 :=
    hne.mono fun _ hk ↦ sub_ne_zero.mpr hk
  have he : ∀ᶠ k in atTop, approxError x α k = approxError x α k • (1 : ℝ) :=
    Eventually.of_forall fun _ ↦ by simp
  have hL1 : L (fun _ ↦ (1 : ℝ)) = 0 :=
    h.apply_eq_zero_of_convergesOfOrder_succ hsucc one_ne_zero hr_lim hr_ne he
  refine ContinuousMultilinearMap.ext fun m ↦ ?_
  have hm : m = fun i ↦ m i • (1 : ℝ) := by
    ext i
    simp
  rw [hm, L.map_smul_univ, hL1, smul_zero, zero_apply]

end ErrorEquation

/-! ### Specializations to Euclidean space `ℝ^n` -/

section EuclideanSpecialization

/-- Order-`p` convergence specialized to `EuclideanSpace ℝ (Fin n)`. -/
theorem convergesOfOrder_euclidean {n : ℕ} {x : ℕ → EuclideanSpace ℝ (Fin n)}
    {α : EuclideanSpace ℝ (Fin n)} {p : ℕ}
    (h : ConvergesOfOrder x α p) :
    Tendsto x atTop (𝓝 α) ∧
      ∃ M : ℝ, 0 < M ∧ ∃ k₀ : ℕ, ∀ k ≥ k₀, ‖x (k + 1) - α‖ ≤ M * ‖x k - α‖ ^ p :=
  convergesOfOrder_iff.mp h

/-- Error-equation to convergence-order transfer specialized to `EuclideanSpace ℝ (Fin n)`. -/
theorem hasErrorEquation_euclidean {n p : ℕ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {α : EuclideanSpace ℝ (Fin n)}
    {L : ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin n))}
    (h : HasErrorEquation x α p L) :
    ConvergesOfOrder x α p :=
  h.convergesOfOrder

end EuclideanSpecialization

/-! ### Double-exponential separation witnesses on `ℝ` -/

section SeparationWitnesses

/-- The canonical double-exponential scalar sequence `(1 / 2 : ℝ) ^ (p ^ k)`, which exhibits
exact order-`p` convergence to `0` for `p ≥ 2`. -/
noncomputable def geomDoubleExpSeq (p k : ℕ) : ℝ :=
  (1 / 2 : ℝ) ^ (p ^ k)

/-- Definitional equality unfolding `geomDoubleExpSeq`. -/
lemma geomDoubleExpSeq_def (p k : ℕ) :
    geomDoubleExpSeq p k = (1 / 2 : ℝ) ^ (p ^ k) :=
  rfl

@[simp, grind =]
lemma geomDoubleExpSeq_apply (p k : ℕ) :
    geomDoubleExpSeq p k = (1 / 2 : ℝ) ^ (p ^ k) :=
  rfl

/-- Recurrence identity `geomDoubleExpSeq p (k + 1) = (geomDoubleExpSeq p k) ^ p`. -/
lemma geomDoubleExpSeq_succ (p k : ℕ) :
    geomDoubleExpSeq p (k + 1) = (geomDoubleExpSeq p k) ^ p := by
  simp only [geomDoubleExpSeq_apply, pow_succ, pow_mul]

/-- For `p ≥ 2`, `geomDoubleExpSeq p k → 0` as `k → ∞`. -/
theorem tendsto_geomDoubleExpSeq_zero {p : ℕ} (hp : 2 ≤ p) :
    Tendsto (geomDoubleExpSeq p) atTop (𝓝 0) := by
  have hp_gt : 1 < p := lt_of_lt_of_le (by norm_num) hp
  have hpow : Tendsto (fun k : ℕ ↦ p ^ k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt hp_gt
  have hhalf : Tendsto (fun m : ℕ ↦ (1 / 2 : ℝ) ^ m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  exact hhalf.comp hpow

/-- For `p ≥ 2`, `geomDoubleExpSeq p` converges to `0` of order `p`. -/
theorem convergesOfOrder_geomDoubleExpSeq {p : ℕ} (hp : 2 ≤ p) :
    ConvergesOfOrder (geomDoubleExpSeq p) 0 p := by
  refine ⟨tendsto_geomDoubleExpSeq_zero hp, 1, one_pos, 0, fun k _ ↦ ?_⟩
  have hpos : 0 ≤ geomDoubleExpSeq p k := by
    rw [geomDoubleExpSeq_apply]; positivity
  have hpos1 : 0 ≤ geomDoubleExpSeq p (k + 1) := by
    rw [geomDoubleExpSeq_apply]; positivity
  rw [sub_zero, sub_zero, Real.norm_of_nonneg hpos1, Real.norm_of_nonneg hpos, one_mul,
    geomDoubleExpSeq_succ]

/-- For `p ≥ 2`, `geomDoubleExpSeq p` does **not** converge to `0` of order `p + 1`. -/
theorem not_convergesOfOrder_succ_geomDoubleExpSeq {p : ℕ} (hp : 2 ≤ p) :
    ¬ ConvergesOfOrder (geomDoubleExpSeq p) 0 (p + 1) := by
  intro h
  rcases h with ⟨_, M, _, k₀, hk⟩
  have hpk : Tendsto (fun k : ℕ ↦ p ^ k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (lt_of_lt_of_le (by norm_num) hp)
  have h2pow : Tendsto (fun k : ℕ ↦ (2 : ℝ) ^ (p ^ k)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).comp hpk
  obtain ⟨k₁, hk₁⟩ := eventually_atTop.mp (h2pow.eventually_gt_atTop M)
  let k := max k₀ k₁
  have hstep := hk k (le_max_left k₀ k₁)
  have hlt := hk₁ k (le_max_right k₀ k₁)
  have hpos : 0 < geomDoubleExpSeq p k := by
    rw [geomDoubleExpSeq_apply]; positivity
  have hpos1 : 0 < geomDoubleExpSeq p (k + 1) := by
    rw [geomDoubleExpSeq_apply]; positivity
  rw [sub_zero, sub_zero, Real.norm_of_nonneg hpos1.le, Real.norm_of_nonneg hpos.le,
    geomDoubleExpSeq_succ, pow_succ] at hstep
  have h1_le : 1 ≤ M * geomDoubleExpSeq p k := by
    have hpow_pos : 0 < (geomDoubleExpSeq p k) ^ p := pow_pos hpos p
    have hmul : (geomDoubleExpSeq p k) ^ p * 1 ≤
        (geomDoubleExpSeq p k) ^ p * (M * geomDoubleExpSeq p k) := by
      calc
        (geomDoubleExpSeq p k) ^ p * 1 = (geomDoubleExpSeq p k) ^ p := mul_one _
        _ ≤ M * (geomDoubleExpSeq p k ^ p * geomDoubleExpSeq p k) := hstep
        _ = (geomDoubleExpSeq p k) ^ p * (M * geomDoubleExpSeq p k) := by ring
    exact le_of_mul_le_mul_left hmul hpow_pos
  have h2inv : (1 / 2 : ℝ) ^ (p ^ k) * (2 : ℝ) ^ (p ^ k) = 1 := by
    rw [← mul_pow]; norm_num
  have hcontra : M * geomDoubleExpSeq p k < 1 := by
    rw [geomDoubleExpSeq_apply]
    calc
      M * (1 / 2 : ℝ) ^ (p ^ k) < (2 : ℝ) ^ (p ^ k) * (1 / 2 : ℝ) ^ (p ^ k) :=
        mul_lt_mul_of_pos_right hlt (by positivity)
      _ = 1 := by rw [mul_comm]; exact h2inv
  linarith

/-- Explicit order-5 witness: `fun k ↦ (1 / 2 : ℝ) ^ (5 ^ k)` converges to `0` of order `5`. -/
theorem convergesOfOrder_five_witness :
    ConvergesOfOrder (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (5 ^ k)) 0 5 :=
  convergesOfOrder_geomDoubleExpSeq (by norm_num)

/-- Explicit strict-separation witness: `fun k ↦ (1 / 2 : ℝ) ^ (5 ^ k)` does **not**
converge to `0` of order `6`. -/
theorem not_convergesOfOrder_six_witness :
    ¬ ConvergesOfOrder (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (5 ^ k)) 0 6 :=
  not_convergesOfOrder_succ_geomDoubleExpSeq (by norm_num)

end SeparationWitnesses

end Papers.arxiv_2601_15323
