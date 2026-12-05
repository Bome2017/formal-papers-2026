module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Thamban Nair, "A Finite Data Based
   Regularization in a Normed Linear Space Setting", arXiv:2609.11960,
   https://arxiv.org/abs/2609.11960. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Interpolation, Reproducing Kernels, and Functional Examples for Finite-Data Learning

Formalization of Sections 1 and 2 (`lines 176–253`) of M. Thamban Nair,
*A Finite Data Based Regularization in a Normed Linear Space Setting*
(`FDR.tex`).

## Main declarations

- **Section 1 — $C(\Omega)$ Lagrange–Urysohn interpolation (`lines 176–184`)**:
  - `Papers.arxiv_2609_11960.literalInterpolantTerm`,
    `Papers.arxiv_2609_11960.literalInterpolantTerm_finTwo_unitIcc`: literal transcription of the
    paper's basis formula and its counterexample on $[0, 1]$.
  - `Papers.arxiv_2609_11960.lagrangeUrysohnDenom_pos`,
    `Papers.arxiv_2609_11960.lagrangeUrysohnTerm`,
    `Papers.arxiv_2609_11960.lagrangeUrysohnTerm_apply_self`,
    `Papers.arxiv_2609_11960.lagrangeUrysohnTerm_apply_ne`,
    `Papers.arxiv_2609_11960.lagrangeUrysohnTerm_apply_eq_ite`,
    `Papers.arxiv_2609_11960.lagrangeUrysohnInterpolant`,
    `Papers.arxiv_2609_11960.lagrangeUrysohnInterpolant_apply_node`,
    `Papers.arxiv_2609_11960.compactSubset_evalCLM_norm`,
    `Papers.arxiv_2609_11960.lagrangeUrysohnInterpolant_compact_euclidean`: corrected
    Lagrange–Urysohn continuous interpolant on arbitrary metric spaces, specialization to compact
    subsets of Euclidean space, and sup-norm boundedness of point evaluation
    `ContinuousMap.evalCLM`.
- **Section 1 — RKHS evaluation functional and Riesz representer (`lines 185–189`)**:
  - `Papers.arxiv_2609_11960.rkhsEval_apply_eq_inner`,
    `Papers.arxiv_2609_11960.rkhsEval_existsUnique_representer`,
    `Papers.arxiv_2609_11960.rkhsEval_representer_eq_kerFun`,
    `Papers.arxiv_2609_11960.rkhsEval_eq_toDual_kerFun`,
    `Papers.arxiv_2609_11960.rkhsKerFun_one_apply_eq_kernel`,
    `Papers.arxiv_2609_11960.rkhsKernel_symm`: uniqueness of the Riesz representer
    `RKHS.kerFun H x 1` for `RKHS.eval H x : StrongDual ℝ H` and symmetry/kernel identification
    `k(x, y) = k_x(y) = (RKHS.kernel H x y) 1`.
- **Section 2, Example 1 — Continuous-kernel integral operator (`lines 221–234`)**:
  - `Papers.arxiv_2609_11960.continuousKernelExt`,
    `Papers.arxiv_2609_11960.continuousKernelIntegralMap`,
    `Papers.arxiv_2609_11960.norm_continuousKernelIntegralMap_apply_le`,
    `Papers.arxiv_2609_11960.continuousKernelIntegralCLM`,
    `Papers.arxiv_2609_11960.opNorm_continuousKernelIntegralCLM_le`,
    `Papers.arxiv_2609_11960.continuousKernelEvalFunctional`,
    `Papers.arxiv_2609_11960.continuousKernelSliceL2`,
    `Papers.arxiv_2609_11960.continuousKernelEvalFunctional_two_eq_inner`,
    `Papers.arxiv_2609_11960.continuousKernelEvalFunctional_two_eq_toDual_apply`,
    `Papers.arxiv_2609_11960.continuousKernelEvalFunctional_two_existsUnique_representer`:
    bounded linear integral operator `X →L[ℝ] C(↥Ω, ℝ)`, point-evaluation functionals
    `Fin n → StrongDual ℝ X`, and the $L^2(\Omega)$ Riesz-representer inner-product identity
    for `p = 2`.
- **Section 2, Example 2 — Composed functionals (`lines 238–244`)**:
  - `Papers.arxiv_2609_11960.composedFunctional`,
    `Papers.arxiv_2609_11960.composedFunctional_apply`,
    `Papers.arxiv_2609_11960.continuousKernelEvalFunctional_eq_composedFunctional`: pullback of
    continuous linear functionals `ψ i` along `K : X →L[ℝ] Y`.
- **Section 2, Example 3 — Subset integral functionals (`lines 247–253`)**:
  - `Papers.arxiv_2609_11960.subsetIntegralFunctional`,
    `Papers.arxiv_2609_11960.opNorm_subsetIntegralFunctional_le`,
    `Papers.arxiv_2609_11960.subsetIntegralFunctional_two_eq_inner`: continuous linear functionals
    `f ↦ ∫ x in Ωs i, f x` on `X ≤ Lp ℝ p (volume.restrict Ω)` via Hölder's inequality.
- **Non-vacuity (`euclidean_finTwo_nonvacuity_witness`)**:
  - `euclidean_finTwo_nonvacuity_witness`: joint non-degenerate instantiation
    of Lagrange–Urysohn interpolation, `RKHS` Riesz representation, `continuousKernelIntegralCLM`,
    `composedFunctional`, and `subsetIntegralFunctional` on the closed unit disk in
    `EuclideanSpace ℝ (Fin 2)`.

## Source correspondence

- `FDR.tex`, Section 1 (`lines 176–189`) and Section 2
  (`lines 221–253`).

## Formalization Notes

- **Section 1, Lagrange–Urysohn basis numerator (`FDR.tex`, line 178)**: the source writes
  $f_j(x) = d(x, x_j) / (d(x, x_j) + \mathrm{dist}(x, E_j))$ with $d(x, x_j)$ in the numerator
  instead of $\mathrm{dist}(x, E_j)$. This inverts the Kronecker delta at distinct nodes (giving
  $f_j(x_j) = 0$ and $f_j(x_i) = 1$ for $i \ne j$, witnessed by
  `Papers.arxiv_2609_11960.literalInterpolantTerm_finTwo_unitIcc`), and for $n = 1$ the set $E_0$
  is empty so the corrected basis term is the constant function $1$. Replacing the numerator with
  $\mathrm{dist}(x, E_j)$ for $2 \le n$ and using $1$ for $n = 1$ yields the intended continuous
  interpolant (`Papers.arxiv_2609_11960.lagrangeUrysohnTerm`).
-/

@[expose] public section

noncomputable section

open InnerProductSpace MeasureTheory
open scoped BigOperators ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2609_11960

/-! ### Section 1: $C(\Omega)$ Lagrange–Urysohn interpolation -/

section LagrangeUrysohn

/-- Inverted-numerator metric basis function
`dist z (x j) / (dist z (x j) + Metric.infDist z (x '' {i | i ≠ j}))`, which evaluates to `0` at
`x j` and to `1` at `x i` for `i ≠ j` when nodes are distinct. -/
def literalInterpolantTerm {α : Type*} [MetricSpace α] {n : ℕ}
    (x : Fin n → α) (j : Fin n) (z : α) : ℝ :=
  dist z (x j) / (dist z (x j) + Metric.infDist z (x '' {i | i ≠ j}))

/-- Definitional unfolding of `Papers.arxiv_2609_11960.literalInterpolantTerm`. -/
theorem literalInterpolantTerm_def {α : Type*} [MetricSpace α] {n : ℕ}
    (x : Fin n → α) (j : Fin n) (z : α) :
    literalInterpolantTerm x j z =
      dist z (x j) / (dist z (x j) + Metric.infDist z (x '' {i | i ≠ j})) := rfl

/-- Counterexample on `[0, 1]` with `x = ![0, 1]` and `ξ = ![1, 0]` showing that
`literalInterpolantTerm` evaluates to `0 ≠ 1` at `x 0`, to `1 ≠ 0` at `x 1`, and produces an
interpolant sum equal to `0 ≠ ξ 0` at `x 0`. -/
theorem literalInterpolantTerm_finTwo_unitIcc :
    let Ω : Set ℝ := Set.Icc 0 1
    let x : Fin 2 → Ω := ![⟨0, Set.left_mem_Icc.mpr zero_le_one⟩,
      ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩]
    let ξ : Fin 2 → ℝ := ![1, 0]
    literalInterpolantTerm x 0 (x 0) = 0 ∧
      literalInterpolantTerm x 0 (x 0) ≠ 1 ∧
      literalInterpolantTerm x 0 (x 1) = 1 ∧
      literalInterpolantTerm x 0 (x 1) ≠ 0 ∧
      (∑ j : Fin 2, ξ j * literalInterpolantTerm x j (x 0)) = 0 ∧
      (∑ j : Fin 2, ξ j * literalInterpolantTerm x j (x 0)) ≠ ξ 0 := by
  intro Ω x ξ
  have hE0 : x '' {i : Fin 2 | i ≠ 0} = {x 1} := by
    ext y
    constructor
    · rintro ⟨i, hi, rfl⟩
      fin_cases i
      · exact (hi rfl).elim
      · simp
    · intro hy
      refine ⟨1, by decide, ?_⟩
      simpa using hy.symm
  have hd : dist (x 1) (x 0) = 1 := by
    simp [x, Subtype.dist_eq]
  have h00 : literalInterpolantTerm x 0 (x 0) = 0 := by
    simp [literalInterpolantTerm, dist_self]
  have h01 : literalInterpolantTerm x 0 (x 1) = 1 := by
    rw [literalInterpolantTerm, hE0, Metric.infDist_singleton, dist_self, add_zero, hd, div_one]
  have hsum : (∑ j : Fin 2, ξ j * literalInterpolantTerm x j (x 0)) = 0 := by
    simp [Fin.sum_univ_two, ξ, h00]
  refine ⟨h00, by norm_num [h00], h01, by norm_num [h01], hsum, ?_⟩
  simp [hsum, ξ]

/-- Strict positivity of the Lagrange–Urysohn denominator
`dist z (x j) + Metric.infDist z (x '' {i | i ≠ j})` when `2 ≤ n` and `x` is injective. -/
theorem lagrangeUrysohnDenom_pos {α : Type*} [MetricSpace α] {n : ℕ}
    (hn : 2 ≤ n) {x : Fin n → α} (hx : Function.Injective x) (j : Fin n) (z : α) :
    0 < dist z (x j) + Metric.infDist z (x '' {i | i ≠ j}) := by
  have hne_fin : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  obtain ⟨i, hij⟩ := exists_ne j
  let E : Set α := x '' {k : Fin n | k ≠ j}
  have hE_ne : E.Nonempty := ⟨x i, i, hij, rfl⟩
  have hE_closed : IsClosed E := ((Set.toFinite _).image x).isClosed
  have h1 : 0 ≤ dist z (x j) := dist_nonneg
  have h2 : 0 ≤ Metric.infDist z E := Metric.infDist_nonneg
  by_contra hle
  push Not at hle
  have hdz : dist z (x j) = 0 := by linarith
  have hinf : Metric.infDist z E = 0 := by linarith
  have hzx : z = x j := dist_eq_zero.mp hdz
  have hzE : z ∈ E := (hE_closed.mem_iff_infDist_zero hE_ne).mpr hinf
  rcases hzE with ⟨k, hkj, hkx⟩
  exact hkj (hx (hkx.trans hzx))

/-- Corrected continuous Lagrange–Urysohn basis function at node `j`: constant `1` when `n = 1`,
and `Metric.infDist z (x '' {i | i ≠ j}) / (dist z (x j) + Metric.infDist z (x '' {i | i ≠ j}))`
when `2 ≤ n`. -/
def lagrangeUrysohnTerm {α : Type*} [MetricSpace α] {n : ℕ}
    (x : Fin n → α) (hx : Function.Injective x) (j : Fin n) : C(α, ℝ) :=
  if hn : n = 1 then
    1
  else
    { toFun := fun z ↦
        Metric.infDist z (x '' {i | i ≠ j}) /
          (dist z (x j) + Metric.infDist z (x '' {i | i ≠ j}))
      continuous_toFun := by
        have hn2 : 2 ≤ n := by have hj := j.isLt; omega
        refine Continuous.div (Metric.continuous_infDist_pt _) ?_ fun z ↦ ?_
        · exact (continuous_id.dist continuous_const).add (Metric.continuous_infDist_pt _)
        · exact (lagrangeUrysohnDenom_pos hn2 hx j z).ne' }

/-- Definitional equation for `Papers.arxiv_2609_11960.lagrangeUrysohnTerm`. -/
theorem lagrangeUrysohnTerm_def {α : Type*} [MetricSpace α] {n : ℕ}
    (x : Fin n → α) (hx : Function.Injective x) (j : Fin n) :
    lagrangeUrysohnTerm x hx j =
      if hn : n = 1 then
        1
      else
        { toFun := fun z ↦
            Metric.infDist z (x '' {i | i ≠ j}) /
              (dist z (x j) + Metric.infDist z (x '' {i | i ≠ j}))
          continuous_toFun := by
            have hn2 : 2 ≤ n := by have hj := j.isLt; omega
            refine Continuous.div (Metric.continuous_infDist_pt _) ?_ fun z ↦ ?_
            · exact (continuous_id.dist continuous_const).add (Metric.continuous_infDist_pt _)
            · exact (lagrangeUrysohnDenom_pos hn2 hx j z).ne' } := rfl

/-- Pointwise evaluation formula for `Papers.arxiv_2609_11960.lagrangeUrysohnTerm` as an `if`
expression distinguishing `n = 1` from `2 ≤ n`. -/
theorem lagrangeUrysohnTerm_apply_eq_ite {α : Type*} [MetricSpace α] {n : ℕ}
    (x : Fin n → α) (hx : Function.Injective x) (j : Fin n) (z : α) :
    lagrangeUrysohnTerm x hx j z =
      if n = 1 then 1
      else
        Metric.infDist z (x '' {i | i ≠ j}) /
          (dist z (x j) + Metric.infDist z (x '' {i | i ≠ j})) := by
  by_cases hn : n = 1
  · simp [lagrangeUrysohnTerm, hn]
  · simp [lagrangeUrysohnTerm, hn]

/-- Each `lagrangeUrysohnTerm x hx j` evaluates to `1` at its own node `x j`. -/
@[simp, grind =]
theorem lagrangeUrysohnTerm_apply_self {α : Type*} [MetricSpace α] {n : ℕ}
    (x : Fin n → α) (hx : Function.Injective x) (j : Fin n) :
    lagrangeUrysohnTerm x hx j (x j) = 1 := by
  rw [lagrangeUrysohnTerm_apply_eq_ite]
  split_ifs with hn
  · rfl
  · have hn2 : 2 ≤ n := by have hj := j.isLt; omega
    have hpos : 0 < Metric.infDist (x j) (x '' {i | i ≠ j}) := by
      simpa [dist_self] using lagrangeUrysohnDenom_pos hn2 hx j (x j)
    rw [dist_self, zero_add, div_self hpos.ne']

/-- Each `lagrangeUrysohnTerm x hx j` vanishes at every other node `x i` (`i ≠ j`). -/
@[simp]
theorem lagrangeUrysohnTerm_apply_ne {α : Type*} [MetricSpace α] {n : ℕ}
    (x : Fin n → α) (hx : Function.Injective x) {i j : Fin n} (hij : i ≠ j) :
    lagrangeUrysohnTerm x hx j (x i) = 0 := by
  rw [lagrangeUrysohnTerm_apply_eq_ite]
  split_ifs with hn
  · subst hn
    exact (hij (Subsingleton.elim i j)).elim
  · have hmem : x i ∈ x '' {k : Fin n | k ≠ j} := ⟨i, hij, rfl⟩
    rw [Metric.infDist_zero_of_mem hmem, zero_div]

/-- Nonnegativity of `Papers.arxiv_2609_11960.lagrangeUrysohnTerm`. -/
theorem lagrangeUrysohnTerm_nonneg {α : Type*} [MetricSpace α] {n : ℕ}
    (x : Fin n → α) (hx : Function.Injective x) (j : Fin n) (z : α) :
    0 ≤ lagrangeUrysohnTerm x hx j z := by
  rw [lagrangeUrysohnTerm_apply_eq_ite]
  split_ifs
  · exact zero_le_one
  · exact div_nonneg Metric.infDist_nonneg (add_nonneg dist_nonneg Metric.infDist_nonneg)

/-- Upper bound `lagrangeUrysohnTerm x hx j z ≤ 1`. -/
theorem lagrangeUrysohnTerm_le_one {α : Type*} [MetricSpace α] {n : ℕ}
    (x : Fin n → α) (hx : Function.Injective x) (j : Fin n) (z : α) :
    lagrangeUrysohnTerm x hx j z ≤ 1 := by
  rw [lagrangeUrysohnTerm_apply_eq_ite]
  split_ifs with hn
  · exact le_rfl
  · have hn2 : 2 ≤ n := by have hj := j.isLt; omega
    have hpos := lagrangeUrysohnDenom_pos hn2 hx j z
    rw [div_le_one hpos]
    exact le_add_of_nonneg_left dist_nonneg

/-- Continuous Lagrange–Urysohn interpolant `∑ j, ξ j • lagrangeUrysohnTerm x hx j` in
`C(α, ℝ)` taking values `ξ j` at distinct nodes `x j`. -/
def lagrangeUrysohnInterpolant {α : Type*} [MetricSpace α] {n : ℕ}
    (x : Fin n → α) (hx : Function.Injective x) (ξ : Fin n → ℝ) : C(α, ℝ) :=
  ∑ j : Fin n, ξ j • lagrangeUrysohnTerm x hx j

/-- Definitional equation for `Papers.arxiv_2609_11960.lagrangeUrysohnInterpolant`. -/
theorem lagrangeUrysohnInterpolant_def {α : Type*} [MetricSpace α] {n : ℕ}
    (x : Fin n → α) (hx : Function.Injective x) (ξ : Fin n → ℝ) :
    lagrangeUrysohnInterpolant x hx ξ = ∑ j : Fin n, ξ j • lagrangeUrysohnTerm x hx j := rfl

/-- Pointwise evaluation formula for `Papers.arxiv_2609_11960.lagrangeUrysohnInterpolant`. -/
theorem lagrangeUrysohnInterpolant_apply {α : Type*} [MetricSpace α] {n : ℕ}
    (x : Fin n → α) (hx : Function.Injective x) (ξ : Fin n → ℝ) (z : α) :
    lagrangeUrysohnInterpolant x hx ξ z = ∑ j : Fin n, ξ j * lagrangeUrysohnTerm x hx j z := by
  simp [lagrangeUrysohnInterpolant]

/-- Interpolation property: `lagrangeUrysohnInterpolant x hx ξ (x i) = ξ i` for all `i`. -/
@[simp]
theorem lagrangeUrysohnInterpolant_apply_node {α : Type*} [MetricSpace α] {n : ℕ}
    (x : Fin n → α) (hx : Function.Injective x) (ξ : Fin n → ℝ) (i : Fin n) :
    lagrangeUrysohnInterpolant x hx ξ (x i) = ξ i := by
  rw [lagrangeUrysohnInterpolant_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [lagrangeUrysohnTerm_apply_ne x hx hji.symm]
  · intro hi
    exact (hi (Finset.mem_univ i)).elim

/-- On a compact subset `Ω` of Euclidean space, point evaluation
`ContinuousMap.evalCLM ℝ x : StrongDual ℝ C(↥Ω, ℝ)` is a continuous linear functional of
operator norm `1` with respect to the supremum norm. -/
theorem compactSubset_evalCLM_norm {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsCompact Ω) (x : ↥Ω) :
    have : CompactSpace ↥Ω := isCompact_iff_compactSpace.mp hΩ
    ‖(ContinuousMap.evalCLM ℝ x : StrongDual ℝ C(↥Ω, ℝ))‖ = 1 := by
  have : CompactSpace ↥Ω := isCompact_iff_compactSpace.mp hΩ
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ ?_
    simpa [one_mul] using f.norm_coe_le_norm x
  · have hnorm1 : ‖(1 : C(↥Ω, ℝ))‖ = 1 := by
      have : Nonempty ↥Ω := ⟨x⟩
      exact norm_one
    have hle := ContinuousLinearMap.le_opNorm (ContinuousMap.evalCLM ℝ x : StrongDual ℝ C(↥Ω, ℝ))
      (1 : C(↥Ω, ℝ))
    simpa [hnorm1] using hle

/-- Specialization of Lagrange–Urysohn interpolation to a compact subset
`Ω : Set (EuclideanSpace ℝ (Fin d))`: `lagrangeUrysohnInterpolant x hx ξ` satisfies
`ContinuousMap.evalCLM ℝ (x j) f = ξ j` for every node `j` and has supremum norm at most
`∑ j, |ξ j|`. -/
theorem lagrangeUrysohnInterpolant_compact_euclidean {d n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsCompact Ω)
    {x : Fin n → ↥Ω} (hx : Function.Injective x) (ξ : Fin n → ℝ) :
    have : CompactSpace ↥Ω := isCompact_iff_compactSpace.mp hΩ
    (∀ j : Fin n,
      ContinuousMap.evalCLM ℝ (x j) (lagrangeUrysohnInterpolant x hx ξ) = ξ j) ∧
      ‖lagrangeUrysohnInterpolant x hx ξ‖ ≤ ∑ j : Fin n, |ξ j| := by
  have : CompactSpace ↥Ω := isCompact_iff_compactSpace.mp hΩ
  refine ⟨fun j ↦ ?_, ?_⟩
  · simp
  · rw [ContinuousMap.norm_le _ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)]
    intro z
    rw [lagrangeUrysohnInterpolant_apply, Real.norm_eq_abs]
    calc
      |∑ j : Fin n, ξ j * lagrangeUrysohnTerm x hx j z|
        ≤ ∑ j : Fin n, |ξ j * lagrangeUrysohnTerm x hx j z| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : Fin n, |ξ j| * lagrangeUrysohnTerm x hx j z := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [abs_mul, abs_of_nonneg (lagrangeUrysohnTerm_nonneg x hx j z)]
      _ ≤ ∑ j : Fin n, |ξ j| := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        exact mul_le_of_le_one_right (abs_nonneg _) (lagrangeUrysohnTerm_le_one x hx j z)

end LagrangeUrysohn

/-! ### Section 1: RKHS evaluation functional and Riesz representer -/

section RKHSRiesz

variable {Ω : Type*} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [RKHS ℝ H Ω ℝ]

/-- Point evaluation `RKHS.eval H x : StrongDual ℝ H` is given by the real inner product with
`RKHS.kerFun H x 1`. -/
theorem rkhsEval_apply_eq_inner (x : Ω) (f : H) :
    (RKHS.eval H x : StrongDual ℝ H) f = ⟪f, RKHS.kerFun H x 1⟫_ℝ := by
  simp [RKHS.inner_kerFun]

/-- Uniqueness of the Riesz representer of point evaluation in a real scalar RKHS:
there exists a unique `k_x : H` (namely `RKHS.kerFun H x 1`) such that
`f x = ⟪f, k_x⟫_ℝ` for all `f : H`. -/
theorem rkhsEval_existsUnique_representer (x : Ω) :
    ∃! k_x : H, ∀ f : H, f x = ⟪f, k_x⟫_ℝ := by
  refine ⟨RKHS.kerFun H x 1, fun f ↦ ?_, fun k' hk' ↦ ?_⟩
  · simp [RKHS.inner_kerFun]
  · refine ext_inner_left ℝ fun f ↦ ?_
    rw [← hk' f]
    simp [RKHS.inner_kerFun]

/-- Uniqueness characterization: any `k_x : H` satisfying `∀ f : H, f x = ⟪f, k_x⟫_ℝ` equals
`RKHS.kerFun H x 1`. -/
theorem rkhsEval_representer_eq_kerFun {x : Ω} {k_x : H}
    (hk : ∀ f : H, f x = ⟪f, k_x⟫_ℝ) :
    k_x = RKHS.kerFun H x 1 := by
  refine ext_inner_left ℝ fun f ↦ ?_
  rw [← hk f]
  simp [RKHS.inner_kerFun]

/-- `RKHS.eval H x : StrongDual ℝ H` equals the image of `RKHS.kerFun H x 1` under the Fréchet–Riesz
isometry `InnerProductSpace.toDual ℝ H`. -/
theorem rkhsEval_eq_toDual_kerFun (x : Ω) :
    (RKHS.eval H x : StrongDual ℝ H) = InnerProductSpace.toDual ℝ H (RKHS.kerFun H x 1) := by
  ext f
  simp [InnerProductSpace.toDual_apply_apply]

/-- Symmetry of the scalar reproducing kernel `(RKHS.kernel H x y) 1` on a real scalar RKHS. -/
theorem rkhsKernel_symm (x y : Ω) :
    (RKHS.kernel H x y) 1 = (RKHS.kernel H y x) 1 := by
  have h1 : (RKHS.kernel H x y) 1 = ⟪RKHS.kerFun H y 1, RKHS.kerFun H x 1⟫_ℝ := by
    rw [← RKHS.kerFun_apply H y 1 x]
    simp
  have h2 : (RKHS.kernel H y x) 1 = ⟪RKHS.kerFun H x 1, RKHS.kerFun H y 1⟫_ℝ := by
    rw [← RKHS.kerFun_apply H x 1 y]
    simp
  rw [h1, h2, real_inner_comm]

/-- Identification `k(x, y) := k_x(y) = (RKHS.kernel H x y) 1` for the Riesz representer
`k_x := RKHS.kerFun H x 1`. -/
theorem rkhsKerFun_one_apply_eq_kernel (x y : Ω) :
    (RKHS.kerFun H x 1) y = (RKHS.kernel H x y) 1 := by
  rw [RKHS.kerFun_apply, rkhsKernel_symm]

end RKHSRiesz

/-! ### Section 2, Examples 1–3: Integral operators and linear functionals on $L^p(\Omega)$ -/

section LpBounds

/-- Any `f ∈ Lp ℝ p (volume.restrict Ω)` (`1 ≤ p ≤ ∞`) on a compact set `Ω` is integrable on every
subset `s ⊆ Ω` with respect to `volume.restrict Ω`. -/
theorem integrableOn_Lp_subset_compact {d : ℕ}
    {Ω s : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsCompact Ω) (hs : s ⊆ Ω)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (f : Lp ℝ p (volume.restrict Ω)) :
    IntegrableOn (f : EuclideanSpace ℝ (Fin d) → ℝ) s (volume.restrict Ω) := by
  have hle : (volume.restrict Ω) s ≤ volume Ω :=
    (Measure.restrict_le_self s).trans (measure_mono hs)
  have hμs : (volume.restrict Ω) s ≠ ∞ :=
    ne_top_of_le_ne_top hΩ.measure_lt_top.ne hle
  exact integrableOn_Lp_of_measure_ne_top f hp hμs

/-- Hölder / $L^1$–$L^p$ comparison bound on measurable subsets `s ⊆ Ω` of a compact set `Ω`:
`∫ y in s, ‖f y‖ ≤ (volume.real s) ^ (1 - p.toReal⁻¹) * ‖f‖`. -/
theorem setIntegral_norm_Lp_le {d : ℕ}
    {Ω s : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsCompact Ω) (hs_meas : MeasurableSet s)
    (hs_sub : s ⊆ Ω) {p : ℝ≥0∞} (hp : 1 ≤ p) (f : Lp ℝ p (volume.restrict Ω)) :
    ∫ y in s, ‖(f : EuclideanSpace ℝ (Fin d) → ℝ) y‖ ≤
      (volume.real s) ^ (1 - p.toReal⁻¹) * ‖f‖ := by
  let μ : Measure (EuclideanSpace ℝ (Fin d)) := volume.restrict Ω
  have hμs_eq : μ.restrict s = volume.restrict s := by
    rw [Measure.restrict_restrict hs_meas, Set.inter_eq_left.mpr hs_sub]
  have hs_lt : volume s < ∞ := (measure_mono hs_sub).trans_lt hΩ.measure_lt_top
  have h_int : Integrable (f : EuclideanSpace ℝ (Fin d) → ℝ) (volume.restrict s) := by
    rw [← hμs_eq]
    exact integrableOn_Lp_subset_compact hΩ hs_sub hp f
  have h1_lt_top : eLpNorm (f : EuclideanSpace ℝ (Fin d) → ℝ) 1 (volume.restrict s) < ∞ :=
    (memLp_one_iff_integrable.mpr h_int).eLpNorm_lt_top
  have h_meas : AEStronglyMeasurable (f : EuclideanSpace ℝ (Fin d) → ℝ) (volume.restrict s) :=
    (Lp.aestronglyMeasurable f).mono_measure (by rw [← hμs_eq]; exact Measure.restrict_le_self)
  have h_holder :=
    eLpNorm_le_eLpNorm_mul_rpow_measure_univ
      (μ := volume.restrict s) (f := (f : EuclideanSpace ℝ (Fin d) → ℝ)) hp h_meas
  have h_norm_int :
      ∫ y in s, ‖(f : EuclideanSpace ℝ (Fin d) → ℝ) y‖ =
        (eLpNorm (f : EuclideanSpace ℝ (Fin d) → ℝ) 1 (volume.restrict s)).toReal := by
    rw [integral_norm_eq_lintegral_eNorm h_meas, eLpNorm_one_eq_lintegral_eNorm h_meas]
  have h_sub_le :
      eLpNorm (f : EuclideanSpace ℝ (Fin d) → ℝ) p (volume.restrict s) ≤
        eLpNorm (f : EuclideanSpace ℝ (Fin d) → ℝ) p μ := by
    rw [← hμs_eq]
    exact eLpNorm_mono_measure _ Measure.restrict_le_self
  have h_rhs_ne_top :
      eLpNorm (f : EuclideanSpace ℝ (Fin d) → ℝ) p μ *
          (volume.restrict s Set.univ) ^ (1 / (1 : ℝ≥0∞).toReal - 1 / p.toReal) ≠ ∞ := by
    refine ENNReal.mul_ne_top (Lp.eLpNorm_ne_top f) ?_
    have hle0 : 0 ≤ 1 / (1 : ℝ≥0∞).toReal - 1 / p.toReal := by
      simp only [ENNReal.toReal_one, div_one, one_div, sub_nonneg]
      rcases eq_or_ne p ∞ with rfl | hp_top
      · simp
      · have hp1 : 1 ≤ p.toReal := by
          simpa using ENNReal.toReal_mono hp_top hp
        exact inv_le_one_of_one_le₀ hp1
    simpa [Measure.restrict_apply_univ] using (ENNReal.rpow_lt_top_of_nonneg hle0 hs_lt.ne).ne
  have h_toReal :
      (eLpNorm (f : EuclideanSpace ℝ (Fin d) → ℝ) 1 (volume.restrict s)).toReal ≤
        (eLpNorm (f : EuclideanSpace ℝ (Fin d) → ℝ) p μ *
          (volume.restrict s Set.univ) ^ (1 / (1 : ℝ≥0∞).toReal - 1 / p.toReal)).toReal :=
    ENNReal.toReal_mono h_rhs_ne_top
      (h_holder.trans (mul_le_mul_of_nonneg_right h_sub_le bot_le))
  rw [h_norm_int]
  refine h_toReal.trans_eq ?_
  rw [ENNReal.toReal_mul, ← Lp.norm_def, Measure.restrict_apply_univ, ← ENNReal.toReal_rpow]
  simp only [ENNReal.toReal_one, div_one, one_div, Measure.real_def]
  rw [mul_comm]

end LpBounds

/-! ### Section 2, Example 1: Continuous-kernel integral operator on $L^p(\Omega)$ -/

section ContinuousKernelIntegral

/-- Zero-extension `k_ext x y` of a continuous kernel `k : C(↥Ω × ↥Ω, ℝ)` outside `Ω`. -/
def continuousKernelExt {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (k : C(↥Ω × ↥Ω, ℝ)) (x : ↥Ω) (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  @dite ℝ (y ∈ Ω) (Classical.propDecidable _) (fun hy ↦ k (x, ⟨y, hy⟩)) (fun _ ↦ 0)

/-- Definitional unfolding of `Papers.arxiv_2609_11960.continuousKernelExt`. -/
theorem continuousKernelExt_def {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (k : C(↥Ω × ↥Ω, ℝ)) (x : ↥Ω) (y : EuclideanSpace ℝ (Fin d)) :
    continuousKernelExt Ω k x y =
      @dite ℝ (y ∈ Ω) (Classical.propDecidable _) (fun hy ↦ k (x, ⟨y, hy⟩)) (fun _ ↦ 0) := rfl

/-- Evaluation of `Papers.arxiv_2609_11960.continuousKernelExt` inside `Ω`. -/
@[simp, grind =]
theorem continuousKernelExt_of_mem {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (k : C(↥Ω × ↥Ω, ℝ)) (x : ↥Ω) {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ Ω) :
    continuousKernelExt Ω k x y = k (x, ⟨y, hy⟩) := by
  dsimp [continuousKernelExt]
  split_ifs
  rfl

/-- Evaluation of `Papers.arxiv_2609_11960.continuousKernelExt` outside `Ω`. -/
@[simp, grind =]
theorem continuousKernelExt_of_notMem {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (k : C(↥Ω × ↥Ω, ℝ)) (x : ↥Ω) {y : EuclideanSpace ℝ (Fin d)} (hy : y ∉ Ω) :
    continuousKernelExt Ω k x y = 0 := by
  dsimp [continuousKernelExt]
  split_ifs
  rfl

private theorem continuousKernelExt_aestronglyMeasurable {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsCompact Ω)
    (k : C(↥Ω × ↥Ω, ℝ)) (x : ↥Ω) :
    AEStronglyMeasurable (continuousKernelExt Ω k x) (volume.restrict Ω) := by
  have hcont_on : ContinuousOn (continuousKernelExt Ω k x) Ω := by
    rw [continuousOn_iff_continuous_domRestrict]
    have heq : Ω.domRestrict (continuousKernelExt Ω k x) = fun y : ↥Ω ↦ k (x, y) := by
      ext y
      exact continuousKernelExt_of_mem k x y.2
    rw [heq]
    exact k.continuous.comp (continuous_const.prodMk continuous_id)
  exact hcont_on.aestronglyMeasurable hΩ.isClosed.measurableSet

private theorem continuousKernelExt_norm_le {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsCompact Ω)
    (k : C(↥Ω × ↥Ω, ℝ)) (x : ↥Ω) (y : EuclideanSpace ℝ (Fin d)) :
    have : CompactSpace ↥Ω := isCompact_iff_compactSpace.mp hΩ
    ‖continuousKernelExt Ω k x y‖ ≤ ‖k‖ := by
  have : CompactSpace ↥Ω := isCompact_iff_compactSpace.mp hΩ
  by_cases hy : y ∈ Ω
  · rw [continuousKernelExt_of_mem k x hy]
    exact k.norm_coe_le_norm (x, ⟨y, hy⟩)
  · rw [continuousKernelExt_of_notMem k x hy, norm_zero]
    exact norm_nonneg k

private theorem integrable_continuousKernelExt_mul {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsCompact Ω) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (k : C(↥Ω × ↥Ω, ℝ)) (x : ↥Ω) (f : Lp ℝ p (volume.restrict Ω)) :
    Integrable (fun y ↦ continuousKernelExt Ω k x y * (f : EuclideanSpace ℝ (Fin d) → ℝ) y)
      (volume.restrict Ω) := by
  have : CompactSpace ↥Ω := isCompact_iff_compactSpace.mp hΩ
  have hf_int : Integrable (f : EuclideanSpace ℝ (Fin d) → ℝ) (volume.restrict Ω) := by
    rw [← integrableOn_univ]
    exact integrableOn_Lp_of_measure_ne_top f Fact.out (by simpa using hΩ.measure_lt_top.ne)
  exact hf_int.bdd_mul (continuousKernelExt_aestronglyMeasurable hΩ k x)
    (ae_of_all _ fun y ↦ continuousKernelExt_norm_le hΩ k x y)

/-- Continuity of `x ↦ ∫ y in Ω, continuousKernelExt Ω k x y * f y` on compact `Ω` by dominated
convergence. -/
theorem continuous_continuousKernelIntegral {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsCompact Ω) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (k : C(↥Ω × ↥Ω, ℝ)) (f : Lp ℝ p (volume.restrict Ω)) :
    Continuous fun x : ↥Ω ↦
      ∫ y in Ω, continuousKernelExt Ω k x y * (f : EuclideanSpace ℝ (Fin d) → ℝ) y := by
  have : CompactSpace ↥Ω := isCompact_iff_compactSpace.mp hΩ
  have hf_int : Integrable (f : EuclideanSpace ℝ (Fin d) → ℝ) (volume.restrict Ω) := by
    rw [← integrableOn_univ]
    exact integrableOn_Lp_of_measure_ne_top f Fact.out (by simpa using hΩ.measure_lt_top.ne)
  refine continuous_of_dominated
    (fun x ↦ (continuousKernelExt_aestronglyMeasurable hΩ k x).mul (Lp.aestronglyMeasurable f))
    (fun x ↦ ae_of_all _ fun y ↦ ?_)
    (hf_int.norm.const_mul ‖k‖)
    (ae_of_all _ fun y ↦ ?_)
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (continuousKernelExt_norm_le hΩ k x y) (norm_nonneg _)
  · by_cases hy : y ∈ Ω
    · simp_rw [continuousKernelExt_of_mem k _ hy]
      exact (k.continuous.comp (continuous_id.prodMk continuous_const)).mul continuous_const
    · simp_rw [continuousKernelExt_of_notMem k _ hy, zero_mul]
      exact continuous_const

/-- Continuous function `x ↦ ∫ y in Ω, continuousKernelExt Ω k x y * f y` on `↥Ω` associated with
`f ∈ Lp ℝ p (volume.restrict Ω)`. -/
def continuousKernelIntegralMap {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsCompact Ω) {p : ℝ≥0∞} [Fact (1 ≤ p)] (k : C(↥Ω × ↥Ω, ℝ))
    (f : Lp ℝ p (volume.restrict Ω)) : C(↥Ω, ℝ) where
  toFun := fun x ↦
    ∫ y in Ω, continuousKernelExt Ω k x y * (f : EuclideanSpace ℝ (Fin d) → ℝ) y
  continuous_toFun := continuous_continuousKernelIntegral hΩ k f

/-- Pointwise evaluation of `Papers.arxiv_2609_11960.continuousKernelIntegralMap`. -/
@[simp, grind =]
theorem continuousKernelIntegralMap_apply {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsCompact Ω) {p : ℝ≥0∞} [Fact (1 ≤ p)] (k : C(↥Ω × ↥Ω, ℝ))
    (f : Lp ℝ p (volume.restrict Ω)) (x : ↥Ω) :
    continuousKernelIntegralMap hΩ k f x =
      ∫ y in Ω, continuousKernelExt Ω k x y * (f : EuclideanSpace ℝ (Fin d) → ℝ) y := rfl

/-- Pointwise supremum bound on `continuousKernelIntegralMap hΩ k f`. -/
theorem norm_continuousKernelIntegralMap_apply_le {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsCompact Ω) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (k : C(↥Ω × ↥Ω, ℝ)) (f : Lp ℝ p (volume.restrict Ω)) (x : ↥Ω) :
    have : CompactSpace ↥Ω := isCompact_iff_compactSpace.mp hΩ
    ‖continuousKernelIntegralMap hΩ k f x‖ ≤
      ‖k‖ * (volume.real Ω) ^ (1 - p.toReal⁻¹) * ‖f‖ := by
  have : CompactSpace ↥Ω := isCompact_iff_compactSpace.mp hΩ
  rw [continuousKernelIntegralMap_apply]
  calc
    ‖∫ y in Ω, continuousKernelExt Ω k x y * (f : EuclideanSpace ℝ (Fin d) → ℝ) y‖
      ≤ ∫ y in Ω, ‖continuousKernelExt Ω k x y * (f : EuclideanSpace ℝ (Fin d) → ℝ) y‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ y in Ω, ‖k‖ * ‖(f : EuclideanSpace ℝ (Fin d) → ℝ) y‖ := by
      refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) ?_
        (ae_of_all _ fun y ↦ ?_)
      · have hf_int : Integrable (f : EuclideanSpace ℝ (Fin d) → ℝ) (volume.restrict Ω) := by
          rw [← integrableOn_univ]
          exact integrableOn_Lp_of_measure_ne_top f Fact.out (by simpa using hΩ.measure_lt_top.ne)
        exact hf_int.norm.const_mul ‖k‖
      · dsimp only
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (continuousKernelExt_norm_le hΩ k x y) (norm_nonneg _)
    _ = ‖k‖ * ∫ y in Ω, ‖(f : EuclideanSpace ℝ (Fin d) → ℝ) y‖ := by
      rw [integral_const_mul]
    _ ≤ ‖k‖ * ((volume.real Ω) ^ (1 - p.toReal⁻¹) * ‖f‖) :=
      mul_le_mul_of_nonneg_left
        (setIntegral_norm_Lp_le hΩ hΩ.isClosed.measurableSet Set.Subset.rfl Fact.out f)
        (norm_nonneg k)
    _ = ‖k‖ * (volume.real Ω) ^ (1 - p.toReal⁻¹) * ‖f‖ := by
      rw [mul_assoc]

/-- Continuous-kernel integral operator `K : X →L[ℝ] C(↥Ω, ℝ)` defined on any subspace
`X ≤ Lp ℝ p (volume.restrict Ω)` (`1 ≤ p ≤ ∞`) by
`(K f) x = ∫ y in Ω, k_ext x y * f y`. -/
def continuousKernelIntegralCLM {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsCompact Ω) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (X : Submodule ℝ (Lp ℝ p (volume.restrict Ω))) (k : C(↥Ω × ↥Ω, ℝ)) :
    X →L[ℝ] C(↥Ω, ℝ) :=
  let _ : CompactSpace ↥Ω := isCompact_iff_compactSpace.mp hΩ
  let K_lin : X →ₗ[ℝ] C(↥Ω, ℝ) :=
    { toFun := fun f ↦ continuousKernelIntegralMap hΩ k (f : Lp ℝ p (volume.restrict Ω))
      map_add' := fun f g ↦ by
        refine ContinuousMap.ext fun x ↦ ?_
        change (∫ y in Ω, continuousKernelExt Ω k x y *
            ((↑(f + g) : Lp ℝ p (volume.restrict Ω)) : EuclideanSpace ℝ (Fin d) → ℝ) y) =
          (∫ y in Ω, continuousKernelExt Ω k x y * (f : EuclideanSpace ℝ (Fin d) → ℝ) y) +
            (∫ y in Ω, continuousKernelExt Ω k x y * (g : EuclideanSpace ℝ (Fin d) → ℝ) y)
        have hfg :
            (fun y ↦ continuousKernelExt Ω k x y *
              ((↑(f + g) : Lp ℝ p (volume.restrict Ω)) : EuclideanSpace ℝ (Fin d) → ℝ) y) =ᵐ[
                volume.restrict Ω]
              fun y ↦ continuousKernelExt Ω k x y * (f : EuclideanSpace ℝ (Fin d) → ℝ) y +
                continuousKernelExt Ω k x y * (g : EuclideanSpace ℝ (Fin d) → ℝ) y := by
          filter_upwards [Lp.coeFn_add (f : Lp ℝ p (volume.restrict Ω)) g] with y hy
          simp only [Submodule.coe_add, hy, Pi.add_apply, mul_add]
        have hf_int := integrable_continuousKernelExt_mul hΩ k x (f : Lp ℝ p (volume.restrict Ω))
        have hg_int := integrable_continuousKernelExt_mul hΩ k x (g : Lp ℝ p (volume.restrict Ω))
        rw [integral_congr_ae hfg]
        exact integral_add hf_int hg_int
      map_smul' := fun c f ↦ by
        refine ContinuousMap.ext fun x ↦ ?_
        change (∫ y in Ω, continuousKernelExt Ω k x y *
            ((↑(c • f) : Lp ℝ p (volume.restrict Ω)) : EuclideanSpace ℝ (Fin d) → ℝ) y) =
          c * ∫ y in Ω, continuousKernelExt Ω k x y * (f : EuclideanSpace ℝ (Fin d) → ℝ) y
        have hcf :
            (fun y ↦ continuousKernelExt Ω k x y *
              ((↑(c • f) : Lp ℝ p (volume.restrict Ω)) : EuclideanSpace ℝ (Fin d) → ℝ) y) =ᵐ[
                volume.restrict Ω]
              fun y ↦ c * (continuousKernelExt Ω k x y *
                (f : EuclideanSpace ℝ (Fin d) → ℝ) y) := by
          filter_upwards [Lp.coeFn_smul c (f : Lp ℝ p (volume.restrict Ω))] with y hy
          simp only [Submodule.coe_smul, hy, Pi.smul_apply, smul_eq_mul]
          ring
        rw [integral_congr_ae hcf, integral_const_mul] }
  K_lin.mkContinuous (‖k‖ * (volume.real Ω) ^ (1 - p.toReal⁻¹)) fun f ↦ by
    rw [ContinuousMap.norm_le _ (by positivity)]
    intro x
    exact norm_continuousKernelIntegralMap_apply_le hΩ k (f : Lp ℝ p (volume.restrict Ω)) x

/-- Definitional equation for `Papers.arxiv_2609_11960.continuousKernelIntegralCLM`. -/
theorem continuousKernelIntegralCLM_def {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsCompact Ω) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (X : Submodule ℝ (Lp ℝ p (volume.restrict Ω))) (k : C(↥Ω × ↥Ω, ℝ)) (f : X) (x : ↥Ω) :
    continuousKernelIntegralCLM hΩ p X k f x =
      ∫ y in Ω, continuousKernelExt Ω k x y * (f : EuclideanSpace ℝ (Fin d) → ℝ) y := rfl

/-- Pointwise evaluation formula for `Papers.arxiv_2609_11960.continuousKernelIntegralCLM`. -/
@[simp, grind =]
theorem continuousKernelIntegralCLM_apply_apply {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsCompact Ω) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (X : Submodule ℝ (Lp ℝ p (volume.restrict Ω))) (k : C(↥Ω × ↥Ω, ℝ)) (f : X) (x : ↥Ω) :
    continuousKernelIntegralCLM hΩ p X k f x =
      ∫ y in Ω, continuousKernelExt Ω k x y * (f : EuclideanSpace ℝ (Fin d) → ℝ) y := rfl

/-- Operator-norm bound `‖continuousKernelIntegralCLM hΩ p X k‖ ≤ ‖k‖ * (volume.real Ω) ^ (1 - p⁻¹)`
with respect to the supremum norm on `C(↥Ω, ℝ)`. -/
theorem opNorm_continuousKernelIntegralCLM_le {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsCompact Ω) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (X : Submodule ℝ (Lp ℝ p (volume.restrict Ω))) (k : C(↥Ω × ↥Ω, ℝ)) :
    have : CompactSpace ↥Ω := isCompact_iff_compactSpace.mp hΩ
    ‖continuousKernelIntegralCLM hΩ p X k‖ ≤ ‖k‖ * (volume.real Ω) ^ (1 - p.toReal⁻¹) := by
  have : CompactSpace ↥Ω := isCompact_iff_compactSpace.mp hΩ
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f ↦ ?_
  rw [ContinuousMap.norm_le _ (by positivity)]
  intro x
  exact norm_continuousKernelIntegralMap_apply_le hΩ k (f : Lp ℝ p (volume.restrict Ω)) x

/-- Continuous linear functionals `φ_i(f) = (K f)(x_i)` obtained by evaluating the integral
operator `continuousKernelIntegralCLM` at nodes `x : Fin n → ↥Ω`. -/
def continuousKernelEvalFunctional {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsCompact Ω) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (X : Submodule ℝ (Lp ℝ p (volume.restrict Ω))) (k : C(↥Ω × ↥Ω, ℝ))
    {n : ℕ} (x : Fin n → ↥Ω) : Fin n → StrongDual ℝ X :=
  fun i ↦ (ContinuousMap.evalCLM ℝ (x i)).comp (continuousKernelIntegralCLM hΩ p X k)

/-- Definitional equation for `Papers.arxiv_2609_11960.continuousKernelEvalFunctional`. -/
theorem continuousKernelEvalFunctional_def {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsCompact Ω) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (X : Submodule ℝ (Lp ℝ p (volume.restrict Ω))) (k : C(↥Ω × ↥Ω, ℝ))
    {n : ℕ} (x : Fin n → ↥Ω) :
    continuousKernelEvalFunctional hΩ p X k x =
      fun i ↦ (ContinuousMap.evalCLM ℝ (x i)).comp (continuousKernelIntegralCLM hΩ p X k) := rfl

/-- Evaluation of `Papers.arxiv_2609_11960.continuousKernelEvalFunctional` at index `i`. -/
@[simp, grind =]
theorem continuousKernelEvalFunctional_apply {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsCompact Ω) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (X : Submodule ℝ (Lp ℝ p (volume.restrict Ω))) (k : C(↥Ω × ↥Ω, ℝ))
    {n : ℕ} (x : Fin n → ↥Ω) (i : Fin n) :
    continuousKernelEvalFunctional hΩ p X k x i =
      (ContinuousMap.evalCLM ℝ (x i)).comp (continuousKernelIntegralCLM hΩ p X k) := rfl

/-- Pointwise integral formula for `continuousKernelEvalFunctional hΩ p X k x i f`. -/
theorem continuousKernelEvalFunctional_apply_apply {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsCompact Ω) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (X : Submodule ℝ (Lp ℝ p (volume.restrict Ω))) (k : C(↥Ω × ↥Ω, ℝ))
    {n : ℕ} (x : Fin n → ↥Ω) (i : Fin n) (f : X) :
    continuousKernelEvalFunctional hΩ p X k x i f =
      ∫ y in Ω, continuousKernelExt Ω k (x i) y * (f : EuclideanSpace ℝ (Fin d) → ℝ) y := by
  simp

/-- Membership in `L²(Ω)` of the kernel slice `y ↦ continuousKernelExt Ω k x y`. -/
theorem memLp_continuousKernelExt_two {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsCompact Ω) (k : C(↥Ω × ↥Ω, ℝ)) (x : ↥Ω) :
    MemLp (continuousKernelExt Ω k x) 2 (volume.restrict Ω) := by
  have : CompactSpace ↥Ω := isCompact_iff_compactSpace.mp hΩ
  have : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hΩ.measure_lt_top⟩
  exact MemLp.of_bound (continuousKernelExt_aestronglyMeasurable hΩ k x) ‖k‖
    (ae_of_all _ fun y ↦ continuousKernelExt_norm_le hΩ k x y)

/-- Kernel slice `k_x ∈ Lp ℝ 2 (volume.restrict Ω)` defined by `y ↦ k(x, y)` on `Ω`. -/
def continuousKernelSliceL2 {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsCompact Ω) (k : C(↥Ω × ↥Ω, ℝ)) (x : ↥Ω) :
    Lp ℝ 2 (volume.restrict Ω) :=
  (memLp_continuousKernelExt_two hΩ k x).toLp (continuousKernelExt Ω k x)

/-- Almost-everywhere equality `(continuousKernelSliceL2 hΩ k x : _ → ℝ) =ᵐ[volume.restrict Ω]
continuousKernelExt Ω k x`. -/
theorem continuousKernelSliceL2_ae_eq {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsCompact Ω) (k : C(↥Ω × ↥Ω, ℝ)) (x : ↥Ω) :
    (continuousKernelSliceL2 hΩ k x : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict Ω]
      continuousKernelExt Ω k x :=
  (memLp_continuousKernelExt_two hΩ k x).coeFn_toLp

/-- For `p = 2` and any subspace `X ≤ Lp ℝ 2 (volume.restrict Ω)`, each evaluation functional
`continuousKernelEvalFunctional hΩ 2 X k x i` equals the `L²(Ω)` inner product against
`continuousKernelSliceL2 hΩ k (x i)`. -/
theorem continuousKernelEvalFunctional_two_eq_inner_submodule {d n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsCompact Ω)
    (X : Submodule ℝ (Lp ℝ 2 (volume.restrict Ω))) (k : C(↥Ω × ↥Ω, ℝ))
    (x : Fin n → ↥Ω) (i : Fin n) (f : X) :
    (continuousKernelEvalFunctional hΩ 2 X k x i) f =
      ⟪(f : Lp ℝ 2 (volume.restrict Ω)), continuousKernelSliceL2 hΩ k (x i)⟫_ℝ := by
  rw [continuousKernelEvalFunctional_apply_apply, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [continuousKernelSliceL2_ae_eq hΩ k (x i)] with y hy
  rw [hy, RCLike.inner_apply, RCLike.conj_to_real]

/-- For `p = 2` on the full space `⊤ : Submodule ℝ (Lp ℝ 2 (volume.restrict Ω))`, the kernel slice
`continuousKernelSliceL2 hΩ k (x i)` is the `L²(Ω)` Riesz representer of
`continuousKernelEvalFunctional hΩ 2 ⊤ k x i`. -/
theorem continuousKernelEvalFunctional_two_eq_inner {d n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsCompact Ω)
    (k : C(↥Ω × ↥Ω, ℝ)) (x : Fin n → ↥Ω) (i : Fin n)
    (f : (⊤ : Submodule ℝ (Lp ℝ 2 (volume.restrict Ω)))) :
    (continuousKernelEvalFunctional hΩ 2 ⊤ k x i) f =
      ⟪(f : Lp ℝ 2 (volume.restrict Ω)), continuousKernelSliceL2 hΩ k (x i)⟫_ℝ :=
  continuousKernelEvalFunctional_two_eq_inner_submodule hΩ ⊤ k x i f

/-- On `Lp ℝ 2 (volume.restrict Ω)`, the Fréchet–Riesz dual image of
`continuousKernelSliceL2 hΩ k (x i)` evaluates `f : ⊤` identically to
`continuousKernelEvalFunctional hΩ 2 ⊤ k x i f`. -/
theorem continuousKernelEvalFunctional_two_eq_toDual_apply {d n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsCompact Ω)
    (k : C(↥Ω × ↥Ω, ℝ)) (x : Fin n → ↥Ω) (i : Fin n)
    (f : (⊤ : Submodule ℝ (Lp ℝ 2 (volume.restrict Ω)))) :
    continuousKernelEvalFunctional hΩ 2 ⊤ k x i f =
      InnerProductSpace.toDual ℝ (Lp ℝ 2 (volume.restrict Ω))
        (continuousKernelSliceL2 hΩ k (x i)) (f : Lp ℝ 2 (volume.restrict Ω)) := by
  rw [InnerProductSpace.toDual_apply_apply, continuousKernelEvalFunctional_two_eq_inner,
    real_inner_comm]

/-- Uniqueness of the `L²(Ω)` Riesz representer `continuousKernelSliceL2 hΩ k (x i)` for
`continuousKernelEvalFunctional hΩ 2 ⊤ k x i`. -/
theorem continuousKernelEvalFunctional_two_existsUnique_representer {d n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsCompact Ω)
    (k : C(↥Ω × ↥Ω, ℝ)) (x : Fin n → ↥Ω) (i : Fin n) :
    ∃! g : Lp ℝ 2 (volume.restrict Ω),
      ∀ f : (⊤ : Submodule ℝ (Lp ℝ 2 (volume.restrict Ω))),
        continuousKernelEvalFunctional hΩ 2 ⊤ k x i f =
          ⟪(f : Lp ℝ 2 (volume.restrict Ω)), g⟫_ℝ := by
  refine ⟨continuousKernelSliceL2 hΩ k (x i), fun f ↦
    continuousKernelEvalFunctional_two_eq_inner hΩ k x i f, fun g hg ↦ ?_⟩
  refine ext_inner_left ℝ fun f ↦ ?_
  rw [← continuousKernelEvalFunctional_two_eq_inner hΩ k x i ⟨f, trivial⟩]
  exact (hg ⟨f, trivial⟩).symm

end ContinuousKernelIntegral

/-! ### Section 2, Example 2: Composed continuous linear functionals -/

section ComposedFunctional

/-- Pullback family `i ↦ (ψ i).comp K` of continuous linear functionals `ψ : Fin n → StrongDual ℝ Y`
along a continuous linear operator `K : X →L[ℝ] Y`. -/
def composedFunctional {X Y : Type*} [TopologicalSpace X] [AddCommMonoid X] [Module ℝ X]
    [TopologicalSpace Y] [AddCommMonoid Y] [Module ℝ Y]
    {n : ℕ} (K : X →L[ℝ] Y) (ψ : Fin n → StrongDual ℝ Y) : Fin n → StrongDual ℝ X :=
  fun i ↦ (ψ i).comp K

/-- Definitional equation for `Papers.arxiv_2609_11960.composedFunctional`. -/
theorem composedFunctional_def {X Y : Type*} [TopologicalSpace X] [AddCommMonoid X] [Module ℝ X]
    [TopologicalSpace Y] [AddCommMonoid Y] [Module ℝ Y]
    {n : ℕ} (K : X →L[ℝ] Y) (ψ : Fin n → StrongDual ℝ Y) :
    composedFunctional K ψ = fun i ↦ (ψ i).comp K := rfl

/-- Evaluation of `Papers.arxiv_2609_11960.composedFunctional` at index `i`. -/
@[simp, grind =]
theorem composedFunctional_apply {X Y : Type*} [TopologicalSpace X] [AddCommMonoid X] [Module ℝ X]
    [TopologicalSpace Y] [AddCommMonoid Y] [Module ℝ Y]
    {n : ℕ} (K : X →L[ℝ] Y) (ψ : Fin n → StrongDual ℝ Y) (i : Fin n) :
    composedFunctional K ψ i = (ψ i).comp K := rfl

/-- Pointwise evaluation formula `composedFunctional K ψ i f = ψ i (K f)`. -/
theorem composedFunctional_apply_apply {X Y : Type*} [TopologicalSpace X] [AddCommMonoid X]
    [Module ℝ X] [TopologicalSpace Y] [AddCommMonoid Y] [Module ℝ Y]
    {n : ℕ} (K : X →L[ℝ] Y) (ψ : Fin n → StrongDual ℝ Y) (i : Fin n) (f : X) :
    composedFunctional K ψ i f = ψ i (K f) := rfl

/-- Operator-norm bound `‖composedFunctional K ψ i‖ ≤ ‖ψ i‖ * ‖K‖` for normed spaces. -/
theorem opNorm_composedFunctional_le {X Y : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    {n : ℕ} (K : X →L[ℝ] Y) (ψ : Fin n → StrongDual ℝ Y) (i : Fin n) :
    ‖composedFunctional K ψ i‖ ≤ ‖ψ i‖ * ‖K‖ :=
  (ψ i).opNorm_comp_le K

/-- Identification of `continuousKernelEvalFunctional` as an instance of `composedFunctional`
with `K = continuousKernelIntegralCLM hΩ p X k` and `ψ i = ContinuousMap.evalCLM ℝ (x i)`. -/
theorem continuousKernelEvalFunctional_eq_composedFunctional {d n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsCompact Ω) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (X : Submodule ℝ (Lp ℝ p (volume.restrict Ω))) (k : C(↥Ω × ↥Ω, ℝ)) (x : Fin n → ↥Ω) :
    continuousKernelEvalFunctional hΩ p X k x =
      composedFunctional (continuousKernelIntegralCLM hΩ p X k)
        (fun i ↦ ContinuousMap.evalCLM ℝ (x i)) := rfl

end ComposedFunctional

/-! ### Section 2, Example 3: Subset integral functionals on $L^p(\Omega)$ -/

section SubsetIntegral

/-- Continuous linear functionals `φ_i(f) = ∫ x in Ωs i, f x` on a subspace
`X ≤ Lp ℝ p (volume.restrict Ω)` (`1 ≤ p ≤ ∞`) for measurable subsets `Ωs i ⊆ Ω`, bounded via
Hölder's inequality. -/
def subsetIntegralFunctional {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsCompact Ω) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (X : Submodule ℝ (Lp ℝ p (volume.restrict Ω)))
    {n : ℕ} (Ωs : Fin n → Set (EuclideanSpace ℝ (Fin d)))
    (hΩs : ∀ i, MeasurableSet (Ωs i) ∧ Ωs i ⊆ Ω) :
    Fin n → StrongDual ℝ X := fun i ↦
  let μ : Measure (EuclideanSpace ℝ (Fin d)) := volume.restrict Ω
  let hμs : μ.restrict (Ωs i) = volume.restrict (Ωs i) := by
    rw [Measure.restrict_restrict (hΩs i).1, Set.inter_eq_left.mpr (hΩs i).2]
  let φ_lin : X →ₗ[ℝ] ℝ :=
    { toFun := fun f ↦ ∫ x in Ωs i, (f : EuclideanSpace ℝ (Fin d) → ℝ) x
      map_add' := fun f g ↦ by
        have hfg :
            (fun x ↦ ((↑(f + g) : Lp ℝ p μ) : EuclideanSpace ℝ (Fin d) → ℝ) x) =ᵐ[
              volume.restrict (Ωs i)]
              fun x ↦ (f : EuclideanSpace ℝ (Fin d) → ℝ) x +
                (g : EuclideanSpace ℝ (Fin d) → ℝ) x := by
          rw [← hμs]
          refine ae_restrict_of_ae ?_
          filter_upwards [Lp.coeFn_add (f : Lp ℝ p μ) g] with x hx
          simp only [Submodule.coe_add, hx, Pi.add_apply]
        have hf_int : Integrable (f : EuclideanSpace ℝ (Fin d) → ℝ) (volume.restrict (Ωs i)) := by
          rw [← hμs]
          exact integrableOn_Lp_subset_compact hΩ (hΩs i).2 Fact.out (f : Lp ℝ p μ)
        have hg_int : Integrable (g : EuclideanSpace ℝ (Fin d) → ℝ) (volume.restrict (Ωs i)) := by
          rw [← hμs]
          exact integrableOn_Lp_subset_compact hΩ (hΩs i).2 Fact.out (g : Lp ℝ p μ)
        rw [integral_congr_ae hfg]
        exact integral_add hf_int hg_int
      map_smul' := fun c f ↦ by
        simp only [RingHom.id_apply, smul_eq_mul]
        have hcf :
            (fun x ↦ ((↑(c • f) : Lp ℝ p μ) : EuclideanSpace ℝ (Fin d) → ℝ) x) =ᵐ[
              volume.restrict (Ωs i)]
              fun x ↦ c * (f : EuclideanSpace ℝ (Fin d) → ℝ) x := by
          rw [← hμs]
          refine ae_restrict_of_ae ?_
          filter_upwards [Lp.coeFn_smul c (f : Lp ℝ p μ)] with x hx
          simp only [Submodule.coe_smul, hx, Pi.smul_apply, smul_eq_mul]
        rw [integral_congr_ae hcf, integral_const_mul] }
  φ_lin.mkContinuous ((volume.real (Ωs i)) ^ (1 - p.toReal⁻¹)) fun f ↦ by
    rw [LinearMap.coe_mk, AddHom.coe_mk]
    calc
      ‖∫ x in Ωs i, (f : EuclideanSpace ℝ (Fin d) → ℝ) x‖
        ≤ ∫ x in Ωs i, ‖(f : EuclideanSpace ℝ (Fin d) → ℝ) x‖ :=
          norm_integral_le_integral_norm _
      _ ≤ (volume.real (Ωs i)) ^ (1 - p.toReal⁻¹) * ‖(f : Lp ℝ p (volume.restrict Ω))‖ :=
          setIntegral_norm_Lp_le hΩ (hΩs i).1 (hΩs i).2 Fact.out (f : Lp ℝ p (volume.restrict Ω))
      _ = (volume.real (Ωs i)) ^ (1 - p.toReal⁻¹) * ‖f‖ := rfl

/-- Definitional equation for `Papers.arxiv_2609_11960.subsetIntegralFunctional`. -/
theorem subsetIntegralFunctional_def {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsCompact Ω) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (X : Submodule ℝ (Lp ℝ p (volume.restrict Ω)))
    {n : ℕ} (Ωs : Fin n → Set (EuclideanSpace ℝ (Fin d)))
    (hΩs : ∀ i, MeasurableSet (Ωs i) ∧ Ωs i ⊆ Ω) (i : Fin n) (f : X) :
    subsetIntegralFunctional hΩ p X Ωs hΩs i f =
      ∫ x in Ωs i, (f : EuclideanSpace ℝ (Fin d) → ℝ) x := rfl

/-- Evaluation formula `subsetIntegralFunctional hΩ p X Ωs hΩs i f = ∫ x in Ωs i, f x`. -/
@[simp, grind =]
theorem subsetIntegralFunctional_apply {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsCompact Ω) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (X : Submodule ℝ (Lp ℝ p (volume.restrict Ω)))
    {n : ℕ} (Ωs : Fin n → Set (EuclideanSpace ℝ (Fin d)))
    (hΩs : ∀ i, MeasurableSet (Ωs i) ∧ Ωs i ⊆ Ω) (i : Fin n) (f : X) :
    subsetIntegralFunctional hΩ p X Ωs hΩs i f =
      ∫ x in Ωs i, (f : EuclideanSpace ℝ (Fin d) → ℝ) x := rfl

/-- Operator-norm bound `‖subsetIntegralFunctional hΩ p X Ωs hΩs i‖ ≤
(volume.real (Ωs i)) ^ (1 - p.toReal⁻¹)` via Hölder's inequality. -/
theorem opNorm_subsetIntegralFunctional_le {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsCompact Ω) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (X : Submodule ℝ (Lp ℝ p (volume.restrict Ω)))
    {n : ℕ} (Ωs : Fin n → Set (EuclideanSpace ℝ (Fin d)))
    (hΩs : ∀ i, MeasurableSet (Ωs i) ∧ Ωs i ⊆ Ω) (i : Fin n) :
    ‖subsetIntegralFunctional hΩ p X Ωs hΩs i‖ ≤ (volume.real (Ωs i)) ^ (1 - p.toReal⁻¹) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f ↦ ?_
  rw [subsetIntegralFunctional_apply]
  calc
    ‖∫ x in Ωs i, (f : EuclideanSpace ℝ (Fin d) → ℝ) x‖
      ≤ ∫ x in Ωs i, ‖(f : EuclideanSpace ℝ (Fin d) → ℝ) x‖ :=
        norm_integral_le_integral_norm _
    _ ≤ (volume.real (Ωs i)) ^ (1 - p.toReal⁻¹) * ‖(f : Lp ℝ p (volume.restrict Ω))‖ :=
        setIntegral_norm_Lp_le hΩ (hΩs i).1 (hΩs i).2 Fact.out (f : Lp ℝ p (volume.restrict Ω))
    _ = (volume.real (Ωs i)) ^ (1 - p.toReal⁻¹) * ‖f‖ := rfl

/-- For `p = 2` on the full space `⊤ : Submodule ℝ (Lp ℝ 2 (volume.restrict Ω))`, each functional
`subsetIntegralFunctional hΩ 2 ⊤ Ωs hΩs i` is represented by the `L²(Ω)` indicator function of
`Ωs i`. -/
theorem subsetIntegralFunctional_two_eq_inner {d n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsCompact Ω)
    (Ωs : Fin n → Set (EuclideanSpace ℝ (Fin d)))
    (hΩs : ∀ i, MeasurableSet (Ωs i) ∧ Ωs i ⊆ Ω) (i : Fin n)
    (f : (⊤ : Submodule ℝ (Lp ℝ 2 (volume.restrict Ω)))) :
    subsetIntegralFunctional hΩ 2 ⊤ Ωs hΩs i f =
      ⟪indicatorConstLp 2 (hΩs i).1
        (show (volume.restrict Ω) (Ωs i) ≠ ∞ from by
          rw [Measure.restrict_apply (hΩs i).1, Set.inter_eq_left.mpr (hΩs i).2]
          exact ne_top_of_le_ne_top hΩ.measure_lt_top.ne (measure_mono (hΩs i).2))
        (1 : ℝ), (f : Lp ℝ 2 (volume.restrict Ω))⟫_ℝ := by
  have hμs : (volume.restrict Ω) (Ωs i) ≠ ∞ := by
    rw [Measure.restrict_apply (hΩs i).1, Set.inter_eq_left.mpr (hΩs i).2]
    exact ne_top_of_le_ne_top hΩ.measure_lt_top.ne (measure_mono (hΩs i).2)
  rw [subsetIntegralFunctional_apply, L2.inner_indicatorConstLp_one (hΩs i).1 hμs]
  rw [Measure.restrict_restrict (hΩs i).1, Set.inter_eq_left.mpr (hΩs i).2]

end SubsetIntegral

section NonVacuity

/-- Joint non-degenerate instantiation of Lagrange–Urysohn interpolation, `RKHS` Riesz
representation, `continuousKernelIntegralCLM`, `composedFunctional`, and `subsetIntegralFunctional`
on the closed unit disk `Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1` with two distinct
nodes. -/
theorem euclidean_finTwo_nonvacuity_witness :
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
    ∃ (hΩ : IsCompact Ω) (x : Fin 2 → ↥Ω) (hx : Function.Injective x)
      (f₀ : Lp ℝ 2 (volume.restrict Ω)),
      let k : C(↥Ω × ↥Ω, ℝ) := 1
      let Ωs : Fin 2 → Set (EuclideanSpace ℝ (Fin 2)) := ![Metric.closedBall 0 (1 / 2), Ω]
      lagrangeUrysohnInterpolant x hx ![1, -2] (x 0) = 1 ∧
        lagrangeUrysohnInterpolant x hx ![1, -2] (x 1) = -2 ∧
        (RKHS.kernel (RKHS.OfKernel (RKHS.outerKernel ℝ (fun _ : ↥Ω ↦ (1 : ℝ))))
          (x 0) (x 1)) 1 = 1 ∧
        0 < continuousKernelEvalFunctional hΩ 2 ⊤ k x 0 ⟨f₀, trivial⟩ ∧
        0 < subsetIntegralFunctional hΩ 2 ⊤ Ωs (fun i ↦ by
          fin_cases i
          · exact ⟨Metric.isClosed_closedBall.measurableSet,
              Metric.closedBall_subset_closedBall (by norm_num)⟩
          · exact ⟨Metric.isClosed_closedBall.measurableSet, Set.Subset.rfl⟩) 1 ⟨f₀, trivial⟩ := by
  intro Ω
  have hΩ : IsCompact Ω := isCompact_closedBall 0 1
  let p0 : EuclideanSpace ℝ (Fin 2) := 0
  let p1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have hp0 : p0 ∈ Ω := by simp [Ω, p0]
  have hp1 : p1 ∈ Ω := by
    rw [Metric.mem_closedBall, dist_zero_right]
    simp [p1]
  let x : Fin 2 → ↥Ω := ![⟨p0, hp0⟩, ⟨p1, hp1⟩]
  have hx01 : x 0 ≠ x 1 := by
    intro h
    have h0 : p0 0 = p1 0 := congrArg (fun z : ↥Ω ↦ (z : EuclideanSpace ℝ (Fin 2)) 0) h
    simp [p0, p1] at h0
  have hx : Function.Injective x := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exact (hx01 hij).elim
    · exact (hx01 hij.symm).elim
    · rfl
  have hμ_pos : 0 < volume Ω :=
    (Metric.isOpen_ball.measure_pos volume ⟨0, Metric.mem_ball_self zero_lt_one⟩).trans_le
      (measure_mono Metric.ball_subset_closedBall)
  have hμ_real_pos : 0 < volume.real Ω :=
    ENNReal.toReal_pos hμ_pos.ne' hΩ.measure_lt_top.ne
  let hΩμ : (volume.restrict Ω) Ω ≠ ∞ := by
    rw [Measure.restrict_apply hΩ.isClosed.measurableSet, Set.inter_self]
    exact hΩ.measure_lt_top.ne
  let f₀ : Lp ℝ 2 (volume.restrict Ω) :=
    indicatorConstLp 2 hΩ.isClosed.measurableSet hΩμ (1 : ℝ)
  refine ⟨hΩ, x, hx, f₀, ?_, ?_, ?_, ?_, ?_⟩
  · simp
  · simp
  · simp [RKHS.OfKernel.kernel_ofKernel]
  · rw [continuousKernelEvalFunctional_two_eq_inner]
    have h_ae :
        (continuousKernelSliceL2 hΩ (1 : C(↥Ω × ↥Ω, ℝ)) (x 0) :
          EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume.restrict Ω]
          (f₀ : EuclideanSpace ℝ (Fin 2) → ℝ) := by
      have h1 := continuousKernelSliceL2_ae_eq hΩ (1 : C(↥Ω × ↥Ω, ℝ)) (x 0)
      have h2 := @indicatorConstLp_coeFn _ _ _ 2 (volume.restrict Ω) _ Ω
        hΩ.isClosed.measurableSet hΩμ (1 : ℝ)
      filter_upwards [h1, h2, ae_restrict_mem hΩ.isClosed.measurableSet] with y hy1 hy2 hyΩ
      rw [hy1, hy2]
      simp [hyΩ]
    have h_eq : continuousKernelSliceL2 hΩ (1 : C(↥Ω × ↥Ω, ℝ)) (x 0) = f₀ :=
      Lp.ext h_ae
    rw [h_eq, L2.real_inner_indicatorConstLp_one_indicatorConstLp_one
      hΩ.isClosed.measurableSet hΩ.isClosed.measurableSet hΩμ hΩμ]
    simpa [Measure.restrict_apply hΩ.isClosed.measurableSet] using hμ_real_pos
  · rw [subsetIntegralFunctional_two_eq_inner]
    dsimp [f₀]
    rw [L2.real_inner_indicatorConstLp_one_indicatorConstLp_one
      hΩ.isClosed.measurableSet hΩ.isClosed.measurableSet hΩμ hΩμ]
    simpa [Measure.restrict_apply hΩ.isClosed.measurableSet] using hμ_real_pos

end NonVacuity

end Papers.arxiv_2609_11960

