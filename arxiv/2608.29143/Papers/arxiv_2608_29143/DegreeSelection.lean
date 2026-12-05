module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria Laura Battagliola, Oscar Peralta,
   "Least Variability in a Polynomial-Square Class of Rational Kernels", arXiv:2608.29143,
   https://arxiv.org/abs/2608.29143. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Spectrum
public import Papers.arxiv_2608_29143.LaguerreRigidity
public import Papers.arxiv_2608_29143.LogSpacing
public import Papers.arxiv_2608_29143.QuadratureAdjacency

import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Exact Degree Selection, Optimal Rational Kernel, and Jacobi Spectral Construction

Formalization under standard Lean axioms of the adjacency branch characterization, closed-problem
value formula, exact degree selection and optimal kernel theorem, constructive Jacobi tridiagonal
spectral algorithm, and Erlang benchmark comparison from Battagliola and Peralta, *Least
Variability in a Polynomial-Square Class of Rational Kernels* (`arXiv:2608.29143`).

## Main declarations

* `Papers.arxiv_2608_29143.adjacency_branches_of_optimizer`: branchwise adjacent-zero deletion
  characterization for global optimizers of the degree-at-most-`m` problem.
* `Papers.arxiv_2608_29143.closedOptVar_le_minAdjGap_succ`,
  `Papers.arxiv_2608_29143.closedOptVar_le_minAdjGap_add_two`,
  `Papers.arxiv_2608_29143.closedOptVar_eq_min_minAdjGap`,
  `Papers.arxiv_2608_29143.closedOptVar_eq_minAdjGap`: closed-problem minimum formula
  `closedOptVar m = min (minAdjGap (m + 1)) (minAdjGap (m + 2)) = minAdjGap (m + 2)`.
* `Papers.arxiv_2608_29143.optVar_eq_minAdjGap`,
  `Papers.arxiv_2608_29143.optVar_eq_closedOptVar`,
  `Papers.arxiv_2608_29143.exists_optVar_minimizer`,
  `Papers.arxiv_2608_29143.optimal_kernel_structure`,
  `Papers.arxiv_2608_29143.isMin_deletedPairPoly_of_adjGap_eq`: exact degree `m`, uniqueness up
  to nonzero scale and choice of minimizing adjacent Laguerre zero pair, and converse optimality.
* `Papers.arxiv_2608_29143.optCenterRate`,
  `Papers.arxiv_2608_29143.optMeanOneKernel`,
  `Papers.arxiv_2608_29143.kernel_one_optimal_eq`,
  `Papers.arxiv_2608_29143.kernel_one_optimal_eq_div`,
  `Papers.arxiv_2608_29143.integral_id_kernelMeasure_one_optimal`,
  `Papers.arxiv_2608_29143.integral_sq_kernelMeasure_one_optimal`,
  `Papers.arxiv_2608_29143.integral_optMeanOneKernel_eq_one`,
  `Papers.arxiv_2608_29143.integral_mul_optMeanOneKernel_eq_one`,
  `Papers.arxiv_2608_29143.variance_kernelMeasure_optMeanOneKernel`: explicit unit-damping and
  optimal mean-one kernel densities, unit mass, unit mean, and minimal variance.
* `Papers.arxiv_2608_29143.jacobiSortedNode`,
  `Papers.arxiv_2608_29143.jacobiSortedNode_eq_laguerreNode`,
  `Papers.arxiv_2608_29143.jacobiAdjGap`,
  `Papers.arxiv_2608_29143.jacobiMinAdjGap`,
  `Papers.arxiv_2608_29143.jacobiAdjGap_eq_adjGap`,
  `Papers.arxiv_2608_29143.jacobiMinAdjGap_eq_optVar`,
  `Papers.arxiv_2608_29143.exists_jacobiMinAdjGap_index`: constructive symmetric tridiagonal
  Jacobi spectral algorithm and equivalence with the variational optimum.
* `Papers.arxiv_2608_29143.momentFunctional_X_pow`,
  `Papers.arxiv_2608_29143.centerRate_X_pow`,
  `Papers.arxiv_2608_29143.erlang_poly_scvObj`,
  `Papers.arxiv_2608_29143.kernel_X_pow_eq_erlangDensity`,
  `Papers.arxiv_2608_29143.optVar_le_erlang`,
  `Papers.arxiv_2608_29143.optVar_lt_erlang`: Erlang benchmark comparison
  `optVar m < 1 / (2m + 1)` for all `1 ≤ m`.

## Source correspondence

* `main-square-class_CME.tex` (`arXiv:2608.29143`):
  - Section 5: `adjacency_branches_of_optimizer`.
  - Section 6 (`\eqref{adj:eq:closed-value}`, ,
    `\eqref{main:eq:unit-damping-opt}`, `\eqref{main:eq:unit-moments}`, `\kappa_{m,j}^*`):
    `closedOptVar_eq_min_minAdjGap`, `closedOptVar_eq_minAdjGap`, `optVar_eq_minAdjGap`,
    `optimal_kernel_structure`, `isMin_deletedPairPoly_of_adjGap_eq`, `optCenterRate`,
    `optMeanOneKernel`, `kernel_one_optimal_eq`, `integral_id_kernelMeasure_one_optimal`,
    `integral_sq_kernelMeasure_one_optimal`, `variance_kernelMeasure_optMeanOneKernel`.
  - Section 7 (, `\eqref{num:eq:exact-input}`, Algorithm
    , Erlang comparison): `jacobiSortedNode`,
    `jacobiSortedNode_eq_laguerreNode`, `jacobiAdjGap`, `jacobiMinAdjGap`,
    `jacobiMinAdjGap_eq_optVar`, `exists_jacobiMinAdjGap_index`, `erlang_poly_scvObj`,
    `optVar_lt_erlang`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory Polynomial
open scoped Nat

namespace Papers.arxiv_2608_29143

/-! ### Section 1: Adjacency Branches of Closed Optimizers -/

private lemma adjacency_of_lossPoly_mul_eq {n : ℕ} (hn : 2 ≤ n) {a_star : ℝ[X]}
    (ha : a_star ≠ 0) {c : ℝ} (hc : c ≠ 0)
    (hprod : lossPoly a_star * a_star = Polynomial.C c * Polynomial.genLaguerre ℝ 0 n)
    (hnonneg : ∀ b : ℝ[X], b.natDegree ≤ n - 2 →
      0 ≤ ∫ t in Set.Ioi (0 : ℝ), (lossPoly a_star).eval t * (b.eval t) ^ 2 * Real.exp (-t)) :
    ∃ j : Fin (n - 1), ∃ C : ℝ, C ≠ 0 ∧
      lossPoly a_star = quadPairPoly n (adjLeftIdx j) (adjRightIdx j) ∧
      a_star = Polynomial.C C * deletedPairPoly n (adjLeftIdx j) (adjRightIdx j) := by
  have hx_root : (Polynomial.genLaguerre ℝ 0 n).eval (lossLeftRoot a_star) = 0 := by
    have hev := congrArg (Polynomial.eval (lossLeftRoot a_star)) hprod
    simp only [Polynomial.eval_mul, eval_lossPoly_lossLeftRoot ha, zero_mul,
      Polynomial.eval_C] at hev
    exact (mul_eq_zero.mp hev.symm).resolve_left hc
  have hy_root : (Polynomial.genLaguerre ℝ 0 n).eval (lossRightRoot a_star) = 0 := by
    have hev := congrArg (Polynomial.eval (lossRightRoot a_star)) hprod
    simp only [Polynomial.eval_mul, eval_lossPoly_lossRightRoot ha, zero_mul,
      Polynomial.eval_C] at hev
    exact (mul_eq_zero.mp hev.symm).resolve_left hc
  have hLne : Polynomial.genLaguerre ℝ 0 n ≠ 0 := Polynomial.genLaguerre_ne_zero ℝ 0 n
  obtain ⟨i₁, hi₁⟩ := (mem_roots_laguerre_iff n).mp ((Polynomial.mem_roots hLne).mpr hx_root)
  obtain ⟨i₂, hi₂⟩ := (mem_roots_laguerre_iff n).mp ((Polynomial.mem_roots hLne).mpr hy_root)
  have hi₁₂ : i₁ < i₂ :=
    (strictMono_laguerreNode n).lt_iff_lt.mp
      (by rw [hi₁, hi₂]; exact lossLeftRoot_lt_lossRightRoot ha)
  have hloss : lossPoly a_star = quadPairPoly n i₁ i₂ := by
    rw [lossPoly_eq_X_sub_mul ha, quadPairPoly_def, hi₁, hi₂]
  have hform : ∀ b : ℝ[X], b.natDegree ≤ n - 2 → 0 ≤ shiftedQuadForm n i₁ i₂ b := by
    intro b hb
    rw [shiftedQuadForm_def, ← hloss]
    exact hnonneg b hb
  have hadj : (i₂ : ℕ) = (i₁ : ℕ) + 1 := (adjacent_node_criterion_sub_two hn hi₁₂).mp hform
  set j : Fin (n - 1) := ⟨(i₁ : ℕ), by omega⟩
  have hj_left : adjLeftIdx j = i₁ := Fin.ext rfl
  have hj_right : adjRightIdx j = i₂ := Fin.ext hadj.symm
  rw [← hj_left, ← hj_right] at hloss
  have hjk : adjLeftIdx j ≠ adjRightIdx j := (adjLeftIdx_lt_adjRightIdx j).ne
  have ha_eq : a_star = Polynomial.C c * deletedPairPoly n (adjLeftIdx j) (adjRightIdx j) := by
    refine mul_left_cancel₀ (quadPairPoly_ne_zero n (adjLeftIdx j) (adjRightIdx j)) ?_
    rw [mul_left_comm, quadPairPoly_mul_deletedPairPoly hjk, ← hprod, ← hloss]
  exact ⟨j, c, hc, hloss, ha_eq⟩

/-- **Adjacency branch characterization**: for `1 ≤ m` and any global optimizer `a_star` of `ρ` on
`P_m \ {0}`, if `deg(a_star) = m - 1` then `R_*` and `a_star` arise by deleting an adjacent pair
of zeros of `L_{m+1}`, and if `deg(a_star) = m` then they arise by deleting an adjacent pair of
zeros of `L_{m+2}`. -/
theorem adjacency_branches_of_optimizer {m : ℕ} (hm : 1 ≤ m) {a_star : ℝ[X]}
    (ha : a_star ≠ 0) (hadeg : a_star.natDegree ≤ m)
    (hmin : ∀ a : ℝ[X], a ≠ 0 → a.natDegree ≤ m → rhoObj a_star ≤ rhoObj a) :
    (a_star.natDegree = m - 1 →
      ∃ j : Fin ((m + 1) - 1), ∃ C : ℝ, C ≠ 0 ∧
        lossPoly a_star = quadPairPoly (m + 1) (adjLeftIdx j) (adjRightIdx j) ∧
        a_star = Polynomial.C C * deletedPairPoly (m + 1) (adjLeftIdx j) (adjRightIdx j)) ∧
    (a_star.natDegree = m →
      ∃ j : Fin ((m + 2) - 1), ∃ C : ℝ, C ≠ 0 ∧
        lossPoly a_star = quadPairPoly (m + 2) (adjLeftIdx j) (adjRightIdx j) ∧
        a_star = Polynomial.C C * deletedPairPoly (m + 2) (adjLeftIdx j) (adjRightIdx j)) := by
  have hrig := one_mode_laguerre_rigidity_of_optimizer hm ha hadeg hmin
  have hform := shifted_form_nonneg_of_optimizer ha hadeg hmin
  refine ⟨fun hdeg1 ↦ ?_, fun hdeg2 ↦ ?_⟩
  · obtain ⟨c, hc, hprod⟩ : ∃ c : ℝ, c ≠ 0 ∧
        lossPoly a_star * a_star = Polynomial.C c * Polynomial.genLaguerre ℝ 0 (m + 1) := by
      rcases hrig with ⟨_, c, hc, hprod⟩ | ⟨hdeg2, _⟩
      · exact ⟨c, hc, hprod⟩
      · omega
    exact adjacency_of_lossPoly_mul_eq (by omega) ha hc hprod
      fun b hb ↦ hform b (hb.trans (by omega))
  · obtain ⟨c, hc, hprod⟩ : ∃ c : ℝ, c ≠ 0 ∧
        lossPoly a_star * a_star = Polynomial.C c * Polynomial.genLaguerre ℝ 0 (m + 2) := by
      rcases hrig with ⟨hdeg1, _⟩ | ⟨_, c, hc, hprod⟩
      · omega
      · exact ⟨c, hc, hprod⟩
    exact adjacency_of_lossPoly_mul_eq (by omega) ha hc hprod
      fun b hb ↦ hform b (hb.trans (by omega))

/-! ### Section 2: Closed-Problem Optimum and Exact Degree Selection -/

private lemma scvObj_deletedPairPoly_adj (n : ℕ) (hn : 2 ≤ n) (j : Fin (n - 1)) :
    scvObj (deletedPairPoly n (adjLeftIdx j) (adjRightIdx j)) = adjGap n j := by
  rw [scvObj_deletedPairPoly hn (adjLeftIdx_lt_adjRightIdx j)]
  simp_rw [laguerreNode_def]
  rw [← adjGap_def]

/-- Upper bound `closedOptVar m ≤ minAdjGap (m + 1)` from the degree-`(m - 1)` branch for
`1 ≤ m`. -/
theorem closedOptVar_le_minAdjGap_succ {m : ℕ} (hm : 1 ≤ m) :
    closedOptVar m ≤ minAdjGap (m + 1) := by
  obtain ⟨j, hj⟩ := exists_minAdjGap_eq (by omega : 2 ≤ m + 1)
  have hjk : adjLeftIdx j ≠ adjRightIdx j := (adjLeftIdx_lt_adjRightIdx j).ne
  have ha : deletedPairPoly (m + 1) (adjLeftIdx j) (adjRightIdx j) ≠ 0 :=
    deletedPairPoly_ne_zero hjk
  have hadeg : (deletedPairPoly (m + 1) (adjLeftIdx j) (adjRightIdx j)).natDegree ≤ m := by
    rw [natDegree_deletedPairPoly (by omega) hjk]
    omega
  calc
    closedOptVar m
      ≤ scvObj (deletedPairPoly (m + 1) (adjLeftIdx j) (adjRightIdx j)) :=
        closedOptVar_le ha hadeg
    _ = adjGap (m + 1) j := scvObj_deletedPairPoly_adj (m + 1) (by omega) j
    _ = minAdjGap (m + 1) := hj.symm

/-- Upper bound `closedOptVar m ≤ minAdjGap (m + 2)` from the full-degree branch for all
`m : ℕ`. -/
theorem closedOptVar_le_minAdjGap_add_two (m : ℕ) :
    closedOptVar m ≤ minAdjGap (m + 2) := by
  obtain ⟨j, hj⟩ := exists_minAdjGap_eq (by omega : 2 ≤ m + 2)
  have hjk : adjLeftIdx j ≠ adjRightIdx j := (adjLeftIdx_lt_adjRightIdx j).ne
  have ha : deletedPairPoly (m + 2) (adjLeftIdx j) (adjRightIdx j) ≠ 0 :=
    deletedPairPoly_ne_zero hjk
  have hadeg : (deletedPairPoly (m + 2) (adjLeftIdx j) (adjRightIdx j)).natDegree ≤ m := by
    rw [natDegree_deletedPairPoly (by omega) hjk]
    omega
  calc
    closedOptVar m
      ≤ scvObj (deletedPairPoly (m + 2) (adjLeftIdx j) (adjRightIdx j)) :=
        closedOptVar_le ha hadeg
    _ = adjGap (m + 2) j := scvObj_deletedPairPoly_adj (m + 2) (by omega) j
    _ = minAdjGap (m + 2) := hj.symm

/-- Branch minimum formula `closedOptVar m = min (minAdjGap (m + 1)) (minAdjGap (m + 2))` for
`1 ≤ m`. -/
theorem closedOptVar_eq_min_minAdjGap {m : ℕ} (hm : 1 ≤ m) :
    closedOptVar m = min (minAdjGap (m + 1)) (minAdjGap (m + 2)) := by
  refine le_antisymm (le_min (closedOptVar_le_minAdjGap_succ hm)
    (closedOptVar_le_minAdjGap_add_two m)) ?_
  obtain ⟨a_star, ha, hadeg, hmin⟩ := exists_closedOptimizer m
  rw [← closedOptVar_eq_of_isMin ha hadeg hmin]
  have hrig := one_mode_laguerre_rigidity_natDegree hm ha hadeg
    (fun b hb ↦ by
      rw [laguerreInner_def]
      exact lossPoly_mul_orthogonal_of_optimizer ha hadeg hmin b hb)
    (scale_stationarity_inner_of_optimizer ha hadeg hmin)
  rcases hrig with hdeg1 | hdeg2
  · obtain ⟨j, C, hC, _, ha_eq⟩ := (adjacency_branches_of_optimizer hm ha hadeg hmin).1 hdeg1
    rw [ha_eq, scvObj_C_mul hC, scvObj_deletedPairPoly_adj (m + 1) (by omega) j]
    exact min_le_of_left_le (minAdjGap_le (by omega) j)
  · obtain ⟨j, C, hC, _, ha_eq⟩ := (adjacency_branches_of_optimizer hm ha hadeg hmin).2 hdeg2
    rw [ha_eq, scvObj_C_mul hC, scvObj_deletedPairPoly_adj (m + 2) (by omega) j]
    exact min_le_of_right_le (minAdjGap_le (by omega) j)

/-- Exact closed-problem value `closedOptVar m = minAdjGap (m + 2)` for all `m : ℕ`. -/
theorem closedOptVar_eq_minAdjGap (m : ℕ) :
    closedOptVar m = minAdjGap (m + 2) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [closedOptVar_zero, minAdjGap_two]
  · rw [closedOptVar_eq_min_minAdjGap hm]
    exact min_eq_right (minAdjGap_succ_lt (by omega : 2 ≤ m + 1)).le

/-- Exact optimal variance `optVar m = minAdjGap (m + 2)` over exact-degree-`m` polynomials for
all `m : ℕ`. -/
theorem optVar_eq_minAdjGap (m : ℕ) :
    optVar m = minAdjGap (m + 2) := by
  obtain ⟨j, hj⟩ := exists_minAdjGap_eq (by omega : 2 ≤ m + 2)
  have hjk : adjLeftIdx j ≠ adjRightIdx j := (adjLeftIdx_lt_adjRightIdx j).ne
  set a := deletedPairPoly (m + 2) (adjLeftIdx j) (adjRightIdx j)
  have ha : a ≠ 0 := deletedPairPoly_ne_zero hjk
  have hadeg : a.natDegree = m := by
    rw [natDegree_deletedPairPoly (by omega) hjk]
    omega
  have hscv : scvObj a = minAdjGap (m + 2) := by
    rw [scvObj_deletedPairPoly_adj (m + 2) (by omega) j, ← hj]
  refine le_antisymm ?_ ?_
  · rw [optVar_def]
    refine csInf_le ⟨0, ?_⟩ ⟨a, ha, hadeg, hscv.symm⟩
    rintro v ⟨b, hb, _, rfl⟩
    exact (scvObj_pos hb).le
  · rw [← closedOptVar_eq_minAdjGap m, optVar_def]
    refine le_csInf ⟨scvObj a, ⟨a, ha, hadeg, rfl⟩⟩ ?_
    rintro v ⟨b, hb, hbdeg, rfl⟩
    exact closedOptVar_le hb hbdeg.le

/-- Exactness of the degree relaxation: `optVar m = closedOptVar m` for all `m : ℕ`. -/
theorem optVar_eq_closedOptVar (m : ℕ) :
    optVar m = closedOptVar m := by
  rw [optVar_eq_minAdjGap m, closedOptVar_eq_minAdjGap m]

/-- Existence of an exact-degree-`m` minimizer attaining `optVar m` for every `m : ℕ`. -/
theorem exists_optVar_minimizer (m : ℕ) :
    ∃ a_star : ℝ[X], a_star ≠ 0 ∧ a_star.natDegree = m ∧ scvObj a_star = optVar m := by
  obtain ⟨j, hj⟩ := exists_minAdjGap_eq (by omega : 2 ≤ m + 2)
  have hjk : adjLeftIdx j ≠ adjRightIdx j := (adjLeftIdx_lt_adjRightIdx j).ne
  refine ⟨deletedPairPoly (m + 2) (adjLeftIdx j) (adjRightIdx j),
    deletedPairPoly_ne_zero hjk, ?_, ?_⟩
  · rw [natDegree_deletedPairPoly (by omega) hjk]
    omega
  · rw [scvObj_deletedPairPoly_adj (m + 2) (by omega) j, ← hj, optVar_eq_minAdjGap m]

private lemma genLaguerre_zero_two_eq :
    Polynomial.genLaguerre ℝ 0 2 =
      Polynomial.C (1 / 2 : ℝ) * ((Polynomial.X - Polynomial.C 2) ^ 2 - Polynomial.C 2) := by
  have hrec := Polynomial.genLaguerre_mul_add_two ℝ 0 0
  refine Polynomial.funext fun t ↦ ?_
  have hev := congrArg (Polynomial.eval t) hrec
  simp only [CharP.cast_eq_zero, zero_add, mul_zero, Polynomial.genLaguerre_zero,
    Polynomial.genLaguerre_one, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_pow] at hev ⊢
  linarith

private lemma laguerreNode_two_eq :
    laguerreNode 2 ⟨0, by decide⟩ = 2 - √2 ∧
      laguerreNode 2 ⟨1, by decide⟩ = 2 + √2 := by
  set x₀ : ℝ := 2 - √2
  set x₁ : ℝ := 2 + √2
  have hsq2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hx₀_eval : (Polynomial.genLaguerre ℝ 0 2).eval x₀ = 0 := by
    rw [genLaguerre_zero_two_eq]
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C, x₀]
    ring_nf
    nlinarith [hsq2]
  have hx₁_eval : (Polynomial.genLaguerre ℝ 0 2).eval x₁ = 0 := by
    rw [genLaguerre_zero_two_eq]
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C, x₁]
    ring_nf
    nlinarith [hsq2]
  have hne2 := Polynomial.genLaguerre_ne_zero ℝ 0 2
  obtain ⟨r₀, hr₀⟩ := (mem_roots_laguerre_iff 2).mp ((Polynomial.mem_roots hne2).mpr hx₀_eval)
  obtain ⟨r₁, hr₁⟩ := (mem_roots_laguerre_iff 2).mp ((Polynomial.mem_roots hne2).mpr hx₁_eval)
  have hx₀₁ : x₀ < x₁ := by linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]
  have hr₀₁ : r₀ < r₁ :=
    (strictMono_laguerreNode 2).lt_iff_lt.mp (by rw [hr₀, hr₁]; exact hx₀₁)
  have hr0_lt : (r₀ : ℕ) < 2 := r₀.isLt
  have hr1_lt : (r₁ : ℕ) < 2 := r₁.isLt
  have hr01_lt : (r₀ : ℕ) < (r₁ : ℕ) := hr₀₁
  have hr₀_eq : r₀ = ⟨0, by decide⟩ := Fin.ext (by dsimp only; omega)
  have hr₁_eq : r₁ = ⟨1, by decide⟩ := Fin.ext (by dsimp only; omega)
  rw [hr₀_eq] at hr₀
  rw [hr₁_eq] at hr₁
  exact ⟨hr₀, hr₁⟩

private lemma quadPairPoly_two_eq :
    quadPairPoly 2 (adjLeftIdx (⟨0, by decide⟩ : Fin (2 - 1)))
      (adjRightIdx (⟨0, by decide⟩ : Fin (2 - 1))) =
      (Polynomial.X - Polynomial.C 2) ^ 2 - Polynomial.C 2 := by
  have hl : adjLeftIdx (⟨0, by decide⟩ : Fin (2 - 1)) = ⟨0, by decide⟩ := Fin.ext rfl
  have hr : adjRightIdx (⟨0, by decide⟩ : Fin (2 - 1)) = ⟨1, by decide⟩ := Fin.ext rfl
  rw [quadPairPoly_def, hl, hr, laguerreNode_two_eq.1, laguerreNode_two_eq.2]
  have hsq2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  refine Polynomial.funext fun t ↦ ?_
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_C]
  ring_nf
  nlinarith [hsq2]

private lemma deletedPairPoly_two_eq :
    deletedPairPoly 2 (adjLeftIdx (⟨0, by decide⟩ : Fin (2 - 1)))
      (adjRightIdx (⟨0, by decide⟩ : Fin (2 - 1))) = Polynomial.C (1 / 2 : ℝ) := by
  set j : Fin (2 - 1) := ⟨0, by decide⟩
  have hjk : adjLeftIdx j ≠ adjRightIdx j := (adjLeftIdx_lt_adjRightIdx j).ne
  refine mul_left_cancel₀ (quadPairPoly_ne_zero 2 (adjLeftIdx j) (adjRightIdx j)) ?_
  rw [quadPairPoly_mul_deletedPairPoly hjk, quadPairPoly_two_eq, genLaguerre_zero_two_eq, mul_comm]

private lemma momentFunctional_one_eq (k : ℕ) :
    momentFunctional k (1 : ℝ[X]) = (k ! : ℝ) := by
  rw [momentFunctional_eq_sum_two_mul]
  simp

/-- **Optimal kernel structure theorem**: for every `m : ℕ` and every global minimizer `a_star` of
`scvObj` over nonzero polynomials of degree at most `m`, `a_star` has exact degree `m`,
`lossPoly a_star * a_star = C c * genLaguerre ℝ 0 (m + 2)` for some `c ≠ 0`, and `a_star` arises
up to nonzero scalar multiplication by deleting an adjacent pair of zeros of `L_{m+2}` attaining
`minAdjGap (m + 2) = optVar m`. -/
theorem optimal_kernel_structure {m : ℕ} {a_star : ℝ[X]}
    (ha : a_star ≠ 0) (hadeg : a_star.natDegree ≤ m)
    (hmin : ∀ a : ℝ[X], a ≠ 0 → a.natDegree ≤ m → scvObj a_star ≤ scvObj a) :
    a_star.natDegree = m ∧
      (∃ c : ℝ, c ≠ 0 ∧
        lossPoly a_star * a_star = Polynomial.C c * Polynomial.genLaguerre ℝ 0 (m + 2)) ∧
      (∃ j : Fin ((m + 2) - 1), ∃ C : ℝ, C ≠ 0 ∧
        lossPoly a_star = quadPairPoly (m + 2) (adjLeftIdx j) (adjRightIdx j) ∧
        a_star = Polynomial.C C * deletedPairPoly (m + 2) (adjLeftIdx j) (adjRightIdx j) ∧
        adjGap (m + 2) j = minAdjGap (m + 2) ∧
        scvObj a_star = optVar m) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hdeg : a_star.natDegree = 0 := Nat.le_zero.mp hadeg
    set c₀ : ℝ := a_star.coeff 0
    have ha_eq : a_star = Polynomial.C c₀ := Polynomial.eq_C_of_natDegree_eq_zero hdeg
    have hc₀ : c₀ ≠ 0 := fun h ↦ ha (by rw [ha_eq, h, Polynomial.C_0])
    have ha_one : a_star = Polynomial.C c₀ * (1 : ℝ[X]) := by rw [ha_eq, mul_one]
    have hcenter : optCenter a_star = 2 := by
      rw [ha_one, optCenter_def, momentFunctional_C_mul c₀ 2 1, momentFunctional_C_mul c₀ 1 1,
        momentFunctional_one_eq 2, momentFunctional_one_eq 1]
      have hc₀2 : c₀ ^ 2 ≠ 0 := pow_ne_zero 2 hc₀
      field_simp
      norm_num
    have hrho : rhoObj a_star = 1 / 2 := by
      rw [ha_one, rhoObj_C_mul hc₀ 1, rhoObj_def, momentFunctional_one_eq 0,
        momentFunctional_one_eq 1, momentFunctional_one_eq 2]
      norm_num
    have heta : optEta a_star = 2 := by
      rw [optEta_def, hrho, hcenter]
      norm_num
    have hloss : lossPoly a_star = (Polynomial.X - Polynomial.C 2) ^ 2 - Polynomial.C 2 := by
      rw [lossPoly_def, hcenter, heta]
    have hprod : lossPoly a_star * a_star =
        Polynomial.C (2 * c₀) * Polynomial.genLaguerre ℝ 0 (0 + 2) := by
      change lossPoly a_star * a_star = Polynomial.C (2 * c₀) * Polynomial.genLaguerre ℝ 0 2
      rw [genLaguerre_zero_two_eq, hloss, ha_eq]
      refine Polynomial.funext fun t ↦ ?_
      simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_C]
      ring
    set j : Fin ((0 + 2) - 1) := ⟨0, by decide⟩
    have hquad : lossPoly a_star = quadPairPoly (0 + 2) (adjLeftIdx j) (adjRightIdx j) := by
      change lossPoly a_star = quadPairPoly 2 (adjLeftIdx (⟨0, by decide⟩ : Fin (2 - 1)))
        (adjRightIdx (⟨0, by decide⟩ : Fin (2 - 1)))
      rw [quadPairPoly_two_eq, hloss]
    have ha_del : a_star =
        Polynomial.C (2 * c₀) * deletedPairPoly (0 + 2) (adjLeftIdx j) (adjRightIdx j) := by
      change a_star = Polynomial.C (2 * c₀) *
        deletedPairPoly 2 (adjLeftIdx (⟨0, by decide⟩ : Fin (2 - 1)))
          (adjRightIdx (⟨0, by decide⟩ : Fin (2 - 1)))
      rw [deletedPairPoly_two_eq, ha_eq, ← Polynomial.C_mul]
      congr 1
      ring
    have hadj : adjGap (0 + 2) j = minAdjGap (0 + 2) := by
      change adjGap 2 (⟨0, by decide⟩ : Fin (2 - 1)) = minAdjGap 2
      obtain ⟨j', hj'⟩ := exists_minAdjGap_eq (le_refl 2)
      have hj_eq : (⟨0, by decide⟩ : Fin (2 - 1)) = j' := Fin.ext (by omega)
      rw [hj_eq, ← hj']
    have hscv : scvObj a_star = optVar 0 := by
      rw [ha_eq, scvObj_C_const hc₀, optVar_zero]
    exact ⟨hdeg, ⟨2 * c₀, mul_ne_zero (by norm_num) hc₀, hprod⟩,
      ⟨j, 2 * c₀, mul_ne_zero (by norm_num) hc₀, hquad, ha_del, hadj, hscv⟩⟩
  · have hmin_rho : ∀ a : ℝ[X], a ≠ 0 → a.natDegree ≤ m → rhoObj a_star ≤ rhoObj a :=
      fun a ha' hadeg' ↦ (rhoObj_le_iff_scvObj_le ha ha').mpr (hmin a ha' hadeg')
    have hscv_opt : scvObj a_star = optVar m := by
      rw [closedOptVar_eq_of_isMin ha hadeg hmin_rho, optVar_eq_closedOptVar m]
    have hrig := one_mode_laguerre_rigidity_of_optimizer hm ha hadeg hmin_rho
    rcases hrig with ⟨hdeg1, _⟩ | ⟨hdeg, c, hc, hprod⟩
    · obtain ⟨j, C, hC, _, ha_eq⟩ := (adjacency_branches_of_optimizer hm ha hadeg hmin_rho).1 hdeg1
      have hge : minAdjGap (m + 1) ≤ scvObj a_star := by
        rw [ha_eq, scvObj_C_mul hC, scvObj_deletedPairPoly_adj (m + 1) (by omega) j]
        exact minAdjGap_le (by omega) j
      have hlt : minAdjGap (m + 2) < minAdjGap (m + 1) :=
        minAdjGap_succ_lt (by omega : 2 ≤ m + 1)
      rw [hscv_opt, optVar_eq_minAdjGap m] at hge
      linarith
    · obtain ⟨j, C, hC, hloss, ha_eq⟩ :=
        (adjacency_branches_of_optimizer hm ha hadeg hmin_rho).2 hdeg
      have hadj : adjGap (m + 2) j = minAdjGap (m + 2) := by
        have h1 : scvObj a_star = adjGap (m + 2) j := by
          rw [ha_eq, scvObj_C_mul hC, scvObj_deletedPairPoly_adj (m + 2) (by omega) j]
        rw [← h1, hscv_opt, optVar_eq_minAdjGap m]
      exact ⟨hdeg, ⟨c, hc, hprod⟩, ⟨j, C, hC, hloss, ha_eq, hadj, hscv_opt⟩⟩

/-- Optimal kernel structure theorem formulated from `rhoObj`-minimality on `P_m \ {0}`. -/
theorem optimal_kernel_structure_of_rhoMin {m : ℕ} {a_star : ℝ[X]}
    (ha : a_star ≠ 0) (hadeg : a_star.natDegree ≤ m)
    (hmin : ∀ a : ℝ[X], a ≠ 0 → a.natDegree ≤ m → rhoObj a_star ≤ rhoObj a) :
    a_star.natDegree = m ∧
      (∃ c : ℝ, c ≠ 0 ∧
        lossPoly a_star * a_star = Polynomial.C c * Polynomial.genLaguerre ℝ 0 (m + 2)) ∧
      (∃ j : Fin ((m + 2) - 1), ∃ C : ℝ, C ≠ 0 ∧
        lossPoly a_star = quadPairPoly (m + 2) (adjLeftIdx j) (adjRightIdx j) ∧
        a_star = Polynomial.C C * deletedPairPoly (m + 2) (adjLeftIdx j) (adjRightIdx j) ∧
        adjGap (m + 2) j = minAdjGap (m + 2) ∧
        scvObj a_star = optVar m) :=
  optimal_kernel_structure ha hadeg fun a ha' hadeg' ↦
    (rhoObj_le_iff_scvObj_le ha ha').mp (hmin a ha' hadeg')

/-- **Converse optimality**: for every `m : ℕ`, every minimizing adjacent pair `j` of
`L_{m+2}`, and every `C ≠ 0`, `C * deletedPairPoly (m + 2) (adjLeftIdx j) (adjRightIdx j)` has
exact degree `m` and minimizes `scvObj` over all nonzero polynomials of degree at most `m`. -/
theorem isMin_deletedPairPoly_of_adjGap_eq (m : ℕ) (j : Fin ((m + 2) - 1))
    (hadj : adjGap (m + 2) j = minAdjGap (m + 2)) {C : ℝ} (hC : C ≠ 0) :
    let a := Polynomial.C C * deletedPairPoly (m + 2) (adjLeftIdx j) (adjRightIdx j)
    a ≠ 0 ∧ a.natDegree = m ∧ scvObj a = optVar m ∧
      ∀ b : ℝ[X], b ≠ 0 → b.natDegree ≤ m → scvObj a ≤ scvObj b := by
  intro a
  have hjk : adjLeftIdx j ≠ adjRightIdx j := (adjLeftIdx_lt_adjRightIdx j).ne
  have ha : a ≠ 0 := mul_ne_zero (Polynomial.C_ne_zero.mpr hC) (deletedPairPoly_ne_zero hjk)
  have hdeg : a.natDegree = m := by
    rw [Polynomial.natDegree_C_mul hC, natDegree_deletedPairPoly (by omega) hjk]
    omega
  have hscv : scvObj a = optVar m := by
    rw [scvObj_C_mul hC, scvObj_deletedPairPoly_adj (m + 2) (by omega) j, hadj,
      ← optVar_eq_minAdjGap m]
  refine ⟨ha, hdeg, hscv, fun b hb hbdeg ↦ ?_⟩
  rw [hscv, optVar_eq_closedOptVar m]
  exact closedOptVar_le hb hbdeg

/-! ### Section 3: Optimal Unit-Damping Kernel, Moments, and Optimal Mean-One Kernel -/

/-- Optimal unit-mean centering rate `λ_{m,j} = centerRate (deletedPairPoly (m + 2) j (j + 1))`
for deleting the `j`-th adjacent pair of zeros of `L_{m+2}`. -/
noncomputable def optCenterRate (m : ℕ) (j : Fin ((m + 2) - 1)) : ℝ :=
  centerRate (deletedPairPoly (m + 2) (adjLeftIdx j) (adjRightIdx j))

/-- Definitional expansion of `optCenterRate`. -/
theorem optCenterRate_def (m : ℕ) (j : Fin ((m + 2) - 1)) :
    optCenterRate m j =
      centerRate (deletedPairPoly (m + 2) (adjLeftIdx j) (adjRightIdx j)) :=
  rfl

/-- Strict positivity `0 < optCenterRate m j`. -/
theorem optCenterRate_pos (m : ℕ) (j : Fin ((m + 2) - 1)) : 0 < optCenterRate m j :=
  centerRate_pos (deletedPairPoly_ne_zero (adjLeftIdx_lt_adjRightIdx j).ne)

/-- Closed-form harmonic-mean formula `λ_{m,j} = 2 x y / (x + y)` in terms of the deleted adjacent
Laguerre zeros `x < y`. -/
theorem optCenterRate_eq (m : ℕ) (j : Fin ((m + 2) - 1)) :
    optCenterRate m j =
      2 * laguerreNode (m + 2) (adjLeftIdx j) * laguerreNode (m + 2) (adjRightIdx j) /
        (laguerreNode (m + 2) (adjLeftIdx j) + laguerreNode (m + 2) (adjRightIdx j)) :=
  centerRate_deletedPairPoly (by omega) (adjLeftIdx_lt_adjRightIdx j)

/-- Optimal mean-one polynomial-square kernel density `κ_{m,j}^*(u)` associated with deleting the
`j`-th adjacent pair of zeros of `L_{m+2}`. -/
noncomputable def optMeanOneKernel (m : ℕ) (j : Fin ((m + 2) - 1)) (u : ℝ) : ℝ :=
  kernel (optCenterRate m j) (deletedPairPoly (m + 2) (adjLeftIdx j) (adjRightIdx j)) u

/-- Definitional expansion of `optMeanOneKernel`. -/
theorem optMeanOneKernel_def (m : ℕ) (j : Fin ((m + 2) - 1)) (u : ℝ) :
    optMeanOneKernel m j u =
      kernel (optCenterRate m j) (deletedPairPoly (m + 2) (adjLeftIdx j) (adjRightIdx j)) u :=
  rfl

private lemma eval_deletedPairPoly_eq_div {n : ℕ} {j k : Fin n} (hjk : j ≠ k) {z : ℝ}
    (hzx : z ≠ laguerreNode n j) (hzy : z ≠ laguerreNode n k) :
    (deletedPairPoly n j k).eval z =
      (Polynomial.genLaguerre ℝ 0 n).eval z /
        ((z - laguerreNode n j) * (z - laguerreNode n k)) := by
  have hmul := congrArg (Polynomial.eval z) (quadPairPoly_mul_deletedPairPoly hjk)
  rw [Polynomial.eval_mul, eval_quadPairPoly] at hmul
  have hden : (z - laguerreNode n j) * (z - laguerreNode n k) ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr hzx) (sub_ne_zero.mpr hzy)
  exact eq_div_of_mul_eq hden (by linear_combination hmul)

private lemma inv_momentFunctional_zero_deletedPairPoly (n : ℕ) (hn : 2 ≤ n) (j : Fin (n - 1)) :
    (momentFunctional 0 (deletedPairPoly n (adjLeftIdx j) (adjRightIdx j)))⁻¹ =
      laguerreNode n (adjLeftIdx j) * laguerreNode n (adjRightIdx j) *
        (laguerreNode n (adjRightIdx j) - laguerreNode n (adjLeftIdx j)) ^ 2 /
        (laguerreNode n (adjLeftIdx j) + laguerreNode n (adjRightIdx j)) := by
  rw [momentFunctional_zero_deletedPairPoly hn (adjLeftIdx_lt_adjRightIdx j), inv_div]

/-- Normalized unit-damping density formula for the deleted-pair polynomial `a_star`. -/
theorem kernel_one_optimal_eq (m : ℕ) (j : Fin ((m + 2) - 1)) {C : ℝ} (hC : C ≠ 0) (z : ℝ) :
    let n := m + 2
    let x := laguerreNode n (adjLeftIdx j)
    let y := laguerreNode n (adjRightIdx j)
    let a_star := Polynomial.C C * deletedPairPoly n (adjLeftIdx j) (adjRightIdx j)
    kernel 1 a_star z =
      if 0 ≤ z then
        (x * y * (y - x) ^ 2 / (x + y)) * Real.exp (-z) *
          ((deletedPairPoly n (adjLeftIdx j) (adjRightIdx j)).eval z) ^ 2
      else 0 := by
  intro n x y a_star
  rw [kernel_C_mul 1 hC, kernel_def]
  split_ifs with hz
  · rw [div_eq_mul_inv, inv_momentFunctional_zero_deletedPairPoly n (by omega) j]
    dsimp only [n, x, y]
    simp only [one_mul, neg_one_mul]
    ring
  · rfl

/-- Normalized unit-damping density formula on `[0, ∞)` for the deleted-pair polynomial
`a_star`. -/
theorem kernel_one_optimal_eq_of_nonneg (m : ℕ) (j : Fin ((m + 2) - 1)) {C : ℝ} (hC : C ≠ 0)
    {z : ℝ} (hz : 0 ≤ z) :
    let n := m + 2
    let x := laguerreNode n (adjLeftIdx j)
    let y := laguerreNode n (adjRightIdx j)
    let a_star := Polynomial.C C * deletedPairPoly n (adjLeftIdx j) (adjRightIdx j)
    kernel 1 a_star z =
      (x * y * (y - x) ^ 2 / (x + y)) * Real.exp (-z) *
        ((deletedPairPoly n (adjLeftIdx j) (adjRightIdx j)).eval z) ^ 2 := by
  intro n x y a_star
  rw [kernel_one_optimal_eq m j hC z, ite_eq_left hz]

/-- Normalized unit-damping density formula away from the deleted Laguerre zeros `x` and `y`. -/
theorem kernel_one_optimal_eq_div (m : ℕ) (j : Fin ((m + 2) - 1)) {C : ℝ} (hC : C ≠ 0)
    {z : ℝ} (hzx : z ≠ laguerreNode (m + 2) (adjLeftIdx j))
    (hzy : z ≠ laguerreNode (m + 2) (adjRightIdx j)) :
    let n := m + 2
    let x := laguerreNode n (adjLeftIdx j)
    let y := laguerreNode n (adjRightIdx j)
    let a_star := Polynomial.C C * deletedPairPoly n (adjLeftIdx j) (adjRightIdx j)
    kernel 1 a_star z =
      if 0 ≤ z then
        (x * y * (y - x) ^ 2 / (x + y)) * Real.exp (-z) *
          ((Polynomial.genLaguerre ℝ 0 n).eval z / ((z - x) * (z - y))) ^ 2
      else 0 := by
  intro n x y a_star
  rw [kernel_one_optimal_eq m j hC z,
    eval_deletedPairPoly_eq_div (adjLeftIdx_lt_adjRightIdx j).ne hzx hzy]

/-- Normalized unit-damping density formula on `[0, ∞)` away from `x` and `y`. -/
theorem kernel_one_optimal_eq_div_of_nonneg (m : ℕ) (j : Fin ((m + 2) - 1)) {C : ℝ} (hC : C ≠ 0)
    {z : ℝ} (hz : 0 ≤ z) (hzx : z ≠ laguerreNode (m + 2) (adjLeftIdx j))
    (hzy : z ≠ laguerreNode (m + 2) (adjRightIdx j)) :
    let n := m + 2
    let x := laguerreNode n (adjLeftIdx j)
    let y := laguerreNode n (adjRightIdx j)
    let a_star := Polynomial.C C * deletedPairPoly n (adjLeftIdx j) (adjRightIdx j)
    kernel 1 a_star z =
      (x * y * (y - x) ^ 2 / (x + y)) * Real.exp (-z) *
        ((Polynomial.genLaguerre ℝ 0 n).eval z / ((z - x) * (z - y))) ^ 2 := by
  intro n x y a_star
  rw [kernel_one_optimal_eq_div m j hC hzx hzy, ite_eq_left hz]

/-- First moment `E[T_{a_*}] = 2 x y / (x + y)` of the unit-damping optimal randomizer. -/
theorem integral_id_kernelMeasure_one_optimal (m : ℕ) (j : Fin ((m + 2) - 1))
    {C : ℝ} (hC : C ≠ 0) :
    let n := m + 2
    let x := laguerreNode n (adjLeftIdx j)
    let y := laguerreNode n (adjRightIdx j)
    let a_star := Polynomial.C C * deletedPairPoly n (adjLeftIdx j) (adjRightIdx j)
    ∫ u, u ∂(kernelMeasure 1 a_star) = 2 * x * y / (x + y) := by
  intro n x y a_star
  have hjk := adjLeftIdx_lt_adjRightIdx j
  have hd_ne : deletedPairPoly n (adjLeftIdx j) (adjRightIdx j) ≠ 0 :=
    deletedPairPoly_ne_zero hjk.ne
  have ha_ne : a_star ≠ 0 := mul_ne_zero (Polynomial.C_ne_zero.mpr hC) hd_ne
  rw [integral_id_kernelMeasure one_pos ha_ne, momentFunctional_C_mul C 1,
    momentFunctional_C_mul C 0]
  have hC2 : C ^ 2 ≠ 0 := pow_ne_zero 2 hC
  have hdiv : C ^ 2 * momentFunctional 1 (deletedPairPoly n (adjLeftIdx j) (adjRightIdx j)) /
      (1 * (C ^ 2 * momentFunctional 0 (deletedPairPoly n (adjLeftIdx j) (adjRightIdx j)))) =
      centerRate (deletedPairPoly n (adjLeftIdx j) (adjRightIdx j)) := by
    rw [centerRate_def]
    field_simp
  rw [hdiv]
  exact centerRate_deletedPairPoly (by omega : 2 ≤ n) hjk

/-- Second moment `E[T_{a_*}^2] = x y` of the unit-damping optimal randomizer. -/
theorem integral_sq_kernelMeasure_one_optimal (m : ℕ) (j : Fin ((m + 2) - 1))
    {C : ℝ} (hC : C ≠ 0) :
    let n := m + 2
    let x := laguerreNode n (adjLeftIdx j)
    let y := laguerreNode n (adjRightIdx j)
    let a_star := Polynomial.C C * deletedPairPoly n (adjLeftIdx j) (adjRightIdx j)
    ∫ u, u ^ 2 ∂(kernelMeasure 1 a_star) = x * y := by
  intro n x y a_star
  have hjk := adjLeftIdx_lt_adjRightIdx j
  have hd_ne : deletedPairPoly n (adjLeftIdx j) (adjRightIdx j) ≠ 0 :=
    deletedPairPoly_ne_zero hjk.ne
  have ha_ne : a_star ≠ 0 := mul_ne_zero (Polynomial.C_ne_zero.mpr hC) hd_ne
  rw [integral_sq_kernelMeasure one_pos ha_ne, momentFunctional_C_mul C 2,
    momentFunctional_C_mul C 0, one_pow, one_mul, div_eq_mul_inv, mul_inv,
    inv_momentFunctional_zero_deletedPairPoly n (by omega) j,
    momentFunctional_two_deletedPairPoly (by omega : 2 ≤ n) hjk]
  have hC2 : C ^ 2 ≠ 0 := pow_ne_zero 2 hC
  have hxy_ne : x + y ≠ 0 :=
    (add_pos (laguerreNode_pos n (adjLeftIdx j)) (laguerreNode_pos n (adjRightIdx j))).ne'
  have hsub_ne : y - x ≠ 0 := sub_ne_zero.mpr (strictMono_laguerreNode n hjk).ne'
  dsimp only [n, x, y] at hxy_ne hsub_ne ⊢
  field_simp

/-- Closed-form density expression for the optimal mean-one kernel `optMeanOneKernel m j u`. -/
theorem optMeanOneKernel_eq (m : ℕ) (j : Fin ((m + 2) - 1)) (u : ℝ) :
    let n := m + 2
    let x := laguerreNode n (adjLeftIdx j)
    let y := laguerreNode n (adjRightIdx j)
    let lam := optCenterRate m j
    optMeanOneKernel m j u =
      if 0 ≤ u then
        lam * (x * y * (y - x) ^ 2 / (x + y)) * Real.exp (-lam * u) *
          ((deletedPairPoly n (adjLeftIdx j) (adjRightIdx j)).eval (lam * u)) ^ 2
      else 0 := by
  intro n x y lam
  rw [optMeanOneKernel_def, kernel_def]
  split_ifs with hu
  · rw [div_eq_mul_inv, inv_momentFunctional_zero_deletedPairPoly n (by omega) j]
    dsimp only [n, x, y, lam]
    ring
  · rfl

/-- Closed-form density expression on `[0, ∞)` for `optMeanOneKernel m j u`. -/
theorem optMeanOneKernel_eq_of_nonneg (m : ℕ) (j : Fin ((m + 2) - 1)) {u : ℝ} (hu : 0 ≤ u) :
    let n := m + 2
    let x := laguerreNode n (adjLeftIdx j)
    let y := laguerreNode n (adjRightIdx j)
    let lam := optCenterRate m j
    optMeanOneKernel m j u =
      lam * (x * y * (y - x) ^ 2 / (x + y)) * Real.exp (-lam * u) *
        ((deletedPairPoly n (adjLeftIdx j) (adjRightIdx j)).eval (lam * u)) ^ 2 := by
  intro n x y lam
  rw [optMeanOneKernel_eq m j u, ite_eq_left hu]

/-- Closed-form quotient expression for `optMeanOneKernel m j u` away from the deleted zeros. -/
theorem optMeanOneKernel_eq_div (m : ℕ) (j : Fin ((m + 2) - 1)) {u : ℝ}
    (hux : optCenterRate m j * u ≠ laguerreNode (m + 2) (adjLeftIdx j))
    (huy : optCenterRate m j * u ≠ laguerreNode (m + 2) (adjRightIdx j)) :
    let n := m + 2
    let x := laguerreNode n (adjLeftIdx j)
    let y := laguerreNode n (adjRightIdx j)
    let lam := optCenterRate m j
    optMeanOneKernel m j u =
      if 0 ≤ u then
        lam * (x * y * (y - x) ^ 2 / (x + y)) * Real.exp (-lam * u) *
          ((Polynomial.genLaguerre ℝ 0 n).eval (lam * u) / ((lam * u - x) * (lam * u - y))) ^ 2
      else 0 := by
  intro n x y lam
  rw [optMeanOneKernel_eq m j u,
    eval_deletedPairPoly_eq_div (adjLeftIdx_lt_adjRightIdx j).ne hux huy]

/-- Closed-form quotient expression on `[0, ∞)` for `optMeanOneKernel m j u` away from the
deleted zeros. -/
theorem optMeanOneKernel_eq_div_of_nonneg (m : ℕ) (j : Fin ((m + 2) - 1)) {u : ℝ} (hu : 0 ≤ u)
    (hux : optCenterRate m j * u ≠ laguerreNode (m + 2) (adjLeftIdx j))
    (huy : optCenterRate m j * u ≠ laguerreNode (m + 2) (adjRightIdx j)) :
    let n := m + 2
    let x := laguerreNode n (adjLeftIdx j)
    let y := laguerreNode n (adjRightIdx j)
    let lam := optCenterRate m j
    optMeanOneKernel m j u =
      lam * (x * y * (y - x) ^ 2 / (x + y)) * Real.exp (-lam * u) *
        ((Polynomial.genLaguerre ℝ 0 n).eval (lam * u) / ((lam * u - x) * (lam * u - y))) ^ 2 := by
  intro n x y lam
  rw [optMeanOneKernel_eq_div m j hux huy, ite_eq_left hu]

/-- Unit total mass `∫_0^∞ κ_{m,j}^*(u) du = 1` of the optimal mean-one kernel. -/
theorem integral_optMeanOneKernel_eq_one (m : ℕ) (j : Fin ((m + 2) - 1)) :
    ∫ u in Set.Ioi (0 : ℝ), optMeanOneKernel m j u = 1 := by
  simp_rw [optMeanOneKernel_def]
  exact integral_kernel (optCenterRate_pos m j)
    (deletedPairPoly_ne_zero (adjLeftIdx_lt_adjRightIdx j).ne)

/-- Unit mean `∫_0^∞ u κ_{m,j}^*(u) du = 1` of the optimal mean-one kernel. -/
theorem integral_mul_optMeanOneKernel_eq_one (m : ℕ) (j : Fin ((m + 2) - 1)) :
    ∫ u in Set.Ioi (0 : ℝ), u * optMeanOneKernel m j u = 1 := by
  simp_rw [optMeanOneKernel_def, optCenterRate_def]
  exact integral_mul_kernel_centerRate
    (deletedPairPoly_ne_zero (adjLeftIdx_lt_adjRightIdx j).ne)

/-- Expectation `E[U_{m,j}^*] = 1` under the optimal mean-one kernel measure. -/
theorem integral_id_kernelMeasure_optMeanOneKernel (m : ℕ) (j : Fin ((m + 2) - 1)) :
    ∫ u, u ∂(kernelMeasure (optCenterRate m j)
      (deletedPairPoly (m + 2) (adjLeftIdx j) (adjRightIdx j))) = 1 := by
  rw [optCenterRate_def]
  exact integral_id_kernelMeasure_centerRate
    (deletedPairPoly_ne_zero (adjLeftIdx_lt_adjRightIdx j).ne)

/-- Variance `Var(U_{m,j}^*) = adjGap (m + 2) j` under the optimal mean-one kernel measure. -/
theorem variance_kernelMeasure_optMeanOneKernel (m : ℕ) (j : Fin ((m + 2) - 1)) :
    ProbabilityTheory.variance id (kernelMeasure (optCenterRate m j)
      (deletedPairPoly (m + 2) (adjLeftIdx j) (adjRightIdx j))) = adjGap (m + 2) j := by
  rw [optCenterRate_def,
    variance_kernelMeasure_centerRate (deletedPairPoly_ne_zero (adjLeftIdx_lt_adjRightIdx j).ne),
    scvObj_deletedPairPoly_adj (m + 2) (by omega) j]

/-- Minimal variance attainment `Var(U_{m,j}^*) = optVar m` whenever `j` attains
`minAdjGap (m + 2)`. -/
theorem variance_kernelMeasure_optMeanOneKernel_eq_optVar (m : ℕ) (j : Fin ((m + 2) - 1))
    (hadj : adjGap (m + 2) j = minAdjGap (m + 2)) :
    ProbabilityTheory.variance id (kernelMeasure (optCenterRate m j)
      (deletedPairPoly (m + 2) (adjLeftIdx j) (adjRightIdx j))) = optVar m := by
  rw [variance_kernelMeasure_optMeanOneKernel m j, hadj, ← optVar_eq_minAdjGap m]

/-- At degree `m = 0`, the unit-mean centering rate equals `1`. -/
theorem optCenterRate_zero (j : Fin ((0 + 2) - 1)) : optCenterRate 0 j = 1 := by
  have hj : j = ⟨0, by decide⟩ := Fin.ext (by omega)
  subst hj
  change centerRate (deletedPairPoly 2 (adjLeftIdx (⟨0, by decide⟩ : Fin (2 - 1)))
    (adjRightIdx (⟨0, by decide⟩ : Fin (2 - 1)))) = 1
  rw [deletedPairPoly_two_eq]
  exact centerRate_C_const (by norm_num)

/-- At degree `m = 0`, the optimal mean-one kernel reduces to the unit-rate exponential
density. -/
theorem optMeanOneKernel_zero_eq_exp (j : Fin ((0 + 2) - 1)) (u : ℝ) :
    optMeanOneKernel 0 j u = if 0 ≤ u then Real.exp (-u) else 0 := by
  have hj : j = ⟨0, by decide⟩ := Fin.ext (by omega)
  subst hj
  rw [optMeanOneKernel_def, optCenterRate_zero]
  change kernel 1 (deletedPairPoly 2 (adjLeftIdx (⟨0, by decide⟩ : Fin (2 - 1)))
    (adjRightIdx (⟨0, by decide⟩ : Fin (2 - 1)))) u = if 0 ≤ u then Real.exp (-u) else 0
  rw [deletedPairPoly_two_eq, kernel_def]
  split_ifs with hu
  · have h1 : Polynomial.C (1 / 2 : ℝ) = Polynomial.C (1 / 2 : ℝ) * (1 : ℝ[X]) := (mul_one _).symm
    rw [h1, momentFunctional_C_mul (1 / 2 : ℝ) 0 1, momentFunctional_one_eq 0]
    simp only [one_mul, neg_one_mul, Polynomial.eval_C, mul_one, Nat.factorial_zero, Nat.cast_one]
    have hc : (1 / 2 : ℝ) ^ 2 ≠ 0 := by norm_num
    field_simp
  · rfl

/-- At degree `m = 0`, the optimal mean-one kernel equals `exp (-u)` on `[0, ∞)`. -/
theorem optMeanOneKernel_zero_eq_exp_of_nonneg (j : Fin ((0 + 2) - 1)) {u : ℝ} (hu : 0 ≤ u) :
    optMeanOneKernel 0 j u = Real.exp (-u) := by
  rw [optMeanOneKernel_zero_eq_exp j u, ite_eq_left hu]

/-! ### Section 4: Constructive Jacobi Spectral Algorithm and Erlang Benchmark -/

/-- The `r`-th smallest eigenvalue `x_{r+1, n}` of the symmetric tridiagonal Laguerre Jacobi matrix
`laguerreJacobiMatrix n`, indexed in increasing order by `r : Fin n`. -/
noncomputable def jacobiSortedNode (n : ℕ) (r : Fin n) : ℝ :=
  (laguerreJacobiMatrix_isHermitian n).eigenvalues₀
    ⟨n - 1 - (r : ℕ), by have hr := r.isLt; rw [Fintype.card_fin]; omega⟩

/-- Definitional expansion of `jacobiSortedNode`. -/
theorem jacobiSortedNode_def (n : ℕ) (r : Fin n) :
    jacobiSortedNode n r =
      (laguerreJacobiMatrix_isHermitian n).eigenvalues₀
        ⟨n - 1 - (r : ℕ), by have hr := r.isLt; rw [Fintype.card_fin]; omega⟩ :=
  rfl

/-- Strict monotonicity of the sorted Jacobi eigenvalues `jacobiSortedNode n` on `Fin n`. -/
theorem strictMono_jacobiSortedNode (n : ℕ) : StrictMono (jacobiSortedNode n) := by
  intro r₁ r₂ hr
  rw [jacobiSortedNode_def, jacobiSortedNode_def]
  have hr1 : (r₁ : ℕ) < n := r₁.isLt
  have hr2 : (r₂ : ℕ) < n := r₂.isLt
  have hr12 : (r₁ : ℕ) < (r₂ : ℕ) := hr
  have hlt :
      (⟨n - 1 - (r₂ : ℕ), by rw [Fintype.card_fin]; omega⟩ : Fin (Fintype.card (Fin n))) <
      ⟨n - 1 - (r₁ : ℕ), by rw [Fintype.card_fin]; omega⟩ := by
    rw [Fin.mk_lt_mk]
    omega
  exact strictAnti_eigenvalues₀_laguerreJacobiMatrix n hlt

/-- Spectral equivalence: the `r`-th smallest eigenvalue of `laguerreJacobiMatrix n` equals the
`r`-th smallest Laguerre zero `laguerreNode n r`. -/
theorem jacobiSortedNode_eq_laguerreNode (n : ℕ) (r : Fin n) :
    jacobiSortedNode n r = laguerreNode n r := by
  have hroots : ∀ s : Fin n, ∃ t : Fin n, laguerreNode n t = jacobiSortedNode n s := by
    intro s
    have h := (laguerreJacobiMatrix_isHermitian n).roots_charpoly_eq_eigenvalues₀
    have hc : (-1 : ℝ) ^ n * (n ! : ℝ) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (by norm_num)) (Nat.cast_ne_zero.mpr n.factorial_ne_zero)
    rw [charpoly_laguerreJacobiMatrix, monicLaguerre_def, Polynomial.roots_C_mul _ hc] at h
    have heq : Multiset.map (laguerreJacobiMatrix_isHermitian n).eigenvalues₀ Finset.univ.val =
        (Polynomial.genLaguerre ℝ 0 n).roots := by
      simpa using h.symm
    have hmem : jacobiSortedNode n s ∈ (Polynomial.genLaguerre ℝ 0 n).roots := by
      rw [← heq, jacobiSortedNode_def]
      exact Multiset.mem_map_of_mem _ (Finset.mem_univ
        (⟨n - 1 - (s : ℕ), by have hs := s.isLt; rw [Fintype.card_fin]; omega⟩ :
          Fin (Fintype.card (Fin n))))
    exact (mem_roots_laguerre_iff n).mp hmem
  choose phi hphi using hroots
  have hphi_mono : StrictMono phi := by
    intro s₁ s₂ hs
    have hlt : laguerreNode n (phi s₁) < laguerreNode n (phi s₂) := by
      rw [hphi s₁, hphi s₂]
      exact strictMono_jacobiSortedNode n hs
    exact (strictMono_laguerreNode n).lt_iff_lt.mp hlt
  have hbij : Function.Bijective phi := Finite.injective_iff_bijective.mp hphi_mono.injective
  have hsum : ∑ s : Fin n, (phi s : ℕ) = ∑ s : Fin n, (s : ℕ) :=
    Fintype.sum_bijective phi hbij _ _ (fun _ ↦ rfl)
  have hphi_eq : phi r = r := by
    by_contra hne
    have hle : r ≤ phi r := hphi_mono.id_le r
    have hlt : (r : ℕ) < (phi r : ℕ) := lt_of_le_of_ne hle (fun h ↦ hne (Fin.ext h.symm))
    have hsum_lt : ∑ s : Fin n, (s : ℕ) < ∑ s : Fin n, (phi s : ℕ) :=
      Finset.sum_lt_sum (fun s _ ↦ hphi_mono.id_le s) ⟨r, Finset.mem_univ r, hlt⟩
    omega
  rw [← hphi r, hphi_eq]

/-- Adjacent relative gap score computed directly from the sorted eigenvalues of the Jacobi
matrix `laguerreJacobiMatrix (m + 2)` via `sinh^2((log(x_{j+1} / x_j)) / 2)`. -/
noncomputable def jacobiAdjGap (m : ℕ) (j : Fin ((m + 2) - 1)) : ℝ :=
  Real.sinh ((Real.log (jacobiSortedNode (m + 2) (adjRightIdx j) /
    jacobiSortedNode (m + 2) (adjLeftIdx j))) / 2) ^ 2

/-- Definitional expansion of `jacobiAdjGap`. -/
theorem jacobiAdjGap_def (m : ℕ) (j : Fin ((m + 2) - 1)) :
    jacobiAdjGap m j =
      Real.sinh ((Real.log (jacobiSortedNode (m + 2) (adjRightIdx j) /
        jacobiSortedNode (m + 2) (adjLeftIdx j))) / 2) ^ 2 :=
  rfl

/-- Minimum adjacent relative gap computed from the spectrum of `laguerreJacobiMatrix (m + 2)`. -/
noncomputable def jacobiMinAdjGap (m : ℕ) : ℝ :=
  (Finset.univ : Finset (Fin ((m + 2) - 1))).inf'
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (jacobiAdjGap m)

/-- Definitional expansion of `jacobiMinAdjGap`. -/
theorem jacobiMinAdjGap_def (m : ℕ) :
    jacobiMinAdjGap m =
      (Finset.univ : Finset (Fin ((m + 2) - 1))).inf'
        ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (jacobiAdjGap m) :=
  rfl

/-- Exact equality `jacobiAdjGap m j = adjGap (m + 2) j` for every adjacent pair `j`. -/
theorem jacobiAdjGap_eq_adjGap (m : ℕ) (j : Fin ((m + 2) - 1)) :
    jacobiAdjGap m j = adjGap (m + 2) j := by
  rw [jacobiAdjGap_def, jacobiSortedNode_eq_laguerreNode, jacobiSortedNode_eq_laguerreNode]
  have hx : 0 < laguerreNode (m + 2) (adjLeftIdx j) := laguerreNode_pos (m + 2) (adjLeftIdx j)
  have hy : 0 < laguerreNode (m + 2) (adjRightIdx j) := laguerreNode_pos (m + 2) (adjRightIdx j)
  have hxy : laguerreNode (m + 2) (adjLeftIdx j) < laguerreNode (m + 2) (adjRightIdx j) :=
    strictMono_laguerreNode (m + 2) (adjLeftIdx_lt_adjRightIdx j)
  rw [Real.log_div hy.ne' hx.ne', ← adjGap_eq_sinh_sq hx hxy, adjGap_def]
  simp_rw [laguerreNode_def]

/-- **Jacobi spectral algorithm correctness**: the minimum adjacent relative gap computed from the
eigenvalues of `laguerreJacobiMatrix (m + 2)` equals `optVar m` for every `m : ℕ`. -/
theorem jacobiMinAdjGap_eq_optVar (m : ℕ) : jacobiMinAdjGap m = optVar m := by
  rw [jacobiMinAdjGap_def, optVar_eq_minAdjGap m, minAdjGap_def,
    dite_eq_left (by omega : 2 ≤ m + 2)]
  congr 1
  ext j
  exact jacobiAdjGap_eq_adjGap m j

/-- Every minimizer `j_star` of `jacobiAdjGap m` produces an optimal mean-one kernel
`optMeanOneKernel m j_star` of unit mass, unit mean, and variance `optVar m`. -/
theorem optMeanOneKernel_of_isMin_jacobiAdjGap (m : ℕ) (j_star : Fin ((m + 2) - 1))
    (hmin : ∀ j : Fin ((m + 2) - 1), jacobiAdjGap m j_star ≤ jacobiAdjGap m j) :
    jacobiAdjGap m j_star = optVar m ∧
      (∫ u in Set.Ioi (0 : ℝ), optMeanOneKernel m j_star u = 1) ∧
      (∫ u, u ∂(kernelMeasure (optCenterRate m j_star)
        (deletedPairPoly (m + 2) (adjLeftIdx j_star) (adjRightIdx j_star))) = 1) ∧
      ProbabilityTheory.variance id (kernelMeasure (optCenterRate m j_star)
        (deletedPairPoly (m + 2) (adjLeftIdx j_star) (adjRightIdx j_star))) = optVar m := by
  have hmin_eq : jacobiAdjGap m j_star = jacobiMinAdjGap m :=
    le_antisymm (Finset.le_inf' _ _ fun j _ ↦ hmin j)
      (Finset.inf'_le (jacobiAdjGap m) (Finset.mem_univ j_star))
  have hval : jacobiAdjGap m j_star = optVar m := hmin_eq.trans (jacobiMinAdjGap_eq_optVar m)
  have hadj : adjGap (m + 2) j_star = minAdjGap (m + 2) := by
    rw [← jacobiAdjGap_eq_adjGap m j_star, hval, optVar_eq_minAdjGap m]
  exact ⟨hval, integral_optMeanOneKernel_eq_one m j_star,
    integral_id_kernelMeasure_optMeanOneKernel m j_star,
    variance_kernelMeasure_optMeanOneKernel_eq_optVar m j_star hadj⟩

/-- Existence of a Jacobi spectral minimizer `j_star` yielding an exact optimal mean-one kernel
`optMeanOneKernel m j_star` of variance `optVar m`. -/
theorem exists_jacobiMinAdjGap_index (m : ℕ) :
    ∃ j_star : Fin ((m + 2) - 1),
      (∀ j : Fin ((m + 2) - 1), jacobiAdjGap m j_star ≤ jacobiAdjGap m j) ∧
      jacobiAdjGap m j_star = optVar m ∧
      (∫ u in Set.Ioi (0 : ℝ), optMeanOneKernel m j_star u = 1) ∧
      (∫ u, u ∂(kernelMeasure (optCenterRate m j_star)
        (deletedPairPoly (m + 2) (adjLeftIdx j_star) (adjRightIdx j_star))) = 1) ∧
      ProbabilityTheory.variance id (kernelMeasure (optCenterRate m j_star)
        (deletedPairPoly (m + 2) (adjLeftIdx j_star) (adjRightIdx j_star))) = optVar m := by
  obtain ⟨j_star, _, hj_star⟩ := Finset.exists_mem_eq_inf'
    (s := (Finset.univ : Finset (Fin ((m + 2) - 1)))) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    (jacobiAdjGap m)
  have hmin : ∀ j : Fin ((m + 2) - 1), jacobiAdjGap m j_star ≤ jacobiAdjGap m j := fun j ↦ by
    rw [← hj_star]
    exact Finset.inf'_le (jacobiAdjGap m) (Finset.mem_univ j)
  exact ⟨j_star, hmin, optMeanOneKernel_of_isMin_jacobiAdjGap m j_star hmin⟩

/-- Moment functional evaluation `Q_k(X^m) = (2m + k)!` on monomials. -/
theorem momentFunctional_X_pow (k m : ℕ) :
    momentFunctional k (Polynomial.X ^ m) = ((2 * m + k)! : ℝ) := by
  rw [momentFunctional_eq_sum_two_mul, Polynomial.natDegree_X_pow]
  have hsq : (Polynomial.X ^ m : ℝ[X]) ^ 2 = Polynomial.X ^ (2 * m) := by
    rw [← pow_mul, mul_comm]
  rw [hsq]
  simp_rw [Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq' (Finset.range (2 * m + 1)) (2 * m) fun r ↦ ((r + k)! : ℝ),
    ite_eq_left (Finset.mem_range.mpr (Nat.lt_succ_self (2 * m)))]

/-- Unit-mean centering rate `centerRate (X^m) = 2m + 1` of the Erlang monomial. -/
theorem centerRate_X_pow (m : ℕ) :
    centerRate (Polynomial.X ^ m) = 2 * (m : ℝ) + 1 := by
  rw [centerRate_def, momentFunctional_X_pow 1 m, momentFunctional_X_pow 0 m, add_zero,
    Nat.factorial_succ]
  have hfac : ((2 * m)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * m))
  push_cast
  field_simp

/-- Squared coefficient of variation `scvObj (X^m) = 1 / (2m + 1)` of the order-`(2m + 1)`
Erlang monomial. -/
theorem erlang_poly_scvObj (m : ℕ) :
    scvObj (Polynomial.X ^ m) = 1 / (2 * (m : ℝ) + 1) := by
  rw [scvObj_def, momentFunctional_X_pow 0 m, momentFunctional_X_pow 1 m,
    momentFunctional_X_pow 2 m, add_zero, show 2 * m + 2 = (2 * m + 1) + 1 by omega,
    Nat.factorial_succ (2 * m + 1), Nat.factorial_succ (2 * m)]
  have hfac : ((2 * m)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * m))
  have hm1 : 2 * (m : ℝ) + 1 ≠ 0 := by positivity
  push_cast
  field_simp
  ring

/-- Identification of the centered monomial kernel `kernel (2m + 1) (X^m)` with the order-`(2m + 1)`
mean-one Erlang density `erlangDensity (2m) (2m + 1)`. -/
theorem kernel_X_pow_eq_erlangDensity (m : ℕ) (u : ℝ) :
    kernel (2 * (m : ℝ) + 1) (Polynomial.X ^ m) u =
      erlangDensity (2 * m) (2 * (m : ℝ) + 1) u := by
  rw [kernel_def, erlangDensity_def]
  split_ifs with hu
  · rw [momentFunctional_X_pow 0 m, add_zero]
    simp only [Polynomial.eval_pow, Polynomial.eval_X]
    rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm m 2,
      pow_succ (2 * (m : ℝ) + 1) (2 * m)]
    ring
  · rfl

/-- Non-strict Erlang benchmark comparison `optVar m ≤ 1 / (2m + 1)` for all `m : ℕ`. -/
theorem optVar_le_erlang (m : ℕ) : optVar m ≤ 1 / (2 * (m : ℝ) + 1) := by
  rw [← erlang_poly_scvObj m, optVar_eq_closedOptVar m]
  exact closedOptVar_le (pow_ne_zero m Polynomial.X_ne_zero) (Polynomial.natDegree_X_pow m).le

/-- Strict Erlang benchmark improvement `optVar m < 1 / (2m + 1)` for all `1 ≤ m`. -/
theorem optVar_lt_erlang {m : ℕ} (hm : 1 ≤ m) : optVar m < 1 / (2 * (m : ℝ) + 1) := by
  refine lt_of_le_of_ne (optVar_le_erlang m) fun heq ↦ ?_
  set a_star : ℝ[X] := Polynomial.X ^ m
  have ha : a_star ≠ 0 := pow_ne_zero m Polynomial.X_ne_zero
  have hadeg : a_star.natDegree ≤ m := (Polynomial.natDegree_X_pow m).le
  have hmin : ∀ a : ℝ[X], a ≠ 0 → a.natDegree ≤ m → scvObj a_star ≤ scvObj a := by
    intro a ha' hadeg'
    rw [erlang_poly_scvObj m, ← heq, optVar_eq_closedOptVar m]
    exact closedOptVar_le ha' hadeg'
  obtain ⟨_, _, j, C, _, _, ha_eq, _⟩ := optimal_kernel_structure ha hadeg hmin
  have hjk : adjLeftIdx j ≠ adjRightIdx j := (adjLeftIdx_lt_adjRightIdx j).ne
  have hj_lt : (j : ℕ) < m + 1 := j.isLt
  obtain ⟨r, hr_left, hr_right⟩ :
      ∃ r : Fin (m + 2), r ≠ adjLeftIdx j ∧ r ≠ adjRightIdx j := by
    by_cases hj0 : (j : ℕ) = 0
    · refine ⟨⟨2, by omega⟩, ?_, ?_⟩
      · intro h; have := congrArg Fin.val h; simp [hj0] at this
      · intro h; have := congrArg Fin.val h; simp [hj0] at this
    · refine ⟨⟨0, by omega⟩, ?_, ?_⟩
      · intro h; have := congrArg Fin.val h; simp at this; omega
      · intro h; have := congrArg Fin.val h; simp at this
  have heval_del : (deletedPairPoly (m + 2) (adjLeftIdx j) (adjRightIdx j)).eval
      (laguerreNode (m + 2) r) = 0 :=
    eval_deletedPairPoly_of_ne hjk hr_left hr_right
  have heval_star := congrArg (Polynomial.eval (laguerreNode (m + 2) r)) ha_eq
  simp only [a_star, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_mul, heval_del,
    mul_zero] at heval_star
  exact (laguerreNode_pos (m + 2) r).ne' (eq_zero_of_pow_eq_zero heval_star)

end Papers.arxiv_2608_29143

end
