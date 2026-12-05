module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael T. M. Emmerich, "Critical phase
   transitions in minimum-energy configurations for the exponential kernel family $e^{-|x-y|^q}$
   on the unit interval", arXiv:2603.28179, https://arxiv.org/abs/2603.28179. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Quadrature.FeketePoints
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Extremal
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
public import Papers.arxiv_2603_28179.Defs

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Topology.ClusterPt

/-!
# Small-Exponent Asymptotics, Fekete Limit, and Chebyshev–Lobatto Comparison

Asymptotic analysis of the discrete exponential pair energy $E_{k,q}(x) = \sum_{i < j} e^{-|x_j -
x_i|^q}$ in the small-exponent regime $q \to 0^+$ on $[0, 1]$, proved under standard Lean axioms:

- Quantitative quadratic remainder bounds for the pair kernel $\exp(-d^q) = e^{-1}(1 - q \log d) +
  O(q^2)$ on $d \in (0, 1]$ and for `pointEnergy k q x` on strictly increasing unit-interval
  configurations, together with pointwise $O(q^2)$ asymptotics as $q \to 0^+$ and uniform $O(q^2)$
  bounds on compact subsets of the open ordered unit simplex.
- The ordered $k$-point Fekete configuration `feketeUnitConfig k` on $[0, 1]$ given by the
  Gauss–Legendre–Lobatto nodes `Quadrature.gaussLobattoUnitNodes (k - 1)`, its unique global
  optimality for `Quadrature.vandermondeAbsProd` and `Quadrature.logVandermondeSum` on $[0, 1]$,
  and unconditional convergence of every family of global minimizers of `pointEnergy k q` on
  `orderedUnitConfigs k` to `feketeUnitConfig k` as $q \to 0^+$ for all $k \ge 2$.
- Affine Chebyshev–Lobatto configurations `chebyshevLobattoConfig k`, their connection to
  `Polynomial.Chebyshev.node` and extrema of `Polynomial.Chebyshev.T`, coincidence with
  `feketeUnitConfig k` for $k = 2, 3$, explicit closed forms for $k = 2, 3, 4, 5$, and
  genuine-carrier counterexamples at $k = 4$ showing that `chebyshevLobattoConfig 4` strictly
  falls short of maximizing the Vandermonde product and logarithmic energy on $[0, 1]$ and is not
  the $q \to 0^+$ limit of energy minimizers.

## Main declarations

- `Papers.arxiv_2603_28179.abs_expKernel_sub_smallQ_le`,
  `Papers.arxiv_2603_28179.abs_pointEnergy_sub_smallQ_le`,
  `Papers.arxiv_2603_28179.pointEnergy_small_q_isBigO`,
  `Papers.arxiv_2603_28179.openOrderedUnitSimplex`,
  `Papers.arxiv_2603_28179.exists_uniform_small_q_bound_on_strictMono_isCompact`,
  `Papers.arxiv_2603_28179.exists_uniform_small_q_bound_on_isCompact`.
- `Papers.arxiv_2603_28179.feketeUnitConfig`,
  `Papers.arxiv_2603_28179.isMaxOn_vandermondeAbsProd_feketeUnitConfig`,
  `Papers.arxiv_2603_28179.eq_feketeUnitConfig_of_isMaxOn_vandermondeAbsProd`,
  `Papers.arxiv_2603_28179.isMaxOn_logVandermondeSum_feketeUnitConfig`,
  `Papers.arxiv_2603_28179.eq_feketeUnitConfig_of_strictMono_isMaxOn_logVandermondeSum`,
  `Papers.arxiv_2603_28179.tendsto_minimizer_feketeUnitConfig`,
  `Papers.arxiv_2603_28179.tendsto_minimizer_gaussLobattoUnitNodes`.
- `Papers.arxiv_2603_28179.chebyshevLobattoConfig`,
  `Papers.arxiv_2603_28179.chebyshevLobattoConfig_eq_chebyshev_node`,
  `Papers.arxiv_2603_28179.isExtrOn_chebyshev_T_one_sub_two_mul_chebyshevLobattoConfig`,
  `Papers.arxiv_2603_28179.chebyshevLobattoConfig_two_eq_feketeUnitConfig`,
  `Papers.arxiv_2603_28179.chebyshevLobattoConfig_three_eq_feketeUnitConfig`,
  `Papers.arxiv_2603_28179.chebyshevLobattoConfig_four`,
  `Papers.arxiv_2603_28179.feketeUnitConfig_four`,
  `Papers.arxiv_2603_28179.chebyshevLobattoConfig_five`.
- `Papers.arxiv_2603_28179.chebyshevLobattoConfig_four_ne_feketeUnitConfig`,
  `Papers.arxiv_2603_28179.vandermondeAbsProd_chebyshevLobatto_four_lt_fekete`,
  `Papers.arxiv_2603_28179.not_isMaxOn_logVandermondeSum_chebyshevLobatto_four`,
  `Papers.arxiv_2603_28179.not_tendsto_minimizer_chebyshevLobatto_four`.

## Source correspondence

Read against `main_emmerich_critical_transitions_arxiv.tex`
(`arXiv:2603.28179v2`):
- Section 6, Proposition 6.1 (Eq. (6), lines 425–454):
  `abs_expKernel_sub_smallQ_le`, `abs_pointEnergy_sub_smallQ_le`, `pointEnergy_small_q_isBigO`,
  `openOrderedUnitSimplex`, `exists_uniform_small_q_bound_on_strictMono_isCompact`,
  `exists_uniform_small_q_bound_on_isCompact`.
- Section 6, Corollary 6.2 (Eq. (7), lines 456–477): `feketeUnitConfig`,
  `tendsto_minimizer_feketeUnitConfig`, `tendsto_minimizer_gaussLobattoUnitNodes`,
  `chebyshevLobattoConfig`, `chebyshevLobattoConfig_two_eq_feketeUnitConfig`,
  `chebyshevLobattoConfig_three_eq_feketeUnitConfig`, `chebyshevLobattoConfig_four`,
  `feketeUnitConfig_four`, `chebyshevLobattoConfig_five`,
  `chebyshevLobattoConfig_four_ne_feketeUnitConfig`,
  `vandermondeAbsProd_chebyshevLobatto_four_lt_fekete`,
  `not_isMaxOn_logVandermondeSum_chebyshevLobatto_four`,
  `not_tendsto_minimizer_chebyshevLobatto_four`.

## Formalization notes

- **Section 6, Corollary 6.2 (`arXiv:2603.28179v2`, Eq. (7), lines 456–477)**: The convergence of
  global minimizers of $E_{k,q}$ as $q \to 0^+$ to the Fekete configuration maximizing
  $\sum_{i < j} \log |x_j - x_i|$ on $[0, 1]$ holds unconditionally for every $k \ge 2$
  (`tendsto_minimizer_feketeUnitConfig`), and the affine Chebyshev–Lobatto nodes
  $\xi_j = (1 - \cos(j\pi/(k - 1))) / 2$ coincide with the Fekete configuration for $k = 2, 3$. For
  $k \ge 4$, however, the unique ordered Fekete configuration on $[0, 1]$ is given by the affine
  Gauss–Legendre–Lobatto nodes (`Quadrature.gaussLobattoUnitNodes (k - 1)`) rather than the affine
  Chebyshev–Lobatto nodes (`chebyshevLobattoConfig k`): at $k = 4$, `chebyshevLobattoConfig 4 =
  ![0, 1/4, 3/4, 1]` has Vandermonde product $9 / 512$, whereas `feketeUnitConfig 4 =
  ![0, (5 - √5)/10, (5 + √5)/10, 1]` achieves $\sqrt{5} / 125 > 9 / 512$
  (`vandermondeAbsProd_chebyshevLobatto_four_lt_fekete`,
  `not_isMaxOn_logVandermondeSum_chebyshevLobatto_four`,
  `not_tendsto_minimizer_chebyshevLobatto_four`).
-/

public section

namespace Papers.arxiv_2603_28179

open Set Finset Filter

/-! ### 1. Small-exponent asymptotic expansion of the pair kernel and discrete energy -/

private lemma exp_neg_one_le_half : Real.exp (-1) ≤ 1 / 2 := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by
    have h := Real.add_one_le_exp (1 : ℝ)
    linarith
  have hprod : Real.exp (-1) * Real.exp 1 = 1 := by
    rw [← Real.exp_add]
    norm_num
  have hexp_nonneg : 0 ≤ Real.exp (-1) := (Real.exp_pos (-1)).le
  have hmul : Real.exp (-1) * 2 ≤ 1 := by
    calc
      Real.exp (-1) * 2 ≤ Real.exp (-1) * Real.exp 1 :=
        mul_le_mul_of_nonneg_left h2 hexp_nonneg
      _ = 1 := hprod
  linarith

private lemma sum_Ioi_one_eq_choose_two :
    ∀ k : ℕ, (∑ i : Fin k, ∑ _j ∈ Finset.Ioi i, (1 : ℝ)) = (k.choose 2 : ℝ)
  | 0 => by simp
  | k + 1 => by
    rw [Fin.sum_univ_succ]
    have h0 : (∑ _j ∈ Finset.Ioi (0 : Fin (k + 1)), (1 : ℝ)) = (k : ℝ) := by simp
    have hsucc : ∀ i : Fin k,
        (∑ _j ∈ Finset.Ioi i.succ, (1 : ℝ)) = ∑ _j ∈ Finset.Ioi i, (1 : ℝ) := fun i ↦ by
      simp only [Finset.sum_const, Fin.card_Ioi, Fin.val_succ, nsmul_eq_mul, mul_one]
      congr 1
      omega
    simp_rw [h0, hsucc, sum_Ioi_one_eq_choose_two k]
    have hchoose : (k + 1).choose 2 = k.choose 2 + k := by
      rw [Nat.choose_succ_succ k 1, Nat.choose_one_right, add_comm]
    rw [hchoose]
    push_cast
    ring

/-- Explicit small-$q$ quadratic remainder bound for a single pair distance $d \in (0, 1]$ and
$q > 0$: $|\exp(-d^q) - e^{-1}(1 - q \log d)| \le (\log d)^2 q^2$. -/
theorem abs_expKernel_sub_smallQ_le {q d : ℝ} (hq : 0 < q) (hd0 : 0 < d) (hd1 : d ≤ 1) :
    |expKernel q d - Real.exp (-1) * (1 - q * Real.log d)| ≤ (Real.log d) ^ 2 * q ^ 2 := by
  set x : ℝ := -(q * Real.log d)
  have hlog_nonpos : Real.log d ≤ 0 := Real.log_nonpos hd0.le hd1
  have hx_nonneg : 0 ≤ x := by
    dsimp only [x]
    nlinarith
  have hrpow : d ^ q = Real.exp (-x) := by
    rw [Real.rpow_def_of_pos hd0 q]
    congr 1
    dsimp only [x]
    ring
  set u : ℝ := 1 - Real.exp (-x)
  have hu_nonneg : 0 ≤ u := by
    dsimp only [u]
    have hexp_le : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    linarith
  have hu_le_one : u ≤ 1 := by
    dsimp only [u]
    linarith [Real.exp_pos (-x)]
  have hu_abs : |u| ≤ 1 := by
    rw [abs_of_nonneg hu_nonneg]
    exact hu_le_one
  have hu_le_x : u ≤ x := by
    have h := Real.add_one_le_exp (-x)
    dsimp only [u]
    linarith
  have hu_sq : u ^ 2 ≤ x ^ 2 := by nlinarith
  have hexp_u : |Real.exp u - 1 - u| ≤ x ^ 2 :=
    (Real.abs_exp_sub_one_sub_id_le hu_abs).trans hu_sq
  have hxu_nonneg : 0 ≤ x - u := by linarith
  have hxu_le : x - u ≤ x ^ 2 := by
    by_cases hx1 : x ≤ 1
    · have habs_x : |-x| ≤ 1 := by
        rw [abs_neg, abs_of_nonneg hx_nonneg]
        exact hx1
      have h := Real.abs_exp_sub_one_sub_id_le habs_x
      have heq : Real.exp (-x) - 1 - -x = x - u := by
        dsimp only [u]
        ring
      rw [heq, neg_sq, abs_of_nonneg hxu_nonneg] at h
      exact h
    · push Not at hx1
      have hexp_le : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have hx_le_sq : x ≤ x ^ 2 := by nlinarith
      dsimp only [u]
      linarith
  have hcomb : |Real.exp u - (1 + x)| ≤ 2 * x ^ 2 := by
    have htri : |Real.exp u - (1 + x)| ≤ |Real.exp u - 1 - u| + |x - u| := by
      have hsplit : Real.exp u - (1 + x) = (Real.exp u - 1 - u) - (x - u) := by ring
      rw [hsplit]
      exact abs_sub _ _
    rw [abs_of_nonneg hxu_nonneg] at htri
    linarith
  have hkernel : expKernel q d - Real.exp (-1) * (1 - q * Real.log d) =
      Real.exp (-1) * (Real.exp u - (1 + x)) := by
    rw [expKernel_apply, hrpow]
    have hsum : -Real.exp (-x) = -1 + u := by
      dsimp only [u]
      ring
    have hx_eq : 1 - q * Real.log d = 1 + x := by
      dsimp only [x]
      ring
    rw [hsum, Real.exp_add, hx_eq, mul_sub]
  rw [hkernel, abs_mul, abs_of_pos (Real.exp_pos (-1))]
  have hx_sq : x ^ 2 = (Real.log d) ^ 2 * q ^ 2 := by
    dsimp only [x]
    ring
  have hhalf := exp_neg_one_le_half
  calc
    Real.exp (-1) * |Real.exp u - (1 + x)| ≤ Real.exp (-1) * (2 * x ^ 2) :=
      mul_le_mul_of_nonneg_left hcomb (Real.exp_pos (-1)).le
    _ ≤ (1 / 2) * (2 * x ^ 2) :=
      mul_le_mul_of_nonneg_right hhalf (by positivity)
    _ = (Real.log d) ^ 2 * q ^ 2 := by rw [hx_sq]; ring

/-- Explicit small-$q$ quadratic remainder bound for the discrete energy `pointEnergy k q x` of any
strictly increasing configuration $x : \mathrm{Fin}\,k \to \mathbb{R}$ in $[0, 1]$ and any $q > 0$.
-/
theorem abs_pointEnergy_sub_smallQ_le {k : ℕ} {x : Fin k → ℝ} (hx_mono : StrictMono x)
    (hx_mem : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) {q : ℝ} (hq : 0 < q) :
    |pointEnergy k q x -
        ((k.choose 2 : ℝ) * Real.exp (-1) -
          q * Real.exp (-1) * Quadrature.logVandermondeSum x)| ≤
      (∑ i : Fin k, ∑ j ∈ Finset.Ioi i, (Real.log (x j - x i)) ^ 2) * q ^ 2 := by
  have hlin : (k.choose 2 : ℝ) * Real.exp (-1) -
        q * Real.exp (-1) * Quadrature.logVandermondeSum x =
      ∑ i : Fin k, ∑ j ∈ Finset.Ioi i,
        Real.exp (-1) * (1 - q * Real.log (x j - x i)) := by
    rw [← sum_Ioi_one_eq_choose_two k, Quadrature.logVandermondeSum_of_strictMono hx_mono,
      Finset.sum_mul, Finset.mul_sum]
    simp_rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [pointEnergy_of_monotone hx_mono.monotone, hlin, ← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib]
  calc
    |∑ i : Fin k, ∑ j ∈ Finset.Ioi i,
        (expKernel q (x j - x i) - Real.exp (-1) * (1 - q * Real.log (x j - x i)))|
      ≤ ∑ i : Fin k, |∑ j ∈ Finset.Ioi i,
          (expKernel q (x j - x i) - Real.exp (-1) * (1 - q * Real.log (x j - x i)))| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin k, ∑ j ∈ Finset.Ioi i,
          |expKernel q (x j - x i) - Real.exp (-1) * (1 - q * Real.log (x j - x i))| :=
      Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin k, ∑ j ∈ Finset.Ioi i, (Real.log (x j - x i)) ^ 2 * q ^ 2 := by
      refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j hj ↦ ?_
      have hij : i < j := Finset.mem_Ioi.mp hj
      have hd0 : 0 < x j - x i := sub_pos.mpr (hx_mono hij)
      have hd1 : x j - x i ≤ 1 := by linarith [(hx_mem i).1, (hx_mem j).2]
      exact abs_expKernel_sub_smallQ_le hq hd0 hd1
    _ = (∑ i : Fin k, ∑ j ∈ Finset.Ioi i, (Real.log (x j - x i)) ^ 2) * q ^ 2 := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_mul _ _ _).symm

/-- Pointwise small-$q$ asymptotic expansion of `pointEnergy k q x` as $q \to 0^+$ for any
strictly increasing configuration $x$ in $[0, 1]$:
$E_{k,q}(x) - (\binom{k}{2} e^{-1} - q e^{-1} \sum_{i < j} \log |x_j - x_i|) = O(q^2)$. -/
theorem pointEnergy_small_q_isBigO {k : ℕ} {x : Fin k → ℝ} (hx_mono : StrictMono x)
    (hx_mem : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) :
    (fun q ↦ pointEnergy k q x -
        ((k.choose 2 : ℝ) * Real.exp (-1) -
          q * Real.exp (-1) * Quadrature.logVandermondeSum x)) =O[nhdsWithin 0 (Set.Ioi 0)]
      (fun q ↦ q ^ 2) := by
  refine Asymptotics.IsBigO.of_bound
    (∑ i : Fin k, ∑ j ∈ Finset.Ioi i, (Real.log (x j - x i)) ^ 2) ?_
  filter_upwards [self_mem_nhdsWithin] with q hq
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg q)]
  exact abs_pointEnergy_sub_smallQ_le hx_mono hx_mem hq

/-- The open ordered unit simplex $\{x : \mathrm{Fin}\,k \to \mathbb{R} \mid 0 < x_0 < \cdots <
x_{k-1} < 1\}$ of strictly increasing interior $k$-point configurations in $(0, 1)$. -/
def openOrderedUnitSimplex (k : ℕ) : Set (Fin k → ℝ) :=
  {x | StrictMono x ∧ ∀ i, x i ∈ Set.Ioo (0 : ℝ) 1}

/-- Definitional characterization of `openOrderedUnitSimplex`. -/
theorem openOrderedUnitSimplex_def (k : ℕ) :
    openOrderedUnitSimplex k = {x | StrictMono x ∧ ∀ i, x i ∈ Set.Ioo (0 : ℝ) 1} := by
  rfl

@[simp]
theorem mem_openOrderedUnitSimplex_iff {k : ℕ} {x : Fin k → ℝ} :
    x ∈ openOrderedUnitSimplex k ↔ StrictMono x ∧ ∀ i, x i ∈ Set.Ioo (0 : ℝ) 1 := by
  rfl

/-- Every configuration in `openOrderedUnitSimplex k` belongs to `orderedUnitConfigs k`. -/
theorem openOrderedUnitSimplex_subset_orderedUnitConfigs (k : ℕ) :
    openOrderedUnitSimplex k ⊆ orderedUnitConfigs k := by
  intro x hx
  obtain ⟨hm, hi⟩ := mem_openOrderedUnitSimplex_iff.mp hx
  exact mem_orderedUnitConfigs_iff.mpr ⟨hm.monotone, fun i ↦ Set.Ioo_subset_Icc_self (hi i)⟩

/-- Uniform small-$q$ quadratic remainder bound on any compact set $K$ of strictly increasing
configurations in $[0, 1]$. -/
theorem exists_uniform_small_q_bound_on_strictMono_isCompact {k : ℕ} {K : Set (Fin k → ℝ)}
    (hK_compact : IsCompact K)
    (hK_sub : K ⊆ {x : Fin k → ℝ | StrictMono x ∧ ∀ i, x i ∈ Set.Icc (0 : ℝ) 1}) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, ∀ {q : ℝ}, 0 < q →
      |pointEnergy k q x -
          ((k.choose 2 : ℝ) * Real.exp (-1) -
            q * Real.exp (-1) * Quadrature.logVandermondeSum x)| ≤ C * q ^ 2 := by
  rcases K.eq_empty_or_nonempty with rfl | hK_ne
  · exact ⟨0, le_rfl, fun _ hx _ _ ↦ False.elim hx⟩
  · let R : (Fin k → ℝ) → ℝ :=
      fun x ↦ ∑ i : Fin k, ∑ j ∈ Finset.Ioi i, (Real.log (x j - x i)) ^ 2
    have hR_cont : ContinuousOn R K := by
      refine continuousOn_finsetSum _ fun i _ ↦ continuousOn_finsetSum _ fun j hj ↦ ?_
      have hij : i < j := Finset.mem_Ioi.mp hj
      refine ContinuousOn.pow ?_ 2
      intro x hx
      have hx_strict : StrictMono x := (hK_sub hx).1
      have hne : x j - x i ≠ 0 := sub_ne_zero.mpr (hx_strict hij).ne'
      have hdiff : Continuous (fun p : Fin k → ℝ ↦ p j - p i) :=
        (continuous_apply j).sub (continuous_apply i)
      exact (hdiff.continuousAt.log hne).continuousWithinAt
    obtain ⟨xMax, _, hxMax⟩ := hK_compact.exists_isMaxOn hK_ne hR_cont
    have hC_nonneg : 0 ≤ R xMax :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    refine ⟨R xMax, hC_nonneg, fun x hx q hq ↦ ?_⟩
    obtain ⟨hx_mono, hx_Icc⟩ := hK_sub hx
    exact (abs_pointEnergy_sub_smallQ_le hx_mono hx_Icc hq).trans
      (mul_le_mul_of_nonneg_right (hxMax hx) (sq_nonneg q))

/-- Uniform small-$q$ quadratic remainder bound on any compact subset $K$ of the open ordered unit
simplex `openOrderedUnitSimplex k`. -/
theorem exists_uniform_small_q_bound_on_isCompact {k : ℕ} {K : Set (Fin k → ℝ)}
    (hK_compact : IsCompact K) (hK_sub : K ⊆ openOrderedUnitSimplex k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, ∀ {q : ℝ}, 0 < q →
      |pointEnergy k q x -
          ((k.choose 2 : ℝ) * Real.exp (-1) -
            q * Real.exp (-1) * Quadrature.logVandermondeSum x)| ≤ C * q ^ 2 := by
  refine exists_uniform_small_q_bound_on_strictMono_isCompact hK_compact fun _ hx ↦ ?_
  obtain ⟨hm, hi⟩ := mem_openOrderedUnitSimplex_iff.mp (hK_sub hx)
  exact ⟨hm, fun i ↦ Set.Ioo_subset_Icc_self (hi i)⟩

/-! ### 2. Ordered Fekete configuration on `[0, 1]` and small-`q` minimizer limit -/

/-- The ordered $k$-point Fekete configuration on $[0, 1]$, defined for $k = m + 1 \ge 1$ as the
Gauss–Legendre–Lobatto nodes `Quadrature.gaussLobattoUnitNodes m` and for $k = 0$ as $0$. -/
noncomputable def feketeUnitConfig : (k : ℕ) → Fin k → ℝ
  | 0 => 0
  | m + 1 => Quadrature.gaussLobattoUnitNodes m

/-- Unapplied definitional characterization of `feketeUnitConfig`. -/
theorem feketeUnitConfig_def (k : ℕ) :
    feketeUnitConfig k =
      match k with
      | 0 => 0
      | m + 1 => Quadrature.gaussLobattoUnitNodes m := by
  cases k <;> rfl

@[simp]
theorem feketeUnitConfig_zero : feketeUnitConfig 0 = 0 := by
  rfl

@[simp]
theorem feketeUnitConfig_succ (m : ℕ) :
    feketeUnitConfig (m + 1) = Quadrature.gaussLobattoUnitNodes m := by
  rfl

/-- Coordinatewise bridge from `feketeUnitConfig k` to `Quadrature.gaussLobattoUnitNodes (k - 1)`
for $k \ge 1$. -/
theorem feketeUnitConfig_apply_of_one_le {k : ℕ} (hk : 1 ≤ k) (i : Fin k) :
    feketeUnitConfig k i = Quadrature.gaussLobattoUnitNodes (k - 1) ⟨i.1, by omega⟩ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rfl

/-- Function-level bridge from `feketeUnitConfig k` to `Quadrature.gaussLobattoUnitNodes (k - 1)`
via `Fin.cast` for $k \ge 1$. -/
theorem feketeUnitConfig_eq_gaussLobattoUnitNodes_comp_cast {k : ℕ} (hk : 1 ≤ k) :
    feketeUnitConfig k = Quadrature.gaussLobattoUnitNodes (k - 1) ∘ Fin.cast (by omega) := by
  ext i
  exact feketeUnitConfig_apply_of_one_le hk i

/-- For $k \ge 2$, `feketeUnitConfig k` is strictly increasing. -/
theorem strictMono_feketeUnitConfig {k : ℕ} (hk : 2 ≤ k) : StrictMono (feketeUnitConfig k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  change StrictMono (feketeUnitConfig ((m + 1) + 1))
  rw [feketeUnitConfig_succ]
  exact Quadrature.strictMono_gaussLobattoUnitNodes (Nat.succ_pos m)

/-- For every $k$, `feketeUnitConfig k` belongs to `orderedUnitConfigs k`. -/
theorem feketeUnitConfig_mem_orderedUnitConfigs (k : ℕ) :
    feketeUnitConfig k ∈ orderedUnitConfigs k := by
  rw [mem_orderedUnitConfigs_iff]
  rcases k with _ | _ | m
  · exact ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
  · rw [feketeUnitConfig_succ]
    refine ⟨fun i j _ ↦ ?_, Quadrature.gaussLobattoUnitNodes_mem_Icc 0⟩
    fin_cases i; fin_cases j; exact le_rfl
  · rw [feketeUnitConfig_succ]
    exact ⟨(Quadrature.strictMono_gaussLobattoUnitNodes (Nat.succ_pos m)).monotone,
      Quadrature.gaussLobattoUnitNodes_mem_Icc (m + 1)⟩

/-- For $k \ge 2$, `feketeUnitConfig k` globally maximizes `Quadrature.vandermondeAbsProd` on
`orderedUnitConfigs k`. -/
theorem isMaxOn_vandermondeAbsProd_feketeUnitConfig {k : ℕ} (hk : 2 ≤ k) :
    IsMaxOn Quadrature.vandermondeAbsProd (orderedUnitConfigs k) (feketeUnitConfig k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  change IsMaxOn Quadrature.vandermondeAbsProd (orderedUnitConfigs ((m + 1) + 1))
    (feketeUnitConfig ((m + 1) + 1))
  rw [feketeUnitConfig_succ]
  intro x hx
  obtain ⟨_, hx_mem⟩ := mem_orderedUnitConfigs_iff.mp hx
  exact Quadrature.isMaxOn_vandermondeAbsProd_gaussLobattoUnitNodes (M := m + 1)
    (Nat.succ_pos m) hx_mem

/-- For $k \ge 2$, `feketeUnitConfig k` is the unique maximizer of `Quadrature.vandermondeAbsProd`
in `orderedUnitConfigs k`. -/
theorem eq_feketeUnitConfig_of_isMaxOn_vandermondeAbsProd {k : ℕ} (hk : 2 ≤ k) {x : Fin k → ℝ}
    (hx : x ∈ orderedUnitConfigs k)
    (hmax : IsMaxOn Quadrature.vandermondeAbsProd (orderedUnitConfigs k) x) :
    x = feketeUnitConfig k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  change x = feketeUnitConfig ((m + 1) + 1)
  rw [feketeUnitConfig_succ]
  obtain ⟨hx_mono, hx_mem⟩ := mem_orderedUnitConfigs_iff.mp hx
  rw [orderedUnitConfigs_def] at hmax
  exact Quadrature.eq_gaussLobattoUnitNodes_of_monotone_isMaxOn_vandermondeAbsProd
    (M := m + 1) (Nat.succ_pos m) hx_mono hx_mem hmax

/-- For $k \ge 2$, `feketeUnitConfig k` globally maximizes `Quadrature.logVandermondeSum` over all
strictly increasing configurations in `orderedUnitConfigs k`. -/
theorem isMaxOn_logVandermondeSum_feketeUnitConfig {k : ℕ} (hk : 2 ≤ k) :
    IsMaxOn Quadrature.logVandermondeSum {x ∈ orderedUnitConfigs k | StrictMono x}
      (feketeUnitConfig k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  change IsMaxOn Quadrature.logVandermondeSum
    {x ∈ orderedUnitConfigs ((m + 1) + 1) | StrictMono x} (feketeUnitConfig ((m + 1) + 1))
  rw [feketeUnitConfig_succ]
  intro x ⟨hx_ord, hx_mono⟩
  obtain ⟨_, hx_mem⟩ := mem_orderedUnitConfigs_iff.mp hx_ord
  exact Quadrature.isMaxOn_logVandermondeSum_strictMono_gaussLobattoUnitNodes (M := m + 1)
    (Nat.succ_pos m) ⟨hx_mono, hx_mem⟩

/-- For $k \ge 2$, `feketeUnitConfig k` is the unique strictly increasing maximizer of
`Quadrature.logVandermondeSum` in `orderedUnitConfigs k`. -/
theorem eq_feketeUnitConfig_of_strictMono_isMaxOn_logVandermondeSum {k : ℕ} (hk : 2 ≤ k)
    {x : Fin k → ℝ} (hx : x ∈ orderedUnitConfigs k) (hx_mono : StrictMono x)
    (hmax : IsMaxOn Quadrature.logVandermondeSum {y ∈ orderedUnitConfigs k | StrictMono y} x) :
    x = feketeUnitConfig k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  change x = feketeUnitConfig ((m + 1) + 1)
  rw [feketeUnitConfig_succ]
  obtain ⟨_, hx_mem⟩ := mem_orderedUnitConfigs_iff.mp hx
  refine Quadrature.eq_gaussLobattoUnitNodes_of_strictMono_isMaxOn_logVandermondeSum
    (M := m + 1) (Nat.succ_pos m) hx_mono hx_mem fun y ⟨hy_mono, hy_mem⟩ ↦ ?_
  exact hmax ⟨mem_orderedUnitConfigs_iff.mpr ⟨hy_mono.monotone, hy_mem⟩, hy_mono⟩

private noncomputable def truncLogSum (k : ℕ) (δ : ℝ) (y : Fin k → ℝ) : ℝ :=
  ∑ i : Fin k, ∑ j ∈ Finset.Ioi i, Real.log (max (y j - y i) δ)

private lemma continuous_truncLogSum {k : ℕ} {δ : ℝ} (hδ : 0 < δ) :
    Continuous (truncLogSum k δ) := by
  unfold truncLogSum
  refine continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦ ?_
  refine Continuous.log (((continuous_apply j).sub (continuous_apply i)).max continuous_const) ?_
  intro y
  exact (lt_of_lt_of_le hδ (le_max_right _ _)).ne'

private lemma pointEnergy_lower_bound_truncLogSum {k : ℕ} {y : Fin k → ℝ}
    (hy : y ∈ orderedUnitConfigs k) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) {q : ℝ} (hq : 0 < q) :
    (k.choose 2 : ℝ) * Real.exp (-1) - q * Real.exp (-1) * truncLogSum k δ y -
        (k.choose 2 : ℝ) * (Real.log δ) ^ 2 * q ^ 2 ≤
      pointEnergy k q y := by
  obtain ⟨hy_mono, hy_mem⟩ := mem_orderedUnitConfigs_iff.mp hy
  have hterm : ∀ i : Fin k, ∀ j ∈ Finset.Ioi i,
      Real.exp (-1) * (1 - q * Real.log (max (y j - y i) δ)) - (Real.log δ) ^ 2 * q ^ 2 ≤
        expKernel q (y j - y i) := by
    intro i j hj
    have hij : i < j := Finset.mem_Ioi.mp hj
    have hdiff_nonneg : 0 ≤ y j - y i := sub_nonneg.mpr (hy_mono hij.le)
    have hdiff_le_one : y j - y i ≤ 1 := by linarith [(hy_mem i).1, (hy_mem j).2]
    set d : ℝ := max (y j - y i) δ
    have hd_pos : 0 < d := lt_of_lt_of_le hδ0 (le_max_right _ _)
    have hd_le_one : d ≤ 1 := max_le hdiff_le_one hδ1
    have hanti : expKernel q d ≤ expKernel q (y j - y i) :=
      antitoneOn_expKernel hq hdiff_nonneg hd_pos.le (le_max_left _ _)
    have hsmall := abs_expKernel_sub_smallQ_le hq hd_pos hd_le_one
    have hlow_d : Real.exp (-1) * (1 - q * Real.log d) - (Real.log d) ^ 2 * q ^ 2 ≤
        expKernel q d := by
      linarith [(abs_sub_le_iff.mp hsmall).2]
    have hlog_le : (Real.log d) ^ 2 ≤ (Real.log δ) ^ 2 := by
      have h1 : Real.log δ ≤ Real.log d := Real.log_le_log hδ0 (le_max_right _ _)
      have h2 : Real.log d ≤ 0 := Real.log_nonpos hd_pos.le hd_le_one
      nlinarith
    have hq2_nonneg : 0 ≤ q ^ 2 := sq_nonneg q
    nlinarith [mul_le_mul_of_nonneg_right hlog_le hq2_nonneg]
  have hlhs : (k.choose 2 : ℝ) * Real.exp (-1) - q * Real.exp (-1) * truncLogSum k δ y -
        (k.choose 2 : ℝ) * (Real.log δ) ^ 2 * q ^ 2 =
      ∑ i : Fin k, ∑ j ∈ Finset.Ioi i,
        (Real.exp (-1) * (1 - q * Real.log (max (y j - y i) δ)) - (Real.log δ) ^ 2 * q ^ 2) := by
    unfold truncLogSum
    rw [← sum_Ioi_one_eq_choose_two k]
    simp_rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [pointEnergy_of_monotone hy_mono, hlhs]
  exact Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j hj ↦ hterm i j hj

private lemma logVandermondeSum_fekete_le_truncLogSum_of_mapClusterPt {k : ℕ} (hk : 2 ≤ k)
    {X : ℝ → Fin k → ℝ}
    (hX : ∀ᶠ q in nhdsWithin 0 (Set.Ioi 0),
      X q ∈ orderedUnitConfigs k ∧ IsMinOn (pointEnergy k q) (orderedUnitConfigs k) (X q))
    {xBar : Fin k → ℝ} (hclus : MapClusterPt xBar (nhdsWithin 0 (Set.Ioi 0)) X)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    Quadrature.logVandermondeSum (feketeUnitConfig k) ≤ truncLogSum k δ xBar := by
  let xStar : Fin k → ℝ := feketeUnitConfig k
  have hxStar_mem : xStar ∈ orderedUnitConfigs k := feketeUnitConfig_mem_orderedUnitConfigs k
  have hxStar_Icc : ∀ i, xStar i ∈ Set.Icc (0 : ℝ) 1 :=
    (mem_orderedUnitConfigs_iff.mp hxStar_mem).2
  have hxStar_mono : StrictMono xStar := strictMono_feketeUnitConfig hk
  set CStar : ℝ := ∑ i : Fin k, ∑ j ∈ Finset.Ioi i, (Real.log (xStar j - xStar i)) ^ 2
  have hCStar_nonneg : 0 ≤ CStar :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  set M : ℝ := Real.exp 1 * (CStar + (k.choose 2 : ℝ) * (Real.log δ) ^ 2)
  have hM_nonneg : 0 ≤ M := by positivity
  have hpointwise : ∀ {q : ℝ}, 0 < q →
      X q ∈ orderedUnitConfigs k →
      IsMinOn (pointEnergy k q) (orderedUnitConfigs k) (X q) →
      Quadrature.logVandermondeSum xStar - M * q ≤ truncLogSum k δ (X q) := by
    intro q hq hXq_mem hXq_min
    have hlow := pointEnergy_lower_bound_truncLogSum hXq_mem hδ0 hδ1 hq
    have hmin_le : pointEnergy k q (X q) ≤ pointEnergy k q xStar := hXq_min hxStar_mem
    have hupp_abs := abs_pointEnergy_sub_smallQ_le hxStar_mono hxStar_Icc hq
    have hupp : pointEnergy k q xStar ≤
        (k.choose 2 : ℝ) * Real.exp (-1) - q * Real.exp (-1) * Quadrature.logVandermondeSum xStar +
          CStar * q ^ 2 := by
      linarith [(abs_sub_le_iff.mp hupp_abs).1]
    have hcomb : q * Real.exp (-1) * (Quadrature.logVandermondeSum xStar - truncLogSum k δ (X q)) ≤
        (CStar + (k.choose 2 : ℝ) * (Real.log δ) ^ 2) * q ^ 2 := by
      linarith
    have hexp_inv : Real.exp (-1) * Real.exp 1 = 1 := by
      rw [← Real.exp_add]
      norm_num
    have hrhs_eq : (CStar + (k.choose 2 : ℝ) * (Real.log δ) ^ 2) * q ^ 2 =
        (q * Real.exp (-1)) * (M * q) := by
      dsimp only [M]
      calc
        (CStar + (k.choose 2 : ℝ) * (Real.log δ) ^ 2) * q ^ 2
          = (Real.exp (-1) * Real.exp 1) *
              ((CStar + (k.choose 2 : ℝ) * (Real.log δ) ^ 2) * q ^ 2) := by
            rw [hexp_inv, one_mul]
        _ = (q * Real.exp (-1)) *
              (Real.exp 1 * (CStar + (k.choose 2 : ℝ) * (Real.log δ) ^ 2) * q) := by
            ring
    rw [hrhs_eq] at hcomb
    have hqe_pos : 0 < q * Real.exp (-1) := mul_pos hq (Real.exp_pos (-1))
    have hdiv : Quadrature.logVandermondeSum xStar - truncLogSum k δ (X q) ≤ M * q :=
      le_of_mul_le_mul_left hcomb hqe_pos
    linarith
  by_contra hlt
  push Not at hlt
  set ε : ℝ := (Quadrature.logVandermondeSum xStar - truncLogSum k δ xBar) / 2
  have hε_pos : 0 < ε := by
    dsimp only [ε]
    linarith
  have hnhds_y : ∀ᶠ y in nhds xBar, truncLogSum k δ y < truncLogSum k δ xBar + ε := by
    have hopen : IsOpen {y : Fin k → ℝ | truncLogSum k δ y < truncLogSum k δ xBar + ε} :=
      isOpen_lt (continuous_truncLogSum hδ0) continuous_const
    exact hopen.mem_nhds (by simp [hε_pos])
  have hfreq := hclus.frequently hnhds_y
  have hsmall_q : Set.Ioo (0 : ℝ) (ε / (M + 1)) ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) := by
    have hpos_rad : 0 < ε / (M + 1) := div_pos hε_pos (by linarith)
    exact mem_nhdsWithin.mpr ⟨Set.Iio (ε / (M + 1)), isOpen_Iio, hpos_rad,
      fun q hq ↦ ⟨hq.2, hq.1⟩⟩
  have hev : ∀ᶠ q in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      truncLogSum k δ xBar + ε ≤ truncLogSum k δ (X q) := by
    filter_upwards [hX, hsmall_q] with q ⟨hXq_mem, hXq_min⟩ ⟨hq0, hq_lt⟩
    have hMq : M * q < ε := by
      have hMp1_pos : 0 < M + 1 := by linarith
      have h1 : M * q ≤ (M + 1) * q := mul_le_mul_of_nonneg_right (by linarith) hq0.le
      have h2 : (M + 1) * q < ε := (lt_div_iff₀' hMp1_pos).mp hq_lt
      linarith
    have hp := hpointwise hq0 hXq_mem hXq_min
    have hε_eq : Quadrature.logVandermondeSum xStar - ε = truncLogSum k δ xBar + ε := by
      dsimp only [ε]
      ring
    linarith
  obtain ⟨q, hq_lt, hq_ge⟩ := (hfreq.and_eventually hev).exists
  linarith

private lemma strictMono_of_forall_truncLogSum_ge {k : ℕ} {xBar : Fin k → ℝ}
    (hxBar : xBar ∈ orderedUnitConfigs k) (S : ℝ)
    (hbound : ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 → S ≤ truncLogSum k δ xBar) :
    StrictMono xBar := by
  obtain ⟨hxBar_mono, hxBar_mem⟩ := mem_orderedUnitConfigs_iff.mp hxBar
  by_contra hnot_strict
  have hnot_inj : ¬ Function.Injective xBar := fun hinj ↦
    hnot_strict (hxBar_mono.strictMono_of_injective hinj)
  rw [Function.Injective] at hnot_inj
  push Not at hnot_inj
  obtain ⟨a, b, hab_eq, hab_ne⟩ := hnot_inj
  obtain ⟨i₀, j₀, hij₀, hcoll⟩ : ∃ i₀ j₀ : Fin k, i₀ < j₀ ∧ xBar j₀ - xBar i₀ = 0 := by
    rcases lt_or_gt_of_ne hab_ne with hlt | hgt
    · exact ⟨a, b, hlt, sub_eq_zero.mpr hab_eq.symm⟩
    · exact ⟨b, a, hgt, sub_eq_zero.mpr hab_eq⟩
  set δ : ℝ := min 1 (Real.exp (S - 1))
  have hδ0 : 0 < δ := lt_min zero_lt_one (Real.exp_pos _)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδ_exp : δ ≤ Real.exp (S - 1) := min_le_right _ _
  have hlog_δ : Real.log δ ≤ S - 1 := by
    calc
      Real.log δ ≤ Real.log (Real.exp (S - 1)) := Real.log_le_log hδ0 hδ_exp
      _ = S - 1 := Real.log_exp _
  have hnonpos_all : ∀ i : Fin k, ∀ j ∈ Finset.Ioi i,
      Real.log (max (xBar j - xBar i) δ) ≤ 0 := by
    intro i j _
    have hmax_pos : 0 < max (xBar j - xBar i) δ := lt_of_lt_of_le hδ0 (le_max_right _ _)
    have hdiff_le : xBar j - xBar i ≤ 1 := by linarith [(hxBar_mem i).1, (hxBar_mem j).2]
    exact Real.log_nonpos hmax_pos.le (max_le hdiff_le hδ1)
  have htrunc_le : truncLogSum k δ xBar ≤ Real.log δ := by
    unfold truncLogSum
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
      ← Finset.add_sum_erase _ _ (Finset.mem_Ioi.mpr hij₀)]
    have hterm0 : Real.log (max (xBar j₀ - xBar i₀) δ) = Real.log δ := by
      rw [hcoll, max_eq_right hδ0.le]
    have hrest1 : ∑ j ∈ (Finset.Ioi i₀).erase j₀, Real.log (max (xBar j - xBar i₀) δ) ≤ 0 :=
      Finset.sum_nonpos fun j hj ↦ hnonpos_all i₀ j (Finset.mem_erase.mp hj).2
    have hrest2 : ∑ i ∈ Finset.univ.erase i₀,
        ∑ j ∈ Finset.Ioi i, Real.log (max (xBar j - xBar i) δ) ≤ 0 :=
      Finset.sum_nonpos fun i _ ↦ Finset.sum_nonpos fun j hj ↦ hnonpos_all i j hj
    rw [hterm0]
    linarith
  have hS_le := hbound hδ0 hδ1
  linarith

/-- For every $k \ge 2$, any family $X(q)$ of global minimizers of `pointEnergy k q` on
`orderedUnitConfigs k` converges as $q \to 0^+$ to the ordered Fekete configuration
`feketeUnitConfig k`. -/
theorem tendsto_minimizer_feketeUnitConfig {k : ℕ} (hk : 2 ≤ k) {X : ℝ → Fin k → ℝ}
    (hX : ∀ᶠ q in nhdsWithin 0 (Set.Ioi 0),
      X q ∈ orderedUnitConfigs k ∧ IsMinOn (pointEnergy k q) (orderedUnitConfigs k) (X q)) :
    Filter.Tendsto X (nhdsWithin 0 (Set.Ioi 0)) (nhds (feketeUnitConfig k)) := by
  refine (isCompact_orderedUnitConfigs k).tendsto_nhds_of_unique_mapClusterPt
    (hX.mono fun _ h ↦ h.1) fun xBar hxBar hclus ↦ ?_
  obtain ⟨hxBar_mono, hxBar_mem⟩ := mem_orderedUnitConfigs_iff.mp hxBar
  have htrunc : ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 →
      Quadrature.logVandermondeSum (feketeUnitConfig k) ≤ truncLogSum k δ xBar :=
    fun hδ0 hδ1 ↦ logVandermondeSum_fekete_le_truncLogSum_of_mapClusterPt hk hX hclus hδ0 hδ1
  have hxBar_strict : StrictMono xBar :=
    strictMono_of_forall_truncLogSum_ge hxBar
      (Quadrature.logVandermondeSum (feketeUnitConfig k)) htrunc
  have hgaps_pos : ∀ r : Fin (k - 1), 0 < gapsOf xBar r :=
    strictMono_iff_forall_gapsOf_pos.mp hxBar_strict
  have huniv_ne : (Finset.univ : Finset (Fin (k - 1))).Nonempty :=
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  set δ₀ : ℝ := Finset.univ.inf' huniv_ne (gapsOf xBar)
  have hδ₀_pos : 0 < δ₀ := (Finset.lt_inf'_iff huniv_ne).mpr fun r _ ↦ hgaps_pos r
  have hδ₀_le_one : δ₀ ≤ 1 := by
    have hle0 : δ₀ ≤ gapsOf xBar ⟨0, by omega⟩ :=
      Finset.inf'_le (gapsOf xBar) (Finset.mem_univ ⟨0, by omega⟩)
    rw [gapsOf_apply] at hle0
    linarith [(hxBar_mem ⟨0, by omega⟩).1, (hxBar_mem ⟨1, by omega⟩).2]
  have htrunc_eq : truncLogSum k δ₀ xBar = Quadrature.logVandermondeSum xBar := by
    unfold truncLogSum
    rw [Quadrature.logVandermondeSum_of_strictMono hxBar_strict]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j hj ↦ ?_
    have hij : i < j := Finset.mem_Ioi.mp hj
    have hij_val : i.1 < j.1 := hij
    have hj_lt : j.1 < k := j.isLt
    let r₀ : Fin (k - 1) := ⟨i.1, by omega⟩
    have hδ₀_le_r₀ : δ₀ ≤ gapsOf xBar r₀ := Finset.inf'_le _ (Finset.mem_univ r₀)
    have hsucc_le_j : (⟨i.1 + 1, by omega⟩ : Fin k) ≤ j := Fin.mk_le_mk.mpr hij_val
    have hgap_le_diff : gapsOf xBar r₀ ≤ xBar j - xBar i := by
      rw [gapsOf_apply]
      have hmono_step : xBar ⟨i.1 + 1, by omega⟩ ≤ xBar j := hxBar_mono hsucc_le_j
      have hi_eq : (⟨r₀.1, by omega⟩ : Fin k) = i := Fin.ext rfl
      have hi1_eq : (⟨r₀.1 + 1, by omega⟩ : Fin k) = ⟨i.1 + 1, by omega⟩ := Fin.ext rfl
      rw [hi_eq, hi1_eq]
      linarith
    rw [max_eq_left (hδ₀_le_r₀.trans hgap_le_diff)]
  have hge : Quadrature.logVandermondeSum (feketeUnitConfig k) ≤
      Quadrature.logVandermondeSum xBar := by
    simpa only [htrunc_eq] using htrunc hδ₀_pos hδ₀_le_one
  have hmax_xBar : IsMaxOn Quadrature.logVandermondeSum
      {y ∈ orderedUnitConfigs k | StrictMono y} xBar := by
    intro y hy
    exact (isMaxOn_logVandermondeSum_feketeUnitConfig hk hy).trans hge
  exact eq_feketeUnitConfig_of_strictMono_isMaxOn_logVandermondeSum hk hxBar hxBar_strict hmax_xBar

/-- Formulation of small-$q$ minimizer convergence directly in terms of
`Quadrature.gaussLobattoUnitNodes (k - 1) ∘ Fin.cast` for $k \ge 2$. -/
theorem tendsto_minimizer_gaussLobattoUnitNodes {k : ℕ} (hk : 2 ≤ k) {X : ℝ → Fin k → ℝ}
    (hX : ∀ᶠ q in nhdsWithin 0 (Set.Ioi 0),
      X q ∈ orderedUnitConfigs k ∧ IsMinOn (pointEnergy k q) (orderedUnitConfigs k) (X q)) :
    Filter.Tendsto X (nhdsWithin 0 (Set.Ioi 0))
      (nhds (Quadrature.gaussLobattoUnitNodes (k - 1) ∘ Fin.cast (by omega))) := by
  rw [← feketeUnitConfig_eq_gaussLobattoUnitNodes_comp_cast (by omega)]
  exact tendsto_minimizer_feketeUnitConfig hk hX

/-- Existence of a family of global minimizers of `pointEnergy k q` on `orderedUnitConfigs k` for
all $q > 0$, witnessing joint non-vacuity of the small-$q$ convergence hypotheses. -/
theorem exists_minimizer_family (k : ℕ) :
    ∃ X : ℝ → Fin k → ℝ, ∀ {q : ℝ}, 0 < q →
      X q ∈ orderedUnitConfigs k ∧ IsMinOn (pointEnergy k q) (orderedUnitConfigs k) (X q) := by
  classical
  refine ⟨fun q ↦ if hq : 0 < q then (exists_isMinOn_pointEnergy k hq).choose else 0,
    fun {q} hq ↦ ?_⟩
  simp only [hq, ↓reduceDIte]
  exact (exists_isMinOn_pointEnergy k hq).choose_spec

/-! ### 3. Affine Chebyshev–Lobatto configurations and low-order evaluations -/

/-- Affine Chebyshev–Lobatto configuration $\xi_j = (1 - \cos(j \pi / (k - 1))) / 2$ ($0 \le j < k$)
on $[0, 1]$. -/
noncomputable def chebyshevLobattoConfig (k : ℕ) (j : Fin k) : ℝ :=
  (1 - Real.cos ((j : ℝ) * Real.pi / ((k - 1 : ℕ) : ℝ))) / 2

/-- Unapplied definitional equality for `chebyshevLobattoConfig`. -/
theorem chebyshevLobattoConfig_def (k : ℕ) :
    chebyshevLobattoConfig k =
      fun j : Fin k ↦ (1 - Real.cos ((j : ℝ) * Real.pi / ((k - 1 : ℕ) : ℝ))) / 2 := by
  rfl

@[simp]
theorem chebyshevLobattoConfig_apply (k : ℕ) (j : Fin k) :
    chebyshevLobattoConfig k j = (1 - Real.cos ((j : ℝ) * Real.pi / ((k - 1 : ℕ) : ℝ))) / 2 := by
  rfl

/-- Connection between `chebyshevLobattoConfig k` and `Polynomial.Chebyshev.node (k - 1)` under the
orientation-reversing affine bijection $t \mapsto (1 - t) / 2$ from $[-1, 1]$ to $[0, 1]$. -/
theorem chebyshevLobattoConfig_eq_chebyshev_node (k : ℕ) (j : Fin k) :
    chebyshevLobattoConfig k j = (1 - Polynomial.Chebyshev.node (k - 1) j) / 2 := by
  rw [chebyshevLobattoConfig_apply]
  rfl

/-- For $k \ge 2$, the affine preimages $1 - 2 \xi_j \in [-1, 1]$ of `chebyshevLobattoConfig k` are
global extrema of the Chebyshev polynomial `Polynomial.Chebyshev.T ℝ (k - 1)` on $[-1, 1]$. -/
theorem isExtrOn_chebyshev_T_one_sub_two_mul_chebyshevLobattoConfig {k : ℕ} (hk : 2 ≤ k)
    (j : Fin k) :
    IsExtrOn (Polynomial.Chebyshev.T ℝ (k - 1 : ℕ)).eval (Set.Icc (-1) 1)
      (1 - 2 * chebyshevLobattoConfig k j) := by
  have heq : 1 - 2 * chebyshevLobattoConfig k j =
      Real.cos ((j : ℝ) * Real.pi / ((k - 1 : ℕ) : ℝ)) := by
    rw [chebyshevLobattoConfig_apply]
    ring
  rw [heq]
  have hlt : (j : ℕ) < k - 1 + 1 := by
    calc
      (j : ℕ) < k := j.isLt
      _ = k - 1 + 1 := (Nat.sub_add_cancel (Nat.le_trans (Nat.le_succ 1) hk)).symm
  have hj : (j : ℕ) ≤ k - 1 := Nat.le_of_lt_succ hlt
  exact Polynomial.Chebyshev.isExtrOn_T_real hj

/-- Every affine Chebyshev–Lobatto configuration `chebyshevLobattoConfig k` is strictly increasing.
-/
theorem strictMono_chebyshevLobattoConfig (k : ℕ) : StrictMono (chebyshevLobattoConfig k) := by
  rcases k with _ | _ | m
  · intro i
    exact Fin.elim0 i
  · intro i j hij
    fin_cases i; fin_cases j
    exact absurd hij (lt_irrefl _)
  · intro i j hij
    rw [chebyshevLobattoConfig_eq_chebyshev_node, chebyshevLobattoConfig_eq_chebyshev_node]
    have hj_le : (j : ℕ) ≤ m + 2 - 1 := by omega
    have hlt := Polynomial.Chebyshev.node_lt hj_le hij
    linarith

/-- Every affine Chebyshev–Lobatto configuration `chebyshevLobattoConfig k` belongs to
`orderedUnitConfigs k`. -/
theorem chebyshevLobattoConfig_mem_orderedUnitConfigs (k : ℕ) :
    chebyshevLobattoConfig k ∈ orderedUnitConfigs k := by
  rw [mem_orderedUnitConfigs_iff]
  refine ⟨(strictMono_chebyshevLobattoConfig k).monotone, fun j ↦ ?_⟩
  rw [chebyshevLobattoConfig_apply]
  have hcos := Real.cos_mem_Icc ((j : ℝ) * Real.pi / ((k - 1 : ℕ) : ℝ))
  rcases hcos with ⟨hlow, hhigh⟩
  exact ⟨by linarith, by linarith⟩

/-- For $k \ge 1$, the initial affine Chebyshev–Lobatto node is $0$. -/
theorem chebyshevLobattoConfig_zero {k : ℕ} (hk : 1 ≤ k) :
    chebyshevLobattoConfig k ⟨0, hk⟩ = 0 := by
  simp

/-- For $k \ge 2$, the terminal affine Chebyshev–Lobatto node is $1$. -/
theorem chebyshevLobattoConfig_last {k : ℕ} (hk : 2 ≤ k) :
    chebyshevLobattoConfig k ⟨k - 1, by omega⟩ = 1 := by
  rw [chebyshevLobattoConfig_apply]
  have hne : ((k - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdiv : (((⟨k - 1, by omega⟩ : Fin k) : ℕ) : ℝ) * Real.pi / ((k - 1 : ℕ) : ℝ) =
      Real.pi := by
    exact mul_div_cancel_left₀ Real.pi hne
  rw [hdiv, Real.cos_pi]
  norm_num

/-- At $k = 2$, `feketeUnitConfig 2` equals `![0, 1]`. -/
theorem feketeUnitConfig_two : feketeUnitConfig 2 = ![(0 : ℝ), 1] := by
  change feketeUnitConfig (1 + 1) = ![(0 : ℝ), 1]
  rw [feketeUnitConfig_succ, Quadrature.gaussLobattoUnitNodes_one]

/-- At $k = 3$, `feketeUnitConfig 3` equals `![0, 1 / 2, 1]`. -/
theorem feketeUnitConfig_three : feketeUnitConfig 3 = ![(0 : ℝ), 1 / 2, 1] := by
  change feketeUnitConfig (2 + 1) = ![(0 : ℝ), 1 / 2, 1]
  rw [feketeUnitConfig_succ, Quadrature.gaussLobattoUnitNodes_two]

/-- At $k = 4$, `feketeUnitConfig 4` equals `![0, (5 - √5) / 10, (5 + √5) / 10, 1]`. -/
theorem feketeUnitConfig_four :
    feketeUnitConfig 4 = ![(0 : ℝ), (5 - Real.sqrt 5) / 10, (5 + Real.sqrt 5) / 10, 1] := by
  change feketeUnitConfig (3 + 1) = ![(0 : ℝ), (5 - Real.sqrt 5) / 10, (5 + Real.sqrt 5) / 10, 1]
  rw [feketeUnitConfig_succ, Quadrature.gaussLobattoUnitNodes_three]

private lemma chebyshevLobattoConfig_mk {k m : ℕ} (hm : m < k) :
    chebyshevLobattoConfig k ⟨m, hm⟩ =
      (1 - Real.cos ((m : ℝ) * Real.pi / ((k - 1 : ℕ) : ℝ))) / 2 := by
  rw [chebyshevLobattoConfig_apply]

/-- At $k = 2$, `chebyshevLobattoConfig 2` equals `![0, 1]`. -/
theorem chebyshevLobattoConfig_two : chebyshevLobattoConfig 2 = ![(0 : ℝ), 1] := by
  ext ⟨m, hm⟩
  rcases m with _ | _ | m
  · simp
  · rw [chebyshevLobattoConfig_mk]
    have harg : (((1 : ℕ) : ℝ) * Real.pi / ((2 - 1 : ℕ) : ℝ)) = Real.pi := by norm_num
    rw [harg, Real.cos_pi]
    norm_num
  · omega

/-- At $k = 2$, the affine Chebyshev–Lobatto configuration coincides with `feketeUnitConfig 2`. -/
theorem chebyshevLobattoConfig_two_eq_feketeUnitConfig :
    chebyshevLobattoConfig 2 = feketeUnitConfig 2 := by
  rw [chebyshevLobattoConfig_two, feketeUnitConfig_two]

/-- At $k = 3$, `chebyshevLobattoConfig 3` equals `![0, 1 / 2, 1]`. -/
theorem chebyshevLobattoConfig_three : chebyshevLobattoConfig 3 = ![(0 : ℝ), 1 / 2, 1] := by
  ext ⟨m, hm⟩
  rcases m with _ | _ | _ | m
  · simp
  · rw [chebyshevLobattoConfig_mk]
    have harg : (((1 : ℕ) : ℝ) * Real.pi / ((3 - 1 : ℕ) : ℝ)) = Real.pi / 2 := by norm_num
    rw [harg, Real.cos_pi_div_two]
    norm_num
  · rw [chebyshevLobattoConfig_mk]
    have harg : (((2 : ℕ) : ℝ) * Real.pi / ((3 - 1 : ℕ) : ℝ)) = Real.pi := by norm_num
    rw [harg, Real.cos_pi]
    norm_num
  · omega

/-- At $k = 3$, the affine Chebyshev–Lobatto configuration coincides with `feketeUnitConfig 3`. -/
theorem chebyshevLobattoConfig_three_eq_feketeUnitConfig :
    chebyshevLobattoConfig 3 = feketeUnitConfig 3 := by
  rw [chebyshevLobattoConfig_three, feketeUnitConfig_three]

/-- At $k = 4$, `chebyshevLobattoConfig 4` equals `![0, 1 / 4, 3 / 4, 1]`. -/
theorem chebyshevLobattoConfig_four :
    chebyshevLobattoConfig 4 = ![(0 : ℝ), 1 / 4, 3 / 4, 1] := by
  ext ⟨m, hm⟩
  rcases m with _ | _ | _ | _ | m
  · simp
  · rw [chebyshevLobattoConfig_mk]
    have harg : (((1 : ℕ) : ℝ) * Real.pi / ((4 - 1 : ℕ) : ℝ)) = Real.pi / 3 := by
      norm_num
    rw [harg, Real.cos_pi_div_three]
    norm_num
  · rw [chebyshevLobattoConfig_mk]
    have harg : (((2 : ℕ) : ℝ) * Real.pi / ((4 - 1 : ℕ) : ℝ)) = Real.pi - Real.pi / 3 := by
      norm_num
      ring
    rw [harg, Real.cos_pi_sub, Real.cos_pi_div_three]
    norm_num
  · rw [chebyshevLobattoConfig_mk]
    have harg : (((3 : ℕ) : ℝ) * Real.pi / ((4 - 1 : ℕ) : ℝ)) = Real.pi := by norm_num
    rw [harg, Real.cos_pi]
    norm_num
  · omega

/-- At $k = 5$, `chebyshevLobattoConfig 5` equals
`![0, (2 - √2) / 4, 1 / 2, (2 + √2) / 4, 1]`. -/
theorem chebyshevLobattoConfig_five :
    chebyshevLobattoConfig 5 =
      ![(0 : ℝ), (2 - Real.sqrt 2) / 4, 1 / 2, (2 + Real.sqrt 2) / 4, 1] := by
  ext ⟨m, hm⟩
  rcases m with _ | _ | _ | _ | _ | m
  · simp
  · rw [chebyshevLobattoConfig_mk]
    have harg : (((1 : ℕ) : ℝ) * Real.pi / ((5 - 1 : ℕ) : ℝ)) = Real.pi / 4 := by
      norm_num
    rw [harg, Real.cos_pi_div_four]
    change (1 - Real.sqrt 2 / 2) / 2 = (2 - Real.sqrt 2) / 4
    ring
  · rw [chebyshevLobattoConfig_mk]
    have harg : (((2 : ℕ) : ℝ) * Real.pi / ((5 - 1 : ℕ) : ℝ)) = Real.pi / 2 := by
      norm_num
      ring
    rw [harg, Real.cos_pi_div_two]
    norm_num
  · rw [chebyshevLobattoConfig_mk]
    have harg : (((3 : ℕ) : ℝ) * Real.pi / ((5 - 1 : ℕ) : ℝ)) = Real.pi - Real.pi / 4 := by
      norm_num
      ring
    rw [harg, Real.cos_pi_sub, Real.cos_pi_div_four]
    change (1 - -(Real.sqrt 2 / 2)) / 2 = (2 + Real.sqrt 2) / 4
    ring
  · rw [chebyshevLobattoConfig_mk]
    have harg : (((4 : ℕ) : ℝ) * Real.pi / ((5 - 1 : ℕ) : ℝ)) = Real.pi := by norm_num
    rw [harg, Real.cos_pi]
    norm_num
  · omega

/-! ### 4. Discrepancy between Chebyshev–Lobatto and Fekete configurations at `k = 4` -/

/-- For $k = 4$, the small-$q$ Fekete limit `feketeUnitConfig 4` does not coincide with the equally
spaced grid `![0, 1 / 3, 2 / 3, 1]`. -/
theorem feketeUnitConfig_four_ne_uniform :
    feketeUnitConfig 4 ≠ ![(0 : ℝ), 1 / 3, 2 / 3, 1] := by
  intro h
  have h1 := congrFun h 1
  rw [feketeUnitConfig_four] at h1
  simp only [Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero] at h1
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  nlinarith

/-- At $k = 4$, the affine Chebyshev–Lobatto configuration `![0, 1 / 4, 3 / 4, 1]` differs from the
ordered Fekete configuration `feketeUnitConfig 4 = ![0, (5 - √5) / 10, (5 + √5) / 10, 1]`. -/
theorem chebyshevLobattoConfig_four_ne_feketeUnitConfig :
    chebyshevLobattoConfig 4 ≠ feketeUnitConfig 4 := by
  intro h
  have h1 := congrFun h 1
  rw [chebyshevLobattoConfig_four, feketeUnitConfig_four] at h1
  simp only [Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero] at h1
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  nlinarith

private lemma vandermondeAbsProd_fin_four_of_monotone {x : Fin 4 → ℝ} (hx : Monotone x) :
    Quadrature.vandermondeAbsProd x =
      (x 1 - x 0) * (x 2 - x 0) * (x 3 - x 0) * (x 2 - x 1) * (x 3 - x 1) * (x 3 - x 2) := by
  rw [Quadrature.vandermondeAbsProd_of_monotone hx, Fin.prod_univ_four]
  have h0 : (∏ j ∈ Finset.Ioi (0 : Fin 4), (x j - x 0)) =
      (x 1 - x 0) * ((x 2 - x 0) * (x 3 - x 0)) := by
    rw [show Finset.Ioi (0 : Fin 4) = insert 1 (insert 2 {3}) by decide,
      Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
  have h1 : (∏ j ∈ Finset.Ioi (1 : Fin 4), (x j - x 1)) = (x 2 - x 1) * (x 3 - x 1) := by
    rw [show Finset.Ioi (1 : Fin 4) = insert 2 {3} by decide,
      Finset.prod_insert (by decide), Finset.prod_singleton]
  have h2 : (∏ j ∈ Finset.Ioi (2 : Fin 4), (x j - x 2)) = x 3 - x 2 := by
    rw [show Finset.Ioi (2 : Fin 4) = {3} by decide, Finset.prod_singleton]
  have h3 : (∏ j ∈ Finset.Ioi (3 : Fin 4), (x j - x 3)) = 1 := by
    rw [show Finset.Ioi (3 : Fin 4) = ∅ by decide, Finset.prod_empty]
  rw [h0, h1, h2, h3]
  ring

/-- The absolute Vandermonde product of `chebyshevLobattoConfig 4` equals $9 / 512$. -/
theorem vandermondeAbsProd_chebyshevLobattoConfig_four :
    Quadrature.vandermondeAbsProd (chebyshevLobattoConfig 4) = 9 / 512 := by
  rw [vandermondeAbsProd_fin_four_of_monotone (strictMono_chebyshevLobattoConfig 4).monotone,
    chebyshevLobattoConfig_four]
  norm_num

/-- The absolute Vandermonde product of `feketeUnitConfig 4` equals $\sqrt{5} / 125$. -/
theorem vandermondeAbsProd_feketeUnitConfig_four :
    Quadrature.vandermondeAbsProd (feketeUnitConfig 4) = Real.sqrt 5 / 125 := by
  rw [vandermondeAbsProd_fin_four_of_monotone
      (strictMono_feketeUnitConfig (by decide : 2 ≤ 4)).monotone,
    feketeUnitConfig_four]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three]
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  calc
    ((5 - Real.sqrt 5) / 10 - 0) * ((5 + Real.sqrt 5) / 10 - 0) * (1 - 0) *
        ((5 + Real.sqrt 5) / 10 - (5 - Real.sqrt 5) / 10) *
        (1 - (5 - Real.sqrt 5) / 10) * (1 - (5 + Real.sqrt 5) / 10)
      = Real.sqrt 5 * (25 - Real.sqrt 5 ^ 2) ^ 2 / 50000 := by ring
    _ = Real.sqrt 5 / 125 := by rw [hsq5]; ring

/-- At $k = 4$, `chebyshevLobattoConfig 4` has strictly smaller Vandermonde product than
`feketeUnitConfig 4` ($9 / 512 < \sqrt{5} / 125$). -/
theorem vandermondeAbsProd_chebyshevLobatto_four_lt_fekete :
    Quadrature.vandermondeAbsProd (chebyshevLobattoConfig 4) <
      Quadrature.vandermondeAbsProd (feketeUnitConfig 4) := by
  rw [vandermondeAbsProd_chebyshevLobattoConfig_four, vandermondeAbsProd_feketeUnitConfig_four]
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hpos5 : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  nlinarith

/-- At $k = 4$, `chebyshevLobattoConfig 4` does not maximize `Quadrature.vandermondeAbsProd` on
`orderedUnitConfigs 4`. -/
theorem not_isMaxOn_vandermondeAbsProd_chebyshevLobatto_four :
    ¬ IsMaxOn Quadrature.vandermondeAbsProd (orderedUnitConfigs 4) (chebyshevLobattoConfig 4) := by
  intro hmax
  exact (not_lt_of_ge (hmax (feketeUnitConfig_mem_orderedUnitConfigs 4)))
    vandermondeAbsProd_chebyshevLobatto_four_lt_fekete

/-- At $k = 4$, `chebyshevLobattoConfig 4` does not maximize `Quadrature.logVandermondeSum` over
strictly increasing configurations in `orderedUnitConfigs 4`. -/
theorem not_isMaxOn_logVandermondeSum_chebyshevLobatto_four :
    ¬ IsMaxOn Quadrature.logVandermondeSum {x ∈ orderedUnitConfigs 4 | StrictMono x}
      (chebyshevLobattoConfig 4) := by
  intro hmax
  have hfek_mem : feketeUnitConfig 4 ∈ {x ∈ orderedUnitConfigs 4 | StrictMono x} :=
    ⟨feketeUnitConfig_mem_orderedUnitConfigs 4, strictMono_feketeUnitConfig (by decide)⟩
  have hlt_log : Quadrature.logVandermondeSum (chebyshevLobattoConfig 4) <
      Quadrature.logVandermondeSum (feketeUnitConfig 4) :=
    (Quadrature.logVandermondeSum_lt_iff_vandermondeAbsProd_lt
      (strictMono_chebyshevLobattoConfig 4).injective
      (strictMono_feketeUnitConfig (by decide)).injective).mpr
      vandermondeAbsProd_chebyshevLobatto_four_lt_fekete
  exact (not_lt_of_ge (hmax hfek_mem)) hlt_log

/-- At $k = 4$, no family $X(q)$ of global minimizers of `pointEnergy 4 q` on
`orderedUnitConfigs 4` converges as $q \to 0^+$ to `chebyshevLobattoConfig 4`. -/
theorem not_tendsto_minimizer_chebyshevLobatto_four {X : ℝ → Fin 4 → ℝ}
    (hX : ∀ᶠ q in nhdsWithin 0 (Set.Ioi 0),
      X q ∈ orderedUnitConfigs 4 ∧ IsMinOn (pointEnergy 4 q) (orderedUnitConfigs 4) (X q)) :
    ¬ Filter.Tendsto X (nhdsWithin 0 (Set.Ioi 0)) (nhds (chebyshevLobattoConfig 4)) := by
  intro htend
  have hfek := tendsto_minimizer_feketeUnitConfig (by decide : 2 ≤ 4) hX
  have : Filter.NeBot (nhdsWithin (0 : ℝ) (Set.Ioi 0)) := nhdsWithin_Ioi_neBot le_rfl
  exact chebyshevLobattoConfig_four_ne_feketeUnitConfig (tendsto_nhds_unique htend hfek)

end Papers.arxiv_2603_28179

end
