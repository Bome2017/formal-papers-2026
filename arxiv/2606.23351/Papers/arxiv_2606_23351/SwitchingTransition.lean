module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinghua Deng, Jianfeng Hou, "Fixed-density
   profiles for the semi-induced 4-vertex star", arXiv:2606.23351,
   https://arxiv.org/abs/2606.23351. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2606_23351.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.Order.IntermediateValue

/-!
# Switching Transition Comparison Between Split and Quasi-Clique Profiles

Complete proof under standard Lean axioms of the low-density comparison between the split-graph
upper profile $s(\beta)$ and the quasi-clique profile $c(\beta) = \beta^{3/2}(1 - \sqrt{\beta})$
across the critical transition density $\beta_* = t_*^2$, where $t_* \in (0, 1/3)$ is the unique
root of $Q(t) = 6t^5 - 384t^4 + 338t^3 - 89t^2 - 4t + 2 = 0$.

## Main declarations

* `Papers.arxiv_2606_23351.betaStar_pos`, `betaStar_lt_one_ninth`, `betaStar_lt_one_fourth`,
  `betaStar_mem_Ioo`: elementary bounds $0 < \beta_* < 1/9 < 1/4$ on the transition density.
* `Papers.arxiv_2606_23351.transitionB`, `transitionD`, `transitionT`, `transitionG`,
  `transitionH`: rational parameterization polynomials $B(\lambda)$, $D(\lambda)$,
  $T_\tau(\lambda)$, unimodal ratio $g(\lambda) = B(\lambda) / D(\lambda)$, and numerator quintic
  $H(\lambda)$ governing $g'(\lambda)$.
* `Papers.arxiv_2606_23351.mem_splitFeasibleSet_sq_iff`, `splitObj_param_sub_quasiClique`:
  rational parameterization of feasible split pairs $(x, y)$ at density $\tau^2$ and exact
  factored comparison with $\tau^3(1 - \tau)$.
* `Papers.arxiv_2606_23351.existsUnique_transitionH_root`, `transitionLambda0`,
  `transitionG_lambda0_eq_tStar`, `transitionG_le_tStar`, `transitionG_lt_feasibleBound`:
  uniqueness of the stationary root $\lambda_0 \in (0, \sqrt{2} - 1)$ of $H$, unimodality of $g$,
  exact identification $g(\lambda_0) = t_*$, and strict feasibility bound
  $g(\lambda) < 2\lambda / (1 + \lambda^2)$.
* `Papers.arxiv_2606_23351.splitProfile_gt_quasiCliqueProfile`,
  `splitProfile_eq_quasiCliqueProfile`, `split_quasiclique_comparison`,
  `splitProfile_eq_ite_on_low`: strict dominance $s(\beta) > c(\beta)$ on $(0, \beta_*)$ and
  equality $s(\beta) = c(\beta)$ on $[\beta_*, 1/4]$.

## Source correspondence

* `main.tex`:
  * Section 1, Proposition 1.2:
    `splitProfile_gt_quasiCliqueProfile`, `splitProfile_eq_quasiCliqueProfile`,
    `split_quasiclique_comparison`, `splitProfile_eq_ite_on_low`.
  * Appendix A (`\eqref{eq:x}`, `\eqref{eq:app-transition-feasible}`,
    `\eqref{eq:app-transition-compare}`, `\eqref{eq:app-transition-gdef}`,
    `\eqref{eq:app-transition-Tsign}`, `\eqref{eq:app-transition-gderiv}`,
    `\eqref{eq:app-transition-gmax}`, `\eqref{eq:app-transition-g-upper}`,
    `\eqref{eq:app-transition-feasibility-bound}`):
    `mem_splitFeasibleSet_sq_iff`, `splitObj_param_sub_quasiClique`, `transitionB`, `transitionD`,
    `transitionT`, `transitionG`, `transitionH`, `transitionT_pos_iff_lt_transitionG`,
    `hasDerivAt_transitionG`, `existsUnique_transitionH_root`, `transitionLambda0`,
    `transitionG_le_lambda0`, `transitionG_lambda0_eq_tStar`, `transitionG_le_tStar`,
    `transitionG_lt_feasibleBound`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_23351

/-! ### 1. Transition Density Bounds -/

/-- Strict positivity $0 < \beta_*$ of the switching transition density. -/
theorem betaStar_pos : 0 < betaStar := by
  rw [betaStar_eq_sq]
  exact sq_pos_of_pos tStar_pos

/-- Upper bound $\beta_* < 1/9$ from $0 < t_* < 1/3$. -/
theorem betaStar_lt_one_ninth : betaStar < 1 / 9 := by
  rw [betaStar_eq_sq]
  nlinarith [tStar_pos, tStar_lt_one_third]

/-- Upper bound $\beta_* < 1/4$ placing the transition inside the low-density regime. -/
theorem betaStar_lt_one_fourth : betaStar < 1 / 4 := by
  linarith [betaStar_lt_one_ninth]

/-- Membership $\beta_* \in (0, 1/4)$ of the transition edge density. -/
theorem betaStar_mem_Ioo : betaStar ∈ Set.Ioo 0 (1 / 4) :=
  ⟨betaStar_pos, betaStar_lt_one_fourth⟩

/-! ### 2. Local Feasibility and Rational Parameterization -/

private lemma bddAbove_splitObj_image (β : ℝ) :
    BddAbove ((fun p : ℝ × ℝ ↦ splitObj p.1 p.2) '' splitFeasibleSet β) := by
  refine ⟨2, ?_⟩
  rintro _ ⟨⟨x, y⟩, hp, rfl⟩
  rw [mem_splitFeasibleSet_iff] at hp
  rcases hp with ⟨hx, hy, hxy, -⟩
  dsimp only at hx hy hxy ⊢
  rw [splitObj_apply]
  have hy2 : 0 ≤ y ^ 2 ∧ y ^ 2 ≤ 1 := ⟨sq_nonneg y, by nlinarith⟩
  have hxy2 : 0 ≤ (x + y) ^ 2 ∧ (x + y) ^ 2 ≤ 1 := ⟨sq_nonneg (x + y), by nlinarith⟩
  have hxy_mul : 0 ≤ x * y ^ 2 ∧ x * y ^ 2 ≤ 1 := ⟨by positivity, by nlinarith⟩
  have hy_xy2 : 0 ≤ y * (x + y) ^ 2 ∧ y * (x + y) ^ 2 ≤ 1 := ⟨by positivity, by nlinarith⟩
  have ht1 : x * y ^ 2 * (1 - y) ≤ 1 := by nlinarith
  have ht2 : y * (x + y) ^ 2 * (1 - x - y) ≤ 1 := by nlinarith
  linarith

private lemma zero_pair_mem_splitFeasibleSet_sq {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) :
    ((0 : ℝ), τ) ∈ splitFeasibleSet (τ ^ 2) := by
  rw [mem_splitFeasibleSet_iff]
  refine ⟨le_rfl, hτ0, ?_, ?_⟩
  · linarith
  · ring

private lemma splitObj_zero_left (τ : ℝ) : splitObj 0 τ = τ ^ 3 * (1 - τ) := by
  rw [splitObj_apply]
  ring

private lemma quasiCliqueProfile_sq {τ : ℝ} (hτ : 0 ≤ τ) :
    quasiCliqueProfile (τ ^ 2) = τ ^ 3 * (1 - τ) := by
  rw [quasiCliqueProfile_apply, Real.sqrt_sq hτ]

/-- Feasibility of the rational parameterization
$x = \frac{\tau(1 - u^2)}{2u}$, $y = \tau u$ in `splitFeasibleSet (τ ^ 2)` for $0 < u \le 1$ and
$\tau \le \frac{2u}{1 + u^2}$. -/
theorem param_mem_splitFeasibleSet_sq {τ u : ℝ} (hτ : 0 < τ) (hu0 : 0 < u) (hu1 : u ≤ 1)
    (hτ_le : τ ≤ 2 * u / (1 + u ^ 2)) :
    (τ * (1 - u ^ 2) / (2 * u), τ * u) ∈ splitFeasibleSet (τ ^ 2) := by
  rw [mem_splitFeasibleSet_iff]
  have hu_sq : u ^ 2 ≤ 1 := by nlinarith
  have h1u2 : 0 < 1 + u ^ 2 := by positivity
  refine ⟨?_, by positivity, ?_, ?_⟩
  · have hnum : 0 ≤ τ * (1 - u ^ 2) := mul_nonneg hτ.le (by linarith)
    exact div_nonneg hnum (by positivity)
  · have hmul : τ * (1 + u ^ 2) ≤ 2 * u := (le_div_iff₀ h1u2).mp hτ_le
    have hsum : τ * (1 - u ^ 2) / (2 * u) + τ * u = τ * (1 + u ^ 2) / (2 * u) := by
      field_simp [hu0.ne']
      ring
    rw [hsum]
    exact (div_le_one (by positivity)).mpr hmul
  · field_simp [hu0.ne']
    ring

/-- Equivalence of membership $(x, y) \in \mathrm{splitFeasibleSet}(\tau^2)$ for $\tau > 0$ with
the rational parameterization $x = \frac{\tau(1 - u^2)}{2u}$, $y = \tau u$, $0 < u \le 1$, and
$\tau \le \frac{2u}{1 + u^2}$. -/
theorem mem_splitFeasibleSet_sq_iff {τ x y : ℝ} (hτ : 0 < τ) :
    (x, y) ∈ splitFeasibleSet (τ ^ 2) ↔
      ∃ u : ℝ, 0 < u ∧ u ≤ 1 ∧ τ ≤ 2 * u / (1 + u ^ 2) ∧
        x = τ * (1 - u ^ 2) / (2 * u) ∧ y = τ * u := by
  constructor
  · intro hp
    rw [mem_splitFeasibleSet_iff] at hp
    rcases hp with ⟨hx, hy, hxy, heq⟩
    have hy_pos : 0 < y := by
      by_contra hy_le
      have hy0 : y = 0 := le_antisymm (not_lt.mp hy_le) hy
      subst hy0
      nlinarith
    refine ⟨y / τ, div_pos hy_pos hτ, ?_, ?_, ?_, ?_⟩
    · have hy_sq : y ^ 2 ≤ τ ^ 2 := by nlinarith
      exact (div_le_one hτ).mpr (by nlinarith)
    · have hx_eq : 2 * y * x = τ ^ 2 - y ^ 2 := by linarith
      have h1u2 : 0 < 1 + (y / τ) ^ 2 := by positivity
      rw [le_div_iff₀ h1u2]
      have hcalc : τ * (1 + (y / τ) ^ 2) = (τ ^ 2 + y ^ 2) / τ := by
        field_simp [hτ.ne']
      rw [hcalc, div_le_iff₀ hτ]
      have hsum : τ ^ 2 + y ^ 2 = 2 * y * (x + y) := by linarith
      have hmul : 2 * (y / τ) * τ = 2 * y := by field_simp [hτ.ne']
      rw [hmul]
      nlinarith
    · have hx_eq : 2 * y * x = τ ^ 2 - y ^ 2 := by linarith
      field_simp [hτ.ne', hy_pos.ne']
      linarith
    · field_simp [hτ.ne']
  · rintro ⟨u, hu0, hu1, hτ_le, rfl, rfl⟩
    exact param_mem_splitFeasibleSet_sq hτ hu0 hu1 hτ_le

/-! ### 3. Auxiliary Polynomials $B$, $D$, $T_\tau$, Ratio $g$, and Factored Comparison -/

/-- Numerator cubic $B(u) = -2u((u + 1)^2 - 2)$ in the split-versus-clique comparison. -/
def transitionB (u : ℝ) : ℝ :=
  -2 * u * ((u + 1) ^ 2 - 2)

theorem transitionB_def (u : ℝ) : transitionB u = -2 * u * ((u + 1) ^ 2 - 2) := by rfl

@[simp, grind =]
theorem transitionB_apply (u : ℝ) : transitionB u = -2 * u * ((u + 1) ^ 2 - 2) := by rfl

/-- Denominator quartic $D(u) = (1 + u)^2(1 - 3u^2)$ in the split-versus-clique comparison. -/
def transitionD (u : ℝ) : ℝ :=
  (1 + u) ^ 2 * (1 - 3 * u ^ 2)

theorem transitionD_def (u : ℝ) : transitionD u = (1 + u) ^ 2 * (1 - 3 * u ^ 2) := by rfl

@[simp, grind =]
theorem transitionD_apply (u : ℝ) : transitionD u = (1 + u) ^ 2 * (1 - 3 * u ^ 2) := by rfl

/-- Parameterized sign factor $T_\tau(u) = B(u) - \tau D(u)$. -/
def transitionT (τ u : ℝ) : ℝ :=
  transitionB u - τ * transitionD u

theorem transitionT_def (τ u : ℝ) : transitionT τ u = transitionB u - τ * transitionD u := by rfl

@[simp, grind =]
theorem transitionT_apply (τ u : ℝ) : transitionT τ u = transitionB u - τ * transitionD u := by
  rfl

/-- Rational comparison threshold $g(u) = B(u) / D(u)$. -/
noncomputable def transitionG (u : ℝ) : ℝ :=
  transitionB u / transitionD u

theorem transitionG_def (u : ℝ) : transitionG u = transitionB u / transitionD u := by rfl

@[simp, grind =]
theorem transitionG_apply (u : ℝ) : transitionG u = transitionB u / transitionD u := by rfl

/-- Derivative numerator quintic $H(u) = 3u^5 + 9u^4 - 8u^3 + 5u - 1$ for $g'(u)$. -/
def transitionH (u : ℝ) : ℝ :=
  3 * u ^ 5 + 9 * u ^ 4 - 8 * u ^ 3 + 5 * u - 1

theorem transitionH_def (u : ℝ) :
    transitionH u = 3 * u ^ 5 + 9 * u ^ 4 - 8 * u ^ 3 + 5 * u - 1 := by rfl

@[simp, grind =]
theorem transitionH_apply (u : ℝ) :
    transitionH u = 3 * u ^ 5 + 9 * u ^ 4 - 8 * u ^ 3 + 5 * u - 1 := by rfl

/-- Exact factored comparison identity between the parameterized split objective and the
quasi-clique value $\tau^3(1 - \tau)$. -/
theorem splitObj_param_sub_quasiClique (τ : ℝ) {u : ℝ} (hu : u ≠ 0) :
    splitObj (τ * (1 - u ^ 2) / (2 * u)) (τ * u) - τ ^ 3 * (1 - τ) =
      (τ ^ 3 * (1 - u) ^ 2 / (8 * u ^ 2)) * transitionT τ u := by
  rw [splitObj_apply, transitionT_apply, transitionB_apply, transitionD_apply]
  field_simp [hu]
  ring

private lemma sqrt_two_sub_one_pos : 0 < √2 - 1 := by
  have hsq : (√2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hnn : 0 ≤ √2 := Real.sqrt_nonneg 2
  nlinarith

private lemma sqrt_two_sub_one_lt_half : √2 - 1 < 1 / 2 := by
  have hsq : (√2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hnn : 0 ≤ √2 := Real.sqrt_nonneg 2
  nlinarith

/-- Strict positivity $B(u) > 0$ on $(0, \sqrt{2} - 1)$. -/
theorem transitionB_pos {u : ℝ} (hu : u ∈ Set.Ioo 0 (√2 - 1)) : 0 < transitionB u := by
  rcases hu with ⟨hu0, hu1⟩
  rw [transitionB_apply]
  have hsq2 : (√2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hnn2 : 0 ≤ √2 := Real.sqrt_nonneg 2
  have hlt : (u + 1) ^ 2 < 2 := by nlinarith
  nlinarith

/-- Strict positivity $D(u) > 0$ whenever $1 + u > 0$ and $3u^2 < 1$. -/
theorem transitionD_pos_of_three_sq_lt_one {u : ℝ} (hu : -1 < u) (hu3 : 3 * u ^ 2 < 1) :
    0 < transitionD u := by
  rw [transitionD_apply]
  have h1 : 0 < (1 + u) ^ 2 := sq_pos_of_pos (by linarith)
  nlinarith

/-- Strict positivity $D(u) > 0$ on $(0, \sqrt{2} - 1)$. -/
theorem transitionD_pos {u : ℝ} (hu : u ∈ Set.Ioo 0 (√2 - 1)) : 0 < transitionD u := by
  rcases hu with ⟨hu0, hu1⟩
  have hlt : u < 1 / 2 := lt_trans hu1 sqrt_two_sub_one_lt_half
  exact transitionD_pos_of_three_sq_lt_one (by linarith) (by nlinarith)

/-- Factorization $T_\tau(u) = D(u)(g(u) - \tau)$ whenever $D(u) \neq 0$. -/
theorem transitionT_eq_mul_sub (τ : ℝ) {u : ℝ} (hD : transitionD u ≠ 0) :
    transitionT τ u = transitionD u * (transitionG u - τ) := by
  rw [transitionT_apply, transitionG_apply]
  field_simp [hD]

/-- Sign equivalence $T_\tau(u) > 0 \iff \tau < g(u)$ for $u \in (0, \sqrt{2} - 1)$. -/
theorem transitionT_pos_iff_lt_transitionG (τ : ℝ) {u : ℝ} (hu : u ∈ Set.Ioo 0 (√2 - 1)) :
    0 < transitionT τ u ↔ τ < transitionG u := by
  have hD : 0 < transitionD u := transitionD_pos hu
  rw [transitionT_eq_mul_sub τ hD.ne', mul_pos_iff_of_pos_left hD, sub_pos]

/-! ### 4. Unimodality of $g$, Root $\lambda_0$ of $H$, and Identification $g(\lambda_0) = t_*$ -/

/-- Strict monotonicity of $H(u) = 3u^5 + 9u^4 - 8u^3 + 5u - 1$ on $[0, \sqrt{2} - 1]$. -/
theorem transitionH_strictMonoOn : StrictMonoOn transitionH (Set.Icc 0 (√2 - 1)) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 (√2 - 1)) ?_ ?_
  · rw [show transitionH = fun u : ℝ ↦ 3 * u ^ 5 + 9 * u ^ 4 - 8 * u ^ 3 + 5 * u - 1 from rfl]
    fun_prop
  · intro u hu
    rw [interior_Icc] at hu
    rcases hu with ⟨hu0, hu1⟩
    have hd : HasDerivAt transitionH (15 * u ^ 4 + 36 * u ^ 3 - 24 * u ^ 2 + 5) u := by
      have h5 : HasDerivAt (fun x : ℝ ↦ 3 * x ^ 5) (3 * (5 * u ^ 4)) u :=
        (hasDerivAt_pow 5 u).const_mul 3
      have h4 : HasDerivAt (fun x : ℝ ↦ 9 * x ^ 4) (9 * (4 * u ^ 3)) u :=
        (hasDerivAt_pow 4 u).const_mul 9
      have h3 : HasDerivAt (fun x : ℝ ↦ 8 * x ^ 3) (8 * (3 * u ^ 2)) u :=
        (hasDerivAt_pow 3 u).const_mul 8
      have h1 : HasDerivAt (fun x : ℝ ↦ 5 * x) (5 * 1) u :=
        (hasDerivAt_id u).const_mul 5
      have hfn : transitionH = fun x : ℝ ↦ 3 * x ^ 5 + 9 * x ^ 4 - 8 * x ^ 3 + 5 * x - 1 := rfl
      rw [hfn]
      convert ((((h5.add h4).sub h3).add h1).sub (hasDerivAt_const u 1)) using 1
      ring
    rw [hd.deriv]
    have hsq2 : (√2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hnn2 : 0 ≤ √2 := Real.sqrt_nonneg 2
    have hu_sq : u ^ 2 < (√2 - 1) ^ 2 := by nlinarith
    have h5_24 : 24 * (√2 - 1) ^ 2 < 5 := by nlinarith
    have h4_nn : 0 ≤ 15 * u ^ 4 := by positivity
    have h3_nn : 0 ≤ 36 * u ^ 3 := by positivity
    linarith

private lemma transitionH_sqrt_two_sub_one : transitionH (√2 - 1) = 80 - 56 * √2 := by
  have hsq2 : (√2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hid : ∀ s : ℝ, transitionH (s - 1) =
      (3 * s ^ 3 - 6 * s ^ 2 - 8 * s + 36) * (s ^ 2 - 2) + (80 - 56 * s) := by
    intro s
    rw [transitionH_apply]
    ring
  rw [hid (√2), hsq2]
  ring

private lemma transitionH_sqrt_two_sub_one_pos : 0 < transitionH (√2 - 1) := by
  rw [transitionH_sqrt_two_sub_one]
  have hsq2 : (√2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hnn2 : 0 ≤ √2 := Real.sqrt_nonneg 2
  nlinarith

/-- The quintic $H(u)$ has a unique root $\lambda_0 \in (0, \sqrt{2} - 1)$. -/
theorem existsUnique_transitionH_root :
    ∃! u : ℝ, u ∈ Set.Ioo 0 (√2 - 1) ∧ transitionH u = 0 := by
  have hcont : ContinuousOn transitionH (Set.Icc 0 (√2 - 1)) := by
    rw [show transitionH = fun u : ℝ ↦ 3 * u ^ 5 + 9 * u ^ 4 - 8 * u ^ 3 + 5 * u - 1 from rfl]
    fun_prop
  have h0 : transitionH 0 = -1 := by simp [transitionH_apply]
  have h1 : 0 < transitionH (√2 - 1) := transitionH_sqrt_two_sub_one_pos
  have hivt : (0 : ℝ) ∈ transitionH '' Set.Icc 0 (√2 - 1) :=
    intermediate_value_Icc sqrt_two_sub_one_pos.le hcont ⟨by linarith, h1.le⟩
  obtain ⟨u₀, hu₀_mem, hu₀_eq⟩ := hivt
  have hu₀_ne0 : u₀ ≠ 0 := fun h ↦ by subst h; linarith
  have hu₀_ne1 : u₀ ≠ √2 - 1 := fun h ↦ by subst h; linarith
  have hu₀_ioo : u₀ ∈ Set.Ioo 0 (√2 - 1) :=
    ⟨lt_of_le_of_ne hu₀_mem.1 hu₀_ne0.symm, lt_of_le_of_ne hu₀_mem.2 hu₀_ne1⟩
  refine ⟨u₀, ⟨hu₀_ioo, hu₀_eq⟩, fun u ⟨hu_ioo, hu_eq⟩ ↦ ?_⟩
  exact transitionH_strictMonoOn.injOn (Set.Ioo_subset_Icc_self hu_ioo) hu₀_mem
    (hu_eq.trans hu₀_eq.symm)

/-- The unique stationary point $\lambda_0 \in (0, \sqrt{2} - 1)$ satisfying $H(\lambda_0) = 0$. -/
noncomputable def transitionLambda0 : ℝ :=
  existsUnique_transitionH_root.choose

/-- Membership $\lambda_0 \in (0, \sqrt{2} - 1)$. -/
theorem transitionLambda0_mem_Ioo : transitionLambda0 ∈ Set.Ioo 0 (√2 - 1) :=
  existsUnique_transitionH_root.choose_spec.1.1

/-- Defining root identity $H(\lambda_0) = 0$. -/
@[grind =]
theorem transitionH_lambda0 : transitionH transitionLambda0 = 0 :=
  existsUnique_transitionH_root.choose_spec.1.2

/-- Exact derivative formula $g'(u) = -\frac{2H(u)}{(1 + u)^3 (3u^2 - 1)^2}$ wherever
$1 + u \neq 0$ and $3u^2 \neq 1$. -/
theorem hasDerivAt_transitionG {u : ℝ} (hu1 : 1 + u ≠ 0) (hu3 : 3 * u ^ 2 - 1 ≠ 0) :
    HasDerivAt transitionG (-(2 * transitionH u) / ((1 + u) ^ 3 * (3 * u ^ 2 - 1) ^ 2)) u := by
  have hB : HasDerivAt transitionB (-6 * u ^ 2 - 8 * u + 2) u := by
    have hB_eq : transitionB = fun x : ℝ ↦ -2 * x ^ 3 - 4 * x ^ 2 + 2 * x := by
      ext x; rw [transitionB_apply]; ring
    rw [hB_eq]
    have h3 : HasDerivAt (fun x : ℝ ↦ -2 * x ^ 3) (-2 * (3 * u ^ 2)) u :=
      (hasDerivAt_pow 3 u).const_mul (-2)
    have h2 : HasDerivAt (fun x : ℝ ↦ 4 * x ^ 2) (4 * (2 * u ^ 1)) u :=
      (hasDerivAt_pow 2 u).const_mul 4
    have h1 : HasDerivAt (fun x : ℝ ↦ 2 * x) (2 * 1) u :=
      (hasDerivAt_id u).const_mul 2
    convert (h3.sub h2).add h1 using 1
    ring
  have hD : HasDerivAt transitionD (2 - 4 * u - 18 * u ^ 2 - 12 * u ^ 3) u := by
    have hD_eq : transitionD = fun x : ℝ ↦ 1 + 2 * x - 2 * x ^ 2 - 6 * x ^ 3 - 3 * x ^ 4 := by
      ext x; rw [transitionD_apply]; ring
    rw [hD_eq]
    have h1 : HasDerivAt (fun x : ℝ ↦ 2 * x) (2 * 1) u :=
      (hasDerivAt_id u).const_mul 2
    have h2 : HasDerivAt (fun x : ℝ ↦ 2 * x ^ 2) (2 * (2 * u ^ 1)) u :=
      (hasDerivAt_pow 2 u).const_mul 2
    have h3 : HasDerivAt (fun x : ℝ ↦ 6 * x ^ 3) (6 * (3 * u ^ 2)) u :=
      (hasDerivAt_pow 3 u).const_mul 6
    have h4 : HasDerivAt (fun x : ℝ ↦ 3 * x ^ 4) (3 * (4 * u ^ 3)) u :=
      (hasDerivAt_pow 4 u).const_mul 3
    convert (((((hasDerivAt_const u 1).add h1).sub h2).sub h3).sub h4) using 1
    ring
  have hD_ne : transitionD u ≠ 0 := by
    rw [transitionD_apply]
    have h13 : 1 - 3 * u ^ 2 ≠ 0 := fun h ↦ hu3 (by linarith)
    exact mul_ne_zero (pow_ne_zero 2 hu1) h13
  have hG_eq : transitionG = fun x : ℝ ↦ transitionB x / transitionD x := rfl
  rw [hG_eq]
  convert hB.div hD hD_ne using 1
  rw [transitionB_apply, transitionD_apply, transitionH_apply]
  have h13 : 1 - 3 * u ^ 2 ≠ 0 := fun h ↦ hu3 (by linarith)
  field_simp [hu1, hu3, h13]
  ring

private lemma continuousOn_transitionG_Ioo : ContinuousOn transitionG (Set.Ioo 0 (√2 - 1)) := by
  intro u hu
  have h1 : 1 + u ≠ 0 := by linarith [hu.1]
  have hlt : u < 1 / 2 := lt_trans hu.2 sqrt_two_sub_one_lt_half
  have h3 : 3 * u ^ 2 - 1 ≠ 0 := by nlinarith [hu.1]
  exact (hasDerivAt_transitionG h1 h3).continuousAt.continuousWithinAt

/-- Strict increase of $g$ on $(0, \lambda_0]$. -/
theorem transitionG_strictMonoOn_Ioc : StrictMonoOn transitionG (Set.Ioc 0 transitionLambda0) := by
  have hsub : Set.Ioc 0 transitionLambda0 ⊆ Set.Ioo 0 (√2 - 1) := by
    intro u hu
    exact ⟨hu.1, lt_of_le_of_lt hu.2 transitionLambda0_mem_Ioo.2⟩
  refine strictMonoOn_of_deriv_pos (convex_Ioc 0 transitionLambda0)
    (continuousOn_transitionG_Ioo.mono hsub) ?_
  intro u hu
  rw [interior_Ioc] at hu
  have hu_ioo : u ∈ Set.Ioo 0 (√2 - 1) :=
    ⟨hu.1, lt_trans hu.2 transitionLambda0_mem_Ioo.2⟩
  have h1 : 1 + u ≠ 0 := by linarith [hu_ioo.1]
  have hlt : u < 1 / 2 := lt_trans hu_ioo.2 sqrt_two_sub_one_lt_half
  have h3 : 3 * u ^ 2 - 1 ≠ 0 := by nlinarith [hu_ioo.1]
  rw [(hasDerivAt_transitionG h1 h3).deriv]
  have hH_neg : transitionH u < 0 := by
    have hmono := transitionH_strictMonoOn
      (Set.Ioo_subset_Icc_self hu_ioo)
      (Set.Ioo_subset_Icc_self transitionLambda0_mem_Ioo) hu.2
    rwa [transitionH_lambda0] at hmono
  have hnum : 0 < -(2 * transitionH u) := by linarith
  have hden : 0 < (1 + u) ^ 3 * (3 * u ^ 2 - 1) ^ 2 :=
    mul_pos (pow_pos (by linarith [hu_ioo.1]) 3) (sq_pos_of_ne_zero h3)
  exact div_pos hnum hden

/-- Strict decrease of $g$ on $[\lambda_0, \sqrt{2} - 1)$. -/
theorem transitionG_strictAntiOn_Ico :
    StrictAntiOn transitionG (Set.Ico transitionLambda0 (√2 - 1)) := by
  have hsub : Set.Ico transitionLambda0 (√2 - 1) ⊆ Set.Ioo 0 (√2 - 1) := by
    intro u hu
    exact ⟨lt_of_lt_of_le transitionLambda0_mem_Ioo.1 hu.1, hu.2⟩
  refine strictAntiOn_of_deriv_neg (convex_Ico transitionLambda0 (√2 - 1))
    (continuousOn_transitionG_Ioo.mono hsub) ?_
  intro u hu
  rw [interior_Ico] at hu
  have hu_ioo : u ∈ Set.Ioo 0 (√2 - 1) :=
    ⟨lt_trans transitionLambda0_mem_Ioo.1 hu.1, hu.2⟩
  have h1 : 1 + u ≠ 0 := by linarith [hu_ioo.1]
  have hlt : u < 1 / 2 := lt_trans hu_ioo.2 sqrt_two_sub_one_lt_half
  have h3 : 3 * u ^ 2 - 1 ≠ 0 := by nlinarith [hu_ioo.1]
  rw [(hasDerivAt_transitionG h1 h3).deriv]
  have hH_pos : 0 < transitionH u := by
    have hmono := transitionH_strictMonoOn
      (Set.Ioo_subset_Icc_self transitionLambda0_mem_Ioo)
      (Set.Ioo_subset_Icc_self hu_ioo) hu.1
    rwa [transitionH_lambda0] at hmono
  have hnum : -(2 * transitionH u) < 0 := by linarith
  have hden : 0 < (1 + u) ^ 3 * (3 * u ^ 2 - 1) ^ 2 :=
    mul_pos (pow_pos (by linarith [hu_ioo.1]) 3) (sq_pos_of_ne_zero h3)
  exact div_neg_of_neg_of_pos hnum hden

/-- Global maximum $g(u) \le g(\lambda_0)$ of $g$ on $(0, \sqrt{2} - 1)$. -/
theorem transitionG_le_lambda0 {u : ℝ} (hu : u ∈ Set.Ioo 0 (√2 - 1)) :
    transitionG u ≤ transitionG transitionLambda0 := by
  rcases le_total u transitionLambda0 with hle | hge
  · exact transitionG_strictMonoOn_Ioc.monotoneOn ⟨hu.1, hle⟩
      ⟨transitionLambda0_mem_Ioo.1, le_rfl⟩ hle
  · exact transitionG_strictAntiOn_Ico.antitoneOn
      ⟨le_rfl, transitionLambda0_mem_Ioo.2⟩ ⟨hge, hu.2⟩ hge

/-- Strict upper bound $g(u) < 1/3$ on $(0, \sqrt{2} - 1)$ via $D(u) - 3B(u) > 0$. -/
theorem transitionG_lt_one_third {u : ℝ} (hu : u ∈ Set.Ioo 0 (√2 - 1)) :
    transitionG u < 1 / 3 := by
  have hu0 : 0 < u := hu.1
  have hD : 0 < transitionD u := transitionD_pos hu
  rw [transitionG_apply, div_lt_iff₀ hD]
  have hid : transitionD u - 3 * transitionB u =
      (1 - 2 * u) ^ 2 + 3 * u ^ 2 * (2 - u ^ 2) := by
    rw [transitionD_apply, transitionB_apply]
    ring
  have hlt : u < 1 / 2 := lt_trans hu.2 sqrt_two_sub_one_lt_half
  have h2u : 0 < 2 - u ^ 2 := by nlinarith
  have h3u : 0 < 3 * u ^ 2 * (2 - u ^ 2) := mul_pos (by positivity) h2u
  have hsq : 0 ≤ (1 - 2 * u) ^ 2 := sq_nonneg (1 - 2 * u)
  linarith

private lemma resultant_switchingPoly_identity (u : ℝ) :
    6 * transitionB u ^ 5 - 384 * transitionB u ^ 4 * transitionD u +
        338 * transitionB u ^ 3 * transitionD u ^ 2 -
        89 * transitionB u ^ 2 * transitionD u ^ 3 -
        4 * transitionB u * transitionD u ^ 4 + 2 * transitionD u ^ 5 =
      -2 * transitionH u ^ 2 *
        (27 * u ^ 10 + 72 * u ^ 9 - 255 * u ^ 8 - 1000 * u ^ 7 - 648 * u ^ 6 +
          616 * u ^ 5 + 376 * u ^ 4 - 184 * u ^ 3 + 37 * u ^ 2 - 16 * u - 1) := by
  rw [transitionB_apply, transitionD_apply, transitionH_apply]
  ring

/-- Exact identification $g(\lambda_0) = t_*$ of the maximum value of $g$ on $(0, \sqrt{2} - 1)$
with the unique switching root $t_* \in (0, 1/3)$. -/
theorem transitionG_lambda0_eq_tStar : transitionG transitionLambda0 = tStar := by
  have hu0 : transitionLambda0 ∈ Set.Ioo 0 (√2 - 1) := transitionLambda0_mem_Ioo
  have hB : 0 < transitionB transitionLambda0 := transitionB_pos hu0
  have hD : 0 < transitionD transitionLambda0 := transitionD_pos hu0
  have hm_pos : 0 < transitionG transitionLambda0 := by
    rw [transitionG_apply]
    exact div_pos hB hD
  have hm_lt : transitionG transitionLambda0 < 1 / 3 := transitionG_lt_one_third hu0
  have hQ_mul : transitionD transitionLambda0 ^ 5 *
      switchingPoly (transitionG transitionLambda0) = 0 := by
    have hcalc : transitionD transitionLambda0 ^ 5 *
        switchingPoly (transitionG transitionLambda0) =
        6 * transitionB transitionLambda0 ^ 5 -
          384 * transitionB transitionLambda0 ^ 4 * transitionD transitionLambda0 +
          338 * transitionB transitionLambda0 ^ 3 * transitionD transitionLambda0 ^ 2 -
          89 * transitionB transitionLambda0 ^ 2 * transitionD transitionLambda0 ^ 3 -
          4 * transitionB transitionLambda0 * transitionD transitionLambda0 ^ 4 +
          2 * transitionD transitionLambda0 ^ 5 := by
      rw [switchingPoly_apply, transitionG_apply]
      field_simp [hD.ne']
    rw [hcalc, resultant_switchingPoly_identity, transitionH_lambda0]
    ring
  have hD5 : transitionD transitionLambda0 ^ 5 ≠ 0 := pow_ne_zero 5 hD.ne'
  have hQ : switchingPoly (transitionG transitionLambda0) = 0 :=
    (mul_eq_zero.mp hQ_mul).resolve_left hD5
  exact eq_tStar_of_mem_Ioo ⟨hm_pos, hm_lt⟩ hQ

/-- Uniform upper bound $g(u) \le t_*$ for all $u \in (0, \sqrt{2} - 1)$. -/
theorem transitionG_le_tStar {u : ℝ} (hu : u ∈ Set.Ioo 0 (√2 - 1)) :
    transitionG u ≤ tStar :=
  (transitionG_le_lambda0 hu).trans transitionG_lambda0_eq_tStar.le

/-- Exact rational difference identity for $\frac{2u}{1 + u^2} - g(u)$ whenever $1 + u \neq 0$
and $3u^2 \neq 1$. -/
theorem feasibleBound_sub_transitionG {u : ℝ} (hu1 : 1 + u ≠ 0) (hu3 : 1 - 3 * u ^ 2 ≠ 0) :
    2 * u / (1 + u ^ 2) - transitionG u =
      4 * u ^ 2 * (2 - u - 2 * u ^ 2 - u ^ 3) /
        ((1 + u) ^ 2 * (1 + u ^ 2) * (1 - 3 * u ^ 2)) := by
  have h1u2 : (1 + u ^ 2) ≠ 0 := by positivity
  have hD : (1 + u) ^ 2 * (1 - 3 * u ^ 2) ≠ 0 := mul_ne_zero (pow_ne_zero 2 hu1) hu3
  have hden : (1 + u) ^ 2 * (1 + u ^ 2) * (1 - 3 * u ^ 2) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hu1) h1u2) hu3
  rw [transitionG_apply, transitionB_apply, transitionD_apply,
    div_sub_div _ _ h1u2 hD, div_eq_div_iff (mul_ne_zero h1u2 hD) hden]
  ring

/-- Strict feasibility bound $g(u) < \frac{2u}{1 + u^2}$ for all $u \in (0, \sqrt{2} - 1)$. -/
theorem transitionG_lt_feasibleBound {u : ℝ} (hu : u ∈ Set.Ioo 0 (√2 - 1)) :
    transitionG u < 2 * u / (1 + u ^ 2) := by
  have hu0 : 0 < u := hu.1
  have hlt : u < 1 / 2 := lt_trans hu.2 sqrt_two_sub_one_lt_half
  have h1u : 0 < 1 + u := by linarith
  have h1u2 : 0 < 1 + u ^ 2 := by positivity
  have h3 : 0 < 1 - 3 * u ^ 2 := by nlinarith
  have hu2_lt : u ^ 2 < 1 / 4 := by nlinarith
  have hu3_lt : u ^ 3 < 1 / 8 := by nlinarith
  have hpoly : 0 < 2 - u - 2 * u ^ 2 - u ^ 3 := by linarith
  have hnum : 0 < 4 * u ^ 2 * (2 - u - 2 * u ^ 2 - u ^ 3) :=
    mul_pos (by positivity) hpoly
  have hden : 0 < (1 + u) ^ 2 * (1 + u ^ 2) * (1 - 3 * u ^ 2) := by positivity
  have hsub : 0 < 2 * u / (1 + u ^ 2) - transitionG u := by
    rw [feasibleBound_sub_transitionG h1u.ne' h3.ne']
    exact div_pos hnum hden
  linarith

/-! ### 5. Main Comparison Across $\beta_*$ -/

private lemma transitionT_nonpos_of_ge_tStar {τ u : ℝ} (hτ_lo : tStar ≤ τ) (hτ_hi : τ ≤ 1 / 2)
    (hu0 : 0 < u) (hu1 : u ≤ 1) : transitionT τ u ≤ 0 := by
  have hτ_pos : 0 < τ := lt_of_lt_of_le tStar_pos hτ_lo
  by_cases hu_s2 : u < √2 - 1
  · have hu_mem : u ∈ Set.Ioo 0 (√2 - 1) := ⟨hu0, hu_s2⟩
    have hD : 0 < transitionD u := transitionD_pos hu_mem
    have hg : transitionG u ≤ τ := (transitionG_le_tStar hu_mem).trans hτ_lo
    rw [transitionT_eq_mul_sub τ hD.ne']
    exact mul_nonpos_of_nonneg_of_nonpos hD.le (by linarith)
  · push Not at hu_s2
    by_cases hu3 : 3 * u ^ 2 < 1
    · have hD : 0 < transitionD u := transitionD_pos_of_three_sq_lt_one (by linarith) hu3
      have hsq2 : (√2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hnn2 : 0 ≤ √2 := Real.sqrt_nonneg 2
      have hu1_sq : 2 ≤ (u + 1) ^ 2 := by nlinarith
      have hB : transitionB u ≤ 0 := by
        rw [transitionB_apply]
        nlinarith
      rw [transitionT_apply]
      nlinarith
    · push Not at hu3
      have hD_nonpos : transitionD u ≤ 0 := by
        rw [transitionD_apply]
        exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (1 + u)) (by linarith)
      have hmono : transitionT τ u ≤ transitionT (1 / 2) u := by
        rw [transitionT_apply, transitionT_apply]
        nlinarith
      have hhalf : transitionT (1 / 2) u =
          ((u - 1) / 2) * (u * (3 * u ^ 2 - 1) + 5 * u ^ 2 + 1) := by
        rw [transitionT_apply, transitionB_apply, transitionD_apply]
        ring
      have hfac_pos : 0 < u * (3 * u ^ 2 - 1) + 5 * u ^ 2 + 1 := by
        have hmul_nn : 0 ≤ u * (3 * u ^ 2 - 1) := mul_nonneg hu0.le (by linarith)
        positivity
      have hhalf_nonpos : transitionT (1 / 2) u ≤ 0 := by
        rw [hhalf]
        exact mul_nonpos_of_nonpos_of_nonneg (by linarith) hfac_pos.le
      exact hmono.trans hhalf_nonpos

/-- For $0 < \beta < \beta_*$, the split-graph profile strictly exceeds the quasi-clique profile:
$c(\beta) < s(\beta)$. -/
theorem splitProfile_gt_quasiCliqueProfile {β : ℝ} (hβ0 : 0 < β) (hβs : β < betaStar) :
    quasiCliqueProfile β < splitProfile β := by
  let τ : ℝ := √β
  have hτ_pos : 0 < τ := Real.sqrt_pos.mpr hβ0
  have hτ_sq : τ ^ 2 = β := Real.sq_sqrt hβ0.le
  have hτ_lt : τ < tStar := by
    have hlt := Real.sqrt_lt_sqrt hβ0.le hβs
    rwa [betaStar_eq_sq, Real.sqrt_sq tStar_pos.le] at hlt
  let u₀ : ℝ := transitionLambda0
  have hu₀_mem : u₀ ∈ Set.Ioo 0 (√2 - 1) := transitionLambda0_mem_Ioo
  have hu₀_pos : 0 < u₀ := hu₀_mem.1
  have hu₀_lt_half : u₀ < 1 / 2 := lt_trans hu₀_mem.2 sqrt_two_sub_one_lt_half
  have hu₀_le_one : u₀ ≤ 1 := by linarith
  have hτ_feas : τ ≤ 2 * u₀ / (1 + u₀ ^ 2) := by
    have hg_eq : transitionG u₀ = tStar := transitionG_lambda0_eq_tStar
    have hg_lt : transitionG u₀ < 2 * u₀ / (1 + u₀ ^ 2) := transitionG_lt_feasibleBound hu₀_mem
    linarith
  let x₀ : ℝ := τ * (1 - u₀ ^ 2) / (2 * u₀)
  let y₀ : ℝ := τ * u₀
  have hmem : (x₀, y₀) ∈ splitFeasibleSet β := by
    rw [← hτ_sq]
    exact param_mem_splitFeasibleSet_sq hτ_pos hu₀_pos hu₀_le_one hτ_feas
  have hT_pos : 0 < transitionT τ u₀ := by
    rw [transitionT_pos_iff_lt_transitionG τ hu₀_mem, transitionG_lambda0_eq_tStar]
    exact hτ_lt
  have hpref : 0 < τ ^ 3 * (1 - u₀) ^ 2 / (8 * u₀ ^ 2) := by
    have h1u₀ : 0 < 1 - u₀ := by linarith
    positivity
  have hdiff : 0 < splitObj x₀ y₀ - quasiCliqueProfile β := by
    rw [← hτ_sq, quasiCliqueProfile_sq hτ_pos.le,
      splitObj_param_sub_quasiClique τ hu₀_pos.ne']
    exact mul_pos hpref hT_pos
  have hle_sup : splitObj x₀ y₀ ≤ splitProfile β := by
    rw [splitProfile_def]
    exact le_csSup (bddAbove_splitObj_image β) ⟨(x₀, y₀), hmem, rfl⟩
  linarith

/-- For $\beta_* \le \beta \le 1/4$, the split-graph profile equals the quasi-clique profile:
$s(\beta) = c(\beta)$. -/
theorem splitProfile_eq_quasiCliqueProfile {β : ℝ} (hβs : betaStar ≤ β) (hβ1 : β ≤ 1 / 4) :
    splitProfile β = quasiCliqueProfile β := by
  have hβ0 : 0 < β := lt_of_lt_of_le betaStar_pos hβs
  let τ : ℝ := √β
  have hτ_pos : 0 < τ := Real.sqrt_pos.mpr hβ0
  have hτ_sq : τ ^ 2 = β := Real.sq_sqrt hβ0.le
  have hτ_lo : tStar ≤ τ := by
    have hle := Real.sqrt_le_sqrt hβs
    rwa [betaStar_eq_sq, Real.sqrt_sq tStar_pos.le] at hle
  have hτ_hi : τ ≤ 1 / 2 := by
    have hle := Real.sqrt_le_sqrt hβ1
    have hsq_half : √(1 / 4 : ℝ) = 1 / 2 := by
      rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rwa [hsq_half] at hle
  have h0_mem : ((0 : ℝ), τ) ∈ splitFeasibleSet β := by
    rw [← hτ_sq]
    exact zero_pair_mem_splitFeasibleSet_sq hτ_pos.le (by linarith)
  rw [splitProfile_def]
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨splitObj 0 τ, ⟨((0 : ℝ), τ), h0_mem, rfl⟩⟩ ?_
    rintro _ ⟨⟨x, y⟩, hp, rfl⟩
    rw [← hτ_sq, mem_splitFeasibleSet_sq_iff hτ_pos] at hp
    rcases hp with ⟨u, hu0, hu1, -, rfl, rfl⟩
    have hT : transitionT τ u ≤ 0 := transitionT_nonpos_of_ge_tStar hτ_lo hτ_hi hu0 hu1
    have hpref : 0 ≤ τ ^ 3 * (1 - u) ^ 2 / (8 * u ^ 2) := by positivity
    have hdiff : splitObj (τ * (1 - u ^ 2) / (2 * u)) (τ * u) - τ ^ 3 * (1 - τ) ≤ 0 := by
      rw [splitObj_param_sub_quasiClique τ hu0.ne']
      exact mul_nonpos_of_nonneg_of_nonpos hpref hT
    rw [← hτ_sq, quasiCliqueProfile_sq hτ_pos.le]
    linarith
  · have hval : splitObj 0 τ = quasiCliqueProfile β := by
      rw [splitObj_zero_left, ← hτ_sq, quasiCliqueProfile_sq hτ_pos.le]
    rw [← hval]
    exact le_csSup (bddAbove_splitObj_image β) ⟨((0 : ℝ), τ), h0_mem, rfl⟩

/-- Combined low-density comparison between the split-graph profile $s(\beta)$ and the
quasi-clique profile $c(\beta)$ across $\beta_* = t_*^2$: strict inequality $c(\beta) < s(\beta)$
holds on $(0, \beta_*)$ and equality $s(\beta) = c(\beta)$ holds on $[\beta_*, 1/4]$. -/
theorem split_quasiclique_comparison :
    (∀ β ∈ Set.Ioo 0 betaStar, quasiCliqueProfile β < splitProfile β) ∧
      (∀ β ∈ Set.Icc betaStar (1 / 4), splitProfile β = quasiCliqueProfile β) :=
  ⟨fun _ hβ ↦ splitProfile_gt_quasiCliqueProfile hβ.1 hβ.2,
    fun _ hβ ↦ splitProfile_eq_quasiCliqueProfile hβ.1 hβ.2⟩

/-- Piecewise representation of `splitProfile β` on $[0, 1/4]$ agreeing with the two-branch
low-density upper-profile formula across $\beta_*$. -/
theorem splitProfile_eq_ite_on_low {β : ℝ} (hβ : β ∈ Set.Icc 0 (1 / 4)) :
    splitProfile β = if β ≤ betaStar then splitProfile β else quasiCliqueProfile β := by
  split_ifs with h
  · rfl
  · exact splitProfile_eq_quasiCliqueProfile (le_of_not_ge h) hβ.2

end Papers.arxiv_2606_23351

end
