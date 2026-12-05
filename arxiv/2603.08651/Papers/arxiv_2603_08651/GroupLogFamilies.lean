module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrzej Cichocki, Piergiulio Tempesta,
   "Group Entropies and Mirror Duality: A Class of Flexible Mirror Descent Updates for Machine
   Learning", arXiv:2603.08651 (v2), https://arxiv.org/abs/2603.08651. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2603_08651.GroupLogSeries

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.LinearCombination

/-!
# Parametric Group Logarithm and Exponential Families

This module formalizes Subsection 2.4 of Andrzej Cichocki and Piergiulio Tempesta,
*Group Entropies and Mirror Duality: A Class of Flexible Mirror Descent Updates for Machine
Learning* (`arXiv:2603.08651v2`), under standard Lean axioms:

1. Analytic and algebraic properties of the Tsallis (`tsallisLog`, `tsallisExp`,
   `isGroupLogarithm_tsallisLog`), Kaniadakis (`kaniadakisGen`, `kaniadakisLog`, `kaniadakisExp`,
   `kaniadakisCompLaw`, `isGroupLogarithm_kaniadakisLog`) across $\kappa \in [-1, 1]$, and
   Euler–Abel (`eulerAbelGen`, `eulerLog`, `isGroupLogarithm_eulerLog_general`) families, including
   unified monotonicity and concavity (`strictMonoOn_eulerLog_general`,
   `strictConcaveOn_eulerLog_general`).
2. Tempesta's $\varphi$-admissible class (`IsTempestaAdmissible`, `tempestaPhiLog`): explicit
   non-vacuity witness $\varphi(x) = e^x$, generator Taylor expansion up to third order at
   $t = 0$ (`tempestaGen_taylor_coeffs`), unit slope at $1$, strict concavity on $[1, \infty)$
   (`strictConcaveOn_tempestaPhiLog`), and strict monotonicity on $[1, \infty)$
   (`strictMonoOn_tempestaPhiLog`).
3. Three-parameter Kaniadakis family (`kaniadakisThreeLog`): realization from `tempestaPhiLog`,
   strict monotonicity on $(0, \infty)$, strict concavity under $|r| + |\kappa| \le 1$, and a
   counterexample (`not_concaveOn_Ioi_kaniadakisThreeLog`) when $|r| + |\kappa| > 1$.

## Source correspondence

In `Cichocki_Tempesta_MD_Group_entropies_arXiv_v2_29_may_2026.tex` (`arXiv:2603.08651v2`):
- Subsection 2.4 (`\label{Abelexp}`, `\label{admis}`, `\label{ineq}`, `\label{eq:templog}`):
  Tsallis, Kaniadakis, Euler–Abel, Tempesta admissible, and three-parameter Kaniadakis theorems.
-/

public section

noncomputable section

open scoped BigOperators Topology
open Filter Finset Function InformationTheory ProbabilityTheory

namespace Papers.arxiv_2603_08651

/-! ### Internal Helpers -/

private lemma continuousOn_groupLog_Ioi {G : ℝ → ℝ} (hG : Continuous G) :
    ContinuousOn (groupLog G) (Set.Ioi 0) :=
  (hG.comp_continuousOn (Real.continuousOn_log.mono fun _ hx ↦ (Set.mem_Ioi.mp hx).ne')).congr
    fun x _ ↦ groupLog_def G x

private lemma strictMonoOn_of_hasDerivAt_pos {D : Set ℝ} (hD : Convex ℝ D)
    {f f' : ℝ → ℝ} (hf : ContinuousOn f D) (hf' : ∀ x ∈ interior D, HasDerivAt f (f' x) x)
    (hpos : ∀ x ∈ interior D, 0 < f' x) : StrictMonoOn f D :=
  strictMonoOn_of_deriv_pos hD hf fun x hx ↦ by rw [(hf' x hx).deriv]; exact hpos x hx

private lemma strictConcaveOn_of_hasDerivAt2_neg {D : Set ℝ} (hD : Convex ℝ D)
    {f f' f'' : ℝ → ℝ} (hf : ContinuousOn f D) (hf' : ∀ x ∈ interior D, HasDerivAt f (f' x) x)
    (hf'' : ∀ x ∈ interior D, HasDerivAt f' (f'' x) x) (hneg : ∀ x ∈ interior D, f'' x < 0) :
    StrictConcaveOn ℝ D f := by
  refine strictConcaveOn_of_deriv2_neg hD hf fun x hx ↦ ?_
  have heq : deriv f =ᶠ[𝓝 x] f' :=
    Filter.mem_of_superset (isOpen_interior.mem_nhds hx) fun y hy ↦ (hf' y hy).deriv
  rw [Function.iterate_succ_apply', Function.iterate_one,
    (Filter.EventuallyEq.hasDerivAt_iff heq |>.mpr (hf'' x hx)).deriv]
  exact hneg x hx

private lemma strictMonoOn_Ici_of_strictConcaveOn_bddBelow {c B : ℝ} {f : ℝ → ℝ}
    (hconc : StrictConcaveOn ℝ (Set.Ici c) f) (hbdd : ∀ z ∈ Set.Ici c, B ≤ f z) :
    StrictMonoOn f (Set.Ici c) := by
  intro x hx y hy hxy
  by_contra hle; push Not at hle
  have hy1 : y + 1 ∈ Set.Ici c := Set.mem_Ici.mpr (by linarith [Set.mem_Ici.mp hy])
  have hden0 : 0 < y - x + 1 := by linarith
  have ha0 : 0 < 1 / (y - x + 1) := div_pos zero_lt_one hden0
  have hb0 : 0 < (y - x) / (y - x + 1) := div_pos (sub_pos.mpr hxy) hden0
  have hab0 : 1 / (y - x + 1) + (y - x) / (y - x + 1) = 1 := by field_simp [hden0.ne']; ring
  have hc0 := hconc.2 hx hy1 (by linarith) ha0 hb0 hab0
  have hcomb0 : (1 / (y - x + 1)) • x + ((y - x) / (y - x + 1)) • (y + 1) = y := by
    simp only [smul_eq_mul]; field_simp [hden0.ne']; ring
  rw [hcomb0] at hc0; simp only [smul_eq_mul] at hc0
  have hstep : f (y + 1) < f y := by
    have hmul := mul_le_mul_of_nonneg_left hle ha0.le
    have hsum : 1 / (y - x + 1) * f y + (y - x) / (y - x + 1) * f y = f y := by
      linear_combination f y * hab0
    exact lt_of_mul_lt_mul_left (by linarith) hb0.le
  set δ := f y - f (y + 1)
  have hδ : 0 < δ := sub_pos.mpr hstep
  set M := max 2 ((f y - B) / δ + 2)
  have hM2 : 2 ≤ M := le_max_left _ _
  have hM0 : 0 < M := lt_of_lt_of_le zero_lt_two hM2
  have hM_gt : (f y - B) / δ < M := by linarith [le_max_right 2 ((f y - B) / δ + 2)]
  have hyM : y + M ∈ Set.Ici c := Set.mem_Ici.mpr (by linarith [Set.mem_Ici.mp hy])
  have ha1 : 0 < (M - 1) / M := div_pos (by linarith) hM0
  have hb1 : 0 < 1 / M := div_pos zero_lt_one hM0
  have hab1 : (M - 1) / M + 1 / M = 1 := by field_simp [hM0.ne']; ring
  have hc1 := hconc.2 hy hyM (by linarith : y ≠ y + M) ha1 hb1 hab1
  have hcomb1 : ((M - 1) / M) • y + (1 / M) • (y + M) = y + 1 := by
    simp only [smul_eq_mul]; field_simp [hM0.ne']; ring
  rw [hcomb1] at hc1; simp only [smul_eq_mul] at hc1
  have hmul1 := mul_lt_mul_of_pos_left hc1 hM0
  rw [show M * ((M - 1) / M * f y + 1 / M * f (y + M)) = (M - 1) * f y + f (y + M) by
    field_simp [hM0.ne'], show f (y + 1) = f y - δ by simp [δ]] at hmul1
  linarith [(div_lt_iff₀ hδ).mp hM_gt, hbdd (y + M) hyM]

/-! ### 1. Tsallis, Kaniadakis, and Euler–Abel Families -/

/-- For $x > 0$, `tsallisLog q x` coincides with `groupLog (tsallisGen q) x`. -/
theorem tsallisLog_eq_groupLog (q : ℝ) {x : ℝ} (hx : 0 < x) :
    tsallisLog q x = groupLog (tsallisGen q) x := by
  by_cases hq : q = 1
  · subst hq; simp [groupLog_def]
  · rw [tsallisLog_of_ne_one hq, groupLog_def, tsallisGen_of_ne_one hq, Real.rpow_def_of_pos hx,
      mul_comm]

@[simp, grind =]
lemma tsallisLog_one_right (q : ℝ) : tsallisLog q 1 = 0 := by
  by_cases hq : q = 1 <;> simp [tsallisLog_def, hq]

/-- Left inverse relation $\exp_q(\log_q(x)) = x$ for $x > 0$. -/
theorem tsallisExp_tsallisLog {q x : ℝ} (hx : 0 < x) :
    tsallisExp q (tsallisLog q x) = x := by
  by_cases hq : q = 1
  · subst hq; simp [Real.exp_log hx]
  · have hq1 : 1 - q ≠ 0 := sub_ne_zero.mpr (Ne.symm hq)
    have hbase : 1 + (1 - q) * ((x ^ (1 - q) - 1) / (1 - q)) = x ^ (1 - q) := by
      field_simp [hq1]; ring
    rw [tsallisLog_of_ne_one hq, tsallisExp_of_ne_one hq, hbase,
      max_eq_right (Real.rpow_pos_of_pos hx (1 - q)).le, ← Real.rpow_mul hx.le,
      mul_inv_cancel₀ hq1, Real.rpow_one]

/-- Right inverse relation $\log_q(\exp_q(y)) = y$ whenever $1 + (1 - q) y > 0$. -/
theorem tsallisLog_tsallisExp {q y : ℝ} (hy : 0 < 1 + (1 - q) * y) :
    tsallisLog q (tsallisExp q y) = y := by
  by_cases hq : q = 1
  · subst hq; simp
  · have hq1 : 1 - q ≠ 0 := sub_ne_zero.mpr (Ne.symm hq)
    rw [tsallisExp_of_ne_one hq, tsallisLog_of_ne_one hq, max_eq_right hy.le,
      ← Real.rpow_mul hy.le, inv_mul_cancel₀ hq1, Real.rpow_one]
    field_simp [hq1]; ring

/-- Nonadditive functional equation for `tsallisLog` on $(0, \infty)$. -/
theorem tsallisLog_mul (q : ℝ) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    tsallisLog q (x * y) = tsallisLog q x + tsallisLog q y +
      (1 - q) * tsallisLog q x * tsallisLog q y := by
  by_cases hq : q = 1
  · subst hq; simp [Real.log_mul hx.ne' hy.ne']
  · have hq1 : 1 - q ≠ 0 := sub_ne_zero.mpr (Ne.symm hq)
    rw [tsallisLog_of_ne_one hq, tsallisLog_of_ne_one hq, tsallisLog_of_ne_one hq,
      Real.mul_rpow hx.le hy.le]
    field_simp [hq1]; ring

/-- `tsallisLog q` is continuous on $(0, \infty)$ for every $q \in \mathbb{R}$. -/
theorem continuousOn_tsallisLog (q : ℝ) : ContinuousOn (tsallisLog q) (Set.Ioi 0) := by
  by_cases hq : q = 1
  · subst hq
    rw [show tsallisLog 1 = Real.log from funext tsallisLog_one]
    exact Real.continuousOn_log.mono fun _ hx ↦ (Set.mem_Ioi.mp hx).ne'
  · rw [funext (tsallisLog_of_ne_one hq)]
    exact ((ContinuousOn.rpow_const continuousOn_id
      fun _ hx ↦ Or.inl (Set.mem_Ioi.mp hx).ne').sub continuousOn_const).div_const (1 - q)

private lemma hasDerivAt_tsallisLog_of_ne_one {q x : ℝ} (hq : q ≠ 1) (hx : 0 < x) :
    HasDerivAt (tsallisLog q) (x ^ (-q)) x := by
  have hne : 1 - q ≠ 0 := sub_ne_zero.mpr hq.symm
  rw [funext (tsallisLog_of_ne_one hq)]
  refine (((Real.hasDerivAt_rpow_const (p := 1 - q) (Or.inl hx.ne')).sub_const 1).div_const
    (1 - q)).congr_deriv ?_
  rw [show 1 - q - 1 = -q by ring, mul_div_cancel_left₀ _ hne]

/-- `tsallisLog q` is strictly increasing on $(0, \infty)$ for every $q \in \mathbb{R}$. -/
theorem strictMonoOn_tsallisLog (q : ℝ) : StrictMonoOn (tsallisLog q) (Set.Ioi 0) := by
  by_cases hq : q = 1
  · subst hq
    rw [show tsallisLog 1 = Real.log from funext tsallisLog_one]
    exact Real.strictMonoOn_log
  · exact strictMonoOn_of_hasDerivAt_pos (convex_Ioi 0) (continuousOn_tsallisLog q)
      (fun x hx ↦ hasDerivAt_tsallisLog_of_ne_one hq (by simpa using hx))
      (fun x hx ↦ Real.rpow_pos_of_pos (by simpa using hx) (-q))

/-- `tsallisLog q` is strictly concave on $(0, \infty)$ for every $q > 0$. -/
theorem strictConcaveOn_tsallisLog {q : ℝ} (hq : 0 < q) :
    StrictConcaveOn ℝ (Set.Ioi 0) (tsallisLog q) := by
  by_cases hq1 : q = 1
  · subst hq1
    rw [show tsallisLog 1 = Real.log from funext tsallisLog_one]
    exact strictConcaveOn_log_Ioi
  · refine strictConcaveOn_of_hasDerivAt2_neg (convex_Ioi 0) (continuousOn_tsallisLog q)
      (fun x hx ↦ hasDerivAt_tsallisLog_of_ne_one hq1 (by simpa using hx))
      (f'' := fun x ↦ -q * x ^ (-q - 1))
      (fun x hx ↦ by
        rw [interior_Ioi] at hx
        simpa using Real.hasDerivAt_rpow_const (p := -q) (Or.inl hx.ne'))
      (fun x hx ↦ by
        rw [interior_Ioi] at hx
        exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr hq) (Real.rpow_pos_of_pos hx _))

/-- For every $q > 0$, `tsallisLog q` is a group logarithm on $(0, \infty)$ for the nonadditive
composition law $\Phi_q(u, v) = u + v + (1 - q) u v$. -/
theorem isGroupLogarithm_tsallisLog {q : ℝ} (hq : 0 < q) :
    IsGroupLogarithm (fun u v ↦ u + v + (1 - q) * u * v) (tsallisLog q) :=
  isGroupLogarithm_iff.mpr
    ⟨continuousOn_tsallisLog q, strictConcaveOn_tsallisLog hq, strictMonoOn_tsallisLog q,
      fun _ hx _ hy ↦ tsallisLog_mul q hx hy⟩

/-- `tsallisExp q` is strictly convex on $\{y \mid 0 < 1 + (1 - q) y\}$ for every $q > 0$
(including both $q \neq 1$ and $q = 1$). -/
theorem strictConvexOn_tsallisExp {q : ℝ} (hq : 0 < q) :
    StrictConvexOn ℝ {y : ℝ | 0 < 1 + (1 - q) * y} (tsallisExp q) := by
  have ht : Convex ℝ {y : ℝ | 0 < 1 + (1 - q) * y} := by
    intro u hu v hv a b ha hb hab
    change 0 < 1 + (1 - q) * u at hu; change 0 < 1 + (1 - q) * v at hv
    change 0 < 1 + (1 - q) * (a • u + b • v); simp only [smul_eq_mul]
    rw [show 1 + (1 - q) * (a * u + b * v) = a * (1 + (1 - q) * u) + b * (1 + (1 - q) * v) by
      linear_combination (1 : ℝ) * hab.symm]
    rcases eq_or_lt_of_le ha with rfl | hapos
    · have hb1 : b = 1 := by linarith
      rw [hb1]; simpa using hv
    · exact add_pos_of_pos_of_nonneg (mul_pos hapos hu) (mul_nonneg hb hv.le)
  refine strictConvexOn_of_strictConcaveOn_inv (strictMonoOn_tsallisLog q)
    (strictConcaveOn_tsallisLog hq) ht (fun y hy ↦ ?_) (fun y hy ↦ tsallisLog_tsallisExp hy)
  change 0 < 1 + (1 - q) * y at hy
  by_cases hq1 : q = 1
  · subst hq1
    rw [show tsallisExp 1 = Real.exp from funext tsallisExp_one]
    exact Real.exp_pos y
  · rw [Set.mem_Ioi, tsallisExp_of_ne_one hq1, max_eq_right hy.le]
    exact Real.rpow_pos_of_pos hy _

/-- At $q = 1$, `tsallisExp 1` is strictly convex on all of $\mathbb{R}$. -/
theorem strictConvexOn_tsallisExp_one : StrictConvexOn ℝ Set.univ (tsallisExp 1) := by
  simpa using strictConvexOn_tsallisExp zero_lt_one

/-- For $\alpha > 0$ ($\alpha \neq 1$) and any $q \in \mathbb{R}$, the Tsallis-generated
$Z$-entropy `zEntropy (groupLog (tsallisGen q)) α` is a group entropy. -/
theorem isGroupEntropy_zEntropy_tsallisGen (q : ℝ) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≠ 1) :
    IsGroupEntropy (zEntropy (groupLog (tsallisGen q)) α)
      (fun u v ↦ u + v + (1 - q) * (1 - α) * u * v) := by
  have hcontG : Continuous (tsallisGen q) := by
    by_cases hq : q = 1
    · subst hq; rw [show tsallisGen 1 = id from funext tsallisGen_one]; exact continuous_id
    · rw [funext (tsallisGen_of_ne_one hq)]
      exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).sub
        continuous_const).div_const (1 - q)
  refine isGroupEntropy_zEntropy_of_mul_eq (Φ := fun u v ↦ u + v + (1 - q) * u * v) hα0 hα1
    { comm := fun x y ↦ by ring, zero_right := fun x ↦ by ring, assoc := fun x y z ↦ by ring }
    (continuousOn_groupLog_Ioi hcontG)
    ((strictMonoOn_tsallisLog q).congr fun x hx ↦ tsallisLog_eq_groupLog q hx)
    (groupLog_one (by by_cases hq : q = 1 <;> simp [tsallisGen_def, hq]))
    (fun x y hx hy ↦ ?_) (fun u v ↦ ?_)
  · rw [← tsallisLog_eq_groupLog q (mul_pos hx hy), ← tsallisLog_eq_groupLog q hx,
      ← tsallisLog_eq_groupLog q hy, tsallisLog_mul q hx hy]
  · have h1α : 1 - α ≠ 0 := sub_ne_zero.mpr hα1.symm
    field_simp [h1α]

/-- Hyperbolic representation $G_\kappa(t) = \sinh(\kappa t) / \kappa$ for $\kappa \neq 0$. -/
theorem kaniadakisGen_eq_sinh {κ : ℝ} (hκ : κ ≠ 0) (t : ℝ) :
    kaniadakisGen κ t = Real.sinh (κ * t) / κ := by
  rw [kaniadakisGen_of_ne_zero hκ, Real.sinh_eq]; field_simp [hκ]

@[simp, grind =]
lemma kaniadakisGen_zero_right (κ : ℝ) : kaniadakisGen κ 0 = 0 := by
  by_cases hκ : κ = 0 <;> simp [kaniadakisGen_def, hκ]

/-- `kaniadakisInvGen κ` is a left inverse to `kaniadakisGen κ` on $\mathbb{R}$. -/
theorem kaniadakisInvGen_kaniadakisGen (κ : ℝ) :
    LeftInverse (kaniadakisInvGen κ) (kaniadakisGen κ) := fun t ↦ by
  by_cases hκ : κ = 0
  · subst hκ; simp
  · rw [kaniadakisGen_eq_sinh hκ, kaniadakisInvGen_of_ne_zero hκ, mul_div_cancel₀ _ hκ,
      Real.arsinh_sinh, mul_div_cancel_left₀ _ hκ]

/-- `kaniadakisInvGen κ` is a right inverse to `kaniadakisGen κ` on $\mathbb{R}$. -/
theorem kaniadakisGen_kaniadakisInvGen (κ : ℝ) :
    RightInverse (kaniadakisInvGen κ) (kaniadakisGen κ) := fun y ↦ by
  by_cases hκ : κ = 0
  · subst hκ; simp
  · rw [kaniadakisInvGen_of_ne_zero hκ, kaniadakisGen_eq_sinh hκ, mul_div_cancel₀ _ hκ,
      Real.sinh_arsinh, mul_div_cancel_left₀ _ hκ]

/-- For $x > 0$, `kaniadakisLog κ x` equals `groupLog (kaniadakisGen κ) x`. -/
theorem kaniadakisLog_eq_groupLog (κ : ℝ) {x : ℝ} (hx : 0 < x) :
    kaniadakisLog κ x = groupLog (kaniadakisGen κ) x := by
  by_cases hκ : κ = 0
  · subst hκ; simp [groupLog_def]
  · rw [kaniadakisLog_of_ne_zero hκ, groupLog_def, kaniadakisGen_of_ne_zero hκ,
      Real.rpow_def_of_pos hx, Real.rpow_def_of_pos hx]
    ring_nf

/-- `kaniadakisExp κ` equals `groupExp (kaniadakisInvGen κ)` on all of $\mathbb{R}$. -/
theorem kaniadakisExp_eq_groupExp (κ y : ℝ) :
    kaniadakisExp κ y = groupExp (kaniadakisInvGen κ) y := by
  by_cases hκ : κ = 0
  · subst hκ; simp [groupExp_def]
  · have hpos : 0 < Real.sqrt (1 + κ ^ 2 * y ^ 2) + κ * y := by
      have hexp := Real.exp_arsinh (κ * y)
      rw [show (κ * y) ^ 2 = κ ^ 2 * y ^ 2 by ring] at hexp
      linarith [Real.exp_pos (Real.arsinh (κ * y))]
    rw [kaniadakisExp_of_ne_zero hκ, groupExp_def, kaniadakisInvGen_of_ne_zero hκ,
      Real.rpow_def_of_pos hpos, div_eq_mul_inv]
    congr 2
    rw [← Real.exp_eq_exp, Real.exp_log hpos, Real.exp_arsinh]
    ring_nf

private lemma continuous_kaniadakisGen (κ : ℝ) : Continuous (kaniadakisGen κ) := by
  by_cases hκ : κ = 0
  · subst hκ; rw [show kaniadakisGen 0 = id from funext kaniadakisGen_zero]; exact continuous_id
  · rw [funext (kaniadakisGen_eq_sinh hκ)]
    exact (Real.continuous_sinh.comp (continuous_const.mul continuous_id)).div_const κ

/-- `kaniadakisGen κ` is strictly increasing on $\mathbb{R}$ for every $\kappa \in \mathbb{R}$. -/
theorem strictMono_kaniadakisGen (κ : ℝ) : StrictMono (kaniadakisGen κ) := by
  by_cases hκ : κ = 0
  · subst hκ; rw [show kaniadakisGen 0 = id from funext kaniadakisGen_zero]; exact strictMono_id
  · rw [← strictMonoOn_univ]
    refine strictMonoOn_of_hasDerivAt_pos convex_univ (continuous_kaniadakisGen κ).continuousOn
      (f' := fun t ↦ Real.cosh (κ * t)) (fun t _ ↦ ?_) (fun t _ ↦ Real.cosh_pos (κ * t))
    have hmul : HasDerivAt (fun s ↦ κ * s) κ t := by simpa using (hasDerivAt_id' t).const_mul κ
    rw [funext (kaniadakisGen_eq_sinh hκ)]
    exact (hmul.sinh.div_const κ).congr_deriv (by field_simp [hκ])

/-- `kaniadakisLog κ` is strictly increasing on $(0, \infty)$ for every
$\kappa \in \mathbb{R}$. -/
theorem strictMonoOn_kaniadakisLog (κ : ℝ) : StrictMonoOn (kaniadakisLog κ) (Set.Ioi 0) :=
  (strictMonoOn_groupLog (strictMono_kaniadakisGen κ)).congr fun _ hx ↦
    (kaniadakisLog_eq_groupLog κ hx).symm

/-- `kaniadakisLog κ` is strictly concave on $(0, \infty)$ for all $\kappa \in [-1, 1]$. -/
theorem strictConcaveOn_kaniadakisLog {κ : ℝ} (hκ : κ ∈ Set.Icc (-1) 1) :
    StrictConcaveOn ℝ (Set.Ioi 0) (kaniadakisLog κ) := by
  by_cases hκ0 : κ = 0
  · subst hκ0
    rw [show kaniadakisLog 0 = Real.log from funext kaniadakisLog_zero]
    exact strictConcaveOn_log_Ioi
  · have hcont : ContinuousOn (kaniadakisLog κ) (Set.Ioi 0) :=
      (continuousOn_groupLog_Ioi (continuous_kaniadakisGen κ)).congr
        fun _ hx ↦ kaniadakisLog_eq_groupLog κ hx
    refine strictConcaveOn_of_hasDerivAt2_neg (convex_Ioi 0) hcont
      (f' := fun x ↦ (x ^ (κ - 1) + x ^ (-κ - 1)) / 2)
      (f'' := fun x ↦ ((κ - 1) * x ^ (κ - 2) + (-κ - 1) * x ^ (-κ - 2)) / 2)
      (fun x hx ↦ ?_) (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    · rw [interior_Ioi] at hx; rw [funext (kaniadakisLog_of_ne_zero hκ0)]
      exact (((Real.hasDerivAt_rpow_const (p := κ) (Or.inl hx.ne')).fun_sub
        (Real.hasDerivAt_rpow_const (p := -κ) (Or.inl hx.ne'))).div_const (2 * κ)).congr_deriv
        (by field_simp [hκ0]; ring)
    · rw [interior_Ioi] at hx
      have h1 := Real.hasDerivAt_rpow_const (x := x) (p := κ - 1) (Or.inl hx.ne')
      have h2 := Real.hasDerivAt_rpow_const (x := x) (p := -κ - 1) (Or.inl hx.ne')
      exact ((h1.fun_add h2).div_const 2).congr_deriv
        (by rw [show κ - 1 - 1 = κ - 2 by ring, show -κ - 1 - 1 = -κ - 2 by ring])
    · rw [interior_Ioi] at hx
      rcases lt_or_eq_of_le hκ.2 with hlt | rfl
      · have ht1 : (κ - 1) * x ^ (κ - 2) < 0 :=
          mul_neg_of_neg_of_pos (by linarith) (Real.rpow_pos_of_pos hx _)
        have ht2 : (-κ - 1) * x ^ (-κ - 2) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (by linarith [hκ.1]) (Real.rpow_pos_of_pos hx _).le
        linarith
      · rw [sub_self, zero_mul, zero_add]
        exact div_neg_of_neg_of_pos
          (mul_neg_of_neg_of_pos (by norm_num) (Real.rpow_pos_of_pos hx _)) zero_lt_two

/-- `kaniadakisExp κ` is strictly convex on $\mathbb{R}$ for all $\kappa \in [-1, 1]$. -/
theorem strictConvexOn_kaniadakisExp {κ : ℝ} (hκ : κ ∈ Set.Icc (-1) 1) :
    StrictConvexOn ℝ Set.univ (kaniadakisExp κ) := by
  have hconc : StrictConcaveOn ℝ (Set.Ioi 0) (groupLog (kaniadakisGen κ)) :=
    (strictConcaveOn_kaniadakisLog hκ).congr fun _ hx ↦ kaniadakisLog_eq_groupLog κ hx
  have hconv := strictConvexOn_groupExp (strictMonoOn_groupLog (strictMono_kaniadakisGen κ)) hconc
    convex_univ fun y _ ↦ groupLog_groupExp (kaniadakisGen_kaniadakisInvGen κ y)
  exact hconv.congr fun y _ ↦ (kaniadakisExp_eq_groupExp κ y).symm

/-- Lazard representation $G_\kappa(G_\kappa^{-1}(u) + G_\kappa^{-1}(v)) = \Phi_\kappa(u, v)$ of
the Kaniadakis composition law. -/
theorem kaniadakisGen_add_kaniadakisInvGen (κ u v : ℝ) :
    kaniadakisGen κ (kaniadakisInvGen κ u + kaniadakisInvGen κ v) = kaniadakisCompLaw κ u v := by
  by_cases hκ : κ = 0
  · subst hκ; simp [kaniadakisCompLaw_def]
  · rw [kaniadakisGen_eq_sinh hκ, kaniadakisInvGen_of_ne_zero hκ, kaniadakisInvGen_of_ne_zero hκ,
      kaniadakisCompLaw_def]
    rw [show κ * (Real.arsinh (κ * u) / κ + Real.arsinh (κ * v) / κ) =
      Real.arsinh (κ * u) + Real.arsinh (κ * v) by field_simp [hκ],
      Real.sinh_add, Real.sinh_arsinh, Real.sinh_arsinh, Real.cosh_arsinh, Real.cosh_arsinh,
      show (κ * u) ^ 2 = κ ^ 2 * u ^ 2 by ring, show (κ * v) ^ 2 = κ ^ 2 * v ^ 2 by ring]
    field_simp [hκ]

/-- `kaniadakisCompLaw κ` is a group composition law for every $\kappa \in \mathbb{R}$. -/
theorem isGroupCompositionLaw_kaniadakisCompLaw (κ : ℝ) :
    IsGroupCompositionLaw (kaniadakisCompLaw κ) := by
  convert isGroupCompositionLaw_of_bijective (kaniadakisInvGen_kaniadakisGen κ)
    (kaniadakisGen_kaniadakisInvGen κ) (kaniadakisGen_zero_right κ) using 1
  ext u v; exact (kaniadakisGen_add_kaniadakisInvGen κ u v).symm

/-- Multiplicative composition law $\log_\kappa(x y) = \Phi_\kappa(\log_\kappa x, \log_\kappa y)$
for $x, y > 0$. -/
theorem kaniadakisLog_mul (κ : ℝ) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    kaniadakisLog κ (x * y) = kaniadakisCompLaw κ (kaniadakisLog κ x) (kaniadakisLog κ y) := by
  rw [kaniadakisLog_eq_groupLog κ (mul_pos hx hy), kaniadakisLog_eq_groupLog κ hx,
    kaniadakisLog_eq_groupLog κ hy, groupLog_mul (kaniadakisInvGen_kaniadakisGen κ) hx hy,
    kaniadakisGen_add_kaniadakisInvGen]

/-- For every $\kappa \in [-1, 1]$, `kaniadakisLog κ` is a group logarithm on $(0, \infty)$ for
`kaniadakisCompLaw κ`. -/
theorem isGroupLogarithm_kaniadakisLog {κ : ℝ} (hκ : κ ∈ Set.Icc (-1) 1) :
    IsGroupLogarithm (kaniadakisCompLaw κ) (kaniadakisLog κ) :=
  isGroupLogarithm_iff.mpr
    ⟨(continuousOn_groupLog_Ioi (continuous_kaniadakisGen κ)).congr
        fun _ hx ↦ kaniadakisLog_eq_groupLog κ hx,
      strictConcaveOn_kaniadakisLog hκ, strictMonoOn_kaniadakisLog κ,
      fun _ hx _ hy ↦ kaniadakisLog_mul κ hx hy⟩

/-- For $\alpha > 0$ ($\alpha \neq 1$) and any $\kappa \in \mathbb{R}$ (in particular
$\kappa \in [-1, 1]$), the Kaniadakis $Z$-entropy `zEntropy (groupLog (kaniadakisGen κ)) α` is a
group entropy. -/
theorem isGroupEntropy_zEntropy_kaniadakisGen (κ : ℝ) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≠ 1) :
    IsGroupEntropy (zEntropy (groupLog (kaniadakisGen κ)) α)
      (fun u v ↦ (1 - α)⁻¹ *
        kaniadakisGen κ (kaniadakisInvGen κ ((1 - α) * u) + kaniadakisInvGen κ ((1 - α) * v))) :=
  isGroupEntropy_zEntropy hα0 hα1
    (isGroupCompositionLaw_of_bijective (kaniadakisInvGen_kaniadakisGen κ)
      (kaniadakisGen_kaniadakisInvGen κ) (kaniadakisGen_zero_right κ))
    (continuousOn_groupLog_Ioi (continuous_kaniadakisGen κ))
    (strictMonoOn_groupLog (strictMono_kaniadakisGen κ))
    (groupLog_one (kaniadakisGen_zero_right κ))
    fun _ _ hx hy ↦ groupLog_mul (kaniadakisInvGen_kaniadakisGen κ) hx hy

/-- Concavity of the Kaniadakis $Z$-entropy on nonnegative vectors with a positive coordinate for
all $\kappa \in [-1, 1]$ and $0 < \alpha < 1$. -/
theorem concaveOn_zEntropy_kaniadakisGen {ι : Type*} [Fintype ι] {κ α : ℝ}
    (hκ : κ ∈ Set.Icc (-1) 1) (hα0 : 0 < α) (hα1 : α < 1) :
    ConcaveOn ℝ {p : ι → ℝ | (∀ i, 0 ≤ p i) ∧ ∃ i, 0 < p i}
      (zEntropy (groupLog (kaniadakisGen κ)) α) :=
  concaveOn_zEntropy hα0 hα1 (strictMonoOn_groupLog (strictMono_kaniadakisGen κ))
    (((strictConcaveOn_kaniadakisLog hκ).congr fun _ hx ↦
      kaniadakisLog_eq_groupLog κ hx).concaveOn)

/-- Hyperbolic identity $G_{a,b}(t) = \frac{e^{\frac{a+b}{2} t}}{\sqrt{(a-b)^2/4}}
\sinh(\sqrt{(a-b)^2/4}\,t)$ for the Euler–Abel generator when $a \neq b$. -/
theorem eulerAbelGen_eq_exp_mul_sinh {a b : ℝ} (hab : a ≠ b) (t : ℝ) :
    eulerAbelGen a b t =
      Real.exp (((a + b) / 2) * t) / Real.sqrt ((a - b) ^ 2 / 4) *
        Real.sinh (Real.sqrt ((a - b) ^ 2 / 4) * t) := by
  have hsub : a - b ≠ 0 := sub_ne_zero.mpr hab
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsqrt : Real.sqrt ((a - b) ^ 2 / 4) = |a - b| / 2 := by
    rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq_eq_abs, hsqrt4]
  rw [eulerAbelGen_def, hsqrt, Real.sinh_eq]
  rcases lt_or_gt_of_ne hsub with hneg | hpos
  · rw [abs_of_neg hneg]
    have hmul : Real.exp (((a + b) / 2) * t) *
        (Real.exp (-(a - b) / 2 * t) - Real.exp (-(-(a - b) / 2 * t))) =
        Real.exp (b * t) - Real.exp (a * t) := by
      rw [mul_sub, ← Real.exp_add, ← Real.exp_add,
        show ((a + b) / 2) * t + (-(a - b) / 2 * t) = b * t by ring,
        show ((a + b) / 2) * t + -(-(a - b) / 2 * t) = a * t by ring]
    have hexp_norm : Real.exp ((a + b) / 2 * t) / (-(a - b) / 2) *
        ((Real.exp (-(a - b) / 2 * t) - Real.exp (-(-(a - b) / 2 * t))) / 2) =
        Real.exp (((a + b) / 2) * t) *
          (Real.exp (-(a - b) / 2 * t) - Real.exp (-(-(a - b) / 2 * t))) / (-(a - b)) := by
      field_simp [hsub]
    rw [hexp_norm, hmul]; field_simp [hsub]; ring
  · rw [abs_of_pos hpos]
    have hmul : Real.exp (((a + b) / 2) * t) *
        (Real.exp ((a - b) / 2 * t) - Real.exp (-((a - b) / 2 * t))) =
        Real.exp (a * t) - Real.exp (b * t) := by
      rw [mul_sub, ← Real.exp_add, ← Real.exp_add,
        show ((a + b) / 2) * t + ((a - b) / 2 * t) = a * t by ring,
        show ((a + b) / 2) * t + -((a - b) / 2 * t) = b * t by ring]
    have hexp_norm : Real.exp ((a + b) / 2 * t) / ((a - b) / 2) *
        ((Real.exp ((a - b) / 2 * t) - Real.exp (-((a - b) / 2 * t))) / 2) =
        Real.exp (((a + b) / 2) * t) *
          (Real.exp ((a - b) / 2 * t) - Real.exp (-((a - b) / 2 * t))) / (a - b) := by
      field_simp [hsub]
    rw [hexp_norm, hmul]

/-- For $x > 0$, `eulerLog a b x` equals `groupLog (eulerAbelGen a b) x`. -/
theorem eulerLog_eq_groupLog (a b : ℝ) {x : ℝ} (hx : 0 < x) :
    eulerLog a b x = groupLog (eulerAbelGen a b) x := by
  rw [eulerLog_def, groupLog_def, eulerAbelGen_def, Real.rpow_def_of_pos hx,
    Real.rpow_def_of_pos hx, mul_comm (Real.log x) a, mul_comm (Real.log x) b]

/-- Parameter symmetry `eulerLog a b x = eulerLog b a x`. -/
theorem eulerLog_comm (a b x : ℝ) : eulerLog a b x = eulerLog b a x := by
  rw [eulerLog_def, eulerLog_def, ← neg_div_neg_eq]; ring_nf

private lemma continuousOn_eulerLog (a b : ℝ) : ContinuousOn (eulerLog a b) (Set.Ioi 0) := by
  have hcontG : Continuous (eulerAbelGen a b) := by
    rw [funext (eulerAbelGen_def a b)]
    exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).sub
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))).div_const (a - b)
  exact (continuousOn_groupLog_Ioi (G := eulerAbelGen a b) hcontG).congr
    fun _ hx ↦ eulerLog_eq_groupLog a b hx

private lemma hasDerivAt_eulerLog (a b : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (eulerLog a b) ((a * x ^ (a - 1) - b * x ^ (b - 1)) / (a - b)) x := by
  rw [funext (eulerLog_def a b)]
  exact ((Real.hasDerivAt_rpow_const (p := a) (Or.inl hx.ne')).fun_sub
    (Real.hasDerivAt_rpow_const (p := b) (Or.inl hx.ne'))).div_const (a - b)

/-- Unified strict monotonicity of `eulerLog a b` on $(0, \infty)$ for $b \le 0 \le a$ with
$b < a$ (simultaneously covering Tsallis, Kaniadakis, and Borges–Roditi regimes). -/
theorem strictMonoOn_eulerLog_general {a b : ℝ} (hb : b ≤ 0) (ha : 0 ≤ a) (hba : b < a) :
    StrictMonoOn (eulerLog a b) (Set.Ioi 0) := by
  refine strictMonoOn_of_hasDerivAt_pos (convex_Ioi 0) (continuousOn_eulerLog a b)
    (fun x hx ↦ hasDerivAt_eulerLog a b (by simpa using hx)) fun x hx ↦ ?_
  rw [interior_Ioi] at hx
  rcases eq_or_lt_of_le ha with rfl | hapos
  · have h2 : 0 < -b * x ^ (b - 1) := mul_pos (neg_pos.mpr hba) (Real.rpow_pos_of_pos hx _)
    exact div_pos (by linarith) (by linarith)
  · have h1 : 0 < a * x ^ (a - 1) := mul_pos hapos (Real.rpow_pos_of_pos hx _)
    have h2 : 0 ≤ -b * x ^ (b - 1) :=
      mul_nonneg (neg_nonneg.mpr hb) (Real.rpow_pos_of_pos hx _).le
    exact div_pos (by linarith) (by linarith)

/-- Unified strict concavity of `eulerLog a b` on $(0, \infty)$ for $b \le 0$, $0 \le a \le 1$,
$b < a$, and $(a, b) \neq (1, 0)$ (simultaneously covering Tsallis $b = 0, 0 < a < 1$, Kaniadakis
$b = -a$, and Borges–Roditi $b < 0 < a \le 1$). -/
theorem strictConcaveOn_eulerLog_general {a b : ℝ} (hb : b ≤ 0) (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hba : b < a) (hne : (a, b) ≠ (1, 0)) :
    StrictConcaveOn ℝ (Set.Ioi 0) (eulerLog a b) := by
  refine strictConcaveOn_of_hasDerivAt2_neg (convex_Ioi 0) (continuousOn_eulerLog a b)
    (fun x hx ↦ hasDerivAt_eulerLog a b (by simpa using hx))
    (f'' := fun x ↦ (a * (a - 1) * x ^ (a - 2) - b * (b - 1) * x ^ (b - 2)) / (a - b))
    (fun x hx ↦ ?_) (fun x hx ↦ ?_)
  · rw [interior_Ioi] at hx
    have d1 := (Real.hasDerivAt_rpow_const (x := x) (p := a - 1) (Or.inl hx.ne')).const_mul a
    have d2 := (Real.hasDerivAt_rpow_const (x := x) (p := b - 1) (Or.inl hx.ne')).const_mul b
    exact ((d1.fun_sub d2).div_const (a - b)).congr_deriv
      (by rw [show a - 1 - 1 = a - 2 by ring, show b - 1 - 1 = b - 2 by ring]; ring)
  · rw [interior_Ioi] at hx
    rcases lt_or_eq_of_le hb with hblt | rfl
    · have ht1 : a * (a - 1) * x ^ (a - 2) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos ha0 (by linarith))
          (Real.rpow_pos_of_pos hx _).le
      have ht2 : 0 < b * (b - 1) * x ^ (b - 2) :=
        mul_pos (mul_pos_of_neg_of_neg hblt (by linarith)) (Real.rpow_pos_of_pos hx _)
      exact div_neg_of_neg_of_pos (by linarith) (by linarith)
    · have halt : a < 1 := lt_of_le_of_ne ha1 fun ha_eq ↦ hne (Prod.ext ha_eq rfl)
      have ht1 : a * (a - 1) * x ^ (a - 2) < 0 :=
        mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hba (by linarith))
          (Real.rpow_pos_of_pos hx _)
      exact div_neg_of_neg_of_pos (by simpa using ht1) (by linarith)

/-- `eulerLog a b` is strictly increasing on $(0, \infty)$ when $0 < a$ and $b < 0$. -/
theorem strictMonoOn_eulerLog {a b : ℝ} (ha0 : 0 < a) (hb : b < 0) :
    StrictMonoOn (eulerLog a b) (Set.Ioi 0) :=
  strictMonoOn_eulerLog_general hb.le ha0.le (hb.trans ha0)

/-- `eulerLog a b` is strictly concave on $(0, \infty)$ when $0 < a \le 1$ and $b < 0$. -/
theorem strictConcaveOn_eulerLog {a b : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) (hb : b < 0) :
    StrictConcaveOn ℝ (Set.Ioi 0) (eulerLog a b) :=
  strictConcaveOn_eulerLog_general hb.le ha0.le ha1 (hb.trans ha0)
    fun h ↦ hb.ne (congr_arg Prod.snd h)

/-- Symmetric parameter regime for `eulerLog`: strict monotonicity and strict concavity when
$0 < b \le 1$ and $a < 0$. -/
theorem strictConcaveOn_eulerLog_symm {a b : ℝ} (hb0 : 0 < b) (hb1 : b ≤ 1) (ha : a < 0) :
    StrictMonoOn (eulerLog a b) (Set.Ioi 0) ∧ StrictConcaveOn ℝ (Set.Ioi 0) (eulerLog a b) := by
  rw [funext (eulerLog_comm a b)]
  exact ⟨strictMonoOn_eulerLog hb0 ha, strictConcaveOn_eulerLog hb0 hb1 ha⟩

/-- In the unified regime $b \le 0$, $0 \le a \le 1$, $b < a$, $(a, b) \neq (1, 0)$, `eulerLog a b`
is a group logarithm on $(0, \infty)$ with respect to the Lazard-type composition induced by
`eulerAbelGen a b` and its left inverse `Function.invFun (eulerAbelGen a b)`. -/
theorem isGroupLogarithm_eulerLog_general {a b : ℝ} (hb : b ≤ 0) (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hba : b < a) (hne : (a, b) ≠ (1, 0)) :
    IsGroupLogarithm
      (fun u v ↦ eulerAbelGen a b
        (Function.invFun (eulerAbelGen a b) u + Function.invFun (eulerAbelGen a b) v))
      (eulerLog a b) := by
  have hmono_log := strictMonoOn_eulerLog_general hb ha0 hba
  have hmonoG : StrictMono (eulerAbelGen a b) := fun s t hst ↦ by
    have hs := eulerLog_eq_groupLog a b (Real.exp_pos s)
    have ht := eulerLog_eq_groupLog a b (Real.exp_pos t)
    rw [groupLog_def, Real.log_exp] at hs ht
    rw [← hs, ← ht]
    exact hmono_log (Real.exp_pos s) (Real.exp_pos t) (Real.exp_lt_exp.mpr hst)
  have hleft : LeftInverse (Function.invFun (eulerAbelGen a b)) (eulerAbelGen a b) :=
    Function.leftInverse_invFun hmonoG.injective
  refine isGroupLogarithm_iff.mpr ⟨continuousOn_eulerLog a b,
    strictConcaveOn_eulerLog_general hb ha0 ha1 hba hne, hmono_log, fun x hx y hy ↦ ?_⟩
  rw [eulerLog_eq_groupLog a b (mul_pos hx hy), eulerLog_eq_groupLog a b hx,
    eulerLog_eq_groupLog a b hy, groupLog_mul hleft hx hy]

/-! ### 2. Tempesta Admissible Class and Three-Parameter Kaniadakis Family -/

/-- Non-vacuity witness: $\varphi(x) = e^x$ satisfies
`IsTempestaAdmissible (1 / 4) (1 / 2) Real.exp`. -/
theorem isTempestaAdmissible_exp : IsTempestaAdmissible (1 / 4) (1 / 2) Real.exp := by
  rw [isTempestaAdmissible_iff]
  refine ⟨by norm_num, by norm_num, Real.contDiff_exp.contDiffOn,
    Real.continuous_exp.continuousOn, fun a ha σ hσ x hx ↦ ?_⟩
  simp only [Real.deriv_exp]
  have hexp_half : Real.exp (1 / 2) ≤ 2 := by
    have hmul := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-1 / 2))
      (Real.exp_pos (1 / 2)).le
    rw [← Real.exp_add] at hmul; norm_num at hmul; linarith
  have hxσ_nn : 0 ≤ x ^ σ := Real.rpow_nonneg hx.1 σ
  have hxσ_le : x ^ σ ≤ 1 := Real.rpow_le_one hx.1 hx.2 hσ.1.le
  have hexp_a : Real.exp a ≤ 2 := (Real.exp_le_exp.mpr (by linarith [ha.2])).trans hexp_half
  have hexp_ax : Real.exp (a * x ^ σ) ≤ 2 :=
    (Real.exp_le_exp.mpr (by nlinarith [ha.1, ha.2])).trans hexp_half
  have hden : 0 < 1 - a * Real.exp a := by nlinarith [ha.1, ha.2, Real.exp_pos a]
  have hσ_div : σ / (1 + σ) ≤ 1 := (div_le_one (by linarith [hσ.1])).mpr (by linarith [hσ.1])
  have hterm1 : a * Real.exp (a * x ^ σ) < 1 / 2 := by
    nlinarith [ha.1, ha.2, Real.exp_pos (a * x ^ σ)]
  have hterm2 : a ^ 2 * x ^ σ * (σ / (1 + σ)) * Real.exp (a * x ^ σ) ≤ 1 / 8 := by
    have ha2 : a ^ 2 * x ^ σ ≤ 1 / 16 := by nlinarith [ha.1, ha.2]
    have hpos_div := div_pos hσ.1 (by linarith [hσ.1] : 0 < 1 + σ)
    have hmul1 : a ^ 2 * x ^ σ * (σ / (1 + σ)) ≤ 1 / 16 := by nlinarith
    nlinarith [Real.exp_pos (a * x ^ σ)]
  exact div_pos (by linarith) hden

@[simp, grind =]
theorem tempestaPhiLog_one (φ : ℝ → ℝ) (a σ : ℝ) : tempestaPhiLog φ a σ 1 = 0 := by
  rw [tempestaPhiLog_def, Real.one_rpow, mul_one, ← add_div, sub_add_sub_cancel', sub_self,
    zero_div, mul_zero]

/-- Third-order Taylor coefficients at $t = 0$ of the Tempesta generator
$G(t) = \log_\varphi(e^t)$: $G(0) = 0$, $G'(0) = 1$,
$G''(0) / 2 = -\sigma (a^2 \varphi''(a) + a \varphi'(a) - 1) / (2 (-1 + a \varphi'(a)))$, and
$G'''(0) / 6 = \sigma^2 (a^3 \varphi'''(a) + 3 a^2 \varphi''(a) + a \varphi'(a) - 1) /
(6 (-1 + a \varphi'(a)))$. -/
theorem tempestaGen_taylor_coeffs {φ : ℝ → ℝ} {a σ : ℝ}
    (hφ : ContDiffAt ℝ 3 φ a) (hden : 1 - a * deriv φ a ≠ 0) (hσ : σ ≠ 0) :
    let G := fun t ↦ tempestaPhiLog φ a σ (Real.exp t)
    G 0 = 0 ∧
      deriv G 0 = 1 ∧
      deriv^[2] G 0 / 2 =
        -σ * (a ^ 2 * deriv^[2] φ a + a * deriv φ a - 1) / (2 * (-1 + a * deriv φ a)) ∧
      deriv^[3] G 0 / 6 =
        σ ^ 2 * (a ^ 3 * deriv^[3] φ a + 3 * a ^ 2 * deriv^[2] φ a + a * deriv φ a - 1) /
          (6 * (-1 + a * deriv φ a)) := by
  intro G
  have hG0 : G 0 = 0 := by simp [G, tempestaPhiLog_one]
  set c := (1 - a * deriv φ a)⁻¹
  have hden' : -1 + a * deriv φ a ≠ 0 := fun h0 ↦ hden (by linarith)
  have hc_eq : c = -1 / (-1 + a * deriv φ a) := by simp only [c]; field_simp [hden, hden']; ring
  set u : ℝ → ℝ := fun t ↦ a * Real.exp (-σ * t)
  have hu_cont : Continuous u :=
    continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  have hu0 : u 0 = a := by simp [u]
  have hexp_d : ∀ t, HasDerivAt (fun s ↦ Real.exp (-σ * s)) (Real.exp (-σ * t) * (-σ)) t :=
    fun t ↦ (by simpa using (hasDerivAt_id' t).const_mul (-σ) :
      HasDerivAt (fun s : ℝ ↦ -σ * s) (-σ) t).exp
  have hu_deriv : ∀ t, HasDerivAt u (-σ * u t) t := fun t ↦
    ((hexp_d t).const_mul a).congr_deriv (by simp only [u]; ring)
  obtain ⟨U, hU_sub, hU_open, haU⟩ := eventually_nhds_iff.mp (hφ.eventually (by simp))
  have hs0 : ContDiffOn ℝ 3 φ U := fun y hy ↦ (hU_sub y hy).contDiffWithinAt
  have hs1 : ContDiffOn ℝ 2 (deriv φ) U := hs0.deriv_of_isOpen hU_open (by decide)
  have hs2 : ContDiffOn ℝ 1 (deriv (deriv φ)) U := hs1.deriv_of_isOpen hU_open (by decide)
  have htU : ∀ᶠ t in 𝓝 (0 : ℝ), u t ∈ U := by
    have hlim := (hu_cont.continuousAt (x := (0 : ℝ))).tendsto
    rw [hu0] at hlim
    exact hlim (hU_open.mem_nhds haU)
  set g₁ : ℝ → ℝ := fun t ↦ c * (Real.exp (-σ * t) - u t * deriv φ (u t))
  set g₂ : ℝ → ℝ := fun t ↦ c * σ *
    ((u t) ^ 2 * deriv^[2] φ (u t) + u t * deriv φ (u t) - Real.exp (-σ * t))
  set g₃ : ℝ → ℝ := fun t ↦ -c * σ ^ 2 *
    ((u t) ^ 3 * deriv^[3] φ (u t) + 3 * (u t) ^ 2 * deriv^[2] φ (u t) +
      u t * deriv φ (u t) - Real.exp (-σ * t))
  have hG_eq : ∀ t, G t = c * ((φ (u t) - Real.exp (-σ * t)) / σ + (1 - φ a) / σ) := fun t ↦ by
    have hrpow : (Real.exp t) ^ (-σ) = Real.exp (-σ * t) := by
      rw [Real.rpow_def_of_pos (Real.exp_pos t), Real.log_exp, mul_comm]
    simp only [G, tempestaPhiLog_def, c, u, hrpow]
  have hd1_ev : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt G (g₁ t) t := by
    filter_upwards [htU] with t ht
    have hd1 : HasDerivAt φ (deriv φ (u t)) (u t) :=
      ((hs0.differentiableOn (by simp)).differentiableAt (hU_open.mem_nhds ht)).hasDerivAt
    have hinner := (((hd1.comp t (hu_deriv t)).fun_sub (hexp_d t)).div_const σ).add_const
      ((1 - φ a) / σ)
    rw [funext hG_eq]
    refine (hinner.const_mul c).congr_deriv ?_
    simp only [g₁]
    rw [show deriv φ (u t) * (-σ * u t) - Real.exp (-σ * t) * (-σ) =
      (Real.exp (-σ * t) - u t * deriv φ (u t)) * σ by ring, mul_div_cancel_right₀ _ hσ]
  have hd2_ev : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt g₁ (g₂ t) t := by
    filter_upwards [htU] with t ht
    have hd2 : HasDerivAt (deriv φ) (deriv^[2] φ (u t)) (u t) := by
      simpa [Function.iterate_succ_apply'] using
        ((hs1.differentiableOn (by simp)).differentiableAt (hU_open.mem_nhds ht)).hasDerivAt
    exact (((hexp_d t).fun_sub ((hu_deriv t).mul (hd2.comp t (hu_deriv t)))).const_mul
      c).congr_deriv (by simp only [g₂, Function.comp_apply]; ring)
  have hd3_0 : HasDerivAt g₂ (g₃ 0) 0 := by
    have hu0_U : u 0 ∈ U := by simpa [hu0] using haU
    have hd2 : HasDerivAt (deriv φ) (deriv^[2] φ (u 0)) (u 0) := by
      simpa [Function.iterate_succ_apply'] using
        ((hs1.differentiableOn (by simp)).differentiableAt (hU_open.mem_nhds hu0_U)).hasDerivAt
    have hd3 : HasDerivAt (deriv^[2] φ) (deriv^[3] φ (u 0)) (u 0) := by
      simpa [Function.iterate_succ_apply'] using
        ((hs2.differentiableOn (by simp)).differentiableAt (hU_open.mem_nhds hu0_U)).hasDerivAt
    have hu2_d : HasDerivAt (fun s ↦ (u s) ^ 2) (2 * u 0 * (-σ * u 0)) 0 :=
      ((hasDerivAt_pow 2 (u 0)).comp 0 (hu_deriv 0)).congr_deriv (by ring)
    have hterm1 := hu2_d.mul (hd3.comp 0 (hu_deriv 0))
    have hterm2 := (hu_deriv 0).mul (hd2.comp 0 (hu_deriv 0))
    exact (((hterm1.fun_add hterm2).fun_sub (hexp_d 0)).const_mul (c * σ)).congr_deriv
      (by simp only [g₃, Function.comp_apply]; ring)
  have hderiv1_ev : deriv G =ᶠ[𝓝 (0 : ℝ)] g₁ := hd1_ev.mono fun _ ht ↦ ht.deriv
  have hderiv2_ev : deriv^[2] G =ᶠ[𝓝 (0 : ℝ)] g₂ := by
    have hstep : ∀ᶠ t in 𝓝 (0 : ℝ), deriv (deriv G) t = g₂ t := by
      filter_upwards [hd2_ev, hderiv1_ev.eventually_nhds] with t ht2 h1_nhds
      exact (Filter.EventuallyEq.hasDerivAt_iff h1_nhds |>.mpr ht2).deriv
    exact hstep.mono fun t ht ↦ by simpa [Function.iterate_succ_apply'] using ht
  refine ⟨hG0, ?_, ?_, ?_⟩
  · rw [hderiv1_ev.eq_of_nhds]
    simp only [g₁, hu0, neg_mul, mul_zero, neg_zero, Real.exp_zero, c]
    exact inv_mul_cancel₀ hden
  · rw [hderiv2_ev.eq_of_nhds]
    simp only [g₂, hu0, neg_mul, mul_zero, neg_zero, Real.exp_zero, hc_eq]
    field_simp [hden']
  · have h3 : deriv^[3] G 0 = deriv (deriv^[2] G) 0 := by simp [Function.iterate_succ_apply']
    rw [h3, (Filter.EventuallyEq.hasDerivAt_iff hderiv2_ev |>.mpr hd3_0).deriv]
    simp only [g₃, hu0, neg_mul, mul_zero, neg_zero, Real.exp_zero, hc_eq]
    field_simp [hden']

private lemma hasDerivAt_tempestaPhiLog_of_gt {l_a l_σ : ℝ} {φ : ℝ → ℝ}
    (hφ : IsTempestaAdmissible l_a l_σ φ) {a σ x : ℝ}
    (ha : a ∈ Set.Ioo 0 l_a) (hσ : σ ∈ Set.Ioo 0 l_σ) (hx : a ^ σ⁻¹ < x) :
    HasDerivAt (tempestaPhiLog φ a σ)
      ((1 - a * deriv φ a)⁻¹ * ((1 - a * deriv φ (a * x ^ (-σ))) * x ^ (-σ - 1))) x := by
  rcases isTempestaAdmissible_iff.mp hφ with ⟨_, _, hsmooth, -, -⟩
  have hx0 : 0 < x := (Real.rpow_pos_of_pos ha.1 _).trans hx
  have hu_mem : a * x ^ (-σ) ∈ Set.Ioo 0 1 := by
    refine ⟨mul_pos ha.1 (Real.rpow_pos_of_pos hx0 _), ?_⟩
    have h1 : (a ^ σ⁻¹) ^ σ < x ^ σ :=
      Real.rpow_lt_rpow (Real.rpow_pos_of_pos ha.1 _).le hx hσ.1
    rw [← Real.rpow_mul ha.1.le, inv_mul_cancel₀ hσ.1.ne', Real.rpow_one] at h1
    have hlt : x ^ (-σ) < a⁻¹ := by rw [Real.rpow_neg hx0.le]; exact inv_strictAnti₀ ha.1 h1
    calc a * x ^ (-σ) < a * a⁻¹ := mul_lt_mul_of_pos_left hlt ha.1
      _ = 1 := mul_inv_cancel₀ ha.1.ne'
  have hdφ : HasDerivAt φ (deriv φ (a * x ^ (-σ))) (a * x ^ (-σ)) :=
    ((hsmooth.differentiableOn (by simp)).differentiableAt
      (Ioo_mem_nhds hu_mem.1 hu_mem.2)).hasDerivAt
  have hdrpow := Real.hasDerivAt_rpow_const (x := x) (p := -σ) (Or.inl hx0.ne')
  have hinner := (((hdφ.comp x (hdrpow.const_mul a)).fun_sub hdrpow).div_const σ).add_const
    ((1 - φ a) / σ)
  rw [funext (tempestaPhiLog_def φ a σ)]
  refine (hinner.const_mul (1 - a * deriv φ a)⁻¹).congr_deriv ?_
  rw [show deriv φ (a * x ^ (-σ)) * (a * (-σ * x ^ (-σ - 1))) - -σ * x ^ (-σ - 1) =
    (1 - a * deriv φ (a * x ^ (-σ))) * x ^ (-σ - 1) * σ by ring,
    mul_div_cancel_right₀ _ hσ.1.ne']

/-- Unit normalization slope $(\log_\varphi)'(1) = 1$ for an admissible function $\varphi$. -/
theorem hasDerivAt_tempestaPhiLog_one {l_a l_σ : ℝ} {φ : ℝ → ℝ}
    (hφ : IsTempestaAdmissible l_a l_σ φ) {a σ : ℝ}
    (ha : a ∈ Set.Ioo 0 l_a) (hσ : σ ∈ Set.Ioo 0 l_σ) :
    HasDerivAt (tempestaPhiLog φ a σ) 1 1 := by
  rcases isTempestaAdmissible_iff.mp hφ with ⟨hla, -, -, -, hineq⟩
  have ha_pow : a ^ σ⁻¹ < 1 := Real.rpow_lt_one ha.1.le (ha.2.trans hla.2) (inv_pos.mpr hσ.1)
  have hden : 1 - a * deriv φ a ≠ 0 := fun h0 ↦ by
    have hp := hineq a ha σ hσ 1 ⟨zero_le_one, le_rfl⟩
    rw [h0, div_zero] at hp; exact lt_irrefl 0 hp
  exact (hasDerivAt_tempestaPhiLog_of_gt hφ ha hσ ha_pow).congr_deriv
    (by rw [Real.one_rpow, mul_one, Real.one_rpow, mul_one, inv_mul_cancel₀ hden])

/-- Strict concavity of Tempesta's $\varphi$-logarithm on $[1, \infty)$ for any admissible
$\varphi \in \mathcal{A}$, $a \in (0, l_a)$, and $\sigma \in (0, l_\sigma)$. -/
theorem strictConcaveOn_tempestaPhiLog {l_a l_σ : ℝ} {φ : ℝ → ℝ}
    (hφ : IsTempestaAdmissible l_a l_σ φ) {a σ : ℝ}
    (ha : a ∈ Set.Ioo 0 l_a) (hσ : σ ∈ Set.Ioo 0 l_σ) :
    StrictConcaveOn ℝ (Set.Ici 1) (tempestaPhiLog φ a σ) := by
  rcases isTempestaAdmissible_iff.mp hφ with ⟨hla, -, hsmooth, -, hineq⟩
  have ha_pow : a ^ σ⁻¹ < 1 := Real.rpow_lt_one ha.1.le (ha.2.trans hla.2) (inv_pos.mpr hσ.1)
  have hcont : ContinuousOn (tempestaPhiLog φ a σ) (Set.Ici 1) := fun x hx ↦
    (hasDerivAt_tempestaPhiLog_of_gt hφ ha hσ
      (ha_pow.trans_le hx)).continuousAt.continuousWithinAt
  refine strictConcaveOn_of_hasDerivAt2_neg (convex_Ici 1) hcont
    (f' := fun x ↦ (1 - a * deriv φ a)⁻¹ * ((1 - a * deriv φ (a * x ^ (-σ))) * x ^ (-σ - 1)))
    (f'' := fun x ↦ (1 - a * deriv φ a)⁻¹ *
      ((-a * (deriv (deriv φ) (a * x ^ (-σ)) * (a * (-σ * x ^ (-σ - 1))))) * x ^ (-σ - 1) +
        (1 - a * deriv φ (a * x ^ (-σ))) * ((-σ - 1) * x ^ (-σ - 2))))
    (fun x hx ↦ by
      rw [interior_Ici] at hx
      exact hasDerivAt_tempestaPhiLog_of_gt hφ ha hσ (ha_pow.trans hx))
    (fun x hx ↦ ?_) (fun x hx ↦ ?_)
  · rw [interior_Ici] at hx
    have hx0 : 0 < x := zero_lt_one.trans hx
    have hu_mem : a * x ^ (-σ) ∈ Set.Ioo 0 1 :=
      ⟨mul_pos ha.1 (Real.rpow_pos_of_pos hx0 _),
        calc a * x ^ (-σ) ≤ a * 1 := mul_le_mul_of_nonneg_left
              (by rw [Real.rpow_neg hx0.le]; exact inv_le_one_of_one_le₀
                    (Real.one_le_rpow hx.le hσ.1.le)) ha.1.le
          _ < 1 := by linarith [ha.2, hla.2]⟩
    have hd2 : HasDerivAt (deriv φ) (deriv (deriv φ) (a * x ^ (-σ))) (a * x ^ (-σ)) :=
      (((hsmooth.deriv_of_isOpen isOpen_Ioo (m := 1) (by simp)).differentiableOn
        (by simp)).differentiableAt (Ioo_mem_nhds hu_mem.1 hu_mem.2)).hasDerivAt
    have hdr1 := Real.hasDerivAt_rpow_const (x := x) (p := -σ) (Or.inl hx0.ne')
    have hdr2 : HasDerivAt (fun z : ℝ ↦ z ^ (-σ - 1)) ((-σ - 1) * x ^ (-σ - 2)) x := by
      simpa [show -σ - 1 - 1 = -σ - 2 by ring] using
        Real.hasDerivAt_rpow_const (x := x) (p := -σ - 1) (Or.inl hx0.ne')
    have h1 := ((hasDerivAt_const x (1 : ℝ)).fun_sub
      ((hd2.comp x (hdr1.const_mul a)).const_mul a)).mul hdr2
    simpa [zero_sub, neg_mul] using h1.const_mul (1 - a * deriv φ a)⁻¹
  · rw [interior_Ici] at hx
    have hx0 : 0 < x := zero_lt_one.trans hx
    have hpos := hineq a ha σ hσ x⁻¹ ⟨inv_nonneg.mpr hx0.le, inv_le_one_of_one_le₀ hx.le⟩
    rw [Real.inv_rpow hx0.le, ← Real.rpow_neg hx0.le] at hpos
    have hpow_split : x ^ (-σ - 1) * x ^ (-σ - 1) = x ^ (-σ) * x ^ (-σ - 2) := by
      rw [← Real.rpow_add hx0, ← Real.rpow_add hx0]; ring_nf
    have h1σ : 1 + σ ≠ 0 := by linarith [hσ.1]
    have hrew : (1 - a * deriv φ a)⁻¹ *
        ((-a * (deriv (deriv φ) (a * x ^ (-σ)) * (a * (-σ * x ^ (-σ - 1))))) * x ^ (-σ - 1) +
          (1 - a * deriv φ (a * x ^ (-σ))) * ((-σ - 1) * x ^ (-σ - 2))) =
        -((1 + σ) * x ^ (-σ - 2)) *
          ((1 - a * deriv φ (a * x ^ (-σ)) -
            a ^ 2 * x ^ (-σ) * (σ / (1 + σ)) * deriv (deriv φ) (a * x ^ (-σ))) /
              (1 - a * deriv φ a)) := by
      rw [div_eq_inv_mul]
      calc (1 - a * deriv φ a)⁻¹ *
            ((-a * (deriv (deriv φ) (a * x ^ (-σ)) * (a * (-σ * x ^ (-σ - 1))))) *
              x ^ (-σ - 1) + (1 - a * deriv φ (a * x ^ (-σ))) * ((-σ - 1) * x ^ (-σ - 2)))
          = (1 - a * deriv φ a)⁻¹ *
            (a ^ 2 * σ * deriv (deriv φ) (a * x ^ (-σ)) * (x ^ (-σ - 1) * x ^ (-σ - 1)) -
              (1 + σ) * (1 - a * deriv φ (a * x ^ (-σ))) * x ^ (-σ - 2)) := by ring
        _ = _ := by rw [hpow_split]; field_simp [h1σ]; ring
    rw [hrew]
    exact mul_neg_of_neg_of_pos
      (neg_lt_zero.mpr (mul_pos (by linarith [hσ.1]) (Real.rpow_pos_of_pos hx0 _))) hpos

/-- Strict monotonicity of Tempesta's $\varphi$-logarithm on $[1, \infty)$ for any admissible
$\varphi \in \mathcal{A}$, $a \in (0, l_a)$, and $\sigma \in (0, l_\sigma)$. -/
theorem strictMonoOn_tempestaPhiLog {l_a l_σ : ℝ} {φ : ℝ → ℝ}
    (hφ : IsTempestaAdmissible l_a l_σ φ) {a σ : ℝ}
    (ha : a ∈ Set.Ioo 0 l_a) (hσ : σ ∈ Set.Ioo 0 l_σ) :
    StrictMonoOn (tempestaPhiLog φ a σ) (Set.Ici 1) := by
  rcases isTempestaAdmissible_iff.mp hφ with ⟨hla, -, -, hcont0, -⟩
  have hsub : Set.Icc 0 a ⊆ Set.Ico 0 1 := fun u hu ↦ ⟨hu.1, hu.2.trans_lt (ha.2.trans hla.2)⟩
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hcont0.mono hsub)
  set K := |(1 - a * deriv φ a)⁻¹| * ((|C| + 1) / σ + |1 - φ a| / σ)
  refine strictMonoOn_Ici_of_strictConcaveOn_bddBelow (B := -K)
    (strictConcaveOn_tempestaPhiLog hφ ha hσ) fun z hz ↦ ?_
  have hz0 : 0 < z := zero_lt_one.trans_le hz
  have hz_nn : 0 ≤ z ^ (-σ) := Real.rpow_nonneg hz0.le (-σ)
  have hz_le : z ^ (-σ) ≤ 1 := by
    rw [Real.rpow_neg hz0.le]
    exact inv_le_one_of_one_le₀ (Real.one_le_rpow hz hσ.1.le)
  have hφ_le : |φ (a * z ^ (-σ))| ≤ |C| := by
    have h1 := hC (a * z ^ (-σ)) ⟨mul_nonneg ha.1.le hz_nn, by nlinarith [ha.1]⟩
    rw [Real.norm_eq_abs] at h1; exact h1.trans (le_abs_self C)
  have hz_abs : |z ^ (-σ)| ≤ 1 := by rw [abs_of_nonneg hz_nn]; exact hz_le
  have hinner_abs : |(φ (a * z ^ (-σ)) - z ^ (-σ)) / σ + (1 - φ a) / σ| ≤
      (|C| + 1) / σ + |1 - φ a| / σ :=
    (abs_add_le _ _).trans <| by
      rw [abs_div, abs_div, abs_of_pos hσ.1]
      exact add_le_add
        (div_le_div_of_nonneg_right ((abs_sub _ _).trans (add_le_add hφ_le hz_abs)) hσ.1.le)
        le_rfl
  refine neg_le_of_abs_le ?_
  rw [tempestaPhiLog_def, abs_mul]
  exact mul_le_mul_of_nonneg_left hinner_abs (abs_nonneg _)

@[simp, grind =]
theorem kaniadakisThreeLog_one (κ r lam : ℝ) : kaniadakisThreeLog κ r lam 1 = 0 := by
  simp [kaniadakisThreeLog_def]

/-- Derivation of `kaniadakisThreeLog κ r lam x` from `tempestaPhiLog` at $a = 1$, $\sigma = -1$,
and $\varphi(u) = \lambda^\kappa u^{r+\kappa} - \lambda^{-\kappa} u^{r-\kappa} + u$. -/
theorem kaniadakisThreeLog_eq_tempestaPhiLog (κ r lam x : ℝ) :
    kaniadakisThreeLog κ r lam x =
      tempestaPhiLog (fun u ↦ lam ^ κ * u ^ (r + κ) - lam ^ (-κ) * u ^ (r - κ) + u) 1 (-1) x := by
  set φ : ℝ → ℝ := fun u ↦ lam ^ κ * u ^ (r + κ) - lam ^ (-κ) * u ^ (r - κ) + u
  have hd : HasDerivAt φ
      (lam ^ κ * ((r + κ) * 1 ^ (r + κ - 1)) -
        lam ^ (-κ) * ((r - κ) * 1 ^ (r - κ - 1)) + 1) 1 :=
    (((Real.hasDerivAt_rpow_const (p := r + κ) (Or.inl one_ne_zero)).const_mul (lam ^ κ)).fun_sub
      ((Real.hasDerivAt_rpow_const (p := r - κ) (Or.inl one_ne_zero)).const_mul
        (lam ^ (-κ)))).fun_add (hasDerivAt_id 1)
  rw [tempestaPhiLog_def, hd.deriv, kaniadakisThreeLog_def]
  simp only [φ, one_mul, neg_neg, Real.rpow_one, Real.one_rpow, mul_one]
  rw [div_eq_inv_mul,
    show 1 - (lam ^ κ * (r + κ) - lam ^ (-κ) * (r - κ) + 1) =
      -((r + κ) * lam ^ κ - (r - κ) * lam ^ (-κ)) by ring,
    show (lam ^ κ * x ^ (r + κ) - lam ^ (-κ) * x ^ (r - κ) + x - x) / (-1) +
      (1 - (lam ^ κ - lam ^ (-κ) + 1)) / (-1) =
      -(lam ^ κ * x ^ (r + κ) - lam ^ (-κ) * x ^ (r - κ) - lam ^ κ + lam ^ (-κ)) by ring,
    inv_neg, neg_mul_neg]

private lemma kaniadakisThreeLog_neg_kappa (κ r lam x : ℝ) :
    kaniadakisThreeLog (-κ) r lam x = kaniadakisThreeLog κ r lam x := by
  rw [kaniadakisThreeLog_def, kaniadakisThreeLog_def, neg_neg,
    show r + -κ = r - κ by ring, show r - -κ = r + κ by ring, ← neg_div_neg_eq]
  ring_nf

private lemma continuousOn_kaniadakisThreeLog (κ r lam : ℝ) :
    ContinuousOn (kaniadakisThreeLog κ r lam) (Set.Ioi 0) := by
  rw [funext (kaniadakisThreeLog_def κ r lam)]
  exact ((((ContinuousOn.rpow_const continuousOn_id fun _ hx ↦
    Or.inl (Set.mem_Ioi.mp hx).ne').const_mul _).sub
    ((ContinuousOn.rpow_const continuousOn_id fun _ hx ↦
      Or.inl (Set.mem_Ioi.mp hx).ne').const_mul _)).sub continuousOn_const
    |>.add continuousOn_const).div_const _

private lemma hasDerivAt_kaniadakisThreeLog (κ r lam : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (kaniadakisThreeLog κ r lam)
      (((r + κ) * lam ^ κ * x ^ (r + κ - 1) - (r - κ) * lam ^ (-κ) * x ^ (r - κ - 1)) /
        ((r + κ) * lam ^ κ - (r - κ) * lam ^ (-κ))) x := by
  rw [funext (kaniadakisThreeLog_def κ r lam)]
  have d1 := (Real.hasDerivAt_rpow_const (x := x) (p := r + κ)
    (Or.inl hx.ne')).const_mul (lam ^ κ)
  have d2 := (Real.hasDerivAt_rpow_const (x := x) (p := r - κ)
    (Or.inl hx.ne')).const_mul (lam ^ (-κ))
  exact ((((d1.fun_sub d2).sub_const (lam ^ κ)).add_const (lam ^ (-κ))).div_const _).congr_deriv
    (by ring)

private lemma strictMonoOn_kaniadakisThreeLog_pos {κ r lam : ℝ} (hlam : 0 < lam)
    (hr1 : -κ < r) (hr2 : r < κ) :
    StrictMonoOn (kaniadakisThreeLog κ r lam) (Set.Ioi 0) := by
  have hD : 0 < (r + κ) * lam ^ κ - (r - κ) * lam ^ (-κ) := by
    have p1 : 0 < (r + κ) * lam ^ κ := mul_pos (by linarith) (Real.rpow_pos_of_pos hlam _)
    have p2 : 0 < -(r - κ) * lam ^ (-κ) := mul_pos (by linarith) (Real.rpow_pos_of_pos hlam _)
    linarith
  refine strictMonoOn_of_hasDerivAt_pos (convex_Ioi 0) (continuousOn_kaniadakisThreeLog κ r lam)
    (fun x hx ↦ hasDerivAt_kaniadakisThreeLog κ r lam (by simpa using hx)) fun x hx ↦ ?_
  rw [interior_Ioi] at hx
  have t1 : 0 < (r + κ) * lam ^ κ * x ^ (r + κ - 1) :=
    mul_pos (mul_pos (by linarith) (Real.rpow_pos_of_pos hlam _)) (Real.rpow_pos_of_pos hx _)
  have t2 : 0 < -(r - κ) * lam ^ (-κ) * x ^ (r - κ - 1) :=
    mul_pos (mul_pos (by linarith) (Real.rpow_pos_of_pos hlam _)) (Real.rpow_pos_of_pos hx _)
  exact div_pos (by linarith) hD

/-- Strict monotonicity of `kaniadakisThreeLog κ r lam` on $(0, \infty)$ when $\lambda > 0$ and
$-|\kappa| < r < |\kappa|$. -/
theorem strictMonoOn_kaniadakisThreeLog {κ r lam : ℝ} (hlam : 0 < lam)
    (hr1 : -|κ| < r) (hr2 : r < |κ|) :
    StrictMonoOn (kaniadakisThreeLog κ r lam) (Set.Ioi 0) := by
  have hκ0 : κ ≠ 0 := fun h0 ↦ by subst h0; simp at hr1 hr2; linarith
  rcases lt_or_gt_of_ne hκ0 with hneg | hpos
  · rw [abs_of_neg hneg] at hr1 hr2
    rw [← funext (kaniadakisThreeLog_neg_kappa κ r lam)]
    exact strictMonoOn_kaniadakisThreeLog_pos hlam (by linarith) hr2
  · rw [abs_of_pos hpos] at hr1 hr2
    exact strictMonoOn_kaniadakisThreeLog_pos hlam hr1 hr2

private lemma strictConcaveOn_kaniadakisThreeLog_pos {κ r lam : ℝ} (hlam : 0 < lam)
    (hr1 : -κ < r) (hr2 : r < κ) (hrκ : |r| + κ ≤ 1) :
    StrictConcaveOn ℝ (Set.Ioi 0) (kaniadakisThreeLog κ r lam) := by
  set D := (r + κ) * lam ^ κ - (r - κ) * lam ^ (-κ)
  have hD : 0 < D := by
    have p1 : 0 < (r + κ) * lam ^ κ := mul_pos (by linarith) (Real.rpow_pos_of_pos hlam _)
    have p2 : 0 < -(r - κ) * lam ^ (-κ) := mul_pos (by linarith) (Real.rpow_pos_of_pos hlam _)
    linarith
  refine strictConcaveOn_of_hasDerivAt2_neg (convex_Ioi 0)
    (continuousOn_kaniadakisThreeLog κ r lam)
    (fun x hx ↦ hasDerivAt_kaniadakisThreeLog κ r lam (by simpa using hx))
    (f'' := fun x ↦ ((r + κ) * (r + κ - 1) * lam ^ κ * x ^ (r + κ - 2) -
      (r - κ) * (r - κ - 1) * lam ^ (-κ) * x ^ (r - κ - 2)) / D)
    (fun x hx ↦ ?_) (fun x hx ↦ ?_)
  · rw [interior_Ioi] at hx
    have d1 := (Real.hasDerivAt_rpow_const (x := x) (p := r + κ - 1) (Or.inl hx.ne')).const_mul
      ((r + κ) * lam ^ κ)
    have d2 := (Real.hasDerivAt_rpow_const (x := x) (p := r - κ - 1) (Or.inl hx.ne')).const_mul
      ((r - κ) * lam ^ (-κ))
    exact ((d1.fun_sub d2).div_const D).congr_deriv (by
      rw [show r + κ - 1 - 1 = r + κ - 2 by ring, show r - κ - 1 - 1 = r - κ - 2 by ring]; ring)
  · rw [interior_Ioi] at hx
    have hr_le : r + κ ≤ 1 := by linarith [le_abs_self r]
    have t1 : (r + κ) * (r + κ - 1) * lam ^ κ * x ^ (r + κ - 2) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith))
          (Real.rpow_pos_of_pos hlam _).le) (Real.rpow_pos_of_pos hx _).le
    have t2 : 0 < (r - κ) * (r - κ - 1) * lam ^ (-κ) * x ^ (r - κ - 2) :=
      mul_pos (mul_pos (mul_pos_of_neg_of_neg (by linarith) (by linarith))
        (Real.rpow_pos_of_pos hlam _)) (Real.rpow_pos_of_pos hx _)
    exact div_neg_of_neg_of_pos (by linarith) hD

/-- Strict concavity of `kaniadakisThreeLog κ r lam` on $(0, \infty)$ when $\lambda > 0$,
$-|\kappa| < r < |\kappa|$, and $|r| + |\kappa| \le 1$. -/
theorem strictConcaveOn_kaniadakisThreeLog {κ r lam : ℝ} (hlam : 0 < lam)
    (hr1 : -|κ| < r) (hr2 : r < |κ|) (hrκ : |r| + |κ| ≤ 1) :
    StrictConcaveOn ℝ (Set.Ioi 0) (kaniadakisThreeLog κ r lam) := by
  have hκ0 : κ ≠ 0 := fun h0 ↦ by subst h0; simp at hr1 hr2; linarith
  rcases lt_or_gt_of_ne hκ0 with hneg | hpos
  · rw [abs_of_neg hneg] at hr1 hr2 hrκ
    rw [← funext (kaniadakisThreeLog_neg_kappa κ r lam)]
    exact strictConcaveOn_kaniadakisThreeLog_pos hlam (by linarith) hr2 hrκ
  · rw [abs_of_pos hpos] at hr1 hr2 hrκ
    exact strictConcaveOn_kaniadakisThreeLog_pos hlam hr1 hr2 hrκ

/-- Counterexample on $(0, \infty)$: at $\kappa = 3/4 \in [-1, 1]$, $r = 1/2 \in (-|\kappa|,
|\kappa|)$, and $\lambda = 1 > 0$ (where $|r| + |\kappa| = 5/4 > 1$), `kaniadakisThreeLog` fails
to be concave on $(0, \infty)$. -/
theorem not_concaveOn_Ioi_kaniadakisThreeLog :
    ¬ ConcaveOn ℝ (Set.Ioi 0) (kaniadakisThreeLog (3 / 4) (1 / 2) 1) := by
  intro hconc
  have hj := hconc.2 (show (1 : ℝ) ∈ Set.Ioi 0 by norm_num)
    (show (256 : ℝ) ∈ Set.Ioi 0 by norm_num)
    (show (0 : ℝ) ≤ 35 / 51 by norm_num) (show (0 : ℝ) ≤ 16 / 51 by norm_num)
    (by norm_num : (35 / 51 : ℝ) + 16 / 51 = 1)
  simp only [smul_eq_mul] at hj
  rw [show (35 / 51 : ℝ) * 1 + (16 / 51 : ℝ) * 256 = 81 by norm_num, kaniadakisThreeLog_one] at hj
  have h81_pos : (81 : ℝ) ^ (5 / 4 : ℝ) = 243 := by
    rw [show (81 : ℝ) = 3 ^ (4 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
  have h81_neg : (81 : ℝ) ^ (-1 / 4 : ℝ) = 1 / 3 := by
    rw [show (81 : ℝ) = 3 ^ (4 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num),
      show (4 : ℝ) * (-1 / 4) = -1 by norm_num, Real.rpow_neg_one]; norm_num
  have h256_pos : (256 : ℝ) ^ (5 / 4 : ℝ) = 1024 := by
    rw [show (256 : ℝ) = 4 ^ (4 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
  have h256_neg : (256 : ℝ) ^ (-1 / 4 : ℝ) = 1 / 4 := by
    rw [show (256 : ℝ) = 4 ^ (4 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num),
      show (4 : ℝ) * (-1 / 4) = -1 by norm_num, Real.rpow_neg_one]; norm_num
  have hv81 : kaniadakisThreeLog (3 / 4) (1 / 2) 1 81 = 1456 / 9 := by
    rw [kaniadakisThreeLog_def, Real.one_rpow, Real.one_rpow,
      show (1 / 2 : ℝ) + 3 / 4 = 5 / 4 by norm_num,
      show (1 / 2 : ℝ) - 3 / 4 = -1 / 4 by norm_num, h81_pos, h81_neg]; norm_num
  have hv256 : kaniadakisThreeLog (3 / 4) (1 / 2) 1 256 = 1365 / 2 := by
    rw [kaniadakisThreeLog_def, Real.one_rpow, Real.one_rpow,
      show (1 / 2 : ℝ) + 3 / 4 = 5 / 4 by norm_num,
      show (1 / 2 : ℝ) - 3 / 4 = -1 / 4 by norm_num, h256_pos, h256_neg]; norm_num
  rw [hv256, hv81] at hj; norm_num at hj

end Papers.arxiv_2603_08651
