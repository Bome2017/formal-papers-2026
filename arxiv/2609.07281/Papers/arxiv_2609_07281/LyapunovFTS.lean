module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Qinyu Xie, Bin Zhou,
"Semi-Global Exact Prescribed-Time Stabilization of Linear Systems by Bounded Linear
Time-Varying Feedback", arXiv:2609.07281 (v1), https://arxiv.org/abs/2609.07281.
Original paper copyright (c) 2026 Qinyu Xie, Bin Zhou, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv-2609.07281/README.md.
-/

public import Papers.arxiv_2609_07281.Defs

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Time-Varying Lyapunov Exact Prescribed-Time Stability and Grönwall Comparison

This module formalizes the time-varying Lyapunov exact $T$-finite-time stability ($T$-FTS)
criterion (Lemma 3 / `\label{lemmaefts}`) from Section III.B of Xie–Zhou (*Semi-Global Exact
Prescribed-Time Stabilization of Linear Systems by Bounded Linear Time-Varying Feedback*,
`arXiv:2609.07281v1`), together with the trajectory directional derivative, piecewise-continuous
integrability and Grönwall comparison lemmas on `[0, T)`, and two standing-assumption-compliant
counterexamples on `EuclideanSpace ℝ (Fin 1)`:

1. **Trajectory directional derivative `Papers.«arxiv-2609.07281».systemLieDeriv`**:
   Defines $\dot{V}(t, x)|_{(1)}$ as the Fréchet directional derivative of `Function.uncurry V`
   within `Set.Ico 0 T ×ˢ Set.univ` along `(1, f t x)`, proves the trajectory chain rule
   `hasDerivWithinAt_comp_trajectory`, and evaluates `systemLieDeriv` for
   general Fréchet-differentiable functions (`systemLieDeriv_eq_of_hasFDerivAt`) and
   time-varying quadratic Lyapunov functions $V(t, x) = g(t) x^{\mathrm{T}} P(t) x$
   (`differentiableAt_quadForm`, `systemLieDeriv_eq_of_quadForm`).
2. **Piecewise-continuous integrability, sublevel invariance, and Grönwall comparison**:
   Establishes interval integrability on `[0, t] ⊆ [0, T)` and local positivity/negativity bounds
   from `IsPiecewiseContinuousInto`, boundedness above for `IsFTSFunction`,
   forward sublevel invariance `le_of_hasDerivWithinAt_le_mul_of_neg`, and two-sided
   Grönwall differential inequalities (`le_exp_integral_mul_of_hasDerivWithinAt_le` and
   `Papers.«arxiv-2609.07281».exp_integral_mul_le_of_hasDerivWithinAt_ge`).
3. **Global lower state-norm bound and sharp repaired Lemma 3**:
   Proves the global lower state-norm bound `lower_norm_bound_of_lyapunov` without
   requiring `0 < c` or `V 0 (x 0) ≤ c`, and establishes the repaired criterion
   `Papers.«arxiv-2609.07281».isExactFiniteTimeStable_of_lyapunov`.
4. **Counterexamples on `EuclideanSpace ℝ (Fin 1)`**:
   Documents why `0 < c` and restricting the upper bound (line 399) to the certified sublevel set
   `{x | V 0 x ≤ c}` are necessary.

## Main declarations

- `Papers.«arxiv-2609.07281».systemLieDeriv`, `Papers.«arxiv-2609.07281».systemLieDeriv_def`,
  `systemLieDeriv_congr`, `hasDerivWithinAt_comp_trajectory`,
  `systemLieDeriv_eq_of_hasFDerivWithinAt`, `systemLieDeriv_eq_of_hasFDerivAt`,
  `differentiableAt_quadForm`, `systemLieDeriv_eq_of_quadForm`.
- `Papers.«arxiv-2609.07281».IsPiecewiseContinuousInto.pos_of_mem_Ico`,
  `Papers.«arxiv-2609.07281».IsPiecewiseContinuousInto.neg_of_mem_Ico`,
  `Papers.«arxiv-2609.07281».IsPiecewiseContinuousInto.exists_pos_le_on_Icc`,
  `Papers.«arxiv-2609.07281».IsPiecewiseContinuousInto.intervalIntegrable`,
  `Papers.«arxiv-2609.07281».IsFTSFunction.bddAbove_Ico`,
  `Papers.«arxiv-2609.07281».le_of_hasDerivWithinAt_le_mul_of_neg`,
  `Papers.«arxiv-2609.07281».le_exp_integral_mul_of_hasDerivWithinAt_le`,
  `Papers.«arxiv-2609.07281».exp_integral_mul_le_of_hasDerivWithinAt_ge`.
- `lower_norm_bound_of_lyapunov`, `ne_zero_of_lyapunov_lower`,
  `Papers.«arxiv-2609.07281».isExactFiniteTimeStable_of_lyapunov`.
- `Papers.«arxiv-2609.07281».counterexampleAField`, `Papers.«arxiv-2609.07281».counterexampleALyap`,
  `Papers.«arxiv-2609.07281».counterexampleA_satisfies_hypotheses`,
  `Papers.«arxiv-2609.07281».not_isLyapunovStableOn_counterexampleA`,
  `Papers.«arxiv-2609.07281».not_isExactFiniteTimeStable_counterexampleA`.
- `Papers.«arxiv-2609.07281».counterexampleBA`, `Papers.«arxiv-2609.07281».counterexampleBB`,
  `counterexampleBGamma`, `counterexampleBController`,
  `Papers.«arxiv-2609.07281».counterexampleBField`, `Papers.«arxiv-2609.07281».counterexampleBLyap`,
  `counterexampleBTraj`, `counterexampleB_isControllableClosedLHP`,
  `Papers.«arxiv-2609.07281».counterexampleB_satisfies_hypotheses`,
  `Papers.«arxiv-2609.07281».isTrajectoryOn_counterexampleBTraj`,
  `Papers.«arxiv-2609.07281».counterexampleB_violates_upper_bound`.

## Source correspondence

Anchored to compiled `tac0906article.tex` (`arXiv:2609.07281v1`):
- `\label{lemmaefts}`, `\label{eqzb25}`, `\label{eqzb26}`, `\label{eqzb27}`
  (lines 377–405): `systemLieDeriv`, `lower_norm_bound_of_lyapunov`,
  `Papers.«arxiv-2609.07281».isExactFiniteTimeStable_of_lyapunov`.
- Closed-loop single-integrator specialization (lines 438–532):
  `Papers.«arxiv-2609.07281».counterexampleB_satisfies_hypotheses`,
  `Papers.«arxiv-2609.07281».counterexampleB_violates_upper_bound`.

## Formalization notes

In `tac0906article.tex` (`arXiv:2609.07281v1`), Lemma 3 (`\label{lemmaefts}`, lines 382–402)
states a local $T$-FTS criterion using a level constant $c$ in `\eqref{eqzb27}` without explicitly
assuming $0 < c$, without explicitly stating a differentiability hypothesis linking $V$ to
$\dot{V}|_{(1)}$, and without restricting the upper state-norm bound (line 399) to trajectories
starting in the sublevel set $\{x \mid V(0, x) \le c\}$. Two statement discrepancies are exhibited
on `EuclideanSpace ℝ (Fin 1)`:
1. Taking $c = 0$, $T = 1$, $f(t, x) = \frac{2}{1 - t} x$, and $V(t, x) = \|x\|^2$, all stated
   hypotheses except $0 < c$ hold, yet Lyapunov stability and exact $T$-FTS fail
   (`Papers.«arxiv-2609.07281».counterexampleA_satisfies_hypotheses`,
   `Papers.«arxiv-2609.07281».not_isLyapunovStableOn_counterexampleA`,
   `Papers.«arxiv-2609.07281».not_isExactFiniteTimeStable_counterexampleA`).
2. Even with $c = 4 > 0$ on the closed-loop single-integrator system from lines 438–532 ($A = 0$,
   $B = 1$, $T = 3$, $\gamma_0 = 1$, $\eta = 0$), all stated hypotheses hold while a trajectory
   with $V(0, x(0)) = 64 > 4$ violates the unconditional upper bound in line 399 at $t = 14/5$
   (`Papers.«arxiv-2609.07281».counterexampleB_satisfies_hypotheses`,
   `Papers.«arxiv-2609.07281».counterexampleB_violates_upper_bound`).
Adding $0 < c$, regularity of $V$ on $[0, T) \times \mathbb{R}^n$, and the condition
$V(0, x(0)) \le c$ on the upper bound (while retaining the lower bound unconditionally) yields the
sharp repaired result `Papers.«arxiv-2609.07281».isExactFiniteTimeStable_of_lyapunov`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped InnerProductSpace Matrix Topology

namespace Papers.arxiv_2609_07281

/-! ### 1. Time-Varying System Directional Derivative `systemLieDeriv` -/

section SystemLieDeriv

/-- Directional time derivative $\dot{V}(t, x)|_{(1)}$ of a time-varying Lyapunov candidate
`V : ℝ → EuclideanSpace ℝ n → ℝ` along the vector field `f`, defined via `fderivWithin` of
`Function.uncurry V` on `Set.Ico 0 T ×ˢ Set.univ` evaluated at `(1, f t x)`. -/
noncomputable def systemLieDeriv {n : Type*} (V : ℝ → EuclideanSpace ℝ n → ℝ)
    (f : ℝ → EuclideanSpace ℝ n → EuclideanSpace ℝ n)
    (T t : ℝ) (x : EuclideanSpace ℝ n) : ℝ :=
  fderivWithin ℝ (Function.uncurry V) (Set.Ico 0 T ×ˢ Set.univ) (t, x) (1, f t x)

/-- Definitional expansion of `Papers.«arxiv-2609.07281».systemLieDeriv`. -/
theorem systemLieDeriv_def {n : Type*} (V : ℝ → EuclideanSpace ℝ n → ℝ)
    (f : ℝ → EuclideanSpace ℝ n → EuclideanSpace ℝ n)
    (T t : ℝ) (x : EuclideanSpace ℝ n) :
    systemLieDeriv V f T t x =
      fderivWithin ℝ (Function.uncurry V) (Set.Ico 0 T ×ˢ Set.univ) (t, x) (1, f t x) := rfl

/-- Congruence of `systemLieDeriv` under pointwise equality on `Set.Ico 0 T ×ˢ univ`. -/
theorem systemLieDeriv_congr {n : Type*} {V₁ V₂ : ℝ → EuclideanSpace ℝ n → ℝ}
    (f : ℝ → EuclideanSpace ℝ n → EuclideanSpace ℝ n) {T t : ℝ} (ht : t ∈ Set.Ico 0 T)
    (x : EuclideanSpace ℝ n) (hV : ∀ s ∈ Set.Ico 0 T, ∀ y, V₁ s y = V₂ s y) :
    systemLieDeriv V₁ f T t x = systemLieDeriv V₂ f T t x := by
  simp only [systemLieDeriv_def]
  have hEq : Set.EqOn (Function.uncurry V₁) (Function.uncurry V₂) (Set.Ico 0 T ×ˢ Set.univ) :=
    fun p hp ↦ hV p.1 hp.1 p.2
  have hpt : Function.uncurry V₁ (t, x) = Function.uncurry V₂ (t, x) := hV t ht x
  rw [fderivWithin_congr hEq hpt]

/-- Along any trajectory `x` of `f` on `[0, T)`, if `Function.uncurry V` is differentiable within
`Set.Ico 0 T ×ˢ Set.univ` at `(t, x t)`, then `s ↦ V s (x s)` has derivative
`systemLieDeriv V f T t (x t)` within `Set.Ico 0 T` at `t`. -/
theorem hasDerivWithinAt_comp_trajectory {n : Type*} [Fintype n]
    {f : ℝ → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    {V : ℝ → EuclideanSpace ℝ n → ℝ} {T : ℝ} {x : ℝ → EuclideanSpace ℝ n}
    (hx : IsTrajectoryOn f T x)
    (hV : ∀ t ∈ Set.Ico 0 T,
      DifferentiableWithinAt ℝ (Function.uncurry V) (Set.Ico 0 T ×ˢ Set.univ) (t, x t))
    {t : ℝ} (ht : t ∈ Set.Ico 0 T) :
    HasDerivWithinAt (fun s ↦ V s (x s)) (systemLieDeriv V f T t (x t)) (Set.Ico 0 T) t := by
  have hx_deriv : HasDerivWithinAt x (f t (x t)) (Set.Ico 0 T) t :=
    (isTrajectoryOn_iff.mp hx) t ht
  have hpath : HasDerivWithinAt (fun s ↦ (s, x s)) (1, f t (x t)) (Set.Ico 0 T) t :=
    (hasDerivWithinAt_id t (Set.Ico 0 T)).prodMk hx_deriv
  have hmaps : Set.MapsTo (fun s ↦ (s, x s)) (Set.Ico 0 T) (Set.Ico 0 T ×ˢ Set.univ) :=
    fun s hs ↦ ⟨hs, Set.mem_univ _⟩
  exact (hV t ht).hasFDerivWithinAt.comp_hasDerivWithinAt t hpath hmaps

/-- Evaluation of `Papers.«arxiv-2609.07281».systemLieDeriv` when `Function.uncurry V` has a given
`HasFDerivWithinAt` on `Set.Ico 0 T ×ˢ Set.univ`. -/
theorem systemLieDeriv_eq_of_hasFDerivWithinAt {n : Type*} [Finite n]
    {V : ℝ → EuclideanSpace ℝ n → ℝ}
    {f : ℝ → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    {T t : ℝ} {x : EuclideanSpace ℝ n}
    {L : (ℝ × EuclideanSpace ℝ n) →L[ℝ] ℝ}
    (ht : t ∈ Set.Ico 0 T)
    (hL : HasFDerivWithinAt (Function.uncurry V) L (Set.Ico 0 T ×ˢ Set.univ) (t, x)) :
    systemLieDeriv V f T t x = L (1, f t x) := by
  let _ := Fintype.ofFinite n
  have hu : UniqueDiffWithinAt ℝ (Set.Ico 0 T ×ˢ Set.univ) (t, x) :=
    (uniqueDiffOn_Ico 0 T t ht).prod (uniqueDiffWithinAt_univ)
  rw [systemLieDeriv_def, hL.fderivWithin hu]

/-- Evaluation of `systemLieDeriv` when `Function.uncurry V` has a given total Fréchet
derivative `HasFDerivAt` at `(t, x)` with `t ∈ Set.Ico 0 T`. -/
theorem systemLieDeriv_eq_of_hasFDerivAt {n : Type*} [Finite n]
    {V : ℝ → EuclideanSpace ℝ n → ℝ}
    {f : ℝ → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    {T t : ℝ} {x : EuclideanSpace ℝ n}
    {L : (ℝ × EuclideanSpace ℝ n) →L[ℝ] ℝ}
    (ht : t ∈ Set.Ico 0 T)
    (hL : HasFDerivAt (Function.uncurry V) L (t, x)) :
    systemLieDeriv V f T t x = L (1, f t x) :=
  systemLieDeriv_eq_of_hasFDerivWithinAt ht hL.hasFDerivWithinAt

private lemma hasDerivAt_const_matrix {l m : Type*} (M : Matrix l m ℝ) (t : ℝ) :
    HasDerivAt (fun _ : ℝ ↦ M) 0 t := by
  simpa using (hasFDerivAt_const M t).hasDerivAt

private lemma hasDerivAt_matrix_apply {l m : Type*} {P : ℝ → Matrix l m ℝ}
    {dP : Matrix l m ℝ} {t : ℝ} (hP : HasDerivAt P dP t) (i : l) (j : m) :
    HasDerivAt (fun s ↦ P s i j) (dP i j) t := by
  have h0 : HasFDerivAt P (ContinuousLinearMap.toSpanSingleton ℝ dP) t := hP
  have h1 := ((hasFDerivAt_iff_isLittleOTVS.mp h0).proj i).proj j
  change HasFDerivAt (fun s ↦ P s i j) (ContinuousLinearMap.toSpanSingleton ℝ (dP i j)) t
  rw [hasFDerivAt_iff_isLittleOTVS]
  simpa using h1

private lemma hasFDerivAt_quadForm_aux {n : Type*} [Fintype n] {g : ℝ → ℝ} {dg : ℝ}
    {P : ℝ → Matrix n n ℝ} {dP : Matrix n n ℝ} {t : ℝ} (x : EuclideanSpace ℝ n)
    (hPsym : (P t).IsSymm) (hg : HasDerivAt g dg t) (hP : HasDerivAt P dP t) :
    HasFDerivAt
      (Function.uncurry fun s (y : EuclideanSpace ℝ n) ↦ g s * (y.ofLp ⬝ᵥ (P s *ᵥ y.ofLp)))
      ((dg * (x.ofLp ⬝ᵥ (P t *ᵥ x.ofLp)) + g t * (x.ofLp ⬝ᵥ (dP *ᵥ x.ofLp))) •
          ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ n) +
        (2 * g t) •
          (innerSL ℝ (WithLp.toLp 2 (P t *ᵥ x.ofLp))).comp
            (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ n)))
      (t, x) := by
  let π₁ : (ℝ × EuclideanSpace ℝ n) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ n)
  let π₂ : (ℝ × EuclideanSpace ℝ n) →L[ℝ] EuclideanSpace ℝ n :=
    ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ n)
  let coord : n → (ℝ × EuclideanSpace ℝ n) →L[ℝ] ℝ := fun i ↦ (EuclideanSpace.proj i).comp π₂
  have hg_f : HasFDerivAt (fun p : ℝ × EuclideanSpace ℝ n ↦ g p.1)
      ((ContinuousLinearMap.toSpanSingleton ℝ dg).comp π₁) (t, x) :=
    hg.hasFDerivAt.comp (t, x) π₁.hasFDerivAt
  have hPij : ∀ i j : n, HasDerivAt (fun s ↦ P s i j) (dP i j) t :=
    fun i j ↦ hasDerivAt_matrix_apply hP i j
  have hP_f : ∀ i j : n, HasFDerivAt (fun p : ℝ × EuclideanSpace ℝ n ↦ P p.1 i j)
      ((ContinuousLinearMap.toSpanSingleton ℝ (dP i j)).comp π₁) (t, x) :=
    fun i j ↦ HasFDerivAt.comp (g := fun s ↦ P s i j) (t, x) (hPij i j).hasFDerivAt π₁.hasFDerivAt
  have hterm : ∀ i j : n,
      HasFDerivAt (fun p : ℝ × EuclideanSpace ℝ n ↦ P p.1 i j * (p.2.ofLp i * p.2.ofLp j))
        (P t i j • (x.ofLp i • coord j + x.ofLp j • coord i) +
          (x.ofLp i * x.ofLp j) • ((ContinuousLinearMap.toSpanSingleton ℝ (dP i j)).comp π₁))
        (t, x) := by
    intro i j
    have hxy : HasFDerivAt (fun p : ℝ × EuclideanSpace ℝ n ↦ p.2.ofLp i * p.2.ofLp j)
        (x.ofLp i • coord j + x.ofLp j • coord i) (t, x) :=
      ((coord i).hasFDerivAt (x := (t, x))).fun_mul ((coord j).hasFDerivAt (x := (t, x)))
    exact (hP_f i j).fun_mul hxy
  have hquad_fn : (fun p : ℝ × EuclideanSpace ℝ n ↦ p.2.ofLp ⬝ᵥ (P p.1 *ᵥ p.2.ofLp)) =
      fun p ↦ ∑ i : n, ∑ j : n, P p.1 i j * (p.2.ofLp i * p.2.ofLp j) := by
    ext p
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hquad : HasFDerivAt (fun p : ℝ × EuclideanSpace ℝ n ↦ p.2.ofLp ⬝ᵥ (P p.1 *ᵥ p.2.ofLp))
      (∑ i : n, ∑ j : n,
        (P t i j • (x.ofLp i • coord j + x.ofLp j • coord i) +
          (x.ofLp i * x.ofLp j) • ((ContinuousLinearMap.toSpanSingleton ℝ (dP i j)).comp π₁)))
      (t, x) := by
    rw [hquad_fn]
    exact HasFDerivAt.fun_sum fun i _ ↦ HasFDerivAt.fun_sum fun j _ ↦ hterm i j
  have hmul : HasFDerivAt
      (Function.uncurry fun s (y : EuclideanSpace ℝ n) ↦ g s * (y.ofLp ⬝ᵥ (P s *ᵥ y.ofLp)))
      (g t •
          ∑ i : n, ∑ j : n,
            (P t i j • (x.ofLp i • coord j + x.ofLp j • coord i) +
              (x.ofLp i * x.ofLp j) •
                ((ContinuousLinearMap.toSpanSingleton ℝ (dP i j)).comp π₁)) +
        (x.ofLp ⬝ᵥ (P t *ᵥ x.ofLp)) • ((ContinuousLinearMap.toSpanSingleton ℝ dg).comp π₁))
      (t, x) := hg_f.fun_mul hquad
  refine hmul.congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v ↦ ?_
  rcases v with ⟨dt, dx⟩
  have hsymm_eval : x.ofLp ⬝ᵥ (P t *ᵥ dx.ofLp) = dx.ofLp ⬝ᵥ (P t *ᵥ x.ofLp) := by
    calc
      x.ofLp ⬝ᵥ (P t *ᵥ dx.ofLp) = (x.ofLp ᵥ* P t) ⬝ᵥ dx.ofLp := Matrix.dotProduct_mulVec _ _ _
      _ = ((P t)ᵀ *ᵥ x.ofLp) ⬝ᵥ dx.ofLp := by rw [Matrix.mulVec_transpose]
      _ = (P t *ᵥ x.ofLp) ⬝ᵥ dx.ofLp := by rw [hPsym.eq]
      _ = dx.ofLp ⬝ᵥ (P t *ᵥ x.ofLp) := dotProduct_comm _ _
  have hinner_eval :
      inner ℝ (WithLp.toLp 2 (P t *ᵥ x.ofLp)) dx = dx.ofLp ⬝ᵥ (P t *ᵥ x.ofLp) := by
    rw [PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial, dotProduct, mul_comm]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', sum_apply,
    ContinuousLinearMap.toSpanSingleton_apply, EuclideanSpace.proj, PiLp.proj_apply,
    smul_eq_mul, innerSL_apply_apply, hinner_eval, π₁, π₂, coord]
  have hsum_dP :
      (∑ i : n, ∑ j : n, x.ofLp i * x.ofLp j * (dt * dP i j)) =
        dt * (x.ofLp ⬝ᵥ (dP *ᵥ x.ofLp)) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hsum_dx :
      (∑ i : n, ∑ j : n, P t i j * (x.ofLp i * dx.ofLp j + x.ofLp j * dx.ofLp i)) =
        2 * (dx.ofLp ⬝ᵥ (P t *ᵥ x.ofLp)) := by
    simp only [mul_add, Finset.sum_add_distrib]
    have h1 : (∑ i : n, ∑ j : n, P t i j * (x.ofLp i * dx.ofLp j)) =
        x.ofLp ⬝ᵥ (P t *ᵥ dx.ofLp) := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    have h2 : (∑ i : n, ∑ j : n, P t i j * (x.ofLp j * dx.ofLp i)) =
        dx.ofLp ⬝ᵥ (P t *ᵥ x.ofLp) := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [h1, h2, hsymm_eval]
    ring
  simp only [Finset.sum_add_distrib]
  rw [hsum_dP, hsum_dx]
  ring

/-- Differentiability at `(t, x)` of a time-varying quadratic Lyapunov function
`(t, x) ↦ g t * (x.ofLp ⬝ᵥ (P t *ᵥ x.ofLp))` when `g` and `P` are differentiable at `t` and
`P t` is symmetric. -/
theorem differentiableAt_quadForm {n : Type*} [Fintype n] {g : ℝ → ℝ} {dg : ℝ}
    {P : ℝ → Matrix n n ℝ} {dP : Matrix n n ℝ} {t : ℝ} (x : EuclideanSpace ℝ n)
    (hPsym : (P t).IsSymm) (hg : HasDerivAt g dg t) (hP : HasDerivAt P dP t) :
    DifferentiableAt ℝ
      (Function.uncurry fun s (y : EuclideanSpace ℝ n) ↦ g s * (y.ofLp ⬝ᵥ (P s *ᵥ y.ofLp)))
      (t, x) :=
  (hasFDerivAt_quadForm_aux x hPsym hg hP).differentiableAt

/-- Explicit formula for `systemLieDeriv` of a time-varying quadratic Lyapunov function
`V t x = g t * (x.ofLp ⬝ᵥ (P t *ᵥ x.ofLp))` when `HasDerivAt g dg t`, `HasDerivAt P dP t`, and
`(P t).IsSymm`. -/
theorem systemLieDeriv_eq_of_quadForm {n : Type*} [Fintype n] {g : ℝ → ℝ} {dg : ℝ}
    {P : ℝ → Matrix n n ℝ} {dP : Matrix n n ℝ}
    (f : ℝ → EuclideanSpace ℝ n → EuclideanSpace ℝ n)
    {T t : ℝ} (ht : t ∈ Set.Ico 0 T) (x : EuclideanSpace ℝ n)
    (hPsym : (P t).IsSymm) (hg : HasDerivAt g dg t) (hP : HasDerivAt P dP t) :
    systemLieDeriv (fun s (y : EuclideanSpace ℝ n) ↦ g s * (y.ofLp ⬝ᵥ (P s *ᵥ y.ofLp))) f T t x =
      dg * (x.ofLp ⬝ᵥ (P t *ᵥ x.ofLp)) + g t * (x.ofLp ⬝ᵥ (dP *ᵥ x.ofLp)) +
        2 * g t * ((f t x).ofLp ⬝ᵥ (P t *ᵥ x.ofLp)) := by
  have hfderiv := hasFDerivAt_quadForm_aux x hPsym hg hP
  rw [systemLieDeriv_eq_of_hasFDerivAt ht hfderiv]
  have hinner :
      inner ℝ (WithLp.toLp 2 (P t *ᵥ x.ofLp)) (f t x) = (f t x).ofLp ⬝ᵥ (P t *ᵥ x.ofLp) := by
    rw [PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial, dotProduct, mul_comm]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul,
    innerSL_apply_apply, hinner]
  ring

end SystemLieDeriv

/-! ### 2. Piecewise-Continuous Integrability, Sublevel Invariance, and Grönwall Comparison -/

section PiecewiseAndGronwall

/-- A piecewise-continuous function into `Set.Ioi 0` on `[0, T)` is strictly positive at every
`t ∈ Set.Ico 0 T`. -/
theorem IsPiecewiseContinuousInto.pos_of_mem_Ico {g : ℝ → ℝ} {T : ℝ}
    (hg : IsPiecewiseContinuousInto g T (Set.Ioi 0)) {t : ℝ} (ht : t ∈ Set.Ico 0 T) :
    0 < g t := by
  obtain ⟨_, K, _, hKJ, hmem, _⟩ := (isPiecewiseContinuousInto_iff.mp hg) t ht
  exact hKJ (hmem t (Set.right_mem_Icc.mpr ht.1))

/-- A piecewise-continuous function into `Set.Iio 0` on `[0, T)` is strictly negative at every
`t ∈ Set.Ico 0 T`. -/
theorem IsPiecewiseContinuousInto.neg_of_mem_Ico {g : ℝ → ℝ} {T : ℝ}
    (hg : IsPiecewiseContinuousInto g T (Set.Iio 0)) {t : ℝ} (ht : t ∈ Set.Ico 0 T) :
    g t < 0 := by
  obtain ⟨_, K, _, hKJ, hmem, _⟩ := (isPiecewiseContinuousInto_iff.mp hg) t ht
  exact hKJ (hmem t (Set.right_mem_Icc.mpr ht.1))

/-- A piecewise-continuous function into `Set.Ioi 0` on `[0, T)` admits a positive uniform lower
bound on every compact prefix `[0, τ] ⊆ [0, T)`. -/
theorem IsPiecewiseContinuousInto.exists_pos_le_on_Icc {g : ℝ → ℝ} {T : ℝ}
    (hg : IsPiecewiseContinuousInto g T (Set.Ioi 0)) {τ : ℝ} (hτ : τ ∈ Set.Ico 0 T) :
    ∃ m > 0, ∀ t ∈ Set.Icc 0 τ, m ≤ g t := by
  obtain ⟨_, K, hK, hKJ, hmem, _⟩ := (isPiecewiseContinuousInto_iff.mp hg) τ hτ
  have hKne : K.Nonempty := ⟨g 0, hmem 0 (Set.left_mem_Icc.mpr hτ.1)⟩
  obtain ⟨m, hmK, hmin⟩ := hK.exists_isMinOn hKne continuousOn_id
  exact ⟨m, hKJ hmK, fun t ht ↦ hmin (hmem t ht)⟩

/-- Every piecewise-continuous function on `[0, T)` is interval integrable on `[0, t]` for every
`t ∈ Set.Ico 0 T`. -/
theorem IsPiecewiseContinuousInto.intervalIntegrable {g : ℝ → ℝ} {T : ℝ} {J : Set ℝ}
    (hg : IsPiecewiseContinuousInto g T J) {t : ℝ} (ht : t ∈ Set.Ico 0 T) :
    IntervalIntegrable g MeasureTheory.volume 0 t := by
  obtain ⟨E, K, hK, _, hmem, hcont⟩ := (isPiecewiseContinuousInto_iff.mp hg) t ht
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1]
  let U : Set ℝ := Set.Ioo 0 t \ (E : Set ℝ)
  have hU_open : IsOpen U := isOpen_Ioo.sdiff E.finite_toSet.isClosed
  have hU_sub : U ⊆ Set.Icc 0 t := fun s hs ↦ Set.Ioo_subset_Icc_self hs.1
  have hcontU : ContinuousOn g U := fun s hs ↦
    (hcont s (hU_sub hs) hs.2).mono hU_sub
  have hU_meas : AEStronglyMeasurable g (MeasureTheory.volume.restrict U) :=
    hcontU.aestronglyMeasurable hU_open.measurableSet
  have hU_ae : U =ᵐ[MeasureTheory.volume] Set.Ioc 0 t := by
    have hdiff_null : MeasureTheory.volume (insert t (E : Set ℝ)) = 0 :=
      (Set.Finite.insert t E.finite_toSet).measure_zero MeasureTheory.volume
    refine (Filter.eventuallyEqSet_iff.mpr ?_).symm
    filter_upwards [MeasureTheory.compl_mem_ae_iff.mpr hdiff_null] with s hs
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, Finset.mem_coe, not_or] at hs
    simp only [Set.mem_Ioc, Set.mem_sdiff, Set.mem_Ioo, Finset.mem_coe, U]
    constructor
    · rintro ⟨hs0, hst⟩
      exact ⟨⟨hs0, lt_of_le_of_ne hst hs.1⟩, hs.2⟩
    · rintro ⟨⟨hs0, hst⟩, _⟩
      exact ⟨hs0, hst.le⟩
  have hIoc_meas : AEStronglyMeasurable g (MeasureTheory.volume.restrict (Set.Ioc 0 t)) := by
    rwa [← MeasureTheory.Measure.restrict_congr_set hU_ae]
  obtain ⟨C, hC⟩ := hK.isBounded.exists_norm_le
  refine IntegrableOn.of_bound measure_Ioc_lt_top hIoc_meas C ?_
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with s hs
  exact hC (g s) (hmem s (Set.Ioc_subset_Icc_self hs))

/-- Every $T$-FTS function is bounded above on `Set.Ico 0 T`. -/
theorem IsFTSFunction.bddAbove_Ico {lam : ℝ → ℝ} {T : ℝ} (h : IsFTSFunction lam T) :
    ∃ B : ℝ, ∀ t ∈ Set.Ico 0 T, lam t ≤ B := by
  obtain ⟨hT, hpc, hbot⟩ := isFTSFunction_iff.mp h
  have hev : {t : ℝ | lam t ≤ 0} ∈ nhdsWithin T (Set.Iio T) := hbot (Filter.Iic_mem_atBot 0)
  rw [Metric.mem_nhdsWithin_iff] at hev
  obtain ⟨r, hr_pos, hr⟩ := hev
  set a : ℝ := T - r / 2 with ha_def
  have haT : a < T := by linarith [ha_def]
  have ha : ∀ t ∈ Set.Ico a T, lam t ≤ 0 := by
    intro t ht
    refine hr ⟨?_, ht.2⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr ht.2)]
    linarith [ht.1, ha_def]
  let τ : ℝ := max 0 a
  have hτ : τ ∈ Set.Ico 0 T := ⟨le_max_left 0 a, max_lt hT haT⟩
  obtain ⟨_, K, hK, _, hmem, _⟩ := (isPiecewiseContinuousInto_iff.mp hpc) τ hτ
  have hKne : K.Nonempty := ⟨lam 0, hmem 0 (Set.left_mem_Icc.mpr hτ.1)⟩
  obtain ⟨M, _, hM⟩ := hK.exists_isMaxOn hKne continuousOn_id
  refine ⟨max M 0, fun t ht ↦ ?_⟩
  rcases le_or_gt t τ with htτ | hτt
  · exact (hM (hmem t ⟨ht.1, htτ⟩)).trans (le_max_left M 0)
  · have hta : t ∈ Set.Ico a T := ⟨(le_max_right 0 a).trans hτt.le, ht.2⟩
    exact (ha t hta).trans (le_max_right M 0)

/-- **Forward sublevel invariance on `[0, T)`**: if `0 < c`, `w` has derivative `dw` within
`Set.Ico 0 T`, `μ < 0` on `Set.Ico 0 T`, `w t ≤ c → dw t ≤ μ t * w t`, and `w 0 ≤ c`, then
`w t ≤ c` for all `t ∈ Set.Ico 0 T`. -/
theorem le_of_hasDerivWithinAt_le_mul_of_neg {w dw μ : ℝ → ℝ} {T c : ℝ}
    (hc : 0 < c)
    (hw : ∀ t ∈ Set.Ico 0 T, HasDerivWithinAt w (dw t) (Set.Ico 0 T) t)
    (hμ : ∀ t ∈ Set.Ico 0 T, μ t < 0)
    (hle : ∀ t ∈ Set.Ico 0 T, w t ≤ c → dw t ≤ μ t * w t)
    (hw0 : w 0 ≤ c) {t : ℝ} (ht : t ∈ Set.Ico 0 T) :
    w t ≤ c := by
  by_contra hgt
  push Not at hgt
  let S : Set ℝ := {s ∈ Set.Icc 0 t | w s ≤ c}
  have hS_ne : S.Nonempty := ⟨0, ⟨⟨le_rfl, ht.1⟩, hw0⟩⟩
  have hS_bdd : BddAbove S := ⟨t, fun _ hs ↦ hs.1.2⟩
  have hw_cont : ContinuousOn w (Set.Icc 0 t) :=
    fun s hs ↦ (hw s ⟨hs.1, hs.2.trans_lt ht.2⟩).continuousWithinAt.mono
      (Set.Icc_subset_Ico_right ht.2)
  have hS_closed : IsClosed S :=
    hw_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  let tstar : ℝ := sSup S
  have htstar_mem : tstar ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
  have htstar_lt : tstar < t := by
    refine lt_of_le_of_ne htstar_mem.1.2 ?_
    intro heq
    rw [heq] at htstar_mem
    linarith [htstar_mem.2]
  have htstar_Ico : tstar ∈ Set.Ico 0 T := ⟨htstar_mem.1.1, htstar_lt.trans ht.2⟩
  have hgt_right : ∀ s ∈ Set.Ioc tstar t, c < w s := by
    intro s hs
    by_contra hs_le
    push Not at hs_le
    have hs_mem : s ∈ S := ⟨⟨htstar_mem.1.1.trans hs.1.le, hs.2⟩, hs_le⟩
    exact (le_csSup hS_bdd hs_mem).not_gt hs.1
  have hne_bot : (nhdsWithin tstar (Set.Ioc tstar t)).NeBot := by
    refine mem_closure_iff_nhdsWithin_neBot.mp ?_
    rw [closure_Ioc htstar_lt.ne]
    exact ⟨le_rfl, htstar_lt.le⟩
  have htstar_eq : w tstar = c := by
    refine le_antisymm htstar_mem.2 ?_
    have hlim : Filter.Tendsto w (nhdsWithin tstar (Set.Ioc tstar t)) (nhds (w tstar)) :=
      (hw_cont tstar htstar_mem.1).mono_left
        (nhdsWithin_mono tstar fun _ hs ↦ ⟨htstar_mem.1.1.trans hs.1.le, hs.2⟩)
    have hev : ∀ᶠ s in nhdsWithin tstar (Set.Ioc tstar t), c ≤ w s :=
      Filter.eventually_of_mem self_mem_nhdsWithin fun s hs ↦ (hgt_right s hs).le
    exact ge_of_tendsto hlim hev
  have hderiv_nonneg : 0 ≤ dw tstar := by
    have hIoc_sub : Set.Ioc tstar t ⊆ Set.Ico 0 T :=
      fun s hs ↦ ⟨htstar_mem.1.1.trans hs.1.le, hs.2.trans_lt ht.2⟩
    have hw_Ioc : HasDerivWithinAt w (dw tstar) (Set.Ioc tstar t) tstar :=
      (hw tstar htstar_Ico).mono hIoc_sub
    have hslope_tendsto :
        Filter.Tendsto (slope w tstar) (nhdsWithin tstar (Set.Ioc tstar t)) (nhds (dw tstar)) :=
      (hasDerivWithinAt_iff_tendsto_slope' (by simp)).mp hw_Ioc
    have hev_pos : ∀ᶠ s in nhdsWithin tstar (Set.Ioc tstar t), 0 ≤ slope w tstar s := by
      filter_upwards [self_mem_nhdsWithin] with s hs
      rw [slope_def_field, htstar_eq]
      exact div_nonneg (sub_nonneg.mpr (hgt_right s hs).le) (sub_pos.mpr hs.1).le
    exact ge_of_tendsto hslope_tendsto hev_pos
  have hderiv_neg : dw tstar < 0 := by
    have hle_mu := hle tstar htstar_Ico htstar_mem.2
    rw [htstar_eq] at hle_mu
    exact hle_mu.trans_lt (mul_neg_of_neg_of_pos (hμ tstar htstar_Ico) hc)
  linarith

private lemma antitone_end_of_hasDerivWithinAt_nonpos_finite
    (E : Finset ℝ) :
    ∀ k : ℕ, ∀ a b : ℝ, ∀ z dz : ℝ → ℝ,
      a ≤ b →
      (E.filter (fun s ↦ s ∈ Set.Ioo a b)).card ≤ k →
      ContinuousOn z (Set.Icc a b) →
      (∀ s ∈ Set.Ioo a b, s ∉ (E : Set ℝ) →
        HasDerivWithinAt z (dz s) (Set.Ioo a b) s ∧ dz s ≤ 0) →
      z b ≤ z a := by
  intro k
  induction k with
  | zero =>
    intro a b z dz hab hcard hz_cont hderiv
    have hno_exc : ∀ s ∈ Set.Ioo a b, s ∉ (E : Set ℝ) := by
      intro s hs hsE
      have hmem : s ∈ E.filter (fun u ↦ u ∈ Set.Ioo a b) := Finset.mem_filter.mpr ⟨hsE, hs⟩
      have hpos : 0 < (E.filter (fun u ↦ u ∈ Set.Ioo a b)).card := Finset.card_pos.mpr ⟨s, hmem⟩
      omega
    have hanti : AntitoneOn z (Set.Icc a b) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b) hz_cont (f' := dz) ?_ ?_
      · intro s hs
        rw [interior_Icc] at hs ⊢
        exact (hderiv s hs (hno_exc s hs)).1
      · intro s hs
        rw [interior_Icc] at hs
        exact (hderiv s hs (hno_exc s hs)).2
    exact hanti (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab) hab
  | succ k ih =>
    intro a b z dz hab hcard hz_cont hderiv
    by_cases hne : (E.filter (fun s ↦ s ∈ Set.Ioo a b)).Nonempty
    · let m : ℝ := (E.filter (fun s ↦ s ∈ Set.Ioo a b)).min' hne
      have hm_mem : m ∈ E.filter (fun s ↦ s ∈ Set.Ioo a b) := Finset.min'_mem _ hne
      have hm_Ioo : m ∈ Set.Ioo a b := (Finset.mem_filter.mp hm_mem).2
      have hleft_card : (E.filter (fun s ↦ s ∈ Set.Ioo a m)).card ≤ 0 := by
        rw [Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro s hsE hsIoo
        have hs_mem : s ∈ E.filter (fun u ↦ u ∈ Set.Ioo a b) :=
          Finset.mem_filter.mpr ⟨hsE, ⟨hsIoo.1, hsIoo.2.trans hm_Ioo.2⟩⟩
        have hle := Finset.min'_le _ _ hs_mem
        exact (not_le_of_gt hsIoo.2) hle
      have hzm_le : z m ≤ z a := by
        refine ih a m z dz hm_Ioo.1.le (hleft_card.trans (Nat.zero_le k))
          (hz_cont.mono (Set.Icc_subset_Icc_right hm_Ioo.2.le)) ?_
        intro s hs hsE
        have hs' : s ∈ Set.Ioo a b := ⟨hs.1, hs.2.trans hm_Ioo.2⟩
        exact ⟨(hderiv s hs' hsE).1.mono (Set.Ioo_subset_Ioo_right hm_Ioo.2.le),
          (hderiv s hs' hsE).2⟩
      have hright_ssub :
          E.filter (fun s ↦ s ∈ Set.Ioo m b) ⊂ E.filter (fun s ↦ s ∈ Set.Ioo a b) := by
        rw [Finset.ssubset_iff_of_subset]
        · refine ⟨m, hm_mem, ?_⟩
          intro hm'
          exact (lt_irrefl m) (Finset.mem_filter.mp hm').2.1
        · intro s hs
          have hs' := Finset.mem_filter.mp hs
          exact Finset.mem_filter.mpr ⟨hs'.1, ⟨hm_Ioo.1.trans hs'.2.1, hs'.2.2⟩⟩
      have hright_card : (E.filter (fun s ↦ s ∈ Set.Ioo m b)).card ≤ k := by
        have hlt := Finset.card_lt_card hright_ssub
        omega
      have hzb_le : z b ≤ z m := by
        refine ih m b z dz hm_Ioo.2.le hright_card
          (hz_cont.mono (Set.Icc_subset_Icc_left hm_Ioo.1.le)) ?_
        intro s hs hsE
        have hs' : s ∈ Set.Ioo a b := ⟨hm_Ioo.1.trans hs.1, hs.2⟩
        exact ⟨(hderiv s hs' hsE).1.mono (Set.Ioo_subset_Ioo_left hm_Ioo.1.le),
          (hderiv s hs' hsE).2⟩
      exact hzb_le.trans hzm_le
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      have hno_exc : ∀ s ∈ Set.Ioo a b, s ∉ (E : Set ℝ) := by
        intro s hs hsE
        have hmem : s ∈ E.filter (fun u ↦ u ∈ Set.Ioo a b) := Finset.mem_filter.mpr ⟨hsE, hs⟩
        rw [hne] at hmem
        simp at hmem
      have hanti : AntitoneOn z (Set.Icc a b) := by
        refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b) hz_cont (f' := dz) ?_ ?_
        · intro s hs
          rw [interior_Icc] at hs ⊢
          exact (hderiv s hs (hno_exc s hs)).1
        · intro s hs
          rw [interior_Icc] at hs
          exact (hderiv s hs (hno_exc s hs)).2
      exact hanti (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab) hab

/-- **Upper Grönwall comparison on `[0, T)`**: if `μ` is piecewise continuous on `[0, T)` and `w`
satisfies `dw t ≤ μ t * w t` within `Set.Ico 0 T`, then
`w t ≤ Real.exp (∫ s in (0 : ℝ)..t, μ s) * w 0` for all `t ∈ Set.Ico 0 T`. -/
theorem le_exp_integral_mul_of_hasDerivWithinAt_le {w dw μ : ℝ → ℝ} {T : ℝ}
    (hμ : IsPiecewiseContinuousInto μ T Set.univ)
    (hw : ∀ t ∈ Set.Ico 0 T, HasDerivWithinAt w (dw t) (Set.Ico 0 T) t)
    (hle : ∀ t ∈ Set.Ico 0 T, dw t ≤ μ t * w t) {t : ℝ} (ht : t ∈ Set.Ico 0 T) :
    w t ≤ Real.exp (∫ s in (0 : ℝ)..t, μ s) * w 0 := by
  obtain ⟨E, _, _, _, _, hμ_cont⟩ := (isPiecewiseContinuousInto_iff.mp hμ) t ht
  have hμ_int : IntervalIntegrable μ MeasureTheory.volume 0 t := hμ.intervalIntegrable ht
  let I : ℝ → ℝ := fun s ↦ ∫ u in (0 : ℝ)..s, μ u
  let z : ℝ → ℝ := fun s ↦ Real.exp (-I s) * w s
  have hI_cont : ContinuousOn I (Set.Icc 0 t) := by
    have hcont := intervalIntegral.continuousOn_primitive_interval' hμ_int
      (Set.left_mem_uIcc (a := 0) (b := t))
    rwa [Set.uIcc_of_le ht.1] at hcont
  have hw_cont : ContinuousOn w (Set.Icc 0 t) :=
    fun s hs ↦ (hw s ⟨hs.1, hs.2.trans_lt ht.2⟩).continuousWithinAt.mono
      (Set.Icc_subset_Ico_right ht.2)
  have hz_cont : ContinuousOn z (Set.Icc 0 t) :=
    (Real.continuous_exp.comp_continuousOn hI_cont.neg).mul hw_cont
  let U : Set ℝ := Set.Ioo 0 t \ (E : Set ℝ)
  have hU_open : IsOpen U := isOpen_Ioo.sdiff E.finite_toSet.isClosed
  have hU_sub : U ⊆ Set.Icc 0 t := fun s hs ↦ Set.Ioo_subset_Icc_self hs.1
  have hcontU : ContinuousOn μ U := fun s hs ↦
    (hμ_cont s (hU_sub hs) hs.2).mono hU_sub
  have hU_meas : ∀ s ∈ U, StronglyMeasurableAtFilter μ (𝓝 s) MeasureTheory.volume :=
    hcontU.stronglyMeasurableAtFilter hU_open
  have hz_le : z t ≤ z 0 := by
    refine antitone_end_of_hasDerivWithinAt_nonpos_finite E
      (E.filter (fun s ↦ s ∈ Set.Ioo 0 t)).card 0 t z
      (fun s ↦ Real.exp (-I s) * (dw s - μ s * w s)) ht.1 le_rfl hz_cont ?_
    intro s hs hsE
    have hsU : s ∈ U := ⟨hs, hsE⟩
    have hs_int : IntervalIntegrable μ MeasureTheory.volume 0 s :=
      hμ_int.mono_set (by
        rw [Set.uIcc_of_le ht.1, Set.uIcc_of_le hs.1.le]
        exact Set.Icc_subset_Icc_right hs.2.le)
    have hμ_contAt : ContinuousAt μ s :=
      (hμ_cont s (Set.Ioo_subset_Icc_self hs) hsE).continuousAt (Icc_mem_nhds hs.1 hs.2)
    have hI_deriv : HasDerivAt I (μ s) s :=
      intervalIntegral.integral_hasDerivAt_right hs_int (hU_meas s hsU) hμ_contAt
    have hw_deriv : HasDerivAt w (dw s) s :=
      (hw s ⟨hs.1.le, hs.2.trans ht.2⟩).hasDerivAt
        (mem_nhds_iff.mpr ⟨Set.Ioo 0 t,
          Set.Ioo_subset_Ico_self.trans (Set.Ico_subset_Ico_right ht.2.le), isOpen_Ioo, hs⟩)
    have hz_deriv : HasDerivAt z (Real.exp (-I s) * (dw s - μ s * w s)) s := by
      have h1 := ((hI_deriv.neg).exp).mul hw_deriv
      refine h1.congr_deriv ?_
      simp only [Pi.neg_apply]
      ring
    have hz_nonpos : Real.exp (-I s) * (dw s - μ s * w s) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
        (sub_nonpos.mpr (hle s ⟨hs.1.le, hs.2.trans ht.2⟩))
    exact ⟨hz_deriv.hasDerivWithinAt, hz_nonpos⟩
  have hz0 : z 0 = w 0 := by simp [z, I]
  rw [hz0] at hz_le
  have hexp_mul := mul_le_mul_of_nonneg_left hz_le (Real.exp_pos (I t)).le
  have hcancel : Real.exp (I t) * z t = w t := by
    dsimp only [z]
    rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  rwa [hcancel] at hexp_mul

/-- **Lower Grönwall comparison on `[0, T)`**: if `ν` is piecewise continuous on `[0, T)` and `w`
satisfies `ν t * w t ≤ dw t` within `Set.Ico 0 T`, then
`Real.exp (∫ s in (0 : ℝ)..t, ν s) * w 0 ≤ w t` for all `t ∈ Set.Ico 0 T`. -/
theorem exp_integral_mul_le_of_hasDerivWithinAt_ge {w dw ν : ℝ → ℝ} {T : ℝ}
    (hν : IsPiecewiseContinuousInto ν T Set.univ)
    (hw : ∀ t ∈ Set.Ico 0 T, HasDerivWithinAt w (dw t) (Set.Ico 0 T) t)
    (hge : ∀ t ∈ Set.Ico 0 T, ν t * w t ≤ dw t) {t : ℝ} (ht : t ∈ Set.Ico 0 T) :
    Real.exp (∫ s in (0 : ℝ)..t, ν s) * w 0 ≤ w t := by
  have hneg := le_exp_integral_mul_of_hasDerivWithinAt_le hν
    (fun s hs ↦ show HasDerivWithinAt (fun u ↦ -w u) (-dw s) (Set.Ico 0 T) s from (hw s hs).neg)
    (fun s hs ↦ by linarith [hge s hs]) ht
  linarith

end PiecewiseAndGronwall

/-! ### 3. Global Lower Bound and Repaired Lemma 3 (`\label{lemmaefts}`) -/

section LyapunovFTSTheorem

variable {n : Type*} [Fintype n]

/-- Global lower state-norm comparison (`line 400` of `\label{lemmaefts}`) without requiring
`0 < c` or `V 0 (x 0) ≤ c`. -/
theorem lower_norm_bound_of_lyapunov
    {f : ℝ → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    {V : ℝ → EuclideanSpace ℝ n → ℝ}
    {v₁ v₂ : ℝ → ℝ} {κ₁ κ₂ ν : ℝ → ℝ} {T : ℝ}
    (hκ₁ : IsPiecewiseContinuousInto κ₁ T (Set.Ioi 0))
    (hκ₂ : IsPiecewiseContinuousInto κ₂ T (Set.Ioi 0))
    (hν : IsPiecewiseContinuousInto ν T Set.univ)
    (hV : ∀ t ∈ Set.Ico 0 T, ∀ x : EuclideanSpace ℝ n,
      DifferentiableWithinAt ℝ (Function.uncurry V) (Set.Ico 0 T ×ˢ Set.univ) (t, x))
    (hsandwich : ∀ t ∈ Set.Ico 0 T, ∀ x : EuclideanSpace ℝ n,
      κ₁ t * v₁ ‖x‖ ≤ V t x ∧ V t x ≤ κ₂ t * v₂ ‖x‖)
    (hlower : ∀ t ∈ Set.Ico 0 T, ∀ x : EuclideanSpace ℝ n,
      ν t * V t x ≤ systemLieDeriv V f T t x)
    {x : ℝ → EuclideanSpace ℝ n} (hx : IsTrajectoryOn f T x)
    {t : ℝ} (ht : t ∈ Set.Ico 0 T) :
    (κ₁ 0 / κ₂ t) * Real.exp (∫ s in (0 : ℝ)..t, ν s) * v₁ ‖x 0‖ ≤ v₂ ‖x t‖ := by
  have ht0 : (0 : ℝ) ∈ Set.Ico 0 T := ⟨le_rfl, ht.1.trans_lt ht.2⟩
  have hκ₁0 : 0 < κ₁ 0 := hκ₁.pos_of_mem_Ico ht0
  have hκ₂t : 0 < κ₂ t := hκ₂.pos_of_mem_Ico ht
  have hw_deriv : ∀ s ∈ Set.Ico 0 T,
      HasDerivWithinAt (fun u ↦ V u (x u)) (systemLieDeriv V f T s (x s)) (Set.Ico 0 T) s :=
    fun s hs ↦ hasDerivWithinAt_comp_trajectory hx (fun u hu ↦ hV u hu (x u)) hs
  have hgron := exp_integral_mul_le_of_hasDerivWithinAt_ge hν hw_deriv
    (fun s hs ↦ hlower s hs (x s)) ht
  have hV0 : κ₁ 0 * v₁ ‖x 0‖ ≤ V 0 (x 0) := (hsandwich 0 ht0 (x 0)).1
  have hVt : V t (x t) ≤ κ₂ t * v₂ ‖x t‖ := (hsandwich t ht (x t)).2
  have hexp_pos : 0 < Real.exp (∫ s in (0 : ℝ)..t, ν s) := Real.exp_pos _
  have hcomb : κ₁ 0 * Real.exp (∫ s in (0 : ℝ)..t, ν s) * v₁ ‖x 0‖ ≤ κ₂ t * v₂ ‖x t‖ := by
    calc
      κ₁ 0 * Real.exp (∫ s in (0 : ℝ)..t, ν s) * v₁ ‖x 0‖ =
          Real.exp (∫ s in (0 : ℝ)..t, ν s) * (κ₁ 0 * v₁ ‖x 0‖) := by ring
      _ ≤ Real.exp (∫ s in (0 : ℝ)..t, ν s) * V 0 (x 0) :=
          mul_le_mul_of_nonneg_left hV0 hexp_pos.le
      _ ≤ V t (x t) := hgron
      _ ≤ κ₂ t * v₂ ‖x t‖ := hVt
  rw [mul_assoc, div_mul_eq_mul_div, div_le_iff₀ hκ₂t]
  linarith [hcomb]

/-- Nonvanishing of nonzero trajectories under the lower Lyapunov differential inequality
`\eqref{eqzb26}` and sandwich condition `\eqref{eqzb25}`. -/
theorem ne_zero_of_lyapunov_lower
    {f : ℝ → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    {V : ℝ → EuclideanSpace ℝ n → ℝ}
    {v₁ v₂ : ℝ → ℝ} {κ₁ κ₂ ν : ℝ → ℝ} {T : ℝ}
    (hv₁ : ODE.IsClassK v₁) (hv₂ : ODE.IsClassK v₂)
    (hκ₁ : IsPiecewiseContinuousInto κ₁ T (Set.Ioi 0))
    (hκ₂ : IsPiecewiseContinuousInto κ₂ T (Set.Ioi 0))
    (hν : IsPiecewiseContinuousInto ν T Set.univ)
    (hV : ∀ t ∈ Set.Ico 0 T, ∀ x : EuclideanSpace ℝ n,
      DifferentiableWithinAt ℝ (Function.uncurry V) (Set.Ico 0 T ×ˢ Set.univ) (t, x))
    (hsandwich : ∀ t ∈ Set.Ico 0 T, ∀ x : EuclideanSpace ℝ n,
      κ₁ t * v₁ ‖x‖ ≤ V t x ∧ V t x ≤ κ₂ t * v₂ ‖x‖)
    (hlower : ∀ t ∈ Set.Ico 0 T, ∀ x : EuclideanSpace ℝ n,
      ν t * V t x ≤ systemLieDeriv V f T t x)
    {x : ℝ → EuclideanSpace ℝ n} (hx : IsTrajectoryOn f T x) (hx0 : x 0 ≠ 0)
    {t : ℝ} (ht : t ∈ Set.Ico 0 T) :
    x t ≠ 0 := by
  have ht0 : (0 : ℝ) ∈ Set.Ico 0 T := ⟨le_rfl, ht.1.trans_lt ht.2⟩
  have hκ₁0 : 0 < κ₁ 0 := hκ₁.pos_of_mem_Ico ht0
  have hκ₂t : 0 < κ₂ t := hκ₂.pos_of_mem_Ico ht
  have hv₁_pos : 0 < v₁ ‖x 0‖ := hv₁.pos (norm_pos_iff.mpr hx0)
  have hlb := lower_norm_bound_of_lyapunov hκ₁ hκ₂ hν hV hsandwich hlower hx ht
  have hpos : 0 < v₂ ‖x t‖ :=
    lt_of_lt_of_le (mul_pos (mul_pos (div_pos hκ₁0 hκ₂t) (Real.exp_pos _)) hv₁_pos) hlb
  intro hxt0
  have hv₂0 : v₂ ‖x t‖ = 0 := by
    rw [hxt0, norm_zero]
    exact (ODE.isClassK_iff.mp hv₂).2.1
  linarith

/-- **Time-varying Lyapunov exact $T$-FTS criterion** (`\label{lemmaefts}`, lines 382–402,
repaired with explicit `0 < c`, differentiability of `Function.uncurry V`, and restriction of the
upper state-norm bound to initial states in the sublevel set `{x | V 0 x ≤ c}`). -/
theorem isExactFiniteTimeStable_of_lyapunov
    {f : ℝ → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    {V : ℝ → EuclideanSpace ℝ n → ℝ}
    {v₁ v₂ : ℝ → ℝ} {κ₁ κ₂ ν μ : ℝ → ℝ} {T c : ℝ}
    (hT : 0 < T)
    (hf0 : ∀ t ∈ Set.Ico 0 T, f t 0 = 0)
    (hc : 0 < c)
    (hv₁ : ODE.IsClassK v₁) (hv₂ : ODE.IsClassK v₂)
    (hκ₁ : IsPiecewiseContinuousInto κ₁ T (Set.Ioi 0))
    (hκ₂ : IsPiecewiseContinuousInto κ₂ T (Set.Ioi 0))
    (hν : IsPiecewiseContinuousInto ν T Set.univ)
    (hμ : IsPiecewiseContinuousInto μ T (Set.Iio 0))
    (hV : ∀ t ∈ Set.Ico 0 T, ∀ x : EuclideanSpace ℝ n,
      DifferentiableWithinAt ℝ (Function.uncurry V) (Set.Ico 0 T ×ˢ Set.univ) (t, x))
    (hsandwich : ∀ t ∈ Set.Ico 0 T, ∀ x : EuclideanSpace ℝ n,
      κ₁ t * v₁ ‖x‖ ≤ V t x ∧ V t x ≤ κ₂ t * v₂ ‖x‖)
    (hlower : ∀ t ∈ Set.Ico 0 T, ∀ x : EuclideanSpace ℝ n,
      ν t * V t x ≤ systemLieDeriv V f T t x)
    (hupper : ∀ t ∈ Set.Ico 0 T, ∀ x : EuclideanSpace ℝ n,
      V t x ≤ c → systemLieDeriv V f T t x ≤ μ t * V t x)
    (hfts : IsFTSFunction (fun t ↦ (∫ s in (0 : ℝ)..t, μ s) - Real.log (κ₁ t)) T) :
    IsExactFiniteTimeStable f T {x | V 0 x ≤ c} ∧
      (∀ x : ℝ → EuclideanSpace ℝ n, IsTrajectoryOn f T x → V 0 (x 0) ≤ c →
        ∀ t ∈ Set.Ico 0 T,
          v₁ ‖x t‖ ≤ (κ₂ 0 / κ₁ t) * Real.exp (∫ s in (0 : ℝ)..t, μ s) * v₂ ‖x 0‖) ∧
      (∀ x : ℝ → EuclideanSpace ℝ n, IsTrajectoryOn f T x →
        ∀ t ∈ Set.Ico 0 T,
          (κ₁ 0 / κ₂ t) * Real.exp (∫ s in (0 : ℝ)..t, ν s) * v₁ ‖x 0‖ ≤ v₂ ‖x t‖) := by
  have ht0 : (0 : ℝ) ∈ Set.Ico 0 T := ⟨le_rfl, hT⟩
  have hκ₂0 : 0 < κ₂ 0 := hκ₂.pos_of_mem_Ico ht0
  have hupper_bound : ∀ x : ℝ → EuclideanSpace ℝ n, IsTrajectoryOn f T x → V 0 (x 0) ≤ c →
      ∀ t ∈ Set.Ico 0 T,
        v₁ ‖x t‖ ≤ (κ₂ 0 / κ₁ t) * Real.exp (∫ s in (0 : ℝ)..t, μ s) * v₂ ‖x 0‖ := by
    intro x hx hx0 t ht
    have hw_deriv : ∀ s ∈ Set.Ico 0 T,
        HasDerivWithinAt (fun u ↦ V u (x u)) (systemLieDeriv V f T s (x s)) (Set.Ico 0 T) s :=
      fun s hs ↦ hasDerivWithinAt_comp_trajectory hx (fun u hu ↦ hV u hu (x u)) hs
    have hsublevel : ∀ s ∈ Set.Ico 0 T, V s (x s) ≤ c := fun s hs ↦
      le_of_hasDerivWithinAt_le_mul_of_neg hc hw_deriv (fun u hu ↦ hμ.neg_of_mem_Ico hu)
        (fun u hu hVu ↦ hupper u hu (x u) hVu) hx0 hs
    have hgron := le_exp_integral_mul_of_hasDerivWithinAt_le (hμ.mono (Set.subset_univ _))
      hw_deriv (fun s hs ↦ hupper s hs (x s) (hsublevel s hs)) ht
    have hκ₁t : 0 < κ₁ t := hκ₁.pos_of_mem_Ico ht
    have hVt : κ₁ t * v₁ ‖x t‖ ≤ V t (x t) := (hsandwich t ht (x t)).1
    have hV0 : V 0 (x 0) ≤ κ₂ 0 * v₂ ‖x 0‖ := (hsandwich 0 ht0 (x 0)).2
    have hexp_pos : 0 < Real.exp (∫ s in (0 : ℝ)..t, μ s) := Real.exp_pos _
    have hcomb : κ₁ t * v₁ ‖x t‖ ≤ κ₂ 0 * Real.exp (∫ s in (0 : ℝ)..t, μ s) * v₂ ‖x 0‖ := by
      calc
        κ₁ t * v₁ ‖x t‖ ≤ V t (x t) := hVt
        _ ≤ Real.exp (∫ s in (0 : ℝ)..t, μ s) * V 0 (x 0) := hgron
        _ ≤ Real.exp (∫ s in (0 : ℝ)..t, μ s) * (κ₂ 0 * v₂ ‖x 0‖) :=
            mul_le_mul_of_nonneg_left hV0 hexp_pos.le
        _ = κ₂ 0 * Real.exp (∫ s in (0 : ℝ)..t, μ s) * v₂ ‖x 0‖ := by ring
    rw [mul_assoc, div_mul_eq_mul_div, le_div_iff₀' hκ₁t]
    nlinarith
  have hrho_eq : ∀ t ∈ Set.Ico 0 T,
      (κ₂ 0 / κ₁ t) * Real.exp (∫ s in (0 : ℝ)..t, μ s) =
        κ₂ 0 * Real.exp ((∫ s in (0 : ℝ)..t, μ s) - Real.log (κ₁ t)) := by
    intro t ht
    have hκ₁t : 0 < κ₁ t := hκ₁.pos_of_mem_Ico ht
    rw [Real.exp_sub, Real.exp_log hκ₁t]
    ring
  have hlyap : IsLyapunovStableOn f T := by
    rw [isLyapunovStableOn_iff]
    intro ε hε
    obtain ⟨B, hB⟩ := hfts.bddAbove_Ico
    have hv₁ε : 0 < v₁ ε := hv₁.pos hε
    let η : ℝ := min (c / (2 * κ₂ 0)) (v₁ ε / (2 * κ₂ 0 * Real.exp B))
    have hη_pos : 0 < η := lt_min (div_pos hc (by positivity))
      (div_pos hv₁ε (by positivity))
    have hv₂_cont0 : ContinuousWithinAt v₂ (Set.Ici 0) 0 :=
      (ODE.isClassK_iff.mp hv₂).1 0 self_mem_Ici
    have hv₂0 : v₂ 0 = 0 := (ODE.isClassK_iff.mp hv₂).2.1
    have hv₂_lt : ∀ᶠ s in nhdsWithin 0 (Set.Ici 0), v₂ s < η :=
      hv₂_cont0 (Iio_mem_nhds (by rwa [hv₂0]))
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hv₂_lt
    obtain ⟨δ, hδ_pos, hδ⟩ := hv₂_lt
    refine ⟨δ, hδ_pos, fun x hx hx0 t ht ↦ ?_⟩
    have hnorm0_mem : ‖x 0‖ ∈ Set.Ici (0 : ℝ) := norm_nonneg _
    have hdist0 : dist ‖x 0‖ 0 < δ := by
      simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hx0
    have hv₂_x0 : v₂ ‖x 0‖ < η := hδ hdist0 hnorm0_mem
    have hVx0 : V 0 (x 0) ≤ c := by
      have hV0_le : V 0 (x 0) ≤ κ₂ 0 * v₂ ‖x 0‖ := (hsandwich 0 ht0 (x 0)).2
      have hv₂_c : v₂ ‖x 0‖ < c / (2 * κ₂ 0) := lt_of_lt_of_le hv₂_x0 (min_le_left _ _)
      have hmul : κ₂ 0 * v₂ ‖x 0‖ < κ₂ 0 * (c / (2 * κ₂ 0)) :=
        mul_lt_mul_of_pos_left hv₂_c hκ₂0
      have hhalf : κ₂ 0 * (c / (2 * κ₂ 0)) = c / 2 := by
        field_simp [hκ₂0.ne']
      linarith
    have hub := hupper_bound x hx hVx0 t ht
    rw [hrho_eq t ht] at hub
    have hexp_le : Real.exp ((∫ s in (0 : ℝ)..t, μ s) - Real.log (κ₁ t)) ≤ Real.exp B :=
      Real.exp_le_exp.mpr (hB t ht)
    have hv₂_eps : v₂ ‖x 0‖ < v₁ ε / (2 * κ₂ 0 * Real.exp B) :=
      lt_of_lt_of_le hv₂_x0 (min_le_right _ _)
    have hv₁_xt_lt : v₁ ‖x t‖ < v₁ ε := by
      calc
        v₁ ‖x t‖ ≤ κ₂ 0 * Real.exp ((∫ s in (0 : ℝ)..t, μ s) - Real.log (κ₁ t)) * v₂ ‖x 0‖ := hub
        _ ≤ κ₂ 0 * Real.exp B * v₂ ‖x 0‖ := by
            have h1 : κ₂ 0 * Real.exp ((∫ s in (0 : ℝ)..t, μ s) - Real.log (κ₁ t)) ≤
                κ₂ 0 * Real.exp B := mul_le_mul_of_nonneg_left hexp_le hκ₂0.le
            exact mul_le_mul_of_nonneg_right h1 (hv₂.nonneg (norm_nonneg _))
        _ < κ₂ 0 * Real.exp B * (v₁ ε / (2 * κ₂ 0 * Real.exp B)) := by
            refine mul_lt_mul_of_pos_left hv₂_eps (mul_pos hκ₂0 (Real.exp_pos B))
        _ = v₁ ε / 2 := by
            have hne : κ₂ 0 * Real.exp B ≠ 0 := (mul_pos hκ₂0 (Real.exp_pos B)).ne'
            field_simp [hne]
        _ < v₁ ε := half_lt_self hv₁ε
    exact ((ODE.isClassK_iff.mp hv₁).2.2.lt_iff_lt (norm_nonneg _) hε.le).mp hv₁_xt_lt
  have htend : ∀ x : ℝ → EuclideanSpace ℝ n, IsTrajectoryOn f T x → V 0 (x 0) ≤ c →
      Filter.Tendsto (fun t ↦ ‖x t‖) (nhdsWithin T (Set.Iio T)) (nhds 0) := by
    intro x hx hx0
    have hbot : Filter.Tendsto (fun t ↦ (∫ s in (0 : ℝ)..t, μ s) - Real.log (κ₁ t))
        (nhdsWithin T (Set.Iio T)) Filter.atBot :=
      (isFTSFunction_iff.mp hfts).2.2
    have hexp_tend : Filter.Tendsto
        (fun t ↦ κ₂ 0 * Real.exp ((∫ s in (0 : ℝ)..t, μ s) - Real.log (κ₁ t)) * v₂ ‖x 0‖)
        (nhdsWithin T (Set.Iio T)) (nhds 0) := by
      have h0 := (Real.tendsto_exp_atBot.comp hbot).const_mul (κ₂ 0) |>.mul_const (v₂ ‖x 0‖)
      simpa using h0
    have hv₁_tend : Filter.Tendsto (fun t ↦ v₁ ‖x t‖) (nhdsWithin T (Set.Iio T)) (nhds 0) := by
      refine squeeze_zero' ?_ ?_ hexp_tend
      · exact Filter.Eventually.of_forall fun t ↦ hv₁.nonneg (norm_nonneg _)
      · filter_upwards [Ico_mem_nhdsLT hT] with t ht
        rw [← hrho_eq t ht]
        exact hupper_bound x hx hx0 t ht
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hv₁ε : 0 < v₁ ε := hv₁.pos hε
    filter_upwards [hv₁_tend (Iio_mem_nhds hv₁ε)] with t ht
    have hnorm_lt : ‖x t‖ < ε :=
      ((ODE.isClassK_iff.mp hv₁).2.2.lt_iff_lt (norm_nonneg _) hε.le).mp ht
    simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hnorm_lt
  refine ⟨?_, hupper_bound, fun x hx t ht ↦
    lower_norm_bound_of_lyapunov hκ₁ hκ₂ hν hV hsandwich hlower hx ht⟩
  rw [isExactFiniteTimeStable_iff, isFiniteTimeStable_iff]
  refine ⟨⟨hT, hf0, hlyap, fun x hx hx0 ↦ htend x hx hx0⟩, fun x hx hx0 t ht ↦ ?_⟩
  exact ne_zero_of_lyapunov_lower hv₁ hv₂ hκ₁ hκ₂ hν hV hsandwich hlower hx hx0 ht

end LyapunovFTSTheorem

/-! ### 4. Counterexamples on `EuclideanSpace ℝ (Fin 1)` -/

section Counterexamples

private lemma norm_sq_eq_dotProduct_one {m : Type*} [Fintype m] [DecidableEq m]
    (x : EuclideanSpace ℝ m) :
    ‖x‖ ^ 2 = x.ofLp ⬝ᵥ ((1 : Matrix m m ℝ) *ᵥ x.ofLp) := by
  rw [Matrix.one_mulVec, EuclideanSpace.norm_sq_eq]
  simp only [dotProduct, Real.norm_eq_abs, sq_abs]
  simp only [sq]

/-! #### Counterexample A (`c = 0` fails Lyapunov stability / exact $T$-FTS) -/

/-- Vector field $f(t, x) = \frac{2}{1 - t} x$ on `EuclideanSpace ℝ (Fin 1)` for Counterexample A.
-/
noncomputable def counterexampleAField (t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    EuclideanSpace ℝ (Fin 1) :=
  (2 / (1 - t)) • x

/-- Definitional expansion of `Papers.«arxiv-2609.07281».counterexampleAField`. -/
theorem counterexampleAField_def (t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    counterexampleAField t x = (2 / (1 - t)) • x := rfl

/-- Pointwise evaluation of `Papers.«arxiv-2609.07281».counterexampleAField`. -/
@[simp, grind =]
theorem counterexampleAField_apply (t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    counterexampleAField t x = (2 / (1 - t)) • x := rfl

/-- Quadratic Lyapunov candidate $V(t, x) = \|x\|^2$ on `EuclideanSpace ℝ (Fin 1)` for
Counterexample A. -/
noncomputable def counterexampleALyap (_t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  ‖x‖ ^ 2

/-- Definitional expansion of `Papers.«arxiv-2609.07281».counterexampleALyap`. -/
theorem counterexampleALyap_def (t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    counterexampleALyap t x = ‖x‖ ^ 2 := rfl

/-- Pointwise evaluation of `Papers.«arxiv-2609.07281».counterexampleALyap`. -/
@[simp, grind =]
theorem counterexampleALyap_apply (t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    counterexampleALyap t x = ‖x‖ ^ 2 := rfl

/-- All hypotheses of Lemma 3 except `0 < c` hold for Counterexample A (`T = 1`, `c = 0`,
`f t x = (2 / (1 - t)) • x`, `V t x = ‖x‖ ^ 2`, `κ₁ = κ₂ = 1`, `ν t = 4 / (1 - t)`,
`μ t = -1 / (1 - t)`). -/
theorem counterexampleA_satisfies_hypotheses :
    (0 : ℝ) < 1 ∧
      (∀ t ∈ Set.Ico (0 : ℝ) 1, counterexampleAField t 0 = 0) ∧
      ODE.IsClassK (fun s : ℝ ↦ s ^ 2) ∧
      IsPiecewiseContinuousInto (fun _ : ℝ ↦ (1 : ℝ)) 1 (Set.Ioi 0) ∧
      IsPiecewiseContinuousInto (fun t : ℝ ↦ 4 / (1 - t)) 1 Set.univ ∧
      IsPiecewiseContinuousInto (fun t : ℝ ↦ -1 / (1 - t)) 1 (Set.Iio 0) ∧
      (∀ t ∈ Set.Ico (0 : ℝ) 1, ∀ x : EuclideanSpace ℝ (Fin 1),
        DifferentiableWithinAt ℝ (Function.uncurry counterexampleALyap)
          (Set.Ico (0 : ℝ) 1 ×ˢ Set.univ) (t, x)) ∧
      (∀ t ∈ Set.Ico (0 : ℝ) 1, ∀ x : EuclideanSpace ℝ (Fin 1),
        (1 : ℝ) * ‖x‖ ^ 2 ≤ counterexampleALyap t x ∧
          counterexampleALyap t x ≤ (1 : ℝ) * ‖x‖ ^ 2) ∧
      (∀ t ∈ Set.Ico (0 : ℝ) 1, ∀ x : EuclideanSpace ℝ (Fin 1),
        (4 / (1 - t)) * counterexampleALyap t x ≤
          systemLieDeriv counterexampleALyap counterexampleAField 1 t x) ∧
      (∀ t ∈ Set.Ico (0 : ℝ) 1, ∀ x : EuclideanSpace ℝ (Fin 1),
        counterexampleALyap t x ≤ 0 →
          systemLieDeriv counterexampleALyap counterexampleAField 1 t x ≤
            (-1 / (1 - t)) * counterexampleALyap t x) ∧
      IsFTSFunction
        (fun t : ℝ ↦ (∫ s in (0 : ℝ)..t, (-1 / (1 - s))) - Real.log 1) 1 := by
  have hf0 : ∀ t ∈ Set.Ico (0 : ℝ) 1, counterexampleAField t 0 = 0 := by
    intro t _
    simp
  have hκ₁ : IsPiecewiseContinuousInto (fun _ : ℝ ↦ (1 : ℝ)) 1 (Set.Ioi 0) :=
    ContinuousOn.isPiecewiseContinuousInto continuousOn_const fun _ _ ↦ by norm_num
  have hν : IsPiecewiseContinuousInto (fun t : ℝ ↦ 4 / (1 - t)) 1 Set.univ := by
    refine ContinuousOn.isPiecewiseContinuousInto ?_ fun _ _ ↦ Set.mem_univ _
    exact continuousOn_const.div (continuousOn_const.sub continuousOn_id)
      fun t ht ↦ sub_ne_zero.mpr ht.2.ne'
  have hμ : IsPiecewiseContinuousInto (fun t : ℝ ↦ -1 / (1 - t)) 1 (Set.Iio 0) := by
    refine ContinuousOn.isPiecewiseContinuousInto ?_ fun t ht ↦ ?_
    · exact continuousOn_const.div (continuousOn_const.sub continuousOn_id)
        fun t ht ↦ sub_ne_zero.mpr ht.2.ne'
    · exact div_neg_of_neg_of_pos (by norm_num) (sub_pos.mpr ht.2)
  have hV_eq : Function.uncurry counterexampleALyap =
      Function.uncurry fun (_ : ℝ) (y : EuclideanSpace ℝ (Fin 1)) ↦
        (1 : ℝ) * (y.ofLp ⬝ᵥ ((1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ y.ofLp)) := by
    ext ⟨t, y⟩
    simp [norm_sq_eq_dotProduct_one]
  have hdiff : ∀ t ∈ Set.Ico (0 : ℝ) 1, ∀ x : EuclideanSpace ℝ (Fin 1),
      DifferentiableWithinAt ℝ (Function.uncurry counterexampleALyap)
        (Set.Ico (0 : ℝ) 1 ×ˢ Set.univ) (t, x) := by
    intro t _ x
    rw [hV_eq]
    exact (differentiableAt_quadForm (g := fun _ ↦ (1 : ℝ))
      (P := fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) x Matrix.isSymm_one
      (hasDerivAt_const t (1 : ℝ))
      (hasDerivAt_const_matrix (1 : Matrix (Fin 1) (Fin 1) ℝ) t)).differentiableWithinAt
  have hlie_eq : ∀ t ∈ Set.Ico (0 : ℝ) 1, ∀ x : EuclideanSpace ℝ (Fin 1),
      systemLieDeriv counterexampleALyap counterexampleAField 1 t x = (4 / (1 - t)) * ‖x‖ ^ 2 := by
    intro t ht x
    have hcgr := systemLieDeriv_congr (V₁ := counterexampleALyap)
      (V₂ := fun _ y ↦ (1 : ℝ) * (y.ofLp ⬝ᵥ ((1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ y.ofLp)))
      counterexampleAField ht x fun _ _ y ↦ by simp [norm_sq_eq_dotProduct_one]
    rw [hcgr, systemLieDeriv_eq_of_quadForm counterexampleAField ht x Matrix.isSymm_one
      (hasDerivAt_const t (1 : ℝ))
      (hasDerivAt_const_matrix (1 : Matrix (Fin 1) (Fin 1) ℝ) t)]
    rw [EuclideanSpace.norm_sq_eq]
    simp only [zero_mul, Matrix.zero_mulVec, zero_add, Matrix.one_mulVec,
      counterexampleAField_apply, dotProduct, Finset.univ_unique, Fin.default_eq_zero,
      Fin.isValue, Finset.sum_singleton, PiLp.smul_apply, Pi.zero_apply, smul_eq_mul,
      Real.norm_eq_abs, sq_abs]
    ring
  have hsand : ∀ t ∈ Set.Ico (0 : ℝ) 1, ∀ x : EuclideanSpace ℝ (Fin 1),
      (1 : ℝ) * ‖x‖ ^ 2 ≤ counterexampleALyap t x ∧
        counterexampleALyap t x ≤ (1 : ℝ) * ‖x‖ ^ 2 := by
    intro t _ x
    simp
  have hlower : ∀ t ∈ Set.Ico (0 : ℝ) 1, ∀ x : EuclideanSpace ℝ (Fin 1),
      (4 / (1 - t)) * counterexampleALyap t x ≤
        systemLieDeriv counterexampleALyap counterexampleAField 1 t x := by
    intro t ht x
    rw [hlie_eq t ht x, counterexampleALyap_apply]
  have hupper : ∀ t ∈ Set.Ico (0 : ℝ) 1, ∀ x : EuclideanSpace ℝ (Fin 1),
      counterexampleALyap t x ≤ 0 →
        systemLieDeriv counterexampleALyap counterexampleAField 1 t x ≤
          (-1 / (1 - t)) * counterexampleALyap t x := by
    intro t ht x hx0
    have hV0 : counterexampleALyap t x = 0 :=
      le_antisymm hx0 (by simp [counterexampleALyap_apply])
    have hx_norm0 : ‖x‖ ^ 2 = 0 := by simpa [counterexampleALyap_apply] using hV0
    rw [hlie_eq t ht x, hV0, hx_norm0, mul_zero, mul_zero]
  have hfts : IsFTSFunction
      (fun t : ℝ ↦ (∫ s in (0 : ℝ)..t, (-1 / (1 - s))) - Real.log 1) 1 := by
    have hint_eq : ∀ t ∈ Set.Ico (0 : ℝ) 1,
        (∫ s in (0 : ℝ)..t, (-1 / (1 - s))) - Real.log 1 = Real.log (1 - t) := by
      intro t ht
      have hderiv : ∀ s ∈ Set.uIcc 0 t,
          HasDerivAt (fun u ↦ Real.log (1 - u)) (-1 / (1 - s)) s := by
        intro s hs
        rw [Set.uIcc_of_le ht.1] at hs
        have hpos : 0 < 1 - s := sub_pos.mpr (hs.2.trans_lt ht.2)
        have h1 : HasDerivAt (fun u ↦ 1 - u) (-1) s := (hasDerivAt_id s).const_sub (1 : ℝ)
        have h2 := h1.log hpos.ne'
        refine h2.congr_deriv ?_
        ring
      have hint : IntervalIntegrable (fun s : ℝ ↦ -1 / (1 - s)) MeasureTheory.volume 0 t := by
        refine ContinuousOn.intervalIntegrable ?_
        rw [Set.uIcc_of_le ht.1]
        exact continuousOn_const.div (continuousOn_const.sub continuousOn_id)
          fun s hs ↦ (sub_pos.mpr (hs.2.trans_lt ht.2)).ne'
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, sub_zero, Real.log_one,
        sub_zero, sub_zero]
    rw [isFTSFunction_iff]
    refine ⟨zero_lt_one, ?_, ?_⟩
    · have hcont : ContinuousOn (fun t ↦ Real.log (1 - t)) (Set.Ico 0 1) :=
        fun t ht ↦ (ContinuousAt.log (continuousAt_const.sub continuousAt_id)
          (sub_pos.mpr ht.2).ne').continuousWithinAt
      exact ContinuousOn.isPiecewiseContinuousInto (hcont.congr fun t ht ↦ hint_eq t ht)
        fun _ _ ↦ Set.mem_univ _
    · have hlog_bot :
          Filter.Tendsto (fun t : ℝ ↦ Real.log (1 - t))
            (nhdsWithin 1 (Set.Iio 1)) Filter.atBot := by
        have hsub : Filter.Tendsto (fun t : ℝ ↦ 1 - t) (nhdsWithin 1 (Set.Iio 1))
            (nhdsWithin 0 (Set.Ioi 0)) := by
          rw [tendsto_nhdsWithin_iff]
          refine ⟨?_, ?_⟩
          · have hc : Filter.Tendsto (fun t : ℝ ↦ 1 - t) (𝓝 (1 : ℝ)) (𝓝 (1 - 1)) :=
              (continuous_const.sub continuous_id).continuousAt.tendsto
            simpa using hc.mono_left nhdsWithin_le_nhds
          · filter_upwards [self_mem_nhdsWithin] with t ht
            exact sub_pos.mpr ht
        exact Real.tendsto_log_nhdsGT_zero.comp hsub
      refine hlog_bot.congr' ?_
      filter_upwards [Ico_mem_nhdsLT zero_lt_one] with t ht
      exact (hint_eq t ht).symm
  exact ⟨zero_lt_one, hf0, isClassK_sq, hκ₁, hν, hμ, hdiff, hsand, hlower, hupper, hfts⟩

/-- Counterexample A (`c = 0`) fails Lyapunov stability on `[0, 1)`. -/
theorem not_isLyapunovStableOn_counterexampleA :
    ¬ IsLyapunovStableOn counterexampleAField 1 := by
  rw [isLyapunovStableOn_iff]
  intro hstab
  obtain ⟨δ, hδ_pos, hδ⟩ := hstab 1 zero_lt_one
  let x₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ δ / 2)
  let x : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ ((1 - t) ^ 2)⁻¹ • x₀
  have hx_traj : IsTrajectoryOn counterexampleAField 1 x := by
    rw [isTrajectoryOn_iff]
    intro t ht
    have hne : 1 - t ≠ 0 := (sub_pos.mpr ht.2).ne'
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := (hasDerivAt_id t).const_sub (1 : ℝ)
    have hsq : HasDerivAt (fun s : ℝ ↦ (1 - s) ^ 2) (2 * (1 - t) ^ (2 - 1) * (-1)) t :=
      h1.fun_pow 2
    have hpow' : HasDerivAt (fun s : ℝ ↦ ((1 - s) ^ 2)⁻¹)
        ((2 / (1 - t)) * ((1 - t) ^ 2)⁻¹) t := by
      refine (hsq.inv (pow_ne_zero 2 hne)).congr_deriv ?_
      simp only [Nat.add_one_sub_one, pow_one]
      field_simp [hne]
    have hsmul : HasDerivAt x (((2 / (1 - t)) * ((1 - t) ^ 2)⁻¹) • x₀) t :=
      hpow'.smul_const x₀
    refine hsmul.hasDerivWithinAt.congr_deriv ?_
    simp only [counterexampleAField_apply, x, smul_smul]
  have hx0_norm : ‖x 0‖ < δ := by
    have hx0_eq : x 0 = x₀ := by simp [x]
    rw [hx0_eq, EuclideanSpace.norm_eq]
    simp only [x₀, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
      Real.norm_eq_abs, sq_abs, Real.sqrt_sq (by linarith : 0 ≤ δ / 2)]
    linarith
  let K : ℝ := max 2 (4 / δ)
  have hK2 : 2 ≤ K := le_max_left 2 (4 / δ)
  have hKδ : 4 / δ ≤ K := le_max_right 2 (4 / δ)
  have hK_pos : 0 < K := lt_of_lt_of_le (by norm_num) hK2
  let t : ℝ := 1 - K⁻¹
  have ht_Ico : t ∈ Set.Ico (0 : ℝ) 1 := by
    refine ⟨?_, ?_⟩
    · have hKinv_le : K⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
      linarith
    · have hKinv_pos : 0 < K⁻¹ := inv_pos.mpr hK_pos
      linarith
  have hxt_lt : ‖x t‖ < 1 := hδ x hx_traj hx0_norm t ht_Ico
  have hxt_ge : 1 ≤ ‖x t‖ := by
    have hx₀_norm : ‖x₀‖ = δ / 2 := by
      rw [EuclideanSpace.norm_eq]
      simp only [x₀, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
        Real.norm_eq_abs, sq_abs]
      exact Real.sqrt_sq (by linarith : 0 ≤ δ / 2)
    have h1t : 1 - t = K⁻¹ := by simp [t]
    rw [show x t = ((1 - t) ^ 2)⁻¹ • x₀ from rfl, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (sq_nonneg _)), h1t, inv_pow, inv_inv, hx₀_norm]
    have hKsq : 8 / δ ≤ K ^ 2 := by
      calc
        8 / δ = 2 * (4 / δ) := by ring
        _ ≤ K * K := mul_le_mul hK2 hKδ (by positivity) hK_pos.le
        _ = K ^ 2 := by ring
    have hmul : (8 / δ) * (δ / 2) ≤ K ^ 2 * (δ / 2) :=
      mul_le_mul_of_nonneg_right hKsq (by positivity)
    have hval : (8 / δ) * (δ / 2) = 4 := by
      field_simp [hδ_pos.ne']
      norm_num
    rw [hval] at hmul
    linarith
  linarith

/-- Counterexample A (`c = 0`) fails exact $1$-FTS on the zero sublevel set. -/
theorem not_isExactFiniteTimeStable_counterexampleA :
    ¬ IsExactFiniteTimeStable counterexampleAField 1 {x | counterexampleALyap 0 x ≤ 0} := by
  intro h
  rw [isExactFiniteTimeStable_iff, isFiniteTimeStable_iff] at h
  exact not_isLyapunovStableOn_counterexampleA h.1.2.2.1

/-! #### Counterexample B (`c = 4 > 0`, Theorem 2 closed-loop system) -/

/-- State matrix $A = 0$ on `Fin 1` for Counterexample B. -/
def counterexampleBA : Matrix (Fin 1) (Fin 1) ℝ := 0

/-- Definitional expansion of `Papers.«arxiv-2609.07281».counterexampleBA`. -/
@[simp, grind =]
theorem counterexampleBA_def : counterexampleBA = 0 := rfl

/-- Input matrix $B = 1$ on `Fin 1` for Counterexample B. -/
def counterexampleBB : Matrix (Fin 1) (Fin 1) ℝ := 1

/-- Definitional expansion of `Papers.«arxiv-2609.07281».counterexampleBB`. -/
@[simp, grind =]
theorem counterexampleBB_def : counterexampleBB = 1 := rfl

/-- Time-varying high-gain schedule $\gamma(t) = \frac{3}{3 - t}$ for $T = 3, \gamma_0 = 1$. -/
noncomputable def counterexampleBGamma (t : ℝ) : ℝ := 3 / (3 - t)

/-- Definitional expansion of `Papers.«arxiv-2609.07281».counterexampleBGamma`. -/
theorem counterexampleBGamma_def (t : ℝ) : counterexampleBGamma t = 3 / (3 - t) := rfl

/-- Closed-loop controller $U(t, x) = -\gamma(t) x$ on `EuclideanSpace ℝ (Fin 1)` for
Counterexample B. -/
noncomputable def counterexampleBController (t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    EuclideanSpace ℝ (Fin 1) :=
  -(counterexampleBGamma t) • x

/-- Definitional expansion of `Papers.«arxiv-2609.07281».counterexampleBController`. -/
theorem counterexampleBController_def (t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    counterexampleBController t x = -(counterexampleBGamma t) • x := rfl

/-- Saturated closed-loop vector field for Counterexample B. -/
noncomputable def counterexampleBField :
    ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
  closedLoopField counterexampleBA counterexampleBB counterexampleBController

/-- Definitional expansion of `Papers.«arxiv-2609.07281».counterexampleBField`. -/
theorem counterexampleBField_def :
    counterexampleBField =
      closedLoopField counterexampleBA counterexampleBB counterexampleBController := rfl

/-- Pointwise evaluation of `Papers.«arxiv-2609.07281».counterexampleBField`:
`counterexampleBField t x = stdSaturation (-(counterexampleBGamma t) • x)`. -/
@[simp, grind =]
theorem counterexampleBField_apply (t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    counterexampleBField t x = stdSaturation (-(counterexampleBGamma t) • x) := by
  rw [counterexampleBField_def, closedLoopField_apply, counterexampleBA, counterexampleBB,
    Matrix.zero_mulVec, Matrix.one_mulVec]
  ext i
  simp [counterexampleBController_def]

/-- Quadratic Lyapunov function $V(t, x) = 4 \gamma(t)^2 \|x\|^2$ for Counterexample B. -/
noncomputable def counterexampleBLyap (t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  4 * (counterexampleBGamma t) ^ 2 * ‖x‖ ^ 2

/-- Definitional expansion of `Papers.«arxiv-2609.07281».counterexampleBLyap`. -/
theorem counterexampleBLyap_def (t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    counterexampleBLyap t x = 4 * (counterexampleBGamma t) ^ 2 * ‖x‖ ^ 2 := rfl

/-- Pointwise evaluation of `Papers.«arxiv-2609.07281».counterexampleBLyap`. -/
@[simp, grind =]
theorem counterexampleBLyap_apply (t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    counterexampleBLyap t x = 4 * (counterexampleBGamma t) ^ 2 * ‖x‖ ^ 2 := rfl

/-- Explicit closed-loop trajectory $x(t) = 4 - t$ on `EuclideanSpace ℝ (Fin 1)` for
Counterexample B. -/
noncomputable def counterexampleBTraj (t : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ ↦ 4 - t)

/-- Definitional expansion of `Papers.«arxiv-2609.07281».counterexampleBTraj`. -/
theorem counterexampleBTraj_def (t : ℝ) :
    counterexampleBTraj t = WithLp.toLp 2 (fun _ ↦ 4 - t) := rfl

/-- `(counterexampleBA, counterexampleBB)` satisfies the closed left-half-plane controllability
standing assumption `Papers.«arxiv-2609.07281».IsControllableClosedLHP`. -/
theorem counterexampleB_isControllableClosedLHP :
    IsControllableClosedLHP counterexampleBA counterexampleBB := by
  rw [isControllableClosedLHP_iff]
  refine ⟨?_, ?_⟩
  · rw [Matrix.isControllable_iff, Submodule.eq_top_iff']
    intro v
    have hmem := Matrix.mulVec_mem_reachableSubmodule counterexampleBA counterexampleBB v
    simpa [counterexampleBB] using hmem
  · intro μ hμ
    rw [mem_eigenvalueMultiset_iff_aeval_charpoly] at hμ
    have hchar : counterexampleBA.charpoly = Polynomial.X := by
      simp [counterexampleBA, Matrix.charpoly_zero]
    rw [hchar, Polynomial.aeval_X] at hμ
    simp [hμ]

private lemma hasDerivAt_counterexampleBGamma {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) 3) :
    HasDerivAt counterexampleBGamma ((counterexampleBGamma t) ^ 2 / 3) t := by
  have hne : 3 - t ≠ 0 := (sub_pos.mpr ht.2).ne'
  have h1 : HasDerivAt (fun s : ℝ ↦ 3 - s) (-1) t := (hasDerivAt_id t).const_sub (3 : ℝ)
  have hdiv : HasDerivAt (fun s : ℝ ↦ 3 / (3 - s)) ((0 * (3 - t) - 3 * (-1)) / (3 - t) ^ 2) t :=
    (hasDerivAt_const t (3 : ℝ)).div h1 hne
  refine hdiv.congr_deriv ?_
  simp only [counterexampleBGamma_def]
  field_simp [hne]
  ring

private lemma counterexampleBGamma_ge_one {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) 3) :
    1 ≤ counterexampleBGamma t := by
  rw [counterexampleBGamma_def, one_le_div (sub_pos.mpr ht.2)]
  linarith [ht.1]

/-- All hypotheses of Lemma 3 (including `0 < c` with `c = 4`) hold for Counterexample B. -/
theorem counterexampleB_satisfies_hypotheses :
    (0 : ℝ) < 3 ∧
      (∀ t ∈ Set.Ico (0 : ℝ) 3, counterexampleBField t 0 = 0) ∧
      (0 : ℝ) < 4 ∧
      ODE.IsClassK (fun s : ℝ ↦ s ^ 2) ∧
      IsPiecewiseContinuousInto (fun _ : ℝ ↦ (4 : ℝ)) 3 (Set.Ioi 0) ∧
      IsPiecewiseContinuousInto (fun t : ℝ ↦ 4 * (counterexampleBGamma t) ^ 2) 3 (Set.Ioi 0) ∧
      IsPiecewiseContinuousInto (fun t : ℝ ↦ -2 * counterexampleBGamma t) 3 Set.univ ∧
      IsPiecewiseContinuousInto (fun t : ℝ ↦ -(1 / 3) * counterexampleBGamma t) 3 (Set.Iio 0) ∧
      (∀ t ∈ Set.Ico (0 : ℝ) 3, ∀ x : EuclideanSpace ℝ (Fin 1),
        DifferentiableWithinAt ℝ (Function.uncurry counterexampleBLyap)
          (Set.Ico (0 : ℝ) 3 ×ˢ Set.univ) (t, x)) ∧
      (∀ t ∈ Set.Ico (0 : ℝ) 3, ∀ x : EuclideanSpace ℝ (Fin 1),
        (4 : ℝ) * ‖x‖ ^ 2 ≤ counterexampleBLyap t x ∧
          counterexampleBLyap t x ≤ (4 * (counterexampleBGamma t) ^ 2) * ‖x‖ ^ 2) ∧
      (∀ t ∈ Set.Ico (0 : ℝ) 3, ∀ x : EuclideanSpace ℝ (Fin 1),
        (-2 * counterexampleBGamma t) * counterexampleBLyap t x ≤
          systemLieDeriv counterexampleBLyap counterexampleBField 3 t x) ∧
      (∀ t ∈ Set.Ico (0 : ℝ) 3, ∀ x : EuclideanSpace ℝ (Fin 1),
        counterexampleBLyap t x ≤ 4 →
          systemLieDeriv counterexampleBLyap counterexampleBField 3 t x ≤
            (-(1 / 3) * counterexampleBGamma t) * counterexampleBLyap t x) ∧
      IsFTSFunction
        (fun t : ℝ ↦ (∫ s in (0 : ℝ)..t, (-(1 / 3) * counterexampleBGamma s)) - Real.log 4) 3 := by
  have hf0 : ∀ t ∈ Set.Ico (0 : ℝ) 3, counterexampleBField t 0 = 0 := by
    intro t _
    simp
  have hκ₁ : IsPiecewiseContinuousInto (fun _ : ℝ ↦ (4 : ℝ)) 3 (Set.Ioi 0) :=
    ContinuousOn.isPiecewiseContinuousInto continuousOn_const fun _ _ ↦ by norm_num
  have hγ_cont : ContinuousOn counterexampleBGamma (Set.Ico 0 3) :=
    continuousOn_const.div (continuousOn_const.sub continuousOn_id)
      fun t ht ↦ (sub_pos.mpr ht.2).ne'
  have hκ₂ :
      IsPiecewiseContinuousInto (fun t : ℝ ↦ 4 * (counterexampleBGamma t) ^ 2) 3 (Set.Ioi 0) :=
    ContinuousOn.isPiecewiseContinuousInto (continuousOn_const.mul (hγ_cont.pow 2)) fun t ht ↦ by
      have hγ_pos : 0 < counterexampleBGamma t :=
        zero_lt_one.trans_le (counterexampleBGamma_ge_one ht)
      change 0 < 4 * (counterexampleBGamma t) ^ 2
      positivity
  have hν : IsPiecewiseContinuousInto (fun t : ℝ ↦ -2 * counterexampleBGamma t) 3 Set.univ :=
    ContinuousOn.isPiecewiseContinuousInto (continuousOn_const.mul hγ_cont)
      fun _ _ ↦ Set.mem_univ _
  have hμ :
      IsPiecewiseContinuousInto (fun t : ℝ ↦ -(1 / 3) * counterexampleBGamma t) 3 (Set.Iio 0) :=
    ContinuousOn.isPiecewiseContinuousInto (continuousOn_const.mul hγ_cont) fun t ht ↦ by
      have hge := counterexampleBGamma_ge_one ht
      change -(1 / 3) * counterexampleBGamma t < 0
      nlinarith
  have hV_eq : Function.uncurry counterexampleBLyap =
      Function.uncurry fun s (y : EuclideanSpace ℝ (Fin 1)) ↦
        (4 * (counterexampleBGamma s) ^ 2) *
          (y.ofLp ⬝ᵥ ((1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ y.ofLp)) := by
    ext ⟨t, y⟩
    simp [norm_sq_eq_dotProduct_one]
  have hdiff : ∀ t ∈ Set.Ico (0 : ℝ) 3, ∀ x : EuclideanSpace ℝ (Fin 1),
      DifferentiableWithinAt ℝ (Function.uncurry counterexampleBLyap)
        (Set.Ico (0 : ℝ) 3 ×ˢ Set.univ) (t, x) := by
    intro t ht x
    rw [hV_eq]
    have hg : HasDerivAt (fun s : ℝ ↦ 4 * (counterexampleBGamma s) ^ 2)
        (4 * (2 * counterexampleBGamma t * ((counterexampleBGamma t) ^ 2 / 3))) t := by
      simpa using ((hasDerivAt_counterexampleBGamma ht).fun_pow 2).const_mul 4
    exact (differentiableAt_quadForm (g := fun s ↦ 4 * (counterexampleBGamma s) ^ 2)
      (P := fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) x Matrix.isSymm_one hg
      (hasDerivAt_const_matrix (1 : Matrix (Fin 1) (Fin 1) ℝ) t)).differentiableWithinAt
  have hlie_eq : ∀ t ∈ Set.Ico (0 : ℝ) 3, ∀ x : EuclideanSpace ℝ (Fin 1),
      systemLieDeriv counterexampleBLyap counterexampleBField 3 t x =
        (8 / 3) * (counterexampleBGamma t) ^ 3 * (x.ofLp 0) ^ 2 -
          8 * (counterexampleBGamma t) ^ 2 *
            (x.ofLp 0 * scalarSat (counterexampleBGamma t * x.ofLp 0)) := by
    intro t ht x
    have hcgr := systemLieDeriv_congr (V₁ := counterexampleBLyap)
      (V₂ := fun s y ↦ (4 * (counterexampleBGamma s) ^ 2) *
        (y.ofLp ⬝ᵥ ((1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ y.ofLp)))
      counterexampleBField ht x fun _ _ y ↦ by simp [norm_sq_eq_dotProduct_one]
    have hg : HasDerivAt (fun s : ℝ ↦ 4 * (counterexampleBGamma s) ^ 2)
        (4 * (2 * counterexampleBGamma t * ((counterexampleBGamma t) ^ 2 / 3))) t := by
      simpa using ((hasDerivAt_counterexampleBGamma ht).fun_pow 2).const_mul 4
    rw [hcgr, systemLieDeriv_eq_of_quadForm counterexampleBField ht x Matrix.isSymm_one hg
      (hasDerivAt_const_matrix (1 : Matrix (Fin 1) (Fin 1) ℝ) t)]
    simp only [Matrix.zero_mulVec, Matrix.one_mulVec, counterexampleBField_apply,
      stdSaturation_ofLp_apply, PiLp.smul_apply, smul_eq_mul, neg_mul, scalarSat_neg, dotProduct,
      Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton, Pi.zero_apply]
    ring
  have hsand : ∀ t ∈ Set.Ico (0 : ℝ) 3, ∀ x : EuclideanSpace ℝ (Fin 1),
      (4 : ℝ) * ‖x‖ ^ 2 ≤ counterexampleBLyap t x ∧
        counterexampleBLyap t x ≤ (4 * (counterexampleBGamma t) ^ 2) * ‖x‖ ^ 2 := by
    intro t ht x
    have hge := counterexampleBGamma_ge_one ht
    have hsq : 1 ≤ (counterexampleBGamma t) ^ 2 := by nlinarith
    refine ⟨?_, le_rfl⟩
    rw [counterexampleBLyap_apply]
    nlinarith [sq_nonneg ‖x‖]
  have hlower : ∀ t ∈ Set.Ico (0 : ℝ) 3, ∀ x : EuclideanSpace ℝ (Fin 1),
      (-2 * counterexampleBGamma t) * counterexampleBLyap t x ≤
        systemLieDeriv counterexampleBLyap counterexampleBField 3 t x := by
    intro t ht x
    rw [hlie_eq t ht x, counterexampleBLyap_apply, EuclideanSpace.norm_sq_eq]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
      Real.norm_eq_abs, sq_abs]
    have hγ_pos : 0 ≤ counterexampleBGamma t :=
      (zero_lt_one.trans_le (counterexampleBGamma_ge_one ht)).le
    have hsat := mul_scalarSat_le_mul_sq hγ_pos (x.ofLp 0)
    have hmul : 8 * (counterexampleBGamma t) ^ 2 *
        (x.ofLp 0 * scalarSat (counterexampleBGamma t * x.ofLp 0)) ≤
        8 * (counterexampleBGamma t) ^ 2 * (counterexampleBGamma t * (x.ofLp 0) ^ 2) :=
      mul_le_mul_of_nonneg_left hsat (by positivity)
    nlinarith [mul_nonneg (pow_nonneg hγ_pos 3) (sq_nonneg (x.ofLp 0))]
  have hupper : ∀ t ∈ Set.Ico (0 : ℝ) 3, ∀ x : EuclideanSpace ℝ (Fin 1),
      counterexampleBLyap t x ≤ 4 →
        systemLieDeriv counterexampleBLyap counterexampleBField 3 t x ≤
          (-(1 / 3) * counterexampleBGamma t) * counterexampleBLyap t x := by
    intro t ht x hx4
    rw [hlie_eq t ht x, counterexampleBLyap_apply, EuclideanSpace.norm_sq_eq]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
      Real.norm_eq_abs, sq_abs]
    rw [counterexampleBLyap_apply, EuclideanSpace.norm_sq_eq] at hx4
    simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
      Real.norm_eq_abs, sq_abs] at hx4
    have hsq_le : (counterexampleBGamma t * x.ofLp 0) ^ 2 ≤ 1 := by nlinarith
    have habs_le : |counterexampleBGamma t * x.ofLp 0| ≤ 1 := by
      rw [← sq_le_one_iff_abs_le_one]
      exact hsq_le
    rw [scalarSat_of_abs_le_one habs_le]
    have hγ_pos : 0 ≤ counterexampleBGamma t :=
      (zero_lt_one.trans_le (counterexampleBGamma_ge_one ht)).le
    nlinarith [mul_nonneg (pow_nonneg hγ_pos 3) (sq_nonneg (x.ofLp 0))]
  have hfts : IsFTSFunction
      (fun t : ℝ ↦ (∫ s in (0 : ℝ)..t, (-(1 / 3) * counterexampleBGamma s)) - Real.log 4) 3 := by
    have hint_eq : ∀ t ∈ Set.Ico (0 : ℝ) 3,
        (∫ s in (0 : ℝ)..t, (-(1 / 3) * counterexampleBGamma s)) - Real.log 4 =
          Real.log (3 - t) - Real.log 3 - Real.log 4 := by
      intro t ht
      have hderiv : ∀ s ∈ Set.uIcc 0 t,
          HasDerivAt (fun u ↦ Real.log (3 - u)) (-(1 / 3) * counterexampleBGamma s) s := by
        intro s hs
        rw [Set.uIcc_of_le ht.1] at hs
        have hpos : 0 < 3 - s := sub_pos.mpr (hs.2.trans_lt ht.2)
        have h1 : HasDerivAt (fun u ↦ 3 - u) (-1) s := (hasDerivAt_id s).const_sub (3 : ℝ)
        refine (h1.log hpos.ne').congr_deriv ?_
        simp only [counterexampleBGamma_def]
        field_simp [hpos.ne']
      have hint : IntervalIntegrable (fun s : ℝ ↦ -(1 / 3) * counterexampleBGamma s)
          MeasureTheory.volume 0 t := by
        refine ContinuousOn.intervalIntegrable ?_
        rw [Set.uIcc_of_le ht.1]
        exact continuousOn_const.mul (hγ_cont.mono (Set.Icc_subset_Ico_right ht.2))
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, sub_zero]
    rw [isFTSFunction_iff]
    refine ⟨by norm_num, ?_, ?_⟩
    · have hcont : ContinuousOn (fun t ↦ Real.log (3 - t) - Real.log 3 - Real.log 4)
          (Set.Ico 0 3) := fun t ht ↦
        (((ContinuousAt.log (continuousAt_const.sub continuousAt_id)
          (sub_pos.mpr ht.2).ne').sub continuousAt_const).sub continuousAt_const).continuousWithinAt
      exact ContinuousOn.isPiecewiseContinuousInto (hcont.congr fun t ht ↦ hint_eq t ht)
        fun _ _ ↦ Set.mem_univ _
    · have hlog_bot : Filter.Tendsto (fun t : ℝ ↦ Real.log (3 - t) - Real.log 3 - Real.log 4)
          (nhdsWithin 3 (Set.Iio 3)) Filter.atBot := by
        have hsub : Filter.Tendsto (fun t : ℝ ↦ 3 - t) (nhdsWithin 3 (Set.Iio 3))
            (nhdsWithin 0 (Set.Ioi 0)) := by
          rw [tendsto_nhdsWithin_iff]
          refine ⟨?_, ?_⟩
          · have hc : Filter.Tendsto (fun t : ℝ ↦ 3 - t) (𝓝 (3 : ℝ)) (𝓝 (3 - 3)) :=
              (continuous_const.sub continuous_id).continuousAt.tendsto
            simpa using hc.mono_left nhdsWithin_le_nhds
          · filter_upwards [self_mem_nhdsWithin] with t ht
            exact sub_pos.mpr ht
        have h1 := (Real.tendsto_log_nhdsGT_zero.comp hsub).atBot_add
          (tendsto_const_nhds (x := -Real.log 3))
        have h2 := h1.atBot_add (tendsto_const_nhds (x := -Real.log 4))
        simpa [sub_eq_add_neg] using h2
      refine hlog_bot.congr' ?_
      filter_upwards [Ico_mem_nhdsLT (by norm_num : (0 : ℝ) < 3)] with t ht
      exact (hint_eq t ht).symm
  exact ⟨by norm_num, hf0, by norm_num, isClassK_sq, hκ₁, hκ₂, hν, hμ, hdiff, hsand, hlower,
    hupper, hfts⟩

/-- `counterexampleBTraj` is a classical trajectory on `[0, 3)` of `counterexampleBField`. -/
theorem isTrajectoryOn_counterexampleBTraj :
    IsTrajectoryOn counterexampleBField 3 counterexampleBTraj := by
  rw [isTrajectoryOn_iff]
  intro t ht
  have hcoord : HasDerivAt (fun s : ℝ ↦ 4 - s) (-1) t := (hasDerivAt_id t).const_sub (4 : ℝ)
  have htraj_eq : counterexampleBTraj =
      fun s ↦ (4 - s) • WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ)) := by
    ext s i
    simp [counterexampleBTraj_def]
  have hlp : HasDerivAt counterexampleBTraj
      ((-1 : ℝ) • WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))) t := by
    rw [htraj_eq]
    exact hcoord.smul_const _
  refine hlp.hasDerivWithinAt.congr_deriv ?_
  ext i
  fin_cases i
  simp only [counterexampleBField_apply, stdSaturation_ofLp_apply, PiLp.smul_apply, smul_eq_mul,
    counterexampleBTraj_def, neg_mul, counterexampleBGamma_def, mul_one]
  have hle : -(3 / (3 - t) * (4 - t)) ≤ -1 := by
    have hpos : 0 < 3 - t := sub_pos.mpr ht.2
    rw [neg_le_neg_iff, div_mul_eq_mul_div, one_le_div hpos]
    nlinarith [ht.1]
  rw [scalarSat_eq_max_min, min_eq_left (hle.trans (by norm_num)), max_eq_left hle]

/-- Counterexample B starts outside the certified sublevel set (`V 0 (x 0) = 64 > 4`) and violates
the upper state-norm bound of line 399 at `t = 14 / 5 ∈ Set.Ico 0 3` (`36 / 25 > 16 / 15`). -/
theorem counterexampleB_violates_upper_bound :
    (4 : ℝ) < counterexampleBLyap 0 (counterexampleBTraj 0) ∧
      (14 / 5 : ℝ) ∈ Set.Ico (0 : ℝ) 3 ∧
      ((4 * (counterexampleBGamma 0) ^ 2) / 4) *
          Real.exp (∫ s in (0 : ℝ)..(14 / 5), -(1 / 3) * counterexampleBGamma s) *
          ‖counterexampleBTraj 0‖ ^ 2 <
        ‖counterexampleBTraj (14 / 5)‖ ^ 2 := by
  have hV0 : counterexampleBLyap 0 (counterexampleBTraj 0) = 64 := by
    rw [counterexampleBLyap_apply, counterexampleBGamma_def, counterexampleBTraj_def,
      EuclideanSpace.norm_sq_eq]
    norm_num
  have ht_mem : (14 / 5 : ℝ) ∈ Set.Ico (0 : ℝ) 3 := by constructor <;> norm_num
  have hint : ∫ s in (0 : ℝ)..(14 / 5), -(1 / 3) * counterexampleBGamma s = Real.log (1 / 15) := by
    have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) (14 / 5),
        HasDerivAt (fun u ↦ Real.log (3 - u)) (-(1 / 3) * counterexampleBGamma s) s := by
      intro s hs
      rw [Set.uIcc_of_le (by norm_num)] at hs
      have hpos : 0 < 3 - s := by linarith [hs.2]
      have h1 : HasDerivAt (fun u ↦ 3 - u) (-1) s := (hasDerivAt_id s).const_sub (3 : ℝ)
      refine (h1.log hpos.ne').congr_deriv ?_
      simp only [counterexampleBGamma_def]
      field_simp [hpos.ne']
    have hi : IntervalIntegrable (fun s : ℝ ↦ -(1 / 3) * counterexampleBGamma s)
        MeasureTheory.volume 0 (14 / 5) := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le (by norm_num)]
      refine continuousOn_const.mul (continuousOn_const.div (continuousOn_const.sub continuousOn_id)
        fun s hs ↦ ?_)
      linarith [hs.2]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hi, sub_zero,
      ← Real.log_div (by norm_num) (by norm_num)]
    norm_num
  have hlhs : ((4 * (counterexampleBGamma 0) ^ 2) / 4) *
      Real.exp (∫ s in (0 : ℝ)..(14 / 5), -(1 / 3) * counterexampleBGamma s) *
      ‖counterexampleBTraj 0‖ ^ 2 = 16 / 15 := by
    rw [hint, Real.exp_log (by norm_num), counterexampleBGamma_def, counterexampleBTraj_def,
      EuclideanSpace.norm_sq_eq]
    norm_num
  have hrhs : ‖counterexampleBTraj (14 / 5)‖ ^ 2 = 36 / 25 := by
    rw [counterexampleBTraj_def, EuclideanSpace.norm_sq_eq]
    norm_num
  refine ⟨by linarith, ht_mem, ?_⟩
  rw [hlhs, hrhs]
  norm_num

end Counterexamples

end Papers.arxiv_2609_07281
