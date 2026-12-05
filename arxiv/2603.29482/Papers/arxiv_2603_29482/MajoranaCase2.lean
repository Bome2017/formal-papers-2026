module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Berthold-Georg Englert, "Thomas-Fermi
   equation revisited: A variation on a theme by Majorana", arXiv:2603.29482 (v2),
   https://arxiv.org/abs/2603.29482v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_29482.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Majorana-Type Reduction for Weakly-Ionized Thomas--Fermi Solutions (Case (ii))

Formalization of the reduction of the second-order Thomas--Fermi differential equation for
weakly-ionized atoms ($\Phi(x)$ on $(0, 1]$) to a first-order Majorana-type differential equation
$v'(s) = -\frac{8}{3}\frac{sv(s) - s^4}{v(s) - s^2}$ on $(0, 1)$, the endpoint slope $v'(1)$,
the parametric reconstruction of $x(s)$, $\Phi(x(s))$, and $-\Phi'(x(s))$, and the regularized
integral formula for the small-$x$ asymptotic coefficient $\alpha$.

## Main declarations

- `Papers.arxiv_2603_29482.homQ_deriv_div_homP_deriv`,
  `Papers.arxiv_2603_29482.homQ_of_homP_hasDerivAt`: differential equation for $dQ/dP$ in
  Case (ii).
- `Papers.arxiv_2603_29482.majoranaCase2ODE`,
  `Papers.arxiv_2603_29482.IsMajoranaCase2Solution`,
  `Papers.arxiv_2603_29482.tf_to_majoranaCase2`: Majorana-type first-order equation and
  boundary conditions.
- `Papers.arxiv_2603_29482.majoranaCase2_deriv_one`: endpoint slope
  $v'(1) = -\frac{2}{3}(\sigma - 3) = -\frac{1}{3}(\sqrt{73} + 1)$.
- `Papers.arxiv_2603_29482.majoranaV`, `Papers.arxiv_2603_29482.reconstructX2`,
  `Papers.arxiv_2603_29482.reconstructPhi2`,
  `Papers.arxiv_2603_29482.reconstructNegPhi2Deriv`,
  `Papers.arxiv_2603_29482.reconstructPhi2_sol_hasDerivAt`,
  `Papers.arxiv_2603_29482.reconstructPhi2_solves_tf`: parametric reconstruction of $x$,
  $\Phi(x)$, and $\Phi'(x)$.
- `Papers.arxiv_2603_29482.majoranaVBar`,
  `Papers.arxiv_2603_29482.tendsto_asymptotic_alpha`,
  `Papers.arxiv_2603_29482.reconstructX2_tendsto_zero`,
  `Papers.arxiv_2603_29482.homPQR_tendsto_zero_ionized`: asymptotic coefficient
  $\alpha = 2\exp(-\frac{2\sigma}{3}\overline{V})$ and
  Case (ii) origin limits.

## Source correspondence

- Compiled source `TFM-arXiv-v2.tex` (`arXiv:2603.29482v2`),
  Section 5 (`\label{sec:majo2}`, `\label{eq:M6}`--`\label{eq:M8f}`).

## Formalization Notes

- None in Section 5.
-/

public section

namespace Papers.arxiv_2603_29482

open Filter Topology intervalIntegral MeasureTheory

/-! ### Differential Equation in the $(P, Q)$ Plane -/

private lemma homP_deriv_ne_zero {f : ℝ → ℝ} {x : ℝ}
    (hx : 0 < x) (hpos : 0 < f x) (hf : IsTFOn f (Set.Ioi 0))
    (hne : homQ f x - 3 * homP f x ^ 2 ≠ 0) :
    deriv (homP f) x ≠ 0 := by
  have hdP := (homP_log_deriv_Q hx hpos hf).deriv
  have hPpos : 0 < homP f x := homP_pos hx hpos
  have hxne : x ≠ 0 := hx.ne'
  have hPne : homP f x ≠ 0 := hPpos.ne'
  rw [hdP]
  intro hzero
  have hinner : (3 / 2 : ℝ) * homP f x - (1 / 2 : ℝ) * (homP f x)⁻¹ * homQ f x = 0 := by
    have := mul_eq_zero.mp hzero
    rcases this with hinv | hrest
    · exact absurd (inv_eq_zero.mp hinv) hxne
    · exact hrest
  apply hne
  have hmul : 2 * homP f x * ((3 / 2 : ℝ) * homP f x - (1 / 2 : ℝ) * (homP f x)⁻¹ * homQ f x) =
      3 * homP f x ^ 2 - homQ f x := by
    field_simp [hPne]
  rw [hinner, mul_zero] at hmul
  linarith

/-- Chain-rule differential equation for $dQ/dP$ along a positive Thomas--Fermi solution:
$\frac{dQ/dx}{dP/dx} = -2\frac{4PQ - P^4}{Q - 3P^2}$. -/
theorem homQ_deriv_div_homP_deriv {f : ℝ → ℝ} {x : ℝ}
    (hx : 0 < x) (hpos : 0 < f x) (hf : IsTFOn f (Set.Ioi 0))
    (hne : homQ f x - 3 * homP f x ^ 2 ≠ 0) :
    deriv (homQ f) x / deriv (homP f) x =
      -2 * (4 * homP f x * homQ f x - homP f x ^ 4) / (homQ f x - 3 * homP f x ^ 2) := by
  have hdP := (homP_log_deriv_Q hx hpos hf).deriv
  have hdQ := (homQ_log_deriv_P hx hpos hf).deriv
  have hPpos : 0 < homP f x := homP_pos hx hpos
  have hxne : x ≠ 0 := hx.ne'
  have hPne : homP f x ≠ 0 := hPpos.ne'
  have hdP_eq : deriv (homP f) x =
      -(homQ f x - 3 * homP f x ^ 2) / (2 * x * homP f x) := by
    rw [hdP]
    field_simp [hxne, hPne]
    ring
  have hdP_ne : deriv (homP f) x ≠ 0 := homP_deriv_ne_zero hx hpos hf hne
  have hden : (homQ f x - 3 * homP f x ^ 2) * (2 * x * homP f x) ≠ 0 :=
    mul_ne_zero hne (mul_ne_zero (mul_ne_zero (by norm_num) hxne) hPne)
  rw [div_eq_iff hdP_ne, hdQ, hdP_eq, div_mul_div_comm]
  have hcancel :
      -2 * (4 * homP f x * homQ f x - homP f x ^ 4) * -(homQ f x - 3 * homP f x ^ 2) /
        ((homQ f x - 3 * homP f x ^ 2) * (2 * x * homP f x)) =
      x⁻¹ * (4 * homQ f x - homP f x ^ 3) := by
    rw [div_eq_iff hden]
    field_simp [hxne, hPne]
  exact hcancel.symm

/-- Derivative of $Q$ expressed as a function of $P$:
$\frac{dQ}{dP} = -2\frac{4PQ - P^4}{Q - 3P^2}$. -/
theorem homQ_of_homP_hasDerivAt {f Q_of_P : ℝ → ℝ} {x dQ_dP : ℝ}
    (hx : 0 < x) (hpos : 0 < f x) (hf : IsTFOn f (Set.Ioi 0))
    (hne : homQ f x - 3 * homP f x ^ 2 ≠ 0)
    (heq : ∀ᶠ y in nhds x, Q_of_P (homP f y) = homQ f y)
    (hQ : HasDerivAt Q_of_P dQ_dP (homP f x)) :
    dQ_dP = -2 * (4 * homP f x * homQ f x - homP f x ^ 4) / (homQ f x - 3 * homP f x ^ 2) := by
  have hdP := homP_log_deriv_Q hx hpos hf
  have hcomp : HasDerivAt (fun y => Q_of_P (homP f y)) (dQ_dP * deriv (homP f) x) x := by
    rw [hdP.deriv]
    exact hQ.comp x hdP
  have hcompQ : HasDerivAt (homQ f) (dQ_dP * deriv (homP f) x) x :=
    hcomp.congr_of_eventuallyEq (heq.mono fun _ h => h.symm)
  have hmul : dQ_dP * deriv (homP f) x = deriv (homQ f) x := hcompQ.deriv.symm
  have hneP : deriv (homP f) x ≠ 0 := homP_deriv_ne_zero hx hpos hf hne
  have hdiv : dQ_dP = deriv (homQ f) x / deriv (homP f) x := eq_div_of_mul_eq hneP hmul
  rw [hdiv]
  exact homQ_deriv_div_homP_deriv hx hpos hf hne

/-! ### Majorana-Type Equation and Boundary Conditions (`\label{eq:M7}`--`\label{eq:M8b}`) -/

/-- Right-hand side of the Case (ii) Majorana-type first-order differential equation: $v'(s) =
-\frac{8}{3}\frac{s v(s) - s^4}{v(s) - s^2}$. -/
@[expose] noncomputable def majoranaCase2ODE (s v : ℝ) : ℝ :=
  -(8 / 3 : ℝ) * (s * v - s ^ 4) / (v - s ^ 2)

@[simp]
lemma majoranaCase2ODE_apply (s v : ℝ) :
    majoranaCase2ODE s v = -(8 / 3 : ℝ) * (s * v - s ^ 4) / (v - s ^ 2) := rfl

lemma majoranaCase2ODE_zero (v : ℝ) : majoranaCase2ODE 0 v = 0 := by
  simp [majoranaCase2ODE_apply]

/-- Boundary and differential conditions for the Case (ii)
Majorana function $v : [0, 1] \to \mathbb{R}$ associated with endpoint slope $-\Lambda^2$. -/
@[expose] def IsMajoranaCase2Solution (v : ℝ → ℝ) (Lam : ℝ) : Prop :=
  DifferentiableOn ℝ v (Set.Ioo 0 1) ∧
  ContinuousOn v (Set.Icc 0 1) ∧
  v 1 = 1 ∧
  v 0 = (1 / 432 : ℝ) * Lam ^ 2 ∧
  (∀ s ∈ Set.Ico 0 1, s ^ 2 < v s) ∧
  ∀ s ∈ Set.Ioo 0 1, HasDerivAt v (majoranaCase2ODE s (v s)) s

lemma isMajoranaCase2Solution_iff (v : ℝ → ℝ) (Lam : ℝ) :
    IsMajoranaCase2Solution v Lam ↔
      DifferentiableOn ℝ v (Set.Ioo 0 1) ∧
      ContinuousOn v (Set.Icc 0 1) ∧
      v 1 = 1 ∧
      v 0 = (1 / 432 : ℝ) * Lam ^ 2 ∧
      (∀ s ∈ Set.Ico 0 1, s ^ 2 < v s) ∧
      ∀ s ∈ Set.Ioo 0 1, HasDerivAt v (majoranaCase2ODE s (v s)) s := Iff.rfl

lemma IsMajoranaCase2Solution.differentiableOn {v : ℝ → ℝ} {Lam : ℝ}
    (hv : IsMajoranaCase2Solution v Lam) : DifferentiableOn ℝ v (Set.Ioo 0 1) := hv.1

lemma IsMajoranaCase2Solution.continuousOn {v : ℝ → ℝ} {Lam : ℝ}
    (hv : IsMajoranaCase2Solution v Lam) : ContinuousOn v (Set.Icc 0 1) := hv.2.1

lemma IsMajoranaCase2Solution.at_one {v : ℝ → ℝ} {Lam : ℝ}
    (hv : IsMajoranaCase2Solution v Lam) : v 1 = 1 := hv.2.2.1

lemma IsMajoranaCase2Solution.at_zero {v : ℝ → ℝ} {Lam : ℝ}
    (hv : IsMajoranaCase2Solution v Lam) : v 0 = (1 / 432 : ℝ) * Lam ^ 2 := hv.2.2.2.1

lemma IsMajoranaCase2Solution.gt_sq {v : ℝ → ℝ} {Lam : ℝ}
    (hv : IsMajoranaCase2Solution v Lam) {s : ℝ} (hs : s ∈ Set.Ico 0 1) : s ^ 2 < v s :=
  hv.2.2.2.2.1 s hs

lemma IsMajoranaCase2Solution.hasDerivAt {v : ℝ → ℝ} {Lam : ℝ}
    (hv : IsMajoranaCase2Solution v Lam) {s : ℝ} (hs : s ∈ Set.Ioo 0 1) :
    HasDerivAt v (majoranaCase2ODE s (v s)) s :=
  hv.2.2.2.2.2 s hs

/-- Endpoint correspondence at $s = 0$ ($x \to 1$ in `\label{eq:M2}`): $P = 0$ and
$Q = 432 v(0) = \Lambda^2$. -/
lemma homPQ_of_majoranaCase2_zero {v : ℝ → ℝ} {Lam : ℝ} (hv0 : v 0 = (1 / 432 : ℝ) * Lam ^ 2) :
    12 * (0 : ℝ) = 0 ∧ 432 * v 0 = Lam ^ 2 := by
  refine ⟨by norm_num, ?_⟩
  rw [hv0]
  ring

/-- Endpoint correspondence at $s = 1$ ($x \to 0$ in `\label{eq:M2}`): $P = 12$ and
$Q = 432 v(1) = 432$. -/
lemma homPQ_of_majoranaCase2_one {v : ℝ → ℝ} (hv1 : v 1 = 1) :
    12 * (1 : ℝ) = 12 ∧ 432 * v 1 = 432 := by
  refine ⟨by norm_num, ?_⟩
  rw [hv1]
  ring

private lemma tf_to_majoranaCase2_dx_eq {f x v : ℝ → ℝ} {s dx : ℝ}
    (hs : s ∈ Set.Ioo 0 1) (hx : 0 < x s) (hfpos : 0 < f (x s))
    (hf : IsTFOn f (Set.Ioi 0))
    (hxd : HasDerivAt x dx s)
    (hP : ∀ᶠ r in nhds s, homP f (x r) = 12 * r)
    (hQ : ∀ᶠ r in nhds s, homQ f (x r) = 432 * v r) :
    -(18 * (v s - s ^ 2) / (s * x s)) * dx = 12 := by
  have hs0 : s ≠ 0 := hs.1.ne'
  have hx0 : x s ≠ 0 := hx.ne'
  have hPs : homP f (x s) = 12 * s := hP.self_of_nhds
  have hQs : homQ f (x s) = 432 * v s := hQ.self_of_nhds
  have hdP : HasDerivAt (fun r => homP f (x r))
      ((x s)⁻¹ * ((3 / 2 : ℝ) * homP f (x s) -
        (1 / 2 : ℝ) * (homP f (x s))⁻¹ * homQ f (x s)) * dx) s :=
    (homP_log_deriv_Q hx hfpos hf).comp s hxd
  have hd12 : HasDerivAt (fun r : ℝ => 12 * r) 12 s := by
    simpa using (hasDerivAt_id s).const_mul (12 : ℝ)
  have heq_deriv :
      (x s)⁻¹ * ((3 / 2 : ℝ) * homP f (x s) -
        (1 / 2 : ℝ) * (homP f (x s))⁻¹ * homQ f (x s)) * dx = 12 :=
    (hdP.congr_of_eventuallyEq (hP.mono fun _ h => h.symm)).unique hd12
  rw [hPs, hQs] at heq_deriv
  have hsimp :
      (x s)⁻¹ * ((3 / 2 : ℝ) * (12 * s) - (1 / 2 : ℝ) * (12 * s)⁻¹ * (432 * v s)) * dx =
        -(18 * (v s - s ^ 2) / (s * x s)) * dx := by
    field_simp [hs0, hx0]
    ring
  rwa [hsimp] at heq_deriv

/-- Coordinate differential equation along a positive Thomas--Fermi solution
parameterized by $P(x(s)) = 12 s$ and $Q(x(s)) = 432 v(s)$:
$\frac{x'(s)}{x(s)} = -\frac{2}{3}\frac{s}{v(s) - s^2}$. -/
theorem tf_to_majoranaCase2_dx {f x v : ℝ → ℝ} {s dx : ℝ}
    (hs : s ∈ Set.Ioo 0 1) (hx : 0 < x s) (hfpos : 0 < f (x s))
    (hf : IsTFOn f (Set.Ioi 0))
    (hxd : HasDerivAt x dx s) (hdx : dx < 0)
    (hP : ∀ᶠ r in nhds s, homP f (x r) = 12 * r)
    (hQ : ∀ᶠ r in nhds s, homQ f (x r) = 432 * v r) :
    s ^ 2 < v s ∧ dx / x s = -(2 / 3 : ℝ) * s / (v s - s ^ 2) := by
  have heq := tf_to_majoranaCase2_dx_eq hs hx hfpos hf hxd hP hQ
  have hspos : 0 < s := hs.1
  have hv_gt : s ^ 2 < v s := by
    by_contra hle
    push Not at hle
    have hsub : v s - s ^ 2 ≤ 0 := sub_nonpos.mpr hle
    have hcoeff : 0 ≤ -(18 * (v s - s ^ 2) / (s * x s)) := by
      have hdiv : 18 * (v s - s ^ 2) / (s * x s) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith) (mul_pos hspos hx).le
      linarith
    have hprod : -(18 * (v s - s ^ 2) / (s * x s)) * dx ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hcoeff hdx.le
    linarith
  have hvne : v s - s ^ 2 ≠ 0 := (sub_pos.mpr hv_gt).ne'
  have hs0 : s ≠ 0 := hspos.ne'
  have hx0 : x s ≠ 0 := hx.ne'
  refine ⟨hv_gt, ?_⟩
  have hdx_val : dx = -(2 / 3 : ℝ) * s * x s / (v s - s ^ 2) := by
    field_simp [hs0, hx0, hvne] at heq ⊢
    linarith
  rw [hdx_val]
  field_simp [hx0, hvne]

/-- Reduction of the Thomas--Fermi equation to the Majorana-type first-order equation: under
$P(x(s)) = 12 s$ and $Q(x(s)) = 432 v(s)$ with
$x'(s) < 0$, $v$ satisfies $v'(s) = -\frac{8}{3}\frac{s v(s) - s^4}{v(s) - s^2}$. -/
theorem tf_to_majoranaCase2 {f x v : ℝ → ℝ} {s dx : ℝ}
    (hs : s ∈ Set.Ioo 0 1) (hx : 0 < x s) (hfpos : 0 < f (x s))
    (hf : IsTFOn f (Set.Ioi 0))
    (hxd : HasDerivAt x dx s) (hdx : dx < 0)
    (hP : ∀ᶠ r in nhds s, homP f (x r) = 12 * r)
    (hQ : ∀ᶠ r in nhds s, homQ f (x r) = 432 * v r) :
    HasDerivAt v (majoranaCase2ODE s (v s)) s := by
  obtain ⟨hv_gt, hdx_div⟩ := tf_to_majoranaCase2_dx hs hx hfpos hf hxd hdx hP hQ
  have hvne : v s - s ^ 2 ≠ 0 := (sub_pos.mpr hv_gt).ne'
  have hx0 : x s ≠ 0 := hx.ne'
  have hPs : homP f (x s) = 12 * s := hP.self_of_nhds
  have hQs : homQ f (x s) = 432 * v s := hQ.self_of_nhds
  have hdQ : HasDerivAt (fun r => homQ f (x r))
      ((x s)⁻¹ * (4 * homQ f (x s) - homP f (x s) ^ 3) * dx) s :=
    (homQ_log_deriv_P hx hfpos hf).comp s hxd
  have hveq : (fun r => (1 / 432 : ℝ) * homQ f (x r)) =ᶠ[nhds s] v := by
    filter_upwards [hQ] with r hr
    rw [hr]
    ring
  have hdv : HasDerivAt v
      ((1 / 432 : ℝ) * ((x s)⁻¹ * (4 * homQ f (x s) - homP f (x s) ^ 3) * dx)) s :=
    (hdQ.const_mul (1 / 432 : ℝ)).congr_of_eventuallyEq hveq.symm
  refine hdv.congr_deriv ?_
  rw [hPs, hQs, majoranaCase2ODE_apply]
  have hdx_eq : dx = -(2 / 3 : ℝ) * s / (v s - s ^ 2) * x s :=
    (div_eq_iff hx0).mp hdx_div
  rw [hdx_eq]
  field_simp [hx0, hvne]
  ring

private lemma nhdsWithin_Iio_one_eq_Ioo {delta : ℝ} (hdelta : 0 < delta) :
    nhdsWithin (1 : ℝ) (Set.Iio 1) = nhdsWithin 1 (Set.Ioo (1 - delta) 1) := by
  apply le_antisymm
  · rw [nhdsWithin_le_iff, mem_nhdsWithin_iff_eventually]
    filter_upwards [eventually_gt_nhds (by linarith : 1 - delta < 1)] with s hs hlt
    exact ⟨hs, hlt⟩
  · exact nhdsWithin_mono 1 (fun _ hs => hs.2)

/-- Upper bound $v'(1) \le 2$ forced by the positivity condition $s^2 < v(s)$ for $s < 1$
and $v(1) = 1$. -/
theorem majoranaCase2_deriv_one_le_two {v : ℝ → ℝ} {delta : ℝ}
    (hdelta : 0 < delta)
    (h1 : HasDerivAt v (deriv v 1) 1)
    (hv1 : v 1 = 1)
    (hgt : ∀ s ∈ Set.Ioo (1 - delta) 1, s ^ 2 < v s) :
    deriv v 1 ≤ 2 := by
  have hslope : Tendsto (fun s : ℝ => (v s - 1) / (s - 1))
      (nhdsWithin 1 (Set.Iio 1)) (nhds (deriv v 1)) := by
    have ht := (hasDerivAt_iff_tendsto_slope.mp h1).mono_left
      (nhdsWithin_mono (1 : ℝ) (fun _ (hs : _ ∈ Set.Iio (1 : ℝ)) => ne_of_lt hs))
    refine ht.congr ?_
    intro s
    simp [slope_def_field, hv1]
  have hlin : Tendsto (fun s : ℝ => s + 1) (nhdsWithin 1 (Set.Iio 1)) (nhds 2) := by
    have hc : ContinuousAt (fun s : ℝ => s + 1) 1 :=
      (continuous_id.add continuous_const).continuousAt
    have ht := tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Iio (1 : ℝ)) hc.tendsto
    norm_num at ht
    exact ht
  have hev : ∀ᶠ s in nhdsWithin 1 (Set.Iio 1), (v s - 1) / (s - 1) ≤ s + 1 := by
    rw [nhdsWithin_Iio_one_eq_Ioo hdelta]
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hlt : s < 1 := hs.2
    have hsub_neg : s - 1 < 0 := sub_neg.mpr hlt
    have hv_gt : s ^ 2 < v s := hgt s hs
    have hnum : (s + 1) * (s - 1) ≤ v s - 1 := by nlinarith
    exact (div_le_iff_of_neg hsub_neg).mpr hnum
  exact le_of_tendsto_of_tendsto hslope hlin hev

/-- Quadratic equation satisfied by $v'(1)$ at the singular point $s = 1$ of `\label{eq:M8a}`:
$3 v'(1)^2 + 2 v'(1) - 24 = 0$, equivalently
$(3 v'(1) - 2\sigma + 8)(3 v'(1) + 2\sigma - 6) = 0$. -/
theorem majoranaCase2_deriv_one_quadratic {v : ℝ → ℝ} {delta : ℝ}
    (hdelta : 0 < delta)
    (h1 : HasDerivAt v (deriv v 1) 1)
    (h2 : ContinuousAt (deriv v) 1)
    (hode : ∀ s ∈ Set.Ioo (1 - delta) 1,
      (v s - s ^ 2) * deriv v s = -(8 / 3 : ℝ) * (s * v s - s ^ 4))
    (hv1 : v 1 = 1) :
    3 * deriv v 1 ^ 2 + 2 * deriv v 1 - 24 = 0 ∧
      (3 * deriv v 1 - 2 * sigma + 8) * (3 * deriv v 1 + 2 * sigma - 6) = 0 := by
  set m := deriv v 1
  have hslope : Tendsto (fun s : ℝ => (v s - 1) / (s - 1))
      (nhdsWithin 1 (Set.Iio 1)) (nhds m) := by
    have ht := (hasDerivAt_iff_tendsto_slope.mp h1).mono_left
      (nhdsWithin_mono (1 : ℝ) (fun _ (hs : _ ∈ Set.Iio (1 : ℝ)) => ne_of_lt hs))
    refine ht.congr ?_
    intro s
    simp [slope_def_field, hv1]
  have hdv : Tendsto (deriv v) (nhdsWithin 1 (Set.Iio 1)) (nhds m) :=
    tendsto_nhdsWithin_of_tendsto_nhds h2.tendsto
  have hid : Tendsto (fun s : ℝ => s) (nhdsWithin 1 (Set.Iio 1)) (nhds 1) :=
    tendsto_nhdsWithin_of_tendsto_nhds continuous_id.continuousAt.tendsto
  have hlhs : Tendsto (fun s : ℝ => ((v s - 1) / (s - 1) - (s + 1)) * deriv v s)
      (nhdsWithin 1 (Set.Iio 1)) (nhds ((m - 2) * m)) := by
    have hsp1 : Tendsto (fun s : ℝ => s + 1) (nhdsWithin 1 (Set.Iio 1)) (nhds 2) := by
      have ht := hid.add (tendsto_const_nhds (x := (1 : ℝ)))
      norm_num at ht
      exact ht
    exact (hslope.sub hsp1).mul hdv
  have hrhs : Tendsto
      (fun s : ℝ => -(8 / 3 : ℝ) * (s * ((v s - 1) / (s - 1)) - s * (s ^ 2 + s + 1)))
      (nhdsWithin 1 (Set.Iio 1)) (nhds (-(8 / 3 : ℝ) * (m - 3))) := by
    have hpoly : Tendsto (fun s : ℝ => s * (s ^ 2 + s + 1))
        (nhdsWithin 1 (Set.Iio 1)) (nhds 3) := by
      have h1' := hid.mul (((hid.pow 2).add hid).add (tendsto_const_nhds (x := (1 : ℝ))))
      norm_num at h1'
      exact h1'
    have hcomb := ((hid.mul hslope).sub hpoly).const_mul (-(8 / 3 : ℝ))
    simpa [one_mul] using hcomb
  have hev_eq :
      (fun s : ℝ => ((v s - 1) / (s - 1) - (s + 1)) * deriv v s) =ᶠ[nhdsWithin 1 (Set.Iio 1)]
      (fun s : ℝ => -(8 / 3 : ℝ) * (s * ((v s - 1) / (s - 1)) - s * (s ^ 2 + s + 1))) := by
    rw [nhdsWithin_Iio_one_eq_Ioo hdelta]
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hne : s - 1 ≠ 0 := sub_ne_zero.mpr hs.2.ne
    have hode_s := hode s hs
    have h1' : ((v s - 1) / (s - 1) - (s + 1)) * deriv v s =
        ((v s - s ^ 2) * deriv v s) / (s - 1) := by
      field_simp [hne]
      ring
    have h2' : -(8 / 3 : ℝ) * (s * ((v s - 1) / (s - 1)) - s * (s ^ 2 + s + 1)) =
        (-(8 / 3 : ℝ) * (s * v s - s ^ 4)) / (s - 1) := by
      field_simp [hne]
      ring
    rw [h1', h2', hode_s]
  have hlim_eq : (m - 2) * m = -(8 / 3 : ℝ) * (m - 3) :=
    tendsto_nhds_unique (hlhs.congr' hev_eq) hrhs
  have hquad : 3 * m ^ 2 + 2 * m - 24 = 0 := by linarith
  refine ⟨hquad, ?_⟩
  have hsig : 2 * sigma = sqrt73 + 7 := by
    rw [sigma_def]
    ring
  rw [hsig]
  have hfac : (3 * m - (sqrt73 + 7) + 8) * (3 * m + (sqrt73 + 7) - 6) =
      3 * (3 * m ^ 2 + 2 * m - 24) - (sqrt73 ^ 2 - 73) := by ring
  rw [hfac, hquad, sqrt73_sq]
  ring

/-- Endpoint slope of the Case (ii) Majorana function at $s = 1$:
$v'(1) = -\frac{2}{3}(\sigma - 3) = -\frac{1}{3}(\sqrt{73} + 1)$. -/
theorem majoranaCase2_deriv_one {v : ℝ → ℝ} {delta : ℝ}
    (hdelta : 0 < delta)
    (h1 : HasDerivAt v (deriv v 1) 1)
    (h2 : ContinuousAt (deriv v) 1)
    (hode : ∀ s ∈ Set.Ioo (1 - delta) 1,
      (v s - s ^ 2) * deriv v s = -(8 / 3 : ℝ) * (s * v s - s ^ 4))
    (hv1 : v 1 = 1)
    (hgt : ∀ s ∈ Set.Ioo (1 - delta) 1, s ^ 2 < v s) :
    deriv v 1 = -(2 / 3 : ℝ) * (sigma - 3) ∧
      deriv v 1 = -(1 / 3 : ℝ) * (sqrt73 + 1) := by
  have hle2 := majoranaCase2_deriv_one_le_two hdelta h1 hv1 hgt
  obtain ⟨_, hfac⟩ := majoranaCase2_deriv_one_quadratic hdelta h1 h2 hode hv1
  have hne : 3 * deriv v 1 - 2 * sigma + 8 ≠ 0 := by
    have hsig : 2 * sigma = sqrt73 + 7 := by rw [sigma_def]; ring
    have h8 := sqrt73_gt_eight
    linarith
  have hlin : 3 * deriv v 1 + 2 * sigma - 6 = 0 :=
    (mul_eq_zero.mp hfac).resolve_left hne
  have hres1 : deriv v 1 = -(2 / 3 : ℝ) * (sigma - 3) := by linarith
  have hres2 : deriv v 1 = -(1 / 3 : ℝ) * (sqrt73 + 1) := by
    rw [hres1, sigma_def]
    ring
  exact ⟨hres1, hres2⟩

/-! ### Parametric Reconstruction of $x$, $\Phi(x)$, and $\Phi'(x)$
    (`\label{eq:M8c}`--`\label{eq:M8d2}`) -/

/-- Auxiliary integral $V(s) = \int_0^s \frac{s'}{v(s') - {s'}^2}\,ds'$. -/
@[expose] noncomputable def majoranaV (v : ℝ → ℝ) (s : ℝ) : ℝ :=
  ∫ s' in (0 : ℝ)..s, s' / (v s' - s' ^ 2)

lemma majoranaV_def (v : ℝ → ℝ) (s : ℝ) :
    majoranaV v s = ∫ s' in (0 : ℝ)..s, s' / (v s' - s' ^ 2) := rfl

/-- Parametric reconstruction of the radial coordinate $x(s) = \exp(-\frac{2}{3} V(s))$. -/
@[expose] noncomputable def reconstructX2 (v : ℝ → ℝ) (s : ℝ) : ℝ :=
  Real.exp (-(2 / 3 : ℝ) * majoranaV v s)

lemma reconstructX2_def (v : ℝ → ℝ) (s : ℝ) :
    reconstructX2 v s = Real.exp (-(2 / 3 : ℝ) * majoranaV v s) := rfl

@[simp]
lemma reconstructX2_apply (v : ℝ → ℝ) (s : ℝ) :
    reconstructX2 v s = Real.exp (-(2 / 3 : ℝ) * majoranaV v s) := rfl

/-- Parametric reconstruction of the weakly-ionized Thomas--Fermi function
$\Phi(x(s)) = 144 s^2 \exp(2 V(s))$. -/
@[expose] noncomputable def reconstructPhi2 (v : ℝ → ℝ) (s : ℝ) : ℝ :=
  144 * s ^ 2 * Real.exp (2 * majoranaV v s)

lemma reconstructPhi2_def (v : ℝ → ℝ) (s : ℝ) :
    reconstructPhi2 v s = 144 * s ^ 2 * Real.exp (2 * majoranaV v s) := rfl

@[simp]
lemma reconstructPhi2_apply (v : ℝ → ℝ) (s : ℝ) :
    reconstructPhi2 v s = 144 * s ^ 2 * Real.exp (2 * majoranaV v s) := rfl

/-- Parametric reconstruction of the negative slope
$-\Phi'(x(s)) = 432 v(s) \exp(\frac{8}{3} V(s))$. -/
@[expose] noncomputable def reconstructNegPhi2Deriv (v : ℝ → ℝ) (s : ℝ) : ℝ :=
  432 * v s * Real.exp ((8 / 3 : ℝ) * majoranaV v s)

lemma reconstructNegPhi2Deriv_def (v : ℝ → ℝ) (s : ℝ) :
    reconstructNegPhi2Deriv v s = 432 * v s * Real.exp ((8 / 3 : ℝ) * majoranaV v s) := rfl

@[simp]
lemma reconstructNegPhi2Deriv_apply (v : ℝ → ℝ) (s : ℝ) :
    reconstructNegPhi2Deriv v s = 432 * v s * Real.exp ((8 / 3 : ℝ) * majoranaV v s) := rfl

@[simp]
lemma majoranaV_zero (v : ℝ → ℝ) : majoranaV v 0 = 0 := by
  rw [majoranaV_def, intervalIntegral.integral_same]

lemma reconstructX2_zero (v : ℝ → ℝ) : reconstructX2 v 0 = 1 := by
  simp [reconstructX2_apply]

lemma reconstructPhi2_zero (v : ℝ → ℝ) : reconstructPhi2 v 0 = 0 := by
  simp [reconstructPhi2_apply]

lemma reconstructNegPhi2Deriv_zero (v : ℝ → ℝ) :
    reconstructNegPhi2Deriv v 0 = 432 * v 0 := by
  simp [reconstructNegPhi2Deriv_apply]

lemma reconstructX2_pos (v : ℝ → ℝ) (s : ℝ) : 0 < reconstructX2 v s :=
  Real.exp_pos _

lemma reconstructPhi2_pos (v : ℝ → ℝ) {s : ℝ} (hs : s ≠ 0) : 0 < reconstructPhi2 v s :=
  mul_pos (mul_pos (by norm_num) (sq_pos_of_ne_zero hs)) (Real.exp_pos _)

lemma reconstructNegPhi2Deriv_pos {v : ℝ → ℝ} {s : ℝ} (hv : 0 < v s) :
    0 < reconstructNegPhi2Deriv v s :=
  mul_pos (mul_pos (by norm_num) hv) (Real.exp_pos _)

/-- Algebraic identity in `\label{eq:M8c}` under $P = 12 s$ and $Q = 432 v(s)$:
$12 \left(\frac{3}{2} P - \frac{1}{2} P^{-1} Q\right)^{-1} = -\frac{2}{3}\frac{s}{v(s) - s^2}$. -/
theorem majoranaCase2_dx_factor {s v : ℝ} (hs : s ≠ 0) (hv : v - s ^ 2 ≠ 0) :
    12 * ((3 / 2 : ℝ) * (12 * s) - (1 / 2 : ℝ) * (12 * s)⁻¹ * (432 * v))⁻¹ =
      -(2 / 3 : ℝ) * s / (v - s ^ 2) := by
  have hden : (3 / 2 : ℝ) * (12 * s) - (1 / 2 : ℝ) * (12 * s)⁻¹ * (432 * v) =
      -18 * (v - s ^ 2) / s := by
    field_simp [hs]
    ring
  rw [hden]
  field_simp [hs, hv]
  ring

private lemma majoranaV_integrand_continuousOn {v : ℝ → ℝ} {b : ℝ} (hb : b < 1)
    (hcont : ContinuousOn v (Set.Icc 0 1))
    (hgt : ∀ r ∈ Set.Ico 0 1, r ^ 2 < v r) :
    ContinuousOn (fun r => r / (v r - r ^ 2)) (Set.Icc 0 b) := by
  have hsub : Set.Icc 0 b ⊆ Set.Icc 0 1 := Set.Icc_subset_Icc_right hb.le
  refine (continuousOn_id.div ((hcont.mono hsub).sub (continuousOn_id.pow 2)) ?_)
  intro r hr
  have hr_ico : r ∈ Set.Ico 0 1 := ⟨hr.1, lt_of_le_of_lt hr.2 hb⟩
  exact (sub_pos.mpr (hgt r hr_ico)).ne'

/-- Derivative of $V(s)$ on $(0, 1)$: $V'(s) = \frac{s}{v(s) - s^2}$. -/
theorem majoranaV_hasDerivAt {v : ℝ → ℝ} {s : ℝ}
    (hs : s ∈ Set.Ioo 0 1)
    (hcont : ContinuousOn v (Set.Icc 0 1))
    (hgt : ∀ r ∈ Set.Ico 0 1, r ^ 2 < v r) :
    HasDerivAt (majoranaV v) (s / (v s - s ^ 2)) s := by
  set b := (s + 1) / 2
  have hsb : s < b := by dsimp [b]; linarith [hs.2]
  have hb1 : b < 1 := by dsimp [b]; linarith [hs.2]
  have hcont_b : ContinuousOn (fun r => r / (v r - r ^ 2)) (Set.Icc 0 b) :=
    majoranaV_integrand_continuousOn hb1 hcont hgt
  have hint_b : IntervalIntegrable (fun r => r / (v r - r ^ 2)) volume 0 b :=
    hcont_b.intervalIntegrable_of_Icc (by linarith [hs.1])
  have hint_s : IntervalIntegrable (fun r => r / (v r - r ^ 2)) volume 0 s :=
    hint_b.mono_set (Set.uIcc_subset_uIcc_left (Set.mem_uIcc_of_le hs.1.le hsb.le))
  have hcont_at : ContinuousAt (fun r => r / (v r - r ^ 2)) s :=
    hcont_b.continuousAt (Icc_mem_nhds hs.1 hsb)
  have hmeas : StronglyMeasurableAtFilter (fun r => r / (v r - r ^ 2)) (nhds s) :=
    (hcont_b.mono Set.Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo (x := s)
      ⟨hs.1, hsb⟩
  exact intervalIntegral.integral_hasDerivAt_right hint_s hmeas hcont_at

/-- Differential equation for the reconstructed radial coordinate $x(s)$:
$x'(s) = -\frac{2}{3}\frac{s}{v(s) - s^2} x(s)$. -/
theorem reconstructX2_hasDerivAt {v : ℝ → ℝ} {s : ℝ}
    (hs : s ∈ Set.Ioo 0 1)
    (hcont : ContinuousOn v (Set.Icc 0 1))
    (hgt : ∀ r ∈ Set.Ico 0 1, r ^ 2 < v r) :
    HasDerivAt (reconstructX2 v) (-(2 / 3 : ℝ) * s / (v s - s ^ 2) * reconstructX2 v s) s := by
  have hdV := (majoranaV_hasDerivAt hs hcont hgt).const_mul (-(2 / 3 : ℝ))
  have hexp := hdV.exp
  have hfun : (fun r => Real.exp (-(2 / 3 : ℝ) * majoranaV v r)) = reconstructX2 v := by
    ext r; exact (reconstructX2_apply v r).symm
  rw [hfun] at hexp
  refine hexp.congr_deriv ?_
  rw [reconstructX2_apply]
  ring

lemma reconstructX2_deriv_neg {v : ℝ → ℝ} {s : ℝ}
    (hs : s ∈ Set.Ioo 0 1)
    (hcont : ContinuousOn v (Set.Icc 0 1))
    (hgt : ∀ r ∈ Set.Ico 0 1, r ^ 2 < v r) :
    deriv (reconstructX2 v) s < 0 := by
  rw [(reconstructX2_hasDerivAt hs hcont hgt).deriv]
  have hsub : 0 < v s - s ^ 2 := sub_pos.mpr (hgt s ⟨hs.1.le, hs.2⟩)
  have hx : 0 < reconstructX2 v s := reconstructX2_pos v s
  have hfrac : 0 < (2 / 3 : ℝ) * s / (v s - s ^ 2) :=
    div_pos (mul_pos (by norm_num) hs.1) hsub
  have heq : -(2 / 3 : ℝ) * s / (v s - s ^ 2) * reconstructX2 v s =
      -((2 / 3 : ℝ) * s / (v s - s ^ 2)) * reconstructX2 v s := by ring
  rw [heq]
  nlinarith

/-- First reconstruction derivative identity:
$\frac{d}{ds}\Phi(x(s)) = -\bigl(-\Phi'(x(s))\bigr)\,x'(s)$. -/
theorem reconstructPhi2_hasDerivAt {v : ℝ → ℝ} {s : ℝ}
    (hs : s ∈ Set.Ioo 0 1)
    (hcont : ContinuousOn v (Set.Icc 0 1))
    (hgt : ∀ r ∈ Set.Ico 0 1, r ^ 2 < v r) :
    HasDerivAt (reconstructPhi2 v)
      (-reconstructNegPhi2Deriv v s * deriv (reconstructX2 v) s) s := by
  have hdV := majoranaV_hasDerivAt hs hcont hgt
  have hdX := reconstructX2_hasDerivAt hs hcont hgt
  have hsub : v s - s ^ 2 ≠ 0 := (sub_pos.mpr (hgt s ⟨hs.1.le, hs.2⟩)).ne'
  have hsq : HasDerivAt (fun r : ℝ => 144 * r ^ 2) (144 * (2 * s)) s := by
    have h := ((hasDerivAt_pow 2 s).const_mul (144 : ℝ))
    refine h.congr_deriv ?_
    ring
  have hexp : HasDerivAt (fun r => Real.exp (2 * majoranaV v r))
      (Real.exp (2 * majoranaV v s) * (2 * (s / (v s - s ^ 2)))) s :=
    (hdV.const_mul (2 : ℝ)).exp
  have hmul := hsq.mul hexp
  have hfun : ((fun r : ℝ => 144 * r ^ 2) * fun r => Real.exp (2 * majoranaV v r)) =
      reconstructPhi2 v := by
    ext r; exact (reconstructPhi2_apply v r).symm
  rw [hfun] at hmul
  refine hmul.congr_deriv ?_
  rw [hdX.deriv, reconstructNegPhi2Deriv_apply, reconstructX2_apply]
  have hexp_comb :
      Real.exp ((8 / 3 : ℝ) * majoranaV v s) * Real.exp (-(2 / 3 : ℝ) * majoranaV v s) =
        Real.exp (2 * majoranaV v s) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    144 * (2 * s) * Real.exp (2 * majoranaV v s) +
        144 * s ^ 2 * (Real.exp (2 * majoranaV v s) * (2 * (s / (v s - s ^ 2))))
      = (288 * s * v s / (v s - s ^ 2)) * Real.exp (2 * majoranaV v s) := by
          field_simp [hsub]
          ring
    _ = (288 * s * v s / (v s - s ^ 2)) *
          (Real.exp ((8 / 3 : ℝ) * majoranaV v s) * Real.exp (-(2 / 3 : ℝ) * majoranaV v s)) := by
          rw [hexp_comb]
    _ = -(432 * v s * Real.exp ((8 / 3 : ℝ) * majoranaV v s)) *
          (-(2 / 3 : ℝ) * s / (v s - s ^ 2) * Real.exp (-(2 / 3 : ℝ) * majoranaV v s)) := by
          field_simp [hsub]
          ring

/-- Second reconstruction derivative identity:
$\frac{d}{ds}\bigl(-\bigl(-\Phi'(x(s))\bigr)\bigr) = x(s)^{-1/2} \Phi(x(s))^{3/2} x'(s)$. -/
theorem reconstructNegPhi2Deriv_hasDerivAt {v : ℝ → ℝ} {s : ℝ}
    (hs : s ∈ Set.Ioo 0 1)
    (hcont : ContinuousOn v (Set.Icc 0 1))
    (hgt : ∀ r ∈ Set.Ico 0 1, r ^ 2 < v r)
    (hode : HasDerivAt v (majoranaCase2ODE s (v s)) s) :
    HasDerivAt (fun r => -reconstructNegPhi2Deriv v r)
      ((reconstructX2 v s) ^ (-(1 / 2 : ℝ)) * (reconstructPhi2 v s) ^ ((3 / 2 : ℝ)) *
        deriv (reconstructX2 v) s) s := by
  have hdV := majoranaV_hasDerivAt hs hcont hgt
  have hdX := reconstructX2_hasDerivAt hs hcont hgt
  have hsub : v s - s ^ 2 ≠ 0 := (sub_pos.mpr (hgt s ⟨hs.1.le, hs.2⟩)).ne'
  have hspos : 0 < s := hs.1
  have hv1 : HasDerivAt (fun r => -432 * v r) (-432 * majoranaCase2ODE s (v s)) s := by
    have h := hode.const_mul (-432 : ℝ)
    refine h.congr_deriv ?_
    ring
  have hexp : HasDerivAt (fun r => Real.exp ((8 / 3 : ℝ) * majoranaV v r))
      (Real.exp ((8 / 3 : ℝ) * majoranaV v s) * ((8 / 3 : ℝ) * (s / (v s - s ^ 2)))) s :=
    (hdV.const_mul (8 / 3 : ℝ)).exp
  have hmul := hv1.mul hexp
  have hfun : ((fun r => -432 * v r) * fun r => Real.exp ((8 / 3 : ℝ) * majoranaV v r)) =
      (fun r => -reconstructNegPhi2Deriv v r) := by
    ext r
    dsimp
    ring
  rw [hfun] at hmul
  refine hmul.congr_deriv ?_
  rw [hdX.deriv, majoranaCase2ODE_apply, reconstructX2_apply, reconstructPhi2_apply]
  have hx_rpow : (Real.exp (-(2 / 3 : ℝ) * majoranaV v s)) ^ (-(1 / 2 : ℝ)) =
      Real.exp ((1 / 3 : ℝ) * majoranaV v s) := by
    rw [← Real.exp_mul]
    congr 1
    ring
  have hphi_rpow : (144 * s ^ 2 * Real.exp (2 * majoranaV v s)) ^ ((3 / 2 : ℝ)) =
      1728 * s ^ 3 * Real.exp (3 * majoranaV v s) := by
    rw [Real.mul_rpow (by positivity) (Real.exp_nonneg _),
      Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 144) (sq_nonneg s),
      ← Real.exp_mul]
    have h144 : (144 : ℝ) ^ ((3 / 2 : ℝ)) = 1728 := by
      have h12 : (144 : ℝ) = (12 : ℝ) ^ (2 : ℝ) := by norm_num
      rw [h12, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 12)]
      norm_num
    have hs3 : (s ^ 2) ^ ((3 / 2 : ℝ)) = s ^ 3 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hspos.le]
      norm_num
    have he3 : 2 * majoranaV v s * (3 / 2 : ℝ) = 3 * majoranaV v s := by ring
    rw [h144, hs3, he3]
  have hexp_comb :
      Real.exp ((1 / 3 : ℝ) * majoranaV v s) * Real.exp (3 * majoranaV v s) *
        Real.exp (-(2 / 3 : ℝ) * majoranaV v s) = Real.exp ((8 / 3 : ℝ) * majoranaV v s) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  rw [hx_rpow, hphi_rpow]
  calc
    -432 * (-(8 / 3 : ℝ) * (s * v s - s ^ 4) / (v s - s ^ 2)) *
          Real.exp ((8 / 3 : ℝ) * majoranaV v s) +
        -432 * v s * (Real.exp ((8 / 3 : ℝ) * majoranaV v s) *
          ((8 / 3 : ℝ) * (s / (v s - s ^ 2))))
      = (-1152 * s ^ 4 / (v s - s ^ 2)) * Real.exp ((8 / 3 : ℝ) * majoranaV v s) := by
          field_simp [hsub]
          ring
    _ = (-1152 * s ^ 4 / (v s - s ^ 2)) *
          (Real.exp ((1 / 3 : ℝ) * majoranaV v s) * Real.exp (3 * majoranaV v s) *
            Real.exp (-(2 / 3 : ℝ) * majoranaV v s)) := by
          rw [hexp_comb]
    _ = Real.exp ((1 / 3 : ℝ) * majoranaV v s) *
          (1728 * s ^ 3 * Real.exp (3 * majoranaV v s)) *
          (-(2 / 3 : ℝ) * s / (v s - s ^ 2) * Real.exp (-(2 / 3 : ℝ) * majoranaV v s)) := by
          field_simp [hsub]
          ring

private lemma reconstructX2_deriv_continuousOn {v : ℝ → ℝ}
    (hcont : ContinuousOn v (Set.Icc 0 1))
    (hgt : ∀ r ∈ Set.Ico 0 1, r ^ 2 < v r) :
    ContinuousOn (fun r => -(2 / 3 : ℝ) * r / (v r - r ^ 2) * reconstructX2 v r)
      (Set.Ioo 0 1) := by
  have hX_cont : ContinuousOn (reconstructX2 v) (Set.Ioo 0 1) := fun _r hr =>
    (reconstructX2_hasDerivAt hr hcont hgt).continuousAt.continuousWithinAt
  have hv_sub : ContinuousOn v (Set.Ioo 0 1) := hcont.mono Set.Ioo_subset_Icc_self
  refine ((continuousOn_const.mul continuousOn_id).div
    (hv_sub.sub (continuousOn_id.pow 2)) ?_).mul hX_cont
  intro r hr
  exact (sub_pos.mpr (hgt r ⟨hr.1.le, hr.2⟩)).ne'

/-- First derivative $\Phi'(x(s)) = -\mathrm{reconstructNegPhi2Deriv}(v, s)$ recovered via the local
inverse of $x(s)$. -/
theorem reconstructPhi2_sol_hasDerivAt {v Phi : ℝ → ℝ} {s : ℝ}
    (hs : s ∈ Set.Ioo 0 1)
    (hcont : ContinuousOn v (Set.Icc 0 1))
    (hgt : ∀ r ∈ Set.Ico 0 1, r ^ 2 < v r)
    (hPhi_eq : ∀ r ∈ Set.Ioo 0 1, Phi (reconstructX2 v r) = reconstructPhi2 v r) :
    HasDerivAt Phi (-reconstructNegPhi2Deriv v s) (reconstructX2 v s) := by
  let x' : ℝ → ℝ := fun r => -(2 / 3 : ℝ) * r / (v r - r ^ 2) * reconstructX2 v r
  have hx'_cont := reconstructX2_deriv_continuousOn hcont hgt
  have hx_strict : HasStrictDerivAt (reconstructX2 v) (x' s) s := by
    refine hasStrictDerivAt_of_hasDerivAt_of_continuousAt ?_
      (hx'_cont.continuousAt (Ioo_mem_nhds hs.1 hs.2))
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with r hr
    exact reconstructX2_hasDerivAt hr hcont hgt
  have hx'_ne : x' s ≠ 0 := by
    have h0 := reconstructX2_deriv_neg hs hcont hgt
    rw [(reconstructX2_hasDerivAt hs hcont hgt).deriv] at h0
    exact h0.ne
  let τ : ℝ → ℝ := hx_strict.localInverse (reconstructX2 v) (x' s) s hx'_ne
  have hτ_deriv : HasStrictDerivAt τ (x' s)⁻¹ (reconstructX2 v s) :=
    hx_strict.to_localInverse hx'_ne
  have hτ_at : τ (reconstructX2 v s) = s :=
    (hx_strict.eventually_left_inverse hx'_ne).self_of_nhds
  have hτ_mem : ∀ᶠ y in nhds (reconstructX2 v s), τ y ∈ Set.Ioo 0 1 := by
    refine hτ_deriv.hasDerivAt.continuousAt.preimage_mem_nhds ?_
    rw [hτ_at]; exact Ioo_mem_nhds hs.1 hs.2
  have hPhi_local : Phi =ᶠ[nhds (reconstructX2 v s)] fun y => reconstructPhi2 v (τ y) := by
    filter_upwards [hτ_mem, hx_strict.eventually_right_inverse hx'_ne] with y hy_mem hy_right
    calc
      Phi y = Phi (reconstructX2 v (τ y)) := by rw [hy_right]
      _ = reconstructPhi2 v (τ y) := hPhi_eq (τ y) hy_mem
  have hPhi2_s :
      HasDerivAt (reconstructPhi2 v)
        (-reconstructNegPhi2Deriv v (τ (reconstructX2 v s)) *
          deriv (reconstructX2 v) (τ (reconstructX2 v s)))
        (τ (reconstructX2 v s)) := by
    rw [hτ_at]
    exact reconstructPhi2_hasDerivAt hs hcont hgt
  have hcomp := hPhi2_s.comp (reconstructX2 v s) hτ_deriv.hasDerivAt
  refine (hcomp.congr_of_eventuallyEq hPhi_local).congr_deriv ?_
  have hdx : deriv (reconstructX2 v) s = x' s := (reconstructX2_hasDerivAt hs hcont hgt).deriv
  rw [hτ_at, hdx]
  field_simp [hx'_ne]

/-- Parametric solution of the second-order Thomas--Fermi equation: if $\Phi$ satisfies
$\Phi(x(r)) = 144 r^2 \exp(2 V(r))$ for $r \in (0, 1)$,
then $\Phi$ is positive and twice differentiable at $x(s)$ with
$\Phi'(x(s)) = -\mathrm{reconstructNegPhi2Deriv}(v, s)$ and solves
$\Phi''(x) = x^{-1/2}\Phi(x)^{3/2}$ at $x = x(s)$. -/
theorem reconstructPhi2_solves_tf {v Phi : ℝ → ℝ} {s : ℝ}
    (hs : s ∈ Set.Ioo 0 1)
    (hcont : ContinuousOn v (Set.Icc 0 1))
    (hgt : ∀ r ∈ Set.Ico 0 1, r ^ 2 < v r)
    (hode : ∀ r ∈ Set.Ioo 0 1, HasDerivAt v (majoranaCase2ODE r (v r)) r)
    (hPhi_eq : ∀ r ∈ Set.Ioo 0 1, Phi (reconstructX2 v r) = reconstructPhi2 v r) :
    0 < reconstructX2 v s ∧
    0 < Phi (reconstructX2 v s) ∧
    HasDerivAt Phi (-reconstructNegPhi2Deriv v s) (reconstructX2 v s) ∧
    HasDerivAt Phi (deriv Phi (reconstructX2 v s)) (reconstructX2 v s) ∧
    HasDerivAt (deriv Phi)
      (tfRhs (reconstructX2 v s) (Phi (reconstructX2 v s))) (reconstructX2 v s) := by
  let x' : ℝ → ℝ := fun r => -(2 / 3 : ℝ) * r / (v r - r ^ 2) * reconstructX2 v r
  have hx'_cont := reconstructX2_deriv_continuousOn hcont hgt
  have hx_strict : HasStrictDerivAt (reconstructX2 v) (x' s) s := by
    refine hasStrictDerivAt_of_hasDerivAt_of_continuousAt ?_
      (hx'_cont.continuousAt (Ioo_mem_nhds hs.1 hs.2))
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with r hr
    exact reconstructX2_hasDerivAt hr hcont hgt
  have hx'_ne : x' s ≠ 0 := by
    have h0 := reconstructX2_deriv_neg hs hcont hgt
    rw [(reconstructX2_hasDerivAt hs hcont hgt).deriv] at h0
    exact h0.ne
  let τ : ℝ → ℝ := hx_strict.localInverse (reconstructX2 v) (x' s) s hx'_ne
  have hτ_deriv : HasStrictDerivAt τ (x' s)⁻¹ (reconstructX2 v s) :=
    hx_strict.to_localInverse hx'_ne
  have hτ_at : τ (reconstructX2 v s) = s :=
    (hx_strict.eventually_left_inverse hx'_ne).self_of_nhds
  have hτ_mem : ∀ᶠ y in nhds (reconstructX2 v s), τ y ∈ Set.Ioo 0 1 := by
    refine hτ_deriv.hasDerivAt.continuousAt.preimage_mem_nhds ?_
    rw [hτ_at]; exact Ioo_mem_nhds hs.1 hs.2
  have hdPhi_at : HasDerivAt Phi (-reconstructNegPhi2Deriv v s) (reconstructX2 v s) :=
    reconstructPhi2_sol_hasDerivAt hs hcont hgt hPhi_eq
  have hdPhi_ev :
      deriv Phi =ᶠ[nhds (reconstructX2 v s)] fun y => -reconstructNegPhi2Deriv v (τ y) := by
    filter_upwards [hτ_mem, hx_strict.eventually_right_inverse hx'_ne] with y hy_mem hy_right
    calc
      deriv Phi y = deriv Phi (reconstructX2 v (τ y)) := by rw [hy_right]
      _ = -reconstructNegPhi2Deriv v (τ y) :=
        (reconstructPhi2_sol_hasDerivAt hy_mem hcont hgt hPhi_eq).deriv
  have hd2_s :
      HasDerivAt (fun r => -reconstructNegPhi2Deriv v r)
        ((reconstructX2 v (τ (reconstructX2 v s))) ^ (-(1 / 2 : ℝ)) *
          (reconstructPhi2 v (τ (reconstructX2 v s))) ^ ((3 / 2 : ℝ)) *
          deriv (reconstructX2 v) (τ (reconstructX2 v s)))
        (τ (reconstructX2 v s)) := by
    rw [hτ_at]
    exact reconstructNegPhi2Deriv_hasDerivAt hs hcont hgt (hode s hs)
  have hd2_comp := hd2_s.comp (reconstructX2 v s) hτ_deriv.hasDerivAt
  have hd2_at : HasDerivAt (deriv Phi)
      ((reconstructX2 v s) ^ (-(1 / 2 : ℝ)) * (reconstructPhi2 v s) ^ ((3 / 2 : ℝ)))
      (reconstructX2 v s) := by
    refine (hd2_comp.congr_of_eventuallyEq hdPhi_ev).congr_deriv ?_
    have hdx : deriv (reconstructX2 v) s = x' s := (reconstructX2_hasDerivAt hs hcont hgt).deriv
    rw [hτ_at, hdx]
    field_simp [hx'_ne]
  have hPhi_pos : 0 < Phi (reconstructX2 v s) := by
    rw [hPhi_eq s hs]
    exact reconstructPhi2_pos v hs.1.ne'
  refine ⟨reconstructX2_pos v s, hPhi_pos, hdPhi_at,
    hdPhi_at.congr_deriv hdPhi_at.deriv.symm, ?_⟩
  rw [tfRhs_of_nonneg hPhi_pos.le, hPhi_eq s hs]
  exact hd2_at

/-- Verification of the homology coordinates along the parametric
reconstruction: $P(\Phi)(x(s)) = 12 s$ and $Q(\Phi)(x(s)) = 432 v(s)$. -/
theorem reconstructPhi2_homPQ {v Phi : ℝ → ℝ} {s : ℝ}
    (hs : s ∈ Set.Ioo 0 1)
    (hcont : ContinuousOn v (Set.Icc 0 1))
    (hgt : ∀ r ∈ Set.Ico 0 1, r ^ 2 < v r)
    (hPhi_eq : ∀ r ∈ Set.Ioo 0 1, Phi (reconstructX2 v r) = reconstructPhi2 v r) :
    homP Phi (reconstructX2 v s) = 12 * s ∧
      homQ Phi (reconstructX2 v s) = 432 * v s := by
  have hdPhi_val : deriv Phi (reconstructX2 v s) = -reconstructNegPhi2Deriv v s :=
    (reconstructPhi2_sol_hasDerivAt hs hcont hgt hPhi_eq).deriv
  have hPhi_pos : 0 < Phi (reconstructX2 v s) := by
    rw [hPhi_eq s hs]
    exact reconstructPhi2_pos v hs.1.ne'
  refine ⟨?_, ?_⟩
  · rw [homP_apply_of_pos hPhi_pos, hPhi_eq s hs, reconstructX2_apply, reconstructPhi2_apply,
      ← Real.exp_mul,
      Real.mul_rpow (by positivity) (Real.exp_nonneg _),
      Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 144) (sq_nonneg s),
      ← Real.exp_mul]
    have h144 : (144 : ℝ) ^ ((1 / 2 : ℝ)) = 12 := by
      have h12 : (144 : ℝ) = (12 : ℝ) ^ (2 : ℝ) := by norm_num
      rw [h12, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 12)]
      norm_num
    have hs1 : (s ^ 2) ^ ((1 / 2 : ℝ)) = s := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hs.1.le]
      norm_num
    have hexp_cancel :
        Real.exp (-(2 / 3 : ℝ) * majoranaV v s * (3 / 2 : ℝ)) *
          Real.exp (2 * majoranaV v s * (1 / 2 : ℝ)) = 1 := by
      rw [← Real.exp_add]
      have hzero : -(2 / 3 : ℝ) * majoranaV v s * (3 / 2 : ℝ) +
          2 * majoranaV v s * (1 / 2 : ℝ) = 0 := by ring
      rw [hzero, Real.exp_zero]
    rw [h144, hs1]
    calc
      Real.exp (-(2 / 3 : ℝ) * majoranaV v s * (3 / 2 : ℝ)) *
          (12 * s * Real.exp (2 * majoranaV v s * (1 / 2 : ℝ)))
        = 12 * s * (Real.exp (-(2 / 3 : ℝ) * majoranaV v s * (3 / 2 : ℝ)) *
            Real.exp (2 * majoranaV v s * (1 / 2 : ℝ))) := by ring
      _ = 12 * s := by rw [hexp_cancel, mul_one]
  · rw [homQ_apply, hdPhi_val, reconstructX2_apply, reconstructNegPhi2Deriv_apply,
      ← Real.rpow_natCast, ← Real.exp_mul]
    have hexp_cancel :
        Real.exp (-(2 / 3 : ℝ) * majoranaV v s * (4 : ℕ)) *
          Real.exp ((8 / 3 : ℝ) * majoranaV v s) = 1 := by
      rw [← Real.exp_add]
      have hzero : -(2 / 3 : ℝ) * majoranaV v s * (4 : ℕ) +
          (8 / 3 : ℝ) * majoranaV v s = 0 := by push_cast; ring
      rw [hzero, Real.exp_zero]
    calc
      -Real.exp (-(2 / 3 : ℝ) * majoranaV v s * (4 : ℕ)) *
          -(432 * v s * Real.exp ((8 / 3 : ℝ) * majoranaV v s))
        = 432 * v s * (Real.exp (-(2 / 3 : ℝ) * majoranaV v s * (4 : ℕ)) *
            Real.exp ((8 / 3 : ℝ) * majoranaV v s)) := by ring
      _ = 432 * v s := by rw [hexp_cancel, mul_one]

/-! ### Asymptotic Coefficient $\alpha$ and Regularized Integral $\overline{V}$ -/

/-- Regularized integral $\overline{V} = \int_0^1 \left(\frac{3}{2\sigma(1 - s)} -
\frac{s}{v(s) - s^2}\right)\,ds$. -/
@[expose] noncomputable def majoranaVBar (v : ℝ → ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..1, (3 / (2 * sigma * (1 - s)) - s / (v s - s ^ 2))

lemma majoranaVBar_def (v : ℝ → ℝ) :
    majoranaVBar v =
      ∫ s in (0 : ℝ)..1, (3 / (2 * sigma * (1 - s)) - s / (v s - s ^ 2)) := rfl

/-- Exact algebraic equivalence between the small-$x$ asymptotic factor
$(1 - x^3 \Phi(x)/144) x^{-\sigma}$ and $(1 - s^2)\exp(\frac{2\sigma}{3}V(s))$. -/
theorem reconstruct_asymptotic_factor (v : ℝ → ℝ) (s : ℝ) :
    (1 - (reconstructX2 v s) ^ 3 * reconstructPhi2 v s / 144) * (reconstructX2 v s) ^ (-sigma) =
      (1 - s ^ 2) * Real.exp ((2 * sigma / 3) * majoranaV v s) := by
  rw [reconstructX2_apply, reconstructPhi2_apply, ← Real.rpow_natCast, ← Real.exp_mul,
    ← Real.exp_mul]
  have h1 : Real.exp (-(2 / 3 : ℝ) * majoranaV v s * (3 : ℕ)) *
      (144 * s ^ 2 * Real.exp (2 * majoranaV v s)) / 144 = s ^ 2 := by
    have hexp : Real.exp (-(2 / 3 : ℝ) * majoranaV v s * (3 : ℕ)) *
        Real.exp (2 * majoranaV v s) = 1 := by
      rw [← Real.exp_add]
      have hzero : -(2 / 3 : ℝ) * majoranaV v s * (3 : ℕ) + 2 * majoranaV v s = 0 := by
        push_cast
        ring
      rw [hzero, Real.exp_zero]
    calc
      Real.exp (-(2 / 3 : ℝ) * majoranaV v s * (3 : ℕ)) *
          (144 * s ^ 2 * Real.exp (2 * majoranaV v s)) / 144
        = s ^ 2 * (Real.exp (-(2 / 3 : ℝ) * majoranaV v s * (3 : ℕ)) *
            Real.exp (2 * majoranaV v s)) := by ring
      _ = s ^ 2 := by rw [hexp, mul_one]
  have h2 : -(2 / 3 : ℝ) * majoranaV v s * (-sigma) =
      (2 * sigma / 3) * majoranaV v s := by ring
  rw [h1, h2]

/-- Partial regularized integral identity for $s \in (0, 1)$:
$\int_0^s \left(\frac{3}{2\sigma(1 - s')} - \frac{s'}{v(s') - {s'}^2}\right)\,ds' =
-\frac{3}{2\sigma}\log(1 - s) - V(s)$. -/
theorem regularized_majoranaV_eq {v : ℝ → ℝ} {s : ℝ}
    (hs : s ∈ Set.Ioo 0 1)
    (hcont : ContinuousOn v (Set.Icc 0 1))
    (hgt : ∀ r ∈ Set.Ico 0 1, r ^ 2 < v r) :
    (∫ s' in (0 : ℝ)..s, (3 / (2 * sigma * (1 - s')) - s' / (v s' - s' ^ 2))) =
      -(3 / (2 * sigma)) * Real.log (1 - s) - majoranaV v s := by
  have hsig : sigma ≠ 0 := sigma_pos.ne'
  have hcont_log_integrand :
      ContinuousOn (fun r : ℝ => 3 / (2 * sigma * (1 - r))) (Set.Icc 0 s) := by
    refine continuousOn_const.div
      (continuousOn_const.mul (continuousOn_const.sub continuousOn_id)) ?_
    intro r hr
    have hr1 : 1 - r ≠ 0 := by linarith [hr.2, hs.2]
    exact mul_ne_zero (mul_ne_zero (by norm_num) hsig) hr1
  have hint1 : IntervalIntegrable (fun r : ℝ => 3 / (2 * sigma * (1 - r))) volume 0 s :=
    hcont_log_integrand.intervalIntegrable_of_Icc hs.1.le
  have hint2 : IntervalIntegrable (fun r => r / (v r - r ^ 2)) volume 0 s :=
    (majoranaV_integrand_continuousOn hs.2 hcont hgt).intervalIntegrable_of_Icc hs.1.le
  have hderiv_anti : ∀ r ∈ Set.uIcc (0 : ℝ) s,
      HasDerivAt (fun t => -(3 / (2 * sigma)) * Real.log (1 - t))
        (3 / (2 * sigma * (1 - r))) r := by
    intro r hr
    rw [Set.uIcc_of_le hs.1.le] at hr
    have hr1 : 1 - r ≠ 0 := by linarith [hr.2, hs.2]
    have hd1 : HasDerivAt (fun t : ℝ => 1 - t) (-1) r := by
      simpa using (hasDerivAt_id r).const_sub (1 : ℝ)
    have hd2 : HasDerivAt (fun t => Real.log (1 - t)) ((1 - r)⁻¹ * (-1)) r :=
      (Real.hasDerivAt_log hr1).comp r hd1
    refine (hd2.const_mul (-(3 / (2 * sigma)))).congr_deriv ?_
    field_simp [hsig, hr1]
  have hftc : (∫ s' in (0 : ℝ)..s, 3 / (2 * sigma * (1 - s'))) =
      -(3 / (2 * sigma)) * Real.log (1 - s) := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_anti hint1
    simp only [sub_zero, Real.log_one, mul_zero] at h
    exact h
  rw [intervalIntegral.integral_sub hint1 hint2, hftc, majoranaV_def]

/-- Exact exponential identity for $s \in (0, 1)$:
$(1 - s^2)\exp\left(\frac{2\sigma}{3}V(s)\right) =
(1 + s)\exp\left(-\frac{2\sigma}{3}\int_0^s \left(\frac{3}{2\sigma(1 - s')} -
\frac{s'}{v(s') - {s'}^2}\right)\,ds'\right)$. -/
theorem asymptotic_factor_eq_regularized {v : ℝ → ℝ} {s : ℝ}
    (hs : s ∈ Set.Ioo 0 1)
    (hcont : ContinuousOn v (Set.Icc 0 1))
    (hgt : ∀ r ∈ Set.Ico 0 1, r ^ 2 < v r) :
    (1 - s ^ 2) * Real.exp ((2 * sigma / 3) * majoranaV v s) =
      (1 + s) * Real.exp (-(2 * sigma / 3) *
        ∫ s' in (0 : ℝ)..s, (3 / (2 * sigma * (1 - s')) - s' / (v s' - s' ^ 2))) := by
  have hreg := regularized_majoranaV_eq hs hcont hgt
  have hsig : sigma ≠ 0 := sigma_pos.ne'
  have h1s_pos : 0 < 1 - s := sub_pos.mpr hs.2
  have h1s_ne : 1 - s ≠ 0 := h1s_pos.ne'
  rw [hreg]
  have hexp_split :
      -(2 * sigma / 3) * (-(3 / (2 * sigma)) * Real.log (1 - s) - majoranaV v s) =
        Real.log (1 - s) + (2 * sigma / 3) * majoranaV v s := by
    field_simp [hsig]
    ring
  rw [hexp_split, Real.exp_add, Real.exp_log h1s_pos]
  ring

/-- Limit formula for the small-$x$ asymptotic coefficient $\alpha$ as $s \to 1^-$:
$\lim_{s \to 1^-} (1 - s^2)\exp\left(\frac{2\sigma}{3}V(s)\right) =
2\exp\left(-\frac{2\sigma}{3}\overline{V}\right)$. -/
theorem tendsto_asymptotic_alpha {v : ℝ → ℝ}
    (hcont : ContinuousOn v (Set.Icc 0 1))
    (hgt : ∀ r ∈ Set.Ico 0 1, r ^ 2 < v r)
    (hint : IntervalIntegrable
      (fun s => 3 / (2 * sigma * (1 - s)) - s / (v s - s ^ 2)) volume 0 1) :
    Tendsto (fun s => (1 - s ^ 2) * Real.exp ((2 * sigma / 3) * majoranaV v s))
      (nhdsWithin 1 (Set.Iio 1))
      (nhds (2 * Real.exp (-(2 * sigma / 3) * majoranaVBar v))) := by
  have hcont_prim : ContinuousOn
      (fun s => ∫ s' in (0 : ℝ)..s, (3 / (2 * sigma * (1 - s')) - s' / (v s' - s' ^ 2)))
      (Set.uIcc (0 : ℝ) 1) :=
    intervalIntegral.continuousOn_primitive_interval' hint (Set.left_mem_uIcc)
  rw [Set.uIcc_of_le zero_le_one] at hcont_prim
  have ht_prim : Tendsto
      (fun s => ∫ s' in (0 : ℝ)..s, (3 / (2 * sigma * (1 - s')) - s' / (v s' - s' ^ 2)))
      (nhdsWithin 1 (Set.Iio 1)) (nhds (majoranaVBar v)) := by
    have hc : Tendsto
        (fun s => ∫ s' in (0 : ℝ)..s, (3 / (2 * sigma * (1 - s')) - s' / (v s' - s' ^ 2)))
        (nhdsWithin 1 (Set.Icc 0 1)) (nhds (majoranaVBar v)) := by
      rw [majoranaVBar_def]
      exact (hcont_prim 1 ⟨zero_le_one, le_rfl⟩).tendsto
    rw [nhdsWithin_Iio_one_eq_Ioo zero_lt_one]
    have hsub : Set.Ioo (1 - (1 : ℝ)) 1 ⊆ Set.Icc 0 1 := by
      intro s hs
      exact ⟨by linarith [hs.1], hs.2.le⟩
    exact hc.mono_left (nhdsWithin_mono 1 hsub)
  have ht_rhs : Tendsto
      (fun s => (1 + s) * Real.exp (-(2 * sigma / 3) *
        ∫ s' in (0 : ℝ)..s, (3 / (2 * sigma * (1 - s')) - s' / (v s' - s' ^ 2))))
      (nhdsWithin 1 (Set.Iio 1))
      (nhds (2 * Real.exp (-(2 * sigma / 3) * majoranaVBar v))) := by
    have hid : Tendsto (fun s : ℝ => s) (nhdsWithin 1 (Set.Iio 1)) (nhds 1) :=
      tendsto_nhdsWithin_of_tendsto_nhds continuous_id.continuousAt.tendsto
    have h1s : Tendsto (fun s : ℝ => 1 + s) (nhdsWithin 1 (Set.Iio 1)) (nhds 2) := by
      have h := (tendsto_const_nhds (x := (1 : ℝ))).add hid
      norm_num at h
      exact h
    have hexp : Tendsto
        (fun s => Real.exp (-(2 * sigma / 3) *
          ∫ s' in (0 : ℝ)..s, (3 / (2 * sigma * (1 - s')) - s' / (v s' - s' ^ 2))))
        (nhdsWithin 1 (Set.Iio 1))
        (nhds (Real.exp (-(2 * sigma / 3) * majoranaVBar v))) :=
      Real.continuous_exp.continuousAt.tendsto.comp (ht_prim.const_mul (-(2 * sigma / 3)))
    exact h1s.mul hexp
  have hev : (fun s => (1 - s ^ 2) * Real.exp ((2 * sigma / 3) * majoranaV v s))
      =ᶠ[nhdsWithin 1 (Set.Iio 1)]
      (fun s => (1 + s) * Real.exp (-(2 * sigma / 3) *
        ∫ s' in (0 : ℝ)..s, (3 / (2 * sigma * (1 - s')) - s' / (v s' - s' ^ 2)))) := by
    rw [nhdsWithin_Iio_one_eq_Ioo zero_lt_one]
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs' : s ∈ Set.Ioo 0 1 := ⟨by linarith [hs.1], hs.2⟩
    exact asymptotic_factor_eq_regularized hs' hcont hgt
  exact ht_rhs.congr' hev.symm

/-- Logarithmic form $\log(2/\alpha) = \frac{2\sigma}{3}\overline{V}$ of the Case (ii)
asymptotic relation. -/
theorem log_alpha_eq_two_sigma_thirds_VBar {v : ℝ → ℝ} {alpha : ℝ}
    (halpha : alpha = 2 * Real.exp (-(2 * sigma / 3) * majoranaVBar v)) :
    Real.log (2 / alpha) = (2 * sigma / 3) * majoranaVBar v := by
  have hexp : 0 < Real.exp (-(2 * sigma / 3) * majoranaVBar v) := Real.exp_pos _
  rw [halpha]
  have hdiv :
      (2 : ℝ) / (2 * Real.exp (-(2 * sigma / 3) * majoranaVBar v)) =
        Real.exp ((2 * sigma / 3) * majoranaVBar v) := by
    rw [div_eq_iff (mul_ne_zero (by norm_num) hexp.ne')]
    calc
      (2 : ℝ) = 2 * 1 := (mul_one _).symm
      _ = 2 * (Real.exp ((2 * sigma / 3) * majoranaVBar v) *
            Real.exp (-(2 * sigma / 3) * majoranaVBar v)) := by
          rw [← Real.exp_add, show (2 * sigma / 3) * majoranaVBar v +
            -(2 * sigma / 3) * majoranaVBar v = 0 by ring, Real.exp_zero]
      _ = Real.exp ((2 * sigma / 3) * majoranaVBar v) *
            (2 * Real.exp (-(2 * sigma / 3) * majoranaVBar v)) := by ring
  rw [hdiv, Real.log_exp]

lemma majoranaV_pos {v : ℝ → ℝ} {s : ℝ}
    (hs : s ∈ Set.Ioo 0 1)
    (hcont : ContinuousOn v (Set.Icc 0 1))
    (hgt : ∀ r ∈ Set.Ico 0 1, r ^ 2 < v r) :
    0 < majoranaV v s := by
  have hint : IntervalIntegrable (fun r => r / (v r - r ^ 2)) volume 0 s :=
    (majoranaV_integrand_continuousOn hs.2 hcont hgt).intervalIntegrable_of_Icc hs.1.le
  refine intervalIntegral.intervalIntegral_pos_of_pos_on hint ?_ hs.1
  intro r hr
  exact div_pos hr.1 (sub_pos.mpr (hgt r ⟨hr.1.le, lt_trans hr.2 hs.2⟩))

lemma reconstructX2_lt_one {v : ℝ → ℝ} {s : ℝ}
    (hs : s ∈ Set.Ioo 0 1)
    (hcont : ContinuousOn v (Set.Icc 0 1))
    (hgt : ∀ r ∈ Set.Ico 0 1, r ^ 2 < v r) :
    reconstructX2 v s < 1 := by
  rw [reconstructX2_apply, Real.exp_lt_one_iff]
  linarith [majoranaV_pos hs hcont hgt]

/-- Limit $x(s) \to 1^-$ as $s \to 0^+$ along the Case (ii) reconstruction. -/
theorem reconstructX2_tendsto_one {v : ℝ → ℝ}
    (hcont : ContinuousOn v (Set.Icc 0 1))
    (hgt : ∀ r ∈ Set.Ico 0 1, r ^ 2 < v r) :
    Tendsto (reconstructX2 v) (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 1 (Set.Iio 1)) := by
  have hcont_int := majoranaV_integrand_continuousOn (by norm_num : (1 / 2 : ℝ) < 1) hcont hgt
  have hprim : ContinuousOn (majoranaV v) (Set.uIcc 0 (1 / 2)) :=
    intervalIntegral.continuousOn_primitive_interval'
      (hcont_int.intervalIntegrable_of_Icc (by norm_num)) Set.left_mem_uIcc
  rw [Set.uIcc_of_le (by norm_num)] at hprim
  have hV_lim : Tendsto (majoranaV v) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hc : Tendsto (majoranaV v) (nhdsWithin 0 (Set.Icc 0 (1 / 2))) (nhds 0) := by
      simpa [majoranaV_zero] using (hprim 0 ⟨le_rfl, by norm_num⟩).tendsto
    have hnhds : nhdsWithin (0 : ℝ) (Set.Ioo 0 (1 / 2)) = nhdsWithin 0 (Set.Ioi 0) := by
      apply le_antisymm (nhdsWithin_mono 0 Set.Ioo_subset_Ioi_self)
      rw [nhdsWithin_le_iff, mem_nhdsWithin_iff_eventually]
      filter_upwards [eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2)] with s hlt hpos
      exact ⟨hpos, hlt⟩
    rw [← hnhds]
    exact hc.mono_left (nhdsWithin_mono 0 Set.Ioo_subset_Icc_self)
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_, ?_⟩
  · have hm := hV_lim.const_mul (-(2 / 3 : ℝ))
    rw [mul_zero] at hm
    have hexp := (Real.continuous_exp.tendsto 0).comp hm
    rw [Real.exp_zero] at hexp
    exact hexp.congr fun x => by simp [reconstructX2_apply]
  · have hnhds : ∀ᶠ s in nhdsWithin (0 : ℝ) (Set.Ioi 0), s ∈ Set.Ioo (0 : ℝ) 1 :=
      Filter.Eventually.and self_mem_nhdsWithin
        ((eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds)
    filter_upwards [hnhds] with s hs
    exact reconstructX2_lt_one hs hcont hgt

/-- Limit $x(s) \to 0^+$ as $s \to 1^-$ along the Case (ii) reconstruction. -/
theorem reconstructX2_tendsto_zero {v : ℝ → ℝ}
    (hcont : ContinuousOn v (Set.Icc 0 1))
    (hgt : ∀ r ∈ Set.Ico 0 1, r ^ 2 < v r)
    (hint : IntervalIntegrable
      (fun s => 3 / (2 * sigma * (1 - s)) - s / (v s - s ^ 2)) volume 0 1) :
    Tendsto (reconstructX2 v) (nhdsWithin 1 (Set.Iio 1)) (nhdsWithin 0 (Set.Ioi 0)) := by
  have hprim : ContinuousOn
      (fun s => ∫ s' in (0 : ℝ)..s, (3 / (2 * sigma * (1 - s')) - s' / (v s' - s' ^ 2)))
      (Set.uIcc (0 : ℝ) 1) :=
    intervalIntegral.continuousOn_primitive_interval' hint Set.left_mem_uIcc
  rw [Set.uIcc_of_le zero_le_one] at hprim
  have ht_prim : Tendsto
      (fun s => ∫ s' in (0 : ℝ)..s, (3 / (2 * sigma * (1 - s')) - s' / (v s' - s' ^ 2)))
      (nhdsWithin 1 (Set.Iio 1)) (nhds (majoranaVBar v)) := by
    have hc : Tendsto
        (fun s => ∫ s' in (0 : ℝ)..s, (3 / (2 * sigma * (1 - s')) - s' / (v s' - s' ^ 2)))
        (nhdsWithin 1 (Set.Icc 0 1)) (nhds (majoranaVBar v)) := by
      rw [majoranaVBar_def]
      exact (hprim 1 ⟨zero_le_one, le_rfl⟩).tendsto
    rw [nhdsWithin_Iio_one_eq_Ioo zero_lt_one]
    exact hc.mono_left (nhdsWithin_mono 1 (fun s hs => ⟨by linarith [hs.1], hs.2.le⟩))
  have h1s_pow : Tendsto (fun s : ℝ => (1 - s) ^ (1 / sigma))
      (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := by
    have hsig : 0 < 1 / sigma := div_pos one_pos sigma_pos
    have hc : Continuous (fun s : ℝ => (1 - s) ^ (1 / sigma)) :=
      (continuous_const.sub continuous_id).rpow_const (fun _ => Or.inr hsig.le)
    have ht := tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Iio (1 : ℝ)) (hc.tendsto 1)
    rwa [sub_self, Real.zero_rpow hsig.ne'] at ht
  have hexp : Tendsto
      (fun s => Real.exp ((2 / 3 : ℝ) *
        ∫ s' in (0 : ℝ)..s, (3 / (2 * sigma * (1 - s')) - s' / (v s' - s' ^ 2))))
      (nhdsWithin 1 (Set.Iio 1)) (nhds (Real.exp ((2 / 3 : ℝ) * majoranaVBar v))) :=
    (Real.continuous_exp.tendsto _).comp (ht_prim.const_mul (2 / 3 : ℝ))
  have hprod := h1s_pow.mul hexp
  rw [zero_mul] at hprod
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_, ?_⟩
  · refine hprod.congr' ?_
    rw [nhdsWithin_Iio_one_eq_Ioo zero_lt_one]
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs' : s ∈ Set.Ioo 0 1 := ⟨by linarith [hs.1], hs.2⟩
    have hreg := regularized_majoranaV_eq hs' hcont hgt
    have hsig : sigma ≠ 0 := sigma_pos.ne'
    have hV : majoranaV v s = -(3 / (2 * sigma)) * Real.log (1 - s) -
        ∫ s' in (0 : ℝ)..s, (3 / (2 * sigma * (1 - s')) - s' / (v s' - s' ^ 2)) := by
      linarith
    rw [reconstructX2_apply, hV,
      show -(2 / 3 : ℝ) * (-(3 / (2 * sigma)) * Real.log (1 - s) -
          ∫ s' in (0 : ℝ)..s, (3 / (2 * sigma * (1 - s')) - s' / (v s' - s' ^ 2))) =
        Real.log (1 - s) * (1 / sigma) + (2 / 3 : ℝ) *
          ∫ s' in (0 : ℝ)..s, (3 / (2 * sigma * (1 - s')) - s' / (v s' - s' ^ 2)) by
        field_simp [hsig]; ring,
      Real.exp_add, Real.rpow_def_of_pos (sub_pos.mpr hs'.2)]
  · filter_upwards [self_mem_nhdsWithin] with s _
    exact reconstructX2_pos v s

/-- Case (ii) origin limits $P(x) \to 12$, $Q(x) \to 432$, and
$R(x) \to (3/16)^{1/3}$ as $x \to 0^+$ along any weakly-ionized Thomas--Fermi
solution. -/
theorem homPQR_tendsto_zero_ionized {Phi : ℝ → ℝ} {Lam alpha : ℝ}
    (hPhi : IsIonizedTFSolution Phi Lam alpha) :
    Tendsto (homP Phi) (nhdsWithin 0 (Set.Ioi 0)) (nhds 12) ∧
    Tendsto (homQ Phi) (nhdsWithin 0 (Set.Ioi 0)) (nhds 432) ∧
    Tendsto (homR Phi) (nhdsWithin 0 (Set.Ioi 0)) (nhds ((3 / 16 : ℝ) ^ ((1 / 3 : ℝ)))) := by
  have hx3Phi : Tendsto (fun x : ℝ => x ^ 3 * Phi x) (nhdsWithin 0 (Set.Ioi 0)) (nhds 144) := by
    have hx_sig : Tendsto (fun x : ℝ => x ^ sigma) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have hc : ContinuousAt (fun x : ℝ => x ^ sigma) 0 :=
        Real.continuousAt_rpow_const 0 sigma (Or.inr sigma_pos.le)
      have ht := tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi (0 : ℝ)) hc.tendsto
      rwa [Real.zero_rpow sigma_pos.ne'] at ht
    have h1 : Tendsto (fun x : ℝ => 1 - x ^ 3 * Phi x / 144)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have hprod := hPhi.asymptotic_alpha.mul hx_sig
      rw [mul_zero] at hprod
      refine hprod.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
      rw [mul_assoc, ← Real.rpow_add hx, neg_add_cancel, Real.rpow_zero, mul_one]
    have hmul := ((tendsto_const_nhds (x := (1 : ℝ))).sub h1).const_mul (144 : ℝ)
    rw [sub_zero, mul_one] at hmul
    exact hmul.congr (fun x => by ring)
  have hev_Ioo : ∀ᶠ x in nhdsWithin (0 : ℝ) (Set.Ioi 0), x ∈ Set.Ioo (0 : ℝ) 1 :=
    Filter.Eventually.and self_mem_nhdsWithin
      ((eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds)
  have hP : Tendsto (homP Phi) (nhdsWithin 0 (Set.Ioi 0)) (nhds 12) := by
    have hc := (Real.continuousAt_rpow_const 144 (1 / 2) (Or.inl (by norm_num))).tendsto.comp
      hx3Phi
    have h144 : (144 : ℝ) ^ ((1 / 2 : ℝ)) = 12 := by
      rw [show (144 : ℝ) = (12 : ℝ) ^ (2 : ℝ) by norm_num,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 12)]
      norm_num
    rw [h144] at hc
    refine hc.congr' ?_
    filter_upwards [hev_Ioo] with x hx
    dsimp only [Function.comp]
    rw [homP_apply_of_pos (hPhi.pos hx), Real.mul_rpow (pow_nonneg hx.1.le 3) (hPhi.pos hx).le,
      ← Real.rpow_natCast x 3, ← Real.rpow_mul hx.1.le]
    norm_num
  have hderiv_mono : MonotoneOn (deriv Phi) (Set.Ioo 0 1) :=
    monotoneOn_of_deriv_nonneg (convex_Ioo 0 1)
      (fun x hx => (hPhi.isTFOn.hasDerivAt_deriv_deriv hx).continuousAt.continuousWithinAt)
      (fun x hx => by
        rw [interior_Ioo] at hx
        exact (hPhi.isTFOn.hasDerivAt_deriv_deriv hx).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        rw [interior_Ioo] at hx
        rw [(hPhi.isTFOn.second_deriv_of_pos hx (hPhi.pos hx)).deriv]
        exact mul_nonneg (Real.rpow_nonneg hx.1.le _) (Real.rpow_nonneg (hPhi.pos hx).le _))
  have hQ : Tendsto (homQ Phi) (nhdsWithin 0 (Set.Ioi 0)) (nhds 432) := by
    rw [Metric.tendsto_nhds]
    intro eps heps
    have hc_lim : Tendsto (fun c : ℝ => 144 * (c ^ (-(3 : ℝ)) - 1) / (1 - c))
        (nhdsWithin 1 (Set.Iio 1)) (nhds 432) := by
      have hpoly : Tendsto (fun c : ℝ => 144 * (1 + c + c ^ 2) / c ^ 3)
          (nhdsWithin 1 (Set.Iio 1)) (nhds 432) := by
        have hid : Tendsto (fun c : ℝ => c) (nhdsWithin 1 (Set.Iio 1)) (nhds 1) :=
          continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        have ht := ((tendsto_const_nhds (x := (144 : ℝ))).mul
          (((tendsto_const_nhds (x := (1 : ℝ))).add hid).add (hid.pow 2))).div
          (hid.pow 3) (by norm_num)
        norm_num at ht
        exact ht
      refine hpoly.congr' ?_
      filter_upwards [(eventually_gt_nhds (zero_lt_one : (0 : ℝ) < 1)).filter_mono
        nhdsWithin_le_nhds, self_mem_nhdsWithin] with c hc0 (hc1 : c < 1)
      have hc0_ne : c ≠ 0 := hc0.ne'
      have h1c_ne : 1 - c ≠ 0 := sub_ne_zero.mpr hc1.ne'
      rw [show c ^ (-(3 : ℝ)) = (c ^ 3)⁻¹ by
        rw [← Real.rpow_natCast c 3, Real.rpow_neg hc0.le]; rfl]
      field_simp [hc0_ne, h1c_ne]
      ring
    have hd_lim : Tendsto (fun d : ℝ => 144 * (1 - d ^ (-(3 : ℝ))) / (d - 1))
        (nhdsWithin 1 (Set.Ioi 1)) (nhds 432) := by
      have hpoly : Tendsto (fun d : ℝ => 144 * (1 + d + d ^ 2) / d ^ 3)
          (nhdsWithin 1 (Set.Ioi 1)) (nhds 432) := by
        have hid : Tendsto (fun d : ℝ => d) (nhdsWithin 1 (Set.Ioi 1)) (nhds 1) :=
          continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        have ht := ((tendsto_const_nhds (x := (144 : ℝ))).mul
          (((tendsto_const_nhds (x := (1 : ℝ))).add hid).add (hid.pow 2))).div
          (hid.pow 3) (by norm_num)
        norm_num at ht
        exact ht
      refine hpoly.congr' ?_
      filter_upwards [(eventually_gt_nhds (zero_lt_one : (0 : ℝ) < 1)).filter_mono
        nhdsWithin_le_nhds, self_mem_nhdsWithin] with d hd0 (hd1 : 1 < d)
      have hd0_ne : d ≠ 0 := hd0.ne'
      have hd1_ne : d - 1 ≠ 0 := sub_ne_zero.mpr hd1.ne'
      rw [show d ^ (-(3 : ℝ)) = (d ^ 3)⁻¹ by
        rw [← Real.rpow_natCast d 3, Real.rpow_neg hd0.le]; rfl]
      field_simp [hd0_ne, hd1_ne]
      ring
    have hc_ev : ∀ᶠ c in nhdsWithin (1 : ℝ) (Set.Iio 1),
        144 * (c ^ (-(3 : ℝ)) - 1) / (1 - c) ∈ Metric.ball 432 (eps / 2) ∧
          ((1 / 2 : ℝ) < c ∧ c < 1) :=
      (hc_lim.eventually (Metric.ball_mem_nhds 432 (by linarith))).and
        (((eventually_gt_nhds (by norm_num : (1 / 2 : ℝ) < 1)).filter_mono
          nhdsWithin_le_nhds).and self_mem_nhdsWithin)
    obtain ⟨c, hc_mem, hc_lo, hc_lt1⟩ := hc_ev.exists
    have hc_pos : 0 < c := by linarith
    have hd_ev : ∀ᶠ d in nhdsWithin (1 : ℝ) (Set.Ioi 1),
        144 * (1 - d ^ (-(3 : ℝ))) / (d - 1) ∈ Metric.ball 432 (eps / 2) ∧
          (d < 2 ∧ 1 < d) :=
      (hd_lim.eventually (Metric.ball_mem_nhds 432 (by linarith))).and
        (((eventually_lt_nhds (by norm_num : (1 : ℝ) < 2)).filter_mono
          nhdsWithin_le_nhds).and self_mem_nhdsWithin)
    obtain ⟨d, hd_mem, hd_lt2, hd_gt1⟩ := hd_ev.exists
    have hd_pos : 0 < d := by linarith
    have hc_map : Tendsto (fun x : ℝ => c * x)
        (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 (Set.Ioi 0)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · simpa using ((continuous_const_mul c).continuousAt (x := (0 : ℝ))).tendsto.mono_left
          (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      · filter_upwards [self_mem_nhdsWithin] with x hx
        exact mul_pos hc_pos hx
    have hd_map : Tendsto (fun x : ℝ => d * x)
        (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 (Set.Ioi 0)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · simpa using ((continuous_const_mul d).continuousAt (x := (0 : ℝ))).tendsto.mono_left
          (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      · filter_upwards [self_mem_nhdsWithin] with x hx
        exact mul_pos hd_pos hx
    have hhi_lim : Tendsto (fun x : ℝ => (c ^ (-(3 : ℝ)) * ((c * x) ^ 3 * Phi (c * x)) -
        x ^ 3 * Phi x) / (1 - c)) (nhdsWithin 0 (Set.Ioi 0))
        (nhds (144 * (c ^ (-(3 : ℝ)) - 1) / (1 - c))) := by
      have hcx : Tendsto (fun x : ℝ => (c * x) ^ 3 * Phi (c * x))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 144) := hx3Phi.comp hc_map
      have hlim := (((hcx.const_mul (c ^ (-(3 : ℝ)))).sub hx3Phi).div_const (1 - c))
      rw [show (c ^ (-(3 : ℝ)) * 144 - 144) / (1 - c) = 144 * (c ^ (-(3 : ℝ)) - 1) / (1 - c)
        by ring] at hlim
      exact hlim
    have hlo_lim : Tendsto (fun x : ℝ => (x ^ 3 * Phi x -
        d ^ (-(3 : ℝ)) * ((d * x) ^ 3 * Phi (d * x))) / (d - 1)) (nhdsWithin 0 (Set.Ioi 0))
        (nhds (144 * (1 - d ^ (-(3 : ℝ))) / (d - 1))) := by
      have hdx : Tendsto (fun x : ℝ => (d * x) ^ 3 * Phi (d * x))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 144) := hx3Phi.comp hd_map
      have hlim := ((hx3Phi.sub (hdx.const_mul (d ^ (-(3 : ℝ))))).div_const (d - 1))
      rw [show (144 - d ^ (-(3 : ℝ)) * 144) / (d - 1) = 144 * (1 - d ^ (-(3 : ℝ))) / (d - 1)
        by ring] at hlim
      exact hlim
    have hc_ub : 144 * (c ^ (-(3 : ℝ)) - 1) / (1 - c) < 432 + eps / 2 := by
      rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff] at hc_mem
      linarith
    have hd_lb : 432 - eps / 2 < 144 * (1 - d ^ (-(3 : ℝ))) / (d - 1) := by
      rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff] at hd_mem
      linarith
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2)).filter_mono nhdsWithin_le_nhds,
      hhi_lim.eventually (eventually_lt_nhds hc_ub),
      hlo_lim.eventually (eventually_gt_nhds hd_lb)] with x hx_pos hx_half hN1 hN2
    have hx_lt1 : x < 1 := by linarith
    have hx_mem : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨hx_pos, hx_lt1⟩
    have hcx_lt : c * x < x := mul_lt_of_lt_one_left hx_pos hc_lt1
    have hxd_lt : x < d * x := lt_mul_of_one_lt_left hx_pos hd_gt1
    have hcx_pos : 0 < c * x := mul_pos hc_pos hx_pos
    have hdx_lt1 : d * x < 1 := by nlinarith
    obtain ⟨xi1, hxi1, hsl1⟩ := exists_hasDerivAt_eq_slope Phi (deriv Phi) hcx_lt
      (fun y hy =>
        (hPhi.isTFOn.hasDerivAt_first ⟨lt_of_lt_of_le hcx_pos hy.1,
          lt_of_le_of_lt hy.2 hx_lt1⟩).continuousAt.continuousWithinAt)
      (fun y hy => hPhi.isTFOn.hasDerivAt_first ⟨lt_trans hcx_pos hy.1, lt_trans hy.2 hx_lt1⟩)
    obtain ⟨xi2, hxi2, hsl2⟩ := exists_hasDerivAt_eq_slope Phi (deriv Phi) hxd_lt
      (fun y hy =>
        (hPhi.isTFOn.hasDerivAt_first ⟨lt_of_lt_of_le hx_pos hy.1,
          lt_of_le_of_lt hy.2 hdx_lt1⟩).continuousAt.continuousWithinAt)
      (fun y hy => hPhi.isTFOn.hasDerivAt_first ⟨lt_trans hx_pos hy.1, lt_trans hy.2 hdx_lt1⟩)
    have hxi1_mem : xi1 ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_trans hcx_pos hxi1.1, lt_trans hxi1.2 hx_lt1⟩
    have hxi2_mem : xi2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_trans hx_pos hxi2.1, lt_trans hxi2.2 hdx_lt1⟩
    have hd_lo : deriv Phi xi1 ≤ deriv Phi x := hderiv_mono hxi1_mem hx_mem hxi1.2.le
    have hd_hi : deriv Phi x ≤ deriv Phi xi2 := hderiv_mono hx_mem hxi2_mem hxi2.1.le
    have hQ_hi : homQ Phi x ≤
        (c ^ (-(3 : ℝ)) * ((c * x) ^ 3 * Phi (c * x)) - x ^ 3 * Phi x) / (1 - c) := by
      have h1 : (Phi x - Phi (c * x)) / (x - c * x) ≤ deriv Phi x := hsl1.symm ▸ hd_lo
      have hx4 : 0 ≤ x ^ 4 := pow_nonneg hx_pos.le 4
      have hmul := mul_le_mul_of_nonneg_left h1 hx4
      have hc0_ne : c ≠ 0 := hc_pos.ne'
      have h1c_ne : 1 - c ≠ 0 := sub_ne_zero.mpr hc_lt1.ne'
      have hx_ne : x ≠ 0 := hx_pos.ne'
      rw [homQ_apply, show c ^ (-(3 : ℝ)) = (c ^ 3)⁻¹ by
        rw [← Real.rpow_natCast c 3, Real.rpow_neg hc_pos.le]; rfl]
      have halg : (c ^ 3)⁻¹ * ((c * x) ^ 3 * Phi (c * x)) - x ^ 3 * Phi x =
          -x ^ 3 * (Phi x - Phi (c * x)) := by field_simp [hc0_ne]; ring
      have halg2 : -x ^ 3 * (Phi x - Phi (c * x)) / (1 - c) =
          -(x ^ 4 * ((Phi x - Phi (c * x)) / (x - c * x))) := by
        field_simp [h1c_ne, hx_ne]
      rw [halg, halg2, show -x ^ 4 * deriv Phi x = -(x ^ 4 * deriv Phi x) by ring]
      exact neg_le_neg hmul
    have hQ_lo : (x ^ 3 * Phi x - d ^ (-(3 : ℝ)) * ((d * x) ^ 3 * Phi (d * x))) / (d - 1) ≤
        homQ Phi x := by
      have h1 : deriv Phi x ≤ (Phi (d * x) - Phi x) / (d * x - x) := hsl2.symm ▸ hd_hi
      have hx4 : 0 ≤ x ^ 4 := pow_nonneg hx_pos.le 4
      have hmul := mul_le_mul_of_nonneg_left h1 hx4
      have hd0_ne : d ≠ 0 := hd_pos.ne'
      have hd1_ne : d - 1 ≠ 0 := sub_ne_zero.mpr hd_gt1.ne'
      have hx_ne : x ≠ 0 := hx_pos.ne'
      rw [homQ_apply, show d ^ (-(3 : ℝ)) = (d ^ 3)⁻¹ by
        rw [← Real.rpow_natCast d 3, Real.rpow_neg hd_pos.le]; rfl]
      have halg : x ^ 3 * Phi x - (d ^ 3)⁻¹ * ((d * x) ^ 3 * Phi (d * x)) =
          -x ^ 3 * (Phi (d * x) - Phi x) := by field_simp [hd0_ne]; ring
      have halg2 : -x ^ 3 * (Phi (d * x) - Phi x) / (d - 1) =
          -(x ^ 4 * ((Phi (d * x) - Phi x) / (d * x - x))) := by
        field_simp [hd1_ne, hx_ne]
      rw [halg, halg2, show -x ^ 4 * deriv Phi x = -(x ^ 4 * deriv Phi x) by ring]
      exact neg_le_neg hmul
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩
  refine ⟨hP, hQ, ?_⟩
  have hP_pos : (0 : ℝ) < 12 := by norm_num
  have hc_pow : Tendsto (fun x => homP Phi x ^ (-(8 / 3 : ℝ)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds ((12 : ℝ) ^ (-(8 / 3 : ℝ)))) :=
    (Real.continuousAt_rpow_const 12 (-(8 / 3)) (Or.inl hP_pos.ne')).tendsto.comp hP
  have hmul := hQ.mul hc_pow
  have hval : 432 * (12 : ℝ) ^ (-(8 / 3 : ℝ)) = (3 / 16 : ℝ) ^ ((1 / 3 : ℝ)) := by
    have hpow : (432 * (12 : ℝ) ^ (-(8 / 3 : ℝ))) ^ (3 : ℝ) = 3 / 16 := by
      rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg (by norm_num) _),
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 12)]
      have hexp : -(8 / 3 : ℝ) * 3 = ((-8 : ℤ) : ℝ) := by norm_num
      rw [hexp, Real.rpow_intCast, zpow_neg]
      norm_num
    calc
      432 * (12 : ℝ) ^ (-(8 / 3 : ℝ))
        = ((432 * (12 : ℝ) ^ (-(8 / 3 : ℝ))) ^ (3 : ℝ)) ^ ((1 / 3 : ℝ)) := by
          rw [← Real.rpow_mul (by positivity)]; norm_num
      _ = (3 / 16 : ℝ) ^ ((1 / 3 : ℝ)) := by rw [hpow]
  rw [hval] at hmul
  refine hmul.congr' ?_
  filter_upwards [hev_Ioo] with x hx
  have hPhi_pos := hPhi.pos hx
  rw [homQ_apply, homP_apply_of_pos hPhi_pos, homR_apply_of_pos hPhi_pos,
    Real.mul_rpow (Real.rpow_nonneg hx.1.le _) (Real.rpow_nonneg hPhi_pos.le _),
    ← Real.rpow_mul hx.1.le, ← Real.rpow_mul hPhi_pos.le, ← Real.rpow_natCast x 4]
  have hx0 : x ^ (4 : ℝ) * x ^ ((3 / 2 : ℝ) * -(8 / 3 : ℝ)) = 1 := by
    rw [← Real.rpow_add hx.1]
    norm_num
  calc
    (-x ^ (4 : ℝ) * deriv Phi x) *
        (x ^ ((3 / 2 : ℝ) * -(8 / 3 : ℝ)) * Phi x ^ ((1 / 2 : ℝ) * -(8 / 3 : ℝ)))
      = -(x ^ (4 : ℝ) * x ^ ((3 / 2 : ℝ) * -(8 / 3 : ℝ))) *
          Phi x ^ (-(4 / 3 : ℝ)) * deriv Phi x := by
          rw [show (1 / 2 : ℝ) * -(8 / 3 : ℝ) = -(4 / 3 : ℝ) by norm_num]
          ring
    _ = -Phi x ^ (-(4 / 3 : ℝ)) * deriv Phi x := by rw [hx0]; ring

end Papers.arxiv_2603_29482
