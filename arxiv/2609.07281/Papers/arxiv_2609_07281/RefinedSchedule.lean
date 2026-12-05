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

public import Papers.arxiv_2609_07281.NumericalExample
public import Papers.arxiv_2609_07281.PrescribedTimeTrajectory

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Refined Pointwise Gain Schedule, Integral Threshold, and Sirisena Specialization

This module formalizes the pointwise derivative-factor gain schedule, its improper-integral
prescribed-time threshold, the inverse ODE solution on $[0, T)$, exact prescribed-time
stabilization, post-truncation global exponential stabilization, and the Section IV Sirisena
application from Xie–Zhou (*Semi-Global Exact Prescribed-Time Stabilization of Linear Systems by
Bounded Linear Time-Varying Feedback*, `arXiv:2609.07281v1`) under standard Lean axioms:

1. **Pointwise factor `psiF` and improper integral threshold `refinedThreshold`**:
   Defines $\psi_f(s) = 1 + f(s) / (2 n)$ and $T_f(\gamma_0) = \int_{\gamma_0}^{\infty}
   \psi_f(s) / s^2\,\mathrm{d}s$, establishes integrability on $(\gamma_0, \infty)$,
   convergence of truncated interval integrals to $T_f(\gamma_0)$, strict positivity and the lower
   bound $1 / \gamma_0 < T_f(\gamma_0)$, the uniform comparison bound
   $T_f(\gamma_0) \le (2 n + \delta_{\mathrm{c}}) / (2 n \gamma_0)$, and strict antitonicity of
   $T_f$ on $(0, \infty)$.
2. **Time-to-gain bijection `refinedTimeMap` and inverse ODE solution `refinedGamma`**:
   Defines the strictly increasing time-to-gain map
   $t(g) = (T / T_f(\gamma_0)) \int_{\gamma_0}^{g} \psi_f(s) / s^2\,\mathrm{d}s$ on $(0, \infty)$,
   proves that it maps $[\gamma_0, \infty)$ onto $[0, T)$ with $\lim_{g \to \infty} t(g) = T$, and
   inverts it via `Function.invFunOn` on $(0, \infty)$ to construct `refinedGamma` satisfying
   $\dot{\gamma} = (T_f(\gamma_0) / T) (\gamma^2 / \psi_f(\gamma))$ with $\gamma(0) = \gamma_0$,
   $\lim_{t \to T^-} \gamma(t) = \infty$, and $\lim_{t \to T^-} \int_0^t \gamma(s)\,\mathrm{d}s =
   \infty$.
3. **Refined prescribed-time stabilization and gain truncation**:
   Proves the sublevel Lie derivative decay inequality
   $\dot{V} \le -(1 - T_f(\gamma_0) / T)\,\gamma(t)\,V$, proves exact prescribed-time
   stabilization `solvesPrescribedTimeProblem_refinedGamma` for every $T > T_f(\gamma_0)$, and
   applies gain truncation to obtain global exponentially decaying saturated trajectories in
   `remark_two_refinedGamma`.
4. **Sirisena 4th-order refined-schedule properties**:
   Instantiates strict antitonicity of $T_f$ and closed-ball solvability for
   `(sirisenaA, sirisenaB)` using the explicit polynomial solution `sirisenaP`.

## Main declarations

- `psiF`, `psiF_def`, `psiF_apply`, `one_lt_psiF`, `psiF_pos`, `psiF_le`, `continuousOn_psiF`.
- `refinedThreshold`, `refinedThreshold_def`, `refinedThreshold_apply`,
  `integrableOn_psiF_div_sq`, `tendsto_intervalIntegral_refinedThreshold`,
  `one_div_lt_refinedThreshold`, `refinedThreshold_pos`, `refinedThreshold_le`,
  `strictAntiOn_refinedThreshold`.
- `refinedTimeMap`, `refinedTimeMap_def`, `refinedTimeMap_apply`,
  `hasDerivAt_refinedTimeMap`, `strictMonoOn_refinedTimeMap`, `refinedTimeMap_self`,
  `refinedTimeMap_lt_T`, `tendsto_refinedTimeMap_atTop`, `refinedTimeMap_image_Ici`.
- `refinedGamma`, `refinedGamma_def`, `refinedGamma_zero`, `refinedGamma_ge`,
  `refinedGamma_pos`, `strictMonoOn_refinedGamma`, `continuousOn_refinedGamma`,
  `hasDerivAt_refinedGamma`, `tendsto_refinedGamma_nhdsLT`,
  `tendsto_integral_refinedGamma_nhdsLT`.
- `lyapV_decay_refinedGamma`, `solvesPrescribedTimeProblem_refinedGamma`,
  `remark_two_refinedGamma`.
- `sirisena_strictAntiOn_refinedThreshold`, `sirisena_refinedTime_solvable`.

## Source correspondence

Anchored to compiled `tac0906article.tex` (`arXiv:2609.07281v1`):
- Remark 1 (`\label{remarkgama}`, `\eqref{refinedgamma}`, lines 547–577): `psiF`,
  `refinedThreshold`, `refinedTimeMap`, `refinedGamma`, `hasDerivAt_refinedGamma`,
  `tendsto_refinedGamma_nhdsLT`, `tendsto_integral_refinedGamma_nhdsLT`,
  `lyapV_decay_refinedGamma`, `solvesPrescribedTimeProblem_refinedGamma`, `refinedThreshold_le`.
- Remark 2 gain truncation applied to `\eqref{refinedgamma}` (lines 581–596):
  `remark_two_refinedGamma`.
- Section IV Sirisena refined-threshold monotonicity and solvability (lines 693–697):
  `sirisena_strictAntiOn_refinedThreshold`, `sirisena_refinedTime_solvable`.

## Formalization notes

None.
-/

public section

open Filter MeasureTheory Set Topology
open scoped InnerProductSpace Matrix Topology

namespace Papers.arxiv_2609_07281

/-! ### 1. Pointwise Factor `psiF` and Improper Integral Threshold `refinedThreshold` -/

section PointwiseFactorAndThreshold

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]

/-- Pointwise schedule factor $\psi_f(s) = 1 + f(s) / (2 n)$ formed from the pointwise nested PLE
derivative bound `nestedPFactor A B s`. -/
noncomputable def psiF (A : Matrix n n ℝ) (B : Matrix n m ℝ) (s : ℝ) : ℝ :=
  1 + nestedPFactor A B s / (2 * (Fintype.card n : ℝ))

/-- Definitional expansion of `psiF`. -/
theorem psiF_def (A : Matrix n n ℝ) (B : Matrix n m ℝ) :
    psiF A B = fun s ↦ 1 + nestedPFactor A B s / (2 * (Fintype.card n : ℝ)) := by
  rfl

/-- Pointwise evaluation of `psiF`. -/
@[simp, grind =]
theorem psiF_apply (A : Matrix n n ℝ) (B : Matrix n m ℝ) (s : ℝ) :
    psiF A B s = 1 + nestedPFactor A B s / (2 * (Fintype.card n : ℝ)) := by
  rfl

/-- Pointwise uniform upper bound on `psiF` in terms of `nestedPDeltaC A B`. -/
theorem psiF_le (A : Matrix n n ℝ) (B : Matrix n m ℝ) (s : ℝ) :
    psiF A B s ≤ 1 + nestedPDeltaC A B / (2 * (Fintype.card n : ℝ)) := by
  rw [psiF_apply]
  have hden : 0 ≤ 2 * (Fintype.card n : ℝ) := by positivity
  exact add_le_add le_rfl (div_le_div_of_nonneg_right (nestedPFactor_le_nestedPDeltaC A B s) hden)

/-- Improper integral prescribed-time threshold
$T_f(\gamma_0) = \int_{\gamma_0}^{\infty} \psi_f(s) / s^2\,\mathrm{d}s$. -/
noncomputable def refinedThreshold (A : Matrix n n ℝ) (B : Matrix n m ℝ) (γ₀ : ℝ) : ℝ :=
  ∫ s in Set.Ioi γ₀, psiF A B s / s ^ 2

/-- Definitional expansion of `refinedThreshold`. -/
theorem refinedThreshold_def (A : Matrix n n ℝ) (B : Matrix n m ℝ) :
    refinedThreshold A B = fun γ₀ ↦ ∫ s in Set.Ioi γ₀, psiF A B s / s ^ 2 := by
  rfl

/-- Pointwise evaluation of `refinedThreshold`. -/
@[simp, grind =]
theorem refinedThreshold_apply (A : Matrix n n ℝ) (B : Matrix n m ℝ) (γ₀ : ℝ) :
    refinedThreshold A B γ₀ = ∫ s in Set.Ioi γ₀, psiF A B s / s ^ 2 := by
  rfl

section NonemptyThreshold

variable [Nonempty n]

/-- Under `IsControllableClosedLHP A B` and `0 < s`, `1 < psiF A B s`. -/
theorem one_lt_psiF {A : Matrix n n ℝ} {B : Matrix n m ℝ} {s : ℝ}
    (hAB : IsControllableClosedLHP A B) (hs : 0 < s) :
    1 < psiF A B s := by
  rw [psiF_apply]
  have hf : 0 < nestedPFactor A B s := nestedPFactor_pos hAB hs
  have hN : (0 : ℝ) < Fintype.card n := Nat.cast_pos.mpr Fintype.card_pos
  have hpos : 0 < nestedPFactor A B s / (2 * (Fintype.card n : ℝ)) := by positivity
  linarith

/-- Under `IsControllableClosedLHP A B` and `0 < s`, `0 < psiF A B s`. -/
theorem psiF_pos {A : Matrix n n ℝ} {B : Matrix n m ℝ} {s : ℝ}
    (hAB : IsControllableClosedLHP A B) (hs : 0 < s) :
    0 < psiF A B s :=
  zero_lt_one.trans (one_lt_psiF hAB hs)

/-- Under `IsControllableClosedLHP A B`, `psiF A B` is continuous on `Set.Ioi 0`. -/
theorem continuousOn_psiF {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    (hAB : IsControllableClosedLHP A B) :
    ContinuousOn (psiF A B) (Set.Ioi 0) := by
  rw [psiF_def]
  exact continuousOn_const.add ((continuousOn_nestedPFactor hAB).div_const _)

private lemma continuousOn_psiF_div_sq {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    (hAB : IsControllableClosedLHP A B) :
    ContinuousOn (fun s ↦ psiF A B s / s ^ 2) (Set.Ioi 0) :=
  (continuousOn_psiF hAB).div (continuous_pow 2).continuousOn fun _ hs ↦ pow_ne_zero 2 hs.ne'

private lemma integrableOn_one_div_sq_Ioi {γ₀ : ℝ} (hγ₀ : 0 < γ₀) :
    IntegrableOn (fun s : ℝ ↦ (1 : ℝ) / s ^ 2) (Set.Ioi γ₀) := by
  have hrpow : IntegrableOn (fun s : ℝ ↦ s ^ (-2 : ℝ)) (Set.Ioi γ₀) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) hγ₀
  refine hrpow.congr_fun (fun s hs ↦ ?_) measurableSet_Ioi
  have hs_pos : 0 < s := hγ₀.trans hs
  dsimp only
  rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hs_pos.le, Real.rpow_natCast,
    one_div]

private lemma integral_one_div_sq_Ioi {γ₀ : ℝ} (hγ₀ : 0 < γ₀) :
    (∫ s in Set.Ioi γ₀, (1 : ℝ) / s ^ 2) = 1 / γ₀ := by
  have hcongr :
      (∫ s in Set.Ioi γ₀, (1 : ℝ) / s ^ 2) = ∫ s in Set.Ioi γ₀, s ^ (-2 : ℝ) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
    have hs_pos : 0 < s := hγ₀.trans hs
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hs_pos.le, Real.rpow_natCast,
      one_div]
  rw [hcongr, integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hγ₀]
  rw [show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one, neg_div_neg_eq, div_one, one_div]

/-- Improper-integral integrability of `s ↦ psiF A B s / s ^ 2` on `Set.Ioi γ₀` for `γ₀ > 0`. -/
theorem integrableOn_psiF_div_sq {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    (hAB : IsControllableClosedLHP A B) {γ₀ : ℝ} (hγ₀ : 0 < γ₀) :
    IntegrableOn (fun s ↦ psiF A B s / s ^ 2) (Set.Ioi γ₀) := by
  set C : ℝ := 1 + nestedPDeltaC A B / (2 * (Fintype.card n : ℝ))
  have hdom : IntegrableOn (fun s : ℝ ↦ C * ((1 : ℝ) / s ^ 2)) (Set.Ioi γ₀) :=
    (integrableOn_one_div_sq_Ioi hγ₀).const_mul C
  have hmeas : AEStronglyMeasurable (fun s ↦ psiF A B s / s ^ 2)
      (volume.restrict (Set.Ioi γ₀)) :=
    ((continuousOn_psiF_div_sq hAB).mono (Set.Ioi_subset_Ioi hγ₀.le)).aestronglyMeasurable
      measurableSet_Ioi
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  have hs_pos : 0 < s := hγ₀.trans hs
  have hnonneg : 0 ≤ psiF A B s / s ^ 2 := div_nonneg (psiF_pos hAB hs_pos).le (sq_nonneg s)
  rw [Real.norm_eq_abs, abs_of_nonneg hnonneg, mul_one_div]
  exact div_le_div_of_nonneg_right (psiF_le A B s) (sq_nonneg s)

/-- Convergence of the interval integrals `∫ s in γ₀..g, psiF A B s / s ^ 2` to
`refinedThreshold A B γ₀` as `g → ∞`. -/
theorem tendsto_intervalIntegral_refinedThreshold {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    (hAB : IsControllableClosedLHP A B) {γ₀ : ℝ} (hγ₀ : 0 < γ₀) :
    Filter.Tendsto (fun g ↦ ∫ s in γ₀..g, psiF A B s / s ^ 2)
      Filter.atTop (nhds (refinedThreshold A B γ₀)) := by
  rw [refinedThreshold_apply]
  exact intervalIntegral_tendsto_integral_Ioi γ₀ (integrableOn_psiF_div_sq hAB hγ₀) tendsto_id

private lemma Ioi_eq_Ioc_union_Ioi {a b : ℝ} (hab : a ≤ b) :
    Set.Ioi a = Set.Ioc a b ∪ Set.Ioi b := by
  ext s
  simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
  constructor
  · intro hsa
    rcases le_or_gt s b with hsb | hbs
    · exact Or.inl ⟨hsa, hsb⟩
    · exact Or.inr hbs
  · rintro (⟨hsa, _⟩ | hbs)
    · exact hsa
    · exact hab.trans_lt hbs

private lemma disjoint_Ioc_Ioi (a b : ℝ) : Disjoint (Set.Ioc a b) (Set.Ioi b) :=
  Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1.2 h2

/-- Strict lower bound `1 / γ₀ < refinedThreshold A B γ₀` for every `γ₀ > 0`. -/
theorem one_div_lt_refinedThreshold {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    (hAB : IsControllableClosedLHP A B) {γ₀ : ℝ} (hγ₀ : 0 < γ₀) :
    1 / γ₀ < refinedThreshold A B γ₀ := by
  rw [← integral_one_div_sq_Ioi hγ₀, refinedThreshold_apply]
  have hle : γ₀ ≤ γ₀ + 1 := by linarith
  have hlt : γ₀ < γ₀ + 1 := by linarith
  have hsplit : Set.Ioi γ₀ = Set.Ioc γ₀ (γ₀ + 1) ∪ Set.Ioi (γ₀ + 1) := Ioi_eq_Ioc_union_Ioi hle
  have hdisj : Disjoint (Set.Ioc γ₀ (γ₀ + 1)) (Set.Ioi (γ₀ + 1)) := disjoint_Ioc_Ioi γ₀ (γ₀ + 1)
  have hint_one := integrableOn_one_div_sq_Ioi hγ₀
  have hint_psi := integrableOn_psiF_div_sq hAB hγ₀
  rw [hsplit,
    setIntegral_union hdisj measurableSet_Ioi
      (hint_one.mono_set Set.Ioc_subset_Ioi_self)
      (hint_one.mono_set (Set.Ioi_subset_Ioi hle)),
    setIntegral_union hdisj measurableSet_Ioi
      (hint_psi.mono_set Set.Ioc_subset_Ioi_self)
      (hint_psi.mono_set (Set.Ioi_subset_Ioi hle))]
  have htail :
      (∫ s in Set.Ioi (γ₀ + 1), (1 : ℝ) / s ^ 2) ≤
        ∫ s in Set.Ioi (γ₀ + 1), psiF A B s / s ^ 2 := by
    refine setIntegral_mono_on (hint_one.mono_set (Set.Ioi_subset_Ioi hle))
      (hint_psi.mono_set (Set.Ioi_subset_Ioi hle)) measurableSet_Ioi fun s hs ↦ ?_
    have hs_pos : 0 < s := (by linarith : (0 : ℝ) < γ₀ + 1).trans hs
    exact div_le_div_of_nonneg_right (one_lt_psiF hAB hs_pos).le (sq_nonneg s)
  have hhead :
      (∫ s in Set.Ioc γ₀ (γ₀ + 1), (1 : ℝ) / s ^ 2) <
        ∫ s in Set.Ioc γ₀ (γ₀ + 1), psiF A B s / s ^ 2 := by
    rw [← intervalIntegral.integral_of_le hle, ← intervalIntegral.integral_of_le hle]
    have hsub : Set.Icc γ₀ (γ₀ + 1) ⊆ Set.Ioi (0 : ℝ) := fun s hs ↦ hγ₀.trans_le hs.1
    have hcont1 : ContinuousOn (fun s : ℝ ↦ (1 : ℝ) / s ^ 2) (Set.Icc γ₀ (γ₀ + 1)) :=
      continuousOn_const.div (continuous_pow 2).continuousOn fun _ hs ↦
        pow_ne_zero 2 (hsub hs).ne'
    have hcont2 : ContinuousOn (fun s ↦ psiF A B s / s ^ 2) (Set.Icc γ₀ (γ₀ + 1)) :=
      (continuousOn_psiF_div_sq hAB).mono hsub
    refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hlt hcont1
      hcont2 (fun s hs ↦ div_le_div_of_nonneg_right
        (one_lt_psiF hAB (hsub (Set.Ioc_subset_Icc_self hs))).le (sq_nonneg s))
      ⟨γ₀ + 1 / 2, ⟨by linarith, by linarith⟩, ?_⟩
    have hmid_pos : 0 < γ₀ + 1 / 2 := by linarith
    exact div_lt_div_of_pos_right (one_lt_psiF hAB hmid_pos) (sq_pos_of_pos hmid_pos)
  exact add_lt_add_of_lt_of_le hhead htail

/-- Strict positivity of `refinedThreshold A B γ₀` for `γ₀ > 0`. -/
theorem refinedThreshold_pos {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    (hAB : IsControllableClosedLHP A B) {γ₀ : ℝ} (hγ₀ : 0 < γ₀) :
    0 < refinedThreshold A B γ₀ :=
  (div_pos zero_lt_one hγ₀).trans (one_div_lt_refinedThreshold hAB hγ₀)

/-- Uniform upper bound
`refinedThreshold A B γ₀ ≤ (2 * Fintype.card n + nestedPDeltaC A B) / (2 * Fintype.card n * γ₀)`
showing that the pointwise schedule is no more conservative than the uniform `nestedPDeltaC` bound.
-/
theorem refinedThreshold_le {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    (hAB : IsControllableClosedLHP A B) {γ₀ : ℝ} (hγ₀ : 0 < γ₀) :
    refinedThreshold A B γ₀ ≤
      (2 * (Fintype.card n : ℝ) + nestedPDeltaC A B) / (2 * (Fintype.card n : ℝ) * γ₀) := by
  set C : ℝ := 1 + nestedPDeltaC A B / (2 * (Fintype.card n : ℝ))
  have hN : (0 : ℝ) < Fintype.card n := Nat.cast_pos.mpr Fintype.card_pos
  have hle :
      refinedThreshold A B γ₀ ≤ ∫ s in Set.Ioi γ₀, C * ((1 : ℝ) / s ^ 2) := by
    rw [refinedThreshold_apply]
    refine setIntegral_mono_on (integrableOn_psiF_div_sq hAB hγ₀)
      ((integrableOn_one_div_sq_Ioi hγ₀).const_mul C) measurableSet_Ioi fun s hs ↦ ?_
    rw [mul_one_div]
    exact div_le_div_of_nonneg_right (psiF_le A B s) (sq_nonneg s)
  rw [integral_const_mul, integral_one_div_sq_Ioi hγ₀] at hle
  refine hle.trans_eq ?_
  dsimp only [C]
  field_simp [hN.ne', hγ₀.ne']

/-- Strict antitonicity of `refinedThreshold A B` on `Set.Ioi 0`: larger initial gain `γ₀` yields
a strictly smaller sufficient prescribed-time bound `T_f(γ₀)`. -/
theorem strictAntiOn_refinedThreshold {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    (hAB : IsControllableClosedLHP A B) :
    StrictAntiOn (refinedThreshold A B) (Set.Ioi 0) := by
  intro γ₁ hγ₁ γ₂ hγ₂ hlt
  have hle : γ₁ ≤ γ₂ := hlt.le
  have hsplit : Set.Ioi γ₁ = Set.Ioc γ₁ γ₂ ∪ Set.Ioi γ₂ := Ioi_eq_Ioc_union_Ioi hle
  have hdisj : Disjoint (Set.Ioc γ₁ γ₂) (Set.Ioi γ₂) := disjoint_Ioc_Ioi γ₁ γ₂
  have hint := integrableOn_psiF_div_sq hAB hγ₁
  have hdecomp :
      refinedThreshold A B γ₁ =
        (∫ s in Set.Ioc γ₁ γ₂, psiF A B s / s ^ 2) + refinedThreshold A B γ₂ := by
    rw [refinedThreshold_apply, refinedThreshold_apply, hsplit,
      setIntegral_union hdisj measurableSet_Ioi
        (hint.mono_set Set.Ioc_subset_Ioi_self)
        (hint.mono_set (Set.Ioi_subset_Ioi hle))]
  have hpos : 0 < ∫ s in Set.Ioc γ₁ γ₂, psiF A B s / s ^ 2 := by
    rw [← intervalIntegral.integral_of_le hle]
    have hsub : Set.Icc γ₁ γ₂ ⊆ Set.Ioi (0 : ℝ) := fun s hs ↦ hγ₁.trans_le hs.1
    refine intervalIntegral.integral_pos hlt ((continuousOn_psiF_div_sq hAB).mono hsub)
      (fun s hs ↦ div_nonneg (psiF_pos hAB (hsub (Set.Ioc_subset_Icc_self hs))).le (sq_nonneg s))
      ⟨γ₂, Set.right_mem_Icc.mpr hle,
        div_pos (psiF_pos hAB hγ₂) (sq_pos_of_pos hγ₂)⟩
  linarith

end NonemptyThreshold

end PointwiseFactorAndThreshold

/-! ### 2. Time-to-Gain Bijection `refinedTimeMap` and Inverse ODE Solution `refinedGamma` -/

section RefinedTimeMapAndGamma

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]

/-- Time-to-gain map
$t(g) = (T / T_f(\gamma_0)) \int_{\gamma_0}^{g} \psi_f(s) / s^2\,\mathrm{d}s$ inverting the
refined gain schedule ODE on `(0, ∞)`. -/
noncomputable def refinedTimeMap (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (γ₀ T g : ℝ) : ℝ :=
  (T / refinedThreshold A B γ₀) * ∫ s in γ₀..g, psiF A B s / s ^ 2

/-- Definitional expansion of `refinedTimeMap`. -/
theorem refinedTimeMap_def (A : Matrix n n ℝ) (B : Matrix n m ℝ) (γ₀ T : ℝ) :
    refinedTimeMap A B γ₀ T =
      fun g ↦ (T / refinedThreshold A B γ₀) * ∫ s in γ₀..g, psiF A B s / s ^ 2 := by
  rfl

/-- Pointwise evaluation of `refinedTimeMap`. -/
@[simp, grind =]
theorem refinedTimeMap_apply (A : Matrix n n ℝ) (B : Matrix n m ℝ) (γ₀ T g : ℝ) :
    refinedTimeMap A B γ₀ T g =
      (T / refinedThreshold A B γ₀) * ∫ s in γ₀..g, psiF A B s / s ^ 2 := by
  rfl

/-- Evaluation of `refinedTimeMap` at the initial gain `g = γ₀`. -/
theorem refinedTimeMap_self (A : Matrix n n ℝ) (B : Matrix n m ℝ) (γ₀ T : ℝ) :
    refinedTimeMap A B γ₀ T γ₀ = 0 := by
  simp [refinedTimeMap_apply]

/-- Refined gain schedule $\gamma(t)$ defined as the inverse of `refinedTimeMap A B γ₀ T` on the
open domain `Set.Ioi 0`, ensuring two-sided differentiability at every `t ∈ [0, T)` including
`t = 0`. -/
noncomputable def refinedGamma (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (γ₀ T : ℝ) : ℝ → ℝ :=
  Function.invFunOn (refinedTimeMap A B γ₀ T) (Set.Ioi 0)

/-- Definitional expansion of `refinedGamma`. -/
theorem refinedGamma_def (A : Matrix n n ℝ) (B : Matrix n m ℝ) (γ₀ T : ℝ) :
    refinedGamma A B γ₀ T = Function.invFunOn (refinedTimeMap A B γ₀ T) (Set.Ioi 0) := by
  rfl

section NonemptyRefinedGamma

variable [Nonempty n]

/-- Derivative of `refinedTimeMap A B γ₀ T` at any `g > 0`. -/
theorem hasDerivAt_refinedTimeMap {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    (hAB : IsControllableClosedLHP A B) {γ₀ T g : ℝ} (hγ₀ : 0 < γ₀) (hg : 0 < g) :
    HasDerivAt (refinedTimeMap A B γ₀ T)
      ((T / refinedThreshold A B γ₀) * (psiF A B g / g ^ 2)) g := by
  have hsub : Set.uIcc γ₀ g ⊆ Set.Ioi (0 : ℝ) := by
    intro s hs
    exact lt_of_lt_of_le (lt_min hγ₀ hg) hs.1
  have hint : IntervalIntegrable (fun s ↦ psiF A B s / s ^ 2) volume γ₀ g :=
    ((continuousOn_psiF_div_sq hAB).mono hsub).intervalIntegrable
  have hmeas : StronglyMeasurableAtFilter (fun s ↦ psiF A B s / s ^ 2) (nhds g) volume :=
    (continuousOn_psiF_div_sq hAB).stronglyMeasurableAtFilter isOpen_Ioi g hg
  have hcont : ContinuousAt (fun s ↦ psiF A B s / s ^ 2) g :=
    (continuousOn_psiF_div_sq hAB).continuousAt (isOpen_Ioi.mem_nhds hg)
  have hderiv := intervalIntegral.integral_hasDerivAt_right hint hmeas hcont
  rw [refinedTimeMap_def]
  exact hderiv.const_mul (T / refinedThreshold A B γ₀)

private lemma continuousOn_refinedTimeMap {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    (hAB : IsControllableClosedLHP A B) {γ₀ T : ℝ} (hγ₀ : 0 < γ₀) :
    ContinuousOn (refinedTimeMap A B γ₀ T) (Set.Ioi 0) :=
  fun _ hg ↦ (hasDerivAt_refinedTimeMap hAB hγ₀ hg).continuousAt.continuousWithinAt

/-- Strict monotonicity of `refinedTimeMap A B γ₀ T` on `Set.Ioi 0` when `0 < γ₀` and `0 < T`. -/
theorem strictMonoOn_refinedTimeMap {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    (hAB : IsControllableClosedLHP A B) {γ₀ T : ℝ} (hγ₀ : 0 < γ₀) (hT : 0 < T) :
    StrictMonoOn (refinedTimeMap A B γ₀ T) (Set.Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0) (continuousOn_refinedTimeMap hAB hγ₀) ?_
  intro g hg
  rw [interior_Ioi] at hg
  rw [(hasDerivAt_refinedTimeMap hAB hγ₀ hg).deriv]
  have hTf : 0 < refinedThreshold A B γ₀ := refinedThreshold_pos hAB hγ₀
  have hpsi : 0 < psiF A B g := psiF_pos hAB hg
  have hg_pos : 0 < g := hg
  positivity

/-- For every finite gain `g > 0`, `refinedTimeMap A B γ₀ T g < T`. -/
theorem refinedTimeMap_lt_T {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    (hAB : IsControllableClosedLHP A B) {γ₀ T g : ℝ}
    (hγ₀ : 0 < γ₀) (hT : 0 < T) (hg : 0 < g) :
    refinedTimeMap A B γ₀ T g < T := by
  rcases le_or_gt g γ₀ with hle | hgt
  · have hmono : refinedTimeMap A B γ₀ T g ≤ refinedTimeMap A B γ₀ T γ₀ :=
      (strictMonoOn_refinedTimeMap hAB hγ₀ hT).monotoneOn hg hγ₀ hle
    rw [refinedTimeMap_self] at hmono
    exact hmono.trans_lt hT
  · have hTf : 0 < refinedThreshold A B γ₀ := refinedThreshold_pos hAB hγ₀
    have hsplit : Set.Ioi γ₀ = Set.Ioc γ₀ g ∪ Set.Ioi g := Ioi_eq_Ioc_union_Ioi hgt.le
    have hdisj : Disjoint (Set.Ioc γ₀ g) (Set.Ioi g) := disjoint_Ioc_Ioi γ₀ g
    have hint := integrableOn_psiF_div_sq hAB hγ₀
    have hdecomp :
        refinedThreshold A B γ₀ =
          (∫ s in γ₀..g, psiF A B s / s ^ 2) + refinedThreshold A B g := by
      rw [intervalIntegral.integral_of_le hgt.le, refinedThreshold_apply, refinedThreshold_apply,
        hsplit, setIntegral_union hdisj measurableSet_Ioi
          (hint.mono_set Set.Ioc_subset_Ioi_self)
          (hint.mono_set (Set.Ioi_subset_Ioi hgt.le))]
    have hint_lt : (∫ s in γ₀..g, psiF A B s / s ^ 2) < refinedThreshold A B γ₀ := by
      have hpos_g : 0 < refinedThreshold A B g := refinedThreshold_pos hAB hg
      linarith
    rw [refinedTimeMap_apply]
    calc (T / refinedThreshold A B γ₀) * (∫ s in γ₀..g, psiF A B s / s ^ 2)
        < (T / refinedThreshold A B γ₀) * refinedThreshold A B γ₀ :=
          mul_lt_mul_of_pos_left hint_lt (div_pos hT hTf)
      _ = T := div_mul_cancel₀ T hTf.ne'

/-- Limit `refinedTimeMap A B γ₀ T g → T` as `g → ∞`. -/
theorem tendsto_refinedTimeMap_atTop {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    (hAB : IsControllableClosedLHP A B) {γ₀ T : ℝ} (hγ₀ : 0 < γ₀) :
    Filter.Tendsto (refinedTimeMap A B γ₀ T) Filter.atTop (nhds T) := by
  have hTf : 0 < refinedThreshold A B γ₀ := refinedThreshold_pos hAB hγ₀
  rw [refinedTimeMap_def]
  have hmul :=
    (tendsto_intervalIntegral_refinedThreshold hAB hγ₀).const_mul (T / refinedThreshold A B γ₀)
  rwa [div_mul_cancel₀ T hTf.ne'] at hmul

/-- The image of `Set.Ici γ₀` under `refinedTimeMap A B γ₀ T` is exactly `Set.Ico 0 T`. -/
theorem refinedTimeMap_image_Ici {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    (hAB : IsControllableClosedLHP A B) {γ₀ T : ℝ} (hγ₀ : 0 < γ₀) (hT : 0 < T) :
    refinedTimeMap A B γ₀ T '' Set.Ici γ₀ = Set.Ico 0 T := by
  ext t
  constructor
  · rintro ⟨g, hg, rfl⟩
    have hg_pos : 0 < g := hγ₀.trans_le hg
    have h0 : 0 ≤ refinedTimeMap A B γ₀ T g := by
      rw [← refinedTimeMap_self A B γ₀ T]
      exact (strictMonoOn_refinedTimeMap hAB hγ₀ hT).monotoneOn hγ₀ hg_pos hg
    exact ⟨h0, refinedTimeMap_lt_T hAB hγ₀ hT hg_pos⟩
  · intro ht
    have hev : ∀ᶠ g in Filter.atTop, t < refinedTimeMap A B γ₀ T g :=
      (tendsto_refinedTimeMap_atTop hAB hγ₀).eventually (Ioi_mem_nhds ht.2)
    obtain ⟨g₂, hg₂_gt, hg₂_ge⟩ := (hev.and (eventually_ge_atTop γ₀)).exists
    have hsub : Set.Icc γ₀ g₂ ⊆ Set.Ioi (0 : ℝ) := fun s hs ↦ hγ₀.trans_le hs.1
    have hmem : t ∈ Set.Icc (refinedTimeMap A B γ₀ T γ₀) (refinedTimeMap A B γ₀ T g₂) := by
      rw [refinedTimeMap_self]
      exact ⟨ht.1, hg₂_gt.le⟩
    obtain ⟨g, hg_Icc, hg_eq⟩ :=
      intermediate_value_Icc hg₂_ge ((continuousOn_refinedTimeMap hAB hγ₀).mono hsub) hmem
    exact ⟨g, hg_Icc.1, hg_eq⟩

private lemma refinedGamma_leftInvOn {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    (hAB : IsControllableClosedLHP A B) {γ₀ T g : ℝ}
    (hγ₀ : 0 < γ₀) (hT : 0 < T) (hg : 0 < g) :
    refinedGamma A B γ₀ T (refinedTimeMap A B γ₀ T g) = g := by
  have hinj : Set.InjOn (refinedTimeMap A B γ₀ T) (Set.Ioi 0) :=
    (strictMonoOn_refinedTimeMap hAB hγ₀ hT).injOn
  have hmem : refinedTimeMap A B γ₀ T g ∈ refinedTimeMap A B γ₀ T '' Set.Ioi 0 :=
    ⟨g, hg, rfl⟩
  rw [refinedGamma_def]
  exact hinj (Function.invFunOn_mem hmem) hg (Function.invFunOn_eq hmem)

private lemma refinedTimeMap_refinedGamma_of_mem_Ico {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    (hAB : IsControllableClosedLHP A B) {γ₀ T t : ℝ}
    (hγ₀ : 0 < γ₀) (hT : 0 < T) (ht : t ∈ Set.Ico 0 T) :
    refinedTimeMap A B γ₀ T (refinedGamma A B γ₀ T t) = t := by
  have hmem : t ∈ refinedTimeMap A B γ₀ T '' Set.Ioi 0 := by
    rw [← refinedTimeMap_image_Ici hAB hγ₀ hT] at ht
    obtain ⟨g, hg, rfl⟩ := ht
    exact ⟨g, hγ₀.trans_le hg, rfl⟩
  rw [refinedGamma_def]
  exact Function.invFunOn_eq hmem

/-- Initial value `refinedGamma A B γ₀ T 0 = γ₀`. -/
theorem refinedGamma_zero {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    (hAB : IsControllableClosedLHP A B) {γ₀ T : ℝ} (hγ₀ : 0 < γ₀) (hT : 0 < T) :
    refinedGamma A B γ₀ T 0 = γ₀ := by
  rw [← refinedTimeMap_self A B γ₀ T]
  exact refinedGamma_leftInvOn hAB hγ₀ hT hγ₀

/-- Lower bound `γ₀ ≤ refinedGamma A B γ₀ T t` for all `t ∈ Set.Ico 0 T`. -/
theorem refinedGamma_ge {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    (hAB : IsControllableClosedLHP A B) {γ₀ T t : ℝ}
    (hγ₀ : 0 < γ₀) (hT : 0 < T) (ht : t ∈ Set.Ico 0 T) :
    γ₀ ≤ refinedGamma A B γ₀ T t := by
  rw [← refinedTimeMap_image_Ici hAB hγ₀ hT] at ht
  obtain ⟨g, hg, rfl⟩ := ht
  rw [refinedGamma_leftInvOn hAB hγ₀ hT (hγ₀.trans_le hg)]
  exact hg

/-- Strict positivity `0 < refinedGamma A B γ₀ T t` for all `t ∈ Set.Ico 0 T`. -/
theorem refinedGamma_pos {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    (hAB : IsControllableClosedLHP A B) {γ₀ T t : ℝ}
    (hγ₀ : 0 < γ₀) (hT : 0 < T) (ht : t ∈ Set.Ico 0 T) :
    0 < refinedGamma A B γ₀ T t :=
  hγ₀.trans_le (refinedGamma_ge hAB hγ₀ hT ht)

/-- Strict monotonicity of `refinedGamma A B γ₀ T` on `Set.Ico 0 T`. -/
theorem strictMonoOn_refinedGamma {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    (hAB : IsControllableClosedLHP A B) {γ₀ T : ℝ} (hγ₀ : 0 < γ₀) (hT : 0 < T) :
    StrictMonoOn (refinedGamma A B γ₀ T) (Set.Ico 0 T) := by
  intro t₁ ht₁ t₂ ht₂ hlt
  have h1 := refinedTimeMap_refinedGamma_of_mem_Ico hAB hγ₀ hT ht₁
  have h2 := refinedTimeMap_refinedGamma_of_mem_Ico hAB hγ₀ hT ht₂
  have hlt' :
      refinedTimeMap A B γ₀ T (refinedGamma A B γ₀ T t₁) <
        refinedTimeMap A B γ₀ T (refinedGamma A B γ₀ T t₂) := by
    rwa [h1, h2]
  exact ((strictMonoOn_refinedTimeMap hAB hγ₀ hT).lt_iff_lt
    (refinedGamma_pos hAB hγ₀ hT ht₁) (refinedGamma_pos hAB hγ₀ hT ht₂)).mp hlt'

private lemma continuousAt_and_eventually_rightInv_refinedGamma
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} (hAB : IsControllableClosedLHP A B)
    {γ₀ T t : ℝ} (hγ₀ : 0 < γ₀) (hT : 0 < T) (ht : t ∈ Set.Ico 0 T) :
    ContinuousAt (refinedGamma A B γ₀ T) t ∧
      ∀ᶠ s in nhds t, refinedTimeMap A B γ₀ T (refinedGamma A B γ₀ T s) = s := by
  set τ : ℝ → ℝ := refinedTimeMap A B γ₀ T
  set a : ℝ := γ₀ / 2
  have ha_pos : 0 < a := half_pos hγ₀
  have ha_lt : a < γ₀ := half_lt_self hγ₀
  have hτa_lt0 : τ a < 0 := by
    rw [← refinedTimeMap_self A B γ₀ T]
    exact strictMonoOn_refinedTimeMap hAB hγ₀ hT ha_pos hγ₀ ha_lt
  have hev : ∀ᶠ g in Filter.atTop, t < τ g :=
    (tendsto_refinedTimeMap_atTop hAB hγ₀).eventually (Ioi_mem_nhds ht.2)
  obtain ⟨b, htb, hb_ge⟩ := (hev.and (eventually_ge_atTop γ₀)).exists
  have hab : a ≤ b := ha_lt.le.trans hb_ge
  have hsub : Set.Icc a b ⊆ Set.Ioi (0 : ℝ) := fun s hs ↦ ha_pos.trans_le hs.1
  have hτ_mono : StrictMonoOn τ (Set.Ioi 0) := strictMonoOn_refinedTimeMap hAB hγ₀ hT
  have hτ_cont : ContinuousOn τ (Set.Icc a b) :=
    (continuousOn_refinedTimeMap hAB hγ₀).mono hsub
  have himg : τ '' Set.Icc a b = Set.Icc (τ a) (τ b) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨hτ_mono.monotoneOn ha_pos (hsub hx) hx.1,
        hτ_mono.monotoneOn (hsub hx) (ha_pos.trans_le hab) hx.2⟩
    · intro hy
      exact intermediate_value_Icc hab hτ_cont hy
  have hmem_Ioi : ∀ y ∈ Set.Icc (τ a) (τ b), y ∈ τ '' Set.Ioi 0 := fun y hy ↦ by
    rw [← himg] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact ⟨x, hsub hx, rfl⟩
  have hmap_back : ∀ y ∈ Set.Icc (τ a) (τ b), refinedGamma A B γ₀ T y ∈ Set.Icc a b := by
    intro y hy
    rw [← himg] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    rw [refinedGamma_leftInvOn hAB hγ₀ hT (hsub hx)]
    exact hx
  let e : Set.Icc a b ≃ Set.Icc (τ a) (τ b) :=
    { toFun := fun x ↦ ⟨τ x.1, by
        rw [← himg]
        exact ⟨x.1, x.2, rfl⟩⟩
      invFun := fun y ↦ ⟨refinedGamma A B γ₀ T y.1, hmap_back y.1 y.2⟩
      left_inv := fun x ↦ Subtype.ext (refinedGamma_leftInvOn hAB hγ₀ hT (hsub x.2))
      right_inv := fun y ↦ Subtype.ext (by
        change τ (refinedGamma A B γ₀ T y.1) = y.1
        rw [refinedGamma_def]
        exact Function.invFunOn_eq (hmem_Ioi y.1 y.2)) }
  have he_cont : Continuous e :=
    (hτ_cont.comp_continuous continuous_subtype_val fun x ↦ x.2).subtype_mk _
  have : CompactSpace (Set.Icc a b) := isCompact_iff_compactSpace.mp isCompact_Icc
  let hhomeo : Set.Icc a b ≃ₜ Set.Icc (τ a) (τ b) := he_cont.homeoOfEquivCompactToT2
  have hγ_cont_Icc : ContinuousOn (refinedGamma A B γ₀ T) (Set.Icc (τ a) (τ b)) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact continuous_subtype_val.comp hhomeo.symm.continuous
  have ht_Ioo : t ∈ Set.Ioo (τ a) (τ b) := ⟨hτa_lt0.trans_le ht.1, htb⟩
  have hIcc_mem : Set.Icc (τ a) (τ b) ∈ nhds t := Icc_mem_nhds ht_Ioo.1 ht_Ioo.2
  refine ⟨hγ_cont_Icc.continuousAt hIcc_mem, ?_⟩
  filter_upwards [hIcc_mem] with s hs
  rw [refinedGamma_def]
  exact Function.invFunOn_eq (hmem_Ioi s hs)

/-- Two-sided derivative of `refinedGamma A B γ₀ T` at every `t ∈ Set.Ico 0 T`, solving the
refined schedule ODE $\dot{\gamma} = (T_f(\gamma_0) / T) (\gamma^2 / \psi_f(\gamma))$. -/
theorem hasDerivAt_refinedGamma {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    (hAB : IsControllableClosedLHP A B) {γ₀ T t : ℝ}
    (hγ₀ : 0 < γ₀) (hT : 0 < T) (ht : t ∈ Set.Ico 0 T) :
    HasDerivAt (refinedGamma A B γ₀ T)
      ((refinedThreshold A B γ₀ / T) *
        ((refinedGamma A B γ₀ T t) ^ 2 / psiF A B (refinedGamma A B γ₀ T t))) t := by
  set g : ℝ := refinedGamma A B γ₀ T t
  have hg_pos : 0 < g := refinedGamma_pos hAB hγ₀ hT ht
  have hTf_pos : 0 < refinedThreshold A B γ₀ := refinedThreshold_pos hAB hγ₀
  have hpsi_pos : 0 < psiF A B g := psiF_pos hAB hg_pos
  obtain ⟨hcont, hev⟩ := continuousAt_and_eventually_rightInv_refinedGamma hAB hγ₀ hT ht
  have hf := hasDerivAt_refinedTimeMap hAB (T := T) hγ₀ hg_pos
  have hf'_ne : (T / refinedThreshold A B γ₀) * (psiF A B g / g ^ 2) ≠ 0 := by positivity
  have hinv := hf.of_local_left_inverse hcont hf'_ne hev
  have hval :
      ((T / refinedThreshold A B γ₀) * (psiF A B g / g ^ 2))⁻¹ =
        (refinedThreshold A B γ₀ / T) * (g ^ 2 / psiF A B g) := by
    field_simp [hT.ne', hTf_pos.ne', hpsi_pos.ne', hg_pos.ne']
  rwa [hval] at hinv

/-- Continuity of `refinedGamma A B γ₀ T` on `Set.Ico 0 T`. -/
theorem continuousOn_refinedGamma {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    (hAB : IsControllableClosedLHP A B) {γ₀ T : ℝ} (hγ₀ : 0 < γ₀) (hT : 0 < T) :
    ContinuousOn (refinedGamma A B γ₀ T) (Set.Ico 0 T) :=
  fun _ ht ↦ (hasDerivAt_refinedGamma hAB hγ₀ hT ht).continuousAt.continuousWithinAt

/-- Blow-up of the refined gain schedule `refinedGamma A B γ₀ T t → ∞` as `t → T⁻`. -/
theorem tendsto_refinedGamma_nhdsLT {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    (hAB : IsControllableClosedLHP A B) {γ₀ T : ℝ} (hγ₀ : 0 < γ₀) (hT : 0 < T) :
    Filter.Tendsto (refinedGamma A B γ₀ T) (nhdsWithin T (Set.Iio T)) Filter.atTop := by
  rw [Filter.tendsto_atTop]
  intro M
  set G : ℝ := max M γ₀
  have hG_ge : γ₀ ≤ G := le_max_right M γ₀
  have hG_pos : 0 < G := hγ₀.trans_le hG_ge
  have hτG_nn : 0 ≤ refinedTimeMap A B γ₀ T G := by
    rw [← refinedTimeMap_self A B γ₀ T]
    exact (strictMonoOn_refinedTimeMap hAB hγ₀ hT).monotoneOn hγ₀ hG_pos hG_ge
  have hτG_lt : refinedTimeMap A B γ₀ T G < T := refinedTimeMap_lt_T hAB hγ₀ hT hG_pos
  filter_upwards [Ioo_mem_nhdsLT hτG_lt] with t ht
  have ht_Ico : t ∈ Set.Ico 0 T := ⟨hτG_nn.trans ht.1.le, ht.2⟩
  have hlt_τ :
      refinedTimeMap A B γ₀ T G < refinedTimeMap A B γ₀ T (refinedGamma A B γ₀ T t) := by
    rw [refinedTimeMap_refinedGamma_of_mem_Ico hAB hγ₀ hT ht_Ico]
    exact ht.1
  have hG_lt : G < refinedGamma A B γ₀ T t :=
    ((strictMonoOn_refinedTimeMap hAB hγ₀ hT).lt_iff_lt hG_pos
      (refinedGamma_pos hAB hγ₀ hT ht_Ico)).mp hlt_τ
  exact (le_max_left M γ₀).trans hG_lt.le

/-- Divergence of the integral $\int_0^t \gamma(s)\,\mathrm{d}s \to \infty$ as $t \to T^-$ for the
refined gain schedule `refinedGamma A B γ₀ T`. -/
theorem tendsto_integral_refinedGamma_nhdsLT {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    (hAB : IsControllableClosedLHP A B) {γ₀ T : ℝ} (hγ₀ : 0 < γ₀) (hT : 0 < T) :
    Filter.Tendsto (fun t ↦ ∫ s in (0 : ℝ)..t, refinedGamma A B γ₀ T s)
      (nhdsWithin T (Set.Iio T)) Filter.atTop := by
  set γ : ℝ → ℝ := refinedGamma A B γ₀ T
  set T_f : ℝ := refinedThreshold A B γ₀
  have hTf_pos : 0 < T_f := refinedThreshold_pos hAB hγ₀
  have hlog_lb :
      ∀ t ∈ Set.Ico 0 T,
        (T / T_f) * (Real.log (γ t) - Real.log γ₀) ≤ ∫ s in (0 : ℝ)..t, γ s := by
    intro t ht
    have hsub : Set.Icc 0 t ⊆ Set.Ico 0 T := fun s hs ↦ ⟨hs.1, hs.2.trans_lt ht.2⟩
    have hderiv_log :
        ∀ s ∈ Set.uIcc (0 : ℝ) t,
          HasDerivAt (fun u ↦ Real.log (γ u))
            ((T_f / T) * (γ s / psiF A B (γ s))) s := by
      intro s hs
      rw [Set.uIcc_of_le ht.1] at hs
      have hs_Ico : s ∈ Set.Ico 0 T := hsub hs
      have hγs_pos : 0 < γ s := refinedGamma_pos hAB hγ₀ hT hs_Ico
      have hpsi_pos : 0 < psiF A B (γ s) := psiF_pos hAB hγs_pos
      have hdl := (hasDerivAt_refinedGamma hAB hγ₀ hT hs_Ico).log hγs_pos.ne'
      have hval :
          (T_f / T) * ((γ s) ^ 2 / psiF A B (γ s)) / γ s =
            (T_f / T) * (γ s / psiF A B (γ s)) := by
        field_simp [hT.ne', hpsi_pos.ne', hγs_pos.ne']
      rwa [hval] at hdl
    have hγ_cont_Icc : ContinuousOn γ (Set.Icc 0 t) :=
      (continuousOn_refinedGamma hAB hγ₀ hT).mono hsub
    have hpsi_cont_Icc : ContinuousOn (fun s ↦ psiF A B (γ s)) (Set.Icc 0 t) :=
      (continuousOn_psiF hAB).comp hγ_cont_Icc fun s hs ↦ refinedGamma_pos hAB hγ₀ hT (hsub hs)
    have hquot_cont :
        ContinuousOn (fun s ↦ (T_f / T) * (γ s / psiF A B (γ s))) (Set.Icc 0 t) :=
      continuousOn_const.mul (hγ_cont_Icc.div hpsi_cont_Icc fun s hs ↦
        (psiF_pos hAB (refinedGamma_pos hAB hγ₀ hT (hsub hs))).ne')
    have hftc :
        (∫ s in (0 : ℝ)..t, (T_f / T) * (γ s / psiF A B (γ s))) =
          Real.log (γ t) - Real.log (γ 0) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_log
        (hquot_cont.intervalIntegrable_of_Icc ht.1)
    have hmono :
        (∫ s in (0 : ℝ)..t, (T_f / T) * (γ s / psiF A B (γ s))) ≤
          ∫ s in (0 : ℝ)..t, (T_f / T) * γ s := by
      refine intervalIntegral.integral_mono_on ht.1
        (hquot_cont.intervalIntegrable_of_Icc ht.1)
        ((continuousOn_const.mul hγ_cont_Icc).intervalIntegrable_of_Icc ht.1) fun s hs ↦ ?_
      have hs_Ico : s ∈ Set.Ico 0 T := hsub hs
      have hγs_pos : 0 < γ s := refinedGamma_pos hAB hγ₀ hT hs_Ico
      have hpsi_gt1 : 1 < psiF A B (γ s) := one_lt_psiF hAB hγs_pos
      have hdiv_le : γ s / psiF A B (γ s) ≤ γ s :=
        div_le_self hγs_pos.le hpsi_gt1.le
      exact mul_le_mul_of_nonneg_left hdiv_le (div_pos hTf_pos hT).le
    rw [hftc, show γ 0 = γ₀ from refinedGamma_zero hAB hγ₀ hT,
      intervalIntegral.integral_const_mul] at hmono
    have hmul := mul_le_mul_of_nonneg_left hmono (div_pos hT hTf_pos).le
    refine hmul.trans_eq ?_
    field_simp [hT.ne', hTf_pos.ne']
  have hlim_lb :
      Filter.Tendsto (fun t ↦ (T / T_f) * (Real.log (γ t) - Real.log γ₀))
        (nhdsWithin T (Set.Iio T)) Filter.atTop := by
    have hlog := Real.tendsto_log_atTop.comp (tendsto_refinedGamma_nhdsLT hAB hγ₀ hT)
    have hsub := hlog.atTop_add (tendsto_const_nhds (x := -Real.log γ₀))
    simpa only [Function.comp_def, sub_eq_add_neg] using hsub.const_mul_atTop (div_pos hT hTf_pos)
  refine Filter.tendsto_atTop_mono' _ ?_ hlim_lb
  filter_upwards [Ico_mem_nhdsLT hT] with t ht
  exact hlog_lb t ht

end NonemptyRefinedGamma

end RefinedTimeMapAndGamma

/-! ### 3. Refined Prescribed-Time Stabilization and Gain Truncation -/

section RefinedStabilization

variable {n m : Type*} [Fintype n] [DecidableEq n] [Nonempty n] [Fintype m]

/-- **Sublevel Lyapunov decay under `refinedGamma`**: inside `{x | lyapV ≤ 4}`, the refined
schedule ODE cancels the pointwise factor `psiF` and gives
$\dot{V} \le -(1 - T_f(\gamma_0) / T)\,\gamma(t)\,V$. -/
theorem lyapV_decay_refinedGamma {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    (hAB : IsControllableClosedLHP A B) {γ₀ T η t : ℝ} {x : EuclideanSpace ℝ n}
    (hγ₀ : 0 < γ₀) (hT : refinedThreshold A B γ₀ < T) (hη : 0 ≤ η)
    (ht : t ∈ Set.Ico 0 T) (hV4 : lyapV A B (refinedGamma A B γ₀ T) t x ≤ 4) :
    systemLieDeriv (lyapV A B (refinedGamma A B γ₀ T))
        (closedLoopField A B (saturatedFeedback A B (refinedGamma A B γ₀ T) η)) T t x ≤
      -(1 - refinedThreshold A B γ₀ / T) * refinedGamma A B γ₀ T t *
        lyapV A B (refinedGamma A B γ₀ T) t x := by
  have hTf_pos : 0 < refinedThreshold A B γ₀ := refinedThreshold_pos hAB hγ₀
  have hT_pos : 0 < T := hTf_pos.trans hT
  have hγ_pos : 0 < refinedGamma A B γ₀ T t := refinedGamma_pos hAB hγ₀ hT_pos ht
  have hpsi_pos : 0 < psiF A B (refinedGamma A B γ₀ T t) := psiF_pos hAB hγ_pos
  have hγ_deriv := hasDerivAt_refinedGamma hAB hγ₀ hT_pos ht
  have hdγ_nn :
      0 ≤ (refinedThreshold A B γ₀ / T) *
        ((refinedGamma A B γ₀ T t) ^ 2 / psiF A B (refinedGamma A B γ₀ T t)) := by
    positivity
  have hup :=
    systemLieDeriv_lyapV_upper_pointwise hAB hη ht hγ_pos hγ_deriv hdγ_nn hV4
  refine hup.trans_eq ?_
  set g : ℝ := refinedGamma A B γ₀ T t
  set T_f : ℝ := refinedThreshold A B γ₀
  have hpsi_eq : 1 + nestedPFactor A B g / (2 * (Fintype.card n : ℝ)) = psiF A B g :=
    (psiF_apply A B g).symm
  rw [hpsi_eq]
  congr 1
  field_simp [hT_pos.ne', hγ_pos.ne', hpsi_pos.ne']
  ring

private lemma continuousOn_intervalIntegral_Ico {f : ℝ → ℝ} {T : ℝ}
    (hf : ContinuousOn f (Set.Ico 0 T)) :
    ContinuousOn (fun t ↦ ∫ s in (0 : ℝ)..t, f s) (Set.Ico 0 T) := by
  intro t ht
  set b : ℝ := (t + T) / 2
  have htb : t < b := by dsimp only [b]; linarith [ht.2]
  have hbT : b < T := by dsimp only [b]; linarith [ht.2]
  have hb_nn : 0 ≤ b := ht.1.trans htb.le
  have hsub : Set.Icc 0 b ⊆ Set.Ico 0 T := fun s hs ↦ ⟨hs.1, hs.2.trans_lt hbT⟩
  have hint : IntegrableOn f (Set.uIcc 0 b) volume := by
    rw [Set.uIcc_of_le hb_nn]
    exact (hf.mono hsub).integrableOn_Icc
  have hcont_Icc : ContinuousOn (fun u ↦ ∫ s in (0 : ℝ)..u, f s) (Set.Icc 0 b) := by
    simpa only [Set.uIcc_of_le hb_nn] using
      intervalIntegral.continuousOn_primitive_interval hint
  have hmem : Set.Icc 0 b ∈ nhdsWithin t (Set.Ico 0 T) := by
    have hIio : Set.Iio b ∈ nhdsWithin t (Set.Ico 0 T) :=
      nhdsWithin_le_nhds (isOpen_Iio.mem_nhds htb)
    exact Filter.mem_of_superset (Filter.inter_mem self_mem_nhdsWithin hIio)
      fun s hs ↦ ⟨hs.1.1, hs.2.le⟩
  exact (hcont_Icc t ⟨ht.1, htb.le⟩).mono_of_mem_nhdsWithin hmem

/-- **Exact prescribed-time stabilization with the refined schedule `refinedGamma`**: for any
prescribed time `T > refinedThreshold A B γ₀` and any initial set `Ω ⊆ ellipsoid A B γ₀`, the
saturated feedback `saturatedFeedback A B (refinedGamma A B γ₀ T) η` solves the prescribed-time
stabilization problem on `Ω`. -/
theorem solvesPrescribedTimeProblem_refinedGamma {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    (hAB : IsControllableClosedLHP A B) {Ω : Set (EuclideanSpace ℝ n)} {γ₀ T η : ℝ}
    (hγ₀ : 0 < γ₀) (hΩ : Ω ⊆ ellipsoid A B γ₀) (hT : refinedThreshold A B γ₀ < T)
    (hη : 0 ≤ η) :
    SolvesPrescribedTimeProblem A B Ω T
      (saturatedFeedback A B (refinedGamma A B γ₀ T) η) := by
  open scoped Matrix.Norms.L2Operator in
  set γ : ℝ → ℝ := refinedGamma A B γ₀ T
  set T_f : ℝ := refinedThreshold A B γ₀
  have hTf_pos : 0 < T_f := refinedThreshold_pos hAB hγ₀
  have hT_pos : 0 < T := hTf_pos.trans hT
  have hγ_cont : ContinuousOn γ (Set.Ico 0 T) := continuousOn_refinedGamma hAB hγ₀ hT_pos
  have hγ_pos : ∀ t ∈ Set.Ico 0 T, 0 < γ t := fun _ ht ↦ refinedGamma_pos hAB hγ₀ hT_pos ht
  have hγ_ge : ∀ t ∈ Set.Ico 0 T, γ₀ ≤ γ t := fun _ ht ↦ refinedGamma_ge hAB hγ₀ hT_pos ht
  have hN_pos : (0 : ℝ) < Fintype.card n := Nat.cast_pos.mpr Fintype.card_pos
  obtain ⟨φ, hφ_pos, hφ⟩ := exists_pos_norm_nestedP_le_pow_of_ge hAB hγ₀
  obtain ⟨k, hk_pos, hk_ric⟩ := theorem_one_item4 hAB
  set c₁ : ℝ := 2 * (Fintype.card n : ℝ) * γ₀ * lambdaMin (nestedP A B γ₀)
  have hc₁_pos : 0 < c₁ := by
    have hlmin := lambdaMin_pos_of_posDef (posDef_nestedP hAB hγ₀)
    dsimp only [c₁]
    positivity
  set ε₁ : ℝ := 4 * η * (Fintype.card n : ℝ) + k - k * minEigenvalueRe A / γ₀
  set α : ℝ := 1 - T_f / T
  have hα_pos : 0 < α := by
    dsimp only [α]
    rw [sub_pos, div_lt_one hT_pos]
    exact hT
  let κ₁ : ℝ → ℝ := fun _ ↦ c₁
  let κ₂ : ℝ → ℝ := fun t ↦ 2 * (Fintype.card n : ℝ) * φ * (γ t) ^ (2 * controllabilityIndex A B)
  let ν : ℝ → ℝ := fun t ↦ -(ε₁ * γ t)
  let μ : ℝ → ℝ := fun t ↦ -α * γ t
  have hκ₁_pc : IsPiecewiseContinuousInto κ₁ T (Set.Ioi 0) :=
    ContinuousOn.isPiecewiseContinuousInto continuousOn_const fun _ _ ↦ hc₁_pos
  have hκ₂_pc : IsPiecewiseContinuousInto κ₂ T (Set.Ioi 0) :=
    ContinuousOn.isPiecewiseContinuousInto
      (continuousOn_const.mul (hγ_cont.pow _))
      fun t ht ↦ by
        have hgt := hγ_pos t ht
        change 0 < 2 * (Fintype.card n : ℝ) * φ * (γ t) ^ (2 * controllabilityIndex A B)
        positivity
  have hν_pc : IsPiecewiseContinuousInto ν T Set.univ :=
    ContinuousOn.isPiecewiseContinuousInto
      (continuousOn_const.mul hγ_cont).neg fun _ _ ↦ Set.mem_univ _
  have hμ_cont : ContinuousOn μ (Set.Ico 0 T) := continuousOn_const.mul hγ_cont
  have hμ_pc : IsPiecewiseContinuousInto μ T (Set.Iio 0) :=
    ContinuousOn.isPiecewiseContinuousInto hμ_cont fun t ht ↦ by
      have hgt := hγ_pos t ht
      dsimp only [μ]
      change -α * γ t < 0
      nlinarith
  have hV_diff : ∀ t ∈ Set.Ico 0 T, ∀ x : EuclideanSpace ℝ n,
      DifferentiableWithinAt ℝ (Function.uncurry (lyapV A B γ))
        (Set.Ico 0 T ×ˢ Set.univ) (t, x) := fun t ht x ↦
    DifferentiableAt.differentiableWithinAt
      (differentiableAt_lyapV hAB (hγ_pos t ht) (hasDerivAt_refinedGamma hAB hγ₀ hT_pos ht) x)
  have hsandwich : ∀ t ∈ Set.Ico 0 T, ∀ x : EuclideanSpace ℝ n,
      κ₁ t * ‖x‖ ^ 2 ≤ lyapV A B γ t x ∧ lyapV A B γ t x ≤ κ₂ t * ‖x‖ ^ 2 := fun t ht x ↦
    lyapV_sandwich hAB hγ₀ (hγ_ge t ht) hφ x
  have hlower : ∀ t ∈ Set.Ico 0 T, ∀ x : EuclideanSpace ℝ n,
      ν t * lyapV A B γ t x ≤
        systemLieDeriv (lyapV A B γ) (closedLoopField A B (saturatedFeedback A B γ η)) T t x := by
    intro t ht x
    have hgt := hγ_pos t ht
    have hpsi := psiF_pos hAB hgt
    have hdγ_nn : 0 ≤ (T_f / T) * ((γ t) ^ 2 / psiF A B (γ t)) := by positivity
    exact systemLieDeriv_lyapV_lower hAB hη hγ₀ hk_pos (fun s hs ↦ (hk_ric s hs).1)
      ht hgt (hγ_ge t ht) (hasDerivAt_refinedGamma hAB hγ₀ hT_pos ht) hdγ_nn x
  have hupper : ∀ t ∈ Set.Ico 0 T, ∀ x : EuclideanSpace ℝ n,
      lyapV A B γ t x ≤ 4 →
        systemLieDeriv (lyapV A B γ) (closedLoopField A B (saturatedFeedback A B γ η)) T t x ≤
          μ t * lyapV A B γ t x := fun t ht x hV4 ↦
    lyapV_decay_refinedGamma hAB hγ₀ hT hη ht hV4
  have hfts : IsFTSFunction (fun t ↦ (∫ s in (0 : ℝ)..t, μ s) - Real.log (κ₁ t)) T := by
    rw [isFTSFunction_iff]
    refine ⟨hT_pos, ?_, ?_⟩
    · refine ContinuousOn.isPiecewiseContinuousInto ?_ fun _ _ ↦ Set.mem_univ _
      change ContinuousOn (fun t ↦ (∫ s in (0 : ℝ)..t, μ s) - Real.log c₁) (Set.Ico 0 T)
      exact (continuousOn_intervalIntegral_Ico hμ_cont).sub continuousOn_const
    · have hEq :
          (fun t ↦ (∫ s in (0 : ℝ)..t, μ s) - Real.log (κ₁ t)) =
            fun t ↦ (-α) * (∫ s in (0 : ℝ)..t, γ s) + (-Real.log c₁) := by
        ext t
        dsimp only [μ, κ₁]
        rw [intervalIntegral.integral_const_mul, sub_eq_add_neg]
      rw [hEq]
      have hmul :=
        (tendsto_integral_refinedGamma_nhdsLT hAB hγ₀ hT_pos).const_mul_atTop_of_neg
          (neg_lt_zero.mpr hα_pos)
      exact hmul.atBot_add tendsto_const_nhds
  have hefts :=
    (isExactFiniteTimeStable_of_lyapunov hT_pos
      (fun t _ ↦ closedLoopField_saturatedFeedback_zero A B γ η t)
      (by norm_num : (0 : ℝ) < 4) isClassK_sq isClassK_sq
      hκ₁_pc hκ₂_pc hν_pc hμ_pc hV_diff hsandwich hlower hupper hfts).1
  have hsub_ell : {x : EuclideanSpace ℝ n | lyapV A B γ 0 x ≤ 4} = ellipsoid A B γ₀ := by
    ext x
    exact lyapV_le_four_iff_mem_ellipsoid A B (refinedGamma_zero hAB hγ₀ hT_pos) x
  rw [hsub_ell] at hefts
  have hsol_ell :
      SolvesPrescribedTimeProblem A B (ellipsoid A B γ₀) T (saturatedFeedback A B γ η) :=
    ⟨fun x₀ ↦ exists_trajectoryOn_saturatedFeedback hAB hT_pos hγ_cont hγ_pos x₀, hefts⟩
  exact hsol_ell.mono_domain hΩ

/-- **Gain truncation for the refined schedule**: for every trajectory `x` of the refined
closed-loop system on `[0, T)` starting in `ellipsoid A B γ₀`, truncating `refinedGamma` at any
switching time `T_c ∈ (0, T)` yields a unique global forward trajectory `x_bar` on `[0, ∞)`
agreeing with `x` on `[0, T_c]`, decaying exponentially for `t ≥ T_c`, converging to `0` as
`t → ∞`, and respecting actuator saturation globally; moreover, for any tolerance `ε > 0`, there
exists `T_c ∈ (0, T)` such that `‖x t‖ ≤ ε` for all `t ∈ [T_c, T)`. -/
theorem remark_two_refinedGamma {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    (hAB : IsControllableClosedLHP A B) {γ₀ T η : ℝ}
    (hγ₀ : 0 < γ₀) (hT : refinedThreshold A B γ₀ < T) (hη : 0 ≤ η)
    {x : ℝ → EuclideanSpace ℝ n}
    (hx : IsTrajectoryOn
      (closedLoopField A B (saturatedFeedback A B (refinedGamma A B γ₀ T) η)) T x)
    (hx0 : x 0 ∈ ellipsoid A B γ₀) :
    (∀ T_c ∈ Set.Ioo 0 T,
      ∃ x_bar : ℝ → EuclideanSpace ℝ n,
        (x_bar 0 = x 0 ∧
          ∀ t ∈ Set.Ici 0,
            HasDerivWithinAt x_bar
              (closedLoopField A B
                (saturatedFeedback A B (truncatedGamma (refinedGamma A B γ₀ T) T_c) η)
                t (x_bar t))
              (Set.Ici 0) t) ∧
        (∀ y : ℝ → EuclideanSpace ℝ n, y 0 = x 0 →
          (∀ t ∈ Set.Ici 0,
            HasDerivWithinAt y
              (closedLoopField A B
                (saturatedFeedback A B (truncatedGamma (refinedGamma A B γ₀ T) T_c) η)
                t (y t))
              (Set.Ici 0) t) →
          Set.EqOn y x_bar (Set.Ici 0)) ∧
        Set.EqOn x_bar x (Set.Icc 0 T_c) ∧
        (∀ t ≥ T_c,
          lyapV A B (fun _ ↦ refinedGamma A B γ₀ T T_c) t (x_bar t) ≤
            Real.exp (-(refinedGamma A B γ₀ T T_c) * (t - T_c)) *
              lyapV A B (refinedGamma A B γ₀ T) T_c (x T_c) ∧
          ‖x_bar t‖ ≤
            Real.sqrt
                (4 / (2 * (Fintype.card n : ℝ) * refinedGamma A B γ₀ T T_c *
                  lambdaMin (nestedP A B (refinedGamma A B γ₀ T T_c)))) *
              Real.exp (-(refinedGamma A B γ₀ T T_c / 2) * (t - T_c))) ∧
        Filter.Tendsto (fun t ↦ ‖x_bar t‖) Filter.atTop (nhds 0) ∧
        (∀ t ≥ 0, ∀ i : m,
          |(stdSaturation
            (saturatedFeedback A B (truncatedGamma (refinedGamma A B γ₀ T) T_c) η t
              (x_bar t))).ofLp i| ≤ 1)) ∧
    (∀ ε > 0, ∃ T_c ∈ Set.Ioo 0 T, ∀ t ∈ Set.Ico T_c T, ‖x t‖ ≤ ε) := by
  set γ : ℝ → ℝ := refinedGamma A B γ₀ T
  set T_f : ℝ := refinedThreshold A B γ₀
  have hTf_pos : 0 < T_f := refinedThreshold_pos hAB hγ₀
  have hT_pos : 0 < T := hTf_pos.trans hT
  have hγ_cont : ContinuousOn γ (Set.Ico 0 T) := continuousOn_refinedGamma hAB hγ₀ hT_pos
  have hγ_pos : ∀ t ∈ Set.Ico 0 T, 0 < γ t := fun _ ht ↦ refinedGamma_pos hAB hγ₀ hT_pos ht
  have hα_pos : 0 < 1 - T_f / T := by
    rw [sub_pos, div_lt_one hT_pos]
    exact hT
  have hV_le4 : ∀ t ∈ Set.Ico 0 T, lyapV A B γ t (x t) ≤ 4 := by
    have hw_deriv :
        ∀ t ∈ Set.Ico 0 T,
          HasDerivWithinAt (fun s ↦ lyapV A B γ s (x s))
            (systemLieDeriv (lyapV A B γ) (closedLoopField A B (saturatedFeedback A B γ η))
              T t (x t))
            (Set.Ico 0 T) t := fun t ht ↦
      hasDerivWithinAt_comp_trajectory hx (fun u hu ↦
        (differentiableAt_lyapV hAB (hγ_pos u hu)
          (hasDerivAt_refinedGamma hAB hγ₀ hT_pos hu) (x u)).differentiableWithinAt) ht
    have hw0 : lyapV A B γ 0 (x 0) ≤ 4 :=
      (lyapV_le_four_iff_mem_ellipsoid A B (refinedGamma_zero hAB hγ₀ hT_pos) (x 0)).mpr hx0
    exact fun t ht ↦
      le_of_hasDerivWithinAt_le_mul_of_neg (by norm_num : (0 : ℝ) < 4) hw_deriv
        (fun s hs ↦ by
          have hgs := hγ_pos s hs
          nlinarith)
        (fun s hs hVs ↦ lyapV_decay_refinedGamma hAB hγ₀ hT hη hs hVs) hw0 ht
  constructor
  · intro T_c hTc
    exact remark_two_truncated_gain hAB hT_pos hTc hγ_cont hγ_pos hη hx
      (hV_le4 T_c ⟨hTc.1.le, hTc.2⟩)
  · intro ε hε
    have hsol :=
      solvesPrescribedTimeProblem_refinedGamma hAB hγ₀ (Set.Subset.refl _) hT hη
    have htend : Filter.Tendsto (fun t ↦ ‖x t‖) (nhdsWithin T (Set.Iio T)) (nhds 0) :=
      hsol.2.1.2.2.2 x hx hx0
    have hev : ∀ᶠ t in nhdsWithin T (Set.Iio T), ‖x t‖ < ε :=
      htend.eventually (Iio_mem_nhds hε)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    obtain ⟨δ, hδ_pos, hδ⟩ := hev
    set T_c : ℝ := max (T / 2) (T - δ / 2)
    have hTc_pos : 0 < T_c := lt_of_lt_of_le (half_pos hT_pos) (le_max_left _ _)
    have hTc_lt : T_c < T := max_lt (half_lt_self hT_pos) (by linarith)
    refine ⟨T_c, ⟨hTc_pos, hTc_lt⟩, fun t ht ↦ ?_⟩
    have hdist : dist t T < δ := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ht.2)]
      have hge : T - δ / 2 ≤ t := (le_max_right _ _).trans ht.1
      linarith
    exact (hδ hdist ht.2).le

end RefinedStabilization

/-! ### 4. Sirisena 4th-Order Refined-Schedule Properties -/

section SirisenaRefinedSchedule

/-- Strict antitonicity of the refined prescribed-time threshold `refinedThreshold` for the
4th-order Sirisena system `(sirisenaA, sirisenaB)` on `Set.Ioi 0`. -/
theorem sirisena_strictAntiOn_refinedThreshold :
    StrictAntiOn (refinedThreshold sirisenaA sirisenaB) (Set.Ioi 0) :=
  strictAntiOn_refinedThreshold isControllableClosedLHP_sirisena

/-- Solvability of the semi-global exact prescribed-time stabilization problem on
`Metric.closedBall 0 D` for the 4th-order Sirisena system under the refined gain schedule
`refinedGamma sirisenaA sirisenaB γ₀ T` whenever
`8 * γ₀ * lambdaMax (sirisenaP γ₀) * D ^ 2 ≤ 4` and `refinedThreshold sirisenaA sirisenaB γ₀ < T`.
-/
theorem sirisena_refinedTime_solvable {γ₀ D T η : ℝ}
    (hγ₀ : 0 < γ₀) (hD : 0 ≤ D)
    (hball : 8 * γ₀ * lambdaMax (sirisenaP γ₀) * D ^ 2 ≤ 4)
    (hT : refinedThreshold sirisenaA sirisenaB γ₀ < T) (hη : 0 ≤ η) :
    SolvesPrescribedTimeProblem sirisenaA sirisenaB (Metric.closedBall 0 D) T
      (saturatedFeedback sirisenaA sirisenaB (refinedGamma sirisenaA sirisenaB γ₀ T) η) := by
  have hΩ : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 4)) D ⊆
      ellipsoid sirisenaA sirisenaB γ₀ := by
    rw [closedBall_subset_ellipsoid_iff isControllableClosedLHP_sirisena hγ₀ hD,
      nestedP_sirisena_eq hγ₀]
    simpa [Fintype.card_fin] using (show (2 : ℝ) * 4 * γ₀ * lambdaMax (sirisenaP γ₀) * D ^ 2 ≤ 4 by
      linarith)
  exact solvesPrescribedTimeProblem_refinedGamma isControllableClosedLHP_sirisena hγ₀ hΩ hT hη

end SirisenaRefinedSchedule

end Papers.arxiv_2609_07281
