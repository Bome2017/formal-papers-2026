module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Rezounenko, "On the
   non-uniqueness of continuous solutions to differential equations with a discrete
   state-dependent delay", arXiv:2604.10265, https://arxiv.org/abs/2604.10265. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_10265.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Classical State-Dependent Delay Non-Uniqueness Examples

Formalization of the two classical non-uniqueness examples discussed in Section 2.1 and
Section 2.2 of `arXiv:2604.10265v1` (`20260330_Rezounenko_SDD-nonuniq_5-preprint.tex`), together
with their delay-monotonicity color classification and the absence of blue solutions in Driver's
example, proved under standard Lean axioms.

## Main declarations

All declarations reside in `Papers.arxiv_2604_10265`:

* Driver's 1963 example (`\label{Driver-example}`, and the no-blue-solution remark):
  * `driverRHS`, `driverIC`, `driverYr`, `driverYy`, with `_def` and evaluation lemmas;
  * `continuousOn_driverIC`, `driverYr_contDiffOn`, `driverYy_contDiffOn`;
  * `driverYr_isSimpleSDDSolIci`, `driverYr_isSimpleSDDSolOn`, `driverYy_isSimpleSDDSolOn`;
  * `driverYr_isRedDelayOn`, `driverYy_isYellowDelayOn`, `driver_nonunique`;
  * `driver_delayedArg_ge_neg_four`, `driver_not_isBlueDelayOn`.
* Rezounenko's 2010 three-solution example:
  * `rez2010RHS`, `rez2010IC`, `rez2010Xr`, `rez2010Xy`, `rez2010Xb`, with `_def` and evaluation
    lemmas;
  * `continuousOn_rez2010IC`;
  * `rez2010Xr_isSimpleSDDSolIci`, `rez2010Xr_isSimpleSDDSolOn`,
    `rez2010Xy_isSimpleSDDSolOn`, `rez2010Xb_isSimpleSDDSolOn`;
  * `rez2010Xr_isRedDelayOn`, `rez2010Xy_isYellowDelayOn`, `rez2010Xb_isBlueDelayOn`;
  * `rez2010_three_solutions`.
-/

@[expose] public section

namespace Papers.arxiv_2604_10265

open Set

section DriverExample

/-- Right-hand side $f(y) = -2y + 5$ of Driver's state-dependent delay differential equation
$\dot{y}(t) = -2 y(t - y(t)) + 5$. -/
def driverRHS (y : ℝ) : ℝ :=
  -2 * y + 5

/-- Function-level definitional unfolding of `driverRHS`. -/
lemma driverRHS_def : driverRHS = fun y ↦ -2 * y + 5 := rfl

/-- Pointwise evaluation of `driverRHS`. -/
@[simp, grind =]
lemma driverRHS_apply (y : ℝ) : driverRHS y = -2 * y + 5 := rfl

/-- Continuous initial history $\varphi(t) = \sqrt{|4 + t|} + 2$ for Driver's state-dependent
delay problem. -/
noncomputable def driverIC (t : ℝ) : ℝ :=
  Real.sqrt |4 + t| + 2

/-- Function-level definitional unfolding of `driverIC`. -/
lemma driverIC_def : driverIC = fun t ↦ Real.sqrt |4 + t| + 2 := rfl

/-- Pointwise evaluation of `driverIC`. -/
@[simp, grind =]
lemma driverIC_apply (t : ℝ) : driverIC t = Real.sqrt |4 + t| + 2 := rfl

/-- At $t = 0$, Driver's initial history evaluates to $\varphi(0) = 4$. -/
lemma driverIC_zero : driverIC 0 = 4 := by
  rw [driverIC_apply, add_zero, show (4 : ℝ) = 2 ^ 2 by norm_num, abs_of_nonneg (by norm_num),
    Real.sqrt_sq zero_le_two]
  norm_num

/-- At $t = -4$, Driver's initial history evaluates to $\varphi(-4) = 2$. -/
lemma driverIC_neg_four : driverIC (-4) = 2 := by
  simp

/-- Uniform lower bound $\varphi(t) \ge 2$ on Driver's initial history. -/
lemma two_le_driverIC (t : ℝ) : 2 ≤ driverIC t := by
  simp only [driverIC_apply]
  linarith [Real.sqrt_nonneg |4 + t|]

/-- Global continuity of Driver's initial history `driverIC`. -/
theorem continuous_driverIC : Continuous driverIC :=
  (((continuous_const.add continuous_id).abs).sqrt).add continuous_const

/-- Continuity of Driver's initial history `driverIC` on $(-\infty, 0]$. -/
theorem continuousOn_driverIC : ContinuousOn driverIC (Iic 0) :=
  continuous_driverIC.continuousOn

/-- The red solution $y^r(t) = 4 + t$ ($t \ge 0$) extended by `driverIC` for $t < 0$. -/
noncomputable def driverYr (t : ℝ) : ℝ :=
  if 0 ≤ t then 4 + t else driverIC t

/-- Function-level definitional unfolding of `driverYr`. -/
lemma driverYr_def : driverYr = fun t ↦ if 0 ≤ t then 4 + t else driverIC t := rfl

/-- Evaluation of `driverYr` for $t \ge 0$. -/
@[simp]
lemma driverYr_of_nonneg {t : ℝ} (ht : 0 ≤ t) : driverYr t = 4 + t :=
  ite_eq_left_iff.mpr fun h ↦ absurd ht h

/-- Evaluation of `driverYr` for $t \le 0$. -/
@[simp]
lemma driverYr_of_nonpos {t : ℝ} (ht : t ≤ 0) : driverYr t = driverIC t := by
  rcases lt_or_eq_of_le ht with hlt | rfl
  · exact ite_eq_right_iff.mpr fun h ↦ absurd h hlt.not_ge
  · rw [driverYr_of_nonneg le_rfl, add_zero, driverIC_zero]

/-- Global continuity of `driverYr`. -/
theorem continuous_driverYr : Continuous driverYr := by
  rw [driverYr_def]
  refine Continuous.if_le (continuous_const.add continuous_id) continuous_driverIC
    continuous_const continuous_id fun t ht ↦ ?_
  rw [← ht, add_zero, driverIC_zero]

/-- Along `driverYr`, the delayed argument $t - y^r(t)$ is identically $-4$ for $t \ge 0$. -/
lemma sddDelayedArg_driverYr_of_nonneg {t : ℝ} (ht : 0 ≤ t) :
    sddDelayedArg id driverYr t = -4 := by
  simp [ht]

/-- Smoothness ($C^\infty$) of `driverYr` on $[0, +\infty)$. -/
theorem driverYr_contDiffOn : ContDiffOn ℝ ⊤ driverYr (Ici 0) :=
  (contDiff_const.add contDiff_id).contDiffOn.congr fun _ ht ↦ driverYr_of_nonneg ht

/-- `driverYr` is a global forward solution on $[-h, +\infty)$ of Driver's problem for all
$h \ge 4$. -/
theorem driverYr_isSimpleSDDSolIci {h : ℝ} (hh : 4 ≤ h) :
    IsSimpleSDDSolIci univ driverRHS id h driverIC driverYr := by
  rw [isSimpleSDDSolIci_iff, isSDDSolIci_iff]
  refine ⟨fun _ ht ↦ driverYr_of_nonpos ht.2, continuous_driverYr.continuousOn,
    mapsTo_univ _ _, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · rw [sddDelayedArg_driverYr_of_nonneg ht, mem_Ici]
    linarith
  · rw [sddDelayedArg_driverYr_of_nonneg ht, driverYr_of_nonpos (by norm_num),
      driverIC_neg_four, driverRHS_apply]
    norm_num only
    have hd : HasDerivWithinAt (fun u : ℝ ↦ 4 + u) 1 (Ici t) t := by
      simpa using ((hasDerivAt_id' t).const_add (4 : ℝ)).hasDerivWithinAt
    exact hd.congr (fun u hu ↦ driverYr_of_nonneg (ht.trans hu)) (driverYr_of_nonneg ht)

/-- `driverYr` is a finite-horizon solution on $[-h, T]$ of Driver's problem for all $h \ge 4$
and all $T \in \mathbb{R}$. -/
theorem driverYr_isSimpleSDDSolOn {h : ℝ} (hh : 4 ≤ h) (T : ℝ) :
    IsSimpleSDDSolOn univ driverRHS id h driverIC T driverYr := by
  have hsol := driverYr_isSimpleSDDSolIci hh
  rw [isSimpleSDDSolOn_iff, isSDDSolOn_iff]
  rw [isSimpleSDDSolIci_iff, isSDDSolIci_iff] at hsol
  refine ⟨hsol.1, hsol.2.1.mono Icc_subset_Ici_self, hsol.2.2.1.mono Icc_subset_Ici_self Subset.rfl,
    fun t ht ↦ ?_, fun t ht ↦ hsol.2.2.2.2 t ht.1⟩
  refine ⟨hsol.2.2.2.1 ht.1, ?_⟩
  rw [sddDelayedArg_driverYr_of_nonneg ht.1]
  linarith [ht.1, ht.2]

/-- `driverYr` is a red solution on $[0, +\infty)$: its delayed argument is constant ($-4$). -/
theorem driverYr_isRedDelayOn : IsRedDelayOn id driverYr (Ici 0) :=
  ⟨-4, fun _ ht ↦ sddDelayedArg_driverYr_of_nonneg ht⟩

/-- The yellow solution $y^y(t) = 4 + t - t^2$ ($t \ge 0$) extended by `driverIC` for $t < 0$. -/
noncomputable def driverYy (t : ℝ) : ℝ :=
  if 0 ≤ t then 4 + t - t ^ 2 else driverIC t

/-- Function-level definitional unfolding of `driverYy`. -/
lemma driverYy_def : driverYy = fun t ↦ if 0 ≤ t then 4 + t - t ^ 2 else driverIC t := rfl

/-- Evaluation of `driverYy` for $t \ge 0$. -/
@[simp]
lemma driverYy_of_nonneg {t : ℝ} (ht : 0 ≤ t) : driverYy t = 4 + t - t ^ 2 :=
  ite_eq_left_iff.mpr fun h ↦ absurd ht h

/-- Evaluation of `driverYy` for $t \le 0$. -/
@[simp]
lemma driverYy_of_nonpos {t : ℝ} (ht : t ≤ 0) : driverYy t = driverIC t := by
  rcases lt_or_eq_of_le ht with hlt | rfl
  · exact ite_eq_right_iff.mpr fun h ↦ absurd h hlt.not_ge
  · rw [driverYy_of_nonneg le_rfl, driverIC_zero]
    norm_num

/-- Global continuity of `driverYy`. -/
theorem continuous_driverYy : Continuous driverYy := by
  rw [driverYy_def]
  refine Continuous.if_le ((continuous_const.add continuous_id).sub (continuous_pow 2))
    continuous_driverIC continuous_const continuous_id fun t ht ↦ ?_
  rw [← ht, driverIC_zero]
  norm_num

/-- Along `driverYy`, the delayed argument $t - y^y(t)$ equals $t^2 - 4$ for $t \ge 0$. -/
lemma sddDelayedArg_driverYy_of_nonneg {t : ℝ} (ht : 0 ≤ t) :
    sddDelayedArg id driverYy t = t ^ 2 - 4 := by
  simp [ht]
  ring

/-- Smoothness ($C^\infty$) of `driverYy` on $[0, 2]$. -/
theorem driverYy_contDiffOn : ContDiffOn ℝ ⊤ driverYy (Icc 0 2) :=
  ((contDiff_const.add contDiff_id).sub (contDiff_id.pow 2)).contDiffOn.congr fun _ ht ↦
    driverYy_of_nonneg ht.1

/-- `driverYy` is a solution on $[-h, T]$ of Driver's problem for all $h \ge 4$ and
$T \in [0, 2]$. -/
theorem driverYy_isSimpleSDDSolOn {h T : ℝ} (hh : 4 ≤ h) (hT : T ∈ Icc 0 2) :
    IsSimpleSDDSolOn univ driverRHS id h driverIC T driverYy := by
  rw [isSimpleSDDSolOn_iff, isSDDSolOn_iff]
  refine ⟨fun _ ht ↦ driverYy_of_nonpos ht.2, continuous_driverYy.continuousOn,
    mapsTo_univ _ _, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · rw [sddDelayedArg_driverYy_of_nonneg ht.1, mem_Icc]
    have hsq : t ^ 2 ≤ 4 := by nlinarith [ht.1, ht.2, hT.2]
    exact ⟨by nlinarith [sq_nonneg t], by linarith [ht.1, ht.2]⟩
  · have ht2 : t ≤ 2 := ht.2.le.trans hT.2
    have hsq : t ^ 2 - 4 ≤ 0 := by nlinarith [ht.1]
    rw [sddDelayedArg_driverYy_of_nonneg ht.1, driverYy_of_nonpos hsq, driverIC_apply]
    have hadd : 4 + (t ^ 2 - 4) = t ^ 2 := by ring
    rw [hadd, abs_of_nonneg (sq_nonneg t), Real.sqrt_sq ht.1, driverRHS_apply]
    have hrhs : -2 * (t + 2) + 5 = 1 - 2 * t := by ring
    rw [hrhs]
    have hd : HasDerivWithinAt (fun u : ℝ ↦ 4 + u - u ^ 2) (1 - 2 * t) (Ici t) t := by
      have hd1 := (((hasDerivAt_id' t).const_add (4 : ℝ)).sub (hasDerivAt_pow 2 t)).hasDerivWithinAt
        (s := Ici t)
      convert hd1 using 1
      norm_num
    exact hd.congr (fun u hu ↦ driverYy_of_nonneg (ht.1.trans hu)) (driverYy_of_nonneg ht.1)

/-- `driverYy` is a yellow solution on $[0, 2]$: its delayed argument $t^2 - 4$ is strictly
increasing on $[0, 2]$. -/
theorem driverYy_isYellowDelayOn : IsYellowDelayOn id driverYy (Icc 0 2) := by
  rw [isYellowDelayOn_iff]
  intro t₁ ht₁ t₂ ht₂ hlt
  rw [sddDelayedArg_driverYy_of_nonneg ht₁.1, sddDelayedArg_driverYy_of_nonneg ht₂.1]
  have hsq : t₁ ^ 2 < t₂ ^ 2 := by nlinarith [ht₁.1]
  linarith

/-- For every $t > 0$, `driverYy t < driverYr t`. -/
lemma driverYy_lt_driverYr_of_pos {t : ℝ} (ht : 0 < t) : driverYy t < driverYr t := by
  rw [driverYy_of_nonneg ht.le, driverYr_of_nonneg ht.le]
  have hsq : 0 < t ^ 2 := sq_pos_of_pos ht
  linarith

/-- Global distinctness of the two Driver solutions: `driverYr ≠ driverYy`. -/
theorem driverYr_ne_driverYy : driverYr ≠ driverYy := fun h ↦
  (driverYy_lt_driverYr_of_pos one_pos).ne' (congrFun h 1)

/-- Non-uniqueness for Driver's problem: for all $h \ge 4$, `driverYr` (red) and `driverYy`
(yellow) both solve the problem on $[-h, 2]$ while differing at $t = 1$ ($5 \ne 4$) and on
every nontrivial interval $(0, T]$ with $T \in (0, 2]$. -/
theorem driver_nonunique {h : ℝ} (hh : 4 ≤ h) :
    ∃ y₁ y₂ : ℝ → ℝ,
      IsSimpleSDDSolOn univ driverRHS id h driverIC 2 y₁ ∧
      IsSimpleSDDSolOn univ driverRHS id h driverIC 2 y₂ ∧
      IsRedDelayOn id y₁ (Icc 0 2) ∧
      IsYellowDelayOn id y₂ (Icc 0 2) ∧
      y₁ 1 = 5 ∧ y₂ 1 = 4 ∧
      ¬ EqOn y₁ y₂ (Icc 0 2) ∧
      ∀ T ∈ Ioc 0 2, ¬ EqOn y₁ y₂ (Ioc 0 T) := by
  refine ⟨driverYr, driverYy, driverYr_isSimpleSDDSolOn hh 2,
    driverYy_isSimpleSDDSolOn hh ⟨by norm_num, le_rfl⟩,
    driverYr_isRedDelayOn.mono Icc_subset_Ici_self, driverYy_isYellowDelayOn,
    ?_, ?_, ?_, ?_⟩
  · rw [driverYr_of_nonneg zero_le_one]; norm_num
  · rw [driverYy_of_nonneg zero_le_one]; norm_num
  · intro heq
    exact (driverYy_lt_driverYr_of_pos one_pos).ne'
      (heq ⟨zero_le_one, by norm_num⟩)
  · intro T hT heq
    exact (driverYy_lt_driverYr_of_pos hT.1).ne' (heq ⟨hT.1, le_rfl⟩)

/-- For any solution $y$ of Driver's problem on $[-h, T]$ ($h \ge 4$) whose delayed argument stays
nonpositive on $[0, T]$, the lower bound $\varphi(\theta) \ge 2$ forces $\dot{y}(t) \le 1$, hence
$y(t) \le 4 + t$ and $-4 \le s(t)$ for all $t \in [0, T]$. -/
theorem driver_delayedArg_ge_neg_four {h T : ℝ} {y : ℝ → ℝ}
    (hy : IsSimpleSDDSolOn univ driverRHS id h driverIC T y) (hh : 4 ≤ h)
    (hs : ∀ t ∈ Icc 0 T, sddDelayedArg id y t ≤ 0) :
    ∀ t ∈ Icc 0 T, y t ≤ 4 + t ∧ -4 ≤ sddDelayedArg id y t := by
  have hh0 : 0 ≤ h := by linarith
  have hy_cont : ContinuousOn y (Icc 0 T) :=
    hy.continuousOn.mono (Icc_subset_Icc_left (neg_nonpos.mpr hh0))
  have hy0 : y 0 ≤ 4 + 0 := by
    rw [hy.apply_zero hh0, driverIC_zero, add_zero]
  have hB_cont : ContinuousOn (fun t : ℝ ↦ 4 + t) (Icc 0 T) :=
    (continuous_const.add continuous_id).continuousOn
  have hB_deriv : ∀ t ∈ Ico 0 T, HasDerivWithinAt (fun u : ℝ ↦ 4 + u) 1 (Ici t) t := by
    intro t _
    simpa using ((hasDerivAt_id' t).const_add (4 : ℝ)).hasDerivWithinAt
  have hbound : ∀ t ∈ Ico 0 T, driverRHS (y (sddDelayedArg id y t)) ≤ 1 := by
    intro t ht
    have ht0 : t ∈ Icc 0 T := ⟨ht.1, ht.2.le⟩
    have hs_mem : sddDelayedArg id y t ∈ Icc (-h) 0 :=
      ⟨(hy.mapsTo_delayedArg ht0).1, hs t ht0⟩
    rw [hy.eqOn_history hs_mem, driverRHS_apply]
    linarith [two_le_driverIC (sddDelayedArg id y t)]
  have hle : ∀ ⦃t⦄, t ∈ Icc 0 T → y t ≤ 4 + t :=
    image_le_of_deriv_right_le_deriv_boundary hy_cont hy.hasDerivWithinAt_Ici hy0 hB_cont
      hB_deriv hbound
  intro t ht
  have hyt := hle ht
  refine ⟨hyt, ?_⟩
  simp only [sddDelayedArg_apply, id_eq]
  linarith

/-- Driver's problem admits no blue solution on any interval $[0, \delta]$ ($\delta \in (0, T]$):
strict decrease of $s$ from $s(0) = -4$ would force $s(t) < -4 \le 0$ on $(0, \delta]$, so the
bound $s(\delta) \ge -4$ yields a contradiction. -/
theorem driver_not_isBlueDelayOn {h T δ : ℝ} {y : ℝ → ℝ}
    (hy : IsSimpleSDDSolOn univ driverRHS id h driverIC T y) (hh : 4 ≤ h)
    (hδ : δ ∈ Ioc 0 T) :
    ¬ IsBlueDelayOn id y (Icc 0 δ) := by
  intro hblue
  have hh0 : 0 ≤ h := by linarith
  have hs0 : sddDelayedArg id y 0 = -4 := by
    rw [hy.delayedArg_zero hh0, id_eq, driverIC_zero]
  have hs_le : ∀ t ∈ Icc 0 δ, sddDelayedArg id y t ≤ -4 := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · exact hs0.le
    · exact (hblue ⟨le_rfl, hδ.1.le⟩ ht ht_pos).le.trans hs0.le
  have hy_nonneg : ∀ t ∈ Icc 0 δ, 0 ≤ id (y t) := by
    intro t ht
    have hst := hs_le t ht
    simp only [sddDelayedArg_apply, id_eq] at hst ⊢
    linarith [ht.1]
  have hy_δ : IsSimpleSDDSolOn univ driverRHS id h driverIC δ y :=
    hy.mono hδ.2 hy_nonneg
  have hge := (driver_delayedArg_ge_neg_four hy_δ hh (fun t ht ↦ (hs_le t ht).trans (by norm_num))
    δ ⟨hδ.1.le, le_rfl⟩).2
  have hlt : sddDelayedArg id y δ < sddDelayedArg id y 0 :=
    hblue ⟨le_rfl, hδ.1.le⟩ ⟨hδ.1.le, le_rfl⟩ hδ.1
  linarith

end DriverExample

section Rezounenko2010Example

/-- Right-hand side $f(x) = x / (\alpha - 1) + 1$ of Rezounenko's 2010 state-dependent delay
equation $\dot{x}(t) = \frac{1}{\alpha - 1} x(t - |x(t)|) + 1$. -/
noncomputable def rez2010RHS (α x : ℝ) : ℝ :=
  x / (α - 1) + 1

/-- Function-level definitional unfolding of `rez2010RHS`. -/
lemma rez2010RHS_def (α : ℝ) : rez2010RHS α = fun x ↦ x / (α - 1) + 1 := rfl

/-- Pointwise evaluation of `rez2010RHS`. -/
@[simp, grind =]
lemma rez2010RHS_apply (α x : ℝ) : rez2010RHS α x = x / (α - 1) + 1 := rfl

/-- Piecewise initial history $\varphi(t) = -(-1 - t)^\alpha$ ($t \le -1$),
$(t + 1)^\alpha$ ($t > -1$) for Rezounenko's 2010 example. -/
noncomputable def rez2010IC (α t : ℝ) : ℝ :=
  if t ≤ -1 then -(-1 - t) ^ α else (t + 1) ^ α

/-- Function-level definitional unfolding of `rez2010IC`. -/
lemma rez2010IC_def (α : ℝ) :
    rez2010IC α = fun t ↦ if t ≤ -1 then -(-1 - t) ^ α else (t + 1) ^ α := rfl

/-- Evaluation of `rez2010IC` for $t \le -1$. -/
@[simp]
lemma rez2010IC_of_le {α t : ℝ} (ht : t ≤ -1) : rez2010IC α t = -(-1 - t) ^ α :=
  ite_eq_left_iff.mpr fun h ↦ absurd ht h

/-- Evaluation of `rez2010IC` for $t > -1$. -/
@[simp]
lemma rez2010IC_of_gt {α t : ℝ} (ht : -1 < t) : rez2010IC α t = (t + 1) ^ α :=
  ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr ht)

/-- At $t = -1$, `rez2010IC` vanishes for $\alpha > 0$. -/
lemma rez2010IC_neg_one {α : ℝ} (hα : 0 < α) : rez2010IC α (-1) = 0 := by
  rw [rez2010IC_of_le le_rfl]
  simp [Real.zero_rpow hα.ne']

/-- At $t = 0$, `rez2010IC` equals $1$. -/
lemma rez2010IC_zero (α : ℝ) : rez2010IC α 0 = 1 := by
  rw [rez2010IC_of_gt (by norm_num)]
  norm_num

/-- Global continuity of `rez2010IC α` for $\alpha > 0$. -/
theorem continuous_rez2010IC {α : ℝ} (hα : 0 < α) : Continuous (rez2010IC α) := by
  rw [rez2010IC_def]
  have hf : Continuous fun t : ℝ ↦ -(-1 - t) ^ α :=
    ((continuous_const.sub continuous_id).rpow_const fun _ ↦ Or.inr hα.le).neg
  have hg : Continuous fun t : ℝ ↦ (t + 1) ^ α :=
    (continuous_id.add continuous_const).rpow_const fun _ ↦ Or.inr hα.le
  refine Continuous.if_le hf hg continuous_id continuous_const fun t ht ↦ ?_
  rw [ht]
  norm_num [Real.zero_rpow hα.ne']

/-- Continuity of `rez2010IC α` on $(-\infty, 0]$ for $\alpha \in (0, 1)$. -/
theorem continuousOn_rez2010IC {α : ℝ} (hα : α ∈ Ioo 0 1) : ContinuousOn (rez2010IC α) (Iic 0) :=
  (continuous_rez2010IC hα.1).continuousOn

private lemma one_lt_inv_one_sub {α : ℝ} (hα : α ∈ Ioo 0 1) : 1 < 1 / (1 - α) := by
  rw [one_lt_div (sub_pos.mpr hα.2)]
  linarith [hα.1]

private lemma inv_one_sub_mul_eq {α : ℝ} (hα : α ∈ Ioo 0 1) :
    (1 / (1 - α)) * α = 1 / (1 - α) - 1 := by
  have h1 : 1 - α ≠ 0 := sub_ne_zero.mpr hα.2.ne'
  field_simp [h1]
  ring

private lemma rpow_le_self_of_Icc {t p : ℝ} (ht : t ∈ Icc 0 1) (hp : 1 ≤ p) : t ^ p ≤ t := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · rw [Real.zero_rpow (by linarith)]
  · simpa using Real.rpow_le_rpow_of_exponent_ge ht_pos ht.2 hp

private lemma rez2010_rpow_nested {α t : ℝ} (hα : α ∈ Ioo 0 1) (ht : 0 ≤ t) :
    (t ^ (1 / (1 - α))) ^ α = t ^ (1 / (1 - α) - 1) := by
  rw [← Real.rpow_mul ht, inv_one_sub_mul_eq hα]

/-- The red solution $x^r(t) = t + 1$ ($t \ge 0$) extended by `rez2010IC` for $t < 0$. -/
noncomputable def rez2010Xr (α t : ℝ) : ℝ :=
  if 0 ≤ t then t + 1 else rez2010IC α t

/-- Function-level definitional unfolding of `rez2010Xr`. -/
lemma rez2010Xr_def (α : ℝ) :
    rez2010Xr α = fun t ↦ if 0 ≤ t then t + 1 else rez2010IC α t := rfl

/-- Evaluation of `rez2010Xr` for $t \ge 0$. -/
@[simp]
lemma rez2010Xr_of_nonneg {α t : ℝ} (ht : 0 ≤ t) : rez2010Xr α t = t + 1 :=
  ite_eq_left_iff.mpr fun h ↦ absurd ht h

/-- Evaluation of `rez2010Xr` for $t \le 0$. -/
@[simp]
lemma rez2010Xr_of_nonpos {α t : ℝ} (ht : t ≤ 0) : rez2010Xr α t = rez2010IC α t := by
  rcases lt_or_eq_of_le ht with hlt | rfl
  · exact ite_eq_right_iff.mpr fun h ↦ absurd h hlt.not_ge
  · rw [rez2010Xr_of_nonneg le_rfl, zero_add, rez2010IC_zero]

/-- Global continuity of `rez2010Xr α` for $\alpha > 0$. -/
theorem continuous_rez2010Xr {α : ℝ} (hα : 0 < α) : Continuous (rez2010Xr α) := by
  rw [rez2010Xr_def]
  refine Continuous.if_le (continuous_id.add continuous_const) (continuous_rez2010IC hα)
    continuous_const continuous_id fun t ht ↦ ?_
  rw [← ht, zero_add, rez2010IC_zero]

/-- Along `rez2010Xr`, the delayed argument $t - |x^r(t)|$ equals $-1$ for all $t \ge 0$. -/
lemma sddDelayedArg_rez2010Xr_of_nonneg {α t : ℝ} (ht : 0 ≤ t) :
    sddDelayedArg abs (rez2010Xr α) t = -1 := by
  rw [sddDelayedArg_apply, rez2010Xr_of_nonneg ht, abs_of_nonneg (by linarith)]
  ring

/-- `rez2010Xr α` is a global forward solution on $[-h, +\infty)$ of Rezounenko's 2010 problem
for all $\alpha \in (0, 1)$ and $h \ge 2$. -/
theorem rez2010Xr_isSimpleSDDSolIci {α h : ℝ} (hα : α ∈ Ioo 0 1) (hh : 2 ≤ h) :
    IsSimpleSDDSolIci univ (rez2010RHS α) abs h (rez2010IC α) (rez2010Xr α) := by
  rw [isSimpleSDDSolIci_iff, isSDDSolIci_iff]
  refine ⟨fun _ ht ↦ rez2010Xr_of_nonpos ht.2, (continuous_rez2010Xr hα.1).continuousOn,
    mapsTo_univ _ _, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · rw [sddDelayedArg_rez2010Xr_of_nonneg ht, mem_Ici]
    linarith
  · rw [sddDelayedArg_rez2010Xr_of_nonneg ht, rez2010Xr_of_nonpos (by norm_num),
      rez2010IC_neg_one hα.1, rez2010RHS_apply, zero_div, zero_add]
    have hd : HasDerivWithinAt (fun u : ℝ ↦ u + 1) 1 (Ici t) t := by
      simpa using ((hasDerivAt_id' t).add_const (1 : ℝ)).hasDerivWithinAt
    exact hd.congr (fun u hu ↦ rez2010Xr_of_nonneg (ht.trans hu)) (rez2010Xr_of_nonneg ht)

/-- `rez2010Xr α` is a finite-horizon solution on $[-h, T]$ of Rezounenko's 2010 problem for all
$\alpha \in (0, 1)$, $h \ge 2$, and $T \in \mathbb{R}$. -/
theorem rez2010Xr_isSimpleSDDSolOn {α h : ℝ} (hα : α ∈ Ioo 0 1) (hh : 2 ≤ h) (T : ℝ) :
    IsSimpleSDDSolOn univ (rez2010RHS α) abs h (rez2010IC α) T (rez2010Xr α) := by
  have hsol := rez2010Xr_isSimpleSDDSolIci hα hh
  rw [isSimpleSDDSolOn_iff, isSDDSolOn_iff]
  rw [isSimpleSDDSolIci_iff, isSDDSolIci_iff] at hsol
  refine ⟨hsol.1, hsol.2.1.mono Icc_subset_Ici_self, hsol.2.2.1.mono Icc_subset_Ici_self Subset.rfl,
    fun t ht ↦ ?_, fun t ht ↦ hsol.2.2.2.2 t ht.1⟩
  refine ⟨hsol.2.2.2.1 ht.1, ?_⟩
  rw [sddDelayedArg_rez2010Xr_of_nonneg ht.1]
  linarith [ht.1, ht.2]

/-- `rez2010Xr α` is a red solution on $[0, +\infty)$. -/
theorem rez2010Xr_isRedDelayOn (α : ℝ) : IsRedDelayOn abs (rez2010Xr α) (Ici 0) :=
  ⟨-1, fun _ ht ↦ sddDelayedArg_rez2010Xr_of_nonneg ht⟩

/-- The yellow solution $x^y(t) = t + 1 - t^{1/(1 - \alpha)}$ ($t \ge 0$) extended by
`rez2010IC` for $t < 0$. -/
noncomputable def rez2010Xy (α t : ℝ) : ℝ :=
  if 0 ≤ t then t + 1 - t ^ (1 / (1 - α)) else rez2010IC α t

/-- Function-level definitional unfolding of `rez2010Xy`. -/
lemma rez2010Xy_def (α : ℝ) :
    rez2010Xy α = fun t ↦ if 0 ≤ t then t + 1 - t ^ (1 / (1 - α)) else rez2010IC α t := rfl

/-- Evaluation of `rez2010Xy` for $t \ge 0$. -/
@[simp]
lemma rez2010Xy_of_nonneg {α t : ℝ} (ht : 0 ≤ t) :
    rez2010Xy α t = t + 1 - t ^ (1 / (1 - α)) :=
  ite_eq_left_iff.mpr fun h ↦ absurd ht h

/-- Evaluation of `rez2010Xy` for $t < 0$. -/
@[simp]
lemma rez2010Xy_of_lt {α t : ℝ} (ht : t < 0) : rez2010Xy α t = rez2010IC α t :=
  ite_eq_right_iff.mpr fun h ↦ absurd h ht.not_ge

/-- Evaluation of `rez2010Xy` for $t \le 0$ when $\alpha \ne 1$. -/
lemma rez2010Xy_of_nonpos {α t : ℝ} (hα : α ≠ 1) (ht : t ≤ 0) :
    rez2010Xy α t = rez2010IC α t := by
  rcases lt_or_eq_of_le ht with hlt | rfl
  · exact rez2010Xy_of_lt hlt
  · have hp : 1 / (1 - α) ≠ 0 := one_div_ne_zero (sub_ne_zero.mpr hα.symm)
    rw [rez2010Xy_of_nonneg le_rfl, zero_add, Real.zero_rpow hp, sub_zero, rez2010IC_zero]

/-- Global continuity of `rez2010Xy α` for $\alpha \in (0, 1)$. -/
theorem continuous_rez2010Xy {α : ℝ} (hα : α ∈ Ioo 0 1) : Continuous (rez2010Xy α) := by
  rw [rez2010Xy_def]
  have hp : 1 < 1 / (1 - α) := one_lt_inv_one_sub hα
  have hcont : Continuous fun t : ℝ ↦ t + 1 - t ^ (1 / (1 - α)) :=
    (continuous_id.add continuous_const).sub (continuous_id.rpow_const fun _ ↦ Or.inr (by linarith))
  refine Continuous.if_le hcont (continuous_rez2010IC hα.1) continuous_const continuous_id
    fun t ht ↦ ?_
  rw [← ht, zero_add, Real.zero_rpow (by linarith), sub_zero, rez2010IC_zero]

/-- Along `rez2010Xy α`, for $t \in [0, 1]$ we have $s(t) = t^{1/(1 - \alpha)} - 1$. -/
lemma sddDelayedArg_rez2010Xy_of_Icc {α t : ℝ} (hα : α ∈ Ioo 0 1) (ht : t ∈ Icc 0 1) :
    sddDelayedArg abs (rez2010Xy α) t = t ^ (1 / (1 - α)) - 1 := by
  have hp : 1 ≤ 1 / (1 - α) := (one_lt_inv_one_sub hα).le
  have hle : t ^ (1 / (1 - α)) ≤ t := rpow_le_self_of_Icc ht hp
  rw [sddDelayedArg_apply, rez2010Xy_of_nonneg ht.1, abs_of_nonneg (by linarith)]
  ring

/-- `rez2010Xy α` is a solution on $[-h, T]$ of Rezounenko's 2010 problem for all
$\alpha \in (0, 1)$, $h \ge 2$, and $T \in [0, 1]$. -/
theorem rez2010Xy_isSimpleSDDSolOn {α h T : ℝ} (hα : α ∈ Ioo 0 1) (hh : 2 ≤ h)
    (hT : T ∈ Icc 0 1) :
    IsSimpleSDDSolOn univ (rez2010RHS α) abs h (rez2010IC α) T (rez2010Xy α) := by
  have hp : 1 < 1 / (1 - α) := one_lt_inv_one_sub hα
  have hα1 : α ≠ 1 := hα.2.ne
  rw [isSimpleSDDSolOn_iff, isSDDSolOn_iff]
  refine ⟨fun _ ht ↦ rez2010Xy_of_nonpos hα1 ht.2, (continuous_rez2010Xy hα).continuousOn,
    mapsTo_univ _ _, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have ht1 : t ∈ Icc 0 1 := ⟨ht.1, ht.2.trans hT.2⟩
    rw [sddDelayedArg_rez2010Xy_of_Icc hα ht1, mem_Icc]
    have hpow_nonneg : 0 ≤ t ^ (1 / (1 - α)) := Real.rpow_nonneg ht.1 _
    have hpow_le : t ^ (1 / (1 - α)) ≤ t := rpow_le_self_of_Icc ht1 hp.le
    exact ⟨by linarith, by linarith [ht.2]⟩
  · have ht1 : t ∈ Icc 0 1 := ⟨ht.1, ht.2.le.trans hT.2⟩
    have hpow_le_one : t ^ (1 / (1 - α)) ≤ 1 := (rpow_le_self_of_Icc ht1 hp.le).trans ht1.2
    rw [sddDelayedArg_rez2010Xy_of_Icc hα ht1,
      rez2010Xy_of_nonpos hα1 (by linarith)]
    have hval : rez2010IC α (t ^ (1 / (1 - α)) - 1) = t ^ (1 / (1 - α) - 1) := by
      rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
      · have hp1 : 1 / (1 - α) - 1 ≠ 0 := sub_ne_zero.mpr hp.ne'
        rw [Real.zero_rpow (by linarith), zero_sub, rez2010IC_neg_one hα.1, Real.zero_rpow hp1]
      · have hgt : -1 < t ^ (1 / (1 - α)) - 1 := by
          linarith [Real.rpow_pos_of_pos ht_pos (1 / (1 - α))]
        rw [rez2010IC_of_gt hgt, sub_add_cancel, rez2010_rpow_nested hα ht.1]
    rw [hval, rez2010RHS_apply]
    have h1 : 1 - α ≠ 0 := sub_ne_zero.mpr hα.2.ne'
    have hrhs : t ^ (1 / (1 - α) - 1) / (α - 1) + 1 =
        1 - (1 / (1 - α)) * t ^ (1 / (1 - α) - 1) := by
      have hα1' : α - 1 ≠ 0 := sub_ne_zero.mpr hα.2.ne
      have h1 : 1 - α ≠ 0 := sub_ne_zero.mpr hα.2.ne'
      field_simp [hα1', h1]
      ring
    rw [hrhs]
    have hd : HasDerivWithinAt (fun u : ℝ ↦ u + 1 - u ^ (1 / (1 - α)))
        (1 - (1 / (1 - α)) * t ^ (1 / (1 - α) - 1)) (Ici t) t := by
      have hpow := Real.hasDerivAt_rpow_const (x := t) (p := 1 / (1 - α)) (Or.inr hp.le)
      exact (((hasDerivAt_id' t).add_const (1 : ℝ)).sub hpow).hasDerivWithinAt
    exact hd.congr (fun u hu ↦ rez2010Xy_of_nonneg (ht.1.trans hu)) (rez2010Xy_of_nonneg ht.1)

/-- `rez2010Xy α` is a yellow solution on $[0, 1]$: its delayed argument is strictly increasing on
$[0, 1]$. -/
theorem rez2010Xy_isYellowDelayOn {α : ℝ} (hα : α ∈ Ioo 0 1) :
    IsYellowDelayOn abs (rez2010Xy α) (Icc 0 1) := by
  rw [isYellowDelayOn_iff]
  intro t₁ ht₁ t₂ ht₂ hlt
  rw [sddDelayedArg_rez2010Xy_of_Icc hα ht₁, sddDelayedArg_rez2010Xy_of_Icc hα ht₂]
  have hp_pos : 0 < 1 / (1 - α) := div_pos one_pos (sub_pos.mpr hα.2)
  exact sub_lt_sub_right (Real.rpow_lt_rpow ht₁.1 hlt hp_pos) 1

/-- The blue solution $x^b(t) = t + 1 + t^{1/(1 - \alpha)}$ ($t \ge 0$) extended by
`rez2010IC` for $t < 0$. -/
noncomputable def rez2010Xb (α t : ℝ) : ℝ :=
  if 0 ≤ t then t + 1 + t ^ (1 / (1 - α)) else rez2010IC α t

/-- Function-level definitional unfolding of `rez2010Xb`. -/
lemma rez2010Xb_def (α : ℝ) :
    rez2010Xb α = fun t ↦ if 0 ≤ t then t + 1 + t ^ (1 / (1 - α)) else rez2010IC α t := rfl

/-- Evaluation of `rez2010Xb` for $t \ge 0$. -/
@[simp]
lemma rez2010Xb_of_nonneg {α t : ℝ} (ht : 0 ≤ t) :
    rez2010Xb α t = t + 1 + t ^ (1 / (1 - α)) :=
  ite_eq_left_iff.mpr fun h ↦ absurd ht h

/-- Evaluation of `rez2010Xb` for $t < 0$. -/
@[simp]
lemma rez2010Xb_of_lt {α t : ℝ} (ht : t < 0) : rez2010Xb α t = rez2010IC α t :=
  ite_eq_right_iff.mpr fun h ↦ absurd h ht.not_ge

/-- Evaluation of `rez2010Xb` for $t \le 0$ when $\alpha \ne 1$. -/
lemma rez2010Xb_of_nonpos {α t : ℝ} (hα : α ≠ 1) (ht : t ≤ 0) :
    rez2010Xb α t = rez2010IC α t := by
  rcases lt_or_eq_of_le ht with hlt | rfl
  · exact rez2010Xb_of_lt hlt
  · have hp : 1 / (1 - α) ≠ 0 := one_div_ne_zero (sub_ne_zero.mpr hα.symm)
    rw [rez2010Xb_of_nonneg le_rfl, zero_add, Real.zero_rpow hp, add_zero, rez2010IC_zero]

/-- Global continuity of `rez2010Xb α` for $\alpha \in (0, 1)$. -/
theorem continuous_rez2010Xb {α : ℝ} (hα : α ∈ Ioo 0 1) : Continuous (rez2010Xb α) := by
  rw [rez2010Xb_def]
  have hp : 1 < 1 / (1 - α) := one_lt_inv_one_sub hα
  have hcont : Continuous fun t : ℝ ↦ t + 1 + t ^ (1 / (1 - α)) :=
    (continuous_id.add continuous_const).add (continuous_id.rpow_const fun _ ↦ Or.inr (by linarith))
  refine Continuous.if_le hcont (continuous_rez2010IC hα.1) continuous_const continuous_id
    fun t ht ↦ ?_
  rw [← ht, zero_add, Real.zero_rpow (by linarith), add_zero, rez2010IC_zero]

/-- Along `rez2010Xb α`, for $t \ge 0$ we have $s(t) = -1 - t^{1/(1 - \alpha)}$. -/
lemma sddDelayedArg_rez2010Xb_of_nonneg {α t : ℝ} (ht : 0 ≤ t) :
    sddDelayedArg abs (rez2010Xb α) t = -1 - t ^ (1 / (1 - α)) := by
  have hpos : 0 ≤ t + 1 + t ^ (1 / (1 - α)) := by
    linarith [Real.rpow_nonneg ht (1 / (1 - α))]
  rw [sddDelayedArg_apply, rez2010Xb_of_nonneg ht, abs_of_nonneg hpos]
  ring

/-- `rez2010Xb α` is a solution on $[-h, T]$ of Rezounenko's 2010 problem for all
$\alpha \in (0, 1)$, $h \ge 2$, and $T \in [0, 1]$. -/
theorem rez2010Xb_isSimpleSDDSolOn {α h T : ℝ} (hα : α ∈ Ioo 0 1) (hh : 2 ≤ h)
    (hT : T ∈ Icc 0 1) :
    IsSimpleSDDSolOn univ (rez2010RHS α) abs h (rez2010IC α) T (rez2010Xb α) := by
  have hp : 1 < 1 / (1 - α) := one_lt_inv_one_sub hα
  have hα1 : α ≠ 1 := hα.2.ne
  rw [isSimpleSDDSolOn_iff, isSDDSolOn_iff]
  refine ⟨fun _ ht ↦ rez2010Xb_of_nonpos hα1 ht.2, (continuous_rez2010Xb hα).continuousOn,
    mapsTo_univ _ _, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have ht1 : t ∈ Icc 0 1 := ⟨ht.1, ht.2.trans hT.2⟩
    rw [sddDelayedArg_rez2010Xb_of_nonneg ht.1, mem_Icc]
    have hpow_nonneg : 0 ≤ t ^ (1 / (1 - α)) := Real.rpow_nonneg ht.1 _
    have hpow_le : t ^ (1 / (1 - α)) ≤ 1 := (rpow_le_self_of_Icc ht1 hp.le).trans ht1.2
    exact ⟨by linarith, by linarith [ht.1, ht.2]⟩
  · have hpow_nonneg : 0 ≤ t ^ (1 / (1 - α)) := Real.rpow_nonneg ht.1 _
    rw [sddDelayedArg_rez2010Xb_of_nonneg ht.1,
      rez2010Xb_of_nonpos hα1 (by linarith),
      rez2010IC_of_le (by linarith)]
    have harg : -1 - (-1 - t ^ (1 / (1 - α))) = t ^ (1 / (1 - α)) := by ring
    rw [harg, rez2010_rpow_nested hα ht.1, rez2010RHS_apply]
    have hrhs : -t ^ (1 / (1 - α) - 1) / (α - 1) + 1 =
        1 + (1 / (1 - α)) * t ^ (1 / (1 - α) - 1) := by
      have hα1' : α - 1 ≠ 0 := sub_ne_zero.mpr hα.2.ne
      have h1 : 1 - α ≠ 0 := sub_ne_zero.mpr hα.2.ne'
      field_simp [hα1', h1]
      ring
    rw [hrhs]
    have hd : HasDerivWithinAt (fun u : ℝ ↦ u + 1 + u ^ (1 / (1 - α)))
        (1 + (1 / (1 - α)) * t ^ (1 / (1 - α) - 1)) (Ici t) t := by
      have hpow := Real.hasDerivAt_rpow_const (x := t) (p := 1 / (1 - α)) (Or.inr hp.le)
      exact (((hasDerivAt_id' t).add_const (1 : ℝ)).add hpow).hasDerivWithinAt
    exact hd.congr (fun u hu ↦ rez2010Xb_of_nonneg (ht.1.trans hu)) (rez2010Xb_of_nonneg ht.1)

/-- `rez2010Xb α` is a blue solution on $[0, 1]$: its delayed argument is strictly decreasing on
$[0, 1]$. -/
theorem rez2010Xb_isBlueDelayOn {α : ℝ} (hα : α ∈ Ioo 0 1) :
    IsBlueDelayOn abs (rez2010Xb α) (Icc 0 1) := by
  rw [isBlueDelayOn_iff]
  intro t₁ ht₁ t₂ ht₂ hlt
  rw [sddDelayedArg_rez2010Xb_of_nonneg ht₁.1, sddDelayedArg_rez2010Xb_of_nonneg ht₂.1]
  have hp_pos : 0 < 1 / (1 - α) := div_pos one_pos (sub_pos.mpr hα.2)
  exact sub_lt_sub_left (Real.rpow_lt_rpow ht₁.1 hlt hp_pos) (-1)

/-- At $t = 1$, the red solution `rez2010Xr α` evaluates to $2$. -/
lemma rez2010Xr_apply_one (α : ℝ) : rez2010Xr α 1 = 2 := by
  rw [rez2010Xr_of_nonneg zero_le_one]
  norm_num

/-- At $t = 1$, the yellow solution `rez2010Xy α` evaluates to $1$. -/
lemma rez2010Xy_apply_one (α : ℝ) : rez2010Xy α 1 = 1 := by
  rw [rez2010Xy_of_nonneg zero_le_one, Real.one_rpow]
  norm_num

/-- At $t = 1$, the blue solution `rez2010Xb α` evaluates to $3$. -/
lemma rez2010Xb_apply_one (α : ℝ) : rez2010Xb α 1 = 3 := by
  rw [rez2010Xb_of_nonneg zero_le_one, Real.one_rpow]
  norm_num

/-- For every $t > 0$, `rez2010Xy α t < rez2010Xr α t`. -/
lemma rez2010Xy_lt_rez2010Xr {α t : ℝ} (ht : 0 < t) : rez2010Xy α t < rez2010Xr α t := by
  rw [rez2010Xy_of_nonneg ht.le, rez2010Xr_of_nonneg ht.le]
  linarith [Real.rpow_pos_of_pos ht (1 / (1 - α))]

/-- For every $t > 0$, `rez2010Xr α t < rez2010Xb α t`. -/
lemma rez2010Xr_lt_rez2010Xb {α t : ℝ} (ht : 0 < t) : rez2010Xr α t < rez2010Xb α t := by
  rw [rez2010Xr_of_nonneg ht.le, rez2010Xb_of_nonneg ht.le]
  linarith [Real.rpow_pos_of_pos ht (1 / (1 - α))]

/-- Three-solution non-uniqueness for Rezounenko's 2010 example: for every $\alpha \in (0, 1)$
and $h \ge 2$, the red, yellow, and blue solutions all solve the Cauchy problem on $[-h, 1]$,
have values $2, 1, 3$ at $t = 1$, and are pairwise distinct on $[0, 1]$ as well as on $(0, T]$ for
every $T \in (0, 1]$. -/
theorem rez2010_three_solutions {α h : ℝ} (hα : α ∈ Ioo 0 1) (hh : 2 ≤ h) :
    ∃ x₁ x₂ x₃ : ℝ → ℝ,
      IsSimpleSDDSolOn univ (rez2010RHS α) abs h (rez2010IC α) 1 x₁ ∧
      IsSimpleSDDSolOn univ (rez2010RHS α) abs h (rez2010IC α) 1 x₂ ∧
      IsSimpleSDDSolOn univ (rez2010RHS α) abs h (rez2010IC α) 1 x₃ ∧
      IsRedDelayOn abs x₁ (Icc 0 1) ∧
      IsYellowDelayOn abs x₂ (Icc 0 1) ∧
      IsBlueDelayOn abs x₃ (Icc 0 1) ∧
      x₁ 1 = 2 ∧ x₂ 1 = 1 ∧ x₃ 1 = 3 ∧
      ¬ EqOn x₁ x₂ (Icc 0 1) ∧ ¬ EqOn x₁ x₃ (Icc 0 1) ∧ ¬ EqOn x₂ x₃ (Icc 0 1) ∧
      ∀ T ∈ Ioc 0 1, ¬ EqOn x₁ x₂ (Ioc 0 T) ∧ ¬ EqOn x₁ x₃ (Ioc 0 T) ∧
        ¬ EqOn x₂ x₃ (Ioc 0 T) := by
  have h01 : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  refine ⟨rez2010Xr α, rez2010Xy α, rez2010Xb α,
    rez2010Xr_isSimpleSDDSolOn hα hh 1,
    rez2010Xy_isSimpleSDDSolOn hα hh h01,
    rez2010Xb_isSimpleSDDSolOn hα hh h01,
    (rez2010Xr_isRedDelayOn α).mono Icc_subset_Ici_self,
    rez2010Xy_isYellowDelayOn hα,
    rez2010Xb_isBlueDelayOn hα,
    rez2010Xr_apply_one α, rez2010Xy_apply_one α, rez2010Xb_apply_one α,
    ?_, ?_, ?_, ?_⟩
  · intro heq
    exact (rez2010Xy_lt_rez2010Xr one_pos).ne' (heq h01)
  · intro heq
    exact (rez2010Xr_lt_rez2010Xb one_pos).ne (heq h01)
  · intro heq
    exact (rez2010Xy_lt_rez2010Xr one_pos |>.trans (rez2010Xr_lt_rez2010Xb one_pos)).ne (heq h01)
  · intro T hT
    have h12 : rez2010Xy α T < rez2010Xr α T := rez2010Xy_lt_rez2010Xr hT.1
    have h23 : rez2010Xr α T < rez2010Xb α T := rez2010Xr_lt_rez2010Xb hT.1
    refine ⟨fun heq ↦ h12.ne' (heq ⟨hT.1, le_rfl⟩),
      fun heq ↦ h23.ne (heq ⟨hT.1, le_rfl⟩),
      fun heq ↦ (h12.trans h23).ne (heq ⟨hT.1, le_rfl⟩)⟩

end Rezounenko2010Example

end Papers.arxiv_2604_10265
