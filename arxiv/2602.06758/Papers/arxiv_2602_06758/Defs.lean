module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rong-Sheng Hu, Ze-Chun Hu, Zhen Huang,
   Mu-Xuan Li, "The infimum values of three probability functions for the Laplace distribution
   and the student's $t$ distribution", arXiv:2602.06758v1, https://arxiv.org/abs/2602.06758v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Probability.Distributions.Laplace.Basic
public import TauCeti.Probability.Distributions.StudentT.Basic

import TauCeti.Probability.Distributions.StudentT.Moments

/-!
# Definitions for Probability Infimum Functions on Laplace and Student's $t$ Laws

Definitions and basic parameter reductions for the three probability infimum functions $C(y)$,
$T(y)$, and $H(y)$, their specializations to the Laplace and Student's $t$ distribution families,
and the auxiliary constants and functions used in the asymptotic and monotonicity analysis of
Student's $t$ distribution (`arXiv:2602.06758v1`).

## Main declarations

- `Papers.arxiv_2602_06758.probC`, `Papers.arxiv_2602_06758.probT`,
  `Papers.arxiv_2602_06758.probH`: general infimum probability functions for an indexed family of
  probability laws on `ℝ`, with `HasLaw` transfer lemmas.
- `Papers.arxiv_2602_06758.laplaceC`, `Papers.arxiv_2602_06758.laplaceT`,
  `Papers.arxiv_2602_06758.laplaceH`: specialization to `TauCeti.Probability.laplaceMeasure`, with
  closed-form mean/variance simplification lemmas.
- `Papers.arxiv_2602_06758.studentTC`, `Papers.arxiv_2602_06758.studentTT`,
  `Papers.arxiv_2602_06758.studentTH`: specialization to `TauCeti.Probability.studentTMeasure` for
  integer degrees of freedom `v ≥ 3`, with closed-form mean/variance simplification lemmas.
- `Papers.arxiv_2602_06758.cZero`, `Papers.arxiv_2602_06758.vZeroConst`,
  `Papers.arxiv_2602_06758.cOne`, `Papers.arxiv_2602_06758.cTwo`,
  `Papers.arxiv_2602_06758.cThree`, `Papers.arxiv_2602_06758.vOne`,
  `Papers.arxiv_2602_06758.vTwo`, `Papers.arxiv_2602_06758.vThree`,
  `Papers.arxiv_2602_06758.vZero`, `Papers.arxiv_2602_06758.vBarSqrtThree`: threshold
  constants and functions for Student's $t$ monotonicity cutoff.
- `Papers.arxiv_2602_06758.studentTJ`, `Papers.arxiv_2602_06758.studentTU`,
  `Papers.arxiv_2602_06758.studentTL`, `Papers.arxiv_2602_06758.studentTKer`,
  `Papers.arxiv_2602_06758.studentTG`, `Papers.arxiv_2602_06758.termE0`,
  `Papers.arxiv_2602_06758.termE1`, `Papers.arxiv_2602_06758.remainderR0`,
  `Papers.arxiv_2602_06758.remainderR1`, `Papers.arxiv_2602_06758.remainderR2`,
  `Papers.arxiv_2602_06758.termA1`, `Papers.arxiv_2602_06758.termA2`,
  `Papers.arxiv_2602_06758.remainderR3`, `Papers.arxiv_2602_06758.remainderR4`,
  `Papers.arxiv_2602_06758.remainderR4Unscaled`, `Papers.arxiv_2602_06758.remainderRG`:
  comparison kernel and remainder terms.

## Source correspondence

- Section 1 (`Hu-Hu-Huang-Li-2026-2-6.tex:81-175`): `probC`, `probT`, `probH`, `laplaceC`,
  `laplaceT`, `laplaceH`, `studentTC`, `studentTT`, `studentTH`, `(1.1)`, and `\bar{v}_0(\sqrt{3})`.
- Section 3 (`Hu-Hu-Huang-Li-2026-2-6.tex:360-542`): `studentTJ`, `studentTU`, `studentTL`,
  `studentTKer`, `studentTG`, `phi1`, `phi2`, `termE0`, `termE1`, `remainderR0`, `remainderR1`,
  `remainderR2`, `termA1`, `termA2`, `remainderR3`, `remainderR4`, `remainderRG`.

## Formalization notes

- In Lemma 3.4 (`Hu-Hu-Huang-Li-2026-2-6.tex:539`), the printed expression for `R_4(v)` omits the
  leading factor `v` that appears in the proof (`Hu-Hu-Huang-Li-2026-2-6.tex:816`) and is required
  for `G(v, y) = 1 + (3 - a)/(2v) + R_G(v)`. `remainderR4` defines the scaled integral with `v`,
  while `remainderR4Unscaled` preserves the literal unscaled integral for the counterexample check.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set TauCeti.Probability

namespace Papers.arxiv_2602_06758

/-! ### General Three Probability Infimum Functions -/

/-- Infimum probability $C(y) = \inf_\alpha P(X_\alpha \le y E[X_\alpha])$ for an indexed family
of laws on `ℝ`. -/
def probC {ι : Type*} (law : ι → Measure ℝ) (y : ℝ) : ℝ :=
  ⨅ α : ι, (law α).real (Iic (y * ∫ x, x ∂law α))

/-- Unfolding formula for `probC`. -/
theorem probC_def {ι : Type*} (law : ι → Measure ℝ) (y : ℝ) :
    probC law y = ⨅ α : ι, (law α).real (Iic (y * ∫ x, x ∂law α)) := by rfl

/-- Infimum probability
$T(y) = \inf_\alpha P(|X_\alpha - E[X_\alpha]| \le y \sqrt{\mathrm{Var}(X_\alpha)})$
for an indexed family of laws on `ℝ`. -/
def probT {ι : Type*} (law : ι → Measure ℝ) (y : ℝ) : ℝ :=
  ⨅ α : ι, (law α).real {x | |x - ∫ t, t ∂law α| ≤ y * √(variance id (law α))}

/-- Unfolding formula for `probT`. -/
theorem probT_def {ι : Type*} (law : ι → Measure ℝ) (y : ℝ) :
    probT law y =
      ⨅ α : ι, (law α).real {x | |x - ∫ t, t ∂law α| ≤ y * √(variance id (law α))} := by rfl

/-- Infimum probability
$H(y) = \inf_\alpha P(|X_\alpha - E[X_\alpha]| \ge y \sqrt{\mathrm{Var}(X_\alpha)})$
for an indexed family of laws on `ℝ`. -/
def probH {ι : Type*} (law : ι → Measure ℝ) (y : ℝ) : ℝ :=
  ⨅ α : ι, (law α).real {x | y * √(variance id (law α)) ≤ |x - ∫ t, t ∂law α|}

/-- Unfolding formula for `probH`. -/
theorem probH_def {ι : Type*} (law : ι → Measure ℝ) (y : ℝ) :
    probH law y =
      ⨅ α : ι, (law α).real {x | y * √(variance id (law α)) ≤ |x - ∫ t, t ∂law α|} := by rfl

section HasLawBridges

variable {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ι → Ω → ℝ} {law : ι → Measure ℝ}

/-- Transfer of `probC` from random variables `X α` on `(Ω, P)` to their laws `law α`. -/
theorem probC_eq_of_hasLaw (hX : ∀ α, HasLaw (X α) (law α) P) (y : ℝ) :
    (⨅ α : ι, P.real {ω | X α ω ≤ y * ∫ ω', X α ω' ∂P}) = probC law y := by
  rw [probC_def]
  congr 1 with α
  rw [(hX α).integral_eq]
  exact (hX α).measureReal_eq measurableSet_Iic

/-- Transfer of `probT` from random variables `X α` on `(Ω, P)` to their laws `law α`. -/
theorem probT_eq_of_hasLaw (hX : ∀ α, HasLaw (X α) (law α) P) (y : ℝ) :
    (⨅ α : ι, P.real {ω | |X α ω - ∫ ω', X α ω' ∂P| ≤ y * √(variance (X α) P)}) =
      probT law y := by
  rw [probT_def]
  congr 1 with α
  rw [(hX α).integral_eq, (hX α).variance_eq]
  have hs : MeasurableSet {x : ℝ | |x - ∫ t, t ∂law α| ≤ y * √(variance id (law α))} :=
    measurableSet_le ((continuous_id.sub continuous_const).abs.measurable) measurable_const
  exact (hX α).measureReal_eq hs

/-- Transfer of `probH` from random variables `X α` on `(Ω, P)` to their laws `law α`. -/
theorem probH_eq_of_hasLaw (hX : ∀ α, HasLaw (X α) (law α) P) (y : ℝ) :
    (⨅ α : ι, P.real {ω | y * √(variance (X α) P) ≤ |X α ω - ∫ ω', X α ω' ∂P|}) =
      probH law y := by
  rw [probH_def]
  congr 1 with α
  rw [(hX α).integral_eq, (hX α).variance_eq]
  have hs : MeasurableSet {x : ℝ | y * √(variance id (law α)) ≤ |x - ∫ t, t ∂law α|} :=
    measurableSet_le measurable_const ((continuous_id.sub continuous_const).abs.measurable)
  exact (hX α).measureReal_eq hs

end HasLawBridges

/-! ### Laplace Distribution Probability Infimum Functions -/

/-- Infimum function $C(y)$ for the Laplace distribution family
$\{X_{\mu, b}\}_{\mu \in \mathbb{R}, b > 0}$. -/
def laplaceC (y : ℝ) : ℝ :=
  probC (fun p : ℝ × {b : ℝ // 0 < b} ↦ laplaceMeasure p.1 p.2) y

/-- Unfolding formula for `laplaceC`. -/
theorem laplaceC_def (y : ℝ) :
    laplaceC y = probC (fun p : ℝ × {b : ℝ // 0 < b} ↦ laplaceMeasure p.1 p.2) y := by rfl

/-- Explicit location/scale formula for `laplaceC`:
`⨅ p, (laplaceMeasure μ b).real (Iic (y * μ))`. -/
theorem laplaceC_eq (y : ℝ) :
    laplaceC y = ⨅ p : ℝ × {b : ℝ // 0 < b}, (laplaceMeasure p.1 p.2).real (Iic (y * p.1)) := by
  rw [laplaceC_def, probC_def]
  congr 1 with p
  rw [integral_id_laplaceMeasure p.2.prop p.1]

/-- Infimum function $T(y)$ for the Laplace distribution family. -/
def laplaceT (y : ℝ) : ℝ :=
  probT (fun p : ℝ × {b : ℝ // 0 < b} ↦ laplaceMeasure p.1 p.2) y

/-- Unfolding formula for `laplaceT`. -/
theorem laplaceT_def (y : ℝ) :
    laplaceT y = probT (fun p : ℝ × {b : ℝ // 0 < b} ↦ laplaceMeasure p.1 p.2) y := by rfl

/-- Explicit location/scale formula for `laplaceT`:
`⨅ p, (laplaceMeasure μ b).real {x | |x - μ| ≤ √2 * b * y}`. -/
theorem laplaceT_eq (y : ℝ) :
    laplaceT y =
      ⨅ p : ℝ × {b : ℝ // 0 < b},
        (laplaceMeasure p.1 p.2).real {x | |x - p.1| ≤ √2 * p.2 * y} := by
  rw [laplaceT_def, probT_def]
  congr 1 with p
  have hsqrt : √(variance id (laplaceMeasure p.1 p.2)) = √2 * p.2 := by
    rw [variance_id_laplaceMeasure p.2.prop p.1, Real.sqrt_mul zero_le_two,
      Real.sqrt_sq p.2.prop.le]
  simp_rw [integral_id_laplaceMeasure p.2.prop p.1, hsqrt,
    show y * (√2 * p.2) = √2 * p.2 * y by ring]

/-- Infimum function $H(y)$ for the Laplace distribution family. -/
def laplaceH (y : ℝ) : ℝ :=
  probH (fun p : ℝ × {b : ℝ // 0 < b} ↦ laplaceMeasure p.1 p.2) y

/-- Unfolding formula for `laplaceH`. -/
theorem laplaceH_def (y : ℝ) :
    laplaceH y = probH (fun p : ℝ × {b : ℝ // 0 < b} ↦ laplaceMeasure p.1 p.2) y := by rfl

/-- Explicit location/scale formula for `laplaceH`:
`⨅ p, (laplaceMeasure μ b).real {x | √2 * b * y ≤ |x - μ|}`. -/
theorem laplaceH_eq (y : ℝ) :
    laplaceH y =
      ⨅ p : ℝ × {b : ℝ // 0 < b},
        (laplaceMeasure p.1 p.2).real {x | √2 * p.2 * y ≤ |x - p.1|} := by
  rw [laplaceH_def, probH_def]
  congr 1 with p
  have hsqrt : √(variance id (laplaceMeasure p.1 p.2)) = √2 * p.2 := by
    rw [variance_id_laplaceMeasure p.2.prop p.1, Real.sqrt_mul zero_le_two,
      Real.sqrt_sq p.2.prop.le]
  simp_rw [integral_id_laplaceMeasure p.2.prop p.1, hsqrt,
    show y * (√2 * p.2) = √2 * p.2 * y by ring]

/-! ### Student's t Distribution Probability Infimum Functions -/

/-- Infimum function $C(y)$ for the Student's $t$ distribution family
$\{X_v\}_{v \in \mathbb{N}, v \ge 3}$. -/
def studentTC (y : ℝ) : ℝ :=
  probC (fun v : {v : ℕ // 3 ≤ v} ↦ studentTMeasure (v : ℝ)) y

/-- Unfolding formula for `studentTC`. -/
theorem studentTC_def (y : ℝ) :
    studentTC y = probC (fun v : {v : ℕ // 3 ≤ v} ↦ studentTMeasure (v : ℝ)) y := by rfl

/-- Explicit degrees-of-freedom formula for `studentTC`:
`⨅ v : {v : ℕ // 3 ≤ v}, (studentTMeasure v).real (Iic 0)`. -/
theorem studentTC_eq (y : ℝ) :
    studentTC y = ⨅ v : {v : ℕ // 3 ≤ v}, (studentTMeasure v).real (Iic 0) := by
  rw [studentTC_def, probC_def]
  congr 1 with v
  rw [integral_id_studentTMeasure, mul_zero]

/-- Infimum function $T(y)$ for the Student's $t$ distribution family. -/
def studentTT (y : ℝ) : ℝ :=
  probT (fun v : {v : ℕ // 3 ≤ v} ↦ studentTMeasure (v : ℝ)) y

/-- Unfolding formula for `studentTT`. -/
theorem studentTT_def (y : ℝ) :
    studentTT y = probT (fun v : {v : ℕ // 3 ≤ v} ↦ studentTMeasure (v : ℝ)) y := by rfl

/-- Explicit degrees-of-freedom formula for `studentTT`:
`⨅ v : {v : ℕ // 3 ≤ v}, (studentTMeasure v).real {x | |x| ≤ y * √(v / (v - 2))}`. -/
theorem studentTT_eq (y : ℝ) :
    studentTT y =
      ⨅ v : {v : ℕ // 3 ≤ v},
        (studentTMeasure v).real {x | |x| ≤ y * √((v : ℝ) / ((v : ℝ) - 2))} := by
  rw [studentTT_def, probT_def]
  congr 1 with v
  have hv : (2 : ℝ) < (v : ℝ) := by
    have : (3 : ℝ) ≤ (v : ℝ) := by exact_mod_cast v.prop
    linarith
  simp_rw [integral_id_studentTMeasure, sub_zero, variance_id_studentTMeasure hv]

/-- Infimum function $H(y)$ for the Student's $t$ distribution family. -/
def studentTH (y : ℝ) : ℝ :=
  probH (fun v : {v : ℕ // 3 ≤ v} ↦ studentTMeasure (v : ℝ)) y

/-- Unfolding formula for `studentTH`. -/
theorem studentTH_def (y : ℝ) :
    studentTH y = probH (fun v : {v : ℕ // 3 ≤ v} ↦ studentTMeasure (v : ℝ)) y := by rfl

/-- Explicit degrees-of-freedom formula for `studentTH`:
`⨅ v : {v : ℕ // 3 ≤ v}, (studentTMeasure v).real {x | y * √(v / (v - 2)) ≤ |x|}`. -/
theorem studentTH_eq (y : ℝ) :
    studentTH y =
      ⨅ v : {v : ℕ // 3 ≤ v},
        (studentTMeasure v).real {x | y * √((v : ℝ) / ((v : ℝ) - 2)) ≤ |x|} := by
  rw [studentTH_def, probH_def]
  congr 1 with v
  have hv : (2 : ℝ) < (v : ℝ) := by
    have : (3 : ℝ) ≤ (v : ℝ) := by exact_mod_cast v.prop
    linarith
  simp_rw [integral_id_studentTMeasure, sub_zero, variance_id_studentTMeasure hv]

/-! ### Cutoff Constants (1.1) and Section 3 Auxiliary Functions -/

/-- Constant $C_0 = 3$ in Lemma 3.1. -/
def cZero : ℝ := 3

/-- Unfolding formula for `cZero`. -/
theorem cZero_def : cZero = 3 := by rfl

/-- Constant $V_0 = 100$ in Lemma 3.1. -/
def vZeroConst : ℝ := 100

/-- Unfolding formula for `vZeroConst`. -/
theorem vZeroConst_def : vZeroConst = 100 := by rfl

/-- Constant $C_1(y) = 2 y^6 + \frac{3}{4} y^4$. -/
def cOne (y : ℝ) : ℝ := 2 * y ^ 6 + 3 / 4 * y ^ 4

/-- Unfolding formula for `cOne`. -/
theorem cOne_def (y : ℝ) : cOne y = 2 * y ^ 6 + 3 / 4 * y ^ 4 := by rfl

/-- Constant $C_2(y) = \frac{9}{4} C_1 + \frac{25}{32} y^8 +
\frac{3}{2}(C_1^{2/3} y^{8/3} + C_1^{1/3} y^{16/3})$. -/
def cTwo (y : ℝ) : ℝ :=
  9 / 4 * cOne y + 25 / 32 * y ^ 8 +
    3 / 2 * ((cOne y) ^ ((2 : ℝ) / 3) * y ^ ((8 : ℝ) / 3) +
      (cOne y) ^ ((1 : ℝ) / 3) * y ^ ((16 : ℝ) / 3))

/-- Unfolding formula for `cTwo`. -/
theorem cTwo_def (y : ℝ) :
    cTwo y = 9 / 4 * cOne y + 25 / 32 * y ^ 8 +
      3 / 2 * ((cOne y) ^ ((2 : ℝ) / 3) * y ^ ((8 : ℝ) / 3) +
        (cOne y) ^ ((1 : ℝ) / 3) * y ^ ((16 : ℝ) / 3)) := by rfl

/-- Constant $C_3(y) = \frac{13}{3} y^4 + 18 y^2 + 2 C_2 + 11$. -/
def cThree (y : ℝ) : ℝ := 13 / 3 * y ^ 4 + 18 * y ^ 2 + 2 * cTwo y + 11

/-- Unfolding formula for `cThree`. -/
theorem cThree_def (y : ℝ) : cThree y = 13 / 3 * y ^ 4 + 18 * y ^ 2 + 2 * cTwo y + 11 := by rfl

/-- Threshold $V_1(y) = \max\{100, 8 y^2\}$. -/
def vOne (y : ℝ) : ℝ := max 100 (8 * y ^ 2)

/-- Unfolding formula for `vOne`. -/
theorem vOne_def (y : ℝ) : vOne y = max 100 (8 * y ^ 2) := by rfl

/-- Threshold $V_2(y) = \max\{V_1, \frac{3}{2} y^4, \sqrt{2 C_1}\}$. -/
def vTwo (y : ℝ) : ℝ := max (vOne y) (max (3 * y ^ 4 / 2) (√(2 * cOne y)))

/-- Unfolding formula for `vTwo`. -/
theorem vTwo_def (y : ℝ) :
    vTwo y = max (vOne y) (max (3 * y ^ 4 / 2) (√(2 * cOne y))) := by rfl

/-- Threshold $V_3(y) = \max\{V_2, 2 + \frac{2y^2}{1+2y}, 2 + \frac{2y^4}{1+2y^2}\}$. -/
def vThree (y : ℝ) : ℝ :=
  max (vTwo y) (max (2 + 2 * y ^ 2 / (1 + 2 * y)) (2 + 2 * y ^ 4 / (1 + 2 * y ^ 2)))

/-- Unfolding formula for `vThree`. -/
theorem vThree_def (y : ℝ) :
    vThree y =
      max (vTwo y) (max (2 + 2 * y ^ 2 / (1 + 2 * y)) (2 + 2 * y ^ 4 / (1 + 2 * y ^ 2))) := by rfl

/-- Cutoff $v_0(y) = \max\{V_3(y), \frac{2 C_3(y)}{|y^2 - 3|} + 1\}$. -/
def vZero (y : ℝ) : ℝ := max (vThree y) (2 * cThree y / |y ^ 2 - 3| + 1)

/-- Unfolding formula for `vZero`. -/
theorem vZero_def (y : ℝ) : vZero y = max (vThree y) (2 * cThree y / |y ^ 2 - 3| + 1) := by rfl

/-- Cutoff $\bar{v}_0(\sqrt{3}) = 1318.4$ for the critical parameter $y = \sqrt{3}$. -/
def vBarSqrtThree : ℝ := 13184 / 10

/-- Unfolding formula for `vBarSqrtThree`. -/
theorem vBarSqrtThree_def : vBarSqrtThree = 13184 / 10 := by rfl

/-- Function $J_v(y) = 2 F_v\left(y \sqrt{\frac{v}{v-2}}\right) - 1$. -/
def studentTJ (v y : ℝ) : ℝ := 2 * cdf (studentTMeasure v) (y * √(v / (v - 2))) - 1

/-- Unfolding formula for `studentTJ`. -/
theorem studentTJ_def (v y : ℝ) :
    studentTJ v y = 2 * cdf (studentTMeasure v) (y * √(v / (v - 2))) - 1 := by rfl

/-- Auxiliary function $u(v) = \sqrt{\frac{v}{v-2}}$. -/
def studentTU (v : ℝ) : ℝ := √(v / (v - 2))

/-- Unfolding formula for `studentTU`. -/
theorem studentTU_def (v : ℝ) : studentTU v = √(v / (v - 2)) := by rfl

/-- Auxiliary length $L(v) = u(v) - 1$. -/
def studentTL (v : ℝ) : ℝ := studentTU v - 1

/-- Unfolding formula for `studentTL`. -/
theorem studentTL_def (v : ℝ) : studentTL v = studentTU v - 1 := by rfl

/-- Comparison integrand
$f(v, x) = \left(\frac{v + a}{v + a x^2}\right)^{(v + 1)/2}$ with `a = y^2`. -/
def studentTKer (a v x : ℝ) : ℝ := ((v + a) / (v + a * x ^ 2)) ^ ((v + 1) / 2)

/-- Unfolding formula for `studentTKer`. -/
theorem studentTKer_def (a v x : ℝ) :
    studentTKer a v x = ((v + a) / (v + a * x ^ 2)) ^ ((v + 1) / 2) := by rfl

/-- Comparison integral
$G(v, y) = v \int_1^{u(v)} \left(\frac{v+y^2}{v+y^2 x^2}\right)^{(v+1)/2} dx$. -/
def studentTG (v y : ℝ) : ℝ := v * ∫ x in (1 : ℝ)..(studentTU v), studentTKer (y ^ 2) v x

/-- Unfolding formula for `studentTG`. -/
theorem studentTG_def (v y : ℝ) :
    studentTG v y = v * ∫ x in (1 : ℝ)..(studentTU v), studentTKer (y ^ 2) v x := by rfl

/-- Auxiliary function $\phi_1(t) = (1 - 2t)^{-1/2}$. -/
def phi1 (t : ℝ) : ℝ := (1 - 2 * t) ^ (-(1 / 2 : ℝ))

/-- Unfolding formula for `phi1`. -/
theorem phi1_def (t : ℝ) : phi1 t = (1 - 2 * t) ^ (-(1 / 2 : ℝ)) := by rfl

/-- Auxiliary function $\phi_2(t) = \ln(1 + t)$. -/
def phi2 (t : ℝ) : ℝ := Real.log (1 + t)

/-- Unfolding formula for `phi2`. -/
theorem phi2_def (t : ℝ) : phi2 t = Real.log (1 + t) := by rfl

/-- Leading exponent term $E_0(x) = \frac{a}{2}(1 - x^2)$. -/
def termE0 (a x : ℝ) : ℝ := a / 2 * (1 - x ^ 2)

/-- Unfolding formula for `termE0`. -/
theorem termE0_def (a x : ℝ) : termE0 a x = a / 2 * (1 - x ^ 2) := by rfl

/-- Subleading exponent term $E_1(x) = \frac{a^2}{4}(x^4 - 1) - \frac{a}{2}(x^2 - 1)$. -/
def termE1 (a x : ℝ) : ℝ := a ^ 2 / 4 * (x ^ 4 - 1) - a / 2 * (x ^ 2 - 1)

/-- Unfolding formula for `termE1`. -/
theorem termE1_def (a x : ℝ) : termE1 a x = a ^ 2 / 4 * (x ^ 4 - 1) - a / 2 * (x ^ 2 - 1) := by
  rfl

/-- Remainder $R_0(v) = L(v) - \frac{1}{v} - \frac{3}{2 v^2}$. -/
def remainderR0 (v : ℝ) : ℝ := studentTL v - (1 / v + 3 / (2 * v ^ 2))

/-- Unfolding formula for `remainderR0`. -/
theorem remainderR0_def (v : ℝ) :
    remainderR0 v = studentTL v - (1 / v + 3 / (2 * v ^ 2)) := by rfl

/-- Remainder $R_1(v, x)$ in the expansion of $\ln f(v, x)$. -/
def remainderR1 (a v x : ℝ) : ℝ :=
  v ^ 2 * (Real.log (studentTKer a v x) - termE0 a x - termE1 a x / v)

/-- Unfolding formula for `remainderR1`. -/
theorem remainderR1_def (a v x : ℝ) :
    remainderR1 a v x = v ^ 2 * (Real.log (studentTKer a v x) - termE0 a x - termE1 a x / v) := by
  rfl

/-- Remainder $R_2(v, x)$ in the expansion of $f(v, x)$. -/
def remainderR2 (a v x : ℝ) : ℝ :=
  v ^ 2 * (Real.exp (termE1 a x / v + remainderR1 a v x / v ^ 2) - 1 - termE1 a x / v)

/-- Unfolding formula for `remainderR2`. -/
theorem remainderR2_def (a v x : ℝ) :
    remainderR2 a v x =
      v ^ 2 * (Real.exp (termE1 a x / v + remainderR1 a v x / v ^ 2) - 1 - termE1 a x / v) := by
  rfl

/-- Integral term $A_1 = v \int_0^{L(v)} e^{E_0(1+m)} \frac{E_1(1+m)}{v}\,dm$. -/
def termA1 (a v : ℝ) : ℝ :=
  v * ∫ m in (0 : ℝ)..(studentTL v), Real.exp (termE0 a (1 + m)) * (termE1 a (1 + m) / v)

/-- Unfolding formula for `termA1`. -/
theorem termA1_def (a v : ℝ) :
    termA1 a v =
      v * ∫ m in (0 : ℝ)..(studentTL v), Real.exp (termE0 a (1 + m)) * (termE1 a (1 + m) / v) := by
  rfl

/-- Integral term $A_2 = v \int_0^{L(v)} e^{E_0(1+m)} \frac{R_2(v, 1+m)}{v^2}\,dm$. -/
def termA2 (a v : ℝ) : ℝ :=
  v * ∫ m in (0 : ℝ)..(studentTL v), Real.exp (termE0 a (1 + m)) * (remainderR2 a v (1 + m) / v ^ 2)

/-- Unfolding formula for `termA2`. -/
theorem termA2_def (a v : ℝ) :
    termA2 a v =
      v * ∫ m in (0 : ℝ)..(studentTL v),
        Real.exp (termE0 a (1 + m)) * (remainderR2 a v (1 + m) / v ^ 2) := by rfl

/-- Remainder $R_3(v)$ from expanding $v(L(v) - \frac{a}{2} L(v)^2)$. -/
def remainderR3 (a v : ℝ) : ℝ :=
  v * remainderR0 v -
    (9 * a / (8 * v ^ 3) + a * v * remainderR0 v ^ 2 / 2 + 3 * a / (2 * v ^ 2) +
      a * remainderR0 v + 3 * a * remainderR0 v / (2 * v))

/-- Unfolding formula for `remainderR3`. -/
theorem remainderR3_def (a v : ℝ) :
    remainderR3 a v =
      v * remainderR0 v -
        (9 * a / (8 * v ^ 3) + a * v * remainderR0 v ^ 2 / 2 + 3 * a / (2 * v ^ 2) +
          a * remainderR0 v + 3 * a * remainderR0 v / (2 * v)) := by rfl

/-- Repaired remainder $R_4(v)$ with the leading scaling factor `v` matching line 816 of the
source. -/
def remainderR4 (a v : ℝ) : ℝ :=
  v * ∫ m in (0 : ℝ)..(studentTL v), (Real.exp (-a * m) * Real.exp (-a * m ^ 2 / 2) - (1 - a * m))

/-- Unfolding formula for `remainderR4`. -/
theorem remainderR4_def (a v : ℝ) :
    remainderR4 a v =
      v * ∫ m in (0 : ℝ)..(studentTL v),
        (Real.exp (-a * m) * Real.exp (-a * m ^ 2 / 2) - (1 - a * m)) := by rfl

/-- Literal unscaled integral from the printed definition of `R_4(v)`
(`Hu-Hu-Huang-Li-2026-2-6.tex:539`), omitting the leading factor `v`. -/
def remainderR4Unscaled (a v : ℝ) : ℝ :=
  ∫ m in (0 : ℝ)..(studentTL v), (Real.exp (-a * m) * Real.exp (-a * m ^ 2 / 2) - (1 - a * m))

/-- Unfolding formula for `remainderR4Unscaled`. -/
theorem remainderR4Unscaled_def (a v : ℝ) :
    remainderR4Unscaled a v =
      ∫ m in (0 : ℝ)..(studentTL v),
        (Real.exp (-a * m) * Real.exp (-a * m ^ 2 / 2) - (1 - a * m)) := by rfl

/-- Total remainder $R_G(v) = A_1 + A_2 + R_3(v) + R_4(v)$ in Lemma 3.4. -/
def remainderRG (y v : ℝ) : ℝ :=
  termA1 (y ^ 2) v + termA2 (y ^ 2) v + remainderR3 (y ^ 2) v + remainderR4 (y ^ 2) v

/-- Unfolding formula for `remainderRG`. -/
theorem remainderRG_def (y v : ℝ) :
    remainderRG y v =
      termA1 (y ^ 2) v + termA2 (y ^ 2) v + remainderR3 (y ^ 2) v + remainderR4 (y ^ 2) v := by
  rfl

end Papers.arxiv_2602_06758
