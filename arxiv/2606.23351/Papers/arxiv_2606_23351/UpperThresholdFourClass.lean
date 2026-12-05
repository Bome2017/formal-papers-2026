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

public import Papers.arxiv_2606_23351.Preliminary

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Four-Class Threshold Optimization and Mixed-Face Lagrange Certificate

Formalization of the four-class optimization $F_+(p, q, h, z) \le s(\beta)$ and mixed-face
Lagrange reduction $R(h, \eta, z) \le s(\beta)$ (`\eqref{eq:Fplus}`--`\eqref{eq:mixed-certificate}`)
in Section 3.3 of `arXiv:2606.23351` (*Fixed-density profiles for the semi-induced 4-vertex star*
by Jinghua Deng and Jianfeng Hou) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2606_23351.upperFourClassF`, `upperMixedR`, `upperMixedP`: four-class
  threshold functional $F_+(p, q, h, z)$, mixed-face functional $R(h, \eta, z)$, and polynomial
  certificate $P(\mu, z, x)$.
* `Papers.arxiv_2606_23351.splitObj_sub_upperMixedR_mul_sq`, `upperMixedP_certificate`: exact
  algebraic difference and Lagrange certificate identities (`\eqref{eq:mixed-diff}`,
  `\eqref{eq:mixed-certificate}`).
* `Papers.arxiv_2606_23351.upperMixedR_le_splitProfile`, `upperFourClassF_le_splitProfile`:
  sharp bounds $R(h, \eta, z) \le s(\beta)$ and $F_+(p, q, h, z) \le s(\beta)$ on the feasible
  threshold regimes.

## Source correspondence

* `main.tex`:
  * Section 3.3 (`\label{subsec:prove-lemma3.3}`, lines 1338--1520):
    * Four-class fiber reduction and mixed-face Lagrange certificate (`\eqref{eq:Fplus}`,
      `\eqref{eq:Fplus-beta}`, `\eqref{eq:h-fiber-derivatives}`, `\eqref{eq:Fplus-second}`,
      `\eqref{eq:mixed-R}`, `\eqref{eq:mixed-diff}`, `\eqref{eq:Pmixed}`, `\eqref{eq:R-partials}`,
      `\eqref{eq:E1}`, `\eqref{eq:E2}`, `\eqref{eq:mixed-certificate}`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_23351

open Topology

/-! ### 1. Four-Class and Mixed-Face Functionals and Certificate Identities -/

/-- Four-class threshold upper functional
$F_+(p, q, h, z) = (p - z)z^2(1 - z) + (q - p)h^2(1 - h) + hq^2(1 - q) + (z - h)p^2(1 - p)$
(`\eqref{eq:Fplus}`). -/
def upperFourClassF (p q h z : ℝ) : ℝ :=
  (p - z) * z ^ 2 * (1 - z) + (q - p) * h ^ 2 * (1 - h) +
    h * q ^ 2 * (1 - q) + (z - h) * p ^ 2 * (1 - p)

theorem upperFourClassF_def :
    upperFourClassF = fun p q h z : ℝ ↦
      (p - z) * z ^ 2 * (1 - z) + (q - p) * h ^ 2 * (1 - h) +
        h * q ^ 2 * (1 - q) + (z - h) * p ^ 2 * (1 - p) := by rfl

@[simp, grind =]
theorem upperFourClassF_apply (p q h z : ℝ) :
    upperFourClassF p q h z =
      (p - z) * z ^ 2 * (1 - z) + (q - p) * h ^ 2 * (1 - h) +
        h * q ^ 2 * (1 - q) + (z - h) * p ^ 2 * (1 - p) := by rfl

/-- Mixed-face threshold functional
$R(h, \eta, z) = \eta h^2(1 - h) + h(z + \eta)^2(1 - z - \eta) + (z - h)z^2(1 - z)$
(`\eqref{eq:mixed-R}`). -/
def upperMixedR (h η z : ℝ) : ℝ :=
  η * h ^ 2 * (1 - h) + h * (z + η) ^ 2 * (1 - z - η) + (z - h) * z ^ 2 * (1 - z)

theorem upperMixedR_def :
    upperMixedR = fun h η z : ℝ ↦
      η * h ^ 2 * (1 - h) + h * (z + η) ^ 2 * (1 - z - η) + (z - h) * z ^ 2 * (1 - z) := by rfl

@[simp, grind =]
theorem upperMixedR_apply (h η z : ℝ) :
    upperMixedR h η z =
      η * h ^ 2 * (1 - h) + h * (z + η) ^ 2 * (1 - z - η) + (z - h) * z ^ 2 * (1 - z) := by rfl

/-- Mixed-face comparison polynomial
$P(\mu, z, x) = (\mu + 1)x^2 + \mu(3z - 1)x + \mu^2 z - \mu^2 z^2 - \mu^3 z^2$
(`\eqref{eq:Pmixed}`). -/
def upperMixedP (μ z x : ℝ) : ℝ :=
  (μ + 1) * x ^ 2 + μ * (3 * z - 1) * x + μ ^ 2 * z - μ ^ 2 * z ^ 2 - μ ^ 3 * z ^ 2

theorem upperMixedP_def :
    upperMixedP = fun μ z x : ℝ ↦
      (μ + 1) * x ^ 2 + μ * (3 * z - 1) * x + μ ^ 2 * z - μ ^ 2 * z ^ 2 - μ ^ 3 * z ^ 2 := by
  rfl

@[simp, grind =]
theorem upperMixedP_apply (μ z x : ℝ) :
    upperMixedP μ z x =
      (μ + 1) * x ^ 2 + μ * (3 * z - 1) * x + μ ^ 2 * z - μ ^ 2 * z ^ 2 - μ ^ 3 * z ^ 2 := by
  rfl

/-- Algebraic difference identity `\eqref{eq:mixed-diff}` cleared of $\mu^2$:
$\mu^2 (S_\beta(z) - R(\mu z, \eta, z)) = (\mu \eta) z (1 - \mu) P(\mu, z, \mu \eta)$. -/
theorem splitObj_sub_upperMixedR_mul_sq (μ η z : ℝ) :
    μ ^ 2 * (splitObj (μ * η) z - upperMixedR (μ * z) η z) =
      (μ * η) * z * (1 - μ) * upperMixedP μ z (μ * η) := by
  simp only [splitObj_apply, upperMixedR_apply, upperMixedP_apply]; ring

/-- Polynomial certificate identity `\eqref{eq:mixed-certificate}` linking $P(\mu, z, x)$ to the
Lagrange stationarity expressions $E_1$ (`\eqref{eq:E1}`) and $E_2$ (`\eqref{eq:E2}`). -/
theorem upperMixedP_certificate (μ z x : ℝ) :
    (2 * μ - 1) * (2 * x ^ 2 + μ * (3 * z - 1) * x + μ ^ 3 * z * (1 - 2 * μ * z)) +
      (1 - μ) * (3 * x ^ 2 + 2 * μ * (3 * z - 1) * x + μ ^ 2 * z * (1 - (μ + 1) * z)) =
      upperMixedP μ z x - μ ^ 3 * z * (μ - 1) * (4 * μ * z + z - 2) := by
  simp only [upperMixedP_apply]; ring

/-! ### 2. Mixed-Face Bound $R(h, \eta, z) \le s(\beta)$ -/

private lemma isCompact_upperMixedDom (β : ℝ) :
    IsCompact {p : ℝ × ℝ × ℝ |
      0 ≤ p.1 ∧ p.1 ≤ p.2.2 ∧ p.2.2 ≤ 1 / 3 ∧ 0 ≤ p.2.1 ∧ p.2.1 ≤ 1 - p.2.2 ∧
        p.2.2 ^ 2 + 2 * p.1 * p.2.1 = β} := by
  let B : Set (ℝ × ℝ × ℝ) := Set.Icc 0 1 ×ˢ Set.Icc 0 1 ×ˢ Set.Icc 0 (1 / 3)
  have hB : IsCompact B := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  refine IsCompact.of_isClosed_subset hB ?_ ?_
  · exact (isClosed_le continuous_const continuous_fst).inter <|
      (isClosed_le continuous_fst (continuous_snd.comp continuous_snd)).inter <|
      (isClosed_le (continuous_snd.comp continuous_snd) continuous_const).inter <|
      (isClosed_le continuous_const (continuous_fst.comp continuous_snd)).inter <|
      (isClosed_le (continuous_fst.comp continuous_snd)
        (continuous_const.sub (continuous_snd.comp continuous_snd))).inter
      (isClosed_eq (((continuous_snd.comp continuous_snd).pow 2).add
        ((continuous_const.mul continuous_fst).mul (continuous_fst.comp continuous_snd)))
        continuous_const)
  · rintro ⟨h, η, z⟩ ⟨hh0, hhz, hz3, hη0, hη1, _⟩
    exact ⟨⟨hh0, hhz.trans (hz3.trans (by norm_num))⟩,
      ⟨hη0, hη1.trans (by linarith)⟩, ⟨hh0.trans hhz, hz3⟩⟩

private lemma upperMixedR_split_bound {h η z β : ℝ}
    (hh0 : 0 ≤ h) (hhz : h ≤ z) (hz3 : z ≤ 1 / 3) (hη0 : 0 ≤ η) (hη1 : η ≤ 1 - z)
    (hβ : z ^ 2 + 2 * h * η = β) (hP : 0 ≤ upperMixedP (h / z) z (h / z * η)) :
    upperMixedR h η z ≤ splitProfile β := by
  rcases eq_or_lt_of_le (hh0.trans hhz) with rfl | hz_pos
  · have hh_eq : h = 0 := le_antisymm hhz hh0
    have hβ_eq : β = 0 := by nlinarith
    rw [hh_eq, hβ_eq, splitProfile_zero, upperMixedR_apply]; ring_nf; exact le_rfl
  · let μ := h / z; let x := μ * η
    have hμ0 : 0 ≤ μ := div_nonneg hh0 hz_pos.le
    have hμ1 : μ ≤ 1 := (div_le_one hz_pos).mpr hhz
    have hx0 : 0 ≤ x := mul_nonneg hμ0 hη0
    have hxz : x + z ≤ 1 := by have := mul_le_of_le_one_left hη0 hμ1; linarith
    have hμz : μ * z = h := div_mul_cancel₀ h hz_pos.ne'
    have hquad : 2 * x * z + z ^ 2 = β := by
      calc 2 * x * z + z ^ 2 = 2 * (μ * z) * η + z ^ 2 := by ring
      _ = z ^ 2 + 2 * h * η := by rw [hμz]; ring
      _ = β := hβ
    have hle_s : splitObj x z ≤ splitProfile β :=
      le_splitProfile_of_mem (p := (x, z))
        (mem_splitFeasibleSet_iff.mpr ⟨hx0, hz_pos.le, hxz, hquad⟩)
    rcases eq_or_lt_of_le hμ0 with hμ_eq0 | hμ_pos
    · have hh_eq : h = 0 := by
        have := congrArg (· * z) hμ_eq0.symm
        rwa [div_mul_cancel₀ _ hz_pos.ne', zero_mul] at this
      have hx_eq : x = 0 := by simp [x, ← hμ_eq0]
      have hR_eq : upperMixedR h η z = splitObj x z := by
        rw [hh_eq, hx_eq, upperMixedR_apply, splitObj_apply]; ring
      linarith
    · have hid := splitObj_sub_upperMixedR_mul_sq μ η z
      rw [hμz] at hid
      have hmul_nn : 0 ≤ μ ^ 2 * (splitObj x z - upperMixedR h η z) := by
        change μ ^ 2 * (splitObj x z - upperMixedR h η z) = x * z * (1 - μ) * upperMixedP μ z x
          at hid
        rw [hid]; exact mul_nonneg (mul_nonneg (mul_nonneg hx0 hz_pos.le) (by linarith)) hP
      linarith [nonneg_of_mul_nonneg_right hmul_nn (sq_pos_of_ne_zero hμ_pos.ne')]

private lemma deriv_curve1_upperMixedR {h η z : ℝ} (hh : h ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ upperMixedR t (h * η / t) z)
      (2 * η ^ 3 + 3 * η ^ 2 * z - η ^ 2 - 2 * η * h ^ 2 + η * h) h := by
  let C := h * η
  have heta : HasDerivAt (fun t : ℝ ↦ C * t⁻¹) (C * -(h ^ 2)⁻¹) h :=
    (hasDerivAt_inv hh).const_mul C
  have hid : HasDerivAt (fun t : ℝ ↦ t) 1 h := hasDerivAt_id h
  have h1 := ((heta.mul (hasDerivAt_pow 2 h)).mul ((hasDerivAt_const h 1).sub hid))
  have hz_eta := (hasDerivAt_const h z).add heta
  have hz_eta_sq := (hasDerivAt_pow 2 (z + C * h⁻¹)).comp h hz_eta
  have hrem := (hasDerivAt_const h (1 - z)).sub heta
  have h2 := ((hid.mul hz_eta_sq).mul hrem)
  have h3 := (((hasDerivAt_const h z).sub hid).mul_const (z ^ 2)).mul_const (1 - z)
  have heq : (fun t : ℝ ↦ upperMixedR t (h * η / t) z) =
      (((fun t ↦ C * t⁻¹) * (fun t ↦ t ^ 2)) * ((fun _ ↦ (1 : ℝ)) - id)) +
      ((id * ((fun x ↦ x ^ 2) ∘ fun t ↦ z + C * t⁻¹)) * ((fun _ ↦ 1 - z) - fun t ↦ C * t⁻¹)) +
      (fun t ↦ ((z - t) * z ^ 2) * (1 - z)) := by
    funext t; simp only [Pi.add_apply, Pi.mul_apply, Pi.sub_apply, Function.comp_apply, id_eq,
      upperMixedR_apply, div_eq_mul_inv, C]
  rw [heq]
  refine ((h1.add h2).add h3).congr_deriv ?_
  simp only [Pi.add_apply, Pi.mul_apply, Pi.sub_apply, Function.comp_apply, C]
  field_simp; ring

private lemma deriv_curve2_upperMixedR {h η z β : ℝ} (hη : η ≠ 0) (hβ : z ^ 2 + 2 * h * η = β) :
    HasDerivAt (fun s : ℝ ↦ upperMixedR ((β - s ^ 2) / (2 * η)) η s)
      (-3 * η ^ 2 * h + η ^ 2 * z - 6 * η * h * z + 2 * η * h + 3 * η * z ^ 2 -
        η * z + 3 * h ^ 2 * z - 2 * h * z - z ^ 3 + z ^ 2) z := by
  let hFn : ℝ → ℝ := fun s ↦ (β - s ^ 2) / (2 * η)
  have hhFn : HasDerivAt hFn (-((2 : ℕ) * z ^ 1) / (2 * η)) z := by
    simpa [hFn] using ((hasDerivAt_const z β).sub (hasDerivAt_pow 2 z)).div_const (2 * η)
  have hid : HasDerivAt (fun s ↦ s) 1 z := hasDerivAt_id z
  have h1 := ((hasDerivAt_const z η).mul ((hasDerivAt_pow 2 (hFn z)).comp z hhFn)).mul
    ((hasDerivAt_const z 1).sub hhFn)
  have h2 := (hhFn.mul ((hasDerivAt_pow 2 (z + η)).comp z (hid.add (hasDerivAt_const z η)))).mul
    (((hasDerivAt_const z 1).sub hid).sub (hasDerivAt_const z η))
  have h3 := (((hid.sub hhFn).mul (hasDerivAt_pow 2 z)).mul ((hasDerivAt_const z 1).sub hid))
  have heq : (fun s ↦ upperMixedR ((β - s ^ 2) / (2 * η)) η s) =
      (((fun _ ↦ η) * ((fun x ↦ x ^ 2) ∘ hFn)) * ((fun _ ↦ (1 : ℝ)) - hFn)) +
      ((hFn * ((fun x ↦ x ^ 2) ∘ fun s ↦ s + η)) * (((fun _ ↦ (1 : ℝ)) - id) - fun _ ↦ η)) +
      (((id - hFn) * (fun s ↦ s ^ 2)) * ((fun _ ↦ (1 : ℝ)) - id)) := by
    funext s; simp only [Pi.add_apply, Pi.mul_apply, Pi.sub_apply, Function.comp_apply, id_eq,
      upperMixedR_apply, hFn]
  rw [heq]
  refine ((h1.add h2).add h3).congr_deriv ?_
  simp only [Pi.add_apply, Pi.mul_apply, Pi.sub_apply, Function.comp_apply]
  have hh_val : hFn z = h := by dsimp [hFn]; rw [← hβ]; field_simp; ring
  rw [hh_val]; field_simp; ring

/-- Sharp mixed-face bound (`main.tex` lines 1382--1519): for $0 \le h \le z \le 1/3$ and
$0 \le \eta \le 1 - z$ with $z^2 + 2h\eta = \beta$, $R(h, \eta, z) \le s(\beta)$. -/
theorem upperMixedR_le_splitProfile {h η z β : ℝ}
    (hh0 : 0 ≤ h) (hhz : h ≤ z) (hz3 : z ≤ 1 / 3) (hη0 : 0 ≤ η) (hη1 : η ≤ 1 - z)
    (hβ : z ^ 2 + 2 * h * η = β) :
    upperMixedR h η z ≤ splitProfile β := by
  have hR_cont : Continuous (fun p : ℝ × ℝ × ℝ ↦ upperMixedR p.1 p.2.1 p.2.2) := by
    have heq : (fun p : ℝ × ℝ × ℝ ↦ upperMixedR p.1 p.2.1 p.2.2) = fun p ↦
        p.2.1 * p.1 ^ 2 * (1 - p.1) + p.1 * (p.2.2 + p.2.1) ^ 2 * (1 - p.2.2 - p.2.1) +
          (p.2.2 - p.1) * p.2.2 ^ 2 * (1 - p.2.2) := funext fun p ↦ upperMixedR_apply _ _ _
    rw [heq]; fun_prop
  obtain ⟨⟨hM, ηM, zM⟩, hpM_mem, hpM_max⟩ := (isCompact_upperMixedDom β).exists_isMaxOn
    ⟨(h, η, z), hh0, hhz, hz3, hη0, hη1, hβ⟩ hR_cont.continuousOn
  have hle_max : upperMixedR h η z ≤ upperMixedR hM ηM zM :=
    isMaxOn_iff.mp hpM_max (h, η, z) ⟨hh0, hhz, hz3, hη0, hη1, hβ⟩
  suffices hM_le : upperMixedR hM ηM zM ≤ splitProfile β from hle_max.trans hM_le
  obtain ⟨hhM0, hhMz, hzM3, hηM0, hηM1, hβM⟩ := hpM_mem
  dsimp only at hhM0 hhMz hzM3 hηM0 hηM1 hβM
  by_cases hbound : hM = 0 ∨ hM = zM ∨ zM = 1 / 3 ∨ ηM = 0 ∨ ηM = 1 - zM
  · rcases hbound with rfl | heq | rfl | rfl | rfl
    · exact upperMixedR_split_bound le_rfl hhMz hzM3 hηM0 hηM1 hβM (by simp [upperMixedP_apply])
    · rw [heq] at hhM0 hβM ⊢
      have hmem : (ηM, zM) ∈ splitFeasibleSet β :=
        mem_splitFeasibleSet_iff.mpr ⟨hηM0, hhM0, by linarith, by linarith⟩
      have hval : upperMixedR zM ηM zM = splitObj ηM zM := by
        rw [upperMixedR_apply, splitObj_apply]; ring
      exact hval ▸ le_splitProfile_of_mem hmem
    · refine upperMixedR_split_bound hhM0 hhMz le_rfl hηM0 hηM1 hβM ?_
      let μ := hM / (1 / 3 : ℝ); let x := μ * ηM
      have hμ0 : 0 ≤ μ := div_nonneg hhM0 (by norm_num)
      have hμ1 : μ ≤ 1 := (div_le_one (by norm_num)).mpr hhMz
      have hP_eq : upperMixedP μ (1 / 3) x = (μ + 1) * x ^ 2 + μ ^ 2 / 9 * (2 - μ) := by
        simp only [upperMixedP_apply]; ring
      rw [hP_eq]; nlinarith [sq_nonneg x, sq_nonneg μ]
    · refine upperMixedR_split_bound hhM0 hhMz hzM3 le_rfl hηM1 hβM ?_
      rcases eq_or_lt_of_le (hhM0.trans hhMz) with rfl | hz_pos
      · simp [upperMixedP_apply]
      · let μ := hM / zM
        have hμ0 : 0 ≤ μ := div_nonneg hhM0 hz_pos.le
        have hμ1 : μ ≤ 1 := (div_le_one hz_pos).mpr hhMz
        have hP_eq : upperMixedP μ zM (μ * 0) = μ ^ 2 * zM * (1 - (1 + μ) * zM) := by
          simp only [upperMixedP_apply]; ring
        rw [hP_eq]; exact mul_nonneg (mul_nonneg (sq_nonneg μ) hz_pos.le) (by nlinarith)
    · refine upperMixedR_split_bound hhM0 hhMz hzM3 hηM0 le_rfl hβM ?_
      rcases eq_or_lt_of_le (hhM0.trans hhMz) with rfl | hz_pos
      · simp [upperMixedP_apply]
      · let μ := hM / zM
        have hμ0 : 0 ≤ μ := div_nonneg hhM0 hz_pos.le
        have hP_eq : upperMixedP μ zM (μ * (1 - zM)) =
            μ ^ 2 * ((1 - 2 * zM) * μ + 3 * zM * (1 - zM)) := by
          simp only [upperMixedP_apply]; ring
        rw [hP_eq]; exact mul_nonneg (sq_nonneg μ) (by nlinarith)
  · push Not at hbound
    obtain ⟨hhM_ne0, hhM_nez, hzM_ne3, hηM_ne0, hηM_netop⟩ := hbound
    have hhM_pos : 0 < hM := lt_of_le_of_ne hhM0 hhM_ne0.symm
    have hhM_lt_z : hM < zM := lt_of_le_of_ne hhMz hhM_nez
    have hzM_pos : 0 < zM := hhM_pos.trans hhM_lt_z
    have hzM_lt3 : zM < 1 / 3 := lt_of_le_of_ne hzM3 hzM_ne3
    have hηM_pos : 0 < ηM := lt_of_le_of_ne hηM0 hηM_ne0.symm
    have hηM_lt_top : ηM < 1 - zM := lt_of_le_of_ne hηM1 hηM_netop
    have h1zM_pos : 0 < 1 - zM := by linarith
    have hU1_mem : hM ∈ Set.Ioo (hM * ηM / (1 - zM)) zM :=
      ⟨(div_lt_iff₀ h1zM_pos).mpr (mul_lt_mul_of_pos_left hηM_lt_top hhM_pos), hhM_lt_z⟩
    have hloc1 : IsLocalMax (fun t : ℝ ↦ upperMixedR t (hM * ηM / t) zM) hM := by
      refine Filter.mem_of_superset (isOpen_Ioo.mem_nhds hU1_mem) fun t ht ↦ ?_
      change upperMixedR t (hM * ηM / t) zM ≤ upperMixedR hM (hM * ηM / hM) zM
      rw [mul_div_cancel_left₀ _ hhM_pos.ne']
      have hlo : hM * ηM < t * (1 - zM) := (div_lt_iff₀ h1zM_pos).mp ht.1
      have hC_pos : 0 < hM * ηM := mul_pos hhM_pos hηM_pos
      have ht_pos : 0 < t := by nlinarith
      refine isMaxOn_iff.mp hpM_max (t, hM * ηM / t, zM)
        ⟨ht_pos.le, ht.2.le, hzM3, div_nonneg hC_pos.le ht_pos.le,
          (div_le_iff₀ ht_pos).mpr (by linarith), ?_⟩
      have ht_ne : t ≠ 0 := ht_pos.ne'
      dsimp only; rw [mul_assoc, mul_div_cancel₀ _ ht_ne, ← mul_assoc]; exact hβM
    have hd1 : 2 * ηM ^ 3 + 3 * ηM ^ 2 * zM - ηM ^ 2 - 2 * ηM * hM ^ 2 + ηM * hM = 0 :=
      hloc1.hasDerivAt_eq_zero (deriv_curve1_upperMixedR hhM_pos.ne')
    let hfFn : ℝ → ℝ := fun s ↦ (β - s ^ 2) / (2 * ηM)
    have hfFn_cont : Continuous hfFn := by fun_prop
    let U2 : Set ℝ := Set.Ioo 0 (min (1 / 3) (1 - ηM)) ∩ {s | 0 < hfFn s} ∩ {s | hfFn s < s}
    have hU2_open : IsOpen U2 :=
      (isOpen_Ioo.inter (isOpen_lt continuous_const hfFn_cont)).inter
        (isOpen_lt hfFn_cont continuous_id)
    have hfFn_zM : hfFn zM = hM := by dsimp [hfFn]; rw [← hβM]; field_simp; ring
    have hU2_mem : zM ∈ U2 :=
      ⟨⟨⟨hzM_pos, lt_min hzM_lt3 (by linarith)⟩, by change 0 < hfFn zM; rwa [hfFn_zM]⟩,
        by change hfFn zM < zM; rwa [hfFn_zM]⟩
    have hloc2 : IsLocalMax (fun s : ℝ ↦ upperMixedR ((β - s ^ 2) / (2 * ηM)) ηM s) zM := by
      refine Filter.mem_of_superset (hU2_open.mem_nhds hU2_mem) fun s hs ↦ ?_
      change upperMixedR (hfFn s) ηM s ≤ upperMixedR (hfFn zM) ηM zM
      rw [hfFn_zM]
      refine isMaxOn_iff.mp hpM_max (hfFn s, ηM, s)
        ⟨hs.1.2.le, hs.2.le, hs.1.1.2.le.trans (min_le_left _ _), hηM0,
          by linarith [hs.1.1.2.le.trans (min_le_right _ _)], ?_⟩
      dsimp only [hfFn]; field_simp [hηM_pos.ne']; ring
    have hd2 : -3 * ηM ^ 2 * hM + ηM ^ 2 * zM - 6 * ηM * hM * zM + 2 * ηM * hM +
        3 * ηM * zM ^ 2 - ηM * zM + 3 * hM ^ 2 * zM - 2 * hM * zM - zM ^ 3 + zM ^ 2 = 0 :=
      hloc2.hasDerivAt_eq_zero (deriv_curve2_upperMixedR hηM_pos.ne' hβM)
    let μ := hM / zM; let x := μ * ηM
    have hμ_pos : 0 < μ := div_pos hhM_pos hzM_pos
    have hμ_lt1 : μ < 1 := (div_lt_one hzM_pos).mpr hhM_lt_z
    have hμz : μ * zM = hM := div_mul_cancel₀ hM hzM_pos.ne'
    have hE1_mul : zM * x / (hM * μ ^ 2) *
        (2 * x ^ 2 + μ * (3 * zM - 1) * x + μ ^ 3 * zM * (1 - 2 * μ * zM)) = 0 := by
      rw [← hd1]; dsimp [μ, x]; field_simp [hzM_pos.ne', hhM_pos.ne']; ring
    have hE1 : 2 * x ^ 2 + μ * (3 * zM - 1) * x + μ ^ 3 * zM * (1 - 2 * μ * zM) = 0 := by
      rcases mul_eq_zero.mp hE1_mul with hzero | hE1
      · exfalso
        have hx_pos : 0 < x := mul_pos hμ_pos hηM_pos
        have hpos : 0 < zM * x / (hM * μ ^ 2) := by positivity
        exact hpos.ne' hzero
      · exact hE1
    have hE2_mul : zM ^ 2 * (1 - μ) * x / (hM * ηM * μ ^ 2) *
        (3 * x ^ 2 + 2 * μ * (3 * zM - 1) * x + μ ^ 2 * zM * (1 - (μ + 1) * zM)) = 0 := by
      have hid2 : zM ^ 2 * (1 - μ) * x / (hM * ηM * μ ^ 2) *
          (3 * x ^ 2 + 2 * μ * (3 * zM - 1) * x + μ ^ 2 * zM * (1 - (μ + 1) * zM)) =
          (zM * (2 * ηM ^ 3 + 3 * ηM ^ 2 * zM - ηM ^ 2 - 2 * ηM * hM ^ 2 + ηM * hM) +
            ηM * (-3 * ηM ^ 2 * hM + ηM ^ 2 * zM - 6 * ηM * hM * zM + 2 * ηM * hM +
              3 * ηM * zM ^ 2 - ηM * zM + 3 * hM ^ 2 * zM - 2 * hM * zM - zM ^ 3 + zM ^ 2)) /
            ηM := by
        dsimp [μ, x]; field_simp [hzM_pos.ne', hhM_pos.ne', hηM_pos.ne']; ring
      rw [hid2, hd1, hd2]; ring
    have hE2 : 3 * x ^ 2 + 2 * μ * (3 * zM - 1) * x + μ ^ 2 * zM * (1 - (μ + 1) * zM) = 0 := by
      rcases mul_eq_zero.mp hE2_mul with hzero | hE2
      · exfalso
        have hx_pos : 0 < x := mul_pos hμ_pos hηM_pos
        have h1μ : 0 < 1 - μ := sub_pos.mpr hμ_lt1
        have hpos : 0 < zM ^ 2 * (1 - μ) * x / (hM * ηM * μ ^ 2) := by positivity
        exact hpos.ne' hzero
      · exact hE2
    have hP_val : upperMixedP μ zM x = μ ^ 3 * zM * (μ - 1) * (4 * μ * zM + zM - 2) := by
      have hcert := upperMixedP_certificate μ zM x
      rw [hE1, hE2] at hcert
      linarith
    have hP_pos : 0 < upperMixedP μ zM x := by
      rw [hP_val]
      have hμ1_neg : μ - 1 < 0 := sub_neg.mpr hμ_lt1
      have hlin_neg : 4 * μ * zM + zM - 2 < 0 := by nlinarith
      exact mul_pos_of_neg_of_neg
        (mul_neg_of_pos_of_neg (mul_pos (pow_pos hμ_pos 3) hzM_pos) hμ1_neg) hlin_neg
    exact upperMixedR_split_bound hhM0 hhMz hzM3 hηM0 hηM1 hβM hP_pos.le

/-! ### 3. Four-Class Threshold Bound $F_+(p, q, h, z) \le s(\beta)$ -/

private lemma upperFourClassF_fiber_deriv2 {p q z C : ℝ} (hpq : p < q) :
    let g : ℝ → ℝ := fun t ↦ upperFourClassF t q (z - C / (q - t)) z
    let g' : ℝ → ℝ := fun t ↦
      -C * (1 - 3 * q) - 2 * C * (q - t) + (1 - 3 * z) * C ^ 2 / (q - t) ^ 2 +
        2 * C ^ 3 / (q - t) ^ 3
    let g'' : ℝ → ℝ := fun t ↦
      2 * C / (q - t) ^ 2 * ((q - t) ^ 2 + C / (q - t) * (1 - 3 * (z - C / (q - t))))
    HasDerivAt g (g' p) p ∧ HasDerivAt g' (g'' p) p := by
  intro g g' g''
  have hne : q - p ≠ 0 := sub_ne_zero.mpr hpq.ne'
  have hu : HasDerivAt (fun t : ℝ ↦ q - t) (-1) p := (hasDerivAt_id p).const_sub q
  have hp1 : HasDerivAt (fun t : ℝ ↦ (q - t)⁻¹) (-(-1) / (q - p) ^ 2) p :=
    HasDerivAt.inv hu hne
  have hp2 : HasDerivAt (fun t : ℝ ↦ ((q - t) ^ 2)⁻¹) (-((2 : ℕ) * (q - p) ^ 1 * (-1)) /
      ((q - p) ^ 2) ^ 2) p :=
    HasDerivAt.inv (hu.pow 2) (pow_ne_zero 2 hne)
  have hp3 : HasDerivAt (fun t : ℝ ↦ ((q - t) ^ 3)⁻¹) (-((3 : ℕ) * (q - p) ^ 2 * (-1)) /
      ((q - p) ^ 3) ^ 2) p :=
    HasDerivAt.inv (hu.pow 3) (pow_ne_zero 3 hne)
  let A0 := (q - z) * z ^ 2 * (1 - z) + C * z * (3 * z - 2) + z * q ^ 2 * (1 - q) +
    C * q * (3 * q - 2)
  have ha := ((hasDerivAt_const p A0).add (hu.const_mul (C * (1 - 3 * q)))).add
    ((hu.pow 2).const_mul C)
  have hb := (hp1.const_mul ((1 - 3 * z) * C ^ 2)).add (hp2.const_mul (C ^ 3))
  have hd1 : HasDerivAt g (g' p) p := by
    refine ((ha.add hb).congr_of_eventuallyEq ?_).congr_deriv ?_
    · refine Filter.mem_of_superset (isOpen_Iio.mem_nhds hpq) fun t ht ↦ ?_
      have hqt_ne : q - t ≠ 0 := sub_ne_zero.mpr (ne_of_gt ht)
      dsimp [g, A0]
      simp only [upperFourClassF_apply]
      field_simp; ring
    · dsimp [g']; field_simp; ring
  have ha' := (hasDerivAt_const p (-C * (1 - 3 * q))).sub (hu.const_mul (2 * C))
  have hb' := (hp2.const_mul ((1 - 3 * z) * C ^ 2)).add (hp3.const_mul (2 * C ^ 3))
  have hd2 : HasDerivAt g' (g'' p) p := by
    refine ((ha'.add hb').congr_of_eventuallyEq ?_).congr_deriv ?_
    · exact Filter.Eventually.of_forall fun t ↦ by
        dsimp [g']; simp only [div_eq_mul_inv]; ring
    · dsimp [g'']; field_simp; ring
  exact ⟨hd1, hd2⟩

/-- Sharp four-class threshold bound (`main.tex` lines 1355--1380): for $0 \le h \le z \le 1/3$
and $z \le p \le q \le 1$ with $2zp - z^2 + 2h(q - p) = \beta$, $F_+(p, q, h, z) \le s(\beta)$. -/
theorem upperFourClassF_le_splitProfile {p q h z β : ℝ}
    (hh0 : 0 ≤ h) (hhz : h ≤ z) (hz3 : z ≤ 1 / 3) (hzp : z ≤ p) (hpq : p ≤ q) (hq1 : q ≤ 1)
    (hβ : 2 * z * p - z ^ 2 + 2 * h * (q - p) = β) :
    upperFourClassF p q h z ≤ splitProfile β := by
  let K : Set (ℝ × ℝ) :=
    {x | z ≤ x.1 ∧ x.1 ≤ q ∧ 0 ≤ x.2 ∧ x.2 ≤ z ∧ 2 * z * x.1 - z ^ 2 + 2 * x.2 * (q - x.1) = β}
  have hK_comp : IsCompact K := by
    refine IsCompact.of_isClosed_subset
      ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod (isCompact_Icc (a := (0 : ℝ)) (b := 1)))
      ?_ ?_
    · exact (isClosed_le continuous_const continuous_fst).inter <|
        (isClosed_le continuous_fst continuous_const).inter <|
        (isClosed_le continuous_const continuous_snd).inter <|
        (isClosed_le continuous_snd continuous_const).inter
        (isClosed_eq (((continuous_const.mul continuous_fst).sub continuous_const).add
          ((continuous_const.mul continuous_snd).mul (continuous_const.sub continuous_fst)))
          continuous_const)
    · rintro ⟨x, y⟩ ⟨hx1, hx2, hy1, hy2, _⟩
      exact ⟨⟨hh0.trans (hhz.trans hx1), hx2.trans hq1⟩,
        ⟨hy1, hy2.trans (hz3.trans (by norm_num))⟩⟩
  have hF_cont : Continuous (fun x : ℝ × ℝ ↦ upperFourClassF x.1 q x.2 z) := by
    have heq : (fun x : ℝ × ℝ ↦ upperFourClassF x.1 q x.2 z) = fun x ↦
        (x.1 - z) * z ^ 2 * (1 - z) + (q - x.1) * x.2 ^ 2 * (1 - x.2) +
          x.2 * q ^ 2 * (1 - q) + (z - x.2) * x.1 ^ 2 * (1 - x.1) :=
      funext fun x ↦ upperFourClassF_apply _ _ _ _
    rw [heq]; fun_prop
  obtain ⟨⟨pM, hM⟩, hpM_mem, hpM_max⟩ := hK_comp.exists_isMaxOn
    ⟨(p, h), hzp, hpq, hh0, hhz, hβ⟩ hF_cont.continuousOn
  have hle_max : upperFourClassF p q h z ≤ upperFourClassF pM q hM z :=
    isMaxOn_iff.mp hpM_max (p, h) ⟨hzp, hpq, hh0, hhz, hβ⟩
  suffices hM_le : upperFourClassF pM q hM z ≤ splitProfile β from hle_max.trans hM_le
  obtain ⟨hzpM, hpMq, hhM0, hhMz, hβM⟩ := hpM_mem
  dsimp only at hzpM hpMq hhM0 hhMz hβM
  by_cases hbound : pM = q ∨ hM = 0 ∨ hM = z ∨ pM = z
  · rcases hbound with rfl | rfl | heq | heq
    · have hmem : (pM - z, z) ∈ splitFeasibleSet β := by
        rw [mem_splitFeasibleSet_iff]
        exact ⟨by linarith, by linarith, by linarith, by linarith⟩
      have hval : upperFourClassF pM pM hM z = splitObj (pM - z) z := by
        rw [upperFourClassF_apply, splitObj_apply]; ring
      exact hval ▸ le_splitProfile_of_mem hmem
    · have hmem : (pM - z, z) ∈ splitFeasibleSet β := by
        rw [mem_splitFeasibleSet_iff]
        exact ⟨by linarith, by linarith, by linarith, by linarith⟩
      have hval : upperFourClassF pM q 0 z = splitObj (pM - z) z := by
        rw [upperFourClassF_apply, splitObj_apply]; ring
      exact hval ▸ le_splitProfile_of_mem hmem
    · rw [heq]
      have hmem : (q - z, z) ∈ splitFeasibleSet β := by
        rw [mem_splitFeasibleSet_iff]
        exact ⟨by linarith, by linarith, by linarith, by linarith [heq ▸ hβM]⟩
      have hval : upperFourClassF pM q z z = splitObj (q - z) z := by
        rw [upperFourClassF_apply, splitObj_apply]; ring
      exact hval ▸ le_splitProfile_of_mem hmem
    · rw [heq]
      have hval : upperFourClassF z q hM z = upperMixedR hM (q - z) z := by
        rw [upperFourClassF_apply, upperMixedR_apply]; ring
      rw [hval]
      refine upperMixedR_le_splitProfile hhM0 hhMz hz3 (by linarith) (by linarith) ?_
      linarith [heq ▸ hβM]
  · push Not at hbound
    obtain ⟨hpM_neq, hhM_ne0, hhM_nez, hpM_nez⟩ := hbound
    have hpM_lt_q : pM < q := lt_of_le_of_ne hpMq hpM_neq
    have hz_lt_pM : z < pM := lt_of_le_of_ne hzpM hpM_nez.symm
    have hhM_pos : 0 < hM := lt_of_le_of_ne hhM0 hhM_ne0.symm
    have hhM_lt_z : hM < z := lt_of_le_of_ne hhMz hhM_nez
    have hz_pos : 0 < z := hhM_pos.trans hhM_lt_z
    let C := (z - hM) * (q - pM)
    have hC_pos : 0 < C := mul_pos (by linarith) (by linarith)
    let g : ℝ → ℝ := fun t ↦ upperFourClassF t q (z - C / (q - t)) z
    let g' : ℝ → ℝ := fun t ↦
      -C * (1 - 3 * q) - 2 * C * (q - t) + (1 - 3 * z) * C ^ 2 / (q - t) ^ 2 +
        2 * C ^ 3 / (q - t) ^ 3
    let g'' : ℝ → ℝ := fun t ↦
      2 * C / (q - t) ^ 2 * ((q - t) ^ 2 + C / (q - t) * (1 - 3 * (z - C / (q - t))))
    have hg_max : IsLocalMax g pM := by
      have hpM_mem_Ioo : pM ∈ Set.Ioo z (q - C / z) := by
        refine ⟨hz_lt_pM, ?_⟩
        rw [lt_sub_iff_add_lt, add_comm, ← lt_sub_iff_add_lt, div_lt_iff₀ hz_pos]
        dsimp [C]; nlinarith
      refine Filter.mem_of_superset (isOpen_Ioo.mem_nhds hpM_mem_Ioo) fun t ht ↦ ?_
      have hC_lt : C < (q - t) * z := by
        have h1 : C / z < q - t := by linarith [ht.2]
        exact (div_lt_iff₀ hz_pos).mp h1
      have hqt_pos : 0 < q - t := by nlinarith
      have hht0 : 0 ≤ z - C / (q - t) := by rw [sub_nonneg, div_le_iff₀ hqt_pos]; linarith
      have hhtz : z - C / (q - t) ≤ z := sub_le_self z (div_nonneg hC_pos.le hqt_pos.le)
      have hquad_t : 2 * z * t - z ^ 2 + 2 * (z - C / (q - t)) * (q - t) = β := by
        have hne : q - t ≠ 0 := hqt_pos.ne'
        field_simp; dsimp [C]; linarith
      have hpM_eq : upperFourClassF pM q hM z = g pM := by
        dsimp [g, C]; rw [mul_div_cancel_right₀ _ (sub_ne_zero.mpr hpM_lt_q.ne')]; ring_nf
      change g t ≤ g pM
      rw [← hpM_eq]
      exact isMaxOn_iff.mp hpM_max (t, z - C / (q - t)) ⟨ht.1.le, by linarith, hht0, hhtz, hquad_t⟩
    obtain ⟨hd1_pM, hd2_pM⟩ := upperFourClassF_fiber_deriv2 hpM_lt_q (C := C)
    have hg'_pM : g' pM = 0 := hg_max.hasDerivAt_eq_zero hd1_pM
    have hg''_pos : 0 < g'' pM := by
      dsimp [g'']
      have hqp_pos : 0 < q - pM := sub_pos.mpr hpM_lt_q
      have hC_qp : C / (q - pM) = z - hM := mul_div_cancel_right₀ _ hqp_pos.ne'
      rw [hC_qp, show z - (z - hM) = hM by ring]
      have h13 : 0 < 1 - 3 * hM := by linarith
      exact mul_pos (div_pos (by linarith) (sq_pos_of_ne_zero hqp_pos.ne'))
        (add_pos (sq_pos_of_ne_zero hqp_pos.ne') (mul_pos (by linarith) h13))
    exfalso
    have hev_max : ∀ᶠ t in 𝓝 pM, g t ≤ g pM := hg_max
    have hev_slope : ∀ᶠ t in 𝓝[≠] pM, 0 < (g' t - g' pM) / (t - pM) := by
      have htend := hd2_pM.tendsto_slope
      have hmem := htend (Ioi_mem_nhds hg''_pos)
      filter_upwards [hmem] with t ht
      simpa only [Set.mem_preimage, Set.mem_Ioi, slope_def_field] using ht
    have hev_Ioo : ∀ᶠ t in 𝓝 pM, t ∈ Set.Ioo z q :=
      isOpen_Ioo.mem_nhds ⟨hz_lt_pM, hpM_lt_q⟩
    have hev_diff : ∀ t ∈ Set.Ioo z q, HasDerivAt g (g' t) t :=
      fun t ht ↦ (upperFourClassF_fiber_deriv2 ht.2 (C := C)).1
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp
      (hev_max.and (hev_Ioo.and (mem_nhdsWithin_iff_eventually.mp hev_slope)))
    let t₁ := pM + δ / 2
    have ht₁_ball : t₁ ∈ Metric.ball pM δ := by
      rw [Metric.mem_ball, Real.dist_eq, show t₁ - pM = δ / 2 by dsimp [t₁]; ring,
        abs_of_pos (half_pos hδ_pos)]
      linarith
    have ht₁_mem := hball ht₁_ball
    have ht₁_gt : pM < t₁ := by dsimp [t₁]; linarith
    have hcont_t : ContinuousOn g (Set.Icc pM t₁) := fun x hx ↦
      (upperFourClassF_fiber_deriv2 (C := C)
        (lt_of_le_of_lt hx.2 ht₁_mem.2.1.2)).1.continuousAt.continuousWithinAt
    have hderiv_t : ∀ x ∈ Set.Ioo pM t₁, HasDerivAt g (g' x) x := fun x hx ↦
      hev_diff x ⟨hz_lt_pM.trans hx.1, hx.2.trans ht₁_mem.2.1.2⟩
    obtain ⟨c, hc_mem, hc_slope⟩ := exists_hasDerivAt_eq_slope g g' ht₁_gt hcont_t hderiv_t
    have hc_ball : c ∈ Metric.ball pM δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hc_mem.1)]
      dsimp [t₁] at hc_mem; linarith [hc_mem.2]
    have hc_slope_pos : 0 < (g' c - g' pM) / (c - pM) :=
      (hball hc_ball).2.2 hc_mem.1.ne'
    have hgc_pos : 0 < g' c := by
      rw [hg'_pM, sub_zero] at hc_slope_pos
      exact (div_pos_iff_of_pos_right (sub_pos.mpr hc_mem.1)).mp hc_slope_pos
    have hgt₁_gt : g pM < g t₁ := by
      have hmul : 0 < g' c * (t₁ - pM) := mul_pos hgc_pos (sub_pos.mpr ht₁_gt)
      rw [hc_slope, div_mul_cancel₀ _ (sub_pos.mpr ht₁_gt).ne'] at hmul
      linarith
    linarith [ht₁_mem.1]

end Papers.arxiv_2606_23351

end
