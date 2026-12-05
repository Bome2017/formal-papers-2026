module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fritz Schweiger, "Invariant measures for
   piecewise fractional linear maps", arXiv:2602.19744 (v1), https://arxiv.org/abs/2602.19744.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_19744.ComposedMeasures

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite-Branch Section 4 Examples on $[0, 1]$ (Examples 1, 2, 3, and 6)

Formalization of Examples 1, 2, 3, and 6 of Section 4 (*New measures through the back door*) of
Fritz Schweiger, *Invariant measures for piecewise fractional linear maps* (`arXiv:2602.19744v1`),
combining the algebraic inverse-branch and Kuzmin identities with explicit piecewise maps on
$[0, 1]$, pushforward density identities (`MeasureTheory.Measure.map`), and genuine
`MeasureTheory.MeasurePreserving` invariant measure theorems for $U = T \circ S$ and
$Z = S \circ T$. All results are proved under standard Lean axioms.

## Main declarations

- **Example 1**: `Papers.«arxiv-2602.19744».example1S`, `Papers.«arxiv-2602.19744».example1T`,
  `Papers.«arxiv-2602.19744».example_1_branches`, `Papers.«arxiv-2602.19744».example_1_naturalDual`,
  `Papers.«arxiv-2602.19744».example_1_densities`,
  `Papers.«arxiv-2602.19744».example_1_dualIntervalDensity`,
  `Papers.«arxiv-2602.19744».example_1_measurePreserving`.
- **Example 2**: `Papers.«arxiv-2602.19744».example2S`, `Papers.«arxiv-2602.19744».example2T`,
  `Papers.«arxiv-2602.19744».example_2_densities`, `Papers.«arxiv-2602.19744».example_2_kuzmin_Z`,
  `Papers.«arxiv-2602.19744».example_2_measurePreserving`.
- **Example 3**: `Papers.«arxiv-2602.19744».example3S`, `Papers.«arxiv-2602.19744».example3T`,
  `Papers.«arxiv-2602.19744».example_3_densities`, `Papers.«arxiv-2602.19744».example_3_kuzmin_Z`,
  `Papers.«arxiv-2602.19744».example_3_measurePreserving`.
- **Example 6**: `Papers.«arxiv-2602.19744».example6S`, `Papers.«arxiv-2602.19744».example6T`,
  `Papers.«arxiv-2602.19744».example_6_maps_and_branches`,
  `Papers.«arxiv-2602.19744».example_6_densities`,
  `Papers.«arxiv-2602.19744».example_6_measurePreserving`.

## Source correspondence

- `InvariantMeasures.tex` (Section 4, lines 172–184, 197–200).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2602_19744

open MeasureTheory Set
open scoped Matrix ENNReal

private def mat2 (a b c d : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with | 0, 0 => a | 0, 1 => b | 1, 0 => c | 1, 1 => d

private lemma mobiusEval_mat2 (a b c d x : ℝ) :
    mobiusEval (mat2 a b c d) x = (c + d * x) / (a + b * x) := by
  simp only [mobiusEval_def, mat2, Matrix.of_apply]

private lemma mobiusJacobian_mat2 (a b c d x : ℝ) :
    mobiusJacobian (mat2 a b c d) x = |a * d - b * c| / (a + b * x) ^ 2 := by
  simp only [mobiusJacobian_def, mat2, Matrix.det_fin_two, Matrix.of_apply]

private lemma mat2_den (a b c d x : ℝ) :
    mat2 a b c d 0 0 + mat2 a b c d 0 1 * x = a + b * x := by
  simp only [mat2, Matrix.of_apply]

private lemma mobiusEval_mat2_inv (a b c d y : ℝ)
    (h1 : d - b * y ≠ 0) (h2 : a * d - b * c ≠ 0) :
    mobiusEval (mat2 a b c d) ((a * y - c) / (d - b * y)) = y := by
  rw [mobiusEval_mat2, div_eq_iff]
  · apply mul_right_cancel₀ h1
    simp only [add_mul, mul_add, mul_div_assoc', div_mul_cancel₀ _ h1]; ring
  · intro h0; apply h2
    have hm := congr_arg (· * (d - b * y)) h0
    rw [add_mul, mul_div_assoc', div_mul_cancel₀ _ h1, zero_mul] at hm
    linear_combination hm

private lemma mobius_comp_rat (p q : ℝ) {num den rhs : ℝ} (hq : q ≠ 0)
    {a b c d : ℝ} (hnum : num = a + b * (p / q)) (hden : den = c + d * (p / q))
    (hv : c * q + d * p ≠ 0) (h : a * q + b * p = rhs * (c * q + d * p)) :
    num / den = rhs := by
  rw [hnum, hden]
  have hd : (c + d * (p / q)) * q = c * q + d * p := by
    rw [add_mul, mul_assoc, div_mul_cancel₀ _ hq]
  have hn : (a + b * (p / q)) * q = a * q + b * p := by
    rw [add_mul, mul_assoc, div_mul_cancel₀ _ hq]
  have hden0 : c + d * (p / q) ≠ 0 := left_ne_zero_of_mul (hd.symm ▸ hv)
  rw [div_eq_iff hden0]
  exact mul_right_cancel₀ hq (by rw [hn, h, mul_assoc, hd])

private lemma one_div_one_sub_div {p q : ℝ} (hq : q ≠ 0) :
    1 / (1 - p / q) = q / (q - p) := by
  rw [one_sub_div hq, one_div_div]

private lemma surj_pos {a b c d p q : ℝ} (hdet : a * d - b * c ≠ 0)
    (h : ∀ y ∈ Ioo p q, 0 < d - b * y ∧ 0 < a * y - c ∧ a * y - c < d - b * y) :
    ∀ y ∈ Ioo p q, ∃ x ∈ Ioo (0 : ℝ) 1, mobiusEval (mat2 a b c d) x = y := fun y hy ↦
  let ⟨h1, h2, h3⟩ := h y hy
  ⟨(a * y - c) / (d - b * y), ⟨div_pos h2 h1, (div_lt_one h1).mpr h3⟩,
    mobiusEval_mat2_inv a b c d y (ne_of_gt h1) hdet⟩

private lemma surj_neg {a b c d p q : ℝ} (hdet : a * d - b * c ≠ 0)
    (h : ∀ y ∈ Ioo p q, d - b * y < 0 ∧ a * y - c < 0 ∧ d - b * y < a * y - c) :
    ∀ y ∈ Ioo p q, ∃ x ∈ Ioo (0 : ℝ) 1, mobiusEval (mat2 a b c d) x = y := fun y hy ↦
  let ⟨h1, h2, h3⟩ := h y hy
  ⟨(a * y - c) / (d - b * y),
    ⟨div_pos_of_neg_of_neg h2 h1, (div_lt_iff_of_neg h1).mpr (by linarith)⟩,
    mobiusEval_mat2_inv a b c d y (ne_of_lt h1) hdet⟩

private lemma withDensity_Icc_congr_Ioo {f₁ f₂ : ℝ → ℝ≥0∞}
    (hf : ∀ x ∈ Ioo (0 : ℝ) 1, f₁ x = f₂ x) :
    (volume.restrict (Icc (0 : ℝ) 1)).withDensity f₁ =
      (volume.restrict (Icc (0 : ℝ) 1)).withDensity f₂ := by
  refine withDensity_congr_ae ?_
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
  exact ae_restrict_of_forall_mem measurableSet_Ioo hf

private lemma withDensity_pos_of_lower {h : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hlo : ∀ x ∈ Ioo (0 : ℝ) 1, c ≤ h x) :
    0 < ((volume.restrict (Icc (0 : ℝ) 1)).withDensity (fun x ↦ ENNReal.ofReal (h x)))
      (Icc 0 1) := by
  rw [withDensity_apply _ measurableSet_Icc, Measure.restrict_restrict measurableSet_Icc,
    inter_self]
  have hvol : volume (Ioo (0 : ℝ) 1) = 1 := by rw [Real.volume_Ioo]; norm_num
  have hle : ∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal c ≤
      ∫⁻ x in Icc (0 : ℝ) 1, ENNReal.ofReal (h x) :=
    (setLIntegral_mono' measurableSet_Ioo fun x hx ↦ ENNReal.ofReal_le_ofReal (hlo x hx)).trans
      (lintegral_mono_set Ioo_subset_Icc_self)
  calc (0 : ℝ≥0∞) < ENNReal.ofReal c := ENNReal.ofReal_pos.mpr hc
    _ = ∫⁻ _ in Ioo (0 : ℝ) 1, ENNReal.ofReal c := by rw [setLIntegral_const, hvol, mul_one]
    _ ≤ ∫⁻ x in Icc (0 : ℝ) 1, ENNReal.ofReal (h x) := hle

private lemma withDensity_lt_top_of_upper {h : ℝ → ℝ} {C : ℝ}
    (hhi : ∀ x ∈ Icc (0 : ℝ) 1, h x ≤ C) :
    ((volume.restrict (Icc (0 : ℝ) 1)).withDensity (fun x ↦ ENNReal.ofReal (h x)))
      (Icc 0 1) < ⊤ := by
  rw [withDensity_apply _ measurableSet_Icc, Measure.restrict_restrict measurableSet_Icc,
    inter_self]
  have hvol : volume (Icc (0 : ℝ) 1) = 1 := by rw [Real.volume_Icc]; norm_num
  calc ∫⁻ x in Icc (0 : ℝ) 1, ENNReal.ofReal (h x)
      ≤ ∫⁻ _ in Icc (0 : ℝ) 1, ENNReal.ofReal C :=
        setLIntegral_mono' measurableSet_Icc fun x hx ↦ ENNReal.ofReal_le_ofReal (hhi x hx)
    _ = ENNReal.ofReal C := by rw [setLIntegral_const, hvol, mul_one]
    _ < ⊤ := ENNReal.ofReal_lt_top

section Example1

/-- First piecewise fractional linear map $S$ in Example 1:
$S(x) = (1 - 2x)/(x + 1)$ for $x < 1/2$ and $S(x) = (3 - 3x)/(2 - x)$ for $x \ge 1/2$. -/
@[expose] noncomputable def example1S (x : ℝ) : ℝ :=
  if x < 1 / 2 then (1 - 2 * x) / (x + 1) else (3 - 3 * x) / (2 - x)

@[simp]
lemma example1S_def (x : ℝ) :
    example1S x = if x < 1 / 2 then (1 - 2 * x) / (x + 1) else (3 - 3 * x) / (2 - x) := rfl

lemma measurable_example1S : Measurable example1S := by
  rw [show example1S = fun x : ℝ ↦
      if x < 1 / 2 then (1 - 2 * x) / (x + 1) else (3 - 3 * x) / (2 - x)
    from funext example1S_def]
  exact Measurable.ite measurableSet_Iio
    ((measurable_const.sub (measurable_const.mul measurable_id)).div
      (measurable_id.add measurable_const))
    ((measurable_const.sub (measurable_const.mul measurable_id)).div
      (measurable_const.sub measurable_id))

/-- Second piecewise fractional linear map $T$ in Example 1:
$T(x) = (3 - 6x)/(3 - x)$ for $x < 1/2$ and $T(x) = (3 - 3x)/(2 - x)$ for $x \ge 1/2$. -/
@[expose] noncomputable def example1T (x : ℝ) : ℝ :=
  if x < 1 / 2 then (3 - 6 * x) / (3 - x) else (3 - 3 * x) / (2 - x)

@[simp]
lemma example1T_def (x : ℝ) :
    example1T x = if x < 1 / 2 then (3 - 6 * x) / (3 - x) else (3 - 3 * x) / (2 - x) := rfl

lemma measurable_example1T : Measurable example1T := by
  rw [show example1T = fun x : ℝ ↦
      if x < 1 / 2 then (3 - 6 * x) / (3 - x) else (3 - 3 * x) / (2 - x)
    from funext example1T_def]
  exact Measurable.ite measurableSet_Iio
    ((measurable_const.sub (measurable_const.mul measurable_id)).div
      (measurable_const.sub measurable_id))
    ((measurable_const.sub (measurable_const.mul measurable_id)).div
      (measurable_const.sub measurable_id))

/-- **Example 1 (composed inverse branches of $U = T \circ S$ and $Z = S \circ T$)**:
For $V_\alpha(x) = (1 - x)/(2 + x)$, $V_\beta(x) = (3 - 2x)/(3 - x)$,
$V_\gamma(x) = (3 - 3x)/(6 - x)$, and $V_\delta(x) = (3 - 2x)/(3 - x)$, the composed inverse
branches of $U$ are $V_{\alpha\gamma}, V_{\alpha\delta}, V_{\beta\gamma}, V_{\beta\delta}$
and those of $Z$ are $V_{\gamma\alpha}, V_{\gamma\beta}, V_{\delta\alpha}, V_{\delta\beta}$. -/
theorem example_1_branches (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    let Va : ℝ → ℝ := fun t ↦ (1 - t) / (2 + t)
    let Vb : ℝ → ℝ := fun t ↦ (3 - 2 * t) / (3 - t)
    let Vg : ℝ → ℝ := fun t ↦ (3 - 3 * t) / (6 - t)
    let Vd : ℝ → ℝ := fun t ↦ (3 - 2 * t) / (3 - t)
    Va (Vg x) = (3 + 2 * x) / (15 - 5 * x) ∧
    Va (Vd x) = x / (9 - 4 * x) ∧
    Vb (Vg x) = (4 + x) / 5 ∧
    Vb (Vd x) = (3 + x) / (6 - x) ∧
    Vg (Va x) = (3 + 6 * x) / (11 + 7 * x) ∧
    Vg (Vb x) = (3 * x) / (15 - 4 * x) ∧
    Vd (Va x) = (4 + 5 * x) / (5 + 4 * x) ∧
    Vd (Vb x) = (3 + x) / (6 - x) := by
  intro Va Vb Vg Vd
  dsimp only [Va, Vb, Vg, Vd]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (field_simp (discharger := linarith); ring)

/-- **Example 1 (natural dual conjugation)**: The four composed inverse branch matrices of
$U = T \circ S$ satisfy the natural dual matrix relation $\Psi(-2, 1, -1) M = M^T \Psi(-2, 1, -1)$
for $\psi(t) = (1 - t)/(-2 + t)$, which maps $B = [0, 1]$ onto the natural dual interval
$B^* = [-1/2, 0]$ ($\psi(0) = -1/2$, $\psi(1) = 0$). -/
theorem example_1_naturalDual :
    let M_ag : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ match i, j with | 0, 0 => 15 | 0, 1 => -5 | 1, 0 => 3 | 1, 1 => 2
    let M_ad : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ match i, j with | 0, 0 => 9 | 0, 1 => -4 | 1, 0 => 0 | 1, 1 => 1
    let M_bg : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ match i, j with | 0, 0 => 5 | 0, 1 => 0 | 1, 0 => 4 | 1, 1 => 1
    let M_bd : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ match i, j with | 0, 0 => 6 | 0, 1 => -1 | 1, 0 => 3 | 1, 1 => 1
    (∀ x : ℝ, mobiusEval M_ag x = (3 + 2 * x) / (15 - 5 * x) ∧
      mobiusEval M_ad x = x / (9 - 4 * x) ∧
      mobiusEval M_bg x = (4 + x) / 5 ∧
      mobiusEval M_bd x = (3 + x) / (6 - x)) ∧
    HasNaturalDualMat M_ag (-2) 1 (-1) ∧
    HasNaturalDualMat M_ad (-2) 1 (-1) ∧
    HasNaturalDualMat M_bg (-2) 1 (-1) ∧
    HasNaturalDualMat M_bd (-2) 1 (-1) ∧
    mobiusEval (symmMobiusMat (-2 : ℝ) 1 (-1)) 0 = -1 / 2 ∧
    mobiusEval (symmMobiusMat (-2 : ℝ) 1 (-1)) 1 = 0 := by
  intro M_ag M_ad M_bg M_bd
  refine ⟨fun x ↦ ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    first
    | (rw [hasNaturalDualMat_iff]; simp only [M_ag, M_ad, M_bg, M_bd, Matrix.of_apply]; norm_num)
    | (simp only [mobiusEval_symmMobiusMat]; norm_num)
    | (simp only [mobiusEval_def, M_ag, M_ad, M_bg, M_bd, Matrix.of_apply]; ring)

/-- **Example 1 (invariant densities of $U$ and $Z$)**:
For $x \in [0, 1]$, $h(x) = 1/(2 - x)$ satisfies Kuzmin's equation for the four-branch map
$U = T \circ S$, the pushforward formula gives
$g(x) = h(V_\alpha(x)) \omega_\alpha(x) + h(V_\beta(x)) \omega_\beta(x) =
\frac{1}{1 + x} - \frac{1}{2 + x} + \frac{1}{3 - x}$, and $g(x)$ satisfies Kuzmin's equation
for the four-branch map $Z = S \circ T$. -/
theorem example_1_densities (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    let h : ℝ → ℝ := fun t ↦ 1 / (2 - t)
    let g : ℝ → ℝ := fun t ↦ 1 / (1 + t) - 1 / (2 + t) + 1 / (3 - t)
    h ((3 + 2 * x) / (15 - 5 * x)) * (45 / (15 - 5 * x) ^ 2) +
      h (x / (9 - 4 * x)) * (9 / (9 - 4 * x) ^ 2) +
      h ((4 + x) / 5) * (1 / 5) +
      h ((3 + x) / (6 - x)) * (9 / (6 - x) ^ 2) = h x ∧
    h ((1 - x) / (2 + x)) * (3 / (2 + x) ^ 2) +
      h ((3 - 2 * x) / (3 - x)) * (3 / (3 - x) ^ 2) = g x ∧
    g ((3 + 6 * x) / (11 + 7 * x)) * (45 / (11 + 7 * x) ^ 2) +
      g ((3 * x) / (15 - 4 * x)) * (45 / (15 - 4 * x) ^ 2) +
      g ((4 + 5 * x) / (5 + 4 * x)) * (9 / (5 + 4 * x) ^ 2) +
      g ((3 + x) / (6 - x)) * (9 / (6 - x) ^ 2) = g x := by
  intro h g
  dsimp only [h, g]
  refine ⟨?_, ?_, ?_⟩
  · field_simp (discharger := linarith); ring
  · field_simp (discharger := linarith); ring
  · have t1 : (1 / (1 + (3 + 6 * x) / (11 + 7 * x)) -
          1 / (2 + (3 + 6 * x) / (11 + 7 * x)) +
          1 / (3 - (3 + 6 * x) / (11 + 7 * x))) * (45 / (11 + 7 * x) ^ 2) =
        45 / ((14 + 13 * x) * (11 + 7 * x)) - 9 / ((5 + 4 * x) * (11 + 7 * x)) +
          3 / ((2 + x) * (11 + 7 * x)) := by
      field_simp (discharger := linarith); ring
    have t2 : (1 / (1 + 3 * x / (15 - 4 * x)) -
          1 / (2 + 3 * x / (15 - 4 * x)) +
          1 / (3 - 3 * x / (15 - 4 * x))) * (45 / (15 - 4 * x) ^ 2) =
        45 / ((15 - x) * (15 - 4 * x)) - 9 / ((6 - x) * (15 - 4 * x)) +
          3 / ((3 - x) * (15 - 4 * x)) := by
      field_simp (discharger := linarith); ring
    have t3 : (1 / (1 + (4 + 5 * x) / (5 + 4 * x)) -
          1 / (2 + (4 + 5 * x) / (5 + 4 * x)) +
          1 / (3 - (4 + 5 * x) / (5 + 4 * x))) * (9 / (5 + 4 * x) ^ 2) =
        1 / ((1 + x) * (5 + 4 * x)) - 9 / ((14 + 13 * x) * (5 + 4 * x)) +
          9 / ((11 + 7 * x) * (5 + 4 * x)) := by
      field_simp (discharger := linarith); ring
    have t4 : (1 / (1 + (3 + x) / (6 - x)) -
          1 / (2 + (3 + x) / (6 - x)) +
          1 / (3 - (3 + x) / (6 - x))) * (9 / (6 - x) ^ 2) =
        1 / (6 - x) - 9 / ((15 - x) * (6 - x)) + 9 / ((15 - 4 * x) * (6 - x)) := by
      field_simp (discharger := linarith); ring
    rw [t1, t2, t3, t4]
    have c1 : 45 / ((14 + 13 * x) * (11 + 7 * x)) - 9 / ((14 + 13 * x) * (5 + 4 * x)) =
        9 / ((11 + 7 * x) * (5 + 4 * x)) := by field_simp (discharger := linarith); ring
    have c2 : 45 / ((15 - x) * (15 - 4 * x)) - 9 / ((15 - x) * (6 - x)) =
        9 / ((15 - 4 * x) * (6 - x)) := by field_simp (discharger := linarith); ring
    have pA : 3 / ((2 + x) * (11 + 7 * x)) + 9 / ((11 + 7 * x) * (5 + 4 * x)) +
        1 / ((1 + x) * (5 + 4 * x)) = 1 / (1 + x) - 1 / (2 + x) := by
      field_simp (discharger := linarith); ring
    have pB : 3 / ((3 - x) * (15 - 4 * x)) + 1 / (6 - x) +
        9 / ((15 - 4 * x) * (6 - x)) = 1 / (3 - x) := by
      field_simp (discharger := linarith); ring
    linear_combination c1 + c2 + pA + pB

/-- **Example 1 (natural dual density)**: On the natural dual interval $B^* = [-1/2, 0]$,
`dualIntervalDensity (-1 / 2) 0 x = 1 / (2 - x)` for $x \neq 2$. -/
theorem example_1_dualIntervalDensity {x : ℝ} (hx : x ≠ 2) :
    dualIntervalDensity (-1 / 2) 0 x = 1 / (2 - x) := by
  have h2x : 2 - x ≠ 0 := sub_ne_zero.mpr hx.symm
  have hden : 1 + (-1 / 2 : ℝ) * x ≠ 0 := fun h0 ↦ h2x (by linarith)
  rw [dualIntervalDensity_def, div_sub_div _ _ (by norm_num) hden,
    div_eq_div_iff (mul_ne_zero (by norm_num) hden) h2x]
  ring

private lemma example1T_vd {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    example1T ((3 - 2 * x) / (3 - x)) = x := by
  have hge : ¬ (3 - 2 * x) / (3 - x) < 1 / 2 := by
    rw [not_lt, le_div_iff₀ (by linarith [hx.2])]; linarith [hx.2]
  rw [example1T_def]; simp only [hge, ↓reduceIte]
  exact mobius_comp_rat (3 - 2 * x) (3 - x) (show 3 - x ≠ 0 by linarith [hx.2])
    (a := 3) (b := -3) (c := 2) (d := -1) (by ring) (by ring) (by intro h0; linarith) (by ring)

private lemma example1T_vg {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    example1T ((3 - 3 * x) / (6 - x)) = x := by
  have hlt : (3 - 3 * x) / (6 - x) < 1 / 2 := by
    rw [div_lt_iff₀ (by linarith [hx.2])]; linarith [hx.1]
  rw [example1T_def]; simp only [hlt, ↓reduceIte]
  exact mobius_comp_rat (3 - 3 * x) (6 - x) (show 6 - x ≠ 0 by linarith [hx.2])
    (a := 3) (b := -6) (c := 3) (d := -1) (by ring) (by ring) (by intro h0; linarith) (by ring)

private lemma example1S_branch0 : ∀ x ∈ Ioo (0 : ℝ) 1,
    mobiusEval (mat2 2 1 1 (-1)) x ∈ Ioo 0 (1 / 2) ∧
      example1S (mobiusEval (mat2 2 1 1 (-1)) x) = x := fun x hx ↦ by
  rw [mobiusEval_mat2]
  have hden : 0 < 2 + 1 * x := by linarith [hx.1]
  have hlt : (1 + -1 * x) / (2 + 1 * x) < 1 / 2 := by rw [div_lt_iff₀ hden]; linarith [hx.1]
  refine ⟨⟨div_pos (by linarith [hx.2]) hden, hlt⟩, ?_⟩
  rw [example1S_def]; simp only [hlt, ↓reduceIte]
  exact mobius_comp_rat (1 + -1 * x) (2 + 1 * x) (ne_of_gt hden)
    (a := 1) (b := -2) (c := 1) (d := 1) (by ring) (by ring) (by intro h0; linarith) (by ring)

private lemma example1S_branch1 : ∀ x ∈ Ioo (0 : ℝ) 1,
    mobiusEval (mat2 3 (-1) 3 (-2)) x ∈ Ioo (1 / 2) 1 ∧
      example1S (mobiusEval (mat2 3 (-1) 3 (-2)) x) = x := fun x hx ↦ by
  rw [mobiusEval_mat2]
  have hden : 0 < 3 + -1 * x := by linarith [hx.2]
  have hgt : 1 / 2 < (3 + -2 * x) / (3 + -1 * x) := by rw [lt_div_iff₀ hden]; linarith [hx.2]
  refine ⟨⟨hgt, by rw [div_lt_one hden]; linarith [hx.1]⟩, ?_⟩
  rw [example1S_def]; simp only [not_lt.mpr (le_of_lt hgt), ↓reduceIte]
  exact mobius_comp_rat (3 + -2 * x) (3 + -1 * x) (ne_of_gt hden)
    (a := 3) (b := -3) (c := 2) (d := -1) (by ring) (by ring) (by intro h0; linarith) (by ring)

private lemma example1S_surj0 :
    ∀ y ∈ Ioo (0 : ℝ) (1 / 2), ∃ x ∈ Ioo (0 : ℝ) 1, mobiusEval (mat2 2 1 1 (-1)) x = y :=
  surj_neg (by norm_num) fun _ hy ↦ ⟨by linarith [hy.1], by linarith [hy.2], by linarith [hy.1]⟩

private lemma example1S_surj1 :
    ∀ y ∈ Ioo (1 / 2 : ℝ) 1, ∃ x ∈ Ioo (0 : ℝ) 1, mobiusEval (mat2 3 (-1) 3 (-2)) x = y :=
  surj_neg (by norm_num) fun _ hy ↦ ⟨by linarith [hy.2], by linarith [hy.2], by linarith [hy.1]⟩

private lemma example1S_den0 :
    ∀ x ∈ Ioo (0 : ℝ) 1, mat2 2 1 1 (-1) 0 0 + mat2 2 1 1 (-1) 0 1 * x ≠ 0 :=
  fun x hx ↦ by rw [mat2_den]; linarith [hx.1]

private lemma example1S_den1 :
    ∀ x ∈ Ioo (0 : ℝ) 1, mat2 3 (-1) 3 (-2) 0 0 + mat2 3 (-1) 3 (-2) 0 1 * x ≠ 0 :=
  fun x hx ↦ by rw [mat2_den]; linarith [hx.2]

private lemma example1_pushDensity_eq :
    (volume.restrict (Icc (0 : ℝ) 1)).withDensity (fun x ↦ ENNReal.ofReal
      ((1 / (2 - mobiusEval (mat2 2 1 1 (-1)) x)) * mobiusJacobian (mat2 2 1 1 (-1)) x +
       (1 / (2 - mobiusEval (mat2 3 (-1) 3 (-2)) x)) *
         mobiusJacobian (mat2 3 (-1) 3 (-2)) x)) =
      (volume.restrict (Icc (0 : ℝ) 1)).withDensity
        (fun x ↦ ENNReal.ofReal (1 / (1 + x) - 1 / (2 + x) + 1 / (3 - x))) := by
  refine withDensity_Icc_congr_Ioo fun x hx ↦ ?_
  rw [mobiusEval_mat2, mobiusEval_mat2, mobiusJacobian_mat2, mobiusJacobian_mat2]
  have halg := (example_1_densities x hx.1.le hx.2.le).2.1
  dsimp only at halg
  rw [show (1 + -1 * x) / (2 + 1 * x) = (1 - x) / (2 + x) by ring,
    show (3 + -2 * x) / (3 + -1 * x) = (3 - 2 * x) / (3 - x) by ring,
    show |2 * (-1 : ℝ) - 1 * 1| / (2 + 1 * x) ^ 2 = 3 / (2 + x) ^ 2 by norm_num,
    show |3 * (-2 : ℝ) - (-1) * 3| / (3 + -1 * x) ^ 2 = 3 / (3 - x) ^ 2 by norm_num; ring, halg]

private lemma example1_mapS :
    Measure.map example1S
        ((volume.restrict (Icc (0 : ℝ) 1)).withDensity (fun x ↦ ENNReal.ofReal (1 / (2 - x)))) =
      (volume.restrict (Icc (0 : ℝ) 1)).withDensity
        (fun x ↦ ENNReal.ofReal (1 / (1 + x) - 1 / (2 + x) + 1 / (3 - x))) := by
  rw [withDensity_map_twoBranch example1S (mat2 2 1 1 (-1)) (mat2 3 (-1) 3 (-2))
    (p := (1 / 2 : ℝ)) (fun x ↦ 1 / (2 - x)) (by norm_num) (by norm_num) measurable_example1S
    (measurable_const.div (measurable_const.sub measurable_id))
    (fun x hx ↦ div_nonneg zero_le_one (by linarith [hx.2]))
    example1S_branch0 example1S_branch1 example1S_surj0 example1S_surj1
    example1S_den0 example1S_den1, example1_pushDensity_eq]

private lemma example1_TS :
    MeasurePreserving (example1T ∘ example1S)
      ((volume.restrict (Icc (0 : ℝ) 1)).withDensity (fun x ↦ ENNReal.ofReal (1 / (2 - x))))
      ((volume.restrict (Icc (0 : ℝ) 1)).withDensity (fun x ↦ ENNReal.ofReal (1 / (2 - x)))) := by
  refine measurePreserving_of_kuzmin_fourBranch (example1T ∘ example1S)
    (mat2 9 (-4) 0 1) (mat2 15 (-5) 3 2) (mat2 6 (-1) 3 1) (mat2 5 0 4 1)
    (p₁ := (1 / 5 : ℝ)) (p₂ := (1 / 2 : ℝ)) (p₃ := (4 / 5 : ℝ))
    (fun x ↦ 1 / (2 - x)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (measurable_example1T.comp measurable_example1S)
    (measurable_const.div (measurable_const.sub measurable_id))
    (fun x hx ↦ div_nonneg zero_le_one (by linarith [hx.2]))
    (fun x hx ↦ by
      rw [mobiusEval_mat2]; have hden : 0 < 9 + -4 * x := by linarith [hx.2]
      have hmem : (0 + 1 * x) / (9 + -4 * x) ∈ Ioo 0 (1 / 5) :=
        ⟨div_pos (by linarith [hx.1]) hden, by rw [div_lt_iff₀ hden]; linarith [hx.2]⟩
      refine ⟨hmem, ?_⟩
      rw [Function.comp_apply, show example1S ((0 + 1 * x) / (9 + -4 * x)) =
          (3 - 2 * x) / (3 - x) by
        rw [example1S_def]
        simp only [show (0 + 1 * x) / (9 + -4 * x) < 1 / 2 by linarith [hmem.2], ↓reduceIte]
        refine mobius_comp_rat (0 + 1 * x) (9 + -4 * x) (ne_of_gt hden)
          (a := 1) (b := -2) (c := 1) (d := 1) (by ring) (by ring) (by linarith [hx.2]) ?_
        rw [div_mul_eq_mul_div, eq_div_iff (by linarith [hx.2])]; ring, example1T_vd hx])
    (fun x hx ↦ by
      rw [mobiusEval_mat2]
      have hden : 0 < 15 + -5 * x := by linarith [hx.2]
      have hmem : (3 + 2 * x) / (15 + -5 * x) ∈ Ioo (1 / 5) (1 / 2) :=
        ⟨by rw [lt_div_iff₀ hden]; linarith [hx.1], by rw [div_lt_iff₀ hden]; linarith [hx.2]⟩
      refine ⟨hmem, ?_⟩
      rw [Function.comp_apply, show example1S ((3 + 2 * x) / (15 + -5 * x)) =
          (3 - 3 * x) / (6 - x) by
        rw [example1S_def]; simp only [hmem.2, ↓reduceIte]
        refine mobius_comp_rat (3 + 2 * x) (15 + -5 * x) (ne_of_gt hden)
          (a := 1) (b := -2) (c := 1) (d := 1) (by ring) (by ring) (by linarith [hx.2]) ?_
        rw [div_mul_eq_mul_div, eq_div_iff (by linarith [hx.2])]; ring, example1T_vg hx])
    (fun x hx ↦ by
      rw [mobiusEval_mat2]
      have hden : 0 < 6 + -1 * x := by linarith [hx.2]
      have hmem : (3 + 1 * x) / (6 + -1 * x) ∈ Ioo (1 / 2) (4 / 5) :=
        ⟨by rw [lt_div_iff₀ hden]; linarith [hx.1], by rw [div_lt_iff₀ hden]; linarith [hx.2]⟩
      refine ⟨hmem, ?_⟩
      rw [Function.comp_apply, show example1S ((3 + 1 * x) / (6 + -1 * x)) =
          (3 - 2 * x) / (3 - x) by
        rw [example1S_def]; simp only [not_lt.mpr (le_of_lt hmem.1), ↓reduceIte]
        refine mobius_comp_rat (3 + 1 * x) (6 + -1 * x) (ne_of_gt hden)
          (a := 3) (b := -3) (c := 2) (d := -1) (by ring) (by ring) (by linarith [hx.2]) ?_
        rw [div_mul_eq_mul_div, eq_div_iff (by linarith [hx.2])]; ring, example1T_vd hx])
    (fun x hx ↦ by
      rw [mobiusEval_mat2]
      have h4 : (4 + 1 * x) / (5 + 0 * x) = (4 + x) / 5 := by ring
      have hmem : (4 + 1 * x) / (5 + 0 * x) ∈ Ioo (4 / 5) 1 := by
        rw [h4]; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
      refine ⟨hmem, ?_⟩
      rw [Function.comp_apply, show example1S ((4 + 1 * x) / (5 + 0 * x)) =
          (3 - 3 * x) / (6 - x) by
        rw [example1S_def, h4]
        simp only [show ¬ (4 + x) / 5 < 1 / 2 by linarith [hx.1], ↓reduceIte]
        refine mobius_comp_rat (4 + x) 5 (by norm_num)
          (a := 3) (b := -3) (c := 2) (d := -1) (by ring) (by ring) (by linarith [hx.2]) ?_
        rw [div_mul_eq_mul_div, eq_div_iff (by linarith [hx.2])]; ring, example1T_vg hx])
    (surj_pos (by norm_num) fun _ hy ↦ ⟨by linarith [hy.1], by linarith [hy.1], by linarith [hy.2]⟩)
    (surj_pos (by norm_num) fun _ hy ↦ ⟨by linarith [hy.1], by linarith [hy.1], by linarith [hy.2]⟩)
    (surj_pos (by norm_num) fun _ hy ↦ ⟨by linarith [hy.1], by linarith [hy.1], by linarith [hy.2]⟩)
    (surj_pos (by norm_num) fun _ hy ↦ ⟨by norm_num, by linarith [hy.1], by linarith [hy.2]⟩)
    (fun x hx ↦ by rw [mat2_den]; linarith [hx.2]) (fun x hx ↦ by rw [mat2_den]; linarith [hx.2])
    (fun x hx ↦ by rw [mat2_den]; linarith [hx.2]) (fun _ _ ↦ by rw [mat2_den]; norm_num)
    (fun x hx ↦ by
      rw [mobiusEval_mat2, mobiusEval_mat2, mobiusEval_mat2, mobiusEval_mat2,
        mobiusJacobian_mat2, mobiusJacobian_mat2, mobiusJacobian_mat2, mobiusJacobian_mat2]
      have halg := (example_1_densities x hx.1.le hx.2.le).1
      dsimp only at halg
      rw [show (0 + 1 * x) / (9 + -4 * x) = x / (9 - 4 * x) by ring,
        show (3 + 2 * x) / (15 + -5 * x) = (3 + 2 * x) / (15 - 5 * x) by ring,
        show (3 + 1 * x) / (6 + -1 * x) = (3 + x) / (6 - x) by ring,
        show (4 + 1 * x) / (5 + 0 * x) = (4 + x) / 5 by ring,
        show |9 * (1 : ℝ) - (-4) * 0| / (9 + -4 * x) ^ 2 = 9 / (9 - 4 * x) ^ 2 by norm_num; ring,
        show |15 * (2 : ℝ) - (-5) * 3| / (15 + -5 * x) ^ 2 =
          45 / (15 - 5 * x) ^ 2 by norm_num; ring,
        show |6 * (1 : ℝ) - (-1) * 3| / (6 + -1 * x) ^ 2 = 9 / (6 - x) ^ 2 by norm_num; ring,
        show |5 * (1 : ℝ) - 0 * 4| / (5 + 0 * x) ^ 2 = 1 / 5 by norm_num]
      linear_combination halg)

/-- **Example 1 (measure-preserving maps on $[0, 1]$)**:
The measures $\mu_U$ with density $h_1(x) = 1/(2 - x)$ and $\mu_Z$ with density
$g_1(x) = 1/(1 + x) - 1/(2 + x) + 1/(3 - x)$ on $[0, 1]$ are positive and finite,
$S_* \mu_U = \mu_Z$, $U = T \circ S$ preserves $\mu_U$, and $Z = S \circ T$ preserves
$\mu_Z$. -/
theorem example_1_measurePreserving :
    let h₁ : ℝ → ℝ := fun x ↦ 1 / (2 - x)
    let g₁ : ℝ → ℝ := fun x ↦ 1 / (1 + x) - 1 / (2 + x) + 1 / (3 - x)
    let μU := (volume.restrict (Icc (0 : ℝ) 1)).withDensity (fun x ↦ ENNReal.ofReal (h₁ x))
    let μZ := (volume.restrict (Icc (0 : ℝ) 1)).withDensity (fun x ↦ ENNReal.ofReal (g₁ x))
    (0 < μU (Icc 0 1) ∧ μU (Icc 0 1) < ⊤) ∧
    (0 < μZ (Icc 0 1) ∧ μZ (Icc 0 1) < ⊤) ∧
    Measure.map example1S μU = μZ ∧
    MeasurePreserving (example1T ∘ example1S) μU μU ∧
    MeasurePreserving (example1S ∘ example1T) μZ μZ := by
  intro h₁ g₁ μU μZ
  have hμU_pos : 0 < μU (Icc 0 1) :=
    withDensity_pos_of_lower (c := 1 / 2) (by norm_num) fun x hx ↦ by
      dsimp [h₁]; rw [le_div_iff₀ (by linarith [hx.2])]; linarith [hx.1]
  have hμU_fin : μU (Icc 0 1) < ⊤ :=
    withDensity_lt_top_of_upper (C := 1) fun x hx ↦ by
      dsimp [h₁]; rw [div_le_one (by linarith [hx.2])]; linarith [hx.2]
  have hμZ_pos : 0 < μZ (Icc 0 1) :=
    withDensity_pos_of_lower (c := 1 / 2) (by norm_num) fun x hx ↦ by
      dsimp [g₁]
      have hd1 : 0 < 1 + x := by linarith [hx.1]
      have hd2 : 0 < 2 + x := by linarith [hx.1]
      rw [div_sub_div _ _ (ne_of_gt hd1) (ne_of_gt hd2)]
      have ha : 1 / 6 ≤ (1 * (2 + x) - (1 + x) * 1) / ((1 + x) * (2 + x)) := by
        rw [le_div_iff₀ (mul_pos hd1 hd2)]; nlinarith [hx.1, hx.2]
      have hb : 1 / 3 < 1 / (3 - x) := by rw [lt_div_iff₀ (by linarith [hx.2])]; linarith [hx.1]
      linarith
  have hμZ_fin : μZ (Icc 0 1) < ⊤ :=
    withDensity_lt_top_of_upper (C := 2) fun x hx ↦ by
      dsimp [g₁]
      have h1 : 1 / (1 + x) ≤ 1 := by rw [div_le_one (by linarith [hx.1])]; linarith [hx.1]
      have h2 : 0 ≤ 1 / (2 + x) := div_nonneg zero_le_one (by linarith [hx.1])
      have h3 : 1 / (3 - x) ≤ 1 := by rw [div_le_one (by linarith [hx.2])]; linarith [hx.2]
      linarith
  have hST : MeasurePreserving (example1S ∘ example1T) μZ μZ := by
    have hswap := measurePreserving_comp_swap_twoBranch example1S example1T
      (mat2 2 1 1 (-1)) (mat2 3 (-1) 3 (-2)) (p := (1 / 2 : ℝ)) (fun x ↦ 1 / (2 - x))
      (by norm_num) (by norm_num) measurable_example1S measurable_example1T
      (measurable_const.div (measurable_const.sub measurable_id))
      (fun x hx ↦ div_nonneg zero_le_one (by linarith [hx.2]))
      example1S_branch0 example1S_branch1 example1S_surj0 example1S_surj1
      example1S_den0 example1S_den1 example1_TS
    simpa only [example1_pushDensity_eq] using hswap
  exact ⟨⟨hμU_pos, hμU_fin⟩, ⟨hμZ_pos, hμZ_fin⟩, example1_mapS, example1_TS, hST⟩

end Example1

section Example2

/-- First piecewise fractional linear map $S$ in Example 2:
$S(x) = x/(1 - x)$ for $x < 1/2$ and $S(x) = 2 - 1/x$ for $x \ge 1/2$. -/
@[expose] noncomputable def example2S (x : ℝ) : ℝ :=
  if x < 1 / 2 then x / (1 - x) else 2 - 1 / x

@[simp]
lemma example2S_def (x : ℝ) :
    example2S x = if x < 1 / 2 then x / (1 - x) else 2 - 1 / x := rfl

lemma measurable_example2S : Measurable example2S := by
  have heq : example2S = fun x : ℝ ↦ if x < 1 / 2 then x / (1 - x) else 2 - 1 / x :=
    funext example2S_def
  rw [heq]
  exact Measurable.ite measurableSet_Iio
    (measurable_id.div (measurable_const.sub measurable_id))
    (measurable_const.sub (measurable_const.div measurable_id))

/-- Second piecewise fractional linear map $T$ in Example 2:
$T(x) = 3x/(1 + x)$ for $x < 1/2$ and $T(x) = 2 - 1/x$ for $x \ge 1/2$. -/
@[expose] noncomputable def example2T (x : ℝ) : ℝ :=
  if x < 1 / 2 then 3 * x / (1 + x) else 2 - 1 / x

@[simp]
lemma example2T_def (x : ℝ) :
    example2T x = if x < 1 / 2 then 3 * x / (1 + x) else 2 - 1 / x := rfl

lemma measurable_example2T : Measurable example2T := by
  have heq : example2T = fun x : ℝ ↦ if x < 1 / 2 then 3 * x / (1 + x) else 2 - 1 / x :=
    funext example2T_def
  rw [heq]
  exact Measurable.ite measurableSet_Iio
    ((measurable_const.mul measurable_id).div (measurable_const.add measurable_id))
    (measurable_const.sub (measurable_const.div measurable_id))

/-- **Example 2**: With $V_\alpha(x) = x/(1 + x)$, $V_\beta(x) = 1/(2 - x)$,
$V_\gamma(x) = x/(3 - x)$, and $V_\delta(x) = 1/(2 - x)$, the map $U = T \circ S$ has invariant
density $h(x) = 1/(1 - x)$ and $Z = S \circ T$ has invariant density
$g(x) = h(V_\alpha(x))\omega_\alpha(x) + h(V_\beta(x))\omega_\beta(x) =
\frac{1}{1 + x} + \frac{1}{1 - x} - \frac{1}{2 - x}$. -/
theorem example_2_densities (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x < 1) :
    let Va : ℝ → ℝ := fun t ↦ t / (1 + t)
    let Vb : ℝ → ℝ := fun t ↦ 1 / (2 - t)
    let Vg : ℝ → ℝ := fun t ↦ t / (3 - t)
    let Vd : ℝ → ℝ := fun t ↦ 1 / (2 - t)
    let h : ℝ → ℝ := fun t ↦ 1 / (1 - t)
    let g : ℝ → ℝ := fun t ↦ 1 / (1 + t) + 1 / (1 - t) - 1 / (2 - t)
    h (Va (Vg x)) * (3 / (3 - x) ^ 2) * (1 / (1 + Vg x) ^ 2) +
      h (Va (Vd x)) * (1 / (2 - x) ^ 2) * (1 / (1 + Vd x) ^ 2) +
      h (Vb (Vg x)) * (3 / (3 - x) ^ 2) * (1 / (2 - Vg x) ^ 2) +
      h (Vb (Vd x)) * (1 / (2 - x) ^ 2) * (1 / (2 - Vd x) ^ 2) = h x ∧
    h (Va x) * (1 / (1 + x) ^ 2) + h (Vb x) * (1 / (2 - x) ^ 2) = g x := by
  intro Va Vb Vg Vd h g
  dsimp only [Va, Vb, Vg, Vd, h, g]
  refine ⟨?_, ?_⟩ <;> (field_simp (discharger := linarith); ring)

/-- **Example 2 (Kuzmin verification for $Z = S \circ T$)**: With $V_\alpha(x) = x/(1 + x)$,
$V_\beta(x) = 1/(2 - x)$, $V_\gamma(x) = x/(3 - x)$, and $V_\delta(x) = 1/(2 - x)$, the four
composed inverse branches of $Z = S \circ T$ are $V_{\gamma\alpha}(x) = x/(3 + 2x)$,
$V_{\gamma\beta}(x) = 1/(5 - 3x)$, $V_{\delta\alpha}(x) = (1 + x)/(2 + x)$, and
$V_{\delta\beta}(x) = (2 - x)/(3 - 2x)$, and $g(x) = \frac{1}{1 + x} + \frac{1}{1 - x} -
\frac{1}{2 - x}$ satisfies Kuzmin's equation for $Z$. -/
theorem example_2_kuzmin_Z (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x < 1) :
    let Va : ℝ → ℝ := fun t ↦ t / (1 + t)
    let Vb : ℝ → ℝ := fun t ↦ 1 / (2 - t)
    let Vg : ℝ → ℝ := fun t ↦ t / (3 - t)
    let Vd : ℝ → ℝ := fun t ↦ 1 / (2 - t)
    let g : ℝ → ℝ := fun t ↦ 1 / (1 + t) + 1 / (1 - t) - 1 / (2 - t)
    Vg (Va x) = x / (3 + 2 * x) ∧
    Vg (Vb x) = 1 / (5 - 3 * x) ∧
    Vd (Va x) = (1 + x) / (2 + x) ∧
    Vd (Vb x) = (2 - x) / (3 - 2 * x) ∧
    g (x / (3 + 2 * x)) * (3 / (3 + 2 * x) ^ 2) +
      g (1 / (5 - 3 * x)) * (3 / (5 - 3 * x) ^ 2) +
      g ((1 + x) / (2 + x)) * (1 / (2 + x) ^ 2) +
      g ((2 - x) / (3 - 2 * x)) * (1 / (3 - 2 * x) ^ 2) = g x := by
  intro Va Vb Vg Vd g
  dsimp only [Va, Vb, Vg, Vd, g]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · field_simp (discharger := linarith); ring
  · field_simp (discharger := linarith); ring
  · field_simp (discharger := linarith); ring
  · field_simp (discharger := linarith); ring
  · have t1 : (1 / (1 + x / (3 + 2 * x)) + 1 / (1 - x / (3 + 2 * x)) -
          1 / (2 - x / (3 + 2 * x))) * (3 / (3 + 2 * x) ^ 2) =
        1 / ((1 + x) * (3 + 2 * x)) + 3 / ((3 + x) * (3 + 2 * x)) -
          1 / ((2 + x) * (3 + 2 * x)) := by field_simp (discharger := linarith); ring
    have t2 : (1 / (1 + 1 / (5 - 3 * x)) + 1 / (1 - 1 / (5 - 3 * x)) -
          1 / (2 - 1 / (5 - 3 * x))) * (3 / (5 - 3 * x) ^ 2) =
        1 / ((2 - x) * (5 - 3 * x)) + 3 / ((4 - 3 * x) * (5 - 3 * x)) -
          1 / ((3 - 2 * x) * (5 - 3 * x)) := by field_simp (discharger := linarith); ring
    have t3 : (1 / (1 + (1 + x) / (2 + x)) + 1 / (1 - (1 + x) / (2 + x)) -
          1 / (2 - (1 + x) / (2 + x))) * (1 / (2 + x) ^ 2) =
        1 / ((2 + x) * (3 + 2 * x)) + 1 / (2 + x) - 1 / ((2 + x) * (3 + x)) := by
      field_simp (discharger := linarith); ring
    have t4 : (1 / (1 + (2 - x) / (3 - 2 * x)) + 1 / (1 - (2 - x) / (3 - 2 * x)) -
          1 / (2 - (2 - x) / (3 - 2 * x))) * (1 / (3 - 2 * x) ^ 2) =
        1 / ((3 - 2 * x) * (5 - 3 * x)) + 1 / ((1 - x) * (3 - 2 * x)) -
          1 / ((3 - 2 * x) * (4 - 3 * x)) := by field_simp (discharger := linarith); ring
    have p1 : 3 / ((3 + x) * (3 + 2 * x)) - 1 / ((2 + x) * (3 + x)) +
        1 / ((1 + x) * (3 + 2 * x)) + 1 / (2 + x) = 1 / (1 + x) := by
      field_simp (discharger := linarith); ring
    have p2 : 3 / ((4 - 3 * x) * (5 - 3 * x)) - 1 / ((3 - 2 * x) * (4 - 3 * x)) +
        1 / ((2 - x) * (5 - 3 * x)) + 1 / ((1 - x) * (3 - 2 * x)) =
        1 / (1 - x) - 1 / (2 - x) := by field_simp (discharger := linarith); ring
    rw [t1, t2, t3, t4]; linear_combination p1 + p2

private lemma example2T_vg {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    example2T (x / (3 - x)) = x := by
  have hlt : x / (3 - x) < 1 / 2 := by rw [div_lt_iff₀ (by linarith [hx.2])]; linarith [hx.2]
  rw [example2T_def]; simp only [hlt, ↓reduceIte]
  exact mobius_comp_rat x (3 - x) (show 3 - x ≠ 0 by linarith [hx.2])
    (a := 0) (b := 3) (c := 1) (d := 1) (by ring) (by ring) (by intro h0; linarith) (by ring)

private lemma example2T_vd {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    example2T (1 / (2 - x)) = x := by
  have hge : ¬ 1 / (2 - x) < 1 / 2 := by
    rw [not_lt, le_div_iff₀ (by linarith [hx.2])]; linarith [hx.1]
  rw [example2T_def]; simp only [hge, ↓reduceIte, one_div_one_div]; ring

private lemma example2_mapS :
    Measure.map example2S
        ((volume.restrict (Icc (0 : ℝ) 1)).withDensity (fun x ↦ ENNReal.ofReal (1 / (1 - x)))) =
      (volume.restrict (Icc (0 : ℝ) 1)).withDensity
        (fun x ↦ ENNReal.ofReal (1 / (1 + x) + 1 / (1 - x) - 1 / (2 - x))) := by
  have hwd := withDensity_map_twoBranch example2S (mat2 1 1 0 1) (mat2 2 (-1) 1 0)
    (p := (1 / 2 : ℝ)) (fun x ↦ 1 / (1 - x)) (by norm_num) (by norm_num) measurable_example2S
    (measurable_const.div (measurable_const.sub measurable_id))
    (fun x hx ↦ div_nonneg zero_le_one (sub_nonneg.mpr hx.2))
    (fun x hx ↦ by
      rw [mobiusEval_mat2, show (0 + 1 * x) / (1 + 1 * x) = x / (1 + x) by ring]
      have hden : 0 < 1 + x := by linarith [hx.1]
      have hlt : x / (1 + x) < 1 / 2 := by rw [div_lt_iff₀ hden]; linarith [hx.2]
      refine ⟨⟨div_pos hx.1 hden, hlt⟩, ?_⟩
      rw [example2S_def]; simp only [hlt, ↓reduceIte]
      exact mobius_comp_rat x (1 + x) (ne_of_gt hden)
        (a := 0) (b := 1) (c := 1) (d := -1) (by ring) (by ring) (by intro h0; linarith) (by ring))
    (fun x hx ↦ by
      rw [mobiusEval_mat2, show (1 + 0 * x) / (2 + -1 * x) = 1 / (2 - x) by ring]
      have hden : 0 < 2 - x := by linarith [hx.2]
      have hgt : 1 / 2 < 1 / (2 - x) := by rw [lt_div_iff₀ hden]; linarith [hx.1]
      refine ⟨⟨hgt, by rw [div_lt_one hden]; linarith [hx.2]⟩, ?_⟩
      rw [example2S_def]; simp only [not_lt.mpr (le_of_lt hgt), ↓reduceIte, one_div_one_div]; ring)
    (surj_pos (by norm_num) fun _ hy ↦ ⟨by linarith [hy.2], by linarith [hy.1], by linarith [hy.2]⟩)
    (surj_pos (by norm_num) fun _ hy ↦ ⟨by linarith [hy.1], by linarith [hy.1], by linarith [hy.2]⟩)
    (fun x hx ↦ by rw [mat2_den]; linarith [hx.1])
    (fun x hx ↦ by rw [mat2_den]; linarith [hx.2])
  rw [hwd]
  refine withDensity_Icc_congr_Ioo fun x hx ↦ ?_
  dsimp only; rw [mobiusEval_mat2, mobiusEval_mat2, mobiusJacobian_mat2, mobiusJacobian_mat2]
  have halg := (example_2_densities x hx.1.le hx.2).2
  dsimp only at halg
  rw [show (0 + 1 * x) / (1 + 1 * x) = x / (1 + x) by ring,
    show (1 + 0 * x) / (2 + -1 * x) = 1 / (2 - x) by ring,
    show |1 * (1 : ℝ) - 1 * 0| / (1 + 1 * x) ^ 2 = 1 / (1 + x) ^ 2 by norm_num,
    show |2 * (0 : ℝ) - (-1) * 1| / (2 + -1 * x) ^ 2 = 1 / (2 - x) ^ 2 by norm_num; ring, halg]

private lemma example2_TS :
    MeasurePreserving (example2T ∘ example2S)
      ((volume.restrict (Icc (0 : ℝ) 1)).withDensity (fun x ↦ ENNReal.ofReal (1 / (1 - x))))
      ((volume.restrict (Icc (0 : ℝ) 1)).withDensity (fun x ↦ ENNReal.ofReal (1 / (1 - x)))) := by
  refine measurePreserving_of_kuzmin_fourBranch (example2T ∘ example2S)
    (mat2 3 0 0 1) (mat2 3 (-1) 1 0) (mat2 6 (-3) 3 (-1)) (mat2 3 (-2) 2 (-1))
    (p₁ := (1 / 3 : ℝ)) (p₂ := (1 / 2 : ℝ)) (p₃ := (2 / 3 : ℝ))
    (fun x ↦ 1 / (1 - x)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (measurable_example2T.comp measurable_example2S)
    (measurable_const.div (measurable_const.sub measurable_id))
    (fun x hx ↦ div_nonneg zero_le_one (sub_nonneg.mpr hx.2))
    (fun x hx ↦ by
      rw [mobiusEval_mat2, show (0 + 1 * x) / (3 + 0 * x) = x / 3 by ring]
      have hmem : x / 3 ∈ Ioo 0 (1 / 3) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
      refine ⟨hmem, ?_⟩
      have hS : example2S (x / 3) = x / (3 - x) := by
        rw [example2S_def]; simp only [show x / 3 < 1 / 2 by linarith [hx.2], ↓reduceIte]
        refine mobius_comp_rat x 3 (by norm_num)
          (a := 0) (b := 1) (c := 1) (d := -1) (by ring) (by ring) (by linarith [hx.2]) ?_
        rw [div_mul_eq_mul_div, eq_div_iff (by linarith [hx.2])]; ring
      rw [Function.comp_apply, hS, example2T_vg hx])
    (fun x hx ↦ by
      rw [mobiusEval_mat2, show (1 + 0 * x) / (3 + -1 * x) = 1 / (3 - x) by ring]
      have hden : 0 < 3 - x := by linarith [hx.2]
      have hmem : 1 / (3 - x) ∈ Ioo (1 / 3) (1 / 2) :=
        ⟨by rw [lt_div_iff₀ hden]; linarith [hx.1], by rw [div_lt_iff₀ hden]; linarith [hx.2]⟩
      refine ⟨hmem, ?_⟩
      have hS : example2S (1 / (3 - x)) = 1 / (2 - x) := by
        rw [example2S_def]; simp only [hmem.2, ↓reduceIte]
        refine mobius_comp_rat 1 (3 - x) (ne_of_gt hden)
          (a := 0) (b := 1) (c := 1) (d := -1) (by ring) (by ring) (by linarith [hx.2]) ?_
        rw [one_div_mul_eq_div, eq_div_iff (by linarith [hx.2])]; ring
      rw [Function.comp_apply, hS, example2T_vd hx])
    (fun x hx ↦ by
      rw [mobiusEval_mat2, show (3 + -1 * x) / (6 + -3 * x) = (3 - x) / (6 - 3 * x) by ring]
      have hden : 0 < 6 - 3 * x := by linarith [hx.2]
      have hmem : (3 - x) / (6 - 3 * x) ∈ Ioo (1 / 2) (2 / 3) :=
        ⟨by rw [lt_div_iff₀ hden]; linarith [hx.1], by rw [div_lt_iff₀ hden]; linarith [hx.2]⟩
      refine ⟨hmem, ?_⟩
      have hS : example2S ((3 - x) / (6 - 3 * x)) = x / (3 - x) := by
        rw [example2S_def]; simp only [not_lt.mpr (le_of_lt hmem.1), ↓reduceIte, one_div_div]
        rw [sub_eq_iff_eq_add, eq_comm, ← add_div, div_eq_iff (by linarith [hx.2])]; ring
      rw [Function.comp_apply, hS, example2T_vg hx])
    (fun x hx ↦ by
      rw [mobiusEval_mat2, show (2 + -1 * x) / (3 + -2 * x) = (2 - x) / (3 - 2 * x) by ring]
      have hden : 0 < 3 - 2 * x := by linarith [hx.2]
      have hmem : (2 - x) / (3 - 2 * x) ∈ Ioo (2 / 3) 1 :=
        ⟨by rw [lt_div_iff₀ hden]; linarith [hx.1], by rw [div_lt_one hden]; linarith [hx.2]⟩
      refine ⟨hmem, ?_⟩
      have hS : example2S ((2 - x) / (3 - 2 * x)) = 1 / (2 - x) := by
        rw [example2S_def]
        simp only [show ¬ (2 - x) / (3 - 2 * x) < 1 / 2 by linarith [hmem.1], ↓reduceIte,
          one_div_div]
        rw [sub_eq_iff_eq_add, eq_comm, ← add_div, div_eq_iff (by linarith [hx.2])]; ring
      rw [Function.comp_apply, hS, example2T_vd hx])
    (surj_pos (by norm_num) fun _ hy ↦ ⟨by norm_num, by linarith [hy.1], by linarith [hy.2]⟩)
    (surj_pos (by norm_num) fun _ hy ↦ ⟨by linarith [hy.1], by linarith [hy.1], by linarith [hy.2]⟩)
    (surj_pos (by norm_num) fun _ hy ↦ ⟨by linarith [hy.1], by linarith [hy.1], by linarith [hy.2]⟩)
    (surj_pos (by norm_num) fun _ hy ↦ ⟨by linarith [hy.1], by linarith [hy.1], by linarith [hy.2]⟩)
    (fun _ _ ↦ by rw [mat2_den]; norm_num) (fun x hx ↦ by rw [mat2_den]; linarith [hx.2])
    (fun x hx ↦ by rw [mat2_den]; linarith [hx.2]) (fun x hx ↦ by rw [mat2_den]; linarith [hx.2])
    (fun x hx ↦ by
      rw [mobiusEval_mat2, mobiusEval_mat2, mobiusEval_mat2, mobiusEval_mat2,
        mobiusJacobian_mat2, mobiusJacobian_mat2, mobiusJacobian_mat2, mobiusJacobian_mat2]
      have h1x : 0 < 1 - x := sub_pos.mpr hx.2
      have h2x : 0 < 2 - x := by linarith [hx.2]
      have h3x : 0 < 3 - x := by linarith [hx.2]
      have h32x : 0 < 3 - 2 * x := by linarith [hx.2]
      have h1 : 1 / (1 - (0 + 1 * x) / (3 + 0 * x)) *
          (|3 * (1 : ℝ) - 0 * 0| / (3 + 0 * x) ^ 2) = 1 / (3 - x) := by
        rw [show |3 * (1 : ℝ) - 0 * 0| = 3 by norm_num,
          show 1 - (0 + 1 * x) / (3 + 0 * x) = (3 - x) / 3 by ring,
          show (3 + 0 * x) ^ 2 = 9 by ring, one_div_div, div_mul_div_comm, div_eq_div_iff]
        · ring
        all_goals positivity
      have h2 : 1 / (1 - (1 + 0 * x) / (3 + -1 * x)) *
          (|3 * (0 : ℝ) - (-1) * 1| / (3 + -1 * x) ^ 2) = 1 / ((2 - x) * (3 - x)) := by
        rw [show |3 * (0 : ℝ) - (-1) * 1| = 1 by norm_num, show 3 + -1 * x = 3 - x by ring,
          one_sub_div (ne_of_gt h3x), show 3 - x - (1 + 0 * x) = 2 - x by ring,
          one_div_div, div_mul_div_comm, div_eq_div_iff]
        · ring
        all_goals positivity
      have h3 : 1 / (1 - (3 + -1 * x) / (6 + -3 * x)) *
          (|6 * (-1 : ℝ) - (-3) * 3| / (6 + -3 * x) ^ 2) = 1 / ((3 - 2 * x) * (2 - x)) := by
        rw [show |6 * (-1 : ℝ) - (-3) * 3| = 3 by norm_num,
          show 6 + -3 * x = 3 * (2 - x) by ring, one_sub_div (by positivity),
          show 3 * (2 - x) - (3 + -1 * x) = 3 - 2 * x by ring,
          one_div_div, div_mul_div_comm, div_eq_div_iff]
        · ring
        all_goals positivity
      have h4 : 1 / (1 - (2 + -1 * x) / (3 + -2 * x)) *
          (|3 * (-1 : ℝ) - (-2) * 2| / (3 + -2 * x) ^ 2) = 1 / ((1 - x) * (3 - 2 * x)) := by
        rw [show |3 * (-1 : ℝ) - (-2) * 2| = 1 by norm_num, show 3 + -2 * x = 3 - 2 * x by ring,
          one_sub_div (ne_of_gt h32x), show 3 - 2 * x - (2 + -1 * x) = 1 - x by ring,
          one_div_div, div_mul_div_comm, div_eq_div_iff]
        · ring
        all_goals positivity
      have h12 : 1 / (3 - x) + 1 / ((2 - x) * (3 - x)) = 1 / (2 - x) := by
        rw [div_add_div, div_eq_div_iff]; · ring
        all_goals positivity
      have h123 : 1 / (2 - x) + 1 / ((3 - 2 * x) * (2 - x)) = 2 / (3 - 2 * x) := by
        rw [div_add_div, div_eq_div_iff]; · ring
        all_goals positivity
      rw [h1, h2, h3, h4, h12, h123, div_add_div, div_eq_div_iff]; · ring
      all_goals positivity)

/-- **Example 2 (measure-preserving maps on $[0, 1]$)**:
The $\sigma$-finite measures $\mu_U$ with density $h_2(x) = 1/(1 - x)$ and $\mu_Z$ with density
$g_2(x) = 1/(1 + x) + 1/(1 - x) - 1/(2 - x)$ on $[0, 1]$ are strictly positive,
$S_* \mu_U = \mu_Z$, $U = T \circ S$ preserves $\mu_U$, and $Z = S \circ T$ preserves
$\mu_Z$. -/
theorem example_2_measurePreserving :
    let h₂ : ℝ → ℝ := fun x ↦ 1 / (1 - x)
    let g₂ : ℝ → ℝ := fun x ↦ 1 / (1 + x) + 1 / (1 - x) - 1 / (2 - x)
    let μU := (volume.restrict (Icc (0 : ℝ) 1)).withDensity (fun x ↦ ENNReal.ofReal (h₂ x))
    let μZ := (volume.restrict (Icc (0 : ℝ) 1)).withDensity (fun x ↦ ENNReal.ofReal (g₂ x))
    (0 < μU (Icc 0 1) ∧ 0 < μZ (Icc 0 1)) ∧
    Measure.map example2S μU = μZ ∧
    MeasurePreserving (example2T ∘ example2S) μU μU ∧
    MeasurePreserving (example2S ∘ example2T) μZ μZ := by
  intro h₂ g₂ μU μZ
  have hμU_pos : 0 < μU (Icc 0 1) :=
    withDensity_pos_of_lower (c := 1) zero_lt_one fun x hx ↦ by
      dsimp [h₂]; rw [le_div_iff₀ (sub_pos.mpr hx.2)]; linarith [hx.1]
  have hμZ_pos : 0 < μZ (Icc 0 1) :=
    withDensity_pos_of_lower (c := 1 / 2) (by norm_num) fun x hx ↦ by
      dsimp [g₂]
      have h1 : 1 / 2 ≤ 1 / (1 + x) := by rw [le_div_iff₀ (by linarith [hx.1])]; linarith [hx.2]
      have h2 : 1 / (2 - x) ≤ 1 / (1 - x) :=
        one_div_le_one_div_of_le (sub_pos.mpr hx.2) (by linarith)
      linarith
  have hST : MeasurePreserving (example2S ∘ example2T) μZ μZ := by
    have hswap := (theorem_4_comp_swap measurable_example2S measurable_example2T).1 example2_TS
    rwa [example2_mapS] at hswap
  exact ⟨⟨hμU_pos, hμZ_pos⟩, example2_mapS, example2_TS, hST⟩

end Example2

section Example3

/-- First piecewise fractional linear map $S$ in Example 3:
$S(x) = 1 - 2x$ for $x < 1/2$ and $S(x) = 2x - 1$ for $x \ge 1/2$. -/
@[expose] noncomputable def example3S (x : ℝ) : ℝ :=
  if x < 1 / 2 then 1 - 2 * x else 2 * x - 1

@[simp]
lemma example3S_def (x : ℝ) :
    example3S x = if x < 1 / 2 then 1 - 2 * x else 2 * x - 1 := rfl

lemma measurable_example3S : Measurable example3S := by
  have heq : example3S = fun x : ℝ ↦ if x < 1 / 2 then 1 - 2 * x else 2 * x - 1 :=
    funext example3S_def
  rw [heq]
  exact Measurable.ite measurableSet_Iio
    (measurable_const.sub (measurable_const.mul measurable_id))
    ((measurable_const.mul measurable_id).sub measurable_const)

/-- Second piecewise fractional linear map $T$ in Example 3:
$T(x) = x/(1 - x)$ for $x < 1/2$ and $T(x) = (1 - x)/(3x - 1)$ for $x \ge 1/2$. -/
@[expose] noncomputable def example3T (x : ℝ) : ℝ :=
  if x < 1 / 2 then x / (1 - x) else (1 - x) / (3 * x - 1)

@[simp]
lemma example3T_def (x : ℝ) :
    example3T x = if x < 1 / 2 then x / (1 - x) else (1 - x) / (3 * x - 1) := rfl

lemma measurable_example3T : Measurable example3T := by
  have heq : example3T = fun x : ℝ ↦
      if x < 1 / 2 then x / (1 - x) else (1 - x) / (3 * x - 1) :=
    funext example3T_def
  rw [heq]
  exact Measurable.ite measurableSet_Iio
    (measurable_id.div (measurable_const.sub measurable_id))
    ((measurable_const.sub measurable_id).div
      ((measurable_const.mul measurable_id).sub measurable_const))

/-- **Example 3**: With $V_\alpha(x) = (1 - x)/2$, $V_\beta(x) = (1 + x)/2$,
$V_\gamma(x) = x/(1 + x)$, and $V_\delta(x) = (1 + x)/(1 + 3x)$, the map $U = T \circ S$ has
invariant density $h(x) = 1/x$ and $Z = S \circ T$ has invariant density
$g(x) = h(V_\alpha(x))\omega_\alpha(x) + h(V_\beta(x))\omega_\beta(x) =
\frac{1}{1 - x} + \frac{1}{1 + x}$. -/
theorem example_3_densities (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) :
    let Va : ℝ → ℝ := fun t ↦ (1 - t) / 2
    let Vb : ℝ → ℝ := fun t ↦ (1 + t) / 2
    let Vg : ℝ → ℝ := fun t ↦ t / (1 + t)
    let Vd : ℝ → ℝ := fun t ↦ (1 + t) / (1 + 3 * t)
    let h : ℝ → ℝ := fun t ↦ 1 / t
    let g : ℝ → ℝ := fun t ↦ 1 / (1 - t) + 1 / (1 + t)
    h (Va (Vg x)) * ((1 / 2) * (1 / (1 + x) ^ 2)) +
      h (Va (Vd x)) * ((1 / 2) * (2 / (1 + 3 * x) ^ 2)) +
      h (Vb (Vg x)) * ((1 / 2) * (1 / (1 + x) ^ 2)) +
      h (Vb (Vd x)) * ((1 / 2) * (2 / (1 + 3 * x) ^ 2)) = h x ∧
    h (Va x) * (1 / 2) + h (Vb x) * (1 / 2) = g x := by
  intro Va Vb Vg Vd h g
  dsimp only [Va, Vb, Vg, Vd, h, g]
  refine ⟨?_, ?_⟩
  · field_simp (discharger := linarith); ring
  · field_simp (discharger := linarith)

/-- **Example 3 (Kuzmin verification for $Z = S \circ T$)**: With $V_\alpha(x) = (1 - x)/2$,
$V_\beta(x) = (1 + x)/2$, $V_\gamma(x) = x/(1 + x)$, and $V_\delta(x) = (1 + x)/(1 + 3x)$, the
four composed inverse branches of $Z = S \circ T$ are $V_{\gamma\alpha}(x) = (1 - x)/(3 - x)$,
$V_{\gamma\beta}(x) = (1 + x)/(3 + x)$, $V_{\delta\alpha}(x) = (3 - x)/(5 - 3x)$, and
$V_{\delta\beta}(x) = (3 + x)/(5 + 3x)$, and $g(x) = \frac{1}{1 - x} + \frac{1}{1 + x}$
satisfies Kuzmin's equation for $Z$. -/
theorem example_3_kuzmin_Z (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x < 1) :
    let Va : ℝ → ℝ := fun t ↦ (1 - t) / 2
    let Vb : ℝ → ℝ := fun t ↦ (1 + t) / 2
    let Vg : ℝ → ℝ := fun t ↦ t / (1 + t)
    let Vd : ℝ → ℝ := fun t ↦ (1 + t) / (1 + 3 * t)
    let g : ℝ → ℝ := fun t ↦ 1 / (1 - t) + 1 / (1 + t)
    Vg (Va x) = (1 - x) / (3 - x) ∧
    Vg (Vb x) = (1 + x) / (3 + x) ∧
    Vd (Va x) = (3 - x) / (5 - 3 * x) ∧
    Vd (Vb x) = (3 + x) / (5 + 3 * x) ∧
    g ((1 - x) / (3 - x)) * (2 / (3 - x) ^ 2) +
      g ((1 + x) / (3 + x)) * (2 / (3 + x) ^ 2) +
      g ((3 - x) / (5 - 3 * x)) * (4 / (5 - 3 * x) ^ 2) +
      g ((3 + x) / (5 + 3 * x)) * (4 / (5 + 3 * x) ^ 2) = g x := by
  intro Va Vb Vg Vd g
  dsimp only [Va, Vb, Vg, Vd, g]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · field_simp (discharger := linarith); ring
  · field_simp (discharger := linarith); ring
  · field_simp (discharger := linarith); ring
  · field_simp (discharger := linarith); ring
  · have t1 : (1 / (1 - (1 - x) / (3 - x)) + 1 / (1 + (1 - x) / (3 - x))) *
        (2 / (3 - x) ^ 2) = 1 / (2 - x) := by field_simp (discharger := linarith); ring
    have t2 : (1 / (1 - (1 + x) / (3 + x)) + 1 / (1 + (1 + x) / (3 + x))) *
        (2 / (3 + x) ^ 2) = 1 / (2 + x) := by field_simp (discharger := linarith); ring
    have t3 : (1 / (1 - (3 - x) / (5 - 3 * x)) + 1 / (1 + (3 - x) / (5 - 3 * x))) *
        (4 / (5 - 3 * x) ^ 2) = 1 / (1 - x) - 1 / (2 - x) := by
      field_simp (discharger := linarith); ring
    have t4 : (1 / (1 - (3 + x) / (5 + 3 * x)) + 1 / (1 + (3 + x) / (5 + 3 * x))) *
        (4 / (5 + 3 * x) ^ 2) = 1 / (1 + x) - 1 / (2 + x) := by
      field_simp (discharger := linarith); ring
    rw [t1, t2, t3, t4]; ring

private lemma example3T_vg {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    example3T (x / (1 + x)) = x := by
  have hden : 0 < 1 + x := by linarith [hx.1]
  have hlt : x / (1 + x) < 1 / 2 := by rw [div_lt_iff₀ hden]; linarith [hx.2]
  rw [example3T_def]; simp only [hlt, ↓reduceIte]
  exact mobius_comp_rat x (1 + x) (ne_of_gt hden)
    (a := 0) (b := 1) (c := 1) (d := -1) (by ring) (by ring) (by intro h0; linarith) (by ring)

private lemma example3T_vd {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    example3T ((1 + x) / (1 + 3 * x)) = x := by
  have hden : 0 < 1 + 3 * x := by linarith [hx.1]
  have hge : ¬ (1 + x) / (1 + 3 * x) < 1 / 2 := by
    rw [not_lt, le_div_iff₀ hden]; linarith [hx.2]
  rw [example3T_def]; simp only [hge, ↓reduceIte]
  exact mobius_comp_rat (1 + x) (1 + 3 * x) (ne_of_gt hden)
    (a := 1) (b := -1) (c := -1) (d := 3) (by ring) (by ring) (by intro h0; linarith) (by ring)

private lemma example3_mapS :
    Measure.map example3S
        ((volume.restrict (Icc (0 : ℝ) 1)).withDensity (fun x ↦ ENNReal.ofReal (1 / x))) =
      (volume.restrict (Icc (0 : ℝ) 1)).withDensity
        (fun x ↦ ENNReal.ofReal (1 / (1 - x) + 1 / (1 + x))) := by
  have hwd := withDensity_map_twoBranch example3S (mat2 2 0 1 (-1)) (mat2 2 0 1 1)
    (p := (1 / 2 : ℝ)) (fun x ↦ 1 / x) (by norm_num) (by norm_num) measurable_example3S
    (measurable_const.div measurable_id) (fun x hx ↦ div_nonneg zero_le_one hx.1)
    (fun x hx ↦ by
      rw [mobiusEval_mat2, show (1 + -1 * x) / (2 + 0 * x) = (1 - x) / 2 by ring]
      have hlt : (1 - x) / 2 < 1 / 2 := by linarith [hx.1]
      refine ⟨⟨by linarith [hx.2], hlt⟩, ?_⟩
      rw [example3S_def]; simp only [hlt, ↓reduceIte]; ring)
    (fun x hx ↦ by
      rw [mobiusEval_mat2, show (1 + 1 * x) / (2 + 0 * x) = (1 + x) / 2 by ring]
      have hgt : 1 / 2 < (1 + x) / 2 := by linarith [hx.1]
      refine ⟨⟨hgt, by linarith [hx.2]⟩, ?_⟩
      rw [example3S_def]; simp only [show ¬ (1 + x) / 2 < 1 / 2 by linarith, ↓reduceIte]; ring)
    (fun y hy ↦ ⟨1 - 2 * y, ⟨by linarith [hy.2], by linarith [hy.1]⟩,
      by rw [mobiusEval_mat2]; ring⟩)
    (fun y hy ↦ ⟨2 * y - 1, ⟨by linarith [hy.1], by linarith [hy.2]⟩,
      by rw [mobiusEval_mat2]; ring⟩)
    (fun _ _ ↦ by rw [mat2_den]; norm_num)
    (fun _ _ ↦ by rw [mat2_den]; norm_num)
  rw [hwd]
  refine withDensity_Icc_congr_Ioo fun x hx ↦ ?_
  dsimp only; rw [mobiusEval_mat2, mobiusEval_mat2, mobiusJacobian_mat2, mobiusJacobian_mat2]
  have halg := (example_3_densities x hx.1 hx.2).2
  dsimp only at halg
  rw [show (1 + -1 * x) / (2 + 0 * x) = (1 - x) / 2 by ring,
    show (1 + 1 * x) / (2 + 0 * x) = (1 + x) / 2 by ring,
    show |2 * (-1 : ℝ) - 0 * 1| / (2 + 0 * x) ^ 2 = 1 / 2 by norm_num,
    show |2 * (1 : ℝ) - 0 * 1| / (2 + 0 * x) ^ 2 = 1 / 2 by norm_num, halg]

private lemma example3_TS :
    MeasurePreserving (example3T ∘ example3S)
      ((volume.restrict (Icc (0 : ℝ) 1)).withDensity (fun x ↦ ENNReal.ofReal (1 / x)))
      ((volume.restrict (Icc (0 : ℝ) 1)).withDensity (fun x ↦ ENNReal.ofReal (1 / x))) := by
  refine measurePreserving_of_kuzmin_fourBranch (example3T ∘ example3S)
    (mat2 1 3 0 1) (mat2 2 2 1 0) (mat2 2 2 1 2) (mat2 1 3 1 2)
    (p₁ := (1 / 4 : ℝ)) (p₂ := (1 / 2 : ℝ)) (p₃ := (3 / 4 : ℝ))
    (fun x ↦ 1 / x) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (measurable_example3T.comp measurable_example3S) (measurable_const.div measurable_id)
    (fun x hx ↦ div_nonneg zero_le_one hx.1)
    (fun x hx ↦ by
      rw [mobiusEval_mat2, show (0 + 1 * x) / (1 + 3 * x) = x / (1 + 3 * x) by ring]
      have hden : 0 < 1 + 3 * x := by linarith [hx.1]
      have hmem : x / (1 + 3 * x) ∈ Ioo 0 (1 / 4) :=
        ⟨div_pos hx.1 hden, by rw [div_lt_iff₀ hden]; linarith [hx.2]⟩
      refine ⟨hmem, ?_⟩
      have hS : example3S (x / (1 + 3 * x)) = (1 + x) / (1 + 3 * x) := by
        rw [example3S_def]
        simp only [show x / (1 + 3 * x) < 1 / 2 by linarith [hmem.2], ↓reduceIte]
        rw [mul_div_assoc', one_sub_div (ne_of_gt hden)]; ring
      rw [Function.comp_apply, hS, example3T_vd hx])
    (fun x hx ↦ by
      rw [mobiusEval_mat2, show (1 + 0 * x) / (2 + 2 * x) = 1 / (2 + 2 * x) by ring]
      have hden : 0 < 2 + 2 * x := by linarith [hx.1]
      have hmem : 1 / (2 + 2 * x) ∈ Ioo (1 / 4) (1 / 2) :=
        ⟨by rw [lt_div_iff₀ hden]; linarith [hx.2], by rw [div_lt_iff₀ hden]; linarith [hx.1]⟩
      refine ⟨hmem, ?_⟩
      have hS : example3S (1 / (2 + 2 * x)) = x / (1 + x) := by
        rw [example3S_def]; simp only [hmem.2, ↓reduceIte]
        rw [mul_div_assoc', one_sub_div (ne_of_gt hden),
          div_eq_div_iff (ne_of_gt hden) (by linarith [hx.1])]; ring
      rw [Function.comp_apply, hS, example3T_vg hx])
    (fun x hx ↦ by
      rw [mobiusEval_mat2]
      have hden : 0 < 2 + 2 * x := by linarith [hx.1]
      have hmem : (1 + 2 * x) / (2 + 2 * x) ∈ Ioo (1 / 2) (3 / 4) :=
        ⟨by rw [lt_div_iff₀ hden]; linarith [hx.1], by rw [div_lt_iff₀ hden]; linarith [hx.2]⟩
      refine ⟨hmem, ?_⟩
      have hS : example3S ((1 + 2 * x) / (2 + 2 * x)) = x / (1 + x) := by
        rw [example3S_def]
        simp only [show ¬ (1 + 2 * x) / (2 + 2 * x) < 1 / 2 by linarith [hmem.1], ↓reduceIte]
        rw [mul_div_assoc', div_sub_one (ne_of_gt hden),
          div_eq_div_iff (ne_of_gt hden) (by linarith [hx.1])]; ring
      rw [Function.comp_apply, hS, example3T_vg hx])
    (fun x hx ↦ by
      rw [mobiusEval_mat2]
      have hden : 0 < 1 + 3 * x := by linarith [hx.1]
      have hmem : (1 + 2 * x) / (1 + 3 * x) ∈ Ioo (3 / 4) 1 :=
        ⟨by rw [lt_div_iff₀ hden]; linarith [hx.2], by rw [div_lt_one hden]; linarith [hx.1]⟩
      refine ⟨hmem, ?_⟩
      have hS : example3S ((1 + 2 * x) / (1 + 3 * x)) = (1 + x) / (1 + 3 * x) := by
        rw [example3S_def]
        simp only [show ¬ (1 + 2 * x) / (1 + 3 * x) < 1 / 2 by linarith [hmem.1], ↓reduceIte]
        rw [mul_div_assoc', div_sub_one (ne_of_gt hden),
          div_eq_div_iff (ne_of_gt hden) (ne_of_gt hden)]; ring
      rw [Function.comp_apply, hS, example3T_vd hx])
    (surj_pos (by norm_num) fun _ hy ↦ ⟨by linarith [hy.2], by linarith [hy.1], by linarith [hy.2]⟩)
    (surj_neg (by norm_num) fun _ hy ↦ ⟨by linarith [hy.1], by linarith [hy.2], by linarith [hy.1]⟩)
    (surj_pos (by norm_num) fun _ hy ↦ ⟨by linarith [hy.2], by linarith [hy.1], by linarith [hy.2]⟩)
    (surj_neg (by norm_num) fun _ hy ↦ ⟨by linarith [hy.1], by linarith [hy.2], by linarith [hy.1]⟩)
    (fun x hx ↦ by rw [mat2_den]; linarith [hx.1]) (fun x hx ↦ by rw [mat2_den]; linarith [hx.1])
    (fun x hx ↦ by rw [mat2_den]; linarith [hx.1]) (fun x hx ↦ by rw [mat2_den]; linarith [hx.1])
    (fun x hx ↦ by
      rw [mobiusEval_mat2, mobiusEval_mat2, mobiusEval_mat2, mobiusEval_mat2,
        mobiusJacobian_mat2, mobiusJacobian_mat2, mobiusJacobian_mat2, mobiusJacobian_mat2]
      have hx0 : 0 < x := hx.1
      have h1 : 1 / ((0 + 1 * x) / (1 + 3 * x)) *
          (|1 * (1 : ℝ) - 3 * 0| / (1 + 3 * x) ^ 2) = 1 / (x * (1 + 3 * x)) := by
        rw [show |1 * (1 : ℝ) - 3 * 0| = 1 by norm_num, show 0 + 1 * x = x by ring,
          one_div_div, div_mul_div_comm, div_eq_div_iff]
        · ring
        all_goals positivity
      have h2 : 1 / ((1 + 0 * x) / (2 + 2 * x)) *
          (|2 * (0 : ℝ) - 2 * 1| / (2 + 2 * x) ^ 2) = 1 / (1 + x) := by
        rw [show |2 * (0 : ℝ) - 2 * 1| = 2 by norm_num, show 1 + 0 * x = (1 : ℝ) by ring,
          one_div_div, div_mul_div_comm, div_eq_div_iff]
        · ring
        all_goals positivity
      have h3 : 1 / ((1 + 2 * x) / (2 + 2 * x)) *
          (|2 * (2 : ℝ) - 2 * 1| / (2 + 2 * x) ^ 2) = 1 / ((1 + x) * (1 + 2 * x)) := by
        rw [show |2 * (2 : ℝ) - 2 * 1| = 2 by norm_num,
          one_div_div, div_mul_div_comm, div_eq_div_iff]
        · ring
        all_goals positivity
      have h4 : 1 / ((1 + 2 * x) / (1 + 3 * x)) *
          (|1 * (2 : ℝ) - 3 * 1| / (1 + 3 * x) ^ 2) = 1 / ((1 + 2 * x) * (1 + 3 * x)) := by
        rw [show |1 * (2 : ℝ) - 3 * 1| = 1 by norm_num,
          one_div_div, div_mul_div_comm, div_eq_div_iff]
        · ring
        all_goals positivity
      have h23 : 1 / (1 + x) + 1 / ((1 + x) * (1 + 2 * x)) = 2 / (1 + 2 * x) := by
        rw [div_add_div, div_eq_div_iff]; · ring
        all_goals positivity
      have h14 : 1 / (x * (1 + 3 * x)) + 1 / ((1 + 2 * x) * (1 + 3 * x)) =
          1 / (x * (1 + 2 * x)) := by
        rw [div_add_div, div_eq_div_iff]; · ring
        all_goals positivity
      rw [h1, h2, h3, h4, show 1 / (x * (1 + 3 * x)) + 1 / (1 + x) +
          1 / ((1 + x) * (1 + 2 * x)) + 1 / ((1 + 2 * x) * (1 + 3 * x)) =
        (1 / (1 + x) + 1 / ((1 + x) * (1 + 2 * x))) +
          (1 / (x * (1 + 3 * x)) + 1 / ((1 + 2 * x) * (1 + 3 * x))) by ring,
        h23, h14, div_add_div, div_eq_div_iff]; · ring
      all_goals positivity)

/-- **Example 3 (measure-preserving maps on $[0, 1]$)**:
The $\sigma$-finite measures $\mu_U$ with density $h_3(x) = 1/x$ and $\mu_Z$ with density
$g_3(x) = 1/(1 - x) + 1/(1 + x)$ on $[0, 1]$ are strictly positive, $S_* \mu_U = \mu_Z$,
$U = T \circ S$ preserves $\mu_U$, and $Z = S \circ T$ preserves $\mu_Z$. -/
theorem example_3_measurePreserving :
    let h₃ : ℝ → ℝ := fun x ↦ 1 / x
    let g₃ : ℝ → ℝ := fun x ↦ 1 / (1 - x) + 1 / (1 + x)
    let μU := (volume.restrict (Icc (0 : ℝ) 1)).withDensity (fun x ↦ ENNReal.ofReal (h₃ x))
    let μZ := (volume.restrict (Icc (0 : ℝ) 1)).withDensity (fun x ↦ ENNReal.ofReal (g₃ x))
    (0 < μU (Icc 0 1) ∧ 0 < μZ (Icc 0 1)) ∧
    Measure.map example3S μU = μZ ∧
    MeasurePreserving (example3T ∘ example3S) μU μU ∧
    MeasurePreserving (example3S ∘ example3T) μZ μZ := by
  intro h₃ g₃ μU μZ
  have hμU_pos : 0 < μU (Icc 0 1) :=
    withDensity_pos_of_lower (c := 1) zero_lt_one fun x hx ↦ by
      dsimp [h₃]; rw [le_div_iff₀ hx.1]; linarith [hx.2]
  have hμZ_pos : 0 < μZ (Icc 0 1) :=
    withDensity_pos_of_lower (c := 1) zero_lt_one fun x hx ↦ by
      dsimp [g₃]
      have h1 : 1 ≤ 1 / (1 - x) := by rw [le_div_iff₀ (sub_pos.mpr hx.2)]; linarith [hx.1]
      have h2 : 0 ≤ 1 / (1 + x) := div_nonneg zero_le_one (by linarith [hx.1])
      linarith
  have hST : MeasurePreserving (example3S ∘ example3T) μZ μZ := by
    have hswap := (theorem_4_comp_swap measurable_example3S measurable_example3T).1 example3_TS
    rwa [example3_mapS] at hswap
  exact ⟨⟨hμU_pos, hμZ_pos⟩, example3_mapS, example3_TS, hST⟩

end Example3

section Example6

/-- First piecewise fractional linear map $S$ in Example 6:
$S(x) = (2 - 4x)/(2 + x)$ for $x < 1/2$ and $S(x) = (-3 + 6x)/(2 + x)$ for $x \ge 1/2$. -/
@[expose] noncomputable def example6S (x : ℝ) : ℝ :=
  if x < 1 / 2 then (2 - 4 * x) / (2 + x) else (-3 + 6 * x) / (2 + x)

@[simp]
lemma example6S_def (x : ℝ) :
    example6S x = if x < 1 / 2 then (2 - 4 * x) / (2 + x) else (-3 + 6 * x) / (2 + x) := rfl

lemma measurable_example6S : Measurable example6S := by
  rw [show example6S = fun x : ℝ ↦
      if x < 1 / 2 then (2 - 4 * x) / (2 + x) else (-3 + 6 * x) / (2 + x)
    from funext example6S_def]
  exact Measurable.ite measurableSet_Iio
    ((measurable_const.sub (measurable_const.mul measurable_id)).div
      (measurable_const.add measurable_id))
    ((measurable_const.add (measurable_const.mul measurable_id)).div
      (measurable_const.add measurable_id))

/-- Second piecewise fractional linear map $T$ in Example 6:
$T(x) = 4x/(3 - 2x)$ for $x < 1/2$ and $T(x) = (4 - 4x)/(1 + 2x)$ for $x \ge 1/2$. -/
@[expose] noncomputable def example6T (x : ℝ) : ℝ :=
  if x < 1 / 2 then 4 * x / (3 - 2 * x) else (4 - 4 * x) / (1 + 2 * x)

@[simp]
lemma example6T_def (x : ℝ) :
    example6T x = if x < 1 / 2 then 4 * x / (3 - 2 * x) else (4 - 4 * x) / (1 + 2 * x) := rfl

lemma measurable_example6T : Measurable example6T := by
  rw [show example6T = fun x : ℝ ↦
      if x < 1 / 2 then 4 * x / (3 - 2 * x) else (4 - 4 * x) / (1 + 2 * x)
    from funext example6T_def]
  exact Measurable.ite measurableSet_Iio
    ((measurable_const.mul measurable_id).div
      (measurable_const.sub (measurable_const.mul measurable_id)))
    ((measurable_const.sub (measurable_const.mul measurable_id)).div
      (measurable_const.add (measurable_const.mul measurable_id)))

/-- **Example 6 (explicit maps and inverse branches of $U = T \circ S$ and $Z = S \circ T$)**:
For `S = example6S` and `T = example6T`:
(a) the common adjoint image is $\eta = V_{M_a^T}(1/2) = V_{M_b^T}(1/2) = 0$ (which happens to
coincide with $S(1/2) = 0$ in Example 6);
(b) the four Möbius branches $U_a, U_b, U_c, U_d$ map $[0, 1]$ onto the four subintervals
$[0, 2/9], [2/9, 1/2], [1/2, 8/11], [8/11, 1]$ partitioning $[0, 1]$ and satisfy
$(T \circ S)(U_*(x)) = x$ for all $x \in [0, 1]$;
(c) the four affine branches $Z_a, Z_b, Z_d, Z_c$ represented by matrices $M_{Z_a}, M_{Z_b},
M_{Z_d}, M_{Z_c}$ map $[0, 1]$ onto $[0, 3/10], [3/10, 1/2], [1/2, 7/10], [7/10, 1]$, satisfy
$(S \circ T)(Z_*(x)) = x$ for all $x \in [0, 1]$, have derivatives $-3/10, 1/5, -1/5, 3/10$ and
`mobiusJacobian`s $3/10, 1/5, 1/5, 3/10$ summing to $1$. -/
theorem example_6_maps_and_branches :
    let Ua : ℝ → ℝ := fun t ↦ (6 * t) / (20 + 7 * t)
    let Ub : ℝ → ℝ := fun t ↦ (8 - 2 * t) / (16 + 11 * t)
    let Uc : ℝ → ℝ := fun t ↦ (4 + 4 * t) / (8 + 3 * t)
    let Ud : ℝ → ℝ := fun t ↦ (20 + 4 * t) / (20 + 13 * t)
    let M_Za : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ match i, j with | 0, 0 => 10 | 0, 1 => 0 | 1, 0 => 3 | 1, 1 => -3
    let M_Zb : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ match i, j with | 0, 0 => 10 | 0, 1 => 0 | 1, 0 => 3 | 1, 1 => 2
    let M_Zd : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ match i, j with | 0, 0 => 10 | 0, 1 => 0 | 1, 0 => 7 | 1, 1 => -2
    let M_Zc : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ match i, j with | 0, 0 => 10 | 0, 1 => 0 | 1, 0 => 7 | 1, 1 => 3
    let Za : ℝ → ℝ := fun t ↦ 3 / 10 - (3 / 10) * t
    let Zb : ℝ → ℝ := fun t ↦ 3 / 10 + (1 / 5) * t
    let Zd : ℝ → ℝ := fun t ↦ 7 / 10 - (1 / 5) * t
    let Zc : ℝ → ℝ := fun t ↦ 7 / 10 + (3 / 10) * t
    example6S (1 / 2) = 0 ∧
    (∀ x ∈ Icc (0 : ℝ) 1,
      Ua x ∈ Icc 0 (2 / 9) ∧ Ub x ∈ Icc (2 / 9) (1 / 2) ∧
      Uc x ∈ Icc (1 / 2) (8 / 11) ∧ Ud x ∈ Icc (8 / 11) 1 ∧
      example6T (example6S (Ua x)) = x ∧ example6T (example6S (Ub x)) = x ∧
      example6T (example6S (Uc x)) = x ∧ example6T (example6S (Ud x)) = x) ∧
    (∀ x ∈ Icc (0 : ℝ) 1,
      Za x ∈ Icc 0 (3 / 10) ∧ Zb x ∈ Icc (3 / 10) (1 / 2) ∧
      Zd x ∈ Icc (1 / 2) (7 / 10) ∧ Zc x ∈ Icc (7 / 10) 1 ∧
      example6S (example6T (Za x)) = x ∧ example6S (example6T (Zb x)) = x ∧
      example6S (example6T (Zd x)) = x ∧ example6S (example6T (Zc x)) = x) ∧
    (∀ x : ℝ,
      mobiusEval M_Za x = Za x ∧ mobiusEval M_Zb x = Zb x ∧
      mobiusEval M_Zd x = Zd x ∧ mobiusEval M_Zc x = Zc x ∧
      HasDerivAt Za (-3 / 10) x ∧ HasDerivAt Zb (1 / 5) x ∧
      HasDerivAt Zd (-1 / 5) x ∧ HasDerivAt Zc (3 / 10) x ∧
      mobiusJacobian M_Za x = 3 / 10 ∧ mobiusJacobian M_Zb x = 1 / 5 ∧
      mobiusJacobian M_Zd x = 1 / 5 ∧ mobiusJacobian M_Zc x = 3 / 10 ∧
      1 * mobiusJacobian M_Za x + 1 * mobiusJacobian M_Zb x +
        1 * mobiusJacobian M_Zd x + 1 * mobiusJacobian M_Zc x = 1) := by
  intro Ua Ub Uc Ud M_Za M_Zb M_Zd M_Zc Za Zb Zd Zc
  refine ⟨by simp only [example6S_def, lt_self_iff_false, ↓reduceIte]; norm_num,
    fun x ⟨hx0, hx1⟩ ↦ ?_, fun x ⟨hx0, hx1⟩ ↦ ?_, fun x ↦ ?_⟩
  · have hUa : Ua x ∈ Icc 0 (2 / 9) := ⟨by dsimp [Ua]; positivity,
      by dsimp [Ua]; rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith⟩
    have hUb : Ub x ∈ Icc (2 / 9) (1 / 2) :=
      ⟨(by dsimp [Ub]; rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith),
       (by dsimp [Ub]; rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith)⟩
    have hUc : Uc x ∈ Icc (1 / 2) (8 / 11) :=
      ⟨(by dsimp [Uc]; rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith),
       (by dsimp [Uc]; rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith)⟩
    have hUd : Ud x ∈ Icc (8 / 11) 1 :=
      ⟨(by dsimp [Ud]; rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith),
       (by dsimp [Ud]; rw [div_le_one (by linarith)]; linarith)⟩
    have hTd : example6T ((4 - x) / (4 + 2 * x)) = x := by
      have hge : ¬ (4 - x) / (4 + 2 * x) < 1 / 2 := by
        rw [not_lt, div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
      simp only [example6T_def, hge, ↓reduceIte]; field_simp (discharger := linarith); ring
    have hTg : example6T (3 * x / (4 + 2 * x)) = x := by
      by_cases hlt : 3 * x / (4 + 2 * x) < 1 / 2
      · simp only [example6T_def, hlt, ↓reduceIte]; field_simp (discharger := linarith); ring
      · have hx1' : x = 1 := by
          have heq : 3 * x / (4 + 2 * x) = 1 / 2 := le_antisymm
            (by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith) (le_of_not_gt hlt)
          rw [div_eq_div_iff (by linarith) (by norm_num)] at heq; linarith
        subst hx1'; simp only [example6T_def]; norm_num
    refine ⟨hUa, hUb, hUc, hUd, ?_, ?_, ?_, ?_⟩
    · rw [show example6S (Ua x) = (4 - x) / (4 + 2 * x) by
        simp only [example6S_def, Ua, show Ua x < 1 / 2 by linarith [hUa.2], ↓reduceIte]
        field_simp (discharger := linarith); ring, hTd]
    · have hSUb : example6S (Ub x) = 3 * x / (4 + 2 * x) := by
        by_cases hlt : Ub x < 1 / 2
        · simp only [example6S_def, Ub, hlt, ↓reduceIte]; field_simp (discharger := linarith); ring
        · have hx0' : x = 0 := by
            have heq : Ub x = 1 / 2 := le_antisymm hUb.2 (le_of_not_gt hlt)
            dsimp [Ub] at heq; rw [div_eq_div_iff (by linarith) (by norm_num)] at heq; linarith
          subst hx0'; simp only [example6S_def, Ub]; norm_num
      rw [hSUb, hTg]
    · rw [show example6S (Uc x) = 3 * x / (4 + 2 * x) by
        simp only [example6S_def, Uc, not_lt.mpr hUc.1, ↓reduceIte]
        field_simp (discharger := linarith); ring, hTg]
    · rw [show example6S (Ud x) = (4 - x) / (4 + 2 * x) by
        simp only [example6S_def, Ud, show ¬ Ud x < 1 / 2 by linarith [hUd.1], ↓reduceIte]
        field_simp (discharger := linarith); ring, hTd]
  · have hZa : Za x ∈ Icc 0 (3 / 10) := ⟨by dsimp [Za]; linarith, by dsimp [Za]; linarith⟩
    have hZb : Zb x ∈ Icc (3 / 10) (1 / 2) := ⟨by dsimp [Zb]; linarith, by dsimp [Zb]; linarith⟩
    have hZd : Zd x ∈ Icc (1 / 2) (7 / 10) := ⟨by dsimp [Zd]; linarith, by dsimp [Zd]; linarith⟩
    have hZc : Zc x ∈ Icc (7 / 10) 1 := ⟨by dsimp [Zc]; linarith, by dsimp [Zc]; linarith⟩
    have hSa : example6S ((2 - 2 * x) / (4 + x)) = x := by
      by_cases hlt : (2 - 2 * x) / (4 + x) < 1 / 2
      · simp only [example6S_def, hlt, ↓reduceIte]; field_simp (discharger := linarith); ring
      · have hx0' : x = 0 := by
          have heq : (2 - 2 * x) / (4 + x) = 1 / 2 := le_antisymm
            (by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith) (le_of_not_gt hlt)
          rw [div_eq_div_iff (by linarith) (by norm_num)] at heq; linarith
        subst hx0'; simp only [example6S_def]; norm_num
    have hSb : example6S ((3 + 2 * x) / (6 - x)) = x := by
      have hge : ¬ (3 + 2 * x) / (6 - x) < 1 / 2 := by
        rw [not_lt, div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
      simp only [example6S_def, hge, ↓reduceIte]; field_simp (discharger := linarith); ring
    refine ⟨hZa, hZb, hZd, hZc, ?_, ?_, ?_, ?_⟩
    · rw [show example6T (Za x) = (2 - 2 * x) / (4 + x) by
        simp only [example6T_def, Za, show Za x < 1 / 2 by dsimp [Za]; linarith, ↓reduceIte]
        field_simp (discharger := linarith); ring, hSa]
    · have hTZb : example6T (Zb x) = (3 + 2 * x) / (6 - x) := by
        by_cases hlt : Zb x < 1 / 2
        · simp only [example6T_def, Zb, hlt, ↓reduceIte]; field_simp (discharger := linarith); ring
        · have hx1' : x = 1 := by
            have heq : Zb x = 1 / 2 :=
              le_antisymm hZb.2 (le_of_not_gt hlt); dsimp [Zb] at heq; linarith
          subst hx1'; simp only [example6T_def, Zb]; norm_num
      rw [hTZb, hSb]
    · rw [show example6T (Zd x) = (3 + 2 * x) / (6 - x) by
        simp only [example6T_def, Zd, not_lt.mpr hZd.1, ↓reduceIte]
        field_simp (discharger := linarith); ring, hSb]
    · rw [show example6T (Zc x) = (2 - 2 * x) / (4 + x) by
        simp only [example6T_def, Zc, show ¬ Zc x < 1 / 2 by linarith [hZc.1], ↓reduceIte]
        field_simp (discharger := linarith); ring, hSa]
  · refine ⟨?_, ?_, ?_, ?_,
      (((hasDerivAt_id x).const_mul (3 / 10 : ℝ)).const_sub (3 / 10)).congr_deriv (by ring),
      (((hasDerivAt_id x).const_mul (1 / 5 : ℝ)).const_add (3 / 10)).congr_deriv (by ring),
      (((hasDerivAt_id x).const_mul (1 / 5 : ℝ)).const_sub (7 / 10)).congr_deriv (by ring),
      (((hasDerivAt_id x).const_mul (3 / 10 : ℝ)).const_add (7 / 10)).congr_deriv (by ring),
      ?_, ?_, ?_, ?_, ?_⟩ <;> first
      | (rw [mobiusJacobian_def]; simp only [mobiusJacobian_def, M_Za, M_Zb, M_Zd, M_Zc,
           Matrix.det_fin_two, Matrix.of_apply]; norm_num)
      | (rw [mobiusEval_def]; simp only [M_Za, M_Zb, M_Zd, M_Zc, Matrix.of_apply, Za, Zb, Zd, Zc]
         ring)

/-- **Example 6 (Kuzmin densities for $U$ and $Z$)**: For $S = \mathrm{example6S}$ and
$T = \mathrm{example6T}$, all four inverse branches of $U = T \circ S$ fix $\kappa = -2$, so
$\xi = -1/\kappa = 1/2$, the common adjoint image for $Z = S \circ T$ is
$\eta = V_{M_a^T}(1/2) = V_{M_b^T}(1/2) = 0$ (which happens to coincide with $S(1/2) = 0$ in
Example 6), $h(x) = 1/(2 + x)^2$ satisfies Kuzmin's equation for $U$, the pushforward
$h(V_\alpha(x))\omega_\alpha(x) + h(V_\beta(x))\omega_\beta(x) = 1/6$ is constant, and $g(x) = 1$
satisfies Kuzmin's equation for $Z = S \circ T$ via the actual `mobiusJacobian`s
$3/10, 1/5, 1/5, 3/10$ of $Z_a, Z_b, Z_d, Z_c$. -/
theorem example_6_densities (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    let h : ℝ → ℝ := fun t ↦ 1 / (2 + t) ^ 2
    let Va : ℝ → ℝ := fun t ↦ (2 - 2 * t) / (4 + t)
    let Vb : ℝ → ℝ := fun t ↦ (3 + 2 * t) / (6 - t)
    let Ua : ℝ → ℝ := fun t ↦ (6 * t) / (20 + 7 * t)
    let Ub : ℝ → ℝ := fun t ↦ (8 - 2 * t) / (16 + 11 * t)
    let Uc : ℝ → ℝ := fun t ↦ (4 + 4 * t) / (8 + 3 * t)
    let Ud : ℝ → ℝ := fun t ↦ (20 + 4 * t) / (20 + 13 * t)
    let M_Za : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ match i, j with | 0, 0 => 10 | 0, 1 => 0 | 1, 0 => 3 | 1, 1 => -3
    let M_Zb : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ match i, j with | 0, 0 => 10 | 0, 1 => 0 | 1, 0 => 3 | 1, 1 => 2
    let M_Zd : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ match i, j with | 0, 0 => 10 | 0, 1 => 0 | 1, 0 => 7 | 1, 1 => -2
    let M_Zc : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ match i, j with | 0, 0 => 10 | 0, 1 => 0 | 1, 0 => 7 | 1, 1 => 3
    (Ua (-2) = -2 ∧ Ub (-2) = -2 ∧ Uc (-2) = -2 ∧ Ud (-2) = -2) ∧
    h (Ua x) * (120 / (20 + 7 * x) ^ 2) +
      h (Ub x) * (120 / (16 + 11 * x) ^ 2) +
      h (Uc x) * (20 / (8 + 3 * x) ^ 2) +
      h (Ud x) * (180 / (20 + 13 * x) ^ 2) = h x ∧
    h (Va x) * (10 / (4 + x) ^ 2) + h (Vb x) * (15 / (6 - x) ^ 2) = 1 / 6 ∧
    1 * mobiusJacobian M_Za x + 1 * mobiusJacobian M_Zb x +
      1 * mobiusJacobian M_Zd x + 1 * mobiusJacobian M_Zc x = 1 := by
  intro h Va Vb Ua Ub Uc Ud M_Za M_Zb M_Zd M_Zc
  dsimp only [h, Va, Vb, Ua, Ub, Uc, Ud]
  refine ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ?_, ?_, ?_⟩
  · field_simp (discharger := linarith); ring
  · field_simp (discharger := linarith); ring
  · simp only [mobiusJacobian_def, M_Za, M_Zb, M_Zd, M_Zc, Matrix.det_fin_two, Matrix.of_apply]
    norm_num

private lemma example6S_branch0 : ∀ x ∈ Ioo (0 : ℝ) 1,
    mobiusEval (mat2 4 1 2 (-2)) x ∈ Ioo 0 (1 / 2) ∧
      example6S (mobiusEval (mat2 4 1 2 (-2)) x) = x := fun x hx ↦ by
  rw [mobiusEval_mat2]; have hden : 0 < 4 + 1 * x := by linarith [hx.1]
  have hlt : (2 + -2 * x) / (4 + 1 * x) < 1 / 2 := by rw [div_lt_iff₀ hden]; linarith [hx.1]
  refine ⟨⟨div_pos (by linarith [hx.2]) hden, hlt⟩, ?_⟩
  rw [example6S_def]; simp only [hlt, ↓reduceIte]
  exact mobius_comp_rat (2 + -2 * x) (4 + 1 * x) (ne_of_gt hden)
    (a := 2) (b := -4) (c := 2) (d := 1) (by ring) (by ring) (by intro h0; linarith) (by ring)

private lemma example6S_branch1 : ∀ x ∈ Ioo (0 : ℝ) 1,
    mobiusEval (mat2 6 (-1) 3 2) x ∈ Ioo (1 / 2) 1 ∧
      example6S (mobiusEval (mat2 6 (-1) 3 2) x) = x := fun x hx ↦ by
  rw [mobiusEval_mat2]; have hden : 0 < 6 + -1 * x := by linarith [hx.2]
  have hgt : 1 / 2 < (3 + 2 * x) / (6 + -1 * x) := by rw [lt_div_iff₀ hden]; linarith [hx.1]
  refine ⟨⟨hgt, by rw [div_lt_one hden]; linarith [hx.2]⟩, ?_⟩
  rw [example6S_def]; simp only [not_lt.mpr (le_of_lt hgt), ↓reduceIte]
  exact mobius_comp_rat (3 + 2 * x) (6 + -1 * x) (ne_of_gt hden)
    (a := -3) (b := 6) (c := 2) (d := 1) (by ring) (by ring) (by intro h0; linarith) (by ring)

private lemma example6_sd_half :
    (volume.restrict (Icc (0 : ℝ) 1)).withDensity
        (fun x ↦ ENNReal.ofReal (singularDualDensity (1 / 2) x)) = ENNReal.ofReal 4 •
      (volume.restrict (Icc (0 : ℝ) 1)).withDensity (fun x ↦ ENNReal.ofReal (1 / (2 + x) ^ 2)) := by
  rw [← withDensity_smul (ENNReal.ofReal 4) (f := fun x : ℝ ↦ ENNReal.ofReal (1 / (2 + x) ^ 2))
    (ENNReal.measurable_ofReal.comp
      (measurable_const.div ((measurable_const.add measurable_id).pow_const 2)))]
  congr 1; ext x; simp only [Pi.smul_apply, smul_eq_mul]
  rw [singularDualDensity_def, show (1 + (1 / 2 : ℝ) * x) ^ 2 = (2 + x) ^ 2 / 4 by ring,
    one_div_div, show (4 : ℝ) / (2 + x) ^ 2 = 4 * (1 / (2 + x) ^ 2) by ring,
    ENNReal.ofReal_mul (by norm_num)]

private lemma example6_sd_zero :
    (volume.restrict (Icc (0 : ℝ) 1)).withDensity
      (fun x ↦ ENNReal.ofReal (singularDualDensity 0 x)) = volume.restrict (Icc (0 : ℝ) 1) := by
  rw [show (fun x : ℝ ↦ ENNReal.ofReal (singularDualDensity 0 x)) = 1 from
    funext fun x ↦ by simp [singularDualDensity_def], withDensity_one]

private lemma example6S_surj0 :
    ∀ y ∈ Ioo (0 : ℝ) (1 / 2), ∃ x ∈ Ioo (0 : ℝ) 1, mobiusEval (mat2 4 1 2 (-2)) x = y :=
  surj_neg (by norm_num) fun _ hy ↦ ⟨by linarith [hy.1], by linarith [hy.2], by linarith [hy.1]⟩

private lemma example6S_surj1 :
    ∀ y ∈ Ioo (1 / 2 : ℝ) 1, ∃ x ∈ Ioo (0 : ℝ) 1, mobiusEval (mat2 6 (-1) 3 2) x = y :=
  surj_pos (by norm_num) fun _ hy ↦ ⟨by linarith [hy.1], by linarith [hy.1], by linarith [hy.2]⟩

private lemma example6_mapS :
    Measure.map example6S
        ((volume.restrict (Icc (0 : ℝ) 1)).withDensity (fun x ↦ ENNReal.ofReal (1 / (2 + x) ^ 2))) =
      ENNReal.ofReal (1 / 6) • volume.restrict (Icc (0 : ℝ) 1) := by
  have hpush := remark_singularDual_pushforward_measure example6S (mat2 4 1 2 (-2))
    (mat2 6 (-1) 3 2) (p := (1 / 2 : ℝ)) (ξ := (1 / 2 : ℝ)) (η := (0 : ℝ)) (by norm_num)
    (by norm_num) measurable_example6S example6S_branch0 example6S_branch1
    example6S_surj0 example6S_surj1
    (fun x hx ↦ by rw [mat2_den]; linarith [hx.1]) (fun x hx ↦ by rw [mat2_den]; linarith [hx.2])
    (by simp [mobiusEval_def, mat2]) (by simp [mobiusEval_def, mat2])
    (by simp [mat2]; norm_num) (by simp [mat2]; norm_num)
  rw [example6_sd_zero, show |(mat2 4 1 2 (-2)).det| /
      (mat2 4 1 2 (-2) 0 0 + mat2 4 1 2 (-2) 1 0 * (1 / 2)) ^ 2 +
      |(mat2 6 (-1) 3 2).det| /
      (mat2 6 (-1) 3 2 0 0 + mat2 6 (-1) 3 2 1 0 * (1 / 2)) ^ 2 = 2 / 3 by
    simp [mat2, Matrix.det_fin_two]; norm_num] at hpush
  have hmul := congr_arg (ENNReal.ofReal (1 / 4) • ·) hpush
  rw [← Measure.map_smul (hf := measurable_example6S.aemeasurable), example6_sd_half, ← smul_assoc,
    smul_eq_mul, ← ENNReal.ofReal_mul (by norm_num), smul_smul, ← ENNReal.ofReal_mul (by norm_num),
    show (1 / 4 : ℝ) * 4 = 1 by norm_num, show (1 / 4 : ℝ) * (2 / 3) = 1 / 6 by norm_num,
    ENNReal.ofReal_one, one_smul] at hmul
  exact hmul

private lemma example6_TS : MeasurePreserving (example6T ∘ example6S)
    ((volume.restrict (Icc (0 : ℝ) 1)).withDensity (fun x ↦ ENNReal.ofReal (1 / (2 + x) ^ 2)))
    ((volume.restrict (Icc (0 : ℝ) 1)).withDensity (fun x ↦ ENNReal.ofReal (1 / (2 + x) ^ 2))) := by
  refine measurePreserving_of_kuzmin_fourBranch (example6T ∘ example6S)
    (mat2 20 7 0 6) (mat2 16 11 8 (-2)) (mat2 8 3 4 4) (mat2 20 13 20 4)
    (p₁ := (2 / 9 : ℝ)) (p₂ := (1 / 2 : ℝ)) (p₃ := (8 / 11 : ℝ))
    (fun x ↦ 1 / (2 + x) ^ 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (measurable_example6T.comp measurable_example6S)
    (measurable_const.div ((measurable_const.add measurable_id).pow_const 2))
    (fun _ _ ↦ div_nonneg zero_le_one (sq_nonneg _))
    (fun x hx ↦ by
      rw [mobiusEval_mat2]; have hden : 0 < 20 + 7 * x := by linarith [hx.1]
      refine ⟨⟨div_pos (by linarith [hx.1]) hden, by rw [div_lt_iff₀ hden]; linarith [hx.2]⟩, ?_⟩
      rw [Function.comp_apply, show (0 + 6 * x) / (20 + 7 * x) = 6 * x / (20 + 7 * x) by ring]
      exact (example_6_maps_and_branches.2.1 x ⟨hx.1.le, hx.2.le⟩).2.2.2.2.1)
    (fun x hx ↦ by
      rw [mobiusEval_mat2]; have hden : 0 < 16 + 11 * x := by linarith [hx.1]
      refine ⟨⟨by rw [lt_div_iff₀ hden]; linarith [hx.2],
        by rw [div_lt_iff₀ hden]; linarith [hx.1]⟩, ?_⟩
      rw [Function.comp_apply, show (8 + -2 * x) / (16 + 11 * x) =
        (8 - 2 * x) / (16 + 11 * x) by ring]
      exact (example_6_maps_and_branches.2.1 x ⟨hx.1.le, hx.2.le⟩).2.2.2.2.2.1)
    (fun x hx ↦ by
      rw [mobiusEval_mat2]; have hden : 0 < 8 + 3 * x := by linarith [hx.1]
      refine ⟨⟨by rw [lt_div_iff₀ hden]; linarith [hx.1],
        by rw [div_lt_iff₀ hden]; linarith [hx.2]⟩, ?_⟩
      rw [Function.comp_apply]
      exact (example_6_maps_and_branches.2.1 x ⟨hx.1.le, hx.2.le⟩).2.2.2.2.2.2.1)
    (fun x hx ↦ by
      rw [mobiusEval_mat2]; have hden : 0 < 20 + 13 * x := by linarith [hx.1]
      refine ⟨⟨by rw [lt_div_iff₀ hden]; linarith [hx.2],
        by rw [div_lt_one hden]; linarith [hx.1]⟩, ?_⟩
      rw [Function.comp_apply]
      exact (example_6_maps_and_branches.2.1 x ⟨hx.1.le, hx.2.le⟩).2.2.2.2.2.2.2)
    (surj_pos (by norm_num) fun _ hy ↦ ⟨by linarith [hy.2], by linarith [hy.1], by linarith [hy.2]⟩)
    (surj_neg (by norm_num) fun _ hy ↦ ⟨by linarith [hy.1], by linarith [hy.2], by linarith [hy.1]⟩)
    (surj_pos (by norm_num) fun _ hy ↦ ⟨by linarith [hy.2], by linarith [hy.1], by linarith [hy.2]⟩)
    (surj_neg (by norm_num) fun _ hy ↦ ⟨by linarith [hy.1], by linarith [hy.2], by linarith [hy.1]⟩)
    (fun x hx ↦ by rw [mat2_den]; linarith [hx.1]) (fun x hx ↦ by rw [mat2_den]; linarith [hx.1])
    (fun x hx ↦ by rw [mat2_den]; linarith [hx.1]) (fun x hx ↦ by rw [mat2_den]; linarith [hx.1])
    (fun x hx ↦ by
      rw [mobiusEval_mat2, mobiusEval_mat2, mobiusEval_mat2, mobiusEval_mat2,
        mobiusJacobian_mat2, mobiusJacobian_mat2, mobiusJacobian_mat2, mobiusJacobian_mat2]
      have halg := (example_6_densities x hx.1.le hx.2.le).2.1; dsimp only at halg
      rw [show (0 + 6 * x) / (20 + 7 * x) = 6 * x / (20 + 7 * x) by ring,
        show (8 + -2 * x) / (16 + 11 * x) = (8 - 2 * x) / (16 + 11 * x) by ring,
        show |20 * (6 : ℝ) - 7 * 0| / (20 + 7 * x) ^ 2 = 120 / (20 + 7 * x) ^ 2 by norm_num,
        show |16 * (-2 : ℝ) - 11 * 8| / (16 + 11 * x) ^ 2 = 120 / (16 + 11 * x) ^ 2 by norm_num]
      rw [show |8 * (4 : ℝ) - 3 * 4| / (8 + 3 * x) ^ 2 = 20 / (8 + 3 * x) ^ 2 by norm_num,
        show |20 * (4 : ℝ) - 13 * 20| / (20 + 13 * x) ^ 2 = 180 / (20 + 13 * x) ^ 2 by norm_num]
      linear_combination halg)

/-- **Example 6 (measure-preserving maps on $[0, 1]$)**:
The singular dual measure $\mu_U$ with density $h_6(x) = 1/(2 + x)^2$ on $[0, 1]$ is positive and
finite, $S_* \mu_U = (1/6) \cdot \mu_Z$ where $\mu_Z$ is Lebesgue measure restricted to $[0, 1]$,
$U = T \circ S$ preserves $\mu_U$, and $Z = S \circ T$ preserves $\mu_Z$. -/
theorem example_6_measurePreserving :
    let h₆ : ℝ → ℝ := fun x ↦ 1 / (2 + x) ^ 2
    let μU := (volume.restrict (Icc (0 : ℝ) 1)).withDensity (fun x ↦ ENNReal.ofReal (h₆ x))
    let μZ := volume.restrict (Icc (0 : ℝ) 1)
    (0 < μU (Icc 0 1) ∧ μU (Icc 0 1) < ⊤) ∧
    Measure.map example6S μU = ENNReal.ofReal (1 / 6) • μZ ∧
    MeasurePreserving (example6T ∘ example6S) μU μU ∧
    MeasurePreserving (example6S ∘ example6T) μZ μZ := by
  intro h₆ μU μZ
  have hμU_pos : 0 < μU (Icc 0 1) := withDensity_pos_of_lower (c := 1 / 9) (by norm_num) fun x hx ↦
    one_div_le_one_div_of_le (sq_pos_of_pos (by linarith [hx.1])) (by nlinarith [hx.1, hx.2])
  have hμU_fin : μU (Icc 0 1) < ⊤ := withDensity_lt_top_of_upper (C := 1 / 4) fun x hx ↦
    one_div_le_one_div_of_le (by norm_num) (by nlinarith [hx.1])
  have hST : MeasurePreserving (example6S ∘ example6T) μZ μZ := by
    have hTS_sd : MeasurePreserving (example6T ∘ example6S)
        ((volume.restrict (Icc (0 : ℝ) 1)).withDensity
          fun x ↦ ENNReal.ofReal (singularDualDensity (1 / 2) x))
        ((volume.restrict (Icc (0 : ℝ) 1)).withDensity
          fun x ↦ ENNReal.ofReal (singularDualDensity (1 / 2) x)) :=
      ⟨example6_TS.measurable, by
        rw [example6_sd_half, Measure.map_smul
          (hf := (measurable_example6T.comp measurable_example6S).aemeasurable),
          example6_TS.map_eq]⟩
    have hswap := remark_singularDual_comp_swap example6S example6T (mat2 4 1 2 (-2))
      (mat2 6 (-1) 3 2) (p := (1 / 2 : ℝ)) (ξ := (1 / 2 : ℝ)) (η := (0 : ℝ)) (by norm_num)
      (by norm_num) measurable_example6S measurable_example6T example6S_branch0 example6S_branch1
      example6S_surj0 example6S_surj1
      (fun x hx ↦ by rw [mat2_den]; linarith [hx.1]) (fun x hx ↦ by rw [mat2_den]; linarith [hx.2])
      (by simp [mobiusEval_def, mat2]) (by simp [mobiusEval_def, mat2])
      (by simp [mat2]; norm_num) (by simp [mat2]; norm_num)
      (Or.inl (by simp [mat2, Matrix.det_fin_two]; norm_num)) hTS_sd
    rwa [example6_sd_zero] at hswap
  exact ⟨⟨hμU_pos, hμU_fin⟩, example6_mapS, example6_TS, hST⟩

end Example6

end Papers.arxiv_2602_19744
