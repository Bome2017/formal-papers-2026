module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hari M. Srivastava, Pradip Das, Firdoshi
   Parveen, "Sharp Bounds for Higher-Order Schippers Functionals Associated with Lune and Bean
   Domains", arXiv:2608.06667, https://arxiv.org/abs/2608.06667. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_06667.Defs

import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.SqrtDeriv
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.Compact
import Papers.arxiv_2608_06667.CaratheodoryLemmas
import Papers.arxiv_2608_06667.ChoiKimSugawa

/-!
# Sharp Third- and Fourth-Order Schippers Bounds for the Bean Bounded-Turning Class

This module formalizes under standard Lean axioms Section 3.3 of H. M. Srivastava, P. Das, and
F. Parveen (`arXiv:2608.06667`), establishing sharp upper bounds, extremal realizations,
uniqueness properties, and compiled-source discrepancies refutations for higher-order Schippers
Schwarzian functionals on the Nandhini–Sruthakeerthi bean bounded-turning class
$\mathcal{BT}_{\mathfrak{B}}$ (`IsBeanBoundedTurning`):

1. **Carathéodory coefficient parameterization of $\mathcal{BT}_{\mathfrak{B}}$**: exact formulas
   expressing the Maclaurin coefficients $a_2, a_3, a_4$ of $f \in \mathcal{BT}_{\mathfrak{B}}$
   in terms of a normalized Carathéodory witness $p \in \mathcal{P}$, together with the sharp
   second-coefficient bound $|a_2| \le 1 / 4$.
2. **Sharp third-order Schippers bound $|\sigma_3(f)(0)| \le 1$ and repaired extremal $f_5$**:
   proof via the Ma–Minda Fekete–Szegö inequality at $v = 13 / 16$, construction of the repaired
   twofold-symmetric extremal `beanExtremalThree` ($f_5'(z) = \sqrt{1 + \tanh(z^2)}$), odd
   symmetry on `Metric.ball (0 : ℂ) 1`, and bidirectional equality characterization up to disk
   rotation.
3. **Genuine-carrier refutations of the printed integral candidate for $f_5$**: proof that the
   integrand $\zeta \mapsto \sqrt{1 + \tanh(\zeta^2 / (1 + \zeta^2))}$ is not subordinate to
   `beanDomFun`, that no function in `IsBeanBoundedTurning` has this derivative on
   `Metric.ball (0 : ℂ) 1`, and that its radial primitive `beanPrintedCandidateThree` does not
   belong to `IsBeanBoundedTurning`.
4. **Sharp fourth-order Schippers bound $|\sigma_4(f)(0)| \le 3$, uniqueness, and extremal $f_6$**:
   proof via Cho–Kowalczyk–Lecko parameterization and the Choi–Kim–Sugawa disk maximum formula,
   uniqueness of vanishing initial coefficients $a_2 = a_3 = 0$ (and bidirectional rotational
   uniqueness) at equality, threefold-symmetric extremal `beanExtremalFour`
   ($f_6'(z) = \sqrt{1 + \tanh(z^3)}$), and the sharp Carathéodory cubic bound
   $|c_3 - \frac{19}{12} c_1 c_2 + \frac{9}{16} c_1^3| \le 2$ used for Grunsky coefficient bounds.

## Main declarations

In namespace `Papers.arxiv_2608_06667`:
- `exists_caratheodory_coeff_of_isBeanBoundedTurning`,
  `IsBeanBoundedTurning.norm_taylorCoeffZero_two_le`
- `IsBeanBoundedTurning.norm_schippersDeriv_three_zero_le`, `beanExtremalThree`,
  `isBeanBoundedTurning_beanExtremalThree`, `norm_schippersDeriv_three_beanExtremalThree_zero`,
  `beanExtremalThree_neg`, `IsBeanBoundedTurning.norm_schippersDeriv_three_zero_eq_one_iff`
- `beanPrintedCandidateThree`, `not_isSubordinate_beanPrintedIntegrand`,
  `not_exists_isBeanBoundedTurning_deriv_eq_printed`,
  `not_isBeanBoundedTurning_beanPrintedCandidateThree`
- `IsBeanBoundedTurning.norm_schippersDeriv_four_zero_le`,
  `IsBeanBoundedTurning.taylorCoeffZero_two_three_eq_zero_of_norm_schippersDeriv_four_eq_three`,
  `IsBeanBoundedTurning.norm_schippersDeriv_four_zero_eq_three_iff`, `beanExtremalFour`,
  `isBeanBoundedTurning_beanExtremalFour`, `norm_schippersDeriv_four_beanExtremalFour_zero`,
  `beanExtremalFour_mul_of_cube_eq_one`, `beanBoundedTurning_schippersDeriv_sharp_bounds`
- `norm_caratheodory_cubic_bean_grunsky_le`

## Source correspondence

In `FD_PD.tex` (`arXiv:2608.06667`, Section 3.3, lines 770–1056,
and Section 4.2, line 1093):
- Carathéodory coefficient relations `\label{eq:a2_final}`, and
  `\label{eq:a4_final}` (lines 811–815) and bound $|a_2| \le 1 / 4$ (line 1093):
  `exists_caratheodory_coeff_of_isBeanBoundedTurning`,
  `IsBeanBoundedTurning.norm_taylorCoeffZero_two_le`.
- Theorem 3.3 (`\label{thm3}`, lines 774–791), part (i) bound and repaired sharpness (lines
  820–872): `IsBeanBoundedTurning.norm_schippersDeriv_three_zero_le`, `beanExtremalThree`,
  `beanExtremalThree_eq_diskIntegralZero`, `isBeanBoundedTurning_beanExtremalThree`,
  `taylorCoeffZero_beanExtremalThree_two`, `taylorCoeffZero_beanExtremalThree_three`,
  `schippersDeriv_three_beanExtremalThree_zero`, `norm_schippersDeriv_three_beanExtremalThree_zero`,
  `beanExtremalThree_neg`, `IsBeanBoundedTurning.norm_schippersDeriv_three_zero_eq_one_iff`.
- Theorem 3.3, part (ii) bound, uniqueness remark (line 1012), and threefold
  symmetric extremal (`\label{fig:threefold_mapping_f6}`, lines 876–1055):
  `IsBeanBoundedTurning.norm_schippersDeriv_four_zero_le`,
  `IsBeanBoundedTurning.taylorCoeffZero_two_three_eq_zero_of_norm_schippersDeriv_four_eq_three`,
  `IsBeanBoundedTurning.norm_schippersDeriv_four_zero_eq_three_iff`, `beanExtremalFour`,
  `beanExtremalFour_eq_diskIntegralZero`, `isBeanBoundedTurning_beanExtremalFour`,
  `taylorCoeffZero_beanExtremalFour_two`, `taylorCoeffZero_beanExtremalFour_three`,
  `taylorCoeffZero_beanExtremalFour_four`, `schippersDeriv_four_beanExtremalFour_zero`,
  `norm_schippersDeriv_four_beanExtremalFour_zero`, `beanExtremalFour_mul_of_cube_eq_one`,
  `beanBoundedTurning_schippersDeriv_sharp_bounds`.
- Auxiliary sharp Carathéodory cubic bound for Section 4.2 Grunsky estimate:
  `norm_caratheodory_cubic_bean_grunsky_le`.

## Formalization Notes

In `FD_PD.tex` (`arXiv:2608.06667`), the statement of Theorem 3.3 (`\label{thm3}`, lines
783–784) prints the third-order extremal candidate as
$f_5(z) = \int_0^z \sqrt{1 + \tanh(\zeta^2 / (1 + \zeta^2))}\, d\zeta$, whereas the proof on line
833 defines $f_5'(z) = \mathfrak{B}(z^2) = \sqrt{1 + \tanh(z^2)}$. At $z_0 = \frac{9}{10} i \in
\mathbb{D}$, $z_0^2 / (1 + z_0^2) = -81 / 19$, so the squared modulus of the printed integrand is
$2 / (1 + e^{162 / 19}) < 2 / (1 + e^2)$, strictly below the lower modulus bound of `beanDomFun`
on `Metric.ball (0 : ℂ) 1`. Consequently, the printed integrand is not subordinate to `beanDomFun`
(`not_isSubordinate_beanPrintedIntegrand`), no function in `IsBeanBoundedTurning` has that
derivative (`not_exists_isBeanBoundedTurning_deriv_eq_printed`), and its radial primitive
`beanPrintedCandidateThree` does not belong to `IsBeanBoundedTurning`
(`not_isBeanBoundedTurning_beanPrintedCandidateThree`). The proof's choice
`beanExtremalThree = beanRealize (fun z ↦ z ^ 2)` belongs to `IsBeanBoundedTurning` and attains
$|\sigma_3(f_5)(0)| = 1$. See `README.md#formalization-notes`.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped Interval Real

namespace Papers.arxiv_2608_06667

/-! ### 1. Carathéodory coefficient parameterization of $\mathcal{BT}_{\mathfrak{B}}$ -/

section CaratheodoryParameterization

private lemma taylorCoeffZero_deriv (f : ℂ → ℂ) (n : ℕ) :
    Complex.taylorCoeffZero (deriv f) n =
      ((n + 1 : ℕ) : ℂ) * Complex.taylorCoeffZero f (n + 1) := by
  rw [Complex.taylorCoeffZero_def, Complex.taylorCoeffZero_def, iteratedDeriv_succ',
    Nat.factorial_succ, Nat.cast_mul]
  have hne : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  field_simp [hne]

private lemma isSchwarzMap_pow {k : ℕ} (hk : 1 ≤ k) :
    Complex.IsSchwarzMap (fun z : ℂ ↦ z ^ k) := by
  refine Complex.isSchwarzMap_iff.mpr
    ⟨differentiableOn_id.pow k, fun z hz ↦ ?_, zero_pow (by omega)⟩
  rw [mem_ball_zero_iff, norm_pow]
  exact pow_lt_one₀ (norm_nonneg z) (mem_ball_zero_iff.mp hz) (by omega)

private lemma exists_caratheodory_deriv_and_coeff_of_isBeanBoundedTurning {f : ℂ → ℂ}
    (hf : IsBeanBoundedTurning f) :
    ∃ p : ℂ → ℂ, Complex.IsNormalizedCaratheodory p ∧
      Set.EqOn (deriv f) (beanDomFun ∘ Complex.cayleySchwarzMap p) (Metric.ball 0 1) ∧
      Complex.taylorCoeffZero f 2 = Complex.taylorCoeffZero p 1 / 8 ∧
      Complex.taylorCoeffZero f 3 =
        Complex.taylorCoeffZero p 2 / 12 - (5 / 96 : ℂ) * Complex.taylorCoeffZero p 1 ^ 2 ∧
      Complex.taylorCoeffZero f 4 =
        Complex.taylorCoeffZero p 3 / 16 -
          (5 / 64 : ℂ) * Complex.taylorCoeffZero p 1 * Complex.taylorCoeffZero p 2 +
          (31 / 1536 : ℂ) * Complex.taylorCoeffZero p 1 ^ 3 := by
  obtain ⟨ω, hω, heq, _, hd1, hd2, hd3⟩ :=
    exists_isSchwarzMap_taylorCoeffZero_three hf.isSubordinate differentiableOn_beanDomFun
  let p : ℂ → ℂ := fun z ↦ (1 + ω z) / (1 - ω z)
  have hp : Complex.IsNormalizedCaratheodory p :=
    Complex.isNormalizedCaratheodory_iff_exists_schwarz.mpr
      ⟨ω, hω.differentiableOn, hω.map_zero, fun _ hz ↦ hω.norm_le_norm hz, fun _ _ ↦ rfl⟩
  have hω_eq : Set.EqOn ω (Complex.cayleySchwarzMap p) (Metric.ball 0 1) := fun z hz ↦ by
    have hω_lt : ‖ω z‖ < 1 := mem_ball_zero_iff.mp (hω.mapsTo hz)
    have h1ω : 1 - ω z ≠ 0 := (isUnit_one_sub_of_norm_lt_one hω_lt).ne_zero
    have hp1 : p z + 1 ≠ 0 := (cayleySchwarzMap_eq_sub_one_div_add_one hp hz).1
    rw [Complex.cayleySchwarzMap_apply]
    dsimp only [p]
    field_simp [h1ω, hp1]
    ring
  have hω1 : Complex.taylorCoeffZero ω 1 = Complex.taylorCoeffZero p 1 / 2 :=
    (Complex.taylorCoeffZero_congr_ball hω_eq 1).trans (taylorCoeffZero_cayleySchwarzMap_one hp)
  have hω2 : Complex.taylorCoeffZero ω 2 =
      (Complex.taylorCoeffZero p 2 - Complex.taylorCoeffZero p 1 ^ 2 / 2) / 2 :=
    (Complex.taylorCoeffZero_congr_ball hω_eq 2).trans (taylorCoeffZero_cayleySchwarzMap_two hp)
  have hω3 : Complex.taylorCoeffZero ω 3 =
      (Complex.taylorCoeffZero p 3 - Complex.taylorCoeffZero p 1 * Complex.taylorCoeffZero p 2 +
        Complex.taylorCoeffZero p 1 ^ 3 / 4) / 2 :=
    (Complex.taylorCoeffZero_congr_ball hω_eq 3).trans (taylorCoeffZero_cayleySchwarzMap_three hp)
  rw [taylorCoeffZero_deriv, taylorCoeffZero_beanDomFun_one, hω1] at hd1
  rw [taylorCoeffZero_deriv, taylorCoeffZero_beanDomFun_one, taylorCoeffZero_beanDomFun_two,
    hω1, hω2] at hd2
  rw [taylorCoeffZero_deriv, taylorCoeffZero_beanDomFun_one, taylorCoeffZero_beanDomFun_two,
    taylorCoeffZero_beanDomFun_three, hω1, hω2, hω3] at hd3
  refine ⟨p, hp, fun z hz ↦ (heq hz).trans (by simp only [Function.comp_apply, hω_eq hz]),
    ?_, ?_, ?_⟩
  · push_cast at hd1; linear_combination hd1 / 2
  · push_cast at hd2; linear_combination hd2 / 3
  · push_cast at hd3; linear_combination hd3 / 4

/-- Carathéodory coefficient parameterization of initial Maclaurin coefficients in
`IsBeanBoundedTurning`: for every $f \in \mathcal{BT}_{\mathfrak{B}}$, there exists a normalized
Carathéodory function $p \in \mathcal{P}$ expressing $a_2, a_3, a_4$ in terms of $c_1, c_2, c_3$. -/
theorem exists_caratheodory_coeff_of_isBeanBoundedTurning {f : ℂ → ℂ}
    (hf : IsBeanBoundedTurning f) :
    ∃ p : ℂ → ℂ, Complex.IsNormalizedCaratheodory p ∧
      Complex.taylorCoeffZero f 2 = Complex.taylorCoeffZero p 1 / 8 ∧
      Complex.taylorCoeffZero f 3 =
        Complex.taylorCoeffZero p 2 / 12 - (5 / 96 : ℂ) * Complex.taylorCoeffZero p 1 ^ 2 ∧
      Complex.taylorCoeffZero f 4 =
        Complex.taylorCoeffZero p 3 / 16 -
          (5 / 64 : ℂ) * Complex.taylorCoeffZero p 1 * Complex.taylorCoeffZero p 2 +
          (31 / 1536 : ℂ) * Complex.taylorCoeffZero p 1 ^ 3 := by
  obtain ⟨p, hp, _, ha2, ha3, ha4⟩ :=
    exists_caratheodory_deriv_and_coeff_of_isBeanBoundedTurning hf
  exact ⟨p, hp, ha2, ha3, ha4⟩

/-- Second-coefficient bound for `IsBeanBoundedTurning`: every $f \in \mathcal{BT}_{\mathfrak{B}}$
satisfies $\|a_2\| \le 1 / 4$. -/
theorem IsBeanBoundedTurning.norm_taylorCoeffZero_two_le {f : ℂ → ℂ}
    (hf : IsBeanBoundedTurning f) :
    ‖Complex.taylorCoeffZero f 2‖ ≤ 1 / 4 := by
  obtain ⟨p, hp, ha2, _, _⟩ := exists_caratheodory_coeff_of_isBeanBoundedTurning hf
  have hc1 := norm_taylorCoeffZero_le_two_of_isNormalizedCaratheodory hp (by decide : 1 ≤ 1)
  rw [ha2, norm_div, Complex.norm_ofNat]
  linarith

end CaratheodoryParameterization

/-! ### 2. Sharp third-order Schippers bound and repaired extremal $f_5$ -/

section ThirdOrderBoundAndExtremal

/-- Sharp third-order Schippers bound on `IsBeanBoundedTurning`: every
$f \in \mathcal{BT}_{\mathfrak{B}}$ satisfies $\|\sigma_3(f)(0)\| \le 1$. -/
theorem IsBeanBoundedTurning.norm_schippersDeriv_three_zero_le {f : ℂ → ℂ}
    (hf : IsBeanBoundedTurning f) :
    ‖schippersDeriv 3 f 0‖ ≤ 1 := by
  obtain ⟨p, hp, ha2, ha3, _⟩ := exists_caratheodory_coeff_of_isBeanBoundedTurning hf
  have hrew : schippersDeriv 3 f 0 =
      (1 / 2 : ℂ) * (Complex.taylorCoeffZero p 2 -
        ((13 / 16 : ℝ) : ℂ) * Complex.taylorCoeffZero p 1 ^ 2) := by
    rw [schippersDeriv_three_zero hf.isNormalizedAnalytic, ha2, ha3]
    push_cast
    ring
  have hfs := norm_caratheodory_feketeSzego_real_le hp (13 / 16)
  rw [maMindaFeketeBound_of_mem_Icc (by norm_num : (13 / 16 : ℝ) ∈ Set.Icc 0 1)] at hfs
  rw [hrew, norm_mul, norm_div, norm_one, Complex.norm_ofNat]
  linarith

/-- Repaired third-order bean extremal function
$f_5(z) = \int_0^z \sqrt{1 + \tanh(\zeta^2)}\, d\zeta$, defined as `beanRealize (fun z ↦ z ^ 2)`. -/
noncomputable def beanExtremalThree : ℂ → ℂ :=
  beanRealize (fun z ↦ z ^ 2)

/-- Function-level definitional formula for `beanExtremalThree`. -/
theorem beanExtremalThree_def : beanExtremalThree = beanRealize (fun z ↦ z ^ 2) := by rfl

/-- Pointwise evaluation formula for `beanExtremalThree`. -/
@[simp, grind =]
theorem beanExtremalThree_apply (z : ℂ) :
    beanExtremalThree z = beanRealize (fun z ↦ z ^ 2) z := by rfl

/-- Explicit `diskIntegralZero` representation of `beanExtremalThree`. -/
theorem beanExtremalThree_eq_diskIntegralZero :
    beanExtremalThree = diskIntegralZero (fun ζ ↦ Complex.sqrt (1 + Complex.tanh (ζ ^ 2))) := by
  rw [beanExtremalThree_def, beanRealize_def]
  congr 1
  ext ζ
  simp only [Function.comp_apply, beanDomFun_apply]

/-- `beanExtremalThree` belongs to `IsBeanBoundedTurning`. -/
theorem isBeanBoundedTurning_beanExtremalThree : IsBeanBoundedTurning beanExtremalThree := by
  rw [beanExtremalThree_def]
  exact isBeanBoundedTurning_beanRealize (isSchwarzMap_pow (by decide : 1 ≤ 2))

/-- Complex derivative of `beanExtremalThree` on `Metric.ball (0 : ℂ) 1`. -/
theorem deriv_beanExtremalThree {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    deriv beanExtremalThree z = Complex.sqrt (1 + Complex.tanh (z ^ 2)) := by
  rw [beanExtremalThree_def, deriv_beanRealize (isSchwarzMap_pow (by decide : 1 ≤ 2)) hz,
    beanDomFun_apply]

/-- Second Maclaurin coefficient of `beanExtremalThree`: `0`. -/
theorem taylorCoeffZero_beanExtremalThree_two :
    Complex.taylorCoeffZero beanExtremalThree 2 = 0 := by
  have hω : Complex.IsSchwarzMap (fun z : ℂ ↦ z ^ 2) := isSchwarzMap_pow (by decide : 1 ≤ 2)
  have hg : DifferentiableOn ℂ (beanDomFun ∘ fun z : ℂ ↦ z ^ 2) (Metric.ball 0 1) :=
    differentiableOn_beanDomFun.comp hω.differentiableOn hω.mapsTo
  obtain ⟨_, hc1, _⟩ := Complex.taylorCoeffZero_comp_zero_one_two differentiableOn_beanDomFun hω
  have hω1 : Complex.taylorCoeffZero (fun z : ℂ ↦ z ^ 2) 1 = 0 := by
    rw [Complex.taylorCoeffZero_one, (hasDerivAt_pow 2 (0 : ℂ)).deriv]; simp
  rw [beanExtremalThree_def, beanRealize_def,
    taylorCoeffZero_diskIntegralZero_succ one_pos hg 1, hc1, hω1, mul_zero, zero_div]

/-- Third Maclaurin coefficient of `beanExtremalThree`: `1 / 6`. -/
theorem taylorCoeffZero_beanExtremalThree_three :
    Complex.taylorCoeffZero beanExtremalThree 3 = 1 / 6 := by
  have hω : Complex.IsSchwarzMap (fun z : ℂ ↦ z ^ 2) := isSchwarzMap_pow (by decide : 1 ≤ 2)
  have hg : DifferentiableOn ℂ (beanDomFun ∘ fun z : ℂ ↦ z ^ 2) (Metric.ball 0 1) :=
    differentiableOn_beanDomFun.comp hω.differentiableOn hω.mapsTo
  obtain ⟨_, _, hc2⟩ := Complex.taylorCoeffZero_comp_zero_one_two differentiableOn_beanDomFun hω
  have hω1 : Complex.taylorCoeffZero (fun z : ℂ ↦ z ^ 2) 1 = 0 := by
    rw [Complex.taylorCoeffZero_one, (hasDerivAt_pow 2 (0 : ℂ)).deriv]; simp
  have hω2 : Complex.taylorCoeffZero (fun z : ℂ ↦ z ^ 2) 2 = 1 := by
    have hd1 : deriv (fun z : ℂ ↦ z ^ 2) = fun z ↦ 2 * z :=
      funext fun z ↦ by simp [(hasDerivAt_pow 2 z).deriv]
    rw [Complex.taylorCoeffZero_two, iteratedDeriv_succ, iteratedDeriv_one, hd1,
      ((hasDerivAt_id' (0 : ℂ)).const_mul (2 : ℂ)).deriv]
    norm_num
  rw [beanExtremalThree_def, beanRealize_def,
    taylorCoeffZero_diskIntegralZero_succ one_pos hg 2, hc2, taylorCoeffZero_beanDomFun_one,
    hω1, hω2]
  norm_num

/-- Evaluation of $\sigma_3$ at `0` for `beanExtremalThree`: equals `1`. -/
theorem schippersDeriv_three_beanExtremalThree_zero :
    schippersDeriv 3 beanExtremalThree 0 = 1 := by
  rw [schippersDeriv_three_zero isBeanBoundedTurning_beanExtremalThree.isNormalizedAnalytic,
    taylorCoeffZero_beanExtremalThree_three, taylorCoeffZero_beanExtremalThree_two]
  norm_num

/-- Sharp attainment $\|\sigma_3(f_5)(0)\| = 1$ for `beanExtremalThree`. -/
theorem norm_schippersDeriv_three_beanExtremalThree_zero :
    ‖schippersDeriv 3 beanExtremalThree 0‖ = 1 := by
  rw [schippersDeriv_three_beanExtremalThree_zero, norm_one]

/-- Odd symmetry of `beanExtremalThree` on `Metric.ball (0 : ℂ) 1`. -/
theorem beanExtremalThree_neg :
    ∀ z ∈ Metric.ball (0 : ℂ) 1, beanExtremalThree (-z) = -beanExtremalThree z := by
  intro z hz
  let h : ℂ → ℂ := fun w ↦ beanExtremalThree (-w) + beanExtremalThree w
  have hd : ∀ w ∈ Metric.ball (0 : ℂ) 1, HasDerivAt h 0 w := fun w hw ↦ by
    have hnw : -w ∈ Metric.ball (0 : ℂ) 1 := by simpa using hw
    have hf_diff := isBeanBoundedTurning_beanExtremalThree.isNormalizedAnalytic.differentiableOn
    have hd1 : HasDerivAt (fun ζ ↦ beanExtremalThree (-ζ)) (-deriv beanExtremalThree (-w)) w :=
      (((hf_diff.differentiableAt (isOpen_ball.mem_nhds hnw)).hasDerivAt.comp w
        (hasDerivAt_id' w).neg).congr_deriv (by ring))
    have hd2 : HasDerivAt beanExtremalThree (deriv beanExtremalThree w) w :=
      (hf_diff.differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt
    refine (hd1.add hd2).congr_deriv ?_
    rw [deriv_beanExtremalThree hnw, deriv_beanExtremalThree hw, neg_sq, neg_add_cancel]
  have hconst := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0 : ℂ) 1).isPreconnected
    (fun w hw ↦ (hd w hw).differentiableAt.differentiableWithinAt)
    (fun w hw ↦ (hd w hw).deriv) hz (mem_ball_self one_pos)
  have h0 : h 0 = 0 := by simp [h]
  rw [h0] at hconst
  exact eq_neg_of_add_eq_zero_left hconst

/-- Bidirectional equality characterization for the third-order Schippers bound on
`IsBeanBoundedTurning`: for $f \in \mathcal{BT}_{\mathfrak{B}}$, $\|\sigma_3(f)(0)\| = 1$ holds if
and only if $f$ agrees on `Metric.ball (0 : ℂ) 1` with a disk rotation of `beanExtremalThree`. -/
theorem IsBeanBoundedTurning.norm_schippersDeriv_three_zero_eq_one_iff {f : ℂ → ℂ}
    (hf : IsBeanBoundedTurning f) :
    ‖schippersDeriv 3 f 0‖ = 1 ↔
      ∃ u : ℂ, ‖u‖ = 1 ∧
        Set.EqOn f (fun z ↦ u⁻¹ * beanExtremalThree (u * z)) (Metric.ball 0 1) := by
  refine ⟨fun heq ↦ ?_, ?_⟩
  · obtain ⟨p, hp, hderiv_eq, ha2, ha3, _⟩ :=
      exists_caratheodory_deriv_and_coeff_of_isBeanBoundedTurning hf
    have hrew : schippersDeriv 3 f 0 =
        (1 / 2 : ℂ) * (Complex.taylorCoeffZero p 2 -
          ((13 / 16 : ℝ) : ℂ) * Complex.taylorCoeffZero p 1 ^ 2) := by
      rw [schippersDeriv_three_zero hf.isNormalizedAnalytic, ha2, ha3]
      push_cast; ring
    have hnorm2 : ‖Complex.taylorCoeffZero p 2 -
        ((13 / 16 : ℝ) : ℂ) * Complex.taylorCoeffZero p 1 ^ 2‖ = 2 := by
      rw [hrew, norm_mul, norm_div, norm_one, Complex.norm_ofNat] at heq
      linarith
    obtain ⟨u, hu, hp_eq⟩ := (norm_caratheodory_feketeSzego_eq_iff_of_mem_Ioo hp
      (by norm_num : (0 : ℝ) < 13 / 16) (by norm_num : (13 / 16 : ℝ) < 1)).mp hnorm2
    have hu_ne : u ≠ 0 := fun h0 ↦ by simp [h0] at hu
    refine ⟨u, hu, fun z hz ↦ ?_⟩
    let g : ℂ → ℂ := fun w ↦ f w - u⁻¹ * beanExtremalThree (u * w)
    have hgd : ∀ w ∈ Metric.ball (0 : ℂ) 1, HasDerivAt g 0 w := fun w hw ↦ by
      have huw : u * w ∈ Metric.ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff] at hw ⊢; rwa [norm_mul, hu, one_mul]
      have h1u : 1 - (u * w) ^ 2 ≠ 0 := (isUnit_one_sub_of_norm_lt_one (by
        rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) (mem_ball_zero_iff.mp huw)
          (by decide))).ne_zero
      have hcay : Complex.cayleySchwarzMap p w = (u * w) ^ 2 := by
        rw [Complex.cayleySchwarzMap_apply, hp_eq hw]
        set q : ℂ := (u * w) ^ 2
        have hnum : (1 + q) / (1 - q) - 1 = (2 * q) / (1 - q) := by field_simp [h1u]; ring
        have hden : (1 + q) / (1 - q) + 1 = 2 / (1 - q) := by field_simp [h1u]; ring
        rw [hnum, hden, div_div_div_cancel_right₀ h1u]
        ring
      have hdL : HasDerivAt f (deriv f w) w :=
        (hf.isNormalizedAnalytic.differentiableOn.differentiableAt
          (isOpen_ball.mem_nhds hw)).hasDerivAt
      have hdR : HasDerivAt (fun ζ ↦ u⁻¹ * beanExtremalThree (u * ζ))
          (deriv beanExtremalThree (u * w)) w := by
        have hlin : HasDerivAt (fun ζ : ℂ ↦ u * ζ) u w := by
          simpa using (hasDerivAt_id' w).const_mul u
        exact (((isBeanBoundedTurning_beanExtremalThree.isNormalizedAnalytic.differentiableOn
          |>.differentiableAt (isOpen_ball.mem_nhds huw)).hasDerivAt.comp w hlin).const_mul
          u⁻¹).congr_deriv (by field_simp [hu_ne])
      refine (hdL.sub hdR).congr_deriv ?_
      rw [hderiv_eq hw, Function.comp_apply, hcay, deriv_beanExtremalThree huw, beanDomFun_apply,
        sub_self]
    have hconst := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0 : ℂ) 1).isPreconnected
      (fun w hw ↦ (hgd w hw).differentiableAt.differentiableWithinAt)
      (fun w hw ↦ (hgd w hw).deriv) hz (mem_ball_self one_pos)
    have hg0 : g 0 = 0 := by simp [g, hf.isNormalizedAnalytic.map_zero]
    rw [hg0] at hconst
    exact sub_eq_zero.mp hconst
  · rintro ⟨u, hu, heq⟩
    have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
    rw [schippersDeriv_congr_ball heq 3 h0,
      schippersDeriv_three_comp_rot_zero isBeanBoundedTurning_beanExtremalThree.isNormalizedAnalytic
        hu,
      norm_mul, norm_pow, hu, one_pow, one_mul, norm_schippersDeriv_three_beanExtremalThree_zero]

end ThirdOrderBoundAndExtremal

/-! ### 3. Genuine-carrier refutations of the printed candidate for $f_5$ -/

section PrintedCandidateRefutation

/-- The radial integral primitive of $\zeta \mapsto \sqrt{1 + \tanh(\zeta^2 / (1 + \zeta^2))}$. -/
noncomputable def beanPrintedCandidateThree (z : ℂ) : ℂ :=
  diskIntegralZero (fun ζ ↦ Complex.sqrt (1 + Complex.tanh (ζ ^ 2 / (1 + ζ ^ 2)))) z

/-- Function-level definitional formula for `beanPrintedCandidateThree`. -/
theorem beanPrintedCandidateThree_def :
    beanPrintedCandidateThree =
      diskIntegralZero (fun ζ ↦ Complex.sqrt (1 + Complex.tanh (ζ ^ 2 / (1 + ζ ^ 2)))) := by rfl

/-- Pointwise evaluation formula for `beanPrintedCandidateThree`. -/
@[simp, grind =]
theorem beanPrintedCandidateThree_apply (z : ℂ) :
    beanPrintedCandidateThree z =
      diskIntegralZero (fun ζ ↦ Complex.sqrt (1 + Complex.tanh (ζ ^ 2 / (1 + ζ ^ 2)))) z := by rfl

private noncomputable def printedIntegrand (ζ : ℂ) : ℂ :=
  Complex.sqrt (1 + Complex.tanh (ζ ^ 2 / (1 + ζ ^ 2)))

private def printedStrip : Set ℂ :=
  {ζ : ℂ | |ζ.re| < 1 / 1000 ∧ |ζ.im| < 95 / 100}

private lemma re_one_add_exp_neg_two_pos_of_abs_im_lt_half {u : ℂ} (hu : |u.im| < 1 / 2) :
    0 < (1 + Complex.exp (-2 * u)).re := by
  have hcos : 0 < Real.cos (2 * u.im) := by
    apply Real.cos_pos_of_mem_Ioo
    obtain ⟨h1, h2⟩ := abs_lt.mp hu
    exact ⟨by linarith [Real.two_le_pi], by linarith [Real.two_le_pi]⟩
  have hre : (1 + Complex.exp (-2 * u)).re =
      Real.exp (-2 * u.re) * (Real.exp (2 * u.re) + Real.cos (2 * u.im)) := by
    rw [Complex.add_re, Complex.one_re, Complex.exp_re]
    have hre_neg : (-2 * u).re = -2 * u.re := by simp
    have him_neg : (-2 * u).im = -(2 * u.im) := by simp
    rw [hre_neg, him_neg, Real.cos_neg, mul_add, ← Real.exp_add,
      show -2 * u.re + 2 * u.re = 0 by ring, Real.exp_zero]
  rw [hre]
  exact mul_pos (Real.exp_pos _) (add_pos (Real.exp_pos _) hcos)

private lemma one_add_tanh_eq_two_div_and_mem_slitPlane_of_abs_im_lt_half {u : ℂ}
    (hu : |u.im| < 1 / 2) :
    Complex.cosh u ≠ 0 ∧
      1 + Complex.tanh u = 2 / (1 + Complex.exp (-2 * u)) ∧
      1 + Complex.tanh u ∈ Complex.slitPlane := by
  have hre_pos := re_one_add_exp_neg_two_pos_of_abs_im_lt_half hu
  have h1e : 1 + Complex.exp (-2 * u) ≠ 0 :=
    fun h0 ↦ hre_pos.ne' (by rw [h0, Complex.zero_re])
  have h2cosh : 2 * Complex.cosh u = Complex.exp u * (1 + Complex.exp (-2 * u)) := by
    rw [Complex.two_cosh, mul_add, mul_one, ← Complex.exp_add]; congr 2; ring
  have hcosh : Complex.cosh u ≠ 0 := fun hc0 ↦ by
    have hmul : Complex.exp u * (1 + Complex.exp (-2 * u)) = 0 := by rw [← h2cosh, hc0, mul_zero]
    exact h1e ((mul_eq_zero.mp hmul).resolve_left (Complex.exp_ne_zero u))
  have htanh : 1 + Complex.tanh u = 2 / (1 + Complex.exp (-2 * u)) := by
    have hcs : Complex.cosh u + Complex.sinh u = Complex.exp u := Complex.cosh_add_sinh u
    set e : ℂ := Complex.exp (-2 * u)
    rw [Complex.tanh_eq_sinh_div_cosh]; field_simp [hcosh, h1e]
    linear_combination (1 + e) * hcs - h2cosh
  refine ⟨hcosh, htanh, Complex.mem_slitPlane_iff.mpr (Or.inl ?_)⟩
  rw [htanh]
  set w : ℂ := 1 + Complex.exp (-2 * u)
  have hw_ns : 0 < Complex.normSq w := Complex.normSq_pos.mpr h1e
  rw [show (2 : ℂ) / w = ((2 : ℝ) : ℂ) / w by norm_num, Complex.div_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, zero_div, add_zero]
  exact div_pos (mul_pos zero_lt_two hre_pos) hw_ns

private lemma norm_sq_printed_integrand_nine_tenths_I_lt :
    ‖printedIntegrand ((9 / 10 : ℂ) * Complex.I)‖ ^ 2 < 2 / (1 + Real.exp 2) := by
  unfold printedIntegrand
  have hval : ((9 / 10 : ℂ) * Complex.I) ^ 2 / (1 + ((9 / 10 : ℂ) * Complex.I) ^ 2) =
      ((-81 / 19 : ℝ) : ℂ) := by
    rw [mul_pow, Complex.I_sq]; push_cast; norm_num
  rw [hval, ← norm_pow, Complex.sq_sqrt]
  have him : |((-81 / 19 : ℝ) : ℂ).im| < 1 / 2 := by simp
  obtain ⟨_, htanh, _⟩ := one_add_tanh_eq_two_div_and_mem_slitPlane_of_abs_im_lt_half him
  have hexp : 1 + Complex.exp (-2 * ((-81 / 19 : ℝ) : ℂ)) =
      ((1 + Real.exp (162 / 19) : ℝ) : ℂ) := by
    rw [show -2 * ((-81 / 19 : ℝ) : ℂ) = ((162 / 19 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_exp]
    push_cast; rfl
  rw [htanh, hexp, norm_div, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]
  have hexp_lt : Real.exp 2 < Real.exp (162 / 19) := Real.exp_lt_exp.mpr (by norm_num)
  exact div_lt_div_of_pos_left zero_lt_two (by positivity) (by linarith)

/-- The printed integrand $\zeta \mapsto \sqrt{1 + \tanh(\zeta^2 / (1 + \zeta^2))}$ is not
subordinate to `beanDomFun` on `Metric.ball (0 : ℂ) 1`. -/
theorem not_isSubordinate_beanPrintedIntegrand :
    ¬ Complex.IsSubordinate
      (fun z ↦ Complex.sqrt (1 + Complex.tanh (z ^ 2 / (1 + z ^ 2)))) beanDomFun := by
  intro hsub
  obtain ⟨ω, hω, heq⟩ := Complex.isSubordinate_iff.mp hsub
  let z₀ : ℂ := (9 / 10 : ℂ) * Complex.I
  have hz₀ : z₀ ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_I, mul_one]; norm_num
  have hgt := two_div_one_add_exp_two_lt_norm_beanDomFun_sq (hω.mapsTo hz₀)
  have heq0 : printedIntegrand z₀ = beanDomFun (ω z₀) := heq hz₀
  rw [← heq0] at hgt
  linarith [norm_sq_printed_integrand_nine_tenths_I_lt]

/-- No function in `IsBeanBoundedTurning` has complex derivative equal to
$\sqrt{1 + \tanh(z^2 / (1 + z^2))}$ throughout `Metric.ball (0 : ℂ) 1`. -/
theorem not_exists_isBeanBoundedTurning_deriv_eq_printed :
    ¬ ∃ f : ℂ → ℂ, IsBeanBoundedTurning f ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1,
        deriv f z = Complex.sqrt (1 + Complex.tanh (z ^ 2 / (1 + z ^ 2))) := by
  rintro ⟨f, hf, hderiv⟩
  exact not_isSubordinate_beanPrintedIntegrand
    (hf.isSubordinate.congr_left fun z hz ↦ hderiv z hz)

private lemma isOpen_printedStrip : IsOpen printedStrip :=
  (isOpen_lt (continuous_abs.comp Complex.continuous_re) continuous_const).inter
    (isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const)

private lemma differentiableOn_printedIntegrand_strip :
    DifferentiableOn ℂ printedIntegrand printedStrip := by
  intro ζ hζ
  rcases hζ with ⟨hx, hy⟩
  have hre_den : 39 / 400 < (1 + ζ ^ 2).re := by
    have h1 : (1 + ζ ^ 2).re = 1 + ζ.re ^ 2 - ζ.im ^ 2 := by simp [sq]; ring
    have hy2 : ζ.im ^ 2 < (95 / 100) ^ 2 := by obtain ⟨hl, hu⟩ := abs_lt.mp hy; nlinarith
    rw [h1]; nlinarith [sq_nonneg ζ.re]
  have hden_ne : 1 + ζ ^ 2 ≠ 0 := fun h0 ↦ (by linarith : (0 : ℝ) < (1 + ζ ^ 2).re).ne'
    (by rw [h0, Complex.zero_re])
  have hns_den : (39 / 400) ^ 2 ≤ Complex.normSq (1 + ζ ^ 2) := by
    rw [Complex.normSq_apply]
    nlinarith [sq_nonneg (1 + ζ ^ 2).im]
  have him_den : |(1 + ζ ^ 2).im| < 1 / 500 := by
    have h1 : (1 + ζ ^ 2).im = 2 * ζ.re * ζ.im := by simp [sq]; ring
    rw [h1, abs_mul, abs_mul, abs_of_pos zero_lt_two]
    nlinarith [abs_nonneg ζ.re, abs_nonneg ζ.im]
  have him_quot : |(ζ ^ 2 / (1 + ζ ^ 2)).im| < 1 / 2 := by
    have hq : ζ ^ 2 / (1 + ζ ^ 2) = 1 - (1 + ζ ^ 2)⁻¹ := by field_simp [hden_ne]; ring
    rw [hq, Complex.sub_im, Complex.one_im, zero_sub, Complex.inv_im, abs_neg, abs_div, abs_neg,
      abs_of_pos (Complex.normSq_pos.mpr hden_ne)]
    have hpos : (0 : ℝ) < Complex.normSq (1 + ζ ^ 2) := Complex.normSq_pos.mpr hden_ne
    rw [div_lt_iff₀ hpos]
    nlinarith
  obtain ⟨hcosh, _, hslit⟩ := one_add_tanh_eq_two_div_and_mem_slitPlane_of_abs_im_lt_half him_quot
  have hrat_diff : DifferentiableAt ℂ (fun w : ℂ ↦ w ^ 2 / (1 + w ^ 2)) ζ :=
    (differentiableAt_id.pow 2).div ((differentiableAt_const (1 : ℂ)).add
      (differentiableAt_id.pow 2)) hden_ne
  have h1 : DifferentiableAt ℂ (fun w : ℂ ↦ Complex.sinh (w ^ 2 / (1 + w ^ 2))) ζ :=
    Complex.differentiable_sinh.differentiableAt.comp ζ hrat_diff
  have h2 : DifferentiableAt ℂ (fun w : ℂ ↦ Complex.cosh (w ^ 2 / (1 + w ^ 2))) ζ :=
    Complex.differentiable_cosh.differentiableAt.comp ζ hrat_diff
  have h3 : DifferentiableAt ℂ (fun w : ℂ ↦ 1 + Complex.tanh (w ^ 2 / (1 + w ^ 2))) ζ := by
    have heq : (fun w : ℂ ↦ 1 + Complex.tanh (w ^ 2 / (1 + w ^ 2))) =
        fun w ↦ 1 + Complex.sinh (w ^ 2 / (1 + w ^ 2)) / Complex.cosh (w ^ 2 / (1 + w ^ 2)) :=
      funext fun w ↦ by rw [Complex.tanh_eq_sinh_div_cosh]
    rw [heq]
    exact (differentiableAt_const (1 : ℂ)).add (h1.div h2 hcosh)
  exact ((Complex.differentiableAt_sqrt hslit).comp ζ h3).differentiableWithinAt

private noncomputable def errataPoint : ℂ := (9 / 10 : ℂ) * Complex.I

private lemma errataPoint_mem_ball : errataPoint ∈ Metric.ball (0 : ℂ) 1 := by
  rw [errataPoint, mem_ball_zero_iff, norm_mul, Complex.norm_I, mul_one]
  norm_num

private lemma mapsTo_mul_printedStrip :
    ∀ w ∈ Metric.closedBall errataPoint (1 / 2000),
      ∀ t ∈ Set.Icc (0 : ℝ) 1, (t : ℂ) * w ∈ printedStrip := by
  intro w hw t ht
  have hdist : ‖w - errataPoint‖ ≤ 1 / 2000 := by
    have hd := mem_closedBall.mp hw; rwa [dist_eq_norm] at hd
  have hw_re : |w.re| ≤ 1 / 2000 := by
    have h1 := (Complex.abs_re_le_norm (w - errataPoint)).trans hdist
    simpa [errataPoint] using h1
  have hw_im : |w.im| ≤ 9 / 10 + 1 / 2000 := by
    have h1 := (Complex.abs_im_le_norm (w - errataPoint)).trans hdist
    have hz0_im : errataPoint.im = 9 / 10 := by simp [errataPoint]
    rw [Complex.sub_im, hz0_im] at h1
    obtain ⟨hl, hu⟩ := abs_le.mp h1
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have ht_abs : |t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1], ht.2⟩
  refine ⟨?_, ?_⟩
  · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, abs_mul]
    nlinarith [abs_nonneg t, abs_nonneg w.re]
  · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, abs_mul]
    nlinarith [abs_nonneg t, abs_nonneg w.im]

private lemma hasDerivAt_paramMul {g : ℂ → ℂ} (hg_diff : DifferentiableOn ℂ g printedStrip)
    {w : ℂ} {t : ℝ} (hw : w ∈ Metric.closedBall errataPoint (1 / 2000))
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivAt (fun x : ℂ ↦ x * g ((t : ℂ) * x))
      (g ((t : ℂ) * w) + (t : ℂ) * w * deriv g ((t : ℂ) * w)) w := by
  have htw_V : (t : ℂ) * w ∈ printedStrip := mapsTo_mul_printedStrip w hw t ht
  have hgd : HasDerivAt g (deriv g ((t : ℂ) * w)) ((t : ℂ) * w) :=
    (hg_diff.differentiableAt (isOpen_printedStrip.mem_nhds htw_V)).hasDerivAt
  have hlin : HasDerivAt (fun x : ℂ ↦ (t : ℂ) * x) (t : ℂ) w := by
    simpa using (hasDerivAt_id' w).const_mul (t : ℂ)
  have hcomp : HasDerivAt (fun x : ℂ ↦ g ((t : ℂ) * x))
      (deriv g ((t : ℂ) * w) * (t : ℂ)) w := hgd.comp w hlin
  exact ((hasDerivAt_id' w).fun_mul hcomp).congr_deriv (by ring)

private lemma integral_paramMul_deriv_errataPoint {g : ℂ → ℂ}
    (hg_diff : DifferentiableOn ℂ g printedStrip)
    (hint : IntervalIntegrable
      (fun t : ℝ ↦ g ((t : ℂ) * errataPoint) +
        (t : ℂ) * errataPoint * deriv g ((t : ℂ) * errataPoint)) volume 0 1) :
    (∫ t in (0 : ℝ)..1,
      (g ((t : ℂ) * errataPoint) +
        (t : ℂ) * errataPoint * deriv g ((t : ℂ) * errataPoint))) = g errataPoint := by
  have hz₀_s : errataPoint ∈ Metric.closedBall errataPoint (1 / 2000) :=
    mem_closedBall_self (by norm_num)
  have hd_t : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun r : ℝ ↦ (r : ℂ) * g ((r : ℂ) * errataPoint))
        (g ((t : ℂ) * errataPoint) +
          (t : ℂ) * errataPoint * deriv g ((t : ℂ) * errataPoint)) t := fun t ht ↦ by
    rw [uIcc_of_le zero_le_one] at ht
    have htz_V : (t : ℂ) * errataPoint ∈ printedStrip :=
      mapsTo_mul_printedStrip errataPoint hz₀_s t ht
    have hgd : HasDerivAt g (deriv g ((t : ℂ) * errataPoint)) ((t : ℂ) * errataPoint) :=
      (hg_diff.differentiableAt (isOpen_printedStrip.mem_nhds htz_V)).hasDerivAt
    have hlinC : HasDerivAt (fun u : ℂ ↦ u * errataPoint) errataPoint (t : ℂ) := by
      simpa using (hasDerivAt_id' (t : ℂ)).mul_const errataPoint
    have hcompC : HasDerivAt (fun u : ℂ ↦ g (u * errataPoint))
        (deriv g ((t : ℂ) * errataPoint) * errataPoint) (t : ℂ) := hgd.comp (t : ℂ) hlinC
    have hC : HasDerivAt (fun u : ℂ ↦ u * g (u * errataPoint))
        (g ((t : ℂ) * errataPoint) +
          (t : ℂ) * errataPoint * deriv g ((t : ℂ) * errataPoint)) (t : ℂ) :=
      ((hasDerivAt_id' (t : ℂ)).fun_mul hcompC).congr_deriv (by ring)
    exact (hC.scomp t (hasDerivAt_id' t).ofReal_comp).congr_deriv (one_smul _ _)
  have hval := intervalIntegral.integral_eq_sub_of_hasDerivAt hd_t hint
  simp only [Complex.ofReal_one, Complex.ofReal_zero, one_mul, zero_mul, sub_zero] at hval
  exact hval

private lemma hasDerivAt_diskIntegralZero_errataPoint {g : ℂ → ℂ}
    (hg_diff : DifferentiableOn ℂ g printedStrip) :
    HasDerivAt (diskIntegralZero g) (g errataPoint) errataPoint := by
  have hg_cont : ContinuousOn g printedStrip := hg_diff.continuousOn
  have hg'_cont : ContinuousOn (deriv g) printedStrip :=
    (hg_diff.deriv isOpen_printedStrip).continuousOn
  let F : ℂ → ℝ → ℂ := fun w t ↦ w * g ((t : ℂ) * w)
  let F' : ℂ → ℝ → ℂ := fun w t ↦ g ((t : ℂ) * w) + (t : ℂ) * w * deriv g ((t : ℂ) * w)
  let s : Set ℂ := Metric.closedBall errataPoint (1 / 2000)
  have hs_nhds : s ∈ 𝓝 errataPoint := Metric.closedBall_mem_nhds errataPoint (by norm_num)
  have hz₀_s : errataPoint ∈ s := mem_closedBall_self (by norm_num)
  let K : Set (ℂ × ℝ) := s ×ˢ Set.Icc (0 : ℝ) 1
  have hK_comp : IsCompact K := (isCompact_closedBall errataPoint (1 / 2000)).prod isCompact_Icc
  have hK_ne : K.Nonempty := ⟨(errataPoint, 0), hz₀_s, left_mem_Icc.mpr zero_le_one⟩
  have hmul_maps : Set.MapsTo (fun p : ℂ × ℝ ↦ (p.2 : ℂ) * p.1) K printedStrip :=
    fun p hp ↦ mapsTo_mul_printedStrip p.1 hp.1 p.2 hp.2
  have hmul_cont : Continuous (fun p : ℂ × ℝ ↦ (p.2 : ℂ) * p.1) :=
    (Complex.continuous_ofReal.comp continuous_snd).mul continuous_fst
  have hF'_norm_cont : ContinuousOn (fun p : ℂ × ℝ ↦ ‖F' p.1 p.2‖) K :=
    continuous_norm.comp_continuousOn ((hg_cont.comp hmul_cont.continuousOn hmul_maps).add
      (hmul_cont.continuousOn.mul (hg'_cont.comp hmul_cont.continuousOn hmul_maps)))
  obtain ⟨p₀, _, hp₀_max⟩ := hK_comp.exists_isMaxOn hK_ne hF'_norm_cont
  have hF_cont_s : ∀ w ∈ s, ContinuousOn (F w) (Set.uIcc 0 1) := fun w hw ↦ by
    rw [uIcc_of_le zero_le_one]
    exact continuousOn_const.mul (hg_cont.comp
      (Complex.continuous_ofReal.continuousOn.mul continuousOn_const)
      (fun t ht ↦ mapsTo_mul_printedStrip w hw t ht))
  have hF_meas : ∀ᶠ w in 𝓝 errataPoint, AEStronglyMeasurable (F w) (volume.restrict (Ι 0 1)) := by
    filter_upwards [hs_nhds] with w hw
    exact ((hF_cont_s w hw).mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
  have hF_int : IntervalIntegrable (F errataPoint) volume 0 1 :=
    (hF_cont_s errataPoint hz₀_s).intervalIntegrable
  have hF'z₀_cont : ContinuousOn (F' errataPoint) (Set.uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    have hlin_c : ContinuousOn (fun t : ℝ ↦ (t : ℂ) * errataPoint) (Set.Icc 0 1) :=
      Complex.continuous_ofReal.continuousOn.mul continuousOn_const
    exact (hg_cont.comp hlin_c (fun t ht ↦ mapsTo_mul_printedStrip errataPoint hz₀_s t ht)).add
      (hlin_c.mul
        (hg'_cont.comp hlin_c (fun t ht ↦ mapsTo_mul_printedStrip errataPoint hz₀_s t ht)))
  have hF'_meas : AEStronglyMeasurable (F' errataPoint) (volume.restrict (Ι 0 1)) :=
    (hF'z₀_cont.mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
  have h_bound : ∀ᵐ t ∂volume, t ∈ Ι (0 : ℝ) 1 → ∀ w ∈ s, ‖F' w t‖ ≤ ‖F' p₀.1 p₀.2‖ :=
    Filter.Eventually.of_forall fun t ht w hw ↦ by
      rw [uIoc_of_le zero_le_one] at ht
      exact isMaxOn_iff.mp hp₀_max (w, t) ⟨hw, Set.Ioc_subset_Icc_self ht⟩
  have h_diff : ∀ᵐ t ∂volume, t ∈ Ι (0 : ℝ) 1 → ∀ w ∈ s,
      HasDerivAt (fun x ↦ F x t) (F' w t) w :=
    Filter.Eventually.of_forall fun t ht w hw ↦ by
      rw [uIoc_of_le zero_le_one] at ht
      exact hasDerivAt_paramMul hg_diff hw (Set.Ioc_subset_Icc_self ht)
  obtain ⟨hF'z₀_int, hd_int⟩ := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    hs_nhds hF_meas hF_int hF'_meas h_bound intervalIntegrable_const h_diff
  have hcand_eq : (fun x ↦ ∫ t in (0 : ℝ)..1, F x t) = diskIntegralZero g :=
    funext fun x ↦ (diskIntegralZero_def g x).symm
  rwa [hcand_eq, integral_paramMul_deriv_errataPoint hg_diff hF'z₀_int] at hd_int

/-- The printed integral candidate `beanPrintedCandidateThree` does not belong to
`IsBeanBoundedTurning`. -/
theorem not_isBeanBoundedTurning_beanPrintedCandidateThree :
    ¬ IsBeanBoundedTurning beanPrintedCandidateThree := by
  intro hf
  obtain ⟨ω, hω, heq⟩ := Complex.isSubordinate_iff.mp hf.isSubordinate
  have hd : HasDerivAt beanPrintedCandidateThree (printedIntegrand errataPoint) errataPoint := by
    rw [beanPrintedCandidateThree_def]
    exact hasDerivAt_diskIntegralZero_errataPoint differentiableOn_printedIntegrand_strip
  have hz₀ := errataPoint_mem_ball
  have hderiv_z0 : printedIntegrand errataPoint = beanDomFun (ω errataPoint) :=
    hd.deriv.symm.trans (heq hz₀)
  have hgt := two_div_one_add_exp_two_lt_norm_beanDomFun_sq (hω.mapsTo hz₀)
  rw [← hderiv_z0, errataPoint] at hgt
  linarith [norm_sq_printed_integrand_nine_tenths_I_lt]

end PrintedCandidateRefutation

/-! ### 4. Sharp fourth-order Schippers bound, uniqueness, and extremal $f_6$ -/

section FourthOrderBoundAndExtremal

private lemma exists_real_tau_repr_of_isNormalizedCaratheodory {p : ℂ → ℂ}
    (hp : Complex.IsNormalizedCaratheodory p) :
    ∃ (x : ℝ) (u τ₂ τ₃ : ℂ),
      0 ≤ x ∧ x ≤ 1 ∧ ‖u‖ = 1 ∧ ‖τ₂‖ ≤ 1 ∧ ‖τ₃‖ ≤ 1 ∧
      2 * x = ‖Complex.taylorCoeffZero p 1‖ ∧
      u * Complex.taylorCoeffZero p 1 = 2 * (x : ℂ) ∧
      u ^ 2 * Complex.taylorCoeffZero p 2 =
        2 * (x : ℂ) ^ 2 + 2 * ((1 - x ^ 2 : ℝ) : ℂ) * τ₂ ∧
      u ^ 3 * Complex.taylorCoeffZero p 3 =
        2 * (x : ℂ) ^ 3 + 4 * ((1 - x ^ 2 : ℝ) : ℂ) * (x : ℂ) * τ₂ -
          2 * ((1 - x ^ 2 : ℝ) : ℂ) * (x : ℂ) * τ₂ ^ 2 +
          2 * ((1 - x ^ 2 : ℝ) : ℂ) * ((1 - ‖τ₂‖ ^ 2 : ℝ) : ℂ) * τ₃ := by
  let c₁ := Complex.taylorCoeffZero p 1
  let u : ℂ := if c₁ = 0 then 1 else starRingEnd ℂ c₁ / (‖c₁‖ : ℂ)
  have hu : ‖u‖ = 1 := by
    dsimp only [u]
    split_ifs with hc0
    · exact norm_one
    · rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg c₁),
        div_self (norm_ne_zero_iff.mpr hc0)]
  have huc1 : u * c₁ = (‖c₁‖ : ℂ) := by
    dsimp only [u]
    split_ifs with hc0
    · simp [hc0]
    · have hne : (‖c₁‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hc0)
      rw [div_mul_eq_mul_div, Complex.conj_mul', sq, mul_div_cancel_right₀ _ hne]
  have hmaps : Set.MapsTo (fun z : ℂ ↦ u * z) (Metric.ball 0 1) (Metric.ball 0 1) := fun z hz ↦ by
    rw [mem_ball_zero_iff] at hz ⊢; rwa [norm_mul, hu, one_mul]
  let p_rot : ℂ → ℂ := fun z ↦ p (u * z)
  have hp_rot : Complex.IsNormalizedCaratheodory p_rot := by
    have hp_cara := (Complex.isNormalizedCaratheodory_iff.mp hp).1
    have hp0 := (Complex.isNormalizedCaratheodory_iff.mp hp).2
    exact Complex.isNormalizedCaratheodory_iff.mpr
      ⟨hp_cara.comp_mapsTo ((differentiableOn_const u).mul differentiableOn_id) hmaps,
        by simp [p_rot, hp0]⟩
  obtain ⟨τ₁, τ₂, τ₃, hτ₁, hτ₂, hτ₃, hr1, hr2, hr3⟩ :=
    exists_caratheodory_coeff_one_two_three hp_rot
  rw [taylorCoeffZero_comp_mul_one hp u, pow_one] at hr1
  rw [taylorCoeffZero_comp_mul_two hp u] at hr2
  rw [taylorCoeffZero_comp_mul_three hp u] at hr3
  let x : ℝ := ‖c₁‖ / 2
  have hτ₁_eq : τ₁ = (x : ℂ) := by
    dsimp only [x]
    rw [huc1] at hr1
    push_cast
    linear_combination -hr1 / 2
  have hx_nn : 0 ≤ x := div_nonneg (norm_nonneg c₁) zero_le_two
  have hx_norm : ‖τ₁‖ = x := by rw [hτ₁_eq, Complex.norm_real, Real.norm_of_nonneg hx_nn]
  have hx_le : x ≤ 1 := by rwa [← hx_norm]
  refine ⟨x, u, τ₂, τ₃, hx_nn, hx_le, hu, hτ₂, hτ₃, by dsimp [x]; ring, ?_, ?_, ?_⟩
  · rw [huc1]; dsimp [x]; push_cast; ring
  · rw [hr2, hx_norm, hτ₁_eq]
  · rw [hr3, hx_norm, hτ₁_eq, Complex.conj_ofReal]

private lemma theta_four_lt_three {u : ℝ} (hu1 : 16 / 49 ≤ u) (hu2 : u < 1) :
    (24 - 17 * u) * Real.sqrt (27 - 13 * u) / (8 * Real.sqrt 14) < 3 := by
  have h24 : 0 < 24 - 17 * u := by linarith
  have h27 : 0 < 27 - 13 * u := by linarith
  have hsq_lt : ((24 - 17 * u) * Real.sqrt (27 - 13 * u)) ^ 2 < (24 * Real.sqrt 14) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt h27.le, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 14)]
    have h1 : (24 - 17 * u) ^ 2 ≤ (904 / 49 : ℝ) ^ 2 :=
      pow_le_pow_left₀ h24.le (by linarith) 2
    have h2 : 27 - 13 * u ≤ 1115 / 49 := by linarith
    have h3 : (24 - 17 * u) ^ 2 * (27 - 13 * u) ≤ (904 / 49 : ℝ) ^ 2 * (1115 / 49) :=
      mul_le_mul h1 h2 h27.le (by norm_num)
    linarith [show (904 / 49 : ℝ) ^ 2 * (1115 / 49) < 24 ^ 2 * 14 by norm_num]
  have hnum_lt : (24 - 17 * u) * Real.sqrt (27 - 13 * u) < 24 * Real.sqrt 14 :=
    lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq_lt
  rw [div_lt_iff₀ (by positivity)]
  linarith

private lemma bean_schippers_four_profile_lt_three {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1)
    {τ₂ τ₃ : ℂ} (hτ₂ : ‖τ₂‖ ≤ 1) (hτ₃ : ‖τ₃‖ ≤ 1) :
    ‖(7 / 8 : ℂ) * (x : ℂ) ^ 3 -
      (9 / 2 : ℂ) * ((1 - x ^ 2 : ℝ) : ℂ) * (x : ℂ) * τ₂ -
      3 * ((1 - x ^ 2 : ℝ) : ℂ) * (x : ℂ) * τ₂ ^ 2 +
      3 * ((1 - x ^ 2 : ℝ) : ℂ) * ((1 - ‖τ₂‖ ^ 2 : ℝ) : ℂ) * τ₃‖ < 3 := by
  rcases eq_or_lt_of_le hx1 with rfl | hx_lt1
  · norm_num
  · have h1x2 : 0 < 1 - x ^ 2 := by nlinarith
    have h1x : 0 < 1 - x := by linarith
    let A : ℝ := 7 * x ^ 3 / (24 * (1 - x ^ 2))
    let B : ℝ := -(3 / 2) * x
    let C : ℝ := -x
    have hA_pos : 0 < A := by positivity
    have hC_neg : C < 0 := by dsimp [C]; linarith
    have hAC : A * C < 0 := mul_neg_of_pos_of_neg hA_pos hC_neg
    have hfac : (7 / 8 : ℂ) * (x : ℂ) ^ 3 -
        (9 / 2 : ℂ) * ((1 - x ^ 2 : ℝ) : ℂ) * (x : ℂ) * τ₂ -
        3 * ((1 - x ^ 2 : ℝ) : ℂ) * (x : ℂ) * τ₂ ^ 2 +
        3 * ((1 - x ^ 2 : ℝ) : ℂ) * ((1 - ‖τ₂‖ ^ 2 : ℝ) : ℂ) * τ₃ =
        ((3 * (1 - x ^ 2) : ℝ) : ℂ) *
          (((A : ℂ) + (B : ℂ) * τ₂ + (C : ℂ) * τ₂ ^ 2) +
            ((1 - ‖τ₂‖ ^ 2 : ℝ) : ℂ) * τ₃) := by
      dsimp only [A, B, C]
      have hne : (1 : ℂ) - (x : ℂ) ^ 2 ≠ 0 := by exact_mod_cast h1x2.ne'
      push_cast
      field_simp [hne]
      ring
    have h1τ₂_nn : 0 ≤ 1 - ‖τ₂‖ ^ 2 := by nlinarith [norm_nonneg τ₂]
    have htri : ‖(7 / 8 : ℂ) * (x : ℂ) ^ 3 -
        (9 / 2 : ℂ) * ((1 - x ^ 2 : ℝ) : ℂ) * (x : ℂ) * τ₂ -
        3 * ((1 - x ^ 2 : ℝ) : ℂ) * (x : ℂ) * τ₂ ^ 2 +
        3 * ((1 - x ^ 2 : ℝ) : ℂ) * ((1 - ‖τ₂‖ ^ 2 : ℝ) : ℂ) * τ₃‖ ≤
        3 * (1 - x ^ 2) * choiKimSugawaMax A B C := by
      rw [hfac, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have h2 : ‖((1 - ‖τ₂‖ ^ 2 : ℝ) : ℂ) * τ₃‖ ≤ 1 - ‖τ₂‖ ^ 2 := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h1τ₂_nn]
        exact mul_le_of_le_one_right h1τ₂_nn hτ₃
      have h1' := norm_add_le ((A : ℂ) + (B : ℂ) * τ₂ + (C : ℂ) * τ₂ ^ 2)
        (((1 - ‖τ₂‖ ^ 2 : ℝ) : ℂ) * τ₃)
      have hcks := choiKimSugawaObj_le_choiKimSugawaMax (A := A) (B := B) (C := C) hτ₂
      rw [choiKimSugawaObj_apply] at hcks
      linarith
    have hdel_eq : -4 * A * C * (C⁻¹ ^ 2 - 1) = (7 / 6) * x ^ 2 := by
      dsimp only [A, C]
      field_simp [hx0.ne', h1x2.ne']
      ring
    have hB_sq : B ^ 2 = (9 / 4) * x ^ 2 := by dsimp [B]; ring
    have hdel : -4 * A * C * (C⁻¹ ^ 2 - 1) ≤ B ^ 2 := by
      rw [hdel_eq, hB_sq]; nlinarith [sq_nonneg x]
    have habsA : |A| = A := abs_of_pos hA_pos
    have habsB : |B| = (3 / 2) * x := by
      dsimp [B]; rw [neg_mul, abs_neg, abs_of_pos (by positivity)]
    have habsC : |C| = x := by dsimp [C]; rw [abs_neg, abs_of_pos hx0]
    rcases lt_or_ge x (4 / 7) with hx47 | hx47
    · have hB_lt : |B| < 2 * (1 - |C|) := by rw [habsB, habsC]; linarith
      have hmax := choiKimSugawaMax_eq_first_of_mul_neg hAC hdel hB_lt
      have hpsi : 3 * (1 - x ^ 2) * choiKimSugawaMax A B C =
          3 - (21 / 16) * x ^ 2 + (13 / 16) * x ^ 3 := by
        rw [hmax, habsA, hB_sq, habsC]
        dsimp only [A]
        field_simp [h1x2.ne', h1x.ne']
        ring
      have hlt : 3 - (21 / 16) * x ^ 2 + (13 / 16) * x ^ 3 < 3 := by
        have hpos : 0 < x ^ 2 * (21 - 13 * x) := mul_pos (sq_pos_of_pos hx0) (by linarith)
        linarith
      linarith
    · have hnot1 : ¬ (-4 * A * C * (C⁻¹ ^ 2 - 1) ≤ B ^ 2 ∧ |B| < 2 * (1 - |C|)) := by
        rintro ⟨_, hlt⟩
        rw [habsB, habsC] at hlt
        linarith
      have hnot2 : ¬ (B ^ 2 < min (4 * (1 + |C|) ^ 2) (-4 * A * C * (C⁻¹ ^ 2 - 1))) := by
        intro hlt
        linarith [(lt_min_iff.mp hlt).2]
      have hmax := choiKimSugawaMax_eq_boundary_of_mul_neg hAC hnot1 hnot2
      have hbnd := choiKimSugawaBoundary_le_unconstrained (B := B) hAC
      have hrad : 1 - B ^ 2 / (4 * A * C) = (27 - 13 * x ^ 2) / (14 * x ^ 2) := by
        dsimp only [A, B, C]
        field_simp [hx0.ne', h1x2.ne']
        ring
      have hsqrt : Real.sqrt (1 - B ^ 2 / (4 * A * C)) =
          Real.sqrt (27 - 13 * x ^ 2) / (Real.sqrt 14 * x) := by
        rw [hrad, Real.sqrt_div (by nlinarith), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 14),
          Real.sqrt_sq hx0.le]
      have htheta : 3 * (1 - x ^ 2) * ((|C| + |A|) * Real.sqrt (1 - B ^ 2 / (4 * A * C))) =
          (24 - 17 * x ^ 2) * Real.sqrt (27 - 13 * x ^ 2) / (8 * Real.sqrt 14) := by
        rw [habsA, habsC, hsqrt]
        dsimp only [A]
        have hs14 : Real.sqrt 14 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
        field_simp [hx0.ne', h1x2.ne', hs14]
        ring
      have hle_theta : 3 * (1 - x ^ 2) * choiKimSugawaMax A B C ≤
          (24 - 17 * x ^ 2) * Real.sqrt (27 - 13 * x ^ 2) / (8 * Real.sqrt 14) := by
        rw [hmax, ← htheta]
        exact mul_le_mul_of_nonneg_left hbnd (by positivity)
      have hu_ge : 16 / 49 ≤ x ^ 2 := by
        have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 4 / 7) hx47 2
        linarith [show (4 / 7 : ℝ) ^ 2 = 16 / 49 by norm_num]
      have hdiv_lt := theta_four_lt_three hu_ge (by linarith)
      linarith

/-- Sharp fourth-order Schippers bound on `IsBeanBoundedTurning`: every
$f \in \mathcal{BT}_{\mathfrak{B}}$ satisfies $\|\sigma_4(f)(0)\| \le 3$. -/
theorem IsBeanBoundedTurning.norm_schippersDeriv_four_zero_le {f : ℂ → ℂ}
    (hf : IsBeanBoundedTurning f) :
    ‖schippersDeriv 4 f 0‖ ≤ 3 := by
  obtain ⟨p, hp, ha2, ha3, ha4⟩ := exists_caratheodory_coeff_of_isBeanBoundedTurning hf
  obtain ⟨x, u, τ₂, τ₃, hx0, hx1, hu, hτ₂, hτ₃, _, hr1, hr2, hr3⟩ :=
    exists_real_tau_repr_of_isNormalizedCaratheodory hp
  have hu3 : ‖u ^ 3‖ = 1 := by rw [norm_pow, hu, one_pow]
  have hσ4 : u ^ 3 * schippersDeriv 4 f 0 =
      (7 / 8 : ℂ) * (x : ℂ) ^ 3 -
        (9 / 2 : ℂ) * ((1 - x ^ 2 : ℝ) : ℂ) * (x : ℂ) * τ₂ -
        3 * ((1 - x ^ 2 : ℝ) : ℂ) * (x : ℂ) * τ₂ ^ 2 +
        3 * ((1 - x ^ 2 : ℝ) : ℂ) * ((1 - ‖τ₂‖ ^ 2 : ℝ) : ℂ) * τ₃ := by
    rw [schippersDeriv_four_zero hf.isNormalizedAnalytic, ha2, ha3, ha4]
    have hlin : u ^ 3 * (24 * (Complex.taylorCoeffZero p 3 / 16 -
        5 / 64 * Complex.taylorCoeffZero p 1 * Complex.taylorCoeffZero p 2 +
        31 / 1536 * Complex.taylorCoeffZero p 1 ^ 3 -
        3 * (Complex.taylorCoeffZero p 1 / 8) *
          (Complex.taylorCoeffZero p 2 / 12 - 5 / 96 * Complex.taylorCoeffZero p 1 ^ 2) +
        2 * (Complex.taylorCoeffZero p 1 / 8) ^ 3)) =
        (3 / 2 : ℂ) * (u ^ 3 * Complex.taylorCoeffZero p 3) -
          (21 / 8 : ℂ) * (u * Complex.taylorCoeffZero p 1) * (u ^ 2 * Complex.taylorCoeffZero p 2) +
          (67 / 64 : ℂ) * (u * Complex.taylorCoeffZero p 1) ^ 3 := by ring
    rw [hlin, hr1, hr2, hr3]
    ring
  have hnorm_eq : ‖schippersDeriv 4 f 0‖ = ‖u ^ 3 * schippersDeriv 4 f 0‖ := by
    rw [norm_mul, hu3, one_mul]
  rw [hnorm_eq, hσ4]
  rcases eq_or_lt_of_le hx0 with rfl | hx_pos
  · have hz0 : (7 / 8 : ℂ) * ((0 : ℝ) : ℂ) ^ 3 -
        (9 / 2 : ℂ) * ((1 - (0 : ℝ) ^ 2 : ℝ) : ℂ) * ((0 : ℝ) : ℂ) * τ₂ -
        3 * ((1 - (0 : ℝ) ^ 2 : ℝ) : ℂ) * ((0 : ℝ) : ℂ) * τ₂ ^ 2 +
        3 * ((1 - (0 : ℝ) ^ 2 : ℝ) : ℂ) * ((1 - ‖τ₂‖ ^ 2 : ℝ) : ℂ) * τ₃ =
        3 * ((1 - ‖τ₂‖ ^ 2 : ℝ) : ℂ) * τ₃ := by push_cast; ring
    rw [hz0, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real]
    have h1τ₂ : 0 ≤ 1 - ‖τ₂‖ ^ 2 := by nlinarith [norm_nonneg τ₂]
    rw [Real.norm_of_nonneg h1τ₂]
    have h1 : (1 - ‖τ₂‖ ^ 2) * ‖τ₃‖ ≤ 1 - ‖τ₂‖ ^ 2 :=
      mul_le_of_le_one_right h1τ₂ hτ₃
    nlinarith [sq_nonneg ‖τ₂‖]
  · exact (bean_schippers_four_profile_lt_three hx_pos hx1 hτ₂ hτ₃).le

/-- Uniqueness of vanishing second and third Maclaurin coefficients at equality in the fourth-order
Schippers bound: if $f \in \mathcal{BT}_{\mathfrak{B}}$ satisfies $\|\sigma_4(f)(0)\| = 3$, then
$a_2 = 0$ and $a_3 = 0$. -/
theorem IsBeanBoundedTurning.taylorCoeffZero_two_three_eq_zero_of_norm_schippersDeriv_four_eq_three
    {f : ℂ → ℂ} (hf : IsBeanBoundedTurning f) (heq : ‖schippersDeriv 4 f 0‖ = 3) :
    Complex.taylorCoeffZero f 2 = 0 ∧ Complex.taylorCoeffZero f 3 = 0 := by
  obtain ⟨p, hp, ha2, ha3, ha4⟩ := exists_caratheodory_coeff_of_isBeanBoundedTurning hf
  obtain ⟨x, u, τ₂, τ₃, hx0, hx1, hu, hτ₂, hτ₃, hx_c1, hr1, hr2, hr3⟩ :=
    exists_real_tau_repr_of_isNormalizedCaratheodory hp
  have hu_ne : u ≠ 0 := fun h0 ↦ by simp [h0] at hu
  have hu3 : ‖u ^ 3‖ = 1 := by rw [norm_pow, hu, one_pow]
  have hσ4 : u ^ 3 * schippersDeriv 4 f 0 =
      (7 / 8 : ℂ) * (x : ℂ) ^ 3 -
        (9 / 2 : ℂ) * ((1 - x ^ 2 : ℝ) : ℂ) * (x : ℂ) * τ₂ -
        3 * ((1 - x ^ 2 : ℝ) : ℂ) * (x : ℂ) * τ₂ ^ 2 +
        3 * ((1 - x ^ 2 : ℝ) : ℂ) * ((1 - ‖τ₂‖ ^ 2 : ℝ) : ℂ) * τ₃ := by
    rw [schippersDeriv_four_zero hf.isNormalizedAnalytic, ha2, ha3, ha4]
    have hlin : u ^ 3 * (24 * (Complex.taylorCoeffZero p 3 / 16 -
        5 / 64 * Complex.taylorCoeffZero p 1 * Complex.taylorCoeffZero p 2 +
        31 / 1536 * Complex.taylorCoeffZero p 1 ^ 3 -
        3 * (Complex.taylorCoeffZero p 1 / 8) *
          (Complex.taylorCoeffZero p 2 / 12 - 5 / 96 * Complex.taylorCoeffZero p 1 ^ 2) +
        2 * (Complex.taylorCoeffZero p 1 / 8) ^ 3)) =
        (3 / 2 : ℂ) * (u ^ 3 * Complex.taylorCoeffZero p 3) -
          (21 / 8 : ℂ) * (u * Complex.taylorCoeffZero p 1) * (u ^ 2 * Complex.taylorCoeffZero p 2) +
          (67 / 64 : ℂ) * (u * Complex.taylorCoeffZero p 1) ^ 3 := by ring
    rw [hlin, hr1, hr2, hr3]
    ring
  have hnorm_rhs : ‖u ^ 3 * schippersDeriv 4 f 0‖ = 3 := by rw [norm_mul, hu3, one_mul, heq]
  have hx_eq0 : x = 0 := by
    rcases eq_or_lt_of_le hx0 with h0 | hx_pos
    · exact h0.symm
    · exfalso
      have hlt := bean_schippers_four_profile_lt_three hx_pos hx1 hτ₂ hτ₃
      rw [← hσ4, hnorm_rhs] at hlt
      exact lt_irrefl 3 hlt
  subst hx_eq0
  have hc1_0 : Complex.taylorCoeffZero p 1 = 0 :=
    norm_eq_zero.mp (by linarith [hx_c1])
  have hz0 : u ^ 3 * schippersDeriv 4 f 0 = 3 * ((1 - ‖τ₂‖ ^ 2 : ℝ) : ℂ) * τ₃ :=
    hσ4.trans (by push_cast; ring)
  rw [hz0, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real] at hnorm_rhs
  have h1τ₂ : 0 ≤ 1 - ‖τ₂‖ ^ 2 := by nlinarith [norm_nonneg τ₂]
  rw [Real.norm_of_nonneg h1τ₂] at hnorm_rhs
  have hle : (1 - ‖τ₂‖ ^ 2) * ‖τ₃‖ ≤ 1 - ‖τ₂‖ ^ 2 := mul_le_of_le_one_right h1τ₂ hτ₃
  have hτ₂_sq : ‖τ₂‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖τ₂‖]
  have hτ₂_0 : τ₂ = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hτ₂_sq)
  have hc2_0 : Complex.taylorCoeffZero p 2 = 0 := by
    rw [hτ₂_0] at hr2
    simp only [Complex.ofReal_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero] at hr2
    exact mul_left_cancel₀ (pow_ne_zero 2 hu_ne) (hr2.trans (mul_zero _).symm)
  exact ⟨by rw [ha2, hc1_0, zero_div], by rw [ha3, hc1_0, hc2_0]; norm_num⟩

/-- Fourth-order bean extremal function $f_6(z) = \int_0^z \sqrt{1 + \tanh(\zeta^3)}\, d\zeta$,
defined as `beanRealize (fun z ↦ z ^ 3)`. -/
noncomputable def beanExtremalFour : ℂ → ℂ :=
  beanRealize (fun z ↦ z ^ 3)

/-- Function-level definitional formula for `beanExtremalFour`. -/
theorem beanExtremalFour_def : beanExtremalFour = beanRealize (fun z ↦ z ^ 3) := by rfl

/-- Pointwise evaluation formula for `beanExtremalFour`. -/
@[simp, grind =]
theorem beanExtremalFour_apply (z : ℂ) :
    beanExtremalFour z = beanRealize (fun z ↦ z ^ 3) z := by rfl

/-- Explicit `diskIntegralZero` representation of `beanExtremalFour`. -/
theorem beanExtremalFour_eq_diskIntegralZero :
    beanExtremalFour = diskIntegralZero (fun ζ ↦ Complex.sqrt (1 + Complex.tanh (ζ ^ 3))) := by
  rw [beanExtremalFour_def, beanRealize_def]
  congr 1
  ext ζ
  simp only [Function.comp_apply, beanDomFun_apply]

/-- `beanExtremalFour` belongs to `IsBeanBoundedTurning`. -/
theorem isBeanBoundedTurning_beanExtremalFour : IsBeanBoundedTurning beanExtremalFour := by
  rw [beanExtremalFour_def]
  exact isBeanBoundedTurning_beanRealize (isSchwarzMap_pow (by decide : 1 ≤ 3))

/-- Complex derivative of `beanExtremalFour` on `Metric.ball (0 : ℂ) 1`. -/
theorem deriv_beanExtremalFour {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    deriv beanExtremalFour z = Complex.sqrt (1 + Complex.tanh (z ^ 3)) := by
  rw [beanExtremalFour_def, deriv_beanRealize (isSchwarzMap_pow (by decide : 1 ≤ 3)) hz,
    beanDomFun_apply]

private lemma taylorCoeffZero_cube_one_two_three :
    Complex.taylorCoeffZero (fun z : ℂ ↦ z ^ 3) 1 = 0 ∧
      Complex.taylorCoeffZero (fun z : ℂ ↦ z ^ 3) 2 = 0 ∧
      Complex.taylorCoeffZero (fun z : ℂ ↦ z ^ 3) 3 = 1 := by
  have hd1 : deriv (fun z : ℂ ↦ z ^ 3) = fun z ↦ 3 * z ^ 2 :=
    funext fun z ↦ by simp [(hasDerivAt_pow 3 z).deriv]
  have hd2 : deriv (deriv (fun z : ℂ ↦ z ^ 3)) = fun z ↦ 6 * z := by
    rw [hd1]
    exact funext fun z ↦
      (((hasDerivAt_pow 2 z).const_mul (3 : ℂ)).congr_deriv (by ring)).deriv
  have hd3 : deriv (deriv (deriv (fun z : ℂ ↦ z ^ 3))) = fun _ ↦ 6 := by
    rw [hd2]
    exact funext fun z ↦ (((hasDerivAt_id' z).const_mul (6 : ℂ)).congr_deriv (by ring)).deriv
  refine ⟨?_, ?_, ?_⟩
  · rw [Complex.taylorCoeffZero_one, hd1]; simp
  · rw [Complex.taylorCoeffZero_two, iteratedDeriv_succ, iteratedDeriv_one, hd2]; simp
  · rw [Complex.taylorCoeffZero_three, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one,
      hd3]
    norm_num

/-- Second Maclaurin coefficient of `beanExtremalFour`: `0`. -/
theorem taylorCoeffZero_beanExtremalFour_two :
    Complex.taylorCoeffZero beanExtremalFour 2 = 0 := by
  have hω : Complex.IsSchwarzMap (fun z : ℂ ↦ z ^ 3) := isSchwarzMap_pow (by decide : 1 ≤ 3)
  have hg : DifferentiableOn ℂ (beanDomFun ∘ fun z : ℂ ↦ z ^ 3) (Metric.ball 0 1) :=
    differentiableOn_beanDomFun.comp hω.differentiableOn hω.mapsTo
  obtain ⟨_, hc1, _⟩ := Complex.taylorCoeffZero_comp_zero_one_two differentiableOn_beanDomFun hω
  rw [beanExtremalFour_def, beanRealize_def,
    taylorCoeffZero_diskIntegralZero_succ one_pos hg 1, hc1,
    taylorCoeffZero_cube_one_two_three.1, mul_zero, zero_div]

/-- Third Maclaurin coefficient of `beanExtremalFour`: `0`. -/
theorem taylorCoeffZero_beanExtremalFour_three :
    Complex.taylorCoeffZero beanExtremalFour 3 = 0 := by
  have hω : Complex.IsSchwarzMap (fun z : ℂ ↦ z ^ 3) := isSchwarzMap_pow (by decide : 1 ≤ 3)
  have hg : DifferentiableOn ℂ (beanDomFun ∘ fun z : ℂ ↦ z ^ 3) (Metric.ball 0 1) :=
    differentiableOn_beanDomFun.comp hω.differentiableOn hω.mapsTo
  obtain ⟨_, _, hc2⟩ := Complex.taylorCoeffZero_comp_zero_one_two differentiableOn_beanDomFun hω
  obtain ⟨h1, h2, _⟩ := taylorCoeffZero_cube_one_two_three
  rw [beanExtremalFour_def, beanRealize_def,
    taylorCoeffZero_diskIntegralZero_succ one_pos hg 2, hc2, h1, h2]
  norm_num

/-- Fourth Maclaurin coefficient of `beanExtremalFour`: `1 / 8`. -/
theorem taylorCoeffZero_beanExtremalFour_four :
    Complex.taylorCoeffZero beanExtremalFour 4 = 1 / 8 := by
  have hω : Complex.IsSchwarzMap (fun z : ℂ ↦ z ^ 3) := isSchwarzMap_pow (by decide : 1 ≤ 3)
  have hg : DifferentiableOn ℂ (beanDomFun ∘ fun z : ℂ ↦ z ^ 3) (Metric.ball 0 1) :=
    differentiableOn_beanDomFun.comp hω.differentiableOn hω.mapsTo
  have hc3 := taylorCoeffZero_comp_three differentiableOn_beanDomFun hω
  obtain ⟨h1, h2, h3⟩ := taylorCoeffZero_cube_one_two_three
  rw [beanExtremalFour_def, beanRealize_def,
    taylorCoeffZero_diskIntegralZero_succ one_pos hg 3, hc3, taylorCoeffZero_beanDomFun_one,
    h1, h2, h3]
  norm_num

/-- Evaluation of $\sigma_4$ at `0` for `beanExtremalFour`: equals `3`. -/
theorem schippersDeriv_four_beanExtremalFour_zero :
    schippersDeriv 4 beanExtremalFour 0 = 3 := by
  rw [schippersDeriv_four_zero isBeanBoundedTurning_beanExtremalFour.isNormalizedAnalytic,
    taylorCoeffZero_beanExtremalFour_four, taylorCoeffZero_beanExtremalFour_three,
    taylorCoeffZero_beanExtremalFour_two]
  norm_num

/-- Sharp attainment $\|\sigma_4(f_6)(0)\| = 3$ for `beanExtremalFour`. -/
theorem norm_schippersDeriv_four_beanExtremalFour_zero :
    ‖schippersDeriv 4 beanExtremalFour 0‖ = 3 := by
  rw [schippersDeriv_four_beanExtremalFour_zero]
  norm_num

/-- Threefold rotational symmetry of `beanExtremalFour` on `Metric.ball (0 : ℂ) 1`: whenever
$u^3 = 1$ and $z \in B(0, 1)$, $f_6(u z) = u f_6(z)$. -/
theorem beanExtremalFour_mul_of_cube_eq_one {u z : ℂ} (hu : u ^ 3 = 1)
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    beanExtremalFour (u * z) = u * beanExtremalFour z := by
  have hu_norm : ‖u‖ = 1 := by
    have h := congrArg norm hu
    rw [norm_pow, norm_one] at h
    nlinarith [norm_nonneg u, sq_nonneg ‖u‖]
  let g : ℂ → ℂ := fun w ↦ beanExtremalFour (u * w) - u * beanExtremalFour w
  have hgd : ∀ w ∈ Metric.ball (0 : ℂ) 1, HasDerivAt g 0 w := fun w hw ↦ by
    have huw : u * w ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff] at hw ⊢; rwa [norm_mul, hu_norm, one_mul]
    have hf_diff := isBeanBoundedTurning_beanExtremalFour.isNormalizedAnalytic.differentiableOn
    have hlin : HasDerivAt (fun ζ : ℂ ↦ u * ζ) u w := by
      simpa using (hasDerivAt_id' w).const_mul u
    have hd1 : HasDerivAt (fun ζ ↦ beanExtremalFour (u * ζ))
        (deriv beanExtremalFour (u * w) * u) w :=
      (hf_diff.differentiableAt (isOpen_ball.mem_nhds huw)).hasDerivAt.comp w hlin
    have hd2 : HasDerivAt (fun ζ ↦ u * beanExtremalFour ζ)
        (u * deriv beanExtremalFour w) w :=
      (hf_diff.differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt.const_mul u
    refine (hd1.sub hd2).congr_deriv ?_
    rw [deriv_beanExtremalFour huw, deriv_beanExtremalFour hw, mul_pow, hu, one_mul]
    ring
  have hconst := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0 : ℂ) 1).isPreconnected
    (fun w hw ↦ (hgd w hw).differentiableAt.differentiableWithinAt)
    (fun w hw ↦ (hgd w hw).deriv) hz (mem_ball_self one_pos)
  have hg0 : g 0 = 0 := by simp [g]
  rw [hg0] at hconst
  exact sub_eq_zero.mp hconst

/-- Bidirectional equality characterization for the fourth-order Schippers bound on
`IsBeanBoundedTurning`: for $f \in \mathcal{BT}_{\mathfrak{B}}$, $\|\sigma_4(f)(0)\| = 3$ holds if
and only if $f$ agrees on `Metric.ball (0 : ℂ) 1` with a disk rotation of `beanExtremalFour`. -/
theorem IsBeanBoundedTurning.norm_schippersDeriv_four_zero_eq_three_iff {f : ℂ → ℂ}
    (hf : IsBeanBoundedTurning f) :
    ‖schippersDeriv 4 f 0‖ = 3 ↔
      ∃ u : ℂ, ‖u‖ = 1 ∧
        Set.EqOn f (fun z ↦ u⁻¹ * beanExtremalFour (u * z)) (Metric.ball 0 1) := by
  refine ⟨fun heq ↦ ?_, ?_⟩
  · obtain ⟨ha2_0, ha3_0⟩ :=
      hf.taylorCoeffZero_two_three_eq_zero_of_norm_schippersDeriv_four_eq_three heq
    obtain ⟨p, hp, hderiv_eq, ha2, ha3, ha4⟩ :=
      exists_caratheodory_deriv_and_coeff_of_isBeanBoundedTurning hf
    have hc1_0 : Complex.taylorCoeffZero p 1 = 0 := by
      rw [ha2_0] at ha2; linear_combination -8 * ha2
    have hc2_0 : Complex.taylorCoeffZero p 2 = 0 := by
      rw [ha3_0, hc1_0] at ha3; linear_combination -12 * ha3
    have hσ4 : schippersDeriv 4 f 0 = (3 / 2 : ℂ) * Complex.taylorCoeffZero p 3 := by
      rw [schippersDeriv_four_zero hf.isNormalizedAnalytic, ha2_0, ha3_0, ha4, hc1_0, hc2_0]
      ring
    let τ₃ : ℂ := Complex.taylorCoeffZero p 3 / 2
    have hτ₃_norm : ‖τ₃‖ = 1 := by
      rw [hσ4, norm_mul, norm_div, Complex.norm_ofNat, Complex.norm_ofNat] at heq
      dsimp only [τ₃]
      rw [norm_div, Complex.norm_ofNat]
      linarith
    have hp_eq : Set.EqOn p (caratheodoryExtremalThree 0 0 τ₃) (Metric.ball 0 1) :=
      eqOn_caratheodoryExtremalThree_of_coeff_one_two_three hp (by simp) (by simp) hτ₃_norm
        (by simp [hc1_0]) (by simp [hc2_0]) (by dsimp [τ₃]; simp; ring)
    let u : ℂ := Complex.exp (((Complex.arg τ₃ / 3 : ℝ) : ℂ) * Complex.I)
    have hu : ‖u‖ = 1 := Complex.norm_exp_ofReal_mul_I (Complex.arg τ₃ / 3)
    have hu_ne : u ≠ 0 := fun h0 ↦ by simp [h0] at hu
    have hu_cube : u ^ 3 = τ₃ := by
      dsimp only [u]
      rw [pow_three, ← Complex.exp_add, ← Complex.exp_add,
        show ((Complex.arg τ₃ / 3 : ℝ) : ℂ) * Complex.I +
            (((Complex.arg τ₃ / 3 : ℝ) : ℂ) * Complex.I +
              ((Complex.arg τ₃ / 3 : ℝ) : ℂ) * Complex.I) =
          (Complex.arg τ₃ : ℂ) * Complex.I by push_cast; ring]
      have hpolar := Complex.norm_mul_exp_arg_mul_I τ₃
      rwa [hτ₃_norm, Complex.ofReal_one, one_mul] at hpolar
    refine ⟨u, hu, fun z hz ↦ ?_⟩
    let g : ℂ → ℂ := fun w ↦ f w - u⁻¹ * beanExtremalFour (u * w)
    have hgd : ∀ w ∈ Metric.ball (0 : ℂ) 1, HasDerivAt g 0 w := fun w hw ↦ by
      have huw : u * w ∈ Metric.ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff] at hw ⊢; rwa [norm_mul, hu, one_mul]
      have h1u : 1 - τ₃ * w ^ 3 ≠ 0 := (isUnit_one_sub_of_norm_lt_one (by
        rw [norm_mul, hτ₃_norm, one_mul, norm_pow]
        exact pow_lt_one₀ (norm_nonneg w) (mem_ball_zero_iff.mp hw) (by decide))).ne_zero
      have hcay : Complex.cayleySchwarzMap p w = (u * w) ^ 3 := by
        rw [Complex.cayleySchwarzMap_apply, hp_eq hw, caratheodoryExtremalThree_apply]
        simp only [map_zero, zero_mul, add_zero, sub_zero]
        have hnum : (1 + τ₃ * w ^ 3) / (1 - τ₃ * w ^ 3) - 1 =
            (2 * (τ₃ * w ^ 3)) / (1 - τ₃ * w ^ 3) := by field_simp [h1u]; ring
        have hden : (1 + τ₃ * w ^ 3) / (1 - τ₃ * w ^ 3) + 1 =
            2 / (1 - τ₃ * w ^ 3) := by field_simp [h1u]; ring
        rw [hnum, hden, div_div_div_cancel_right₀ h1u, ← hu_cube]
        ring
      have hdL : HasDerivAt f (deriv f w) w :=
        (hf.isNormalizedAnalytic.differentiableOn.differentiableAt
          (isOpen_ball.mem_nhds hw)).hasDerivAt
      have hdR : HasDerivAt (fun ζ ↦ u⁻¹ * beanExtremalFour (u * ζ))
          (deriv beanExtremalFour (u * w)) w := by
        have hlin : HasDerivAt (fun ζ : ℂ ↦ u * ζ) u w := by
          simpa using (hasDerivAt_id' w).const_mul u
        exact (((isBeanBoundedTurning_beanExtremalFour.isNormalizedAnalytic.differentiableOn
          |>.differentiableAt (isOpen_ball.mem_nhds huw)).hasDerivAt.comp w hlin).const_mul
          u⁻¹).congr_deriv (by field_simp [hu_ne])
      refine (hdL.sub hdR).congr_deriv ?_
      rw [hderiv_eq hw, Function.comp_apply, hcay, deriv_beanExtremalFour huw, beanDomFun_apply,
        sub_self]
    have hconst := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0 : ℂ) 1).isPreconnected
      (fun w hw ↦ (hgd w hw).differentiableAt.differentiableWithinAt)
      (fun w hw ↦ (hgd w hw).deriv) hz (mem_ball_self one_pos)
    have hg0 : g 0 = 0 := by simp [g, hf.isNormalizedAnalytic.map_zero]
    rw [hg0] at hconst
    exact sub_eq_zero.mp hconst
  · rintro ⟨u, hu, heq⟩
    have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
    rw [schippersDeriv_congr_ball heq 4 h0,
      schippersDeriv_four_comp_rot_zero isBeanBoundedTurning_beanExtremalFour.isNormalizedAnalytic
        hu,
      norm_mul, norm_pow, hu, one_pow, one_mul, norm_schippersDeriv_four_beanExtremalFour_zero]

/-- Packaged sharp third- and fourth-order Schippers bounds for `IsBeanBoundedTurning`, with
repaired extremal `beanExtremalThree` ($f_5$) and threefold-symmetric extremal `beanExtremalFour`
($f_6$). -/
theorem beanBoundedTurning_schippersDeriv_sharp_bounds :
    (∀ f : ℂ → ℂ, IsBeanBoundedTurning f →
      ‖schippersDeriv 3 f 0‖ ≤ 1 ∧ ‖schippersDeriv 4 f 0‖ ≤ 3) ∧
    (IsBeanBoundedTurning beanExtremalThree ∧
      ‖schippersDeriv 3 beanExtremalThree 0‖ = 1) ∧
    (IsBeanBoundedTurning beanExtremalFour ∧
      ‖schippersDeriv 4 beanExtremalFour 0‖ = 3) :=
  ⟨fun _ hf ↦ ⟨hf.norm_schippersDeriv_three_zero_le, hf.norm_schippersDeriv_four_zero_le⟩,
    ⟨isBeanBoundedTurning_beanExtremalThree, norm_schippersDeriv_three_beanExtremalThree_zero⟩,
    ⟨isBeanBoundedTurning_beanExtremalFour, norm_schippersDeriv_four_beanExtremalFour_zero⟩⟩

end FourthOrderBoundAndExtremal

/-! ### 5. Sharp Carathéodory cubic bound for bean Grunsky estimates -/

section BeanGrunskyCubic

private lemma theta_grunsky_lt_two {u : ℝ} (hu1 : 84 / 115 < u) (hu2 : u < 1) :
    (12 - 11 * u) * Real.sqrt (49 - 37 * u) / (12 * Real.sqrt 3) < 2 := by
  have h12 : 0 < 12 - 11 * u := by linarith
  have h49 : 0 < 49 - 37 * u := by linarith
  have hsq_lt : ((12 - 11 * u) * Real.sqrt (49 - 37 * u)) ^ 2 < (24 * Real.sqrt 3) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt h49.le, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    have h1 : (12 - 11 * u) ^ 2 ≤ (456 / 115 : ℝ) ^ 2 :=
      pow_le_pow_left₀ h12.le (by linarith) 2
    have h2 : 49 - 37 * u ≤ 2527 / 115 := by linarith
    have h3 : (12 - 11 * u) ^ 2 * (49 - 37 * u) ≤ (456 / 115 : ℝ) ^ 2 * (2527 / 115) :=
      mul_le_mul h1 h2 h49.le (by norm_num)
    linarith [show (456 / 115 : ℝ) ^ 2 * (2527 / 115) < 24 ^ 2 * 3 by norm_num]
  have hnum_lt : (12 - 11 * u) * Real.sqrt (49 - 37 * u) < 24 * Real.sqrt 3 :=
    lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq_lt
  rw [div_lt_iff₀ (by positivity)]
  linarith

/-- Sharp Carathéodory cubic inequality
$\|c_3 - \frac{19}{12} c_1 c_2 + \frac{9}{16} c_1^3\| \le 2$ for every normalized Carathéodory
function $p \in \mathcal{P}$. -/
theorem norm_caratheodory_cubic_bean_grunsky_le {p : ℂ → ℂ}
    (hp : Complex.IsNormalizedCaratheodory p) :
    ‖Complex.taylorCoeffZero p 3 -
      (19 / 12 : ℂ) * Complex.taylorCoeffZero p 1 * Complex.taylorCoeffZero p 2 +
      (9 / 16 : ℂ) * Complex.taylorCoeffZero p 1 ^ 3‖ ≤ 2 := by
  obtain ⟨x, u, τ₂, τ₃, hx0, hx1, hu, hτ₂, hτ₃, _, hr1, hr2, hr3⟩ :=
    exists_real_tau_repr_of_isNormalizedCaratheodory hp
  have hu3 : ‖u ^ 3‖ = 1 := by rw [norm_pow, hu, one_pow]
  set E : ℂ := Complex.taylorCoeffZero p 3 -
    (19 / 12 : ℂ) * Complex.taylorCoeffZero p 1 * Complex.taylorCoeffZero p 2 +
    (9 / 16 : ℂ) * Complex.taylorCoeffZero p 1 ^ 3
  have hE : u ^ 3 * E =
      (1 / 6 : ℂ) * (x : ℂ) ^ 3 -
        (7 / 3 : ℂ) * ((1 - x ^ 2 : ℝ) : ℂ) * (x : ℂ) * τ₂ -
        2 * ((1 - x ^ 2 : ℝ) : ℂ) * (x : ℂ) * τ₂ ^ 2 +
        2 * ((1 - x ^ 2 : ℝ) : ℂ) * ((1 - ‖τ₂‖ ^ 2 : ℝ) : ℂ) * τ₃ := by
    have hlin : u ^ 3 * E = (u ^ 3 * Complex.taylorCoeffZero p 3) -
        (19 / 12 : ℂ) * (u * Complex.taylorCoeffZero p 1) * (u ^ 2 * Complex.taylorCoeffZero p 2) +
        (9 / 16 : ℂ) * (u * Complex.taylorCoeffZero p 1) ^ 3 := by dsimp [E]; ring
    rw [hlin, hr1, hr2, hr3]
    ring
  have hnorm_E : ‖E‖ = ‖u ^ 3 * E‖ := by rw [norm_mul, hu3, one_mul]
  rw [hnorm_E, hE]
  rcases eq_or_lt_of_le hx0 with rfl | hx_pos
  · have hz0 : (1 / 6 : ℂ) * ((0 : ℝ) : ℂ) ^ 3 -
        (7 / 3 : ℂ) * ((1 - (0 : ℝ) ^ 2 : ℝ) : ℂ) * ((0 : ℝ) : ℂ) * τ₂ -
        2 * ((1 - (0 : ℝ) ^ 2 : ℝ) : ℂ) * ((0 : ℝ) : ℂ) * τ₂ ^ 2 +
        2 * ((1 - (0 : ℝ) ^ 2 : ℝ) : ℂ) * ((1 - ‖τ₂‖ ^ 2 : ℝ) : ℂ) * τ₃ =
        2 * ((1 - ‖τ₂‖ ^ 2 : ℝ) : ℂ) * τ₃ := by push_cast; ring
    rw [hz0, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real]
    have h1τ₂ : 0 ≤ 1 - ‖τ₂‖ ^ 2 := by nlinarith [norm_nonneg τ₂]
    rw [Real.norm_of_nonneg h1τ₂]
    have h1 : (1 - ‖τ₂‖ ^ 2) * ‖τ₃‖ ≤ 1 - ‖τ₂‖ ^ 2 :=
      mul_le_of_le_one_right h1τ₂ hτ₃
    nlinarith [sq_nonneg ‖τ₂‖]
  · rcases eq_or_lt_of_le hx1 with rfl | hx_lt1
    · norm_num
    · have h1x2 : 0 < 1 - x ^ 2 := by nlinarith
      have h1x : 0 < 1 - x := by linarith
      let A : ℝ := x ^ 3 / (12 * (1 - x ^ 2))
      let B : ℝ := -(7 / 6) * x
      let C : ℝ := -x
      have hA_pos : 0 < A := by positivity
      have hC_neg : C < 0 := by dsimp [C]; linarith
      have hAC : A * C < 0 := mul_neg_of_pos_of_neg hA_pos hC_neg
      have hfac : (1 / 6 : ℂ) * (x : ℂ) ^ 3 -
          (7 / 3 : ℂ) * ((1 - x ^ 2 : ℝ) : ℂ) * (x : ℂ) * τ₂ -
          2 * ((1 - x ^ 2 : ℝ) : ℂ) * (x : ℂ) * τ₂ ^ 2 +
          2 * ((1 - x ^ 2 : ℝ) : ℂ) * ((1 - ‖τ₂‖ ^ 2 : ℝ) : ℂ) * τ₃ =
          ((2 * (1 - x ^ 2) : ℝ) : ℂ) *
            (((A : ℂ) + (B : ℂ) * τ₂ + (C : ℂ) * τ₂ ^ 2) +
              ((1 - ‖τ₂‖ ^ 2 : ℝ) : ℂ) * τ₃) := by
        dsimp only [A, B, C]
        have hne : (1 : ℂ) - (x : ℂ) ^ 2 ≠ 0 := by exact_mod_cast h1x2.ne'
        push_cast
        field_simp [hne]
        ring
      have h1τ₂_nn : 0 ≤ 1 - ‖τ₂‖ ^ 2 := by nlinarith [norm_nonneg τ₂]
      have htri : ‖(1 / 6 : ℂ) * (x : ℂ) ^ 3 -
          (7 / 3 : ℂ) * ((1 - x ^ 2 : ℝ) : ℂ) * (x : ℂ) * τ₂ -
          2 * ((1 - x ^ 2 : ℝ) : ℂ) * (x : ℂ) * τ₂ ^ 2 +
          2 * ((1 - x ^ 2 : ℝ) : ℂ) * ((1 - ‖τ₂‖ ^ 2 : ℝ) : ℂ) * τ₃‖ ≤
          2 * (1 - x ^ 2) * choiKimSugawaMax A B C := by
        rw [hfac, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have h1 := norm_add_le ((A : ℂ) + (B : ℂ) * τ₂ + (C : ℂ) * τ₂ ^ 2)
          (((1 - ‖τ₂‖ ^ 2 : ℝ) : ℂ) * τ₃)
        have h2 : ‖((1 - ‖τ₂‖ ^ 2 : ℝ) : ℂ) * τ₃‖ ≤ 1 - ‖τ₂‖ ^ 2 := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h1τ₂_nn]
          exact mul_le_of_le_one_right h1τ₂_nn hτ₃
        have hcks := choiKimSugawaObj_le_choiKimSugawaMax (A := A) (B := B) (C := C) hτ₂
        rw [choiKimSugawaObj_apply] at hcks
        linarith
      have hdel_eq : -4 * A * C * (C⁻¹ ^ 2 - 1) = (1 / 3) * x ^ 2 := by
        dsimp only [A, C]
        field_simp [hx_pos.ne', h1x2.ne']
        ring
      have hB_sq : B ^ 2 = (49 / 36) * x ^ 2 := by dsimp [B]; ring
      have hdel : -4 * A * C * (C⁻¹ ^ 2 - 1) ≤ B ^ 2 := by
        rw [hdel_eq, hB_sq]; nlinarith [sq_nonneg x]
      have habsA : |A| = A := abs_of_pos hA_pos
      have habsB : |B| = (7 / 6) * x := by
        dsimp [B]; rw [neg_mul, abs_neg, abs_of_pos (by positivity)]
      have habsC : |C| = x := by dsimp [C]; rw [abs_neg, abs_of_pos hx_pos]
      rcases lt_or_ge x (12 / 19) with hx12 | hx12
      · have hB_lt : |B| < 2 * (1 - |C|) := by rw [habsB, habsC]; linarith
        have hmax := choiKimSugawaMax_eq_first_of_mul_neg hAC hdel hB_lt
        have hpsi : 2 * (1 - x ^ 2) * choiKimSugawaMax A B C =
            2 - (95 / 72) * x ^ 2 + (37 / 72) * x ^ 3 := by
          rw [hmax, habsA, hB_sq, habsC]
          dsimp only [A]
          field_simp [h1x2.ne', h1x.ne']
          ring
        have hle : 2 - (95 / 72) * x ^ 2 + (37 / 72) * x ^ 3 ≤ 2 := by
          have hpos : 0 ≤ x ^ 2 * (95 - 37 * x) :=
            mul_nonneg (sq_nonneg x) (by linarith)
          linarith
        linarith
      · have hnot1 : ¬ (-4 * A * C * (C⁻¹ ^ 2 - 1) ≤ B ^ 2 ∧ |B| < 2 * (1 - |C|)) := by
          rintro ⟨_, hlt⟩
          rw [habsB, habsC] at hlt
          linarith
        have hnot2 : ¬ (B ^ 2 < min (4 * (1 + |C|) ^ 2) (-4 * A * C * (C⁻¹ ^ 2 - 1))) := by
          intro hlt
          linarith [(lt_min_iff.mp hlt).2]
        have hmax := choiKimSugawaMax_eq_boundary_of_mul_neg hAC hnot1 hnot2
        rcases le_or_gt (x ^ 2) (84 / 115) with hx84 | hx84
        · have hbnd_cond : |A * B| ≤ |C| * (|B| - 4 * |A|) := by
            rw [abs_mul, habsA, habsB, habsC]
            dsimp only [A]
            have hdiff : x * ((7 / 6) * x - 4 * (x ^ 3 / (12 * (1 - x ^ 2)))) -
                x ^ 3 / (12 * (1 - x ^ 2)) * ((7 / 6) * x) =
                x ^ 2 * (84 - 115 * x ^ 2) / (72 * (1 - x ^ 2)) := by
              field_simp [h1x2.ne']
              ring
            have hnn : 0 ≤ x ^ 2 * (84 - 115 * x ^ 2) / (72 * (1 - x ^ 2)) :=
              div_nonneg (mul_nonneg (sq_nonneg x) (by linarith)) (by positivity)
            linarith
          have hbnd := choiKimSugawaBoundary_eq_second_of_mul_neg hAC hbnd_cond
          have hval : 2 * (1 - x ^ 2) * choiKimSugawaMax A B C =
              (13 / 3) * x - (9 / 2) * x ^ 3 := by
            rw [hmax, hbnd, habsA, habsB, habsC]
            dsimp only [A]
            field_simp [h1x2.ne']
            ring
          have hlt2 : (13 / 3) * x - (9 / 2) * x ^ 3 ≤ 2 := by
            have hsos : 0 ≤ (3 * x - 5 / 3) ^ 2 * (3 * x + 10 / 3) :=
              mul_nonneg (sq_nonneg _) (by linarith)
            linarith
          linarith
        · have hbnd := choiKimSugawaBoundary_le_unconstrained (B := B) hAC
          have hrad : 1 - B ^ 2 / (4 * A * C) = (49 - 37 * x ^ 2) / (12 * x ^ 2) := by
            dsimp only [A, B, C]
            field_simp [hx_pos.ne', h1x2.ne']
            ring
          have h12 : (12 : ℝ) * x ^ 2 = (2 * Real.sqrt 3 * x) ^ 2 := by
            rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
            ring
          have hsqrt : Real.sqrt (1 - B ^ 2 / (4 * A * C)) =
              Real.sqrt (49 - 37 * x ^ 2) / (2 * Real.sqrt 3 * x) := by
            rw [hrad, h12, Real.sqrt_div (by nlinarith), Real.sqrt_sq (by positivity)]
          have htheta : 2 * (1 - x ^ 2) * ((|C| + |A|) * Real.sqrt (1 - B ^ 2 / (4 * A * C))) =
              (12 - 11 * x ^ 2) * Real.sqrt (49 - 37 * x ^ 2) / (12 * Real.sqrt 3) := by
            rw [habsA, habsC, hsqrt]
            dsimp only [A]
            have hs3 : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
            field_simp [hx_pos.ne', h1x2.ne', hs3]
            ring
          have hle_theta : 2 * (1 - x ^ 2) * choiKimSugawaMax A B C ≤
              (12 - 11 * x ^ 2) * Real.sqrt (49 - 37 * x ^ 2) / (12 * Real.sqrt 3) := by
            rw [hmax, ← htheta]
            exact mul_le_mul_of_nonneg_left hbnd (by positivity)
          have hdiv_lt := theta_grunsky_lt_two hx84 (by linarith)
          linarith

end BeanGrunskyCubic

end Papers.arxiv_2608_06667
