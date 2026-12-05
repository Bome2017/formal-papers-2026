module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Snehasis Bera, Sourav Das, Abhijit
   Banerjee, "A new class of coherent states involving Fox-Wright functions and their
   generalization in the bicomplex framework", arXiv:2602.23764 (v1),
   https://arxiv.org/abs/2602.23764. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_23764.CoherentStateOperators
public import Papers.arxiv_2602_23764.ContinuousResolution
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.FoxHStrip

import Mathlib.Analysis.MellinInversion
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical

/-!
# Fox $H$-Function Mellin–Barnes Radial Weights and Coherent-State Measures

This module formalizes the explicit Fox $H$-function and Meijer $G$-function radial weights for
both discrete-spectrum and continuous-spectrum Fox–Wright coherent states from Section 2 and
Remarks 1–2 of Bera, Das, and Banerjee (`arXiv:2602.23764v1`), under standard Lean axioms:

- Canonical pole bound `foxWrightPoleBound` and vertical-contour abscissa
  `foxWrightKernelAbscissa`.
- Real radial kernel $H_{p, q+1}^{q+1, 0}(r)$ (`foxWrightHKernel`), normalized Mellin density
  $h^{(p,q)}(r)$ (`foxWrightHDensity`), discrete radial weight $W(r)$
  (`foxWrightDiscreteWeight`), and continuous radial weight $\tilde{W}(r)$
  (`foxWrightContWeight`) defined directly on `Hypergeometric.foxHReal` and `Real.meijerG`.
- Unconditional discrete and continuous Mellin moment identities
  (`integral_foxWrightHDensity_pow`, `integral_foxWrightHDensity_cpow`) for all
  $a_l, b_r, A_l, B_r > 0$ with $\Delta > 0$.
- Unconditional discrete resolution of unity (`resolution_of_unity_fock_foxH`) with zero auxiliary
  density binders, continuous resolution of unity (`resolution_of_unity_cont_foxH`) under
  non-negativity of $H_{p, q+1}^{q+1, 0}$, and unconditional positive instantiation across
  balanced parameter families $a = b, A = B$ (`foxWrightHKernel_eq_exp_neg_of_eq`,
  `resolution_of_unity_cont_foxH_balanced`).
- Generalized hypergeometric Meijer $G$-function reduction and two-parameter
  Mittag–Leffler Fox $H$-function reduction (Remark 2).

## Source correspondence

- `main.tex`: Section 2 (`\label{eq:cs9m}`, lines 222–243, 272–279), Remarks 1–2 (`\label{rm1}`,
  lines 281–303), and
  `\label{eq:cha}`.

## Formalization Notes

- In `main.tex` lines 237–239, $W(|z|^2) > 0$ is asserted under the standing assumptions
  $a_l > 0, b_r > 0, \Delta > 0$ alone; repaired by requiring non-negativity of `foxWrightHKernel`
  in `resolution_of_unity_cont_foxH` (unconditionally satisfied on balanced families $a = b, A = B$,
  and refuted in general in `Papers.arxiv_2602_23764.FoxHKernelDiscrepancies`).
-/

public section

noncomputable section

open Complex Real Filter Set Topology MeasureTheory
open scoped BigOperators Nat ComplexOrder ENNReal

namespace Papers.arxiv_2602_23764

private abbrev toCVec {n : ℕ} (v : Fin n → ℝ) : Fin n → ℂ := fun i ↦ (v i : ℂ)

private lemma prod_gamma_real_pos {n : ℕ} {x : Fin n → ℝ} (hx : ∀ i, 0 < x i) :
    0 < ∏ i : Fin n, Real.Gamma (x i) :=
  Finset.prod_pos fun i _ ↦ Real.Gamma_pos_of_pos (hx i)

private lemma ofReal_eq_of_im_eq_zero {z : ℂ} (hz : z.im = 0) : (z.re : ℂ) = z := by
  apply Complex.ext <;> simp [hz]

private lemma foxWrightNormFactor_eq {p q : ℕ} (a : Fin p → ℂ) (A : Fin p → ℝ)
    (b : Fin q → ℂ) (B : Fin q → ℝ) (ζ : ℂ) :
    foxWrightNormFactor a A b B ζ =
      ((∏ r : Fin q, Complex.Gamma (b r)) / (∏ l : Fin p, Complex.Gamma (a l))) *
        foxWright a A b B ζ := rfl

private lemma foxWrightParamRho_eq {p q : ℕ} (a : Fin p → ℂ) (A : Fin p → ℝ)
    (b : Fin q → ℂ) (B : Fin q → ℝ) (k : ℕ) :
    foxWrightParamRho a A b B k =
      Complex.Gamma ((k : ℂ) + 1) *
        ((∏ l : Fin p, Complex.Gamma (a l)) / (∏ r : Fin q, Complex.Gamma (b r))) *
        ((∏ r : Fin q, Complex.Gamma (b r + (k : ℂ) * (B r : ℂ))) /
          (∏ l : Fin p, Complex.Gamma (a l + (k : ℂ) * (A l : ℂ)))) := rfl

private lemma foxWrightContParamRho_eq {p q : ℕ} (a : Fin p → ℂ) (A : Fin p → ℝ)
    (b : Fin q → ℂ) (B : Fin q → ℝ) (E : ℝ) :
    foxWrightContParamRho a A b B E =
      Complex.Gamma ((E : ℂ) + 1) *
        ((∏ l : Fin p, Complex.Gamma (a l)) / (∏ r : Fin q, Complex.Gamma (b r))) *
        ((∏ r : Fin q, Complex.Gamma (b r + (E : ℂ) * (B r : ℂ))) /
          (∏ l : Fin p, Complex.Gamma (a l + (E : ℂ) * (A l : ℂ)))) :=
  foxWrightContParamRho_def a A b B E

/-! ### 1. Pole Bound, Contour Abscissa, Fox $H$ Kernel, and Radial Weights -/

/-- Canonical vertical-strip lower pole bound
$\sigma_0 = \max\bigl(0, \max_{1 \le j \le q} (1 - b_j / B_j)\bigr)$ for $H_{p, q+1}^{q+1, 0}$. -/
@[expose] def foxWrightPoleBound {q : ℕ} (b B : Fin q → ℝ) : ℝ :=
  Finset.univ.fold max 0 fun j : Fin q ↦ 1 - b j / B j
@[simp, grind =] theorem foxWrightPoleBound_def {q : ℕ} (b B : Fin q → ℝ) :
    foxWrightPoleBound b B = Finset.univ.fold max 0 fun j : Fin q ↦ 1 - b j / B j := rfl
/-- Canonical vertical-contour abscissa `foxWrightPoleBound b B + 1` inside `(σ₀, ∞)`. -/
@[expose] def foxWrightKernelAbscissa {q : ℕ} (b B : Fin q → ℝ) : ℝ :=
  foxWrightPoleBound b B + 1
@[simp, grind =] theorem foxWrightKernelAbscissa_def {q : ℕ} (b B : Fin q → ℝ) :
    foxWrightKernelAbscissa b B = foxWrightPoleBound b B + 1 := rfl
/-- Real Fox $H$-function kernel
$H_{p, q+1}^{q+1, 0}[r \mid (a_l - A_l, A_l); (0, 1), (b_j - B_j, B_j)]$ evaluated at
`foxWrightKernelAbscissa b B` (`main.tex` lines 233–243). -/
@[expose] def foxWrightHKernel {p q : ℕ} (a A : Fin p → ℝ) (b B : Fin q → ℝ) (r : ℝ) : ℝ :=
  (Hypergeometric.foxHReal (q + 1) 0
    (fun l ↦ ((a l - A l : ℝ) : ℂ)) A
    (Fin.cons 0 (fun j ↦ ((b j - B j : ℝ) : ℂ))) (Fin.cons 1 B)
    (foxWrightKernelAbscissa b B) r).re
theorem foxWrightHKernel_def {p q : ℕ} (a A : Fin p → ℝ) (b B : Fin q → ℝ) :
    foxWrightHKernel a A b B = fun r ↦
      (Hypergeometric.foxHReal (q + 1) 0
        (fun l ↦ ((a l - A l : ℝ) : ℂ)) A
        (Fin.cons 0 (fun j ↦ ((b j - B j : ℝ) : ℂ))) (Fin.cons 1 B)
        (foxWrightKernelAbscissa b B) r).re := rfl
@[simp, grind =] theorem foxWrightHKernel_apply {p q : ℕ} (a A : Fin p → ℝ) (b B : Fin q → ℝ)
    (r : ℝ) : foxWrightHKernel a A b B r =
      (Hypergeometric.foxHReal (q + 1) 0
        (fun l ↦ ((a l - A l : ℝ) : ℂ)) A
        (Fin.cons 0 (fun j ↦ ((b j - B j : ℝ) : ℂ))) (Fin.cons 1 B)
        (foxWrightKernelAbscissa b B) r).re := rfl

private lemma foxWrightPoleBound_nonneg {q : ℕ} (b B : Fin q → ℝ) :
    0 ≤ foxWrightPoleBound b B := by
  rw [foxWrightPoleBound_def, Finset.le_fold_max]; exact Or.inl le_rfl

private lemma foxWrightPoleBound_lt_one {q : ℕ} {b B : Fin q → ℝ}
    (hb : ∀ j, 0 < b j) (hB : ∀ j, 0 < B j) :
    foxWrightPoleBound b B < 1 := by
  rw [foxWrightPoleBound_def, Finset.fold_max_lt]
  exact ⟨zero_lt_one, fun j _ ↦ sub_lt_self 1 (div_pos (hb j) (hB j))⟩

private lemma foxWrightPoleBound_lt_abscissa {q : ℕ} (b B : Fin q → ℝ) :
    foxWrightPoleBound b B < foxWrightKernelAbscissa b B := by
  rw [foxWrightKernelAbscissa_def]; linarith

private lemma upperEmpty_B_pos {q : ℕ} {B : Fin q → ℝ} (hB : ∀ j, 0 < B j) :
    ∀ j : Fin (q + 1), 0 < (Fin.cons (1 : ℝ) B : Fin (q + 1) → ℝ) j :=
  Fin.cases one_pos hB

private lemma upperEmpty_convergenceCoeff_eq_delta {p q : ℕ} (A : Fin p → ℝ) (B : Fin q → ℝ) :
    Hypergeometric.foxHConvergenceCoeff (q + 1) 0 A (Fin.cons 1 B) = foxWrightDelta A B := by
  rw [Hypergeometric.foxHConvergenceCoeff_def, foxWrightDelta_def]
  have h1 : (Finset.univ.filter fun j : Fin p ↦ j.1 < 0) = ∅ := by ext i; simp
  have h2 : (Finset.univ.filter fun j : Fin p ↦ 0 ≤ j.1) = Finset.univ := by ext i; simp
  have h3 : (Finset.univ.filter fun j : Fin (q + 1) ↦ j.1 < q + 1) = Finset.univ := by
    ext j; simp; omega
  have h4 : (Finset.univ.filter fun j : Fin (q + 1) ↦ q + 1 ≤ j.1) = ∅ := by
    ext j; simp; omega
  rw [h1, h2, h3, h4, Finset.sum_empty, Finset.sum_empty, Fin.sum_univ_succ]; simp; ring

private lemma upperEmpty_poleBound_nonneg {q : ℕ} {b B : Fin q → ℝ} (hB : ∀ j, 0 < B j) :
    ∀ j : Fin (q + 1),
      0 ≤ ((Fin.cons 0 (fun j ↦ ((b j - B j : ℝ) : ℂ)) : Fin (q + 1) → ℂ) j).re +
        (Fin.cons (1 : ℝ) B : Fin (q + 1) → ℝ) j * foxWrightPoleBound b B := by
  refine Fin.cases ?_ fun k ↦ ?_
  · simp only [Fin.cons_zero, Complex.zero_re, zero_add, one_mul]
    exact foxWrightPoleBound_nonneg b B
  · simp only [Fin.cons_succ, Complex.ofReal_re]
    have hle : 1 - b k / B k ≤ foxWrightPoleBound b B := by
      rw [foxWrightPoleBound_def, Finset.le_fold_max]
      exact Or.inr ⟨k, Finset.mem_univ k, le_rfl⟩
    have hmul : B k * (1 - b k / B k) ≤ B k * foxWrightPoleBound b B :=
      mul_le_mul_of_nonneg_left hle (hB k).le
    have hdiv : B k * (1 - b k / B k) = B k - b k := by
      rw [mul_sub, mul_one, mul_div_cancel₀ _ (hB k).ne']
    linarith

/-- On `(0, ∞)`, casting `foxWrightHKernel` to `ℂ` recovers `Hypergeometric.foxHReal` directly
since the imaginary part vanishes (`Hypergeometric.foxHReal_im_eq_zero`). -/
theorem ofReal_foxWrightHKernel {p q : ℕ} (a A : Fin p → ℝ) (b B : Fin q → ℝ)
    {r : ℝ} (hr : 0 < r) :
    (foxWrightHKernel a A b B r : ℂ) =
      Hypergeometric.foxHReal (q + 1) 0
        (fun l ↦ ((a l - A l : ℝ) : ℂ)) A
        (Fin.cons 0 (fun j ↦ ((b j - B j : ℝ) : ℂ))) (Fin.cons 1 B)
        (foxWrightKernelAbscissa b B) r := by
  rw [foxWrightHKernel_apply]
  have hb' : (Fin.cons 0 (fun j ↦ ((b j - B j : ℝ) : ℂ)) : Fin (q + 1) → ℂ) =
      fun j ↦ ((Fin.cons 0 (fun k ↦ b k - B k) : Fin (q + 1) → ℝ) j : ℂ) := by
    ext j; refine Fin.cases (by simp) (fun k ↦ by simp) j
  rw [hb']
  exact ofReal_eq_of_im_eq_zero
    (Hypergeometric.foxHReal_im_eq_zero (q + 1) 0 (fun l ↦ a l - A l) A
      (Fin.cons 0 (fun k ↦ b k - B k)) (Fin.cons 1 B) (foxWrightKernelAbscissa b B) hr)

/-- Continuity of `foxWrightHKernel` on `(0, ∞)` when `A_l, B_j > 0` and `0 < Δ`. -/
theorem continuousOn_foxWrightHKernel {p q : ℕ} {a A : Fin p → ℝ} {b B : Fin q → ℝ}
    (hA : ∀ l, 0 < A l) (hB : ∀ j, 0 < B j)
    (hΔ : 0 < foxWrightDelta A B) :
    ContinuousOn (foxWrightHKernel a A b B) (Set.Ioi 0) := by
  rw [foxWrightHKernel_def]
  exact Complex.continuous_re.comp_continuousOn
    (Hypergeometric.continuousOn_foxHReal_of_upperEmpty
      (fun l ↦ ((a l - A l : ℝ) : ℂ)) (Fin.cons 0 (fun j ↦ ((b j - B j : ℝ) : ℂ)))
      hA (upperEmpty_B_pos hB)
      (by rwa [upperEmpty_convergenceCoeff_eq_delta])
      (upperEmpty_poleBound_nonneg hB) (foxWrightPoleBound_lt_abscissa b B))

/-- Normalized Mellin moment density
$h^{(p,q)}(r) = \frac{\prod_{l=1}^p \Gamma(a_l)}{\prod_{j=1}^q \Gamma(b_j)}
H_{p, q+1}^{q+1, 0}(r)$ (`main.tex` line 233). -/
@[expose] def foxWrightHDensity {p q : ℕ} (a A : Fin p → ℝ) (b B : Fin q → ℝ) (r : ℝ) : ℝ :=
  ((∏ l : Fin p, Real.Gamma (a l)) / (∏ j : Fin q, Real.Gamma (b j))) *
    foxWrightHKernel a A b B r
theorem foxWrightHDensity_def {p q : ℕ} (a A : Fin p → ℝ) (b B : Fin q → ℝ) :
    foxWrightHDensity a A b B = fun r ↦
      ((∏ l : Fin p, Real.Gamma (a l)) / (∏ j : Fin q, Real.Gamma (b j))) *
        foxWrightHKernel a A b B r := rfl
@[simp, grind =] theorem foxWrightHDensity_apply {p q : ℕ} (a A : Fin p → ℝ) (b B : Fin q → ℝ)
    (r : ℝ) : foxWrightHDensity a A b B r =
      ((∏ l : Fin p, Real.Gamma (a l)) / (∏ j : Fin q, Real.Gamma (b j))) *
        foxWrightHKernel a A b B r := rfl
/-- Continuity of `foxWrightHDensity` on `(0, ∞)`. -/
theorem continuousOn_foxWrightHDensity {p q : ℕ} {a A : Fin p → ℝ} {b B : Fin q → ℝ}
    (hA : ∀ l, 0 < A l) (hB : ∀ j, 0 < B j)
    (hΔ : 0 < foxWrightDelta A B) : ContinuousOn (foxWrightHDensity a A b B) (Set.Ioi 0) :=
  continuousOn_const.mul (continuousOn_foxWrightHKernel hA hB hΔ)
/-- Measurability of `foxWrightHDensity` with respect to `contMeasure` on `(0, ∞)`. -/
theorem aestronglyMeasurable_foxWrightHDensity {p q : ℕ} {a A : Fin p → ℝ} {b B : Fin q → ℝ}
    (hA : ∀ l, 0 < A l) (hB : ∀ j, 0 < B j)
    (hΔ : 0 < foxWrightDelta A B) : AEStronglyMeasurable (foxWrightHDensity a A b B) contMeasure :=
  (continuousOn_foxWrightHDensity hA hB hΔ).aestronglyMeasurable measurableSet_Ioi
/-- Discrete-spectrum radial weight function
$W(r) = \mathrm{Re}({}_p\psi_q[(a, A); (b, B); r]) H_{p, q+1}^{q+1, 0}(r)$
(`main.tex` lines 237–242). -/
@[expose] def foxWrightDiscreteWeight {p q : ℕ} (a A : Fin p → ℝ) (b B : Fin q → ℝ) (r : ℝ) : ℝ :=
  (foxWright (fun l ↦ (a l : ℂ)) A (fun j ↦ (b j : ℂ)) B (r : ℂ)).re *
    foxWrightHKernel a A b B r
theorem foxWrightDiscreteWeight_def {p q : ℕ} (a A : Fin p → ℝ) (b B : Fin q → ℝ) :
    foxWrightDiscreteWeight a A b B = fun r : ℝ ↦
      (foxWright (fun l ↦ (a l : ℂ)) A (fun j ↦ (b j : ℂ)) B (r : ℂ)).re *
        foxWrightHKernel a A b B r := rfl
@[simp, grind =] theorem foxWrightDiscreteWeight_apply {p q : ℕ} (a A : Fin p → ℝ)
    (b B : Fin q → ℝ) (r : ℝ) : foxWrightDiscreteWeight a A b B r =
      (foxWright (fun l ↦ (a l : ℂ)) A (fun j ↦ (b j : ℂ)) B (r : ℂ)).re *
        foxWrightHKernel a A b B r := rfl
/-- Continuous-spectrum radial weight function
$\tilde{W}(r) = \frac{\prod_{l=1}^p \Gamma(a_l)}{\prod_{j=1}^q \Gamma(b_j)}
\mathrm{Re}(\mathcal{V}^{(p,q)}(r)) H_{p, q+1}^{q+1, 0}(r)$ (`main.tex` lines 277–279). -/
@[expose] def foxWrightContWeight {p q : ℕ} (a A : Fin p → ℝ) (b B : Fin q → ℝ) (r : ℝ) : ℝ :=
  ((∏ l : Fin p, Real.Gamma (a l)) / (∏ j : Fin q, Real.Gamma (b j))) *
    (fwGenNuFun (fun l ↦ (a l : ℂ)) A (fun j ↦ (b j : ℂ)) B (r : ℂ)).re *
    foxWrightHKernel a A b B r
theorem foxWrightContWeight_def {p q : ℕ} (a A : Fin p → ℝ) (b B : Fin q → ℝ) :
    foxWrightContWeight a A b B = fun r : ℝ ↦
      ((∏ l : Fin p, Real.Gamma (a l)) / (∏ j : Fin q, Real.Gamma (b j))) *
        (fwGenNuFun (fun l ↦ (a l : ℂ)) A (fun j ↦ (b j : ℂ)) B (r : ℂ)).re *
        foxWrightHKernel a A b B r := rfl
@[simp, grind =] theorem foxWrightContWeight_apply {p q : ℕ} (a A : Fin p → ℝ) (b B : Fin q → ℝ)
    (r : ℝ) : foxWrightContWeight a A b B r =
      ((∏ l : Fin p, Real.Gamma (a l)) / (∏ j : Fin q, Real.Gamma (b j))) *
        (fwGenNuFun (fun l ↦ (a l : ℂ)) A (fun j ↦ (b j : ℂ)) B (r : ℂ)).re *
        foxWrightHKernel a A b B r := rfl

private lemma foxWright_ofReal_eq_re {p q : ℕ} {a A : Fin p → ℝ} {b B : Fin q → ℝ}
    (ha : ∀ l, 0 < a l) (hb : ∀ j, 0 < b j) (hA : ∀ l, 0 < A l) (hB : ∀ j, 0 < B j)
    (hΔ : 0 < foxWrightDelta A B) {r : ℝ} (hr : 0 ≤ r) :
    foxWright (toCVec a) A (toCVec b) B (r : ℂ) =
      ((foxWright (toCVec a) A (toCVec b) B (r : ℂ)).re : ℂ) ∧
    0 < (foxWright (toCVec a) A (toCVec b) B (r : ℂ)).re := by
  have hnum := foxWrightNumerNonPole_of_pos ha hA
  have hden := foxWrightDenomNonPole_of_pos hb hB
  have hsum := (summable_norm_foxWrightTerm_of_delta_pos hA hB hnum hden hΔ (r : ℂ)).of_norm
  obtain ⟨N, hN_pos, hN⟩ := foxWrightNormFactor_real_pos ha hb hA hB hr hsum
  have hga := prod_gamma_real_pos ha
  have hgb := prod_gamma_real_pos hb
  have hfw : foxWright (toCVec a) A (toCVec b) B (r : ℂ) =
      ((N * ((∏ l, Real.Gamma (a l)) / ∏ j, Real.Gamma (b j)) : ℝ) : ℂ) := by
    rw [foxWrightNormFactor_eq] at hN
    have hca : (∏ l, Complex.Gamma (a l : ℂ)) = ((∏ l, Real.Gamma (a l) : ℝ) : ℂ) := by
      simp [Complex.Gamma_ofReal]
    have hcb : (∏ j, Complex.Gamma (b j : ℂ)) = ((∏ j, Real.Gamma (b j) : ℝ) : ℂ) := by
      simp [Complex.Gamma_ofReal]
    rw [hca, hcb] at hN
    have hga_c := Complex.ofReal_ne_zero.mpr hga.ne'
    have hgb_c := Complex.ofReal_ne_zero.mpr hgb.ne'
    rw [ofReal_mul, ofReal_div]
    field_simp [hga_c, hgb_c] at hN ⊢
    linear_combination hN
  rw [hfw, Complex.ofReal_re]
  exact ⟨rfl, mul_pos hN_pos (div_pos hga hgb)⟩

/-- Real factorization $W(r) = \mathrm{Re}(\mathcal{N}^{(p,q)}(r)) h^{(p,q)}(r)$ (`main.tex`
lines 233–238). -/
theorem foxWrightDiscreteWeight_eq_normFactor_mul_density {p q : ℕ}
    {a A : Fin p → ℝ} {b B : Fin q → ℝ}
    (ha : ∀ l, 0 < a l) (hb : ∀ j, 0 < b j) (hA : ∀ l, 0 < A l) (hB : ∀ j, 0 < B j)
    (hΔ : 0 < foxWrightDelta A B) {r : ℝ} (hr : 0 ≤ r) :
    foxWrightDiscreteWeight a A b B r =
      (foxWrightNormFactor (fun l ↦ (a l : ℂ)) A (fun j ↦ (b j : ℂ)) B (r : ℂ)).re *
        foxWrightHDensity a A b B r := by
  obtain ⟨hfw_eq, _⟩ := foxWright_ofReal_eq_re ha hb hA hB hΔ hr
  have hga := prod_gamma_real_pos ha
  have hgb := prod_gamma_real_pos hb
  have hN_re : (foxWrightNormFactor (toCVec a) A (toCVec b) B (r : ℂ)).re =
      ((∏ j, Real.Gamma (b j)) / ∏ l, Real.Gamma (a l)) *
        (foxWright (toCVec a) A (toCVec b) B (r : ℂ)).re := by
    conv_lhs => rw [foxWrightNormFactor_eq, hfw_eq]
    have hcast : ((∏ j, Complex.Gamma (b j)) / ∏ l, Complex.Gamma (a l)) =
        (((∏ j, Real.Gamma (b j)) / ∏ l, Real.Gamma (a l) : ℝ) : ℂ) := by
      simp only [← Complex.Gamma_ofReal, ofReal_div, ofReal_prod]
    rw [hcast, ← ofReal_mul, Complex.ofReal_re]
  rw [foxWrightDiscreteWeight_apply, foxWrightHDensity_apply, hN_re]
  field_simp [hga.ne', hgb.ne']

/-- Complex factorization `(foxWrightDiscreteWeight a A b B r : ℂ) = N^{(p,q)}(r) * h^{(p,q)}(r)`
for `r ≥ 0` (`main.tex` lines 233–238). -/
theorem ofReal_foxWrightDiscreteWeight_eq_normFactor_mul_density {p q : ℕ}
    {a A : Fin p → ℝ} {b B : Fin q → ℝ}
    (ha : ∀ l, 0 < a l) (hb : ∀ j, 0 < b j) (hA : ∀ l, 0 < A l) (hB : ∀ j, 0 < B j)
    (hΔ : 0 < foxWrightDelta A B) {r : ℝ} (hr : 0 ≤ r) :
    (foxWrightDiscreteWeight a A b B r : ℂ) =
      foxWrightNormFactor (fun l ↦ (a l : ℂ)) A (fun j ↦ (b j : ℂ)) B (r : ℂ) *
        (foxWrightHDensity a A b B r : ℂ) := by
  have hnum := foxWrightNumerNonPole_of_pos ha hA
  have hden := foxWrightDenomNonPole_of_pos hb hB
  have hsum := (summable_norm_foxWrightTerm_of_delta_pos hA hB hnum hden hΔ (r : ℂ)).of_norm
  obtain ⟨N, _, hN⟩ := foxWrightNormFactor_real_pos ha hb hA hB hr hsum
  rw [foxWrightDiscreteWeight_eq_normFactor_mul_density ha hb hA hB hΔ hr, ofReal_mul, hN,
    Complex.ofReal_re]

/-- Complex factorization `(foxWrightContWeight a A b B r : ℂ) = V^{(p,q)}(r) * h^{(p,q)}(r)`
for `r > 0` (`main.tex` lines 277–279). -/
theorem ofReal_foxWrightContWeight_eq_fwGenNuFun_mul_density {p q : ℕ}
    {a A : Fin p → ℝ} {b B : Fin q → ℝ}
    (ha : ∀ l, 0 < a l) (hb : ∀ j, 0 < b j) (hA : ∀ l, 0 < A l) (hB : ∀ j, 0 < B j)
    (hΔ : 0 < foxWrightDelta A B) {r : ℝ} (hr : 0 < r) :
    (foxWrightContWeight a A b B r : ℂ) =
      fwGenNuFun (fun l ↦ (a l : ℂ)) A (fun j ↦ (b j : ℂ)) B (r : ℂ) *
        (foxWrightHDensity a A b B r : ℂ) := by
  obtain ⟨N, _, hV⟩ := fwGenNuFun_real_pos ha hb hA hB hΔ hr
  rw [foxWrightContWeight_apply, foxWrightHDensity_apply, hV, Complex.ofReal_re]
  push_cast; ring

/-! ### 2. Unconditional Mellin Moments and Resolutions of Unity -/

private lemma mellin_foxWrightHKernel_eq {p q : ℕ} {a A : Fin p → ℝ} {b B : Fin q → ℝ}
    (hb : ∀ j, 0 < b j) (hA : ∀ l, 0 < A l) (hB : ∀ j, 0 < B j)
    (hΔ : 0 < foxWrightDelta A B) {E : ℝ} (hE : 0 ≤ E) :
    (∫ r : ℝ in Set.Ioi 0, (foxWrightHDensity a A b B r : ℂ) * (r : ℂ) ^ (E : ℂ)) =
      foxWrightContParamRho (fun l ↦ (a l : ℂ)) A (fun j ↦ (b j : ℂ)) B E := by
  let C : ℂ := (((∏ l, Real.Gamma (a l)) / ∏ j, Real.Gamma (b j) : ℝ) : ℂ)
  have hcongr : ∀ r ∈ Set.Ioi (0 : ℝ),
      (foxWrightHDensity a A b B r : ℂ) * (r : ℂ) ^ (E : ℂ) =
        C * ((r : ℂ) ^ (((E : ℂ) + 1) - 1) •
          Hypergeometric.foxHReal (q + 1) 0
            (fun l ↦ ((a l - A l : ℝ) : ℂ)) A
            (Fin.cons 0 (fun j ↦ ((b j - B j : ℝ) : ℂ))) (Fin.cons 1 B)
            (foxWrightKernelAbscissa b B) r) := by
    intro r hr
    rw [foxWrightHDensity_apply, ofReal_mul, ofReal_foxWrightHKernel a A b B hr,
      add_sub_cancel_right, smul_eq_mul]
    dsimp only [C]; ring
  have hs_gt : foxWrightPoleBound b B < ((E : ℂ) + 1).re := by
    simp only [Complex.add_re, Complex.ofReal_re, Complex.one_re]
    linarith [foxWrightPoleBound_lt_one hb hB]
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul, ← mellin,
    Hypergeometric.mellin_foxHReal_of_upperEmpty
      (fun l ↦ ((a l - A l : ℝ) : ℂ)) (Fin.cons 0 (fun j ↦ ((b j - B j : ℝ) : ℂ)))
      hA (upperEmpty_B_pos hB) (by rwa [upperEmpty_convergenceCoeff_eq_delta])
      (upperEmpty_poleBound_nonneg hB) (foxWrightPoleBound_lt_abscissa b B) hs_gt,
    Hypergeometric.foxHKernel_def]
  have h1 : (Finset.univ.filter fun j : Fin (q + 1) ↦ j.1 < q + 1) = Finset.univ := by
    ext j; simp; omega
  have h2 : (Finset.univ.filter fun j : Fin p ↦ j.1 < 0) = ∅ := by ext l; simp
  have h3 : (Finset.univ.filter fun j : Fin (q + 1) ↦ q + 1 ≤ j.1) = ∅ := by
    ext j; simp; omega
  have h4 : (Finset.univ.filter fun j : Fin p ↦ 0 ≤ j.1) = Finset.univ := by ext l; simp
  rw [h1, h2, h3, h4, Finset.prod_empty, Finset.prod_empty, mul_one, one_mul, Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, ofReal_one, one_mul, zero_add]
  have hnum_eq : (∏ j : Fin q, Complex.Gamma (((b j - B j : ℝ) : ℂ) +
      (B j : ℂ) * ((E : ℂ) + 1))) =
      ∏ j : Fin q, Complex.Gamma ((b j : ℂ) + (E : ℂ) * (B j : ℂ)) :=
    Finset.prod_congr rfl fun j _ ↦ by congr 1; push_cast; ring
  have hden_eq : (∏ l : Fin p, Complex.Gamma (((a l - A l : ℝ) : ℂ) +
      (A l : ℂ) * ((E : ℂ) + 1))) =
      ∏ l : Fin p, Complex.Gamma ((a l : ℂ) + (E : ℂ) * (A l : ℂ)) :=
    Finset.prod_congr rfl fun l _ ↦ by congr 1; push_cast; ring
  rw [hnum_eq, hden_eq, foxWrightContParamRho_eq]
  dsimp only [C]
  simp only [← Complex.Gamma_ofReal, ofReal_div, ofReal_prod]; ring

/-- **Unconditional Discrete Mellin Moment Identity**: for all positive
parameters $a_l, b_j, A_l, B_j > 0$ with $0 < \Delta$ and every $k \in \mathbb{N}$,
$\int_0^\infty h^{(p,q)}(r) r^k \, dr = \rho^{(p,q)}(k)$. -/
theorem integral_foxWrightHDensity_pow {p q : ℕ} {a A : Fin p → ℝ} {b B : Fin q → ℝ}
    (hb : ∀ j, 0 < b j) (hA : ∀ l, 0 < A l) (hB : ∀ j, 0 < B j)
    (hΔ : 0 < foxWrightDelta A B) (k : ℕ) :
    (∫ r : ℝ in Set.Ioi 0, (foxWrightHDensity a A b B r : ℂ) * (r : ℂ) ^ k) =
      foxWrightParamRho (fun l ↦ (a l : ℂ)) A (fun j ↦ (b j : ℂ)) B k := by
  have h := mellin_foxWrightHKernel_eq (a := a) hb hA hB hΔ (Nat.cast_nonneg k)
  simp only [Complex.cpow_natCast, Complex.ofReal_natCast] at h
  rw [h, foxWrightParamRho_eq, foxWrightContParamRho_eq]; simp

/-- **Unconditional Continuous Mellin Moment Identity**: for all positive
parameters $b_j, A_l, B_j > 0$ with $0 < \Delta$ and every $E \ge 0$,
$\int_0^\infty h^{(p,q)}(r) r^E \, dr = \tilde{\rho}^{(p,q)}(E)$. -/
theorem integral_foxWrightHDensity_cpow {p q : ℕ} {a A : Fin p → ℝ} {b B : Fin q → ℝ}
    (hb : ∀ j, 0 < b j) (hA : ∀ l, 0 < A l) (hB : ∀ j, 0 < B j)
    (hΔ : 0 < foxWrightDelta A B) {E : ℝ} (hE : 0 ≤ E) :
    (∫ r : ℝ in Set.Ioi 0, (foxWrightHDensity a A b B r : ℂ) * (r : ℂ) ^ (E : ℂ)) =
      foxWrightContParamRho (fun l ↦ (a l : ℂ)) A (fun j ↦ (b j : ℂ)) B E :=
  mellin_foxWrightHKernel_eq hb hA hB hΔ hE

/-- **Unconditional Discrete Resolution of Unity**: for all positive
parameters $a_l, b_j, A_l, B_j > 0$ with $0 < \Delta$, integrating Fock matrix elements of
$|z(r,\theta)\rangle \langle z(r,\theta)|$ against $\frac{1}{2\pi} W(r)$ with the explicit Fox
$H$-function weight `foxWrightDiscreteWeight a A b B r` yields $\delta_{mn}$ without auxiliary
moment hypotheses. -/
theorem resolution_of_unity_fock_foxH {p q : ℕ} {a A : Fin p → ℝ} {b B : Fin q → ℝ}
    (ha : ∀ l, 0 < a l) (hb : ∀ j, 0 < b j) (hA : ∀ l, 0 < A l) (hB : ∀ j, 0 < B j)
    (hΔ : 0 < foxWrightDelta A B) (m n : ℕ) :
    (∫ r : ℝ in Set.Ioi 0,
      ∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi),
        inner ℂ (fockState m)
          (foxWrightCoherentState (fun l ↦ (a l : ℂ)) A (fun j ↦ (b j : ℂ)) B
            (polarComplex r θ)) *
        inner ℂ
          (foxWrightCoherentState (fun l ↦ (a l : ℂ)) A (fun j ↦ (b j : ℂ)) B
            (polarComplex r θ))
          (fockState n) *
        ((1 / (2 * Real.pi : ℂ)) * (foxWrightDiscreteWeight a A b B r : ℂ))) =
      if m = n then 1 else 0 := by
  have hcongr : ∀ r ∈ Set.Ioi (0 : ℝ),
      (∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi),
        inner ℂ (fockState m)
          (foxWrightCoherentState (toCVec a) A (toCVec b) B (polarComplex r θ)) *
        inner ℂ
          (foxWrightCoherentState (toCVec a) A (toCVec b) B (polarComplex r θ))
          (fockState n) *
        ((1 / (2 * Real.pi : ℂ)) * (foxWrightDiscreteWeight a A b B r : ℂ))) =
      ∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi),
        inner ℂ (fockState m)
          (foxWrightCoherentState (toCVec a) A (toCVec b) B (polarComplex r θ)) *
        inner ℂ
          (foxWrightCoherentState (toCVec a) A (toCVec b) B (polarComplex r θ))
          (fockState n) *
        ((1 / (2 * Real.pi : ℂ)) *
          (foxWrightNormFactor (toCVec a) A (toCVec b) B (r : ℂ) *
            (foxWrightHDensity a A b B r : ℂ))) := fun r hr ↦ by
    rw [ofReal_foxWrightDiscreteWeight_eq_normFactor_mul_density ha hb hA hB hΔ hr.le]
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr]
  exact resolution_of_unity_fock ha hb hA hB hΔ (foxWrightHDensity a A b B)
    (integral_foxWrightHDensity_pow hb hA hB hΔ) m n

/-- **Continuous Resolution of Unity on `foxWrightContWeight` (`main.tex` lines 273–279)**:
when $a_l, b_j, A_l, B_j > 0$, $0 < \Delta$, and `foxWrightHKernel a A b B` is non-negative on
$(0, \infty)$, integrating continuous-spectrum coherent states against `foxWrightContWeight`
recovers the $L^2((0, \infty))$ inner product $\langle \phi | \psi \rangle$. -/
theorem resolution_of_unity_cont_foxH {p q : ℕ} {a A : Fin p → ℝ} {b B : Fin q → ℝ}
    (ha : ∀ l, 0 < a l) (hb : ∀ j, 0 < b j) (hA : ∀ l, 0 < A l) (hB : ∀ j, 0 < B j)
    (hΔ : 0 < foxWrightDelta A B)
    (hpos : ∀ r : ℝ, 0 < r → 0 ≤ foxWrightHKernel a A b B r)
    (phi psi : ContFockSpace) :
    (∫ r : ℝ in Set.Ioi (0 : ℝ),
      (∫ θ : ℝ,
        inner ℂ phi (foxWrightContLogState (fun l ↦ (a l : ℂ)) A (fun j ↦ (b j : ℂ)) B r θ) *
        inner ℂ (foxWrightContLogState (fun l ↦ (a l : ℂ)) A (fun j ↦ (b j : ℂ)) B r θ) psi *
        (1 / (2 * Real.pi : ℂ))) *
      (foxWrightContWeight a A b B r : ℂ)) =
      inner ℂ phi psi := by
  have hd_nonneg : ∀ r : ℝ, 0 < r → 0 ≤ foxWrightHDensity a A b B r := fun r hr ↦ by
    rw [foxWrightHDensity_apply]
    exact mul_nonneg (div_nonneg (prod_gamma_real_pos ha).le (prod_gamma_real_pos hb).le)
      (hpos r hr)
  have hcongr : ∀ r ∈ Set.Ioi (0 : ℝ),
      (∫ θ : ℝ,
        inner ℂ phi (foxWrightContLogState (toCVec a) A (toCVec b) B r θ) *
        inner ℂ (foxWrightContLogState (toCVec a) A (toCVec b) B r θ) psi *
        (1 / (2 * Real.pi : ℂ))) *
      (foxWrightContWeight a A b B r : ℂ) =
      (∫ θ : ℝ,
        inner ℂ phi (foxWrightContLogState (toCVec a) A (toCVec b) B r θ) *
        inner ℂ (foxWrightContLogState (toCVec a) A (toCVec b) B r θ) psi *
        (1 / (2 * Real.pi : ℂ))) *
      (fwGenNuFun (toCVec a) A (toCVec b) B (r : ℂ) * (foxWrightHDensity a A b B r : ℂ)) :=
    fun r hr ↦ by rw [ofReal_foxWrightContWeight_eq_fwGenNuFun_mul_density ha hb hA hB hΔ hr]
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr]
  exact resolution_of_unity_cont ha hb hA hB hΔ (foxWrightHDensity a A b B)
    (aestronglyMeasurable_foxWrightHDensity hA hB hΔ) hd_nonneg
    (fun E hE ↦ integral_foxWrightHDensity_cpow hb hA hB hΔ hE.le) phi psi

/-! ### 3. Unconditional Positive Balanced Family ($a = b, A = B$) -/

/-- For balanced parameters $p = q$, $a = b > 0$, $A = B > 0$, the all-lower-numerator Fox
$H$-function kernel $H_{p, p+1}^{p+1, 0}(r)$ reduces identically to $e^{-r} > 0$ on $(0, \infty)$
because the upper and lower Gamma factors cancel on the vertical contour. -/
theorem foxWrightHKernel_eq_exp_neg_of_eq {p : ℕ} {a A : Fin p → ℝ}
    (hA : ∀ l, 0 < A l) {r : ℝ} (hr : 0 < r) :
    foxWrightHKernel a A a A r = Real.exp (-r) := by
  set c : ℝ := foxWrightKernelAbscissa a A
  have hc_pos : 0 < c := by
    linarith [foxWrightPoleBound_nonneg a A, foxWrightPoleBound_lt_abscissa a A]
  have hkern_eq : ∀ t : ℝ,
      Hypergeometric.foxHKernel (p + 1) 0
        (fun l ↦ ((a l - A l : ℝ) : ℂ)) A
        (Fin.cons 0 (fun j ↦ ((a j - A j : ℝ) : ℂ))) (Fin.cons 1 A)
        ((c : ℂ) + (t : ℂ) * Complex.I) =
      Complex.Gamma ((c : ℂ) + (t : ℂ) * Complex.I) := fun t ↦ by
    set s : ℂ := (c : ℂ) + (t : ℂ) * Complex.I
    rw [Hypergeometric.foxHKernel_def]
    have h1 : (Finset.univ.filter fun j : Fin (p + 1) ↦ j.1 < p + 1) = Finset.univ := by
      ext j; simp; omega
    have h2 : (Finset.univ.filter fun j : Fin p ↦ j.1 < 0) = ∅ := by ext i; simp
    have h3 : (Finset.univ.filter fun j : Fin (p + 1) ↦ p + 1 ≤ j.1) = ∅ := by
      ext j; simp; omega
    have h4 : (Finset.univ.filter fun j : Fin p ↦ 0 ≤ j.1) = Finset.univ := by ext i; simp
    rw [h1, h2, h3, h4, Finset.prod_empty, Finset.prod_empty, mul_one, one_mul,
      Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, ofReal_one, one_mul, zero_add]
    have hprod_ne : (∏ l : Fin p, Complex.Gamma (((a l - A l : ℝ) : ℂ) + (A l : ℂ) * s)) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun l _ ↦ Complex.Gamma_ne_zero_of_re_pos ?_
      have hpole : 1 - a l / A l < c := by
        have hle : 1 - a l / A l ≤ foxWrightPoleBound a A := by
          rw [foxWrightPoleBound_def, Finset.le_fold_max]
          exact Or.inr ⟨l, Finset.mem_univ l, le_rfl⟩
        exact hle.trans_lt (foxWrightPoleBound_lt_abscissa a A)
      have hmul : A l - a l < A l * c := by
        have h1 := mul_lt_mul_of_pos_left (sub_lt_iff_lt_add'.mp hpole) (hA l)
        have hdiv : A l * (a l / A l) = a l := mul_div_cancel₀ _ (hA l).ne'
        linarith
      have hs_re : (((a l - A l : ℝ) : ℂ) + (A l : ℂ) * s).re = a l - A l + A l * c := by
        simp [s]
      linarith
    exact mul_div_cancel_right₀ _ hprod_ne
  rw [foxWrightHKernel_apply, Hypergeometric.foxHReal_eq_mellinInv]
  have hmellin : mellinInv c
      (Hypergeometric.foxHKernel (p + 1) 0
        (fun l ↦ ((a l - A l : ℝ) : ℂ)) A
        (Fin.cons 0 (fun j ↦ ((a j - A j : ℝ) : ℂ))) (Fin.cons 1 A)) r =
      mellinInv c Complex.Gamma r := by
    rw [mellinInv, mellinInv]; congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
    dsimp only; rw [hkern_eq t]
  rw [hmellin, Complex.mellinInv_Gamma hc_pos hr, Complex.ofReal_re]

/-- Strict positivity of both `foxWrightDiscreteWeight` and `foxWrightContWeight` on `(0, ∞)` for
every balanced family $a = b > 0, A = B > 0$. -/
theorem foxWrightWeights_pos_of_balanced {p : ℕ} {a A : Fin p → ℝ}
    (ha : ∀ l, 0 < a l) (hA : ∀ l, 0 < A l) {r : ℝ} (hr : 0 < r) :
    0 < foxWrightDiscreteWeight a A a A r ∧ 0 < foxWrightContWeight a A a A r := by
  have hΔ : 0 < foxWrightDelta A A := by rw [foxWrightDelta_def]; norm_num
  have hker : foxWrightHKernel a A a A r = Real.exp (-r) :=
    foxWrightHKernel_eq_exp_neg_of_eq hA hr
  obtain ⟨_, hfw_pos⟩ := foxWright_ofReal_eq_re ha ha hA hA hΔ hr.le
  obtain ⟨N, hN_pos, hV⟩ := fwGenNuFun_real_pos ha ha hA hA hΔ hr
  constructor
  · rw [foxWrightDiscreteWeight_apply, hker]; exact mul_pos hfw_pos (Real.exp_pos _)
  · rw [foxWrightContWeight_apply, hker, hV, Complex.ofReal_re,
      div_self (prod_gamma_real_pos ha).ne', one_mul]
    exact mul_pos hN_pos (Real.exp_pos _)

/-- **Unconditional Continuous Resolution of Unity for Balanced Families ($a = b, A = B$)**:
holds for any $p \in \mathbb{N}$ (including $p = 0$ Glauber states and $p \ge 1$ non-trivial
balanced Fox–Wright states) with strictly positive weight and zero extra hypotheses. -/
theorem resolution_of_unity_cont_foxH_balanced {p : ℕ} {a A : Fin p → ℝ}
    (ha : ∀ l, 0 < a l) (hA : ∀ l, 0 < A l) (phi psi : ContFockSpace) :
    (∫ r : ℝ in Set.Ioi (0 : ℝ),
      (∫ θ : ℝ,
        inner ℂ phi (foxWrightContLogState (fun l ↦ (a l : ℂ)) A (fun j ↦ (a j : ℂ)) A r θ) *
        inner ℂ (foxWrightContLogState (fun l ↦ (a l : ℂ)) A (fun j ↦ (a j : ℂ)) A r θ) psi *
        (1 / (2 * Real.pi : ℂ))) *
      (foxWrightContWeight a A a A r : ℂ)) =
      inner ℂ phi psi :=
  resolution_of_unity_cont_foxH ha ha hA hA (by rw [foxWrightDelta_def]; norm_num)
    (fun r hr ↦ by rw [foxWrightHKernel_eq_exp_neg_of_eq hA hr]; exact (Real.exp_pos _).le)
    phi psi

/-! ### 4. Remarks 1 & 2 Weight Reductions -/

/-- **Remark 1 (`\label{rm1}`, `main.tex` lines 288–291)**: when $A_l = 1$ and $B_j = 1$, the
discrete radial weight $W(r)$ reduces to
$\frac{\prod_l \Gamma(a_l)}{\prod_j \Gamma(b_j)} {}_pF_q(a; b; r)
G_{p, q+1}^{q+1, 0}(r \mid a - 1; 0, b - 1)$. -/
theorem foxWrightDiscreteWeight_eq_hypergeometric_meijerG {p q : ℕ}
    {a : Fin p → ℝ} {b : Fin q → ℝ}
    (ha : ∀ l, 0 < a l) (hb : ∀ j, 0 < b j)
    (hΔ : 0 < foxWrightDelta (fun _ : Fin p ↦ (1 : ℝ)) (fun _ : Fin q ↦ (1 : ℝ)))
    {r : ℝ} (hr : 0 < r) :
    (foxWrightDiscreteWeight a (fun _ ↦ 1) b (fun _ ↦ 1) r : ℂ) =
      ((∏ l : Fin p, Complex.Gamma (a l)) / (∏ j : Fin q, Complex.Gamma (b j))) *
        Hypergeometric.generalized (fun l ↦ (a l : ℂ)) (fun j ↦ (b j : ℂ)) (r : ℂ) *
        (Real.meijerG (q + 1) 0 (fun l ↦ a l - 1) (Fin.cons 0 fun j ↦ b j - 1) r : ℂ) := by
  have h1p : ∀ l : Fin p, (0 : ℝ) < 1 := fun _ ↦ one_pos
  have h1q : ∀ j : Fin q, (0 : ℝ) < 1 := fun _ ↦ one_pos
  obtain ⟨hfw_eq, _⟩ := foxWright_ofReal_eq_re ha hb h1p h1q hΔ hr.le
  have ha_np : ∀ (l : Fin p) (m : ℕ), (a l : ℂ) ≠ -(m : ℂ) := fun l m hm ↦ by
    have hre := congrArg Complex.re hm; simp at hre; linarith [ha l, Nat.cast_nonneg (α := ℝ) m]
  have hb_np : ∀ (j : Fin q) (m : ℕ), (b j : ℂ) ≠ -(m : ℂ) := fun j m hm ↦ by
    have hre := congrArg Complex.re hm; simp at hre; linarith [hb j, Nat.cast_nonneg (α := ℝ) m]
  let a₀ : Fin p → ℝ := fun l ↦ a l - 1
  let b₀ : Fin (q + 1) → ℝ := Fin.cons 0 fun j ↦ b j - 1
  have hsep : Real.MeijerGSeparated (q + 1) 0 a₀ b₀ :=
    Real.meijerGSeparated_iff.mpr
      ⟨le_rfl, Nat.zero_le p, fun _ _ hj _ ↦ (Nat.not_lt_zero _ hj).elim⟩
  let σ_lo : ℝ := foxWrightPoleBound b (fun _ ↦ 1)
  let σ_hi : ℝ := max (Real.meijerGAbscissa (q + 1) 0 a₀ b₀)
    (foxWrightKernelAbscissa b (fun _ ↦ 1)) + 1
  have hvalid := Real.meijerGValidAbscissa_iff.mp (Real.meijerGValidAbscissa_meijerGAbscissa hsep)
  have hσ_gt : σ_lo < Real.meijerGAbscissa (q + 1) 0 a₀ b₀ := by
    dsimp only [σ_lo]
    rw [foxWrightPoleBound_def, Finset.fold_max_lt]
    refine ⟨by simpa [b₀] using hvalid.2.2.1 0 (Nat.zero_lt_succ q), fun j _ ↦ ?_⟩
    simpa [b₀, div_one, neg_sub] using hvalid.2.2.1 (Fin.succ j) (Nat.succ_lt_succ j.2)
  have hc_gt : σ_lo < foxWrightKernelAbscissa b (fun _ ↦ 1) :=
    foxWrightPoleBound_lt_abscissa b (fun _ ↦ 1)
  have hcons1 : (Fin.cons (1 : ℝ) (fun _ : Fin q ↦ (1 : ℝ)) : Fin (q + 1) → ℝ) = fun _ ↦ 1 := by
    ext j; refine Fin.cases rfl (fun _ ↦ rfl) j
  have hstrip : Hypergeometric.IsFoxHNumOpenStrip (q + 1) 0
      (fun l ↦ (a₀ l : ℂ)) (fun _ ↦ 1) (fun j ↦ (b₀ j : ℂ)) (fun _ ↦ 1) σ_lo σ_hi := by
    have hΩ : 0 < Hypergeometric.foxHConvergenceCoeff (q + 1) 0
        (fun _ : Fin p ↦ (1 : ℝ)) (fun _ : Fin (q + 1) ↦ (1 : ℝ)) := by
      simpa only [← hcons1, upperEmpty_convergenceCoeff_eq_delta] using hΔ
    have hlo_hi : σ_lo < σ_hi := by
      have h1 := le_max_right (Real.meijerGAbscissa (q + 1) 0 a₀ b₀)
        (foxWrightKernelAbscissa b (fun _ ↦ 1))
      dsimp only [σ_hi]; linarith
    refine (Hypergeometric.isFoxHNumOpenStrip_iff (q + 1) 0 _ _ _ _ σ_lo σ_hi).mpr
      ⟨hlo_hi, le_rfl, Nat.zero_le p, h1p, fun _ ↦ one_pos, hΩ, fun s hs _ j _ k hk ↦ ?_,
        fun _ _ _ _ hl ↦ (Nat.not_lt_zero _ hl).elim⟩
    have hre : b₀ j + 1 * s.re = -(k : ℝ) := by simpa using congrArg Complex.re hk
    have hjb : 0 ≤ b₀ j + 1 * σ_lo := by
      have hb0_c : (fun i : Fin (q + 1) ↦ (b₀ i : ℂ)) =
          Fin.cons 0 (fun j ↦ ((b j - 1 : ℝ) : ℂ)) := by
        ext i; refine Fin.cases (by simp [b₀]) (fun _ ↦ by simp [b₀]) i
      have hpb := upperEmpty_poleBound_nonneg (b := b) h1q j
      rw [← hb0_c, hcons1] at hpb
      dsimp only [σ_lo]; simpa using hpb
    nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have hmeijer : (Real.meijerG (q + 1) 0 a₀ b₀ r : ℂ) =
      Hypergeometric.foxHReal (q + 1) 0
        (fun l ↦ ((a l - 1 : ℝ) : ℂ)) (fun _ ↦ 1)
        (Fin.cons 0 (fun j ↦ ((b j - 1 : ℝ) : ℂ))) (fun _ ↦ 1)
        (foxWrightKernelAbscissa b (fun _ ↦ 1)) r := by
    have hσ_lt : Real.meijerGAbscissa (q + 1) 0 a₀ b₀ < σ_hi := by
      have h0 := le_max_left (Real.meijerGAbscissa (q + 1) 0 a₀ b₀)
        (foxWrightKernelAbscissa b (fun _ ↦ 1))
      dsimp only [σ_hi]; linarith
    have hc_lt : foxWrightKernelAbscissa b (fun _ ↦ 1) < σ_hi := by
      have h0 := le_max_right (Real.meijerGAbscissa (q + 1) 0 a₀ b₀)
        (foxWrightKernelAbscissa b (fun _ ↦ 1))
      dsimp only [σ_hi]; linarith
    have h1 := Hypergeometric.ofReal_meijerG_eq_foxHReal hsep hstrip
      ⟨hσ_gt, hσ_lt⟩ ⟨hc_gt, hc_lt⟩ hr
    have hb_c : (fun j : Fin (q + 1) ↦ (b₀ j : ℂ)) =
        Fin.cons 0 (fun j ↦ ((b j - 1 : ℝ) : ℂ)) := by
      ext j; refine Fin.cases (by simp [b₀]) (fun _ ↦ by simp [b₀]) j
    rwa [hb_c] at h1
  rw [foxWrightDiscreteWeight_apply, ofReal_mul, ← hfw_eq, ofReal_foxWrightHKernel _ _ _ _ hr,
    foxWright_eq_hypergeometric_of_one ha_np hb_np (r : ℂ), hcons1, ← hmeijer, mul_assoc]

/-- **Remark 2 (`main.tex` lines 300–302)**: when $p = q = 1$ and $a_1 = A_1 = 1$, the discrete
radial weight $W(r)$ reduces to
$E_{B_1, b_1}(r) H_{1, 2}^{2, 0}[r \mid (0, 1); (0, 1), (b_1 - B_1, B_1)]$. -/
theorem foxWrightDiscreteWeight_one_one_eq_mittagLeffler_foxH
    {b B : Fin 1 → ℝ} (hb : ∀ j, 0 < b j) (hB : ∀ j, 0 < B j) {r : ℝ} (hr : 0 < r) :
    (foxWrightDiscreteWeight ![(1 : ℝ)] ![(1 : ℝ)] b B r : ℂ) =
      Complex.mittagLeffler (B 0 : ℂ) (b 0 : ℂ) (r : ℂ) *
        Hypergeometric.foxHReal 2 0 ![(0 : ℂ)] ![(1 : ℝ)]
          ![(0 : ℂ), ((b 0 - B 0 : ℝ) : ℂ)] ![(1 : ℝ), B 0]
          (foxWrightKernelAbscissa b B) r := by
  have ha1 : ∀ l : Fin 1, 0 < ![(1 : ℝ)] l := fun l ↦ by fin_cases l; norm_num
  have hΔ : 0 < foxWrightDelta ![(1 : ℝ)] B := by
    rw [foxWrightDelta_def]; simp only [Fin.sum_univ_one, Matrix.cons_val_zero]; linarith [hB 0]
  obtain ⟨hfw_eq, _⟩ := foxWright_ofReal_eq_re ha1 hb ha1 hB hΔ hr.le
  have hvec1 : toCVec ![(1 : ℝ)] = fun _ : Fin 1 ↦ (1 : ℂ) := by
    ext l; fin_cases l; simp [toCVec]
  have hslope1 : (![(1 : ℝ)] : Fin 1 → ℝ) = fun _ : Fin 1 ↦ 1 := by ext l; fin_cases l; rfl
  have ha_sub : (fun l : Fin 1 ↦ ((![(1 : ℝ)] l - ![(1 : ℝ)] l : ℝ) : ℂ)) = ![(0 : ℂ)] := by
    ext l; fin_cases l; simp
  have hb_cons : (Fin.cons 0 (fun j : Fin 1 ↦ ((b j - B j : ℝ) : ℂ)) : Fin 2 → ℂ) =
      ![(0 : ℂ), ((b 0 - B 0 : ℝ) : ℂ)] := by ext j; fin_cases j <;> simp
  have hB_cons : (Fin.cons 1 B : Fin 2 → ℝ) = ![(1 : ℝ), B 0] := by
    ext j; fin_cases j <;> simp
  rw [foxWrightDiscreteWeight_apply, ofReal_mul, ← hfw_eq, ofReal_foxWrightHKernel _ _ _ _ hr,
    ha_sub, hb_cons, hB_cons]
  congr 1; change foxWright (toCVec ![(1 : ℝ)]) ![(1 : ℝ)] (toCVec b) B (r : ℂ) = _
  rw [hvec1, hslope1, foxWright_one_one_eq_mittagLeffler]
end Papers.arxiv_2602_23764
