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

public import Papers.arxiv_2602_23764.CoherentStates
public import Mathlib.MeasureTheory.Function.L2Space

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Basic

/-!
# Continuous-Spectrum Fox–Wright Coherent States

Formalization of the continuous-spectrum Fox–Wright coherent states, the FW-generalized
multi-parameter $\nu$-function $\mathcal{V}^{(p,q)}(\zeta)$, Stirling integrability on $(0,
\infty)$,
overlap formula, and unit normalization from Section 2 of Bera, Das, and Banerjee
(`arXiv:2602.23764v1`, lines 244–264), under standard Lean axioms.

## Source correspondence
- `main.tex`: Section 2 (`\label{eq:a6i}`,
  lines 244–264).

## Formalization Notes
None.
-/

public section

open Complex Real Filter Set Topology MeasureTheory
open scoped BigOperators Nat ComplexOrder

namespace Papers.arxiv_2602_23764

/-- Restriction of Lebesgue measure to $(0, \infty)$. -/
noncomputable abbrev contMeasure : Measure ℝ :=
  MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))

private abbrev toComplexVec {n : ℕ} (v : Fin n → ℝ) : Fin n → ℂ := fun i ↦ (v i : ℂ)
private lemma complex_sq_sqrt (z : ℂ) : (Complex.sqrt z) ^ 2 = z := by
  rcases eq_or_ne z 0 with rfl | hz <;> [simp; rw [Complex.sqrt, sq, ← Complex.cpow_add _ _ hz]]
  norm_num
private lemma complex_sqrt_ofReal_nonneg {x : ℝ} (hx : 0 ≤ x) :
    Complex.sqrt (x : ℂ) = (Real.sqrt x : ℂ) := by
  rw [Complex.sqrt_of_nonneg (by simpa using hx), Complex.ofReal_re]
private lemma gamma_ofReal_ne_zero {x : ℝ} (hx : 0 < x) : Complex.Gamma (x : ℂ) ≠ 0 := by
  rw [Complex.Gamma_ofReal]; exact Complex.ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos hx).ne'
private lemma prod_gamma_pos {n : ℕ} {x : Fin n → ℝ} (hx : ∀ i, 0 < x i) :
    0 < ∏ i : Fin n, Real.Gamma (x i) := Finset.prod_pos fun i _ ↦ Real.Gamma_pos_of_pos (hx i)
private lemma prod_gamma_ne_zero {n : ℕ} {z : Fin n → ℂ} (hz : ∀ i, Complex.Gamma (z i) ≠ 0) :
    (∏ i : Fin n, Complex.Gamma (z i)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ hz i
private lemma norm_cpow_ofReal_of_ne_zero {z : ℂ} (hz : z ≠ 0) (E : ℝ) :
    ‖z ^ (E : ℂ)‖ = ‖z‖ ^ E := by
  rw [Complex.cpow_def_of_ne_zero hz, Complex.norm_exp, mul_re, Complex.log_re, ofReal_re,
    ofReal_im, mul_zero, sub_zero, Real.rpow_def_of_pos (norm_pos_iff.mpr hz)]
private lemma continuous_cpow_ofReal_of_ne_zero {z : ℂ} (hz : z ≠ 0) :
    Continuous (fun E : ℝ ↦ z ^ (E : ℂ)) := by
  simp_rw [Complex.cpow_def_of_ne_zero hz]
  exact Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)

/-! ### Continuous Normalization, Parameter Function, and FW-Generalized $\nu$-Function -/

/-- Continuous-spectrum normalization $\tilde{\mathcal{N}}^{(p,q)}(\zeta)$. -/
noncomputable def foxWrightContNormFactor {p q : ℕ} (a : Fin p → ℂ) (A : Fin p → ℝ)
    (b : Fin q → ℂ) (B : Fin q → ℝ) (ζ : ℂ) : ℂ :=
  ((∏ r : Fin q, Complex.Gamma (b r)) / (∏ l : Fin p, Complex.Gamma (a l))) *
    ∫ E : ℝ in Set.Ioi (0 : ℝ), ((∏ l : Fin p, Complex.Gamma (a l + (E : ℂ) * (A l : ℂ))) /
      (∏ r : Fin q, Complex.Gamma (b r + (E : ℂ) * (B r : ℂ)))) *
      (ζ ^ (E : ℂ) / Complex.Gamma ((E : ℂ) + 1))
/-- Unfolding formula for `foxWrightContNormFactor`. -/
theorem foxWrightContNormFactor_def {p q : ℕ} (a : Fin p → ℂ) (A : Fin p → ℝ)
    (b : Fin q → ℂ) (B : Fin q → ℝ) (ζ : ℂ) :
    foxWrightContNormFactor a A b B ζ =
      ((∏ r : Fin q, Complex.Gamma (b r)) / (∏ l : Fin p, Complex.Gamma (a l))) *
        ∫ E : ℝ in Set.Ioi (0 : ℝ), ((∏ l : Fin p, Complex.Gamma (a l + (E : ℂ) * (A l : ℂ))) /
          (∏ r : Fin q, Complex.Gamma (b r + (E : ℂ) * (B r : ℂ)))) *
          (ζ ^ (E : ℂ) / Complex.Gamma ((E : ℂ) + 1)) := by rfl
/-- Continuous-spectrum parameter function $\tilde{\rho}^{(p,q)}(E)$ (`main.tex` line 250). -/
noncomputable def foxWrightContParamRho {p q : ℕ} (a : Fin p → ℂ) (A : Fin p → ℝ)
    (b : Fin q → ℂ) (B : Fin q → ℝ) (E : ℝ) : ℂ :=
  Complex.Gamma ((E : ℂ) + 1) *
    ((∏ l : Fin p, Complex.Gamma (a l)) / (∏ r : Fin q, Complex.Gamma (b r))) *
    ((∏ r : Fin q, Complex.Gamma (b r + (E : ℂ) * (B r : ℂ))) /
      (∏ l : Fin p, Complex.Gamma (a l + (E : ℂ) * (A l : ℂ))))
/-- Unfolding formula for `foxWrightContParamRho`. -/
theorem foxWrightContParamRho_def {p q : ℕ} (a : Fin p → ℂ) (A : Fin p → ℝ)
    (b : Fin q → ℂ) (B : Fin q → ℝ) (E : ℝ) :
    foxWrightContParamRho a A b B E = Complex.Gamma ((E : ℂ) + 1) *
      ((∏ l : Fin p, Complex.Gamma (a l)) / (∏ r : Fin q, Complex.Gamma (b r))) *
      ((∏ r : Fin q, Complex.Gamma (b r + (E : ℂ) * (B r : ℂ))) /
        (∏ l : Fin p, Complex.Gamma (a l + (E : ℂ) * (A l : ℂ)))) := by rfl
/-- FW-generalized $\nu$-function $\mathcal{V}^{(p,q)}(\zeta)$. -/
noncomputable def fwGenNuFun {p q : ℕ} (a : Fin p → ℂ) (A : Fin p → ℝ)
    (b : Fin q → ℂ) (B : Fin q → ℝ) (ζ : ℂ) : ℂ :=
  ∫ E : ℝ in Set.Ioi (0 : ℝ),
    ((∏ l : Fin p, Complex.Gamma (a l + (E : ℂ) * (A l : ℂ)) / Complex.Gamma (a l)) /
      (∏ r : Fin q, Complex.Gamma (b r + (E : ℂ) * (B r : ℂ)) / Complex.Gamma (b r))) *
      (ζ ^ (E : ℂ) / Complex.Gamma ((E : ℂ) + 1))
/-- Unfolding formula for `fwGenNuFun`. -/
theorem fwGenNuFun_def {p q : ℕ} (a : Fin p → ℂ) (A : Fin p → ℝ)
    (b : Fin q → ℂ) (B : Fin q → ℝ) (ζ : ℂ) :
    fwGenNuFun a A b B ζ = ∫ E : ℝ in Set.Ioi (0 : ℝ),
      ((∏ l : Fin p, Complex.Gamma (a l + (E : ℂ) * (A l : ℂ)) / Complex.Gamma (a l)) /
        (∏ r : Fin q, Complex.Gamma (b r + (E : ℂ) * (B r : ℂ)) / Complex.Gamma (b r))) *
        (ζ ^ (E : ℂ) / Complex.Gamma ((E : ℂ) + 1)) := by rfl
/-- Equality $\tilde{\mathcal{N}}^{(p,q)}(\zeta) = \mathcal{V}^{(p,q)}(\zeta)$ (`main.tex` 256). -/
theorem foxWrightContNormFactor_eq_fwGenNuFun {p q : ℕ} {a : Fin p → ℂ} {A : Fin p → ℝ}
    {b : Fin q → ℂ} {B : Fin q → ℝ}
    (ha : ∀ l : Fin p, Complex.Gamma (a l) ≠ 0)
    (hb : ∀ r : Fin q, Complex.Gamma (b r) ≠ 0) (ζ : ℂ) :
    foxWrightContNormFactor a A b B ζ = fwGenNuFun a A b B ζ := by
  rw [foxWrightContNormFactor, fwGenNuFun, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun E _ ↦ ?_
  have ha0 := prod_gamma_ne_zero ha; have hb0 := prod_gamma_ne_zero hb
  simp only [Finset.prod_div_distrib]; field_simp [ha0, hb0]
/-- Reduction of $\mathcal{V}^{(p,q)}(\zeta)$ when $A_l = B_r = 1$. -/
theorem fwGenNuFun_of_one {p q : ℕ} (a : Fin p → ℂ) (b : Fin q → ℂ) (ζ : ℂ) :
    fwGenNuFun a (fun _ ↦ 1) b (fun _ ↦ 1) ζ = ∫ E : ℝ in Set.Ioi (0 : ℝ),
      ((∏ l : Fin p, Complex.Gamma (a l + (E : ℂ)) / Complex.Gamma (a l)) /
        (∏ r : Fin q, Complex.Gamma (b r + (E : ℂ)) / Complex.Gamma (b r))) *
        (ζ ^ (E : ℂ) / Complex.Gamma ((E : ℂ) + 1)) := by
  simp only [fwGenNuFun_def, ofReal_one, mul_one]
/-- Real parameter function $\tilde{\rho}^{(p,q)}(E)$ for positive real parameters. -/
noncomputable def fwContRealRho {p q : ℕ} (a : Fin p → ℝ) (A : Fin p → ℝ)
    (b : Fin q → ℝ) (B : Fin q → ℝ) (E : ℝ) : ℝ :=
  Real.Gamma (E + 1) * ((∏ l : Fin p, Real.Gamma (a l)) / (∏ r : Fin q, Real.Gamma (b r))) *
    ((∏ r : Fin q, Real.Gamma (b r + E * B r)) / (∏ l : Fin p, Real.Gamma (a l + E * A l)))
/-- Unfolding formula for `fwContRealRho`. -/
theorem fwContRealRho_def {p q : ℕ} (a : Fin p → ℝ) (A : Fin p → ℝ)
    (b : Fin q → ℝ) (B : Fin q → ℝ) (E : ℝ) :
    fwContRealRho a A b B E = Real.Gamma (E + 1) * ((∏ l : Fin p, Real.Gamma (a l)) /
      (∏ r : Fin q, Real.Gamma (b r))) * ((∏ r : Fin q, Real.Gamma (b r + E * B r)) /
        (∏ l : Fin p, Real.Gamma (a l + E * A l))) := by rfl
/-- Strict positivity of `fwContRealRho` for positive parameters and $E > 0$. -/
theorem fwContRealRho_pos {p q : ℕ} {a : Fin p → ℝ} {A : Fin p → ℝ}
    {b : Fin q → ℝ} {B : Fin q → ℝ}
    (ha : ∀ l, 0 < a l) (hb : ∀ r, 0 < b r) (hA : ∀ l, 0 < A l) (hB : ∀ r, 0 < B r)
    {E : ℝ} (hE : 0 < E) : 0 < fwContRealRho a A b B E := by
  have := Real.Gamma_pos_of_pos (by linarith : 0 < E + 1); have := prod_gamma_pos ha
  have := prod_gamma_pos hb; have := prod_gamma_pos fun r ↦ add_pos (hb r) (mul_pos hE (hB r))
  have := prod_gamma_pos fun l ↦ add_pos (ha l)
    (mul_pos hE (hA l)); dsimp [fwContRealRho]; positivity
/-- Coercion of `foxWrightContParamRho` on positive real parameters to `fwContRealRho`. -/
theorem foxWrightContParamRho_ofReal {p q : ℕ} (a : Fin p → ℝ) (A : Fin p → ℝ)
    (b : Fin q → ℝ) (B : Fin q → ℝ) (E : ℝ) :
    foxWrightContParamRho (fun l ↦ (a l : ℂ)) A (fun r ↦ (b r : ℂ)) B E =
      (fwContRealRho a A b B E : ℂ) := by
  dsimp [foxWrightContParamRho, fwContRealRho]
  simp only [← Complex.Gamma_ofReal, ofReal_mul, ofReal_div, ofReal_prod, ofReal_add, ofReal_one]
/-- Principal square root of `foxWrightContParamRho` on positive real parameters. -/
theorem sqrt_foxWrightContParamRho_ofReal {p q : ℕ} {a : Fin p → ℝ} {A : Fin p → ℝ}
    {b : Fin q → ℝ} {B : Fin q → ℝ}
    (ha : ∀ l, 0 < a l) (hb : ∀ r, 0 < b r) (hA : ∀ l, 0 < A l) (hB : ∀ r, 0 < B r)
    {E : ℝ} (hE : 0 < E) :
    Complex.sqrt (foxWrightContParamRho (fun l ↦ (a l : ℂ)) A (fun r ↦ (b r : ℂ)) B E) =
      (Real.sqrt (fwContRealRho a A b B E) : ℂ) := by
  rw [foxWrightContParamRho_ofReal,
    complex_sqrt_ofReal_nonneg (fwContRealRho_pos ha hb hA hB hE).le]
/-- Squaring `(Real.sqrt (fwContRealRho a A b B E) : ℂ)` recovers `foxWrightContParamRho`. -/
theorem sq_sqrt_foxWrightContParamRho_ofReal {p q : ℕ} {a : Fin p → ℝ} {A : Fin p → ℝ}
    {b : Fin q → ℝ} {B : Fin q → ℝ}
    (ha : ∀ l, 0 < a l) (hb : ∀ r, 0 < b r) (hA : ∀ l, 0 < A l) (hB : ∀ r, 0 < B r)
    {E : ℝ} (hE : 0 < E) :
    (Real.sqrt (fwContRealRho a A b B E) : ℂ) * (Real.sqrt (fwContRealRho a A b B E) : ℂ) =
      foxWrightContParamRho (fun l ↦ (a l : ℂ)) A (fun r ↦ (b r : ℂ)) B E := by
  rw [foxWrightContParamRho_ofReal, ← ofReal_mul,
    Real.mul_self_sqrt (fwContRealRho_pos ha hb hA hB hE).le]
/-- Strict positivity of $\tilde{\rho}^{(p,q)}(E)$ for $a_l, b_r, A_l, B_r > 0$ and $E > 0$. -/
theorem foxWrightContParamRho_real_pos {p q : ℕ} {a : Fin p → ℝ} {A : Fin p → ℝ}
    {b : Fin q → ℝ} {B : Fin q → ℝ}
    (ha : ∀ l, 0 < a l) (hb : ∀ r, 0 < b r) (hA : ∀ l, 0 < A l) (hB : ∀ r, 0 < B r)
    {E : ℝ} (hE : 0 < E) : ∃ r : ℝ, 0 < r ∧
      foxWrightContParamRho (fun l ↦ (a l : ℂ)) A (fun r ↦ (b r : ℂ)) B E = (r : ℂ) :=
  ⟨fwContRealRho a A b B E, fwContRealRho_pos ha hb hA hB hE,
    foxWrightContParamRho_ofReal a A b B E⟩

/-! ### Stirling Asymptotics and Integrability on $(0, \infty)$ -/

/-- Real radial integrand $x^E / \tilde{\rho}^{(p,q)}(E)$ of $\mathcal{V}^{(p,q)}(x)$. -/
noncomputable def fwContRealIntegrand {p q : ℕ} (a : Fin p → ℝ) (A : Fin p → ℝ)
    (b : Fin q → ℝ) (B : Fin q → ℝ) (x E : ℝ) : ℝ :=
  ((∏ r : Fin q, Real.Gamma (b r)) / (∏ l : Fin p, Real.Gamma (a l))) *
    (((∏ l : Fin p, Real.Gamma (a l + E * A l)) /
      (∏ r : Fin q, Real.Gamma (b r + E * B r))) * (x ^ E / Real.Gamma (E + 1)))
/-- Unfolding formula for `fwContRealIntegrand`. -/
theorem fwContRealIntegrand_def {p q : ℕ} (a : Fin p → ℝ) (A : Fin p → ℝ) (b : Fin q → ℝ)
    (B : Fin q → ℝ) (x E : ℝ) :
    fwContRealIntegrand a A b B x E = ((∏ r : Fin q, Real.Gamma (b r)) /
      (∏ l : Fin p, Real.Gamma (a l))) * (((∏ l : Fin p, Real.Gamma (a l + E * A l)) /
        (∏ r : Fin q, Real.Gamma (b r + E * B r))) * (x ^ E / Real.Gamma (E + 1))) := by rfl
/-- Strict positivity of `fwContRealIntegrand` for $x > 0$ and $E \ge 0$. -/
theorem fwContRealIntegrand_pos {p q : ℕ} {a : Fin p → ℝ} {A : Fin p → ℝ}
    {b : Fin q → ℝ} {B : Fin q → ℝ}
    (ha : ∀ l, 0 < a l) (hb : ∀ r, 0 < b r) (hA : ∀ l, 0 < A l) (hB : ∀ r, 0 < B r)
    {x : ℝ} (hx : 0 < x) {E : ℝ} (hE : 0 ≤ E) : 0 < fwContRealIntegrand a A b B x E := by
  have := prod_gamma_pos hb; have := prod_gamma_pos ha
  have := prod_gamma_pos fun l ↦ add_pos_of_pos_of_nonneg (ha l) (mul_nonneg hE (hA l).le)
  have := prod_gamma_pos fun r ↦ add_pos_of_pos_of_nonneg (hb r) (mul_nonneg hE (hB r).le)
  have := Real.Gamma_pos_of_pos (by linarith : 0 < E + 1); have := Real.rpow_pos_of_pos hx E
  dsimp [fwContRealIntegrand]; positivity
/-- Identity `fwContRealIntegrand a A b B x E = x ^ E / fwContRealRho a A b B E` for $E > 0$. -/
theorem fwContRealIntegrand_eq_rpow_div_rho {p q : ℕ} {a : Fin p → ℝ} {A : Fin p → ℝ}
    {b : Fin q → ℝ} {B : Fin q → ℝ}
    (ha : ∀ l, 0 < a l) (hb : ∀ r, 0 < b r) (hA : ∀ l, 0 < A l) (hB : ∀ r, 0 < B r)
    (x : ℝ) {E : ℝ} (hE : 0 < E) :
    fwContRealIntegrand a A b B x E = x ^ E / fwContRealRho a A b B E := by
  have h1 := prod_gamma_pos ha; have h2 := prod_gamma_pos hb
  have h3 := prod_gamma_pos fun l ↦ add_pos (ha l) (mul_pos hE (hA l))
  have h4 := prod_gamma_pos fun r ↦ add_pos (hb r) (mul_pos hE (hB r))
  have h5 : 0 < Real.Gamma (E + 1) := Real.Gamma_pos_of_pos (by linarith)
  dsimp [fwContRealIntegrand, fwContRealRho]; field_simp [h1.ne', h2.ne', h3.ne', h4.ne', h5.ne']

private lemma continuousOn_finset_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    {t : Set ℝ} (hf : ∀ i ∈ s, ContinuousOn (f i) t) :
    ContinuousOn (fun x ↦ ∏ i ∈ s, f i x) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).mul (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
private lemma continuousOn_gamma_linear {c A : ℝ} {t : Set ℝ}
    (hpos : ∀ E ∈ t, 0 < c + E * A) : ContinuousOn (fun E : ℝ ↦ Real.Gamma (c + E * A)) t :=
  fun E hE ↦ (ContinuousAt.comp (g := Real.Gamma) (f := fun E : ℝ ↦ c + E * A)
    (Real.differentiableAt_Gamma (s := c + E * A) fun m _ ↦ by
      have := hpos E hE; linarith [Nat.cast_nonneg (α := ℝ) m]).continuousAt
    (continuous_const.add (continuous_id.mul continuous_const)).continuousAt).continuousWithinAt
private lemma continuousOn_fwContRealIntegrand {p q : ℕ} {a : Fin p → ℝ} {A : Fin p → ℝ}
    {b : Fin q → ℝ} {B : Fin q → ℝ}
    (ha : ∀ l, 0 < a l) (hb : ∀ r, 0 < b r) (hA : ∀ l, 0 < A l) (hB : ∀ r, 0 < B r)
    {x : ℝ} (hx : 0 < x) : ContinuousOn (fwContRealIntegrand a A b B x) (Set.Ici (0 : ℝ)) := by
  change ContinuousOn (fun E : ℝ ↦ ((∏ r : Fin q, Real.Gamma (b r)) /
    (∏ l : Fin p, Real.Gamma (a l))) * (((∏ l : Fin p, Real.Gamma (a l + E * A l)) /
      (∏ r : Fin q, Real.Gamma (b r + E * B r))) * (x ^ E / Real.Gamma (E + 1)))) (Set.Ici 0)
  refine continuousOn_const.mul (ContinuousOn.mul (ContinuousOn.div
    (continuousOn_finset_prod Finset.univ _ fun l _ ↦ continuousOn_gamma_linear fun E hE ↦
      add_pos_of_pos_of_nonneg (ha l) (mul_nonneg (Set.mem_Ici.mp hE) (hA l).le))
    (continuousOn_finset_prod Finset.univ _ fun r _ ↦ continuousOn_gamma_linear fun E hE ↦
      add_pos_of_pos_of_nonneg (hb r) (mul_nonneg (Set.mem_Ici.mp hE) (hB r).le))
    fun E hE ↦ (prod_gamma_pos fun r ↦
      add_pos_of_pos_of_nonneg (hb r) (mul_nonneg (Set.mem_Ici.mp hE) (hB r).le)).ne')
    (ContinuousOn.div (fun E _ ↦ (Real.continuousAt_const_rpow hx.ne').continuousWithinAt)
      ((continuousOn_gamma_linear (c := 1) (A := 1) fun E hE ↦ by
        linarith [Set.mem_Ici.mp hE]).congr fun E _ ↦ congrArg Real.Gamma (by ring))
      fun E hE ↦ (Real.Gamma_pos_of_pos (by linarith [Set.mem_Ici.mp hE])).ne'))
private lemma abs_log_real_gamma_shift_sub_le {c A : ℝ} (hc : 0 < c) (hA : 0 < A) :
    ∃ E₀ : ℝ, 1 ≤ E₀ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ E : ℝ, E₀ ≤ E →
      |Real.log (Real.Gamma (c + E * A)) - (((c + E * A - 1 / 2) * (Real.log E + Real.log A) -
        E * A) + Real.log (2 * Real.pi) / 2)| ≤ C / E := by
  set C : ℝ := 2 / A + c ^ 2 / A + (|c| + 1 / 2) * (c / A)
  refine ⟨max 1 (2 * c / A), le_max_left _ _, C, by positivity, fun E hE ↦ ?_⟩
  have hE1 : 1 ≤ E := (le_max_left _ _).trans hE; have hE_pos : 0 < E := by linarith
  have hEA_pos : 0 < E * A := mul_pos hE_pos hA
  have h2c : 2 * c ≤ E * A := (div_le_iff₀ hA).mp ((le_max_right _ _).trans hE)
  set s : ℝ := c + E * A; have hs_pos : 0 < s := by dsimp [s]; linarith
  have hs_arg : |(s : ℂ).arg| ≤ Real.pi - Real.pi / 2 := by
    rw [Complex.arg_ofReal_of_nonneg hs_pos.le, abs_zero]; linarith [Real.pi_pos]
  have hst := TauCeti.abs_log_norm_Gamma_sub_stirling_le (half_pos Real.pi_pos)
    (half_lt_self Real.pi_pos) hs_arg (Complex.ofReal_ne_zero.mpr hs_pos.ne')
  rw [Real.cos_pi_div_two, sub_zero, one_pow, one_mul, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, Complex.norm_real, Real.norm_of_nonneg hs_pos.le, Complex.Gamma_ofReal,
    Complex.norm_real, Real.norm_of_nonneg (Real.Gamma_pos_of_pos hs_pos).le] at hst
  have hst_le : 2 / s ≤ (2 / A) / E := (div_le_div_of_nonneg_left zero_le_two hEA_pos
    (by dsimp [s]; linarith)).trans_eq (by field_simp [hA.ne', hE_pos.ne'])
  set u : ℝ := c / (E * A); have hu_pos : 0 < u := div_pos hc hEA_pos
  have hu_le : u ≤ 1 / 2 := by dsimp [u]; rw [div_le_div_iff₀ hEA_pos zero_lt_two]; linarith
  have hlog_s : Real.log s = Real.log E + Real.log A + Real.log (1 + u) := by
    rw [show s = (E * A) * (1 + u) by dsimp [u, s]; field_simp [hEA_pos.ne']; ring,
      Real.log_mul hEA_pos.ne' (by linarith), Real.log_mul hE_pos.ne' hA.ne']
  have hlog1u_le : Real.log (1 + u) ≤ u := by
    linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + u)]
  have hlog1u_ge : u - u ^ 2 ≤ Real.log (1 + u) := by
    have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr (by linarith : 0 < 1 + u))
    rw [Real.log_inv] at hinv
    have hle : u - u ^ 2 ≤ 1 - (1 + u)⁻¹ := by
      rw [show 1 - (1 + u)⁻¹ = u / (1 + u) by field_simp [(by linarith : 0 < 1 + u).ne']; ring,
        le_div_iff₀ (by linarith : 0 < 1 + u)]; nlinarith [sq_nonneg u]
    linarith
  have ht1 : |E * A * Real.log (1 + u) - c| ≤ (c ^ 2 / A) / E := by
    have hu1 : E * A * u = c := by dsimp [u]; field_simp [hEA_pos.ne']
    have hu2 : E * A * (u - u ^ 2) = c - (c ^ 2 / A) / E := by
      dsimp [u]; field_simp [hEA_pos.ne', hA.ne', hE_pos.ne']
    have := mul_le_mul_of_nonneg_left hlog1u_le hEA_pos.le
    have := mul_le_mul_of_nonneg_left hlog1u_ge hEA_pos.le; exact abs_le.mpr ⟨by linarith,
      by linarith⟩
  have ht2 : |(c - 1 / 2) * Real.log (1 + u)| ≤ ((|c| + 1 / 2) * (c / A)) / E := by
    rw [abs_mul, abs_of_nonneg (Real.log_nonneg (by linarith))]
    have hc1 : |c - 1 / 2| ≤ |c| + 1 / 2 := by
      simpa [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] using abs_sub c (1 / 2 : ℝ)
    exact (mul_le_mul hc1 hlog1u_le (Real.log_nonneg (by linarith)) (by positivity)).trans_eq
      (by dsimp [u]; field_simp [hEA_pos.ne', hA.ne', hE_pos.ne'])
  have hdec : ((s - 1 / 2) * Real.log s - s + Real.log (2 * Real.pi) / 2) - (((c + E * A - 1 / 2) *
      (Real.log E + Real.log A) - E * A) + Real.log (2 * Real.pi) / 2) =
      (E * A * Real.log (1 + u) - c) + (c - 1 / 2) * Real.log (1 + u) := by
        dsimp [s]; rw [hlog_s]; ring
  calc |Real.log (Real.Gamma s) - (((c + E * A - 1 / 2) * (Real.log E + Real.log A) - E * A) +
          Real.log (2 * Real.pi) / 2)|
      ≤ |Real.log (Real.Gamma s) - ((s - 1 / 2) * Real.log s - s + Real.log (2 * Real.pi) / 2)| +
        |((s - 1 / 2) * Real.log s - s + Real.log (2 * Real.pi) / 2) - (((c + E * A - 1 / 2) *
          (Real.log E + Real.log A) - E * A) + Real.log (2 * Real.pi) / 2)| := abs_sub_le _ _ _
    _ ≤ (2 / A) / E + (|E * A * Real.log (1 + u) - c| + |(c - 1 / 2) * Real.log (1 + u)|) := by
        rw [hdec]; exact add_le_add (hst.trans hst_le) (abs_add_le _ _)
    _ ≤ C / E := by dsimp [C]; linarith [show (2 / A + c ^ 2 / A + (|c| + 1 / 2) * (c / A)) / E =
        (2 / A) / E + (c ^ 2 / A) / E + ((|c| + 1 / 2) * (c / A)) / E by ring]
private lemma exists_fwContIntegrand_exp_decay {p q : ℕ} {a : Fin p → ℝ} {A : Fin p → ℝ}
    {b : Fin q → ℝ} {B : Fin q → ℝ}
    (ha : ∀ l, 0 < a l) (hb : ∀ r, 0 < b r) (hA : ∀ l, 0 < A l) (hB : ∀ r, 0 < B r)
    (hΔ : 0 < foxWrightDelta A B) {x : ℝ} (hx : 0 < x) :
    ∃ E₀ : ℝ, 1 ≤ E₀ ∧ ∃ C : ℝ, 0 < C ∧ ∀ E : ℝ, E₀ ≤ E →
      fwContRealIntegrand a A b B x E ≤ C * Real.exp (-E) := by
  classical
  obtain ⟨E1, hE1_ge, C1, hC1_nn, hE1_spec⟩ :=
    abs_log_real_gamma_shift_sub_le zero_lt_one zero_lt_one
  choose EA hEA_ge CA hCA_nn hEA using fun l : Fin p ↦ abs_log_real_gamma_shift_sub_le (ha l) (hA l)
  choose EB hEB_ge CB hCB_nn hEB using fun r : Fin q ↦ abs_log_real_gamma_shift_sub_le (hb r) (hB r)
  set E_stirl : ℝ := 1 + (∑ l : Fin p, EA l) + (∑ r : Fin q, EB r) + E1
  have hsumA_nn : 0 ≤ ∑ l : Fin p, EA l := Finset.sum_nonneg fun l _ ↦ by linarith [hEA_ge l]
  have hsumB_nn : 0 ≤ ∑ r : Fin q, EB r := Finset.sum_nonneg fun r _ ↦ by linarith [hEB_ge r]
  have hEst_ge : 1 ≤ E_stirl := by dsimp [E_stirl]; linarith
  set C_γ : ℝ := (∏ r : Fin q, Real.Gamma (b r)) / (∏ l : Fin p, Real.Gamma (a l))
  have hCγ_pos : 0 < C_γ := div_pos (prod_gamma_pos hb) (prod_gamma_pos ha)
  set C_tot : ℝ := (∑ l : Fin p, CA l) + (∑ r : Fin q, CB r) + C1
  set C₀ : ℝ := (∑ l : Fin p, ((a l - 1 / 2) * Real.log (A l) + Real.log (2 * Real.pi) / 2)) -
    (∑ r : Fin q, ((b r - 1 / 2) * Real.log (B r) + Real.log (2 * Real.pi) / 2)) -
    Real.log (2 * Real.pi) / 2
  set α : ℝ := (∑ l : Fin p, (a l - 1 / 2)) - (∑ r : Fin q, (b r - 1 / 2)) - 1 / 2
  set logV : ℝ := (∑ r : Fin q, B r * Real.log (B r)) - (∑ l : Fin p, A l * Real.log (A l))
  set M₀ : ℝ := |α| + foxWrightDelta A B + |Real.log x| + |logV| + 1
  refine ⟨max E_stirl (Real.exp (M₀ / foxWrightDelta A B)), le_max_of_le_left hEst_ge,
    Real.exp (Real.log C_γ + C₀ + C_tot), Real.exp_pos _, fun E hE ↦ ?_⟩
  have hE_stirl : E_stirl ≤ E := (le_max_left _ _).trans hE
  have hE1 : 1 ≤ E := hEst_ge.trans hE_stirl; have hE_pos : 0 < E := by linarith
  have hEA_le (l : Fin p) : EA l ≤ E := by
    have := Finset.single_le_sum (f := EA) (fun i _ ↦ by linarith [hEA_ge i]) (Finset.mem_univ l)
    dsimp [E_stirl] at hE_stirl; linarith [hsumA_nn, hsumB_nn, hE1_ge]
  have hEB_le (r : Fin q) : EB r ≤ E := by
    have := Finset.single_le_sum (f := EB) (fun j _ ↦ by linarith [hEB_ge j]) (Finset.mem_univ r)
    dsimp [E_stirl] at hE_stirl; linarith [hsumA_nn, hsumB_nn, hE1_ge]
  have hlog_int : Real.log (fwContRealIntegrand a A b B x E) = Real.log C_γ +
      (∑ l : Fin p, Real.log (Real.Gamma (a l + E * A l))) - (∑ r : Fin q,
        Real.log (Real.Gamma (b r + E * B r))) - Real.log (Real.Gamma (1 + E * 1)) +
      E * Real.log x := by
    have hAp_pos : ∀ l : Fin p, 0 < Real.Gamma (a l + E * A l) :=
      fun l ↦ Real.Gamma_pos_of_pos (add_pos (ha l) (mul_pos hE_pos (hA l)))
    have hBp_pos : ∀ r : Fin q, 0 < Real.Gamma (b r + E * B r) :=
      fun r ↦ Real.Gamma_pos_of_pos (add_pos (hb r) (mul_pos hE_pos (hB r)))
    have hAp_prod := prod_gamma_pos fun l ↦ add_pos (ha l) (mul_pos hE_pos (hA l))
    have hBp_prod := prod_gamma_pos fun r ↦ add_pos (hb r) (mul_pos hE_pos (hB r))
    have h1p : 0 < Real.Gamma (1 + E * 1) := Real.Gamma_pos_of_pos (by linarith)
    have hprod_pos := div_pos hAp_prod (mul_pos hBp_prod h1p)
    rw [show fwContRealIntegrand a A b B x E = C_γ * (((∏ l : Fin p, Real.Gamma (a l + E * A l)) /
        ((∏ r : Fin q, Real.Gamma (b r + E * B r)) * Real.Gamma (1 + E * 1))) * x ^ E) by
        dsimp [fwContRealIntegrand, C_γ]; rw [mul_one, add_comm (1 : ℝ) E]; ring,
      Real.log_mul hCγ_pos.ne' (mul_pos hprod_pos (Real.rpow_pos_of_pos hx E)).ne',
      Real.log_mul hprod_pos.ne' (Real.rpow_pos_of_pos hx E).ne',
      Real.log_div hAp_prod.ne' (mul_pos hBp_prod h1p).ne',
      Real.log_mul hBp_prod.ne' h1p.ne', Real.log_prod fun l _ ↦ (hAp_pos l).ne',
      Real.log_prod fun r _ ↦ (hBp_pos r).ne', Real.log_rpow hx]; ring
  have hexp_sum {k : ℕ} (c S : Fin k → ℝ) : (∑ i : Fin k, (((c i + E * S i - 1 / 2) *
      (Real.log E + Real.log (S i)) - E * S i) + Real.log (2 * Real.pi) / 2)) =
      (∑ i : Fin k, (c i - 1 / 2)) * Real.log E + (∑ i : Fin k, ((c i - 1 / 2) * Real.log (S i) +
        Real.log (2 * Real.pi) / 2)) + E * Real.log E * (∑ i : Fin k, S i) +
      E * (∑ i : Fin k, S i * Real.log (S i)) - E * (∑ i : Fin k, S i) := by
    simp only [add_mul, sub_mul, mul_add, mul_assoc, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum]; ring
  set model : ℝ := Real.log C_γ + C₀ + α * Real.log E +
    E * (foxWrightDelta A B + Real.log x - logV - foxWrightDelta A B * Real.log E)
  have hmodel_eq : model = Real.log C_γ + (∑ l : Fin p, (((a l + E * A l - 1 / 2) *
      (Real.log E + Real.log (A l)) - E * A l) + Real.log (2 * Real.pi) / 2)) -
      (∑ r : Fin q, (((b r + E * B r - 1 / 2) * (Real.log E + Real.log (B r)) - E * B r) +
        Real.log (2 * Real.pi) / 2)) - (((1 + E * 1 - 1 / 2) * (Real.log E + Real.log 1) -
        E * 1) + Real.log (2 * Real.pi) / 2) + E * Real.log x := by
    dsimp [model, C₀, α, logV]
    rw [foxWrightDelta_def, Real.log_one, add_zero, hexp_sum a A, hexp_sum b B]; ring
  have hdiff : Real.log (fwContRealIntegrand a A b B x E) - model ≤ C_tot := by
    rw [hlog_int, hmodel_eq]
    have hA_sum : (∑ l : Fin p, Real.log (Real.Gamma (a l + E * A l))) - (∑ l : Fin p,
        (((a l + E * A l - 1 / 2) * (Real.log E + Real.log (A l)) - E * A l) +
          Real.log (2 * Real.pi) / 2)) ≤ ∑ l : Fin p, CA l := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_le_sum fun l _ ↦
        ((le_abs_self _).trans (hEA l E (hEA_le l))).trans (div_le_self (hCA_nn l) hE1)
    have hB_sum : (∑ r : Fin q, (((b r + E * B r - 1 / 2) * (Real.log E + Real.log (B r)) -
        E * B r) + Real.log (2 * Real.pi) / 2)) -
        (∑ r : Fin q, Real.log (Real.Gamma (b r + E * B r))) ≤ ∑ r : Fin q, CB r := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_le_sum fun r _ ↦ by
        linarith [((neg_le_abs _).trans (hEB r E (hEB_le r))).trans (div_le_self (hCB_nn r) hE1)]
    have h1_sub := ((neg_le_abs _).trans (hE1_spec E (by
      dsimp [E_stirl] at hE_stirl; linarith [hsumA_nn, hsumB_nn]))).trans (div_le_self hC1_nn hE1)
    dsimp [C_tot]; linarith
  have hΔlogE : M₀ ≤ foxWrightDelta A B * Real.log E := by
    have h1 := Real.log_le_log (Real.exp_pos _) ((le_max_right _ _).trans hE)
    rw [Real.log_exp] at h1; linarith [(div_le_iff₀ hΔ).mp h1,
      mul_comm (Real.log E) (foxWrightDelta A B)]
  have hα_le : α * Real.log E ≤ |α| * E :=
    (mul_le_mul_of_nonneg_right (le_abs_self α) (Real.log_nonneg hE1)).trans
      (mul_le_mul_of_nonneg_left (by linarith [Real.log_le_sub_one_of_pos hE_pos]) (abs_nonneg α))
  have hmodel_le : model ≤ Real.log C_γ + C₀ - E := by
    have hinner : foxWrightDelta A B + Real.log x - logV - foxWrightDelta A B * Real.log E ≤
        -|α| - 1 := by
      have := le_abs_self (Real.log x); have := neg_le_abs logV; dsimp [M₀] at hΔlogE; linarith
    have := mul_le_mul_of_nonneg_left hinner hE_pos.le; dsimp [model]; linarith
  exact (Real.exp_log (fwContRealIntegrand_pos ha hb hA hB hx hE_pos.le)).symm.trans_le
    ((Real.exp_le_exp.mpr (by linarith)).trans_eq (Real.exp_add _ _))
/-- Uniform upper bound on `fwContRealIntegrand a A b B x E` for $E \ge 0$ when $\Delta > 0$. -/
theorem exists_fwContIntegrand_bound {p q : ℕ} {a : Fin p → ℝ} {A : Fin p → ℝ}
    {b : Fin q → ℝ} {B : Fin q → ℝ}
    (ha : ∀ l, 0 < a l) (hb : ∀ r, 0 < b r) (hA : ∀ l, 0 < A l) (hB : ∀ r, 0 < B r)
    (hΔ : 0 < foxWrightDelta A B) {x : ℝ} (hx : 0 < x) :
    ∃ M : ℝ, 0 < M ∧ ∀ E : ℝ, 0 ≤ E → fwContRealIntegrand a A b B x E ≤ M := by
  obtain ⟨E₀, _, C, hC_pos, hdecay⟩ := exists_fwContIntegrand_exp_decay ha hb hA hB hΔ hx
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((continuousOn_fwContRealIntegrand ha hb hA hB hx).mono Set.Icc_subset_Ici_self)
  refine ⟨max (max M₁ 0) C + 1, by positivity, fun E hE ↦ ?_⟩
  rcases le_total E E₀ with hle | hge
  · have hbnd := hM₁ E ⟨hE, hle⟩
    rw [Real.norm_of_nonneg (fwContRealIntegrand_pos ha hb hA hB hx hE).le] at hbnd
    linarith [le_max_left M₁ 0, le_max_left (max M₁ 0) C]
  · have h1 : C * Real.exp (-E) ≤ C * 1 :=
      mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (by linarith)) hC_pos.le
    linarith [hdecay E hge, le_max_right (max M₁ 0) C]
/-- Unconditional integrability on $(0, \infty)$ of `fwContRealIntegrand` when $\Delta > 0$. -/
theorem integrableOn_fwContRealIntegrand_of_delta_pos {p q : ℕ} {a : Fin p → ℝ} {A : Fin p → ℝ}
    {b : Fin q → ℝ} {B : Fin q → ℝ}
    (ha : ∀ l, 0 < a l) (hb : ∀ r, 0 < b r) (hA : ∀ l, 0 < A l) (hB : ∀ r, 0 < B r)
    (hΔ : 0 < foxWrightDelta A B) {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fwContRealIntegrand a A b B x) (Set.Ioi (0 : ℝ)) := by
  obtain ⟨E₀, hE₀_ge, C, _, hdecay⟩ := exists_fwContIntegrand_exp_decay ha hb hA hB hΔ hx
  rw [← Set.Ioc_union_Ioi_eq_Ioi (by linarith : (0 : ℝ) ≤ E₀)]
  exact (((continuousOn_fwContRealIntegrand ha hb hA hB hx).mono
    Set.Icc_subset_Ici_self).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).union
    (((integrableOn_exp_neg_Ioi E₀).const_mul C).mono' (((continuousOn_fwContRealIntegrand ha hb
      hA hB hx).mono (Set.Ioi_subset_Ici (by linarith))).aestronglyMeasurable measurableSet_Ioi)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun E hE ↦ by
        rw [Real.norm_of_nonneg (fwContRealIntegrand_pos ha hb hA hB hx
          (by linarith [Set.mem_Ioi.mp hE])).le]
        exact hdecay E (Set.mem_Ioi.mp hE).le))
/-- Strict positivity of $\tilde{\mathcal{N}}^{(p,q)}(\zeta)$ for positive parameters. -/
theorem foxWrightContNormFactor_real_pos {p q : ℕ} {a : Fin p → ℝ} {A : Fin p → ℝ}
    {b : Fin q → ℝ} {B : Fin q → ℝ}
    (ha : ∀ l, 0 < a l) (hb : ∀ r, 0 < b r) (hA : ∀ l, 0 < A l) (hB : ∀ r, 0 < B r)
    (hΔ : 0 < foxWrightDelta A B) {ζ : ℝ} (hζ : 0 < ζ) :
    ∃ N : ℝ, 0 < N ∧
      foxWrightContNormFactor (fun l ↦ (a l : ℂ)) A (fun r ↦ (b r : ℂ)) B (ζ : ℂ) = (N : ℂ) := by
  have hint := integrableOn_fwContRealIntegrand_of_delta_pos ha hb hA hB hΔ hζ
  have hpos : 0 < ∫ E : ℝ in Set.Ioi (0 : ℝ), fwContRealIntegrand a A b B ζ E := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae (ae_restrict_of_forall_mem measurableSet_Ioi
        fun E hE ↦ (fwContRealIntegrand_pos ha hb hA hB hζ (Set.mem_Ioi.mp hE).le).le) hint,
      Set.inter_eq_right.mpr fun E hE ↦ (fwContRealIntegrand_pos ha hb hA hB hζ
        (Set.mem_Ioi.mp hE).le).ne', Real.volume_Ioi]; exact ENNReal.zero_lt_top
  refine ⟨∫ E : ℝ in Set.Ioi (0 : ℝ), fwContRealIntegrand a A b B ζ E, hpos, ?_⟩
  rw [foxWrightContNormFactor, ← integral_const_mul, ← integral_complex_ofReal]
  refine setIntegral_congr_fun measurableSet_Ioi fun E _ ↦ ?_
  dsimp [fwContRealIntegrand]; simp only [← Complex.Gamma_ofReal, Complex.ofReal_cpow hζ.le,
    ofReal_mul, ofReal_div, ofReal_prod, ofReal_add, ofReal_one]
/-- Strict positivity of $\mathcal{V}^{(p,q)}(\zeta)$ for positive parameters. -/
theorem fwGenNuFun_real_pos {p q : ℕ} {a : Fin p → ℝ} {A : Fin p → ℝ}
    {b : Fin q → ℝ} {B : Fin q → ℝ}
    (ha : ∀ l, 0 < a l) (hb : ∀ r, 0 < b r) (hA : ∀ l, 0 < A l) (hB : ∀ r, 0 < B r)
    (hΔ : 0 < foxWrightDelta A B) {ζ : ℝ} (hζ : 0 < ζ) : ∃ N : ℝ, 0 < N ∧
      fwGenNuFun (fun l ↦ (a l : ℂ)) A (fun r ↦ (b r : ℂ)) B (ζ : ℂ) = (N : ℂ) := by
  obtain ⟨N, hN, heq⟩ := foxWrightContNormFactor_real_pos ha hb hA hB hΔ hζ
  rw [foxWrightContNormFactor_eq_fwGenNuFun (fun l ↦ gamma_ofReal_ne_zero (ha l))
    (fun r ↦ gamma_ofReal_ne_zero (hb r))] at heq; exact ⟨N, hN, heq⟩

/-! ### Continuous Fock Hilbert Space, Coherent States, Overlap, and Continuity -/

/-- The continuous Fock Hilbert space $L^2((0, \infty); \mathbb{C})$. -/
abbrev ContFockSpace : Type :=
  MeasureTheory.Lp ℂ 2 (MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Ioi (0 : ℝ)))
/-- Wavefunction of the continuous-spectrum Fox–Wright coherent state (`main.tex` line 258). -/
noncomputable def foxWrightContFun {p q : ℕ} (a : Fin p → ℂ) (A : Fin p → ℝ)
    (b : Fin q → ℂ) (B : Fin q → ℝ) (z : ℂ) (E : ℝ) : ℂ :=
  (Complex.sqrt (fwGenNuFun a A b B ((‖z‖ ^ 2 : ℝ) : ℂ)))⁻¹ *
    (z ^ (E : ℂ) / Complex.sqrt (foxWrightContParamRho a A b B E))
/-- Unfolding formula for `foxWrightContFun`. -/
theorem foxWrightContFun_def {p q : ℕ} (a : Fin p → ℂ) (A : Fin p → ℝ) (b : Fin q → ℂ)
    (B : Fin q → ℝ) (z : ℂ) (E : ℝ) :
    foxWrightContFun a A b B z E = (Complex.sqrt (fwGenNuFun a A b B ((‖z‖ ^ 2 : ℝ) : ℂ)))⁻¹ *
      (z ^ (E : ℂ) / Complex.sqrt (foxWrightContParamRho a A b B E)) := by rfl
/-- Continuous-spectrum Fox–Wright coherent state (`main.tex` line 258). -/
noncomputable def foxWrightContState {p q : ℕ} (a : Fin p → ℂ) (A : Fin p → ℝ)
    (b : Fin q → ℂ) (B : Fin q → ℝ) (z : ℂ) : ContFockSpace := by
  classical
  exact if h : MemLp (foxWrightContFun a A b B z) 2 contMeasure then h.toLp _ else 0
/-- Almost-everywhere evaluation of `foxWrightContState` when `MemLp` holds. -/
theorem foxWrightContState_coeFn {p q : ℕ} {a : Fin p → ℂ} {A : Fin p → ℝ}
    {b : Fin q → ℂ} {B : Fin q → ℝ} {z : ℂ}
    (hmem : MemLp (foxWrightContFun a A b B z) 2 contMeasure) :
    (foxWrightContState a A b B z : ℝ → ℂ) =ᵐ[contMeasure] foxWrightContFun a A b B z := by
  simp only [foxWrightContState, hmem, ↓reduceDIte]; exact hmem.coeFn_toLp
/-- Continuity of `fwContRealRho` on $(0, \infty)$ for positive parameters. -/
theorem continuousOn_fwContRealRho {p q : ℕ} {a : Fin p → ℝ} {A : Fin p → ℝ}
    {b : Fin q → ℝ} {B : Fin q → ℝ}
    (ha : ∀ l, 0 < a l) (hb : ∀ r, 0 < b r) (hA : ∀ l, 0 < A l) (hB : ∀ r, 0 < B r) :
    ContinuousOn (fwContRealRho a A b B) (Set.Ioi (0 : ℝ)) := by
  change ContinuousOn (fun E : ℝ ↦ Real.Gamma (E + 1) *
    ((∏ l : Fin p, Real.Gamma (a l)) / (∏ r : Fin q, Real.Gamma (b r))) *
    ((∏ r : Fin q, Real.Gamma (b r + E * B r)) / (∏ l : Fin p, Real.Gamma (a l + E * A l)))) _
  refine (ContinuousOn.mul ((continuousOn_gamma_linear (c := 1) (A := 1) fun E hE ↦ by
      linarith [Set.mem_Ioi.mp hE]).congr fun E _ ↦ congrArg Real.Gamma (by ring))
    continuousOn_const).mul (ContinuousOn.div
      (continuousOn_finset_prod Finset.univ _ fun r _ ↦ continuousOn_gamma_linear fun E hE ↦
        add_pos (hb r) (mul_pos (Set.mem_Ioi.mp hE) (hB r)))
      (continuousOn_finset_prod Finset.univ _ fun l _ ↦ continuousOn_gamma_linear fun E hE ↦
        add_pos (ha l) (mul_pos (Set.mem_Ioi.mp hE) (hA l)))
      fun E hE ↦ (prod_gamma_pos fun l ↦ add_pos (ha l) (mul_pos (Set.mem_Ioi.mp hE) (hA l))).ne')
/-- Measurability of `E ↦ (Complex.sqrt (foxWrightContParamRho ... E))⁻¹` on `(0, ∞)`. -/
theorem aestronglyMeasurable_inv_sqrt_contParamRho {p q : ℕ} {a : Fin p → ℝ} {A : Fin p → ℝ}
    {b : Fin q → ℝ} {B : Fin q → ℝ}
    (ha : ∀ l, 0 < a l) (hb : ∀ r, 0 < b r) (hA : ∀ l, 0 < A l) (hB : ∀ r, 0 < B r) :
    AEStronglyMeasurable (fun E : ℝ ↦ (Complex.sqrt (foxWrightContParamRho (fun l ↦ (a l : ℂ)) A
      (fun r ↦ (b r : ℂ)) B E))⁻¹) contMeasure := by
  refine ContinuousOn.aestronglyMeasurable (ContinuousOn.inv₀ ?_ fun E hE ↦ ?_) measurableSet_Ioi
  · rw [show (fun E : ℝ ↦ Complex.sqrt (foxWrightContParamRho (fun l ↦ (a l : ℂ)) A
        (fun r ↦ (b r : ℂ)) B E)) = fun E ↦ (fwContRealRho a A b B E : ℂ) ^ ((1 : ℂ) / 2) from
      funext fun E ↦ by rw [foxWrightContParamRho_ofReal, Complex.sqrt, one_div]]
    exact fun E hE ↦ ContinuousAt.comp_continuousWithinAt (continuousAt_cpow_const (Or.inl (by
      rw [Complex.ofReal_re]; exact fwContRealRho_pos ha hb hA hB (Set.mem_Ioi.mp hE))))
      (Complex.continuous_ofReal.comp_continuousOn (continuousOn_fwContRealRho ha hb hA hB) E hE)
  · rw [sqrt_foxWrightContParamRho_ofReal ha hb hA hB (Set.mem_Ioi.mp hE)]
    exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr
      (fwContRealRho_pos ha hb hA hB (Set.mem_Ioi.mp hE))).ne'
/-- Square-integrability of `foxWrightContFun` for $z \neq 0$ with finite radial integral. -/
theorem memLp_foxWrightContFun {p q : ℕ} {a : Fin p → ℝ} {A : Fin p → ℝ}
    {b : Fin q → ℝ} {B : Fin q → ℝ}
    (ha : ∀ l, 0 < a l) (hb : ∀ r, 0 < b r) (hA : ∀ l, 0 < A l) (hB : ∀ r, 0 < B r)
    {z : ℂ} (hz : z ≠ 0)
    (hint : IntegrableOn (fwContRealIntegrand a A b B (‖z‖ ^ 2)) (Set.Ioi (0 : ℝ))) :
    MemLp (foxWrightContFun (fun l ↦ (a l : ℂ)) A (fun r ↦ (b r : ℂ)) B z) 2 contMeasure := by
  rw [memLp_two_iff_integrable_sq_norm]
  · set c : ℝ := ‖(Complex.sqrt (fwGenNuFun (toComplexVec a) A (toComplexVec b) B
      ((‖z‖ ^ 2 : ℝ) : ℂ)))⁻¹‖ ^ 2
    refine IntegrableOn.congr_fun (hint.const_mul c) (fun E hE ↦ ?_) measurableSet_Ioi
    have hE_pos : 0 < E := Set.mem_Ioi.mp hE
    have hz_cpow : ‖z ^ (E : ℂ)‖ ^ 2 = (‖z‖ ^ 2) ^ E := by
      rw [norm_cpow_ofReal_of_ne_zero hz, ← Real.rpow_natCast (‖z‖ ^ E) 2,
        ← Real.rpow_mul (norm_nonneg z), ← Real.rpow_natCast ‖z‖ 2,
        ← Real.rpow_mul (norm_nonneg z), Nat.cast_ofNat, mul_comm E 2]
    simp only [foxWrightContFun, norm_mul, norm_div, mul_pow, div_pow,
      sqrt_foxWrightContParamRho_ofReal ha hb hA hB hE_pos, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.sq_sqrt (fwContRealRho_pos ha hb hA hB hE_pos).le,
      hz_cpow, fwContRealIntegrand_eq_rpow_div_rho ha hb hA hB (‖z‖ ^ 2) hE_pos]; rfl
  · rw [show foxWrightContFun (toComplexVec a) A (toComplexVec b) B z = fun E : ℝ ↦
        (Complex.sqrt (fwGenNuFun (toComplexVec a) A (toComplexVec b) B ((‖z‖ ^ 2 : ℝ) : ℂ)))⁻¹ *
          (z ^ (E : ℂ) * (Complex.sqrt (foxWrightContParamRho
            (toComplexVec a) A (toComplexVec b) B E))⁻¹) from
        funext fun E ↦ by simp only [foxWrightContFun, div_eq_mul_inv]]
    exact ((continuous_cpow_ofReal_of_ne_zero hz).aestronglyMeasurable.mul
      (aestronglyMeasurable_inv_sqrt_contParamRho ha hb hA hB)).const_mul _
/-- Unconditional square-integrability of `foxWrightContFun` for $z \neq 0$ when $\Delta > 0$. -/
theorem memLp_foxWrightContFun_of_delta_pos {p q : ℕ} {a : Fin p → ℝ} {A : Fin p → ℝ}
    {b : Fin q → ℝ} {B : Fin q → ℝ}
    (ha : ∀ l, 0 < a l) (hb : ∀ r, 0 < b r) (hA : ∀ l, 0 < A l) (hB : ∀ r, 0 < B r)
    (hΔ : 0 < foxWrightDelta A B) {z : ℂ} (hz : z ≠ 0) :
    MemLp (foxWrightContFun (fun l ↦ (a l : ℂ)) A (fun r ↦ (b r : ℂ)) B z) 2 contMeasure :=
  memLp_foxWrightContFun ha hb hA hB hz (integrableOn_fwContRealIntegrand_of_delta_pos ha hb hA hB
    hΔ (sq_pos_of_pos (norm_pos_iff.mpr hz)))
private lemma star_cpow_mul_cpow_of_abs_arg_sub_lt_pi {z z' : ℂ} (hz : z ≠ 0) (hz' : z' ≠ 0)
    (harg : |z'.arg - z.arg| < Real.pi) (E : ℝ) :
    star (z ^ (E : ℂ)) * (z' ^ (E : ℂ)) = (star z * z') ^ (E : ℂ) := by
  rw [Complex.cpow_def_of_ne_zero hz, Complex.cpow_def_of_ne_zero hz',
    Complex.cpow_def_of_ne_zero (mul_ne_zero (star_ne_zero.mpr hz) hz'), Complex.star_def,
    ← Complex.exp_conj, ← Complex.exp_add]; congr 1
  have hlog (w : ℂ) (hw : w ≠ 0) :
      Complex.log w = (Real.log ‖w‖ : ℂ) + (w.arg : ℂ) * Complex.I := by
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I w,
      ← Complex.exp_log (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hw)), ← Complex.exp_add]
    rw [← Complex.ofReal_log (norm_nonneg w), Complex.log_exp
      (by simpa using Complex.neg_pi_lt_arg w) (by simpa using Complex.arg_le_pi w)]
  have hlog_zz' : Complex.log (star z * z') =
      (Real.log ‖z‖ : ℂ) + (Real.log ‖z'‖ : ℂ) + ((z'.arg - z.arg : ℝ) : ℂ) * Complex.I := by
    set w : ℂ := (Real.log (‖z‖ * ‖z'‖) : ℂ) + ((z'.arg - z.arg : ℝ) : ℂ) * Complex.I
    have hw_exp : Complex.exp w = star z * z' := by
      dsimp [w]; rw [Complex.exp_add, Complex.ofReal_log (by positivity),
        Complex.exp_log (Complex.ofReal_ne_zero.mpr (by positivity))]
      conv_rhs => rw [← Complex.norm_mul_exp_arg_mul_I z, ← Complex.norm_mul_exp_arg_mul_I z']
      rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_I, ofReal_mul,
        ofReal_sub, Complex.conj_ofReal, show ((z'.arg : ℂ) - (z.arg : ℂ)) * Complex.I =
          (z.arg : ℂ) * -Complex.I + (z'.arg : ℂ) * Complex.I by ring, Complex.exp_add]; ring
    rw [← hw_exp, Complex.log_exp (by simp [w]; linarith [(abs_lt.mp harg).1])
      (by simp [w]; linarith [(abs_lt.mp harg).2])]; dsimp [w]
    rw [Real.log_mul (norm_ne_zero_iff.mpr hz) (norm_ne_zero_iff.mpr hz'), ofReal_add]
  rw [hlog z hz, hlog z' hz', ← Complex.star_def, hlog_zz']
  simp only [map_mul, map_add, Complex.star_def, Complex.conj_ofReal, Complex.conj_I,
    ofReal_sub]; ring
/-- Overlap formula between two continuous-spectrum Fox–Wright coherent states (`main.tex` 262). -/
theorem inner_foxWrightContState {p q : ℕ} {a : Fin p → ℝ} {A : Fin p → ℝ}
    {b : Fin q → ℝ} {B : Fin q → ℝ}
    (ha : ∀ l, 0 < a l) (hb : ∀ r, 0 < b r) (hA : ∀ l, 0 < A l) (hB : ∀ r, 0 < B r)
    (hΔ : 0 < foxWrightDelta A B) {z z' : ℂ} (hz : z ≠ 0) (hz' : z' ≠ 0)
    (harg : |z'.arg - z.arg| < Real.pi) :
    inner ℂ (foxWrightContState (fun l ↦ (a l : ℂ)) A (fun r ↦ (b r : ℂ)) B z)
        (foxWrightContState (fun l ↦ (a l : ℂ)) A (fun r ↦ (b r : ℂ)) B z') =
      fwGenNuFun (fun l ↦ (a l : ℂ)) A (fun r ↦ (b r : ℂ)) B (star z * z') /
        (Complex.sqrt (fwGenNuFun (fun l ↦ (a l : ℂ)) A (fun r ↦ (b r : ℂ)) B
          ((‖z‖ ^ 2 : ℝ) : ℂ)) *
        Complex.sqrt (fwGenNuFun (fun l ↦ (a l : ℂ)) A (fun r ↦ (b r : ℂ)) B
          ((‖z'‖ ^ 2 : ℝ) : ℂ))) := by
  have hmem_z := memLp_foxWrightContFun_of_delta_pos ha hb hA hB hΔ hz
  have hmem_z' := memLp_foxWrightContFun_of_delta_pos ha hb hA hB hΔ hz'
  obtain ⟨Nz, hNz_pos, hNz⟩ :=
    fwGenNuFun_real_pos ha hb hA hB hΔ (sq_pos_of_pos (norm_pos_iff.mpr hz))
  obtain ⟨Nz', hNz'_pos, hNz'⟩ :=
    fwGenNuFun_real_pos ha hb hA hB hΔ (sq_pos_of_pos (norm_pos_iff.mpr hz'))
  have hsqrt_Nz : Complex.sqrt (fwGenNuFun (toComplexVec a) A (toComplexVec b) B
      ((‖z‖ ^ 2 : ℝ) : ℂ)) = (Real.sqrt Nz : ℂ) := by
        rw [hNz, complex_sqrt_ofReal_nonneg hNz_pos.le]
  have hsqrt_Nz' : Complex.sqrt (fwGenNuFun (toComplexVec a) A (toComplexVec b) B
      ((‖z'‖ ^ 2 : ℝ) : ℂ)) = (Real.sqrt Nz' : ℂ) := by
        rw [hNz', complex_sqrt_ofReal_nonneg hNz'_pos.le]
  rw [MeasureTheory.L2.inner_def]
  have hae : (fun E : ℝ ↦ inner ℂ ((foxWrightContState (toComplexVec a) A (toComplexVec b) B z) E)
        ((foxWrightContState (toComplexVec a) A (toComplexVec b) B z') E)) =ᵐ[contMeasure]
      fun E : ℝ ↦ ((Real.sqrt Nz : ℂ) * (Real.sqrt Nz' : ℂ))⁻¹ *
        (((∏ l : Fin p, Complex.Gamma ((a l : ℂ) + (E : ℂ) * (A l : ℂ)) / Complex.Gamma (a l)) /
          (∏ r : Fin q, Complex.Gamma ((b r : ℂ) + (E : ℂ) * (B r : ℂ)) / Complex.Gamma (b r))) *
          ((star z * z') ^ (E : ℂ) / Complex.Gamma ((E : ℂ) + 1))) := by
    filter_upwards [foxWrightContState_coeFn hmem_z, foxWrightContState_coeFn hmem_z',
      ae_restrict_mem measurableSet_Ioi] with E hzE hz'E hE
    have hE_pos : 0 < E := Set.mem_Ioi.mp hE
    have ha0 := prod_gamma_ne_zero fun l ↦ gamma_ofReal_ne_zero (ha l)
    have hb0 := prod_gamma_ne_zero fun r ↦ gamma_ofReal_ne_zero (hb r)
    have hAE :=
      prod_gamma_ne_zero fun l ↦ gamma_ofReal_ne_zero (add_pos (ha l) (mul_pos hE_pos (hA l)))
    have hBE :=
      prod_gamma_ne_zero fun r ↦ gamma_ofReal_ne_zero (add_pos (hb r) (mul_pos hE_pos (hB r)))
    have h1E : Complex.Gamma ((E : ℂ) + 1) ≠ 0 := by
      rw [show ((E : ℂ) + 1) = ((E + 1 : ℝ) : ℂ) by push_cast; ring]
      exact gamma_ofReal_ne_zero (by linarith)
    rw [hzE, hz'E, foxWrightContFun, foxWrightContFun, hsqrt_Nz, hsqrt_Nz',
      sqrt_foxWrightContParamRho_ofReal ha hb hA hB hE_pos, RCLike.inner_apply',
      map_mul (starRingEnd ℂ), map_inv₀ (starRingEnd ℂ), map_div₀ (starRingEnd ℂ),
      Complex.conj_ofReal, Complex.conj_ofReal, ← Complex.star_def,
      show ((Real.sqrt Nz : ℂ)⁻¹ * (star (z ^ (E : ℂ)) /
          (Real.sqrt (fwContRealRho a A b B E) : ℂ))) * ((Real.sqrt Nz' : ℂ)⁻¹ *
          (z' ^ (E : ℂ) / (Real.sqrt (fwContRealRho a A b B E) : ℂ))) =
        ((Real.sqrt Nz : ℂ) * (Real.sqrt Nz' : ℂ))⁻¹ * ((star (z ^ (E : ℂ)) * (z' ^ (E : ℂ))) /
          ((Real.sqrt (fwContRealRho a A b B E) : ℂ) * (Real.sqrt (fwContRealRho a A b B E) : ℂ)))
        by ring, star_cpow_mul_cpow_of_abs_arg_sub_lt_pi hz hz' harg E,
      sq_sqrt_foxWrightContParamRho_ofReal ha hb hA hB hE_pos]
    dsimp [foxWrightContParamRho]; simp only [Finset.prod_div_distrib]
    field_simp [ha0, hb0, hAE, hBE, h1E]
  rw [integral_congr_ae hae, integral_const_mul, ← fwGenNuFun, hsqrt_Nz, hsqrt_Nz', div_eq_inv_mul]
/-- Normalization of continuous-spectrum Fox–Wright coherent states (`main.tex` line 263). -/
theorem inner_foxWrightContState_self {p q : ℕ} {a : Fin p → ℝ} {A : Fin p → ℝ}
    {b : Fin q → ℝ} {B : Fin q → ℝ}
    (ha : ∀ l, 0 < a l) (hb : ∀ r, 0 < b r) (hA : ∀ l, 0 < A l) (hB : ∀ r, 0 < B r)
    (hΔ : 0 < foxWrightDelta A B) {z : ℂ} (hz : z ≠ 0) :
    inner ℂ (foxWrightContState (fun l ↦ (a l : ℂ)) A (fun r ↦ (b r : ℂ)) B z)
        (foxWrightContState (fun l ↦ (a l : ℂ)) A (fun r ↦ (b r : ℂ)) B z) = 1 := by
  have hzz : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, ofReal_pow]
  rw [inner_foxWrightContState ha hb hA hB hΔ hz hz (by simp [Real.pi_pos]), hzz, ← sq,
    complex_sq_sqrt]
  obtain ⟨Nz, hNz_pos, hNz⟩ :=
    fwGenNuFun_real_pos ha hb hA hB hΔ (sq_pos_of_pos (norm_pos_iff.mpr hz))
  rw [hNz, div_self (Complex.ofReal_ne_zero.mpr hNz_pos.ne')]
/-- Unit-norm property $\||\tilde{z}\rangle\| = 1$ for $z \neq 0$ when $\Delta > 0$. -/
theorem norm_foxWrightContState {p q : ℕ} {a : Fin p → ℝ} {A : Fin p → ℝ}
    {b : Fin q → ℝ} {B : Fin q → ℝ}
    (ha : ∀ l, 0 < a l) (hb : ∀ r, 0 < b r) (hA : ∀ l, 0 < A l) (hB : ∀ r, 0 < B r)
    (hΔ : 0 < foxWrightDelta A B) {z : ℂ} (hz : z ≠ 0) :
    ‖foxWrightContState (fun l ↦ (a l : ℂ)) A (fun r ↦ (b r : ℂ)) B z‖ = 1 := by
  have h1 := inner_foxWrightContState_self ha hb hA hB hΔ hz; rw [inner_self_eq_norm_sq_to_K] at h1
  have h2 : ‖foxWrightContState (fun l ↦ (a l : ℂ)) A (fun r ↦ (b r : ℂ)) B z‖ ^ 2 = 1 :=
    Complex.ofReal_inj.mp (by simpa using h1)
  nlinarith [norm_nonneg (foxWrightContState (fun l ↦ (a l : ℂ)) A (fun r ↦ (b r : ℂ)) B z)]

end Papers.arxiv_2602_23764
