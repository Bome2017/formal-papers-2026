module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yujin Guo, Yong Luo, Juncheng Wei,
   "Complete Classification and Nondegeneracy of $N$-Component Cubic Nonlinear Schrödinger
   System in ${\mathbb R}$", arXiv:2606.16544 (v1), https://arxiv.org/abs/2606.16544v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Papers.arxiv_2606_16544.Asymptotics
public import Papers.arxiv_2606_16544.DeterminantFamily

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Papers.arxiv_2606_16544.ConstantsOfMotion

/-!
# Distinct-Parameter Classification, Nondegeneracy, and Spectral Identities

This module formalizes under standard Lean axioms the classification, uniqueness of
parametrization, linearized nondegeneracy, and spectral consequences for $H^1(\mathbb{R})^N$
solutions of the one-dimensional $N$-component cubic nonlinear Schrödinger system

$$-u_i'' - 2\left(\sum_{j=1}^N u_j^2\right) u_i = \mu_i u_i \quad \text{in } \mathbb{R},
  \qquad i = 1, \dots, N,$$

in the pairwise distinct negative spectral regime $\mu_1 < \mu_2 < \cdots < \mu_N < 0$.

1. **Left asymptotic expansion for NLS solutions (`exists_left_asymptotic_nls`)**:
   Every component $u_i$ of a weak $H^1(\mathbb{R})^N$ solution with $\mu_i < 0$ satisfies
   $u_i(x) = a_i e^{\eta_i x} + o(e^{\eta_i x})$ and $u_i'(x) = \eta_i a_i e^{\eta_i x} +
   o(e^{\eta_i x})$ as $x \to -\infty$, with $u_i \neq 0 \implies a_i \neq 0$.
2. **Min-max left-uniqueness specialization (`exists_eq_zero_on_Iio_of_exp_bound_min_max`)**:
   Specialization of `exists_eq_zero_on_Iio_of_exp_bound` using the literal `Finset.inf'` and
   `Finset.sup'` bounds $\eta_* = \min_i \eta_i$ and $\max_j e^{-\eta_j x} |z_j(x)|$.
3. **Complete classification and one-to-one parametrization
   (`exists_detSolH1_of_isNLSSolution`, `exists_detSolProfile_of_isNLSSolution`,
   `detSolH1_injective`, `existsUnique_detSolH1_of_isNLSSolution`)**:
   Every weak solution with nonzero components coincides globally on $\mathbb{R}$ with a unique
   determinant soliton profile `detSolH1 μ a` with $a \in (\mathbb{R} \setminus \{0\})^N$.
4. **Nondegeneracy of the linearized operator (`h1KernelSubmodule_detSolH1_eq_span`,
   `finiteDimensional_h1KernelSubmodule_detSolH1`, `finrank_h1KernelSubmodule_detSolH1`,
   `nondegeneracy_detSolH1`)**:
   The $H^1(\mathbb{R})^N$ kernel of $\mathcal{L}_{U^a}$ is $N$-dimensional and coincides with
   $\mathrm{span}\{\partial_{a_1} U^a, \dots, \partial_{a_N} U^a\}$.
5. **Spectral interpretation and trace identities (`solitonPotential`,
   `detSolProfile_schrodinger_eq`, `integral_mul_h1Rep_eq_zero_of_ne_spectral`,
   `integral_mul_detSolProfile_eq_zero_of_ne`, `integral_sq_detSolProfile`,
   `sum_spectralRate_eq_quarter_integral_solitonPotential`,
   `sum_rpow_abs_eq_quarter_integral_solitonPotential`)**:
   Schrödinger eigenfunction equation, $L^2(\mathbb{R})$ orthogonality for distinct spectral
   parameters, $L^2$-mass $\int (U_i^a)^2 = 2\eta_i$, and the trace identity
   $\sum_{i=1}^N |\mu_i|^{1/2} = \sum_{i=1}^N \eta_i = \frac{1}{4} \int_{\mathbb{R}} V^a$.

## Main declarations

* `Papers.arxiv_2606_16544.exists_left_asymptotic_nls`
* `Papers.arxiv_2606_16544.exists_eq_zero_on_Iio_of_exp_bound_min_max`
* `Papers.arxiv_2606_16544.exists_detSolH1_of_isNLSSolution`,
  `Papers.arxiv_2606_16544.exists_detSolProfile_of_isNLSSolution`,
  `Papers.arxiv_2606_16544.detSolH1_injective`,
  `Papers.arxiv_2606_16544.existsUnique_detSolH1_of_isNLSSolution`
* `Papers.arxiv_2606_16544.h1KernelSubmodule_detSolH1_eq_span`,
  `Papers.arxiv_2606_16544.finiteDimensional_h1KernelSubmodule_detSolH1`,
  `Papers.arxiv_2606_16544.finrank_h1KernelSubmodule_detSolH1`,
  `Papers.arxiv_2606_16544.nondegeneracy_detSolH1`
* `Papers.arxiv_2606_16544.solitonPotential`,
  `Papers.arxiv_2606_16544.detSolProfile_schrodinger_eq`,
  `Papers.arxiv_2606_16544.integral_mul_h1Rep_eq_zero_of_ne_spectral`,
  `Papers.arxiv_2606_16544.integral_mul_detSolProfile_eq_zero_of_ne`,
  `Papers.arxiv_2606_16544.integral_sq_detSolProfile`,
  `Papers.arxiv_2606_16544.sum_spectralRate_eq_quarter_integral_solitonPotential`,
  `Papers.arxiv_2606_16544.sum_rpow_abs_eq_quarter_integral_solitonPotential`

## Source correspondence

* `GLW-Classifycation-Nsystem-2026-06-14.tex`:
  * `\label{lem:left-asymptotic}`: `Papers.arxiv_2606_16544.exists_left_asymptotic_nls`.
  * `\label{lem:zero-left-principle}`:
    `Papers.arxiv_2606_16544.exists_eq_zero_on_Iio_of_exp_bound_min_max`.
  * `\label{thm1.1}` and `\label{exp1}` (Section 3.2):
    `Papers.arxiv_2606_16544.exists_detSolH1_of_isNLSSolution`,
    `Papers.arxiv_2606_16544.exists_detSolProfile_of_isNLSSolution`,
    `Papers.arxiv_2606_16544.detSolH1_injective`,
    `Papers.arxiv_2606_16544.existsUnique_detSolH1_of_isNLSSolution`.
  * `\label{prop:nondegeneracy}` (Section 3.3):
    `Papers.arxiv_2606_16544.h1KernelSubmodule_detSolH1_eq_span`,
    `Papers.arxiv_2606_16544.finiteDimensional_h1KernelSubmodule_detSolH1`,
    `Papers.arxiv_2606_16544.finrank_h1KernelSubmodule_detSolH1`,
    `Papers.arxiv_2606_16544.nondegeneracy_detSolH1`.
  * Section 1.1 spectral remarks:
    `Papers.arxiv_2606_16544.solitonPotential`,
    `Papers.arxiv_2606_16544.detSolProfile_schrodinger_eq`,
    `Papers.arxiv_2606_16544.integral_mul_h1Rep_eq_zero_of_ne_spectral`,
    `Papers.arxiv_2606_16544.integral_mul_detSolProfile_eq_zero_of_ne`,
    `Papers.arxiv_2606_16544.integral_sq_detSolProfile`,
    `Papers.arxiv_2606_16544.sum_spectralRate_eq_quarter_integral_solitonPotential`,
    `Papers.arxiv_2606_16544.sum_rpow_abs_eq_quarter_integral_solitonPotential`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2606_16544

open Asymptotics Filter MeasureTheory Set
open scoped ContDiff Topology

/-! ### Section 1: Left asymptotics for NLS solutions and min-max left uniqueness -/

private lemma nls_component_ode {N : ℕ} {μ : Fin N → ℝ} {u : H1RN N}
    (hu : IsNLSSolution μ u) {i : Fin N} (hμi : μ i < 0) (x : ℝ) :
    iteratedDeriv 2 (h1Rep (u i)) x - (spectralRate μ i) ^ 2 * h1Rep (u i) x =
      (-2 * nlsDensity (fun j ↦ h1Rep (u j)) x) * h1Rep (u i) x := by
  rw [iteratedDeriv_succ, iteratedDeriv_one,
    hu.isClassicalNLSSolution_h1Rep.deriv_deriv_eq i x, spectralRate_apply,
    Real.sq_sqrt (neg_pos.mpr hμi).le]
  ring

private lemma memLp_two_deriv_h1Rep_of_contDiff {u : H1R} (hu : ContDiff ℝ 1 (h1Rep u)) :
    MemLp (deriv (h1Rep u)) 2 volume :=
  (Lp.memLp (TauCeti.h1DerivL u)).ae_eq (h1DerivL_ae_eq_deriv_h1Rep hu)

private lemma exists_left_asymptotic_nls_component {N : ℕ} {μ : Fin N → ℝ}
    {u : H1RN N} (hu : IsNLSSolution μ u) {i : Fin N} (hμi : μ i < 0) :
    ∃ a : ℝ,
      ((fun x ↦ h1Rep (u i) x - a * Real.exp (spectralRate μ i * x)) =o[Filter.atBot]
        fun x ↦ Real.exp (spectralRate μ i * x)) ∧
      ((fun x ↦
          deriv (h1Rep (u i)) x - spectralRate μ i * a * Real.exp (spectralRate μ i * x))
        =o[Filter.atBot] fun x ↦ Real.exp (spectralRate μ i * x)) ∧
      (u i ≠ 0 → a ≠ 0) := by
  have hη : 0 < spectralRate μ i := by
    rw [spectralRate_apply]
    exact Real.sqrt_pos.mpr (neg_pos.mpr hμi)
  let q : ℝ → ℝ := fun x ↦ -2 * nlsDensity (fun j ↦ h1Rep (u j)) x
  have hq_cont : Continuous q := continuous_const.mul (continuous_nlsDensity_h1Rep u)
  have hq_int : Integrable q volume := (integrable_nlsDensity_h1Rep u).const_mul (-2)
  have hy_c2 : ContDiff ℝ 2 (h1Rep (u i)) := (hu.contDiff_h1Rep i).of_le (by simp)
  obtain ⟨a, hy_o, hdy_o, hzero⟩ := exists_left_asymptotic_univ_homogeneous hη hq_cont hq_int
    hy_c2 (memLp_two_h1Rep (u i))
    (memLp_two_deriv_h1Rep_of_contDiff (hy_c2.of_le (by norm_num)))
    (nls_component_ode hu hμi)
  refine ⟨a, hy_o, hdy_o, fun hne ha0 ↦ ?_⟩
  exact hne (h1Rep_eq_zero_iff.mp (funext (hzero ha0)))

/-- Leading exponential asymptotics at $-\infty$ for every component of a weak
$H^1(\mathbb{R})^N$ cubic NLS solution with negative spectral parameters:
$u_i(x) = a_i e^{\eta_i x} + o(e^{\eta_i x})$ and
$u_i'(x) = \eta_i a_i e^{\eta_i x} + o(e^{\eta_i x})$ as $x \to -\infty$, with
$u_i \neq 0 \implies a_i \neq 0$. -/
theorem exists_left_asymptotic_nls {N : ℕ} {μ : Fin N → ℝ}
    (hμ_neg : ∀ i : Fin N, μ i < 0) {u : H1RN N} (hu : IsNLSSolution μ u) (i : Fin N) :
    ∃ a : ℝ,
      ((fun x ↦ h1Rep (u i) x - a * Real.exp (spectralRate μ i * x)) =o[Filter.atBot]
        fun x ↦ Real.exp (spectralRate μ i * x)) ∧
      ((fun x ↦
          deriv (h1Rep (u i)) x - spectralRate μ i * a * Real.exp (spectralRate μ i * x))
        =o[Filter.atBot] fun x ↦ Real.exp (spectralRate μ i * x)) ∧
      (u i ≠ 0 → a ≠ 0) :=
  exists_left_asymptotic_nls_component hu (hμ_neg i)

/-- Literal min-max specialization of the coupled diagonal left-uniqueness principle on
$(-\infty, R_0)$ for nonempty systems ($N \neq 0$), taking $\eta_* = \min_i \eta_i$ and
$\max_j e^{-\eta_j x} |z_j(x)|$. -/
theorem exists_eq_zero_on_Iio_of_exp_bound_min_max {N : ℕ} [NeZero N]
    {η : Fin N → ℝ} {R₀ C : ℝ}
    (hη_pos : ∀ i : Fin N, 0 < η i)
    (hC_pos : 0 < C)
    {z F : Fin N → ℝ → ℝ}
    (hz_h1 : ∀ i : Fin N, MemH1Left R₀ (z i))
    (hz_c2 : ∀ i : Fin N, ContDiffOn ℝ 2 (z i) (Set.Iio R₀))
    (hF_cont : ∀ i : Fin N, ContinuousOn (F i) (Set.Iio R₀))
    (hode : ∀ i : Fin N, ∀ x ∈ Set.Iio R₀,
      iteratedDeriv 2 (z i) x - (η i) ^ 2 * z i x = F i x)
    (hz_o : ∀ i : Fin N, z i =o[Filter.atBot] fun x ↦ Real.exp (η i * x))
    (hF_bound : ∀ i : Fin N, ∀ x ∈ Set.Iio R₀,
      |F i x| ≤
        C * Real.exp ((η i + 2 * Finset.univ.inf' Finset.univ_nonempty η) * x) *
          Finset.univ.sup' Finset.univ_nonempty (fun j ↦ Real.exp (-η j * x) * |z j x|)) :
    ∃ R < R₀, ∀ i : Fin N, ∀ x ∈ Set.Iio R, z i x = 0 := by
  let η_star : ℝ := Finset.univ.inf' Finset.univ_nonempty η
  have hη_star_pos : 0 < η_star := by
    obtain ⟨i₀, -, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty η
    dsimp only [η_star]
    rw [hi₀]
    exact hη_pos i₀
  have hη_star_le : ∀ i : Fin N, η_star ≤ η i :=
    fun i ↦ Finset.inf'_le η (Finset.mem_univ i)
  refine exists_eq_zero_on_Iio_of_exp_bound hη_pos hη_star_pos hη_star_le hC_pos hz_h1 hz_c2
    hF_cont hode hz_o fun i x hx ↦ ?_
  obtain ⟨j, -, hj⟩ :=
    Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j ↦ Real.exp (-η j * x) * |z j x|)
  refine ⟨j, ?_⟩
  simpa only [η_star, hj] using hF_bound i x hx

/-! ### Section 2: Classification and one-to-one parametrization in the distinct-parameter case -/

private lemma iteratedDeriv_two_sub {f g : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (x : ℝ) :
    iteratedDeriv 2 (fun t ↦ f t - g t) x = iteratedDeriv 2 f x - iteratedDeriv 2 g x := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one,
    iteratedDeriv_succ, iteratedDeriv_one]
  have hderiv : deriv (fun t ↦ f t - g t) = fun t ↦ deriv f t - deriv g t := by
    ext t
    exact deriv_sub ((hf.differentiable (by norm_num)) t) ((hg.differentiable (by norm_num)) t)
  rw [hderiv]
  exact deriv_sub ((hf.deriv'.differentiable one_ne_zero) x)
    ((hg.deriv'.differentiable one_ne_zero) x)

private lemma isBigO_sum_fin {N : ℕ} {l : Filter ℝ} {f : Fin N → ℝ → ℝ} {g : ℝ → ℝ}
    (hf : ∀ j : Fin N, f j =O[l] g) :
    (fun x ↦ ∑ j : Fin N, f j x) =O[l] g := by
  classical
  have hsum : ∀ s : Finset (Fin N), (fun x ↦ ∑ j ∈ s, f j x) =O[l] g := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using (isBigO_zero g l)
    | @insert a s ha ih =>
      simpa only [Finset.sum_insert ha] using (hf a).add ih
  exact hsum Finset.univ

private lemma isLittleO_sum_fin {N : ℕ} {l : Filter ℝ} {f : Fin N → ℝ → ℝ} {g : ℝ → ℝ}
    (hf : ∀ j : Fin N, f j =o[l] g) :
    (fun x ↦ ∑ j : Fin N, f j x) =o[l] g := by
  classical
  have hsum : ∀ s : Finset (Fin N), (fun x ↦ ∑ j ∈ s, f j x) =o[l] g := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      simpa only [Finset.sum_insert ha] using (hf a).add ih
  exact hsum Finset.univ

private lemma memH1Left_diff_of_c2_memLp {f g : ℝ → ℝ} (R₀ : ℝ)
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hf2 : MemLp f 2 volume) (hg2 : MemLp g 2 volume)
    (hdf2 : MemLp (deriv f) 2 volume) (hdg2 : MemLp (deriv g) 2 volume) :
    MemH1Left R₀ (fun x ↦ f x - g x) := by
  have hfg1 : ContDiff ℝ 1 (fun x ↦ f x - g x) :=
    (hf.of_le (by norm_num)).sub (hg.of_le (by norm_num))
  have hderiv : deriv (fun x ↦ f x - g x) = fun x ↦ deriv f x - deriv g x := by
    ext x
    exact deriv_sub ((hf.differentiable (by norm_num)) x) ((hg.differentiable (by norm_num)) x)
  refine memH1Left_of_memLp_univ hfg1 (hf2.sub hg2) ?_ R₀
  rw [hderiv]
  exact hdf2.sub hdg2

private lemma cauchy_uniqueness_at_left_zero {N : ℕ}
    {A : Fin N → Fin N → ℝ → ℝ} (hA : ∀ i j, Continuous (A i j))
    {z : Fin N → ℝ → ℝ} (hz_c2 : ∀ i, ContDiff ℝ 2 (z i))
    (hode : ∀ i x, iteratedDeriv 2 (z i) x = ∑ j : Fin N, A i j x * z j x)
    {R : ℝ} (hz_zero : ∀ i, ∀ x ∈ Set.Iio R, z i x = 0) :
    ∀ i x, z i x = 0 := by
  let R₁ : ℝ := R - 1
  have hR₁_lt : R₁ < R := by dsimp [R₁]; linarith
  have hz0 : ∀ i, z i R₁ = 0 := fun i ↦ hz_zero i R₁ hR₁_lt
  have hdz0 : ∀ i, deriv (z i) R₁ = 0 := fun i ↦ by
    have hev : z i =ᶠ[𝓝 R₁] 0 := by
      filter_upwards [Iio_mem_nhds hR₁_lt] with x hx
      exact hz_zero i x hx
    rw [hev.deriv_eq, deriv_zero]
    rfl
  refine eq_zero_of_second_order_linear_system_of_cauchy hA
    (fun i ↦ (hz_c2 i).differentiable (by norm_num))
    (fun i ↦ (hz_c2 i).deriv'.differentiable one_ne_zero)
    (fun i x ↦ ?_) hz0 hdz0
  have h2 : deriv (deriv (z i)) x = iteratedDeriv 2 (z i) x := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
  rw [h2]
  exact hode i x

private lemma exp_bound_of_isBigO_fin {N : ℕ} [NeZero N] {η : Fin N → ℝ}
    {f g : Fin N → ℝ → ℝ}
    (hf : ∀ i : Fin N, f i =O[Filter.atBot] fun x ↦ Real.exp (η i * x))
    (hg : ∀ i : Fin N, g i =O[Filter.atBot] fun x ↦ Real.exp (η i * x)) :
    ∃ R₀ ≤ (0 : ℝ), ∃ C₀ > 0, ∀ i : Fin N, ∀ x ∈ Set.Iio R₀,
      |f i x| + |g i x| ≤ C₀ * Real.exp (η i * x) := by
  have heach : ∀ i : Fin N, ∃ Ci > 0, ∀ᶠ x in Filter.atBot,
      |f i x| + |g i x| ≤ Ci * Real.exp (η i * x) := fun i ↦ by
    obtain ⟨Cf, hCf⟩ := (hf i).bound
    obtain ⟨Cg, hCg⟩ := (hg i).bound
    let Ci : ℝ := max Cf 0 + max Cg 0 + 1
    refine ⟨Ci, by positivity, ?_⟩
    filter_upwards [hCf, hCg] with x hfx hgx
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_pos _).le] at hfx hgx
    have hexp_nn : 0 ≤ Real.exp (η i * x) := (Real.exp_pos _).le
    calc
      |f i x| + |g i x| ≤ Cf * Real.exp (η i * x) + Cg * Real.exp (η i * x) := add_le_add hfx hgx
      _ ≤ (max Cf 0) * Real.exp (η i * x) + (max Cg 0) * Real.exp (η i * x) :=
          add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) hexp_nn)
            (mul_le_mul_of_nonneg_right (le_max_left _ _) hexp_nn)
      _ ≤ Ci * Real.exp (η i * x) := by
          dsimp [Ci]
          nlinarith [hexp_nn]
  choose C_fn hC_fn_pos hC_ev using heach
  let C₀ : ℝ := Finset.univ.sup' Finset.univ_nonempty C_fn
  have hC₀_pos : 0 < C₀ := by
    obtain ⟨i₀, -, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty C_fn
    dsimp only [C₀]
    rw [hi₀]
    exact hC_fn_pos i₀
  have hev_all : ∀ᶠ x in Filter.atBot,
      x ≤ (0 : ℝ) ∧ ∀ i : Fin N, |f i x| + |g i x| ≤ C₀ * Real.exp (η i * x) := by
    refine (eventually_le_atBot (0 : ℝ)).and (Filter.eventually_all.mpr fun i ↦ ?_)
    filter_upwards [hC_ev i] with x hx
    exact hx.trans (mul_le_mul_of_nonneg_right (Finset.le_sup' C_fn (Finset.mem_univ i))
      (Real.exp_pos _).le)
  obtain ⟨R₀, hR₀⟩ := Filter.eventually_atBot.mp hev_all
  exact ⟨R₀, (hR₀ R₀ le_rfl).1, C₀, hC₀_pos, fun i x hx ↦ (hR₀ x hx.le).2 i⟩

/-- **Complete classification of $H^1(\mathbb{R})^N$ solutions in the distinct-parameter case**:
for $\mu_1 < \mu_2 < \cdots < \mu_N < 0$, every weak solution $u \in (H^1(\mathbb{R}) \setminus
\{0\})^N$ of the $N$-component cubic NLS system agrees with `detSolH1 μ a` for some
$a \in (\mathbb{R} \setminus \{0\})^N$. -/
theorem exists_detSolH1_of_isNLSSolution {N : ℕ} {μ : Fin N → ℝ}
    (hμ_mono : StrictMono μ) (hμ_neg : ∀ i : Fin N, μ i < 0)
    {u : H1RN N} (hu : IsNLSSolution μ u) (hne : ∀ i : Fin N, u i ≠ 0) :
    ∃ a : Fin N → ℝ, (∀ i : Fin N, a i ≠ 0) ∧ u = detSolH1 μ a := by
  by_cases hN : N = 0
  · subst hN
    exact ⟨Fin.elim0, fun i ↦ Fin.elim0 i, funext fun i ↦ Fin.elim0 i⟩
  have hN_ne : NeZero N := ⟨hN⟩
  choose a ha_spec using fun i : Fin N ↦ exists_left_asymptotic_nls hμ_neg hu i
  have ha : ∀ i : Fin N, a i ≠ 0 := fun i ↦ (ha_spec i).2.2 (hne i)
  refine ⟨a, ha, ?_⟩
  let η : Fin N → ℝ := spectralRate μ
  let η_star : ℝ := Finset.univ.inf' Finset.univ_nonempty η
  have hη_pos : ∀ i : Fin N, 0 < η i := spectralRate_pos hμ_neg
  have hη_star_le : ∀ i : Fin N, η_star ≤ η i := fun i ↦ Finset.inf'_le η (Finset.mem_univ i)
  let z : Fin N → ℝ → ℝ := fun i x ↦ h1Rep (u i) x - detSolProfile μ a i x
  let F : Fin N → ℝ → ℝ := fun i x ↦
    -2 * (nlsDensity (fun j ↦ h1Rep (u j)) x * h1Rep (u i) x -
      nlsDensity (detSolProfile μ a) x * detSolProfile μ a i x)
  have hu_c2 : ∀ i : Fin N, ContDiff ℝ 2 (h1Rep (u i)) :=
    fun i ↦ (hu.contDiff_h1Rep i).of_le (by simp)
  have hU_c2 : ∀ i : Fin N, ContDiff ℝ 2 (detSolProfile μ a i) :=
    fun i ↦ (contDiff_detSolProfile a hμ_neg i).of_le (by simp)
  have hz_c2 : ∀ i : Fin N, ContDiff ℝ 2 (z i) := fun i ↦ (hu_c2 i).sub (hU_c2 i)
  have hz_o : ∀ i : Fin N, z i =o[Filter.atBot] fun x ↦ Real.exp (η i * x) := fun i ↦ by
    have hdiff := (ha_spec i).1.sub (detSolProfile_left_asymptotic (a := a) hμ_neg i)
    refine hdiff.congr' (Eventually.of_forall fun x ↦ ?_) EventuallyEq.rfl
    dsimp only [z, η]
    ring
  have hu_O : ∀ i : Fin N, h1Rep (u i) =O[Filter.atBot] fun x ↦ Real.exp (η i * x) := fun i ↦
    ((ha_spec i).1.isBigO.add ((isBigO_refl _ Filter.atBot).const_mul_left (a i))).congr'
      (Eventually.of_forall fun x ↦ by dsimp only [η]; ring) EventuallyEq.rfl
  obtain ⟨R₀, hR₀_nonpos, C₀, hC₀_pos, hbd⟩ := exp_bound_of_isBigO_fin hu_O
    (fun i ↦ detSolProfile_isBigO_exp_atBot hμ_neg i)
  have hz_h1 : ∀ i : Fin N, MemH1Left R₀ (z i) := fun i ↦
    memH1Left_diff_of_c2_memLp R₀ (hu_c2 i) (hU_c2 i) (memLp_two_h1Rep (u i))
      (memLp_two_detSolProfile hμ_mono hμ_neg ha i)
      (memLp_two_deriv_h1Rep_of_contDiff ((hu_c2 i).of_le (by norm_num)))
      (memLp_two_deriv_detSolProfile hμ_mono hμ_neg ha i)
  have hF_cont : ∀ i : Fin N, ContinuousOn (F i) (Set.Iio R₀) := fun i ↦ by
    have hS1 : Continuous (nlsDensity (fun j ↦ h1Rep (u j))) := continuous_nlsDensity_h1Rep u
    have hS2 : Continuous (nlsDensity (detSolProfile μ a)) := by
      rw [show nlsDensity (detSolProfile μ a) = fun x ↦ ∑ j : Fin N, (detSolProfile μ a j x) ^ 2
        from funext (nlsDensity_apply (detSolProfile μ a))]
      exact continuous_finsetSum Finset.univ fun j _ ↦
        (contDiff_detSolProfile a hμ_neg j).continuous.pow 2
    have hUi : Continuous (detSolProfile μ a i) := (contDiff_detSolProfile a hμ_neg i).continuous
    have hui : Continuous (h1Rep (u i)) := continuous_h1Rep (u i)
    exact ((continuous_const.mul ((hS1.mul hui).sub (hS2.mul hUi)))).continuousOn
  have hode : ∀ i : Fin N, ∀ x : ℝ,
      iteratedDeriv 2 (z i) x - (η i) ^ 2 * z i x = F i x := fun i x ↦ by
    have h1 := hu.isClassicalNLSSolution_h1Rep.deriv_deriv_eq i x
    have h2 := (isClassicalNLSSolution_detSolProfile a hμ_neg).deriv_deriv_eq i x
    dsimp only [z]
    rw [iteratedDeriv_two_sub (hu_c2 i) (hU_c2 i) x, iteratedDeriv_succ, iteratedDeriv_one,
      iteratedDeriv_succ, iteratedDeriv_one, h1, h2, spectralRate_sq hμ_neg i]
    dsimp only [F]
    ring
  let C : ℝ := 4 * (N : ℝ) * C₀ ^ 2
  have hC_pos : 0 < C := by
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
    positivity
  have hF_bound : ∀ i : Fin N, ∀ x ∈ Set.Iio R₀,
      |F i x| ≤
        C * Real.exp ((η i + 2 * Finset.univ.inf' Finset.univ_nonempty η) * x) *
          Finset.univ.sup' Finset.univ_nonempty (fun j ↦ Real.exp (-η j * x) * |z j x|) := by
    intro i x hx
    have hx_neg : x ≤ 0 := hx.le.trans hR₀_nonpos
    let Z : ℝ :=
      Finset.univ.sup' Finset.univ_nonempty (fun j ↦ Real.exp (-η j * x) * |z j x|)
    have hZ_nonneg : 0 ≤ Z := by
      have h0 : 0 ≤ Real.exp (-η i * x) * |z i x| := by positivity
      exact h0.trans (Finset.le_sup' (fun j ↦ Real.exp (-η j * x) * |z j x|) (Finset.mem_univ i))
    have hz_le : ∀ j : Fin N, |z j x| ≤ Real.exp (η j * x) * Z := fun j ↦ by
      have hle : Real.exp (-η j * x) * |z j x| ≤ Z :=
        Finset.le_sup' (fun k ↦ Real.exp (-η k * x) * |z k x|) (Finset.mem_univ j)
      have hm := mul_le_mul_of_nonneg_left hle (Real.exp_pos (η j * x)).le
      have hc : Real.exp (η j * x) * (Real.exp (-η j * x) * |z j x|) = |z j x| := by
        rw [← mul_assoc, ← Real.exp_add]; simp
      linarith
    have hexp_2star : ∀ j : Fin N, Real.exp (2 * η j * x) ≤ Real.exp (2 * η_star * x) :=
      fun j ↦ Real.exp_le_exp.mpr (by nlinarith [hη_star_le j])
    have hSu_le : nlsDensity (fun j ↦ h1Rep (u j)) x ≤
        (N : ℝ) * C₀ ^ 2 * Real.exp (2 * η_star * x) := by
      rw [nlsDensity_apply]
      calc
        ∑ j : Fin N, (h1Rep (u j) x) ^ 2
          ≤ ∑ j : Fin N, C₀ ^ 2 * Real.exp (2 * η_star * x) := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            have huj : |h1Rep (u j) x| ≤ C₀ * Real.exp (η j * x) :=
              le_trans (le_add_of_nonneg_right (abs_nonneg _)) (hbd j x hx)
            have hsq : (h1Rep (u j) x) ^ 2 ≤ (C₀ * Real.exp (η j * x)) ^ 2 := by
              rw [← sq_abs (h1Rep (u j) x)]
              exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr huj
            calc
              (h1Rep (u j) x) ^ 2 ≤ C₀ ^ 2 * Real.exp (2 * η j * x) := by
                refine hsq.trans_eq ?_
                rw [mul_pow, ← Real.exp_nat_mul]
                congr 2; push_cast; ring
              _ ≤ C₀ ^ 2 * Real.exp (2 * η_star * x) :=
                mul_le_mul_of_nonneg_left (hexp_2star j) (sq_nonneg _)
        _ = (N : ℝ) * C₀ ^ 2 * Real.exp (2 * η_star * x) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have hU_le : |detSolProfile μ a i x| ≤ C₀ * Real.exp (η i * x) :=
      le_trans (le_add_of_nonneg_left (abs_nonneg _)) (hbd i x hx)
    have hcross_le :
        ∑ j : Fin N, |h1Rep (u j) x + detSolProfile μ a j x| * |z j x| ≤
          (N : ℝ) * C₀ * Real.exp (2 * η_star * x) * Z := by
      calc
        ∑ j : Fin N, |h1Rep (u j) x + detSolProfile μ a j x| * |z j x|
          ≤ ∑ j : Fin N, C₀ * Real.exp (2 * η_star * x) * Z := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            have hsum_j : |h1Rep (u j) x + detSolProfile μ a j x| ≤
                C₀ * Real.exp (η j * x) :=
              (abs_add_le _ _).trans (hbd j x hx)
            calc
              |h1Rep (u j) x + detSolProfile μ a j x| * |z j x|
                ≤ (C₀ * Real.exp (η j * x)) * (Real.exp (η j * x) * Z) :=
                  mul_le_mul hsum_j (hz_le j) (abs_nonneg _)
                    (mul_nonneg hC₀_pos.le (Real.exp_pos _).le)
              _ = C₀ * Real.exp (2 * η j * x) * Z := by
                  rw [mul_assoc, ← mul_assoc (Real.exp _), ← Real.exp_add,
                    show η j * x + η j * x = 2 * η j * x by ring]
                  ring
              _ ≤ C₀ * Real.exp (2 * η_star * x) * Z :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left (hexp_2star j) hC₀_pos.le) hZ_nonneg
        _ = (N : ℝ) * C₀ * Real.exp (2 * η_star * x) * Z := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have hF_split : F i x = -2 * (nlsDensity (fun j ↦ h1Rep (u j)) x * z i x +
        (∑ j : Fin N, (h1Rep (u j) x + detSolProfile μ a j x) * z j x) *
          detSolProfile μ a i x) := by
      have hS_sub : nlsDensity (fun j ↦ h1Rep (u j)) x - nlsDensity (detSolProfile μ a) x =
          ∑ j : Fin N, (h1Rep (u j) x + detSolProfile μ a j x) * z j x := by
        rw [nlsDensity_apply, nlsDensity_apply, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp only [z]; ring
      dsimp only [F, z]
      calc
        -2 * (nlsDensity (fun j ↦ h1Rep (u j)) x * h1Rep (u i) x -
            nlsDensity (detSolProfile μ a) x * detSolProfile μ a i x)
          = -2 * (nlsDensity (fun j ↦ h1Rep (u j)) x * (h1Rep (u i) x - detSolProfile μ a i x) +
              (nlsDensity (fun j ↦ h1Rep (u j)) x - nlsDensity (detSolProfile μ a) x) *
                detSolProfile μ a i x) := by ring
        _ = _ := by rw [hS_sub]
    have htri : |F i x| ≤
        2 * (nlsDensity (fun j ↦ h1Rep (u j)) x * |z i x| +
          (∑ j : Fin N, |h1Rep (u j) x + detSolProfile μ a j x| * |z j x|) *
            |detSolProfile μ a i x|) := by
      rw [hF_split, abs_mul, show |(-2 : ℝ)| = 2 by norm_num]
      refine mul_le_mul_of_nonneg_left ?_ zero_le_two
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_of_nonneg (nlsDensity_nonneg _ x)]
      · rw [abs_mul]
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        exact Finset.sum_le_sum fun j _ ↦ by rw [abs_mul]
    have ht1 : nlsDensity (fun j ↦ h1Rep (u j)) x * |z i x| ≤
        (N : ℝ) * C₀ ^ 2 * Real.exp ((η i + 2 * η_star) * x) * Z := by
      calc
        nlsDensity (fun j ↦ h1Rep (u j)) x * |z i x|
          ≤ ((N : ℝ) * C₀ ^ 2 * Real.exp (2 * η_star * x)) * (Real.exp (η i * x) * Z) :=
            mul_le_mul hSu_le (hz_le i) (abs_nonneg _) (by positivity)
        _ = (N : ℝ) * C₀ ^ 2 * (Real.exp (η i * x) * Real.exp (2 * η_star * x)) * Z := by ring
        _ = (N : ℝ) * C₀ ^ 2 * Real.exp ((η i + 2 * η_star) * x) * Z := by
            rw [← Real.exp_add, show η i * x + 2 * η_star * x = (η i + 2 * η_star) * x by ring]
    have ht2 : (∑ j : Fin N, |h1Rep (u j) x + detSolProfile μ a j x| * |z j x|) *
          |detSolProfile μ a i x| ≤
        (N : ℝ) * C₀ ^ 2 * Real.exp ((η i + 2 * η_star) * x) * Z := by
      calc
        (∑ j : Fin N, |h1Rep (u j) x + detSolProfile μ a j x| * |z j x|) *
            |detSolProfile μ a i x|
          ≤ ((N : ℝ) * C₀ * Real.exp (2 * η_star * x) * Z) * (C₀ * Real.exp (η i * x)) :=
            mul_le_mul hcross_le hU_le (abs_nonneg _) (by positivity)
        _ = (N : ℝ) * C₀ ^ 2 * Real.exp ((η i + 2 * η_star) * x) * Z := by
            rw [show ((N : ℝ) * C₀ * Real.exp (2 * η_star * x) * Z) *
                  (C₀ * Real.exp (η i * x)) =
                (N : ℝ) * C₀ ^ 2 * (Real.exp (η i * x) * Real.exp (2 * η_star * x)) * Z by ring,
              ← Real.exp_add,
              show η i * x + 2 * η_star * x = (η i + 2 * η_star) * x by ring]
    calc
      |F i x| ≤ 2 * ((N : ℝ) * C₀ ^ 2 * Real.exp ((η i + 2 * η_star) * x) * Z +
          (N : ℝ) * C₀ ^ 2 * Real.exp ((η i + 2 * η_star) * x) * Z) :=
        htri.trans (mul_le_mul_of_nonneg_left (add_le_add ht1 ht2) zero_le_two)
      _ = C * Real.exp ((η i + 2 * η_star) * x) * Z := by dsimp [C]; ring
  obtain ⟨R, -, hz_left_zero⟩ := exists_eq_zero_on_Iio_of_exp_bound_min_max hη_pos hC_pos hz_h1
    (fun i ↦ (hz_c2 i).contDiffOn) hF_cont (fun i x hx ↦ hode i x) hz_o hF_bound
  let A : Fin N → Fin N → ℝ → ℝ := fun i j x ↦
    (if i = j then (η i) ^ 2 - 2 * nlsDensity (fun m ↦ h1Rep (u m)) x else 0) -
      2 * detSolProfile μ a i x * (h1Rep (u j) x + detSolProfile μ a j x)
  have hA_cont : ∀ i j : Fin N, Continuous (A i j) := fun i j ↦ by
    have hdiag : Continuous (fun x ↦
        if i = j then (η i) ^ 2 - 2 * nlsDensity (fun m ↦ h1Rep (u m)) x else 0) := by
      by_cases hij : i = j
      · simp only [hij, ↓reduceIte]
        exact continuous_const.sub (continuous_const.mul (continuous_nlsDensity_h1Rep u))
      · simp only [hij, ↓reduceIte]
        exact continuous_const
    exact hdiag.sub ((continuous_const.mul (contDiff_detSolProfile a hμ_neg i).continuous).mul
      ((continuous_h1Rep (u j)).add (contDiff_detSolProfile a hμ_neg j).continuous))
  have hz_sys : ∀ i : Fin N, ∀ x : ℝ,
      iteratedDeriv 2 (z i) x = ∑ j : Fin N, A i j x * z j x := fun i x ↦ by
    have hi := hode i x
    have hS_sub : nlsDensity (fun m ↦ h1Rep (u m)) x - nlsDensity (detSolProfile μ a) x =
        ∑ j : Fin N, (h1Rep (u j) x + detSolProfile μ a j x) * z j x := by
      rw [nlsDensity_apply, nlsDensity_apply, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [z]; ring
    have hsumA : ∑ j : Fin N, A i j x * z j x =
        ((η i) ^ 2 - 2 * nlsDensity (fun m ↦ h1Rep (u m)) x) * z i x -
          2 * detSolProfile μ a i x *
            ∑ j : Fin N, (h1Rep (u j) x + detSolProfile μ a j x) * z j x := by
      have hsplit : ∀ j : Fin N, A i j x * z j x =
          (if i = j then ((η i) ^ 2 - 2 * nlsDensity (fun m ↦ h1Rep (u m)) x) * z j x else 0) -
            2 * detSolProfile μ a i x * ((h1Rep (u j) x + detSolProfile μ a j x) * z j x) := by
        intro j
        dsimp only [A]
        by_cases hij : i = j <;> simp [hij] <;> ring
      simp_rw [hsplit, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [hji.symm]
      · simp
    rw [hsumA, ← hS_sub]
    dsimp only [F, z] at hi
    linarith
  have hz_all : ∀ i x, z i x = 0 :=
    cauchy_uniqueness_at_left_zero hA_cont hz_c2 hz_sys hz_left_zero
  funext i
  refine h1_ext fun x ↦ ?_
  rw [h1Rep_detSolH1 hμ_mono hμ_neg ha i]
  exact sub_eq_zero.mp (hz_all i x)

/-- Pointwise determinant-ratio classification formula for weak $H^1(\mathbb{R})^N$ cubic NLS
solutions with nonzero components and $\mu_1 < \mu_2 < \cdots < \mu_N < 0$. -/
theorem exists_detSolProfile_of_isNLSSolution {N : ℕ} {μ : Fin N → ℝ}
    (hμ_mono : StrictMono μ) (hμ_neg : ∀ i : Fin N, μ i < 0)
    {u : H1RN N} (hu : IsNLSSolution μ u) (hne : ∀ i : Fin N, u i ≠ 0) :
    ∃ a : Fin N → ℝ, (∀ i : Fin N, a i ≠ 0) ∧
      ∀ i : Fin N, ∀ x : ℝ,
        h1Rep (u i) x =
          a i * Real.exp (spectralRate μ i * x) *
            (1 + solitonDiagB μ i * solitonMatrix μ a x).det /
              (1 + solitonMatrix μ a x).det := by
  obtain ⟨a, ha, rfl⟩ := exists_detSolH1_of_isNLSSolution hμ_mono hμ_neg hu hne
  refine ⟨a, ha, fun i x ↦ ?_⟩
  rw [h1Rep_detSolH1 hμ_mono hμ_neg ha i, detSolProfile_apply, detNumer_apply, detDenom_apply]

/-- Injectivity of the determinant soliton parametrization `detSolH1 μ` on
$(\mathbb{R} \setminus \{0\})^N$ when $\mu_1 < \mu_2 < \cdots < \mu_N < 0$, established by
comparing leading left-tail exponential coefficients at $-\infty$. -/
theorem detSolH1_injective {N : ℕ} {μ a b : Fin N → ℝ}
    (hμ_mono : StrictMono μ) (hμ_neg : ∀ i : Fin N, μ i < 0)
    (ha : ∀ i : Fin N, a i ≠ 0) (hb : ∀ i : Fin N, b i ≠ 0)
    (h : detSolH1 μ a = detSolH1 μ b) : a = b := by
  ext i
  have hrep : detSolProfile μ a i = detSolProfile μ b i := by
    rw [← h1Rep_detSolH1 hμ_mono hμ_neg ha i, ← h1Rep_detSolH1 hμ_mono hμ_neg hb i, h]
  have hasymp_a := detSolProfile_left_asymptotic (a := a) hμ_neg i
  have hasymp_b := detSolProfile_left_asymptotic (a := b) hμ_neg i
  rw [hrep] at hasymp_a
  exact left_asymptotic_coeff_unique hasymp_a hasymp_b

/-- One-to-one determinant parametrization of all weak $H^1(\mathbb{R})^N$ solutions with nonzero
components in the distinct-parameter regime $\mu_1 < \mu_2 < \cdots < \mu_N < 0$. -/
theorem existsUnique_detSolH1_of_isNLSSolution {N : ℕ} {μ : Fin N → ℝ}
    (hμ_mono : StrictMono μ) (hμ_neg : ∀ i : Fin N, μ i < 0)
    {u : H1RN N} (hu : IsNLSSolution μ u) (hne : ∀ i : Fin N, u i ≠ 0) :
    ∃! a : Fin N → ℝ, (∀ i : Fin N, a i ≠ 0) ∧ u = detSolH1 μ a := by
  obtain ⟨a, ha, rfl⟩ := exists_detSolH1_of_isNLSSolution hμ_mono hμ_neg hu hne
  exact ⟨a, ⟨ha, rfl⟩, fun b ⟨hb, hba⟩ ↦
    (detSolH1_injective hμ_mono hμ_neg ha hb hba).symm⟩

/-! ### Section 3: Nondegeneracy of the linearized operator around `detSolH1` -/

/-- Exact kernel characterization for the linearized operator around `detSolH1 μ a`:
$\ker_{H^1(\mathbb{R})^N} \mathcal{L}_{U^a} =
\mathrm{span}\{\partial_{a_1} U^a, \dots, \partial_{a_N} U^a\}$. -/
theorem h1KernelSubmodule_detSolH1_eq_span {N : ℕ} {μ a : Fin N → ℝ}
    (hμ_mono : StrictMono μ) (hμ_neg : ∀ i : Fin N, μ i < 0) (ha : ∀ i : Fin N, a i ≠ 0) :
    h1KernelSubmodule μ (detSolH1 μ a) = Submodule.span ℝ (Set.range (detSolParamDerivH1 μ a)) := by
  refine le_antisymm ?_ ?_
  · intro φ hφ
    by_cases hN : N = 0
    · subst hN
      have h0 : φ = 0 := funext fun i ↦ Fin.elim0 i
      rw [h0]
      exact zero_mem _
    have hN_ne : NeZero N := ⟨hN⟩
    have hφ_ker : IsLinearizedKernel μ (detSolH1 μ a) φ :=
      mem_h1KernelSubmodule_iff.mp hφ
    have hU_sol : IsNLSSolution μ (detSolH1 μ a) :=
      isNLSSolution_detSolH1 hμ_mono hμ_neg ha
    have hφ_cinf : ∀ i : Fin N, ContDiff ℝ (⊤ : ℕ∞) (h1Rep (φ i)) :=
      hφ_ker.contDiff_top_of_isNLSSolution hU_sol
    have hφ_lin : ∀ i : Fin N, ∀ x : ℝ,
        linearizedOp μ (detSolProfile μ a) (fun j ↦ h1Rep (φ j)) i x = 0 := by
      have h := hφ_ker.contDiff_two_and_linearizedOp_eq_zero.2
      have hrep : (fun j ↦ h1Rep (detSolH1 μ a j)) = detSolProfile μ a := by
        ext j x; rw [h1Rep_detSolH1 hμ_mono hμ_neg ha j]
      rwa [hrep] at h
    let η : Fin N → ℝ := spectralRate μ
    let η_star : ℝ := Finset.univ.inf' Finset.univ_nonempty η
    have hη_pos : ∀ i : Fin N, 0 < η i := spectralRate_pos hμ_neg
    have hη_star_pos : 0 < η_star := by
      obtain ⟨i₀, -, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty η
      dsimp only [η_star]; rw [hi₀]; exact hη_pos i₀
    have hη_star_le : ∀ i : Fin N, η_star ≤ η i :=
      fun i ↦ Finset.inf'_le η (Finset.mem_univ i)
    let q : ℝ → ℝ := fun x ↦ -2 * nlsDensity (detSolProfile μ a) x
    have hq_eq : q = fun x ↦ -2 * nlsDensity (fun j ↦ h1Rep (detSolH1 μ a j)) x := by
      ext x
      simp only [q, nlsDensity_apply, h1Rep_detSolH1 hμ_mono hμ_neg ha]
    have hq_cont : Continuous q := by
      rw [hq_eq]
      exact continuous_const.mul (continuous_nlsDensity_h1Rep (detSolH1 μ a))
    have hq_int : Integrable q volume := by
      rw [hq_eq]
      exact (integrable_nlsDensity_h1Rep (detSolH1 μ a)).const_mul (-2)
    let h : Fin N → ℝ → ℝ := fun i x ↦
      -4 * detSolProfile μ a i x * ∑ j : Fin N, detSolProfile μ a j x * h1Rep (φ j) x
    have hh_cont : ∀ i : Fin N, Continuous (h i) := fun i ↦ by
      have hU : ∀ j : Fin N, Continuous (detSolProfile μ a j) :=
        fun j ↦ (contDiff_detSolProfile a hμ_neg j).continuous
      exact (continuous_const.mul (hU i)).mul
        (continuous_finsetSum Finset.univ fun j _ ↦ (hU j).mul (continuous_h1Rep (φ j)))
    have hU_star : ∀ j : Fin N,
        detSolProfile μ a j =O[Filter.atBot] fun x ↦ Real.exp (η_star * x) := fun j ↦ by
      refine (detSolProfile_isBigO_exp_atBot hμ_neg j).trans
        (IsBigO.of_bound 1 ?_)
      filter_upwards [eventually_le_atBot (0 : ℝ)] with x hx
      rw [one_mul, Real.norm_of_nonneg (Real.exp_pos _).le,
        Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.mpr (by nlinarith [hη_star_le j])
    have hh_decay : ∀ i : Fin N,
        h i =O[Filter.atBot] fun x ↦ Real.exp ((η i + η_star) * x) := fun i ↦ by
      have hsum_O : (fun x ↦ ∑ j : Fin N, detSolProfile μ a j x * h1Rep (φ j) x)
          =O[Filter.atBot] fun x ↦ Real.exp (η_star * x) := by
        refine isBigO_sum_fin fun j ↦ ?_
        have hφ_bd : h1Rep (φ j) =O[Filter.atBot] fun _ : ℝ ↦ (1 : ℝ) :=
          IsBigO.of_bound ‖h1RepBCF (φ j)‖ (Eventually.of_forall fun x ↦ by
            rw [Real.norm_eq_abs, norm_one, mul_one]
            exact abs_h1Rep_le_norm (φ j) x)
        simpa only [mul_one] using (hU_star j).mul hφ_bd
      have hUi_O : (fun x ↦ -4 * detSolProfile μ a i x) =O[Filter.atBot]
          fun x ↦ Real.exp (η i * x) :=
        (detSolProfile_isBigO_exp_atBot hμ_neg i).const_mul_left (-4)
      refine (hUi_O.mul hsum_O).congr' EventuallyEq.rfl (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [← Real.exp_add]
      congr 2
      ring
    have hasymp_φ : ∀ i : Fin N, ∃ b : ℝ,
        (fun x ↦ h1Rep (φ i) x - b * Real.exp (η i * x)) =o[Filter.atBot]
          fun x ↦ Real.exp (η i * x) := fun i ↦ by
      have hφi_c2 : ContDiff ℝ 2 (h1Rep (φ i)) := (hφ_cinf i).of_le (by simp)
      have hφi_h1 : MemH1Left 0 (h1Rep (φ i)) :=
        memH1Left_of_memLp_univ ((hφ_cinf i).of_le (by simp)) (memLp_two_h1Rep (φ i))
          (memLp_two_deriv_h1Rep_of_contDiff ((hφ_cinf i).of_le (by simp))) 0
      have hode_i : ∀ x ∈ Set.Iio (0 : ℝ),
          iteratedDeriv 2 (h1Rep (φ i)) x - (η i) ^ 2 * h1Rep (φ i) x =
            q x * h1Rep (φ i) x + h i x := fun x _ ↦ by
        have hx := hφ_lin i x
        rw [linearizedOp_apply] at hx
        dsimp only [q, h, η]
        rw [spectralRate_sq hμ_neg i]
        linarith
      obtain ⟨b, hb_o, -⟩ := exists_left_asymptotic_of_l1_perturbed (R := 0) (hη_pos i)
        hq_cont.continuousOn hq_int.integrableOn (hh_cont i).continuousOn hφi_h1
        hφi_c2.contDiffOn hode_i hη_star_pos (hh_decay i)
      exact ⟨b, hb_o⟩
    choose b hb_o using hasymp_φ
    let ψ : H1RN N := ∑ k : Fin N, b k • detSolParamDerivH1 μ a k
    have hψ_mem_span : ψ ∈ Submodule.span ℝ (Set.range (detSolParamDerivH1 μ a)) :=
      Submodule.sum_mem _ fun k _ ↦
        Submodule.smul_mem _ (b k) (Submodule.subset_span ⟨k, rfl⟩)
    have hψ_mem_ker : ψ ∈ h1KernelSubmodule μ (detSolH1 μ a) :=
      Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ (b k)
        (detSolParamDerivH1_mem_h1KernelSubmodule hμ_mono hμ_neg ha k)
    let z_h1 : H1RN N := φ - ψ
    have hz_mem_ker : z_h1 ∈ h1KernelSubmodule μ (detSolH1 μ a) :=
      Submodule.sub_mem _ hφ hψ_mem_ker
    have hz_ker : IsLinearizedKernel μ (detSolH1 μ a) z_h1 :=
      mem_h1KernelSubmodule_iff.mp hz_mem_ker
    let z : Fin N → ℝ → ℝ := fun i ↦ h1Rep (z_h1 i)
    have hz_c2 : ∀ i : Fin N, ContDiff ℝ 2 (z i) :=
      hz_ker.contDiff_two_and_linearizedOp_eq_zero.1
    have hz_lin : ∀ i : Fin N, ∀ x : ℝ,
        linearizedOp μ (detSolProfile μ a) z i x = 0 := by
      have h := hz_ker.contDiff_two_and_linearizedOp_eq_zero.2
      have hrep : (fun j ↦ h1Rep (detSolH1 μ a j)) = detSolProfile μ a := by
        ext j x; rw [h1Rep_detSolH1 hμ_mono hμ_neg ha j]
      rwa [hrep] at h
    have hψ_rep : ∀ i : Fin N, ∀ x : ℝ,
        h1Rep (ψ i) x = ∑ k : Fin N, b k * detSolParamDeriv μ a k i x := fun i x ↦ by
      have hsum_i : ψ i = ∑ k : Fin N, b k • detSolParamDerivH1 μ a k i := by
        dsimp only [ψ]
        simp only [Finset.sum_apply, Pi.smul_apply]
      rw [hsum_i, h1Rep_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [h1Rep_smul, Pi.smul_apply, smul_eq_mul, h1Rep_detSolParamDerivH1 hμ_mono hμ_neg ha k i]
    have hψ_o : ∀ i : Fin N,
        (fun x ↦ h1Rep (ψ i) x - b i * Real.exp (η i * x)) =o[Filter.atBot]
          fun x ↦ Real.exp (η i * x) := fun i ↦ by
      have hsum_o : (fun x ↦ ∑ k : Fin N,
            b k * (detSolParamDeriv μ a k i x -
              (if i = k then (1 : ℝ) else 0) * Real.exp (η i * x)))
          =o[Filter.atBot] fun x ↦ Real.exp (η i * x) :=
        isLittleO_sum_fin fun k ↦ (detSolParamDeriv_left_asymptotic hμ_neg ha k i).const_mul_left
          (b k)
      refine hsum_o.congr' (Eventually.of_forall fun x ↦ ?_) EventuallyEq.rfl
      dsimp only
      rw [hψ_rep i x]
      have hkron : ∑ k : Fin N, b k * ((if i = k then (1 : ℝ) else 0) * Real.exp (η i * x)) =
          b i * Real.exp (η i * x) := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro k _ hki; simp [hki.symm]
        · simp
      calc
        ∑ k : Fin N,
            b k * (detSolParamDeriv μ a k i x -
              (if i = k then (1 : ℝ) else 0) * Real.exp (η i * x))
          = (∑ k : Fin N, b k * detSolParamDeriv μ a k i x) -
              ∑ k : Fin N, b k * ((if i = k then (1 : ℝ) else 0) * Real.exp (η i * x)) := by
            simp_rw [mul_sub, Finset.sum_sub_distrib]
        _ = _ := by rw [hkron]
    have hz_o : ∀ i : Fin N, z i =o[Filter.atBot] fun x ↦ Real.exp (η i * x) := fun i ↦ by
      have hdiff := (hb_o i).sub (hψ_o i)
      refine hdiff.congr' (Eventually.of_forall fun x ↦ ?_) EventuallyEq.rfl
      have hsub_i : h1Rep (z_h1 i) x = h1Rep (φ i) x - h1Rep (ψ i) x := by
        change h1Rep ((φ - ψ) i) x = _
        rw [Pi.sub_apply, h1Rep_sub, Pi.sub_apply]
      dsimp only [z]
      rw [hsub_i]
      ring
    obtain ⟨R₀, hR₀_nonpos, C₀, hC₀_pos, hU_bd⟩ := exp_bound_of_isBigO_fin
      (fun i ↦ detSolProfile_isBigO_exp_atBot (a := a) hμ_neg i)
      (fun _ ↦ isBigO_zero _ Filter.atBot)
    have hz_h1_left : ∀ i : Fin N, MemH1Left R₀ (z i) := fun i ↦
      memH1Left_of_memLp_univ ((hz_c2 i).of_le (by norm_num)) (memLp_two_h1Rep (z_h1 i))
        (memLp_two_deriv_h1Rep_of_contDiff ((hz_c2 i).of_le (by norm_num))) R₀
    let F : Fin N → ℝ → ℝ := fun i x ↦
      q x * z i x - 4 * detSolProfile μ a i x * ∑ j : Fin N, detSolProfile μ a j x * z j x
    have hF_cont : ∀ i : Fin N, ContinuousOn (F i) (Set.Iio R₀) := fun i ↦
      ((hq_cont.mul (continuous_h1Rep (z_h1 i))).sub
        ((continuous_const.mul (contDiff_detSolProfile a hμ_neg i).continuous).mul
          (continuous_finsetSum Finset.univ fun j _ ↦
            (contDiff_detSolProfile a hμ_neg j).continuous.mul
              (continuous_h1Rep (z_h1 j))))).continuousOn
    have hode : ∀ i : Fin N, ∀ x : ℝ,
        iteratedDeriv 2 (z i) x - (η i) ^ 2 * z i x = F i x := fun i x ↦ by
      have hx := hz_lin i x
      rw [linearizedOp_apply] at hx
      dsimp only [F, q, η]
      rw [spectralRate_sq hμ_neg i]
      linarith
    let C : ℝ := 6 * (N : ℝ) * C₀ ^ 2
    have hC_pos : 0 < C := by
      have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
      positivity
    have hF_bound : ∀ i : Fin N, ∀ x ∈ Set.Iio R₀,
        |F i x| ≤
          C * Real.exp ((η i + 2 * Finset.univ.inf' Finset.univ_nonempty η) * x) *
            Finset.univ.sup' Finset.univ_nonempty (fun j ↦ Real.exp (-η j * x) * |z j x|) := by
      intro i x hx
      have hx_neg : x ≤ 0 := hx.le.trans hR₀_nonpos
      let Z : ℝ :=
        Finset.univ.sup' Finset.univ_nonempty (fun j ↦ Real.exp (-η j * x) * |z j x|)
      have hZ_nonneg : 0 ≤ Z := by
        have h0 : 0 ≤ Real.exp (-η i * x) * |z i x| := by positivity
        exact h0.trans (Finset.le_sup' (fun j ↦ Real.exp (-η j * x) * |z j x|) (Finset.mem_univ i))
      have hz_le : ∀ j : Fin N, |z j x| ≤ Real.exp (η j * x) * Z := fun j ↦ by
        have hle : Real.exp (-η j * x) * |z j x| ≤ Z :=
          Finset.le_sup' (fun k ↦ Real.exp (-η k * x) * |z k x|) (Finset.mem_univ j)
        have hm := mul_le_mul_of_nonneg_left hle (Real.exp_pos (η j * x)).le
        have hc : Real.exp (η j * x) * (Real.exp (-η j * x) * |z j x|) = |z j x| := by
          rw [← mul_assoc, ← Real.exp_add]; simp
        linarith
      have hexp_2star : ∀ j : Fin N, Real.exp (2 * η j * x) ≤ Real.exp (2 * η_star * x) :=
        fun j ↦ Real.exp_le_exp.mpr (by nlinarith [hη_star_le j])
      have hU_le : ∀ j : Fin N, |detSolProfile μ a j x| ≤ C₀ * Real.exp (η j * x) := fun j ↦
        le_trans (le_add_of_nonneg_right (abs_nonneg _)) (hU_bd j x hx)
      have hq_le : |q x| ≤ 2 * (N : ℝ) * C₀ ^ 2 * Real.exp (2 * η_star * x) := by
        dsimp only [q]
        rw [abs_mul, abs_neg, abs_of_pos zero_lt_two,
          abs_of_nonneg (nlsDensity_nonneg (detSolProfile μ a) x), nlsDensity_apply]
        calc
          2 * ∑ j : Fin N, (detSolProfile μ a j x) ^ 2
            ≤ 2 * ((N : ℝ) * C₀ ^ 2 * Real.exp (2 * η_star * x)) := by
              refine mul_le_mul_of_nonneg_left ?_ zero_le_two
              calc
                ∑ j : Fin N, (detSolProfile μ a j x) ^ 2
                  ≤ ∑ j : Fin N, C₀ ^ 2 * Real.exp (2 * η_star * x) := by
                    refine Finset.sum_le_sum fun j _ ↦ ?_
                    have hsq : (detSolProfile μ a j x) ^ 2 ≤ (C₀ * Real.exp (η j * x)) ^ 2 := by
                      rw [← sq_abs (detSolProfile μ a j x)]
                      exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr (hU_le j)
                    calc
                      (detSolProfile μ a j x) ^ 2 ≤ C₀ ^ 2 * Real.exp (2 * η j * x) := by
                        refine hsq.trans_eq ?_
                        rw [mul_pow, ← Real.exp_nat_mul]
                        congr 2; push_cast; ring
                      _ ≤ C₀ ^ 2 * Real.exp (2 * η_star * x) :=
                        mul_le_mul_of_nonneg_left (hexp_2star j) (sq_nonneg _)
                _ = (N : ℝ) * C₀ ^ 2 * Real.exp (2 * η_star * x) := by
                    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
          _ = 2 * (N : ℝ) * C₀ ^ 2 * Real.exp (2 * η_star * x) := by ring
      have ht1 : |q x * z i x| ≤
          2 * (N : ℝ) * C₀ ^ 2 * Real.exp ((η i + 2 * η_star) * x) * Z := by
        rw [abs_mul]
        calc
          |q x| * |z i x| ≤
              (2 * (N : ℝ) * C₀ ^ 2 * Real.exp (2 * η_star * x)) * (Real.exp (η i * x) * Z) :=
            mul_le_mul hq_le (hz_le i) (abs_nonneg _) (by positivity)
          _ = 2 * (N : ℝ) * C₀ ^ 2 * Real.exp ((η i + 2 * η_star) * x) * Z := by
              rw [show (2 * (N : ℝ) * C₀ ^ 2 * Real.exp (2 * η_star * x)) *
                    (Real.exp (η i * x) * Z) =
                  2 * (N : ℝ) * C₀ ^ 2 * (Real.exp (η i * x) * Real.exp (2 * η_star * x)) * Z
                  by ring, ← Real.exp_add,
                show η i * x + 2 * η_star * x = (η i + 2 * η_star) * x by ring]
      have hsum_le : ∑ j : Fin N, |detSolProfile μ a j x * z j x| ≤
          (N : ℝ) * C₀ * Real.exp (2 * η_star * x) * Z := by
        calc
          ∑ j : Fin N, |detSolProfile μ a j x * z j x|
            ≤ ∑ j : Fin N, C₀ * Real.exp (2 * η_star * x) * Z := by
              refine Finset.sum_le_sum fun j _ ↦ ?_
              rw [abs_mul]
              calc
                |detSolProfile μ a j x| * |z j x|
                  ≤ (C₀ * Real.exp (η j * x)) * (Real.exp (η j * x) * Z) :=
                    mul_le_mul (hU_le j) (hz_le j) (abs_nonneg _)
                      (mul_nonneg hC₀_pos.le (Real.exp_pos _).le)
                _ = C₀ * Real.exp (2 * η j * x) * Z := by
                    rw [mul_assoc, ← mul_assoc (Real.exp _), ← Real.exp_add,
                      show η j * x + η j * x = 2 * η j * x by ring]
                    ring
                _ ≤ C₀ * Real.exp (2 * η_star * x) * Z :=
                    mul_le_mul_of_nonneg_right
                      (mul_le_mul_of_nonneg_left (hexp_2star j) hC₀_pos.le) hZ_nonneg
          _ = (N : ℝ) * C₀ * Real.exp (2 * η_star * x) * Z := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      have ht2 : |4 * detSolProfile μ a i x * ∑ j : Fin N, detSolProfile μ a j x * z j x| ≤
          4 * (N : ℝ) * C₀ ^ 2 * Real.exp ((η i + 2 * η_star) * x) * Z := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
        calc
          4 * |detSolProfile μ a i x| * |∑ j : Fin N, detSolProfile μ a j x * z j x|
            ≤ 4 * (C₀ * Real.exp (η i * x)) *
                ((N : ℝ) * C₀ * Real.exp (2 * η_star * x) * Z) := by
              refine mul_le_mul (mul_le_mul_of_nonneg_left (hU_le i) (by norm_num))
                ((Finset.abs_sum_le_sum_abs _ _).trans hsum_le) (abs_nonneg _) (by positivity)
          _ = 4 * (N : ℝ) * C₀ ^ 2 * Real.exp ((η i + 2 * η_star) * x) * Z := by
              rw [show 4 * (C₀ * Real.exp (η i * x)) *
                    ((N : ℝ) * C₀ * Real.exp (2 * η_star * x) * Z) =
                  4 * (N : ℝ) * C₀ ^ 2 * (Real.exp (η i * x) * Real.exp (2 * η_star * x)) * Z
                  by ring, ← Real.exp_add,
                show η i * x + 2 * η_star * x = (η i + 2 * η_star) * x by ring]
      calc
        |F i x| ≤ |q x * z i x| +
            |4 * detSolProfile μ a i x * ∑ j : Fin N, detSolProfile μ a j x * z j x| :=
          abs_sub _ _
        _ ≤ 2 * (N : ℝ) * C₀ ^ 2 * Real.exp ((η i + 2 * η_star) * x) * Z +
              4 * (N : ℝ) * C₀ ^ 2 * Real.exp ((η i + 2 * η_star) * x) * Z :=
          add_le_add ht1 ht2
        _ = C * Real.exp ((η i + 2 * η_star) * x) * Z := by dsimp [C]; ring
    obtain ⟨R, -, hz_left_zero⟩ := exists_eq_zero_on_Iio_of_exp_bound_min_max hη_pos hC_pos
      hz_h1_left (fun i ↦ (hz_c2 i).contDiffOn) hF_cont (fun i x _ ↦ hode i x) hz_o hF_bound
    let A : Fin N → Fin N → ℝ → ℝ := fun i j x ↦
      (if i = j then (η i) ^ 2 + q x else 0) - 4 * detSolProfile μ a i x * detSolProfile μ a j x
    have hA_cont : ∀ i j : Fin N, Continuous (A i j) := fun i j ↦ by
      have hdiag : Continuous (fun x ↦ if i = j then (η i) ^ 2 + q x else 0) := by
        by_cases hij : i = j
        · simp only [hij, ↓reduceIte]
          exact continuous_const.add hq_cont
        · simp only [hij, ↓reduceIte]
          exact continuous_const
      exact hdiag.sub ((continuous_const.mul (contDiff_detSolProfile a hμ_neg i).continuous).mul
        (contDiff_detSolProfile a hμ_neg j).continuous)
    have hz_sys : ∀ i : Fin N, ∀ x : ℝ,
        iteratedDeriv 2 (z i) x = ∑ j : Fin N, A i j x * z j x := fun i x ↦ by
      have hi := hode i x
      have hsumA : ∑ j : Fin N, A i j x * z j x =
          ((η i) ^ 2 + q x) * z i x -
            4 * detSolProfile μ a i x * ∑ j : Fin N, detSolProfile μ a j x * z j x := by
        have hsplit : ∀ j : Fin N, A i j x * z j x =
            (if i = j then ((η i) ^ 2 + q x) * z j x else 0) -
              4 * detSolProfile μ a i x * (detSolProfile μ a j x * z j x) := fun j ↦ by
          dsimp only [A]
          by_cases hij : i = j <;> simp [hij] <;> ring
        simp_rw [hsplit, Finset.sum_sub_distrib, Finset.mul_sum]
        congr 1
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji; simp [hji.symm]
        · simp
      rw [hsumA]
      dsimp only [F] at hi
      linarith
    have hz_all : ∀ i x, z i x = 0 :=
      cauchy_uniqueness_at_left_zero hA_cont hz_c2 hz_sys hz_left_zero
    have hz_eq0 : z_h1 = 0 := funext fun i ↦ h1Rep_eq_zero_iff.mp (funext (hz_all i))
    have hφ_eq : φ = ψ := sub_eq_zero.mp hz_eq0
    rwa [hφ_eq]
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨k, rfl⟩
    exact detSolParamDerivH1_mem_h1KernelSubmodule hμ_mono hμ_neg ha k

/-- Finite dimensionality of the linearized $H^1(\mathbb{R})^N$ kernel at `detSolH1 μ a`. -/
theorem finiteDimensional_h1KernelSubmodule_detSolH1 {N : ℕ} {μ a : Fin N → ℝ}
    (hμ_mono : StrictMono μ) (hμ_neg : ∀ i : Fin N, μ i < 0) (ha : ∀ i : Fin N, a i ≠ 0) :
    FiniteDimensional ℝ (h1KernelSubmodule μ (detSolH1 μ a)) := by
  rw [h1KernelSubmodule_detSolH1_eq_span hμ_mono hμ_neg ha]
  exact FiniteDimensional.span_of_finite ℝ (Set.finite_range _)

/-- Dimension formula $\dim \ker_{H^1(\mathbb{R})^N} \mathcal{L}_{U^a} = N$ for distinct
negative spectral parameters $\mu_1 < \dots < \mu_N < 0$. -/
theorem finrank_h1KernelSubmodule_detSolH1 {N : ℕ} {μ a : Fin N → ℝ}
    (hμ_mono : StrictMono μ) (hμ_neg : ∀ i : Fin N, μ i < 0) (ha : ∀ i : Fin N, a i ≠ 0) :
    Module.finrank ℝ (h1KernelSubmodule μ (detSolH1 μ a)) = N := by
  rw [h1KernelSubmodule_detSolH1_eq_span hμ_mono hμ_neg ha,
    finrank_span_eq_card (linearIndependent_detSolParamDerivH1 hμ_mono hμ_neg ha),
    Fintype.card_fin]

/-- **Nondegeneracy of the determinant soliton family in the distinct-parameter case**:
for $\mu_1 < \mu_2 < \cdots < \mu_N < 0$ and $a \in (\mathbb{R} \setminus \{0\})^N$,
$\dim \ker_{H^1(\mathbb{R})^N} \mathcal{L}_{U^a} = N$ and
$\ker_{H^1(\mathbb{R})^N} \mathcal{L}_{U^a} =
\mathrm{span}\{\partial_{a_1} U^a, \dots, \partial_{a_N} U^a\}$. -/
theorem nondegeneracy_detSolH1 {N : ℕ} {μ a : Fin N → ℝ}
    (hμ_mono : StrictMono μ) (hμ_neg : ∀ i : Fin N, μ i < 0) (ha : ∀ i : Fin N, a i ≠ 0) :
    Module.finrank ℝ (h1KernelSubmodule μ (detSolH1 μ a)) = N ∧
      h1KernelSubmodule μ (detSolH1 μ a) = Submodule.span ℝ (Set.range (detSolParamDerivH1 μ a)) :=
  ⟨finrank_h1KernelSubmodule_detSolH1 hμ_mono hμ_neg ha,
    h1KernelSubmodule_detSolH1_eq_span hμ_mono hμ_neg ha⟩

/-! ### Section 4: Spectral interpretation, orthogonality, and trace identities -/

/-- Reflectionless $N$-soliton Schrödinger potential $V_{\mathrm{pot}}^a(x) =
2 \sum_{j=1}^N (U_j^a(x))^2$. -/
def solitonPotential {N : ℕ} (μ a : Fin N → ℝ) (x : ℝ) : ℝ :=
  2 * ∑ j : Fin N, (detSolProfile μ a j x) ^ 2

/-- Definitional unfolding of `solitonPotential`. -/
theorem solitonPotential_def {N : ℕ} (μ a : Fin N → ℝ) (x : ℝ) :
    solitonPotential μ a x = 2 * ∑ j : Fin N, (detSolProfile μ a j x) ^ 2 := by
  rfl

@[simp, grind =]
theorem solitonPotential_apply {N : ℕ} (μ a : Fin N → ℝ) (x : ℝ) :
    solitonPotential μ a x = 2 * ∑ j : Fin N, (detSolProfile μ a j x) ^ 2 := by
  rfl

/-- Schrödinger eigenvalue equation $(-d^2/dx^2 - V_{\mathrm{pot}}^a) U_i^a = \mu_i U_i^a$
pointwise on $\mathbb{R}$ for every component $i$. -/
theorem detSolProfile_schrodinger_eq {N : ℕ} {μ a : Fin N → ℝ}
    (hμ_neg : ∀ k : Fin N, μ k < 0) (i : Fin N) (x : ℝ) :
    -iteratedDeriv 2 (detSolProfile μ a i) x - solitonPotential μ a x * detSolProfile μ a i x =
      μ i * detSolProfile μ a i x := by
  have hcl := (isClassicalNLSSolution_iff.mp
    (isClassicalNLSSolution_detSolProfile a hμ_neg)).2 i x
  rw [nlsDensity_apply] at hcl
  rw [solitonPotential_apply]
  exact hcl

private lemma tendsto_zero_of_sub_isLittleO_tendsto_zero {l : Filter ℝ} {f e : ℝ → ℝ} {c : ℝ}
    (he0 : Tendsto e l (𝓝 0)) (ho : (fun x ↦ f x - c * e x) =o[l] e) :
    Tendsto f l (𝓝 0) := by
  have hsub : Tendsto (fun x ↦ f x - c * e x) l (𝓝 0) := ho.isBigO.trans_tendsto he0
  have hadd := hsub.add (he0.const_mul c)
  simp only [mul_zero, add_zero] at hadd
  exact hadd.congr fun x ↦ by ring

private lemma tendsto_h1Rep_and_deriv_atBot {N : ℕ} {μ : Fin N → ℝ} {u : H1RN N}
    (hu : IsNLSSolution μ u) {k : Fin N} (hμk : μ k < 0) :
    Tendsto (h1Rep (u k)) Filter.atBot (𝓝 0) ∧
      Tendsto (deriv (h1Rep (u k))) Filter.atBot (𝓝 0) := by
  obtain ⟨a, ha_o, hda_o, -⟩ := exists_left_asymptotic_nls_component hu hμk
  have hη : 0 < spectralRate μ k := by
    rw [spectralRate_apply]
    exact Real.sqrt_pos.mpr (neg_pos.mpr hμk)
  have hexp0 : Tendsto (fun x ↦ Real.exp (spectralRate μ k * x)) Filter.atBot (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot hη)
  exact ⟨tendsto_zero_of_sub_isLittleO_tendsto_zero hexp0 ha_o,
    tendsto_zero_of_sub_isLittleO_tendsto_zero hexp0 hda_o⟩

private lemma tendsto_h1Rep_and_deriv_atTop {N : ℕ} {μ : Fin N → ℝ} {u : H1RN N}
    (hu : IsNLSSolution μ u) {k : Fin N} (hμk : μ k < 0) :
    Tendsto (h1Rep (u k)) Filter.atTop (𝓝 0) ∧
      Tendsto (deriv (h1Rep (u k))) Filter.atTop (𝓝 0) := by
  have hη : 0 < spectralRate μ k := by
    rw [spectralRate_apply]
    exact Real.sqrt_pos.mpr (neg_pos.mpr hμk)
  let q : ℝ → ℝ := fun x ↦ -2 * nlsDensity (fun j ↦ h1Rep (u j)) x
  have hq_cont : Continuous q := continuous_const.mul (continuous_nlsDensity_h1Rep u)
  have hq_int : Integrable q volume := (integrable_nlsDensity_h1Rep u).const_mul (-2)
  have hy_c2 : ContDiff ℝ 2 (h1Rep (u k)) := (hu.contDiff_h1Rep k).of_le (by simp)
  obtain ⟨a, ha_o, hda_o, -⟩ := exists_right_asymptotic_univ_homogeneous hη hq_cont hq_int
    hy_c2 (memLp_two_h1Rep (u k))
    (memLp_two_deriv_h1Rep_of_contDiff (hy_c2.of_le (by norm_num)))
    (nls_component_ode hu hμk)
  have hneg_bot : Tendsto (fun x : ℝ ↦ -spectralRate μ k * x) Filter.atTop Filter.atBot :=
    (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hη)).congr
      fun x ↦ (neg_mul (spectralRate μ k) x).symm
  have hexp0 : Tendsto (fun x ↦ Real.exp (-spectralRate μ k * x)) Filter.atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp hneg_bot
  have hda_o' : (fun x ↦ deriv (h1Rep (u k)) x -
      (-spectralRate μ k * a) * Real.exp (-spectralRate μ k * x)) =o[Filter.atTop]
      fun x ↦ Real.exp (-spectralRate μ k * x) := by
    refine hda_o.congr' (Eventually.of_forall fun x ↦ ?_) EventuallyEq.rfl
    ring
  exact ⟨tendsto_zero_of_sub_isLittleO_tendsto_zero hexp0 ha_o,
    tendsto_zero_of_sub_isLittleO_tendsto_zero hexp0 hda_o'⟩

/-- General $L^2(\mathbb{R})$ orthogonality for distinct negative spectral parameters: for any weak
$H^1(\mathbb{R})^N$ NLS solution `u`, any two components $i, j$ with $\mu_i, \mu_j < 0$ and
$\mu_i \neq \mu_j$ are $L^2(\mathbb{R})$-orthogonal. -/
theorem integral_mul_h1Rep_eq_zero_of_ne_spectral {N : ℕ} {μ : Fin N → ℝ} {u : H1RN N}
    (hu : IsNLSSolution μ u) {i j : Fin N}
    (hμi : μ i < 0) (hμj : μ j < 0) (hμ_ne : μ i ≠ μ j) :
    ∫ x : ℝ, h1Rep (u i) x * h1Rep (u j) x = 0 := by
  obtain ⟨hi_bot, hdi_bot⟩ := tendsto_h1Rep_and_deriv_atBot hu hμi
  obtain ⟨hj_bot, hdj_bot⟩ := tendsto_h1Rep_and_deriv_atBot hu hμj
  obtain ⟨hi_top, hdi_top⟩ := tendsto_h1Rep_and_deriv_atTop hu hμi
  obtain ⟨hj_top, hdj_top⟩ := tendsto_h1Rep_and_deriv_atTop hu hμj
  have hW_bot : Tendsto (nlsWronskian u i j) Filter.atBot (𝓝 0) := by
    have h := (hdi_bot.mul hj_bot).sub (hi_bot.mul hdj_bot)
    simp only [mul_zero, sub_self] at h
    exact h.congr fun x ↦ (nlsWronskian_def u i j x).symm
  have hW_top : Tendsto (nlsWronskian u i j) Filter.atTop (𝓝 0) := by
    have h := (hdi_top.mul hj_top).sub (hi_top.mul hdj_top)
    simp only [mul_zero, sub_self] at h
    exact h.congr fun x ↦ (nlsWronskian_def u i j x).symm
  have hderiv : ∀ x : ℝ,
      HasDerivAt (nlsWronskian u i j) ((μ j - μ i) * (h1Rep (u i) x * h1Rep (u j) x)) x :=
    fun x ↦ (hasDerivAt_nlsWronskian hu i j x).congr_deriv (by ring)
  have hint : Integrable (fun x ↦ (μ j - μ i) * (h1Rep (u i) x * h1Rep (u j) x)) volume :=
    (integrable_mul_h1Rep (u i) (u j)).const_mul (μ j - μ i)
  have hzero := MeasureTheory.integral_of_hasDerivAt_of_tendsto hderiv hint hW_bot hW_top
  rw [sub_self, integral_const_mul] at hzero
  exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hμ_ne.symm)

/-- $L^2(\mathbb{R})$ orthogonality $\int_{\mathbb{R}} U_i^a(x) U_j^a(x)\,dx = 0$ for distinct
components $i \neq j$ when $\mu_1 < \mu_2 < \cdots < \mu_N < 0$. -/
theorem integral_mul_detSolProfile_eq_zero_of_ne {N : ℕ} {μ a : Fin N → ℝ}
    (hμ_mono : StrictMono μ) (hμ_neg : ∀ k : Fin N, μ k < 0) (ha : ∀ k : Fin N, a k ≠ 0)
    {i j : Fin N} (hij : i ≠ j) :
    ∫ x : ℝ, detSolProfile μ a i x * detSolProfile μ a j x = 0 := by
  have h0 := integral_mul_h1Rep_eq_zero_of_ne_spectral
    (isNLSSolution_detSolH1 hμ_mono hμ_neg ha) (hμ_neg i) (hμ_neg j) (hμ_mono.injective.ne hij)
  simpa only [h1Rep_detSolH1 hμ_mono hμ_neg ha] using h0

/-- Exact $L^2(\mathbb{R})$-mass identity $\int_{\mathbb{R}} (U_i^a(x))^2\,dx = 2\eta_i$ for
every component of the determinant soliton solution when $\mu_1 < \dots < \mu_N < 0$. -/
theorem integral_sq_detSolProfile {N : ℕ} {μ a : Fin N → ℝ}
    (hμ_mono : StrictMono μ) (hμ_neg : ∀ k : Fin N, μ k < 0) (ha : ∀ k : Fin N, a k ≠ 0)
    (i : Fin N) :
    ∫ x : ℝ, (detSolProfile μ a i x) ^ 2 = 2 * spectralRate μ i := by
  have hmass := integral_sq_h1Rep_eq_two_sqrt_abs_of_distinct hμ_mono hμ_neg
    (isNLSSolution_detSolH1 hμ_mono hμ_neg ha)
    (fun k ↦ detSolH1_ne_zero hμ_mono hμ_neg ha k) i
  rwa [h1Rep_detSolH1 hμ_mono hμ_neg ha i, abs_of_neg (hμ_neg i), ← spectralRate_apply] at hmass

/-- Spectral trace identity $\sum_{i=1}^N \eta_i = \frac{1}{4}\int_{\mathbb{R}}
V_{\mathrm{pot}}^a(x)\,dx$. -/
theorem sum_spectralRate_eq_quarter_integral_solitonPotential {N : ℕ} {μ a : Fin N → ℝ}
    (hμ_mono : StrictMono μ) (hμ_neg : ∀ k : Fin N, μ k < 0) (ha : ∀ k : Fin N, a k ≠ 0) :
    ∑ i : Fin N, spectralRate μ i = (1 / 4 : ℝ) * ∫ x : ℝ, solitonPotential μ a x := by
  have hint : ∀ j : Fin N, Integrable (fun x : ℝ ↦ (detSolProfile μ a j x) ^ 2) volume :=
    fun j ↦ (memLp_two_detSolProfile hμ_mono hμ_neg ha j).integrable_sq
  have hpot : ∫ x : ℝ, solitonPotential μ a x =
      2 * ∑ j : Fin N, ∫ x : ℝ, (detSolProfile μ a j x) ^ 2 := by
    simp only [solitonPotential_apply]
    rw [integral_const_mul, integral_finsetSum Finset.univ fun j _ ↦ hint j]
  rw [hpot]
  have hsum : ∑ j : Fin N, ∫ x : ℝ, (detSolProfile μ a j x) ^ 2 =
      ∑ j : Fin N, 2 * spectralRate μ j :=
    Finset.sum_congr rfl fun j _ ↦ integral_sq_detSolProfile hμ_mono hμ_neg ha j
  rw [hsum, ← Finset.mul_sum]
  ring

/-- Spectral trace identity in $1/2$-power form:
$\sum_{i=1}^N |\mu_i|^{1/2} = \frac{1}{4}\int_{\mathbb{R}} V_{\mathrm{pot}}^a(x)\,dx$. -/
theorem sum_rpow_abs_eq_quarter_integral_solitonPotential {N : ℕ} {μ a : Fin N → ℝ}
    (hμ_mono : StrictMono μ) (hμ_neg : ∀ k : Fin N, μ k < 0) (ha : ∀ k : Fin N, a k ≠ 0) :
    ∑ i : Fin N, |μ i| ^ (1 / 2 : ℝ) = (1 / 4 : ℝ) * ∫ x : ℝ, solitonPotential μ a x := by
  have hsum : ∑ i : Fin N, |μ i| ^ (1 / 2 : ℝ) = ∑ i : Fin N, spectralRate μ i := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [abs_of_neg (hμ_neg i), ← Real.sqrt_eq_rpow, ← spectralRate_apply]
  rw [hsum]
  exact sum_spectralRate_eq_quarter_integral_solitonPotential hμ_mono hμ_neg ha

end Papers.arxiv_2606_16544
