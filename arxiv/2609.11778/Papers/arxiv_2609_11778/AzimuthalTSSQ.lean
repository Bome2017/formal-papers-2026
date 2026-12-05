module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: David Krantz, Pritpal Matharu, and
Anna-Karin Tornberg, "Tolerance-driven close evaluation of the Stokes double layer potential on
axisymmetric surfaces", arXiv:2609.11778 (v1), https://arxiv.org/abs/2609.11778v1.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2609_11778.AxisymmetricSurface
public import Papers.arxiv_2609_11778.LinePotentials

import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Azimuthal Singularity Swap Quadrature, Stabilized TSSQ, and Scaled Basis Integrals

General singularity swap quadrature (SSQ), standard Fourier azimuthal SSQ, stabilized
modified-Fourier azimuthal quadrature (TSSQ), and scaled basis integrals $\mu_k^p(\chi)$ in
Krantz, Matharu, and Tornberg (`arXiv:2609.11778v1`, Sections 4.2–4.3):

* **General SSQ**: `ssqNumerator`, exact swap identities, basis-span exactness, and uniform
  approximation error bound.
* **Azimuthal Fourier SSQ & Stabilized TSSQ**: axisymmetric ring specialization ($p = 5/2$),
  `azimuthalSwapDist`, `standardFourierBasisIntegral` ($S_k^{5/2}$), `modifiedFourierExpansion`
  with `modifiedFourierMode_self` and $F(\alpha) = a_0$, odd sine integral symmetry vanishing,
  `modifiedFourierBasisIntegral` ($\widetilde{S}_k^{5/2}$), and exact TSSQ integration.
* **Scaled Basis Integrals $\mu_k^p(\chi)$**: `scaledFourierBasisIntegral`, mode parity, positivity
  and $C^\infty$ smoothness on $(-1, 1)$, exact $S_k^{5/2}(\alpha + i\beta)$ scaling, and exact
  $\widetilde{S}_k^{5/2}(\alpha + i\beta)$ reduction to $\mu_k^{3/2}(\chi) - \mu_k^{5/2}(\chi)$.

## Source correspondence
* `\label{s:close_evaluation}`,
  `\eqref{eq:Issq}`–`\eqref{eq:modified_azimuthal_ssq}`, Remark 3
  (`\label{rem:stable_coeff_comp}`, `\eqref{eq:tssq_constant_coefficient}`), lines 1100–1178.
* `\label{ss:efficient_evaluation_azimuthal_ssq_weights}`,
  `\eqref{eq:scaled_fourier_basis_integrals}`, `\eqref{eq:fourier_basis_integral_scaling}`,
  lines 1183–1214.

## Formalization Notes
None.
-/

@[expose] public section

open scoped Interval
namespace Papers.arxiv_2609_11778

private lemma continuousOn_finset_sum_apply {ι X : Type*} [TopologicalSpace X] (s : Finset ι)
    {f : ι → X → ℝ} {u : Set X} (hf : ∀ k ∈ s, ContinuousOn (f k) u) :
    ContinuousOn (fun x ↦ ∑ k ∈ s, f k x) u := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousOn_const]
  | insert a t hat ih =>
    simp_rw [Finset.sum_insert hat]
    exact (hf a (Finset.mem_insert_self a t)).add (ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk))

private lemma intervalIntegrable_finset_sum_apply {ι E : Type*} [NormedAddCommGroup E]
    (s : Finset ι) {f : ι → ℝ → E} {a b : ℝ}
    (hf : ∀ k ∈ s, IntervalIntegrable (f k) MeasureTheory.volume a b) :
    IntervalIntegrable (fun t ↦ ∑ k ∈ s, f k t) MeasureTheory.volume a b := by
  convert IntervalIntegrable.sum s hf with t; exact (Finset.sum_apply t s f).symm

private lemma integral_finset_sum_apply {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) {f : ι → ℝ → E} {a b : ℝ}
    (hf : ∀ k ∈ s, IntervalIntegrable (f k) MeasureTheory.volume a b) :
    (∫ t in a..b, ∑ k ∈ s, f k t) = ∑ k ∈ s, ∫ t in a..b, f k t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i r hir ih =>
    simp_rw [Finset.sum_insert hir]
    rw [intervalIntegral.integral_add (hf i (Finset.mem_insert_self i r))
      (intervalIntegrable_finset_sum_apply r fun k hk ↦ hf k (Finset.mem_insert_of_mem hk)),
      ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk)]

private lemma periodic_shift_zero_two_pi {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : Function.Periodic f (2 * Real.pi)) (α : ℝ) :
    ∫ φ in (0 : ℝ)..(2 * Real.pi), f φ = ∫ t in (0 : ℝ)..(2 * Real.pi), f (t + α) := by
  have hper := hf.intervalIntegral_add_eq α 0
  rw [zero_add] at hper; rw [← hper, intervalIntegral.integral_comp_add_right]; congr 1 <;> ring

private lemma integral_zero_two_pi_reflect {u : ℝ → ℝ} (hu_cont : Continuous u) :
    (∫ t in (0 : ℝ)..(2 * Real.pi), u t) =
      (∫ t in (0 : ℝ)..Real.pi, u t) + ∫ t in (0 : ℝ)..Real.pi, u (2 * Real.pi - t) := by
  have hcomp : (∫ t in (0 : ℝ)..Real.pi, u (2 * Real.pi - t)) =
      ∫ t in (2 * Real.pi - Real.pi)..(2 * Real.pi - 0), u t :=
    intervalIntegral.integral_comp_sub_left u (2 * Real.pi)
  rw [sub_zero, show 2 * Real.pi - Real.pi = Real.pi by ring] at hcomp
  rw [hcomp, intervalIntegral.integral_add_adjacent_intervals
    (hu_cont.intervalIntegrable (μ := MeasureTheory.volume) 0 Real.pi)
    (hu_cont.intervalIntegrable (μ := MeasureTheory.volume) Real.pi (2 * Real.pi))]

private lemma integral_zero_two_pi_odd {u : ℝ → ℝ} (hu_cont : Continuous u)
    (hu_odd : ∀ t : ℝ, u (2 * Real.pi - t) = -u t) : (∫ t in (0 : ℝ)..(2 * Real.pi), u t) = 0 := by
  rw [integral_zero_two_pi_reflect hu_cont,
    intervalIntegral.integral_congr fun t _ ↦ hu_odd t, intervalIntegral.integral_neg,
    add_neg_cancel]

private lemma integral_zero_two_pi_even {w : ℝ → ℝ} (hw_cont : Continuous w)
    (hw_even : ∀ t : ℝ, w (2 * Real.pi - t) = w t) :
    (∫ t in (0 : ℝ)..(2 * Real.pi), w t) = 2 * ∫ t in (0 : ℝ)..Real.pi, w t := by
  rw [integral_zero_two_pi_reflect hw_cont,
    intervalIntegral.integral_congr fun t _ ↦ hw_even t, two_mul]

/-! ### 1. General singularity swap quadrature (SSQ) -/

/-- General SSQ swap numerator $F(t) = g(t) h(t)^{2p} / (R_{\vec{y}}^2(t, \vec{x}))^p$. -/
noncomputable def ssqNumerator (y : ℝ → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) (p : ℝ) (g h : ℝ → ℝ) (t : ℝ) : ℝ :=
  g t * (h t) ^ (2 * p) / (curveSqDist y x t) ^ p

theorem ssqNumerator_def (y : ℝ → EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 3))
    (p : ℝ) (g h : ℝ → ℝ) :
    ssqNumerator y x p g h = fun t ↦ g t * (h t) ^ (2 * p) / (curveSqDist y x t) ^ p := rfl
@[simp, grind =] theorem ssqNumerator_apply (y : ℝ → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) (p : ℝ) (g h : ℝ → ℝ) (t : ℝ) :
    ssqNumerator y x p g h t = g t * (h t) ^ (2 * p) / (curveSqDist y x t) ^ p := rfl

/-- Exact pointwise singularity-swap integrand identity $v_p(t) = F(t) / h(t)^{2p}$ (`0 < h t`). -/
theorem linePotentialIntegrand_eq_ssqNumerator_div (y : ℝ → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) (p : ℝ) (g : ℝ → ℝ) {h : ℝ → ℝ} {t : ℝ} (hh : 0 < h t) :
    linePotentialIntegrand y x p g t = ssqNumerator y x p g h t / (h t) ^ (2 * p) := by
  rw [linePotentialIntegrand_def, ssqNumerator_apply, div_right_comm,
    mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos hh (2 * p)).ne']

/-- Continuity of `ssqNumerator` on `s` when `x` lies off `y` and `0 < h t` on `s`. -/
theorem continuousOn_ssqNumerator {y : ℝ → EuclideanSpace ℝ (Fin 3)}
    {x : EuclideanSpace ℝ (Fin 3)} (p : ℝ) {g h : ℝ → ℝ} {s : Set ℝ} (hy : ContinuousOn y s)
    (hg : ContinuousOn g s) (hh : ContinuousOn h s) (hoff : ∀ t ∈ s, y t ≠ x)
    (hh_pos : ∀ t ∈ s, 0 < h t) : ContinuousOn (ssqNumerator y x p g h) s :=
  (continuousOn_linePotentialIntegrand p hy
    (hg.mul (hh.rpow_const fun t ht ↦ Or.inl (hh_pos t ht).ne')) hoff).congr fun _ _ ↦ rfl

/-- Exact singularity-swap integral identity on `a..b` whenever `0 < h t` on `Set.uIcc a b`. -/
theorem linePotentialIntegral_eq_integral_ssqNumerator_div {a b : ℝ}
    (y : ℝ → EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 3)) (p : ℝ) (g : ℝ → ℝ)
    {h : ℝ → ℝ} (hh_pos : ∀ t ∈ Set.uIcc a b, 0 < h t) :
    linePotentialIntegral a b y x p g = ∫ t in a..b, ssqNumerator y x p g h t / (h t) ^ (2 * p) :=
  (linePotentialIntegral_def a b y x p g).trans <| intervalIntegral.integral_congr fun t ht ↦
    linePotentialIntegrand_eq_ssqNumerator_div y x p g (hh_pos t ht)

/-- General SSQ basis integral $B_k^p = \int_a^b \psi(t) / h(t)^{2p}\,dt$. -/
noncomputable def ssqBasisIntegral (a b p : ℝ) (h ψ : ℝ → ℝ) : ℝ :=
  ∫ t in a..b, ψ t / (h t) ^ (2 * p)
theorem ssqBasisIntegral_def (a b p : ℝ) (h : ℝ → ℝ) :
    ssqBasisIntegral a b p h = fun ψ ↦ ∫ t in a..b, ψ t / (h t) ^ (2 * p) := rfl
@[simp, grind =] theorem ssqBasisIntegral_apply (a b p : ℝ) (h ψ : ℝ → ℝ) :
    ssqBasisIntegral a b p h ψ = ∫ t in a..b, ψ t / (h t) ^ (2 * p) := rfl

private lemma sum_ssqBasisIntegral_eq_integral {ι : Type*} [Fintype ι] {a b p : ℝ}
    {h : ℝ → ℝ} {c : ι → ℝ} {ψ : ι → ℝ → ℝ} (hh : ContinuousOn h (Set.uIcc a b))
    (hh_pos : ∀ t ∈ Set.uIcc a b, 0 < h t) (hψ : ∀ k : ι, ContinuousOn (ψ k) (Set.uIcc a b)) :
    ∑ k : ι, c k * ssqBasisIntegral a b p h (ψ k) =
      ∫ t in a..b, (∑ k : ι, c k * ψ k t) / (h t) ^ (2 * p) := by
  have hh_pow := hh.rpow_const (p := 2 * p) fun t ht ↦ Or.inl (hh_pos t ht).ne'
  have hint : ∀ k : ι,
      IntervalIntegrable (fun t ↦ c k * (ψ k t / (h t) ^ (2 * p))) MeasureTheory.volume a b :=
    fun k ↦ (continuousOn_const.mul ((hψ k).div hh_pow fun t ht ↦
      (Real.rpow_pos_of_pos (hh_pos t ht) (2 * p)).ne')).intervalIntegrable
  rw [show ∑ k : ι, c k * ssqBasisIntegral a b p h (ψ k) =
      ∑ k : ι, ∫ t in a..b, c k * (ψ k t / (h t) ^ (2 * p)) from Finset.sum_congr rfl fun k _ ↦ by
        rw [intervalIntegral.integral_const_mul, ssqBasisIntegral_apply],
    ← integral_finset_sum_apply Finset.univ fun k _ ↦ hint k]
  exact intervalIntegral.integral_congr fun t _ ↦ by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun k _ ↦ (mul_div_assoc (c k) _ _).symm

/-- Exactness of singularity swap quadrature when `ssqNumerator` lies in the basis span. -/
theorem linePotentialIntegral_eq_sum_ssqBasisIntegral {ι : Type*} [Fintype ι] {a b : ℝ}
    (y : ℝ → EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 3)) (p : ℝ) (g : ℝ → ℝ)
    {h : ℝ → ℝ} {c : ι → ℝ} {ψ : ι → ℝ → ℝ} (hh : ContinuousOn h (Set.uIcc a b))
    (hh_pos : ∀ t ∈ Set.uIcc a b, 0 < h t) (hψ : ∀ k : ι, ContinuousOn (ψ k) (Set.uIcc a b))
    (hexact : ∀ t ∈ Set.uIcc a b, ssqNumerator y x p g h t = ∑ k : ι, c k * ψ k t) :
    linePotentialIntegral a b y x p g = ∑ k : ι, c k * ssqBasisIntegral a b p h (ψ k) := by
  rw [linePotentialIntegral_eq_integral_ssqNumerator_div y x p g hh_pos,
    sum_ssqBasisIntegral_eq_integral hh hh_pos hψ]
  exact intervalIntegral.integral_congr fun t ht ↦ by rw [hexact t ht]

/-- **Uniform SSQ approximation error bound**: if `|ssqNumerator y x p g h t - ∑ k, c k * ψ k t|
≤ δ` on `[a, b]` (`a ≤ b`), then the SSQ quadrature error is bounded by
`δ * ∫ t in a..b, 1 / (h t) ^ (2 * p)`. -/
theorem abs_linePotentialIntegral_sub_sum_ssqBasisIntegral_le {ι : Type*} [Fintype ι]
    {a b δ : ℝ} (hab : a ≤ b) {y : ℝ → EuclideanSpace ℝ (Fin 3)}
    {x : EuclideanSpace ℝ (Fin 3)} (p : ℝ) {g h : ℝ → ℝ} {c : ι → ℝ} {ψ : ι → ℝ → ℝ}
    (hy : ContinuousOn y (Set.Icc a b)) (hg : ContinuousOn g (Set.Icc a b))
    (hh : ContinuousOn h (Set.Icc a b)) (hψ : ∀ k : ι, ContinuousOn (ψ k) (Set.Icc a b))
    (hoff : ∀ t ∈ Set.Icc a b, y t ≠ x) (hh_pos : ∀ t ∈ Set.Icc a b, 0 < h t)
    (hδ : ∀ t ∈ Set.Icc a b, |ssqNumerator y x p g h t - ∑ k : ι, c k * ψ k t| ≤ δ) :
    |linePotentialIntegral a b y x p g - ∑ k : ι, c k * ssqBasisIntegral a b p h (ψ k)| ≤
      δ * ∫ t in a..b, 1 / (h t) ^ (2 * p) := by
  have hu : Set.uIcc a b = Set.Icc a b := Set.uIcc_of_le hab
  have hh_pow := hh.rpow_const (p := 2 * p) fun t ht ↦ Or.inl (hh_pos t ht).ne'
  have hne : ∀ t ∈ Set.Icc a b, (h t) ^ (2 * p) ≠ 0 :=
    fun t ht ↦ (Real.rpow_pos_of_pos (hh_pos t ht) (2 * p)).ne'
  have hinv_cont : ContinuousOn (fun t ↦ 1 / (h t) ^ (2 * p)) (Set.Icc a b) :=
    continuousOn_const.div hh_pow hne
  have hF_cont := continuousOn_ssqNumerator p hy hg hh hoff hh_pos
  have hsum_cont : ContinuousOn (fun t ↦ ∑ k : ι, c k * ψ k t) (Set.Icc a b) :=
    continuousOn_finset_sum_apply Finset.univ fun k _ ↦ continuousOn_const.mul (hψ k)
  have happrox_cont : ContinuousOn (fun t ↦ (∑ k : ι, c k * ψ k t) / (h t) ^ (2 * p))
      (Set.Icc a b) := hsum_cont.div hh_pow hne
  have hdiff_eq : linePotentialIntegral a b y x p g -
      ∑ k : ι, c k * ssqBasisIntegral a b p h (ψ k) =
        ∫ t in a..b, (ssqNumerator y x p g h t - ∑ k : ι, c k * ψ k t) / (h t) ^ (2 * p) := by
    rw [linePotentialIntegral_def,
      sum_ssqBasisIntegral_eq_integral (hu ▸ hh) (hu ▸ hh_pos) (fun k ↦ hu ▸ hψ k),
      ← intervalIntegral.integral_sub
        (intervalIntegrable_linePotentialIntegrand p (hu ▸ hy) (hu ▸ hg) (hu ▸ hoff))
        (happrox_cont.intervalIntegrable_of_Icc hab)]
    exact intervalIntegral.integral_congr fun t ht ↦ by
      rw [hu] at ht; rw [linePotentialIntegrand_eq_ssqNumerator_div y x p g (hh_pos t ht), sub_div]
  have herr_cont : ContinuousOn
      (fun t ↦ |(ssqNumerator y x p g h t - ∑ k : ι, c k * ψ k t) / (h t) ^ (2 * p)|)
      (Set.Icc a b) := ((hF_cont.sub hsum_cont).div hh_pow hne).abs
  rw [hdiff_eq]
  refine (intervalIntegral.abs_integral_le_integral_abs hab).trans
    ((intervalIntegral.integral_mono_on hab (herr_cont.intervalIntegrable_of_Icc hab)
      ((continuousOn_const.mul hinv_cont).intervalIntegrable_of_Icc hab) fun t ht ↦ ?_).trans_eq
        (intervalIntegral.integral_const_mul _ _))
  have hpos := Real.rpow_pos_of_pos (hh_pos t ht) (2 * p)
  rw [Pi.mul_apply, abs_div, abs_of_pos hpos, mul_one_div]
  exact div_le_div_of_nonneg_right (hδ t ht) hpos.le

/-! ### 2. Azimuthal Fourier SSQ and stabilized modified-Fourier TSSQ -/

/-- Agreement of `curveSqDist` along `axisymmetricParam a c ϑ` with `surfaceSqDist`. -/
theorem curveSqDist_axisymmetricParam (a c : ℝ → ℝ) (ϑ : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) (φ : ℝ) :
    curveSqDist (axisymmetricParam a c ϑ) x φ = surfaceSqDist a c ϑ φ x := by
  rw [curveSqDist_eq_norm_sq, surfaceSqDist_eq_norm_sq]

/-- Azimuthal swap distance $h(\varphi, \varphi_0) = |e^{i\varphi} - e^{i\varphi_0}|$. -/
noncomputable def azimuthalSwapDist (φ₀ : ℂ) (φ : ℝ) : ℝ :=
  ‖Complex.exp (Complex.I * (φ : ℂ)) - Complex.exp (Complex.I * φ₀)‖

theorem azimuthalSwapDist_def (φ₀ : ℂ) : azimuthalSwapDist φ₀ =
    fun φ : ℝ ↦ ‖Complex.exp (Complex.I * (φ : ℂ)) - Complex.exp (Complex.I * φ₀)‖ := rfl
@[simp, grind =] theorem azimuthalSwapDist_apply (φ₀ : ℂ) (φ : ℝ) : azimuthalSwapDist φ₀ φ =
    ‖Complex.exp (Complex.I * (φ : ℂ)) - Complex.exp (Complex.I * φ₀)‖ := rfl

theorem azimuthalSwapDist_nonneg (φ₀ : ℂ) (φ : ℝ) : 0 ≤ azimuthalSwapDist φ₀ φ := norm_nonneg _
theorem continuous_azimuthalSwapDist (φ₀ : ℂ) : Continuous (azimuthalSwapDist φ₀) := by
  rw [azimuthalSwapDist_def]; fun_prop

/-- $2\pi$-periodicity of `azimuthalSwapDist φ₀`. -/
theorem azimuthalSwapDist_periodic (φ₀ : ℂ) :
    Function.Periodic (azimuthalSwapDist φ₀) (2 * Real.pi) := fun φ ↦ by
  rw [azimuthalSwapDist_apply, azimuthalSwapDist_apply]; congr 2
  rw [Complex.ofReal_add, mul_add, Complex.exp_add,
    show Complex.I * ((2 * Real.pi : ℝ) : ℂ) = 2 * (Real.pi : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_two_pi_mul_I, mul_one]

/-- For `0 < β`, the root damping parameter `χ = e^{-β}` lies strictly in `(0, 1)`. -/
theorem exp_neg_mem_Ioo {β : ℝ} (hβ : 0 < β) : Real.exp (-β) ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨Real.exp_pos (-β), Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hβ)⟩

/-- Exact trigonometric expansion $|e^{i\varphi} - e^{i(\alpha + i\beta)}|^2 =
1 - 2\chi\cos(\varphi - \alpha) + \chi^2$ with $\chi = e^{-\beta}$. -/
theorem azimuthalSwapDist_sq (α β φ : ℝ) :
    azimuthalSwapDist ((α : ℂ) + Complex.I * (β : ℂ)) φ ^ 2 =
      1 - 2 * Real.exp (-β) * Real.cos (φ - α) + Real.exp (-β) ^ 2 := by
  rw [azimuthalSwapDist_apply]
  have hexp₀ : Complex.exp (Complex.I * ((α : ℂ) + Complex.I * (β : ℂ))) =
      (Real.exp (-β) : ℂ) * Complex.exp (Complex.I * (α : ℂ)) := by
    rw [show Complex.I * ((α : ℂ) + Complex.I * (β : ℂ)) = ((-β : ℝ) : ℂ) + Complex.I * (α : ℂ) by
      rw [mul_add, ← mul_assoc, Complex.I_mul_I]; push_cast; ring,
      Complex.exp_add, Complex.ofReal_exp]
  have hfac : Complex.exp (Complex.I * (φ : ℂ)) -
      (Real.exp (-β) : ℂ) * Complex.exp (Complex.I * (α : ℂ)) =
        Complex.exp (Complex.I * (α : ℂ)) *
          (Complex.exp (Complex.I * ((φ - α : ℝ) : ℂ)) - (Real.exp (-β) : ℂ)) := by
    rw [mul_sub, ← Complex.exp_add]; congr 1; · congr 1; push_cast; ring
    · ring
  rw [hexp₀, hfac, norm_mul, show ‖Complex.exp (Complex.I * (α : ℂ))‖ = 1 by
      rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I α, one_mul, ← Complex.normSq_eq_norm_sq,
    show Complex.I * ((φ - α : ℝ) : ℂ) = ((φ - α : ℝ) : ℂ) * Complex.I by ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    show ((Real.cos (φ - α) : ℂ) + (Real.sin (φ - α) : ℂ) * Complex.I) - (Real.exp (-β) : ℂ) =
      ((Real.cos (φ - α) - Real.exp (-β) : ℝ) : ℂ) + ((Real.sin (φ - α) : ℝ) : ℂ) * Complex.I by
        push_cast; ring,
    Complex.normSq_add_mul_I]
  linear_combination Real.cos_sq_add_sin_sq (φ - α)

/-- Lower bound $(1 - e^{-\beta})^2 \le |e^{i\varphi} - e^{i(\alpha + i\beta)}|^2$. -/
theorem one_sub_exp_neg_sq_le_azimuthalSwapDist_sq (α β φ : ℝ) :
    (1 - Real.exp (-β)) ^ 2 ≤ azimuthalSwapDist ((α : ℂ) + Complex.I * (β : ℂ)) φ ^ 2 := by
  rw [azimuthalSwapDist_sq]; nlinarith [Real.exp_pos (-β), Real.cos_le_one (φ - α)]

/-- Strict positivity of `azimuthalSwapDist (α + i β) φ` for `0 < β`. -/
theorem azimuthalSwapDist_pos (α : ℝ) {β : ℝ} (hβ : 0 < β) (φ : ℝ) :
    0 < azimuthalSwapDist ((α : ℂ) + Complex.I * (β : ℂ)) φ := by
  have hsq : 0 < azimuthalSwapDist ((α : ℂ) + Complex.I * (β : ℂ)) φ ^ 2 :=
    lt_of_lt_of_le (sq_pos_of_pos (sub_pos.mpr (exp_neg_mem_Ioo hβ).2))
      (one_sub_exp_neg_sq_le_azimuthalSwapDist_sq α β φ)
  nlinarith [azimuthalSwapDist_nonneg ((α : ℂ) + Complex.I * (β : ℂ)) φ]

/-- Axisymmetric stresslet azimuthal SSQ numerator ($p = 5/2$) along `axisymmetricParam a c ϑ`. -/
noncomputable def azimuthalSSQNumerator (a c : ℝ → ℝ) (ϑ : ℝ) (x : EuclideanSpace ℝ (Fin 3))
    (g : ℝ → ℝ) (φ₀ : ℂ) (φ : ℝ) : ℝ :=
  ssqNumerator (axisymmetricParam a c ϑ) x (5 / 2) g (azimuthalSwapDist φ₀) φ

theorem azimuthalSSQNumerator_def (a c : ℝ → ℝ) (ϑ : ℝ) (x : EuclideanSpace ℝ (Fin 3))
    (g : ℝ → ℝ) (φ₀ : ℂ) : azimuthalSSQNumerator a c ϑ x g φ₀ =
      ssqNumerator (axisymmetricParam a c ϑ) x (5 / 2) g (azimuthalSwapDist φ₀) := rfl
@[simp, grind =] theorem azimuthalSSQNumerator_apply (a c : ℝ → ℝ) (ϑ : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) (g : ℝ → ℝ) (φ₀ : ℂ) (φ : ℝ) :
    azimuthalSSQNumerator a c ϑ x g φ₀ φ =
      g φ * azimuthalSwapDist φ₀ φ ^ 5 / surfaceSqDist a c ϑ φ x ^ (5 / 2 : ℝ) := by
  rw [azimuthalSSQNumerator_def, ssqNumerator_apply, curveSqDist_axisymmetricParam,
    show (2 * (5 / 2 : ℝ) : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

/-- Continuity of `azimuthalSSQNumerator` for off-surface targets and `φ₀ = α + i β` (`0 < β`). -/
theorem continuousOn_azimuthalSSQNumerator {a c : ℝ → ℝ} {ϑ : ℝ} (hϑ : ϑ ∈ Set.Icc 0 Real.pi)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∉ axisymmetricSurfaceSet a c) {g : ℝ → ℝ} {s : Set ℝ}
    (hg : ContinuousOn g s) (α : ℝ) {β : ℝ} (hβ : 0 < β) :
    ContinuousOn (azimuthalSSQNumerator a c ϑ x g ((α : ℂ) + Complex.I * (β : ℂ))) s := by
  have hy : Continuous (axisymmetricParam a c ϑ) :=
    continuous_iff_continuousAt.mpr fun φ ↦ (hasDerivAt_axisymmetricParam_phi a c ϑ φ).continuousAt
  exact continuousOn_ssqNumerator (5 / 2) hy.continuousOn hg
    (continuous_azimuthalSwapDist _).continuousOn
    (fun φ _ h_eq ↦ hx (mem_axisymmetricSurfaceSet_iff_exists_real.mpr ⟨ϑ, hϑ, φ, h_eq⟩))
    fun φ _ ↦ azimuthalSwapDist_pos α hβ φ

/-- Standard Fourier azimuthal SSQ basis integral
$S_k^{5/2}(\varphi_0) = \int_0^{2\pi} e^{ik\varphi} / |e^{i\varphi} - e^{i\varphi_0}|^5
\,d\varphi$. -/
noncomputable def standardFourierBasisIntegral (k : ℤ) (φ₀ : ℂ) : ℂ :=
  ∫ φ in (0 : ℝ)..(2 * Real.pi),
    Complex.exp (Complex.I * (k : ℂ) * (φ : ℂ)) / (azimuthalSwapDist φ₀ φ : ℂ) ^ 5

theorem standardFourierBasisIntegral_def (k : ℤ) : standardFourierBasisIntegral k = fun φ₀ ↦
    ∫ φ in (0 : ℝ)..(2 * Real.pi),
      Complex.exp (Complex.I * (k : ℂ) * (φ : ℂ)) / (azimuthalSwapDist φ₀ φ : ℂ) ^ 5 := rfl
@[simp, grind =] theorem standardFourierBasisIntegral_apply (k : ℤ) (φ₀ : ℂ) :
    standardFourierBasisIntegral k φ₀ = ∫ φ in (0 : ℝ)..(2 * Real.pi),
      Complex.exp (Complex.I * (k : ℂ) * (φ : ℂ)) / (azimuthalSwapDist φ₀ φ : ℂ) ^ 5 := rfl

/-- Standard Fourier azimuthal SSQ approximation $\sum_{k=-n_\phi/2}^{n_\phi/2 - 1} c_k
S_k^{5/2}(\varphi_0)$. -/
noncomputable def standardAzimuthalSSQ (φ₀ : ℂ) (c : ℤ → ℂ) (nHalf : ℕ) : ℂ :=
  ∑ k ∈ Finset.Icc (-(nHalf : ℤ)) ((nHalf : ℤ) - 1), c k * standardFourierBasisIntegral k φ₀

theorem standardAzimuthalSSQ_def (φ₀ : ℂ) (c : ℤ → ℂ) (nHalf : ℕ) :
    standardAzimuthalSSQ φ₀ c nHalf = ∑ k ∈ Finset.Icc (-(nHalf : ℤ)) ((nHalf : ℤ) - 1),
      c k * standardFourierBasisIntegral k φ₀ := rfl
@[simp, grind =] theorem standardAzimuthalSSQ_apply (φ₀ : ℂ) (c : ℤ → ℂ) (nHalf : ℕ) :
    standardAzimuthalSSQ φ₀ c nHalf = ∑ k ∈ Finset.Icc (-(nHalf : ℤ)) ((nHalf : ℤ) - 1),
      c k * standardFourierBasisIntegral k φ₀ := rfl

/-- Stabilized modified Fourier expansion $a_0 + a_1 \sin(\varphi - \alpha) +
\sum_{k=-n_\phi/2+1}^{n_\phi/2-2} b_k \sin^2((\varphi - \alpha)/2) e^{ik\varphi}$. -/
noncomputable def modifiedFourierExpansion (α : ℝ) (a₀ a₁ : ℂ) (b : ℤ → ℂ) (nHalf : ℕ)
    (φ : ℝ) : ℂ :=
  a₀ + a₁ * (Real.sin (φ - α) : ℂ) + ∑ k ∈ Finset.Icc (-(nHalf : ℤ) + 1) ((nHalf : ℤ) - 2),
    b k * (Real.sin ((φ - α) / 2) ^ 2 : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (φ : ℂ))

theorem modifiedFourierExpansion_def (α : ℝ) (a₀ a₁ : ℂ) (b : ℤ → ℂ) (nHalf : ℕ) :
    modifiedFourierExpansion α a₀ a₁ b nHalf = fun φ ↦ a₀ + a₁ * (Real.sin (φ - α) : ℂ) +
      ∑ k ∈ Finset.Icc (-(nHalf : ℤ) + 1) ((nHalf : ℤ) - 2),
        b k * (Real.sin ((φ - α) / 2) ^ 2 : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (φ : ℂ)) := rfl
@[simp, grind =] theorem modifiedFourierExpansion_apply (α : ℝ) (a₀ a₁ : ℂ) (b : ℤ → ℂ)
    (nHalf : ℕ) (φ : ℝ) :
    modifiedFourierExpansion α a₀ a₁ b nHalf φ = a₀ + a₁ * (Real.sin (φ - α) : ℂ) +
      ∑ k ∈ Finset.Icc (-(nHalf : ℤ) + 1) ((nHalf : ℤ) - 2),
        b k * (Real.sin ((φ - α) / 2) ^ 2 : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (φ : ℂ)) := rfl

/-- Vanishing of every nonconstant modified Fourier basis mode at $\varphi = \alpha$. -/
theorem modifiedFourierMode_self (α : ℝ) (k : ℤ) :
    (Real.sin ((α - α) / 2) ^ 2 : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (α : ℂ)) = 0 := by simp

/-- **Constant-coefficient recovery identity**: evaluating `modifiedFourierExpansion` at
$\varphi = \alpha$ recovers $a_0$ identically because all nonconstant basis modes vanish there. -/
theorem modifiedFourierExpansion_self (α : ℝ) (a₀ a₁ : ℂ) (b : ℤ → ℂ) (nHalf : ℕ) :
    modifiedFourierExpansion α a₀ a₁ b nHalf α = a₀ := by simp [modifiedFourierExpansion_apply]

private lemma azimuthalSwapDist_reflection (α β t : ℝ) :
    azimuthalSwapDist ((α : ℂ) + Complex.I * (β : ℂ)) (2 * Real.pi - t + α) =
      azimuthalSwapDist ((α : ℂ) + Complex.I * (β : ℂ)) (t + α) := by
  rw [← sq_eq_sq₀ (azimuthalSwapDist_nonneg _ _) (azimuthalSwapDist_nonneg _ _),
    azimuthalSwapDist_sq, azimuthalSwapDist_sq,
    show 2 * Real.pi - t + α - α = 2 * Real.pi - t by ring,
    show t + α - α = t by ring, Real.cos_two_pi_sub]

/-- Interval integrability of the odd sine singular integrand on `0..2π` for `0 < β`. -/
theorem intervalIntegrable_sin_div_azimuthalSwapDist_pow_five (α : ℝ) {β : ℝ} (hβ : 0 < β) :
    IntervalIntegrable
      (fun φ : ℝ ↦ Real.sin (φ - α) / azimuthalSwapDist ((α : ℂ) + Complex.I * (β : ℂ)) φ ^ 5)
      MeasureTheory.volume 0 (2 * Real.pi) :=
  ((Real.continuous_sin.comp (continuous_id.sub continuous_const)).div
    ((continuous_azimuthalSwapDist _).pow 5)
    fun φ ↦ pow_ne_zero 5 (azimuthalSwapDist_pos α hβ φ).ne').intervalIntegrable 0 (2 * Real.pi)

/-- **Exact symmetry vanishing of the odd sine basis integral**: for all `α : ℝ` and `0 < β`,
$\int_0^{2\pi} \sin(\varphi - \alpha) / |e^{i\varphi} - e^{i(\alpha + i\beta)}|^5\,d\varphi = 0$. -/
theorem integral_sin_div_azimuthalSwapDist_pow_five_eq_zero (α : ℝ) {β : ℝ} (hβ : 0 < β) :
    (∫ φ in (0 : ℝ)..(2 * Real.pi),
      Real.sin (φ - α) / azimuthalSwapDist ((α : ℂ) + Complex.I * (β : ℂ)) φ ^ 5) = 0 := by
  let φ₀ : ℂ := (α : ℂ) + Complex.I * (β : ℂ)
  have hper : Function.Periodic
      (fun φ : ℝ ↦ Real.sin (φ - α) / azimuthalSwapDist φ₀ φ ^ 5) (2 * Real.pi) := fun φ ↦ by
    dsimp only; rw [show φ + 2 * Real.pi - α = (φ - α) + 2 * Real.pi by ring, Real.sin_add_two_pi,
      azimuthalSwapDist_periodic φ₀ φ]
  let g : ℝ → ℝ := fun t ↦ Real.sin t / azimuthalSwapDist φ₀ (t + α) ^ 5
  have hg_cont : Continuous g := Real.continuous_sin.div
    (((continuous_azimuthalSwapDist φ₀).comp (continuous_id.add continuous_const)).pow 5)
    fun t ↦ pow_ne_zero 5 (azimuthalSwapDist_pos α hβ (t + α)).ne'
  have hcongr : (∫ t in (0 : ℝ)..(2 * Real.pi),
      Real.sin (t + α - α) / azimuthalSwapDist φ₀ (t + α) ^ 5) =
        ∫ t in (0 : ℝ)..(2 * Real.pi), g t :=
    intervalIntegral.integral_congr fun t _ ↦ by dsimp only [g]; rw [add_sub_cancel_right]
  rw [periodic_shift_zero_two_pi hper α, hcongr]
  exact integral_zero_two_pi_odd hg_cont fun t ↦ by
    dsimp only [g, φ₀]; rw [Real.sin_two_pi_sub, azimuthalSwapDist_reflection, neg_div]

/-- Modified Fourier azimuthal SSQ basis integral $\widetilde{S}_k^{5/2}(\varphi_0) =
\int_0^{2\pi} \sin^2((\varphi - \alpha)/2) e^{ik\varphi} / |e^{i\varphi} - e^{i\varphi_0}|^5
\,d\varphi$. -/
noncomputable def modifiedFourierBasisIntegral (k : ℤ) (α : ℝ) (φ₀ : ℂ) : ℂ :=
  ∫ φ in (0 : ℝ)..(2 * Real.pi),
    (Real.sin ((φ - α) / 2) ^ 2 : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (φ : ℂ)) /
      (azimuthalSwapDist φ₀ φ : ℂ) ^ 5

theorem modifiedFourierBasisIntegral_def (k : ℤ) (α : ℝ) :
    modifiedFourierBasisIntegral k α = fun φ₀ ↦ ∫ φ in (0 : ℝ)..(2 * Real.pi),
      (Real.sin ((φ - α) / 2) ^ 2 : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (φ : ℂ)) /
        (azimuthalSwapDist φ₀ φ : ℂ) ^ 5 := rfl
@[simp, grind =] theorem modifiedFourierBasisIntegral_apply (k : ℤ) (α : ℝ) (φ₀ : ℂ) :
    modifiedFourierBasisIntegral k α φ₀ = ∫ φ in (0 : ℝ)..(2 * Real.pi),
      (Real.sin ((φ - α) / 2) ^ 2 : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (φ : ℂ)) /
        (azimuthalSwapDist φ₀ φ : ℂ) ^ 5 := rfl

/-- Stabilized azimuthal TSSQ formula $a_0 S_0^{5/2}(\varphi_0) +
\sum_{k=-n_\phi/2+1}^{n_\phi/2-2} b_k \widetilde{S}_k^{5/2}(\varphi_0)$. -/
noncomputable def stabilizedAzimuthalSSQ (α : ℝ) (φ₀ : ℂ) (a₀ : ℂ) (b : ℤ → ℂ) (nHalf : ℕ) : ℂ :=
  a₀ * standardFourierBasisIntegral 0 φ₀ + ∑ k ∈ Finset.Icc (-(nHalf : ℤ) + 1) ((nHalf : ℤ) - 2),
    b k * modifiedFourierBasisIntegral k α φ₀
theorem stabilizedAzimuthalSSQ_def (α : ℝ) (φ₀ : ℂ) (a₀ : ℂ) (b : ℤ → ℂ) (nHalf : ℕ) :
    stabilizedAzimuthalSSQ α φ₀ a₀ b nHalf = a₀ * standardFourierBasisIntegral 0 φ₀ +
      ∑ k ∈ Finset.Icc (-(nHalf : ℤ) + 1) ((nHalf : ℤ) - 2),
        b k * modifiedFourierBasisIntegral k α φ₀ := rfl
@[simp, grind =] theorem stabilizedAzimuthalSSQ_apply (α : ℝ) (φ₀ : ℂ) (a₀ : ℂ) (b : ℤ → ℂ)
    (nHalf : ℕ) : stabilizedAzimuthalSSQ α φ₀ a₀ b nHalf = a₀ * standardFourierBasisIntegral 0 φ₀ +
      ∑ k ∈ Finset.Icc (-(nHalf : ℤ) + 1) ((nHalf : ℤ) - 2),
        b k * modifiedFourierBasisIntegral k α φ₀ := rfl

/-- **Exact TSSQ integration theorem**: for `0 < β` and `φ₀ = α + i β`, integrating
`modifiedFourierExpansion α a₀ a₁ b nHalf` against `|e^{iφ} - e^{iφ₀}|^{-5}` yields
`stabilizedAzimuthalSSQ α φ₀ a₀ b nHalf`, with the odd `a₁` term canceling identically. -/
theorem integral_modifiedFourierExpansion_div_eq_stabilizedAzimuthalSSQ (α : ℝ) {β : ℝ}
    (hβ : 0 < β) (a₀ a₁ : ℂ) (b : ℤ → ℂ) (nHalf : ℕ) :
    (∫ φ in (0 : ℝ)..(2 * Real.pi), modifiedFourierExpansion α a₀ a₁ b nHalf φ /
      (azimuthalSwapDist ((α : ℂ) + Complex.I * (β : ℂ)) φ : ℂ) ^ 5) =
      stabilizedAzimuthalSSQ α ((α : ℂ) + Complex.I * (β : ℂ)) a₀ b nHalf := by
  let φ₀ : ℂ := (α : ℂ) + Complex.I * (β : ℂ)
  let s : Finset ℤ := Finset.Icc (-(nHalf : ℤ) + 1) ((nHalf : ℤ) - 2)
  have hden_ne : ∀ φ : ℝ, (azimuthalSwapDist φ₀ φ : ℂ) ^ 5 ≠ 0 := fun φ ↦
    pow_ne_zero 5 (Complex.ofReal_ne_zero.mpr (azimuthalSwapDist_pos α hβ φ).ne')
  have hden_cont : Continuous fun φ : ℝ ↦ (azimuthalSwapDist φ₀ φ : ℂ) ^ 5 :=
    (Complex.continuous_ofReal.comp (continuous_azimuthalSwapDist φ₀)).pow 5
  have hint0 : IntervalIntegrable (fun φ : ℝ ↦ a₀ / (azimuthalSwapDist φ₀ φ : ℂ) ^ 5)
      MeasureTheory.volume 0 (2 * Real.pi) :=
    (continuous_const.div hden_cont hden_ne).intervalIntegrable _ _
  have hint1 : IntervalIntegrable
      (fun φ : ℝ ↦ a₁ * (Real.sin (φ - α) : ℂ) / (azimuthalSwapDist φ₀ φ : ℂ) ^ 5)
      MeasureTheory.volume 0 (2 * Real.pi) :=
    ((by fun_prop : Continuous fun φ : ℝ ↦ a₁ * (Real.sin (φ - α) : ℂ)).div
      hden_cont hden_ne).intervalIntegrable _ _
  have hint_k : ∀ k : ℤ, IntervalIntegrable (fun φ : ℝ ↦ b k * (Real.sin ((φ - α) / 2) ^ 2 : ℂ) *
      Complex.exp (Complex.I * (k : ℂ) * (φ : ℂ)) / (azimuthalSwapDist φ₀ φ : ℂ) ^ 5)
      MeasureTheory.volume 0 (2 * Real.pi) := fun k ↦
    ((by fun_prop : Continuous fun φ : ℝ ↦ b k * (Real.sin ((φ - α) / 2) ^ 2 : ℂ) *
      Complex.exp (Complex.I * (k : ℂ) * (φ : ℂ))).div hden_cont hden_ne).intervalIntegrable _ _
  rw [intervalIntegral.integral_congr fun φ _ ↦ show modifiedFourierExpansion α a₀ a₁ b nHalf φ /
      (azimuthalSwapDist φ₀ φ : ℂ) ^ 5 = (a₀ / (azimuthalSwapDist φ₀ φ : ℂ) ^ 5 +
        a₁ * (Real.sin (φ - α) : ℂ) / (azimuthalSwapDist φ₀ φ : ℂ) ^ 5) +
          ∑ k ∈ s, b k * (Real.sin ((φ - α) / 2) ^ 2 : ℂ) *
            Complex.exp (Complex.I * (k : ℂ) * (φ : ℂ)) / (azimuthalSwapDist φ₀ φ : ℂ) ^ 5 by
      rw [modifiedFourierExpansion_apply, add_div, add_div, Finset.sum_div],
    intervalIntegral.integral_add (hint0.add hint1)
      (intervalIntegrable_finset_sum_apply s fun k _ ↦ hint_k k),
    intervalIntegral.integral_add hint0 hint1, integral_finset_sum_apply s fun k _ ↦ hint_k k]
  have h0 : (∫ φ in (0 : ℝ)..(2 * Real.pi), a₀ / (azimuthalSwapDist φ₀ φ : ℂ) ^ 5) =
      a₀ * standardFourierBasisIntegral 0 φ₀ := by
    rw [standardFourierBasisIntegral_apply]; simp only [Int.cast_zero, mul_zero, zero_mul,
      Complex.exp_zero]; simp_rw [div_eq_mul_inv, intervalIntegral.integral_const_mul]; simp
  have h1 : (∫ φ in (0 : ℝ)..(2 * Real.pi),
      a₁ * (Real.sin (φ - α) : ℂ) / (azimuthalSwapDist φ₀ φ : ℂ) ^ 5) = 0 := by
    rw [show (∫ φ in (0 : ℝ)..(2 * Real.pi),
        a₁ * (Real.sin (φ - α) : ℂ) / (azimuthalSwapDist φ₀ φ : ℂ) ^ 5) = a₁ * ((∫ φ in
          (0 : ℝ)..(2 * Real.pi), Real.sin (φ - α) / azimuthalSwapDist φ₀ φ ^ 5 : ℝ) : ℂ) by
      rw [← intervalIntegral.integral_ofReal, ← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun φ _ ↦ by push_cast; ring,
      integral_sin_div_azimuthalSwapDist_pow_five_eq_zero α hβ, Complex.ofReal_zero, mul_zero]
  rw [h0, h1, add_zero, stabilizedAzimuthalSSQ_apply]; congr 1
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [modifiedFourierBasisIntegral_apply, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun φ _ ↦ by ring

/-! ### 3. Scaled azimuthal basis integrals $\mu_k^p(\chi)$ -/

/-- Scaled azimuthal Fourier basis integral
$\mu_k^p(\chi) = (1 - \chi)^{2p - 1} \int_0^\pi \cos(kt) / (1 - 2\chi\cos t + \chi^2)^p\,dt$. -/
noncomputable def scaledFourierBasisIntegral (p : ℝ) (k : ℤ) (χ : ℝ) : ℝ :=
  (1 - χ) ^ (2 * p - 1) *
    ∫ t in (0 : ℝ)..Real.pi, Real.cos ((k : ℝ) * t) / (1 - 2 * χ * Real.cos t + χ ^ 2) ^ p
theorem scaledFourierBasisIntegral_def (p : ℝ) (k : ℤ) :
    scaledFourierBasisIntegral p k = fun χ ↦ (1 - χ) ^ (2 * p - 1) *
      ∫ t in (0 : ℝ)..Real.pi, Real.cos ((k : ℝ) * t) / (1 - 2 * χ * Real.cos t + χ ^ 2) ^ p := rfl
@[simp, grind =] theorem scaledFourierBasisIntegral_apply (p : ℝ) (k : ℤ) (χ : ℝ) :
    scaledFourierBasisIntegral p k χ = (1 - χ) ^ (2 * p - 1) *
      ∫ t in (0 : ℝ)..Real.pi, Real.cos ((k : ℝ) * t) / (1 - 2 * χ * Real.cos t + χ ^ 2) ^ p := rfl

/-- Mode parity $\mu_{-k}^p(\chi) = \mu_k^p(\chi)$. -/
theorem scaledFourierBasisIntegral_neg (p : ℝ) (k : ℤ) (χ : ℝ) :
    scaledFourierBasisIntegral p (-k) χ = scaledFourierBasisIntegral p k χ := by
  rw [scaledFourierBasisIntegral_apply, scaledFourierBasisIntegral_apply]; congr 1
  exact intervalIntegral.integral_congr fun t _ ↦ by rw [Int.cast_neg, neg_mul, Real.cos_neg]

/-- Exact value $\mu_0^p(0) = \pi$ at $\chi = 0$. -/
theorem scaledFourierBasisIntegral_zero_zero (p : ℝ) :
    scaledFourierBasisIntegral p 0 0 = Real.pi := by simp [scaledFourierBasisIntegral_apply]

private lemma poissonDenom_pos {χ : ℝ} (hχ : χ ∈ Set.Ioo (-1 : ℝ) 1) (t : ℝ) :
    0 < 1 - 2 * χ * Real.cos t + χ ^ 2 := by
  have habs_χ : |χ| < 1 := abs_lt.mpr hχ
  have hprod : χ * Real.cos t ≤ |χ| := (le_abs_self _).trans ((abs_mul χ (Real.cos t)).le.trans
    (mul_le_of_le_one_right (abs_nonneg χ) (Real.abs_cos_le_one t)))
  nlinarith [sq_abs χ, sq_pos_of_pos (sub_pos.mpr habs_χ)]

private lemma continuous_poissonRpow {χ : ℝ} (hχ : χ ∈ Set.Ioo (-1 : ℝ) 1) (q : ℝ) :
    Continuous fun t : ℝ ↦ (1 - 2 * χ * Real.cos t + χ ^ 2) ^ q :=
  ((continuous_const.sub (continuous_const.mul Real.continuous_cos)).add
    continuous_const).rpow_const fun t ↦ Or.inl (poissonDenom_pos hχ t).ne'

/-- Strict positivity of $\mu_0^p(\chi)$ for every $\chi \in (-1, 1)$. -/
theorem scaledFourierBasisIntegral_zero_pos_of_mem_Ioo (p : ℝ) {χ : ℝ}
    (hχ : χ ∈ Set.Ioo (-1 : ℝ) 1) : 0 < scaledFourierBasisIntegral p 0 χ := by
  rw [scaledFourierBasisIntegral_apply]
  have hf_cont : Continuous fun t : ℝ ↦ 1 / (1 - 2 * χ * Real.cos t + χ ^ 2) ^ p :=
    continuous_const.div (continuous_poissonRpow hχ p)
      fun t ↦ (Real.rpow_pos_of_pos (poissonDenom_pos hχ t) p).ne'
  have hint_pos : 0 < ∫ t in (0 : ℝ)..Real.pi, 1 / (1 - 2 * χ * Real.cos t + χ ^ 2) ^ p :=
    intervalIntegral.intervalIntegral_pos_of_pos
      (hf_cont.intervalIntegrable (μ := MeasureTheory.volume) 0 Real.pi)
      (fun t ↦ div_pos one_pos (Real.rpow_pos_of_pos (poissonDenom_pos hχ t) p)) Real.pi_pos
  have hcongr : (∫ t in (0 : ℝ)..Real.pi,
      Real.cos (((0 : ℤ) : ℝ) * t) / (1 - 2 * χ * Real.cos t + χ ^ 2) ^ p) =
        ∫ t in (0 : ℝ)..Real.pi, 1 / (1 - 2 * χ * Real.cos t + χ ^ 2) ^ p := by simp
  rw [hcongr]
  exact mul_pos (Real.rpow_pos_of_pos (by linarith [hχ.2]) _) hint_pos

/-- Strict positivity of $\mu_0^p(\chi)$ on the root-damping interval $\chi \in (0, 1)$. -/
theorem scaledFourierBasisIntegral_zero_pos (p : ℝ) {χ : ℝ} (hχ : χ ∈ Set.Ioo (0 : ℝ) 1) :
    0 < scaledFourierBasisIntegral p 0 χ :=
  scaledFourierBasisIntegral_zero_pos_of_mem_Ioo p ⟨by linarith [hχ.1], hχ.2⟩

/-- $C^n$ smoothness (for all $n : \mathbb{N}_\infty$, including $C^\infty$) of
$\chi \mapsto \mu_k^p(\chi)$ on $(-1, 1)$. -/
theorem contDiffOn_scaledFourierBasisIntegral (p : ℝ) (k : ℤ) (n : ℕ∞) :
    ContDiffOn ℝ n (scaledFourierBasisIntegral p k) (Set.Ioo (-1 : ℝ) 1) := by
  rw [scaledFourierBasisIntegral_def]
  have hpre : ContDiffOn ℝ n (fun χ : ℝ ↦ (1 - χ) ^ (2 * p - 1)) (Set.Ioo (-1 : ℝ) 1) :=
    (contDiffOn_const.sub contDiffOn_id).rpow_const_of_ne fun χ hχ ↦ by dsimp; linarith [hχ.2]
  let F : ℝ → ℝ → ℝ := fun χ t ↦ Real.cos ((k : ℝ) * t) / (1 - 2 * χ * Real.cos t + χ ^ 2) ^ p
  have hpoly : ContDiff ℝ n (fun q : ℝ × ℝ ↦ 1 - 2 * q.1 * Real.cos q.2 + q.1 ^ 2) := by fun_prop
  have hden := hpoly.contDiffOn (s := Set.Ioo (-1 : ℝ) 1 ×ˢ [[(0 : ℝ), Real.pi]]).rpow_const_of_ne
    (p := p) fun q hq ↦ (poissonDenom_pos hq.1 q.2).ne'
  have hnum : ContDiff ℝ n (fun q : ℝ × ℝ ↦ Real.cos ((k : ℝ) * q.2)) := by fun_prop
  have hF : ContDiffOn ℝ n F.uncurry (Set.Ioo (-1 : ℝ) 1 ×ˢ [[(0 : ℝ), Real.pi]]) :=
    hnum.contDiffOn.div hden fun q hq ↦ (Real.rpow_pos_of_pos (poissonDenom_pos hq.1 q.2) p).ne'
  exact hpre.mul (hF.parametric_intervalIntegral (μ := MeasureTheory.volume) isOpen_Ioo)

/-- Continuity of $\chi \mapsto \mu_k^p(\chi)$ on $(-1, 1)$. -/
theorem continuousOn_scaledFourierBasisIntegral (p : ℝ) (k : ℤ) :
    ContinuousOn (scaledFourierBasisIntegral p k) (Set.Ioo (-1 : ℝ) 1) :=
  (contDiffOn_scaledFourierBasisIntegral p k 0).continuousOn

private lemma integral_even_mul_exp_I_int {g : ℝ → ℝ} (hg_cont : Continuous g)
    (hg_even : ∀ t : ℝ, g (2 * Real.pi - t) = g t) (k : ℤ) :
    (∫ t in (0 : ℝ)..(2 * Real.pi), (g t : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (t : ℂ))) =
      2 * ((∫ t in (0 : ℝ)..Real.pi, g t * Real.cos ((k : ℝ) * t) : ℝ) : ℂ) := by
  have hc_cont : Continuous fun t : ℝ ↦ g t * Real.cos ((k : ℝ) * t) := by fun_prop
  have hs_cont : Continuous fun t : ℝ ↦ g t * Real.sin ((k : ℝ) * t) := by fun_prop
  have hint_c : IntervalIntegrable (fun t : ℝ ↦ ((g t * Real.cos ((k : ℝ) * t) : ℝ) : ℂ))
      MeasureTheory.volume 0 (2 * Real.pi) :=
    (Complex.continuous_ofReal.comp hc_cont).intervalIntegrable _ _
  have hint_s : IntervalIntegrable
      (fun t : ℝ ↦ Complex.I * ((g t * Real.sin ((k : ℝ) * t) : ℝ) : ℂ))
      MeasureTheory.volume 0 (2 * Real.pi) :=
    (continuous_const.mul (Complex.continuous_ofReal.comp hs_cont)).intervalIntegrable _ _
  rw [intervalIntegral.integral_congr fun t _ ↦ show (g t : ℂ) *
      Complex.exp (Complex.I * (k : ℂ) * (t : ℂ)) = ((g t * Real.cos ((k : ℝ) * t) : ℝ) : ℂ) +
        Complex.I * ((g t * Real.sin ((k : ℝ) * t) : ℝ) : ℂ) by
      rw [show Complex.I * (k : ℂ) * (t : ℂ) = (((k : ℝ) * t : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      push_cast; ring,
    intervalIntegral.integral_add hint_c hint_s, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal,
    integral_zero_two_pi_odd hs_cont (fun t ↦ by
      rw [hg_even t, show (k : ℝ) * (2 * Real.pi - t) = -((k : ℝ) * t) + (k : ℤ) * (2 * Real.pi) by
        ring, Real.sin_add_int_mul_two_pi, Real.sin_neg, mul_neg]),
    integral_zero_two_pi_even hc_cont (fun t ↦ by
      rw [hg_even t, show (k : ℝ) * (2 * Real.pi - t) = -((k : ℝ) * t) + (k : ℤ) * (2 * Real.pi) by
        ring, Real.cos_add_int_mul_two_pi, Real.cos_neg])]
  push_cast; ring

private lemma azimuthal_weighted_fourier_shift {w : ℝ → ℝ} (hw_cont : Continuous w)
    (hw_per : Function.Periodic w (2 * Real.pi)) (hw_even : ∀ t : ℝ, w (2 * Real.pi - t) = w t)
    (k : ℤ) (α : ℝ) {β : ℝ} (hβ : 0 < β) :
    (∫ φ in (0 : ℝ)..(2 * Real.pi), (w (φ - α) : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (φ : ℂ)) /
      (azimuthalSwapDist ((α : ℂ) + Complex.I * (β : ℂ)) φ : ℂ) ^ 5) =
      Complex.exp (Complex.I * (k : ℂ) * (α : ℂ)) * (2 * ((∫ t in (0 : ℝ)..Real.pi, w t /
        (1 - 2 * Real.exp (-β) * Real.cos t + Real.exp (-β) ^ 2) ^ (5 / 2 : ℝ) *
          Real.cos ((k : ℝ) * t) : ℝ) : ℂ)) := by
  let φ₀ : ℂ := (α : ℂ) + Complex.I * (β : ℂ)
  let χ : ℝ := Real.exp (-β)
  have hχ : χ ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [(exp_neg_mem_Ioo hβ).1], (exp_neg_mem_Ioo hβ).2⟩
  have hper : Function.Periodic (fun φ : ℝ ↦ (w (φ - α) : ℂ) *
      Complex.exp (Complex.I * (k : ℂ) * (φ : ℂ)) / (azimuthalSwapDist φ₀ φ : ℂ) ^ 5)
      (2 * Real.pi) := fun φ ↦ by
    dsimp only; rw [show φ + 2 * Real.pi - α = (φ - α) + 2 * Real.pi by ring, hw_per (φ - α),
      azimuthalSwapDist_periodic φ₀ φ, Complex.ofReal_add, mul_add, Complex.exp_add,
      show Complex.I * (k : ℂ) * ((2 * Real.pi : ℝ) : ℂ) =
        (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by push_cast; ring,
      Complex.exp_int_mul_two_pi_mul_I, mul_one]
  let g : ℝ → ℝ := fun t ↦ w t / (1 - 2 * χ * Real.cos t + χ ^ 2) ^ (5 / 2 : ℝ)
  have hg_cont : Continuous g := hw_cont.div (continuous_poissonRpow hχ (5 / 2))
    fun t ↦ (Real.rpow_pos_of_pos (poissonDenom_pos hχ t) _).ne'
  rw [periodic_shift_zero_two_pi hper α, ← integral_even_mul_exp_I_int hg_cont
    (fun t ↦ by dsimp only [g]; rw [hw_even t, Real.cos_two_pi_sub]) k,
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  let d := azimuthalSwapDist φ₀ (t + α)
  have hd_sq : d ^ 2 = 1 - 2 * χ * Real.cos t + χ ^ 2 := by
    simpa [d, φ₀, χ, add_sub_cancel_right] using azimuthalSwapDist_sq α β (t + α)
  have hd5 : d ^ 5 = (1 - 2 * χ * Real.cos t + χ ^ 2) ^ (5 / 2 : ℝ) := by
    rw [← hd_sq, show d ^ 2 = d ^ (2 : ℝ) by norm_cast,
      ← Real.rpow_mul (azimuthalSwapDist_pos α hβ (t + α)).le,
      show (2 : ℝ) * (5 / 2 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  change (w (t + α - α) : ℂ) * Complex.exp (Complex.I * (k : ℂ) * ((t + α : ℝ) : ℂ)) / (d : ℂ) ^ 5 =
    Complex.exp (Complex.I * (k : ℂ) * (α : ℂ)) *
      ((g t : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (t : ℂ)))
  rw [add_sub_cancel_right, ← Complex.ofReal_pow, hd5, Complex.ofReal_add, mul_add, Complex.exp_add]
  dsimp only [g]; push_cast; ring

/-- **Exact standard Fourier basis integral scaling theorem**: for `α : ℝ` and `0 < β`, with
`φ₀ = α + i β` and `χ = e^{-β}`, $S_k^{5/2}(\varphi_0) = \frac{2 e^{ik\alpha}}{(1 - \chi)^4}
\mu_k^{5/2}(\chi)$. -/
theorem standardFourierBasisIntegral_eq_scaledFourierBasisIntegral (k : ℤ) (α : ℝ) {β : ℝ}
    (hβ : 0 < β) : standardFourierBasisIntegral k ((α : ℂ) + Complex.I * (β : ℂ)) =
      2 * Complex.exp (Complex.I * (k : ℂ) * (α : ℂ)) / ((1 - Real.exp (-β) : ℝ) : ℂ) ^ 4 *
        (scaledFourierBasisIntegral (5 / 2) k (Real.exp (-β)) : ℂ) := by
  have hw := azimuthal_weighted_fourier_shift (w := fun _ ↦ 1) continuous_const
    (fun _ ↦ rfl) (fun _ ↦ rfl) k α hβ
  simp only [Complex.ofReal_one, one_mul] at hw
  set I : ℝ := ∫ t in (0 : ℝ)..Real.pi,
    Real.cos ((k : ℝ) * t) / (1 - 2 * Real.exp (-β) * Real.cos t + Real.exp (-β) ^ 2) ^ (5 / 2 : ℝ)
  have hI : (∫ t in (0 : ℝ)..Real.pi, 1 /
      (1 - 2 * Real.exp (-β) * Real.cos t + Real.exp (-β) ^ 2) ^ (5 / 2 : ℝ) *
        Real.cos ((k : ℝ) * t)) = I :=
    intervalIntegral.integral_congr fun _ _ ↦ one_div_mul_eq_div _ _
  have hμ : scaledFourierBasisIntegral (5 / 2) k (Real.exp (-β)) =
      (1 - Real.exp (-β)) ^ (4 : ℕ) * I := by
    rw [scaledFourierBasisIntegral_apply,
      show (2 * (5 / 2 : ℝ) - 1 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have h1χ_ne : ((1 - Real.exp (-β) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (sub_pos.mpr (exp_neg_mem_Ioo hβ).2).ne'
  rw [standardFourierBasisIntegral_apply, hw, hI, hμ, Complex.ofReal_mul, Complex.ofReal_pow]
  field_simp [h1χ_ne]

/-- **Exact modified Fourier basis integral reduction theorem**: for `α : ℝ` and `0 < β`, with
`φ₀ = α + i β` and `χ = e^{-β}`, $\widetilde{S}_k^{5/2}(\varphi_0) =
\frac{e^{ik\alpha}}{2\chi(1 - \chi)^2}\bigl(\mu_k^{3/2}(\chi) - \mu_k^{5/2}(\chi)\bigr)$. -/
theorem modifiedFourierBasisIntegral_eq_scaledFourierBasisIntegral (k : ℤ) (α : ℝ) {β : ℝ}
    (hβ : 0 < β) :
    modifiedFourierBasisIntegral k α ((α : ℂ) + Complex.I * (β : ℂ)) =
      Complex.exp (Complex.I * (k : ℂ) * (α : ℂ)) /
        (2 * (Real.exp (-β) : ℂ) * ((1 - Real.exp (-β) : ℝ) : ℂ) ^ 2) *
          ((scaledFourierBasisIntegral (3 / 2) k (Real.exp (-β)) -
            scaledFourierBasisIntegral (5 / 2) k (Real.exp (-β)) : ℝ) : ℂ) := by
  let χ : ℝ := Real.exp (-β)
  have hχ_pos : 0 < χ := Real.exp_pos (-β)
  have hχ : χ ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith, (exp_neg_mem_Ioo hβ).2⟩
  have h1χ_pos : 0 < 1 - χ := by linarith [hχ.2]
  have hw_shift := azimuthal_weighted_fourier_shift (w := fun t ↦ Real.sin (t / 2) ^ 2)
    ((Real.continuous_sin.comp (continuous_id.div_const 2)).pow 2)
    (fun t ↦ by dsimp only; rw [show (t + 2 * Real.pi) / 2 = t / 2 + Real.pi by ring,
      Real.sin_add_pi, neg_sq])
    (fun t ↦ by rw [show (2 * Real.pi - t) / 2 = Real.pi - t / 2 by ring,
      Real.sin_pi_sub]) k α hβ
  simp only [Complex.ofReal_pow] at hw_shift; rw [modifiedFourierBasisIntegral_apply, hw_shift]
  have hreal_decomp : ∀ t : ℝ, Real.sin (t / 2) ^ 2 /
      (1 - 2 * χ * Real.cos t + χ ^ 2) ^ (5 / 2 : ℝ) * Real.cos ((k : ℝ) * t) =
      (1 / (4 * χ)) * (Real.cos ((k : ℝ) * t) / (1 - 2 * χ * Real.cos t + χ ^ 2) ^ (3 / 2 : ℝ) -
        (1 - χ) ^ 2 * (Real.cos ((k : ℝ) * t) /
          (1 - 2 * χ * Real.cos t + χ ^ 2) ^ (5 / 2 : ℝ))) := fun t ↦ by
    let Q := 1 - 2 * χ * Real.cos t + χ ^ 2
    have hQ : 0 < Q := poissonDenom_pos hχ t
    have hsin_sq : Real.sin (t / 2) ^ 2 = (Q - (1 - χ) ^ 2) / (4 * χ) := by
      have hhalf : Real.sin (t / 2) ^ 2 = 1 / 2 - Real.cos t / 2 := by
        simpa [show 2 * (t / 2) = t by ring] using Real.sin_sq_eq_half_sub (t / 2)
      rw [hhalf]; dsimp only [Q]; field_simp [hχ_pos.ne']; ring
    have hQpow : Q ^ (5 / 2 : ℝ) = Q * Q ^ (3 / 2 : ℝ) := by
      rw [show (5 / 2 : ℝ) = 1 + 3 / 2 by norm_num, Real.rpow_add hQ, Real.rpow_one]
    change Real.sin (t / 2) ^ 2 / Q ^ (5 / 2 : ℝ) * Real.cos ((k : ℝ) * t) =
      1 / (4 * χ) * (Real.cos ((k : ℝ) * t) / Q ^ (3 / 2 : ℝ) -
        (1 - χ) ^ 2 * (Real.cos ((k : ℝ) * t) / Q ^ (5 / 2 : ℝ)))
    rw [hsin_sq, hQpow]; field_simp [hχ_pos.ne', hQ.ne', (Real.rpow_pos_of_pos hQ (3 / 2)).ne']
  have hint_cos : ∀ q : ℝ, IntervalIntegrable
      (fun t : ℝ ↦ Real.cos ((k : ℝ) * t) / (1 - 2 * χ * Real.cos t + χ ^ 2) ^ q)
      MeasureTheory.volume 0 Real.pi := fun q ↦
    ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).div
      (continuous_poissonRpow hχ q)
      fun t ↦ (Real.rpow_pos_of_pos (poissonDenom_pos hχ t) _).ne').intervalIntegrable _ _
  set Δ : ℝ := scaledFourierBasisIntegral (3 / 2) k (Real.exp (-β)) -
    scaledFourierBasisIntegral (5 / 2) k (Real.exp (-β))
  have hint_eq : (∫ t in (0 : ℝ)..Real.pi, Real.sin (t / 2) ^ 2 /
      (1 - 2 * Real.exp (-β) * Real.cos t + Real.exp (-β) ^ 2) ^ (5 / 2 : ℝ) *
        Real.cos ((k : ℝ) * t)) = 1 / (4 * χ * (1 - χ) ^ 2) * Δ := by
    dsimp only [Δ]; rw [intervalIntegral.integral_congr fun t _ ↦ hreal_decomp t,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub (hint_cos (3 / 2)) ((hint_cos (5 / 2)).const_mul _),
      intervalIntegral.integral_const_mul, scaledFourierBasisIntegral_apply,
      scaledFourierBasisIntegral_apply,
      show (2 * (3 / 2 : ℝ) - 1 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      show (2 * (5 / 2 : ℝ) - 1 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    change _ = 1 / (4 * χ * (1 - χ) ^ 2) * ((1 - χ) ^ 2 * (∫ t in (0 : ℝ)..Real.pi,
        Real.cos ((k : ℝ) * t) / (1 - 2 * χ * Real.cos t + χ ^ 2) ^ (3 / 2 : ℝ)) -
      (1 - χ) ^ 4 * (∫ t in (0 : ℝ)..Real.pi,
        Real.cos ((k : ℝ) * t) / (1 - 2 * χ * Real.cos t + χ ^ 2) ^ (5 / 2 : ℝ)))
    field_simp [hχ_pos.ne', h1χ_pos.ne']
  rw [hint_eq]
  set c1 : ℝ := 1 - Real.exp (-β)
  have hχ_ne : (Real.exp (-β) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hχ_pos.ne'
  have hc1_ne : (c1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1χ_pos.ne'
  change Complex.exp (Complex.I * (k : ℂ) * (α : ℂ)) *
      (2 * (((1 / (4 * Real.exp (-β) * c1 ^ 2) * Δ : ℝ) : ℂ))) =
    Complex.exp (Complex.I * (k : ℂ) * (α : ℂ)) /
      (2 * (Real.exp (-β) : ℂ) * (c1 : ℂ) ^ 2) * (Δ : ℂ)
  push_cast; field_simp [hχ_ne, hc1_ne]; ring

end Papers.arxiv_2609_11778
