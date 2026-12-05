module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ushangi Goginava,
"An Oskolkov--Zhizhiashvili Criterion for Rectangular Fourier Sums",
arXiv:2606.12920 (v1), https://arxiv.org/abs/2606.12920v1.
Original paper copyright (c) 2026 Ushangi Goginava, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See Papers/arxiv_2606_12920/README.md.
-/

public import PaperLib.Analysis.Fourier.ValleePoussin
public import Papers.arxiv_2606_12920.Basic

import PaperLib.Analysis.Approximation.Jackson.Direct
import TauCeti.MeasureTheory.Integral.MinkowskiIntegral

/-!
# Product de la Vallée Poussin Means and Multidimensional $L^p$ Jackson Approximation

This module formalizes the $d$-dimensional product de la Vallée Poussin kernel $V_N^{[d]}$, the
associated convolution operator $\mathcal{V}_N f = V_N^{[d]} * f$, its rectangular spectral support,
polynomial reproduction, uniform $L^p(\mathbb{T}^d)$ boundedness ($1 \le p \le \infty$), the
multidimensional $L^p$ Jackson approximation inequality ($1 \le p < \infty$), and the
difference-block Fourier and partial-sum vanishing identities on the $d$-dimensional $2\pi$-periodic
torus $\mathbb{T}^d = (\mathbb{R} / 2\pi\mathbb{Z})^d$ from Ushangi Goginava,
*"An Oskolkov--Zhizhiashvili Criterion for Rectangular Fourier Sums"* (`arXiv:2606.12920v1`).

## Main declarations

* `Papers.arxiv_2606_12920.rectValleePoussinKernel`,
  `Papers.arxiv_2606_12920.continuous_rectValleePoussinKernel`,
  `Papers.arxiv_2606_12920.integrable_rectValleePoussinKernel`,
  `Papers.arxiv_2606_12920.integral_norm_rectValleePoussinKernel_le`,
  `Papers.arxiv_2606_12920.multiFourierCoeff_rectValleePoussinKernel`,
  `Papers.arxiv_2606_12920.rectValleePoussinKernel_eq_sum_rectFreqBox`: the product de la Vallée
  Poussin kernel $V_N^{[d]}(x) = \prod_{j=1}^d V_N(x_j)$, its uniform $L^1(\mathbb{T}^d)$ bound
  $\le 3^d$, its trapezoidal product Fourier multiplier, and its finite character expansion.
* `Papers.arxiv_2606_12920.rectValleePoussin`,
  `Papers.arxiv_2606_12920.multiFourierCoeff_rectValleePoussin`,
  `Papers.arxiv_2606_12920.rectValleePoussin_eq_sum_rectFreqBox`: the product de la Vallée Poussin
  operator $\mathcal{V}_N f$, its Fourier multiplier formula, and its pointwise finite Fourier
  expansion over $[-2N, 2N]^d$.
* `Papers.arxiv_2606_12920.isMultiTrigPoly_rectValleePoussin`,
  `Papers.arxiv_2606_12920.hasRectSpectrumLe_rectValleePoussin`,
  `Papers.arxiv_2606_12920.multiFourierCoeff_rectValleePoussin_eq_zero_of_two_mul_le_abs`,
  `Papers.arxiv_2606_12920.rectValleePoussin_eq_self_of_isMultiTrigPoly_of_hasRectSpectrumLe`,
  `Papers.arxiv_2606_12920.eLpNorm_rectValleePoussin_le`,
  `Papers.arxiv_2606_12920.memLp_rectValleePoussin`,
  `Papers.arxiv_2606_12920.periodicLpNorm_rectValleePoussin_le`,
  `Papers.arxiv_2606_12920.periodicLpNorm_sub_rectValleePoussin_le`,
  `Papers.arxiv_2606_12920.exists_periodicLpNorm_sub_rectValleePoussin_le`:
  trigonometric-polynomial output, rectangular spectral support in $[-2N, 2N]^d$, reproduction of
  polynomials with spectrum in $[-N, N]^d$, uniform $L^p$ boundedness by $3^d$, and Jackson-type
  $L^p$ approximation by $\omega(1/N, f)_p$.
* `Papers.arxiv_2606_12920.multiFourierCoeff_rectValleePoussin_sub_eq_zero`,
  `Papers.arxiv_2606_12920.rectPartialSum_rectValleePoussin_sub_eq_zero`: vanishing of Fourier
  coefficients on $[-M, M]^d$ and of rectangular partial sums $S_{\mathbf{n}}$ ($n_j \le M$) for
  difference blocks $\mathcal{V}_N f - \mathcal{V}_M f$.

## Source correspondence

* Section 3 (`\eqref{eq:vp-kernel}`--`\eqref{eq:vp-fourier}`):
  `Papers.arxiv_2606_12920.rectValleePoussinKernel`,
  `Papers.arxiv_2606_12920.integral_norm_rectValleePoussinKernel_le`,
  `Papers.arxiv_2606_12920.multiFourierCoeff_rectValleePoussinKernel`,
  `Papers.arxiv_2606_12920.rectValleePoussin`,
  `Papers.arxiv_2606_12920.multiFourierCoeff_rectValleePoussin`,
  `Papers.arxiv_2606_12920.rectValleePoussin_eq_sum_rectFreqBox`.
* Section 3 (`\label{lem:vp-properties}`, `\eqref{eq:vp-jackson}`):
  `Papers.arxiv_2606_12920.isMultiTrigPoly_rectValleePoussin`,
  `Papers.arxiv_2606_12920.hasRectSpectrumLe_rectValleePoussin`,
  `Papers.arxiv_2606_12920.isMultiTrigPoly_rectValleePoussin_of_memLp`,
  `Papers.arxiv_2606_12920.hasRectSpectrumLe_rectValleePoussin_of_memLp`,
  `Papers.arxiv_2606_12920.rectValleePoussin_eq_self_of_isMultiTrigPoly_of_hasRectSpectrumLe`,
  `Papers.arxiv_2606_12920.rectValleePoussin_apply_eq_self_of_isMultiTrigPoly_of_hasRectSpectrumLe`,
  `Papers.arxiv_2606_12920.eLpNorm_rectValleePoussin_le`,
  `Papers.arxiv_2606_12920.memLp_rectValleePoussin`,
  `Papers.arxiv_2606_12920.periodicLpNorm_rectValleePoussin_le`,
  `Papers.arxiv_2606_12920.periodicLpNorm_sub_rectValleePoussin_le`,
  `Papers.arxiv_2606_12920.exists_periodicLpNorm_sub_rectValleePoussin_le`.
* Section 5 (telescoping difference-block vanishing):
  `Papers.arxiv_2606_12920.multiFourierCoeff_rectValleePoussin_sub_eq_zero`,
  `Papers.arxiv_2606_12920.rectPartialSum_rectValleePoussin_sub_eq_zero`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric
open scoped ENNReal Finset Topology

namespace Papers.arxiv_2606_12920

open AddCircle

/-! ### 1. Finite Fourier Expansion Helpers for Product Kernels -/

private lemma continuous_finset_prod_apply_vp {ι α : Type*} [TopologicalSpace α] (s : Finset ι)
    (g : ι → α → ℂ) (hg : ∀ i ∈ s, Continuous (g i)) :
    Continuous fun x : α ↦ ∏ i ∈ s, g i x := by
  have h := Finset.prod_induction g Continuous (fun _ _ ↦ Continuous.mul) continuous_const hg
  have heq : (∏ i ∈ s, g i) = fun x : α ↦ ∏ i ∈ s, g i x :=
    funext fun x ↦ Finset.prod_apply x s g
  rwa [heq] at h

private lemma eq_sum_Icc_of_mem_trigPolySubspace {M : ℕ} {g : AddCircle (2 * Real.pi) → ℂ}
    (hg_cont : Continuous g) (hg_mem : ⟨g, hg_cont⟩ ∈ trigPolySubspace (2 * Real.pi) M)
    (u : AddCircle (2 * Real.pi)) :
    g u = ∑ m ∈ Finset.Icc (-(M : ℤ)) M, fourierCoeff g m * fourier m u := by
  let P : trigPolySubspace (2 * Real.pi) M := ⟨⟨g, hg_cont⟩, hg_mem⟩
  have hrepr : (P : C(AddCircle (2 * Real.pi), ℂ)) =
      ∑ k : Finset.Icc (-(M : ℤ)) M,
        (trigPolyBasis (T := 2 * Real.pi) M).repr P k • fourier (T := 2 * Real.pi) k.1 :=
    (congrArg Subtype.val ((trigPolyBasis (T := 2 * Real.pi) M).sum_repr P).symm).trans (by simp)
  have heval := DFunLike.congr_fun hrepr u
  simp only [trigPolyBasis_repr_apply, ContinuousMap.coe_sum, Finset.sum_apply,
    ContinuousMap.smul_apply, smul_eq_mul] at heval
  exact heval.trans (Finset.sum_coe_sort (Finset.Icc (-(M : ℤ)) M)
    fun m ↦ fourierCoeff g m * fourier m u)

private lemma prod_eq_sum_rectFreqBox_of_mem_trigPolySubspace {d M : ℕ}
    {g : AddCircle (2 * Real.pi) → ℂ} (hg_cont : Continuous g)
    (hg_mem : ⟨g, hg_cont⟩ ∈ trigPolySubspace (2 * Real.pi) M) (x : PeriodicTorus d) :
    (∏ j : Fin d, g (x j)) =
      ∑ k ∈ rectFreqBox (fun _ ↦ M),
        (∏ j : Fin d, fourierCoeff g (k j)) * multiFourier k x := by
  simp_rw [fun j ↦ eq_sum_Icc_of_mem_trigPolySubspace hg_cont hg_mem (x j)]
  rw [Finset.prod_univ_sum, ← rectFreqBox_def (fun _ : Fin d ↦ M)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.prod_mul_distrib, multiFourier_apply]

private lemma multiCircleConv_prod_eq_sum_rectFreqBox {d M : ℕ}
    {g : AddCircle (2 * Real.pi) → ℂ} (hg_cont : Continuous g)
    (hg_mem : ⟨g, hg_cont⟩ ∈ trigPolySubspace (2 * Real.pi) M)
    {f : PeriodicTorus d → ℂ} (hf : Integrable f (periodicTorusHaar d)) (x : PeriodicTorus d) :
    multiCircleConv (fun y : PeriodicTorus d ↦ ∏ j : Fin d, g (y j)) f x =
      ∑ k ∈ rectFreqBox (fun _ ↦ M),
        (∏ j : Fin d, fourierCoeff g (k j)) * multiFourierCoeff f k * multiFourier k x := by
  rw [multiCircleConv_eq_swap]
  simp_rw [fun y ↦ prod_eq_sum_rectFreqBox_of_mem_trigPolySubspace hg_cont hg_mem (x - y),
    Finset.sum_mul]
  have hint (k : Fin d → ℤ) :
      Integrable (fun y ↦
        ((∏ j : Fin d, fourierCoeff g (k j)) * multiFourier k (x - y)) * f y)
        (periodicTorusHaar d) := by
    have heq : (fun y ↦ ((∏ j : Fin d, fourierCoeff g (k j)) * multiFourier k (x - y)) * f y) =
        fun y ↦ ((∏ j : Fin d, fourierCoeff g (k j)) * multiFourier k x) *
          (f y * multiFourier (-k) y) := by
      ext y; rw [multiFourier_sub_right]; ring
    rw [heq]; exact (integrable_mul_multiFourier hf (-k)).const_mul _
  rw [integral_finsetSum (rectFreqBox (fun _ ↦ M)) fun k _ ↦ hint k]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have heq : (fun y ↦ ((∏ j : Fin d, fourierCoeff g (k j)) * multiFourier k (x - y)) * f y) =
      fun y ↦ ((∏ j : Fin d, fourierCoeff g (k j)) * multiFourier k x) *
        (f y * multiFourier (-k) y) := by
    ext y; rw [multiFourier_sub_right]; ring
  rw [funext fun y ↦ congr_fun heq y, integral_const_mul, ← multiFourierCoeff_def]
  ring

private lemma integrable_conv_slice_of_continuous {d : ℕ} {K : PeriodicTorus d → ℂ}
    (hK : Continuous K) {f : PeriodicTorus d → ℂ} (hf : Integrable f (periodicTorusHaar d))
    (x : PeriodicTorus d) :
    Integrable (fun y : PeriodicTorus d ↦ K y * f (x - y)) (periodicTorusHaar d) := by
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hK.continuousOn
  have hf_shift : Integrable (fun y ↦ f (x - y)) (periodicTorusHaar d) :=
    memLp_one_iff_integrable.mp ((memLp_one_iff_integrable.mpr hf).comp_measurePreserving
      (Measure.measurePreserving_sub_left (periodicTorusHaar d) x))
  have heq : (fun y : PeriodicTorus d ↦ K y * f (x - y)) = fun y ↦ K y • f (x - y) := rfl
  rw [heq]
  exact hf_shift.bdd_smul B hK.aestronglyMeasurable
    (Eventually.of_forall fun y ↦ hB y (Set.mem_univ y))

private lemma valleePoussinKernel_mem_trigPolySubspace (N : ℕ) :
    (⟨valleePoussinKernel (T := 2 * Real.pi) N,
      continuous_valleePoussinKernel N⟩ : C(AddCircle (2 * Real.pi), ℂ)) ∈
      trigPolySubspace (2 * Real.pi) (2 * N) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · convert (trigPolySubspace (2 * Real.pi) 0).zero_mem
    ext u; exact valleePoussinKernel_zero_left u
  · let F₁ : C(AddCircle (2 * Real.pi), ℂ) :=
      ⟨circleFejerKernel (2 * N), continuous_circleFejerKernel (2 * N)⟩
    let F₂ : C(AddCircle (2 * Real.pi), ℂ) :=
      ⟨circleFejerKernel N, continuous_circleFejerKernel N⟩
    have h₁ : F₁ ∈ trigPolySubspace (2 * Real.pi) (2 * N) :=
      trigPolySubspace_mono (by omega : 2 * N - 1 ≤ 2 * N)
        (circleFejerKernel_mem_trigPolySubspace (by omega : 1 ≤ 2 * N))
    have h₂ : F₂ ∈ trigPolySubspace (2 * Real.pi) (2 * N) :=
      trigPolySubspace_mono (by omega : N - 1 ≤ 2 * N)
        (circleFejerKernel_mem_trigPolySubspace hN)
    have heq : (⟨valleePoussinKernel (T := 2 * Real.pi) N,
        continuous_valleePoussinKernel N⟩ : C(AddCircle (2 * Real.pi), ℂ)) =
        (2 : ℂ) • F₁ - F₂ := by
      ext u; simp [F₁, F₂, smul_eq_mul]
    rw [heq]
    exact Submodule.sub_mem _ (Submodule.smul_mem _ (2 : ℂ) h₁) h₂

/-! ### 2. Product de la Vallée Poussin Kernel and Operator -/

/-- Product de la Vallée Poussin kernel `V_N^{[d]}(x) = ∏_{j=1}^d V_N(x_j)` on `PeriodicTorus d`. -/
def rectValleePoussinKernel {d : ℕ} (N : ℕ) (x : PeriodicTorus d) : ℂ :=
  ∏ j : Fin d, valleePoussinKernel N (x j)

/-- Function-level definitional formula for `AddCircle.rectValleePoussinKernel`. -/
theorem rectValleePoussinKernel_def {d : ℕ} (N : ℕ) :
    rectValleePoussinKernel (d := d) N =
      fun x : PeriodicTorus d ↦ ∏ j : Fin d, valleePoussinKernel N (x j) := by rfl

@[simp, grind =]
theorem rectValleePoussinKernel_apply {d : ℕ} (N : ℕ) (x : PeriodicTorus d) :
    rectValleePoussinKernel N x = ∏ j : Fin d, valleePoussinKernel N (x j) := by rfl

/-- Continuity of `rectValleePoussinKernel N` on `PeriodicTorus d`. -/
@[fun_prop]
theorem continuous_rectValleePoussinKernel {d : ℕ} (N : ℕ) :
    Continuous (rectValleePoussinKernel (d := d) N) := by
  rw [rectValleePoussinKernel_def]
  exact continuous_finset_prod_apply_vp _ _ fun j _ ↦
    (continuous_valleePoussinKernel N).comp (continuous_apply j)

/-- Integrability of `rectValleePoussinKernel N` on `PeriodicTorus d`. -/
theorem integrable_rectValleePoussinKernel {d : ℕ} (N : ℕ) :
    Integrable (rectValleePoussinKernel (d := d) N) (periodicTorusHaar d) :=
  (continuous_rectValleePoussinKernel N).integrable_of_hasCompactSupport (.of_compactSpace _)

/-- Uniform $L^1(\mathbb{T}^d)$ norm bound `∫_{𝕋^d} ‖V_N^{[d]}(x)‖ dm_d(x) ≤ 3^d` for all
`N : ℕ`. -/
theorem integral_norm_rectValleePoussinKernel_le {d : ℕ} (N : ℕ) :
    ∫ x : PeriodicTorus d, ‖rectValleePoussinKernel N x‖ ∂periodicTorusHaar d ≤ (3 : ℝ) ^ d := by
  have hprod : (fun x : PeriodicTorus d ↦ ‖rectValleePoussinKernel N x‖) =
      fun x ↦ ∏ j : Fin d, ‖valleePoussinKernel N (x j)‖ := by
    ext x; rw [rectValleePoussinKernel_apply, norm_prod]
  rw [hprod, integral_periodicTorusHaar_fintype_prod
    (fun _ t ↦ ‖valleePoussinKernel (T := 2 * Real.pi) N t‖),
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact pow_le_pow_left₀ (integral_nonneg fun _ ↦ norm_nonneg _)
    (integral_norm_valleePoussinKernel_le N) d

private lemma eLpNorm_one_rectValleePoussinKernel_le {d : ℕ} (N : ℕ) :
    eLpNorm (rectValleePoussinKernel (d := d) N) 1 (periodicTorusHaar d) ≤ (3 : ℝ≥0∞) ^ d := by
  rw [eLpNorm_one_eq_lintegral_eNorm (continuous_rectValleePoussinKernel N).aestronglyMeasurable,
    ← ofReal_integral_norm_eq_lintegral_eNorm (integrable_rectValleePoussinKernel N)]
  refine (ENNReal.ofReal_le_ofReal (integral_norm_rectValleePoussinKernel_le (d := d) N)).trans_eq
    ?_
  rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_ofNat]

/-- Exact multidimensional Fourier coefficients of `rectValleePoussinKernel N`:
`(V_N^{[d]})^(k) = ∏_{j=1}^d v_N(k_j)`. -/
theorem multiFourierCoeff_rectValleePoussinKernel {d : ℕ} (N : ℕ) (k : Fin d → ℤ) :
    multiFourierCoeff (rectValleePoussinKernel (d := d) N) k =
      ∏ j : Fin d, (valleePoussinWeight N (k j) : ℂ) := by
  have hprod : (fun x : PeriodicTorus d ↦ rectValleePoussinKernel N x * multiFourier (-k) x) =
      fun x ↦ ∏ j : Fin d, (valleePoussinKernel N (x j) * fourier (-k j) (x j)) := by
    ext x
    rw [rectValleePoussinKernel_apply, multiFourier_apply, ← Finset.prod_mul_distrib]
    rfl
  rw [multiFourierCoeff_def, hprod, integral_periodicTorusHaar_fintype_prod
    (fun j t ↦ valleePoussinKernel (T := 2 * Real.pi) N t * fourier (-k j) t)]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have heq : (fun t : AddCircle (2 * Real.pi) ↦ valleePoussinKernel N t * fourier (-k j) t) =
      fun t ↦ fourier (-k j) t • valleePoussinKernel N t := by
    ext t; simp [smul_eq_mul, mul_comm]
  rw [heq]
  exact fourierCoeff_valleePoussinKernel N (k j)

/-- Finite Fourier character expansion of `rectValleePoussinKernel N` over `[-2N, 2N]^d`. -/
theorem rectValleePoussinKernel_eq_sum_rectFreqBox {d : ℕ} (N : ℕ) (x : PeriodicTorus d) :
    rectValleePoussinKernel N x =
      ∑ k ∈ rectFreqBox (fun _ ↦ 2 * N),
        (∏ j : Fin d, (valleePoussinWeight N (k j) : ℂ)) * multiFourier k x := by
  rw [rectValleePoussinKernel_apply,
    prod_eq_sum_rectFreqBox_of_mem_trigPolySubspace (continuous_valleePoussinKernel N)
      (valleePoussinKernel_mem_trigPolySubspace N) x]
  simp_rw [fourierCoeff_valleePoussinKernel]

/-- Product de la Vallée Poussin mean `(𝒱_N f)(x) = (V_N^{[d]} * f)(x)` on `PeriodicTorus d`. -/
def rectValleePoussin {d : ℕ} (N : ℕ) (f : PeriodicTorus d → ℂ) (x : PeriodicTorus d) : ℂ :=
  multiCircleConv (rectValleePoussinKernel N) f x

/-- Function-level definitional formula for `AddCircle.rectValleePoussin`. -/
theorem rectValleePoussin_def {d : ℕ} (N : ℕ) (f : PeriodicTorus d → ℂ) :
    rectValleePoussin N f = multiCircleConv (rectValleePoussinKernel N) f := by rfl

@[simp, grind =]
theorem rectValleePoussin_apply {d : ℕ} (N : ℕ) (f : PeriodicTorus d → ℂ)
    (x : PeriodicTorus d) :
    rectValleePoussin N f x = multiCircleConv (rectValleePoussinKernel N) f x := by rfl

/-- Product de la Vallée Poussin means of the zero function vanish identically. -/
@[grind =]
theorem rectValleePoussin_zero {d : ℕ} (N : ℕ) (x : PeriodicTorus d) :
    rectValleePoussin N (0 : PeriodicTorus d → ℂ) x = 0 := by
  simp [rectValleePoussin_apply]

/-- Additivity of `rectValleePoussin` for `periodicTorusHaar d`-integrable functions. -/
theorem rectValleePoussin_add {d : ℕ} (N : ℕ) {f g : PeriodicTorus d → ℂ}
    (hf : Integrable f (periodicTorusHaar d)) (hg : Integrable g (periodicTorusHaar d))
    (x : PeriodicTorus d) :
    rectValleePoussin N (f + g) x = rectValleePoussin N f x + rectValleePoussin N g x := by
  simp only [rectValleePoussin_apply, multiCircleConv_apply, Pi.add_apply, mul_add]
  exact integral_add
    (integrable_conv_slice_of_continuous (continuous_rectValleePoussinKernel N) hf x)
    (integrable_conv_slice_of_continuous (continuous_rectValleePoussinKernel N) hg x)

/-- Negation linearity of `rectValleePoussin`. -/
theorem rectValleePoussin_neg {d : ℕ} (N : ℕ) (f : PeriodicTorus d → ℂ) (x : PeriodicTorus d) :
    rectValleePoussin N (-f) x = -rectValleePoussin N f x := by
  simp only [rectValleePoussin_apply, multiCircleConv_apply, Pi.neg_apply, mul_neg, integral_neg]

/-- Subtractivity of `rectValleePoussin` for `periodicTorusHaar d`-integrable functions. -/
theorem rectValleePoussin_sub {d : ℕ} (N : ℕ) {f g : PeriodicTorus d → ℂ}
    (hf : Integrable f (periodicTorusHaar d)) (hg : Integrable g (periodicTorusHaar d))
    (x : PeriodicTorus d) :
    rectValleePoussin N (f - g) x = rectValleePoussin N f x - rectValleePoussin N g x := by
  simp only [rectValleePoussin_apply, multiCircleConv_apply, Pi.sub_apply, mul_sub]
  exact integral_sub
    (integrable_conv_slice_of_continuous (continuous_rectValleePoussinKernel N) hf x)
    (integrable_conv_slice_of_continuous (continuous_rectValleePoussinKernel N) hg x)

/-- Scalar homogeneity of `rectValleePoussin` for `c • f`. -/
theorem rectValleePoussin_const_smul {d : ℕ} (N : ℕ) (c : ℂ) (f : PeriodicTorus d → ℂ)
    (x : PeriodicTorus d) :
    rectValleePoussin N (c • f) x = c * rectValleePoussin N f x := by
  simp only [rectValleePoussin_apply, multiCircleConv_apply, Pi.smul_apply, smul_eq_mul]
  have heq : (fun y : PeriodicTorus d ↦ rectValleePoussinKernel N y * (c * f (x - y))) =
      fun y ↦ c * (rectValleePoussinKernel N y * f (x - y)) := funext fun _ ↦ by ring
  rw [heq, integral_const_mul]

/-- Almost-everywhere congruence invariance of `rectValleePoussin`. -/
theorem rectValleePoussin_congr_ae {d : ℕ} (N : ℕ) {f g : PeriodicTorus d → ℂ}
    (hfg : f =ᵐ[periodicTorusHaar d] g) :
    rectValleePoussin N f = rectValleePoussin N g := by
  ext x
  simp only [rectValleePoussin_apply, multiCircleConv_apply]
  have hshift : (fun y ↦ f (x - y)) =ᵐ[periodicTorusHaar d] fun y ↦ g (x - y) :=
    (Measure.measurePreserving_sub_left (periodicTorusHaar d) x).quasiMeasurePreserving.ae_eq_comp
      hfg
  exact integral_congr_ae (hshift.mono fun y hy ↦ by dsimp only at hy ⊢; rw [hy])

/-- **Fourier multiplier formula** for `rectValleePoussin`: for any `periodicTorusHaar d`-integrable
`f`, `(𝒱_N f)^(k) = (∏_{j=1}^d v_N(k_j)) f̂(k)`. -/
theorem multiFourierCoeff_rectValleePoussin {d : ℕ} (N : ℕ) {f : PeriodicTorus d → ℂ}
    (hf : Integrable f (periodicTorusHaar d)) (k : Fin d → ℤ) :
    multiFourierCoeff (rectValleePoussin N f) k =
      (∏ j : Fin d, (valleePoussinWeight N (k j) : ℂ)) * multiFourierCoeff f k := by
  rw [rectValleePoussin_def,
    multiFourierCoeff_multiCircleConv (integrable_rectValleePoussinKernel N) hf k,
    multiFourierCoeff_rectValleePoussinKernel]

/-- Pointwise finite Fourier expansion of `rectValleePoussin N f` over `rectFreqBox (fun _ ↦ 2 * N)`
for any `periodicTorusHaar d`-integrable `f`. -/
theorem rectValleePoussin_eq_sum_rectFreqBox {d : ℕ} (N : ℕ) {f : PeriodicTorus d → ℂ}
    (hf : Integrable f (periodicTorusHaar d)) (x : PeriodicTorus d) :
    rectValleePoussin N f x =
      ∑ k ∈ rectFreqBox (fun _ ↦ 2 * N),
        (∏ j : Fin d, (valleePoussinWeight N (k j) : ℂ)) *
          multiFourierCoeff f k * multiFourier k x := by
  rw [rectValleePoussin_apply, rectValleePoussinKernel_def,
    multiCircleConv_prod_eq_sum_rectFreqBox (continuous_valleePoussinKernel N)
      (valleePoussinKernel_mem_trigPolySubspace N) hf x]
  simp_rw [fourierCoeff_valleePoussinKernel]

/-! ### 3. Spectral Support, Polynomial Reproduction, and $L^p$ Boundedness -/

/-- For any `periodicTorusHaar d`-integrable `f`, `rectValleePoussin N f` is a multidimensional
trigonometric polynomial. -/
theorem isMultiTrigPoly_rectValleePoussin {d : ℕ} (N : ℕ) {f : PeriodicTorus d → ℂ}
    (hf : Integrable f (periodicTorusHaar d)) :
    IsMultiTrigPoly (rectValleePoussin N f) := by
  rw [isMultiTrigPoly_iff]
  exact ⟨rectFreqBox (fun _ ↦ 2 * N),
    fun k ↦ (∏ j : Fin d, (valleePoussinWeight N (k j) : ℂ)) * multiFourierCoeff f k,
    rectValleePoussin_eq_sum_rectFreqBox N hf⟩

/-- Sharp spectral cutoff of `rectValleePoussin N f`: `(𝒱_N f)^(k) = 0` whenever `2 * N ≤ |k_j|`
for at least one coordinate `j : Fin d`. -/
theorem multiFourierCoeff_rectValleePoussin_eq_zero_of_two_mul_le_abs {d : ℕ} (N : ℕ)
    {f : PeriodicTorus d → ℂ} (hf : Integrable f (periodicTorusHaar d)) {k : Fin d → ℤ}
    (hk : ∃ j : Fin d, 2 * (N : ℤ) ≤ |k j|) :
    multiFourierCoeff (rectValleePoussin N f) k = 0 := by
  obtain ⟨j, hj⟩ := hk
  rw [multiFourierCoeff_rectValleePoussin N hf k,
    Finset.prod_eq_zero (Finset.mem_univ j) (by
      rw [valleePoussinWeight_of_two_mul_le_abs N (by exact_mod_cast hj), Complex.ofReal_zero]),
    zero_mul]

/-- For any `periodicTorusHaar d`-integrable `f`, `rectValleePoussin N f` has rectangular Fourier
spectrum contained in `[-2N, 2N]^d`. -/
theorem hasRectSpectrumLe_rectValleePoussin {d : ℕ} (N : ℕ) {f : PeriodicTorus d → ℂ}
    (hf : Integrable f (periodicTorusHaar d)) :
    HasRectSpectrumLe (2 * N) (rectValleePoussin N f) := by
  rw [hasRectSpectrumLe_iff]
  intro k ⟨j, hj⟩
  exact multiFourierCoeff_rectValleePoussin_eq_zero_of_two_mul_le_abs N hf
    ⟨j, by push_cast at hj; omega⟩

/-- For `1 ≤ p` (`p : ℝ≥0∞`) and `f ∈ L^p(𝕋^d)`, `rectValleePoussin N f` is a multidimensional
trigonometric polynomial. -/
theorem isMultiTrigPoly_rectValleePoussin_of_memLp {d : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p) (N : ℕ)
    {f : PeriodicTorus d → ℂ} (hf : MemLp f p (periodicTorusHaar d)) :
    IsMultiTrigPoly (rectValleePoussin N f) :=
  isMultiTrigPoly_rectValleePoussin N (hf.integrable hp)

/-- For `1 ≤ p` (`p : ℝ≥0∞`) and `f ∈ L^p(𝕋^d)`, `rectValleePoussin N f` has rectangular Fourier
spectrum contained in `[-2N, 2N]^d`. -/
theorem hasRectSpectrumLe_rectValleePoussin_of_memLp {d : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p) (N : ℕ)
    {f : PeriodicTorus d → ℂ} (hf : MemLp f p (periodicTorusHaar d)) :
    HasRectSpectrumLe (2 * N) (rectValleePoussin N f) :=
  hasRectSpectrumLe_rectValleePoussin N (hf.integrable hp)

/-- Continuity of `rectValleePoussin N f` for any `periodicTorusHaar d`-integrable `f`. -/
@[fun_prop]
theorem continuous_rectValleePoussin {d : ℕ} (N : ℕ) {f : PeriodicTorus d → ℂ}
    (hf : Integrable f (periodicTorusHaar d)) :
    Continuous (rectValleePoussin N f) :=
  (isMultiTrigPoly_rectValleePoussin N hf).continuous

/-- **Pointwise polynomial reproduction**: if `1 ≤ N` and `Q` is a multidimensional trigonometric
polynomial with spectrum contained in `[-N, N]^d`, then `rectValleePoussin N Q x = Q x`. -/
theorem rectValleePoussin_apply_eq_self_of_isMultiTrigPoly_of_hasRectSpectrumLe {d N : ℕ}
    (hN : 1 ≤ N) {Q : PeriodicTorus d → ℂ} (hQ : IsMultiTrigPoly Q)
    (hspec : HasRectSpectrumLe N Q) (x : PeriodicTorus d) :
    rectValleePoussin N Q x = Q x := by
  rw [rectValleePoussin_eq_sum_rectFreqBox N hQ.integrable x,
    eq_sum_rectFreqBox_of_isMultiTrigPoly_of_hasRectSpectrumLe hQ hspec x]
  have hsub : rectFreqBox (fun _ : Fin d ↦ N) ⊆ rectFreqBox (fun _ : Fin d ↦ 2 * N) :=
    rectFreqBox_mono fun _ ↦ by omega
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [mem_rectFreqBox] at hk
    have hprod : (∏ j : Fin d, (valleePoussinWeight N (k j) : ℂ)) = 1 :=
      Finset.prod_eq_one fun j _ ↦ by
        rw [valleePoussinWeight_of_abs_le hN (by exact_mod_cast hk j), Complex.ofReal_one]
    rw [hprod, one_mul]
  · intro k _ hk_not
    rw [mem_rectFreqBox, not_forall] at hk_not
    obtain ⟨j, hj⟩ := hk_not
    rw [hasRectSpectrumLe_iff.mp hspec k ⟨j, not_le.mp hj⟩, mul_zero, zero_mul]

/-- **Polynomial reproduction**: if `1 ≤ N` and `Q` is a multidimensional trigonometric polynomial
with spectrum contained in `[-N, N]^d`, then `rectValleePoussin N Q = Q`. -/
theorem rectValleePoussin_eq_self_of_isMultiTrigPoly_of_hasRectSpectrumLe {d N : ℕ}
    (hN : 1 ≤ N) {Q : PeriodicTorus d → ℂ} (hQ : IsMultiTrigPoly Q)
    (hspec : HasRectSpectrumLe N Q) :
    rectValleePoussin N Q = Q :=
  funext (rectValleePoussin_apply_eq_self_of_isMultiTrigPoly_of_hasRectSpectrumLe hN hQ hspec)

/-- **Uniform `eLpNorm` boundedness** of `rectValleePoussin N` on `PeriodicTorus d` for all
`1 ≤ p ≤ ∞`: `‖𝒱_N f‖_p ≤ 3^d ‖f‖_p`. -/
theorem eLpNorm_rectValleePoussin_le {d : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p) (N : ℕ)
    {f : PeriodicTorus d → ℂ} (hf : AEStronglyMeasurable f (periodicTorusHaar d)) :
    eLpNorm (rectValleePoussin N f) p (periodicTorusHaar d) ≤
      (3 : ℝ≥0∞) ^ d * eLpNorm f p (periodicTorusHaar d) := by
  rw [rectValleePoussin_def]
  exact (eLpNorm_multiCircleConv_le hp
    (continuous_rectValleePoussinKernel N).aestronglyMeasurable hf).trans
    (mul_le_mul' (eLpNorm_one_rectValleePoussinKernel_le N) le_rfl)

/-- Membership `rectValleePoussin N f ∈ L^p(𝕋^d)` for `1 ≤ p ≤ ∞` and `f ∈ L^p(𝕋^d)`. -/
theorem memLp_rectValleePoussin {d : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p) (N : ℕ)
    {f : PeriodicTorus d → ℂ} (hf : MemLp f p (periodicTorusHaar d)) :
    MemLp (rectValleePoussin N f) p (periodicTorusHaar d) :=
  (isMultiTrigPoly_rectValleePoussin_of_memLp hp N hf).memLp p

/-- **Uniform real-valued $L^p(\mathbb{T}^d)$ norm bound** `‖𝒱_N f‖_p ≤ 3^d ‖f‖_p` for `1 ≤ p` and
`f ∈ L^p(𝕋^d)`. -/
theorem periodicLpNorm_rectValleePoussin_le {d : ℕ} {p : ℝ} (hp : 1 ≤ p) (N : ℕ)
    {f : PeriodicTorus d → ℂ} (hf : MemLp f (ENNReal.ofReal p) (periodicTorusHaar d)) :
    periodicLpNorm p (rectValleePoussin N f) ≤ (3 : ℝ) ^ d * periodicLpNorm p f := by
  rw [periodicLpNorm_def, periodicLpNorm_def]
  have hle := eLpNorm_rectValleePoussin_le (ENNReal.one_le_ofReal.mpr hp) N hf.aestronglyMeasurable
  have hfin : (3 : ℝ≥0∞) ^ d * eLpNorm f (ENNReal.ofReal p) (periodicTorusHaar d) ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofNat_ne_top) hf.eLpNorm_lt_top.ne
  refine (ENNReal.toReal_mono hfin hle).trans_eq ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow]
  norm_num

/-! ### 4. Multidimensional $L^p$ Jackson Estimate for `rectValleePoussin` -/

private def rectJacksonKernel {d : ℕ} (m : ℕ) (y : PeriodicTorus d) : ℂ :=
  ∏ j : Fin d, circleJacksonKernel m (y j)

private def rectJacksonKernelRe {d : ℕ} (m : ℕ) (y : PeriodicTorus d) : ℝ :=
  ∏ j : Fin d, (circleJacksonKernel m (y j)).re

private lemma continuous_rectJacksonKernel {d : ℕ} (m : ℕ) :
    Continuous (rectJacksonKernel (d := d) m) :=
  continuous_finset_prod_apply_vp _ _ fun j _ ↦
    (continuous_circleJacksonKernel m).comp (continuous_apply j)

private lemma ofReal_rectJacksonKernelRe {d : ℕ} (m : ℕ) (y : PeriodicTorus d) :
    (rectJacksonKernelRe m y : ℂ) = rectJacksonKernel m y := by
  simp only [rectJacksonKernelRe, rectJacksonKernel, Complex.ofReal_prod,
    ofReal_re_circleJacksonKernel]

private lemma continuous_rectJacksonKernelRe {d : ℕ} (m : ℕ) :
    Continuous (rectJacksonKernelRe (d := d) m) := by
  have heq : rectJacksonKernelRe (d := d) m = fun y ↦ (rectJacksonKernel m y).re :=
    funext fun y ↦ by rw [← ofReal_rectJacksonKernelRe, Complex.ofReal_re]
  rw [heq]
  exact Complex.continuous_re.comp (continuous_rectJacksonKernel m)

private lemma rectJacksonKernelRe_nonneg {d : ℕ} (m : ℕ) (y : PeriodicTorus d) :
    0 ≤ rectJacksonKernelRe m y :=
  Finset.prod_nonneg fun j _ ↦ circleJacksonKernel_re_nonneg m (y j)

private lemma norm_rectJacksonKernel {d : ℕ} (m : ℕ) (y : PeriodicTorus d) :
    ‖rectJacksonKernel m y‖ = rectJacksonKernelRe m y := by
  rw [← ofReal_rectJacksonKernelRe, Complex.norm_real,
    Real.norm_of_nonneg (rectJacksonKernelRe_nonneg m y)]

private lemma integral_rectJacksonKernel {d m : ℕ} (hm : 1 ≤ m) :
    ∫ y : PeriodicTorus d, rectJacksonKernel m y ∂periodicTorusHaar d = 1 := by
  rw [show rectJacksonKernel (d := d) m =
      fun y : PeriodicTorus d ↦ ∏ j : Fin d, circleJacksonKernel m (y j) from rfl,
    integral_periodicTorusHaar_fintype_prod
      (fun _ u ↦ circleJacksonKernel (T := 2 * Real.pi) m u)]
  simp [integral_circleJacksonKernel hm]

private lemma integral_rectJacksonKernelRe {d m : ℕ} (hm : 1 ≤ m) :
    ∫ y : PeriodicTorus d, rectJacksonKernelRe m y ∂periodicTorusHaar d = 1 := by
  rw [show rectJacksonKernelRe (d := d) m =
      fun y : PeriodicTorus d ↦ ∏ j : Fin d, (circleJacksonKernel m (y j)).re from rfl,
    integral_periodicTorusHaar_fintype_prod
      (fun _ u ↦ (circleJacksonKernel (T := 2 * Real.pi) m u).re)]
  simp [integral_re_circleJacksonKernel hm]

private lemma integral_rectJacksonKernelRe_mul_norm_le {d m : ℕ} (hm : 1 ≤ m) :
    ∫ y : PeriodicTorus d, rectJacksonKernelRe m y * ‖y‖ ∂periodicTorusHaar d ≤
      (d : ℝ) * ((2 * Real.pi) / (Real.sqrt 2 * (m : ℝ))) := by
  have hnorm_sum (y : PeriodicTorus d) : ‖y‖ ≤ ∑ i : Fin d, ‖y i‖ :=
    (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun j _ ↦ norm_nonneg (y j))).mpr fun i ↦
      Finset.single_le_sum (fun j _ ↦ norm_nonneg (y j)) (Finset.mem_univ i)
  have hcont_lhs : Continuous (fun y : PeriodicTorus d ↦ rectJacksonKernelRe m y * ‖y‖) :=
    (continuous_rectJacksonKernelRe m).mul continuous_norm
  have hcont_i (i : Fin d) :
      Continuous (fun y : PeriodicTorus d ↦ rectJacksonKernelRe m y * ‖y i‖) :=
    (continuous_rectJacksonKernelRe m).mul (continuous_norm.comp (continuous_apply i))
  have hint_i (i : Fin d) :
      Integrable (fun y : PeriodicTorus d ↦ rectJacksonKernelRe m y * ‖y i‖)
        (periodicTorusHaar d) :=
    (hcont_i i).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hsum_cont :
      Continuous (fun y : PeriodicTorus d ↦ ∑ i : Fin d, rectJacksonKernelRe m y * ‖y i‖) := by
    have hs := Finset.sum_induction
      (fun (i : Fin d) (y : PeriodicTorus d) ↦ rectJacksonKernelRe m y * ‖y i‖) Continuous
      (fun _ _ ↦ Continuous.add) continuous_const (s := Finset.univ) fun i _ ↦ hcont_i i
    rwa [show (∑ i : Fin d, fun y : PeriodicTorus d ↦ rectJacksonKernelRe m y * ‖y i‖) =
      fun y ↦ ∑ i : Fin d, rectJacksonKernelRe m y * ‖y i‖ from
        funext fun y ↦ Finset.sum_apply y Finset.univ _] at hs
  have hsum_int :
      Integrable (fun y : PeriodicTorus d ↦ ∑ i : Fin d, rectJacksonKernelRe m y * ‖y i‖)
        (periodicTorusHaar d) :=
    hsum_cont.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hcoord (i : Fin d) :
      ∫ y : PeriodicTorus d, rectJacksonKernelRe m y * ‖y i‖ ∂periodicTorusHaar d ≤
        (2 * Real.pi) / (Real.sqrt 2 * (m : ℝ)) := by
    let g : Fin d → AddCircle (2 * Real.pi) → ℝ := fun j u ↦
      if j = i then dist u 0 * (circleJacksonKernel m u).re else (circleJacksonKernel m u).re
    have hprod_eq (y : PeriodicTorus d) :
        rectJacksonKernelRe m y * ‖y i‖ = ∏ j : Fin d, g j (y j) := by
      rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ g j (y j)) (Finset.mem_univ i)]
      have herase : ∏ j ∈ Finset.univ.erase i, g j (y j) =
          ∏ j ∈ Finset.univ.erase i, (circleJacksonKernel m (y j)).re :=
        Finset.prod_congr rfl fun j hj ↦ by simp [g, Finset.ne_of_mem_erase hj]
      rw [herase, show g i (y i) = ‖y i‖ * (circleJacksonKernel m (y i)).re by
        simp [g, dist_zero_right]]
      rw [mul_assoc, Finset.mul_prod_erase Finset.univ
        (fun j ↦ (circleJacksonKernel m (y j)).re) (Finset.mem_univ i), mul_comm]
      rfl
    simp_rw [hprod_eq]
    rw [integral_periodicTorusHaar_fintype_prod g,
      ← Finset.mul_prod_erase Finset.univ
        (fun j ↦ ∫ u : AddCircle (2 * Real.pi), g j u ∂haarAddCircle) (Finset.mem_univ i)]
    have herase_int :
        ∏ j ∈ Finset.univ.erase i, ∫ u : AddCircle (2 * Real.pi), g j u ∂haarAddCircle = 1 :=
      Finset.prod_eq_one fun j hj ↦ by
        simp [g, Finset.ne_of_mem_erase hj, integral_re_circleJacksonKernel hm]
    rw [herase_int, mul_one]
    simpa [g] using integral_dist_mul_circleJacksonKernel_le_sqrt_two (T := 2 * Real.pi) hm
  calc
    ∫ y : PeriodicTorus d, rectJacksonKernelRe m y * ‖y‖ ∂periodicTorusHaar d
        ≤ ∫ y : PeriodicTorus d, (∑ i : Fin d, rectJacksonKernelRe m y * ‖y i‖)
            ∂periodicTorusHaar d :=
          integral_mono (hcont_lhs.integrable_of_hasCompactSupport (.of_compactSpace _)) hsum_int
            fun y ↦ (mul_le_mul_of_nonneg_left (hnorm_sum y)
              (rectJacksonKernelRe_nonneg m y)).trans_eq (Finset.mul_sum Finset.univ _ _)
    _ = ∑ i : Fin d, ∫ y : PeriodicTorus d, rectJacksonKernelRe m y * ‖y i‖ ∂periodicTorusHaar d :=
          integral_finsetSum Finset.univ fun i _ ↦ hint_i i
    _ ≤ ∑ _i : Fin d, (2 * Real.pi) / (Real.sqrt 2 * (m : ℝ)) :=
          Finset.sum_le_sum fun i _ ↦ hcoord i
    _ = (d : ℝ) * ((2 * Real.pi) / (Real.sqrt 2 * (m : ℝ))) := by simp

private lemma isMultiTrigPoly_and_hasRectSpectrumLe_rectJacksonConv {d N m : ℕ} (hm : 1 ≤ m)
    (hdeg : 2 * m - 2 ≤ N) {f : PeriodicTorus d → ℂ} (hf : Integrable f (periodicTorusHaar d)) :
    IsMultiTrigPoly (multiCircleConv (rectJacksonKernel m) f) ∧
      HasRectSpectrumLe N (multiCircleConv (rectJacksonKernel m) f) := by
  have hJ_mem : (⟨circleJacksonKernel (T := 2 * Real.pi) m,
      continuous_circleJacksonKernel m⟩ : C(AddCircle (2 * Real.pi), ℂ)) ∈
      trigPolySubspace (2 * Real.pi) N :=
    trigPolySubspace_mono hdeg (circleJacksonKernel_mem_trigPolySubspace hm)
  have hexp (x : PeriodicTorus d) :=
    multiCircleConv_prod_eq_sum_rectFreqBox (continuous_circleJacksonKernel m) hJ_mem hf x
  set c : (Fin d → ℤ) → ℂ := fun k ↦
    (∏ j : Fin d, fourierCoeff (circleJacksonKernel (T := 2 * Real.pi) m) (k j)) *
      multiFourierCoeff f k
  refine ⟨isMultiTrigPoly_iff.mpr ⟨rectFreqBox (fun _ ↦ N), c, hexp⟩,
    hasRectSpectrumLe_iff.mpr fun k ⟨j, hj⟩ ↦ ?_⟩
  have hconv_eq : multiCircleConv (rectJacksonKernel m) f =
      fun x ↦ ∑ l ∈ rectFreqBox (fun _ ↦ N), c l * multiFourier l x := funext hexp
  rw [hconv_eq, multiFourierCoeff_finset_sum (rectFreqBox (fun _ ↦ N))
    (fun l x ↦ c l * multiFourier l x)
    (fun l _ ↦ ((continuous_multiFourier l).integrable_of_hasCompactSupport
      (.of_compactSpace _)).const_mul _) k]
  refine Finset.sum_eq_zero fun l hl ↦ ?_
  have hlk : l ≠ k := by
    intro h; subst h; rw [mem_rectFreqBox] at hl; exact not_le.mpr hj (hl j)
  rw [show (fun x ↦ c l * multiFourier l x) = c l • multiFourier l from rfl,
    multiFourierCoeff_const_smul, multiFourierCoeff_multiFourier, ite_eq_right hlk, mul_zero]

private lemma shift_rpow_lintegral_rectJacksonKernel_le {d m N : ℕ} (hN : 1 ≤ N) {p : ℝ}
    (hp : 1 ≤ p) {f : PeriodicTorus d → ℂ}
    (hf : MemLp f (ENNReal.ofReal p) (periodicTorusHaar d)) (y : PeriodicTorus d) :
    (∫⁻ x : PeriodicTorus d,
      (‖rectJacksonKernel m y‖ₑ * ‖f (x - y) - f x‖ₑ) ^ p ∂periodicTorusHaar d) ^ (1 / p) ≤
      ENNReal.ofReal (rectJacksonKernelRe m y *
        ((1 + (N : ℝ) * ‖y‖) * periodicLpModulus p (1 / (N : ℝ)) f)) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  set q : ℝ≥0∞ := ENNReal.ofReal p
  have hq0 : q ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  have hq_top : q ≠ ∞ := ENNReal.ofReal_ne_top
  set δ : ℝ := 1 / (N : ℝ)
  have hδ_pos : 0 < δ := one_div_pos.mpr hN_pos
  have hpull : (∫⁻ x : PeriodicTorus d,
      (‖rectJacksonKernel m y‖ₑ * ‖f (x - y) - f x‖ₑ) ^ p ∂periodicTorusHaar d) ^ (1 / p) =
      ‖rectJacksonKernel m y‖ₑ *
        (∫⁻ x : PeriodicTorus d, ‖f (x + (-y)) - f x‖ₑ ^ p ∂periodicTorusHaar d) ^ (1 / p) := by
    have hne : ‖rectJacksonKernel m y‖ₑ ^ p ≠ ∞ :=
      ENNReal.rpow_ne_top_of_nonneg hp_pos.le eNorm_ne_top
    have h1 : ∫⁻ x : PeriodicTorus d,
        (‖rectJacksonKernel m y‖ₑ * ‖f (x - y) - f x‖ₑ) ^ p ∂periodicTorusHaar d =
        ‖rectJacksonKernel m y‖ₑ ^ p *
          ∫⁻ x : PeriodicTorus d, ‖f (x + (-y)) - f x‖ₑ ^ p ∂periodicTorusHaar d := by
      rw [← lintegral_const_mul' _ _ hne]
      exact lintegral_congr fun x ↦ by
        rw [show x - y = x + -y from sub_eq_add_neg x y,
          ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le]
    rw [h1, ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
      mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one]
  rw [hpull]
  have hg_mem : MemLp (fun x ↦ f (x + (-y)) - f x) q (periodicTorusHaar d) :=
    (hf.comp_measurePreserving (measurePreserving_add_right (periodicTorusHaar d) (-y))).sub hf
  have heLp : (∫⁻ x : PeriodicTorus d, ‖f (x + (-y)) - f x‖ₑ ^ p ∂periodicTorusHaar d) ^ (1 / p) =
      ENNReal.ofReal (periodicLpNorm p (fun x ↦ f (x + (-y)) - f x)) := by
    have h := eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hq_top hg_mem.aestronglyMeasurable
    rw [ENNReal.toReal_ofReal hp_pos.le] at h
    rw [← h, periodicLpNorm_def, ENNReal.ofReal_toReal hg_mem.eLpNorm_lt_top.ne]
  have hJ_enorm : ‖rectJacksonKernel m y‖ₑ = ENNReal.ofReal (rectJacksonKernelRe m y) := by
    rw [← ofReal_norm, norm_rectJacksonKernel]
  rw [hJ_enorm, heLp, ← ENNReal.ofReal_mul (rectJacksonKernelRe_nonneg m y)]
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (rectJacksonKernelRe_nonneg m y))
  set k : ℕ := ⌊(N : ℝ) * ‖y‖⌋₊ + 1
  have hk_ge : ‖y‖ ≤ (k : ℝ) * δ := by
    have hlt : (N : ℝ) * ‖y‖ ≤ (k : ℝ) := by
      push_cast [k]; exact (Nat.lt_floor_add_one ((N : ℝ) * ‖y‖)).le
    calc
      ‖y‖ = ((N : ℝ) * ‖y‖) * δ := by simp only [δ]; field_simp [hN_pos.ne']
      _ ≤ (k : ℝ) * δ := mul_le_mul_of_nonneg_right hlt hδ_pos.le
  have hk_le : (k : ℝ) ≤ 1 + (N : ℝ) * ‖y‖ := by
    have hfl : (⌊(N : ℝ) * ‖y‖⌋₊ : ℝ) ≤ (N : ℝ) * ‖y‖ := Nat.floor_le (by positivity)
    push_cast [k]; linarith
  calc
    periodicLpNorm p (fun x ↦ f (x + (-y)) - f x)
        ≤ periodicLpModulus p ‖y‖ f :=
          periodicLpNorm_add_sub_le_periodicLpModulus hp (norm_nonneg y) hf (norm_neg y).le
    _ ≤ periodicLpModulus p ((k : ℝ) * δ) f :=
          periodicLpModulus_mono hp hf hk_ge
    _ ≤ (k : ℝ) * periodicLpModulus p δ f :=
          periodicLpModulus_nat_mul_le hp hδ_pos.le hf k
    _ ≤ (1 + (N : ℝ) * ‖y‖) * periodicLpModulus p δ f :=
          mul_le_mul_of_nonneg_right hk_le (periodicLpModulus_nonneg p δ f)

private lemma periodicLpNorm_sub_rectJacksonConv_le {d N : ℕ} (hN : 1 ≤ N) {p : ℝ} (hp : 1 ≤ p)
    {f : PeriodicTorus d → ℂ} (hf : MemLp f (ENNReal.ofReal p) (periodicTorusHaar d)) :
    periodicLpNorm p (f - multiCircleConv (rectJacksonKernel (N / 2 + 1)) f) ≤
      (1 + 4 * Real.pi * (d : ℝ)) * periodicLpModulus p (1 / (N : ℝ)) f := by
  set m : ℕ := N / 2 + 1
  have hm : 1 ≤ m := Nat.le_add_left 1 (N / 2)
  have hdeg : 2 * m - 2 ≤ N := by omega
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  set q : ℝ≥0∞ := ENNReal.ofReal p
  have hq1 : 1 ≤ q := ENNReal.one_le_ofReal.mpr hp
  have hq0 : q ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  have hq_top : q ≠ ∞ := ENNReal.ofReal_ne_top
  have hf_int : Integrable f (periodicTorusHaar d) := hf.integrable hq1
  set Q : PeriodicTorus d → ℂ := multiCircleConv (rectJacksonKernel m) f
  obtain ⟨hQ_poly, -⟩ := isMultiTrigPoly_and_hasRectSpectrumLe_rectJacksonConv hm hdeg hf_int
  have hdiff_eq (x : PeriodicTorus d) :
      f x - Q x = ∫ y : PeriodicTorus d,
        rectJacksonKernel m y * (f x - f (x - y)) ∂periodicTorusHaar d := by
    have h1 : ∫ y : PeriodicTorus d, rectJacksonKernel m y * f x ∂periodicTorusHaar d = f x := by
      rw [integral_mul_const, integral_rectJacksonKernel hm, one_mul]
    have h2 : Integrable (fun y : PeriodicTorus d ↦ rectJacksonKernel m y * f x)
        (periodicTorusHaar d) :=
      ((continuous_rectJacksonKernel m).integrable_of_hasCompactSupport
        (.of_compactSpace _)).mul_const (f x)
    have h3 : Integrable (fun y : PeriodicTorus d ↦ rectJacksonKernel m y * f (x - y))
        (periodicTorusHaar d) :=
      integrable_conv_slice_of_continuous (continuous_rectJacksonKernel m) hf_int x
    simpa only [Q, multiCircleConv_apply, mul_sub] using (h1 ▸ (integral_sub h2 h3)).symm
  have hpoint_enorm (x : PeriodicTorus d) :
      ‖f x - Q x‖ₑ ≤
        ∫⁻ y : PeriodicTorus d,
          ‖rectJacksonKernel m y‖ₑ * ‖f (x - y) - f x‖ₑ ∂periodicTorusHaar d := by
    rw [hdiff_eq x]
    refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun y ↦ ?_)
    rw [eNorm_mul, show ‖f x - f (x - y)‖ₑ = ‖f (x - y) - f x‖ₑ by
      simp only [← ofReal_norm, norm_sub_rev]]
  have hmeas_prod : AEMeasurable
      (Function.uncurry fun x y : PeriodicTorus d ↦
        ‖rectJacksonKernel m y‖ₑ * ‖f (x - y) - f x‖ₑ)
      ((periodicTorusHaar d).prod (periodicTorusHaar d)) := by
    have hmJ : AEMeasurable (fun z : PeriodicTorus d × PeriodicTorus d ↦
        ‖rectJacksonKernel m z.2‖ₑ) ((periodicTorusHaar d).prod (periodicTorusHaar d)) :=
      ((continuous_rectJacksonKernel m).comp continuous_snd).eNorm.aemeasurable
    have hmf1 : AEStronglyMeasurable (fun z : PeriodicTorus d × PeriodicTorus d ↦ f (z.1 - z.2))
        ((periodicTorusHaar d).prod (periodicTorusHaar d)) :=
      hf.aestronglyMeasurable.comp_quasiMeasurePreserving
        (quasiMeasurePreserving_sub_of_right_invariant
          (periodicTorusHaar d) (periodicTorusHaar d))
    have hmf2 : AEStronglyMeasurable (fun z : PeriodicTorus d × PeriodicTorus d ↦ f z.1)
        ((periodicTorusHaar d).prod (periodicTorusHaar d)) :=
      hf.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
    exact hmJ.mul (hmf1.sub hmf2).eNorm
  set δ : ℝ := 1 / (N : ℝ)
  set Maj : PeriodicTorus d → ℝ := fun y ↦
    rectJacksonKernelRe m y * ((1 + (N : ℝ) * ‖y‖) * periodicLpModulus p δ f)
  have hMaj_cont : Continuous Maj :=
    (continuous_rectJacksonKernelRe m).mul
      ((continuous_const.add (continuous_const.mul continuous_norm)).mul continuous_const)
  have hMaj_int : Integrable Maj (periodicTorusHaar d) :=
    hMaj_cont.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hMaj_nonneg : 0 ≤ᵐ[periodicTorusHaar d] Maj :=
    Eventually.of_forall fun y ↦ mul_nonneg (rectJacksonKernelRe_nonneg m y)
      (mul_nonneg (by positivity) (periodicLpModulus_nonneg p δ f))
  have heLp_le : eLpNorm (f - Q) q (periodicTorusHaar d) ≤
      ENNReal.ofReal (∫ y : PeriodicTorus d, Maj y ∂periodicTorusHaar d) := by
    have hfq_meas : AEStronglyMeasurable (f - Q) (periodicTorusHaar d) :=
      hf.aestronglyMeasurable.sub hQ_poly.continuous.aestronglyMeasurable
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hq_top hfq_meas,
      ENNReal.toReal_ofReal hp_pos.le]
    calc
      (∫⁻ x : PeriodicTorus d, ‖(f - Q) x‖ₑ ^ p ∂periodicTorusHaar d) ^ (1 / p)
          ≤ (∫⁻ x : PeriodicTorus d,
              (∫⁻ y : PeriodicTorus d,
                ‖rectJacksonKernel m y‖ₑ * ‖f (x - y) - f x‖ₑ ∂periodicTorusHaar d) ^ p
              ∂periodicTorusHaar d) ^ (1 / p) := by
            gcongr with x; exact hpoint_enorm x
      _ ≤ ∫⁻ y : PeriodicTorus d,
            (∫⁻ x : PeriodicTorus d,
              (‖rectJacksonKernel m y‖ₑ * ‖f (x - y) - f x‖ₑ) ^ p ∂periodicTorusHaar d) ^ (1 / p)
            ∂periodicTorusHaar d :=
            TauCeti.lintegral_Lp_lintegral_le hmeas_prod hp
      _ ≤ ∫⁻ y : PeriodicTorus d, ENNReal.ofReal (Maj y) ∂periodicTorusHaar d :=
            lintegral_mono (shift_rpow_lintegral_rectJacksonKernel_le hN hp hf)
      _ = ENNReal.ofReal (∫ y : PeriodicTorus d, Maj y ∂periodicTorusHaar d) :=
            (ofReal_integral_eq_lintegral_ofReal hMaj_int hMaj_nonneg).symm
  have hint_Maj_le : ∫ y : PeriodicTorus d, Maj y ∂periodicTorusHaar d ≤
      (1 + 4 * Real.pi * (d : ℝ)) * periodicLpModulus p δ f := by
    have hMaj_eq : Maj = fun y ↦
        (rectJacksonKernelRe m y + (N : ℝ) * (rectJacksonKernelRe m y * ‖y‖)) *
          periodicLpModulus p δ f := funext fun y ↦ by dsimp only [Maj]; ring
    have hJ1 : Integrable (rectJacksonKernelRe (d := d) m) (periodicTorusHaar d) :=
      (continuous_rectJacksonKernelRe m).integrable_of_hasCompactSupport (.of_compactSpace _)
    have hJ2 : Integrable (fun y : PeriodicTorus d ↦ rectJacksonKernelRe m y * ‖y‖)
        (periodicTorusHaar d) :=
      ((continuous_rectJacksonKernelRe m).mul continuous_norm).integrable_of_hasCompactSupport
        (.of_compactSpace _)
    rw [hMaj_eq, integral_mul_const, integral_add hJ1 (hJ2.const_mul (N : ℝ)),
      integral_rectJacksonKernelRe hm, integral_const_mul]
    refine mul_le_mul_of_nonneg_right (add_le_add le_rfl ?_) (periodicLpModulus_nonneg p δ f)
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hN_le_2m : (N : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast (show N ≤ 2 * m by omega)
    have hsqrt2 : (1 : ℝ) ≤ Real.sqrt 2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt one_le_two
    calc
      (N : ℝ) * ∫ y : PeriodicTorus d, rectJacksonKernelRe m y * ‖y‖ ∂periodicTorusHaar d
          ≤ (N : ℝ) * ((d : ℝ) * ((2 * Real.pi) / (Real.sqrt 2 * (m : ℝ)))) :=
            mul_le_mul_of_nonneg_left (integral_rectJacksonKernelRe_mul_norm_le hm) hN_pos.le
      _ ≤ (2 * (m : ℝ)) * ((d : ℝ) * ((2 * Real.pi) / (1 * (m : ℝ)))) := by
            gcongr
      _ = 4 * Real.pi * (d : ℝ) := by field_simp [hm_pos.ne']; ring
  have hint_nonneg : 0 ≤ ∫ y : PeriodicTorus d, Maj y ∂periodicTorusHaar d :=
    integral_nonneg_of_ae hMaj_nonneg
  rw [periodicLpNorm_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top heLp_le).trans
    ((ENNReal.toReal_ofReal hint_nonneg).trans_le hint_Maj_le)

/-- **Quantitative multidimensional $L^p$ Jackson estimate** for `rectValleePoussin`: for `1 ≤ N`,
`1 ≤ p`, and `f ∈ L^p(𝕋^d)`,
`‖f - 𝒱_N f‖_p ≤ (1 + 3^d) * (1 + 4 π d) * ω(1 / N, f)_p`. -/
theorem periodicLpNorm_sub_rectValleePoussin_le {d N : ℕ} (hN : 1 ≤ N) {p : ℝ} (hp : 1 ≤ p)
    {f : PeriodicTorus d → ℂ} (hf : MemLp f (ENNReal.ofReal p) (periodicTorusHaar d)) :
    periodicLpNorm p (fun x ↦ f x - rectValleePoussin N f x) ≤
      ((1 + (3 : ℝ) ^ d) * (1 + 4 * Real.pi * (d : ℝ))) *
        periodicLpModulus p (1 / (N : ℝ)) f := by
  set m : ℕ := N / 2 + 1
  have hm : 1 ≤ m := Nat.le_add_left 1 (N / 2)
  have hdeg : 2 * m - 2 ≤ N := by omega
  have hq1 : 1 ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.mpr hp
  have hf_int : Integrable f (periodicTorusHaar d) := hf.integrable hq1
  set Q : PeriodicTorus d → ℂ := multiCircleConv (rectJacksonKernel m) f
  obtain ⟨hQ_poly, hQ_spec⟩ :=
    isMultiTrigPoly_and_hasRectSpectrumLe_rectJacksonConv hm hdeg hf_int
  have hVQ : rectValleePoussin N Q = Q :=
    rectValleePoussin_eq_self_of_isMultiTrigPoly_of_hasRectSpectrumLe hN hQ_poly hQ_spec
  have hdecomp : (fun x ↦ f x - rectValleePoussin N f x) =
      (f - Q) - rectValleePoussin N (f - Q) := by
    ext x
    simp only [Pi.sub_apply]
    rw [rectValleePoussin_sub N hf_int hQ_poly.integrable x, congr_fun hVQ x]
    ring
  have hfQ_mem : MemLp (f - Q) (ENNReal.ofReal p) (periodicTorusHaar d) :=
    hf.sub (hQ_poly.memLp _)
  calc
    periodicLpNorm p (fun x ↦ f x - rectValleePoussin N f x)
        = periodicLpNorm p ((f - Q) - rectValleePoussin N (f - Q)) := by rw [hdecomp]
    _ ≤ periodicLpNorm p (f - Q) + periodicLpNorm p (rectValleePoussin N (f - Q)) :=
          periodicLpNorm_sub_le hp hfQ_mem (memLp_rectValleePoussin hq1 N hfQ_mem)
    _ ≤ periodicLpNorm p (f - Q) + (3 : ℝ) ^ d * periodicLpNorm p (f - Q) :=
          add_le_add le_rfl (periodicLpNorm_rectValleePoussin_le hp N hfQ_mem)
    _ = (1 + (3 : ℝ) ^ d) * periodicLpNorm p (f - Q) := by ring
    _ ≤ (1 + (3 : ℝ) ^ d) * ((1 + 4 * Real.pi * (d : ℝ)) *
          periodicLpModulus p (1 / (N : ℝ)) f) :=
          mul_le_mul_of_nonneg_left (periodicLpNorm_sub_rectJacksonConv_le hN hp hf)
            (by positivity)
    _ = ((1 + (3 : ℝ) ^ d) * (1 + 4 * Real.pi * (d : ℝ))) *
          periodicLpModulus p (1 / (N : ℝ)) f := by ring

/-- **Jackson-type $L^p$ approximation by product de la Vallée Poussin means**: for every `d : ℕ`
and `1 ≤ p < ∞`, there exists a constant `C > 0` (independent of `f` and `N`) such that
`‖f - 𝒱_N f‖_p ≤ C * ω(1 / N, f)_p` for all `f ∈ L^p(𝕋^d)` and all `N ≥ 2`. -/
theorem exists_periodicLpNorm_sub_rectValleePoussin_le (d : ℕ) {p : ℝ} (hp : 1 ≤ p) :
    ∃ C > 0, ∀ (f : PeriodicTorus d → ℂ),
      MemLp f (ENNReal.ofReal p) (periodicTorusHaar d) →
        ∀ N : ℕ, 2 ≤ N →
          periodicLpNorm p (fun x ↦ f x - rectValleePoussin N f x) ≤
            C * periodicLpModulus p (1 / (N : ℝ)) f :=
  ⟨(1 + (3 : ℝ) ^ d) * (1 + 4 * Real.pi * (d : ℝ)), by positivity,
    fun _ hf _ hN ↦ periodicLpNorm_sub_rectValleePoussin_le (by omega) hp hf⟩

/-! ### 5. Difference-Block Vanishing Identities -/

/-- Vanishing of Fourier coefficients of a de la Vallée Poussin difference block
`𝒱_N f - 𝒱_M f` on the frequency cube `[-M, M]^d` (`1 ≤ M ≤ N`). -/
theorem multiFourierCoeff_rectValleePoussin_sub_eq_zero {d M N : ℕ} (hM : 1 ≤ M) (hMN : M ≤ N)
    {f : PeriodicTorus d → ℂ} (hf : Integrable f (periodicTorusHaar d))
    {k : Fin d → ℤ} (hk : ∀ j : Fin d, |k j| ≤ (M : ℤ)) :
    multiFourierCoeff (fun x ↦ rectValleePoussin N f x - rectValleePoussin M f x) k = 0 := by
  have hsub : (fun x ↦ rectValleePoussin N f x - rectValleePoussin M f x) =
      rectValleePoussin N f - rectValleePoussin M f := rfl
  rw [hsub, multiFourierCoeff_sub (isMultiTrigPoly_rectValleePoussin N hf).integrable
    (isMultiTrigPoly_rectValleePoussin M hf).integrable k,
    multiFourierCoeff_rectValleePoussin N hf k, multiFourierCoeff_rectValleePoussin M hf k]
  have hprodM : (∏ j : Fin d, (valleePoussinWeight M (k j) : ℂ)) = 1 :=
    Finset.prod_eq_one fun j _ ↦ by
      rw [valleePoussinWeight_of_abs_le hM (by exact_mod_cast hk j), Complex.ofReal_one]
  have hprodN : (∏ j : Fin d, (valleePoussinWeight N (k j) : ℂ)) = 1 :=
    Finset.prod_eq_one fun j _ ↦ by
      rw [valleePoussinWeight_of_abs_le (hM.trans hMN)
        (by exact_mod_cast (hk j).trans (Nat.cast_le.mpr hMN)), Complex.ofReal_one]
  rw [hprodN, hprodM, sub_self]

/-- Vanishing of rectangular Fourier partial sums `S_n (𝒱_N f - 𝒱_M f)` whenever `1 ≤ M ≤ N` and
`n_j ≤ M` for every coordinate `j : Fin d`. -/
theorem rectPartialSum_rectValleePoussin_sub_eq_zero {d M N : ℕ} (hM : 1 ≤ M) (hMN : M ≤ N)
    {f : PeriodicTorus d → ℂ} (hf : Integrable f (periodicTorusHaar d))
    {n : Fin d → ℕ} (hn : ∀ j : Fin d, n j ≤ M) (x : PeriodicTorus d) :
    rectPartialSum n (fun y ↦ rectValleePoussin N f y - rectValleePoussin M f y) x = 0 := by
  rw [rectPartialSum_apply]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  rw [mem_rectFreqBox] at hk
  rw [multiFourierCoeff_rectValleePoussin_sub_eq_zero hM hMN hf
    (fun j ↦ (hk j).trans (Nat.cast_le.mpr (hn j))), zero_mul]

end Papers.arxiv_2606_12920
