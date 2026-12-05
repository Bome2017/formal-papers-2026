module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ting Zhou, "Spectrality of convolution and
   product measures: a block decomposition approach", arXiv:2610.33987,
   https://arxiv.org/abs/2610.33987. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2610_33987/README.md.
-/

public import Mathlib.Analysis.Analytic.Basic
public import Papers.arxiv_2610_33987.FourierSum

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.LocallyUniformLimit
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

/-!
# Complex Analytic Extension of Fourier Transforms and Parseval Sums

Formalizes the complex-variable continuation of the Fourier transform $\widehat{\mu}$ and the
Parseval sum $Q_{\mu,\Lambda}$ for a compactly supported Borel probability measure $\mu$ on
$\mathbb{R}^d$ and an orthogonal set $\Lambda \subset \mathbb{R}^d$, corresponding to
Lemma 2.2(iii) of Ting Zhou, *Spectrality of convolution and product measures: a block
decomposition approach* (`arXiv:2610.33987`), together with one-dimensional complex-line
identity-theorem helpers used in Subsection 2.2.

## Main declarations

* `Papers.arxiv_2610_33987.complexFourierMeasure`,
  `Papers.arxiv_2610_33987.complexFourierMeasure_def`,
  `Papers.arxiv_2610_33987.complexFourierMeasure_ofReal`,
  `Papers.arxiv_2610_33987.differentiable_complexFourierMeasure`: complex-variable extension of
  $\widehat{\mu}$ to $\mathbb{C}^d$ and its entirety when $\mu$ has compact support.
* `Papers.arxiv_2610_33987.complexSpectralSum`,
  `Papers.arxiv_2610_33987.complexSpectralSum_def`,
  `Papers.arxiv_2610_33987.complexSpectralSum_ofReal`,
  `Papers.arxiv_2610_33987.lem2_2_iii_entire`,
  `Papers.arxiv_2610_33987.lem2_2_iii_analytic`: complex-variable extension of $Q_{\mu,\Lambda}$
  to $\mathbb{C}^d$, entirety of the extension, and real-analyticity of $Q_{\mu,\Lambda}$ on
  $\mathbb{R}^d$ (Lemma 2.2(iii)).
* `Papers.arxiv_2610_33987.dense_setOf_fourierMeasure_add_ne_zero`,
  `Papers.arxiv_2610_33987.spectralSum_eq_one_of_eqOn_nhds`: density of non-zeros of shifted
  Fourier transforms and global constancy of $Q_{\mu,\Lambda} = 1$ from local constancy.

## Source correspondence

* Source: `Spectrality_of_convolution_and_product_measures_a_block_decomposition_approach.tex`
  * Lemma 2.2(iii): `complexFourierMeasure`,
    `differentiable_complexFourierMeasure`, `complexSpectralSum`, `lem2_2_iii_entire`,
    `lem2_2_iii_analytic`.
  * Subsection 2.2 (`\label{sect.2.2}`, Theorem `\label{thm2.4}` Steps 2 and 4):
    `dense_setOf_fourierMeasure_add_ne_zero`, `spectralSum_eq_one_of_eqOn_nhds`.

## Formalization Notes

None.
-/

public section
noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ENNReal InnerProductSpace RealInnerProductSpace ComplexConjugate

namespace Papers.arxiv_2610_33987

/-! ### Complex-variable Fourier transform and entire extension -/

section ComplexFourierMeasure

variable {d : ℕ}

/-- The complex-variable Fourier–Laplace transform
$\widehat{\mu}(z) = \int_{\mathbb{R}^d} e^{-2\pi i \sum_{j=1}^d z_j x_j}\,d\mu(x)$ for
$z \in \mathbb{C}^d$. -/
@[expose] def complexFourierMeasure (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (z : Fin d → ℂ) : ℂ :=
  ∫ x, Complex.exp (-(2 * Real.pi * Complex.I) * ∑ j : Fin d, z j * (x j : ℂ)) ∂μ

lemma complexFourierMeasure_def (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (z : Fin d → ℂ) :
    complexFourierMeasure μ z =
      ∫ x, Complex.exp (-(2 * Real.pi * Complex.I) * ∑ j : Fin d, z j * (x j : ℂ)) ∂μ :=
  rfl

/-- On real frequency vectors $\xi \in \mathbb{R}^d$, `complexFourierMeasure` agrees with
`fourierMeasure`. -/
@[simp] lemma complexFourierMeasure_ofReal (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (ξ : EuclideanSpace ℝ (Fin d)) :
    complexFourierMeasure μ (fun j ↦ (ξ j : ℂ)) = fourierMeasure μ ξ := by
  rw [complexFourierMeasure_def, fourierMeasure_def]
  congr 1 with x
  rw [expChar_def, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Complex.ofReal_sum]
  congr 2
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [mul_comm]

private lemma analyticAt_complexFourier_integrand (p w : Fin d → ℂ) :
    AnalyticAt ℂ
      (fun zw : (Fin d → ℂ) × (Fin d → ℂ) ↦
        Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I) * ∑ j : Fin d, zw.1 j * zw.2 j))
      (p, w) := by
  have hsum : AnalyticAt ℂ
      (fun zw : (Fin d → ℂ) × (Fin d → ℂ) ↦ ∑ j : Fin d, zw.1 j * zw.2 j) (p, w) :=
    Finset.analyticAt_fun_sum Finset.univ fun j _ ↦
      (((ContinuousLinearMap.proj j).comp
          (ContinuousLinearMap.fst ℂ (Fin d → ℂ) (Fin d → ℂ))).analyticAt _).mul
        (((ContinuousLinearMap.proj j).comp
          (ContinuousLinearMap.snd ℂ (Fin d → ℂ) (Fin d → ℂ))).analyticAt _)
  exact (analyticAt_const.mul hsum).cexp

private lemma analyticAt_complexFourierMeasure (μ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure μ] (hsupp : IsCompact μ.support) (z₀ : Fin d → ℂ) :
    AnalyticAt ℂ (complexFourierMeasure μ) z₀ := by
  let φ : μ.support → (Fin d → ℂ) := fun a j ↦ (a.1 j : ℂ)
  have hφ : Continuous φ := continuous_pi fun j ↦ Complex.continuous_ofReal.comp
    ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j).comp continuous_subtype_val)
  have : CompactSpace μ.support := isCompact_iff_compactSpace.mp hsupp
  have hsupp_meas : MeasurableSet μ.support := hsupp.isClosed.measurableSet
  let μs : Measure μ.support := μ.comap Subtype.val
  have hμs_fin : IsFiniteMeasure μs := ⟨by
    rw [Measure.comap_apply Subtype.val Subtype.val_injective
      (fun s hs ↦ (MeasurableEmbedding.subtype_coe hsupp_meas).measurableSet_image.mpr hs)
      _ MeasurableSet.univ]
    exact (measure_mono (Set.subset_univ _)).trans_lt (measure_lt_top μ Set.univ)⟩
  let f : (Fin d → ℂ) × (Fin d → ℂ) → ℂ := fun zw ↦
    Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I) * ∑ j : Fin d, zw.1 j * zw.2 j)
  have han : AnalyticAt ℂ
      (fun q : Fin d → ℂ ↦ ∫ a : μ.support, (1 : ℂ) • f (q, φ a) ∂μs) z₀ :=
    TauCeti.analyticAt_integral_smul (isCompact_range hφ) hφ (fun a ↦ Set.mem_range_self a)
      (fun y _ ↦ analyticAt_complexFourier_integrand z₀ y) (integrable_const (1 : ℂ))
  refine han.congr (Filter.Eventually.of_forall fun z ↦ ?_)
  simp only [one_smul, f, φ, μs]
  have hsub : (∫ a : μ.support,
      Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I) * ∑ j : Fin d, z j * (a.1 j : ℂ))
        ∂(μ.comap Subtype.val)) =
      ∫ x in μ.support,
        Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I) * ∑ j : Fin d, z j * (x j : ℂ)) ∂μ :=
    ((MeasurableEmbedding.subtype_coe hsupp_meas).integral_map
      (fun x : EuclideanSpace ℝ (Fin d) ↦
        Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I) * ∑ j : Fin d, z j * (x j : ℂ)))).symm.trans
      (by rw [map_comap_subtype_coe hsupp_meas])
  have hset : (∫ x in Set.univ,
      Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I) * ∑ j : Fin d, z j * (x j : ℂ)) ∂μ) =
      ∫ x in μ.support,
        Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I) * ∑ j : Fin d, z j * (x j : ℂ)) ∂μ :=
    MeasureTheory.setIntegral_congr_set (MeasureTheory.ae_eq_set.mpr
      ⟨by rw [← Set.compl_eq_univ_sdiff]; exact Measure.measure_compl_support (μ := μ), by simp⟩)
  exact hsub.trans (hset.symm.trans MeasureTheory.setIntegral_univ)

/-- If $\mu$ is a compactly supported Borel probability measure on $\mathbb{R}^d$, then
`complexFourierMeasure μ` is an entire function on $\mathbb{C}^d$. -/
theorem differentiable_complexFourierMeasure (μ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure μ] (hsupp : IsCompact μ.support) :
    Differentiable ℂ (complexFourierMeasure μ) :=
  fun z ↦ (analyticAt_complexFourierMeasure μ hsupp z).differentiableAt

end ComplexFourierMeasure

/-! ### Complex-variable Parseval sum and entire extension (Lemma 2.2(iii)) -/

section ComplexSpectralSum

variable {d : ℕ}

/-- The complex-variable extension of the Parseval sum $Q_{\mu,\Lambda}$ to $\mathbb{C}^d$:
$Q_{\mu,\Lambda}(z) = \sum_{\lambda \in \Lambda}
\widehat{\mu}(z + \lambda)\overline{\widehat{\mu}(\overline{z} + \lambda)}$. -/
@[expose] def complexSpectralSum (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (Λ : Set (EuclideanSpace ℝ (Fin d))) (z : Fin d → ℂ) : ℂ :=
  ∑' l : Λ, complexFourierMeasure μ (z + fun j ↦ (l.1 j : ℂ)) *
    star (complexFourierMeasure μ (star (z + fun j ↦ (l.1 j : ℂ))))

lemma complexSpectralSum_def (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (Λ : Set (EuclideanSpace ℝ (Fin d))) (z : Fin d → ℂ) :
    complexSpectralSum μ Λ z =
      ∑' l : Λ, complexFourierMeasure μ (z + fun j ↦ (l.1 j : ℂ)) *
        star (complexFourierMeasure μ (star (z + fun j ↦ (l.1 j : ℂ)))) :=
  rfl

/-- On real frequency vectors $\xi \in \mathbb{R}^d$, `complexSpectralSum` restricts to
`spectralSum`. -/
@[simp] lemma complexSpectralSum_ofReal (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (Λ : Set (EuclideanSpace ℝ (Fin d))) (ξ : EuclideanSpace ℝ (Fin d)) :
    complexSpectralSum μ Λ (fun j ↦ (ξ j : ℂ)) = (spectralSum μ Λ ξ : ℂ) := by
  rw [complexSpectralSum_def, spectralSum_def, Complex.ofReal_tsum]
  refine tsum_congr fun l ↦ ?_
  have hadd : (fun j : Fin d ↦ (ξ j : ℂ)) + (fun j : Fin d ↦ (l.1 j : ℂ)) =
      fun j ↦ ((ξ + l.1) j : ℂ) := by ext j; simp
  have hstar : star (fun j : Fin d ↦ ((ξ + l.1) j : ℂ)) = fun j ↦ ((ξ + l.1) j : ℂ) := by
    ext j; simp
  rw [hadd, hstar, complexFourierMeasure_ofReal, Complex.star_def, Complex.mul_conj,
    Complex.normSq_eq_norm_sq]

private lemma differentiable_complexSpectralSum_term
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (hsupp : IsCompact μ.support) (l : EuclideanSpace ℝ (Fin d)) :
    Differentiable ℂ (fun z : Fin d → ℂ ↦
      complexFourierMeasure μ (z + fun j ↦ (l j : ℂ)) *
        star (complexFourierMeasure μ (star (z + fun j ↦ (l j : ℂ))))) := by
  have hφ := differentiable_complexFourierMeasure μ hsupp
  let T : (Fin d → ℂ) → (Fin d → ℂ) := fun z ↦ z + fun j ↦ (l j : ℂ)
  have hT : Differentiable ℂ T := differentiable_id.add (differentiable_const _)
  have hstar_diff : Differentiable ℂ (star ∘ complexFourierMeasure μ ∘ star) := fun z ↦ by
    simpa [star_star] using
      (analyticAt_complexFourierMeasure μ hsupp (star z)).star_star.differentiableAt
  exact (hφ.comp hT).mul (hstar_diff.comp hT)

private lemma complexFourierMeasure_add_real_eq_inner
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    {B : ℝ} (hsuppB : ∀ t ∈ μ.support, ‖t‖ ≤ B) (w : Fin d → ℂ) :
    let x : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun j ↦ (w j).re)
    let y : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun j ↦ (w j).im)
    ∃ Φ : Lp ℂ 2 μ,
      ‖Φ‖ ^ 2 ≤ Real.exp (4 * Real.pi * ‖y‖ * B) ∧
      ∀ l : EuclideanSpace ℝ (Fin d),
        complexFourierMeasure μ (w + fun j ↦ (l j : ℂ)) =
          ⟪expCharLp μ (-(x + l)), Φ⟫_ℂ := by
  intro x y
  let M : ℝ := Real.exp (2 * Real.pi * ‖y‖ * B)
  let ψ : EuclideanSpace ℝ (Fin d) → ℂ := fun t ↦ (Real.exp (2 * Real.pi * ⟪y, t⟫_ℝ) : ℂ)
  have hψ_cont : Continuous ψ := Complex.continuous_ofReal.comp
    (Real.continuous_exp.comp (continuous_const.mul (continuous_const.inner continuous_id)))
  have hsupp_ae : ∀ᵐ t ∂μ, t ∈ μ.support := by rw [ae_iff]; exact Measure.measure_compl_support
  have hψ_bound : ∀ᵐ t ∂μ, ‖ψ t‖ ≤ M := by
    filter_upwards [hsupp_ae] with t ht
    simp only [ψ, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    refine Real.exp_le_exp.mpr ?_
    have hinner : ⟪y, t⟫_ℝ ≤ ‖y‖ * B := (real_inner_le_norm y t).trans
      (mul_le_mul_of_nonneg_left (hsuppB t ht) (norm_nonneg y))
    have hpi : 0 ≤ 2 * Real.pi := by positivity
    nlinarith
  have hψ_mem : MemLp ψ 2 μ := MemLp.of_bound hψ_cont.aestronglyMeasurable M hψ_bound
  let Φ : Lp ℂ 2 μ := hψ_mem.toLp ψ
  have hΦ_norm : ‖Φ‖ ^ 2 ≤ Real.exp (4 * Real.pi * ‖y‖ * B) := by
    have hnorm_sq : ‖Φ‖ ^ 2 = ∫ t, ‖ψ t‖ ^ 2 ∂μ := by
      rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def]
      have hre_int := Complex.reCLM.integral_comp_comm (L2.integrable_inner Φ Φ)
      simp only [Complex.reCLM_apply] at hre_int
      change (∫ a, ⟪(Φ : EuclideanSpace ℝ (Fin d) → ℂ) a,
        (Φ : EuclideanSpace ℝ (Fin d) → ℂ) a⟫_ℂ ∂μ).re = ∫ t, ‖ψ t‖ ^ 2 ∂μ
      rw [← hre_int]
      refine integral_congr_ae ?_
      filter_upwards [MemLp.coeFn_toLp hψ_mem] with t ht
      rw [ht, RCLike.inner_apply, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    rw [hnorm_sq]
    refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
      (integrable_const _)
      (hψ_bound.mono fun t ht ↦ pow_le_pow_left₀ (norm_nonneg _) ht 2)).trans ?_
    simp only [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul, M]
    rw [← Real.exp_nat_mul]
    exact Real.exp_le_exp.mpr (by ring_nf; rfl)
  refine ⟨Φ, hΦ_norm, fun l ↦ ?_⟩
  rw [complexFourierMeasure_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [expCharLp_ae_eq μ (-(x + l)), MemLp.coeFn_toLp hψ_mem] with t h1 h2
  rw [h1, h2, RCLike.inner_apply, ← Complex.star_def, star_expChar, neg_neg, mul_comm]
  dsimp only [ψ]
  rw [expChar_def, Complex.ofReal_exp, mul_comm, ← Complex.exp_add]
  congr 1
  have hsum_w : ∑ j : Fin d, (w + fun j ↦ (l j : ℂ)) j * (t j : ℂ) =
      (⟪x + l, t⟫_ℝ : ℂ) + Complex.I * (⟪y, t⟫_ℝ : ℂ) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct, dotProduct, Complex.ofReal_sum, Complex.ofReal_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hwj : w j = (x j : ℂ) + Complex.I * (y j : ℂ) := by
      calc w j = ((w j).re : ℂ) + ((w j).im : ℂ) * Complex.I := (Complex.re_add_im (w j)).symm
        _ = (x j : ℂ) + Complex.I * (y j : ℂ) := by dsimp [x, y]; ring
    simp only [Pi.add_apply, WithLp.ofLp_add, Complex.ofReal_add, Complex.ofReal_mul,
      star_trivial, hwj]
    ring
  rw [hsum_w]
  calc -(2 * (Real.pi : ℂ) * Complex.I) * ((⟪x + l, t⟫_ℝ : ℂ) + Complex.I * (⟪y, t⟫_ℝ : ℂ))
      = -(2 * (Real.pi : ℂ) * Complex.I) * (⟪x + l, t⟫_ℝ : ℂ) -
          2 * (Real.pi : ℂ) * (⟪y, t⟫_ℝ : ℂ) * (Complex.I * Complex.I) := by ring
    _ = ((2 * Real.pi * ⟪y, t⟫_ℝ : ℝ) : ℂ) +
          -(2 * (Real.pi : ℂ) * Complex.I) * (⟪x + l, t⟫_ℝ : ℂ) := by
        rw [Complex.I_mul_I]; push_cast; ring

private lemma orthonormal_expCharLp_neg_add {μ : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure μ] {Λ : Set (EuclideanSpace ℝ (Fin d))}
    (horth : IsOrthogonalSet μ Λ) (x : EuclideanSpace ℝ (Fin d)) :
    Orthonormal ℂ (fun l : Λ ↦ expCharLp μ (-(x + l.1))) := by
  rw [orthonormal_iff_ite]
  intro l₁ l₂
  split_ifs with h
  · subst h; rw [inner_self_eq_norm_sq_to_K, norm_expCharLp]; simp
  · rw [inner_expCharLp, show -(x + l₂.1) - -(x + l₁.1) = l₁.1 - l₂.1 by abel]
    have h0 := horth.orthonormal.inner_eq_zero (Ne.symm h)
    rwa [inner_expCharLp] at h0

private lemma tsum_norm_complexFourierMeasure_add_sq_le
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    {Λ : Set (EuclideanSpace ℝ (Fin d))} (horth : IsOrthogonalSet μ Λ)
    {B : ℝ} (hsuppB : ∀ t ∈ μ.support, ‖t‖ ≤ B) (w : Fin d → ℂ) :
    let y : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun j ↦ (w j).im)
    Summable (fun l : Λ ↦ ‖complexFourierMeasure μ (w + fun j ↦ (l.1 j : ℂ))‖ ^ 2) ∧
      (∑' l : Λ, ‖complexFourierMeasure μ (w + fun j ↦ (l.1 j : ℂ))‖ ^ 2) ≤
        Real.exp (4 * Real.pi * ‖y‖ * B) := by
  intro y
  let x : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun j ↦ (w j).re)
  obtain ⟨Φ, hΦ_norm, hΦ_eq⟩ := complexFourierMeasure_add_real_eq_inner μ hsuppB w
  have horth_x := orthonormal_expCharLp_neg_add horth x
  refine ⟨by simpa only [hΦ_eq] using horth_x.inner_products_summable (x := Φ), ?_⟩
  have hinner_le : (∑' l : Λ, ‖complexFourierMeasure μ (w + fun j ↦ (l.1 j : ℂ))‖ ^ 2) ≤
      ‖Φ‖ ^ 2 := by simpa only [hΦ_eq] using horth_x.tsum_inner_products_le (x := Φ)
  exact hinner_le.trans hΦ_norm

private lemma tsum_norm_complexSpectralSum_term_le
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    {Λ : Set (EuclideanSpace ℝ (Fin d))} (horth : IsOrthogonalSet μ Λ)
    {B : ℝ} (hsuppB : ∀ t ∈ μ.support, ‖t‖ ≤ B) (w : Fin d → ℂ) :
    let y : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun j ↦ (w j).im)
    Summable (fun l : Λ ↦ ‖complexFourierMeasure μ (w + fun j ↦ (l.1 j : ℂ)) *
        star (complexFourierMeasure μ (star (w + fun j ↦ (l.1 j : ℂ))))‖) ∧
      (∑' l : Λ, ‖complexFourierMeasure μ (w + fun j ↦ (l.1 j : ℂ)) *
        star (complexFourierMeasure μ (star (w + fun j ↦ (l.1 j : ℂ))))‖) ≤
        Real.exp (4 * Real.pi * ‖y‖ * B) := by
  intro y
  obtain ⟨h1_summ, h1_le⟩ := tsum_norm_complexFourierMeasure_add_sq_le μ horth hsuppB w
  obtain ⟨h2_summ', h2_le'⟩ := tsum_norm_complexFourierMeasure_add_sq_le μ horth hsuppB (star w)
  have hstar_y : ‖WithLp.toLp 2 (fun j : Fin d ↦ ((star w) j).im)‖ = ‖y‖ := by
    have heq : WithLp.toLp 2 (fun j : Fin d ↦ ((star w) j).im) = -y := by ext j; simp [y]
    rw [heq, norm_neg]
  have hstar_add : ∀ l : Λ,
      star (w + (fun j : Fin d ↦ (l.1 j : ℂ))) = (star w) + (fun j : Fin d ↦ (l.1 j : ℂ)) := by
    intro l; ext j; simp
  have h2_summ : Summable (fun l : Λ ↦
      ‖star (complexFourierMeasure μ (star (w + fun j ↦ (l.1 j : ℂ))))‖ ^ 2) := by
    simpa only [norm_star, hstar_add] using h2_summ'
  have h2_le : (∑' l : Λ,
      ‖star (complexFourierMeasure μ (star (w + fun j ↦ (l.1 j : ℂ))))‖ ^ 2) ≤
      Real.exp (4 * Real.pi * ‖y‖ * B) := by
    simpa only [norm_star, hstar_add, hstar_y] using h2_le'
  have hamgm : ∀ l : Λ,
      ‖complexFourierMeasure μ (w + fun j ↦ (l.1 j : ℂ)) *
        star (complexFourierMeasure μ (star (w + fun j ↦ (l.1 j : ℂ))))‖ ≤
      (‖complexFourierMeasure μ (w + fun j ↦ (l.1 j : ℂ))‖ ^ 2 +
        ‖star (complexFourierMeasure μ (star (w + fun j ↦ (l.1 j : ℂ))))‖ ^ 2) / 2 := fun l ↦ by
    rw [norm_mul]
    nlinarith [sq_nonneg (‖complexFourierMeasure μ (w + fun j ↦ (l.1 j : ℂ))‖ -
      ‖star (complexFourierMeasure μ (star (w + fun j ↦ (l.1 j : ℂ))))‖)]
  have hhalf_summ := (h1_summ.add h2_summ).div_const 2
  have hsumm := hhalf_summ.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hamgm
  refine ⟨hsumm, (hsumm.tsum_le_tsum hamgm hhalf_summ).trans ?_⟩
  rw [tsum_div_const, h1_summ.tsum_add h2_summ]
  linarith

private lemma exists_summable_bound_on_unitPolydisc
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    {Λ : Set (EuclideanSpace ℝ (Fin d))} (horth : IsOrthogonalSet μ Λ)
    (hsupp : IsCompact μ.support) (z₀ : Fin d → ℂ) :
    ∃ M : Λ → ℝ, Summable M ∧
      ∀ (l : Λ) (z : Fin d → ℂ),
        z ∈ Set.univ.pi (fun j : Fin d ↦ Metric.ball (z₀ j) 1) →
        ‖complexFourierMeasure μ (z + fun j ↦ (l.1 j : ℂ)) *
          star (complexFourierMeasure μ (star (z + fun j ↦ (l.1 j : ℂ))))‖ ≤ M l := by
  obtain ⟨B₀, hB₀⟩ := hsupp.exists_bound_of_continuousOn continuous_id.continuousOn
  let B : ℝ := max B₀ 0
  have hsuppB : ∀ t ∈ μ.support, ‖t‖ ≤ B := fun t ht ↦ (hB₀ t ht).trans (le_max_left _ _)
  let f : Λ → (Fin d → ℂ) → ℂ := fun l z ↦
    complexFourierMeasure μ (z + fun j ↦ (l.1 j : ℂ)) *
      star (complexFourierMeasure μ (star (z + fun j ↦ (l.1 j : ℂ))))
  have hf_diff : ∀ l : Λ, Differentiable ℂ (f l) := fun l ↦
    differentiable_complexSpectralSum_term μ hsupp l.1
  let R : Fin d → ℝ := fun _ ↦ 2
  let box : Set (Fin d → ℝ) := Set.Icc (0 : Fin d → ℝ) (fun _ ↦ 2 * Real.pi)
  let M : Λ → ℝ := fun l ↦ (Real.pi)⁻¹ ^ d * ∫ θ in box, ‖f l (torusMap z₀ R θ)‖
  refine ⟨M, ?_, ?_⟩
  · let Y_max : ℝ := ‖WithLp.toLp (2 : ℝ≥0∞) (fun j : Fin d ↦ ‖z₀ j‖ + 2)‖
    let C_bound : ℝ := Real.exp (4 * Real.pi * Y_max * B)
    refine summable_of_sum_le (c := C_bound * 2 ^ d)
      (fun l ↦ mul_nonneg (pow_nonneg (inv_nonneg.mpr Real.pi_pos.le) d)
        (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ norm_nonneg _)) (fun F ↦ ?_)
    have hint_l : ∀ l ∈ F, IntegrableOn (fun θ ↦ ‖f l (torusMap z₀ R θ)‖) box := fun l _ ↦
      Continuous.integrableOn_Icc ((hf_diff l).continuous.comp
        (TauCeti.continuous_torusMap z₀ R)).norm
    have hsum_int : (∑ l ∈ F, M l) =
        (Real.pi)⁻¹ ^ d * ∫ θ in box, ∑ l ∈ F, ‖f l (torusMap z₀ R θ)‖ := by
      simp only [M, ← Finset.mul_sum]; congr 1
      exact (MeasureTheory.integral_finsetSum F hint_l).symm
    rw [hsum_int]
    have hpt_le : ∀ θ, ∑ l ∈ F, ‖f l (torusMap z₀ R θ)‖ ≤ C_bound := fun θ ↦ by
      obtain ⟨hsumm_θ, htsum_θ⟩ :=
        tsum_norm_complexSpectralSum_term_le μ horth hsuppB (torusMap z₀ R θ)
      refine (hsumm_θ.sum_le_tsum F (fun _ _ ↦ norm_nonneg _)).trans
        (htsum_θ.trans (Real.exp_le_exp.mpr ?_))
      have hy_sq :
          ‖WithLp.toLp (2 : ℝ≥0∞) (fun j : Fin d ↦ (torusMap z₀ R θ j).im)‖ ^ 2 ≤ Y_max ^ 2 := by
        simp only [Y_max, PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have h1 : |(torusMap z₀ R θ j).im| ≤ ‖torusMap z₀ R θ j‖ := Complex.abs_im_le_norm _
        have h2 : ‖torusMap z₀ R θ j‖ ≤ ‖z₀ j‖ + 2 := by
          have hdist : ‖torusMap z₀ R θ j - z₀ j‖ = 2 :=
            TauCeti.norm_torusMap_apply_sub_center θ j zero_le_two
          have hins := norm_le_insert' (torusMap z₀ R θ j) (z₀ j)
          linarith
        rw [abs_of_nonneg (by positivity : 0 ≤ ‖z₀ j‖ + 2)]
        exact pow_le_pow_left₀ (abs_nonneg _) (h1.trans h2) 2
      have hy_le : ‖WithLp.toLp (2 : ℝ≥0∞) (fun j : Fin d ↦ (torusMap z₀ R θ j).im)‖ ≤ Y_max := by
        nlinarith [norm_nonneg (WithLp.toLp (2 : ℝ≥0∞) (fun j : Fin d ↦ (torusMap z₀ R θ j).im)),
          norm_nonneg (WithLp.toLp (2 : ℝ≥0∞) (fun j : Fin d ↦ ‖z₀ j‖ + 2))]
      have hpiB : 0 ≤ 4 * Real.pi * B := by positivity
      nlinarith
    have hint_const_le : (∫ θ in box, ∑ l ∈ F, ‖f l (torusMap z₀ R θ)‖) ≤ ∫ _ in box, C_bound :=
      integral_mono_of_nonneg
        (Filter.Eventually.of_forall fun _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
        (integrableOn_const (hs := measure_Icc_lt_top.ne)) (Filter.Eventually.of_forall hpt_le)
    have hbox_vol : (volume.real box) ≤ (2 * Real.pi) ^ d := by
      simp [box, Measure.real, Real.volume_Icc_pi, ENNReal.toReal_ofReal Real.pi_pos.le]
    have hconst_val : (∫ _ in box, C_bound) ≤ C_bound * (2 * Real.pi) ^ d := by
      rw [setIntegral_const, smul_eq_mul, mul_comm]
      exact mul_le_mul_of_nonneg_left hbox_vol (Real.exp_pos _).le
    refine (mul_le_mul_of_nonneg_left (hint_const_le.trans hconst_val)
      (by positivity)).trans_eq ?_
    rw [mul_pow]
    calc (Real.pi)⁻¹ ^ d * (C_bound * (2 ^ d * Real.pi ^ d))
        = (C_bound * 2 ^ d) * ((Real.pi)⁻¹ * Real.pi) ^ d := by rw [mul_pow]; ring
      _ = C_bound * 2 ^ d := by rw [inv_mul_cancel₀ Real.pi_ne_zero, one_pow, mul_one]
  · intro l z hz
    have hzR : z ∈ Set.univ.pi fun j ↦ Metric.ball (z₀ j) (R j) := fun j _ ↦
      Metric.ball_subset_ball one_le_two (hz j trivial)
    have hcauchy : (∯ w in T(z₀, R), (∏ j, (w j - z j))⁻¹ • f l w) =
        (2 * (Real.pi : ℂ) * Complex.I) ^ d • f l z :=
      (hf_diff l).differentiableOn.torusIntegral_prod_sub_inv_smul hzR
    have hnorm_lhs : ‖∯ w in T(z₀, R), (∏ j, (w j - z j))⁻¹ • f l w‖ =
        (2 * Real.pi) ^ d * ‖f l z‖ := by
      rw [hcauchy, norm_smul, norm_pow, norm_mul, norm_mul, Complex.norm_ofNat,
        Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
    have htorus_le : ‖∯ w in T(z₀, R), (∏ j, (w j - z j))⁻¹ • f l w‖ ≤
        2 ^ d * ∫ θ in box, ‖f l (torusMap z₀ R θ)‖ := by
      rw [torusIntegral]
      refine (norm_integral_le_integral_norm _).trans ?_
      rw [← integral_const_mul]
      refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
        ((Continuous.integrableOn_Icc ((hf_diff l).continuous.comp
          (TauCeti.continuous_torusMap z₀ R)).norm).const_mul _)
        (Filter.Eventually.of_forall fun θ ↦ ?_)
      dsimp only
      rw [norm_smul, norm_smul, norm_prod, norm_inv, norm_prod]
      have hcoeff :
          (∏ j : Fin d, ‖(R j : ℂ) * Complex.exp (θ j * Complex.I) * Complex.I‖) = 2 ^ d := by
        simp [R, Complex.norm_exp_ofReal_mul_I]
      have hdenom : 1 ≤ ∏ j : Fin d, ‖torusMap z₀ R θ j - z j‖ := by
        refine Finset.one_le_prod₀ fun j _ ↦ ?_
        have h1 : ‖torusMap z₀ R θ j - z₀ j‖ = 2 :=
          TauCeti.norm_torusMap_apply_sub_center θ j zero_le_two
        have h2 : ‖z j - z₀ j‖ < 1 := by simpa [dist_eq_norm] using hz j trivial
        have hadd := norm_add_le (torusMap z₀ R θ j - z j) (z j - z₀ j)
        rw [sub_add_sub_cancel] at hadd
        linarith
      rw [hcoeff]
      have hinv_le : (∏ j : Fin d, ‖torusMap z₀ R θ j - z j‖)⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ hdenom
      exact (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hinv_le (norm_nonneg _)) (by positivity)).trans_eq (by ring)
    rw [hnorm_lhs] at htorus_le
    refine (mul_le_mul_of_nonneg_left htorus_le
      (by positivity : 0 ≤ ((2 * Real.pi) ^ d)⁻¹)).trans_eq' ?_ |>.trans_eq ?_
    · rw [inv_mul_cancel_left₀ (by positivity)]
    · simp only [M, mul_pow, mul_inv]
      calc (2 ^ d)⁻¹ * (Real.pi ^ d)⁻¹ * (2 ^ d * ∫ θ in box, ‖f l (torusMap z₀ R θ)‖)
          = ((2 ^ d)⁻¹ * 2 ^ d) * ((Real.pi ^ d)⁻¹ * ∫ θ in box, ‖f l (torusMap z₀ R θ)‖) := by
              ring
        _ = (Real.pi ^ d)⁻¹ * ∫ θ in box, ‖f l (torusMap z₀ R θ)‖ := by
              rw [inv_mul_cancel₀ (pow_ne_zero d two_ne_zero), one_mul]
        _ = Real.pi⁻¹ ^ d * ∫ θ in box, ‖f l (torusMap z₀ R θ)‖ := by rw [inv_pow]

private lemma differentiableAt_of_tendstoUniformlyOn_pi_ball
    {ι : Type*} (f : ι → (Fin d → ℂ) → ℂ) (g : (Fin d → ℂ) → ℂ)
    (hf : ∀ i, Differentiable ℂ (f i)) (z₀ : Fin d → ℂ)
    (hunif : TendstoUniformlyOn (fun F : Finset ι ↦ fun z ↦ ∑ i ∈ F, f i z) g atTop
      (Set.univ.pi fun j : Fin d ↦ Metric.ball (z₀ j) 1)) :
    DifferentiableAt ℂ g z₀ := by
  let U : Set (Fin d → ℂ) := Set.univ.pi (fun j : Fin d ↦ Metric.ball (z₀ j) 1)
  have hU_open : IsOpen U := isOpen_set_pi Set.finite_univ fun _ _ ↦ Metric.isOpen_ball
  have hz₀U : z₀ ∈ U := fun j _ ↦ Metric.mem_ball_self zero_lt_one
  have hcont : ContinuousOn g U :=
    hunif.continuousOn (Filter.Eventually.of_forall fun F ↦
      (Differentiable.continuous (Differentiable.fun_sum fun i _ ↦ hf i)).continuousOn).frequently
  have hsep : ∀ z ∈ U, ∀ j : Fin d,
      DifferentiableAt ℂ (fun x : ℂ ↦ g (Function.update z j x)) (z j) := by
    intro z hz j
    let slice : ℂ → (Fin d → ℂ) := Function.update z j
    have hslice_diff : Differentiable ℂ slice := differentiable_pi.mpr fun k ↦ by
      by_cases hkj : k = j <;> simp [slice, hkj]
    have hslice_maps : Set.MapsTo slice (Metric.ball (z₀ j) 1) U := fun x hx k _ ↦ by
      by_cases hkj : k = j
      · subst hkj; simp [slice, hx]
      · simp [slice, hkj, hz k trivial]
    have hunif_slice : TendstoUniformlyOn
        (fun F : Finset ι ↦ fun x : ℂ ↦ ∑ i ∈ F, f i (slice x))
        (fun x : ℂ ↦ g (slice x)) atTop (Metric.ball (z₀ j) 1) :=
      (hunif.comp (g := slice)).mono hslice_maps
    have hdiff_slice : DifferentiableOn ℂ (fun x : ℂ ↦ g (slice x))
        (Metric.ball (z₀ j) 1) :=
      hunif_slice.tendstoLocallyUniformlyOn.differentiableOn
        (Filter.Eventually.of_forall fun F ↦
          (DifferentiableOn.fun_sum fun i _ ↦ ((hf i).comp hslice_diff).differentiableOn))
        Metric.isOpen_ball
    exact hdiff_slice.differentiableAt (Metric.isOpen_ball.mem_nhds (hz j trivial))
  exact (hcont.analyticAt_of_differentiableAt_update (hU_open.mem_nhds hz₀U) hsep).differentiableAt

/-- **Lemma 2.2(iii), entire extension**: If $\Lambda$ is orthogonal for a
compactly supported Borel probability measure $\mu$ on $\mathbb{R}^d$, then $Q_{\mu,\Lambda}$
extends to an entire function `complexSpectralSum μ Λ` on $\mathbb{C}^d$. -/
theorem lem2_2_iii_entire (μ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure μ] {Λ : Set (EuclideanSpace ℝ (Fin d))}
    (horth : IsOrthogonalSet μ Λ) (hsupp : IsCompact μ.support) :
    Differentiable ℂ (complexSpectralSum μ Λ) := by
  intro z₀
  obtain ⟨M, hM_summ, hf_bound⟩ := exists_summable_bound_on_unitPolydisc μ horth hsupp z₀
  exact differentiableAt_of_tendstoUniformlyOn_pi_ball
    (fun (l : Λ) (z : Fin d → ℂ) ↦
      complexFourierMeasure μ (z + fun j ↦ (l.1 j : ℂ)) *
        star (complexFourierMeasure μ (star (z + fun j ↦ (l.1 j : ℂ)))))
    (complexSpectralSum μ Λ)
    (fun l ↦ differentiable_complexSpectralSum_term μ hsupp l.1)
    z₀
    (tendstoUniformlyOn_tsum hM_summ hf_bound)

/-- **Lemma 2.2(iii), real analyticity**: If $\Lambda$ is orthogonal for a
compactly supported Borel probability measure $\mu$ on $\mathbb{R}^d$, then $Q_{\mu,\Lambda}$ is
real-analytic on $\mathbb{R}^d$. -/
theorem lem2_2_iii_analytic (μ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure μ] {Λ : Set (EuclideanSpace ℝ (Fin d))}
    (horth : IsOrthogonalSet μ Λ) (hsupp : IsCompact μ.support) :
    AnalyticOnNhd ℝ (spectralSum μ Λ) Set.univ := by
  have hanC : AnalyticOnNhd ℂ (complexSpectralSum μ Λ) Set.univ :=
    (lem2_2_iii_entire μ horth hsupp).differentiableOn.analyticOnNhd_of_finiteDimensional
      isOpen_univ
  let ι : EuclideanSpace ℝ (Fin d) →L[ℝ] (Fin d → ℂ) :=
    { toFun := fun ξ j ↦ (ξ j : ℂ)
      map_add' := fun ξ η ↦ by ext j; simp
      map_smul' := fun c ξ ↦ by ext j; simp
      cont := continuous_pi fun j ↦ Complex.continuous_ofReal.comp
        (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j) }
  intro ξ _
  have h1 : AnalyticAt ℝ (complexSpectralSum μ Λ) (ι ξ) := (hanC (ι ξ) trivial).restrictScalars
  have h2 : AnalyticAt ℝ (fun η ↦ complexSpectralSum μ Λ (ι η)) ξ := h1.comp (ι.analyticAt ξ)
  refine ((Complex.reCLM.analyticAt _).comp h2).congr (Filter.Eventually.of_forall fun η ↦ ?_)
  simp [ι]

end ComplexSpectralSum

/-! ### One-dimensional complex-line identity theorem helpers -/

section IdentityHelpers

variable {d : ℕ}

private lemma entire_eq_zero_of_eq_zero_on_real_ball {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    (z₀ : ℂ) {δ : ℝ} (hδ : 0 < δ)
    (hball : ∀ t ∈ Metric.ball (0 : ℝ) δ, g (z₀ + (t : ℂ)) = 0) :
    ∀ w : ℂ, g w = 0 := by
  have hg_an : AnalyticOnNhd ℂ g Set.univ :=
    hg.differentiableOn.analyticOnNhd_of_finiteDimensional isOpen_univ
  have hfreq : ∃ᶠ w in 𝓝[≠] z₀, g w = 0 := by
    rw [Filter.frequently_iff]
    intro U hU
    rw [nhdsWithin, mem_inf_principal] at hU
    obtain ⟨r, hr, hrU⟩ := Metric.nhds_basis_ball.mem_iff.mp hU
    let m : ℝ := min (δ / 2) (r / 2)
    have hm_pos : 0 < m := lt_min (half_pos hδ) (half_pos hr)
    have hmem_ball : z₀ + (m : ℂ) ∈ Metric.ball z₀ r := by
      rw [Metric.mem_ball, dist_self_add_left, Complex.norm_real, Real.norm_of_nonneg hm_pos.le]
      exact (min_le_right _ _).trans_lt (half_lt_self hr)
    refine ⟨z₀ + (m : ℂ), hrU hmem_ball (by simp [hm_pos.ne']), hball m ?_⟩
    rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg hm_pos.le]
    exact (min_le_left _ _).trans_lt (half_lt_self hδ)
  exact fun w ↦ hg_an.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ trivial
    hfreq (x := w) trivial

/-- For a compactly supported Borel probability measure $\mu$ on $\mathbb{R}^d$ and any
$l_0 \in \mathbb{R}^d$, the set $\{\xi \in \mathbb{R}^d : \widehat{\mu}(\xi + l_0) \neq 0\}$
is dense in $\mathbb{R}^d$. -/
theorem dense_setOf_fourierMeasure_add_ne_zero
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (hsupp : IsCompact μ.support) (l₀ : EuclideanSpace ℝ (Fin d)) :
    Dense {ξ : EuclideanSpace ℝ (Fin d) | fourierMeasure μ (ξ + l₀) ≠ 0} := by
  rw [dense_iff_inter_open]
  intro U hU hUne
  by_contra hdisj
  have hall_zero : ∀ ξ ∈ U, fourierMeasure μ (ξ + l₀) = 0 := fun ξ hξ ↦ by
    by_contra hne; exact hdisj ⟨ξ, hξ, hne⟩
  obtain ⟨ξ₀, hξ₀U⟩ := hUne
  let γ : ℂ → (Fin d → ℂ) := fun w j ↦ w * ((ξ₀ + l₀) j : ℂ)
  have hγ_diff : Differentiable ℂ γ := fun _ ↦
    differentiableAt_pi.mpr fun _ ↦ differentiableAt_id.mul (differentiableAt_const _)
  let line : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ ξ₀ + t • (ξ₀ + l₀)
  have hline_cont : Continuous line := continuous_const.add (continuous_id.smul continuous_const)
  have hline0 : line 0 = ξ₀ := by simp [line]
  obtain ⟨δ, hδ, hball⟩ := Metric.nhds_basis_ball.mem_iff.mp
    (hline_cont.continuousAt.preimage_mem_nhds (by rw [hline0]; exact hU.mem_nhds hξ₀U))
  have hg0 := entire_eq_zero_of_eq_zero_on_real_ball
    ((differentiable_complexFourierMeasure μ hsupp).comp hγ_diff) (1 : ℂ) hδ
    (fun t ht ↦ by
      have hγ_eq : γ ((1 : ℂ) + (t : ℂ)) = fun j ↦ ((line t + l₀) j : ℂ) := by
        ext j
        simp only [γ, line, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul, Complex.ofReal_add, Complex.ofReal_mul]
        ring
      dsimp only [Function.comp_apply]
      rw [hγ_eq, complexFourierMeasure_ofReal]
      exact hall_zero (line t) (hball ht)) (0 : ℂ)
  have hγ0 : γ 0 = fun j ↦ ((0 : EuclideanSpace ℝ (Fin d)) j : ℂ) := by ext j; simp [γ]
  simp only [Function.comp_apply, hγ0, complexFourierMeasure_ofReal,
    fourierMeasure_zero_eq_one] at hg0
  exact one_ne_zero hg0

/-- If $\Lambda$ is orthogonal for a compactly supported Borel probability measure $\mu$ on
$\mathbb{R}^d$ and $Q_{\mu,\Lambda} = 1$ in a neighborhood of some $\xi_0 \in \mathbb{R}^d$,
then $Q_{\mu,\Lambda}(\xi) = 1$ for every $\xi \in \mathbb{R}^d$. -/
theorem spectralSum_eq_one_of_eqOn_nhds
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (hsupp : IsCompact μ.support) {Λ : Set (EuclideanSpace ℝ (Fin d))}
    (horth : IsOrthogonalSet μ Λ) {ξ₀ : EuclideanSpace ℝ (Fin d)}
    (heq : spectralSum μ Λ =ᶠ[𝓝 ξ₀] 1) :
    ∀ ξ : EuclideanSpace ℝ (Fin d), spectralSum μ Λ ξ = 1 := by
  intro ξ₁
  let γ : ℂ → (Fin d → ℂ) := fun w j ↦ (ξ₀ j : ℂ) + w * ((ξ₁ - ξ₀) j : ℂ)
  have hγ_diff : Differentiable ℂ γ := fun _ ↦ differentiableAt_pi.mpr fun _ ↦
    (differentiableAt_const _).add (differentiableAt_id.mul (differentiableAt_const _))
  let line : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ ξ₀ + t • (ξ₁ - ξ₀)
  have hline_cont : Continuous line := continuous_const.add (continuous_id.smul continuous_const)
  have hline0 : line 0 = ξ₀ := by simp [line]
  obtain ⟨δ, hδ, hball⟩ := Metric.nhds_basis_ball.mem_iff.mp
    (hline_cont.continuousAt.preimage_mem_nhds (by rw [hline0]; exact heq))
  have hg1 := entire_eq_zero_of_eq_zero_on_real_ball
    (((lem2_2_iii_entire μ horth hsupp).comp hγ_diff).sub (differentiable_const _)) (0 : ℂ) hδ
    (fun t ht ↦ by
      have hγ_eq : γ ((0 : ℂ) + (t : ℂ)) = fun j ↦ (line t j : ℂ) := by
        ext j
        simp only [γ, line, WithLp.ofLp_add, WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.add_apply,
          Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_add, Complex.ofReal_sub,
          Complex.ofReal_mul]
        ring
      have hline_one : spectralSum μ Λ (line t) = 1 := hball ht
      dsimp only [Pi.sub_apply, Function.comp_apply]
      rw [hγ_eq, complexSpectralSum_ofReal, hline_one, Complex.ofReal_one, sub_self]) (1 : ℂ)
  have hγ1 : γ 1 = fun j ↦ (ξ₁ j : ℂ) := by ext j; simp [γ]
  simp only [Pi.sub_apply, Function.comp_apply, hγ1, complexSpectralSum_ofReal, sub_eq_zero] at hg1
  exact Complex.ofReal_injective hg1

end IdentityHelpers

end Papers.arxiv_2610_33987
