module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Domingos S. P. Salazar, "A Bessel-zero
   obstruction to hyperbolic complete monotonicity of noncentral chi-square densities",
   arXiv:2606.22066, https://arxiv.org/abs/2606.22066. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.CompletelyMonotone.Hyperbolic
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.ConfluentLimit
public import TauCeti.Probability.Distributions.NoncentralChiSquared.PDF
public import TauCeti.Probability.Distributions.Gamma.PDF


/-!
# The `₀F₁`-Gamma Deformation Density and Hyperbolic Complete Monotonicity

This module defines the `₀F₁`-gamma deformation family $p_{a, b, \theta}$ on $(0, \infty)$,
establishes its Poisson shape-mixture representation and normalization as a probability density,
identifies the noncentral chi-square density as the specialization $(a, b, \theta) =
(\mu / 2, 1 / 2, \lambda / 2)$, proves that central gamma densities are hyperbolically completely
monotone (HCM), and bridges `TauCeti.IsHyperbolicallyCompletelyMonotone` to the alternating-sign
derivative condition on $(2, \infty)$.

## Main declarations

* `Papers.«arxiv-2606.22066».zeroOneF1GammaPDFReal`: the `₀F₁`-gamma deformation density
  $p_{a, b, \theta}(x)$ supported on $(0, \infty)$.
* `Papers.«arxiv-2606.22066».hasSum_poisson_mul_gammaPDFReal`,
  `Papers.«arxiv-2606.22066».zeroOneF1GammaPDFReal_eq_tsum_poisson_gamma`,
  `Papers.«arxiv-2606.22066».integral_Ioi_zeroOneF1GammaPDFReal_eq_one`,
  `Papers.«arxiv-2606.22066».integral_zeroOneF1GammaPDFReal_eq_one`: Poisson-gamma mixture
  representation and probability density normalization on $(0, \infty)$.
* `Papers.«arxiv-2606.22066».noncentralChiSquaredPDFReal_eq_zeroOneF1GammaPDFReal`:
  identification of `TauCeti.Probability.noncentralChiSquaredPDFReal` with
  $p_{\mu / 2, 1 / 2, \lambda / 2}$.
* `Papers.«arxiv-2606.22066».isHyperbolicallyCompletelyMonotone_gammaPDFReal`,
  `Papers.«arxiv-2606.22066».isHyperbolicallyCompletelyMonotone_zeroOneF1GammaPDFReal_zero`:
  HCM property of gamma densities and of $p_{a, b, 0}$.
* `Papers.«arxiv-2606.22066».isHyperbolicallyCompletelyMonotone_iff_contDiffOn_Ioi_two`:
  equivalence between `TauCeti.IsHyperbolicallyCompletelyMonotone` and the smooth
  alternating-derivative characterization on $(2, \infty)$ for functions continuous on
  $(0, \infty)$.

## Source correspondence

* `article.tex` (`arXiv:2606.22066`):
  - `\label{eq:p-abtheta}`: `zeroOneF1GammaPDFReal`, `zeroOneF1GammaPDFReal_def`,
    `zeroOneF1GammaPDFReal_of_pos`, `zeroOneF1GammaPDFReal_of_nonpos`,
    `zeroOneF1GammaPDFReal_zero_theta`.
  - `\label{prop:poisson-gamma}`: `hasSum_poisson_mul_gammaPDFReal`,
    `zeroOneF1GammaPDFReal_eq_tsum_poisson_gamma`, `zeroOneF1GammaPDFReal_pos`,
    `zeroOneF1GammaPDFReal_nonneg`, `measurable_zeroOneF1GammaPDFReal`,
    `lintegral_zeroOneF1GammaPDFReal_eq_one`, `integrable_zeroOneF1GammaPDFReal`,
    `integral_Ioi_zeroOneF1GammaPDFReal_eq_one`, `integral_zeroOneF1GammaPDFReal_eq_one`.
  - Section 1 & Section 2 noncentral chi-square identity:
    `noncentralChiSquaredPDFReal_eq_zeroOneF1GammaPDFReal`.
  - Section 3 Definition 2 (HCM on $(2, \infty)$):
    `isHyperbolicallyCompletelyMonotone_gammaPDFReal`,
    `isHyperbolicallyCompletelyMonotone_zeroOneF1GammaPDFReal_zero`,
    `isHyperbolicallyCompletelyMonotone_iff_contDiffOn_Ioi_two`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ContDiff ENNReal Nat NNReal Topology

namespace Papers.arxiv_2606_22066

/-! ### The `₀F₁`-gamma deformation density -/

/-- The `₀F₁`-gamma deformation density
`p_{a, b, θ}(x) = (b^a * exp(-θ) / Γ(a)) * x^(a - 1) * exp(-b * x) * ₀F₁(; a; b * θ * x)` for
`x > 0`, extended by `0` on `(-∞, 0]`. -/
def zeroOneF1GammaPDFReal (a b θ x : ℝ) : ℝ :=
  if 0 < x then
    b ^ a * Real.exp (-θ) / Real.Gamma a * x ^ (a - 1) * Real.exp (-(b * x)) *
      (Complex.hypergeometric0F1 (a : ℂ) ((b * θ * x : ℝ) : ℂ)).re
  else 0

/-- Definitional unfolding of `zeroOneF1GammaPDFReal`. -/
theorem zeroOneF1GammaPDFReal_def (a b θ x : ℝ) :
    zeroOneF1GammaPDFReal a b θ x =
      if 0 < x then
        b ^ a * Real.exp (-θ) / Real.Gamma a * x ^ (a - 1) * Real.exp (-(b * x)) *
          (Complex.hypergeometric0F1 (a : ℂ) ((b * θ * x : ℝ) : ℂ)).re
      else 0 := rfl

/-- Evaluation of `zeroOneF1GammaPDFReal` on `(0, ∞)`. -/
@[simp, grind =]
theorem zeroOneF1GammaPDFReal_of_pos {a b θ x : ℝ} (hx : 0 < x) :
    zeroOneF1GammaPDFReal a b θ x =
      b ^ a * Real.exp (-θ) / Real.Gamma a * x ^ (a - 1) * Real.exp (-(b * x)) *
        (Complex.hypergeometric0F1 (a : ℂ) ((b * θ * x : ℝ) : ℂ)).re := by
  simp [zeroOneF1GammaPDFReal_def, hx]

/-- `zeroOneF1GammaPDFReal` vanishes on `(-∞, 0]`. -/
@[simp, grind =]
theorem zeroOneF1GammaPDFReal_of_nonpos {a b θ x : ℝ} (hx : x ≤ 0) :
    zeroOneF1GammaPDFReal a b θ x = 0 := by
  simp [zeroOneF1GammaPDFReal_def, not_lt.mpr hx]

/-- At `θ = 0` and `x > 0`, `zeroOneF1GammaPDFReal a b 0 x` reduces to the gamma density
`ProbabilityTheory.gammaPDFReal a b x`. -/
theorem zeroOneF1GammaPDFReal_zero_theta {a b x : ℝ} (hx : 0 < x) :
    zeroOneF1GammaPDFReal a b 0 x = ProbabilityTheory.gammaPDFReal a b x := by
  rw [zeroOneF1GammaPDFReal_of_pos hx, ProbabilityTheory.gammaPDFReal, ite_eq_left hx.le]
  simp

/-! ### Poisson-gamma mixture representation and normalization -/

private lemma add_nat_ne_zero_of_pos {a : ℝ} (ha : 0 < a) (n : ℕ) : a + (n : ℝ) ≠ 0 := by
  have : 0 < a + (n : ℝ) := by positivity
  exact this.ne'

private lemma ascPochhammer_eval_mul_Gamma_of_pos {a : ℝ} (ha : 0 < a) (m : ℕ) :
    (ascPochhammer ℝ m).eval a * Real.Gamma a = Real.Gamma (a + m) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval, mul_right_comm, ih, Nat.cast_succ, ← add_assoc,
      Real.Gamma_add_one (add_nat_ne_zero_of_pos ha k)]
    ring

private lemma poisson_mul_gammaPDFReal_term {a b θ x : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hx : 0 < x) (m : ℕ) :
    Real.exp (-θ) * (θ ^ m / (m ! : ℝ)) * ProbabilityTheory.gammaPDFReal (a + m) b x =
      (b ^ a * Real.exp (-θ) / Real.Gamma a * x ^ (a - 1) * Real.exp (-(b * x))) *
        ((b * θ * x) ^ m / ((ascPochhammer ℝ m).eval a * (m ! : ℝ))) := by
  rw [ProbabilityTheory.gammaPDFReal, ite_eq_left hx.le,
    ← ascPochhammer_eval_mul_Gamma_of_pos ha m, Real.rpow_add hb, Real.rpow_natCast,
    show a + (m : ℝ) - 1 = (a - 1) + (m : ℝ) by ring, Real.rpow_add hx, Real.rpow_natCast,
    mul_pow, mul_pow]
  have hΓ : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
  have hpoch : (ascPochhammer ℝ m).eval a ≠ 0 := by
    intro h0
    have h1 := ascPochhammer_eval_mul_Gamma_of_pos ha m
    rw [h0, zero_mul] at h1
    exact (Real.Gamma_pos_of_pos (by positivity)).ne' h1.symm
  have hfac : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  field_simp [hΓ, hpoch, hfac]

/-- **Poisson-gamma representation** (`\label{prop:poisson-gamma}`): for `a, b > 0`, `θ ≥ 0`, and
`x > 0`, `p_{a, b, θ}(x)` is the convergent Poisson mixture of gamma densities
`e^{-θ} ∑_{m=0}^∞ (θ^m / m!) γ_{a + m, b}(x)`. -/
theorem hasSum_poisson_mul_gammaPDFReal {a b θ x : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hx : 0 < x) :
    HasSum
      (fun m : ℕ ↦
        Real.exp (-θ) * (θ ^ m / (m ! : ℝ)) * ProbabilityTheory.gammaPDFReal (a + m) b x)
      (zeroOneF1GammaPDFReal a b θ x) := by
  rw [zeroOneF1GammaPDFReal_of_pos hx]
  have h0f1 :=
    (Complex.hasSum_hypergeometric0F1_ofReal (add_nat_ne_zero_of_pos ha) (b * θ * x)).mul_left
      (b ^ a * Real.exp (-θ) / Real.Gamma a * x ^ (a - 1) * Real.exp (-(b * x)))
  refine h0f1.congr_fun fun m ↦ ?_
  exact poisson_mul_gammaPDFReal_term ha hb (θ := θ) hx m

/-- Series form of the Poisson-gamma representation (`\label{prop:poisson-gamma}`). -/
theorem zeroOneF1GammaPDFReal_eq_tsum_poisson_gamma {a b θ x : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hx : 0 < x) :
    zeroOneF1GammaPDFReal a b θ x =
      Real.exp (-θ) *
        ∑' m : ℕ, (θ ^ m / (m ! : ℝ)) * ProbabilityTheory.gammaPDFReal (a + m) b x := by
  have h := (hasSum_poisson_mul_gammaPDFReal ha hb (θ := θ) hx).tsum_eq.symm
  simp_rw [mul_assoc] at h
  rw [h, tsum_mul_left]

/-- For `a, b > 0` and `θ ≥ 0`, `p_{a, b, θ}(x) > 0` for every `x > 0`. -/
theorem zeroOneF1GammaPDFReal_pos {a b θ x : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hθ : 0 ≤ θ) (hx : 0 < x) :
    0 < zeroOneF1GammaPDFReal a b θ x := by
  have hsum := hasSum_poisson_mul_gammaPDFReal ha hb (θ := θ) hx
  rw [← hsum.tsum_eq]
  refine hsum.summable.tsum_pos (fun m ↦ ?_) 0 ?_
  · have hg := ProbabilityTheory.gammaPDFReal_nonneg (a := a + m) (r := b) (by positivity) hb x
    positivity
  · simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one, Nat.cast_zero,
      add_zero]
    exact mul_pos (Real.exp_pos _) (ProbabilityTheory.gammaPDFReal_pos ha hb hx)

/-- For `a, b > 0` and `θ ≥ 0`, `p_{a, b, θ}(x) ≥ 0` for all `x : ℝ`. -/
theorem zeroOneF1GammaPDFReal_nonneg {a b θ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hθ : 0 ≤ θ) (x : ℝ) :
    0 ≤ zeroOneF1GammaPDFReal a b θ x := by
  by_cases hx : 0 < x
  · exact (zeroOneF1GammaPDFReal_pos ha hb hθ hx).le
  · rw [zeroOneF1GammaPDFReal_of_nonpos (not_lt.mp hx)]

/-- `zeroOneF1GammaPDFReal a b θ` is Borel measurable. -/
@[fun_prop]
theorem measurable_zeroOneF1GammaPDFReal (a b θ : ℝ) :
    Measurable (zeroOneF1GammaPDFReal a b θ) := by
  rw [funext (zeroOneF1GammaPDFReal_def a b θ)]
  refine Measurable.ite measurableSet_Ioi ?_ measurable_const
  have h0f1 : Measurable fun x : ℝ ↦
      (Complex.hypergeometric0F1 (a : ℂ) ((b * θ * x : ℝ) : ℂ)).re := by
    by_cases ha : ∀ n : ℕ, (a : ℂ) + (n : ℂ) ≠ 0
    · have hcont : Continuous fun x : ℝ ↦
          (Complex.hypergeometric0F1 (a : ℂ) ((b * θ * x : ℝ) : ℂ)).re :=
        Complex.continuous_re.comp
          ((continuous_iff_continuousAt.mpr fun z ↦
            (Complex.analyticOnNhd_hypergeometric0F1 ha z trivial).continuousAt).comp
            (Complex.continuous_ofReal.comp (by fun_prop)))
      exact hcont.measurable
    · have hterm : ∀ x : ℝ,
          (Complex.hypergeometric0F1 (a : ℂ) ((b * θ * x : ℝ) : ℂ)).re =
            (∑' m : ℕ, (((b * θ * x : ℝ) : ℂ)) ^ m /
              ((ascPochhammer ℂ m).eval (a : ℂ) * (m ! : ℂ))).re := fun x ↦ by
        rw [Complex.hypergeometric0F1_def]
      rw [funext hterm]
      exact Complex.continuous_re.measurable.comp (Measurable.tsum fun m ↦ by fun_prop)
  exact (((measurable_id'.pow_const _).const_mul _).mul
    (measurable_id'.const_mul _).neg.exp).mul h0f1

/-- Total extended-real mass `∫⁻ x, ENNReal.ofReal (p_{a, b, θ}(x)) = 1` for `a, b > 0, θ ≥ 0`. -/
theorem lintegral_zeroOneF1GammaPDFReal_eq_one {a b θ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hθ : 0 ≤ θ) :
    ∫⁻ x : ℝ, ENNReal.ofReal (zeroOneF1GammaPDFReal a b θ x) = 1 := by
  have hterm_nonneg (m : ℕ) (x : ℝ) :
      0 ≤ Real.exp (-θ) * (θ ^ m / (m ! : ℝ)) * ProbabilityTheory.gammaPDFReal (a + m) b x := by
    have hg := ProbabilityTheory.gammaPDFReal_nonneg (a := a + m) (r := b) (by positivity) hb x
    positivity
  have hmeas (m : ℕ) :
      Measurable fun x : ℝ ↦
        ENNReal.ofReal (Real.exp (-θ) * (θ ^ m / (m ! : ℝ)) *
          ProbabilityTheory.gammaPDFReal (a + m) b x) := by
    fun_prop
  have hae :
      (fun x : ℝ ↦ ENNReal.ofReal (zeroOneF1GammaPDFReal a b θ x)) =ᵐ[volume]
        fun x : ℝ ↦ ∑' m : ℕ,
          ENNReal.ofReal (Real.exp (-θ) * (θ ^ m / (m ! : ℝ)) *
            ProbabilityTheory.gammaPDFReal (a + m) b x) := by
    filter_upwards [(volume : Measure ℝ).ae_ne 0] with x hx0
    rcases lt_or_gt_of_ne hx0 with hx | hx
    · simp [zeroOneF1GammaPDFReal_of_nonpos hx.le, ProbabilityTheory.gammaPDFReal,
        ite_eq_right (not_le.mpr hx)]
    · have hs := hasSum_poisson_mul_gammaPDFReal ha hb (θ := θ) hx
      rw [← hs.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun m ↦ hterm_nonneg m x) hs.summable]
  rw [lintegral_congr_ae hae, lintegral_tsum fun m ↦ (hmeas m).aemeasurable]
  have hterm_int (m : ℕ) :
      ∫⁻ x : ℝ,
        ENNReal.ofReal (Real.exp (-θ) * (θ ^ m / (m ! : ℝ)) *
          ProbabilityTheory.gammaPDFReal (a + m) b x) =
      ENNReal.ofReal (Real.exp (-θ) * (θ ^ m / (m ! : ℝ))) := by
    simp_rw [ENNReal.ofReal_mul (by positivity : 0 ≤ Real.exp (-θ) * (θ ^ m / (m ! : ℝ)))]
    rw [lintegral_const_mul _ (ProbabilityTheory.measurable_gammaPDFReal (a + m) b).ennreal_ofReal]
    change ENNReal.ofReal (Real.exp (-θ) * (θ ^ m / (m ! : ℝ))) *
      ∫⁻ x : ℝ, ProbabilityTheory.gammaPDF (a + m) b x = _
    rw [ProbabilityTheory.lintegral_gammaPDF_eq_one (by positivity) hb, mul_one]
  simp_rw [hterm_int]
  have hpois_sum : Summable (fun m : ℕ ↦ Real.exp (-θ) * (θ ^ m / (m ! : ℝ))) :=
    (Real.summable_pow_div_factorial θ).mul_left _
  have hexp_tsum : ∑' m : ℕ, θ ^ m / (m ! : ℝ) = Real.exp θ := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun m ↦ by positivity) hpois_sum, tsum_mul_left,
    hexp_tsum, ← Real.exp_add, neg_add_cancel, Real.exp_zero, ENNReal.ofReal_one]

/-- `zeroOneF1GammaPDFReal a b θ` is Lebesgue integrable on `ℝ` for `a, b > 0` and `θ ≥ 0`. -/
theorem integrable_zeroOneF1GammaPDFReal {a b θ : ℝ} (ha : 0 < a) (hb : 0 < b) (hθ : 0 ≤ θ) :
    Integrable (zeroOneF1GammaPDFReal a b θ) := by
  refine ⟨(measurable_zeroOneF1GammaPDFReal a b θ).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ (zeroOneF1GammaPDFReal_nonneg ha hb hθ)),
    lintegral_zeroOneF1GammaPDFReal_eq_one ha hb hθ]
  exact ENNReal.one_lt_top

/-- `zeroOneF1GammaPDFReal a b θ` integrates to `1` on `(0, ∞)` (`\label{prop:poisson-gamma}`). -/
theorem integral_Ioi_zeroOneF1GammaPDFReal_eq_one {a b θ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hθ : 0 ≤ θ) :
    ∫ x in Set.Ioi (0 : ℝ), zeroOneF1GammaPDFReal a b θ x = 1 := by
  have hint := integrable_zeroOneF1GammaPDFReal ha hb hθ
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx ↦
        zeroOneF1GammaPDFReal_of_nonpos (not_lt.mp hx)),
      integral_eq_lintegral_of_nonneg_ae
        (ae_of_all _ (zeroOneF1GammaPDFReal_nonneg ha hb hθ)) hint.aestronglyMeasurable,
      lintegral_zeroOneF1GammaPDFReal_eq_one ha hb hθ, ENNReal.toReal_one]

/-- `zeroOneF1GammaPDFReal a b θ` integrates to `1` on `ℝ` (`\label{prop:poisson-gamma}`). -/
theorem integral_zeroOneF1GammaPDFReal_eq_one {a b θ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hθ : 0 ≤ θ) :
    ∫ x : ℝ, zeroOneF1GammaPDFReal a b θ x = 1 := by
  rw [← integral_Ioi_zeroOneF1GammaPDFReal_eq_one ha hb hθ]
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx ↦
    zeroOneF1GammaPDFReal_of_nonpos (not_lt.mp hx))).symm

/-! ### Noncentral chi-square density specialization -/

/-- For `μ > 0` and `l : ℝ≥0`, the noncentral chi-square density
`TauCeti.Probability.noncentralChiSquaredPDFReal μ l` coincides everywhere on `ℝ` with
`zeroOneF1GammaPDFReal (μ / 2) (1 / 2) ((l : ℝ) / 2)`. -/
theorem noncentralChiSquaredPDFReal_eq_zeroOneF1GammaPDFReal {μ : ℝ} (hμ : 0 < μ)
    (l : ℝ≥0) (x : ℝ) :
    TauCeti.Probability.noncentralChiSquaredPDFReal μ l x =
      zeroOneF1GammaPDFReal (μ / 2) (1 / 2) ((l : ℝ) / 2) x := by
  by_cases hx : 0 < x
  · rw [TauCeti.Probability.noncentralChiSquaredPDFReal_of_pos hμ.le hx]
    refine ((hasSum_poisson_mul_gammaPDFReal (half_pos hμ) one_half_pos
      (θ := (l : ℝ) / 2) hx).unique ?_).symm
    have hsum := (TauCeti.Probability.summable_poisson_mul_chiSquaredPDFReal μ l hx).hasSum
    refine hsum.congr_fun fun m ↦ ?_
    rw [ProbabilityTheory.poissonMeasure_real_singleton,
      TauCeti.Probability.chiSquaredPDFReal_eq_gammaPDFReal]
    have harg : (μ + 2 * (m : ℝ)) / 2 = μ / 2 + (m : ℝ) := by ring
    push_cast
    rw [harg]
    ring
  · have hx' : x ≤ 0 := not_lt.mp hx
    rw [TauCeti.Probability.noncentralChiSquaredPDFReal_of_nonpos hx',
      zeroOneF1GammaPDFReal_of_nonpos hx']

/-! ### Gamma HCM property and Definition 2 equivalence -/

/-- For `a > 0` and `b > 0`, the gamma density `ProbabilityTheory.gammaPDFReal a b` is
hyperbolically completely monotone. -/
theorem isHyperbolicallyCompletelyMonotone_gammaPDFReal {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    TauCeti.IsHyperbolicallyCompletelyMonotone (ProbabilityTheory.gammaPDFReal a b) := by
  have hbase :
      TauCeti.IsHyperbolicallyCompletelyMonotone
        (fun x : ℝ ↦ (b ^ a / Real.Gamma a) • (x ^ (a - 1) * Real.exp (-(b * x)))) :=
    ((TauCeti.isHyperbolicallyCompletelyMonotone_rpow (a - 1)).mul
      (TauCeti.isHyperbolicallyCompletelyMonotone_exp_neg_mul hb.le)).smul
        (by have := Real.Gamma_pos_of_pos ha; positivity)
  refine hbase.congr fun x hx ↦ ?_
  rw [ProbabilityTheory.gammaPDFReal, ite_eq_left (le_of_lt hx)]
  simp [smul_eq_mul, mul_assoc]

/-- At `θ = 0`, `zeroOneF1GammaPDFReal a b 0` is hyperbolically completely monotone for all
`a, b > 0`. -/
theorem isHyperbolicallyCompletelyMonotone_zeroOneF1GammaPDFReal_zero {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) :
    TauCeti.IsHyperbolicallyCompletelyMonotone (zeroOneF1GammaPDFReal a b 0) :=
  (isHyperbolicallyCompletelyMonotone_gammaPDFReal ha hb).congr fun _ hx ↦
    zeroOneF1GammaPDFReal_zero_theta hx

/-- Equivalence between `TauCeti.IsHyperbolicallyCompletelyMonotone f` and the smooth
alternating-sign condition on `w ∈ (2, ∞)` for functions continuous on `(0, ∞)`. -/
theorem isHyperbolicallyCompletelyMonotone_iff_contDiffOn_Ioi_two {f : ℝ → ℝ}
    (hnonneg : ∀ t : ℝ, 0 < t → 0 ≤ f t) (hcont : ContinuousOn f (Set.Ioi 0)) :
    TauCeti.IsHyperbolicallyCompletelyMonotone f ↔
      ∀ u : ℝ, 0 < u →
        ContDiffOn ℝ ∞ (TauCeti.hyperbolicProd f u) (Set.Ioi 2) ∧
          ∀ n : ℕ, ∀ w : ℝ, 2 < w →
            0 ≤ (-1 : ℝ) ^ n * iteratedDeriv n (TauCeti.hyperbolicProd f u) w := by
  constructor
  · intro hf u hu
    have hcm := (hf.isContinuousCompletelyMonotoneOnIoi hu).isCompletelyMonotoneOnIoi
    refine ⟨?_, fun n w hw ↦ ?_⟩
    · have hmaps : MapsTo (fun w : ℝ ↦ w - 2) (Set.Ioi 2) (Set.Ioi 0) :=
        fun w hw ↦ mem_Ioi.mpr (by linarith [mem_Ioi.mp hw])
      have hcomp :=
        hcm.contDiffOn.comp (by fun_prop : ContDiffOn ℝ ∞ (fun w : ℝ ↦ w - 2) _) hmaps
      refine hcomp.congr fun w _ ↦ ?_
      simp
    · have ht : 0 < w - 2 := sub_pos.mpr hw
      have hsign := hcm.neg_one_pow_mul_iteratedDeriv_nonneg n ht
      rw [show (fun t : ℝ ↦ TauCeti.hyperbolicProd f u (t + 2)) =
            fun t : ℝ ↦ TauCeti.hyperbolicProd f u (t + (2 : ℝ)) from rfl,
          iteratedDeriv_comp_add_const] at hsign
      dsimp only at hsign
      rw [sub_add_cancel] at hsign
      exact hsign
  · intro h
    rw [TauCeti.isHyperbolicallyCompletelyMonotone_iff]
    refine ⟨hnonneg, fun u hu ↦ ?_⟩
    rw [TauCeti.isContinuousCompletelyMonotoneOnIoi_iff]
    refine ⟨?_, ?_⟩
    · have hcont2 : ContinuousOn (TauCeti.hyperbolicProd f u) (Set.Ici 2) := by
        have hv : ContinuousOn TauCeti.hyperbolicFactor (Set.Ici 2) := by
          rw [funext TauCeti.hyperbolicFactor_def]
          fun_prop
        have hv_pos : ∀ w ∈ Set.Ici (2 : ℝ), 0 < TauCeti.hyperbolicFactor w :=
          fun _ hw ↦ TauCeti.hyperbolicFactor_pos (mem_Ici.mp hw)
        rw [TauCeti.hyperbolicProd_def]
        refine (hcont.comp (continuousOn_const.mul hv) fun w hw ↦
          mul_pos hu (hv_pos w hw)).mul
          (hcont.comp (continuousOn_const.div hv fun w hw ↦ (hv_pos w hw).ne') fun w hw ↦
            div_pos hu (hv_pos w hw))
      have hmaps : MapsTo (fun t : ℝ ↦ t + 2) (Set.Ici 0) (Set.Ici 2) :=
        fun t ht ↦ mem_Ici.mpr (by linarith [mem_Ici.mp ht])
      exact hcont2.comp (by fun_prop) hmaps
    · obtain ⟨hcd, hsign⟩ := h u hu
      refine ⟨?_, fun n t ht ↦ ?_⟩
      · have hmaps : MapsTo (fun t : ℝ ↦ t + 2) (Set.Ioi 0) (Set.Ioi 2) :=
          fun t ht ↦ mem_Ioi.mpr (by linarith [mem_Ioi.mp ht])
        exact hcd.comp (by fun_prop) hmaps
      · rw [iteratedDeriv_comp_add_const]
        exact hsign n (t + 2) (by linarith)

end Papers.arxiv_2606_22066

end
