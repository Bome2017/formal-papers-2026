module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ethan X. Fang, Junwei Lu, Eran Nevo, Yuan
   Yao, Hailun Zheng, "Unimodality of Independence Polynomials for Sufficiently Large Forests",
   arXiv:2609.20961, https://arxiv.org/abs/2609.20961. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_20961.HardCore
public import TauCeti.Probability.Distributions.Gaussian.Cdf

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Quantitative Fourier Comparison, Gaussian Second Moment, and Lattice Fourier Inversion

Analytic tools for the local central limit argument on the hard-core model:
- a quantitative CDF-to-characteristic-function comparison bound via Fubini's theorem;
- the standard Gaussian second moment $\int_{\mathbb{R}} t^2 e^{-t^2/2}\,dt = \sqrt{2\pi}$;
- elementary bounds for the lattice second-difference kernel $2 \sigma^2 (1 - \cos(t / \sigma))$;
- the unscaled lattice Fourier inversion formula for $2 p_k - p_{k - 1} - p_{k + 1}$.

## Main declarations

- `Papers.arxiv_2609_20961.norm_charFun_sub_le_of_cdf_bound`
- `Papers.arxiv_2609_20961.integral_sq_mul_exp_neg_half_sq`
- `Papers.arxiv_2609_20961.two_mul_sq_one_sub_cos_bounds`
- `Papers.arxiv_2609_20961.lattice_fourier_inversion_unscaled`

## Source correspondence

- `tree_unimodality_edited.tex` (`arXiv:2609.20961`), Section 6.2
  (Proof of Proposition `\ref{prop:curvature}`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_20961

open MeasureTheory ProbabilityTheory SimpleGraph

/-! ### 1. Quantitative CDF-to-Characteristic-Function Comparison -/

section CharFunComparison

private lemma measureReal_Ioc_eq_cdf_sub (m : Measure ℝ) [IsProbabilityMeasure m]
    {a b : ℝ} (hab : a ≤ b) :
    m.real (Set.Ioc a b) = cdf m b - cdf m a := by
  have hdiff : Set.Iic b \ Set.Iic a = Set.Ioc a b := by ext x; simp
  rw [← hdiff, measureReal_sdiff (Set.Iic_subset_Iic.mpr hab) measurableSet_Iic,
    ← cdf_eq_real, ← cdf_eq_real]

private lemma integrable_exp_mul_I (m : Measure ℝ) [IsFiniteMeasure m] (t : ℝ) :
    Integrable (fun x : ℝ ↦ Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I)) m := by
  refine Integrable.of_bound (by fun_prop : Continuous
    (fun x : ℝ ↦ Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I))).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun x ↦ ?_)
  have hexp : (t : ℂ) * (x : ℂ) * Complex.I = ((t * x : ℝ) : ℂ) * Complex.I := by push_cast; rfl
  rw [hexp, Complex.norm_exp_ofReal_mul_I]

private lemma charFun_eq_setIntegral_add_compl (m : Measure ℝ) [IsFiniteMeasure m] (R t : ℝ) :
    charFun m t =
      (∫ x in Set.Ioc (-R) R, Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I) ∂m) +
        ∫ x in (Set.Ioc (-R) R)ᶜ, Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I) ∂m := by
  rw [charFun_apply_real]
  exact (integral_add_compl measurableSet_Ioc (integrable_exp_mul_I m t)).symm

private lemma norm_setIntegral_compl_Ioc_le (m : Measure ℝ) [IsProbabilityMeasure m]
    {R : ℝ} (hR : 0 < R) (t : ℝ) :
    ‖∫ x in (Set.Ioc (-R) R)ᶜ, Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I) ∂m‖ ≤
      1 - (cdf m R - cdf m (-R)) := by
  calc
    ‖∫ x in (Set.Ioc (-R) R)ᶜ, Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I) ∂m‖
      ≤ ∫ x in (Set.Ioc (-R) R)ᶜ, ‖Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I)‖ ∂m :=
        norm_integral_le_integral_norm _
    _ = ∫ _ in (Set.Ioc (-R) R)ᶜ, (1 : ℝ) ∂m := by
        refine setIntegral_congr_fun measurableSet_Ioc.compl fun x _ ↦ ?_
        have hexp : (t : ℂ) * (x : ℂ) * Complex.I = ((t * x : ℝ) : ℂ) * Complex.I := by
          push_cast; rfl
        rw [hexp, Complex.norm_exp_ofReal_mul_I]
    _ = m.real (Set.Ioc (-R) R)ᶜ := by rw [setIntegral_const, smul_eq_mul, mul_one]
    _ = 1 - (cdf m R - cdf m (-R)) := by
        rw [measureReal_compl measurableSet_Ioc, measureReal_def, measure_univ, ENNReal.toReal_one,
          measureReal_Ioc_eq_cdf_sub m (by linarith)]

private lemma setIntegral_Ioc_charFun (m : Measure ℝ) [IsProbabilityMeasure m] (R t : ℝ) :
    ∫ x in Set.Ioc (-R) R, Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I) ∂m =
      ((m.real (Set.Ioc (-R) R) : ℝ) : ℂ) * Complex.exp ((t : ℂ) * (R : ℂ) * Complex.I) -
        (t : ℂ) * Complex.I *
          ∫ u in Set.Ioc (-R) R,
            Complex.exp ((t : ℂ) * (u : ℂ) * Complex.I) *
              ((cdf m u - cdf m (-R) : ℝ) : ℂ) := by
  by_cases ht : t = 0
  · subst ht; simp [Complex.real_smul]
  let S : Set ℝ := Set.Ioc (-R) R
  let g : ℝ → ℂ := fun u ↦ Complex.exp ((t : ℂ) * (u : ℂ) * Complex.I)
  let K : ℝ → ℝ → ℂ := fun x u ↦ if x ≤ u then g u else 0
  have hK_meas : Measurable (Function.uncurry K) :=
    Measurable.ite (measurableSet_le measurable_fst measurable_snd)
      (by fun_prop) measurable_const
  have hvol_fin : volume S < ⊤ := by simp [S, Real.volume_Ioc]
  have hfin : IsFiniteMeasure (volume.restrict S) :=
    ⟨by simpa [Measure.restrict_apply_univ] using hvol_fin⟩
  have hK_int :
      Integrable (Function.uncurry K) ((m.restrict S).prod (volume.restrict S)) := by
    refine Integrable.of_bound hK_meas.aestronglyMeasurable 1 (Filter.Eventually.of_forall ?_)
    intro p
    dsimp [Function.uncurry, K, g]
    split_ifs
    · have hexp : (t : ℂ) * (p.2 : ℂ) * Complex.I = ((t * p.2 : ℝ) : ℂ) * Complex.I := by
        push_cast; rfl
      rw [hexp, Complex.norm_exp_ofReal_mul_I]
    · simp
  have hswap : (∫ x in S, ∫ u in S, K x u ∂volume ∂m) = ∫ u in S, ∫ x in S, K x u ∂m ∂volume :=
    integral_integral_swap hK_int
  have hx_eq : ∀ x ∈ S, (t : ℂ) * Complex.I * (∫ u in S, K x u) =
      Complex.exp ((t : ℂ) * (R : ℂ) * Complex.I) - g x := by
    intro x hx
    have hK_ind : (fun u ↦ K x u) = (Set.Ici x).indicator g := by
      ext u; simp [K, Set.indicator]
    have hS_inter : S ∩ Set.Ici x = Set.Icc x R := by
      ext u
      simp only [S, Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ici, Set.mem_Icc]
      exact ⟨fun ⟨⟨_, huR⟩, hxu⟩ ↦ ⟨hxu, huR⟩,
        fun ⟨hxu, huR⟩ ↦ ⟨⟨hx.1.trans_le hxu, huR⟩, hxu⟩⟩
    have hu_int : ∫ u in S, K x u = ∫ u in x..R, g u := by
      rw [hK_ind, setIntegral_indicator measurableSet_Ici, hS_inter, integral_Icc_eq_integral_Ioc,
        intervalIntegral.integral_of_le hx.2]
    have hc : (t : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr ht) Complex.I_ne_zero
    have hsub : (fun u : ℝ ↦ g u) =
        fun u : ℝ ↦ Complex.exp (((t : ℂ) * Complex.I) * (u : ℂ)) := by
      ext u; dsimp [g]; congr 1; ring
    have hftc : ∫ u in x..R, g u =
        (Complex.exp ((t : ℂ) * (R : ℂ) * Complex.I) - g x) / ((t : ℂ) * Complex.I) := by
      rw [hsub, integral_exp_mul_complex hc]
      dsimp [g]; congr 2 <;> ring_nf
    rw [hu_int, hftc, mul_div_cancel₀ _ hc]
  have hu_eq : ∀ u ∈ S, ∫ x in S, K x u ∂m =
      g u * ((cdf m u - cdf m (-R) : ℝ) : ℂ) := by
    intro u hu
    have hK_ind : (fun x ↦ K x u) = (Set.Iic u).indicator (fun _ ↦ g u) := by
      ext x; simp [K, Set.indicator]
    have hS_inter : S ∩ Set.Iic u = Set.Ioc (-R) u := by
      ext x
      simp only [S, Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Iic]
      exact ⟨fun ⟨⟨hxR, _⟩, hxu⟩ ↦ ⟨hxR, hxu⟩,
        fun ⟨hxR, hxu⟩ ↦ ⟨⟨hxR, hxu.trans hu.2⟩, hxu⟩⟩
    rw [hK_ind, setIntegral_indicator measurableSet_Iic, hS_inter, setIntegral_const,
      Complex.real_smul, measureReal_Ioc_eq_cdf_sub m hu.1.le, mul_comm]
  have h1 : ∫ x in S, g x ∂m =
      (∫ x in S, Complex.exp ((t : ℂ) * (R : ℂ) * Complex.I) ∂m) -
        ∫ x in S, (t : ℂ) * Complex.I * (∫ u in S, K x u) ∂m := by
    have hint_c : Integrable (fun _ : ℝ ↦ Complex.exp ((t : ℂ) * (R : ℂ) * Complex.I))
        (m.restrict S) := integrable_const _
    have hint_K : Integrable (fun x ↦ (t : ℂ) * Complex.I * (∫ u in S, K x u))
        (m.restrict S) := hK_int.integral_prod_left.const_mul _
    rw [← integral_sub hint_c hint_K]
    refine setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
    rw [hx_eq x hx]; ring
  have hu_int_eq : (∫ u in S, ∫ x in S, K x u ∂m) =
      ∫ u in S, g u * ((cdf m u - cdf m (-R) : ℝ) : ℂ) :=
    setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ hu_eq u hu
  rw [h1, setIntegral_const, Complex.real_smul, integral_const_mul, hswap, hu_int_eq]

/-- Quantitative Fubini CDF-to-characteristic-function comparison bound on `[-R, R]`. -/
theorem norm_charFun_sub_le_of_cdf_bound (m₁ m₂ : Measure ℝ) [IsProbabilityMeasure m₁]
    [IsProbabilityMeasure m₂] {R δ : ℝ} (hR : 0 < R) (hδ : 0 ≤ δ)
    (hcdf : ∀ x : ℝ, |cdf m₁ x - cdf m₂ x| ≤ δ) (t : ℝ) :
    ‖charFun m₁ t - charFun m₂ t‖ ≤
      2 * (1 - (cdf m₂ R - cdf m₂ (-R))) + (4 + 4 * R * |t|) * δ := by
  let S : Set ℝ := Set.Ioc (-R) R
  have hsplit : charFun m₁ t - charFun m₂ t =
      ((∫ x in S, Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I) ∂m₁) -
        ∫ x in S, Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I) ∂m₂) +
      ((∫ x in Sᶜ, Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I) ∂m₁) -
        ∫ x in Sᶜ, Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I) ∂m₂) := by
    rw [charFun_eq_setIntegral_add_compl m₁ R t, charFun_eq_setIntegral_add_compl m₂ R t]; ring
  have htail_norm :
      ‖(∫ x in Sᶜ, Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I) ∂m₁) -
        ∫ x in Sᶜ, Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I) ∂m₂‖ ≤
        2 * (1 - (cdf m₂ R - cdf m₂ (-R))) + 2 * δ := by
    have h1 := norm_setIntegral_compl_Ioc_le m₁ hR t
    have h2 := norm_setIntegral_compl_Ioc_le m₂ hR t
    have hcR := (abs_le.mp (hcdf R)).1
    have hcmR := (abs_le.mp (hcdf (-R))).2
    calc
      ‖(∫ x in Sᶜ, Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I) ∂m₁) -
          ∫ x in Sᶜ, Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I) ∂m₂‖
        ≤ ‖∫ x in Sᶜ, Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I) ∂m₁‖ +
            ‖∫ x in Sᶜ, Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I) ∂m₂‖ := norm_sub_le _ _
      _ ≤ (1 - (cdf m₁ R - cdf m₁ (-R))) + (1 - (cdf m₂ R - cdf m₂ (-R))) := add_le_add h1 h2
      _ ≤ 2 * (1 - (cdf m₂ R - cdf m₂ (-R))) + 2 * δ := by linarith
  have hmeas_diff : |m₁.real S - m₂.real S| ≤ 2 * δ := by
    rw [measureReal_Ioc_eq_cdf_sub m₁ (by linarith), measureReal_Ioc_eq_cdf_sub m₂ (by linarith)]
    calc
      |(cdf m₁ R - cdf m₁ (-R)) - (cdf m₂ R - cdf m₂ (-R))|
        = |(cdf m₁ R - cdf m₂ R) - (cdf m₁ (-R) - cdf m₂ (-R))| := by ring_nf
      _ ≤ |cdf m₁ R - cdf m₂ R| + |cdf m₁ (-R) - cdf m₂ (-R)| := abs_sub _ _
      _ ≤ δ + δ := add_le_add (hcdf R) (hcdf (-R))
      _ = 2 * δ := by ring
  let f₁ : ℝ → ℂ := fun u ↦
    Complex.exp ((t : ℂ) * (u : ℂ) * Complex.I) * ((cdf m₁ u - cdf m₁ (-R) : ℝ) : ℂ)
  let f₂ : ℝ → ℂ := fun u ↦
    Complex.exp ((t : ℂ) * (u : ℂ) * Complex.I) * ((cdf m₂ u - cdf m₂ (-R) : ℝ) : ℂ)
  have hvol_fin : volume S < ⊤ := by simp [S, Real.volume_Ioc]
  have hfin : IsFiniteMeasure (volume.restrict S) :=
    ⟨by simpa [Measure.restrict_apply_univ] using hvol_fin⟩
  have hint_f : ∀ m : Measure ℝ, [IsProbabilityMeasure m] →
      Integrable (fun u : ℝ ↦ Complex.exp ((t : ℂ) * (u : ℂ) * Complex.I) *
        ((cdf m u - cdf m (-R) : ℝ) : ℂ)) (volume.restrict S) := by
    intro m _
    refine Integrable.of_bound ?_ 2 (Filter.Eventually.of_forall fun u ↦ ?_)
    · have hmono : Measurable (cdf m) := (monotone_cdf m).measurable
      have hmeas₁ : Measurable fun u : ℝ ↦ Complex.exp ((t : ℂ) * (u : ℂ) * Complex.I) := by
        fun_prop
      exact (hmeas₁.mul (Complex.continuous_ofReal.measurable.comp
        (hmono.sub_const _))).aestronglyMeasurable
    · have hexp : (t : ℂ) * (u : ℂ) * Complex.I = ((t * u : ℝ) : ℂ) * Complex.I := by
        push_cast; rfl
      rw [norm_mul, hexp, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_le]
      have := cdf_nonneg m u; have := cdf_le_one m u
      have := cdf_nonneg m (-R); have := cdf_le_one m (-R)
      constructor <;> linarith
  have hbody_eq :
      (∫ x in S, Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I) ∂m₁) -
        ∫ x in S, Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I) ∂m₂ =
      ((m₁.real S - m₂.real S : ℝ) : ℂ) * Complex.exp ((t : ℂ) * (R : ℂ) * Complex.I) -
        (t : ℂ) * Complex.I * ∫ u in S, (f₁ u - f₂ u) := by
    rw [setIntegral_Ioc_charFun m₁ R t, setIntegral_Ioc_charFun m₂ R t,
      integral_sub (hint_f m₁) (hint_f m₂)]
    push_cast; ring
  have hint_diff_norm : ‖∫ u in S, (f₁ u - f₂ u)‖ ≤ (2 * R) * (2 * δ) := by
    calc
      ‖∫ u in S, (f₁ u - f₂ u)‖ ≤ ∫ u in S, ‖f₁ u - f₂ u‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ _ in S, (2 * δ) := by
          refine setIntegral_mono_on ((hint_f m₁).sub (hint_f m₂)).norm
            (integrableOn_const (hs := hvol_fin.ne)) measurableSet_Ioc fun u _ ↦ ?_
          have hfac : f₁ u - f₂ u = Complex.exp ((t : ℂ) * (u : ℂ) * Complex.I) *
              (((cdf m₁ u - cdf m₂ u) - (cdf m₁ (-R) - cdf m₂ (-R)) : ℝ) : ℂ) := by
            dsimp [f₁, f₂]; push_cast; ring
          have hexp : (t : ℂ) * (u : ℂ) * Complex.I = ((t * u : ℝ) : ℂ) * Complex.I := by
            push_cast; rfl
          rw [hfac, norm_mul, hexp, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
            Real.norm_eq_abs]
          calc
            |(cdf m₁ u - cdf m₂ u) - (cdf m₁ (-R) - cdf m₂ (-R))|
              ≤ |cdf m₁ u - cdf m₂ u| + |cdf m₁ (-R) - cdf m₂ (-R)| := abs_sub _ _
            _ ≤ δ + δ := add_le_add (hcdf u) (hcdf (-R))
            _ = 2 * δ := by ring
      _ = volume.real S * (2 * δ) := by rw [setIntegral_const, smul_eq_mul]
      _ ≤ (2 * R) * (2 * δ) := mul_le_mul_of_nonneg_right
          (le_of_eq (by rw [Real.volume_real_Ioc_of_le (by linarith)]; ring))
          (mul_nonneg zero_le_two hδ)
  have hbody_norm :
      ‖(∫ x in S, Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I) ∂m₁) -
        ∫ x in S, Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I) ∂m₂‖ ≤
        (2 + 4 * R * |t|) * δ := by
    rw [hbody_eq]
    have hbdry : ‖((m₁.real S - m₂.real S : ℝ) : ℂ) *
        Complex.exp ((t : ℂ) * (R : ℂ) * Complex.I)‖ ≤ 2 * δ := by
      have hexp : (t : ℂ) * (R : ℂ) * Complex.I = ((t * R : ℝ) : ℂ) * Complex.I := by
        push_cast; rfl
      rw [norm_mul, hexp, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_eq_abs]
      exact hmeas_diff
    have hint_t : ‖(t : ℂ) * Complex.I * ∫ u in S, (f₁ u - f₂ u)‖ ≤ 4 * R * |t| * δ := by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
      calc
        |t| * ‖∫ u in S, (f₁ u - f₂ u)‖ ≤ |t| * ((2 * R) * (2 * δ)) :=
          mul_le_mul_of_nonneg_left hint_diff_norm (abs_nonneg t)
        _ = 4 * R * |t| * δ := by ring
    calc
      ‖((m₁.real S - m₂.real S : ℝ) : ℂ) * Complex.exp ((t : ℂ) * (R : ℂ) * Complex.I) -
          (t : ℂ) * Complex.I * ∫ u in S, (f₁ u - f₂ u)‖
        ≤ ‖((m₁.real S - m₂.real S : ℝ) : ℂ) * Complex.exp ((t : ℂ) * (R : ℂ) * Complex.I)‖ +
            ‖(t : ℂ) * Complex.I * ∫ u in S, (f₁ u - f₂ u)‖ := norm_sub_le _ _
      _ ≤ 2 * δ + 4 * R * |t| * δ := add_le_add hbdry hint_t
      _ = (2 + 4 * R * |t|) * δ := by ring
  calc
    ‖charFun m₁ t - charFun m₂ t‖
      ≤ ‖(∫ x in S, Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I) ∂m₁) -
          ∫ x in S, Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I) ∂m₂‖ +
        ‖(∫ x in Sᶜ, Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I) ∂m₁) -
          ∫ x in Sᶜ, Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I) ∂m₂‖ := by
        rw [hsplit]; exact norm_add_le _ _
    _ ≤ (2 + 4 * R * |t|) * δ + (2 * (1 - (cdf m₂ R - cdf m₂ (-R))) + 2 * δ) :=
        add_le_add hbody_norm htail_norm
    _ = 2 * (1 - (cdf m₂ R - cdf m₂ (-R))) + (4 + 4 * R * |t|) * δ := by ring

end CharFunComparison

/-! ### 2. Standard Gaussian Second Moment -/

/-- Second moment of the unnormalized standard Gaussian density. -/
theorem integral_sq_mul_exp_neg_half_sq :
    ∫ t : ℝ, t ^ 2 * Real.exp (-(t ^ 2 / 2)) = Real.sqrt (2 * Real.pi) := by
  have hvar : variance id (gaussianReal 0 1) = 1 := by simp
  have hint : ∫ t : ℝ, t ^ 2 ∂gaussianReal 0 1 = 1 := by
    have hveq := variance_eq_integral (μ := gaussianReal 0 1) (X := id) measurable_id.aemeasurable
    simp only [id_eq, integral_id_gaussianReal, sub_zero] at hveq
    linarith
  have hsmul : ∫ t : ℝ, t ^ 2 ∂gaussianReal 0 1 =
      (Real.sqrt (2 * Real.pi))⁻¹ * ∫ t : ℝ, t ^ 2 * Real.exp (-(t ^ 2 / 2)) := by
    rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
    simp_rw [smul_eq_mul, TauCeti.Probability.gaussianPDFReal_zero_one]
    have heq : (fun t : ℝ ↦ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(t ^ 2 / 2)) * t ^ 2) =
        fun t : ℝ ↦ (Real.sqrt (2 * Real.pi))⁻¹ * (t ^ 2 * Real.exp (-(t ^ 2 / 2))) := by
      ext t; ring
    rw [heq, integral_const_mul]
  rw [hint] at hsmul
  have hsqrt_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hmul := congrArg (fun x : ℝ ↦ Real.sqrt (2 * Real.pi) * x) hsmul
  rw [mul_one, ← mul_assoc, mul_inv_cancel₀ hsqrt_pos.ne', one_mul] at hmul
  exact hmul.symm

/-! ### 3. Trigonometric Kernel Bounds -/

section TrigBounds

private lemma one_sub_cos_eq_two_mul_sin_sq (θ : ℝ) :
    1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 := by
  have h := Real.cos_two_mul (θ / 2)
  have h1 := Real.sin_sq_add_cos_sq (θ / 2)
  rw [mul_div_cancel₀ _ two_ne_zero] at h
  linarith

private lemma sub_sin_le_cube_div_six {z : ℝ} (hz : 0 ≤ z) :
    z - Real.sin z ≤ z ^ 3 / 6 := by
  let g : ℝ → ℝ := fun x ↦ x ^ 3 / 6 - (x - Real.sin x)
  have hg_cont : ContinuousOn g (Set.Ici 0) := (by fun_prop : Continuous g).continuousOn
  have hg_deriv : ∀ x : ℝ, HasDerivAt g (x ^ 2 / 2 - (1 - Real.cos x)) x := fun x ↦ by
    have h1 : HasDerivAt (fun y : ℝ ↦ y ^ 3 / 6) (x ^ 2 / 2) x := by
      convert (hasDerivAt_pow 3 x).div_const 6 using 1
      ring
    exact h1.sub ((hasDerivAt_id x).sub (Real.hasDerivAt_sin x))
  have hg_diff : DifferentiableOn ℝ g (interior (Set.Ici 0)) := fun x _ ↦
    (hg_deriv x).differentiableAt.differentiableWithinAt
  have hg_mono : MonotoneOn g (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hg_cont hg_diff fun x _ ↦ ?_
    rw [(hg_deriv x).deriv]
    have hcos : 1 - Real.cos x ≤ x ^ 2 / 2 := by
      rw [one_sub_cos_eq_two_mul_sin_sq]
      have hsin : Real.sin (x / 2) ^ 2 ≤ (x / 2) ^ 2 := by
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _)
          (Real.abs_sin_le_abs (x := x / 2)) 2
      linarith
    linarith
  have hg0 : g 0 ≤ g z := hg_mono (Set.mem_Ici.mpr le_rfl) hz hz
  dsimp [g] at hg0
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, Real.sin_zero,
    sub_zero, le_sub_iff_add_le, zero_add] at hg0
  linarith

/-- Nonnegativity, quadratic upper bound, and quartic error bound for
$2 \sigma^2 (1 - \cos(t / \sigma))$. -/
theorem two_mul_sq_one_sub_cos_bounds {σ : ℝ} (hσ : 0 < σ) (t : ℝ) :
    0 ≤ 2 * σ ^ 2 * (1 - Real.cos (t / σ)) ∧
      2 * σ ^ 2 * (1 - Real.cos (t / σ)) ≤ t ^ 2 ∧
      |2 * σ ^ 2 * (1 - Real.cos (t / σ)) - t ^ 2| ≤ t ^ 4 / (12 * σ ^ 2) := by
  have hform : 2 * σ ^ 2 * (1 - Real.cos (t / σ)) =
      4 * σ ^ 2 * Real.sin (t / (2 * σ)) ^ 2 := by
    rw [one_sub_cos_eq_two_mul_sin_sq, show t / σ / 2 = t / (2 * σ) by ring]; ring
  have hnonneg : 0 ≤ 2 * σ ^ 2 * (1 - Real.cos (t / σ)) := by rw [hform]; positivity
  have hupper : 2 * σ ^ 2 * (1 - Real.cos (t / σ)) ≤ t ^ 2 := by
    rw [hform]
    have hsin : Real.sin (t / (2 * σ)) ^ 2 ≤ (t / (2 * σ)) ^ 2 := by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _)
        (Real.abs_sin_le_abs (x := t / (2 * σ))) 2
    calc
      4 * σ ^ 2 * Real.sin (t / (2 * σ)) ^ 2 ≤ 4 * σ ^ 2 * (t / (2 * σ)) ^ 2 :=
        mul_le_mul_of_nonneg_left hsin (by positivity)
      _ = t ^ 2 := by field_simp [hσ.ne']; ring
  have habs : |2 * σ ^ 2 * (1 - Real.cos (t / σ)) - t ^ 2| ≤ t ^ 4 / (12 * σ ^ 2) := by
    rw [abs_of_nonpos (sub_nonpos.mpr hupper), neg_sub, hform]
    let z : ℝ := |t| / (2 * σ)
    have hz : 0 ≤ z := by dsimp [z]; positivity
    have hsin_eq : Real.sin (t / (2 * σ)) ^ 2 = Real.sin z ^ 2 := by
      rcases le_or_gt 0 t with ht | ht
      · simp [z, abs_of_nonneg ht]
      · have harg : z = -(t / (2 * σ)) := by dsimp [z]; rw [abs_of_neg ht]; ring
        rw [harg, Real.sin_neg, neg_sq]
    have hz2 : t ^ 2 = 4 * σ ^ 2 * z ^ 2 := by
      dsimp [z]; rw [div_pow, sq_abs]; field_simp [hσ.ne']; ring
    have hdiff : t ^ 2 - 4 * σ ^ 2 * Real.sin (t / (2 * σ)) ^ 2 =
        4 * σ ^ 2 * ((z - Real.sin z) * (z + Real.sin z)) := by
      rw [hsin_eq, hz2]; ring
    have hsinz := abs_le.mp (Real.abs_sin_le_abs (x := z))
    rw [abs_of_nonneg hz] at hsinz
    have hprod : (z - Real.sin z) * (z + Real.sin z) ≤ z ^ 3 / 6 * (2 * z) :=
      mul_le_mul (sub_sin_le_cube_div_six hz) (by linarith) (by linarith) (by positivity)
    rw [hdiff]
    calc
      4 * σ ^ 2 * ((z - Real.sin z) * (z + Real.sin z))
        ≤ 4 * σ ^ 2 * (z ^ 3 / 6 * (2 * z)) :=
          mul_le_mul_of_nonneg_left hprod (by positivity)
      _ = t ^ 4 / (12 * σ ^ 2) := by
          dsimp [z]; rw [div_pow]; field_simp [hσ.ne']
          rw [show |t| ^ 4 = (|t| ^ 2) ^ 2 by ring, sq_abs]; ring
  exact ⟨hnonneg, hupper, habs⟩

end TrigBounds

/-! ### 4. Unscaled Lattice Fourier Inversion -/

section LatticeFourierInversion

private lemma integral_exp_int_mul_I (m : ℤ) :
    ∫ u in (-Real.pi)..Real.pi, Complex.exp (((m : ℂ) * (u : ℂ)) * Complex.I) =
      if m = 0 then (2 * Real.pi : ℂ) else 0 := by
  by_cases hm : m = 0
  · subst hm
    simp only [Int.cast_zero, zero_mul, Complex.exp_zero, intervalIntegral.integral_const,
      sub_neg_eq_add, ↓reduceIte, Complex.real_smul]
    push_cast; ring
  · simp only [hm, ↓reduceIte]
    have hc : (m : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (Int.cast_ne_zero.mpr hm) Complex.I_ne_zero
    have heq : (fun u : ℝ ↦ Complex.exp (((m : ℂ) * (u : ℂ)) * Complex.I)) =
        fun u : ℝ ↦ Complex.exp (((m : ℂ) * Complex.I) * (u : ℂ)) := by
      ext u; ring_nf
    rw [heq, integral_exp_mul_complex hc]
    have hper : Complex.exp (((m : ℂ) * Complex.I) * (Real.pi : ℂ)) =
        Complex.exp (((m : ℂ) * Complex.I) * ((-Real.pi : ℝ) : ℂ)) := by
      have hdiff : ((m : ℂ) * Complex.I) * (Real.pi : ℂ) =
          ((m : ℂ) * Complex.I) * ((-Real.pi : ℝ) : ℂ) +
            (m : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; ring
      rw [hdiff, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [hper, sub_self, zero_div]

private lemma two_mul_one_sub_cos_complex (u : ℝ) :
    ((2 * (1 - Real.cos u) : ℝ) : ℂ) =
      2 - Complex.exp ((u : ℂ) * Complex.I) - Complex.exp (-((u : ℂ) * Complex.I)) := by
  have hcos : 2 * ((Real.cos u : ℝ) : ℂ) =
      Complex.exp ((u : ℂ) * Complex.I) + Complex.exp (-((u : ℂ) * Complex.I)) := by
    rw [Complex.ofReal_cos, Complex.two_cos]
    simp [neg_mul]
  rw [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_sub, Complex.ofReal_one,
    mul_sub, mul_one, hcos]
  ring

private lemma measureReal_hardCoreSizeLaw_singleton_int_sum {V : Type*} [Fintype V]
    (F : SimpleGraph V) {lam : ℝ} (hlam : 0 ≤ lam) (m : ℤ) :
    ((hardCoreSizeLaw F lam).real {(m : ℝ)} : ℂ) =
      ∑ J ∈ F.indepFinsets,
        ((lam ^ J.card / partitionFun F lam : ℝ) : ℂ) *
          (if (J.card : ℤ) = m then (1 : ℂ) else 0) := by
  classical
  rw [measureReal_hardCoreSizeLaw F hlam (measurableSet_singleton (m : ℝ)), Finset.sum_div]
  push_cast
  refine Finset.sum_congr rfl fun J _ ↦ ?_
  have heq : (J.card : ℝ) ∈ ({(m : ℝ)} : Set ℝ) ↔ (J.card : ℤ) = m := by
    rw [Set.mem_singleton_iff, ← Int.cast_natCast J.card, Int.cast_inj]
  by_cases hJ : (J.card : ℤ) = m
  · have hmem : (J.card : ℝ) ∈ ({(m : ℝ)} : Set ℝ) := heq.mpr hJ
    simp [hJ, hmem]
  · have hnmem : (J.card : ℝ) ∉ ({(m : ℝ)} : Set ℝ) := mt heq.mp hJ
    simp [hJ, hnmem]

/-- Unscaled lattice Fourier inversion formula expressing $2 p_k - p_{k - 1} - p_{k + 1}$ as an
integral over $[-\pi \sigma, \pi \sigma]$. -/
theorem lattice_fourier_inversion_unscaled {V : Type*} [Fintype V] (F : SimpleGraph V)
    {lam : ℝ} (hlam : 0 ≤ lam) (k : ℤ) {σ : ℝ} (hσ : 0 < σ) :
    ((2 * (hardCoreSizeLaw F lam).real {(k : ℝ)} -
        (hardCoreSizeLaw F lam).real {((k - 1 : ℤ) : ℝ)} -
        (hardCoreSizeLaw F lam).real {((k + 1 : ℤ) : ℝ)} : ℝ) : ℂ) =
      ((2 * Real.pi * σ : ℝ) : ℂ)⁻¹ *
        ∫ t in (-Real.pi * σ)..(Real.pi * σ),
          ((2 * (1 - Real.cos (t / σ)) : ℝ) : ℂ) *
            Complex.exp (-(((k : ℂ) * (t : ℂ) / (σ : ℂ)) * Complex.I)) *
            charFun (hardCoreSizeLaw F lam) (t / σ) := by
  let g : ℝ → ℂ := fun u ↦
    ((2 * (1 - Real.cos u) : ℝ) : ℂ) *
      Complex.exp (-(((k : ℂ) * (u : ℂ)) * Complex.I)) *
      charFun (hardCoreSizeLaw F lam) u
  have hsub :
      (∫ t in (-Real.pi * σ)..(Real.pi * σ),
        ((2 * (1 - Real.cos (t / σ)) : ℝ) : ℂ) *
          Complex.exp (-(((k : ℂ) * (t : ℂ) / (σ : ℂ)) * Complex.I)) *
          charFun (hardCoreSizeLaw F lam) (t / σ)) =
      (σ : ℂ) * ∫ u in (-Real.pi)..Real.pi, g u := by
    have hcomp :
        (fun t : ℝ ↦
          ((2 * (1 - Real.cos (t / σ)) : ℝ) : ℂ) *
            Complex.exp (-(((k : ℂ) * (t : ℂ) / (σ : ℂ)) * Complex.I)) *
            charFun (hardCoreSizeLaw F lam) (t / σ)) = fun t : ℝ ↦ g (t / σ) := by
      ext t; dsimp [g]
      rw [show (k : ℂ) * ((t / σ : ℝ) : ℂ) = (k : ℂ) * (t : ℂ) / (σ : ℂ) by push_cast; ring]
    rw [hcomp, intervalIntegral.integral_comp_div g hσ.ne', Complex.real_smul,
      show (-Real.pi * σ) / σ = -Real.pi by field_simp [hσ.ne'],
      show (Real.pi * σ) / σ = Real.pi by field_simp [hσ.ne']]
  have hpre :
      ((2 * Real.pi * σ : ℝ) : ℂ)⁻¹ * ((σ : ℂ) * ∫ u in (-Real.pi)..Real.pi, g u) =
        ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ u in (-Real.pi)..Real.pi, g u := by
    have hfac : ((2 * Real.pi * σ : ℝ) : ℂ)⁻¹ * (σ : ℂ) = ((2 * Real.pi : ℝ) : ℂ)⁻¹ := by
      push_cast; field_simp [hσ.ne', Real.pi_ne_zero]
    rw [← mul_assoc, hfac]
  rw [hsub, hpre]
  let term : Finset V → ℝ → ℂ := fun J u ↦
    ((lam ^ J.card / partitionFun F lam : ℝ) : ℂ) *
      (2 * Complex.exp ((((J.card : ℤ) - k : ℤ) : ℂ) * (u : ℂ) * Complex.I) -
        Complex.exp ((((J.card : ℤ) - (k - 1) : ℤ) : ℂ) * (u : ℂ) * Complex.I) -
        Complex.exp ((((J.card : ℤ) - (k + 1) : ℤ) : ℂ) * (u : ℂ) * Complex.I))
  have hg_sum : ∀ u : ℝ, g u = ∑ J ∈ F.indepFinsets, term J u := by
    intro u; dsimp [g, term]
    rw [charFun_hardCoreSizeLaw F hlam u, two_mul_one_sub_cos_complex, Finset.mul_sum]
    refine Finset.sum_congr rfl fun J _ ↦ ?_
    have he₁ : Complex.exp (((((J.card : ℤ) - k : ℤ) : ℂ) * (u : ℂ)) * Complex.I) =
        Complex.exp (-(((k : ℂ) * (u : ℂ)) * Complex.I)) *
          Complex.exp ((J.card : ℝ) * u * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have he₂ : Complex.exp (((((J.card : ℤ) - (k - 1) : ℤ) : ℂ) * (u : ℂ)) * Complex.I) =
        Complex.exp ((u : ℂ) * Complex.I) *
          Complex.exp (-(((k : ℂ) * (u : ℂ)) * Complex.I)) *
          Complex.exp ((J.card : ℝ) * u * Complex.I) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
    have he₃ : Complex.exp (((((J.card : ℤ) - (k + 1) : ℤ) : ℂ) * (u : ℂ)) * Complex.I) =
        Complex.exp (-((u : ℂ) * Complex.I)) *
          Complex.exp (-(((k : ℂ) * (u : ℂ)) * Complex.I)) *
          Complex.exp ((J.card : ℝ) * u * Complex.I) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
    rw [he₁, he₂, he₃]; ring
  have hint_term : ∀ J ∈ F.indepFinsets,
      IntervalIntegrable (term J) volume (-Real.pi) Real.pi := fun J _ ↦
    (by fun_prop : Continuous (term J)).intervalIntegrable _ _
  have hsum_int :
      ∫ u in (-Real.pi)..Real.pi, g u =
        ∑ J ∈ F.indepFinsets, ∫ u in (-Real.pi)..Real.pi, term J u := by
    simp_rw [hg_sum]
    exact intervalIntegral.integral_finsetSum hint_term
  have hterm_val : ∀ J : Finset V,
      ∫ u in (-Real.pi)..Real.pi, term J u =
        ((lam ^ J.card / partitionFun F lam : ℝ) : ℂ) * (2 * Real.pi : ℂ) *
          (2 * (if (J.card : ℤ) = k then (1 : ℂ) else 0) -
            (if (J.card : ℤ) = k - 1 then (1 : ℂ) else 0) -
            (if (J.card : ℤ) = k + 1 then (1 : ℂ) else 0)) := by
    intro J; dsimp [term]
    rw [intervalIntegral.integral_const_mul]
    have hi : ∀ m : ℤ, IntervalIntegrable
        (fun u : ℝ ↦ Complex.exp ((m : ℂ) * (u : ℂ) * Complex.I)) volume (-Real.pi) Real.pi :=
      fun m ↦ (by fun_prop : Continuous fun u : ℝ ↦
        Complex.exp ((m : ℂ) * (u : ℂ) * Complex.I)).intervalIntegrable _ _
    have hi₁ := (hi ((J.card : ℤ) - k)).const_mul 2
    have hi₂ := hi ((J.card : ℤ) - (k - 1))
    have hi₃ := hi ((J.card : ℤ) - (k + 1))
    rw [intervalIntegral.integral_sub (hi₁.sub hi₂) hi₃,
      intervalIntegral.integral_sub hi₁ hi₂,
      intervalIntegral.integral_const_mul,
      integral_exp_int_mul_I ((J.card : ℤ) - k),
      integral_exp_int_mul_I ((J.card : ℤ) - (k - 1)),
      integral_exp_int_mul_I ((J.card : ℤ) - (k + 1))]
    simp only [sub_eq_zero]
    split_ifs <;> ring
  rw [hsum_int]
  simp_rw [hterm_val]
  rw [Finset.mul_sum]
  simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_ofNat]
  rw [measureReal_hardCoreSizeLaw_singleton_int_sum F hlam k,
    measureReal_hardCoreSizeLaw_singleton_int_sum F hlam (k - 1),
    measureReal_hardCoreSizeLaw_singleton_int_sum F hlam (k + 1),
    Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun J _ ↦ ?_
  have hpi : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (mul_ne_zero two_ne_zero Real.pi_ne_zero)
  push_cast; field_simp [hpi]

end LatticeFourierInversion

end Papers.arxiv_2609_20961
