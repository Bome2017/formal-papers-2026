module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jean-Christophe Mourrat and Adrien Schertzer, "On the local nature of the de Almeida-Thouless
line for mixed p-spin glasses", arXiv:2602.04383 (v1), https://arxiv.org/abs/2602.04383. Original
paper copyright (c) 2026 Jean-Christophe Mourrat and Adrien Schertzer, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2602_04383.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Papers.arxiv_2602_04383.HighTempRS
import Papers.arxiv_2602_04383.HopfLax
import Papers.arxiv_2602_04383.ReplicaSymmetric

/-!
# Formalization Notes (`arXiv:2602.04383v1`)

Formalizes concrete, machine-checked counterexamples under standard Lean axioms for three minor
source typographical omissions in Jean-Christophe Mourrat and Adrien Schertzer, *"On the local
nature of the de Almeida–Thouless line for mixed $p$-spin glasses"*
(`The_generalized_AT-line.tex`, `arXiv:2602.04383v1`):

1. **Typographical Note 1 — Missing square root in the AT fixed-point and stability formulas
   (lines 221, 225, and 268)**:
   `exists_sk_rsMinimizer_not_mem_atFixedPointsLiteral` proves that for the Sherrington–Kirkpatrick
   model (`skCoeffs`, $\xi_0(r) = \frac{1}{2}r^2$) at $\beta = 4$, $h = 0$, every global minimizer
   $q^* \in [0, 1]$ of $q \mapsto \mathcal{P}(\delta_q; \xi_0, \beta, h)$ belongs to the
   square-rooted fixed-point set `atFixedPoints` (`\sqrt{\xi'(q)}Z + h`) but fails to belong to
   the literal un-square-rooted fixed-point set `atFixedPointsLiteral` (`\xi'(q)Z + h`),
   clarifying Remark 2 when read with the literal un-square-rooted formula.
2. **Typographical Note 2 — Omitted $\frac{1}{2}\xi''(r)$ factor in the Parisi PDE
   (`\label{eq:ParisiPDE}`, lines 155, 184–187)**:
   `IsPaperParisiPDESolLiteral` formalizes the literal PDE $\partial_r u + \frac{1}{2}\xi''(r)
   \partial_{xx} u + \mu([0, r])(\partial_x u)^2 = 0$ on $(0, 1) \times \mathbb{R}$;
   `exists_parisiPDESol_not_literal` exhibits $u(r, x) = \log\cosh(x)$ at $\beta = 0$,
   $\mu = \delta_0$, solving `IsPaperParisiPDESol` while failing `IsPaperParisiPDESolLiteral`, and
   `not_exists_continuous_parisiPDESolLiteral_eq_freeEnergy` proves nonexistence at $\beta = 0$.
   At positive temperature $\beta = 1 > 0$ and $\mu = \delta_0$,
   `exists_pos_beta_parisiPDESol_not_literal` exhibits
   $u(r, x) = \log\cosh(x) + \frac{1}{2}(1 - r)$ solving `IsPaperParisiPDESol` and reproducing
   $\mathcal{P}(\delta_0; \xi_0, 1, h)$ while failing `IsPaperParisiPDESolLiteral`, and
   `not_exists_parisiPDESolLiteral_pos_beta` proves no globally differentiable solution with
   uniformly bounded $\partial_x u$ on $[0, 1] \times \mathbb{R}$ can solve
   `IsPaperParisiPDESolLiteral` while reproducing `paperParisiInf skCoeffs 1 0`.
3. **Typographical Note 3 — Unscaled $\xi, \xi^*$ in place of $\xi_0, \xi_0^*$ in the Hopf–Lax
   formula (`\label{eq:HopfLax}`, lines 408–431)**:
   `xiLegendre` formalizes the Legendre–Fenchel conjugate $\xi^*(a) = \sup_{r \ge 0}(ar - \xi(r))$
   of the temperature-scaled covariance $\xi(r) = \beta^2 \xi_0(r)$,
   `exists_sk_hopfLax_literal_false` shows that for `skCoeffs` at $\beta = \frac{1}{2}$,
   $t = \frac{\beta^2}{2} = \frac{1}{8}$, the literal Hopf–Lax right-hand side is at most
   $\frac{1}{64}$, strictly smaller than the true limiting free energy
   $\inf_\mu \mathcal{P}(\mu; \xi_0, \frac{1}{2}, 0) = \frac{1}{16}$, and
   `exists_sk_tendsto_paperFreeEnergy_hopfLax_literal_false` lifts this strict inequality to the
   thermodynamic limit $\lim_{N \to \infty} F_N(\frac{1}{2}, 0)$.

## Main declarations

- `Papers.arxiv_2602_04383.exists_sk_rsMinimizer_not_mem_atFixedPointsLiteral`
- `Papers.arxiv_2602_04383.IsPaperParisiPDESolLiteral`,
  `Papers.arxiv_2602_04383.isPaperParisiPDESolLiteral_def`,
  `Papers.arxiv_2602_04383.isPaperParisiPDESolLiteral_iff`,
  `Papers.arxiv_2602_04383.exists_parisiPDESol_not_literal`,
  `Papers.arxiv_2602_04383.not_exists_continuous_parisiPDESolLiteral_eq_freeEnergy`,
  `Papers.arxiv_2602_04383.exists_pos_beta_parisiPDESol_not_literal`,
  `Papers.arxiv_2602_04383.not_exists_parisiPDESolLiteral_pos_beta`
- `Papers.arxiv_2602_04383.xiLegendre`,
  `Papers.arxiv_2602_04383.xiLegendre_def`,
  `Papers.arxiv_2602_04383.exists_sk_hopfLax_literal_false`,
  `Papers.arxiv_2602_04383.exists_sk_tendsto_paperFreeEnergy_hopfLax_literal_false`
-/

public section

namespace Papers.arxiv_2602_04383

open Filter Finset MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

/-! ### Typographical Note 1: Missing Square Root in $Q^*(\beta, h)$ and $\alpha(q, \beta, h)$
  (Lines 221, 225, 268) -/

section ATFixedPointNote

private lemma tanh_sq_strictMonoOn_Ici :
    StrictMonoOn (fun x : ℝ ↦ Real.tanh x ^ 2) (Set.Ici 0) := by
  have hcont : Continuous (fun x : ℝ ↦ Real.tanh x ^ 2) := by
    have ht : Continuous Real.tanh := by
      rw [show Real.tanh = fun y ↦ Real.sinh y / Real.cosh y from
        funext Real.tanh_eq_sinh_div_cosh]
      exact Real.continuous_sinh.div Real.continuous_cosh fun y ↦ (Real.cosh_pos y).ne'
    exact ht.pow 2
  have hderiv : ∀ x : ℝ,
      HasDerivAt (fun y : ℝ ↦ Real.tanh y ^ 2)
        (2 * Real.tanh x * (1 - Real.tanh x ^ 2)) x := fun x ↦ by
    have ht : HasDerivAt Real.tanh (1 - Real.tanh x ^ 2) x := by
      rw [show Real.tanh = fun y ↦ Real.sinh y / Real.cosh y from
        funext Real.tanh_eq_sinh_div_cosh]
      convert (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) (Real.cosh_pos x).ne' using 1
      rw [div_pow]; field_simp [(Real.cosh_pos x).ne']
    convert (ht.pow 2) using 1
    ring
  refine strictMonoOn_of_deriv_pos (convex_Ici 0) hcont.continuousOn fun x hx ↦ ?_
  rw [(hderiv x).deriv]
  have hxpos : 0 < x := by simpa using hx
  have htpos : 0 < Real.tanh x := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.mpr hxpos) (Real.cosh_pos x)
  have h1 : 0 < 1 - Real.tanh x ^ 2 := sub_pos.mpr (tanh_sq_lt_one x)
  positivity

private lemma integral_tanh_sq_strictMonoOn_Ici :
    StrictMonoOn (fun a : ℝ ↦ ∫ z, Real.tanh (a * z) ^ 2 ∂gaussianReal 0 1) (Set.Ici 0) := by
  intro a ha b hb hab
  have hcont_tanh : Continuous Real.tanh := by
    rw [show Real.tanh = fun y ↦ Real.sinh y / Real.cosh y from
      funext Real.tanh_eq_sinh_div_cosh]
    exact Real.continuous_sinh.div Real.continuous_cosh fun y ↦ (Real.cosh_pos y).ne'
  have hint (c : ℝ) : Integrable (fun z : ℝ ↦ Real.tanh (c * z) ^ 2) (gaussianReal 0 1) :=
    Integrable.of_bound ((hcont_tanh.comp (continuous_const.mul continuous_id)).pow 2
      |>.aestronglyMeasurable) 1 (Eventually.of_forall fun z ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact (tanh_sq_lt_one _).le)
  let g : ℝ → ℝ := fun z ↦ Real.tanh (b * z) ^ 2 - Real.tanh (a * z) ^ 2
  have hg_cont : Continuous g :=
    ((hcont_tanh.comp (continuous_const.mul continuous_id)).pow 2).sub
      ((hcont_tanh.comp (continuous_const.mul continuous_id)).pow 2)
  have hg_nn : ∀ z : ℝ, 0 ≤ g z := fun z ↦ by
    dsimp only [g]
    have heven (x : ℝ) : Real.tanh x ^ 2 = Real.tanh |x| ^ 2 := by
      rcases le_or_gt 0 x with hx | hx
      · rw [abs_of_nonneg hx]
      · rw [abs_of_neg hx, Real.tanh_neg, neg_sq]
    rw [heven (a * z), heven (b * z)]
    have habs : |a * z| ≤ |b * z| := by
      rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      exact mul_le_mul_of_nonneg_right hab.le (abs_nonneg z)
    exact sub_nonneg.mpr (tanh_sq_strictMonoOn_Ici.monotoneOn (abs_nonneg _) (abs_nonneg _) habs)
  have hg_int : Integrable g (gaussianReal 0 1) := (hint b).sub (hint a)
  obtain ⟨z₀, hz₀_mem, hz₀_min⟩ := isCompact_Icc.exists_isMinOn
    (⟨1, le_rfl, by norm_num⟩ : (Set.Icc (1 : ℝ) 2).Nonempty) hg_cont.continuousOn
  have hm_pos : 0 < g z₀ := by
    dsimp only [g]
    have hz₀_pos : 0 < z₀ := by linarith [hz₀_mem.1]
    have ha_nn : 0 ≤ a * z₀ := mul_nonneg ha hz₀_pos.le
    have hb_nn : 0 ≤ b * z₀ := mul_nonneg hb hz₀_pos.le
    have hab_z : a * z₀ < b * z₀ := mul_lt_mul_of_pos_right hab hz₀_pos
    exact sub_pos.mpr (tanh_sq_strictMonoOn_Ici ha_nn hb_nn hab_z)
  let I : Set ℝ := Set.Icc (1 : ℝ) 2
  have hIm : MeasurableSet I := measurableSet_Icc
  have hpt_I : ∀ z : ℝ, I.indicator (fun _ ↦ g z₀) z ≤ g z := by
    intro z
    by_cases hz : z ∈ I
    · simp only [Set.indicator_of_mem hz]
      exact hz₀_min hz
    · simp only [Set.indicator_of_notMem hz]
      exact hg_nn z
  have hint_I : Integrable (I.indicator (fun _ ↦ g z₀)) (gaussianReal 0 1) :=
    (integrable_const (g z₀)).indicator hIm
  have hmono_I := integral_mono hint_I hg_int hpt_I
  rw [integral_indicator hIm, setIntegral_const, smul_eq_mul, mul_comm] at hmono_I
  have hprob_I : 0 < (gaussianReal 0 1).real I := by
    have hmeas_eq :
        (gaussianReal 0 1).real I = ∫ x in I, gaussianPDFReal 0 1 x := by
      have h1 := integral_gaussianReal_eq_integral_smul (μ := 0) (v := 1) one_ne_zero
        (f := I.indicator (fun _ ↦ (1 : ℝ)))
      rw [integral_indicator hIm, setIntegral_const, smul_eq_mul, mul_one] at h1
      rw [h1, ← integral_indicator hIm]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      by_cases hx : x ∈ I <;> simp [hx, smul_eq_mul]
    rw [hmeas_eq]
    have hpdf_ge : ∀ x ∈ I, gaussianPDFReal 0 1 2 ≤ gaussianPDFReal 0 1 x := by
      intro x hx
      simp only [gaussianPDFReal, sub_zero, NNReal.coe_one, mul_one]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      have hx2 : x ^ 2 ≤ (2 : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by linarith [hx.1]) hx.2 2
      linarith
    have hle_vol := setIntegral_mono_on
      (integrableOn_const (C := gaussianPDFReal 0 1 2) (hC := by simp)
        (hs := measure_Icc_lt_top.ne))
      (integrable_gaussianPDFReal 0 1).integrableOn hIm hpdf_ge
    rw [setIntegral_const, Measure.real, Real.volume_Icc, smul_eq_mul,
      ENNReal.toReal_ofReal (by norm_num)] at hle_vol
    have hpdf2_pos : 0 < gaussianPDFReal 0 1 2 := by
      rw [gaussianPDFReal]; positivity
    linarith [show ((2 : ℝ) - 1) * gaussianPDFReal 0 1 2 = gaussianPDFReal 0 1 2 by ring]
  have hpos : 0 < ∫ z, g z ∂gaussianReal 0 1 :=
    lt_of_lt_of_le (mul_pos hm_pos hprob_I) hmono_I
  dsimp only [g] at hpos
  rw [integral_sub (hint b) (hint a)] at hpos
  linarith

private lemma one_sixteenth_lt_integral_tanh_sq :
    (1 / 16 : ℝ) < ∫ z, Real.tanh z ^ 2 ∂gaussianReal 0 1 := by
  have hexp1_gt : (271 / 100 : ℝ) < Real.exp 1 := by
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 6
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.succ_eq_add_one,
      pow_zero, pow_one, Nat.cast_one] at h
    norm_num at h
    linarith
  have hexp1_lt : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
  have hexp_neg1_lt : Real.exp (-1) < 100 / 271 := by
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]
    linarith
  have htanh1_gt : (3 / 4 : ℝ) < Real.tanh 1 := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
    rw [div_div_div_cancel_right₀ (by norm_num : (2 : ℝ) ≠ 0), lt_div_iff₀ (by positivity)]
    linarith
  have htanh1_sq : (1 / 2 : ℝ) ≤ Real.tanh 1 ^ 2 := by
    have h1 : (3 / 4 : ℝ) ^ 2 ≤ Real.tanh 1 ^ 2 :=
      pow_le_pow_left₀ (by norm_num) htanh1_gt.le 2
    linarith [show (1 / 2 : ℝ) ≤ (3 / 4 : ℝ) ^ 2 by norm_num]
  have hcont_tanh : Continuous Real.tanh := by
    rw [show Real.tanh = fun y ↦ Real.sinh y / Real.cosh y from
      funext Real.tanh_eq_sinh_div_cosh]
    exact Real.continuous_sinh.div Real.continuous_cosh fun y ↦ (Real.cosh_pos y).ne'
  have hint_tanh : Integrable (fun z : ℝ ↦ Real.tanh z ^ 2) (gaussianReal 0 1) :=
    Integrable.of_bound ((hcont_tanh.pow 2).aestronglyMeasurable) 1
      (Eventually.of_forall fun z ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact (tanh_sq_lt_one _).le)
  let A : Set ℝ := {z : ℝ | 1 ≤ |z|}
  have hAm : MeasurableSet A := isClosed_le continuous_const continuous_abs |>.measurableSet
  have hpt : ∀ z : ℝ, A.indicator (fun _ ↦ (1 / 2 : ℝ)) z ≤ Real.tanh z ^ 2 := by
    intro z
    by_cases hz : z ∈ A
    · simp only [A, Set.mem_ofPred_eq] at hz
      simp only [Set.indicator_of_mem (show z ∈ A from hz)]
      have heven : Real.tanh z ^ 2 = Real.tanh |z| ^ 2 := by
        rcases le_or_gt 0 z with h0 | h0
        · rw [abs_of_nonneg h0]
        · rw [abs_of_neg h0, Real.tanh_neg, neg_sq]
      rw [heven]
      exact htanh1_sq.trans
        (tanh_sq_strictMonoOn_Ici.monotoneOn (by norm_num) (abs_nonneg z) hz)
    · simp only [A, Set.mem_ofPred_eq, not_le] at hz
      simp only [Set.indicator_of_notMem (show z ∉ A from not_le.mpr hz)]
      exact sq_nonneg _
  have hint_ind : Integrable (A.indicator (fun _ ↦ (1 / 2 : ℝ))) (gaussianReal 0 1) :=
    (integrable_const (1 / 2 : ℝ)).indicator hAm
  have hmono := integral_mono hint_ind hint_tanh hpt
  rw [integral_indicator hAm, setIntegral_const, smul_eq_mul, mul_comm] at hmono
  have hprob_compl : (gaussianReal 0 1).real Aᶜ ≤ 5 / 6 := by
    have hAc : Aᶜ = Set.Ioo (-1 : ℝ) 1 := by ext z; simp [A, abs_lt]
    have hpdf_le : ∀ x : ℝ, gaussianPDFReal 0 1 x ≤ 5 / 12 := fun x ↦ by
      rw [gaussianPDFReal]
      have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
      have hsqrt : (12 / 5 : ℝ) ≤ Real.sqrt (2 * Real.pi * 1) := by
        rw [Real.le_sqrt (by norm_num) (by positivity)]
        norm_num; linarith
      have hexp : Real.exp (-(x - 0) ^ 2 / (2 * 1)) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by norm_num)
      calc (Real.sqrt (2 * Real.pi * 1))⁻¹ * Real.exp (-(x - 0) ^ 2 / (2 * 1))
          ≤ (12 / 5 : ℝ)⁻¹ * 1 := mul_le_mul (inv_anti₀ (by norm_num) hsqrt) hexp
            (Real.exp_pos _).le (by norm_num)
        _ = 5 / 12 := by norm_num
    have hmeas_eq :
        (gaussianReal 0 1).real Aᶜ = ∫ x in Aᶜ, gaussianPDFReal 0 1 x := by
      have h1 := integral_gaussianReal_eq_integral_smul (μ := 0) (v := 1) one_ne_zero
        (f := Aᶜ.indicator (fun _ ↦ (1 : ℝ)))
      rw [integral_indicator hAm.compl, setIntegral_const, smul_eq_mul, mul_one] at h1
      rw [h1, ← integral_indicator hAm.compl]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      by_cases hx : x ∈ Aᶜ <;> simp [hx, smul_eq_mul]
    rw [hmeas_eq, hAc]
    have hle_vol : ∫ x in Set.Ioo (-1 : ℝ) 1, gaussianPDFReal 0 1 x ≤
        ∫ _x in Set.Ioo (-1 : ℝ) 1, (5 / 12 : ℝ) :=
      setIntegral_mono_on (integrable_gaussianPDFReal 0 1).integrableOn
        (integrableOn_const (C := (5 / 12 : ℝ)) (hC := by simp)
          (hs := measure_Ioo_lt_top.ne)) measurableSet_Ioo
        fun x _ ↦ hpdf_le x
    rw [setIntegral_const, Measure.real, Real.volume_Ioo, smul_eq_mul,
      ENNReal.toReal_ofReal (by norm_num)] at hle_vol
    linarith [show ((1 : ℝ) - -1) * (5 / 12 : ℝ) = 5 / 6 by norm_num]
  have hsum_prob : (gaussianReal 0 1).real A + (gaussianReal 0 1).real Aᶜ = 1 := by
    have h := probReal_add_probReal_compl (μ := gaussianReal 0 1) hAm
    simpa using h
  linarith

private lemma not_isMinOn_rsFreeEnergy_one_sk :
    ¬ IsMinOn (fun q : ℝ ↦ rsFreeEnergy skCoeffs q 4 0) (Set.Icc (0 : ℝ) 1) 1 := by
  intro hmin
  have hc := isFiniteNonnegPSpinCoeffs_skCoeffs
  have hxi1 : 0 < xi0 skCoeffs 1 := by simp [xi0_skCoeffs]
  have hd := hasDerivAt_rsFreeEnergy hc hxi1 zero_lt_one (4 : ℝ) (0 : ℝ)
  have hdPos : 0 < (1 / 2) * (4 : ℝ) ^ 2 * xi0SecondDeriv skCoeffs 1 *
      (1 - ∫ z, Real.tanh (0 + 4 * Real.sqrt (xi0Deriv skCoeffs 1) * z) ^ 2
        ∂gaussianReal 0 1) := by
    have hxi2 : 0 < xi0SecondDeriv skCoeffs 1 := by simp [xi0SecondDeriv_skCoeffs]
    have hcont_tanh : Continuous Real.tanh := by
      rw [show Real.tanh = fun y ↦ Real.sinh y / Real.cosh y from
        funext Real.tanh_eq_sinh_div_cosh]
      exact Real.continuous_sinh.div Real.continuous_cosh fun y ↦ (Real.cosh_pos y).ne'
    have hint : Integrable (fun z : ℝ ↦ Real.tanh (4 * z) ^ 2) (gaussianReal 0 1) :=
      Integrable.of_bound ((hcont_tanh.comp (continuous_const.mul continuous_id)).pow 2
        |>.aestronglyMeasurable) 1 (Eventually.of_forall fun z ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact (tanh_sq_lt_one _).le)
    have hsub : 0 < 1 - ∫ z, Real.tanh (4 * z) ^ 2 ∂gaussianReal 0 1 := by
      have h1int : (1 : ℝ) = ∫ _z : ℝ, (1 : ℝ) ∂gaussianReal 0 1 := by simp
      rw [h1int, ← integral_sub (integrable_const (1 : ℝ)) hint]
      refine (integral_pos_iff_support_of_nonneg_ae (Eventually.of_forall fun z ↦ by
        simp only [Pi.zero_apply, Pi.sub_apply]; linarith [tanh_sq_lt_one (4 * z)])
        ((integrable_const (1 : ℝ)).sub hint)).mpr ?_
      have heq : Function.support
          ((fun _ : ℝ ↦ (1 : ℝ)) - fun z : ℝ ↦ Real.tanh (4 * z) ^ 2) = Set.univ := by
        ext z
        simp only [Function.mem_support, Pi.sub_apply, Set.mem_univ, iff_true]
        exact (sub_pos.mpr (tanh_sq_lt_one (4 * z))).ne'
      rw [heq, measure_univ]; norm_num
    simp only [xi0Deriv_skCoeffs, Real.sqrt_one, mul_one, zero_add]
    positivity
  obtain ⟨δ, hδ, hδSub⟩ := Metric.tendsto_nhdsWithin_nhds.mp hd.tendsto_slope_zero
    (((1 / 2) * (4 : ℝ) ^ 2 * xi0SecondDeriv skCoeffs 1 *
      (1 - ∫ z, Real.tanh (0 + 4 * Real.sqrt (xi0Deriv skCoeffs 1) * z) ^ 2
        ∂gaussianReal 0 1)) / 2)
    (half_pos hdPos)
  set t : ℝ := -(min (δ / 2) (1 / 2))
  have htNe : t ≠ 0 := by
    have : 0 < min (δ / 2) (1 / 2) := lt_min (half_pos hδ) (by norm_num)
    linarith
  have htDist : dist t 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos (lt_min (half_pos hδ) (by norm_num))]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
  have hdistSlope := abs_lt.mp (hδSub htNe htDist)
  have htNeg : t < 0 := by
    have : 0 < min (δ / 2) (1 / 2) := lt_min (half_pos hδ) (by norm_num)
    linarith
  have htInvNeg : t⁻¹ < 0 := inv_lt_zero.mpr htNeg
  rw [smul_eq_mul] at hdistSlope
  have hposSlope : 0 < t⁻¹ * (rsFreeEnergy skCoeffs (1 + t) 4 0 - rsFreeEnergy skCoeffs 1 4 0) := by
    linarith
  have hlt1 : rsFreeEnergy skCoeffs (1 + t) 4 0 < rsFreeEnergy skCoeffs 1 4 0 := by
    by_contra hle; push Not at hle
    exact lt_irrefl _ (lt_of_lt_of_le hposSlope
      (mul_nonpos_of_nonpos_of_nonneg htInvNeg.le (sub_nonneg.mpr hle)))
  have hmem : 1 + t ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨?_, by linarith⟩
    have : min (δ / 2) (1 / 2) ≤ 1 / 2 := min_le_right _ _
    linarith
  linarith [show rsFreeEnergy skCoeffs 1 4 0 ≤ rsFreeEnergy skCoeffs (1 + t) 4 0 from hmin hmem]

/-- **Formalization-note counterexample (`The_generalized_AT-line.tex`, lines 221, 225, and 268)**:
for the Sherrington–Kirkpatrick model `skCoeffs` ($\xi_0(r) = \frac{1}{2}r^2$) at $\beta = 4$,
$h = 0$, any global minimizer $q^* \in [0, 1]$ of $q \mapsto \mathcal{P}(\delta_q; \xi_0, \beta, h)$
belongs to the square-rooted fixed-point set `atFixedPoints` but fails to belong to the literal
un-square-rooted fixed-point set `atFixedPointsLiteral`. -/
theorem exists_sk_rsMinimizer_not_mem_atFixedPointsLiteral :
    ∃ (qStar : ℝ) (hqStar : qStar ∈ Set.Icc (0 : ℝ) 1),
      (∀ q : ℝ, ∀ hq : q ∈ Set.Icc (0 : ℝ) 1,
        paperParisiFunctional skCoeffs 4 0 (parisiDirac qStar hqStar) ≤
          paperParisiFunctional skCoeffs 4 0 (parisiDirac q hq)) ∧
      qStar ∈ atFixedPoints skCoeffs 4 0 ∧
      qStar ∉ atFixedPointsLiteral skCoeffs 4 0 := by
  have hc := isFiniteNonnegPSpinCoeffs_skCoeffs
  have hxi1 : 0 < xi0 skCoeffs 1 := by simp [xi0_skCoeffs]
  have hcont : Continuous (fun q : ℝ ↦ rsFreeEnergy skCoeffs q 4 0) :=
    (continuous_rsFreeEnergy hc).comp
      (continuous_id.prodMk (continuous_const.prodMk continuous_const))
  obtain ⟨qStar, hqStar, hmin⟩ :=
    isCompact_Icc.exists_isMinOn ⟨0, le_rfl, zero_le_one⟩ hcont.continuousOn
  have hq_ne_one : qStar ≠ 1 := fun h1 ↦ not_isMinOn_rsFreeEnergy_one_sk (h1 ▸ hmin)
  have hq_ne_zero : qStar ≠ 0 := by
    intro h0
    have hle : rsFreeEnergy skCoeffs qStar 4 0 ≤ rsFreeEnergy skCoeffs (1 / 100) 4 0 :=
      hmin (⟨by norm_num, by norm_num⟩ : (1 / 100 : ℝ) ∈ Set.Icc 0 1)
    rw [h0] at hle
    have hbd := integral_log_cosh_sqrt_sub_le (8 * (1 / 100 : ℝ)) (by norm_num)
    have hsqrt_eq : Real.sqrt (2 * (8 * (1 / 100 : ℝ))) = 4 * Real.sqrt (1 / 100 : ℝ) := by
      rw [show 2 * (8 * (1 / 100 : ℝ)) = 4 ^ 2 * (1 / 100 : ℝ) by norm_num,
        Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    rw [hsqrt_eq] at hbd
    have hrs0 : rsFreeEnergy skCoeffs 0 4 0 = 4 := by
      simp only [rsFreeEnergy_zero_right, xi0_skCoeffs, Real.cosh_zero, Real.log_one]
      norm_num
    have hrs1 : rsFreeEnergy skCoeffs (1 / 100) 4 0 =
        (∫ z, Real.log (Real.cosh (4 * Real.sqrt (1 / 100 : ℝ) * z)) ∂gaussianReal 0 1) +
          8 * (1 / 2 - (1 / 100 : ℝ) ^ 2 / 2 - (1 - 1 / 100) * (1 / 100)) := by
      rw [rsFreeEnergy_def, xi0_skCoeffs, xi0_skCoeffs, xi0Deriv_skCoeffs]
      norm_num
    linarith
  have hq_pos : 0 < qStar := lt_of_le_of_ne hqStar.1 hq_ne_zero.symm
  have hfp : qStar ∈ atFixedPoints skCoeffs 4 0 :=
    isMinOn_rsFreeEnergy_mem_atFixedPoints hc hxi1 (by norm_num : (4 : ℝ) ≠ 0) 0 hqStar hmin
  refine ⟨qStar, hqStar, ?_, hfp, ?_⟩
  · intro q hq
    rw [paperParisiFunctional_parisiDirac_eq_rsFreeEnergy hc hqStar 4 0,
      paperParisiFunctional_parisiDirac_eq_rsFreeEnergy hc hq 4 0]
    exact hmin hq
  · intro hlit
    rw [mem_atFixedPoints_iff, xiDeriv_eq_sq_mul_xi0Deriv, xi0Deriv_skCoeffs] at hfp
    rw [mem_atFixedPointsLiteral_iff, xiDeriv_eq_sq_mul_xi0Deriv, xi0Deriv_skCoeffs] at hlit
    simp only [add_zero] at hfp hlit
    have hsqrt_eq : Real.sqrt (4 ^ 2 * qStar) = 4 * Real.sqrt qStar := by
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    rw [hsqrt_eq] at hfp
    rcases lt_trichotomy qStar (1 / 16) with hlt16 | rfl | hgt16
    · have ha_lt : 4 ^ 2 * qStar < 4 * Real.sqrt qStar := by
        have h1 : Real.sqrt qStar < 1 / 4 := by
          rw [Real.sqrt_lt' (by norm_num)]; linarith
        have h2 : qStar = Real.sqrt qStar ^ 2 := (Real.sq_sqrt hq_pos.le).symm
        nlinarith [Real.sqrt_pos.mpr hq_pos]
      have hint_lt := integral_tanh_sq_strictMonoOn_Ici (Set.mem_Ici.mpr (by positivity))
        (Set.mem_Ici.mpr (mul_nonneg (by norm_num) (Real.sqrt_nonneg qStar))) ha_lt
      linarith [hfp.2, hlit.2]
    · have hsqrt16 : Real.sqrt (1 / 16 : ℝ) = 1 / 4 := by
        rw [show (1 / 16 : ℝ) = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [hsqrt16] at hfp
      norm_num at hfp
      linarith [one_sixteenth_lt_integral_tanh_sq]
    · have ha_gt : 4 * Real.sqrt qStar < 4 ^ 2 * qStar := by
        have h1 : 1 / 4 < Real.sqrt qStar := by
          rw [Real.lt_sqrt (by norm_num)]; linarith
        have h2 : qStar = Real.sqrt qStar ^ 2 := (Real.sq_sqrt hq_pos.le).symm
        nlinarith [Real.sqrt_pos.mpr hq_pos]
      have hint_lt := integral_tanh_sq_strictMonoOn_Ici
        (Set.mem_Ici.mpr (mul_nonneg (by norm_num) (Real.sqrt_nonneg qStar)))
        (Set.mem_Ici.mpr (by positivity)) ha_gt
      linarith [hfp.2, hlit.2]

end ATFixedPointNote

/-! ### Typographical Note 2: Omitted $\frac{1}{2}\xi''(r)$ Factor in the Parisi PDE
  (`\label{eq:ParisiPDE}`, Lines 184–186) -/

section ParisiPDENote

/-- Literal Parisi PDE predicate matching lines 184–186 of
`The_generalized_AT-line.tex` on $(r, x) \in (0, 1) \times \mathbb{R}$, where
$\frac{1}{2}\xi''(r)$ multiplies only $\partial_{xx} u$ and is omitted from the nonlinear term
$\mu([0, r])(\partial_x u)^2$. -/
@[expose] def IsPaperParisiPDESolLiteral (c : ℕ → ℝ) (β : ℝ) (μ : ParisiMeasure)
    (u : ℝ → ℝ → ℝ) : Prop :=
  (∀ x : ℝ, u 1 x = Real.log (Real.cosh x)) ∧
    ∀ r ∈ Set.Ioo (0 : ℝ) 1, ∀ x : ℝ,
      DifferentiableAt ℝ (fun s ↦ u s x) r ∧
      DifferentiableAt ℝ (fun y ↦ u r y) x ∧
      DifferentiableAt ℝ (deriv (fun y ↦ u r y)) x ∧
      deriv (fun s ↦ u s x) r +
        (1 / 2) * xiSecondDeriv c β r * deriv (deriv (fun y ↦ u r y)) x +
        parisiCDF μ r * (deriv (fun y ↦ u r y) x) ^ 2 = 0

lemma isPaperParisiPDESolLiteral_def (c : ℕ → ℝ) (β : ℝ) (μ : ParisiMeasure)
    (u : ℝ → ℝ → ℝ) :
    IsPaperParisiPDESolLiteral c β μ u =
      ((∀ x : ℝ, u 1 x = Real.log (Real.cosh x)) ∧
        ∀ r ∈ Set.Ioo (0 : ℝ) 1, ∀ x : ℝ,
          DifferentiableAt ℝ (fun s ↦ u s x) r ∧
          DifferentiableAt ℝ (fun y ↦ u r y) x ∧
          DifferentiableAt ℝ (deriv (fun y ↦ u r y)) x ∧
          deriv (fun s ↦ u s x) r +
            (1 / 2) * xiSecondDeriv c β r * deriv (deriv (fun y ↦ u r y)) x +
            parisiCDF μ r * (deriv (fun y ↦ u r y) x) ^ 2 = 0) :=
  rfl

@[simp, grind =] lemma isPaperParisiPDESolLiteral_iff (c : ℕ → ℝ) (β : ℝ) (μ : ParisiMeasure)
    (u : ℝ → ℝ → ℝ) :
    IsPaperParisiPDESolLiteral c β μ u ↔
      (∀ x : ℝ, u 1 x = Real.log (Real.cosh x)) ∧
        ∀ r ∈ Set.Ioo (0 : ℝ) 1, ∀ x : ℝ,
          DifferentiableAt ℝ (fun s ↦ u s x) r ∧
          DifferentiableAt ℝ (fun y ↦ u r y) x ∧
          DifferentiableAt ℝ (deriv (fun y ↦ u r y)) x ∧
          deriv (fun s ↦ u s x) r +
            (1 / 2) * xiSecondDeriv c β r * deriv (deriv (fun y ↦ u r y)) x +
            parisiCDF μ r * (deriv (fun y ↦ u r y) x) ^ 2 = 0 :=
  Iff.rfl

/-- **Formalization-note counterexample (`The_generalized_AT-line.tex`, lines 184–186)**: at
$\beta = 0$ and $\mu = \delta_0$, the stationary function
$u(r, x) = \log\cosh(x)$ solves the true Parisi PDE `IsPaperParisiPDESol` with
$u(0, h) = \log\cosh(h)$, whereas it fails the literal PDE `IsPaperParisiPDESolLiteral` lacking
the $\frac{1}{2}\xi''(r)$ factor on $\mu([0, r])(\partial_x u)^2$. -/
theorem exists_parisiPDESol_not_literal :
    ∃ (u : ℝ → ℝ → ℝ),
      IsPaperParisiPDESol skCoeffs 0 parisiDiracZero u ∧
      (∀ h : ℝ, u 0 h = Real.log (Real.cosh h)) ∧
      ¬ IsPaperParisiPDESolLiteral skCoeffs 0 parisiDiracZero u := by
  let u : ℝ → ℝ → ℝ := fun _ x ↦ Real.log (Real.cosh x)
  have hlogcosh (x : ℝ) : HasDerivAt (fun y : ℝ ↦ Real.log (Real.cosh y)) (Real.tanh x) x := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact (Real.hasDerivAt_cosh x).log (Real.cosh_pos x).ne'
  have hderiv_eq : deriv (fun y : ℝ ↦ Real.log (Real.cosh y)) = Real.tanh :=
    funext fun x ↦ (hlogcosh x).deriv
  have htanh (x : ℝ) : HasDerivAt Real.tanh (1 - Real.tanh x ^ 2) x := by
    rw [show Real.tanh = fun y ↦ Real.sinh y / Real.cosh y from
      funext Real.tanh_eq_sinh_div_cosh]
    convert (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) (Real.cosh_pos x).ne' using 1
    rw [div_pow]; field_simp [(Real.cosh_pos x).ne']
  refine ⟨u, ?_, fun _ ↦ rfl, ?_⟩
  · rw [isPaperParisiPDESol_iff]
    refine ⟨fun _ ↦ rfl, fun r _ x ↦ ⟨differentiableAt_const _, (hlogcosh x).differentiableAt, ?_,
      ?_⟩⟩
    · dsimp only [u]
      rw [hderiv_eq]
      exact (htanh x).differentiableAt
    · dsimp only [u]
      simp [xiSecondDeriv_zero_left]
  · intro hlit
    rw [isPaperParisiPDESolLiteral_iff] at hlit
    obtain ⟨_, _, _, hpde⟩ :=
      hlit.2 (1 / 2) (⟨by norm_num, by norm_num⟩ : (1 / 2 : ℝ) ∈ Set.Ioo 0 1) 1
    have hcdf : parisiCDF parisiDiracZero (1 / 2) = 1 := by
      rw [← parisiDirac_zero, parisiCDF_parisiDirac (q := 0) ⟨le_rfl, zero_le_one⟩ (1 / 2)]
      split_ifs <;> linarith
    dsimp only [u] at hpde
    rw [deriv_const, zero_add, xiSecondDeriv_zero_left, mul_zero, zero_mul, zero_add,
      hcdf, one_mul, hderiv_eq] at hpde
    have ht1 : 0 < Real.tanh 1 := by
      rw [Real.tanh_eq_sinh_div_cosh]
      exact div_pos (Real.sinh_pos_iff.mpr zero_lt_one) (Real.cosh_pos 1)
    exact (sq_pos_of_pos ht1).ne' hpde

/-- **Formalization-note nonexistence result (`The_generalized_AT-line.tex`, lines 184–187)**:
there is *no* function $u : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$
continuous on $[0, 1]$ in $r$ solving the literal Parisi PDE `IsPaperParisiPDESolLiteral` at
$\beta = 0$, $\mu = \delta_0$ and matching $u(0, h) = \log\cosh(h)$. -/
theorem not_exists_continuous_parisiPDESolLiteral_eq_freeEnergy :
    ¬ ∃ (u : ℝ → ℝ → ℝ),
      IsPaperParisiPDESolLiteral skCoeffs 0 parisiDiracZero u ∧
      (∀ x : ℝ, ContinuousOn (fun r ↦ u r x) (Set.Icc 0 1)) ∧
      (∀ h : ℝ, u 0 h = Real.log (Real.cosh h)) := by
  rintro ⟨u, hlit, hcont, hu0⟩
  rw [isPaperParisiPDESolLiteral_iff] at hlit
  have hcdf_pos : ∀ {r : ℝ}, 0 ≤ r → parisiCDF parisiDiracZero r = 1 := fun {r} hr ↦ by
    rw [← parisiDirac_zero, parisiCDF_parisiDirac (q := 0) ⟨le_rfl, zero_le_one⟩ r]
    simp [hr]
  have hu_eq : ∀ r ∈ Set.Icc (0 : ℝ) 1, ∀ x : ℝ, u r x = Real.log (Real.cosh x) := by
    intro r hr x
    have hanti : AntitoneOn (fun s ↦ u s x) (Set.Icc (0 : ℝ) 1) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc (0 : ℝ) 1) (hcont x) ?_ ?_
      · intro s hs
        rw [interior_Icc] at hs
        exact (hlit.2 s hs x).1.differentiableWithinAt
      · intro s hs
        rw [interior_Icc] at hs
        obtain ⟨_, _, _, hpde⟩ := hlit.2 s hs x
        rw [xiSecondDeriv_zero_left, mul_zero, zero_mul, add_zero,
          hcdf_pos hs.1.le, one_mul] at hpde
        have hsq : deriv (fun t ↦ u t x) s = -(deriv (fun y ↦ u s y) x) ^ 2 := by linarith
        rw [hsq]
        exact neg_nonpos.mpr (sq_nonneg _)
    have hle0 : u r x ≤ u 0 x := hanti ⟨le_rfl, zero_le_one⟩ hr hr.1
    have hge1 : u 1 x ≤ u r x := hanti hr ⟨zero_le_one, le_rfl⟩ hr.2
    rw [hu0 x] at hle0
    rw [hlit.1 x] at hge1
    exact le_antisymm hle0 hge1
  have h12_mem : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  obtain ⟨_, _, _, hpde⟩ := hlit.2 (1 / 2) h12_mem 1
  have hd_time : deriv (fun s ↦ u s 1) (1 / 2) = 0 := by
    have hev : (fun s ↦ u s 1) =ᶠ[𝓝 (1 / 2 : ℝ)] fun _ ↦ Real.log (Real.cosh 1) := by
      filter_upwards [(isOpen_Ioo : IsOpen (Set.Ioo (0 : ℝ) 1)).mem_nhds h12_mem] with s hs
      exact hu_eq s (Set.Ioo_subset_Icc_self hs) 1
    rw [hev.deriv_eq, deriv_const]
  have hd_space : deriv (fun y ↦ u (1 / 2) y) 1 = Real.tanh 1 := by
    have hfun : (fun y ↦ u (1 / 2) y) = fun y ↦ Real.log (Real.cosh y) :=
      funext fun y ↦ hu_eq (1 / 2) (Set.Ioo_subset_Icc_self h12_mem) y
    have hlogcosh : HasDerivAt (fun y : ℝ ↦ Real.log (Real.cosh y)) (Real.tanh 1) 1 := by
      rw [Real.tanh_eq_sinh_div_cosh]
      exact (Real.hasDerivAt_cosh 1).log (Real.cosh_pos 1).ne'
    rw [hfun, hlogcosh.deriv]
  rw [hd_time, zero_add, xiSecondDeriv_zero_left, mul_zero, zero_mul, zero_add,
    hcdf_pos (by norm_num : (0 : ℝ) ≤ 1 / 2), one_mul, hd_space] at hpde
  have ht1 : 0 < Real.tanh 1 := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.mpr zero_lt_one) (Real.cosh_pos 1)
  exact (sq_pos_of_pos ht1).ne' hpde

private lemma integral_Icc_zero_one_sk_parisiDiracZero :
    ∫ s in Set.Icc (0 : ℝ) 1,
      s * xiSecondDeriv skCoeffs 1 s * parisiCDF parisiDiracZero s = 1 / 2 := by
  have hcongr : Set.EqOn
      (fun s : ℝ ↦ s * xiSecondDeriv skCoeffs 1 s * parisiCDF parisiDiracZero s)
      (fun s : ℝ ↦ s) (Set.Icc (0 : ℝ) 1) := by
    intro s hs
    have hxi : xiSecondDeriv skCoeffs 1 s = 1 := by
      rw [xiSecondDeriv_eq_sq_mul_xi0SecondDeriv, xi0SecondDeriv_skCoeffs]
      ring
    have hcdf : parisiCDF parisiDiracZero s = 1 := by
      rw [← parisiDirac_zero, parisiCDF_parisiDirac (q := 0) ⟨le_rfl, zero_le_one⟩ s]
      simp [hs.1]
    dsimp only
    rw [hxi, hcdf, mul_one, mul_one]
  rw [setIntegral_congr_fun measurableSet_Icc hcongr,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one, integral_id]
  norm_num

/-- **Positive-temperature Parisi PDE counterexample (`The_generalized_AT-line.tex`,
lines 155, 184–187)**: at $\beta = 1 > 0$ and $\mu = \delta_0$, the
explicit function $u(r, x) = \log\cosh(x) + \frac{1}{2}(1 - r)$ is globally differentiable
with bounded spatial derivative $|\partial_x u| \le 1$, solves the repaired Parisi PDE
`IsPaperParisiPDESol`, reproduces $\mathcal{P}(\delta_0; \xi_0, 1, h)$ via
`\label{eq:ParisiFunctional}`, and fails the literal PDE `IsPaperParisiPDESolLiteral`. -/
theorem exists_pos_beta_parisiPDESol_not_literal :
    ∃ (β : ℝ) (u : ℝ → ℝ → ℝ),
      0 < β ∧
      Differentiable ℝ (fun p : ℝ × ℝ ↦ u p.1 p.2) ∧
      (∀ r x : ℝ, |deriv (fun y ↦ u r y) x| ≤ 1) ∧
      IsPaperParisiPDESol skCoeffs β parisiDiracZero u ∧
      (∀ h : ℝ,
        u 0 h - (1 / 2) * (∫ s in Set.Icc (0 : ℝ) 1,
          s * xiSecondDeriv skCoeffs β s * parisiCDF parisiDiracZero s) =
          paperParisiFunctional skCoeffs β h parisiDiracZero) ∧
      ¬ IsPaperParisiPDESolLiteral skCoeffs β parisiDiracZero u := by
  let u : ℝ → ℝ → ℝ := fun r x ↦ Real.log (Real.cosh x) + (1 / 2) * (1 - r)
  have hdx (r x : ℝ) : HasDerivAt (fun y : ℝ ↦ u r y) (Real.tanh x) x := by
    have hlogcosh : HasDerivAt (fun y : ℝ ↦ Real.log (Real.cosh y)) (Real.tanh x) x := by
      rw [Real.tanh_eq_sinh_div_cosh]
      exact (Real.hasDerivAt_cosh x).log (Real.cosh_pos x).ne'
    simpa [u] using hlogcosh.add_const ((1 / 2 : ℝ) * (1 - r))
  have hdx_eq (r : ℝ) : deriv (fun y ↦ u r y) = Real.tanh :=
    funext fun x ↦ (hdx r x).deriv
  have hdr (r x : ℝ) : HasDerivAt (fun s : ℝ ↦ u s x) (-(1 / 2)) r := by
    have hlin : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * (1 - s)) (-(1 / 2)) r :=
      (((hasDerivAt_const r (1 : ℝ)).sub (hasDerivAt_id r)).const_mul (1 / 2 : ℝ)).congr_deriv
        (by ring)
    simpa [u] using hlin.const_add (Real.log (Real.cosh x))
  have htanh (x : ℝ) : HasDerivAt Real.tanh (1 - Real.tanh x ^ 2) x := by
    rw [show Real.tanh = fun y ↦ Real.sinh y / Real.cosh y from
      funext Real.tanh_eq_sinh_div_cosh]
    convert (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) (Real.cosh_pos x).ne' using 1
    rw [div_pow]
    field_simp [(Real.cosh_pos x).ne']
  have hcdf_nn : ∀ {r : ℝ}, 0 ≤ r → parisiCDF parisiDiracZero r = 1 := fun {r} hr ↦ by
    rw [← parisiDirac_zero, parisiCDF_parisiDirac (q := 0) ⟨le_rfl, zero_le_one⟩ r]
    simp [hr]
  have hxi2 : ∀ r : ℝ, xiSecondDeriv skCoeffs 1 r = 1 := fun r ↦ by
    rw [xiSecondDeriv_eq_sq_mul_xi0SecondDeriv, xi0SecondDeriv_skCoeffs]
    ring
  refine ⟨1, u, zero_lt_one, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 : Differentiable ℝ (fun p : ℝ × ℝ ↦ Real.log (Real.cosh p.2)) :=
      (Real.differentiable_cosh.comp differentiable_snd).log fun p ↦ (Real.cosh_pos p.2).ne'
    have h2 : Differentiable ℝ (fun p : ℝ × ℝ ↦ (1 / 2 : ℝ) * (1 - p.1)) :=
      ((differentiable_const (1 : ℝ)).sub differentiable_fst).const_mul (1 / 2 : ℝ)
    exact h1.add h2
  · intro r x
    rw [hdx_eq r]
    have hsq : Real.tanh x ^ 2 < 1 := tanh_sq_lt_one x
    nlinarith [abs_nonneg (Real.tanh x), sq_abs (Real.tanh x)]
  · rw [isPaperParisiPDESol_iff]
    refine ⟨fun x ↦ by dsimp only [u]; ring, fun r hr x ↦ ?_⟩
    refine ⟨(hdr r x).differentiableAt, (hdx r x).differentiableAt, ?_, ?_⟩
    · rw [hdx_eq r]
      exact (htanh x).differentiableAt
    · rw [(hdr r x).deriv, hdx_eq r, (htanh x).deriv, hxi2 r, hcdf_nn hr.1]
      ring
  · intro h
    rw [integral_Icc_zero_one_sk_parisiDiracZero,
      paperParisiFunctional_diracZero isFiniteNonnegPSpinCoeffs_skCoeffs, xi_eq_sq_mul_xi0,
      xi0_skCoeffs]
    dsimp only [u]
    ring
  · intro hlit
    rw [isPaperParisiPDESolLiteral_iff] at hlit
    have h12_mem : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    obtain ⟨_, _, _, hpde⟩ := hlit.2 (1 / 2) h12_mem 1
    rw [(hdr (1 / 2) 1).deriv, hdx_eq (1 / 2), (htanh 1).deriv, hxi2 (1 / 2),
      hcdf_nn (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hpde
    have ht1 : 0 < Real.tanh 1 := by
      rw [Real.tanh_eq_sinh_div_cosh]
      exact div_pos (Real.sinh_pos_iff.mpr zero_lt_one) (Real.cosh_pos 1)
    have hpos : 0 < (1 / 2 : ℝ) * Real.tanh 1 ^ 2 := by positivity
    linarith

private lemma deriv_nonneg_of_isMinOn_Icc_left {f : ℝ → ℝ} {a b x₀ d : ℝ}
    (hx₀ : x₀ ∈ Set.Icc a b) (hlt : x₀ < b) (hmin : IsMinOn f (Set.Icc a b) x₀)
    (hd : HasDerivAt f d x₀) : 0 ≤ d := by
  by_contra hneg
  push Not at hneg
  obtain ⟨δ, hδ, hδ_sub⟩ :=
    Metric.tendsto_nhdsWithin_nhds.mp hd.tendsto_slope_zero (-d / 2) (by linarith)
  set t : ℝ := min (δ / 2) ((b - x₀) / 2)
  have ht_pos : 0 < t := lt_min (half_pos hδ) (half_pos (sub_pos.mpr hlt))
  have ht_dist : dist t 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
  have hslope := abs_lt.mp (hδ_sub ht_pos.ne' ht_dist)
  rw [smul_eq_mul] at hslope
  have hmem : x₀ + t ∈ Set.Icc a b := by
    refine ⟨by linarith [hx₀.1], ?_⟩
    have ht_le : t ≤ (b - x₀) / 2 := min_le_right _ _
    linarith
  have hge : f x₀ ≤ f (x₀ + t) := hmin hmem
  have hneg_slope : t⁻¹ * (f (x₀ + t) - f x₀) < 0 := by linarith
  have hnonneg_slope : 0 ≤ t⁻¹ * (f (x₀ + t) - f x₀) :=
    mul_nonneg (inv_nonneg.mpr ht_pos.le) (sub_nonneg.mpr hge)
  linarith

private lemma second_deriv_nonneg_of_isLocalMin {f : ℝ → ℝ} {x₀ d₂ : ℝ}
    (hmin : IsLocalMin f x₀) (hf : Differentiable ℝ f) (hd₂ : HasDerivAt (deriv f) d₂ x₀) :
    0 ≤ d₂ := by
  by_contra hneg
  push Not at hneg
  have hd1 : deriv f x₀ = 0 := hmin.deriv_eq_zero
  obtain ⟨δ₁, hδ₁, hδ₁_sub⟩ := Metric.eventually_nhds_iff.mp hmin
  obtain ⟨δ₂, hδ₂, hδ₂_sub⟩ :=
    Metric.tendsto_nhdsWithin_nhds.mp hd₂.tendsto_slope_zero (-d₂ / 2) (by linarith)
  set t : ℝ := min (δ₁ / 2) (δ₂ / 2)
  have ht_pos : 0 < t := lt_min (half_pos hδ₁) (half_pos hδ₂)
  have hmem_x : dist (x₀ + t) x₀ < δ₁ := by
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos ht_pos]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ₁)
  have hf_le : f x₀ ≤ f (x₀ + t) := hδ₁_sub hmem_x
  have hlt : x₀ < x₀ + t := by linarith
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f (deriv f) hlt
    hf.continuous.continuousOn fun x _ ↦ (hf x).hasDerivAt
  have hct_pos : 0 < c - x₀ := sub_pos.mpr hc.1
  have hct_dist : dist (c - x₀) 0 < δ₂ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hct_pos]
    have ht_le : t ≤ δ₂ / 2 := min_le_right _ _
    linarith [hc.2, half_lt_self hδ₂]
  have hbd := abs_lt.mp (hδ₂_sub hct_pos.ne' hct_dist)
  rw [smul_eq_mul, add_sub_cancel, hd1, sub_zero] at hbd
  have hinv_neg : (c - x₀)⁻¹ * deriv f c < 0 := by linarith
  have hder_neg : deriv f c < 0 := by
    calc deriv f c = (c - x₀) * ((c - x₀)⁻¹ * deriv f c) := by
          rw [← mul_assoc, mul_inv_cancel₀ hct_pos.ne', one_mul]
      _ < 0 := mul_neg_of_pos_of_neg hct_pos hinv_neg
  have hslope_nn : 0 ≤ deriv f c := by
    rw [hslope, add_sub_cancel_left]
    exact div_nonneg (sub_nonneg.mpr hf_le) ht_pos.le
  linarith

private lemma cosh_sq_eq_half_one_add_cosh_two (x : ℝ) :
    Real.cosh x ^ 2 = 1 / 2 + (1 / 2) * Real.cosh (2 * x) := by
  have h1 : Real.exp x ^ 2 = Real.exp (2 * x) := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  have h2 : Real.exp (-x) ^ 2 = Real.exp (-(2 * x)) := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  have h3 : Real.exp x * Real.exp (-x) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [Real.cosh_eq, Real.cosh_eq]
  calc ((Real.exp x + Real.exp (-x)) / 2) ^ 2
      = (Real.exp x ^ 2 + 2 * (Real.exp x * Real.exp (-x)) + Real.exp (-x) ^ 2) / 4 := by ring
    _ = (Real.exp (2 * x) + 2 * 1 + Real.exp (-(2 * x))) / 4 := by rw [h1, h2, h3]
    _ = 1 / 2 + (1 / 2) * ((Real.exp (2 * x) + Real.exp (-(2 * x))) / 2) := by ring

/-- **Positive-temperature Parisi PDE nonexistence result (`The_generalized_AT-line.tex`,
lines 155, 184–187)**: at $\beta = 1 > 0$ and $\mu = \delta_0$,
there is *no* globally differentiable function $u : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$
with uniformly bounded spatial derivative $\partial_x u$ on $[0, 1] \times \mathbb{R}$ solving
the literal Parisi PDE `IsPaperParisiPDESolLiteral` and reproducing the limiting zero-field
free energy `paperParisiInf skCoeffs 1 0`. -/
theorem not_exists_parisiPDESolLiteral_pos_beta :
    ¬ ∃ (u : ℝ → ℝ → ℝ),
      Differentiable ℝ (fun p : ℝ × ℝ ↦ u p.1 p.2) ∧
      (∃ C : ℝ, ∀ r ∈ Set.Icc (0 : ℝ) 1, ∀ x : ℝ, |deriv (fun y ↦ u r y) x| ≤ C) ∧
      IsPaperParisiPDESolLiteral skCoeffs 1 parisiDiracZero u ∧
      u 0 0 - (1 / 2) * (∫ s in Set.Icc (0 : ℝ) 1,
        s * xiSecondDeriv skCoeffs 1 s * parisiCDF parisiDiracZero s) =
        paperParisiInf skCoeffs 1 0 := by
  rintro ⟨u, hu_diff, _, hu_lit, hu_val⟩
  rw [isPaperParisiPDESolLiteral_iff] at hu_lit
  let v : ℝ → ℝ → ℝ := fun r x ↦ Real.exp (2 * u r x)
  let w : ℝ → ℝ → ℝ := fun r x ↦
    1 / 2 + (1 / 2) * Real.exp (2 * (1 - r)) * Real.cosh (2 * x)
  let Φ : ℝ → ℝ → ℝ := fun r x ↦
    Real.exp (9 * (1 - r) / 2) * Real.cosh (3 * x)
  let H : ℝ → ℝ → ℝ → ℝ → ℝ := fun ε δ r x ↦
    v r x - w r x + ε * Φ r x + δ * (1 - r)
  have hH_cont (ε δ : ℝ) : Continuous (fun p : ℝ × ℝ ↦ H ε δ p.1 p.2) := by
    have hv : Continuous (fun p : ℝ × ℝ ↦ v p.1 p.2) :=
      Real.continuous_exp.comp (continuous_const.mul hu_diff.continuous)
    have hw : Continuous (fun p : ℝ × ℝ ↦ w p.1 p.2) :=
      continuous_const.add ((continuous_const.mul
        (Real.continuous_exp.comp (continuous_const.mul
          (continuous_const.sub continuous_fst)))).mul
        (Real.continuous_cosh.comp (continuous_const.mul continuous_snd)))
    have hΦ : Continuous (fun p : ℝ × ℝ ↦ Φ p.1 p.2) :=
      (Real.continuous_exp.comp ((continuous_const.mul
        (continuous_const.sub continuous_fst)).div_const 2)).mul
        (Real.continuous_cosh.comp (continuous_const.mul continuous_snd))
    have hδt : Continuous (fun p : ℝ × ℝ ↦ δ * (1 - p.1)) :=
      continuous_const.mul (continuous_const.sub continuous_fst)
    exact ((hv.sub hw).add (continuous_const.mul hΦ)).add hδt
  have hv_one (x : ℝ) : v 1 x = Real.cosh x ^ 2 := by
    dsimp only [v]
    rw [hu_lit.1 x, show 2 * Real.log (Real.cosh x) =
        Real.log (Real.cosh x) + Real.log (Real.cosh x) by ring,
      Real.exp_add, Real.exp_log (Real.cosh_pos x), sq]
  have hw_one (x : ℝ) : w 1 x = Real.cosh x ^ 2 := by
    dsimp only [w]
    rw [sub_self, mul_zero, Real.exp_zero, mul_one, cosh_sq_eq_half_one_add_cosh_two]
  have hH_one {ε : ℝ} (hε : 0 < ε) (δ x : ℝ) : 0 < H ε δ 1 x := by
    have hΦ1 : Φ 1 x = Real.cosh (3 * x) := by
      dsimp only [Φ]
      simp
    have hcosh : 1 ≤ Real.cosh (3 * x) := Real.one_le_cosh (3 * x)
    have hEq : H ε δ 1 x = ε * Real.cosh (3 * x) := by
      dsimp only [H]
      rw [hv_one x, hw_one x, hΦ1]
      ring
    rw [hEq]
    positivity
  have hH_large {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) {r x : ℝ}
      (hr : r ∈ Set.Icc (0 : ℝ) 1) (hx : (1 + Real.exp 2) / ε + 1 ≤ |x|) :
      0 < H ε δ r x := by
    have hv_pos : 0 < v r x := Real.exp_pos _
    have hδ_nn : 0 ≤ δ * (1 - r) := mul_nonneg hδ.le (sub_nonneg.mpr hr.2)
    have hΦ_ge : Real.exp (3 * |x|) / 2 ≤ Φ r x := by
      dsimp only [Φ]
      have h1 : 1 ≤ Real.exp (9 * (1 - r) / 2) :=
        Real.one_le_exp (by linarith [hr.1, hr.2])
      have h2 : Real.exp (3 * |x|) / 2 ≤ Real.cosh (3 * x) := by
        rw [← Real.cosh_abs (3 * x), abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3),
          Real.cosh_eq]
        linarith [Real.exp_pos (-(3 * |x|))]
      nlinarith [Real.exp_pos (3 * |x|)]
    have hw_le : w r x ≤ ((1 + Real.exp 2) / 2) * Real.exp (2 * |x|) := by
      dsimp only [w]
      have hexp_r : Real.exp (2 * (1 - r)) ≤ Real.exp 2 :=
        Real.exp_le_exp.mpr (by linarith [hr.1, hr.2])
      have hcosh2 : Real.cosh (2 * x) ≤ Real.exp (2 * |x|) := by
        rw [← Real.cosh_abs (2 * x), abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
          Real.cosh_eq]
        have hneg : Real.exp (-(2 * |x|)) ≤ Real.exp (2 * |x|) :=
          Real.exp_le_exp.mpr (by linarith [abs_nonneg x])
        linarith
      have h1_le : 1 ≤ Real.exp (2 * |x|) := Real.one_le_exp (by positivity)
      have hmul : Real.exp (2 * (1 - r)) * Real.cosh (2 * x) ≤
          Real.exp 2 * Real.exp (2 * |x|) :=
        mul_le_mul hexp_r hcosh2 (Real.cosh_pos _).le (Real.exp_pos 2).le
      linarith
    have hexp_split : Real.exp (3 * |x|) = Real.exp |x| * Real.exp (2 * |x|) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hexp_gt : (1 + Real.exp 2) / ε < Real.exp |x| := by
      have hlin : |x| + 1 ≤ Real.exp |x| := Real.add_one_le_exp |x|
      linarith
    have hmul_gt :
        ((1 + Real.exp 2) / 2) * Real.exp (2 * |x|) <
          (ε / 2) * (Real.exp |x| * Real.exp (2 * |x|)) := by
      have h1 : (1 + Real.exp 2) / 2 < (ε / 2) * Real.exp |x| := by
        have hlt := mul_lt_mul_of_pos_left hexp_gt (half_pos hε)
        have hid : (ε / 2) * ((1 + Real.exp 2) / ε) = (1 + Real.exp 2) / 2 := by
          field_simp [hε.ne']
        linarith
      have hmul2 := mul_lt_mul_of_pos_right h1 (Real.exp_pos (2 * |x|))
      linarith [show (ε / 2) * Real.exp |x| * Real.exp (2 * |x|) =
        (ε / 2) * (Real.exp |x| * Real.exp (2 * |x|)) by ring]
    have hmain : w r x < ε * Φ r x := by
      calc w r x ≤ ((1 + Real.exp 2) / 2) * Real.exp (2 * |x|) := hw_le
        _ < (ε / 2) * (Real.exp |x| * Real.exp (2 * |x|)) := hmul_gt
        _ = ε * (Real.exp (3 * |x|) / 2) := by rw [hexp_split]; ring
        _ ≤ ε * Φ r x := mul_le_mul_of_nonneg_left hΦ_ge hε.le
    dsimp only [H]
    linarith
  have hH_pde : ∀ {ε δ r₀ x₀ : ℝ}, r₀ ∈ Set.Ioo (0 : ℝ) 1 →
      HasDerivAt (fun s ↦ H ε δ s x₀) (deriv (fun s ↦ H ε δ s x₀) r₀) r₀ ∧
      Differentiable ℝ (fun y ↦ H ε δ r₀ y) ∧
      HasDerivAt (deriv (fun y ↦ H ε δ r₀ y))
        (deriv (deriv (fun y ↦ H ε δ r₀ y)) x₀) x₀ ∧
      deriv (fun s ↦ H ε δ s x₀) r₀ +
        (1 / 2) * deriv (deriv (fun y ↦ H ε δ r₀ y)) x₀ = -δ := by
    intro ε δ r₀ x₀ hr₀
    obtain ⟨hur, _, _, hpde⟩ := hu_lit.2 r₀ hr₀ x₀
    have hux_all : ∀ y : ℝ, DifferentiableAt ℝ (fun z ↦ u r₀ z) y := fun y ↦
      (hu_lit.2 r₀ hr₀ y).2.1
    have huxx : DifferentiableAt ℝ (deriv (fun y ↦ u r₀ y)) x₀ :=
      (hu_lit.2 r₀ hr₀ x₀).2.2.1
    have hv_r : HasDerivAt (fun s ↦ v s x₀)
        (2 * deriv (fun s ↦ u s x₀) r₀ * v r₀ x₀) r₀ := by
      dsimp only [v]
      exact ((hur.hasDerivAt.const_mul 2).exp).congr_deriv (by ring)
    have hv_x (y : ℝ) : HasDerivAt (fun z ↦ v r₀ z)
        (2 * deriv (fun z ↦ u r₀ z) y * v r₀ y) y := by
      dsimp only [v]
      exact (((hux_all y).hasDerivAt.const_mul 2).exp).congr_deriv (by ring)
    have hv_x_eq : deriv (fun z ↦ v r₀ z) =
        fun y ↦ 2 * deriv (fun z ↦ u r₀ z) y * v r₀ y :=
      funext fun y ↦ (hv_x y).deriv
    have hv_xx : HasDerivAt (deriv (fun z ↦ v r₀ z))
        ((2 * deriv (deriv (fun z ↦ u r₀ z)) x₀ +
          4 * (deriv (fun z ↦ u r₀ z) x₀) ^ 2) * v r₀ x₀) x₀ := by
      rw [hv_x_eq]
      exact ((huxx.hasDerivAt.const_mul 2).mul (hv_x x₀)).congr_deriv (by ring)
    have hw_r : HasDerivAt (fun s ↦ w s x₀)
        (-Real.exp (2 * (1 - r₀)) * Real.cosh (2 * x₀)) r₀ := by
      dsimp only [w]
      have hlin : HasDerivAt (fun s : ℝ ↦ 2 * (1 - s)) (-2) r₀ :=
        (((hasDerivAt_const r₀ (1 : ℝ)).sub (hasDerivAt_id r₀)).const_mul 2).congr_deriv (by ring)
      exact (((hlin.exp.const_mul (1 / 2 : ℝ)).mul_const (Real.cosh (2 * x₀))).const_add
        (1 / 2 : ℝ)).congr_deriv (by ring)
    have hw_x (y : ℝ) : HasDerivAt (fun z ↦ w r₀ z)
        (Real.exp (2 * (1 - r₀)) * Real.sinh (2 * y)) y := by
      dsimp only [w]
      have hc : HasDerivAt (fun z : ℝ ↦ Real.cosh (2 * z)) (2 * Real.sinh (2 * y)) y :=
        ((Real.hasDerivAt_cosh (2 * y)).comp y ((hasDerivAt_id y).const_mul 2)).congr_deriv
          (by ring)
      exact ((hc.const_mul ((1 / 2 : ℝ) * Real.exp (2 * (1 - r₀)))).const_add
        (1 / 2 : ℝ)).congr_deriv (by ring)
    have hw_x_eq : deriv (fun z ↦ w r₀ z) =
        fun y ↦ Real.exp (2 * (1 - r₀)) * Real.sinh (2 * y) :=
      funext fun y ↦ (hw_x y).deriv
    have hw_xx : HasDerivAt (deriv (fun z ↦ w r₀ z))
        (2 * Real.exp (2 * (1 - r₀)) * Real.cosh (2 * x₀)) x₀ := by
      rw [hw_x_eq]
      have hs : HasDerivAt (fun z : ℝ ↦ Real.sinh (2 * z)) (2 * Real.cosh (2 * x₀)) x₀ :=
        ((Real.hasDerivAt_sinh (2 * x₀)).comp x₀ ((hasDerivAt_id x₀).const_mul 2)).congr_deriv
          (by ring)
      exact (hs.const_mul (Real.exp (2 * (1 - r₀)))).congr_deriv (by ring)
    have hΦ_r : HasDerivAt (fun s ↦ Φ s x₀)
        (-(9 / 2) * Real.exp (9 * (1 - r₀) / 2) * Real.cosh (3 * x₀)) r₀ := by
      dsimp only [Φ]
      have hlin : HasDerivAt (fun s : ℝ ↦ 9 * (1 - s) / 2) (-(9 / 2)) r₀ :=
        ((((hasDerivAt_const r₀ (1 : ℝ)).sub (hasDerivAt_id r₀)).const_mul 9).div_const
          2).congr_deriv (by ring)
      exact (hlin.exp.mul_const (Real.cosh (3 * x₀))).congr_deriv (by ring)
    have hΦ_x (y : ℝ) : HasDerivAt (fun z ↦ Φ r₀ z)
        (3 * Real.exp (9 * (1 - r₀) / 2) * Real.sinh (3 * y)) y := by
      dsimp only [Φ]
      have hc : HasDerivAt (fun z : ℝ ↦ Real.cosh (3 * z)) (3 * Real.sinh (3 * y)) y :=
        ((Real.hasDerivAt_cosh (3 * y)).comp y ((hasDerivAt_id y).const_mul 3)).congr_deriv
          (by ring)
      exact (hc.const_mul (Real.exp (9 * (1 - r₀) / 2))).congr_deriv (by ring)
    have hΦ_x_eq : deriv (fun z ↦ Φ r₀ z) =
        fun y ↦ 3 * Real.exp (9 * (1 - r₀) / 2) * Real.sinh (3 * y) :=
      funext fun y ↦ (hΦ_x y).deriv
    have hΦ_xx : HasDerivAt (deriv (fun z ↦ Φ r₀ z))
        (9 * Real.exp (9 * (1 - r₀) / 2) * Real.cosh (3 * x₀)) x₀ := by
      rw [hΦ_x_eq]
      have hs : HasDerivAt (fun z : ℝ ↦ Real.sinh (3 * z)) (3 * Real.cosh (3 * x₀)) x₀ :=
        ((Real.hasDerivAt_sinh (3 * x₀)).comp x₀ ((hasDerivAt_id x₀).const_mul 3)).congr_deriv
          (by ring)
      exact (hs.const_mul (3 * Real.exp (9 * (1 - r₀) / 2))).congr_deriv (by ring)
    have hδ_r : HasDerivAt (fun s : ℝ ↦ δ * (1 - s)) (-δ) r₀ :=
      (((hasDerivAt_const r₀ (1 : ℝ)).sub (hasDerivAt_id r₀)).const_mul δ).congr_deriv (by ring)
    have hH_r : HasDerivAt (fun s ↦ H ε δ s x₀)
        (2 * deriv (fun s ↦ u s x₀) r₀ * v r₀ x₀ -
          (-Real.exp (2 * (1 - r₀)) * Real.cosh (2 * x₀)) +
          ε * (-(9 / 2) * Real.exp (9 * (1 - r₀) / 2) * Real.cosh (3 * x₀)) + -δ) r₀ := by
      dsimp only [H]
      exact ((hv_r.sub hw_r).add (hΦ_r.const_mul ε)).add hδ_r
    have hH_x (y : ℝ) : HasDerivAt (fun z ↦ H ε δ r₀ z)
        (deriv (fun z ↦ v r₀ z) y - deriv (fun z ↦ w r₀ z) y +
          ε * deriv (fun z ↦ Φ r₀ z) y) y := by
      dsimp only [H]
      rw [(hv_x y).deriv, (hw_x y).deriv, (hΦ_x y).deriv]
      exact (((hv_x y).sub (hw_x y)).add ((hΦ_x y).const_mul ε)).add_const (δ * (1 - r₀))
    have hH_x_eq : deriv (fun z ↦ H ε δ r₀ z) =
        fun y ↦ deriv (fun z ↦ v r₀ z) y - deriv (fun z ↦ w r₀ z) y +
          ε * deriv (fun z ↦ Φ r₀ z) y :=
      funext fun y ↦ (hH_x y).deriv
    have hH_xx : HasDerivAt (deriv (fun z ↦ H ε δ r₀ z))
        ((2 * deriv (deriv (fun z ↦ u r₀ z)) x₀ +
          4 * (deriv (fun z ↦ u r₀ z) x₀) ^ 2) * v r₀ x₀ -
          2 * Real.exp (2 * (1 - r₀)) * Real.cosh (2 * x₀) +
          ε * (9 * Real.exp (9 * (1 - r₀) / 2) * Real.cosh (3 * x₀))) x₀ := by
      rw [hH_x_eq]
      exact (hv_xx.sub hw_xx).add (hΦ_xx.const_mul ε)
    have hxi : xiSecondDeriv skCoeffs 1 r₀ = 1 := by
      rw [xiSecondDeriv_eq_sq_mul_xi0SecondDeriv, xi0SecondDeriv_skCoeffs]
      ring
    have hcdf : parisiCDF parisiDiracZero r₀ = 1 := by
      rw [← parisiDirac_zero, parisiCDF_parisiDirac (q := 0) ⟨le_rfl, zero_le_one⟩ r₀]
      simp [hr₀.1.le]
    simp only [hxi, hcdf, mul_one, one_mul] at hpde
    refine ⟨?_, fun y ↦ (hH_x y).differentiableAt, ?_, ?_⟩
    · simpa only [hH_r.deriv] using hH_r
    · simpa only [hH_xx.deriv] using hH_xx
    · rw [hH_r.deriv, hH_xx.deriv]
      have hcalc :
          2 * deriv (fun s ↦ u s x₀) r₀ * v r₀ x₀ -
            (-Real.exp (2 * (1 - r₀)) * Real.cosh (2 * x₀)) +
            ε * (-(9 / 2) * Real.exp (9 * (1 - r₀) / 2) * Real.cosh (3 * x₀)) + -δ +
            (1 / 2) * ((2 * deriv (deriv (fun z ↦ u r₀ z)) x₀ +
              4 * (deriv (fun z ↦ u r₀ z) x₀) ^ 2) * v r₀ x₀ -
              2 * Real.exp (2 * (1 - r₀)) * Real.cosh (2 * x₀) +
              ε * (9 * Real.exp (9 * (1 - r₀) / 2) * Real.cosh (3 * x₀))) =
            2 * v r₀ x₀ * (deriv (fun s ↦ u s x₀) r₀ +
              (1 / 2) * deriv (deriv (fun y ↦ u r₀ y)) x₀ +
              (deriv (fun y ↦ u r₀ y) x₀) ^ 2) - δ := by ring
      rw [hcalc, hpde, mul_zero, zero_sub]
  have hH_nonneg : ∀ {ε δ r₁ : ℝ}, 0 < ε → 0 < δ → r₁ ∈ Set.Ioo (0 : ℝ) 1 →
      0 ≤ H ε δ r₁ 0 := by
    intro ε δ r₁ hε hδ hr₁
    by_contra hneg
    push Not at hneg
    set R : ℝ := (1 + Real.exp 2) / ε + 1
    have hR_pos : 0 < R := by positivity
    let K : Set (ℝ × ℝ) := Set.Icc r₁ 1 ×ˢ Set.Icc (-R) R
    have hK_cpt : IsCompact K := isCompact_Icc.prod isCompact_Icc
    have hr₁_mem : (r₁, (0 : ℝ)) ∈ K :=
      ⟨⟨le_rfl, hr₁.2.le⟩, ⟨by linarith, by linarith⟩⟩
    obtain ⟨⟨r₀, x₀⟩, hr₀x₀_mem, hmin⟩ :=
      hK_cpt.exists_isMinOn ⟨(r₁, 0), hr₁_mem⟩ (hH_cont ε δ).continuousOn
    have hmin_neg : H ε δ r₀ x₀ < 0 := lt_of_le_of_lt (hmin hr₁_mem) hneg
    have hr₀_Icc : r₀ ∈ Set.Icc (0 : ℝ) 1 := ⟨hr₁.1.le.trans hr₀x₀_mem.1.1, hr₀x₀_mem.1.2⟩
    have hr₀_lt : r₀ < 1 := by
      rcases hr₀x₀_mem.1.2.eq_or_lt with rfl | hlt
      · exact absurd (hH_one hε δ x₀) hmin_neg.not_gt
      · exact hlt
    have hr₀_Ioo : r₀ ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_of_lt_of_le hr₁.1 hr₀x₀_mem.1.1, hr₀_lt⟩
    have hx₀_Ioo : x₀ ∈ Set.Ioo (-R) R := by
      refine ⟨lt_of_le_of_ne hr₀x₀_mem.2.1 ?_, lt_of_le_of_ne hr₀x₀_mem.2.2 ?_⟩
      · rintro rfl
        have hpos := hH_large hε hδ hr₀_Icc (by rw [abs_neg, abs_of_pos hR_pos])
        exact hpos.not_gt hmin_neg
      · rintro rfl
        have hpos := hH_large hε hδ hr₀_Icc (by rw [abs_of_pos hR_pos])
        exact hpos.not_gt hmin_neg
    obtain ⟨hH_r, hH_x_diff, hH_xx, hpde_H⟩ := hH_pde hr₀_Ioo
    have hmin_r : IsMinOn (fun s ↦ H ε δ s x₀) (Set.Icc r₁ 1) r₀ := fun s hs ↦
      hmin (show (s, x₀) ∈ K from ⟨hs, hr₀x₀_mem.2⟩)
    have hr_nn : 0 ≤ deriv (fun s ↦ H ε δ s x₀) r₀ :=
      deriv_nonneg_of_isMinOn_Icc_left hr₀x₀_mem.1 hr₀_lt hmin_r hH_r
    have hmin_x : IsMinOn (fun y ↦ H ε δ r₀ y) (Set.Icc (-R) R) x₀ := fun y hy ↦
      hmin (show (r₀, y) ∈ K from ⟨hr₀x₀_mem.1, hy⟩)
    have hloc_x : IsLocalMin (fun y ↦ H ε δ r₀ y) x₀ :=
      hmin_x.isLocalMin (Icc_mem_nhds hx₀_Ioo.1 hx₀_Ioo.2)
    have hxx_nn : 0 ≤ deriv (deriv (fun y ↦ H ε δ r₀ y)) x₀ :=
      second_deriv_nonneg_of_isLocalMin hloc_x hH_x_diff hH_xx
    linarith
  have hw_le_v : ∀ r₁ ∈ Set.Ioo (0 : ℝ) 1, w r₁ 0 ≤ v r₁ 0 := by
    intro r₁ hr₁
    refine le_of_forall_pos_le_add fun η hη ↦ ?_
    let ε : ℝ := η / (2 * Real.exp (9 / 2))
    let δ : ℝ := η / 2
    have hε : 0 < ε := by positivity
    have hδ : 0 < δ := half_pos hη
    have hH0 := hH_nonneg hε hδ hr₁
    have hΦ_le : Φ r₁ 0 ≤ Real.exp (9 / 2) := by
      dsimp only [Φ]
      rw [mul_zero, Real.cosh_zero, mul_one]
      exact Real.exp_le_exp.mpr (by linarith [hr₁.1, hr₁.2])
    have hεΦ : ε * Φ r₁ 0 ≤ η / 2 := by
      calc ε * Φ r₁ 0 ≤ ε * Real.exp (9 / 2) := mul_le_mul_of_nonneg_left hΦ_le hε.le
        _ = η / 2 := by dsimp only [ε]; field_simp
    have hδ_le : δ * (1 - r₁) ≤ η / 2 := by
      dsimp only [δ]
      nlinarith [hr₁.1, hr₁.2]
    dsimp only [H] at hH0
    linarith
  have hv_cont : Continuous (fun r : ℝ ↦ v r 0) :=
    Real.continuous_exp.comp
      (continuous_const.mul (hu_diff.continuous.comp (continuous_id.prodMk continuous_const)))
  have hw_cont : Continuous (fun r : ℝ ↦ w r 0) := by
    dsimp only [w]
    fun_prop
  have hIoo_mem : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) :=
    inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one))
  have hw0_le_v0 : w 0 0 ≤ v 0 0 :=
    le_of_tendsto_of_tendsto
      (tendsto_nhdsWithin_of_tendsto_nhds hw_cont.continuousAt)
      (tendsto_nhdsWithin_of_tendsto_nhds hv_cont.continuousAt)
      (eventually_of_mem hIoo_mem hw_le_v)
  have hw0_eq : w 0 0 = (1 + Real.exp 2) / 2 := by
    dsimp only [w]
    rw [sub_zero, mul_one, mul_zero, Real.cosh_zero, mul_one]
    ring
  have hu00_le : u 0 0 ≤ 1 / 2 := by
    rw [integral_Icc_zero_one_sk_parisiDiracZero] at hu_val
    have hinf_le : paperParisiInf skCoeffs 1 0 ≤ 1 / 4 := by
      calc paperParisiInf skCoeffs 1 0
          ≤ paperParisiFunctional skCoeffs 1 0 parisiDiracZero :=
            paperParisiInf_le_paperParisiFunctional isFiniteNonnegPSpinCoeffs_skCoeffs 1 0
              parisiDiracZero
        _ = 1 / 4 := by
            rw [paperParisiFunctional_diracZero isFiniteNonnegPSpinCoeffs_skCoeffs,
              Real.cosh_zero, Real.log_one, zero_add, xi_eq_sq_mul_xi0, xi0_skCoeffs]
            norm_num
    linarith
  have hv0_le : v 0 0 ≤ Real.exp 1 := by
    dsimp only [v]
    exact Real.exp_le_exp.mpr (by linarith)
  have hexp_lt : Real.exp 1 < (1 + Real.exp 2) / 2 := by
    have he1 : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
    have he2 : Real.exp 2 = Real.exp 1 ^ 2 := by
      rw [sq, ← Real.exp_add]
      norm_num
    nlinarith [sq_pos_of_pos (sub_pos.mpr he1)]
  linarith

end ParisiPDENote

/-! ### Typographical Note 3: Unscaled $\xi, \xi^*$ in Hopf–Lax (`\label{eq:HopfLax}`,
  Lines 408–431) -/

section HopfLaxNote

/-- Legendre–Fenchel convex conjugate $\xi^*(a) = \sup_{r \ge 0} (ar - \xi(r))$ of the
temperature-scaled covariance $\xi(r) = \beta^2 \xi_0(r)$, appearing literally in lines 408–431
of `The_generalized_AT-line.tex` in place of $\xi_0^*$. -/
@[expose] noncomputable def xiLegendre (c : ℕ → ℝ) (β a : ℝ) : ℝ :=
  sSup ((fun r : ℝ ↦ a * r - xi c β r) '' Set.Ici 0)

lemma xiLegendre_def (c : ℕ → ℝ) (β a : ℝ) :
    xiLegendre c β a = sSup ((fun r : ℝ ↦ a * r - xi c β r) '' Set.Ici 0) := rfl

/-- **Formalization-note counterexample (`The_generalized_AT-line.tex`, lines 408–431)**: for
the Sherrington–Kirkpatrick model `skCoeffs` at $\beta = \frac{1}{2}$,
$h = 0$, and $t = \frac{\beta^2}{2} = \frac{1}{8}$, evaluating the Hopf–Lax formula with the
temperature-scaled covariance $\xi$ and its conjugate $\xi^*$ (instead of $\xi_0$ and $\xi_0^*$)
gives at most $\frac{1}{64}$, strictly less than the true limiting free energy
$\inf_\mu \mathcal{P}(\mu; \xi_0, \frac{1}{2}, 0) = \frac{1}{16}$. -/
theorem exists_sk_hopfLax_literal_false :
    let β : ℝ := 1 / 2
    let t : ℝ := β ^ 2 / 2
    t * xi skCoeffs β 1 -
      sSup {v : ℝ | ∃ l : ℝ, 0 ≤ l ∧
        v = -(∫ z, Real.log (Real.cosh (Real.sqrt (2 * l) * z)) ∂gaussianReal 0 1) + l -
          t * xiLegendre skCoeffs β (l / t)} <
      paperParisiInf skCoeffs β 0 := by
  dsimp only
  let t : ℝ := (1 / 2 : ℝ) ^ 2 / 2
  let S : Set ℝ :=
    {v : ℝ | ∃ l : ℝ, 0 ≤ l ∧
      v = -(∫ z, Real.log (Real.cosh (Real.sqrt (2 * l) * z)) ∂gaussianReal 0 1) + l -
        t * xiLegendre skCoeffs (1 / 2) (l / t)}
  have hht : (1 / 2 : ℝ) ^ 2 * xi0 skCoeffs 1 ≤ 1 / 4 := by
    simp only [xi0_skCoeffs]
    norm_num
  have hinf : paperParisiInf skCoeffs (1 / 2) 0 = 1 / 16 := by
    rw [paperParisiInf_eq_rsZero_of_high_temp isFiniteNonnegPSpinCoeffs_skCoeffs hht]
    simp only [xi0_skCoeffs]
    norm_num
  have htxi : t * xi skCoeffs (1 / 2) 1 = 1 / 64 := by
    dsimp only [t]
    rw [xi_eq_sq_mul_xi0]
    simp only [xi0_skCoeffs]
    norm_num
  have hleg0 : xiLegendre skCoeffs (1 / 2) 0 = 0 := by
    rw [xiLegendre_def]
    refine le_antisymm ?_ ?_
    · refine csSup_le ⟨0, 0, le_rfl, by simp⟩ ?_
      rintro _ ⟨r, _, rfl⟩
      dsimp only
      rw [xi_eq_sq_mul_xi0]
      simp only [xi0_skCoeffs]
      nlinarith [sq_nonneg r]
    · refine le_csSup ?_ ⟨0, le_rfl, by simp⟩
      refine ⟨0, ?_⟩
      rintro _ ⟨r, _, rfl⟩
      dsimp only
      rw [xi_eq_sq_mul_xi0]
      simp only [xi0_skCoeffs]
      nlinarith [sq_nonneg r]
  have h0mem : (0 : ℝ) ∈ S := by
    refine ⟨0, le_rfl, ?_⟩
    rw [zero_div, hleg0]
    simp
  have hSbdd : BddAbove S := by
    refine ⟨t * xi skCoeffs (1 / 2) 1, ?_⟩
    rintro _ ⟨l, _, rfl⟩
    set a : ℝ := l / t
    have hbdd_a : BddAbove ((fun r : ℝ ↦ a * r - xi skCoeffs (1 / 2) r) '' Set.Ici 0) := by
      refine ⟨2 * a ^ 2, ?_⟩
      rintro _ ⟨r, _, rfl⟩
      dsimp only
      rw [xi_eq_sq_mul_xi0]
      simp only [xi0_skCoeffs]
      nlinarith [sq_nonneg (r - 4 * a)]
    have h1_le : a - xi skCoeffs (1 / 2) 1 ≤ xiLegendre skCoeffs (1 / 2) a := by
      rw [xiLegendre_def]
      simpa using le_csSup hbdd_a ⟨1, zero_le_one, rfl⟩
    have ht_pos : 0 < t := by dsimp only [t]; norm_num
    have hmul : t * (a - xi skCoeffs (1 / 2) 1) ≤ t * xiLegendre skCoeffs (1 / 2) a :=
      mul_le_mul_of_nonneg_left h1_le ht_pos.le
    have hta : t * a = l := by
      dsimp only [a, t]
      field_simp
    have hmul' : l - t * xi skCoeffs (1 / 2) 1 ≤ t * xiLegendre skCoeffs (1 / 2) a := by
      have hring : t * (a - xi skCoeffs (1 / 2) 1) = t * a - t * xi skCoeffs (1 / 2) 1 := by
        ring
      rwa [hring, hta] at hmul
    have hint_nn :
        0 ≤ ∫ z, Real.log (Real.cosh (Real.sqrt (2 * l) * z)) ∂gaussianReal 0 1 :=
      integral_nonneg fun z ↦ Real.log_nonneg (Real.one_le_cosh _)
    linarith
  have hsup_nn : 0 ≤ sSup S := le_csSup hSbdd h0mem
  change t * xi skCoeffs (1 / 2) 1 - sSup S < paperParisiInf skCoeffs (1 / 2) 0
  linarith

/-- **Thermodynamic-limit Hopf–Lax formalization note (`The_generalized_AT-line.tex`,
lines 408–431)**: for `skCoeffs` at $\beta = \frac{1}{2}$, $h = 0$, and
$t = \frac{\beta^2}{2} = \frac{1}{8}$, the limiting free energy
$L = \lim_{N \to \infty} F_N(\frac{1}{2}, 0)$ exists and strictly exceeds the literal Hopf–Lax
right-hand side using $\xi$ and `xiLegendre`. -/
theorem exists_sk_tendsto_paperFreeEnergy_hopfLax_literal_false.{u}
    (Ω : ℕ → Type u) [∀ N, MeasurableSpace (Ω N)]
    (P : ∀ N, Measure (Ω N)) (g : ∀ N, PSpinCouplingIndex N → Ω N → ℝ)
    (hdis : ∀ N, 1 ≤ N → IsStandardGaussianDisorder (P N) (g N)) :
    let β : ℝ := 1 / 2
    let t : ℝ := β ^ 2 / 2
    ∃ L : ℝ, Tendsto (fun N : ℕ ↦ paperFreeEnergy (P N) skCoeffs (g N) (1 / 2) 0) atTop (𝓝 L) ∧
      t * xi skCoeffs β 1 -
        sSup {v : ℝ | ∃ l : ℝ, 0 ≤ l ∧
          v = -(∫ z, Real.log (Real.cosh (Real.sqrt (2 * l) * z)) ∂gaussianReal 0 1) + l -
            t * xiLegendre skCoeffs β (l / t)} < L := by
  dsimp only
  have hlt := exists_sk_hopfLax_literal_false
  dsimp only at hlt
  exact ⟨paperParisiInf skCoeffs (1 / 2) 0,
    tendsto_paperFreeEnergy_eq_paperParisiInf.{u} isFiniteNonnegPSpinCoeffs_skCoeffs (1 / 2) 0
      Ω P g hdis,
    hlt⟩

end HopfLaxNote

end Papers.arxiv_2602_04383
