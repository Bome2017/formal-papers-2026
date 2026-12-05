module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Milanian, Alex Dytso, Martina
   Cardone, "$\alpha$-Mutual Information for the Gaussian Noise Channel", arXiv:2604.10922 (v3),
   https://arxiv.org/abs/2604.10922. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Papers.arxiv_2604_10922.ConcavityOptimization
public import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Convex

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.Topology.Order.Compact

/-!
# Weak Continuity in Input Distribution and Optimizer Existence (`arXiv:2604.10922v3`)

Weak continuity of Gaussian $\alpha$-mutual information $I_\alpha(\mathsf{X}; \mathrm{snr})$ in the
input distribution for $\alpha \in (0, 1)$ and (under a uniform $k$-th moment bound with
$k > \alpha$) for $\alpha \in (1, \infty)$, together with existence and uniqueness of the maximizing
input distribution on weakly compact convex sets for $\alpha \in (0, 1) \cup (1, \infty)$,
formalizing Theorem 2, Lemma 6, and Appendix H of Milanian,
Dytso, and Cardone, *"$\alpha$-Mutual Information for the Gaussian Noise Channel"*
(`arXiv:2604.10922v3`), proved under standard Lean axioms.

## Main results

- `Papers.arxiv_2604_10922.tendsto_awgnOutputPDF`: pointwise convergence of output densities
  $f_{\mathsf{Y}_n}(y; s) \to f_{\mathsf{Y}}(y; s)$ under weak convergence $P_n \to P$.
- `Papers.arxiv_2604_10922.continuous_awgnAlphaMI_of_lt_one`,
  `Papers.arxiv_2604_10922.tendsto_awgnAlphaMI_of_lt_one`,
  `Papers.arxiv_2604_10922.tendsto_awgnAlphaMI_toReal_of_lt_one`: Theorem 2 for
  $\alpha \in (0, 1)$.
- `Papers.arxiv_2604_10922.tendsto_awgnAlphaMI_of_one_lt_of_moment`,
  `Papers.arxiv_2604_10922.tendsto_awgnAlphaMI_toReal_of_one_lt_of_moment`,
  `Papers.arxiv_2604_10922.tendsto_awgnAlphaMI_of_one_lt_of_iSup_moment_lt_top`: Theorem 2 for
  $\alpha > 1$ under a uniform $k$-th absolute moment bound ($k > \alpha$).
- `Papers.arxiv_2604_10922.existsUnique_maximizer_awgnAlphaMI_of_ne_one`,
  `Papers.arxiv_2604_10922.continuousOn_and_existsUnique_maximizer_awgnAlphaMI`: Lemma 6 for
  $\alpha \in (0, 1) \cup (1, \infty)$, including the verbatim bundled statement with finiteness,
  weak continuity, finite supremum, and unique maximizer.

## Source correspondence

- `\label{thm:continuity_distribution}`, `\label{thm:Continuity}` (`ArXiv_Revision_v2.tex:533-540`)
  and Appendix H `\label{app:Continuity}` (`ArXiv_Revision_v2.tex:1851-1966`):
  `tendsto_awgnOutputPDF`, `continuous_awgnAlphaMI_of_lt_one`, `tendsto_awgnAlphaMI_of_lt_one`,
  `tendsto_awgnAlphaMI_toReal_of_lt_one`, `tendsto_awgnAlphaMI_of_one_lt_of_moment`,
  `tendsto_awgnAlphaMI_toReal_of_one_lt_of_moment`,
  `tendsto_awgnAlphaMI_of_one_lt_of_iSup_moment_lt_top`.
- Lemma 6 `\label{eq:alpha_mul_optimization}` (`ArXiv_Revision_v2.tex:580-607`):
  `existsUnique_maximizer_awgnAlphaMI_of_ne_one`,
  `continuousOn_and_existsUnique_maximizer_awgnAlphaMI`.
-/

public section

namespace Papers.arxiv_2604_10922

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators BoundedContinuousFunction ENNReal NNReal Topology

noncomputable section

/-! ### Pointwise Convergence of Output Densities -/

private lemma gaussianPDFReal_le_inv_sqrt {τ : ℝ} (hτ : 0 < τ) (x y : ℝ) :
    gaussianPDFReal x (Real.toNNReal τ) y ≤ (Real.sqrt (2 * Real.pi * τ))⁻¹ := by
  rw [gaussianPDFReal_toNNReal_of_pos hτ]
  refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr ?_)
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)

private lemma awgnOutputPDF_le_inv_sqrt (P : Measure ℝ) [IsProbabilityMeasure P] {s : ℝ}
    (hs : 0 < s) (y : ℝ) :
    awgnOutputPDF P s y ≤ (Real.sqrt (2 * Real.pi * s⁻¹))⁻¹ := by
  have hinv : 0 < s⁻¹ := inv_pos.mpr hs
  rw [awgnOutputPDF_def, gaussianSmoothedPDF_def]
  calc ∫ x, gaussianPDFReal x (Real.toNNReal s⁻¹) y ∂P
      ≤ ∫ _, (Real.sqrt (2 * Real.pi * s⁻¹))⁻¹ ∂P :=
        integral_mono (integrable_gaussianPDFReal_left P hinv y) (integrable_const _)
          fun x ↦ gaussianPDFReal_le_inv_sqrt hinv x y
    _ = (Real.sqrt (2 * Real.pi * s⁻¹))⁻¹ := by simp

private lemma continuous_awgnOutputPDF_local (P : Measure ℝ) [IsProbabilityMeasure P] {s : ℝ}
    (hs : 0 < s) : Continuous (awgnOutputPDF P s) := by
  rw [funext (awgnOutputPDF_def P s)]
  exact continuous_iff_continuousAt.mpr fun y ↦
    (hasDerivAt_gaussianSmoothedPDF P (inv_pos.mpr hs) y).continuousAt

/-- Pointwise convergence of the Gaussian channel output density: if $P_n \to P$ weakly in
`ProbabilityMeasure ℝ`, then $f_{\mathsf{Y}_n}(y; s) \to f_{\mathsf{Y}}(y; s)$ for every
$s > 0$ and $y \in \mathbb{R}$. -/
theorem tendsto_awgnOutputPDF {ι : Type*} {l : Filter ι} {Pn : ι → ProbabilityMeasure ℝ}
    {P : ProbabilityMeasure ℝ} (hw : Tendsto Pn l (𝓝 P)) {s : ℝ} (hs : 0 < s) (y : ℝ) :
    Tendsto (fun n ↦ awgnOutputPDF (Pn n : Measure ℝ) s y) l
      (𝓝 (awgnOutputPDF (P : Measure ℝ) s y)) := by
  have hinv : 0 < s⁻¹ := inv_pos.mpr hs
  let C : ℝ := (Real.sqrt (2 * Real.pi * s⁻¹))⁻¹
  have hcont : Continuous (fun x : ℝ ↦ gaussianPDFReal x (Real.toNNReal s⁻¹) y) := by
    have heq : (fun x : ℝ ↦ gaussianPDFReal x (Real.toNNReal s⁻¹) y) =
        fun x : ℝ ↦ C * Real.exp (-(y - x) ^ 2 / (2 * s⁻¹)) :=
      funext fun x ↦ gaussianPDFReal_toNNReal_of_pos hinv x y
    rw [heq]; fun_prop
  let g : ℝ →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup _ hcont C fun x ↦ by
    rw [Real.norm_of_nonneg (gaussianPDFReal_nonneg _ _ _)]
    exact gaussianPDFReal_le_inv_sqrt hinv x y
  simpa [awgnOutputPDF_def, gaussianSmoothedPDF_def, g] using
    (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hw) g

/-! ### Theorem 2: Weak Continuity for $\alpha \in (0, 1)$ and $\alpha \in (1, \infty)$ -/

private lemma awgnOutputPDF_rpow_le_const_mul_of_lt_one (P : Measure ℝ) [IsProbabilityMeasure P]
    {α snr : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hsnr : 0 < snr) (y : ℝ) :
    awgnOutputPDF P (α * snr) y ^ (1 / α) ≤
      Real.exp (-(((α - 1) / α) * awgnDelta α snr)) * awgnOutputPDF P snr y := by
  have hαsnr : 0 < α * snr := mul_pos hα0 hsnr
  have hinv1 : 0 < snr⁻¹ := inv_pos.mpr hsnr
  have hinv2 : 0 < (α * snr)⁻¹ := inv_pos.mpr hαsnr
  have hp1 : 1 ≤ 1 / α := one_le_one_div hα0 hα1.le
  have hconv : ConvexOn ℝ (Set.Ici 0) (fun t : ℝ ↦ t ^ (1 / α)) := convexOn_rpow hp1
  have hf_int : Integrable (fun x ↦ gaussianPDFReal x (Real.toNNReal (α * snr)⁻¹) y) P :=
    integrable_gaussianPDFReal_left P hinv2 y
  have hpt : ∀ x : ℝ, (gaussianPDFReal x (Real.toNNReal (α * snr)⁻¹) y) ^ (1 / α) =
      Real.exp (-(((α - 1) / α) * awgnDelta α snr)) *
        gaussianPDFReal x (Real.toNNReal snr⁻¹) y := fun x ↦ by
    have hker : gaussianPDFReal x (Real.toNNReal snr⁻¹) y ^ α =
        Real.exp ((α - 1) * awgnDelta α snr) *
          gaussianPDFReal x (Real.toNNReal (α * snr)⁻¹) y := by
      rw [gaussianPDFReal_toNNReal_of_pos hinv1, gaussianPDFReal_toNNReal_of_pos hinv2,
        Real.mul_rpow (by positivity) (Real.exp_nonneg _), ← Real.exp_mul,
        show -(y - x) ^ 2 / (2 * snr⁻¹) * α = -(y - x) ^ 2 / (2 * (α * snr)⁻¹) by
          field_simp [hα0.ne', hsnr.ne'],
        ← mul_assoc]
      congr 1
      have h2pi : 0 < 2 * Real.pi := Real.two_pi_pos
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, Real.mul_rpow h2pi.le hinv1.le,
        Real.mul_rpow h2pi.le hinv2.le, Real.inv_rpow hsnr.le, Real.inv_rpow hαsnr.le,
        mul_inv, mul_inv, inv_inv, inv_inv, ← Real.rpow_neg h2pi.le,
        Real.mul_rpow (Real.rpow_nonneg h2pi.le _) (Real.rpow_nonneg hsnr.le _),
        ← Real.rpow_mul h2pi.le, ← Real.rpow_mul hsnr.le, Real.mul_rpow hα0.le hsnr.le,
        awgnDelta_def,
        show (α - 1) * ((2 * (1 - α))⁻¹ * Real.log α + 2⁻¹ * Real.log snr -
            2⁻¹ * Real.log (2 * Real.pi)) =
          Real.log (2 * Real.pi) * (-(α - 1) / 2) + Real.log snr * ((α - 1) / 2) +
            Real.log α * (-(1 / 2 : ℝ)) by field_simp [sub_ne_zero.mpr hα1.ne]; ring,
        Real.exp_add, Real.exp_add, ← Real.rpow_def_of_pos h2pi, ← Real.rpow_def_of_pos hsnr,
        ← Real.rpow_def_of_pos hα0]
      have h1 : (2 * Real.pi) ^ (-(α - 1) / 2) * (2 * Real.pi) ^ (-(1 / 2 : ℝ)) =
          (2 * Real.pi) ^ (-(1 / 2 : ℝ) * α) := by rw [← Real.rpow_add h2pi]; congr 1; ring
      have h2 : snr ^ ((α - 1) / 2) * snr ^ (1 / 2 : ℝ) = snr ^ ((1 / 2 : ℝ) * α) := by
        rw [← Real.rpow_add hsnr]; congr 1; ring
      have h3 : α ^ (-(1 / 2 : ℝ)) * α ^ (1 / 2 : ℝ) = 1 := by
        rw [← Real.rpow_add hα0]; norm_num
      calc (2 * Real.pi) ^ (-(1 / 2 : ℝ) * α) * snr ^ ((1 / 2 : ℝ) * α)
          = ((2 * Real.pi) ^ (-(α - 1) / 2) * (2 * Real.pi) ^ (-(1 / 2 : ℝ))) *
              (snr ^ ((α - 1) / 2) * snr ^ (1 / 2 : ℝ)) *
              (α ^ (-(1 / 2 : ℝ)) * α ^ (1 / 2 : ℝ)) := by rw [h1, h2, h3, mul_one]
        _ = ((2 * Real.pi) ^ (-(α - 1) / 2) * snr ^ ((α - 1) / 2) * α ^ (-(1 / 2 : ℝ))) *
              ((2 * Real.pi) ^ (-(1 / 2 : ℝ)) * (α ^ (1 / 2 : ℝ) * snr ^ (1 / 2 : ℝ))) := by ring
    have hr := congrArg (fun u : ℝ ↦ u ^ (1 / α)) hker
    rw [← Real.rpow_mul (gaussianPDFReal_nonneg _ _ _), mul_one_div_cancel hα0.ne', Real.rpow_one,
      Real.mul_rpow (Real.exp_pos _).le (gaussianPDFReal_nonneg _ _ _), ← Real.exp_mul] at hr
    calc gaussianPDFReal x (Real.toNNReal (α * snr)⁻¹) y ^ (1 / α)
        = Real.exp (-(((α - 1) / α) * awgnDelta α snr)) *
            (Real.exp (((α - 1) * awgnDelta α snr) * (1 / α)) *
              gaussianPDFReal x (Real.toNNReal (α * snr)⁻¹) y ^ (1 / α)) := by
          rw [← mul_assoc, ← Real.exp_add,
            show -(((α - 1) / α) * awgnDelta α snr) + ((α - 1) * awgnDelta α snr) * (1 / α) = 0
              by ring, Real.exp_zero, one_mul]
      _ = Real.exp (-(((α - 1) / α) * awgnDelta α snr)) *
            gaussianPDFReal x (Real.toNNReal snr⁻¹) y := by rw [← hr]
  have hgi_int : Integrable
      (fun x ↦ (gaussianPDFReal x (Real.toNNReal (α * snr)⁻¹) y) ^ (1 / α)) P := by
    rw [funext hpt]
    exact (integrable_gaussianPDFReal_left P hinv1 y).const_mul _
  have hjensen := ConvexOn.map_integral_le hconv (continuousOn_id.rpow_const fun _ _ ↦ Or.inr
    (one_div_nonneg.mpr hα0.le)) isClosed_Ici
    (ae_of_all _ fun x ↦ gaussianPDFReal_nonneg _ _ _) hf_int hgi_int
  simpa only [Function.comp_def, ← gaussianSmoothedPDF_def, ← awgnOutputPDF_def, funext hpt,
    integral_const_mul] using hjensen

private lemma tendsto_real_of_ofReal_liminf {ι : Type*} {l : Filter ι}
    {u : ι → ℝ} {a C : ℝ} (hu0 : ∀ i, 0 ≤ u i) (huC : ∀ i, u i ≤ C) (ha0 : 0 ≤ a)
    (h1 : ENNReal.ofReal a ≤ liminf (fun i ↦ ENNReal.ofReal (u i)) l)
    (h2 : ENNReal.ofReal (C - a) ≤ liminf (fun i ↦ ENNReal.ofReal (C - u i)) l) :
    Tendsto u l (𝓝 a) := by
  have heq : (fun i ↦ (ENNReal.ofReal (u i)).toReal) = u :=
    funext fun i ↦ ENNReal.toReal_ofReal (hu0 i)
  rw [← heq, ← ENNReal.toReal_ofReal ha0]
  refine (ENNReal.continuousAt_toReal ENNReal.ofReal_ne_top).tendsto.comp ?_
  refine tendsto_of_le_liminf_of_limsup_le h1 ?_
  by_contra hgt; push Not at hgt
  have hls_le : limsup (fun i ↦ ENNReal.ofReal (u i)) l ≤ ENNReal.ofReal C :=
    limsup_le_of_le (by isBoundedDefault)
      (Eventually.of_forall fun i ↦ ENNReal.ofReal_le_ofReal (huC i))
  let s : ℝ := (limsup (fun i ↦ ENNReal.ofReal (u i)) l).toReal
  have hs_eq : ENNReal.ofReal s = limsup (fun i ↦ ENNReal.ofReal (u i)) l :=
    ENNReal.ofReal_toReal (hls_le.trans_lt ENNReal.ofReal_lt_top).ne
  have has : a < s := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ha0).mp (hs_eq.symm ▸ hgt)
  let r : ℝ := (a + s) / 2
  have har : a < r := by dsimp [r]; linarith
  have hrs : r < s := by dsimp [r]; linarith
  have hr_lt : ENNReal.ofReal r < limsup (fun i ↦ ENNReal.ofReal (u i)) l :=
    hs_eq ▸ (ENNReal.ofReal_lt_ofReal_iff (ha0.trans_lt (har.trans hrs))).mpr hrs
  have hfreq : ∃ᶠ i in l, ENNReal.ofReal r < ENNReal.ofReal (u i) :=
    frequently_lt_of_lt_limsup (by isBoundedDefault) hr_lt
  have hfreq_sub : ∃ᶠ i in l, ENNReal.ofReal (C - u i) ≤ ENNReal.ofReal (C - r) :=
    hfreq.mono fun i hi ↦ ENNReal.ofReal_le_ofReal (by
      have hru : r < u i := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (ha0.trans har.le)).mp hi
      linarith)
  have hlim_le : liminf (fun i ↦ ENNReal.ofReal (C - u i)) l ≤ ENNReal.ofReal (C - r) :=
    liminf_le_of_frequently_le' hfreq_sub
  obtain ⟨i₀, hi₀⟩ := hfreq.exists
  have hrC : r ≤ C := ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (ha0.trans har.le)).mp hi₀).le.trans
    (huC i₀)
  have hsub_le : C - a ≤ C - r :=
    (ENNReal.ofReal_le_ofReal_iff (sub_nonneg.mpr hrC)).mp (h2.trans hlim_le)
  linarith

private lemma tendsto_tiltedOutputPartition_of_lt_one {ι : Type*} {l : Filter ι} [NeBot l]
    [IsCountablyGenerated l] {Pn : ι → ProbabilityMeasure ℝ} {P : ProbabilityMeasure ℝ}
    (hw : Tendsto Pn l (𝓝 P)) {α snr : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hsnr : 0 < snr) :
    Tendsto (fun n ↦ tiltedOutputPartition α (Pn n : Measure ℝ) snr) l
      (𝓝 (tiltedOutputPartition α (P : Measure ℝ) snr)) := by
  have hαsnr : 0 < α * snr := mul_pos hα0 hsnr
  let C : ℝ := Real.exp (-(((α - 1) / α) * awgnDelta α snr))
  let h : ProbabilityMeasure ℝ → ℝ → ℝ := fun Q y ↦
    awgnOutputPDF (Q : Measure ℝ) (α * snr) y ^ (1 / α)
  let G : ProbabilityMeasure ℝ → ℝ → ℝ := fun Q y ↦ C * awgnOutputPDF (Q : Measure ℝ) snr y
  have hh_nn : ∀ Q y, 0 ≤ h Q y := fun Q y ↦ by
    dsimp [h]; rw [awgnOutputPDF_def]
    exact Real.rpow_nonneg (gaussianSmoothedPDF_pos (Q : Measure ℝ) (inv_pos.mpr hαsnr) y).le _
  have hle : ∀ Q y, h Q y ≤ G Q y := fun Q y ↦
    awgnOutputPDF_rpow_le_const_mul_of_lt_one (Q : Measure ℝ) hα0 hα1 hsnr y
  have hh_int : ∀ Q : ProbabilityMeasure ℝ, Integrable (h Q) volume := fun Q ↦
    (hasTiltedOutputPDF_of_lt_one (Q : Measure ℝ) hα0 hα1 hsnr).1
  have hG_int : ∀ Q : ProbabilityMeasure ℝ, Integrable (G Q) volume := fun Q ↦ by
    simpa [G, awgnOutputPDF_def] using
      (integrable_gaussianSmoothedPDF (Q : Measure ℝ) (inv_pos.mpr hsnr)).const_mul C
  have hG_val : ∀ Q : ProbabilityMeasure ℝ, (∫ y, G Q y) = C := fun Q ↦ by
    dsimp [G]
    rw [integral_const_mul, show (∫ y, awgnOutputPDF (Q : Measure ℝ) snr y) = 1 by
      simpa [awgnOutputPDF_def] using integral_gaussianSmoothedPDF_eq_one (Q : Measure ℝ)
        (inv_pos.mpr hsnr), mul_one]
  have hh_le_C : ∀ Q : ProbabilityMeasure ℝ, tiltedOutputPartition α (Q : Measure ℝ) snr ≤ C :=
    fun Q ↦ (integral_mono (hh_int Q) (hG_int Q) (hle Q)).trans_eq (hG_val Q)
  have hm1 : ∀ n, Measurable (fun y ↦ ENNReal.ofReal (h (Pn n) y)) := fun n ↦
    ENNReal.measurable_ofReal.comp
      ((continuous_awgnOutputPDF_local (Pn n : Measure ℝ) hαsnr).measurable.pow_const _)
  have hm2 : ∀ n, Measurable (fun y ↦ ENNReal.ofReal (G (Pn n) y - h (Pn n) y)) := fun n ↦
    ENNReal.measurable_ofReal.comp
      (((continuous_const.mul (continuous_awgnOutputPDF_local (Pn n : Measure ℝ) hsnr)).sub
        ((continuous_awgnOutputPDF_local (Pn n : Measure ℝ) hαsnr).rpow_const fun _ ↦
          Or.inr (one_div_nonneg.mpr hα0.le))).measurable)
  have hpt_h : ∀ y, Tendsto (fun n ↦ ENNReal.ofReal (h (Pn n) y)) l
      (𝓝 (ENNReal.ofReal (h P y))) := fun y ↦
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      ((tendsto_awgnOutputPDF hw hαsnr y).rpow_const (Or.inr (one_div_nonneg.mpr hα0.le)))
  have hpt_sub : ∀ y, Tendsto (fun n ↦ ENNReal.ofReal (G (Pn n) y - h (Pn n) y)) l
      (𝓝 (ENNReal.ofReal (G P y - h P y))) := fun y ↦
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (((tendsto_awgnOutputPDF hw hsnr y).const_mul C).sub
        ((tendsto_awgnOutputPDF hw hαsnr y).rpow_const (Or.inr (one_div_nonneg.mpr hα0.le))))
  have hfatou1 : ENNReal.ofReal (tiltedOutputPartition α (P : Measure ℝ) snr) ≤
      liminf (fun n ↦ ENNReal.ofReal (tiltedOutputPartition α (Pn n : Measure ℝ) snr)) l := by
    have hf := lintegral_liminf_le (u := l) hm1 (μ := volume)
    simp_rw [(hpt_h _).liminf_eq] at hf
    rwa [← ofReal_integral_eq_lintegral_ofReal (hh_int P) (ae_of_all _ (hh_nn P)),
      ← tiltedOutputPartition_def, show (fun n ↦ ∫⁻ y, ENNReal.ofReal (h (Pn n) y)) =
        fun n ↦ ENNReal.ofReal (tiltedOutputPartition α (Pn n : Measure ℝ) snr) from funext
        fun n ↦ (ofReal_integral_eq_lintegral_ofReal (hh_int (Pn n))
          (ae_of_all _ (hh_nn (Pn n)))).symm] at hf
  have hsub_int_eq : ∀ Q : ProbabilityMeasure ℝ,
      (∫⁻ y, ENNReal.ofReal (G Q y - h Q y)) =
        ENNReal.ofReal (C - tiltedOutputPartition α (Q : Measure ℝ) snr) :=
    fun Q ↦ by
      have hsub_int : Integrable (fun y ↦ G Q y - h Q y) volume := (hG_int Q).sub (hh_int Q)
      rw [← ofReal_integral_eq_lintegral_ofReal hsub_int
          (ae_of_all _ fun y ↦ sub_nonneg.mpr (hle Q y)),
        integral_sub (hG_int Q) (hh_int Q), hG_val Q, ← tiltedOutputPartition_def]
  have hfatou2 : ENNReal.ofReal (C - tiltedOutputPartition α (P : Measure ℝ) snr) ≤
      liminf (fun n ↦ ENNReal.ofReal (C - tiltedOutputPartition α (Pn n : Measure ℝ) snr)) l := by
    have hf := lintegral_liminf_le (u := l) hm2 (μ := volume)
    simp_rw [(hpt_sub _).liminf_eq, hsub_int_eq] at hf
    exact hf
  have hnn_Q : ∀ Q : ProbabilityMeasure ℝ, 0 ≤ tiltedOutputPartition α (Q : Measure ℝ) snr :=
    fun Q ↦ integral_nonneg (hh_nn Q)
  exact tendsto_real_of_ofReal_liminf (fun n ↦ hnn_Q (Pn n)) (fun n ↦ hh_le_C (Pn n)) (hnn_Q P)
    hfatou1 hfatou2

/-- Weak continuity of the real Gaussian $\alpha$-mutual information
$P \mapsto (I_\alpha(P; \mathrm{snr})).\mathrm{toReal}$ on `ProbabilityMeasure ℝ` for
$\alpha \in (0, 1)$ and $\mathrm{snr} > 0$. -/
theorem continuous_awgnAlphaMI_toReal_of_lt_one {α snr : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hsnr : 0 < snr) :
    Continuous (fun P : ProbabilityMeasure ℝ ↦ (awgnAlphaMI α (P : Measure ℝ) snr).toReal) := by
  rw [continuous_iff_continuousAt]
  intro P
  rw [ContinuousAt]
  have hpart := tendsto_tiltedOutputPartition_of_lt_one (l := 𝓝 P) (Pn := id) tendsto_id
    hα0 hα1 hsnr
  have hpos := (hasTiltedOutputPDF_of_lt_one (P : Measure ℝ) hα0 hα1 hsnr).2
  have heq : ∀ Q : ProbabilityMeasure ℝ, (awgnAlphaMI α (Q : Measure ℝ) snr).toReal =
      (α / (α - 1)) * Real.log (tiltedOutputPartition α (Q : Measure ℝ) snr) +
        awgnDelta α snr := fun Q ↦
    awgnAlphaMI_toReal_eq_second (Q : Measure ℝ) hα0 hα1.ne hsnr
      (hasTiltedOutputPDF_of_lt_one (Q : Measure ℝ) hα0 hα1 hsnr)
  simp_rw [heq]
  exact ((hpart.log hpos.ne').const_mul _).add_const _

/-- Weak continuity of `awgnAlphaMI α · snr` on `ProbabilityMeasure ℝ` for $\alpha \in (0, 1)$ and
$\mathrm{snr} > 0$. -/
theorem continuous_awgnAlphaMI_of_lt_one {α snr : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hsnr : 0 < snr) :
    Continuous (fun P : ProbabilityMeasure ℝ ↦ awgnAlphaMI α (P : Measure ℝ) snr) := by
  have heq : (fun P : ProbabilityMeasure ℝ ↦ awgnAlphaMI α (P : Measure ℝ) snr) =
      fun P : ProbabilityMeasure ℝ ↦ ENNReal.ofReal (awgnAlphaMI α (P : Measure ℝ) snr).toReal :=
    funext fun P ↦ (ENNReal.ofReal_toReal (awgnAlphaMI_lt_top_of_hasTiltedOutputPDF
      (P : Measure ℝ) hα0 hα1.ne hsnr
      (hasTiltedOutputPDF_of_lt_one (P : Measure ℝ) hα0 hα1 hsnr)).ne).symm
  rw [heq]
  exact ENNReal.continuous_ofReal.comp (continuous_awgnAlphaMI_toReal_of_lt_one hα0 hα1 hsnr)

/-- Weak continuity for $\alpha \in (0, 1)$ and $\mathrm{snr} > 0$: if $P_n \to P$ weakly in
`ProbabilityMeasure ℝ`, then $I_\alpha(P_n; \mathrm{snr}) \to I_\alpha(P; \mathrm{snr})$. -/
theorem tendsto_awgnAlphaMI_of_lt_one {ι : Type*} {l : Filter ι}
    {Pn : ι → ProbabilityMeasure ℝ} {P : ProbabilityMeasure ℝ} (hw : Tendsto Pn l (𝓝 P))
    {α snr : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hsnr : 0 < snr) :
    Tendsto (fun n ↦ awgnAlphaMI α (Pn n : Measure ℝ) snr) l
      (𝓝 (awgnAlphaMI α (P : Measure ℝ) snr)) :=
  (continuous_awgnAlphaMI_of_lt_one hα0 hα1 hsnr).continuousAt.tendsto.comp hw

/-- Real-valued weak continuity for $\alpha \in (0, 1)$ and $\mathrm{snr} > 0$: weak convergence
$P_n \to P$ implies
$(I_\alpha(P_n; \mathrm{snr})).\mathrm{toReal} \to (I_\alpha(P; \mathrm{snr})).\mathrm{toReal}$. -/
theorem tendsto_awgnAlphaMI_toReal_of_lt_one {ι : Type*} {l : Filter ι}
    {Pn : ι → ProbabilityMeasure ℝ} {P : ProbabilityMeasure ℝ} (hw : Tendsto Pn l (𝓝 P))
    {α snr : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hsnr : 0 < snr) :
    Tendsto (fun n ↦ (awgnAlphaMI α (Pn n : Measure ℝ) snr).toReal) l
      (𝓝 (awgnAlphaMI α (P : Measure ℝ) snr).toReal) :=
  (continuous_awgnAlphaMI_toReal_of_lt_one hα0 hα1 hsnr).continuousAt.tendsto.comp hw

private lemma integrable_one_add_abs_rpow_neg {p : ℝ} (hp : 1 < p) :
    Integrable (fun y : ℝ ↦ (1 + |y|) ^ (-p)) volume := by
  have h1 : Integrable (Set.indicator (Set.Ioi (1 : ℝ)) (fun t : ℝ ↦ t ^ (-p))) volume :=
    (integrable_indicator_iff measurableSet_Ioi).mpr
      (integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one)
  have hpos_int : Integrable (Set.indicator (Set.Ioi (0 : ℝ)) (fun y : ℝ ↦ (1 + y) ^ (-p)))
      volume := by
    refine (h1.comp_add_left 1).congr (ae_of_all _ fun y ↦ ?_)
    by_cases hy : 0 < y
    · have hy1 : (1 + y) ∈ Set.Ioi (1 : ℝ) := Set.mem_Ioi.mpr (by linarith)
      have hy0 : y ∈ Set.Ioi (0 : ℝ) := Set.mem_Ioi.mpr hy
      simp [Set.indicator_of_mem hy1, Set.indicator_of_mem hy0]
    · have hy1 : (1 + y) ∉ Set.Ioi (1 : ℝ) := by rw [Set.mem_Ioi]; linarith
      have hy0 : y ∉ Set.Ioi (0 : ℝ) := hy
      simp [Set.indicator_of_notMem hy1, Set.indicator_of_notMem hy0]
  have hIoi : IntegrableOn (fun y : ℝ ↦ (1 + |y|) ^ (-p)) (Set.Ioi 0) volume :=
    ((integrable_indicator_iff measurableSet_Ioi).mp hpos_int).congr_fun
      (fun y hy ↦ by rw [abs_of_pos hy]) measurableSet_Ioi
  have hcont : Continuous (fun y : ℝ ↦ (1 + |y|) ^ (-p)) :=
    (continuous_const.add continuous_abs).rpow_const fun y ↦
      Or.inl (by dsimp; linarith [abs_nonneg y])
  have hIic : IntegrableOn (fun y : ℝ ↦ (1 + |y|) ^ (-p)) (Set.Iic 0) volume := by
    have hneg : Integrable (fun y : ℝ ↦ (Set.Ioi 0).indicator (fun u ↦ (1 + |u|) ^ (-p)) (-y))
        volume := (integrable_indicator_iff measurableSet_Ioi).mpr hIoi |>.comp_neg
    rw [← integrable_indicator_iff measurableSet_Iic]
    refine hneg.mono' (hcont.measurable.indicator measurableSet_Iic).aestronglyMeasurable ?_
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with y hy
    by_cases hpos : 0 < y
    · simp [not_le.mpr hpos, not_lt.mpr (neg_nonpos.mpr hpos.le)]
    · have hy_lt : y < 0 := lt_of_le_of_ne (not_lt.mp hpos) hy
      simp [hy_lt.le, neg_pos.mpr hy_lt, abs_neg, Real.norm_of_nonneg (by positivity :
        0 ≤ (1 + |y|) ^ (-p))]
  simpa [Set.Iic_union_Ioi] using hIic.union hIoi

private lemma measureReal_le_one_local (Q : Measure ℝ) [IsProbabilityMeasure Q] (s : Set ℝ) :
    Q.real s ≤ 1 := by
  rw [measureReal_def]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one (μ := Q) (s := s))

private lemma awgnOutputPDF_rpow_le_moment_majorant (Q : Measure ℝ) [IsProbabilityMeasure Q]
    {α snr k C : ℝ} (hα1 : 1 < α) (hαk : α < k) (hsnr : 0 < snr) (hC : 0 ≤ C)
    (hmom : ∫⁻ x, ENNReal.ofReal (|x| ^ k) ∂Q ≤ ENNReal.ofReal C) (y : ℝ) :
    awgnOutputPDF Q (α * snr) y ^ (1 / α) ≤
      ((Real.sqrt (2 * Real.pi * (α * snr)⁻¹))⁻¹) ^ (1 / α) *
        Real.exp (-((snr / 8) * y ^ 2)) +
      (((Real.sqrt (2 * Real.pi * (α * snr)⁻¹))⁻¹) * ((4 : ℝ) ^ k * (1 + C))) ^ (1 / α) *
        (1 + |y|) ^ (-(k / α)) := by
  have hα0 : 0 < α := zero_lt_one.trans hα1
  have hk0 : 0 < k := hα0.trans hαk
  have hs : 0 < α * snr := mul_pos hα0 hsnr
  have hτ : 0 < (α * snr)⁻¹ := inv_pos.mpr hs
  let M : ℝ := (Real.sqrt (2 * Real.pi * (α * snr)⁻¹))⁻¹
  have hM : 0 < M := by dsimp [M]; positivity
  let A : Set ℝ := {x : ℝ | |x| ≤ |y| / 2}
  have hA_meas : MeasurableSet A := measurableSet_le measurable_norm measurable_const
  have hf_int : Integrable (fun x ↦ gaussianPDFReal x (Real.toNNReal (α * snr)⁻¹) y) Q :=
    integrable_gaussianPDFReal_left Q hτ y
  have hsplit : awgnOutputPDF Q (α * snr) y =
      (∫ x in A, gaussianPDFReal x (Real.toNNReal (α * snr)⁻¹) y ∂Q) +
        ∫ x in Aᶜ, gaussianPDFReal x (Real.toNNReal (α * snr)⁻¹) y ∂Q := by
    rw [awgnOutputPDF_def, gaussianSmoothedPDF_def, ← integral_add_compl hA_meas hf_int]
  have hpart1 : ∫ x in A, gaussianPDFReal x (Real.toNNReal (α * snr)⁻¹) y ∂Q ≤
      M * Real.exp (-(α * snr * y ^ 2 / 8)) := by
    have hpt : ∀ x ∈ A, gaussianPDFReal x (Real.toNNReal (α * snr)⁻¹) y ≤
        M * Real.exp (-(α * snr * y ^ 2 / 8)) := fun x hx ↦ by
      rw [gaussianPDFReal_toNNReal_of_pos hτ]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hM.le
      have htri : |y| / 2 ≤ |y - x| := by
        have h1 : |y| ≤ |y - x| + |x| := by
          simpa [sub_add_cancel] using norm_add_le (y - x) x
        have hx' : |x| ≤ |y| / 2 := hx
        linarith
      have hsq : y ^ 2 / 4 ≤ (y - x) ^ 2 := by
        have h2 : (|y| / 2) ^ 2 ≤ |y - x| ^ 2 := pow_le_pow_left₀ (by positivity) htri 2
        rw [div_pow, sq_abs] at h2
        norm_num at h2
        exact h2
      rw [show -(y - x) ^ 2 / (2 * (α * snr)⁻¹) = -(α * snr * (y - x) ^ 2 / 2) by
        field_simp [hs.ne']]
      nlinarith
    calc ∫ x in A, gaussianPDFReal x (Real.toNNReal (α * snr)⁻¹) y ∂Q
        ≤ ∫ _ in A, M * Real.exp (-(α * snr * y ^ 2 / 8)) ∂Q :=
          setIntegral_mono_on hf_int.integrableOn (integrableOn_const (measure_ne_top Q A))
            hA_meas hpt
      _ = Q.real A * (M * Real.exp (-(α * snr * y ^ 2 / 8))) := by simp
      _ ≤ 1 * (M * Real.exp (-(α * snr * y ^ 2 / 8))) :=
          mul_le_mul_of_nonneg_right (measureReal_le_one_local Q A) (by positivity)
      _ = M * Real.exp (-(α * snr * y ^ 2 / 8)) := one_mul _
  have htail_prob : Q.real Aᶜ ≤ (4 : ℝ) ^ k * (1 + C) * (1 + |y|) ^ (-k) := by
    rcases le_or_gt |y| 2 with hy2 | hy2
    · have h1 : 1 + |y| ≤ 4 := by linarith
      have hr : (4 : ℝ) ^ (-k) ≤ (1 + |y|) ^ (-k) := by
        rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
        exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) k)
          (Real.rpow_le_rpow (by positivity) h1 hk0.le)
      calc Q.real Aᶜ ≤ 1 := measureReal_le_one_local Q Aᶜ
        _ = (4 : ℝ) ^ k * 1 * (4 : ℝ) ^ (-k) := by
            rw [mul_one, ← Real.rpow_add (by positivity : (0 : ℝ) < 4), add_neg_cancel,
              Real.rpow_zero]
        _ ≤ (4 : ℝ) ^ k * (1 + C) * (1 + |y|) ^ (-k) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) hr
              (by positivity) (by positivity)
    · have hy_pos : 0 < |y| / 2 := by linarith
      have hrk_pos : 0 < (|y| / 2) ^ k := Real.rpow_pos_of_pos hy_pos k
      have hsub : Aᶜ ⊆ {x : ℝ | ENNReal.ofReal ((|y| / 2) ^ k) ≤ ENNReal.ofReal (|x| ^ k)} :=
        fun x hx ↦ ENNReal.ofReal_le_ofReal
          (Real.rpow_le_rpow hy_pos.le (not_le.mp hx).le hk0.le)
      have hmarkov : ENNReal.ofReal ((|y| / 2) ^ k) * Q Aᶜ ≤ ENNReal.ofReal C :=
        ((mul_le_mul_of_nonneg_left (measure_mono hsub) zero_le).trans
          (mul_meas_ge_le_lintegral₀ (by fun_prop) _)).trans hmom
      have hQ_le : Q.real Aᶜ ≤ C / (|y| / 2) ^ k := by
        rw [measureReal_def, le_div_iff₀ hrk_pos, mul_comm]
        have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmarkov
        rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hrk_pos.le,
          ENNReal.toReal_ofReal hC] at htr
      have hpow_ge : ((1 + |y|) / 4) ^ k ≤ (|y| / 2) ^ k :=
        Real.rpow_le_rpow (by positivity) (by linarith) hk0.le
      calc Q.real Aᶜ ≤ C / (|y| / 2) ^ k := hQ_le
        _ ≤ (1 + C) / (|y| / 2) ^ k := div_le_div_of_nonneg_right (by linarith) hrk_pos.le
        _ ≤ (1 + C) / ((1 + |y|) / 4) ^ k :=
            div_le_div_of_nonneg_left (by linarith) (by positivity) hpow_ge
        _ = (4 : ℝ) ^ k * (1 + C) * (1 + |y|) ^ (-k) := by
            rw [Real.div_rpow (by positivity) (by positivity), div_div_eq_mul_div,
              div_eq_mul_inv, Real.rpow_neg (by positivity)]
            ring
  have hpart2 : ∫ x in Aᶜ, gaussianPDFReal x (Real.toNNReal (α * snr)⁻¹) y ∂Q ≤
      M * ((4 : ℝ) ^ k * (1 + C)) * (1 + |y|) ^ (-k) := by
    calc ∫ x in Aᶜ, gaussianPDFReal x (Real.toNNReal (α * snr)⁻¹) y ∂Q
        ≤ ∫ _ in Aᶜ, M ∂Q :=
          setIntegral_mono_on hf_int.integrableOn (integrableOn_const (measure_ne_top Q Aᶜ))
            hA_meas.compl fun x _ ↦ gaussianPDFReal_le_inv_sqrt hτ x y
      _ = Q.real Aᶜ * M := by simp
      _ ≤ ((4 : ℝ) ^ k * (1 + C) * (1 + |y|) ^ (-k)) * M :=
          mul_le_mul_of_nonneg_right htail_prob hM.le
      _ = M * ((4 : ℝ) ^ k * (1 + C)) * (1 + |y|) ^ (-k) := by ring
  have hsum_le : awgnOutputPDF Q (α * snr) y ≤
      M * Real.exp (-(α * snr * y ^ 2 / 8)) +
        M * ((4 : ℝ) ^ k * (1 + C)) * (1 + |y|) ^ (-k) := by
    rw [hsplit]; exact add_le_add hpart1 hpart2
  have hpdf_nn : 0 ≤ awgnOutputPDF Q (α * snr) y := by
    rw [awgnOutputPDF_def]; exact (gaussianSmoothedPDF_pos Q hτ y).le
  have ha_nn : 0 ≤ M * Real.exp (-(α * snr * y ^ 2 / 8)) := by positivity
  have hb_nn : 0 ≤ M * ((4 : ℝ) ^ k * (1 + C)) * (1 + |y|) ^ (-k) := by positivity
  calc awgnOutputPDF Q (α * snr) y ^ (1 / α)
      ≤ (M * Real.exp (-(α * snr * y ^ 2 / 8)) +
          M * ((4 : ℝ) ^ k * (1 + C)) * (1 + |y|) ^ (-k)) ^ (1 / α) :=
        Real.rpow_le_rpow hpdf_nn hsum_le (one_div_nonneg.mpr hα0.le)
    _ ≤ (M * Real.exp (-(α * snr * y ^ 2 / 8))) ^ (1 / α) +
          (M * ((4 : ℝ) ^ k * (1 + C)) * (1 + |y|) ^ (-k)) ^ (1 / α) :=
        Real.rpow_add_le_add_rpow ha_nn hb_nn (one_div_nonneg.mpr hα0.le)
          ((div_le_one hα0).mpr hα1.le)
    _ = M ^ (1 / α) * Real.exp (-((snr / 8) * y ^ 2)) +
          (M * ((4 : ℝ) ^ k * (1 + C))) ^ (1 / α) * (1 + |y|) ^ (-(k / α)) := by
        rw [Real.mul_rpow hM.le (Real.exp_nonneg _), ← Real.exp_mul,
          Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_mul (by positivity : 0 ≤ 1 + |y|)]
        have hexp1 : -(α * snr * y ^ 2 / 8) * (1 / α) = -((snr / 8) * y ^ 2) := by
          field_simp [hα0.ne']
        have hexp2 : -k * (1 / α) = -(k / α) := by ring
        rw [hexp1, hexp2]

private lemma hasTiltedOutputPDF_and_tendsto_partition_of_moment {Pn : ℕ → ProbabilityMeasure ℝ}
    {P : ProbabilityMeasure ℝ} (hw : Tendsto Pn atTop (𝓝 P)) {α k snr : ℝ} (hα1 : 1 < α)
    (hαk : α < k) (hsnr : 0 < snr)
    (hmom : ∃ C : ℝ, ∀ n, ∫⁻ x, ENNReal.ofReal (|x| ^ k) ∂(Pn n : Measure ℝ) ≤
      ENNReal.ofReal C) :
    (∀ n, HasTiltedOutputPDF α (Pn n : Measure ℝ) snr) ∧
      HasTiltedOutputPDF α (P : Measure ℝ) snr ∧
      Tendsto (fun n ↦ tiltedOutputPartition α (Pn n : Measure ℝ) snr) atTop
        (𝓝 (tiltedOutputPartition α (P : Measure ℝ) snr)) := by
  obtain ⟨C₀, hC₀⟩ := hmom
  let C : ℝ := max C₀ 0
  have hC : 0 ≤ C := le_max_right _ _
  have hmom' : ∀ n, ∫⁻ x, ENNReal.ofReal (|x| ^ k) ∂(Pn n : Measure ℝ) ≤ ENNReal.ofReal C :=
    fun n ↦ (hC₀ n).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  have hα0 : 0 < α := zero_lt_one.trans hα1
  have hs : 0 < α * snr := mul_pos hα0 hsnr
  let M : ℝ := (Real.sqrt (2 * Real.pi * (α * snr)⁻¹))⁻¹
  let dom : ℝ → ℝ := fun y ↦ M ^ (1 / α) * Real.exp (-((snr / 8) * y ^ 2)) +
    (M * ((4 : ℝ) ^ k * (1 + C))) ^ (1 / α) * (1 + |y|) ^ (-(k / α))
  have hdom_int : Integrable dom volume := by
    have h1 : Integrable (fun y : ℝ ↦ M ^ (1 / α) * Real.exp (-((snr / 8) * y ^ 2))) volume := by
      simpa [neg_mul] using (integrable_exp_neg_mul_sq (by positivity : 0 < snr / 8)).const_mul
        (M ^ (1 / α))
    exact h1.add ((integrable_one_add_abs_rpow_neg ((one_lt_div hα0).mpr hαk)).const_mul _)
  have hFn_le : ∀ n y, awgnOutputPDF (Pn n : Measure ℝ) (α * snr) y ^ (1 / α) ≤ dom y :=
    fun n y ↦ awgnOutputPDF_rpow_le_moment_majorant (Pn n : Measure ℝ) hα1 hαk hsnr hC (hmom' n) y
  have hpt : ∀ y, Tendsto (fun n ↦ awgnOutputPDF (Pn n : Measure ℝ) (α * snr) y ^ (1 / α)) atTop
      (𝓝 (awgnOutputPDF (P : Measure ℝ) (α * snr) y ^ (1 / α))) := fun y ↦
    (tendsto_awgnOutputPDF hw hs y).rpow_const (Or.inr (one_div_nonneg.mpr hα0.le))
  have hnn : ∀ Q : ProbabilityMeasure ℝ, ∀ y,
      0 ≤ awgnOutputPDF (Q : Measure ℝ) (α * snr) y ^ (1 / α) := fun Q y ↦ by
    rw [awgnOutputPDF_def]
    exact Real.rpow_nonneg (gaussianSmoothedPDF_pos (Q : Measure ℝ) (inv_pos.mpr hs) y).le _
  have hfin_n : ∀ n, HasTiltedOutputPDF α (Pn n : Measure ℝ) snr := fun n ↦
    (hasTiltedOutputPDF_iff_integrable (Pn n : Measure ℝ) hs).mpr <|
      hdom_int.mono' (((continuous_awgnOutputPDF_local (Pn n : Measure ℝ) hs).measurable.pow_const
        _).aestronglyMeasurable) (ae_of_all _ fun y ↦ by
        rw [Real.norm_of_nonneg (hnn (Pn n) y)]; exact hFn_le n y)
  have hfin_P : HasTiltedOutputPDF α (P : Measure ℝ) snr :=
    (hasTiltedOutputPDF_iff_integrable (P : Measure ℝ) hs).mpr <|
      hdom_int.mono' (((continuous_awgnOutputPDF_local (P : Measure ℝ) hs).measurable.pow_const
        _).aestronglyMeasurable) (ae_of_all _ fun y ↦ by
        rw [Real.norm_of_nonneg (hnn P y)]; exact le_of_tendsto' (hpt y) (fun n ↦ hFn_le n y))
  refine ⟨hfin_n, hfin_P, ?_⟩
  simp_rw [tiltedOutputPartition_def]
  exact tendsto_integral_of_dominated_convergence dom
    (fun n ↦ (hfin_n n).1.aestronglyMeasurable) hdom_int
    (fun n ↦ ae_of_all _ fun y ↦ by rw [Real.norm_of_nonneg (hnn (Pn n) y)]; exact hFn_le n y)
    (ae_of_all _ hpt)

/-- Real-valued weak continuity for $\alpha > 1$, $k > \alpha$, and $\mathrm{snr} > 0$: if
$P_n \to P$ weakly and $\sup_n \mathbb{E}[|\mathsf{X}_n|^k] < \infty$, then
$(I_\alpha(P_n; \mathrm{snr})).\mathrm{toReal} \to
(I_\alpha(P; \mathrm{snr})).\mathrm{toReal}$. -/
theorem tendsto_awgnAlphaMI_toReal_of_one_lt_of_moment {Pn : ℕ → ProbabilityMeasure ℝ}
    {P : ProbabilityMeasure ℝ} (hw : Tendsto Pn atTop (𝓝 P)) {α k snr : ℝ} (hα1 : 1 < α)
    (hαk : α < k) (hsnr : 0 < snr)
    (hmom : ∃ C : ℝ, ∀ n, ∫⁻ x, ENNReal.ofReal (|x| ^ k) ∂(Pn n : Measure ℝ) ≤
      ENNReal.ofReal C) :
    Tendsto (fun n ↦ (awgnAlphaMI α (Pn n : Measure ℝ) snr).toReal) atTop
      (𝓝 (awgnAlphaMI α (P : Measure ℝ) snr).toReal) := by
  have hα0 : 0 < α := zero_lt_one.trans hα1
  obtain ⟨hfin_n, hfin_P, hpart⟩ :=
    hasTiltedOutputPDF_and_tendsto_partition_of_moment hw hα1 hαk hsnr hmom
  have heq_n : ∀ n, (awgnAlphaMI α (Pn n : Measure ℝ) snr).toReal =
      (α / (α - 1)) * Real.log (tiltedOutputPartition α (Pn n : Measure ℝ) snr) +
        awgnDelta α snr := fun n ↦
    awgnAlphaMI_toReal_eq_second (Pn n : Measure ℝ) hα0 hα1.ne' hsnr (hfin_n n)
  rw [awgnAlphaMI_toReal_eq_second (P : Measure ℝ) hα0 hα1.ne' hsnr hfin_P]
  simp_rw [heq_n]
  exact ((hpart.log hfin_P.2.ne').const_mul _).add_const _

/-- Weak continuity for $\alpha > 1$, $k > \alpha$, and $\mathrm{snr} > 0$: if $P_n \to P$ weakly
and the $k$-th absolute moments of $P_n$ are uniformly bounded, then
$I_\alpha(P_n; \mathrm{snr}) \to I_\alpha(P; \mathrm{snr})$ in `ℝ≥0∞`. -/
theorem tendsto_awgnAlphaMI_of_one_lt_of_moment {Pn : ℕ → ProbabilityMeasure ℝ}
    {P : ProbabilityMeasure ℝ} (hw : Tendsto Pn atTop (𝓝 P)) {α k snr : ℝ} (hα1 : 1 < α)
    (hαk : α < k) (hsnr : 0 < snr)
    (hmom : ∃ C : ℝ, ∀ n, ∫⁻ x, ENNReal.ofReal (|x| ^ k) ∂(Pn n : Measure ℝ) ≤
      ENNReal.ofReal C) :
    Tendsto (fun n ↦ awgnAlphaMI α (Pn n : Measure ℝ) snr) atTop
      (𝓝 (awgnAlphaMI α (P : Measure ℝ) snr)) := by
  have hα0 : 0 < α := zero_lt_one.trans hα1
  obtain ⟨hfin_n, hfin_P, _⟩ :=
    hasTiltedOutputPDF_and_tendsto_partition_of_moment hw hα1 hαk hsnr hmom
  have hlt_n : ∀ n, awgnAlphaMI α (Pn n : Measure ℝ) snr < ∞ := fun n ↦
    awgnAlphaMI_lt_top_of_hasTiltedOutputPDF (Pn n : Measure ℝ) hα0 hα1.ne' hsnr (hfin_n n)
  have hlt_P : awgnAlphaMI α (P : Measure ℝ) snr < ∞ :=
    awgnAlphaMI_lt_top_of_hasTiltedOutputPDF (P : Measure ℝ) hα0 hα1.ne' hsnr hfin_P
  have htr := tendsto_awgnAlphaMI_toReal_of_one_lt_of_moment hw hα1 hαk hsnr hmom
  simpa [Function.comp_def, ENNReal.ofReal_toReal (hlt_n _).ne, ENNReal.ofReal_toReal hlt_P.ne]
    using ENNReal.continuous_ofReal.continuousAt.tendsto.comp htr

/-- Suprema-form weak continuity for $\alpha > 1$ and $k > \alpha$:
$\sup_n \mathbb{E}[|\mathsf{X}_n|^k] < \infty$ implies
$I_\alpha(P_n; \mathrm{snr}) \to I_\alpha(P; \mathrm{snr})$. -/
theorem tendsto_awgnAlphaMI_of_one_lt_of_iSup_moment_lt_top {Pn : ℕ → ProbabilityMeasure ℝ}
    {P : ProbabilityMeasure ℝ} (hw : Tendsto Pn atTop (𝓝 P)) {α k snr : ℝ} (hα1 : 1 < α)
    (hαk : α < k) (hsnr : 0 < snr)
    (hmom : (⨆ n, ∫⁻ x, ENNReal.ofReal (|x| ^ k) ∂(Pn n : Measure ℝ)) < ∞) :
    Tendsto (fun n ↦ awgnAlphaMI α (Pn n : Measure ℝ) snr) atTop
      (𝓝 (awgnAlphaMI α (P : Measure ℝ) snr)) := by
  refine tendsto_awgnAlphaMI_of_one_lt_of_moment hw hα1 hαk hsnr
    ⟨(⨆ n, ∫⁻ x, ENNReal.ofReal (|x| ^ k) ∂(Pn n : Measure ℝ)).toReal, fun n ↦ ?_⟩
  rw [ENNReal.ofReal_toReal hmom.ne]
  exact le_iSup (fun m ↦ ∫⁻ x, ENNReal.ofReal (|x| ^ k) ∂(Pn m : Measure ℝ)) n

/-! ### Lemma 6: Existence and Uniqueness of Maximizers for $\alpha \in (0, 1) \cup (1, \infty)$ -/

private lemma continuousOn_of_uniform_approx {X : Type*} [TopologicalSpace X] {s : Set X}
    {f : X → ℝ} (h : ∀ ε > 0, ∃ g : X → ℝ, Continuous g ∧ ∀ x ∈ s, |f x - g x| < ε) :
    ContinuousOn f s := by
  intro x hx
  rw [ContinuousWithinAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨g, hg, happrox⟩ := h (ε / 3) (by positivity)
  filter_upwards [hg.continuousWithinAt (Metric.ball_mem_nhds (g x) (by positivity : 0 < ε / 3)),
    self_mem_nhdsWithin] with y hy_ball hy_s
  rw [Real.dist_eq]
  have h1 := abs_lt.mp (happrox y hy_s)
  have h2 := abs_lt.mp (happrox x hx)
  have h3 := abs_lt.mp (by simpa [Real.dist_eq] using hy_ball : |g y - g x| < ε / 3)
  rw [abs_lt]
  exact ⟨by linarith, by linarith⟩

private lemma avgProb_weights (n : ℕ) :
    ENNReal.ofReal (((n : ℝ) + 1) / ((n : ℝ) + 2)) +
      ENNReal.ofReal (1 / ((n : ℝ) + 2)) = 1 := by
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← add_div,
    show (n : ℝ) + 1 + 1 = (n : ℝ) + 2 by ring, div_self (by positivity), ENNReal.ofReal_one]

private def avgProb : ℕ → (ℕ → ProbabilityMeasure ℝ) → ProbabilityMeasure ℝ
  | 0, P => P 0
  | n + 1, P => ProbabilityMeasure.convexComb (avgProb_weights n) (avgProb n P) (P (n + 1))

private lemma avgProb_mem {S : Set (ProbabilityMeasure ℝ)}
    (hconv : ∀ P₁ ∈ S, ∀ P₂ ∈ S, ∀ (a b : ℝ≥0∞) (hab : a + b = 1),
      ProbabilityMeasure.convexComb hab P₁ P₂ ∈ S)
    {P : ℕ → ProbabilityMeasure ℝ} :
    ∀ n : ℕ, (∀ k ≤ n, P k ∈ S) → avgProb n P ∈ S
  | 0, hP => hP 0 le_rfl
  | n + 1, hP =>
    hconv _ (avgProb_mem hconv n fun k hk ↦ hP k (Nat.le_succ_of_le hk)) _
      (hP (n + 1) le_rfl) _ _ (avgProb_weights n)

private lemma smul_le_avgProb (P : ℕ → ProbabilityMeasure ℝ) :
    ∀ (n k : ℕ), k ≤ n →
      ENNReal.ofReal (1 / ((n : ℝ) + 1)) • (P k : Measure ℝ) ≤ (avgProb n P : Measure ℝ)
  | 0, k, hk => by
    obtain rfl := Nat.le_zero.mp hk
    simp [avgProb]
  | n + 1, k, hk => by
    have hcast : ((n + 1 : ℕ) : ℝ) + 1 = (n : ℝ) + 2 := by push_cast; ring
    rw [avgProb, ProbabilityMeasure.toMeasure_convexComb, hcast]
    intro s
    simp only [add_apply, smul_apply, smul_eq_mul]
    rcases Nat.of_le_succ hk with hle | rfl
    · refine le_trans ?_ le_self_add
      have hmul : ENNReal.ofReal (1 / ((n : ℝ) + 2)) =
          ENNReal.ofReal (((n : ℝ) + 1) / ((n : ℝ) + 2)) *
            ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1; field_simp
      rw [hmul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (smul_le_avgProb P n k hle s) zero_le
    · exact le_add_self

private lemma mul_awgnOutputPDF_le_of_smul_le {Q R : Measure ℝ}
    [IsProbabilityMeasure R] {c s : ℝ} (hc : 0 ≤ c) (hs : 0 < s)
    (hle : ENNReal.ofReal c • Q ≤ R) (y : ℝ) :
    c * awgnOutputPDF Q s y ≤ awgnOutputPDF R s y := by
  rw [awgnOutputPDF_def, awgnOutputPDF_def, gaussianSmoothedPDF_def, gaussianSmoothedPDF_def]
  have hm := integral_mono_measure hle (ae_of_all _ fun x ↦ gaussianPDFReal_nonneg _ _ _)
    (integrable_gaussianPDFReal_left R (inv_pos.mpr hs) y)
  rwa [integral_smul_measure, ENNReal.toReal_ofReal hc, smul_eq_mul] at hm

private lemma continuousOn_tiltedOutputPartition_of_one_lt {α snr : ℝ} (hα1 : 1 < α)
    (hsnr : 0 < snr) {S : Set (ProbabilityMeasure ℝ)}
    (hconv : ∀ P₁ ∈ S, ∀ P₂ ∈ S, ∀ (a b : ℝ≥0∞) (hab : a + b = 1),
      ProbabilityMeasure.convexComb hab P₁ P₂ ∈ S)
    (hsup : (⨆ P ∈ S, awgnAlphaMI α (P : Measure ℝ) snr) < ∞) :
    (∀ P ∈ S, HasTiltedOutputPDF α (P : Measure ℝ) snr) ∧
      ContinuousOn (fun P : ProbabilityMeasure ℝ ↦ tiltedOutputPartition α (P : Measure ℝ) snr)
        S := by
  have hα0 : 0 < α := zero_lt_one.trans hα1
  have hs : 0 < α * snr := mul_pos hα0 hsnr
  let supVal : ℝ≥0∞ := ⨆ P ∈ S, awgnAlphaMI α (P : Measure ℝ) snr
  have hlt_top : ∀ P ∈ S, awgnAlphaMI α (P : Measure ℝ) snr < ∞ := fun P hP ↦
    (le_iSup₂ (f := fun Q (_ : Q ∈ S) ↦ awgnAlphaMI α (Q : Measure ℝ) snr) P hP).trans_lt hsup
  have hfin : ∀ P ∈ S, HasTiltedOutputPDF α (P : Measure ℝ) snr := fun P hP ↦
    (hasTiltedOutputPDF_iff_awgnAlphaMI_lt_top (P : Measure ℝ) hα1 hsnr).mpr (hlt_top P hP)
  let M₀ : ℝ := Real.exp (((α - 1) / α) * (supVal.toReal - awgnDelta α snr))
  have hZ_le : ∀ P ∈ S, tiltedOutputPartition α (P : Measure ℝ) snr ≤ M₀ := fun P hP ↦ by
    have hle_real := ENNReal.toReal_mono hsup.ne
      (le_iSup₂ (f := fun Q (_ : Q ∈ S) ↦ awgnAlphaMI α (Q : Measure ℝ) snr) P hP)
    have hlog := awgnAlphaMI_toReal_eq_second (P : Measure ℝ) hα0 hα1.ne' hsnr (hfin P hP)
    rw [← Real.log_le_log_iff (hfin P hP).2 (Real.exp_pos _), Real.log_exp]
    have hα_pos : 0 < (α - 1) / α := div_pos (sub_pos.mpr hα1) hα0
    have hmul := mul_le_mul_of_nonneg_left (show (α / (α - 1)) *
      Real.log (tiltedOutputPartition α (P : Measure ℝ) snr) ≤ supVal.toReal - awgnDelta α snr by
        linarith) hα_pos.le
    have hcancel : ((α - 1) / α) * ((α / (α - 1)) *
        Real.log (tiltedOutputPartition α (P : Measure ℝ) snr)) =
        Real.log (tiltedOutputPartition α (P : Measure ℝ) snr) := by
      field_simp [hα0.ne', (sub_pos.mpr hα1).ne']
    linarith
  have hnn : ∀ (Q : ProbabilityMeasure ℝ) (y : ℝ),
      0 ≤ awgnOutputPDF (Q : Measure ℝ) (α * snr) y ^ (1 / α) := fun Q y ↦ by
    rw [awgnOutputPDF_def]
    exact Real.rpow_nonneg (gaussianSmoothedPDF_pos (Q : Measure ℝ) (inv_pos.mpr hs) y).le _
  have hmeas_tail : ∀ r : ℝ, MeasurableSet {y : ℝ | r < |y|} := fun _ ↦
    measurableSet_lt measurable_const continuous_abs.measurable
  have htight : ∀ ε > 0, ∃ R > 0, ∀ P ∈ S,
      ∫ y in {y : ℝ | R < |y|}, awgnOutputPDF (P : Measure ℝ) (α * snr) y ^ (1 / α) < ε := by
    by_contra hnot
    push Not at hnot
    obtain ⟨ε, hε, hbad⟩ := hnot
    have hex_ann : ∀ R : {r : ℝ // 0 < r}, ∃ (R' : {r : ℝ // 0 < r})
        (P : {Q : ProbabilityMeasure ℝ // Q ∈ S}), R.1 < R'.1 ∧
        ε / 2 ≤ ∫ y in {y : ℝ | R.1 < |y| ∧ |y| ≤ R'.1},
          awgnOutputPDF ((P : ProbabilityMeasure ℝ) : Measure ℝ) (α * snr) y ^ (1 / α) := by
      intro R
      obtain ⟨P, hP, hge⟩ := hbad R.1 R.2
      let B : ℕ → Set ℝ := fun m ↦ {y : ℝ | R.1 < |y| ∧ |y| ≤ R.1 + (m : ℝ) + 1}
      have hB_meas : ∀ m, MeasurableSet (B m) := fun _ ↦
        (hmeas_tail R.1).inter (measurableSet_le continuous_abs.measurable measurable_const)
      have htend : Tendsto (fun m ↦ ∫ y, (B m).indicator
          (fun y ↦ awgnOutputPDF (P : Measure ℝ) (α * snr) y ^ (1 / α)) y) atTop
          (𝓝 (∫ y, {y : ℝ | R.1 < |y|}.indicator
            (fun y ↦ awgnOutputPDF (P : Measure ℝ) (α * snr) y ^ (1 / α)) y)) := by
        refine tendsto_integral_of_dominated_convergence
          (fun y ↦ awgnOutputPDF (P : Measure ℝ) (α * snr) y ^ (1 / α))
          (fun m ↦ ((hfin P hP).1.aestronglyMeasurable.indicator (hB_meas m)))
          (hfin P hP).1 (fun m ↦ ae_of_all _ fun y ↦ ?_) (ae_of_all _ fun y ↦ ?_)
        · by_cases hy : y ∈ B m
          · rw [Set.indicator_of_mem hy, Real.norm_of_nonneg (hnn P y)]
          · rw [Set.indicator_of_notMem hy, norm_zero]; exact hnn P y
        · by_cases hy : R.1 < |y|
          · obtain ⟨m₀, hm₀⟩ := exists_nat_gt (|y| - R.1)
            refine tendsto_atTop_of_eventually_const (i₀ := m₀) fun m hm ↦ ?_
            have hm_le : |y| ≤ R.1 + (m : ℝ) + 1 := by
              have : (m₀ : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
              linarith
            have hyB : y ∈ B m := ⟨hy, hm_le⟩
            have hyT : y ∈ {y : ℝ | R.1 < |y|} := hy
            rw [Set.indicator_of_mem hyB, Set.indicator_of_mem hyT]
          · have hyT : y ∉ {y : ℝ | R.1 < |y|} := hy
            have hyB : ∀ m, y ∉ B m := fun _ h ↦ hy h.1
            simp only [Set.indicator_of_notMem (hyB _), Set.indicator_of_notMem hyT]
            exact tendsto_const_nhds
      simp_rw [integral_indicator (hB_meas _), integral_indicator (hmeas_tail R.1)] at htend
      have hgt : ε / 2 < ∫ y in {y : ℝ | R.1 < |y|},
          awgnOutputPDF (P : Measure ℝ) (α * snr) y ^ (1 / α) := by linarith
      obtain ⟨m, hm⟩ := (htend.eventually (Ioi_mem_nhds hgt)).exists
      have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      exact ⟨⟨R.1 + (m : ℝ) + 1, by linarith [R.2]⟩, ⟨P, hP⟩, by dsimp; linarith, hm.le⟩
    let nextR : {r : ℝ // 0 < r} → {r : ℝ // 0 < r} := fun R ↦ Classical.choose (hex_ann R)
    let nextP : {r : ℝ // 0 < r} → {Q : ProbabilityMeasure ℝ // Q ∈ S} := fun R ↦
      Classical.choose (Classical.choose_spec (hex_ann R))
    let Rseq : ℕ → {r : ℝ // 0 < r} := fun k ↦ nextR^[k] ⟨1, zero_lt_one⟩
    let Pseq : ℕ → ProbabilityMeasure ℝ := fun k ↦ (nextP (Rseq k)).1
    have hR_step : ∀ k, (Rseq k).1 < (Rseq (k + 1)).1 := fun k ↦ by
      simpa [Rseq, Function.iterate_succ_apply', nextR] using
        (Classical.choose_spec (Classical.choose_spec (hex_ann (Rseq k)))).1
    have hR_mono : StrictMono (fun k ↦ (Rseq k).1) := strictMono_nat_of_lt_succ hR_step
    have hP_mem : ∀ k, Pseq k ∈ S := fun k ↦ (nextP (Rseq k)).2
    let A : ℕ → Set ℝ := fun k ↦ {y : ℝ | (Rseq k).1 < |y| ∧ |y| ≤ (Rseq (k + 1)).1}
    have hA_int : ∀ k, ε / 2 ≤ ∫ y in A k,
        awgnOutputPDF (Pseq k : Measure ℝ) (α * snr) y ^ (1 / α) := fun k ↦ by
      simpa [A, Rseq, Pseq, Function.iterate_succ_apply', nextR, nextP] using
        (Classical.choose_spec (Classical.choose_spec (hex_ann (Rseq k)))).2
    have hA_meas : ∀ k, MeasurableSet (A k) := fun k ↦
      (hmeas_tail (Rseq k).1).inter (measurableSet_le continuous_abs.measurable measurable_const)
    have hA_disj : ∀ n, Set.PairwiseDisjoint (↑(Finset.range (n + 1)) : Set ℕ) A := by
      intro n i _ j _ hij
      rw [Function.onFun, Set.disjoint_left]
      intro y hyi hyj
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · have hle : (Rseq (i + 1)).1 ≤ (Rseq j).1 := hR_mono.monotone (Nat.succ_le_of_lt hlt)
        linarith [hyi.2, hyj.1]
      · have hle : (Rseq (j + 1)).1 ≤ (Rseq i).1 := hR_mono.monotone (Nat.succ_le_of_lt hgt)
        linarith [hyj.2, hyi.1]
    have hbound_n : ∀ n : ℕ, (ε / 2) * ((n : ℝ) + 1) ^ (1 - 1 / α) ≤ M₀ := by
      intro n
      let Q : ProbabilityMeasure ℝ := avgProb n Pseq
      have hQ_mem : Q ∈ S := avgProb_mem hconv n fun k _ ↦ hP_mem k
      have hQ_fin : HasTiltedOutputPDF α (Q : Measure ℝ) snr := hfin Q hQ_mem
      have hterm : ∀ k ∈ Finset.range (n + 1),
          ((n : ℝ) + 1) ^ (-(1 / α)) * (ε / 2) ≤
            ∫ y in A k, awgnOutputPDF (Q : Measure ℝ) (α * snr) y ^ (1 / α) := by
        intro k hk
        have hle_meas := smul_le_avgProb Pseq n k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
        have hpt : ∀ y, ((n : ℝ) + 1) ^ (-(1 / α)) *
            awgnOutputPDF (Pseq k : Measure ℝ) (α * snr) y ^ (1 / α) ≤
            awgnOutputPDF (Q : Measure ℝ) (α * snr) y ^ (1 / α) := fun y ↦ by
          have h1 := mul_awgnOutputPDF_le_of_smul_le (by positivity) hs hle_meas y
          have hpdf_nn : 0 ≤ awgnOutputPDF (Pseq k : Measure ℝ) (α * snr) y := by
            rw [awgnOutputPDF_def]; exact (gaussianSmoothedPDF_pos _ (inv_pos.mpr hs) y).le
          have hpow_inv : ((n : ℝ) + 1) ^ (-(1 / α)) = (1 / ((n : ℝ) + 1)) ^ (1 / α) := by
            rw [show (1 / ((n : ℝ) + 1)) = ((n : ℝ) + 1)⁻¹ from one_div _,
              Real.inv_rpow (by positivity), Real.rpow_neg (by positivity)]
          calc ((n : ℝ) + 1) ^ (-(1 / α)) *
                awgnOutputPDF (Pseq k : Measure ℝ) (α * snr) y ^ (1 / α)
              = ((1 / ((n : ℝ) + 1)) * awgnOutputPDF (Pseq k : Measure ℝ) (α * snr) y) ^
                  (1 / α) := by
                rw [hpow_inv, ← Real.mul_rpow (by positivity) hpdf_nn]
            _ ≤ awgnOutputPDF (Q : Measure ℝ) (α * snr) y ^ (1 / α) :=
                Real.rpow_le_rpow (by positivity) h1 (one_div_nonneg.mpr hα0.le)
        calc ((n : ℝ) + 1) ^ (-(1 / α)) * (ε / 2)
            ≤ ((n : ℝ) + 1) ^ (-(1 / α)) *
                ∫ y in A k, awgnOutputPDF (Pseq k : Measure ℝ) (α * snr) y ^ (1 / α) :=
              mul_le_mul_of_nonneg_left (hA_int k) (by positivity)
          _ = ∫ y in A k, ((n : ℝ) + 1) ^ (-(1 / α)) *
                awgnOutputPDF (Pseq k : Measure ℝ) (α * snr) y ^ (1 / α) :=
              (integral_const_mul _ _).symm
          _ ≤ ∫ y in A k, awgnOutputPDF (Q : Measure ℝ) (α * snr) y ^ (1 / α) :=
              setIntegral_mono (((hfin (Pseq k) (hP_mem k)).1.integrableOn).const_mul _)
                hQ_fin.1.integrableOn hpt
      have hsum : ((n : ℝ) + 1) * (((n : ℝ) + 1) ^ (-(1 / α)) * (ε / 2)) =
          (ε / 2) * ((n : ℝ) + 1) ^ (1 - 1 / α) := by
        have hpow : ((n : ℝ) + 1) * ((n : ℝ) + 1) ^ (-(1 / α)) =
            ((n : ℝ) + 1) ^ (1 - 1 / α) := by
          conv_lhs => arg 1; rw [← Real.rpow_one ((n : ℝ) + 1)]
          rw [← Real.rpow_add (by positivity : 0 < (n : ℝ) + 1), sub_eq_add_neg]
        calc ((n : ℝ) + 1) * (((n : ℝ) + 1) ^ (-(1 / α)) * (ε / 2))
            = (((n : ℝ) + 1) * ((n : ℝ) + 1) ^ (-(1 / α))) * (ε / 2) := by ring
          _ = (ε / 2) * ((n : ℝ) + 1) ^ (1 - 1 / α) := by rw [hpow, mul_comm]
      calc (ε / 2) * ((n : ℝ) + 1) ^ (1 - 1 / α)
          = ∑ _k ∈ Finset.range (n + 1), ((n : ℝ) + 1) ^ (-(1 / α)) * (ε / 2) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one,
              hsum]
        _ ≤ ∑ k ∈ Finset.range (n + 1),
              ∫ y in A k, awgnOutputPDF (Q : Measure ℝ) (α * snr) y ^ (1 / α) :=
            Finset.sum_le_sum hterm
        _ = ∫ y in ⋃ k ∈ Finset.range (n + 1), A k,
              awgnOutputPDF (Q : Measure ℝ) (α * snr) y ^ (1 / α) :=
            (integral_biUnion_finset (Finset.range (n + 1)) (fun k _ ↦ hA_meas k) (hA_disj n)
              fun _ _ ↦ hQ_fin.1.integrableOn).symm
        _ ≤ tiltedOutputPartition α (Q : Measure ℝ) snr := by
            rw [tiltedOutputPartition_def]
            exact setIntegral_le_integral hQ_fin.1 (ae_of_all _ (hnn Q))
        _ ≤ M₀ := hZ_le Q hQ_mem
    have hexp_pos : 0 < 1 - 1 / α := sub_pos.mpr ((div_lt_one hα0).mpr hα1)
    have hdiv : Tendsto (fun n : ℕ ↦ (ε / 2) * ((n : ℝ) + 1) ^ (1 - 1 / α)) atTop atTop :=
      Tendsto.const_mul_atTop (by positivity)
        ((tendsto_rpow_atTop hexp_pos).comp
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    obtain ⟨n, hn⟩ := (hdiv.eventually_gt_atTop M₀).exists
    linarith [hbound_n n]
  refine ⟨hfin, continuousOn_of_uniform_approx fun ε hε ↦ ?_⟩
  obtain ⟨R, hR, htail⟩ := htight ε hε
  let K : Set ℝ := {y : ℝ | |y| ≤ R}
  have hK_eq : K = Set.Icc (-R) R := by ext y; simp [K, abs_le]
  have hK_meas : MeasurableSet K := hK_eq ▸ measurableSet_Icc
  let Mb : ℝ := ((Real.sqrt (2 * Real.pi * (α * snr)⁻¹))⁻¹) ^ (1 / α)
  have hK_fin : volume K < ∞ := by rw [hK_eq, Real.volume_Icc]; exact ENNReal.ofReal_lt_top
  let g : ProbabilityMeasure ℝ → ℝ := fun Q ↦
    ∫ y in K, awgnOutputPDF (Q : Measure ℝ) (α * snr) y ^ (1 / α)
  have hg_cont : Continuous g := by
    rw [continuous_iff_continuousAt]
    intro Q₀
    refine tendsto_integral_filter_of_dominated_convergence (μ := volume.restrict K)
      (fun _ ↦ Mb)
      (Eventually.of_forall fun Q ↦ (((continuous_awgnOutputPDF_local (Q : Measure ℝ) hs).rpow_const
        fun _ ↦ Or.inr (one_div_nonneg.mpr hα0.le)).aestronglyMeasurable))
      (Eventually.of_forall fun Q ↦ ae_of_all _ fun y ↦ ?_)
      (integrableOn_const hK_fin.ne)
      (ae_of_all _ fun y ↦ (tendsto_awgnOutputPDF tendsto_id hs y).rpow_const
        (Or.inr (one_div_nonneg.mpr hα0.le)))
    rw [Real.norm_of_nonneg (hnn Q y)]
    have hp_nn : 0 ≤ awgnOutputPDF (Q : Measure ℝ) (α * snr) y := by
      rw [awgnOutputPDF_def]; exact (gaussianSmoothedPDF_pos _ (inv_pos.mpr hs) y).le
    exact Real.rpow_le_rpow hp_nn (awgnOutputPDF_le_inv_sqrt (Q : Measure ℝ) hs y)
      (one_div_nonneg.mpr hα0.le)
  refine ⟨g, hg_cont, fun P hP ↦ ?_⟩
  have hsplit : tiltedOutputPartition α (P : Measure ℝ) snr - g P =
      ∫ y in Kᶜ, awgnOutputPDF (P : Measure ℝ) (α * snr) y ^ (1 / α) := by
    rw [tiltedOutputPartition_def, ← integral_add_compl hK_meas (hfin P hP).1]
    dsimp [g]; ring
  have hKc : Kᶜ = {y : ℝ | R < |y|} := by ext y; simp [K, not_le]
  rw [hsplit, hKc, abs_of_nonneg (setIntegral_nonneg (hmeas_tail R) fun y _ ↦ hnn P y)]
  exact htail P hP

/-- Existence and uniqueness of a maximizing input distribution for $\alpha \in (0, 1) \cup
(1, \infty)$: on any nonempty, weakly compact, convex set $S$ of Borel probability measures on
$\mathbb{R}$ with $\sup_{P \in S} I_\alpha(P; \mathrm{snr}) < \infty$, there exists a unique input
distribution $P_0 \in S$ maximizing $I_\alpha(\cdot; \mathrm{snr})$. -/
theorem existsUnique_maximizer_awgnAlphaMI_of_ne_one {α snr : ℝ} (hα0 : 0 < α) (hα1 : α ≠ 1)
    (hsnr : 0 < snr) {S : Set (ProbabilityMeasure ℝ)} (hne : S.Nonempty) (hcomp : IsCompact S)
    (hconv : ∀ P₁ ∈ S, ∀ P₂ ∈ S, ∀ (a b : ℝ≥0∞) (hab : a + b = 1),
      ProbabilityMeasure.convexComb hab P₁ P₂ ∈ S)
    (hsup : (⨆ P ∈ S, awgnAlphaMI α (P : Measure ℝ) snr) < ∞) :
    ∃! P₀, P₀ ∈ S ∧ ∀ P ∈ S, awgnAlphaMI α (P : Measure ℝ) snr ≤
      awgnAlphaMI α (P₀ : Measure ℝ) snr := by
  have h2_eq : (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal (2⁻¹ : ℝ) := by
    rw [ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
  have hab2 : (2⁻¹ : ℝ≥0∞) + (2⁻¹ : ℝ≥0∞) = 1 := ENNReal.inv_two_add_inv_two
  rcases lt_or_gt_of_ne hα1 with hlt | hgt
  · obtain ⟨P₀, hP₀_mem, hP₀_max⟩ := hcomp.exists_isMaxOn hne
      (continuous_awgnAlphaMI_toReal_of_lt_one hα0 hlt hsnr).continuousOn
    have hlt_top : ∀ Q : ProbabilityMeasure ℝ, awgnAlphaMI α (Q : Measure ℝ) snr < ∞ := fun Q ↦
      awgnAlphaMI_lt_top_of_hasTiltedOutputPDF (Q : Measure ℝ) hα0 hlt.ne hsnr
        (hasTiltedOutputPDF_of_lt_one (Q : Measure ℝ) hα0 hlt hsnr)
    have hmax_enn : ∀ P ∈ S, awgnAlphaMI α (P : Measure ℝ) snr ≤
        awgnAlphaMI α (P₀ : Measure ℝ) snr := fun P hP ↦ by
      rw [← ENNReal.ofReal_toReal (hlt_top P).ne, ← ENNReal.ofReal_toReal (hlt_top P₀).ne]
      exact ENNReal.ofReal_le_ofReal (hP₀_max hP)
    refine ⟨P₀, ⟨hP₀_mem, hmax_enn⟩, fun P₁ ⟨hP₁_mem, hP₁_max⟩ ↦ ?_⟩
    by_contra hne_P
    have hne_meas : (P₁ : Measure ℝ) ≠ (P₀ : Measure ℝ) := fun h ↦ hne_P (Subtype.ext h)
    let M : ProbabilityMeasure ℝ := ProbabilityMeasure.convexComb hab2 P₁ P₀
    have hM_mem : M ∈ S := hconv P₁ hP₁_mem P₀ hP₀_mem _ _ hab2
    have hM_eq : (M : Measure ℝ) =
        ENNReal.ofReal (2⁻¹ : ℝ) • (P₁ : Measure ℝ) +
          ENNReal.ofReal (1 - (2⁻¹ : ℝ)) • (P₀ : Measure ℝ) := by
      rw [ProbabilityMeasure.toMeasure_convexComb, ← h2_eq, show (1 - (2⁻¹ : ℝ)) = 2⁻¹ by ring,
        ← h2_eq]
    have hstrict := hoAlphaFunctional_strictConcave_of_lt_one hα0 hlt hsnr hne_meas
      (by norm_num : (0 : ℝ) < 2⁻¹) (by norm_num : (2⁻¹ : ℝ) < 1)
    rw [← hM_eq] at hstrict
    have heq_I := le_antisymm (ENNReal.toReal_mono (hlt_top P₀).ne (hmax_enn P₁ hP₁_mem))
      (ENNReal.toReal_mono (hlt_top P₁).ne (hP₁_max P₀ hP₀_mem))
    have hM_le_I := ENNReal.toReal_mono (hlt_top P₀).ne (hmax_enn M hM_mem)
    have hho_eq : hoAlphaFunctional α (P₁ : Measure ℝ) snr =
        hoAlphaFunctional α (P₀ : Measure ℝ) snr := by simp [hoAlphaFunctional_def, heq_I]
    have hho_le : hoAlphaFunctional α (M : Measure ℝ) snr ≤
        hoAlphaFunctional α (P₀ : Measure ℝ) snr := by
      rw [hoAlphaFunctional_def, hoAlphaFunctional_def]
      have hneg : (α - 1) / α < 0 := div_neg_of_neg_of_pos (sub_neg.mpr hlt) hα0
      exact mul_le_mul_of_nonpos_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hM_le_I hneg.le))
        (inv_nonpos.mpr (sub_neg.mpr hlt).le)
    linarith
  · obtain ⟨hfin, hcont_Z⟩ := continuousOn_tiltedOutputPartition_of_one_lt hgt hsnr hconv hsup
    have hlt_top : ∀ P ∈ S, awgnAlphaMI α (P : Measure ℝ) snr < ∞ := fun P hP ↦
      awgnAlphaMI_lt_top_of_hasTiltedOutputPDF (P : Measure ℝ) hα0 hgt.ne' hsnr (hfin P hP)
    have hcont_I : ContinuousOn
        (fun P : ProbabilityMeasure ℝ ↦ (awgnAlphaMI α (P : Measure ℝ) snr).toReal) S :=
      (((hcont_Z.log fun P hP ↦ (hfin P hP).2.ne').const_mul (α / (α - 1))).add
        continuousOn_const).congr fun P hP ↦
          awgnAlphaMI_toReal_eq_second (P : Measure ℝ) hα0 hgt.ne' hsnr (hfin P hP)
    obtain ⟨P₀, hP₀_mem, hP₀_max⟩ := hcomp.exists_isMaxOn hne hcont_I
    have hmax_enn : ∀ P ∈ S, awgnAlphaMI α (P : Measure ℝ) snr ≤
        awgnAlphaMI α (P₀ : Measure ℝ) snr := fun P hP ↦ by
      rw [← ENNReal.ofReal_toReal (hlt_top P hP).ne,
        ← ENNReal.ofReal_toReal (hlt_top P₀ hP₀_mem).ne]
      exact ENNReal.ofReal_le_ofReal (hP₀_max hP)
    refine ⟨P₀, ⟨hP₀_mem, hmax_enn⟩, fun P₁ ⟨hP₁_mem, hP₁_max⟩ ↦ ?_⟩
    by_contra hne_P
    have hne_meas : (P₁ : Measure ℝ) ≠ (P₀ : Measure ℝ) := fun h ↦ hne_P (Subtype.ext h)
    let M : ProbabilityMeasure ℝ := ProbabilityMeasure.convexComb hab2 P₁ P₀
    have hM_mem : M ∈ S := hconv P₁ hP₁_mem P₀ hP₀_mem _ _ hab2
    have hM_eq : (M : Measure ℝ) = ENNReal.ofReal (2⁻¹ : ℝ) • (P₁ : Measure ℝ) +
        ENNReal.ofReal (1 - (2⁻¹ : ℝ)) • (P₀ : Measure ℝ) := by
      rw [ProbabilityMeasure.toMeasure_convexComb, ← h2_eq, show (1 - (2⁻¹ : ℝ)) = 2⁻¹ by ring,
        ← h2_eq]
    have hstrict := awgnAlphaMI_toReal_strictConcave_of_one_lt hgt hsnr hne_meas
      (hfin P₁ hP₁_mem) (hfin P₀ hP₀_mem) (by norm_num : (0 : ℝ) < 2⁻¹)
      (by norm_num : (2⁻¹ : ℝ) < 1)
    rw [← hM_eq] at hstrict
    have heq_I := le_antisymm (ENNReal.toReal_mono (hlt_top P₀ hP₀_mem).ne (hmax_enn P₁ hP₁_mem))
      (ENNReal.toReal_mono (hlt_top P₁ hP₁_mem).ne (hP₁_max P₀ hP₀_mem))
    have hM_le_I := ENNReal.toReal_mono (hlt_top P₀ hP₀_mem).ne (hmax_enn M hM_mem)
    linarith

/-- Finiteness, weak continuity, finite supremum, and existence and uniqueness of the maximizer
of $P \mapsto I_\alpha(P; \mathrm{snr})$ on a nonempty, weakly compact, convex set $S$ of Borel
probability measures on $\mathbb{R}$, when either $\alpha \in (0, 1)$ or $\alpha > 1$ with a
uniform $k$-th absolute moment bound ($k > \alpha$). -/
theorem continuousOn_and_existsUnique_maximizer_awgnAlphaMI {α snr : ℝ} (hα0 : 0 < α)
    (hα1 : α ≠ 1) (hsnr : 0 < snr) {S : Set (ProbabilityMeasure ℝ)} (hne : S.Nonempty)
    (hcomp : IsCompact S)
    (hconv : ∀ P₁ ∈ S, ∀ P₂ ∈ S, ∀ (a b : ℝ≥0∞) (hab : a + b = 1),
      ProbabilityMeasure.convexComb hab P₁ P₂ ∈ S)
    (hmom : α < 1 ∨
      1 < α ∧ ∃ k : ℝ, α < k ∧
        (⨆ P ∈ S, ∫⁻ x, ENNReal.ofReal (|x| ^ k) ∂(P : Measure ℝ)) < ∞) :
    (∀ P ∈ S, awgnAlphaMI α (P : Measure ℝ) snr < ∞) ∧
      ContinuousOn (fun P : ProbabilityMeasure ℝ ↦ awgnAlphaMI α (P : Measure ℝ) snr) S ∧
      ContinuousOn (fun P : ProbabilityMeasure ℝ ↦ (awgnAlphaMI α (P : Measure ℝ) snr).toReal) S ∧
      (⨆ P ∈ S, awgnAlphaMI α (P : Measure ℝ) snr) < ∞ ∧
      ∃! P₀, P₀ ∈ S ∧ ∀ P ∈ S,
        awgnAlphaMI α (P : Measure ℝ) snr ≤ awgnAlphaMI α (P₀ : Measure ℝ) snr := by
  rcases hmom with hlt | ⟨hgt, k, hαk, hsup_mom⟩
  · have hfin_all : ∀ P ∈ S, awgnAlphaMI α (P : Measure ℝ) snr < ∞ := fun P _ ↦
      awgnAlphaMI_lt_top_of_hasTiltedOutputPDF (P : Measure ℝ) hα0 hlt.ne hsnr
        (hasTiltedOutputPDF_of_lt_one (P : Measure ℝ) hα0 hlt hsnr)
    have hcont_enn :
        ContinuousOn (fun P : ProbabilityMeasure ℝ ↦ awgnAlphaMI α (P : Measure ℝ) snr) S :=
      (continuous_awgnAlphaMI_of_lt_one hα0 hlt hsnr).continuousOn
    have hcont_real : ContinuousOn
        (fun P : ProbabilityMeasure ℝ ↦ (awgnAlphaMI α (P : Measure ℝ) snr).toReal) S :=
      (continuous_awgnAlphaMI_toReal_of_lt_one hα0 hlt hsnr).continuousOn
    obtain ⟨P₀, hP₀_mem, hP₀_max⟩ := hcomp.exists_isMaxOn hne hcont_real
    have hsup : (⨆ P ∈ S, awgnAlphaMI α (P : Measure ℝ) snr) < ∞ :=
      (iSup₂_le fun P hP ↦ by
        rw [← ENNReal.ofReal_toReal (hfin_all P hP).ne,
          ← ENNReal.ofReal_toReal (hfin_all P₀ hP₀_mem).ne]
        exact ENNReal.ofReal_le_ofReal (hP₀_max hP)).trans_lt (hfin_all P₀ hP₀_mem)
    exact ⟨hfin_all, hcont_enn, hcont_real, hsup,
      existsUnique_maximizer_awgnAlphaMI_of_ne_one hα0 hα1 hsnr hne hcomp hconv hsup⟩
  · let C : ℝ := (⨆ P ∈ S, ∫⁻ x, ENNReal.ofReal (|x| ^ k) ∂(P : Measure ℝ)).toReal
    have hmom_le : ∀ P ∈ S,
        ∫⁻ x, ENNReal.ofReal (|x| ^ k) ∂(P : Measure ℝ) ≤ ENNReal.ofReal C := fun P hP ↦ by
      rw [ENNReal.ofReal_toReal hsup_mom.ne]
      exact le_iSup₂ (f := fun Q (_ : Q ∈ S) ↦ ∫⁻ x, ENNReal.ofReal (|x| ^ k) ∂(Q : Measure ℝ))
        P hP
    have hfin_all : ∀ P ∈ S, awgnAlphaMI α (P : Measure ℝ) snr < ∞ := fun P hP ↦ by
      have htil := (hasTiltedOutputPDF_and_tendsto_partition_of_moment (Pn := fun _ ↦ P)
        tendsto_const_nhds hgt hαk hsnr ⟨C, fun _ ↦ hmom_le P hP⟩).2.1
      exact awgnAlphaMI_lt_top_of_hasTiltedOutputPDF (P : Measure ℝ) hα0 hgt.ne' hsnr htil
    have hcont_real : ContinuousOn
        (fun P : ProbabilityMeasure ℝ ↦ (awgnAlphaMI α (P : Measure ℝ) snr).toReal) S := by
      intro P _
      rw [ContinuousWithinAt, Filter.tendsto_iff_seq_tendsto]
      intro Pn hPn
      obtain ⟨hw, hmem⟩ := tendsto_nhdsWithin_iff.mp hPn
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hmem
      have hshift := tendsto_awgnAlphaMI_toReal_of_one_lt_of_moment
        (hw.comp (tendsto_add_atTop_nat N)) hgt hαk hsnr
        ⟨C, fun n ↦ hmom_le (Pn (n + N)) (hN (n + N) (Nat.le_add_left N n))⟩
      exact (Filter.tendsto_add_atTop_iff_nat N).mp hshift
    have hcont_enn :
        ContinuousOn (fun P : ProbabilityMeasure ℝ ↦ awgnAlphaMI α (P : Measure ℝ) snr) S :=
      (ENNReal.continuous_ofReal.continuousOn.comp hcont_real (Set.mapsTo_univ _ _)).congr
        fun P hP ↦ (ENNReal.ofReal_toReal (hfin_all P hP).ne).symm
    obtain ⟨P₀, hP₀_mem, hP₀_max⟩ := hcomp.exists_isMaxOn hne hcont_real
    have hsup : (⨆ P ∈ S, awgnAlphaMI α (P : Measure ℝ) snr) < ∞ :=
      (iSup₂_le fun P hP ↦ by
        rw [← ENNReal.ofReal_toReal (hfin_all P hP).ne,
          ← ENNReal.ofReal_toReal (hfin_all P₀ hP₀_mem).ne]
        exact ENNReal.ofReal_le_ofReal (hP₀_max hP)).trans_lt (hfin_all P₀ hP₀_mem)
    exact ⟨hfin_all, hcont_enn, hcont_real, hsup,
      existsUnique_maximizer_awgnAlphaMI_of_ne_one hα0 hα1 hsnr hne hcomp hconv hsup⟩

end

end Papers.arxiv_2604_10922
