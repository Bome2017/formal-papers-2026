module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert J. Kunsch, Marcin Wnuk, "Sharp
   bounds for non-adaptive randomized approximation of high-dimensional vectors",
   arXiv:2608.00148, https://arxiv.org/abs/2608.00148, DOI:
   https://doi.org/10.1016/j.jco.2026.102100. Original paper copyright (c) 2027 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Count
public import Mathlib.MeasureTheory.Measure.Prod
public import Papers.arxiv_2608_00148.Coding
public import Papers.arxiv_2608_00148.Defs
public import Papers.arxiv_2608_00148.Gaussian

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Probability.Distributions.Gaussian.Basic

/-!
# Truncated Gaussian Mixture and Average-Case Lower Bounds

This module formalizes under standard Lean axioms the average-case lower-bound analysis for
non-adaptive approximation of $\ell_p^m \hookrightarrow \ell_q^m$ ($2 \le p < q \le \infty$) via
truncated Gaussian mixtures centered at rescaled $k$-sparse ternary vectors.

## Main declarations

* `rescaledCenter`, `norm_rescaledCenter_eq_half`, `norm_rescaledCenter_sub_ge`, `truncSigma`,
  `uniformSparseMeasure`, `mixtureAmbientMeasure`, `mixtureVec`, `truncEvent`,
  `truncatedMixtureMeasure`, `truncatedMixtureMeasure_univ_le_one`,
  `truncatedMixtureMeasure_outside_unitBall`, `truncationDelta`, `truncationDelta_lt_exp`,
  `tendsto_truncationDelta_zero`, `avgErrorENNReal_truncatedMixtureMeasure_ge`.
* `half_volume_closedBall_le_inter_closedBall`, `uniformFinMeasure`,
  `identify_center_error_prob_ge`, `exists_orthonormal_row_reduction`.
* `avgLBConst`, `avgLBCutoff`, `avgLBConst_pos`, `avgErrorENNReal_truncatedMixtureMeasure_gt`,
  `avgError_truncatedMixtureMeasure_gt`, `nthMinimalError_gt_of_avgLB`.

## Source correspondence

Read against `paper4.tex` (Sections 2.1–2.3):
* Section 2.1 (`\label{sec:mu}`, `\label{eq:Xdef}`–`\label{eq:emuvsmutilde}`): `rescaledCenter`
  through `avgErrorENNReal_truncatedMixtureMeasure_ge`.
* Section 2.2:
  `half_volume_closedBall_le_inter_closedBall` through `exists_orthonormal_row_reduction`.
* Section 2.3: `avgLBConst` through `nthMinimalError_gt_of_avgLB`.

## Formalization Notes

None.
-/

public section
noncomputable section
open InnerProductSpace MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology
namespace Papers.arxiv_2608_00148

/-! ### 1. Truncated Gaussian mixture on the unit ball of $\ell_p^m$ -/

/-- Rescaled center vector $u_w = \frac{1}{2} k^{-1/p} w$ viewed in $\ell_q^m$. -/
def rescaledCenter (p q : ℝ≥0∞) (m k : ℕ) (w : Fin m → ℝ) : LpSpace q m :=
  WithLp.toLp q (((1 : ℝ) / 2 * (k : ℝ) ^ (-(p⁻¹).toReal)) • w)

/-- Unfolding lemma for `rescaledCenter`. -/
theorem rescaledCenter_def (p q : ℝ≥0∞) (m k : ℕ) (w : Fin m → ℝ) :
    rescaledCenter p q m k w = WithLp.toLp q (((1 : ℝ) / 2 * (k : ℝ) ^ (-(p⁻¹).toReal)) • w) := by
  rfl

/-- Coordinatewise evaluation of `rescaledCenter`. -/
@[simp, grind =]
theorem rescaledCenter_apply (p q : ℝ≥0∞) (m k : ℕ) (w : Fin m → ℝ) (j : Fin m) :
    rescaledCenter p q m k w j = (1 : ℝ) / 2 * (k : ℝ) ^ (-(p⁻¹).toReal) * w j := by rfl

/-- Every rescaled $k$-sparse ternary center has exact $\ell_p$-norm $1 / 2$ for
$1 \le p < \infty$ and $1 \le k$. -/
theorem norm_rescaledCenter_eq_half {p : ℝ≥0∞} {m k : ℕ} (hp : 1 ≤ p) (hp_top : p ≠ ⊤)
    (hk : 1 ≤ k) {w : Fin m → ℝ} (hw : w ∈ sparseTernarySet m k) :
    ‖rescaledCenter p p m k w‖ = 1 / 2 := by
  let _ : Fact (1 ≤ p) := ⟨hp⟩
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  change ‖((1 : ℝ) / 2 * (k : ℝ) ^ (-(p⁻¹).toReal)) • WithLp.toLp p w‖ = 1 / 2
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (mul_pos (by norm_num)
      (Real.rpow_pos_of_pos hk_pos _)), norm_toLp_of_mem_sparseTernarySet hp hp_top hw,
    ENNReal.toReal_inv, ← one_div, mul_assoc, ← Real.rpow_add hk_pos, neg_add_cancel,
    Real.rpow_zero, mul_one]

/-- Pairwise $\ell_q$-separation of rescaled $k$-sparse ternary centers at Hamming distance at
least $k$: $\|u_{w_1} - u_{w_2}\|_q \ge \frac{1}{2} k^{-(1/p - 1/q)}$. -/
theorem norm_rescaledCenter_sub_ge {p q : ℝ≥0∞} {m k : ℕ} (hq : 1 ≤ q) (hk : 1 ≤ k)
    {w₁ w₂ : Fin m → ℝ} (hw₁ : w₁ ∈ sparseTernarySet m k) (hw₂ : w₂ ∈ sparseTernarySet m k)
    (hdiff : k ≤ hammingDist w₁ w₂) :
    (1 / 2) * (k : ℝ) ^ (-((p⁻¹).toReal - (q⁻¹).toReal)) ≤
      ‖rescaledCenter p q m k w₁ - rescaledCenter p q m k w₂‖ := by
  let _ : Fact (1 ≤ q) := ⟨hq⟩
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hsub : rescaledCenter p q m k w₁ - rescaledCenter p q m k w₂ =
      ((1 : ℝ) / 2 * (k : ℝ) ^ (-(p⁻¹).toReal)) • (WithLp.toLp q w₁ - WithLp.toLp q w₂) := by
    ext j; simp [mul_sub]
  rw [hsub, norm_smul, Real.norm_eq_abs,
    abs_of_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos hk_pos _)),
    show (1 / 2) * (k : ℝ) ^ (-((p⁻¹).toReal - (q⁻¹).toReal)) =
      ((1 : ℝ) / 2 * (k : ℝ) ^ (-(p⁻¹).toReal)) * (k : ℝ) ^ (q⁻¹).toReal by
      rw [mul_assoc, ← Real.rpow_add hk_pos]; congr 2; ring]
  exact mul_le_mul_of_nonneg_left
    (norm_sub_ge_of_mem_sparseTernarySet_of_hammingDist hq hk hw₁ hw₂ hdiff) (by positivity)

/-- Gaussian noise scaling factor $\sigma = \frac{1}{4\sqrt{p}} m^{-1/p}$ on $\ell_p^m$. -/
def truncSigma (p : ℝ≥0∞) (m : ℕ) : ℝ := (1 / (4 * Real.sqrt p.toReal)) * (m : ℝ) ^ (-(p⁻¹).toReal)

/-- Unfolding lemma for `truncSigma`. -/
theorem truncSigma_def (p : ℝ≥0∞) (m : ℕ) :
    truncSigma p m = (1 / (4 * Real.sqrt p.toReal)) * (m : ℝ) ^ (-(p⁻¹).toReal) := by rfl

/-- Uniform discrete measure on `sparseTernarySet m k` supported on $\mathbb{R}^m$. -/
def uniformSparseMeasure (m k : ℕ) : Measure (Fin m → ℝ) :=
  ((sparseTernarySet m k).card : ℝ≥0∞)⁻¹ • ∑ w ∈ sparseTernarySet m k, Measure.dirac w

/-- Unfolding lemma for `uniformSparseMeasure`. -/
theorem uniformSparseMeasure_def (m k : ℕ) :
    uniformSparseMeasure m k =
      ((sparseTernarySet m k).card : ℝ≥0∞)⁻¹ • ∑ w ∈ sparseTernarySet m k, Measure.dirac w := by rfl

/-- When $k \le m$, `uniformSparseMeasure m k` is a probability measure. -/
theorem isProbabilityMeasure_uniformSparseMeasure {m k : ℕ} (hkm : k ≤ m) :
    IsProbabilityMeasure (uniformSparseMeasure m k) where
  measure_univ := by
    have hpos := Finset.card_pos.mpr (sparseTernarySet_nonempty_iff.mpr hkm)
    rw [uniformSparseMeasure_def, smul_apply, smul_eq_mul, _root_.sum_apply]
    simp only [measure_univ, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hpos.ne') (ENNReal.natCast_ne_top _)

private instance isFiniteMeasure_uniformSparseMeasure (m k : ℕ) :
    IsFiniteMeasure (uniformSparseMeasure m k) where
  measure_univ_lt_top := by
    by_cases hkm : k ≤ m
    · let _ := isProbabilityMeasure_uniformSparseMeasure hkm; simp
    · simp [uniformSparseMeasure_def,
        Finset.not_nonempty_iff_eq_empty.mp (mt sparseTernarySet_nonempty_iff.mp hkm)]

/-- Joint ambient product measure pairing `uniformSparseMeasure` with `stdGaussianPi`. -/
def mixtureAmbientMeasure (m k : ℕ) : Measure ((Fin m → ℝ) × (Fin m → ℝ)) :=
  (uniformSparseMeasure m k).prod (stdGaussianPi m)

/-- Unfolding lemma for `mixtureAmbientMeasure`. -/
theorem mixtureAmbientMeasure_def (m k : ℕ) :
    mixtureAmbientMeasure m k = (uniformSparseMeasure m k).prod (stdGaussianPi m) := by rfl

/-- When $k \le m$, `mixtureAmbientMeasure m k` is a probability measure. -/
theorem isProbabilityMeasure_mixtureAmbientMeasure {m k : ℕ} (hkm : k ≤ m) :
    IsProbabilityMeasure (mixtureAmbientMeasure m k) := by
  let _ := isProbabilityMeasure_uniformSparseMeasure hkm
  rw [mixtureAmbientMeasure_def]; infer_instance

/-- Ambient random vector $X(\omega_1, \omega_2) = u_{\omega_1} + \sigma \omega_2$ in $\ell_p^m$. -/
def mixtureVec (p : ℝ≥0∞) (m k : ℕ) (ω : (Fin m → ℝ) × (Fin m → ℝ)) : LpSpace p m :=
  rescaledCenter p p m k ω.1 + WithLp.toLp p (truncSigma p m • ω.2)

/-- Unfolding lemma for `mixtureVec`. -/
theorem mixtureVec_def (p : ℝ≥0∞) (m k : ℕ) (ω : (Fin m → ℝ) × (Fin m → ℝ)) :
    mixtureVec p m k ω = rescaledCenter p p m k ω.1 + WithLp.toLp p (truncSigma p m • ω.2) := by rfl

private lemma measurable_rescaledCenter (p q : ℝ≥0∞) (m k : ℕ) :
    Measurable (rescaledCenter p q m k) := by unfold rescaledCenter; fun_prop

private lemma measurable_mixtureVec (p : ℝ≥0∞) (m k : ℕ) : Measurable (mixtureVec p m k) := by
  change Measurable fun ω : (Fin m → ℝ) × (Fin m → ℝ) ↦ WithLp.toLp p
    (fun j ↦ ((1 : ℝ) / 2 * (k : ℝ) ^ (-(p⁻¹).toReal)) * ω.1 j + truncSigma p m * ω.2 j)
  exact (WithLp.measurable_toLp p _).comp (measurable_pi_iff.mpr fun j ↦
    (measurable_const.mul ((measurable_pi_apply j).comp measurable_fst)).add
      (measurable_const.mul ((measurable_pi_apply j).comp measurable_snd)))

/-- Truncation event $\Omega' = \{\omega \mid \|\sigma \omega_2\|_p \le 1/2\}$. -/
def truncEvent (p : ℝ≥0∞) (m : ℕ) : Set ((Fin m → ℝ) × (Fin m → ℝ)) :=
  {ω | ‖WithLp.toLp p (truncSigma p m • ω.2)‖ ≤ 1 / 2}

/-- Unfolding lemma for `truncEvent`. -/
theorem truncEvent_def (p : ℝ≥0∞) (m : ℕ) :
    truncEvent p m = {ω | ‖WithLp.toLp p (truncSigma p m • ω.2)‖ ≤ 1 / 2} := by rfl

/-- Truncated Gaussian mixture sub-probability measure $\mu$ on $\ell_p^m$. -/
def truncatedMixtureMeasure (p : ℝ≥0∞) (m k : ℕ) : Measure (LpSpace p m) :=
  ((mixtureAmbientMeasure m k).restrict (truncEvent p m)).map (mixtureVec p m k)

/-- Unfolding lemma for `truncatedMixtureMeasure`. -/
theorem truncatedMixtureMeasure_def (p : ℝ≥0∞) (m k : ℕ) :
    truncatedMixtureMeasure p m k =
      ((mixtureAmbientMeasure m k).restrict (truncEvent p m)).map (mixtureVec p m k) := by rfl

/-- The truncated Gaussian mixture measure has total mass at most $1$. -/
theorem truncatedMixtureMeasure_univ_le_one {p : ℝ≥0∞} {m k : ℕ} (hkm : k ≤ m) :
    truncatedMixtureMeasure p m k Set.univ ≤ 1 := by
  let _ := isProbabilityMeasure_mixtureAmbientMeasure hkm
  rw [truncatedMixtureMeasure_def, Measure.map_apply (measurable_mixtureVec p m k) .univ,
    Set.preimage_univ, Measure.restrict_apply_univ]
  exact prob_le_one

/-- For $1 \le p < \infty$ and $1 \le k$, `truncatedMixtureMeasure p m k` puts zero mass outside
the closed unit ball of $\ell_p^m$. -/
theorem truncatedMixtureMeasure_outside_unitBall {p : ℝ≥0∞} {m k : ℕ} (hp : 1 ≤ p)
    (hp_top : p ≠ ⊤) (hk : 1 ≤ k) :
    truncatedMixtureMeasure p m k {x : LpSpace p m | 1 < ‖x‖} = 0 := by
  let _ : Fact (1 ≤ p) := ⟨hp⟩
  have hmeas_out : MeasurableSet {x : LpSpace p m | 1 < ‖x‖} :=
    measurableSet_lt measurable_const continuous_norm.measurable
  rw [truncatedMixtureMeasure_def, Measure.map_apply (measurable_mixtureVec p m k) hmeas_out,
    Measure.restrict_apply ((measurable_mixtureVec p m k) hmeas_out)]
  have hsupp_compl : uniformSparseMeasure m k ((sparseTernarySet m k : Set (Fin m → ℝ))ᶜ) = 0 := by
    rw [uniformSparseMeasure_def, smul_apply, smul_eq_mul, _root_.sum_apply]
    suffices h0 : ∑ w ∈ sparseTernarySet m k,
        (Measure.dirac w) ((sparseTernarySet m k : Set (Fin m → ℝ))ᶜ) = 0 by rw [h0, mul_zero]
    exact Finset.sum_eq_zero fun w hw ↦ by
      rw [Measure.dirac_apply' w (sparseTernarySet m k).measurableSet.compl]; simp [hw]
  have hprod_null :
      mixtureAmbientMeasure m k (((sparseTernarySet m k : Set (Fin m → ℝ))ᶜ) ×ˢ Set.univ) = 0 := by
    rw [mixtureAmbientMeasure_def, Measure.prod_prod, hsupp_compl, zero_mul]
  refine measure_mono_null (fun ω hω ↦ ?_) hprod_null
  rcases hω with ⟨hgt, hle⟩
  rw [Set.mem_preimage, Set.mem_ofPred_eq, mixtureVec_def] at hgt
  rw [truncEvent_def, Set.mem_ofPred_eq] at hle
  refine ⟨fun hw_mem ↦ ?_, trivial⟩
  have h1 := norm_rescaledCenter_eq_half hp hp_top hk hw_mem
  have h2 := norm_add_le (rescaledCenter p p m k ω.1) (WithLp.toLp p (truncSigma p m • ω.2))
  linarith

/-- Truncation tail probability $\delta = \mathbb{P}(\|\sigma Z_m\|_p > 1 / 2)$. -/
def truncationDelta (p : ℝ≥0∞) (m : ℕ) : ℝ :=
  (stdGaussianLp p m).real {z | (1 : ℝ) / 2 < ‖truncSigma p m • z‖}

/-- Unfolding lemma for `truncationDelta`. -/
theorem truncationDelta_def (p : ℝ≥0∞) (m : ℕ) :
    truncationDelta p m =
      (stdGaussianLp p m).real {z | (1 : ℝ) / 2 < ‖truncSigma p m • z‖} := by rfl

/-- Exponential upper bound on the truncation probability for $2 \le p < \infty$:
$\delta < \exp(-m^{2/p} / \pi)$. -/
theorem truncationDelta_lt_exp {p : ℝ≥0∞} (hp : 2 ≤ p) (hp_top : p ≠ ⊤) (m : ℕ) :
    truncationDelta p m < Real.exp (-((m : ℝ) ^ (2 / p.toReal)) / Real.pi) := by
  have hp_real : 2 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp_top hp
  have hlt := truncationProb_lt hp_real m (ε := (1 : ℝ) / 2) (by norm_num)
  dsimp only at hlt
  have hσ_eq : ((1 : ℝ) / 2 / (2 * Real.sqrt p.toReal)) * (m : ℝ) ^ (-(1 / p.toReal)) =
      truncSigma p m := by rw [truncSigma_def, ENNReal.toReal_inv, ← one_div]; congr 1; ring
  rwa [ENNReal.ofReal_toReal hp_top, hσ_eq] at hlt

/-- As $m \to \infty$, `truncationDelta p m` converges to $0$ for every $2 \le p < \infty$. -/
theorem tendsto_truncationDelta_zero {p : ℝ≥0∞} (hp : 2 ≤ p) (hp_top : p ≠ ⊤) :
    Filter.Tendsto (truncationDelta p) Filter.atTop (nhds 0) := by
  have hp_real : 2 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp_top hp
  have hdiv := Filter.Tendsto.atTop_div_const Real.pi_pos
    ((tendsto_rpow_atTop (by positivity : 0 < 2 / p.toReal)).comp tendsto_natCast_atTop_atTop)
  have hexp_zero : Filter.Tendsto
      (fun m : ℕ ↦ Real.exp (-((m : ℝ) ^ (2 / p.toReal)) / Real.pi)) Filter.atTop (nhds 0) :=
    (Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp hdiv)).congr
      fun m ↦ by simp [neg_div]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hexp_zero
    (fun _ ↦ measureReal_nonneg) (fun m ↦ (truncationDelta_lt_exp hp hp_top m).le)

/-- Reduction of the $\mu$-average error of any deterministic non-adaptive algorithm $A$ to the
noisy center-identification tail probability on `mixtureAmbientMeasure`. -/
theorem avgErrorENNReal_truncatedMixtureMeasure_ge {p q : ℝ≥0∞} {m k n : ℕ}
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hkm : k ≤ m) {ε : ℝ} (hε : 0 < ε) (A : DetNonadaAlg p q m n) :
    ENNReal.ofReal (((mixtureAmbientMeasure m k).real
        {ω | ε ≤ ‖A.eval (mixtureVec p m k ω) - rescaledCenter p q m k ω.1‖} -
      truncationDelta p m) * ε - ∫ z, ‖truncSigma p m • z‖ ∂stdGaussianLp q m) ≤
      avgErrorENNReal (truncatedMixtureMeasure p m k) A := by
  classical
  let _ : Fact (1 ≤ p) := ⟨hp⟩
  let _ : Fact (1 ≤ q) := ⟨hq⟩
  let _ := isProbabilityMeasure_uniformSparseMeasure hkm
  let P : Measure ((Fin m → ℝ) × (Fin m → ℝ)) := mixtureAmbientMeasure m k
  let _ : IsProbabilityMeasure P := isProbabilityMeasure_mixtureAmbientMeasure hkm
  let X := mixtureVec p m k
  let Ω' := truncEvent p m
  let E_ε : Set ((Fin m → ℝ) × (Fin m → ℝ)) :=
    {ω | ε ≤ ‖A.eval (X ω) - rescaledCenter p q m k ω.1‖}
  have hX_meas : Measurable X := measurable_mixtureVec p m k
  have hΩ'_meas : MeasurableSet Ω' := by
    change MeasurableSet {ω : (Fin m → ℝ) × (Fin m → ℝ) |
      ‖WithLp.toLp p (truncSigma p m • ω.2)‖ ≤ 1 / 2}
    exact measurableSet_le (by fun_prop) measurable_const
  have hE_meas : MeasurableSet E_ε := measurableSet_le measurable_const
    (continuous_norm.measurable.comp (Measurable.sub (A.measurable_eval.comp hX_meas)
      ((measurable_rescaledCenter p q m k).comp measurable_fst)))
  let errFnX : LpSpace p m → ℝ≥0∞ := fun x ↦ ENNReal.ofReal ‖A.eval x - lpEmbed p q m x‖
  have herrX_meas : Measurable errFnX := ENNReal.measurable_ofReal.comp
    (continuous_norm.measurable.comp (Measurable.sub A.measurable_eval (measurable_lpEmbed p q m)))
  let errFn : ((Fin m → ℝ) × (Fin m → ℝ)) → ℝ≥0∞ := fun ω ↦ errFnX (X ω)
  let noiseFn : ((Fin m → ℝ) × (Fin m → ℝ)) → ℝ≥0∞ :=
    fun ω ↦ ENNReal.ofReal ‖WithLp.toLp q (truncSigma p m • ω.2)‖
  have herr_meas : Measurable errFn := herrX_meas.comp hX_meas
  have havg_eq : avgErrorENNReal (truncatedMixtureMeasure p m k) A =
      ∫⁻ ω, Ω'.indicator errFn ω ∂P := by
    rw [avgErrorENNReal_def, truncatedMixtureMeasure_def]
    change ∫⁻ x, errFnX x ∂((P.restrict Ω').map X) = ∫⁻ ω, Ω'.indicator errFn ω ∂P
    rw [lintegral_map herrX_meas hX_meas, lintegral_indicator hΩ'_meas]
  have hnoise_int : Integrable (fun z : LpSpace q m ↦ ‖truncSigma p m • z‖)
      (stdGaussianLp q m) := by
    have hcongr : (fun z : LpSpace q m ↦ ‖truncSigma p m • z‖) =
        fun z ↦ |truncSigma p m| * ‖z‖ := funext fun z ↦ by rw [norm_smul, Real.norm_eq_abs]
    rw [hcongr]; exact (integrable_norm_stdGaussianLp hq m).const_mul _
  have hnoise_eq : ENNReal.ofReal (∫ z, ‖truncSigma p m • z‖ ∂stdGaussianLp q m) =
      ∫⁻ ω, noiseFn ω ∂P := by
    rw [ofReal_integral_eq_lintegral_ofReal hnoise_int (.of_forall fun _ ↦ norm_nonneg _),
      stdGaussianLp_def]
    let fz : LpSpace q m → ℝ≥0∞ := fun z ↦ ENNReal.ofReal ‖truncSigma p m • z‖
    have hfz_meas : Measurable fz := by dsimp [fz]; fun_prop
    change ∫⁻ z, fz z ∂((stdGaussianPi m).map (WithLp.toLp q)) = ∫⁻ ω, noiseFn ω ∂P
    rw [lintegral_map hfz_meas (WithLp.measurable_toLp q _)]
    have hsnd : P.map Prod.snd = stdGaussianPi m := Measure.snd_prod
    change ∫⁻ z, (fz ∘ WithLp.toLp q) z ∂(stdGaussianPi m) = ∫⁻ ω, noiseFn ω ∂P
    rw [← hsnd]; exact lintegral_map (hfz_meas.comp (WithLp.measurable_toLp q _)) measurable_snd
  have hpt : ∀ ω, (Ω' ∩ E_ε).indicator (fun _ ↦ ENNReal.ofReal ε) ω ≤
      Ω'.indicator errFn ω + noiseFn ω := fun ω ↦ by
    by_cases hmem : ω ∈ Ω' ∩ E_ε
    · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem.1]
      have hembed_X : lpEmbed p q m (X ω) =
          rescaledCenter p q m k ω.1 + WithLp.toLp q (truncSigma p m • ω.2) := by
        ext j; simp [X, mixtureVec_def]
      have hdecomp : A.eval (X ω) - rescaledCenter p q m k ω.1 =
          (A.eval (X ω) - lpEmbed p q m (X ω)) + WithLp.toLp q (truncSigma p m • ω.2) := by
        rw [hembed_X]; abel
      have h1 : ε ≤ ‖A.eval (X ω) - rescaledCenter p q m k ω.1‖ := hmem.2
      rw [hdecomp] at h1
      exact (ENNReal.ofReal_le_ofReal (h1.trans (norm_add_le _ _))).trans_eq
        (ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _))
    · rw [Set.indicator_of_notMem hmem]; positivity
  have hlint : ∫⁻ ω, (Ω' ∩ E_ε).indicator (fun _ ↦ ENNReal.ofReal ε) ω ∂P ≤
      ∫⁻ ω, (Ω'.indicator errFn ω + noiseFn ω) ∂P := lintegral_mono hpt
  rw [lintegral_indicator (hΩ'_meas.inter hE_meas), lintegral_const, Measure.restrict_apply .univ,
    Set.univ_inter, lintegral_add_left (herr_meas.indicator hΩ'_meas), ← havg_eq, ← hnoise_eq,
    show ENNReal.ofReal ε * P (Ω' ∩ E_ε) = ENNReal.ofReal (P.real (Ω' ∩ E_ε) * ε) by
      rw [mul_comm (P.real _), ENNReal.ofReal_mul hε.le, Measure.real,
        ENNReal.ofReal_toReal (measure_ne_top P _)]] at hlint
  have hcompl_eq : P.real Ω'ᶜ = truncationDelta p m := by
    have hset : Ω'ᶜ = Set.univ ×ˢ {z : Fin m → ℝ |
        (1 : ℝ) / 2 < ‖WithLp.toLp p (truncSigma p m • z)‖} := by ext ω; simp [Ω', truncEvent_def]
    have hmeas_z : MeasurableSet {z : LpSpace p m | (1 : ℝ) / 2 < ‖truncSigma p m • z‖} :=
      measurableSet_lt measurable_const (by fun_prop)
    rw [Measure.real, hset]
    change ((uniformSparseMeasure m k).prod (stdGaussianPi m)
      (Set.univ ×ˢ {z | (1 : ℝ) / 2 < ‖WithLp.toLp p (truncSigma p m • z)‖})).toReal = _
    rw [Measure.prod_prod, measure_univ, one_mul, truncationDelta_def, Measure.real,
      stdGaussianLp_def, Measure.map_apply (WithLp.measurable_toLp p _) hmeas_z]; rfl
  have hprob_sub : P.real E_ε - truncationDelta p m ≤ P.real (Ω' ∩ E_ε) := by
    have hsub : E_ε ⊆ (Ω' ∩ E_ε) ∪ Ω'ᶜ := fun ω hω ↦
      if h : ω ∈ Ω' then Or.inl ⟨h, hω⟩ else Or.inr h
    linarith [(measureReal_mono hsub (measure_ne_top P _)).trans (measureReal_union_le _ _)]
  have hstep := (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hprob_sub hε.le)).trans hlint
  set a := (P.real E_ε - truncationDelta p m) * ε
  set c := ∫ z, ‖truncSigma p m • z‖ ∂stdGaussianLp q m
  have hc_nn : 0 ≤ c := integral_nonneg fun _ ↦ norm_nonneg _
  rcases le_or_gt (a - c) 0 with hle0 | hgt0
  · rw [ENNReal.ofReal_of_nonpos hle0]; positivity
  · refine (ENNReal.add_le_add_iff_right (a := ENNReal.ofReal c) ENNReal.ofReal_ne_top).mp ?_
    rwa [← ENNReal.ofReal_add hgt0.le hc_nn, sub_add_cancel]

/-! ### 2. Reconstructing centers from linear information -/

/-- Geometric half-ball intersection bound: for any $v \in \mathbb{R}^n$ with $\|v\|_2 \le R$ and
$r \ge 0$, at least half of the volume of $B_r(v)$ lies inside $B_{\sqrt{r^2 + R^2}}(0)$. -/
theorem half_volume_closedBall_le_inter_closedBall (n : ℕ) (v : EuclideanSpace ℝ (Fin n))
    {r R : ℝ} (hr : 0 ≤ r) (hR : ‖v‖ ≤ R) :
    (1 / 2) * (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).real
        (Metric.closedBall v r) ≤
      (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).real
        (Metric.closedBall v r ∩ Metric.closedBall 0 (Real.sqrt (r ^ 2 + R ^ 2))) := by
  let E := EuclideanSpace ℝ (Fin n)
  let μ : Measure E := MeasureTheory.volume
  let H : Set E := {y | inner ℝ y v ≤ inner ℝ v v}
  have hsub_inter : Metric.closedBall v r ∩ H ⊆
      Metric.closedBall v r ∩ Metric.closedBall 0 (Real.sqrt (r ^ 2 + R ^ 2)) := by
    rintro y ⟨hyr, hyH⟩; refine ⟨hyr, ?_⟩
    rw [Metric.mem_closedBall, dist_eq_norm] at hyr
    rw [Metric.mem_closedBall, dist_zero_right]; rw [Set.mem_ofPred_eq] at hyH
    have hyr_sq : ‖y - v‖ ^ 2 ≤ r ^ 2 :=
      sq_le_sq.mpr (by rwa [abs_of_nonneg (norm_nonneg (y - v)), abs_of_nonneg hr])
    have h1 := norm_sub_sq_real y v
    have h2 := real_inner_self_eq_norm_sq v
    have h3 := pow_le_pow_left₀ (norm_nonneg v) hR 2
    exact Real.le_sqrt_of_sq_le (by linarith)
  let τ : E → E := fun y ↦ (2 : ℝ) • v - y
  have hτ_inv : ∀ y : E, τ (τ y) = y := fun y ↦ by dsimp [τ]; abel
  have hτ_img_pre : ∀ S : Set E, τ '' S = ((-1 : ℝ) • ·) ⁻¹' (((2 : ℝ) • v + ·) ⁻¹' S) := by
    intro S; ext y; constructor
    · rintro ⟨x, hxS, rfl⟩; simp only [Set.mem_preimage]
      rwa [show (2 : ℝ) • v + (-1 : ℝ) • τ x = x by dsimp [τ]; module]
    · intro hy; simp only [Set.mem_preimage] at hy; refine ⟨τ y, ?_, hτ_inv y⟩
      rwa [show τ y = (2 : ℝ) • v + (-1 : ℝ) • y by dsimp [τ]; module]
  have hτ_vol : ∀ S : Set E, μ (τ '' S) = μ S := fun S ↦ by
    rw [hτ_img_pre S, μ.addHaar_preimage_smul (by norm_num : (-1 : ℝ) ≠ 0), abs_inv, abs_pow,
      abs_neg, abs_one, one_pow, inv_one, ENNReal.ofReal_one, one_mul, measure_preimage_add]
  have hcover : Metric.closedBall v r ⊆
      (Metric.closedBall v r ∩ H) ∪ τ '' (Metric.closedBall v r ∩ H) := fun y hy ↦ by
    by_cases hyH : inner ℝ y v ≤ inner ℝ v v
    · exact Or.inl ⟨hy, hyH⟩
    · refine Or.inr ⟨τ y, ⟨?_, ?_⟩, hτ_inv y⟩
      · rw [Metric.mem_closedBall, dist_eq_norm] at hy ⊢
        rwa [show τ y - v = -(y - v) by dsimp [τ]; module, norm_neg]
      · rw [Set.mem_ofPred_eq]
        linarith [show inner ℝ (τ y) v = 2 * inner ℝ v v - inner ℝ y v by
          dsimp [τ]; rw [inner_sub_left, real_inner_smul_left]]
  have hmeas_bound : μ (Metric.closedBall v r) ≤
      2 * μ (Metric.closedBall v r ∩ Metric.closedBall 0 (Real.sqrt (r ^ 2 + R ^ 2))) := by
    calc μ (Metric.closedBall v r)
        ≤ μ (Metric.closedBall v r ∩ H) + μ (τ '' (Metric.closedBall v r ∩ H)) :=
          (measure_mono hcover).trans (measure_union_le _ _)
      _ = 2 * μ (Metric.closedBall v r ∩ H) := by rw [hτ_vol, two_mul]
      _ ≤ _ := by gcongr
  have hfin_inter :
      μ (Metric.closedBall v r ∩ Metric.closedBall 0 (Real.sqrt (r ^ 2 + R ^ 2))) ≠ ⊤ :=
    ((measure_mono Set.inter_subset_left).trans_lt measure_closedBall_lt_top).ne
  have hreal_bound := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hfin_inter)
    hmeas_bound
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofNat] at hreal_bound
  change (1 / 2) * μ.real (Metric.closedBall v r) ≤
    μ.real (Metric.closedBall v r ∩ Metric.closedBall 0 (Real.sqrt (r ^ 2 + R ^ 2)))
  rw [Measure.real, Measure.real]; linarith

/-- Uniform discrete measure on `Fin M`, assigning mass $1 / M$ to each index when $1 \le M$. -/
def uniformFinMeasure (M : ℕ) : Measure (Fin M) := (M : ℝ≥0∞)⁻¹ • Measure.count

/-- Unfolding lemma for `uniformFinMeasure`. -/
theorem uniformFinMeasure_def (M : ℕ) :
    uniformFinMeasure M = (M : ℝ≥0∞)⁻¹ • Measure.count := by rfl

/-- For $1 \le M$, `uniformFinMeasure M` is a probability measure. -/
theorem isProbabilityMeasure_uniformFinMeasure {M : ℕ} (hM : 1 ≤ M) :
    IsProbabilityMeasure (uniformFinMeasure M) where
  measure_univ := by
    rw [uniformFinMeasure_def, smul_apply, smul_eq_mul, ← Finset.coe_univ,
      Measure.count_apply_finset, Finset.card_univ, Fintype.card_fin,
      ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (by omega)) (ENNReal.natCast_ne_top M)]

private lemma norm_zero_lpSpace' (q : ℝ≥0∞) (m : ℕ) : ‖(0 : LpSpace q m)‖ = 0 := by
  rcases q.trichotomy with rfl | rfl | hq
  · simp [PiLp.norm_eq_card]
  · let _ : Fact (1 ≤ (∞ : ℝ≥0∞)) := ⟨le_top⟩; exact norm_zero
  · simp [PiLp.norm_eq_sum hq, Real.zero_rpow hq.ne', Real.zero_rpow (inv_ne_zero hq.ne')]

private def stdGaussianDensityE (n : ℕ) (z : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (2 * Real.pi) ^ (-(n : ℝ) / 2) * Real.exp (-‖z‖ ^ 2 / 2)

private lemma stdGaussianDensityE_nonneg (n : ℕ) (z : EuclideanSpace ℝ (Fin n)) :
    0 ≤ stdGaussianDensityE n z := by unfold stdGaussianDensityE; positivity

private lemma measurable_stdGaussianDensityE (n : ℕ) :
    Measurable (stdGaussianDensityE n) := by unfold stdGaussianDensityE; fun_prop

private lemma stdGaussianLp_two_eq_withDensity (n : ℕ) :
    stdGaussianLp 2 n = (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).withDensity
      (fun z ↦ ENNReal.ofReal (stdGaussianDensityE n z)) := by
  have hpi_dens : stdGaussianPi n = (MeasureTheory.volume : Measure (Fin n → ℝ)).withDensity
      (fun x ↦ ENNReal.ofReal (stdGaussianDensityE n (WithLp.toLp 2 x))) := by
    have hprod_eq : ∀ x : Fin n → ℝ,
        ∏ k : Fin n, gaussianPDFReal 0 1 (x k) = stdGaussianDensityE n (WithLp.toLp 2 x) := by
      intro x; simp_rw [TauCeti.Probability.gaussianPDFReal_zero_one]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ← Real.exp_sum, Finset.sum_neg_distrib, ← Finset.sum_div]
      have hconst : ((Real.sqrt (2 * Real.pi))⁻¹) ^ n = (2 * Real.pi) ^ (-(n : ℝ) / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (by positivity : 0 ≤ 2 * Real.pi),
          ← Real.rpow_natCast, ← Real.rpow_mul (by positivity : 0 ≤ 2 * Real.pi)]; congr 1; ring
      have hnorm : ∑ k : Fin n, x k ^ 2 = ‖WithLp.toLp 2 x‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]; simp
      rw [hconst, hnorm, stdGaussianDensityE]; congr 2; ring
    rw [stdGaussianPi_def]; refine Measure.pi_eq fun s hs ↦ ?_
    rw [withDensity_apply _ (MeasurableSet.univ_pi hs),
      ← lintegral_indicator (MeasurableSet.univ_pi hs)]
    have hind_eq : ∀ x : Fin n → ℝ,
        (Set.univ.pi s).indicator
            (fun x ↦ ENNReal.ofReal (stdGaussianDensityE n (WithLp.toLp 2 x))) x =
          ENNReal.ofReal (∏ k : Fin n, (s k).indicator (gaussianPDFReal 0 1) (x k)) := fun x ↦ by
      by_cases hx : x ∈ Set.univ.pi s
      · rw [Set.indicator_of_mem hx, ← hprod_eq x]; congr 1
        exact Finset.prod_congr rfl fun k _ ↦
          (Set.indicator_of_mem (hx k (Set.mem_univ k)) (gaussianPDFReal 0 1)).symm
      · rw [Set.indicator_of_notMem hx]
        simp only [Set.mem_univ_pi, not_forall] at hx; obtain ⟨k₀, hk₀⟩ := hx
        rw [Finset.prod_eq_zero (Finset.mem_univ k₀)
          (Set.indicator_of_notMem hk₀ (gaussianPDFReal 0 1)), ENNReal.ofReal_zero]
    simp_rw [hind_eq]
    have hint_k : ∀ k : Fin n,
        Integrable ((s k).indicator (gaussianPDFReal 0 1)) MeasureTheory.volume := fun k ↦ by
      have h1 : Integrable (fun x : ℝ ↦ gaussianPDFReal 0 1 x • (1 : ℝ)) MeasureTheory.volume :=
        (TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
          one_ne_zero).mp (integrable_const 1)
      simp only [smul_eq_mul, mul_one] at h1; exact h1.indicator (hs k)
    have hint_prod : Integrable (fun x : Fin n → ℝ ↦
        ∏ k : Fin n, (s k).indicator (gaussianPDFReal 0 1) (x k)) MeasureTheory.volume := by
      rw [volume_pi]; exact Integrable.fintype_prod hint_k
    have hpdf_nn : ∀ k t, 0 ≤ (s k).indicator (gaussianPDFReal 0 1) t :=
      fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ gaussianPDFReal_nonneg _ _ _) _
    rw [← ofReal_integral_eq_lintegral_ofReal hint_prod
        (.of_forall fun _ ↦ Finset.prod_nonneg fun k _ ↦ hpdf_nn k _),
      integral_fintype_prod_volume_eq_prod,
      ENNReal.ofReal_prod_of_nonneg (fun k _ ↦ integral_nonneg (hpdf_nn k))]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [ofReal_integral_eq_lintegral_ofReal (hint_k k) (.of_forall (hpdf_nn k))]
    have hind_ofReal : (fun t : ℝ ↦ ENNReal.ofReal ((s k).indicator (gaussianPDFReal 0 1) t)) =
        (s k).indicator (gaussianPDF 0 1) := funext fun t ↦ by
      by_cases ht : t ∈ s k <;> simp [ht, gaussianPDF_def]
    rw [lintegral_congr_ae (.of_forall (congrFun hind_ofReal)), lintegral_indicator (hs k),
      ← withDensity_apply _ (hs k), ← gaussianReal_of_var_ne_zero 0 one_ne_zero]
  ext A hA
  let e := MeasurableEquiv.toLp 2 (Fin n → ℝ)
  rw [stdGaussianLp_def, Measure.map_apply (WithLp.measurable_toLp 2 _) hA, hpi_dens,
    withDensity_apply _ ((WithLp.measurable_toLp 2 _) hA), withDensity_apply _ hA,
    ← (PiLp.volume_preserving_toLp (Fin n)).map_eq]
  exact (setLIntegral_map hA
    (ENNReal.measurable_ofReal.comp (measurable_stdGaussianDensityE n)) e.measurable).symm

private lemma stdGaussianLp_two_shift_eq_layercake (n : ℕ) (v₀ : EuclideanSpace ℝ (Fin n))
    {B : Set (EuclideanSpace ℝ (Fin n))} (hB : MeasurableSet B) :
    (stdGaussianLp 2 n) {z | v₀ + z ∈ B} = ∫⁻ t in Set.Ioi (0 : ℝ),
      (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n)))
        (B ∩ {y | t ≤ stdGaussianDensityE n (y - v₀)}) := by
  let E := EuclideanSpace ℝ (Fin n)
  let μ : Measure E := MeasureTheory.volume
  have hpre_meas : MeasurableSet {z : E | v₀ + z ∈ B} := (measurable_const_add v₀) hB
  rw [stdGaussianLp_two_eq_withDensity n, withDensity_apply _ hpre_meas,
    ← lintegral_indicator hpre_meas]
  let g : E → ℝ := B.indicator (fun y ↦ stdGaussianDensityE n (y - v₀))
  have hg_meas : Measurable g :=
    ((measurable_stdGaussianDensityE n).comp (measurable_id.sub measurable_const)).indicator hB
  have hshift : (∫⁻ z : E, ({z | v₀ + z ∈ B}).indicator
      (fun z ↦ ENNReal.ofReal (stdGaussianDensityE n z)) z ∂μ) =
      ∫⁻ y : E, ENNReal.ofReal (g y) ∂μ := by
    rw [← lintegral_add_left_eq_self (fun y ↦ ENNReal.ofReal (g y)) v₀]
    exact lintegral_congr fun z ↦ by by_cases hz : v₀ + z ∈ B <;> simp [g, hz]
  rw [hshift, lintegral_eq_lintegral_meas_le μ
    (.of_forall fun y ↦ Set.indicator_nonneg (fun _ _ ↦ stdGaussianDensityE_nonneg n _) y)
    hg_meas.aemeasurable]
  refine setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  rw [Set.mem_Ioi] at ht; congr 1; ext y; constructor
  · intro hy; rw [Set.mem_ofPred_eq] at hy
    by_cases hyB : y ∈ B
    · exact ⟨hyB, by simpa [g, hyB] using hy⟩
    · simp [hyB] at hy; linarith
  · rintro ⟨hyB, hty⟩; rw [Set.mem_ofPred_eq]; simpa [g, hyB] using hty

private theorem identify_center_error_prob_ge_core {q : ℝ≥0∞} {m n M : ℕ} (hn : 16 ≤ n)
    {ε R α β : ℝ} (hε : 0 < ε) (hR : 0 < R) (hβ : 0 < β) (hαβ : 0 ≤ α / 2 - 1 / β)
    (u : Fin M → LpSpace q m) (v : Fin M → (Fin n → ℝ))
    (hI_card : α * (M : ℝ) ≤
      ((Finset.univ.filter fun i : Fin M ↦ ‖WithLp.toLp 2 (v i)‖ ≤ R).card : ℝ))
    (hR_bound : 2 * R ^ 2 ≤ Real.log ((M : ℝ) /
      (β * ((⨆ x : LpSpace q m,
        (Finset.univ.filter fun i : Fin M ↦ ‖x - u i‖ < ε).card : ℕ) : ℝ))))
    (φ : (Fin n → ℝ) → LpSpace q m) :
    (α / 2 - 1 / β) / 2 ≤ ((uniformFinMeasure M).prod (stdGaussianPi n)).real
      {ω : Fin M × (Fin n → ℝ) | ε ≤ ‖φ (v ω.1 + ω.2) - u ω.1‖} := by
  classical
  let K : ℕ := ⨆ x : LpSpace q m, (Finset.univ.filter fun i : Fin M ↦ ‖x - u i‖ < ε).card
  change 2 * R ^ 2 ≤ Real.log ((M : ℝ) / (β * (K : ℝ))) at hR_bound
  have hlog_pos : 0 < Real.log ((M : ℝ) / (β * (K : ℝ))) := lt_of_lt_of_le (by positivity) hR_bound
  have hM_pos : 0 < M := by
    by_contra hM0; have h0 : M = 0 := by omega
    subst h0; simp at hlog_pos
  have hK_bdd : BddAbove (Set.range fun x : LpSpace q m ↦
      (Finset.univ.filter fun i : Fin M ↦ ‖x - u i‖ < ε).card) :=
    ⟨M, by rintro _ ⟨x, rfl⟩; simpa using Finset.card_filter_le (Finset.univ : Finset (Fin M)) _⟩
  have hcard_le_K : ∀ x : LpSpace q m,
      (Finset.univ.filter fun i : Fin M ↦ ‖x - u i‖ < ε).card ≤ K := fun x ↦ le_ciSup hK_bdd x
  have hK_pos : 0 < K := by
    let i₀ : Fin M := ⟨0, hM_pos⟩
    have hi₀ : i₀ ∈ Finset.univ.filter (fun i : Fin M ↦ ‖u i₀ - u i‖ < ε) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, by rw [sub_self, norm_zero_lpSpace' q m]; exact hε⟩
    exact lt_of_lt_of_le (Finset.card_pos.mpr ⟨i₀, hi₀⟩) (hcard_le_K (u i₀))
  have hK_real_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK_pos
  have hquot_pos : 0 < (M : ℝ) / (β * (K : ℝ)) := by positivity
  let _ := isProbabilityMeasure_uniformFinMeasure hM_pos
  let P : Measure (Fin M × (Fin n → ℝ)) := (uniformFinMeasure M).prod (stdGaussianPi n)
  let E_raw : Set (Fin M × (Fin n → ℝ)) := {ω | ε ≤ ‖φ (v ω.1 + ω.2) - u ω.1‖}
  let W : Set (Fin M × (Fin n → ℝ)) := toMeasurable P E_raw
  have hW_meas : MeasurableSet W := measurableSet_toMeasurable P E_raw
  let E := EuclideanSpace ℝ (Fin n)
  let μ : Measure E := MeasureTheory.volume
  let vE : Fin M → E := fun i ↦ WithLp.toLp 2 (v i)
  let B : Fin M → Set E := fun i ↦ {y : E | (i, WithLp.ofLp (y - vE i)) ∈ W}
  have hB_meas : ∀ i : Fin M, MeasurableSet (B i) := fun i ↦
    (measurable_const.prodMk ((PiLp.continuous_ofLp 2 _).measurable.comp
      (measurable_id.sub measurable_const))) hW_meas
  have hB_compl_card : ∀ (ℐ : Finset (Fin M)) (y : E),
      (ℐ.filter fun i ↦ y ∉ B i).card ≤ K := fun ℐ y ↦ by
    refine (Finset.card_le_card fun i hi ↦ ?_).trans (hcard_le_K (φ (WithLp.ofLp y)))
    have hnotE : (i, WithLp.ofLp (y - vE i)) ∉ E_raw :=
      fun h ↦ (Finset.mem_filter.mp hi).2 (subset_toMeasurable P E_raw h)
    rw [Set.mem_ofPred_eq, not_le] at hnotE
    have hv_add : v i + WithLp.ofLp (y - vE i) = WithLp.ofLp y := by
      ext k; change v i k + (y.ofLp k - v i k) = y.ofLp k; ring
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, by simpa [hv_add] using hnotE⟩
  let ℐ : Finset (Fin M) := Finset.univ.filter fun i : Fin M ↦ ‖vE i‖ ≤ R
  have hPW_decomp : (M : ℝ≥0∞)⁻¹ * ∑ i ∈ ℐ, (stdGaussianLp 2 n) {z : E | vE i + z ∈ B i} ≤ P W := by
    rw [Measure.prod_apply hW_meas, uniformFinMeasure_def,
      lintegral_smul_measure, lintegral_count, tsum_fintype, smul_eq_mul]
    have hslice : ∀ i : Fin M,
        (stdGaussianLp 2 n) {z : E | vE i + z ∈ B i} = (stdGaussianPi n) (Prod.mk i ⁻¹' W) := by
      intro i; rw [stdGaussianLp_def]
      change ((stdGaussianPi n).map (WithLp.toLp 2)) ((vE i + ·) ⁻¹' B i) = _
      rw [Measure.map_apply (WithLp.measurable_toLp 2 _)
        ((measurable_const_add (vE i)) (hB_meas i))]
      congr 1; ext z
      have hsub_eq : WithLp.ofLp ((vE i + WithLp.toLp 2 z) - vE i) = z := by
        ext k; change (v i k + z k) - v i k = z k; ring
      change (i, WithLp.ofLp ((vE i + WithLp.toLp 2 z) - vE i)) ∈ W ↔ (i, z) ∈ W; rw [hsub_eq]
    simp_rw [← hslice]
    have hsub_sum := Finset.sum_le_sum_of_subset (f := fun i ↦
      (stdGaussianLp 2 n) {z : E | vE i + z ∈ B i}) (Finset.subset_univ ℐ)
    gcongr
  let S_out : Set E := {z : E | Real.sqrt (n : ℝ) / 2 ≤ ‖z‖}
  have hS_out_meas : MeasurableSet S_out := measurableSet_le measurable_const measurable_norm
  let T_n : ℝ := (2 * Real.pi) ^ (-(n : ℝ) / 2) * Real.exp (-(n : ℝ) / 8)
  have hlevel_bound : ∀ t ∈ Set.Ioi (0 : ℝ),
      ENNReal.ofReal ((α / 2 - 1 / β) * (M : ℝ)) *
          μ (S_out ∩ {y : E | t ≤ stdGaussianDensityE n y}) ≤
        ∑ i ∈ ℐ, μ (B i ∩ {y : E | t ≤ stdGaussianDensityE n (y - vE i)}) := by
    intro t ht; rw [Set.mem_Ioi] at ht
    rcases lt_or_ge T_n t with ht_gt | ht_le
    · have hempty : S_out ∩ {y : E | t ≤ stdGaussianDensityE n y} = ∅ := by
        ext y; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
          iff_false, not_and]
        intro hyS hty
        have hsq : (n : ℝ) / 4 ≤ ‖y‖ ^ 2 := by
          have h1 := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ Real.sqrt (n : ℝ) / 2) hyS 2
          rwa [div_pow, Real.sq_sqrt (Nat.cast_nonneg n), show (2 : ℝ) ^ 2 = 4 by norm_num] at h1
        have hdens_le : stdGaussianDensityE n y ≤ T_n :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
        linarith
      rw [hempty, measure_empty, mul_zero]; positivity
    · have h2pi_pos : (0 : ℝ) < (2 * Real.pi) ^ ((n : ℝ) / 2) := by positivity
      have hprod_pos : 0 < (2 * Real.pi) ^ ((n : ℝ) / 2) * t := mul_pos h2pi_pos ht
      have h2pi_T : (2 * Real.pi) ^ ((n : ℝ) / 2) * T_n = Real.exp (-(n : ℝ) / 8) := by
        dsimp [T_n]; rw [← mul_assoc, ← Real.rpow_add (by positivity : (0 : ℝ) < 2 * Real.pi),
          show (n : ℝ) / 2 + -(n : ℝ) / 2 = 0 by ring, Real.rpow_zero, one_mul]
      have hlog_le : Real.log ((2 * Real.pi) ^ ((n : ℝ) / 2) * t) ≤ -(n : ℝ) / 8 :=
        (Real.log_le_iff_le_exp hprod_pos).mpr
          (h2pi_T ▸ mul_le_mul_of_nonneg_left ht_le h2pi_pos.le)
      let r : ℝ := Real.sqrt (-2 * Real.log ((2 * Real.pi) ^ ((n : ℝ) / 2) * t))
      have hn_real : (16 : ℝ) ≤ n := by exact_mod_cast hn
      have hr_sq_eq : r ^ 2 = -2 * Real.log ((2 * Real.pi) ^ ((n : ℝ) / 2) * t) :=
        Real.sq_sqrt (by linarith)
      have hr_sq_ge : (n : ℝ) / 4 ≤ r ^ 2 := by linarith
      have hr_pos : 0 < r := by
        by_contra hr0; push Not at hr0
        have : r = 0 := le_antisymm hr0 (Real.sqrt_nonneg _)
        rw [this] at hr_sq_ge; linarith
      have hball_eq : ∀ v₀ : E,
          {y : E | t ≤ stdGaussianDensityE n (y - v₀)} = Metric.closedBall v₀ r := fun v₀ ↦ by
        ext y; rw [Set.mem_ofPred_eq, Metric.mem_closedBall, dist_eq_norm, stdGaussianDensityE]
        have hinv : (2 * Real.pi) ^ (-(n : ℝ) / 2) = ((2 * Real.pi) ^ ((n : ℝ) / 2))⁻¹ := by
          rw [← Real.rpow_neg (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]; congr 1; ring
        rw [hinv, ← div_eq_inv_mul, le_div_iff₀' h2pi_pos, ← Real.log_le_iff_le_exp hprod_pos]
        exact ⟨fun hle ↦ (abs_of_nonneg (norm_nonneg (y - v₀))) ▸ (abs_of_nonneg hr_pos.le) ▸
          sq_le_sq.mp (by linarith),
          fun hle ↦ by linarith [pow_le_pow_left₀ (norm_nonneg (y - v₀)) hle 2]⟩
      let ρ : ℝ := Real.sqrt (r ^ 2 + R ^ 2)
      have hρ_pos : 0 < ρ := Real.sqrt_pos.mpr (by positivity)
      let B_ρ : Set E := Metric.closedBall 0 ρ
      let V_n : ℝ := μ.real (Metric.ball 0 1)
      have hV_nonneg : 0 ≤ V_n := measureReal_nonneg
      have hvol_ball : ∀ (c : E) {rad : ℝ}, 0 ≤ rad →
          μ.real (Metric.closedBall c rad) = rad ^ n * V_n := fun c _ hrad ↦ by
        rw [μ.addHaar_real_closedBall c hrad, finrank_euclideanSpace_fin]
      have hsum_compl_Bρ : ∑ i ∈ ℐ, μ.real ((B i)ᶜ ∩ B_ρ) ≤ (K : ℝ) * ρ ^ n * V_n := by
        have hBρ_fin : μ B_ρ < ⊤ := measure_closedBall_lt_top
        have h1_int : IntegrableOn (fun _ : E ↦ (1 : ℝ)) B_ρ μ :=
          integrableOn_const (C := (1 : ℝ)) hBρ_fin.ne
        have hterm_int : ∀ i ∈ ℐ,
            μ.real ((B i)ᶜ ∩ B_ρ) = ∫ y in B_ρ, ((B i)ᶜ).indicator (fun _ ↦ (1 : ℝ)) y ∂μ := by
          intro i _; rw [setIntegral_indicator (hB_meas i).compl, setIntegral_const, smul_eq_mul,
            mul_one, Set.inter_comm]
        rw [Finset.sum_congr rfl hterm_int,
          ← integral_finsetSum ℐ (fun i _ ↦ h1_int.indicator (hB_meas i).compl)]
        have hpt_K : ∀ y : E,
            ∑ i ∈ ℐ, ((B i)ᶜ).indicator (fun _ ↦ (1 : ℝ)) y ≤ (K : ℝ) := fun y ↦ by
          have hsum_card : ∑ i ∈ ℐ, ((B i)ᶜ).indicator (fun _ ↦ (1 : ℝ)) y =
              ((ℐ.filter fun i ↦ y ∉ B i).card : ℝ) := by
            rw [Finset.card_filter, Nat.cast_sum]
            exact Finset.sum_congr rfl fun i _ ↦ by by_cases hy : y ∈ B i <;> simp [hy]
          rw [hsum_card]; exact_mod_cast hB_compl_card ℐ y
        have hint_le := integral_mono
          (integrable_finsetSum ℐ fun i _ ↦ h1_int.indicator (hB_meas i).compl)
          (integrableOn_const (C := (K : ℝ)) hBρ_fin.ne) hpt_K
        rw [setIntegral_const, smul_eq_mul, mul_comm, hvol_ball 0 hρ_pos.le] at hint_le; linarith
      have hsum_real : ((ℐ.card : ℝ) / 2 * r ^ n - (K : ℝ) * ρ ^ n) * V_n ≤
          ∑ i ∈ ℐ, μ.real (B i ∩ Metric.closedBall (vE i) r) := by
        have hterm_ge : ∀ i ∈ ℐ, (1 / 2) * (r ^ n * V_n) - μ.real ((B i)ᶜ ∩ B_ρ) ≤
            μ.real (B i ∩ Metric.closedBall (vE i) r) := fun i hi ↦ by
          have hhalf := half_volume_closedBall_le_inter_closedBall n (vE i) hr_pos.le
            (Finset.mem_filter.mp hi).2
          rw [hvol_ball (vE i) hr_pos.le] at hhalf
          let L_ρ : Set E := Metric.closedBall (vE i) r ∩ B_ρ
          have hLρ_meas : MeasurableSet L_ρ :=
            MeasurableSet.inter measurableSet_closedBall measurableSet_closedBall
          have hLρ_fin : μ L_ρ ≠ ⊤ :=
            ((measure_mono Set.inter_subset_left).trans_lt measure_closedBall_lt_top).ne
          have hsplit : μ.real L_ρ = μ.real (L_ρ ∩ B i) + μ.real (L_ρ ∩ (B i)ᶜ) := by
            have hdisj : Disjoint (L_ρ ∩ B i) (L_ρ ∩ (B i)ᶜ) :=
              Disjoint.mono Set.inter_subset_right Set.inter_subset_right disjoint_compl_right
            have hunion : L_ρ ∩ B i ∪ L_ρ ∩ (B i)ᶜ = L_ρ := by
              ext y; exact ⟨by rintro (⟨hy, _⟩ | ⟨hy, _⟩) <;> exact hy,
                fun hy ↦ if hyB : y ∈ B i then Or.inl ⟨hy, hyB⟩ else Or.inr ⟨hy, hyB⟩⟩
            conv_lhs => rw [← hunion]
            exact measureReal_union hdisj (hLρ_meas.inter (hB_meas i).compl)
              ((measure_mono Set.inter_subset_left).trans_lt hLρ_fin.lt_top).ne
              ((measure_mono Set.inter_subset_left).trans_lt hLρ_fin.lt_top).ne
          have hle_Bi : μ.real (L_ρ ∩ B i) ≤ μ.real (B i ∩ Metric.closedBall (vE i) r) :=
            measureReal_mono (fun _ ⟨⟨hyr, _⟩, hyB⟩ ↦ ⟨hyB, hyr⟩)
              ((measure_mono Set.inter_subset_right).trans_lt measure_closedBall_lt_top).ne
          have hle_compl : μ.real (L_ρ ∩ (B i)ᶜ) ≤ μ.real ((B i)ᶜ ∩ B_ρ) :=
            measureReal_mono (fun _ ⟨⟨_, hyρ⟩, hyBc⟩ ↦ ⟨hyBc, hyρ⟩)
              ((measure_mono Set.inter_subset_right).trans_lt measure_closedBall_lt_top).ne
          change (1 / 2) * (r ^ n * V_n) ≤ μ.real L_ρ at hhalf; linarith
        have hsum_ge := Finset.sum_le_sum hterm_ge
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hsum_ge; linarith
      have hρr_pow : (K : ℝ) * ρ ^ n ≤ (1 / β) * (M : ℝ) * r ^ n := by
        have hn_pos : (0 : ℝ) < n := by linarith
        have hdiv_sq : (ρ / r) ^ 2 ≤
            Real.exp (2 * Real.log ((M : ℝ) / (β * (K : ℝ))) / (n : ℝ)) := by
          have h1 : (ρ / r) ^ 2 = 1 + R ^ 2 / r ^ 2 := by
            rw [div_pow, Real.sq_sqrt (by positivity : 0 ≤ r ^ 2 + R ^ 2)]; field_simp [hr_pos.ne']
          have h2 : R ^ 2 / r ^ 2 ≤ 4 * R ^ 2 / (n : ℝ) :=
            (div_le_div_of_nonneg_left (sq_nonneg R) (by positivity) hr_sq_ge).trans_eq (by ring)
          have h3 : 4 * R ^ 2 / (n : ℝ) ≤
              2 * Real.log ((M : ℝ) / (β * (K : ℝ))) / (n : ℝ) :=
            div_le_div_of_nonneg_right (by linarith) hn_pos.le
          linarith [Real.add_one_le_exp (2 * Real.log ((M : ℝ) / (β * (K : ℝ))) / (n : ℝ))]
        have hdiv_le : ρ / r ≤ Real.exp (Real.log ((M : ℝ) / (β * (K : ℝ))) / (n : ℝ)) := by
          have hsq_exp : (Real.exp (Real.log ((M : ℝ) / (β * (K : ℝ))) / (n : ℝ))) ^ 2 =
              Real.exp (2 * Real.log ((M : ℝ) / (β * (K : ℝ))) / (n : ℝ)) := by
            rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
          rw [← hsq_exp] at hdiv_sq
          exact (abs_of_nonneg (by positivity : 0 ≤ ρ / r)) ▸
            (abs_of_nonneg (Real.exp_pos _).le) ▸ sq_le_sq.mp hdiv_sq
        have hpow_le : (ρ / r) ^ n ≤ (M : ℝ) / (β * (K : ℝ)) :=
          (pow_le_pow_left₀ (by positivity) hdiv_le n).trans_eq
            ((Real.exp_nat_mul _ n).symm.trans (by
              rw [mul_div_cancel₀ _ hn_pos.ne', Real.exp_log hquot_pos]))
        calc (K : ℝ) * ρ ^ n
            = (K : ℝ) * ((ρ / r) ^ n * r ^ n) := by
                rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero n hr_pos.ne')]
          _ ≤ (K : ℝ) * (((M : ℝ) / (β * (K : ℝ))) * r ^ n) := by gcongr
          _ = (1 / β) * (M : ℝ) * r ^ n := by field_simp [hβ.ne', hK_real_pos.ne']
      have hcoef_ge : ((α / 2 - 1 / β) * (M : ℝ)) * (r ^ n * V_n) ≤
          ((ℐ.card : ℝ) / 2 * r ^ n - (K : ℝ) * ρ ^ n) * V_n := by
        rw [← mul_assoc]; refine mul_le_mul_of_nonneg_right ?_ hV_nonneg
        linarith [mul_le_mul_of_nonneg_right (by linarith : α / 2 * (M : ℝ) ≤ (ℐ.card : ℝ) / 2)
          (by positivity : 0 ≤ r ^ n)]
      have hSout_le : μ.real (S_out ∩ Metric.closedBall 0 r) ≤ r ^ n * V_n :=
        hvol_ball 0 hr_pos.le ▸
          measureReal_mono Set.inter_subset_right measure_closedBall_lt_top.ne
      have hreal_final := (mul_le_mul_of_nonneg_left hSout_le (by positivity)).trans
        (hcoef_ge.trans hsum_real)
      rw [show {y : E | t ≤ stdGaussianDensityE n y} = Metric.closedBall 0 r by
        simpa using hball_eq 0]; simp_rw [hball_eq]
      have hofReal := ENNReal.ofReal_le_ofReal hreal_final
      rw [ENNReal.ofReal_mul (by positivity), Measure.real, ENNReal.ofReal_toReal
          ((measure_mono Set.inter_subset_right).trans_lt measure_closedBall_lt_top).ne,
        ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ measureReal_nonneg)] at hofReal
      exact hofReal.trans_eq (Finset.sum_congr rfl fun i _ ↦ by
        rw [Measure.real, ENNReal.ofReal_toReal
          ((measure_mono Set.inter_subset_right).trans_lt measure_closedBall_lt_top).ne])
  have hmeas_lvl : ∀ (S : Set E), MeasurableSet S → ∀ v₀ : E,
      Measurable fun t : ℝ ↦ (MeasureTheory.volume : Measure E)
        (S ∩ {y : E | t ≤ stdGaussianDensityE n (y - v₀)}) :=
    fun S _ v₀ ↦ (Antitone.measurable fun _ _ ht12 ↦
      measure_mono fun _ hy ↦ ⟨hy.1, ht12.trans hy.2⟩)
  have hint_lvl : ENNReal.ofReal ((α / 2 - 1 / β) * (M : ℝ)) * (stdGaussianLp 2 n) S_out ≤
      ∑ i ∈ ℐ, (stdGaussianLp 2 n) {z : E | vE i + z ∈ B i} := by
    have hS_lc := stdGaussianLp_two_shift_eq_layercake n 0 hS_out_meas
    rw [show {z : E | (0 : E) + z ∈ S_out} = S_out by
      ext z; change (0 : E) + z ∈ S_out ↔ z ∈ S_out; rw [zero_add]] at hS_lc
    rw [hS_lc, Finset.sum_congr rfl fun i _ ↦
        stdGaussianLp_two_shift_eq_layercake n (vE i) (hB_meas i),
      ← lintegral_const_mul _ (hmeas_lvl S_out hS_out_meas 0),
      ← lintegral_finsetSum ℐ (fun i _ ↦ hmeas_lvl (B i) (hB_meas i) (vE i))]
    refine setLIntegral_mono' measurableSet_Ioi fun t ht ↦ ?_
    simp_rw [sub_zero]; exact hlevel_bound t ht
  have hM_mul : (M : ℝ≥0∞)⁻¹ *
      (ENNReal.ofReal ((α / 2 - 1 / β) * (M : ℝ)) * (stdGaussianLp 2 n) S_out) =
      ENNReal.ofReal (α / 2 - 1 / β) * (stdGaussianLp 2 n) S_out := by
    rw [← mul_assoc]; congr 1
    rw [ENNReal.ofReal_mul hαβ, ENNReal.ofReal_natCast, mul_comm _ (M : ℝ≥0∞), ← mul_assoc,
      ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hM_pos.ne') (ENNReal.natCast_ne_top M), one_mul]
  have hreal_P := ENNReal.toReal_mono (measure_ne_top P E_raw)
    (hM_mul ▸ (mul_le_mul_of_nonneg_left hint_lvl (by positivity)).trans
      (hPW_decomp.trans_eq (measure_toMeasurable E_raw)))
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hαβ] at hreal_P
  change (α / 2 - 1 / β) * (stdGaussianLp 2 n).real S_out ≤ P.real E_raw at hreal_P
  linarith [mul_le_mul_of_nonneg_left
    (one_half_le_measureReal_stdGaussianLp_two_norm_ge_half_sqrt hn) hαβ]

/-- Gaussian-mixture center-identification error probability lower bound: if $16 \le n$, at least
half of the projected centers $v_i$ lie in the Euclidean ball of radius $R > 0$, and
$2 R^2 \le \log(M / (8 K))$ where $K$ bounds the number of centers $u_i$ in any open $\ell_q$-ball
of radius $\varepsilon > 0$, then every reconstruction mapping $\varphi : \mathbb{R}^n \to \ell_q^m$
incurs error at least $\varepsilon$ with probability at least $1 / 16$. -/
theorem identify_center_error_prob_ge {q : ℝ≥0∞} {m n M : ℕ} (hn : 16 ≤ n) {ε R : ℝ} (hε : 0 < ε)
    (hR : 0 < R) (u : Fin M → LpSpace q m) (v : Fin M → (Fin n → ℝ))
    (hI_card : (M : ℝ) / 2 ≤
      ((Finset.univ.filter fun i : Fin M ↦ ‖WithLp.toLp 2 (v i)‖ ≤ R).card : ℝ))
    (hR_bound : 2 * R ^ 2 ≤ Real.log ((M : ℝ) / (8 * ((⨆ x : LpSpace q m,
      (Finset.univ.filter fun i : Fin M ↦ ‖x - u i‖ < ε).card : ℕ) : ℝ))))
    (φ : (Fin n → ℝ) → LpSpace q m) :
    (1 : ℝ) / 16 ≤ ((uniformFinMeasure M).prod (stdGaussianPi n)).real
      {ω : Fin M × (Fin n → ℝ) | ε ≤ ‖φ (v ω.1 + ω.2) - u ω.1‖} := by
  linarith [identify_center_error_prob_ge_core hn hε hR (β := 8) (by norm_num)
    (α := 1 / 2) (by norm_num) u v (by linarith) hR_bound φ]

/-- Orthonormal row reduction for deterministic non-adaptive algorithms: when $n \le m$ and
$\sigma > 0$, any algorithm $A = \varphi \circ N$ of cardinality $n$ can be represented as
$A(x) = \varphi'(B x)$ where $B \in \mathbb{R}^{n \times m}$ has orthogonal rows of squared
$\ell_2$-norm $\sigma^{-2}$ so that $B(\sigma Z_m) \sim \mathcal{N}(0, I_n)$ and $\varphi'$ is
Borel-measurable. -/
theorem exists_orthonormal_row_reduction {p q : ℝ≥0∞} {m n : ℕ} (hnm : n ≤ m) {σ : ℝ} (hσ : 0 < σ)
    (A : DetNonadaAlg p q m n) : ∃ (B : Matrix (Fin n) (Fin m) ℝ) (φ' : (Fin n → ℝ) → LpSpace q m),
      Measurable φ' ∧ (∀ x : LpSpace p m, A.eval x = φ' (B.mulVec (WithLp.ofLp x))) ∧
      (∀ r : Fin n, ∑ j : Fin m, (B r j) ^ 2 = σ⁻¹ ^ 2) ∧
      (stdGaussianPi m).map (fun z : Fin m → ℝ ↦ B.mulVec (σ • z)) = stdGaussianPi n := by
  let E := EuclideanSpace ℝ (Fin m)
  let g : Fin n → E := fun r ↦ WithLp.toLp 2 (fun j : Fin m ↦ A.info (PiLp.single p j (1 : ℝ)) r)
  have hinfo_inner : ∀ (x : LpSpace p m) (r : Fin n),
      A.info x r = inner ℝ (g r) (WithLp.toLp 2 (WithLp.ofLp x)) := fun x r ↦ by
    have hx : x = ∑ j : Fin m, x j • PiLp.single p j (1 : ℝ) :=
      WithLp.ofLp_injective p (funext fun j ↦ by rw [WithLp.ofLp_sum, Finset.sum_apply]; simp)
    conv_lhs => rw [hx, map_sum]
    rw [Finset.sum_apply, PiLp.inner_apply]; exact Finset.sum_congr rfl fun j _ ↦ by simp [g]
  let f : Fin m → E := fun i ↦ if hi : i.val < n then g ⟨i.val, hi⟩ else 0
  have hdim : Module.finrank ℝ E = Fintype.card (Fin m) := by simp [E]
  let b : OrthonormalBasis (Fin m) ℝ E := gramSchmidtOrthonormalBasis hdim f
  let B : Matrix (Fin n) (Fin m) ℝ := fun s j ↦ σ⁻¹ * (b (Fin.castLE hnm s)) j
  let M_coef : Matrix (Fin n) (Fin n) ℝ := fun r s ↦ σ * inner ℝ (b (Fin.castLE hnm s)) (g r)
  have hBs : ∀ (z : Fin m → ℝ) (s : Fin n),
      (B.mulVec z) s = σ⁻¹ * inner ℝ (b (Fin.castLE hnm s)) (WithLp.toLp 2 z) := fun z s ↦ by
    change ∑ j : Fin m, (σ⁻¹ * b (Fin.castLE hnm s) j) * z j = _
    rw [PiLp.inner_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [mul_assoc, mul_comm (z j)]
  have hA_eval : ∀ x : LpSpace p m, A.eval x = A.recon (M_coef.mulVec (B.mulVec (WithLp.ofLp x))) :=
    fun x ↦ by
      rw [DetNonadaAlg.eval_apply]; congr 1; ext r; rw [hinfo_inner x r]
      let i : Fin m := Fin.castLE hnm r
      have hfi : f i = g r := by simp [f, i, r.isLt]
      have hexpand : f i = ∑ k : Fin m, inner ℝ (b k) (f i) • b k := by
        simpa [b.repr_apply_apply] using (b.sum_repr (f i)).symm
      rw [← hfi]; conv_lhs => rw [hexpand, sum_inner]
      have hsplit :
          ∑ k : Fin m, inner ℝ (inner ℝ (b k) (f i) • b k) (WithLp.toLp 2 (WithLp.ofLp x)) =
          ∑ s : Fin n, inner ℝ (b (Fin.castLE hnm s)) (f i) *
            inner ℝ (b (Fin.castLE hnm s)) (WithLp.toLp 2 (WithLp.ofLp x)) := by
        rw [← Finset.sum_subset (Finset.subset_univ ((Finset.univ : Finset (Fin n)).image
          (Fin.castLE hnm)))]
        · rw [Finset.sum_image (fun _ _ _ _ h ↦ (Fin.castLE_injective hnm) h)]
          exact Finset.sum_congr rfl fun s _ ↦ real_inner_smul_left _ _ _
        · intro k _ hk_not
          have hkn : n ≤ k.val := Nat.le_of_not_lt fun hlt ↦
            hk_not (Finset.mem_image.mpr ⟨⟨k.val, hlt⟩, Finset.mem_univ _, rfl⟩)
          rw [gramSchmidtOrthonormalBasis_inv_triangular hdim f
            (Fin.lt_def.mpr (lt_of_lt_of_le r.isLt hkn)), zero_smul, inner_zero_left]
      rw [hsplit, hfi]; change _ = ∑ s : Fin n, M_coef r s * (B.mulVec (WithLp.ofLp x)) s
      exact Finset.sum_congr rfl fun s _ ↦ by
        rw [hBs (WithLp.ofLp x) s]; dsimp [M_coef]; field_simp [hσ.ne']
  let L : (Fin n → ℝ) → LpSpace p m := fun y ↦
    WithLp.toLp p (WithLp.ofLp (∑ s : Fin n, (σ * y s) • b (Fin.castLE hnm s)))
  have hL_meas : Measurable L :=
    (WithLp.measurable_toLp p (Fin m → ℝ)).comp ((PiLp.continuous_ofLp 2 _).comp
      (continuous_finsetSum Finset.univ fun s _ ↦
        (continuous_const.mul (continuous_apply s)).smul continuous_const)).measurable
  have hBL : ∀ y : Fin n → ℝ, B.mulVec (WithLp.ofLp (L y)) = y := fun y ↦ by
    ext r; rw [hBs]; change σ⁻¹ * inner ℝ (b (Fin.castLE hnm r))
      (∑ s : Fin n, (σ * y s) • b (Fin.castLE hnm s)) = y r
    rw [inner_sum, Finset.sum_eq_single r (fun s _ hsr ↦ by simp [real_inner_smul_right,
      orthonormal_iff_ite.mp b.orthonormal, (Fin.castLE_injective hnm).ne hsr.symm])
      (fun hr ↦ (hr (Finset.mem_univ r)).elim)]
    simp [real_inner_smul_right, hσ.ne']
  have hφ'_eq : (fun y ↦ A.recon (M_coef.mulVec y)) = fun y ↦ A.eval (L y) := by
    funext y; rw [hA_eval (L y), hBL y]
  refine ⟨B, fun y ↦ A.recon (M_coef.mulVec y), hφ'_eq ▸ A.measurable_eval.comp hL_meas,
    hA_eval, ?_, ?_⟩
  · intro r
    have hsum_b : ∑ j : Fin m, (b (Fin.castLE hnm r) j) ^ 2 = 1 := by
      have hsq := EuclideanSpace.norm_sq_eq (b (Fin.castLE hnm r))
      rw [b.orthonormal.1 (Fin.castLE hnm r), one_pow] at hsq; simpa using hsq.symm
    calc ∑ j : Fin m, (B r j) ^ 2 = σ⁻¹ ^ 2 * ∑ j : Fin m, (b (Fin.castLE hnm r) j) ^ 2 := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by dsimp [B]; ring
      _ = σ⁻¹ ^ 2 := by rw [hsum_b, mul_one]
  · let rot : (Fin m → ℝ) → (Fin m → ℝ) := fun z ↦ WithLp.ofLp (b.repr (WithLp.toLp 2 z))
    let proj : (Fin m → ℝ) → (Fin n → ℝ) := fun w s ↦ w (Fin.castLE hnm s)
    have hcomp : (fun z : Fin m → ℝ ↦ B.mulVec (σ • z)) = proj ∘ rot := by
      ext z s; change ∑ j : Fin m, (σ⁻¹ * b (Fin.castLE hnm s) j) * (σ * z j) =
        (b.repr (WithLp.toLp 2 z)) (Fin.castLE hnm s)
      rw [b.repr_apply_apply, PiLp.inner_apply]
      exact Finset.sum_congr rfl fun j _ ↦ by
        simp only [RCLike.inner_apply, conj_trivial]; field_simp [hσ.ne']
    have hrot_meas : Measurable rot := (PiLp.continuous_ofLp 2 _).measurable.comp
      (b.repr.continuous.measurable.comp (WithLp.measurable_toLp 2 _))
    have hproj_meas : Measurable proj :=
      measurable_pi_iff.mpr fun s ↦ measurable_pi_apply (Fin.castLE hnm s)
    have hrot_law : (stdGaussianPi m).map rot = stdGaussianPi m := by
      have h1 : (stdGaussianPi m).map (WithLp.toLp 2) = stdGaussian E := by
        rw [stdGaussianPi_def, map_pi_eq_stdGaussian]
      change (stdGaussianPi m).map (WithLp.ofLp ∘ b.repr ∘ WithLp.toLp 2) = stdGaussianPi m
      rw [← Measure.map_map (PiLp.continuous_ofLp 2 _).measurable
        (b.repr.continuous.measurable.comp (WithLp.measurable_toLp 2 _)),
        ← Measure.map_map b.repr.continuous.measurable (WithLp.measurable_toLp 2 _),
        h1, stdGaussian_map b.repr, ← h1, Measure.map_map (PiLp.continuous_ofLp 2 _).measurable
          (WithLp.measurable_toLp 2 _)]
      exact Measure.map_id
    have hproj_law : (stdGaussianPi m).map proj = stdGaussianPi n := by
      symm; rw [stdGaussianPi_def]; refine Measure.pi_eq fun S hS ↦ ?_
      rw [Measure.map_apply hproj_meas (MeasurableSet.univ_pi hS)]
      let S_ext : Fin m → Set ℝ := fun j ↦ if hj : j.val < n then S ⟨j.val, hj⟩ else Set.univ
      have hpre_eq : proj ⁻¹' Set.univ.pi S = Set.univ.pi S_ext := by
        ext w; simp only [Set.mem_preimage, Set.mem_univ_pi, proj, S_ext]
        exact ⟨fun hw j ↦ by split_ifs with hj; exacts [hw ⟨j.val, hj⟩, trivial],
          fun hw s ↦ by simpa [s.isLt] using hw (Fin.castLE hnm s)⟩
      rw [hpre_eq, stdGaussianPi_def, Measure.pi_pi _ S_ext, ← Finset.prod_subset
        (Finset.subset_univ ((Finset.univ : Finset (Fin n)).image (Fin.castLE hnm)))]
      · rw [Finset.prod_image (fun _ _ _ _ h ↦ (Fin.castLE_injective hnm) h)]
        exact Finset.prod_congr rfl fun s _ ↦ by simp [S_ext, s.isLt]
      · intro j _ hj_not; simp [S_ext, show ¬ j.val < n from fun hlt ↦
          hj_not (Finset.mem_image.mpr ⟨⟨j.val, hlt⟩, Finset.mem_univ _, rfl⟩)]
    rw [hcomp, ← Measure.map_map hproj_meas hrot_meas, hrot_law, hproj_law]

/-! ### 3. Lower bound for the average-case and minimal randomized error -/

/-- Explicit constant $c_{p, q} > 0$ governing the admissible sparsity cutoff in the average-case
lower bound for $\ell_p^m \hookrightarrow \ell_q^m$. -/
def avgLBConst (p q : ℝ≥0∞) : ℝ :=
  if q = ⊤ then (Real.sqrt p.toReal / (64 * Real.exp 1)) ^ p.toReal
  else ((1 / 64) * Real.sqrt (p.toReal / q.toReal)) ^ (1 / ((p⁻¹).toReal - (q⁻¹).toReal))

/-- Unfolding lemma for `avgLBConst`. -/
theorem avgLBConst_def (p q : ℝ≥0∞) :
    avgLBConst p q = if q = ⊤ then (Real.sqrt p.toReal / (64 * Real.exp 1)) ^ p.toReal
      else ((1 / 64) * Real.sqrt (p.toReal / q.toReal)) ^
        (1 / ((p⁻¹).toReal - (q⁻¹).toReal)) := by rfl

/-- Dimension-dependent sparsity upper cutoff for $k$ in the average-case lower bound. -/
def avgLBCutoff (p q : ℝ≥0∞) (m : ℕ) : ℝ :=
  if q = ⊤ then avgLBConst p ⊤ * ((m : ℝ) / (Real.log (m : ℝ)) ^ (p.toReal / 2))
  else avgLBConst p q * (m : ℝ)

/-- Unfolding lemma for `avgLBCutoff`. -/
theorem avgLBCutoff_def (p q : ℝ≥0∞) (m : ℕ) :
    avgLBCutoff p q m = if q = ⊤ then
      avgLBConst p ⊤ * ((m : ℝ) / (Real.log (m : ℝ)) ^ (p.toReal / 2))
      else avgLBConst p q * (m : ℝ) := by rfl

/-- Positivity of `avgLBConst p q` whenever $2 \le p < q \le \infty$. -/
theorem avgLBConst_pos {p q : ℝ≥0∞} (hp : 2 ≤ p) (hpq : p < q) : 0 < avgLBConst p q := by
  have hp_real : 2 ≤ p.toReal := by simpa using ENNReal.toReal_mono (hpq.trans_le le_top).ne hp
  have hp_pos : 0 < p.toReal := by linarith
  rw [avgLBConst_def]; split_ifs with hq_top
  · positivity
  · have hq_pos : 0 < q.toReal :=
      ENNReal.toReal_pos ((zero_lt_two.trans_le hp).trans hpq).ne' hq_top
    exact Real.rpow_pos_of_pos (by positivity) _

private lemma rpow_neg_le_of_rpow_le {a b c θ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : a ^ θ ≤ c * b ^ θ) : b ^ (-θ) ≤ c * a ^ (-θ) := by
  have hmul := mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ b ^ (-θ) * a ^ (-θ))
  have hb_c : b ^ θ * b ^ (-θ) = 1 := by rw [← Real.rpow_add hb, add_neg_cancel, Real.rpow_zero]
  have ha_c : a ^ θ * a ^ (-θ) = 1 := by rw [← Real.rpow_add ha, add_neg_cancel, Real.rpow_zero]
  rwa [show a ^ θ * (b ^ (-θ) * a ^ (-θ)) = b ^ (-θ) by
      calc a ^ θ * (b ^ (-θ) * a ^ (-θ)) = (a ^ θ * a ^ (-θ)) * b ^ (-θ) := by ring
        _ = b ^ (-θ) := by rw [ha_c, one_mul],
    show c * b ^ θ * (b ^ (-θ) * a ^ (-θ)) = c * a ^ (-θ) by
      calc c * b ^ θ * (b ^ (-θ) * a ^ (-θ)) = (b ^ θ * b ^ (-θ)) * (c * a ^ (-θ)) := by ring
        _ = c * a ^ (-θ) := by rw [hb_c, one_mul]] at hmul

private lemma sixteen_le_of_four_rpow_le {p : ℝ} (hp : 2 ≤ p) {m : ℕ} (hm : (4 : ℝ) ^ p ≤ (m : ℝ)) :
    (16 : ℝ) ≤ (m : ℝ) :=
  (by norm_num : (16 : ℝ) = (4 : ℝ) ^ (2 : ℝ)).trans_le
    ((Real.rpow_le_rpow_of_exponent_le (by norm_num) hp).trans hm)

private lemma four_thousand_ninety_six_mul_lt_of_cutoff {p q : ℝ≥0∞} (hp : 2 ≤ p) (hpq : p < q)
    {m k : ℕ} (hm : (4 : ℝ) ^ p.toReal ≤ (m : ℝ)) (hk_hi : (k : ℝ) ≤ avgLBCutoff p q m) :
    4096 * (k : ℝ) < (m : ℝ) := by
  have hp_top : p ≠ ⊤ := (hpq.trans_le le_top).ne
  have hp_real : 2 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp_top hp
  have hp_pos : 0 < p.toReal := by linarith
  have hm_pos : (0 : ℝ) < m := by linarith [sixteen_le_of_four_rpow_le hp_real hm]
  rw [avgLBCutoff_def] at hk_hi; split_ifs at hk_hi with hq_top
  · subst hq_top; rw [avgLBConst_def, ite_eq_left rfl] at hk_hi
    have hlog4 : 1 < Real.log 4 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
      have h2 := Real.log_two_gt_d9; push_cast; linarith
    have hlog_m : p.toReal < Real.log (m : ℝ) := by
      nlinarith [(Real.log_rpow (by norm_num : (0 : ℝ) < 4) p.toReal).symm.le.trans
        (Real.log_le_log (by positivity) hm)]
    have hratio_lt1 : Real.sqrt p.toReal ^ p.toReal / Real.log (m : ℝ) ^ (p.toReal / 2) < 1 := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hp_pos.le,
        show (1 : ℝ) / 2 * p.toReal = p.toReal / 2 by ring,
        div_lt_one (Real.rpow_pos_of_pos (hp_pos.trans hlog_m) _)]
      exact Real.rpow_lt_rpow hp_pos.le hlog_m (by positivity)
    have hbase_le : (1 / (64 * Real.exp 1)) ^ p.toReal ≤ (1 / 4096 : ℝ) := by
      have h1 : 1 / (64 * Real.exp 1) ≤ (1 / 64 : ℝ) := div_le_div_of_nonneg_left zero_le_one
        (by norm_num) (by linarith [Real.one_le_exp zero_le_one])
      exact (Real.rpow_le_rpow (by positivity) h1 hp_pos.le).trans
        ((Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hp_real).trans_eq
          (by norm_num))
    rw [show (Real.sqrt p.toReal / (64 * Real.exp 1)) ^ p.toReal *
        ((m : ℝ) / (Real.log (m : ℝ)) ^ (p.toReal / 2)) = (1 / (64 * Real.exp 1)) ^ p.toReal *
          ((Real.sqrt p.toReal) ^ p.toReal / (Real.log (m : ℝ)) ^ (p.toReal / 2)) * (m : ℝ) by
      rw [div_eq_mul_inv (Real.sqrt p.toReal),
        Real.mul_rpow (Real.sqrt_nonneg _) (by positivity), ← one_div]; ring] at hk_hi
    have hprod_lt : (1 / (64 * Real.exp 1)) ^ p.toReal *
        ((Real.sqrt p.toReal) ^ p.toReal / (Real.log (m : ℝ)) ^ (p.toReal / 2)) < (1 / 4096 : ℝ) :=
      (mul_lt_mul_of_pos_left hratio_lt1 (by positivity)).trans_le (by linarith)
    linarith [hk_hi.trans_lt (mul_lt_mul_of_pos_right hprod_lt hm_pos)]
  · rw [avgLBConst_def, ite_eq_right_iff.mpr fun h ↦ (hq_top h).elim] at hk_hi
    have hpq_real : p.toReal < q.toReal := ENNReal.toReal_strict_mono hq_top hpq
    have hq_pos : 0 < q.toReal := hp_pos.trans hpq_real
    let θ : ℝ := (p⁻¹).toReal - (q⁻¹).toReal
    have hθ_eq : θ = 1 / p.toReal - 1 / q.toReal := by simp [θ, ENNReal.toReal_inv, one_div]
    have hθ_pos : 0 < θ := by rw [hθ_eq, sub_pos]; exact one_div_lt_one_div_of_lt hp_pos hpq_real
    have hexp_ge2 : 2 ≤ 1 / θ := by
      rw [le_div_iff₀ hθ_pos, hθ_eq]
      linarith [one_div_le_one_div_of_le two_pos hp_real, show 0 < 1 / q.toReal by positivity]
    have hsqrt_lt1 : Real.sqrt (p.toReal / q.toReal) < 1 :=
      (Real.sqrt_lt' zero_lt_one).mpr (by rwa [one_pow, div_lt_one hq_pos])
    have hbase_lt : (1 / 64) * Real.sqrt (p.toReal / q.toReal) < (1 / 64 : ℝ) := by linarith
    have hc_lt : ((1 / 64) * Real.sqrt (p.toReal / q.toReal)) ^ (1 / θ) < 1 / 4096 :=
      (Real.rpow_lt_rpow (by positivity) hbase_lt (by positivity)).trans_le
        ((Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hexp_ge2).trans_eq
          (by norm_num))
    linarith [hk_hi.trans_lt (mul_lt_mul_of_pos_right hc_lt hm_pos)]

private lemma avgErrorENNReal_truncatedMixtureMeasure_ge_strong {p q : ℝ≥0∞}
    (hp : 2 ≤ p) (hpq : p < q) {m k n : ℕ} (hm : (4 : ℝ) ^ p.toReal ≤ (m : ℝ)) (hk_lo : 10 ≤ k)
    (hk_hi : (k : ℝ) ≤ avgLBCutoff p q m) (hn_lo : 16 ≤ n)
    (hn_hi : (n : ℝ) ≤ (1 / (54 * p.toReal)) * (k : ℝ) ^ (2 / p.toReal) *
      (m : ℝ) ^ (1 - 2 / p.toReal) * Real.log ((m : ℝ) / (k : ℝ)))
    (A : DetNonadaAlg p q m n) :
    ENNReal.ofReal ((5 / 512) * (k : ℝ) ^ (-((p⁻¹).toReal - (q⁻¹).toReal))) ≤
      avgErrorENNReal (truncatedMixtureMeasure p m k) A := by
  classical
  have hp_top : p ≠ ⊤ := (hpq.trans_le le_top).ne
  have hp1 : 1 ≤ p := one_le_two.trans hp
  have hq1 : 1 ≤ q := hp1.trans hpq.le
  let _ : Fact (1 ≤ q) := ⟨hq1⟩
  have hp_real : 2 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp_top hp
  have hp_pos : 0 < p.toReal := by linarith
  have hm_ge16 : (16 : ℝ) ≤ (m : ℝ) := sixteen_le_of_four_rpow_le hp_real hm
  have hm_pos : (0 : ℝ) < m := by linarith
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hk1 : 1 ≤ k := by omega
  have h4096_real := four_thousand_ninety_six_mul_lt_of_cutoff hp hpq hm hk_hi
  have h4096_nat : 4096 * k < m := by exact_mod_cast h4096_real
  have hkm : k ≤ m := by omega
  have hm1 : 1 ≤ m := by omega
  have h3km : 3 * k ≤ m := by omega
  have hnm : n ≤ m := by
    let u : ℝ := (m : ℝ) / (k : ℝ)
    have hu_pos : 0 < u := div_pos hm_pos hk_pos
    let y : ℝ := u ^ (2 / p.toReal)
    have hy_pos : 0 < y := Real.rpow_pos_of_pos hu_pos _
    have hulog_le : u ^ (-(2 / p.toReal)) * Real.log u ≤ p.toReal / 2 := by
      rw [Real.rpow_neg hu_pos.le (2 / p.toReal)]
      have hmul : y⁻¹ * ((2 / p.toReal) * Real.log u) ≤ 1 := by
        rw [← Real.log_rpow hu_pos (2 / p.toReal)]
        exact (inv_mul_le_iff₀ hy_pos).mpr (by linarith [Real.log_le_sub_one_of_pos hy_pos])
      have hp_half_nn : 0 ≤ p.toReal / 2 := by positivity
      calc y⁻¹ * Real.log u
          = (p.toReal / 2) * (y⁻¹ * ((2 / p.toReal) * Real.log u)) := by field_simp [hp_pos.ne']
        _ ≤ p.toReal / 2 := by linarith [mul_le_mul_of_nonneg_left hmul hp_half_nn]
    have hpow_id : (k : ℝ) ^ (2 / p.toReal) * (m : ℝ) ^ (1 - 2 / p.toReal) =
        (m : ℝ) * u ^ (-(2 / p.toReal)) := by
      dsimp [u]; rw [sub_eq_add_neg, Real.rpow_add hm_pos, Real.rpow_one,
        Real.div_rpow hm_pos.le hk_pos.le, Real.rpow_neg hm_pos.le, Real.rpow_neg hk_pos.le,
        inv_div_inv]; ring
    have h1 := hn_hi; rw [mul_assoc (1 / (54 * p.toReal)), hpow_id] at h1
    have hn_lt_m : (n : ℝ) < (m : ℝ) :=
      (by dsimp [u]; linarith :
        (n : ℝ) ≤ (1 / (54 * p.toReal)) * (m : ℝ) * (u ^ (-(2 / p.toReal)) * Real.log u)).trans_lt
        ((mul_le_mul_of_nonneg_left hulog_le (by positivity)).trans_lt
          (by field_simp [hp_pos.ne']; linarith))
    exact Nat.le_of_lt (by exact_mod_cast hn_lt_m)
  let σ : ℝ := truncSigma p m
  have hσ_pos : 0 < σ := by dsimp [σ]; rw [truncSigma_def]; positivity
  obtain ⟨B, φ', hφ'_meas, hA_eval, hB_rows, hB_gauss⟩ :=
    exists_orthonormal_row_reduction hnm hσ_pos A
  let M : ℕ := (sparseTernarySet m k).card
  have hM_pos : 0 < M := Finset.card_pos.mpr (sparseTernarySet_nonempty_iff.mpr hkm)
  have hM_real_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM_pos
  let eW : Fin M ≃ {w // w ∈ sparseTernarySet m k} :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe (sparseTernarySet m k))).symm
  let w_enum : Fin M → (Fin m → ℝ) := fun i ↦ (eW i).1
  let u_vec : Fin M → LpSpace q m := fun i ↦ rescaledCenter p q m k (w_enum i)
  let v_vec : Fin M → (Fin n → ℝ) :=
    fun i ↦ B.mulVec (WithLp.ofLp (rescaledCenter p p m k (w_enum i)))
  let θ : ℝ := (p⁻¹).toReal - (q⁻¹).toReal
  let ε : ℝ := (1 / 8) * (k : ℝ) ^ (-θ)
  have hε_pos : 0 < ε := by positivity
  let R : ℝ := Real.sqrt ((32 / 3) * p.toReal * (n : ℝ)) *
    ((k : ℝ) / (m : ℝ)) ^ ((1 : ℝ) / 2 - 1 / p.toReal)
  have hn_pos_real : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hR_pos : 0 < R := by positivity
  have hR_sq : R ^ 2 = (32 / 3) * p.toReal * (n : ℝ) *
      ((k : ℝ) / (m : ℝ)) ^ (1 - 2 / p.toReal) := by
    dsimp [R]; rw [mul_pow, Real.sq_sqrt (by positivity),
      ← Real.rpow_natCast (((k : ℝ) / (m : ℝ)) ^ _), ← Real.rpow_mul (by positivity)]
    congr 2; push_cast; ring
  have hsum_v_sq : ∑ i : Fin M, ‖WithLp.toLp 2 (v_vec i)‖ ^ 2 =
      (M : ℝ) * ((3 / 8) * R ^ 2) := by
    have hv_norm_sq : ∀ i : Fin M, ‖WithLp.toLp 2 (v_vec i)‖ ^ 2 =
        (1 / 4) * (k : ℝ) ^ (-(2 / p.toReal)) *
          ∑ r : Fin n, (∑ j : Fin m, B r j * w_enum i j) ^ 2 := fun i ↦ by
      rw [EuclideanSpace.norm_sq_eq]
      have hcoord : ∀ r : Fin n, ‖(WithLp.toLp 2 (v_vec i)) r‖ ^ 2 =
          (1 / 4) * (k : ℝ) ^ (-(2 / p.toReal)) * (∑ j : Fin m, B r j * w_enum i j) ^ 2 := by
        intro r; rw [Real.norm_eq_abs, sq_abs]
        have hval : (WithLp.toLp 2 (v_vec i)) r =
            ((1 : ℝ) / 2 * (k : ℝ) ^ (-(p⁻¹).toReal)) * ∑ j : Fin m, B r j * w_enum i j := by
          change ∑ j : Fin m, B r j * ((1 : ℝ) / 2 * (k : ℝ) ^ (-(p⁻¹).toReal) * w_enum i j) = _
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        have hk_exp : (((1 : ℝ) / 2 * (k : ℝ) ^ (-(p⁻¹).toReal)) ^ 2) =
            (1 / 4) * (k : ℝ) ^ (-(2 / p.toReal)) := by
          rw [mul_pow, ← Real.rpow_natCast ((k : ℝ) ^ _), ← Real.rpow_mul hk_pos.le,
            ENNReal.toReal_inv]
          congr 1; · norm_num
          · congr 1; push_cast; ring
        rw [hval, mul_pow, hk_exp]
      simp_rw [hcoord, ← Finset.mul_sum]
    simp_rw [hv_norm_sq, ← Finset.mul_sum]
    have hbij_sum : ∑ i : Fin M, ∑ r : Fin n, (∑ j : Fin m, B r j * w_enum i j) ^ 2 =
        ∑ w ∈ sparseTernarySet m k, ∑ r : Fin n, (∑ j : Fin m, B r j * w j) ^ 2 :=
      Finset.sum_bij (fun i _ ↦ w_enum i) (fun i _ ↦ (eW i).2)
        (fun _ _ _ _ h ↦ eW.injective (Subtype.ext h))
        (fun w hw ↦ ⟨eW.symm ⟨w, hw⟩, Finset.mem_univ _, by simp [w_enum]⟩) (fun _ _ ↦ rfl)
    rw [hbij_sum]
    have hsum_B : ∑ r : Fin n, ∑ j : Fin m, (B r j) ^ 2 = (n : ℝ) * σ⁻¹ ^ 2 := by
      simp_rw [hB_rows, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hσ_inv_sq : σ⁻¹ ^ 2 = 16 * p.toReal * (m : ℝ) ^ (2 / p.toReal) := by
      have hσ_eq : σ * (4 * Real.sqrt p.toReal * (m : ℝ) ^ (1 / p.toReal)) = 1 := by
        dsimp [σ]; rw [truncSigma_def, ENNReal.toReal_inv, ← one_div]
        have hm_canc : (m : ℝ) ^ (-(1 / p.toReal)) * (m : ℝ) ^ (1 / p.toReal) = 1 := by
          rw [← Real.rpow_add hm_pos, neg_add_cancel, Real.rpow_zero]
        calc 1 / (4 * Real.sqrt p.toReal) * (m : ℝ) ^ (-(1 / p.toReal)) *
              (4 * Real.sqrt p.toReal * (m : ℝ) ^ (1 / p.toReal))
            = (1 / (4 * Real.sqrt p.toReal) * (4 * Real.sqrt p.toReal)) *
                ((m : ℝ) ^ (-(1 / p.toReal)) * (m : ℝ) ^ (1 / p.toReal)) := by ring
          _ = 1 := by rw [hm_canc, mul_one, one_div_mul_cancel (by positivity)]
      rw [inv_eq_of_mul_eq_one_right hσ_eq, mul_pow, mul_pow, Real.sq_sqrt hp_pos.le,
        ← Real.rpow_natCast ((m : ℝ) ^ _), ← Real.rpow_mul hm_pos.le,
        show (4 : ℝ) ^ 2 = 16 by norm_num]
      congr 2; push_cast; ring
    have htot := (div_eq_iff hM_real_pos.ne').mp (avg_norm_sq_linear_sparseTernarySet hm1 hk1 hkm B)
    rw [hsum_B, hσ_inv_sq] at htot; rw [htot, hR_sq]
    have hkm_pow : (k : ℝ) ^ (-(2 / p.toReal)) * ((k : ℝ) / (m : ℝ)) *
        (m : ℝ) ^ (2 / p.toReal) = ((k : ℝ) / (m : ℝ)) ^ (1 - 2 / p.toReal) := by
      rw [Real.div_rpow hk_pos.le hm_pos.le, sub_eq_add_neg, Real.rpow_add hk_pos,
        Real.rpow_add hm_pos, Real.rpow_one, Real.rpow_one, Real.rpow_neg hm_pos.le]
      field_simp [hm_pos.ne']
    calc 1 / 4 * (k : ℝ) ^ (-(2 / p.toReal)) *
          (((k : ℝ) / (m : ℝ) * ((n : ℝ) * (16 * p.toReal * (m : ℝ) ^ (2 / p.toReal)))) * (M : ℝ))
        = 4 * p.toReal * (n : ℝ) * (M : ℝ) *
            ((k : ℝ) ^ (-(2 / p.toReal)) * ((k : ℝ) / (m : ℝ)) * (m : ℝ) ^ (2 / p.toReal)) := by
          ring
      _ = (M : ℝ) * (3 / 8 * (32 / 3 * p.toReal * (n : ℝ) *
            ((k : ℝ) / (m : ℝ)) ^ (1 - 2 / p.toReal))) := by rw [hkm_pow]; ring
  have hI_card : (5 / 8 : ℝ) * (M : ℝ) ≤
      ((Finset.univ.filter fun i : Fin M ↦ ‖WithLp.toLp 2 (v_vec i)‖ ≤ R).card : ℝ) := by
    let ℐ := Finset.univ.filter fun i : Fin M ↦ ‖WithLp.toLp 2 (v_vec i)‖ ≤ R
    let ℐc := Finset.univ.filter fun i : Fin M ↦ ¬ (‖WithLp.toLp 2 (v_vec i)‖ ≤ R)
    have hcard_sum : (ℐ.card : ℝ) + (ℐc.card : ℝ) = (M : ℝ) := by
      have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin M)))
        (fun i : Fin M ↦ ‖WithLp.toLp 2 (v_vec i)‖ ≤ R)
      simp only [Finset.card_univ, Fintype.card_fin] at h; exact_mod_cast h
    have hcompl_mul : (ℐc.card : ℝ) * R ^ 2 ≤ (M : ℝ) * ((3 / 8) * R ^ 2) :=
      (by rw [Finset.sum_const, nsmul_eq_mul] : (ℐc.card : ℝ) * R ^ 2 = ∑ _i ∈ ℐc, R ^ 2).le.trans
        ((Finset.sum_le_sum fun i hi ↦
          pow_le_pow_left₀ hR_pos.le (not_le.mp (Finset.mem_filter.mp hi).2).le 2).trans
          ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun _ _ _ ↦ sq_nonneg _).trans_eq hsum_v_sq))
    linarith [le_of_mul_le_mul_right
      (by linarith : (ℐc.card : ℝ) * R ^ 2 ≤ ((3 / 8) * (M : ℝ)) * R ^ 2) (sq_pos_of_pos hR_pos)]
  let K : ℕ := ⨆ x : LpSpace q m, (Finset.univ.filter fun i : Fin M ↦ ‖x - u_vec i‖ < ε).card
  have hK_le_ball : K ≤ (sparseBall q m k (w_enum ⟨0, hM_pos⟩)).card := by
    refine ciSup_le fun x ↦ ?_
    let J_x := Finset.univ.filter fun i : Fin M ↦ ‖x - u_vec i‖ < ε
    change J_x.card ≤ _; rcases J_x.eq_empty_or_nonempty with hempty | ⟨j₀, hj₀⟩
    · rw [hempty]; exact Nat.zero_le _
    · have hj₀_lt : ‖x - u_vec j₀‖ < ε := (Finset.mem_filter.mp hj₀).2
      have hinj_map : J_x.card ≤ (sparseBall q m k (w_enum j₀)).card := by
        refine Finset.card_le_card_of_injOn w_enum (fun i hi ↦ ?_)
          (fun _ _ _ _ h ↦ eW.injective (Subtype.ext h))
        have hi_lt : ‖x - u_vec i‖ < ε := (Finset.mem_filter.mp hi).2
        rw [Finset.mem_coe, mem_sparseBall]; refine ⟨(eW i).2, ?_⟩
        have htri : ‖u_vec i - u_vec j₀‖ < 2 * ε := by
          have h1 : u_vec i - u_vec j₀ = (u_vec i - x) + (x - u_vec j₀) := by abel
          linarith [h1 ▸ norm_add_le (u_vec i - x) (x - u_vec j₀), norm_sub_rev (u_vec i) x]
        have hsub_u : u_vec i - u_vec j₀ = ((1 : ℝ) / 2 * (k : ℝ) ^ (-(p⁻¹).toReal)) •
            (WithLp.toLp q (w_enum i) - WithLp.toLp q (w_enum j₀)) := by
          ext r; simp [u_vec, mul_sub]
        rw [hsub_u, norm_smul, Real.norm_eq_abs,
          abs_of_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos hk_pos _)),
          show 2 * ε = ((1 : ℝ) / 2 * (k : ℝ) ^ (-(p⁻¹).toReal)) *
              ((1 / 2) * (k : ℝ) ^ (q⁻¹).toReal) by
            dsimp [ε, θ]; rw [show -((p⁻¹).toReal - (q⁻¹).toReal) = -(p⁻¹).toReal + (q⁻¹).toReal
              by ring, Real.rpow_add hk_pos]; ring] at htri
        exact lt_of_mul_lt_mul_left htri (by positivity)
      rwa [card_sparseBall_eq_of_mem (eW j₀).2 (eW ⟨0, hM_pos⟩).2] at hinj_map
  have hK_pos : 0 < K := by
    let i₀ : Fin M := ⟨0, hM_pos⟩
    have hi₀ : i₀ ∈ Finset.univ.filter (fun i : Fin M ↦ ‖u_vec i₀ - u_vec i‖ < ε) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ i₀,
        by rw [sub_self, norm_zero_lpSpace' q m]; exact hε_pos⟩
    have hK_bdd : BddAbove (Set.range fun x : LpSpace q m ↦
        (Finset.univ.filter fun i : Fin M ↦ ‖x - u_vec i‖ < ε).card) :=
      ⟨M, by rintro _ ⟨x, rfl⟩; simpa using Finset.card_filter_le (Finset.univ : Finset (Fin M)) _⟩
    exact lt_of_lt_of_le (Finset.card_pos.mpr ⟨i₀, hi₀⟩) (le_ciSup hK_bdd (u_vec i₀))
  have hR_bound : 2 * R ^ 2 ≤ Real.log ((M : ℝ) / (16 * (K : ℝ))) := by
    have hMK_ge : (((m / k : ℕ) : ℝ) / 2) ^ ((k : ℝ) / 2) ≤ (M : ℝ) / (K : ℝ) :=
      (card_sparseTernarySet_div_card_sparseBall_ge_strong hk1 h3km hq1 (eW ⟨0, hM_pos⟩).2).trans
        (div_le_div_of_nonneg_left (Nat.cast_nonneg M) (Nat.cast_pos.mpr hK_pos)
          (by exact_mod_cast hK_le_ball))
    let s : ℕ := m / k
    have hs4096 : 4096 ≤ s := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    have hmk_le : (m : ℝ) / (k : ℝ) ≤ (9 / 8) * (s : ℝ) := by
      have hle_nat : 8 * m ≤ 9 * (m / k) * k := by
        nlinarith [Nat.div_add_mod m k, Nat.mod_lt m (by omega : 0 < k)]
      have hle_real : 8 * (m : ℝ) ≤ 9 * (s : ℝ) * (k : ℝ) := by exact_mod_cast hle_nat
      rw [div_le_iff₀ hk_pos]; linarith
    have hs_half_pos : 0 < (s : ℝ) / 2 := div_pos (by exact_mod_cast (by omega : 0 < s)) two_pos
    have hlog_s_half : Real.log ((m : ℝ) / (k : ℝ)) - 1 ≤ Real.log ((s : ℝ) / 2) := by
      have hlog49 := (Real.log_lt_iff_lt_exp (by norm_num : (0 : ℝ) < 9 / 4)).mpr
        (lt_trans (by norm_num) Real.exp_one_gt_d9)
      have h1 := Real.log_le_log (by positivity)
        (by linarith : (4 / 9) * ((m : ℝ) / (k : ℝ)) ≤ (s : ℝ) / 2)
      rw [Real.log_mul (by norm_num) (by positivity),
        show (4 / 9 : ℝ) = (9 / 4 : ℝ)⁻¹ by norm_num, Real.log_inv] at h1; linarith
    have hlog16_lt : Real.log 16 < 3 := by
      have hpow := pow_lt_pow_left₀ (lt_trans (by norm_num : (2.7 : ℝ) < 2.7182818283)
        Real.exp_one_gt_d9) (by norm_num) (by norm_num : 3 ≠ 0)
      rw [← Real.exp_nat_mul, mul_one] at hpow; push_cast at hpow
      exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr (lt_trans (by norm_num) hpow)
    let L : ℝ := Real.log ((m : ℝ) / (k : ℝ))
    have hL_gt8 : 8 < L := by
      have hlog4096 : 8 < Real.log 4096 := by
        rw [show (4096 : ℝ) = (2 : ℝ) ^ (12 : ℕ) by norm_num, Real.log_pow]
        have h2 := Real.log_two_gt_d9; push_cast; linarith
      exact hlog4096.trans (Real.log_lt_log (by norm_num) ((lt_div_iff₀ hk_pos).mpr h4096_real))
    have hlog_MK16 : ((k : ℝ) / 2) * (L - 1) - 3 ≤ Real.log ((M : ℝ) / (16 * (K : ℝ))) := by
      have hdiv16 : (((s : ℝ) / 2) ^ ((k : ℝ) / 2)) / 16 ≤ (M : ℝ) / (16 * (K : ℝ)) :=
        (div_le_div_of_nonneg_right hMK_ge (by norm_num)).trans_eq (by ring)
      have hlog_le := Real.log_le_log (by positivity) hdiv16
      rw [Real.log_div (by positivity) (by norm_num), Real.log_rpow hs_half_pos] at hlog_le
      linarith [mul_le_mul_of_nonneg_left hlog_s_half (by positivity : 0 ≤ (k : ℝ) / 2)]
    have hk_ge10 : (10 : ℝ) ≤ k := by exact_mod_cast hk_lo
    have h2R2_le : 2 * R ^ 2 ≤ (32 / 81) * (k : ℝ) * L := by
      rw [hR_sq]
      have hpow_split : (k : ℝ) ^ (2 / p.toReal) * (m : ℝ) ^ (1 - 2 / p.toReal) =
          (k : ℝ) * ((k : ℝ) / (m : ℝ)) ^ (-(1 - 2 / p.toReal)) := by
        rw [Real.rpow_neg (by positivity), Real.div_rpow hk_pos.le hm_pos.le, inv_div]
        have hk_id : (k : ℝ) ^ (2 / p.toReal) = (k : ℝ) * ((k : ℝ) ^ (1 - 2 / p.toReal))⁻¹ := by
          calc (k : ℝ) ^ (2 / p.toReal) = (k : ℝ) ^ (1 + -(1 - 2 / p.toReal)) := by congr 1; ring
            _ = (k : ℝ) * ((k : ℝ) ^ (1 - 2 / p.toReal))⁻¹ := by
                rw [Real.rpow_add hk_pos, Real.rpow_one, Real.rpow_neg hk_pos.le]
        rw [hk_id]; ring
      have hn_mul := mul_le_mul_of_nonneg_left hn_hi
        (by positivity : 0 ≤ (64 / 3) * p.toReal * ((k : ℝ) / (m : ℝ)) ^ (1 - 2 / p.toReal))
      have hcanc : ((k : ℝ) / (m : ℝ)) ^ (1 - 2 / p.toReal) *
          ((k : ℝ) / (m : ℝ)) ^ (-(1 - 2 / p.toReal)) = 1 := by
        rw [← Real.rpow_add (by positivity), add_neg_cancel, Real.rpow_zero]
      have hrhs : (64 / 3) * p.toReal * ((k : ℝ) / (m : ℝ)) ^ (1 - 2 / p.toReal) *
          (1 / (54 * p.toReal) * (k : ℝ) ^ (2 / p.toReal) * (m : ℝ) ^ (1 - 2 / p.toReal) * L) =
          (32 / 81) * (k : ℝ) * L := by
        rw [mul_assoc (1 / (54 * p.toReal)), hpow_split, show (64 / 3) * p.toReal *
          ((k : ℝ) / (m : ℝ)) ^ (1 - 2 / p.toReal) * (1 / (54 * p.toReal) *
            ((k : ℝ) * ((k : ℝ) / (m : ℝ)) ^ (-(1 - 2 / p.toReal))) * L) =
          ((64 / 3) * p.toReal * (1 / (54 * p.toReal))) * (k : ℝ) * L *
            (((k : ℝ) / (m : ℝ)) ^ (1 - 2 / p.toReal) *
              ((k : ℝ) / (m : ℝ)) ^ (-(1 - 2 / p.toReal))) by ring, hcanc, mul_one]
        field_simp [hp_pos.ne']; ring
      rwa [show (64 / 3) * p.toReal * ((k : ℝ) / (m : ℝ)) ^ (1 - 2 / p.toReal) * (n : ℝ) =
        2 * (32 / 3 * p.toReal * (n : ℝ) * ((k : ℝ) / (m : ℝ)) ^ (1 - 2 / p.toReal)) by ring,
        hrhs] at hn_mul
    have hgap : (32 / 81) * (k : ℝ) * L ≤ ((k : ℝ) / 2) * (L - 1) - 3 := by nlinarith
    exact h2R2_le.trans (hgap.trans hlog_MK16)
  have hprob_core := identify_center_error_prob_ge_core hn_lo hε_pos hR_pos
    (β := 16) (by norm_num) (α := 5 / 8) (by norm_num) u_vec v_vec hI_card hR_bound φ'
  have hw_enum_map : (uniformFinMeasure M).map w_enum = uniformSparseMeasure m k := by
    ext S hS
    rw [Measure.map_apply (measurable_of_finite w_enum) hS, uniformFinMeasure_def,
      uniformSparseMeasure_def, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, _root_.sum_apply]
    congr 1; rw [show w_enum ⁻¹' S =
      ((Finset.univ.filter fun i : Fin M ↦ w_enum i ∈ S) : Set (Fin M)) by ext i; simp,
      Measure.count_apply_finset, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_bij (fun i _ ↦ w_enum i) (fun i _ ↦ (eW i).2)
      (fun _ _ _ _ h ↦ eW.injective (Subtype.ext h))
      (fun w hw ↦ ⟨eW.symm ⟨w, hw⟩, Finset.mem_univ _, by simp [w_enum]⟩) fun i _ ↦ ?_
    rw [Measure.dirac_apply' _ hS]; by_cases hi : w_enum i ∈ S <;> simp [hi]
  have hprob_ambient : (1 : ℝ) / 8 ≤ (mixtureAmbientMeasure m k).real
      {ω | ε ≤ ‖A.eval (mixtureVec p m k ω) - rescaledCenter p q m k ω.1‖} := by
    let _ := isProbabilityMeasure_uniformFinMeasure hM_pos
    let _ := isProbabilityMeasure_uniformSparseMeasure hkm
    let ν : Measure ((Fin m → ℝ) × (Fin n → ℝ)) := (uniformSparseMeasure m k).prod (stdGaussianPi n)
    let F_ε : Set ((Fin m → ℝ) × (Fin n → ℝ)) :=
      {wy | ε ≤ ‖φ' (B.mulVec (WithLp.ofLp (rescaledCenter p p m k wy.1)) + wy.2) -
        rescaledCenter p q m k wy.1‖}
    have hBmul_meas : Measurable (fun x : Fin m → ℝ ↦ B.mulVec x) :=
      measurable_pi_iff.mpr fun r ↦ Finset.measurable_sum Finset.univ
        fun j _ ↦ measurable_const.mul (measurable_pi_apply j)
    have hF_meas : MeasurableSet F_ε := measurableSet_le measurable_const
      (continuous_norm.measurable.comp (Measurable.sub (hφ'_meas.comp (Measurable.add
        (hBmul_meas.comp ((PiLp.continuous_ofLp p _).measurable.comp
          ((measurable_rescaledCenter p p m k).comp measurable_fst))) measurable_snd))
        ((measurable_rescaledCenter p q m k).comp measurable_fst)))
    let map₁ : Fin M × (Fin n → ℝ) → (Fin m → ℝ) × (Fin n → ℝ) := Prod.map w_enum id
    have hmap₁_meas : Measurable map₁ := (measurable_of_finite w_enum).prodMap measurable_id
    have hmap₁_eq : ((uniformFinMeasure M).prod (stdGaussianPi n)).map map₁ = ν := by
      dsimp [map₁, ν]; rw [← Measure.map_prod_map _ _ (measurable_of_finite w_enum) measurable_id,
        hw_enum_map, Measure.map_id]
    let g₂ : (Fin m → ℝ) → (Fin n → ℝ) := fun z ↦ B.mulVec (σ • z)
    have hg₂_meas : Measurable g₂ := hBmul_meas.comp
      (measurable_pi_iff.mpr fun j ↦ measurable_const.mul (measurable_pi_apply j))
    let map₂ : (Fin m → ℝ) × (Fin m → ℝ) → (Fin m → ℝ) × (Fin n → ℝ) := Prod.map id g₂
    have hmap₂_meas : Measurable map₂ := measurable_id.prodMap hg₂_meas
    have hmap₂_eq : (mixtureAmbientMeasure m k).map map₂ = ν := by
      dsimp [map₂, ν]; rw [mixtureAmbientMeasure_def,
        ← Measure.map_prod_map _ _ measurable_id hg₂_meas, Measure.map_id, hB_gauss]
    have hpre₂ : map₂ ⁻¹' F_ε =
        {ω | ε ≤ ‖A.eval (mixtureVec p m k ω) - rescaledCenter p q m k ω.1‖} := by
      ext ω; simp only [Set.mem_preimage, Set.mem_ofPred_eq, map₂, g₂, F_ε, Prod.map, id]
      rw [← Matrix.mulVec_add B (WithLp.ofLp (rescaledCenter p p m k ω.1)) (σ • ω.2),
        hA_eval (mixtureVec p m k ω)]; rfl
    have hν1 : ν.real F_ε = ((uniformFinMeasure M).prod (stdGaussianPi n)).real
        {ω : Fin M × (Fin n → ℝ) | ε ≤ ‖φ' (v_vec ω.1 + ω.2) - u_vec ω.1‖} := by
      rw [← hmap₁_eq, map_measureReal_apply hmap₁_meas hF_meas]; rfl
    rw [← hpre₂, ← map_measureReal_apply hmap₂_meas hF_meas, hmap₂_eq, hν1]; linarith
  have hδ_lt : truncationDelta p m < 1 / 64 := by
    have h16_pow : (16 : ℝ) ≤ (m : ℝ) ^ (2 / p.toReal) := by
      have hpow := Real.rpow_le_rpow (by positivity) hm (by positivity : 0 ≤ 2 / p.toReal)
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4), mul_div_cancel₀ _ hp_pos.ne'] at hpow
      norm_num at hpow; exact hpow
    have hdiv_gt5 : 5 < ((m : ℝ) ^ (2 / p.toReal)) / Real.pi :=
      (by norm_num : (5 : ℝ) < 16 / 3.1416).trans_le ((div_le_div_of_nonneg_right h16_pow
        (by norm_num)).trans (div_lt_div_of_pos_left (by positivity) Real.pi_pos Real.pi_lt_d4).le)
    have hexp5 : (64 : ℝ) < Real.exp 5 := by
      have hpow := pow_lt_pow_left₀ (lt_trans (by norm_num : (2.7 : ℝ) < 2.7182818283)
        Real.exp_one_gt_d9) (by norm_num) (by norm_num : 5 ≠ 0)
      rw [← Real.exp_nat_mul, mul_one] at hpow; push_cast at hpow
      linarith [show (64 : ℝ) < 2.7 ^ 5 by norm_num]
    exact (truncationDelta_lt_exp hp hp_top m).trans
      ((Real.exp_lt_exp.mpr (by rw [neg_div]; linarith)).trans
        ((Real.exp_neg 5).trans_lt (by rw [one_div]; exact inv_strictAnti₀ (by norm_num) hexp5)))
  have hgauss_q_le : ∫ z, ‖truncSigma p m • z‖ ∂stdGaussianLp q m ≤ (1 / 256) * (k : ℝ) ^ (-θ) := by
    have hcongr : (fun z : LpSpace q m ↦ ‖truncSigma p m • z‖) = fun z ↦ σ * ‖z‖ :=
      funext fun z ↦ by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hσ_pos]
    rw [hcongr, integral_const_mul]
    rcases eq_or_ne q ⊤ with rfl | hq_top
    · have hθ_top : θ = 1 / p.toReal := by simp [θ, ENNReal.toReal_inv, one_div]
      have hlogm_pos : 0 < Real.log (m : ℝ) := Real.log_pos (by linarith : (1 : ℝ) < m)
      have hk_cut : (k : ℝ) ≤ (Real.sqrt p.toReal / (64 * Real.exp 1)) ^ p.toReal *
          ((m : ℝ) / (Real.log (m : ℝ)) ^ (p.toReal / 2)) := by
        simpa [avgLBCutoff_def, avgLBConst_def] using hk_hi
      have hk_rpow := Real.rpow_le_rpow hk_pos.le hk_cut (one_div_nonneg.mpr hp_pos.le)
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity),
        mul_one_div_cancel hp_pos.ne', Real.rpow_one, Real.div_rpow hm_pos.le (by positivity),
        ← Real.rpow_mul hlogm_pos.le,
        show p.toReal / 2 * (1 / p.toReal) = 1 / 2 by field_simp [hp_pos.ne'],
        ← Real.sqrt_eq_rpow] at hk_rpow
      have h1 : (k : ℝ) ^ (1 / p.toReal) ≤ (Real.sqrt p.toReal / (64 * Real.exp 1) /
          Real.sqrt (Real.log (m : ℝ))) * (m : ℝ) ^ (1 / p.toReal) := by
        have := mul_le_mul_of_nonneg_right hk_rpow (Real.sqrt_nonneg (Real.log (m : ℝ)))
        rw [mul_assoc, div_mul_cancel₀ _ (Real.sqrt_pos.mpr hlogm_pos).ne'] at this
        rwa [div_mul_eq_mul_div, le_div_iff₀ (Real.sqrt_pos.mpr hlogm_pos)]
      have hinv := rpow_neg_le_of_rpow_le hk_pos hm_pos h1
      have hinv_le : Real.sqrt (Real.log (m : ℝ)) * (m : ℝ) ^ (-(1 / p.toReal)) ≤
          (Real.sqrt p.toReal / (64 * Real.exp 1)) * (k : ℝ) ^ (-(1 / p.toReal)) := by
        have := mul_le_mul_of_nonneg_left hinv (Real.sqrt_nonneg (Real.log (m : ℝ)))
        rwa [← mul_assoc, mul_div_cancel₀ _ (Real.sqrt_pos.mpr hlogm_pos).ne'] at this
      rw [hθ_top]
      calc σ * ∫ z, ‖z‖ ∂stdGaussianLp ⊤ m
          ≤ σ * (Real.exp 1 * Real.sqrt (Real.log (m : ℝ))) := mul_le_mul_of_nonneg_left
              (gaussianExBound_top (by linarith [Real.exp_one_lt_d9])) hσ_pos.le
        _ = (Real.exp 1 / (4 * Real.sqrt p.toReal)) *
              (Real.sqrt (Real.log (m : ℝ)) * (m : ℝ) ^ (-(1 / p.toReal))) := by
            dsimp [σ]; rw [truncSigma_def, ENNReal.toReal_inv, ← one_div]; ring
        _ ≤ (Real.exp 1 / (4 * Real.sqrt p.toReal)) *
              ((Real.sqrt p.toReal / (64 * Real.exp 1)) * (k : ℝ) ^ (-(1 / p.toReal))) :=
            mul_le_mul_of_nonneg_left hinv_le (by positivity)
        _ = (1 / 256) * (k : ℝ) ^ (-(1 / p.toReal)) := by
            field_simp [(Real.sqrt_pos.mpr hp_pos).ne', (Real.exp_pos 1).ne']; ring
    · have hpq_real : p.toReal < q.toReal := ENNReal.toReal_strict_mono hq_top hpq
      have hq_pos : 0 < q.toReal := by linarith
      have hex_q : ∫ z, ‖z‖ ∂stdGaussianLp q m ≤ Real.sqrt q.toReal * (m : ℝ) ^ (1 / q.toReal) := by
        conv_lhs => rw [← ENNReal.ofReal_toReal hq_top]
        exact gaussianExBound_upper (by linarith) m
      have hθ_eq : θ = 1 / p.toReal - 1 / q.toReal := by simp [θ, ENNReal.toReal_inv, one_div]
      have hθ_pos : 0 < θ := by rw [hθ_eq, sub_pos]; exact one_div_lt_one_div_of_lt hp_pos hpq_real
      have hk_cut : (k : ℝ) ≤ ((1 / 64) * Real.sqrt (p.toReal / q.toReal)) ^ (1 / θ) * (m : ℝ) := by
        have h := hk_hi; rw [avgLBCutoff_def, ite_eq_right_iff.mpr fun hc ↦ (hq_top hc).elim,
          avgLBConst_def, ite_eq_right_iff.mpr fun hc ↦ (hq_top hc).elim] at h; exact h
      have hk_rpow := Real.rpow_le_rpow hk_pos.le hk_cut hθ_pos.le
      rw [Real.mul_rpow (by positivity) hm_pos.le, ← Real.rpow_mul (by positivity),
        one_div_mul_cancel hθ_pos.ne', Real.rpow_one] at hk_rpow
      have hm_neg_le := rpow_neg_le_of_rpow_le hk_pos hm_pos hk_rpow
      calc σ * ∫ z, ‖z‖ ∂stdGaussianLp q m
          ≤ σ * (Real.sqrt q.toReal * (m : ℝ) ^ (1 / q.toReal)) :=
            mul_le_mul_of_nonneg_left hex_q hσ_pos.le
        _ = (Real.sqrt q.toReal / (4 * Real.sqrt p.toReal)) * (m : ℝ) ^ (-θ) := by
            dsimp [σ]; rw [truncSigma_def, ENNReal.toReal_inv, ← one_div, hθ_eq]
            have hm_exp : (m : ℝ) ^ (-(1 / p.toReal)) * (m : ℝ) ^ (1 / q.toReal) =
                (m : ℝ) ^ (-(1 / p.toReal - 1 / q.toReal)) := by
              rw [← Real.rpow_add hm_pos]; congr 1; ring
            rw [show 1 / (4 * Real.sqrt p.toReal) * (m : ℝ) ^ (-(1 / p.toReal)) *
                (Real.sqrt q.toReal * (m : ℝ) ^ (1 / q.toReal)) =
              (Real.sqrt q.toReal / (4 * Real.sqrt p.toReal)) *
                ((m : ℝ) ^ (-(1 / p.toReal)) * (m : ℝ) ^ (1 / q.toReal)) by ring, hm_exp]
        _ ≤ (Real.sqrt q.toReal / (4 * Real.sqrt p.toReal)) *
              (((1 / 64) * Real.sqrt (p.toReal / q.toReal)) * (k : ℝ) ^ (-θ)) :=
            mul_le_mul_of_nonneg_left hm_neg_le (by positivity)
        _ = (1 / 256) * (k : ℝ) ^ (-θ) := by
            rw [Real.sqrt_div hp_pos.le]
            field_simp [(Real.sqrt_pos.mpr hp_pos).ne', (Real.sqrt_pos.mpr hq_pos).ne']; ring
  refine (ENNReal.ofReal_le_ofReal ?_).trans
    (avgErrorENNReal_truncatedMixtureMeasure_ge hp1 hq1 hkm hε_pos A)
  have hprod_ge := mul_le_mul_of_nonneg_right
    (by linarith : (1 : ℝ) / 8 - 1 / 64 ≤ (mixtureAmbientMeasure m k).real
      {ω | ε ≤ ‖A.eval (mixtureVec p m k ω) - rescaledCenter p q m k ω.1‖} - truncationDelta p m)
    hε_pos.le
  change (5 / 512) * (k : ℝ) ^ (-θ) ≤ _
  have hval_eps : ((1 : ℝ) / 8 - 1 / 64) * ε = (7 / 512) * (k : ℝ) ^ (-θ) := by dsimp [ε]; ring
  linarith

/-- Average-case error lower bound in $[0, \infty]$ for deterministic non-adaptive algorithms of
cardinality $n$ under `truncatedMixtureMeasure p m k` ($2 \le p < q \le \infty$). -/
theorem avgErrorENNReal_truncatedMixtureMeasure_gt {p q : ℝ≥0∞} (hp : 2 ≤ p) (hpq : p < q)
    {m k n : ℕ} (hm : (4 : ℝ) ^ p.toReal ≤ (m : ℝ)) (hk_lo : 10 ≤ k)
    (hk_hi : (k : ℝ) ≤ avgLBCutoff p q m) (hn_lo : 16 ≤ n)
    (hn_hi : (n : ℝ) ≤ (1 / (54 * p.toReal)) * (k : ℝ) ^ (2 / p.toReal) *
      (m : ℝ) ^ (1 - 2 / p.toReal) * Real.log ((m : ℝ) / (k : ℝ))) (A : DetNonadaAlg p q m n) :
    ENNReal.ofReal ((1 / 256) * (k : ℝ) ^ (-((p⁻¹).toReal - (q⁻¹).toReal))) <
      avgErrorENNReal (truncatedMixtureMeasure p m k) A := by
  have hk_rpow_pos : 0 < (k : ℝ) ^ (-((p⁻¹).toReal - (q⁻¹).toReal)) :=
    Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < k)) _
  exact ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)).trans_le
    (avgErrorENNReal_truncatedMixtureMeasure_ge_strong hp hpq hm hk_lo hk_hi hn_lo hn_hi A)

/-- Real-valued $\mu$-average error lower bound for integrable deterministic non-adaptive
algorithms of cardinality $n$ under `truncatedMixtureMeasure p m k`. -/
theorem avgError_truncatedMixtureMeasure_gt {p q : ℝ≥0∞} (hp : 2 ≤ p) (hpq : p < q) {m k n : ℕ}
    (hm : (4 : ℝ) ^ p.toReal ≤ (m : ℝ)) (hk_lo : 10 ≤ k) (hk_hi : (k : ℝ) ≤ avgLBCutoff p q m)
    (hn_lo : 16 ≤ n) (hn_hi : (n : ℝ) ≤ (1 / (54 * p.toReal)) * (k : ℝ) ^ (2 / p.toReal) *
      (m : ℝ) ^ (1 - 2 / p.toReal) * Real.log ((m : ℝ) / (k : ℝ))) {A : DetNonadaAlg p q m n}
    (hint : Integrable (fun x ↦ ‖A.eval x - lpEmbed p q m x‖) (truncatedMixtureMeasure p m k)) :
    (1 / 256) * (k : ℝ) ^ (-((p⁻¹).toReal - (q⁻¹).toReal)) <
      avgError (truncatedMixtureMeasure p m k) A := by
  have hfin : avgErrorENNReal (truncatedMixtureMeasure p m k) A ≠ ⊤ := by
    let _ : Fact (1 ≤ q) := ⟨(one_le_two.trans hp).trans hpq.le⟩
    rw [avgErrorENNReal_def, ← ofReal_integral_eq_lintegral_ofReal hint
      (.of_forall fun _ ↦ norm_nonneg _)]; exact ENNReal.ofReal_ne_top
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  rw [avgError_def, ← ENNReal.toReal_ofReal
    (by positivity : 0 ≤ (1 / 256) * (k : ℝ) ^ (-((p⁻¹).toReal - (q⁻¹).toReal)))]
  exact ENNReal.toReal_strict_mono hfin
    (avgErrorENNReal_truncatedMixtureMeasure_gt hp hpq hm hk_lo hk_hi hn_lo hn_hi A)

/-- Strict lower bound on the $n$-th minimal randomized non-adaptive error
$e^{\mathrm{ran},\mathrm{nonada}}(n, \ell_p^m \hookrightarrow \ell_q^m)$ derived from the
truncated Gaussian mixture average-case lower bound and Bakhvalov's principle. -/
theorem nthMinimalError_gt_of_avgLB {p q : ℝ≥0∞} (hp : 2 ≤ p) (hpq : p < q) {m k n : ℕ}
    (hm : (4 : ℝ) ^ p.toReal ≤ (m : ℝ)) (hk_lo : 10 ≤ k) (hk_hi : (k : ℝ) ≤ avgLBCutoff p q m)
    (hn_lo : 16 ≤ n) (hn_hi : (n : ℝ) ≤ (1 / (54 * p.toReal)) * (k : ℝ) ^ (2 / p.toReal) *
      (m : ℝ) ^ (1 - 2 / p.toReal) * Real.log ((m : ℝ) / (k : ℝ))) :
    (1 / 256) * (k : ℝ) ^ (-((p⁻¹).toReal - (q⁻¹).toReal)) < nthMinimalError p q m n := by
  have hp1 : 1 ≤ p := one_le_two.trans hp
  have h4096_nat : 4096 * k < m := by
    exact_mod_cast four_thousand_ninety_six_mul_lt_of_cutoff hp hpq hm hk_hi
  have hle := le_nthMinimalError_of_forall_avgErrorENNReal_ge hp1 hpq.le
    (truncatedMixtureMeasure p m k) (truncatedMixtureMeasure_univ_le_one (by omega))
    (truncatedMixtureMeasure_outside_unitBall hp1 (hpq.trans_le le_top).ne (by omega))
    (fun A ↦ avgErrorENNReal_truncatedMixtureMeasure_ge_strong hp hpq hm hk_lo hk_hi hn_lo hn_hi A)
  linarith [Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < k) : (0 : ℝ) < k)
    (-((p⁻¹).toReal - (q⁻¹).toReal))]

end Papers.arxiv_2608_00148
