module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Niko Nikov, Leonardo Tolomeo, "Gaussian
   measures under the Navier-Stokes and heat flows are mutually singular", arXiv:2610.23591,
   https://arxiv.org/abs/2610.23591. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_23591.GaussianHypercontractivity
public import Papers.arxiv_2610_23591.LinearOperators
public import Papers.arxiv_2610_23591.FrequencyShells

import Mathlib.MeasureTheory.Constructions.Polish.Basic
import TauCeti.Algebra.Module.ZLattice.Summable

/-!
# Canonical Gaussian Measure $\mu_0$ and Linear Heat-Flow Measures $\mu_t$

Formalizes $\mu_0$, $\mu_t = (\mathrm{e}^{t\Delta})_\# \mu_0$ on
$\dot{H}^s(\mathbb{T}^d)$ and $\mathscr{D}'(\mathbb{T}^d; \mathbb{R}^d)$, Borel `(M1)`
compatibility, divergence-free concentration, and `\eqref{eqn:Erj}` in Niko Nikov and Leonardo
Tolomeo, `arXiv:2610.23591`.

## Source correspondence
* `draft_34_submission.tex` (`arXiv:2610.23591`):
  Section 1.2, Section 3, Section 5.2.

## Formalization Notes
None.
-/

public noncomputable section

namespace Papers.arxiv_2610_23591

open MeasureTheory Complex Filter
open scoped BigOperators Real InnerProductSpace Topology ENNReal

/-! ### 1. Canonical Hermitian Gaussian Modes & Frequency Summability -/

/-- Canonical vector Hermitian Gaussian mode family $G_n$ on `GaussianModeSpace d`. -/
def canonVecGaussianModes (d : ℕ) : (Fin d → ℤ) → GaussianModeSpace d → CVec d :=
  (exists_isVecHermitianGaussianModes d).choose
/-- Canonical `IsVecHermitianGaussianModes` instance on `GaussianModeSpace d`. -/
instance instIsVecHermitianGaussianModesCanon (d : ℕ) :
    IsVecHermitianGaussianModes (canonVecGaussianModes d) (vecHermitianGaussianMeasure d) :=
  (exists_isVecHermitianGaussianModes d).choose_spec

/-- Each projected Gaussian mode $\omega \mapsto g_n(\omega) = \Pi_n G_n(\omega)$ is measurable. -/
theorem measurable_projGaussianMode {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {G : (Fin d → ℤ) → Ω → CVec d} {P : Measure Ω} [IsVecHermitianGaussianModes G P]
    (n : Fin d → ℤ) : Measurable (projGaussianMode G n) := by
  refine (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.mpr fun i ↦ ?_)
  rw [show (fun ω ↦ projGaussianMode G n ω i) =
      fun ω ↦ ∑ j : Fin d, (modeProjMatrix n i j : ℂ) * G n ω j from
    funext fun ω ↦ by rw [projGaussianMode_def, modeProjVec_apply]]
  exact Finset.measurable_sum Finset.univ fun j _ ↦
    measurable_const.mul (IsVecHermitianGaussianModes.measurable_coord (P := P) n j)

/-- Squared norm $\omega \mapsto \|g_n(\omega)\|^2$ of a projected Gaussian mode is integrable. -/
theorem integrable_norm_sq_projGaussianMode {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {G : (Fin d → ℤ) → Ω → CVec d} {P : Measure Ω} [IsVecHermitianGaussianModes G P]
    (n : Fin d → ℤ) : Integrable (fun ω ↦ ‖projGaussianMode G n ω‖ ^ 2) P := by
  have hsum : Integrable (fun ω ↦ ∑ i : Fin d, (G n ω i * G (-n) ω i).re) P :=
    integrable_finsetSum Finset.univ fun i _ ↦ Complex.reCLM.integrable_comp <| by
      simpa [Fin.prod_univ_two] using IsVecHermitianGaussianModes.integrable_prod (G := G)
        (P := P) (Finset.univ : Finset (Fin 2)) ![n, -n] ![i, i]
  have hdom : Integrable (fun ω ↦ ‖G n ω‖ ^ 2) P := hsum.congr <| Eventually.of_forall fun ω ↦ by
    dsimp only; rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← IsVecHermitianGaussianModes.conj_apply P n ω i, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  refine hdom.mono' ((measurable_projGaussianMode (P := P) n).norm.pow_const 2).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), projGaussianMode_def]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_modeProjVec_le n (G n ω)) 2

/-- Lattice summability $\sum_{n \in \mathbb{Z}^d} |n|^{-2r} < \infty$ whenever $r > d / 2$. -/
theorem summable_freqSq_rpow_neg {d : ℕ} {r : ℝ} (hr : (d : ℝ) / 2 < r) :
    Summable fun n : Fin d → ℤ ↦ (freqSq n : ℝ) ^ (-r) := by
  have hrpos : 0 < r := lt_of_le_of_lt (by positivity) hr
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
    (TauCeti.summable_pi_int_norm_rpow (-2 * r) (by rw [Fintype.card_fin]; linarith))
  by_cases hn : n = 0
  · subst hn; rw [freqSq_zero, Nat.cast_zero, Real.zero_rpow (by linarith)]; positivity
  · have hn_pos : 0 < ‖n‖ := norm_pos_iff.mpr hn
    exact (Real.rpow_le_rpow_of_nonpos (pow_pos hn_pos 2) (norm_pi_sq_le_freqSq n)
      (by linarith)).trans_eq
      (by rw [← Real.rpow_natCast ‖n‖ 2, ← Real.rpow_mul hn_pos.le]; ring_nf)

private lemma rpow_nat_mul_exp_le (k : ℕ) {t x : ℝ} (ht : 0 < t) (hx : 0 ≤ x) :
    x ^ k * Real.exp (-2 * t * x) ≤ ((k : ℝ) / (2 * t)) ^ k := by
  by_cases hk0 : k = 0
  · subst hk0; simp only [pow_zero, one_mul, Real.exp_le_one_iff]; nlinarith
  · have hk_pos : 0 < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0)
    set y : ℝ := 2 * t * x / (k : ℝ)
    have hy_exp : y ^ k ≤ Real.exp (2 * t * x) :=
      (pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp y]) k).trans_eq
        ((Real.exp_nat_mul y k).symm.trans (congrArg Real.exp (mul_div_cancel₀ _ hk_pos.ne')))
    have hprod : (2 * t / (k : ℝ)) ^ k * (x ^ k * Real.exp (-2 * t * x)) ≤ 1 := by
      rw [← mul_assoc, show (2 * t / (k : ℝ)) ^ k * x ^ k = y ^ k by
        dsimp only [y]; rw [← mul_pow, div_mul_eq_mul_div]]
      exact (mul_le_mul_of_nonneg_right hy_exp (Real.exp_pos _).le).trans_eq
        (by rw [← Real.exp_add]; simp)
    rw [← one_mul (x ^ k * _), show (1 : ℝ) = ((k : ℝ) / (2 * t)) ^ k * (2 * t / (k : ℝ)) ^ k by
        rw [← mul_pow, show ((k : ℝ) / (2 * t)) * (2 * t / (k : ℝ)) = 1 by
          field_simp [hk_pos.ne', ht.ne'], one_pow], mul_assoc]
    simpa using mul_le_mul_of_nonneg_left hprod (by positivity)

/-- Heat-damped lattice summability $\sum_{n} |n|^{2r} \mathrm{e}^{-2t|n|^2} < \infty$ ($t > 0$). -/
theorem summable_freqSq_rpow_mul_exp {d : ℕ} (r : ℝ) {t : ℝ} (ht : 0 < t) :
    Summable fun n : Fin d → ℤ ↦ (freqSq n : ℝ) ^ r * Real.exp (-2 * t * (freqSq n : ℝ)) := by
  set k : ℕ := ⌈max (r + (d : ℝ) + 1) 0⌉₊
  have htail := (summable_freqSq_rpow_neg (d := d) (r := (d : ℝ) + 1) (by linarith)).mul_left
    (((k : ℝ) / (2 * t)) ^ k)
  have hzero : Summable fun n : Fin d → ℤ ↦ if n = 0 then (1 : ℝ) else 0 :=
    summable_of_ne_finset_zero (s := {0}) fun n hn ↦ by simp at hn; simp [hn]
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) (htail.add hzero)
  by_cases hn : n = 0
  · subst hn; simp only [freqSq_zero, Nat.cast_zero, mul_zero, Real.exp_zero, mul_one,
      Real.zero_rpow (by linarith : -((d : ℝ) + 1) ≠ 0), ↓reduceIte]
    by_cases hr0 : r = 0 <;> simp [hr0]
  · simp only [hn, ↓reduceIte, add_zero]
    have h1 : (1 : ℝ) ≤ (freqSq n : ℝ) := Nat.one_le_cast.mpr (one_le_freqSq_iff.mpr hn)
    have hpos : 0 < (freqSq n : ℝ) := lt_of_lt_of_le zero_lt_one h1
    have hbd := (mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow_of_exponent_le h1
        ((le_max_left _ _).trans (Nat.le_ceil _))).trans_eq (Real.rpow_natCast _ k))
      (Real.exp_pos _).le).trans (rpow_nat_mul_exp_le k ht hpos.le)
    rw [show (freqSq n : ℝ) ^ r =
        (freqSq n : ℝ) ^ (r + (d : ℝ) + 1) * (freqSq n : ℝ) ^ (-((d : ℝ) + 1)) by
      rw [← Real.rpow_add hpos]; congr 1; ring,
      mul_assoc, mul_comm ((freqSq n : ℝ) ^ (-((d : ℝ) + 1))), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hbd (by positivity)

/-! ### 2. General Weighted Gaussian Series Synthesis on `Hdot` -/

private lemma cvecDot_real_smul_left {d : ℕ} (r : ℝ) (u v : CVec d) :
    cvecDot (r • u) v = (r : ℂ) * cvecDot u v := by
  simp [cvecDot_def, Complex.real_smul, mul_assoc, Finset.mul_sum]
private def weightedModes {d : ℕ} (w : (Fin d → ℤ) → ℝ) (n : Fin d → ℤ)
    (ω : GaussianModeSpace d) : CVec d :=
  if n = 0 then 0 else w n • projGaussianMode (canonVecGaussianModes d) n ω
private lemma weightedModes_zero {d : ℕ} (w : (Fin d → ℤ) → ℝ) (ω : GaussianModeSpace d) :
    weightedModes w 0 ω = 0 := by simp [weightedModes]
private lemma weightedModes_herm {d : ℕ} {w : (Fin d → ℤ) → ℝ} (hw : ∀ n, w (-n) = w n)
    (n : Fin d → ℤ) (ω : GaussianModeSpace d) :
    cvecConj (weightedModes w n ω) = weightedModes w (-n) ω := by
  by_cases hn : n = 0
  · subst hn; simp [weightedModes]
  · simp only [weightedModes, hn, neg_eq_zero, ↓reduceIte, cvecConj_real_smul, hw n,
      cvecConj_projGaussianMode (vecHermitianGaussianMeasure d)]
private lemma cvecDot_weightedModes_freq {d : ℕ} (w : (Fin d → ℤ) → ℝ) (n : Fin d → ℤ)
    (ω : GaussianModeSpace d) : cvecDot (weightedModes w n ω) (freqCVec n) = 0 := by
  by_cases hn : n = 0 <;> simp [weightedModes, hn, cvecDot_real_smul_left]
private lemma measurable_weightedModes {d : ℕ} (w : (Fin d → ℤ) → ℝ) (n : Fin d → ℤ) :
    Measurable (weightedModes w n) := by
  by_cases hn : n = 0
  · rw [show weightedModes w n = 0 from funext fun _ ↦ by simp [weightedModes, hn]]
    exact measurable_const
  · rw [show weightedModes w n = fun ω ↦ w n • projGaussianMode (canonVecGaussianModes d) n ω from
      funext fun _ ↦ by simp [weightedModes, hn]]
    exact (measurable_projGaussianMode (P := vecHermitianGaussianMeasure d) n).const_smul (w n)

private def weightedConvergent (d : ℕ) (w : (Fin d → ℤ) → ℝ) (s : ℝ) :
    Set (GaussianModeSpace d) :=
  {ω | Summable fun n : Fin d → ℤ ↦ (freqSq n : ℝ) ^ s * ‖weightedModes w n ω‖ ^ 2}
private lemma mem_weightedConvergent_iff_lintegral {d : ℕ} {w : (Fin d → ℤ) → ℝ} {s : ℝ}
    {ω : GaussianModeSpace d} :
    ω ∈ weightedConvergent d w s ↔
      ∑' n : Fin d → ℤ, ENNReal.ofReal ((freqSq n : ℝ) ^ s * ‖weightedModes w n ω‖ ^ 2) < ∞ :=
  ⟨fun h ↦ (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) h) ▸ ENNReal.ofReal_lt_top,
    fun h ↦ (ENNReal.summable_toReal h.ne).congr fun n ↦ ENNReal.toReal_ofReal (by positivity)⟩
private lemma measurableSet_weightedConvergent (d : ℕ) (w : (Fin d → ℤ) → ℝ) (s : ℝ) :
    MeasurableSet (weightedConvergent d w s) := by
  rw [show weightedConvergent d w s = (fun ω ↦ ∑' n : Fin d → ℤ,
      ENNReal.ofReal ((freqSq n : ℝ) ^ s * ‖weightedModes w n ω‖ ^ 2)) ⁻¹' Set.Iio ⊤ from
    Set.ext fun _ ↦ mem_weightedConvergent_iff_lintegral]
  exact MeasurableSet.preimage measurableSet_Iio <| Measurable.tsum fun n ↦
    (((measurable_weightedModes w n).norm.pow_const 2).const_mul _).ennreal_ofReal
private lemma measure_weightedConvergent_eq_one {d : ℕ} {w : (Fin d → ℤ) → ℝ} {s : ℝ}
    (hw0 : w 0 = 0) (hw : Summable fun n : Fin d → ℤ ↦ (freqSq n : ℝ) ^ s * w n ^ 2) :
    vecHermitianGaussianMeasure d (weightedConvergent d w s) = 1 := by
  let E : GaussianModeSpace d → ℝ≥0∞ := fun ω ↦
    ∑' n : Fin d → ℤ, ENNReal.ofReal ((freqSq n : ℝ) ^ s * ‖weightedModes w n ω‖ ^ 2)
  have hE_meas : Measurable E := Measurable.tsum fun n ↦
    (((measurable_weightedModes w n).norm.pow_const 2).const_mul _).ennreal_ofReal
  have hterm (n : Fin d → ℤ) : ∫⁻ ω, ENNReal.ofReal ((freqSq n : ℝ) ^ s * ‖weightedModes w n ω‖ ^ 2)
      ∂(vecHermitianGaussianMeasure d) =
      ENNReal.ofReal (((d : ℝ) - 1) * ((freqSq n : ℝ) ^ s * w n ^ 2)) := by
    by_cases hn : n = 0
    · subst hn; simp [weightedModes, hw0]
    · have heq : (fun ω ↦ (freqSq n : ℝ) ^ s * ‖weightedModes w n ω‖ ^ 2) =
          fun ω ↦ ((freqSq n : ℝ) ^ s * w n ^ 2) *
            ‖projGaussianMode (canonVecGaussianModes d) n ω‖ ^ 2 := by
        funext ω; simp [weightedModes, hn, norm_smul, mul_pow]; ring
      have hind : Integrable (fun ω ↦ (freqSq n : ℝ) ^ s * ‖weightedModes w n ω‖ ^ 2)
          (vecHermitianGaussianMeasure d) :=
        heq ▸ (integrable_norm_sq_projGaussianMode (P := vecHermitianGaussianMeasure d)
          n).const_mul _
      rw [← ofReal_integral_eq_lintegral_ofReal hind (Eventually.of_forall fun _ ↦ by positivity),
        heq, integral_const_mul, integral_norm_sq_projGaussianMode (G := canonVecGaussianModes d)
          (P := vecHermitianGaussianMeasure d) hn]; ring_nf
  have hlint : ∫⁻ ω, E ω ∂(vecHermitianGaussianMeasure d) ≠ ∞ := by
    rw [lintegral_tsum fun n ↦
      ((((measurable_weightedModes w n).norm.pow_const 2).const_mul _).ennreal_ofReal).aemeasurable]
    simp_rw [hterm]
    by_cases hd : d = 0
    · subst hd
      have hzero (n : Fin 0 → ℤ) :
          ENNReal.ofReal (((0 : ℕ) - 1 : ℝ) * ((freqSq n : ℝ) ^ s * w n ^ 2)) = 0 :=
        ENNReal.ofReal_eq_zero.mpr (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity))
      simp_rw [hzero]; simp
    · have hd1 : 0 ≤ (d : ℝ) - 1 := by
        have : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hd); linarith
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ mul_nonneg hd1 (by positivity))
        (hw.mul_left ((d : ℝ) - 1))]
      exact ENNReal.ofReal_ne_top
  refine (mem_ae_iff_prob_eq_one (measurableSet_weightedConvergent d w s)).mp ?_
  filter_upwards [ae_lt_top hE_meas hlint] with ω hω
  exact mem_weightedConvergent_iff_lintegral.mpr hω

private def weightedSample {d : ℕ} (w : (Fin d → ℤ) → ℝ) (s : ℝ) (hw : ∀ n, w (-n) = w n)
    (ω : GaussianModeSpace d) : Hdot d s := by
  classical
  exact if h : ω ∈ weightedConvergent d w s then
    Hdot.ofFourierModes (fun n ↦ weightedModes w n ω) (weightedModes_zero w ω)
      (fun n ↦ weightedModes_herm hw n ω) h
  else 0
private lemma fourierCoeff_weightedSample_of_mem {d : ℕ} {w : (Fin d → ℤ) → ℝ} {s : ℝ}
    (hw : ∀ n, w (-n) = w n) {ω : GaussianModeSpace d} (hω : ω ∈ weightedConvergent d w s)
    (n : Fin d → ℤ) : Hdot.fourierCoeff (weightedSample w s hw ω) n = weightedModes w n ω := by
  classical
  dsimp only [weightedSample]; split_ifs; exact Hdot.fourierCoeff_ofFourierModes _ _ _ _ n
private lemma isDivFree_weightedSample {d : ℕ} (w : (Fin d → ℤ) → ℝ) (s : ℝ)
    (hw : ∀ n, w (-n) = w n) (ω : GaussianModeSpace d) : IsDivFree (weightedSample w s hw ω) := by
  classical
  by_cases hω : ω ∈ weightedConvergent d w s
  · rw [isDivFree_def]; intro n; rw [fourierCoeff_weightedSample_of_mem hw hω n]
    exact cvecDot_weightedModes_freq ..
  · rw [show weightedSample w s hw ω = 0 from by dsimp only [weightedSample]; split_ifs; rfl]
    exact isDivFree_zero
private lemma measurable_fourierCoeff_weightedSample {d : ℕ} (w : (Fin d → ℤ) → ℝ) (s : ℝ)
    (hw : ∀ n, w (-n) = w n) (n : Fin d → ℤ) :
    Measurable (fun ω ↦ Hdot.fourierCoeff (weightedSample w s hw ω) n) := by
  classical
  rw [show (fun ω ↦ Hdot.fourierCoeff (weightedSample w s hw ω) n) =
      fun ω ↦ if ω ∈ weightedConvergent d w s then weightedModes w n ω else 0 from funext fun ω ↦ by
    by_cases hω : ω ∈ weightedConvergent d w s
    · simp [hω, fourierCoeff_weightedSample_of_mem hw hω n]
    · simp [weightedSample, hω]]
  exact Measurable.ite (measurableSet_weightedConvergent d w s) (measurable_weightedModes w n)
    measurable_const
private lemma measurable_weightedSample {d : ℕ} (w : (Fin d → ℤ) → ℝ) (s : ℝ)
    (hw : ∀ n, w (-n) = w n) : Measurable (weightedSample w s hw) := by
  let B : Set (Set (Hdot d s)) := {U | ∃ (u₀ : Hdot d s) (r : ℝ), 0 < r ∧ U = Metric.ball u₀ r}
  have hbasis : TopologicalSpace.IsTopologicalBasis B :=
    TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds
      (fun _ ⟨_, _, _, hU⟩ ↦ hU ▸ Metric.isOpen_ball) fun u U hu hU ↦ by
        obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hU u hu
        exact ⟨Metric.ball u r, ⟨u, r, hr, rfl⟩, Metric.mem_ball_self hr, hsub⟩
  rw [show Measurable (weightedSample w s hw) ↔
      @Measurable _ _ _ (MeasurableSpace.generateFrom B) (weightedSample w s hw) by
    rw [← hbasis.borel_eq_generateFrom, ← BorelSpace.measurable_eq (α := Hdot d s)]]
  refine measurable_generateFrom ?_; rintro U ⟨u₀, r, hr, rfl⟩
  rw [show weightedSample w s hw ⁻¹' Metric.ball u₀ r = ⋃ k : ℕ, {ω : GaussianModeSpace d |
      ‖weightedSample w s hw ω - u₀‖ ≤ r * (k : ℝ) / ((k : ℝ) + 1)} from by
    ext ω; simp only [Set.mem_preimage, Metric.mem_ball, dist_eq_norm, Set.mem_iUnion,
      Set.mem_ofPred_eq]
    refine ⟨fun hlt ↦ ?_, fun ⟨k, hk⟩ ↦ lt_of_le_of_lt hk
      ((div_lt_iff₀ (by positivity)).mpr (by nlinarith))⟩
    obtain ⟨k, hk⟩ := exists_nat_gt (r / (r - ‖weightedSample w s hw ω - u₀‖))
    have hk' : r < (r - ‖weightedSample w s hw ω - u₀‖) * ((k : ℝ) + 1) := by
      have := (div_lt_iff₀ (sub_pos.mpr hlt)).mp (hk.trans (lt_add_one (k : ℝ))); linarith
    exact ⟨k, (le_div_iff₀ (by positivity)).mpr (by linarith)⟩]
  refine MeasurableSet.iUnion fun k ↦ ?_
  set R : ℝ := r * (k : ℝ) / ((k : ℝ) + 1)
  have hR : 0 ≤ R := by positivity
  rw [show {ω : GaussianModeSpace d | ‖weightedSample w s hw ω - u₀‖ ≤ R} =
      ⋂ F : Finset (Fin d → ℤ), {ω : GaussianModeSpace d | ∑ n ∈ F, (freqSq n : ℝ) ^ s *
        ‖Hdot.fourierCoeff (weightedSample w s hw ω) n -
          Hdot.fourierCoeff u₀ n‖ ^ 2 ≤ R ^ 2} from by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    set v : Hdot d s := weightedSample w s hw ω - u₀
    have hsq : ‖v‖ ≤ R ↔ ‖v‖ ^ 2 ≤ R ^ 2 :=
      ⟨fun h ↦ pow_le_pow_left₀ (norm_nonneg v) h 2, fun h ↦ by nlinarith [norm_nonneg v]⟩
    rw [hsq, Hdot.norm_sq_eq_tsum v]
    exact ⟨fun h F ↦ by
        simpa [v] using
          ((Hdot.summable_fourierCoeff v).sum_le_tsum F (fun _ _ ↦ by positivity)).trans h,
      fun h ↦ Real.tsum_le_of_sum_le (fun _ ↦ by positivity) fun F ↦ by simpa [v] using h F⟩]
  exact MeasurableSet.iInter fun F ↦ (Finset.measurable_sum F fun n _ ↦
    ((((measurable_fourierCoeff_weightedSample w s hw n).sub_const _).norm).pow_const
      2).const_mul _) measurableSet_Iic
private lemma map_weightedMeasure_eq {d : ℕ} {w₁ w₂ : (Fin d → ℤ) → ℝ} {s₁ s₂ : ℝ}
    (hw₁ : ∀ n, w₁ (-n) = w₁ n) (hw₂ : ∀ n, w₂ (-n) = w₂ n)
    (ha₁ : ∀ᵐ ω ∂(vecHermitianGaussianMeasure d), ω ∈ weightedConvergent d w₁ s₁)
    (ha₂ : ∀ᵐ ω ∂(vecHermitianGaussianMeasure d), ω ∈ weightedConvergent d w₂ s₂)
    {E : Type*} [MeasurableSpace E] {f₁ : Hdot d s₁ → E} {f₂ : Hdot d s₂ → E}
    (hf₁ : Measurable f₁) (hf₂ : Measurable f₂)
    (heq : ∀ ω, ω ∈ weightedConvergent d w₁ s₁ → ω ∈ weightedConvergent d w₂ s₂ →
      f₁ (weightedSample w₁ s₁ hw₁ ω) = f₂ (weightedSample w₂ s₂ hw₂ ω)) :
    ((vecHermitianGaussianMeasure d).map (weightedSample w₁ s₁ hw₁)).map f₁ =
      ((vecHermitianGaussianMeasure d).map (weightedSample w₂ s₂ hw₂)).map f₂ := by
  rw [Measure.map_map hf₁ (measurable_weightedSample w₁ s₁ hw₁),
    Measure.map_map hf₂ (measurable_weightedSample w₂ s₂ hw₂)]
  refine Measure.map_congr ?_; filter_upwards [ha₁, ha₂] with ω h1 h2; exact heq ω h1 h2
private lemma map_weightedMeasure_eq_self {d : ℕ} {w₁ w₂ : (Fin d → ℤ) → ℝ} {s₁ s₂ : ℝ}
    (hw₁ : ∀ n, w₁ (-n) = w₁ n) (hw₂ : ∀ n, w₂ (-n) = w₂ n)
    (ha₁ : ∀ᵐ ω ∂(vecHermitianGaussianMeasure d), ω ∈ weightedConvergent d w₁ s₁)
    (ha₂ : ∀ᵐ ω ∂(vecHermitianGaussianMeasure d), ω ∈ weightedConvergent d w₂ s₂)
    {f : Hdot d s₁ → Hdot d s₂} (hf : Measurable f)
    (heq : ∀ ω, ω ∈ weightedConvergent d w₁ s₁ → ω ∈ weightedConvergent d w₂ s₂ →
      f (weightedSample w₁ s₁ hw₁ ω) = weightedSample w₂ s₂ hw₂ ω) :
    ((vecHermitianGaussianMeasure d).map (weightedSample w₁ s₁ hw₁)).map f =
      (vecHermitianGaussianMeasure d).map (weightedSample w₂ s₂ hw₂) := by
  rw [Measure.map_map hf (measurable_weightedSample w₁ s₁ hw₁)]
  refine Measure.map_congr ?_; filter_upwards [ha₁, ha₂] with ω h1 h2; exact heq ω h1 h2
private lemma weightedMeasure_hdotDiv_eq_one {d : ℕ} (w : (Fin d → ℤ) → ℝ) (s : ℝ)
    (hw : ∀ n, w (-n) = w n) :
    (vecHermitianGaussianMeasure d).map (weightedSample w s hw) (HdotDiv d s : Set (Hdot d s)) =
      1 := by
  rw [Measure.map_apply (measurable_weightedSample w s hw) isClosed_hdotDiv.measurableSet,
    show weightedSample w s hw ⁻¹' (HdotDiv d s : Set (Hdot d s)) = Set.univ from
      Set.ext fun ω ↦ by simp [isDivFree_weightedSample w s hw ω], measure_univ]

/-! ### 3. Initial Gaussian Measure $\mu_0$ on $\dot{H}^s(\mathbb{T}^d)$ -/

private def initWeight {d : ℕ} (α : ℝ) (n : Fin d → ℤ) : ℝ :=
  if n = 0 then 0 else (freqSq n : ℝ) ^ (-α / 2)
private lemma initWeight_sym {d : ℕ} (α : ℝ) (n : Fin d → ℤ) :
    initWeight α (-n) = initWeight α n := by simp [initWeight]
private lemma summable_initWeight_sq {d : ℕ} {α s : ℝ} (has : (d : ℝ) / 2 < α - s) :
    Summable fun n : Fin d → ℤ ↦ (freqSq n : ℝ) ^ s * (initWeight α n) ^ 2 := by
  refine (summable_freqSq_rpow_neg (d := d) has).congr fun n ↦ ?_
  by_cases hn : n = 0
  · subst hn; have hne : s - α ≠ 0 := by
      have : 0 < α - s := lt_of_le_of_lt (by positivity) has; linarith
    simp [initWeight, Real.zero_rpow hne]
  · have hpos : 0 < (freqSq n : ℝ) := Nat.cast_pos.mpr (freqSq_pos_iff.mpr hn)
    simp only [initWeight, hn, ↓reduceIte, ← Real.rpow_natCast ((freqSq n : ℝ) ^ (-α / 2)) 2,
      ← Real.rpow_mul hpos.le, ← Real.rpow_add hpos]; congr 1; ring

/-- Full-measure convergence event in `GaussianModeSpace d` for $\mu_0$ in $\dot{H}^s$. -/
def gaussianHdotConvergent (d : ℕ) (α s : ℝ) : Set (GaussianModeSpace d) :=
  weightedConvergent d (initWeight α) s
theorem mem_gaussianHdotConvergent_iff {d : ℕ} {α s : ℝ} {ω : GaussianModeSpace d} :
    ω ∈ gaussianHdotConvergent d α s ↔ Summable fun n : Fin d → ℤ ↦ (freqSq n : ℝ) ^ s *
      ‖if n = 0 then 0 else ((freqSq n : ℝ) ^ (-α / 2)) •
        projGaussianMode (canonVecGaussianModes d) n ω‖ ^ 2 := by
  refine summable_congr fun n ↦ ?_; by_cases hn : n = 0 <;> simp [weightedModes, initWeight, hn]
theorem measurableSet_gaussianHdotConvergent (d : ℕ) (α s : ℝ) :
    MeasurableSet (gaussianHdotConvergent d α s) :=
  measurableSet_weightedConvergent d (initWeight α) s
/-- Almost-sure convergence of the $\mu_0$ Fourier series in $\dot{H}^s(\mathbb{T}^d)$. -/
theorem gaussianHdotConvergent_ae {d : ℕ} {α s : ℝ} (has : (d : ℝ) / 2 < α - s) :
    ∀ᵐ ω ∂(vecHermitianGaussianMeasure d), ω ∈ gaussianHdotConvergent d α s :=
  (mem_ae_iff_prob_eq_one (measurableSet_gaussianHdotConvergent d α s)).mpr
    (measure_weightedConvergent_eq_one (by simp [initWeight]) (summable_initWeight_sq has))
theorem measure_gaussianHdotConvergent_eq_one {d : ℕ} {α s : ℝ} (has : (d : ℝ) / 2 < α - s) :
    vecHermitianGaussianMeasure d (gaussianHdotConvergent d α s) = 1 :=
  measure_weightedConvergent_eq_one (by simp [initWeight]) (summable_initWeight_sq has)

/-- Measurable random Fourier series sampling $\mu_0$ in $\dot{H}^s(\mathbb{T}^d)$. -/
def gaussianSampleHdot (d : ℕ) (α s : ℝ) (_has : (d : ℝ) / 2 < α - s)
    (ω : GaussianModeSpace d) : Hdot d s :=
  weightedSample (initWeight α) s (initWeight_sym α) ω
theorem measurable_gaussianSampleHdot (d : ℕ) (α s : ℝ) (has : (d : ℝ) / 2 < α - s) :
    Measurable (gaussianSampleHdot d α s has) :=
  measurable_weightedSample (initWeight α) s (initWeight_sym α)
theorem fourierCoeff_gaussianSampleHdot_of_mem {d : ℕ} {α s : ℝ} (has : (d : ℝ) / 2 < α - s)
    {ω : GaussianModeSpace d} (hω : ω ∈ gaussianHdotConvergent d α s) (n : Fin d → ℤ) :
    Hdot.fourierCoeff (gaussianSampleHdot d α s has ω) n = if n = 0 then 0
      else ((freqSq n : ℝ) ^ (-α / 2)) • projGaussianMode (canonVecGaussianModes d) n ω := by
  rw [gaussianSampleHdot, fourierCoeff_weightedSample_of_mem (initWeight_sym α) hω n]
  by_cases hn : n = 0 <;> simp [weightedModes, initWeight, hn]
theorem eventually_forall_fourierCoeff_gaussianSampleHdot {d : ℕ} {α s : ℝ}
    (has : (d : ℝ) / 2 < α - s) :
    ∀ᵐ ω ∂(vecHermitianGaussianMeasure d), ∀ n : Fin d → ℤ,
      Hdot.fourierCoeff (gaussianSampleHdot d α s has ω) n = if n = 0 then 0
        else ((freqSq n : ℝ) ^ (-α / 2)) • projGaussianMode (canonVecGaussianModes d) n ω := by
  filter_upwards [gaussianHdotConvergent_ae has] with ω hω n
  exact fourierCoeff_gaussianSampleHdot_of_mem has hω n
/-- Almost-sure Fourier-mode identity for `gaussianSampleHdot`. -/
theorem fourierCoeff_gaussianSampleHdot_ae {d : ℕ} {α s : ℝ} (has : (d : ℝ) / 2 < α - s)
    (n : Fin d → ℤ) : ∀ᵐ ω ∂(vecHermitianGaussianMeasure d),
      Hdot.fourierCoeff (gaussianSampleHdot d α s has ω) n = if n = 0 then 0
        else ((freqSq n : ℝ) ^ (-α / 2)) • projGaussianMode (canonVecGaussianModes d) n ω :=
  (eventually_forall_fourierCoeff_gaussianSampleHdot has).mono fun _ h ↦ h n
/-- Every sample `gaussianSampleHdot d α s has ω` is divergence-free. -/
theorem isDivFree_gaussianSampleHdot (d : ℕ) (α s : ℝ) (has : (d : ℝ) / 2 < α - s)
    (ω : GaussianModeSpace d) : IsDivFree (gaussianSampleHdot d α s has ω) :=
  isDivFree_weightedSample (initWeight α) s (initWeight_sym α) ω

/-- Canonical centred Gaussian measure $\mu_0$ on $\dot{H}^s(\mathbb{T}^d)$. -/
def gaussianMeasureHdot (d : ℕ) (α s : ℝ) (has : (d : ℝ) / 2 < α - s) : Measure (Hdot d s) :=
  (vecHermitianGaussianMeasure d).map (gaussianSampleHdot d α s has)
theorem gaussianMeasureHdot_def (d : ℕ) (α s : ℝ) (has : (d : ℝ) / 2 < α - s) :
    gaussianMeasureHdot d α s has =
      (vecHermitianGaussianMeasure d).map (gaussianSampleHdot d α s has) := by rfl
/-- `gaussianMeasureHdot d α s has` is a Borel probability measure on $\dot{H}^s(\mathbb{T}^d)$. -/
instance instIsProbabilityMeasureGaussianMeasureHdot (d : ℕ) (α s : ℝ)
    (has : (d : ℝ) / 2 < α - s) : IsProbabilityMeasure (gaussianMeasureHdot d α s has) :=
  (Measure.isProbabilityMeasure_map_iff
    (measurable_gaussianSampleHdot d α s has).aemeasurable).mpr inferInstance
/-- $\mu_0$ concentrates with full measure on $\dot{H}^s_{\mathrm{div}}(\mathbb{T}^d)$. -/
theorem gaussianMeasureHdot_hdotDiv_eq_one (d : ℕ) (α s : ℝ) (has : (d : ℝ) / 2 < α - s) :
    gaussianMeasureHdot d α s has (HdotDiv d s : Set (Hdot d s)) = 1 :=
  weightedMeasure_hdotDiv_eq_one (initWeight α) s (initWeight_sym α)
/-- Sobolev-embedding consistency of $\mu_0$ across regularities $s_1 \le s_2$. -/
theorem map_embed_gaussianMeasureHdot {d : ℕ} {α s₁ s₂ : ℝ} (h : s₁ ≤ s₂)
    (has₂ : (d : ℝ) / 2 < α - s₂) (has₁ : (d : ℝ) / 2 < α - s₁ := by linarith) :
    (gaussianMeasureHdot d α s₂ has₂).map (Hdot.embed h) = gaussianMeasureHdot d α s₁ has₁ :=
  map_weightedMeasure_eq_self (initWeight_sym α) (initWeight_sym α)
    (gaussianHdotConvergent_ae has₂) (gaussianHdotConvergent_ae has₁)
    (Hdot.embed h).continuous.measurable fun ω h2 h1 ↦ Hdot.ext_fourierCoeff fun n ↦ by
      rw [Hdot.fourierCoeff_embed]; exact (fourierCoeff_gaussianSampleHdot_of_mem has₂ h2 n).trans
        (fourierCoeff_gaussianSampleHdot_of_mem has₁ h1 n).symm
/-- Change-of-variables integration against `gaussianMeasureHdot`. -/
theorem integral_gaussianMeasureHdot {d : ℕ} {α s : ℝ} (has : (d : ℝ) / 2 < α - s)
    (F : Hdot d s → ℝ) (hF : Measurable F) :
    ∫ u, F u ∂(gaussianMeasureHdot d α s has) =
      ∫ ω, F (gaussianSampleHdot d α s has ω) ∂(vecHermitianGaussianMeasure d) := by
  rw [gaussianMeasureHdot_def, integral_map_of_stronglyMeasurable
    (measurable_gaussianSampleHdot d α s has) hF.stronglyMeasurable]

/-! ### 4. Distributional $\mu_0$ and Heat-Transported Measures $\mu_t$ -/

/-- Canonical Gaussian initial measure $\mu_0$ on $\mathscr{D}'(\mathbb{T}^d; \mathbb{R}^d)$. -/
def gaussianMeasureDist (d : ℕ) (α : ℝ) (hα : (d : ℝ) / 2 < α) : Measure (PeriodicVecDist d) :=
  (gaussianMeasureHdot d α 0 (by linarith)).map Hdot.toDist
theorem gaussianMeasureDist_def (d : ℕ) (α : ℝ) (hα : (d : ℝ) / 2 < α) :
    gaussianMeasureDist d α hα =
      (gaussianMeasureHdot d α 0 (by linarith)).map Hdot.toDist := by rfl
/-- `gaussianMeasureDist d α hα` is a Borel probability measure. -/
instance instIsProbabilityMeasureGaussianMeasureDist (d : ℕ) (α : ℝ) (hα : (d : ℝ) / 2 < α) :
    IsProbabilityMeasure (gaussianMeasureDist d α hα) :=
  (Measure.isProbabilityMeasure_map_iff Hdot.continuous_toDist.measurable.aemeasurable).mpr
    inferInstance
/-- Pushing `gaussianMeasureHdot d α s has` to $\mathscr{D}'$ yields `gaussianMeasureDist`. -/
theorem map_toDist_gaussianMeasureHdot {d : ℕ} {α s : ℝ} (hα : (d : ℝ) / 2 < α)
    (has : (d : ℝ) / 2 < α - s) :
    (gaussianMeasureHdot d α s has).map Hdot.toDist = gaussianMeasureDist d α hα :=
  map_weightedMeasure_eq (initWeight_sym α) (initWeight_sym α) (gaussianHdotConvergent_ae has)
    (gaussianHdotConvergent_ae (d := d) (α := α) (s := 0) (by linarith))
    Hdot.continuous_toDist.measurable Hdot.continuous_toDist.measurable fun ω hs h0 ↦
      PeriodicVecDist.ext_fourierCoeff fun n ↦ by
        simp only [Hdot.distFourierCoeff_toDist]
        exact (fourierCoeff_gaussianSampleHdot_of_mem has hs n).trans
          (fourierCoeff_gaussianSampleHdot_of_mem (by linarith) h0 n).symm
/-- $\mu_0$ assigns full measure $1$ to $\dot{H}^s(\mathbb{T}^d) \subseteq \mathscr{D}'$. -/
theorem gaussianMeasureDist_range_toDist_eq_one {d : ℕ} {α s : ℝ} (hα : (d : ℝ) / 2 < α)
    (has : (d : ℝ) / 2 < α - s) :
    gaussianMeasureDist d α hα (Set.range (Hdot.toDist (d := d) (s := s))) = 1 := by
  rw [← map_toDist_gaussianMeasureHdot hα has,
    Measure.map_apply Hdot.continuous_toDist.measurable Hdot.measurableSet_range_toDist,
    Set.preimage_range, measure_univ]
/-- $\mu_0$ concentrates with full measure on divergence-free periodic distributions. -/
theorem gaussianMeasureDist_isDivFreeDist_eq_one (d : ℕ) (α : ℝ) (hα : (d : ℝ) / 2 < α) :
    gaussianMeasureDist d α hα {T : PeriodicVecDist d | IsDivFreeDist T} = 1 := by
  rw [gaussianMeasureDist_def,
    Measure.map_apply Hdot.continuous_toDist.measurable measurableSet_isDivFreeDist]
  exact le_antisymm prob_le_one
    ((gaussianMeasureHdot_hdotDiv_eq_one d α 0 (by linarith)).symm.trans_le
      (measure_mono fun u hu ↦ by simpa [isDivFree_iff_isDivFreeDist] using hu))

private def heatWeight {d : ℕ} (α t : ℝ) (n : Fin d → ℤ) : ℝ :=
  if n = 0 then 0 else Real.exp (-t * (freqSq n : ℝ)) * (freqSq n : ℝ) ^ (-α / 2)
private lemma heatWeight_sym {d : ℕ} (α t : ℝ) (n : Fin d → ℤ) :
    heatWeight α t (-n) = heatWeight α t n := by simp [heatWeight]
private lemma summable_heatWeight_sq {d : ℕ} (α r : ℝ) {t : ℝ} (ht : 0 < t) :
    Summable fun n : Fin d → ℤ ↦ (freqSq n : ℝ) ^ r * (heatWeight α t n) ^ 2 := by
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
    (summable_freqSq_rpow_mul_exp (d := d) (r - α) ht)
  by_cases hn : n = 0
  · subst hn; simp only [heatWeight, ↓reduceIte, zero_pow two_ne_zero, mul_zero]; positivity
  · have hpos : 0 < (freqSq n : ℝ) := Nat.cast_pos.mpr (freqSq_pos_iff.mpr hn)
    simp only [heatWeight, hn, ↓reduceIte, mul_pow, ← Real.exp_nat_mul (-t * (freqSq n : ℝ)) 2,
      ← Real.rpow_natCast ((freqSq n : ℝ) ^ (-α / 2)) 2, ← Real.rpow_mul hpos.le]
    have hrpow : (freqSq n : ℝ) ^ r * (freqSq n : ℝ) ^ (-α / 2 * (2 : ℕ)) =
        (freqSq n : ℝ) ^ (r - α) := by rw [← Real.rpow_add hpos]; congr 1; push_cast; ring
    rw [show ((2 : ℕ) : ℝ) * (-t * (freqSq n : ℝ)) = -2 * t * (freqSq n : ℝ) by push_cast; ring,
      mul_left_comm ((freqSq n : ℝ) ^ r), ← hrpow]; exact le_of_eq (by ring)

/-- Full-measure convergence event in `GaussianModeSpace d` for $\mu_t$ in $\dot{H}^r$. -/
def heatGaussianConvergent (d : ℕ) (α r t : ℝ) : Set (GaussianModeSpace d) :=
  weightedConvergent d (heatWeight α t) r
theorem measurableSet_heatGaussianConvergent (d : ℕ) (α r t : ℝ) :
    MeasurableSet (heatGaussianConvergent d α r t) :=
  measurableSet_weightedConvergent d (heatWeight α t) r
/-- Almost-sure convergence of the $\mu_t$ Fourier series in $\dot{H}^r(\mathbb{T}^d)$ ($t > 0$). -/
theorem heatGaussianConvergent_ae {d : ℕ} (α r : ℝ) {t : ℝ} (ht : 0 < t) :
    ∀ᵐ ω ∂(vecHermitianGaussianMeasure d), ω ∈ heatGaussianConvergent d α r t :=
  (mem_ae_iff_prob_eq_one (measurableSet_heatGaussianConvergent d α r t)).mpr
    (measure_weightedConvergent_eq_one (by simp [heatWeight]) (summable_heatWeight_sq α r ht))

/-- Measurable random Fourier series sampling $\mu_t = (\mathrm{e}^{t\Delta})_\# \mu_0$ in
$\dot{H}^r(\mathbb{T}^d)$ for any $t > 0$ and $r, \alpha \in \mathbb{R}$. -/
def heatGaussianSample (d : ℕ) (α r t : ℝ) (_ht : 0 < t) (ω : GaussianModeSpace d) :
    Hdot d r :=
  weightedSample (heatWeight α t) r (heatWeight_sym α t) ω
theorem measurable_heatGaussianSample (d : ℕ) (α r t : ℝ) (ht : 0 < t) :
    Measurable (heatGaussianSample d α r t ht) :=
  measurable_weightedSample (heatWeight α t) r (heatWeight_sym α t)
theorem fourierCoeff_heatGaussianSample_of_mem {d : ℕ} {α r t : ℝ} (ht : 0 < t)
    {ω : GaussianModeSpace d} (hω : ω ∈ heatGaussianConvergent d α r t) (n : Fin d → ℤ) :
    Hdot.fourierCoeff (heatGaussianSample d α r t ht ω) n = Real.exp (-t * (freqSq n : ℝ)) •
      if n = 0 then 0
      else ((freqSq n : ℝ) ^ (-α / 2)) • projGaussianMode (canonVecGaussianModes d) n ω := by
  rw [heatGaussianSample, fourierCoeff_weightedSample_of_mem (heatWeight_sym α t) hω n]
  by_cases hn : n = 0
  · simp [weightedModes, hn]
  · simp [weightedModes, heatWeight, hn, mul_smul]
theorem eventually_forall_fourierCoeff_heatGaussianSample {d : ℕ} (α r : ℝ) {t : ℝ}
    (ht : 0 < t) : ∀ᵐ ω ∂(vecHermitianGaussianMeasure d), ∀ n : Fin d → ℤ,
      Hdot.fourierCoeff (heatGaussianSample d α r t ht ω) n = Real.exp (-t * (freqSq n : ℝ)) •
        if n = 0 then 0
        else ((freqSq n : ℝ) ^ (-α / 2)) • projGaussianMode (canonVecGaussianModes d) n ω := by
  filter_upwards [heatGaussianConvergent_ae α r ht] with ω hω n
  exact fourierCoeff_heatGaussianSample_of_mem ht hω n
/-- Almost-sure Fourier-mode identity for `heatGaussianSample`. -/
theorem fourierCoeff_heatGaussianSample_ae {d : ℕ} (α r : ℝ) {t : ℝ} (ht : 0 < t)
    (n : Fin d → ℤ) : ∀ᵐ ω ∂(vecHermitianGaussianMeasure d),
      Hdot.fourierCoeff (heatGaussianSample d α r t ht ω) n = Real.exp (-t * (freqSq n : ℝ)) •
        if n = 0 then 0
        else ((freqSq n : ℝ) ^ (-α / 2)) • projGaussianMode (canonVecGaussianModes d) n ω :=
  (eventually_forall_fourierCoeff_heatGaussianSample α r ht).mono fun _ h ↦ h n
/-- Every sample `heatGaussianSample d α r t ht ω` is divergence-free. -/
theorem isDivFree_heatGaussianSample (d : ℕ) (α r t : ℝ) (ht : 0 < t)
    (ω : GaussianModeSpace d) : IsDivFree (heatGaussianSample d α r t ht ω) :=
  isDivFree_weightedSample (heatWeight α t) r (heatWeight_sym α t) ω

/-- Heat-transported Gaussian measure $\mu_t = (\mathrm{e}^{t\Delta})_\# \mu_0$ on
$\dot{H}^r(\mathbb{T}^d)$ for any $r \in \mathbb{R}$ and $t > 0$. -/
def heatGaussianMeasureHdot (d : ℕ) (α r t : ℝ) (ht : 0 < t) : Measure (Hdot d r) :=
  (vecHermitianGaussianMeasure d).map (heatGaussianSample d α r t ht)
theorem heatGaussianMeasureHdot_def (d : ℕ) (α r t : ℝ) (ht : 0 < t) :
    heatGaussianMeasureHdot d α r t ht =
      (vecHermitianGaussianMeasure d).map (heatGaussianSample d α r t ht) := by rfl
/-- `heatGaussianMeasureHdot d α r t ht` is a Borel probability measure on $\dot{H}^r$. -/
instance instIsProbabilityMeasureHeatGaussianMeasureHdot (d : ℕ) (α r t : ℝ) (ht : 0 < t) :
    IsProbabilityMeasure (heatGaussianMeasureHdot d α r t ht) :=
  (Measure.isProbabilityMeasure_map_iff
    (measurable_heatGaussianSample d α r t ht).aemeasurable).mpr inferInstance
/-- $\mu_t$ concentrates with full measure on $\dot{H}^r_{\mathrm{div}}(\mathbb{T}^d)$. -/
theorem heatGaussianMeasureHdot_hdotDiv_eq_one (d : ℕ) (α r t : ℝ) (ht : 0 < t) :
    heatGaussianMeasureHdot d α r t ht (HdotDiv d r : Set (Hdot d r)) = 1 :=
  weightedMeasure_hdotDiv_eq_one (heatWeight α t) r (heatWeight_sym α t)
/-- Change-of-variables integration against `heatGaussianMeasureHdot`. -/
theorem integral_heatGaussianMeasureHdot {d : ℕ} {α r t : ℝ} (ht : 0 < t)
    (F : Hdot d r → ℝ) (hF : Measurable F) :
    ∫ u, F u ∂(heatGaussianMeasureHdot d α r t ht) =
      ∫ ω, F (heatGaussianSample d α r t ht ω) ∂(vecHermitianGaussianMeasure d) := by
  rw [heatGaussianMeasureHdot_def, integral_map_of_stronglyMeasurable
    (measurable_heatGaussianSample d α r t ht) hF.stronglyMeasurable]

/-- Heat-transported Gaussian measure $\mu_t$ on $\mathscr{D}'(\mathbb{T}^d; \mathbb{R}^d)$. -/
def heatGaussianMeasureDist (d : ℕ) (α : ℝ) (hα : (d : ℝ) / 2 < α) (t : ℝ) :
    Measure (PeriodicVecDist d) :=
  if ht : 0 < t then (heatGaussianMeasureHdot d α 0 t ht).map Hdot.toDist
  else gaussianMeasureDist d α hα
theorem heatGaussianMeasureDist_of_pos {d : ℕ} {α : ℝ} (hα : (d : ℝ) / 2 < α) {t : ℝ}
    (ht : 0 < t) :
    heatGaussianMeasureDist d α hα t = (heatGaussianMeasureHdot d α 0 t ht).map Hdot.toDist := by
  rw [heatGaussianMeasureDist]; split_ifs; rfl
theorem heatGaussianMeasureDist_of_nonpos {d : ℕ} {α : ℝ} (hα : (d : ℝ) / 2 < α) {t : ℝ}
    (ht : t ≤ 0) : heatGaussianMeasureDist d α hα t = gaussianMeasureDist d α hα := by
  rw [heatGaussianMeasureDist]; split_ifs with h; exacts [absurd h (not_lt.mpr ht), rfl]
/-- `heatGaussianMeasureDist d α hα t` is a Borel probability measure. -/
instance instIsProbabilityMeasureHeatGaussianMeasureDist (d : ℕ) (α : ℝ) (hα : (d : ℝ) / 2 < α)
    (t : ℝ) : IsProbabilityMeasure (heatGaussianMeasureDist d α hα t) := by
  by_cases ht : 0 < t
  · rw [heatGaussianMeasureDist_of_pos hα ht]
    exact (Measure.isProbabilityMeasure_map_iff Hdot.continuous_toDist.measurable.aemeasurable).mpr
      inferInstance
  · rw [heatGaussianMeasureDist_of_nonpos hα (not_lt.mp ht)]; infer_instance

/-- Pushing `gaussianMeasureHdot` forward by `heatSemigroup t` gives `heatGaussianMeasureHdot`. -/
theorem map_heatSemigroup_gaussianMeasureHdot {d : ℕ} {α s t : ℝ} (has : (d : ℝ) / 2 < α - s)
    (ht : 0 < t) :
    (gaussianMeasureHdot d α s has).map (heatSemigroup t) =
      heatGaussianMeasureHdot d α s t ht :=
  map_weightedMeasure_eq_self (initWeight_sym α) (heatWeight_sym α t)
    (gaussianHdotConvergent_ae has) (heatGaussianConvergent_ae α s ht)
    (heatSemigroup t).continuous.measurable fun ω h0 htω ↦ Hdot.ext_fourierCoeff fun n ↦ by
      rw [fourierCoeff_heatSemigroup_of_nonneg ht.le]
      exact (congrArg (Real.exp (-t * (freqSq n : ℝ)) • ·)
        (fourierCoeff_gaussianSampleHdot_of_mem has h0 n)).trans
        (fourierCoeff_heatGaussianSample_of_mem ht htω n).symm
/-- Parabolic smoothing pushforward via `heatSemigroupTo s₁ s₂ ht`. -/
theorem map_heatSemigroupTo_gaussianMeasureHdot {d : ℕ} {α s₁ s₂ t : ℝ}
    (has₁ : (d : ℝ) / 2 < α - s₁) (ht : 0 < t) :
    (gaussianMeasureHdot d α s₁ has₁).map (heatSemigroupTo s₁ s₂ ht) =
      heatGaussianMeasureHdot d α s₂ t ht :=
  map_weightedMeasure_eq_self (initWeight_sym α) (heatWeight_sym α t)
    (gaussianHdotConvergent_ae has₁) (heatGaussianConvergent_ae α s₂ ht)
    (heatSemigroupTo s₁ s₂ ht).continuous.measurable fun ω h0 htω ↦
      Hdot.ext_fourierCoeff fun n ↦ by
        rw [fourierCoeff_heatSemigroupTo]
        exact (congrArg (Real.exp (-t * (freqSq n : ℝ)) • ·)
          (fourierCoeff_gaussianSampleHdot_of_mem has₁ h0 n)).trans
          (fourierCoeff_heatGaussianSample_of_mem ht htω n).symm
/-- Sobolev-embedding consistency of $\mu_t$ across regularities $s_1 \le s_2$. -/
theorem map_embed_heatGaussianMeasureHdot {d : ℕ} {α s₁ s₂ t : ℝ} (h : s₁ ≤ s₂) (ht : 0 < t) :
    (heatGaussianMeasureHdot d α s₂ t ht).map (Hdot.embed h) =
      heatGaussianMeasureHdot d α s₁ t ht :=
  map_weightedMeasure_eq_self (heatWeight_sym α t) (heatWeight_sym α t)
    (heatGaussianConvergent_ae α s₂ ht) (heatGaussianConvergent_ae α s₁ ht)
    (Hdot.embed h).continuous.measurable fun ω h2 h1 ↦ Hdot.ext_fourierCoeff fun n ↦ by
      rw [Hdot.fourierCoeff_embed]; exact (fourierCoeff_heatGaussianSample_of_mem ht h2 n).trans
        (fourierCoeff_heatGaussianSample_of_mem ht h1 n).symm
/-- Distributional consistency of $\mu_t$ across all $r \in \mathbb{R}$. -/
theorem map_toDist_heatGaussianMeasureHdot {d : ℕ} {α r t : ℝ} (hα : (d : ℝ) / 2 < α)
    (ht : 0 < t) :
    (heatGaussianMeasureHdot d α r t ht).map Hdot.toDist = heatGaussianMeasureDist d α hα t := by
  rw [heatGaussianMeasureDist_of_pos hα ht]
  exact map_weightedMeasure_eq (heatWeight_sym α t) (heatWeight_sym α t)
    (heatGaussianConvergent_ae α r ht) (heatGaussianConvergent_ae α 0 ht)
    Hdot.continuous_toDist.measurable Hdot.continuous_toDist.measurable fun ω hr h0 ↦
      PeriodicVecDist.ext_fourierCoeff fun n ↦ by
        simp only [Hdot.distFourierCoeff_toDist]
        exact (fourierCoeff_heatGaussianSample_of_mem ht hr n).trans
          (fourierCoeff_heatGaussianSample_of_mem ht h0 n).symm
/-- For every $t > 0$ and $r \in \mathbb{R}$, $\mu_t(\dot{H}^r(\mathbb{T}^d)) = 1$. -/
theorem heatGaussianMeasureDist_range_toDist_eq_one {d : ℕ} {α r t : ℝ} (hα : (d : ℝ) / 2 < α)
    (ht : 0 < t) :
    heatGaussianMeasureDist d α hα t (Set.range (Hdot.toDist (d := d) (s := r))) = 1 := by
  rw [← map_toDist_heatGaussianMeasureHdot (r := r) hα ht,
    Measure.map_apply Hdot.continuous_toDist.measurable Hdot.measurableSet_range_toDist,
    Set.preimage_range, measure_univ]
/-- $\mu_t$ concentrates with full measure on divergence-free periodic distributions for all $t$. -/
theorem heatGaussianMeasureDist_isDivFreeDist_eq_one (d : ℕ) (α : ℝ) (hα : (d : ℝ) / 2 < α)
    (t : ℝ) :
    heatGaussianMeasureDist d α hα t {T : PeriodicVecDist d | IsDivFreeDist T} = 1 := by
  by_cases ht : 0 < t
  · rw [← map_toDist_heatGaussianMeasureHdot (r := 0) hα ht,
      Measure.map_apply Hdot.continuous_toDist.measurable measurableSet_isDivFreeDist]
    exact le_antisymm prob_le_one
      ((heatGaussianMeasureHdot_hdotDiv_eq_one d α 0 t ht).symm.trans_le
        (measure_mono fun u hu ↦ by simpa [isDivFree_iff_isDivFreeDist] using hu))
  · rw [heatGaussianMeasureDist_of_nonpos hα (not_lt.mp ht)]
    exact gaussianMeasureDist_isDivFreeDist_eq_one d α hα
/-- `(M1)` Borel transport identity for $\mu_t$. -/
theorem heatGaussianMeasureDist_image_toDist {d : ℕ} {α r t : ℝ} (hα : (d : ℝ) / 2 < α)
    (ht : 0 < t) (A : Set (Hdot d r)) :
    heatGaussianMeasureDist d α hα t (Hdot.toDist (d := d) (s := r) '' A) =
      heatGaussianMeasureHdot d α r t ht A := by
  rw [← map_toDist_heatGaussianMeasureHdot (r := r) hα ht,
    Hdot.measurableEmbedding_toDist.map_apply, Set.preimage_image_eq A Hdot.toDist_injective]
/-- Semigroup flow law $\mu_{t_1 + t_2} = (\mathrm{e}^{t_2 \Delta})_\# \mu_{t_1}$ on
$\dot{H}^r(\mathbb{T}^d)$ for $t_1 > 0$ and $t_2 \ge 0$. -/
theorem heatGaussianMeasureHdot_add {d : ℕ} (α r : ℝ) {t₁ t₂ : ℝ} (ht₁ : 0 < t₁)
    (ht₂ : 0 ≤ t₂) :
    heatGaussianMeasureHdot d α r (t₁ + t₂) (add_pos_of_pos_of_nonneg ht₁ ht₂) =
      (heatGaussianMeasureHdot d α r t₁ ht₁).map (heatSemigroup t₂) := by
  symm
  exact map_weightedMeasure_eq_self (heatWeight_sym α t₁) (heatWeight_sym α (t₁ + t₂))
    (heatGaussianConvergent_ae α r ht₁)
    (heatGaussianConvergent_ae α r (add_pos_of_pos_of_nonneg ht₁ ht₂))
    (heatSemigroup t₂).continuous.measurable fun ω h1 h12 ↦ Hdot.ext_fourierCoeff fun n ↦ by
      rw [fourierCoeff_heatSemigroup_of_nonneg ht₂]
      change Real.exp (-t₂ * (freqSq n : ℝ)) •
          Hdot.fourierCoeff (heatGaussianSample d α r t₁ ht₁ ω) n =
        Hdot.fourierCoeff
          (heatGaussianSample d α r (t₁ + t₂) (add_pos_of_pos_of_nonneg ht₁ ht₂) ω) n
      rw [fourierCoeff_heatGaussianSample_of_mem ht₁ h1 n,
        fourierCoeff_heatGaussianSample_of_mem (add_pos_of_pos_of_nonneg ht₁ ht₂) h12 n,
        smul_smul, ← Real.exp_add]; congr 2; ring
/-- Distributional semigroup flow law
$\bigl((\mathrm{e}^{t_2 \Delta})_\# \mu_{t_1}\bigr) = \mu_{t_1 + t_2}$ in $\mathscr{D}'$. -/
theorem heatGaussianMeasureDist_add {d : ℕ} {α r : ℝ} (hα : (d : ℝ) / 2 < α) {t₁ t₂ : ℝ}
    (ht₁ : 0 < t₁) (ht₂ : 0 ≤ t₂) :
    ((heatGaussianMeasureHdot d α r t₁ ht₁).map (heatSemigroup t₂)).map Hdot.toDist =
      heatGaussianMeasureDist d α hα (t₁ + t₂) := by
  rw [← heatGaussianMeasureHdot_add α r ht₁ ht₂,
    map_toDist_heatGaussianMeasureHdot hα (add_pos_of_pos_of_nonneg ht₁ ht₂)]

/-! ### 5. Lemma 3.2 First Shell Expectation Identity (`\eqref{eqn:Erj}`) -/

/-- Exact shell second-moment expectation under $\mu_t$ for $j \ge 1$ and $t > 0$. -/
theorem integral_norm_projShell_sq_heatGaussianMeasure {d : ℕ} (α s : ℝ) {t : ℝ} (ht : 0 < t)
    {j : ℕ} (hj : 1 ≤ j) :
    ∫ u : Hdot d s, ‖projShell j u‖ ^ 2 ∂(heatGaussianMeasureHdot d α s t ht) =
      ((d : ℝ) - 1) * (freqShell d j).card * Real.exp (-2 * t * (j : ℝ)) *
        (j : ℝ) ^ (s - α) := by
  rw [integral_heatGaussianMeasureHdot ht _
    (((projShell j).continuous.measurable.norm).pow_const 2)]
  let c : ℝ := Real.exp (-2 * t * (j : ℝ)) * (j : ℝ) ^ (s - α)
  have hjpos : 0 < (j : ℝ) := Nat.cast_pos.mpr hj
  have hae : (fun ω ↦ ‖projShell j (heatGaussianSample d α s t ht ω)‖ ^ 2)
      =ᵐ[vecHermitianGaussianMeasure d]
      fun ω ↦ ∑ n ∈ freqShell d j, c * ‖projGaussianMode (canonVecGaussianModes d) n ω‖ ^ 2 := by
    filter_upwards [heatGaussianConvergent_ae α s ht] with ω hω
    rw [norm_projShell_sq_eq_sum hj, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hfs : freqSq n = j := mem_freqShell_iff.mp hn
    have hn0 : n ≠ 0 := one_le_freqSq_iff.mp (hfs ▸ hj)
    rw [fourierCoeff_heatGaussianSample_of_mem ht hω n]
    simp only [hn0, ↓reduceIte, hfs, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.norm_of_nonneg (Real.rpow_nonneg hjpos.le _), mul_pow,
      ← Real.exp_nat_mul (-t * (j : ℝ)) 2,
      ← Real.rpow_natCast ((j : ℝ) ^ (-α / 2)) 2, ← Real.rpow_mul hjpos.le]
    have hrpow : (j : ℝ) ^ s * (j : ℝ) ^ (-α / 2 * (2 : ℕ)) = (j : ℝ) ^ (s - α) := by
      rw [← Real.rpow_add hjpos]; congr 1; push_cast; ring
    rw [show ((2 : ℕ) : ℝ) * (-t * (j : ℝ)) = -2 * t * (j : ℝ) by push_cast; ring]
    dsimp only [c]; rw [← hrpow]; ring
  rw [integral_congr_ae hae, integral_finsetSum _ fun n _ ↦
    (integrable_norm_sq_projGaussianMode (P := vecHermitianGaussianMeasure d) n).const_mul c,
    Finset.sum_congr rfl (fun n hn ↦ by
      rw [integral_const_mul, integral_norm_sq_projGaussianMode (G := canonVecGaussianModes d)
        (P := vecHermitianGaussianMeasure d)
        (one_le_freqSq_iff.mp ((mem_freqShell_iff.mp hn) ▸ hj))]),
    Finset.sum_const, nsmul_eq_mul]; dsimp only [c]; ring

/-- Lemma 3.2 (`\label{lem:Gaussian expectations}`, `\eqref{eqn:Erj}`):
$\mathbb{E}_{u \sim \mu_t}[\mathrm{e}^{\lambda t j}\|P_j u\|_{\dot{H}^s}^2] =
(d - 1)|A_j|\mathrm{e}^{(\lambda - 2)tj} j^{s - \alpha}$. -/
theorem integral_exp_mul_norm_projShell_sq_heatGaussianMeasure {d : ℕ} (_hd : 1 ≤ d)
    (α s lam t : ℝ) (ht : 0 < t) {j : ℕ} (hj : 1 ≤ j) :
    ∫ u : Hdot d s, Real.exp (lam * t * (j : ℝ)) * ‖projShell j u‖ ^ 2
        ∂(heatGaussianMeasureHdot d α s t ht) =
      ((d : ℝ) - 1) * (freqShell d j).card * Real.exp ((lam - 2) * t * (j : ℝ)) *
        (j : ℝ) ^ (s - α) := by
  rw [integral_const_mul, integral_norm_projShell_sq_heatGaussianMeasure α s ht hj,
    ← show Real.exp (lam * t * (j : ℝ)) * Real.exp (-2 * t * (j : ℝ)) =
      Real.exp ((lam - 2) * t * (j : ℝ)) by rw [← Real.exp_add]; congr 1; ring]; ring

end Papers.arxiv_2610_23591
