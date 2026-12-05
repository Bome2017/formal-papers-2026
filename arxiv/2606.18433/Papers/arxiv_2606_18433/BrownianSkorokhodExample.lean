module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammed Elhachemy, "On a class of
   Reflected Mean-Field Stochastic Differential Equations with jumps", arXiv:2606.18433v1,
   https://arxiv.org/abs/2606.18433v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_18433.RefutedTheorem3_1

import PaperLib.Probability.HypoellipticDiffusion.WienerSpace
import PaperLib.Probability.LevyProcess.SkorokhodReflection
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Basic
import PaperLib.Probability.StochasticCalculus.ItoIntegral.DoobMaximal
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Stopping
import PaperLib.Probability.StochasticIntegration.Elementary
import Mathlib.Basic.Real.ConjExponents
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp
import TauCeti.Probability.Finance.SimpleStrategy.Basic
import TauCeti.Probability.Process.Predictable.Basic
import TauCeti.Probability.Process.TimeMeasure

/-!
# Brownian Skorokhod Counterexample for Theorem 4.1(iv) (`arXiv:2606.18433`)

Constructs an explicit continuous-`A` reflected SDE solution `(brownianSkorokhodX,
brownianSkorokhodA)` on the convex 1D unit ball `Metric.ball 0 1 ⊂ ℝ¹` with `ζ = e₁ ∈ ∂B(0, 1)`,
`μ = 0`, `γ = 0`, `λ = δ_{e₀}`, and truncated continuous adapted diffusion coefficient `σ_r =
(2 - 8 M_r)₊ ∧ 1` (with `M_r = sup_{u ≤ r} |W_u|`), showing that `𝔼[A_θ² | ℱ₀] ≥ θ/4` for
small `θ > 0`, which refutes the `O(θ²)` bound of Theorem 4.1(iv) (`\label{prop estim X}`,
`MF_SDEJ_280626.tex:309`) even when `A` is continuous.

## Main declarations

* `Papers.«arxiv-2606.18433».unitVecE1_1d`: unit vector `e₁ ∈ ℝ¹`.
* `Papers.«arxiv-2606.18433».brownianSkorokhodSigma`: continuous bounded adapted diffusion matrix
  satisfying $(\mathcal{H}.1)$–$(\mathcal{H}.4)$.
* `Papers.«arxiv-2606.18433».brownianSkorokhodX`, `brownianSkorokhodA`: continuous-`A` reflected
  solution on `Metric.ball 0 1 ⊂ ℝ¹`.
* `Papers.«arxiv-2606.18433».brownianSkorokhod_isContSolution`: verification of
  `IsContReflectedMFSDEJumpSolution`.
* `Papers.«arxiv-2606.18433».brownianSkorokhod_not_theta_sq`: refutation of the `O(θ²)`
  conditional second-moment estimate for `A` in Theorem 4.1(iv).

## Source correspondence

* `MF_SDEJ_280626.tex`: Section 4, Theorem 4.1(iv)
  (`\label{prop estim X}`, lines 306–309).
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric ProbabilityTheory Set
open TauCeti TauCeti.Finance TauCeti.Probability
open scoped ENNReal NNReal Topology Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2606_18433

section BrownianSkorokhod

/-- First standard basis vector `e₁` in `ℝ¹`. -/
def unitVecE1_1d : EuclideanSpace ℝ (Fin 1) :=
  EuclideanSpace.single 0 1

@[simp]
lemma norm_unitVecE1_1d : ‖unitVecE1_1d‖ = 1 := by
  simp [unitVecE1_1d]

lemma unitVecE1_1d_ofLp_zero : unitVecE1_1d.ofLp 0 = 1 := by
  simp [unitVecE1_1d]

lemma unitVecE1_1d_mem_frontier :
    unitVecE1_1d ∈ frontier (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1) := by
  rw [frontier_ball (0 : EuclideanSpace ℝ (Fin 1)) one_ne_zero, mem_sphere_zero_iff_norm,
    norm_unitVecE1_1d]

lemma unitVecE1_1d_mem_closure :
    unitVecE1_1d ∈ closure (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1) :=
  frontier_subset_closure unitVecE1_1d_mem_frontier

private lemma frame_1d_W0_continuous (ω : CanonicalOmega 1 1) :
    Continuous (fun t ↦ canonicalBrownian 1 1 0 t ω) := by
  simpa [canonicalBrownian_def] using continuous_multiWienerCoord 0 ω.2.1

private lemma frame_1d_W0_zero (ω : CanonicalOmega 1 1) :
    canonicalBrownian 1 1 0 0 ω = 0 := by
  simp [canonicalBrownian_def]

private lemma isFilteredPreBrownian_1d :
    IsFilteredPreBrownianReal (canonicalFiltration 1 1 diracLevyMeasure)
      (canonicalBrownian 1 1 0) (canonicalMeasure 1 1 diracLevyMeasure) :=
  (isReflectedMFSDEFrame_canonical (d := 1) (k := 1) (T := 1) one_pos one_pos one_pos
    diracLevyMeasure diracLevyMeasure_isLevyIntensity).isFilteredIndepPreBrownian
    |>.coord_isFilteredPreBrownianReal 0

/-- Running supremum `M_r = sup_{u ≤ r} |W_u|` realized via rational sampling. -/
def brownianSkorokhodM (r : ℝ≥0) (ω : CanonicalOmega 1 1) : ℝ :=
  ⨆ q : ℚ, |canonicalBrownian 1 1 0 (min r (q : ℝ).toNNReal) ω|

/-- Continuous bounded adapted diffusion cutoff `H_r = max 0 (min 1 (2 - 8 M_r))`. -/
def brownianSkorokhodH (r : ℝ≥0) (ω : CanonicalOmega 1 1) : ℝ :=
  max 0 (min 1 (2 - 8 * brownianSkorokhodM r ω))

/-- Diffusion coefficient matrix `(1 × 1)` for the Theorem 4.1(iv) continuous-`A` counterexample. -/
def brownianSkorokhodSigma :
    CanonicalOmega 1 1 × CanonicalOmega 1 1 → ℝ → EuclideanSpace ℝ (Fin 1) →
      EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ :=
  fun ωp r _ _ ↦ Matrix.of fun _ _ ↦ brownianSkorokhodH r.toNNReal ωp.2

private lemma brownianSkorokhodM_bddAbove (r : ℝ≥0) (ω : CanonicalOmega 1 1) :
    BddAbove (Set.range fun q : ℚ ↦ |canonicalBrownian 1 1 0 (min r (q : ℝ).toNNReal) ω|) := by
  have hbdd := isCompact_Icc.bddAbove_image
    ((frame_1d_W0_continuous ω).abs.continuousOn (s := Set.Icc (0 : ℝ≥0) r))
  rcases hbdd with ⟨C, hC⟩
  refine ⟨C, ?_⟩
  rintro _ ⟨q, rfl⟩
  exact hC ⟨min r (q : ℝ).toNNReal, ⟨bot_le, min_le_left _ _⟩, rfl⟩

private lemma brownianSkorokhodM_nonneg (r : ℝ≥0) (ω : CanonicalOmega 1 1) :
    0 ≤ brownianSkorokhodM r ω := by
  have hle := le_ciSup (brownianSkorokhodM_bddAbove r ω) (0 : ℚ)
  have h0 : min r ((0 : ℚ) : ℝ).toNNReal = 0 := by simp
  rw [h0, frame_1d_W0_zero ω, abs_zero] at hle
  exact hle

private lemma continuous_min_rat_image_sSup {f : ℝ≥0 → ℝ} (hf : Continuous f) (r : ℝ≥0) :
    sSup (f '' Set.Icc 0 r) = ⨆ q : ℚ, f (min r (q : ℝ).toNNReal) := by
  have hbdd_img : BddAbove (f '' Set.Icc 0 r) :=
    isCompact_Icc.bddAbove_image hf.continuousOn
  have hbdd_rat : BddAbove (Set.range fun q : ℚ ↦ f (min r (q : ℝ).toNNReal)) := by
    rcases hbdd_img with ⟨C, hC⟩
    exact ⟨C, by
      rintro _ ⟨q, rfl⟩
      exact hC ⟨min r (q : ℝ).toNNReal, ⟨bot_le, min_le_left _ _⟩, rfl⟩⟩
  refine le_antisymm ?_ ?_
  · refine csSup_le ((Set.nonempty_Icc.mpr (bot_le : (0 : ℝ≥0) ≤ r)).image f) ?_
    rintro _ ⟨u, hu, rfl⟩
    by_cases hur : u = r
    · subst hur
      obtain ⟨q, hq⟩ := exists_rat_gt (u : ℝ)
      have hmin : min u (q : ℝ).toNNReal = u := by
        refine min_eq_left (NNReal.coe_le_coe.mp ?_)
        rw [Real.coe_toNNReal _ (u.coe_nonneg.trans hq.le)]
        exact hq.le
      simpa [hmin] using le_ciSup hbdd_rat q
    · have hu_lt : (u : ℝ) < (r : ℝ) := lt_of_le_of_ne hu.2 (by exact_mod_cast hur)
      have happrox : ∀ n : ℕ, ∃ q : ℚ, (u : ℝ) ≤ (q : ℝ) ∧
          (q : ℝ) < min (r : ℝ) ((u : ℝ) + 1 / ((n : ℝ) + 1)) := fun n ↦ by
        rcases exists_rat_btwn (lt_min hu_lt (lt_add_of_pos_right (u : ℝ)
          (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)))) with ⟨q, h1, h2⟩
        exact ⟨q, h1.le, h2⟩
      choose qn hqn1 hqn2 using happrox
      have htend : Tendsto (fun n ↦ min r (qn n : ℝ).toNNReal) atTop (𝓝 u) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
        refine ⟨N, fun n hn ↦ ?_⟩
        have hqn_r : (qn n : ℝ).toNNReal ≤ r := by
          rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (u.coe_nonneg.trans (hqn1 n))]
          exact ((hqn2 n).trans_le (min_le_left _ _)).le
        rw [min_eq_right hqn_r, NNReal.dist_eq,
          Real.coe_toNNReal _ (u.coe_nonneg.trans (hqn1 n)),
          abs_of_nonneg (sub_nonneg.mpr (hqn1 n))]
        have hn' : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hn)
        have hlt2 : (qn n : ℝ) < (u : ℝ) + 1 / ((n : ℝ) + 1) :=
          (hqn2 n).trans_le (min_le_right _ _)
        linarith
      exact le_of_tendsto (hf.tendsto u |>.comp htend)
        (Eventually.of_forall fun n ↦ le_ciSup hbdd_rat (qn n))
  · exact ciSup_le fun q ↦
      le_csSup hbdd_img ⟨min r (q : ℝ).toNNReal, ⟨bot_le, min_le_left _ _⟩, rfl⟩

private lemma brownianSkorokhodM_eq_sSup (r : ℝ≥0) (ω : CanonicalOmega 1 1) :
    brownianSkorokhodM r ω =
      sSup ((fun u ↦ |canonicalBrownian 1 1 0 u ω|) '' Set.Icc 0 r) :=
  (continuous_min_rat_image_sSup (frame_1d_W0_continuous ω).abs r).symm

private lemma brownianSkorokhodM_mono (ω : CanonicalOmega 1 1) :
    Monotone (fun r ↦ brownianSkorokhodM r ω) := fun r₁ r₂ hr ↦ by
  dsimp only
  rw [brownianSkorokhodM_eq_sSup r₁ ω, brownianSkorokhodM_eq_sSup r₂ ω]
  exact csSup_le_csSup (isCompact_Icc.bddAbove_image (frame_1d_W0_continuous ω).abs.continuousOn)
    ((Set.nonempty_Icc.mpr (bot_le : (0 : ℝ≥0) ≤ r₁)).image _)
    (Set.image_mono (Set.Icc_subset_Icc_right hr))

private lemma abs_brownian_le_M {u r : ℝ≥0} (hur : u ≤ r) (ω : CanonicalOmega 1 1) :
    |canonicalBrownian 1 1 0 u ω| ≤ brownianSkorokhodM r ω := by
  rw [brownianSkorokhodM_eq_sSup]
  exact le_csSup (isCompact_Icc.bddAbove_image (frame_1d_W0_continuous ω).abs.continuousOn)
    ⟨u, ⟨bot_le, hur⟩, rfl⟩

private lemma continuous_min_rat_sup {f : ℝ≥0 → ℝ} (hf : Continuous f) :
    Continuous (fun r : ℝ≥0 ↦ ⨆ q : ℚ, f (min r (q : ℝ).toNNReal)) := by
  let g : ℝ≥0 → ℝ := fun r ↦ ⨆ q : ℚ, f (min r (q : ℝ).toNNReal)
  have hbdd : ∀ r, BddAbove (Set.range fun q : ℚ ↦ f (min r (q : ℝ).toNNReal)) := fun r ↦ by
    rcases (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ≥0) r)).bddAbove_image hf.continuousOn with
      ⟨C, hC⟩
    exact ⟨C, by
      rintro _ ⟨q, rfl⟩
      exact hC ⟨min r (q : ℝ).toNNReal, ⟨bot_le, min_le_left _ _⟩, rfl⟩⟩
  rw [Metric.continuous_iff]
  intro r₀ ε hε
  have huc : UniformContinuousOn f (Set.Icc 0 (r₀ + 1)) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hf.continuousOn
  obtain ⟨δ₀, hδ₀, huc_spec⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / 2) (half_pos hε)
  refine ⟨min 1 δ₀, lt_min one_pos hδ₀, fun r hr ↦ ?_⟩
  have hdist_le : ∀ q : ℚ,
      dist (min r (q : ℝ).toNNReal) (min r₀ (q : ℝ).toNNReal) ≤ dist r r₀ := fun q ↦ by
    rcases le_total r (q : ℝ).toNNReal with h1 | h1 <;>
      rcases le_total r₀ (q : ℝ).toNNReal with h2 | h2
    · simp [min_eq_left h1, min_eq_left h2]
    · rw [min_eq_left h1, min_eq_right h2, NNReal.dist_eq, NNReal.dist_eq]
      have h1' : (r : ℝ) ≤ ((q : ℝ).toNNReal : ℝ) := h1
      have h2' : ((q : ℝ).toNNReal : ℝ) ≤ (r₀ : ℝ) := h2
      rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      linarith
    · rw [min_eq_right h1, min_eq_left h2, NNReal.dist_eq, NNReal.dist_eq]
      have h1' : ((q : ℝ).toNNReal : ℝ) ≤ (r : ℝ) := h1
      have h2' : (r₀ : ℝ) ≤ ((q : ℝ).toNNReal : ℝ) := h2
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      linarith
    · simp [min_eq_right h1, min_eq_right h2]
  have hr_le : r ≤ r₀ + 1 := by
    have h1 : dist r r₀ < 1 := hr.trans_le (min_le_left _ _)
    rw [NNReal.dist_eq, abs_lt] at h1
    exact NNReal.coe_le_coe.mp (by push_cast; linarith)
  have hpt_le : ∀ q : ℚ, |f (min r (q : ℝ).toNNReal) - f (min r₀ (q : ℝ).toNNReal)| ≤ ε / 2 :=
    fun q ↦ by
      have hm1 : min r (q : ℝ).toNNReal ∈ Set.Icc 0 (r₀ + 1) :=
        ⟨bot_le, (min_le_left _ _).trans hr_le⟩
      have hm2 : min r₀ (q : ℝ).toNNReal ∈ Set.Icc 0 (r₀ + 1) :=
        ⟨bot_le, (min_le_left _ _).trans (le_add_of_nonneg_right zero_le_one)⟩
      exact (Real.dist_eq _ _ ▸ huc_spec _ hm1 _ hm2
        ((hdist_le q).trans_lt (hr.trans_le (min_le_right _ _)))).le
  have h1 : g r ≤ g r₀ + ε / 2 := ciSup_le fun q ↦ by
    have := abs_sub_le_iff.mp (hpt_le q)
    linarith [le_ciSup (hbdd r₀) q]
  have h2 : g r₀ ≤ g r + ε / 2 := ciSup_le fun q ↦ by
    have := abs_sub_le_iff.mp (hpt_le q)
    linarith [le_ciSup (hbdd r) q]
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

private lemma brownianSkorokhodM_continuous (ω : CanonicalOmega 1 1) :
    Continuous (fun r ↦ brownianSkorokhodM r ω) :=
  continuous_min_rat_sup (frame_1d_W0_continuous ω).abs

private lemma brownianSkorokhodH_continuous (ω : CanonicalOmega 1 1) :
    Continuous (fun r ↦ brownianSkorokhodH r ω) :=
  continuous_const.max (continuous_const.min
    (continuous_const.sub (continuous_const.mul (brownianSkorokhodM_continuous ω))))

private lemma brownianSkorokhodH_antitone (ω : CanonicalOmega 1 1) :
    Antitone (fun r ↦ brownianSkorokhodH r ω) := fun r₁ r₂ hr ↦ by
  dsimp only [brownianSkorokhodH]
  have hm := brownianSkorokhodM_mono ω hr
  exact max_le_max le_rfl (min_le_min le_rfl (by linarith))

private lemma brownianSkorokhodH_bounds (r : ℝ≥0) (ω : CanonicalOmega 1 1) :
    0 ≤ brownianSkorokhodH r ω ∧ brownianSkorokhodH r ω ≤ 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

private lemma brownianSkorokhodM_lt_quarter_of_H_pos {r : ℝ≥0} {ω : CanonicalOmega 1 1}
    (hpos : 0 < brownianSkorokhodH r ω) : brownianSkorokhodM r ω < 1 / 4 := by
  dsimp only [brownianSkorokhodH] at hpos
  have hmin : 0 < min 1 (2 - 8 * brownianSkorokhodM r ω) := by
    by_contra hle
    rw [max_eq_left (not_lt.mp hle)] at hpos
    exact lt_irrefl 0 hpos
  linarith [(lt_min_iff.mp hmin).2]

private lemma measurable_canonicalBrownian0_joint :
    Measurable (fun p : ℝ≥0 × CanonicalOmega 1 1 ↦ canonicalBrownian 1 1 0 p.1 p.2) := by
  let hW := isFilteredPreBrownian_1d
  let d : ℕ → ℝ≥0 → ℝ≥0 := fun n t ↦ (⌊(t : ℝ) * (2 : ℝ) ^ n⌋₊ : ℝ≥0) / (2 : ℝ≥0) ^ n
  have hd_tend : ∀ t : ℝ≥0, Tendsto (fun n ↦ d n t) atTop (𝓝 t) := fun t ↦ by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
    refine ⟨N, fun n hn ↦ ?_⟩
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have hfl := Nat.floor_le (mul_nonneg (NNReal.coe_nonneg t) h2pos.le)
    have hlt := Nat.lt_floor_add_one ((t : ℝ) * (2 : ℝ) ^ n)
    have hdn : (d n t : ℝ) = (⌊(t : ℝ) * (2 : ℝ) ^ n⌋₊ : ℝ) / (2 : ℝ) ^ n := by
      dsimp only [d]; push_cast; rfl
    have hle_t : (d n t : ℝ) ≤ (t : ℝ) := by
      rw [hdn, div_le_iff₀ h2pos]; exact hfl
    have hdiff_lt : (t : ℝ) - (d n t : ℝ) < (1 / 2 : ℝ) ^ n := by
      have hdiff1 : (t : ℝ) - (d n t : ℝ) < 1 / (2 : ℝ) ^ n := by
        rw [hdn, sub_lt_iff_lt_add', ← add_div, lt_div_iff₀ h2pos]
        linarith
      have hpow12 : (1 : ℝ) / (2 : ℝ) ^ n = (1 / 2 : ℝ) ^ n := by simp
      linarith
    have hpow_le : (1 / 2 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ N :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
    rw [NNReal.dist_eq, abs_of_nonpos (sub_nonpos.mpr hle_t), neg_sub]
    linarith
  have hm_n : ∀ n : ℕ,
      Measurable (fun p : ℝ≥0 × CanonicalOmega 1 1 ↦ canonicalBrownian 1 1 0 (d n p.1) p.2) :=
    fun n ↦ by
      let idx : ℝ≥0 × CanonicalOmega 1 1 → ℕ × CanonicalOmega 1 1 :=
        fun p ↦ (⌊(p.1 : ℝ) * (2 : ℝ) ^ n⌋₊, p.2)
      have hidx : Measurable idx :=
        (Nat.measurable_floor.comp ((NNReal.continuous_coe.measurable.comp measurable_fst).mul
          measurable_const)).prodMk measurable_snd
      have heval : Measurable (fun q : ℕ × CanonicalOmega 1 1 ↦
          canonicalBrownian 1 1 0 ((q.1 : ℝ≥0) / (2 : ℝ≥0) ^ n) q.2) := by
        intro s hs
        have hpre : (fun q : ℕ × CanonicalOmega 1 1 ↦
              canonicalBrownian 1 1 0 ((q.1 : ℝ≥0) / (2 : ℝ≥0) ^ n) q.2) ⁻¹' s =
            ⋃ k : ℕ, ({k} : Set ℕ) ×ˢ
              ((fun ω ↦ canonicalBrownian 1 1 0 ((k : ℝ≥0) / (2 : ℝ≥0) ^ n) ω) ⁻¹' s) := by
          ext ⟨k, ω⟩; simp
        rw [hpre]
        exact MeasurableSet.iUnion fun k ↦ (measurableSet_singleton k).prod
          (((hW.adapted ((k : ℝ≥0) / (2 : ℝ≥0) ^ n)).mono
            ((canonicalFiltration 1 1 diracLevyMeasure).le _) le_rfl) hs)
      exact heval.comp hidx
  exact measurable_of_tendsto_metrizable hm_n (tendsto_pi_nhds.mpr fun ⟨t, ω⟩ ↦
    (frame_1d_W0_continuous ω).tendsto t |>.comp (hd_tend t))

private lemma measurable_iSup_rat_nonneg {α : Type*} {mα : MeasurableSpace α}
    {f : ℚ → α → ℝ} (hf_meas : ∀ q, Measurable (f q)) (hf_nn : ∀ q x, 0 ≤ f q x)
    (hf_bdd : ∀ x, BddAbove (Set.range fun q ↦ f q x)) :
    Measurable (fun x ↦ ⨆ q : ℚ, f q x) := by
  have heq : (fun x ↦ ⨆ q : ℚ, f q x) = fun x ↦ (⨆ q : ℚ, ENNReal.ofReal (f q x)).toReal := by
    ext x
    rcases hf_bdd x with ⟨C, hC⟩
    have hC0 : 0 ≤ C := (hf_nn 0 x).trans (hC ⟨0, rfl⟩)
    have htop : (⨆ q : ℚ, ENNReal.ofReal (f q x)) < ⊤ :=
      lt_of_le_of_lt (iSup_le fun q ↦ ENNReal.ofReal_le_ofReal (hC ⟨q, rfl⟩))
        ENNReal.ofReal_lt_top
    refine le_antisymm ?_ ?_
    · refine ciSup_le fun q ↦ ?_
      rw [← ENNReal.ofReal_le_iff_le_toReal htop.ne]
      exact le_iSup (fun q ↦ ENNReal.ofReal (f q x)) q
    · rw [← ENNReal.ofReal_le_ofReal_iff (le_trans (hf_nn 0 x) (le_ciSup (hf_bdd x) 0)),
        ENNReal.ofReal_toReal htop.ne]
      exact iSup_le fun q ↦ ENNReal.ofReal_le_ofReal (le_ciSup (hf_bdd x) q)
  rw [heq]
  exact ENNReal.measurable_toReal.comp
    (Measurable.iSup fun q ↦ ENNReal.measurable_ofReal.comp (hf_meas q))

private lemma measurable_brownianSkorokhodM_joint :
    Measurable (fun p : ℝ≥0 × CanonicalOmega 1 1 ↦ brownianSkorokhodM p.1 p.2) := by
  refine measurable_iSup_rat_nonneg (fun q ↦ ?_) (fun _ _ ↦ abs_nonneg _)
    (fun p ↦ brownianSkorokhodM_bddAbove p.1 p.2)
  have hm_pair : Measurable (fun p : ℝ≥0 × CanonicalOmega 1 1 ↦
      (min p.1 (q : ℝ).toNNReal, p.2)) :=
    (measurable_fst.min measurable_const).prodMk measurable_snd
  exact continuous_abs.measurable.comp (measurable_canonicalBrownian0_joint.comp hm_pair)

private lemma stronglyAdapted_brownianSkorokhodH :
    StronglyAdapted (canonicalFiltration 1 1 diracLevyMeasure) brownianSkorokhodH := fun r ↦ by
  let hW := isFilteredPreBrownian_1d
  let ℱ := canonicalFiltration 1 1 diracLevyMeasure
  have hm_M : Measurable[ℱ r] (fun ω ↦ brownianSkorokhodM r ω) := by
    refine measurable_iSup_rat_nonneg (mα := ℱ r) (fun q ↦ ?_) (fun _ _ ↦ abs_nonneg _)
      (fun ω ↦ brownianSkorokhodM_bddAbove r ω)
    exact continuous_abs.measurable.comp
      ((hW.adapted (min r (q : ℝ).toNNReal)).mono (ℱ.mono (min_le_left _ _)) le_rfl)
  exact (continuous_const.max (continuous_const.min (continuous_const.sub
    (continuous_const.mul continuous_id)))).measurable.comp hm_M |>.stronglyMeasurable

private lemma brownianIntegrable_H :
    BrownianIntegrable (canonicalFiltration 1 1 diracLevyMeasure)
      (canonicalMeasure 1 1 diracLevyMeasure) brownianSkorokhodH :=
  brownianIntegrable_of_bound
    (stronglyAdapted_brownianSkorokhodH.isStronglyPredictable_of_continuous
      brownianSkorokhodH_continuous)
    (K := 1) fun r ω ↦ by
      rw [abs_of_nonneg (brownianSkorokhodH_bounds r ω).1]
      exact (brownianSkorokhodH_bounds r ω).2

private lemma abel_nonincreasing_sum_bound {m : ℕ} {a w : ℕ → ℝ} {B : ℝ}
    (ha_nn : ∀ j < m, 0 ≤ a j) (ha_le1 : a 0 ≤ 1)
    (ha_anti : ∀ j, j + 1 < m → a (j + 1) ≤ a j)
    (hw0 : w 0 = 0) (hB : 0 ≤ B)
    (hw_bnd : ∀ j < m, 0 < a j → |w (j + 1)| ≤ B) :
    |∑ j ∈ Finset.range m, a j * (w (j + 1) - w j)| ≤ B := by
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · simpa using hB
  · have h_abel : ∀ k : ℕ, 1 ≤ k →
        ∑ j ∈ Finset.range k, a j * (w (j + 1) - w j) =
          a (k - 1) * w k - a 0 * w 0 +
            ∑ j ∈ Finset.range (k - 1), (a j - a (j + 1)) * w (j + 1) := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base => simp; ring
      | succ k hk ih =>
        rw [Finset.sum_range_succ, ih]
        have hk1 : (k + 1) - 1 = k := Nat.succ_sub_one k
        have hkm : (k - 1) + 1 = k := Nat.sub_add_cancel hk
        rw [hk1, ← hkm, Finset.sum_range_succ, hkm]
        ring
    rw [h_abel m hm_pos, hw0, mul_zero, sub_zero]
    have hlast : |a (m - 1) * w m| ≤ a (m - 1) * B := by
      rw [abs_mul, abs_of_nonneg (ha_nn (m - 1) (Nat.sub_lt hm_pos one_pos))]
      rcases eq_or_lt_of_le (ha_nn (m - 1) (Nat.sub_lt hm_pos one_pos)) with hz | hpos
      · simp [← hz]
      · exact mul_le_mul_of_nonneg_left
          (Nat.sub_add_cancel hm_pos ▸ hw_bnd (m - 1) (Nat.sub_lt hm_pos one_pos) hpos) hpos.le
    have hsum_abs : |∑ j ∈ Finset.range (m - 1), (a j - a (j + 1)) * w (j + 1)| ≤
        ∑ j ∈ Finset.range (m - 1), (a j - a (j + 1)) * B := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
      have hj_lt : j < m - 1 := Finset.mem_range.mp hj
      have hj1_lt : j + 1 < m := Nat.lt_sub_iff_add_lt.mp hj_lt
      have hd_nn : 0 ≤ a j - a (j + 1) := sub_nonneg.mpr (ha_anti j hj1_lt)
      rw [abs_mul, abs_of_nonneg hd_nn]
      rcases eq_or_lt_of_le (ha_nn j (hj_lt.trans (Nat.sub_lt hm_pos one_pos))) with hz | hpos
      · have hj1_0 : a (j + 1) = 0 :=
          le_antisymm (hz ▸ ha_anti j hj1_lt) (ha_nn (j + 1) hj1_lt)
        simp [← hz, hj1_0]
      · exact mul_le_mul_of_nonneg_left (hw_bnd j (hj_lt.trans (Nat.sub_lt hm_pos one_pos)) hpos)
          hd_nn
    have htel : ∑ j ∈ Finset.range (m - 1), (a j - a (j + 1)) * B =
        (a 0 - a (m - 1)) * B := by
      rw [← Finset.sum_mul, Finset.sum_range_sub' a (m - 1)]
    calc |a (m - 1) * w m + ∑ j ∈ Finset.range (m - 1), (a j - a (j + 1)) * w (j + 1)|
        ≤ |a (m - 1) * w m| +
            |∑ j ∈ Finset.range (m - 1), (a j - a (j + 1)) * w (j + 1)| := abs_add_le _ _
      _ ≤ a (m - 1) * B + (a 0 - a (m - 1)) * B := add_le_add hlast (hsum_abs.trans_eq htel)
      _ = a 0 * B := by ring
      _ ≤ 1 * B := mul_le_mul_of_nonneg_right ha_le1 hB
      _ = B := one_mul B

private lemma dyadic_grid_Ioc_unique {q : ℝ≥0} (hq : 0 < q) (m : ℕ) {r : ℝ≥0}
    (hr : r ∈ Set.Ioc 0 q) :
    let τ : ℕ → ℝ≥0 := fun j ↦ ((j : ℝ≥0) / (2 : ℝ≥0) ^ m) * q
    ∃ j₀ < 2 ^ m, r ∈ Set.Ioc (τ j₀) (τ (j₀ + 1)) := by
  intro τ
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hqpos : (0 : ℝ) < (q : ℝ) := hq
  let x : ℝ := (r : ℝ) * (2 : ℝ) ^ m / (q : ℝ)
  have hx_pos : 0 < x := div_pos (mul_pos hr.1 h2pos) hqpos
  have hx_le : x ≤ (2 : ℝ) ^ m := by
    dsimp [x]; rw [div_le_iff₀ hqpos]
    calc (r : ℝ) * (2 : ℝ) ^ m ≤ (q : ℝ) * (2 : ℝ) ^ m := by gcongr; exact hr.2
      _ = (2 : ℝ) ^ m * (q : ℝ) := by ring
  let j₀ : ℕ := Nat.ceil x - 1
  have hj_add : j₀ + 1 = Nat.ceil x := Nat.sub_add_cancel (Nat.ceil_pos.mpr hx_pos)
  have hj_lt : j₀ < 2 ^ m := by
    have hceil_le : Nat.ceil x ≤ 2 ^ m := Nat.ceil_le.mpr (by exact_mod_cast hx_le)
    omega
  have hj_lo : (j₀ : ℝ) < x := by
    by_contra hle; exact absurd (Nat.ceil_le.mpr (le_of_not_gt hle)) (by omega)
  have hj_hi : x ≤ (j₀ + 1 : ℕ) := by rw [hj_add]; exact Nat.le_ceil x
  refine ⟨j₀, hj_lt, ?_⟩
  rw [Set.mem_Ioc, ← NNReal.coe_lt_coe, ← NNReal.coe_le_coe]
  dsimp only [τ]; push_cast
  constructor
  · rw [div_mul_eq_mul_div, div_lt_iff₀ h2pos]
    linarith [(lt_div_iff₀ hqpos).mp hj_lo]
  · rw [div_mul_eq_mul_div, le_div_iff₀ h2pos]
    have := (div_le_iff₀ hqpos).mp hj_hi
    push_cast at this; linarith

private lemma ae_abs_itoIntegral_H_le_quarter :
    let hW := isFilteredPreBrownian_1d
    let P := canonicalMeasure 1 1 diracLevyMeasure
    ∀ᵐ ω ∂P, ∀ s : ℝ≥0, |hW.itoIntegral brownianSkorokhodH s ω| ≤ 1 / 4 := by
  let hW := isFilteredPreBrownian_1d
  let P := canonicalMeasure 1 1 diracLevyMeasure
  let ℱ := canonicalFiltration 1 1 diracLevyMeasure
  let W₀ := canonicalBrownian 1 1 0
  have hq_ae : ∀ q : ℚ, 0 < q →
      ∀ᵐ ω ∂P, |hW.itoIntegral brownianSkorokhodH (q : ℝ).toNNReal ω| ≤ 1 / 4 := by
    intro q hq
    let t : ℝ≥0 := (q : ℝ).toNNReal
    have ht : 0 < t := NNReal.coe_pos.mp
      (by rw [Real.coe_toNNReal _ (by positivity)]; exact_mod_cast hq)
    let n : ℕ → ℕ := fun m ↦ 2 ^ m
    let τ : ℕ → ℕ → ℝ≥0 := fun m j ↦ ((j : ℝ≥0) / (2 : ℝ≥0) ^ m) * t
    let a : ℕ → ℕ → CanonicalOmega 1 1 → ℝ := fun m j ω ↦ brownianSkorokhodH (τ m j) ω
    have hτ : ∀ m, MonotoneOn (τ m) (Set.Iic (n m)) := fun m _ _ _ _ hij ↦ by
      dsimp only [τ]; gcongr
    have ha : ∀ m j, j < n m → StronglyMeasurable[ℱ (τ m j)] (a m j) := fun m j _ ↦
      stronglyAdapted_brownianSkorokhodH (τ m j)
    have ha₂ : ∀ m j, j < n m → MemLp (a m j) 2 P := fun m j _ ↦
      MemLp.of_bound ((ha m j ‹_›).mono (ℱ.le _)).aestronglyMeasurable 1
        (ae_of_all P fun ω ↦ by
          rw [Real.norm_of_nonneg (brownianSkorokhodH_bounds _ _).1]
          exact (brownianSkorokhodH_bounds _ _).2)
    have htend_hold : Tendsto (fun m ↦ eLpNorm
        (fun p : ℝ≥0 × CanonicalOmega 1 1 ↦
          simpleHolding (τ m) (n m) (a m) p.1 p.2 - brownianSkorokhodH p.1 p.2) 2
        ((timeMeasure t).prod P)) atTop (𝓝 0) := by
      let μ := (timeMeasure t).prod P
      have hmem_s : ∀ m, MemLp (fun p : ℝ≥0 × CanonicalOmega 1 1 ↦
          simpleHolding (τ m) (n m) (a m) p.1 p.2) 2 μ := fun m ↦
        (brownianIntegrable_simpleHolding (ha m) (ha₂ m)).memLp_timeMeasure t
      have hmem_H : MemLp (fun p : ℝ≥0 × CanonicalOmega 1 1 ↦ brownianSkorokhodH p.1 p.2) 2 μ :=
        brownianIntegrable_H.memLp_timeMeasure t
      have hnull0 : μ ({0} ×ˢ (Set.univ : Set (CanonicalOmega 1 1))) = 0 := by
        rw [Measure.prod_prod, timeMeasure_singleton_zero, zero_mul]
      have hIoc_mem : ∀ᵐ p : ℝ≥0 × CanonicalOmega 1 1 ∂μ, p.1 ∈ Set.Ioc 0 t := by
        rw [ae_iff]
        have hset : {p : ℝ≥0 × CanonicalOmega 1 1 | ¬ p.1 ∈ Set.Ioc 0 t} =
            (Set.Ioc 0 t)ᶜ ×ˢ (Set.univ : Set (CanonicalOmega 1 1)) := by
          ext ⟨u, ω⟩; simp
        rw [hset, Measure.prod_prod, timeMeasure_def,
          Measure.restrict_apply measurableSet_Ioc.compl,
          Set.compl_inter_self, measure_empty, zero_mul]
      have hpt : ∀ᵐ p : ℝ≥0 × CanonicalOmega 1 1 ∂μ,
          Tendsto (fun m ↦ simpleHolding (τ m) (n m) (a m) p.1 p.2) atTop
            (𝓝 (brownianSkorokhodH p.1 p.2)) := by
        filter_upwards [hIoc_mem] with ⟨u, ω⟩ hu
        have hpick : ∀ m, ∃ j₀ < n m, u ∈ Set.Ioc (τ m j₀) (τ m (j₀ + 1)) :=
          fun m ↦ dyadic_grid_Ioc_unique ht m hu
        choose jm hjm_lt hjm_mem using hpick
        have heq_m : ∀ m, simpleHolding (τ m) (n m) (a m) u ω = brownianSkorokhodH (τ m (jm m)) ω :=
          fun m ↦ simpleHolding_of_mem_Ioc (hτ m) (hjm_lt m) (hjm_mem m) ω
        simp_rw [heq_m]
        have htend_u : Tendsto (fun m ↦ τ m (jm m)) atTop (𝓝 u) := by
          rw [Metric.tendsto_atTop]
          intro ε hε
          obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one (div_pos hε (NNReal.coe_pos.mpr ht))
            (by norm_num : (1 / 2 : ℝ) < 1)
          refine ⟨M, fun m hm ↦ ?_⟩
          have hmem := hjm_mem m
          have hdiff : (τ m (jm m + 1) : ℝ) - (τ m (jm m) : ℝ) = (t : ℝ) * (1 / 2 : ℝ) ^ m := by
            dsimp only [τ]; push_cast; rw [one_div, inv_pow]; ring
          rw [NNReal.dist_eq, abs_of_neg (sub_neg.mpr (NNReal.coe_lt_coe.mpr hmem.1)), neg_sub]
          have h2 : (1 / 2 : ℝ) ^ m ≤ (1 / 2 : ℝ) ^ M :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) hm
          have h3 : (t : ℝ) * (1 / 2 : ℝ) ^ M < ε := by
            rw [mul_comm]; exact (lt_div_iff₀ (NNReal.coe_pos.mpr ht)).mp hM
          linarith [NNReal.coe_le_coe.mpr hmem.2,
            mul_le_mul_of_nonneg_left h2 (NNReal.coe_nonneg t)]
        exact (brownianSkorokhodH_continuous ω).tendsto u |>.comp htend_u
      have htend_sq : Tendsto (fun m ↦ ∫ p,
          (simpleHolding (τ m) (n m) (a m) p.1 p.2 - brownianSkorokhodH p.1 p.2) ^ 2 ∂μ)
          atTop (𝓝 0) := by
        have hdom : Tendsto (fun m ↦ ∫ p,
            (simpleHolding (τ m) (n m) (a m) p.1 p.2 - brownianSkorokhodH p.1 p.2) ^ 2 ∂μ)
            atTop (𝓝 (∫ _ : ℝ≥0 × CanonicalOmega 1 1, (0 : ℝ) ∂μ)) :=
          tendsto_integral_of_dominated_convergence (fun _ ↦ (4 : ℝ))
            (fun m ↦ ((hmem_s m).sub hmem_H).aestronglyMeasurable.pow 2)
            (integrable_const 4) (fun m ↦ Filter.eventually_of_mem (compl_mem_ae_iff.mpr hnull0)
              fun ⟨u, ω⟩ _ ↦ by
                have hs_le : |simpleHolding (τ m) (n m) (a m) u ω| ≤ 1 := by
                  by_cases hu : u ∈ Set.Ioc (τ m 0) (τ m (n m))
                  · have h0 : τ m 0 = 0 := by simp [τ]
                    have hn : τ m (n m) = t := by simp [τ, n]
                    rw [h0, hn] at hu
                    rcases dyadic_grid_Ioc_unique ht m hu with ⟨j₀, hj₀, hmem⟩
                    rw [simpleHolding_of_mem_Ioc (hτ m) hj₀ hmem ω,
                      abs_of_nonneg (brownianSkorokhodH_bounds _ _).1]
                    exact (brownianSkorokhodH_bounds _ _).2
                  · rw [simpleHolding_of_notMem_Ioc (hτ m) hu ω, abs_zero]; exact zero_le_one
                have hH_le : |brownianSkorokhodH u ω| ≤ 1 := by
                  rw [abs_of_nonneg (brownianSkorokhodH_bounds _ _).1]
                  exact (brownianSkorokhodH_bounds _ _).2
                have hsub : |simpleHolding (τ m) (n m) (a m) u ω - brownianSkorokhodH u ω| ≤ 2 :=
                  (abs_sub _ _).trans (by linarith)
                dsimp only [Pi.pow_apply, Pi.sub_apply]
                rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
                exact pow_le_pow_left₀ (abs_nonneg _) hsub 2 |>.trans_eq (by norm_num))
            (hpt.mono fun ⟨u, ω⟩ hx ↦ by
              have h0 := (hx.sub (tendsto_const_nhds (x := brownianSkorokhodH u ω))).pow 2
              simpa only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] using
                h0)
        simpa using hdom
      have hnorm_eq : ∀ m, eLpNorm (fun p : ℝ≥0 × CanonicalOmega 1 1 ↦
            simpleHolding (τ m) (n m) (a m) p.1 p.2 - brownianSkorokhodH p.1 p.2) 2 μ =
          ENNReal.ofReal (Real.sqrt (∫ p,
            (simpleHolding (τ m) (n m) (a m) p.1 p.2 - brownianSkorokhodH p.1 p.2) ^ 2 ∂μ)) :=
        fun m ↦ by
        have heq_sq :=
          ((hmem_s m).sub hmem_H).eLpNorm_eq_integral_rpow_norm two_ne_zero (by norm_num)
        change eLpNorm ((fun p ↦ simpleHolding (τ m) (n m) (a m) p.1 p.2) -
          (fun p ↦ brownianSkorokhodH p.1 p.2)) 2 μ = _
        rw [heq_sq, Real.sqrt_eq_rpow]
        norm_num
      dsimp only [μ] at hnorm_eq
      simp_rw [hnorm_eq]
      exact (ENNReal.continuous_ofReal.comp Real.continuous_sqrt).tendsto 0 |>.comp htend_sq
        |>.mono_right (by simp)
    have htend_gains := (hW.isBrownianItoIntegral_itoIntegral
      (ae_of_all P frame_1d_W0_continuous) brownianIntegrable_H).tendsto_simpleGains
      t n τ a hτ ha ha₂ htend_hold
    obtain ⟨φ, hφ, hsub_ae⟩ :=
      (tendstoInMeasure_of_tendsto_eLpNorm (two_ne_zero : (2 : ℝ≥0∞) ≠ 0)
        htend_gains).exists_seq_tendsto_ae
    filter_upwards [hsub_ae] with ω hω
    have hpt_bnd : ∀ ε : ℝ, 0 < ε → ∃ M, ∀ m ≥ M,
        |simpleGains (τ m) (n m) (a m) W₀ t ω| ≤ 1 / 4 + ε := fun ε hε ↦ by
      have huc : UniformContinuousOn (fun u ↦ W₀ u ω) (Set.Icc 0 t) :=
        isCompact_Icc.uniformContinuousOn_of_continuous (frame_1d_W0_continuous ω).continuousOn
      obtain ⟨δ, hδ, huc_spec⟩ := Metric.uniformContinuousOn_iff.mp huc ε hε
      obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one (div_pos hδ (NNReal.coe_pos.mpr ht))
        (by norm_num : (1 / 2 : ℝ) < 1)
      refine ⟨M, fun m hm ↦ ?_⟩
      have hgains_eq : simpleGains (τ m) (n m) (a m) W₀ t ω =
          ∑ j ∈ Finset.range (n m), a m j ω * (W₀ (τ m (j + 1)) ω - W₀ (τ m j) ω) := by
        have ht_eq : τ m (n m) = t := by simp [τ, n]
        rw [← ht_eq, simpleGains_apply_eq_sum (hτ m) le_rfl]
      rw [hgains_eq]
      refine abel_nonincreasing_sum_bound (B := 1 / 4 + ε) (w := fun j ↦ W₀ (τ m j) ω)
        (fun j _ ↦ (brownianSkorokhodH_bounds _ _).1)
        (brownianSkorokhodH_bounds _ _).2
        (fun j _ ↦ by
          dsimp only [a]
          exact brownianSkorokhodH_antitone ω (by dsimp only [τ]; gcongr; exact Nat.le_succ j))
        (by dsimp only [τ, W₀]; simp [frame_1d_W0_zero]) (by positivity) (fun j hj ha_pos ↦ ?_)
      have hM_lt := brownianSkorokhodM_lt_quarter_of_H_pos ha_pos
      have hwj : |W₀ (τ m j) ω| < 1 / 4 := (abs_brownian_le_M le_rfl ω).trans_lt hM_lt
      have hj_lt : j < 2 ^ m := hj
      have hj1_le : j + 1 ≤ 2 ^ m := hj_lt
      have hm1 : τ m j ∈ Set.Icc 0 t := by
        refine ⟨bot_le, ?_⟩
        dsimp [τ]
        exact mul_le_of_le_one_left bot_le (div_le_one_of_le₀
          (by exact_mod_cast (Nat.le_of_lt hj_lt)) (by positivity))
      have hm2 : τ m (j + 1) ∈ Set.Icc 0 t := by
        refine ⟨bot_le, ?_⟩
        dsimp [τ]
        exact mul_le_of_le_one_left bot_le (div_le_one_of_le₀
          (by exact_mod_cast hj1_le) (by positivity))
      have hdist : dist (τ m (j + 1)) (τ m j) < δ := by
        have hdiff : (τ m (j + 1) : ℝ) - (τ m j : ℝ) = (t : ℝ) * (1 / 2 : ℝ) ^ m := by
          dsimp only [τ]; push_cast; rw [one_div, inv_pow]; ring
        have h2 : (1 / 2 : ℝ) ^ m ≤ (1 / 2 : ℝ) ^ M :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hm
        have h3 : (t : ℝ) * (1 / 2 : ℝ) ^ M < δ := by
          rw [mul_comm]; exact (lt_div_iff₀ (NNReal.coe_pos.mpr ht)).mp hM
        rw [NNReal.dist_eq,
          abs_of_nonneg (sub_nonneg.mpr (by dsimp [τ]; gcongr; exact Nat.le_succ j)), hdiff]
        linarith [mul_le_mul_of_nonneg_left h2 (NNReal.coe_nonneg t)]
      have hosc : |W₀ (τ m (j + 1)) ω - W₀ (τ m j) ω| < ε :=
        Real.dist_eq _ _ ▸ huc_spec _ hm2 _ hm1 hdist
      calc |W₀ (τ m (j + 1)) ω| ≤ |W₀ (τ m j) ω| + |W₀ (τ m (j + 1)) ω - W₀ (τ m j) ω| := by
            simpa [sub_add_cancel] using
              abs_add_le (W₀ (τ m j) ω) (W₀ (τ m (j + 1)) ω - W₀ (τ m j) ω)
        _ ≤ 1 / 4 + ε := by linarith
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨M, hM⟩ := hpt_bnd ε hε
    have hlim_abs : Tendsto (fun k ↦ |simpleGains (τ (φ k)) (n (φ k)) (a (φ k)) W₀ t ω|)
        atTop (𝓝 |hW.itoIntegral brownianSkorokhodH t ω|) := continuous_abs.tendsto _ |>.comp hω
    refine le_of_tendsto hlim_abs (eventually_atTop.mpr ⟨M, fun k hk ↦ ?_⟩)
    exact hM (φ k) (hk.trans (hφ.id_le k))
  have hq_all : ∀ᵐ ω ∂P, ∀ q : ℚ, 0 ≤ q →
      |hW.itoIntegral brownianSkorokhodH (q : ℝ).toNNReal ω| ≤ 1 / 4 := by
    rw [ae_all_iff]
    intro q
    by_cases hq_pos : 0 < q
    · exact (hq_ae q hq_pos).mono fun ω hω _ ↦ hω
    · by_cases hq_zero : q = 0
      · subst hq_zero
        filter_upwards [hW.itoIntegral_zero_ae_eq (ae_of_all P frame_1d_W0_continuous)
          brownianIntegrable_H] with ω h0 _
        have h0' : hW.itoIntegral brownianSkorokhodH 0 ω = 0 := h0
        simp [h0']
      · exact ae_of_all P fun _ hge ↦ absurd (lt_of_le_of_ne hge (Ne.symm hq_zero)) hq_pos
  filter_upwards [hq_all, hW.ae_continuous_itoIntegral (ae_of_all P frame_1d_W0_continuous)
    brownianIntegrable_H] with ω hω_q hcont s
  have happrox : ∀ n : ℕ, ∃ q : ℚ, (s : ℝ) ≤ (q : ℝ) ∧
      (q : ℝ) < (s : ℝ) + 1 / ((n : ℝ) + 1) := fun n ↦ by
    rcases exists_rat_btwn (lt_add_of_pos_right (s : ℝ)
      (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))) with ⟨q, h1, h2⟩
    exact ⟨q, h1.le, h2⟩
  choose qn hqn1 hqn2 using happrox
  have hqn_nn : ∀ n, (0 : ℚ) ≤ qn n := fun n ↦ by
    exact_mod_cast (s.coe_nonneg.trans (hqn1 n))
  have htend_s : Tendsto (fun n ↦ (qn n : ℝ).toNNReal) atTop (𝓝 s) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [NNReal.dist_eq, Real.coe_toNNReal _ (s.coe_nonneg.trans (hqn1 n)),
      abs_of_nonneg (sub_nonneg.mpr (hqn1 n))]
    have hn' : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hn)
    linarith [hqn2 n]
  exact le_of_tendsto ((continuous_abs.comp hcont).tendsto s |>.comp htend_s)
    (Eventually.of_forall fun n ↦ hω_q (qn n) (hqn_nn n))

private def brownianSkorokhodBadSet : Set (CanonicalOmega 1 1) :=
  {ω | ¬ Continuous (fun s ↦
      isFilteredPreBrownian_1d.itoIntegral brownianSkorokhodH (min 1 s) ω) ∨
    isFilteredPreBrownian_1d.itoIntegral brownianSkorokhodH 0 ω ≠ 0 ∨
    ∃ s : ℝ≥0, (1 / 4 : ℝ) <
      |isFilteredPreBrownian_1d.itoIntegral brownianSkorokhodH (min 1 s) ω|}

private lemma brownianSkorokhodBadSet_null :
    canonicalMeasure 1 1 diracLevyMeasure brownianSkorokhodBadSet = 0 := by
  let hW := isFilteredPreBrownian_1d
  let P := canonicalMeasure 1 1 diracLevyMeasure
  have hbad : ∀ᵐ ω ∂P, ω ∉ brownianSkorokhodBadSet := by
    filter_upwards [hW.ae_continuous_itoIntegral (ae_of_all P frame_1d_W0_continuous)
        brownianIntegrable_H,
      hW.itoIntegral_zero_ae_eq (ae_of_all P frame_1d_W0_continuous) brownianIntegrable_H,
      ae_abs_itoIntegral_H_le_quarter] with ω hc h0 hb
    simp only [brownianSkorokhodBadSet, Set.mem_ofPred_eq, not_or, not_not, not_exists, not_lt]
    exact ⟨hc.comp (continuous_const.min continuous_id), h0, fun s ↦ hb (min 1 s)⟩
  simpa using ae_iff.mp hbad

private def brownianSkorokhodNullSuperset : Set (CanonicalOmega 1 1) :=
  Classical.choose (exists_measurable_superset_of_null (μ := canonicalMeasure 1 1 diracLevyMeasure)
    brownianSkorokhodBadSet_null)

private lemma brownianSkorokhodNullSuperset_spec :
    brownianSkorokhodBadSet ⊆ brownianSkorokhodNullSuperset ∧
    MeasurableSet brownianSkorokhodNullSuperset ∧
    canonicalMeasure 1 1 diracLevyMeasure brownianSkorokhodNullSuperset = 0 :=
  Classical.choose_spec (exists_measurable_superset_of_null
    (μ := canonicalMeasure 1 1 diracLevyMeasure) brownianSkorokhodBadSet_null)

/-- Null-sanitized stopped Itô integral path `Y_s(ω) = ∫₀^{1 ∧ s} H_r dW_r` satisfying
`Y_0(ω) = 0`, `|Y_s(ω)| ≤ 1/4`, and path continuity everywhere on `CanonicalOmega 1 1`. -/
def brownianSkorokhodY (s : ℝ≥0) (ω : CanonicalOmega 1 1) : ℝ := by
  classical
  exact if ω ∈ brownianSkorokhodNullSuperset then 0 else
    isFilteredPreBrownian_1d.itoIntegral brownianSkorokhodH (min 1 s) ω

private lemma brownianSkorokhodY_of_mem {s : ℝ≥0} {ω : CanonicalOmega 1 1}
    (hω : ω ∈ brownianSkorokhodNullSuperset) : brownianSkorokhodY s ω = 0 := by
  classical
  simp [brownianSkorokhodY, hω]

private lemma brownianSkorokhodY_of_notMem {s : ℝ≥0} {ω : CanonicalOmega 1 1}
    (hω : ω ∉ brownianSkorokhodNullSuperset) :
    brownianSkorokhodY s ω =
      isFilteredPreBrownian_1d.itoIntegral brownianSkorokhodH (min 1 s) ω := by
  classical
  simp [brownianSkorokhodY, hω]

/-- Continuous Skorokhod regulator `A_s(ω) = sup_{0 ≤ u ≤ s} max(0, Y_u(ω))` for
Theorem 4.1(iv). -/
def brownianSkorokhodA (s : ℝ≥0) (ω : CanonicalOmega 1 1) : ℝ :=
  skorokhodRegulator 0 (fun u ↦ -brownianSkorokhodY u.toNNReal ω) (s : ℝ)

/-- Continuous-`A` reflected solution process `X_s(ω) = (1 + Y_s(ω) - A_s(ω)) e₁` inside
`closure (Metric.ball 0 1) ⊂ ℝ¹`. -/
def brownianSkorokhodX (s : ℝ≥0) (ω : CanonicalOmega 1 1) : EuclideanSpace ℝ (Fin 1) :=
  (1 + brownianSkorokhodY s ω - brownianSkorokhodA s ω) • unitVecE1_1d

private lemma brownianSkorokhodY_props (ω : CanonicalOmega 1 1) :
    Continuous (fun s ↦ brownianSkorokhodY s ω) ∧
    brownianSkorokhodY 0 ω = 0 ∧
    ∀ s : ℝ≥0, |brownianSkorokhodY s ω| ≤ 1 / 4 := by
  by_cases hω : ω ∈ brownianSkorokhodNullSuperset
  · refine ⟨continuous_const.congr (fun s ↦ (brownianSkorokhodY_of_mem hω).symm),
      brownianSkorokhodY_of_mem hω, fun s ↦ ?_⟩
    rw [brownianSkorokhodY_of_mem hω]; norm_num
  · have hnot : ω ∉ brownianSkorokhodBadSet := fun hb ↦
      hω (brownianSkorokhodNullSuperset_spec.1 hb)
    simp only [brownianSkorokhodBadSet, Set.mem_ofPred_eq, not_or, not_not, not_exists, not_lt]
      at hnot
    refine ⟨hnot.1.congr (fun s ↦ (brownianSkorokhodY_of_notMem hω).symm), ?_, fun s ↦ ?_⟩
    · rw [brownianSkorokhodY_of_notMem hω, min_zero]; exact hnot.2.1
    · rw [brownianSkorokhodY_of_notMem hω]; exact hnot.2.2 s

private lemma brownianSkorokhodY_ae_eq :
    ∀ᵐ ω ∂(canonicalMeasure 1 1 diracLevyMeasure), ∀ s : ℝ≥0,
      brownianSkorokhodY s ω =
        isFilteredPreBrownian_1d.itoIntegral brownianSkorokhodH (min 1 s) ω := by
  have hnull : ∀ᵐ ω ∂(canonicalMeasure 1 1 diracLevyMeasure),
      ω ∉ brownianSkorokhodNullSuperset :=
    ae_iff.mpr (by simpa using brownianSkorokhodNullSuperset_spec.2.2)
  filter_upwards [hnull] with ω hω s
  exact brownianSkorokhodY_of_notMem hω

private lemma brownianSkorokhodY_adapted :
    StronglyAdapted (canonicalFiltration 1 1 diracLevyMeasure) brownianSkorokhodY := fun s ↦ by
  classical
  let hF := isReflectedMFSDEFrame_canonical (d := 1) (k := 1) (T := 1) one_pos one_pos one_pos
    diracLevyMeasure diracLevyMeasure_isLevyIntensity
  let hW := isFilteredPreBrownian_1d
  let ℱ := canonicalFiltration 1 1 diracLevyMeasure
  have hS0 : MeasurableSet[ℱ s] brownianSkorokhodNullSuperset :=
    hF.measurableSet_of_null s brownianSkorokhodNullSuperset_spec.2.1
      brownianSkorokhodNullSuperset_spec.2.2
  have hm_I : StronglyMeasurable[ℱ s]
      (fun ω ↦ hW.itoIntegral brownianSkorokhodH (min 1 s) ω) :=
    ((hW.isBrownianItoIntegral_itoIntegral
      (ae_of_all _ frame_1d_W0_continuous) brownianIntegrable_H).martingale.stronglyAdapted
      (min 1 s)).mono (ℱ.mono (min_le_right 1 s))
  have heq : brownianSkorokhodY s = fun ω ↦ if ω ∈ brownianSkorokhodNullSuperset then (0 : ℝ)
      else hW.itoIntegral brownianSkorokhodH (min 1 s) ω := by
    ext ω
    by_cases hω : ω ∈ brownianSkorokhodNullSuperset
    · simp [brownianSkorokhodY_of_mem hω, hω]
    · simp [brownianSkorokhodY_of_notMem hω, hω]
  rw [heq]
  exact stronglyMeasurable_const.ite hS0 hm_I

private lemma brownianSkorokhodA_eq_iSup (s : ℝ≥0) (ω : CanonicalOmega 1 1) :
    brownianSkorokhodA s ω = ⨆ q : ℚ, max 0 (brownianSkorokhodY (min s (q : ℝ).toNNReal) ω) := by
  have hy_cont := (brownianSkorokhodY_props ω).1
  let f : ℝ≥0 → ℝ := fun u ↦ brownianSkorokhodY u ω
  have hf_img : ((fun u : ℝ ↦ -f u.toNNReal) '' Set.Icc (0 : ℝ) (s : ℝ)) =
      (fun x ↦ -x) '' (f '' Set.Icc (0 : ℝ≥0) s) := by
    ext z
    constructor
    · rintro ⟨u, hu, rfl⟩
      refine ⟨f u.toNNReal, ⟨u.toNNReal, ⟨bot_le, ?_⟩, rfl⟩, rfl⟩
      exact Real.toNNReal_le_iff_le_coe.mpr hu.2
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      exact ⟨(u : ℝ), ⟨NNReal.coe_nonneg u, NNReal.coe_le_coe.mpr hu.2⟩, by simp⟩
  have hbdd : BddAbove (f '' Set.Icc (0 : ℝ≥0) s) :=
    isCompact_Icc.bddAbove_image hy_cont.continuousOn
  have hne : (f '' Set.Icc (0 : ℝ≥0) s).Nonempty := ⟨f 0, 0, ⟨bot_le, bot_le⟩, rfl⟩
  have hinf : -sInf ((fun u : ℝ ↦ -f u.toNNReal) '' Set.Icc (0 : ℝ) (s : ℝ)) =
      sSup (f '' Set.Icc (0 : ℝ≥0) s) := by
    rw [hf_img]
    have hbdd_neg : BddBelow ((fun x ↦ -x) '' (f '' Set.Icc (0 : ℝ≥0) s)) := by
      rcases hbdd with ⟨C, hC⟩
      exact ⟨-C, by rintro _ ⟨x, hx, rfl⟩; exact neg_le_neg (hC hx)⟩
    refine le_antisymm ?_ ?_
    · rw [neg_le]
      refine le_csInf (hne.image _) ?_
      rintro _ ⟨x, hx, rfl⟩
      exact neg_le_neg (le_csSup hbdd hx)
    · refine csSup_le hne fun x hx ↦ ?_
      exact le_neg_of_le_neg (csInf_le hbdd_neg ⟨x, hx, rfl⟩)
  have hsup_rat : sSup (f '' Set.Icc (0 : ℝ≥0) s) =
      ⨆ q : ℚ, f (min s (q : ℝ).toNNReal) := continuous_min_rat_image_sSup hy_cont s
  have hbdd_rat : BddAbove (Set.range fun q : ℚ ↦ f (min s (q : ℝ).toNNReal)) := by
    rcases hbdd with ⟨C, hC⟩
    exact ⟨C, by
      rintro _ ⟨q, rfl⟩
      exact hC ⟨min s (q : ℝ).toNNReal, ⟨bot_le, min_le_left _ _⟩, rfl⟩⟩
  have hbdd_max : BddAbove (Set.range fun q : ℚ ↦ max 0 (f (min s (q : ℝ).toNNReal))) := by
    rcases hbdd_rat with ⟨C, hC⟩
    exact ⟨max 0 C, by rintro _ ⟨q, rfl⟩; exact max_le_max le_rfl (hC ⟨q, rfl⟩)⟩
  dsimp only [brownianSkorokhodA]
  rw [skorokhodRegulator_apply, add_zero, hinf, hsup_rat]
  refine le_antisymm ?_ ?_
  · refine max_le (le_trans (le_max_left 0 (f (min s ((0 : ℚ) : ℝ).toNNReal)))
      (le_ciSup hbdd_max 0)) (ciSup_le fun q ↦ ?_)
    exact le_trans (le_max_right 0 (f (min s (q : ℝ).toNNReal))) (le_ciSup hbdd_max q)
  · refine ciSup_le fun q ↦ max_le (le_max_left _ _) ?_
    exact (le_ciSup hbdd_rat q).trans (le_max_right _ _)

private lemma brownianSkorokhodA_adapted :
    StronglyAdapted (canonicalFiltration 1 1 diracLevyMeasure) brownianSkorokhodA := fun s ↦ by
  let ℱ := canonicalFiltration 1 1 diracLevyMeasure
  have heq : brownianSkorokhodA s =
      fun ω ↦ ⨆ q : ℚ, max 0 (brownianSkorokhodY (min s (q : ℝ).toNNReal) ω) :=
    funext (brownianSkorokhodA_eq_iSup s)
  rw [heq]
  have hm : Measurable[ℱ s]
      (fun ω ↦ ⨆ q : ℚ, max 0 (brownianSkorokhodY (min s (q : ℝ).toNNReal) ω)) := by
    refine measurable_iSup_rat_nonneg (mα := ℱ s) (fun q ↦ ?_) (fun _ _ ↦ le_max_left _ _)
      (fun ω ↦ ?_)
    · exact (measurable_const.max
        (brownianSkorokhodY_adapted (min s (q : ℝ).toNNReal)).measurable).mono
        (ℱ.mono (min_le_left _ _)) le_rfl
    · refine ⟨1 / 4, ?_⟩
      rintro _ ⟨q, rfl⟩
      exact max_le (by norm_num) (le_trans (le_abs_self _) ((brownianSkorokhodY_props ω).2.2 _))
  exact hm.stronglyMeasurable

private lemma brownianSkorokhodA_continuous (ω : CanonicalOmega 1 1) :
    Continuous (fun s : ℝ≥0 ↦ brownianSkorokhodA s ω) := by
  let g : ℝ≥0 → ℝ := fun u ↦ max 0 (brownianSkorokhodY u ω)
  have hg_cont : Continuous g := continuous_const.max (brownianSkorokhodY_props ω).1
  have hmax_rat : ∀ s : ℝ≥0,
      brownianSkorokhodA s ω = ⨆ q : ℚ, g (min s (q : ℝ).toNNReal) :=
    (brownianSkorokhodA_eq_iSup · ω)
  simp_rw [funext hmax_rat]
  exact continuous_min_rat_sup hg_cont

private lemma brownianSkorokhodA_bounds (s : ℝ≥0) (ω : CanonicalOmega 1 1) :
    0 ≤ brownianSkorokhodA s ω ∧ brownianSkorokhodA s ω ≤ 1 / 4 := by
  refine ⟨skorokhodRegulator_nonneg _ _ _, ?_⟩
  rw [brownianSkorokhodA_eq_iSup]
  exact ciSup_le fun q ↦ max_le (by norm_num)
    (le_trans (le_abs_self _) ((brownianSkorokhodY_props ω).2.2 _))

/-- Verification that the Brownian Skorokhod coefficients satisfy
$(\mathcal{H}.1)$–$(\mathcal{H}.4)$. -/
lemma brownianSkorokhod_coeffs_satisfy :
    SatisfiesCoeffH1 1
      (fun (_ : CanonicalOmega 1 1 × CanonicalOmega 1 1) _ _ _ ↦ (0 : EuclideanSpace ℝ (Fin 1)))
      brownianSkorokhodSigma
      (fun _ _ _ _ (_ : NonZeroEuclidean 1) ↦ (0 : EuclideanSpace ℝ (Fin 1))) ∧
    SatisfiesCoeffH2 1 1
      (fun (_ : CanonicalOmega 1 1 × CanonicalOmega 1 1) _ _ _ ↦ (0 : EuclideanSpace ℝ (Fin 1)))
      brownianSkorokhodSigma ∧
    SatisfiesCoeffH3 1 diracLevyMeasure (fun _ ↦ 0)
      (fun (_ : CanonicalOmega 1 1 × CanonicalOmega 1 1) _ _ _ (_ : NonZeroEuclidean 1) ↦
        (0 : EuclideanSpace ℝ (Fin 1))) ∧
    SatisfiesCoeffH4 1 1
      (fun (_ : CanonicalOmega 1 1 × CanonicalOmega 1 1) _ _ _ ↦ (0 : EuclideanSpace ℝ (Fin 1)))
      brownianSkorokhodSigma
      (fun _ _ _ _ (_ : NonZeroEuclidean 1) ↦ (0 : EuclideanSpace ℝ (Fin 1))) := by
  have hσ_meas : Measurable (fun p : (CanonicalOmega 1 1 × CanonicalOmega 1 1) × ℝ ×
      EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
      brownianSkorokhodSigma p.1 p.2.1 p.2.2.1 p.2.2.2) := by
    have hm_H : Measurable (fun p : (CanonicalOmega 1 1 × CanonicalOmega 1 1) × ℝ ×
        EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
        brownianSkorokhodH p.2.1.toNNReal p.1.2) := by
      have hm_pair : Measurable (fun p : (CanonicalOmega 1 1 × CanonicalOmega 1 1) × ℝ ×
          EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
          (p.2.1.toNNReal, p.1.2)) :=
        (continuous_real_toNNReal.measurable.comp (measurable_fst.comp measurable_snd)).prodMk
          (measurable_snd.comp measurable_fst)
      exact (continuous_const.max (continuous_const.min (continuous_const.sub
        (continuous_const.mul continuous_id)))).measurable.comp
        (measurable_brownianSkorokhodM_joint.comp hm_pair)
    exact measurable_pi_iff.mpr fun _ ↦ measurable_pi_iff.mpr fun _ ↦ hm_H
  have hH1 : SatisfiesCoeffH1 1
      (fun (_ : CanonicalOmega 1 1 × CanonicalOmega 1 1) _ _ _ ↦ (0 : EuclideanSpace ℝ (Fin 1)))
      brownianSkorokhodSigma
      (fun _ _ _ _ (_ : NonZeroEuclidean 1) ↦ (0 : EuclideanSpace ℝ (Fin 1))) := by
    refine satisfiesCoeffH1_iff.mpr ⟨measurable_const, hσ_meas, measurable_const, ?_⟩
    intro ωp _ _ _
    refine ⟨continuousOn_const, ?_, continuousOn_const⟩
    have hc : Continuous (fun t : ℝ ↦ brownianSkorokhodSigma ωp t 0 0) :=
      continuous_pi fun _ ↦ continuous_pi fun _ ↦
        (brownianSkorokhodH_continuous ωp.2).comp continuous_real_toNNReal
    simpa [brownianSkorokhodSigma] using hc.continuousOn
  have hH2 : SatisfiesCoeffH2 1 1
      (fun (_ : CanonicalOmega 1 1 × CanonicalOmega 1 1) _ _ _ ↦ (0 : EuclideanSpace ℝ (Fin 1)))
      brownianSkorokhodSigma := by
    refine satisfiesCoeffH2_iff.mpr ⟨one_pos, fun _ _ _ x₁ x₁' x₂ x₂' ↦ ?_⟩
    simp only [brownianSkorokhodSigma, sub_self, norm_zero, add_zero, one_mul]
    linarith [norm_nonneg (x₁' - x₂'), norm_nonneg (x₁ - x₂)]
  have hH3 : SatisfiesCoeffH3 1 diracLevyMeasure (fun _ ↦ 0)
      (fun (_ : CanonicalOmega 1 1 × CanonicalOmega 1 1) _ _ _ (_ : NonZeroEuclidean 1) ↦
        (0 : EuclideanSpace ℝ (Fin 1))) :=
    satisfiesCoeffH3_iff.mpr ⟨fun _ ↦ le_rfl, by simp, fun _ _ _ _ _ _ _ _ ↦ by simp⟩
  have hH4 : SatisfiesCoeffH4 1 1
      (fun (_ : CanonicalOmega 1 1 × CanonicalOmega 1 1) _ _ _ ↦ (0 : EuclideanSpace ℝ (Fin 1)))
      brownianSkorokhodSigma
      (fun _ _ _ _ (_ : NonZeroEuclidean 1) ↦ (0 : EuclideanSpace ℝ (Fin 1))) := by
    refine satisfiesCoeffH4_iff.mpr
      ⟨one_pos, fun ωp t _ x x' _ ↦ ⟨?_, by rw [norm_zero]; positivity⟩⟩
    have hσ_norm : ‖brownianSkorokhodSigma ωp t x' x‖ ≤ 1 := by
      rw [Matrix.frobenius_norm_def]
      simp only [brownianSkorokhodSigma, Matrix.of_apply, Fin.sum_univ_one, Real.norm_eq_abs,
        Real.rpow_two, show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num]
      have hb := brownianSkorokhodH_bounds t.toNNReal ωp.2
      have hab : |brownianSkorokhodH t.toNNReal ωp.2| ≤ 1 := by
        rw [abs_of_nonneg hb.1]; exact hb.2
      exact Real.rpow_le_one (sq_nonneg _)
        (by simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hab 2) (by norm_num)
    simp only [norm_zero, zero_add, one_mul]
    linarith [norm_nonneg x, norm_nonneg x']
  exact ⟨hH1, hH2, hH3, hH4⟩

/-- Verification that `(brownianSkorokhodX, brownianSkorokhodA)` is a continuous-`A` reflected
solution on the convex 1D ball `Metric.ball 0 1 ⊂ ℝ¹` with `ζ = e₁`, `μ = 0`, `γ = 0`, and
`σ = brownianSkorokhodSigma`. -/
theorem brownianSkorokhod_isContSolution :
    IsContReflectedMFSDEJumpSolution
      (isReflectedMFSDEFrame_canonical (d := 1) (k := 1) (T := 1) one_pos one_pos one_pos
        diracLevyMeasure diracLevyMeasure_isLevyIntensity)
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1) (ballDefiningFn 1 1)
      (fun _ _ _ _ ↦ 0) brownianSkorokhodSigma (fun _ _ _ _ _ ↦ 0)
      0 (fun _ ↦ unitVecE1_1d) brownianSkorokhodX brownianSkorokhodA := by
  let hF := isReflectedMFSDEFrame_canonical (d := 1) (k := 1) (T := 1) one_pos one_pos one_pos
    diracLevyMeasure diracLevyMeasure_isLevyIntensity
  let P := canonicalMeasure 1 1 diracLevyMeasure
  let ℱ := canonicalFiltration 1 1 diracLevyMeasure
  let G := Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1
  let φ := ballDefiningFn 1 1
  let hW := isFilteredPreBrownian_1d
  have hcW : ∀ᵐ ω ∂P, Continuous (fun t ↦ canonicalBrownian 1 1 0 t ω) :=
    ae_of_all P frame_1d_W0_continuous
  have hadapt_X : StronglyAdapted ℱ brownianSkorokhodX := fun s ↦
    ((stronglyMeasurable_const.add (brownianSkorokhodY_adapted s)).sub
      (brownianSkorokhodA_adapted s)).smul stronglyMeasurable_const
  have hcad_X : ∀ᵐ ω ∂P, IsCadlag (fun s ↦ brownianSkorokhodX s ω) := ae_of_all P fun ω ↦
    (((continuous_const.add (brownianSkorokhodY_props ω).1).sub
      (brownianSkorokhodA_continuous ω)).smul continuous_const).isCadlag
  have hcoef_bounds : ∀ s ω,
      1 / 2 ≤ 1 + brownianSkorokhodY s ω - brownianSkorokhodA s ω ∧
      1 + brownianSkorokhodY s ω - brownianSkorokhodA s ω ≤ 1 := fun s ω ↦ by
    have hy := abs_le.mp ((brownianSkorokhodY_props ω).2.2 s)
    have hA := brownianSkorokhodA_bounds s ω
    have hy0 : -brownianSkorokhodY (0 : ℝ).toNNReal ω = 0 := by
      simpa using neg_eq_zero.mpr (brownianSkorokhodY_props ω).2.1
    have hy_cad : IsCadlag (fun r : ℝ≥0 ↦ -brownianSkorokhodY (r : ℝ).toNNReal ω) :=
      (((brownianSkorokhodY_props ω).1.comp
        (continuous_real_toNNReal.comp NNReal.continuous_coe)).neg).isCadlag
    have hZ_nn := skorokhodReflect_nonneg (0 : ℝ)
      (y := fun u : ℝ ↦ -brownianSkorokhodY u.toNNReal ω) hy_cad (NNReal.coe_nonneg s)
    rw [skorokhodReflect_apply, Real.toNNReal_coe] at hZ_nn
    change 0 ≤ 0 + -brownianSkorokhodY s ω + brownianSkorokhodA s ω at hZ_nn
    constructor <;> linarith
  have hnorm_X : ∀ s ω, ‖brownianSkorokhodX s ω‖ =
      1 + brownianSkorokhodY s ω - brownianSkorokhodA s ω := fun s ω ↦ by
    dsimp only [brownianSkorokhodX]
    rw [norm_smul, Real.norm_of_nonneg (by linarith [(hcoef_bounds s ω).1]), norm_unitVecE1_1d,
      mul_one]
  have hX_G : ∀ᵐ ω ∂P, ∀ s ∈ Set.Icc (0 : ℝ≥0) 1, brownianSkorokhodX s ω ∈ closure G :=
    ae_of_all P fun ω s _ ↦ by
      rw [closure_ball 0 one_ne_zero, mem_closedBall_zero_iff, hnorm_X]
      exact (hcoef_bounds s ω).2
  have hX_bnd : ∀ ω, ∀ s ∈ Set.Icc (0 : ℝ≥0) 1, ‖brownianSkorokhodX s ω‖ ≤ 1 := fun ω s _ ↦ by
    rw [hnorm_X]; exact (hcoef_bounds s ω).2
  have hX_L4 : MemLp
      (fun ω ↦ sSup ((fun s ↦ ‖brownianSkorokhodX s ω‖) '' Set.Icc (0 : ℝ≥0) 1)) 4 P := by
    have hmeas : Measurable
        (fun ω ↦ sSup ((fun s ↦ ‖brownianSkorokhodX s ω‖) '' Set.Icc (0 : ℝ≥0) 1)) := by
      have heq : (fun ω ↦ sSup ((fun s ↦ ‖brownianSkorokhodX s ω‖) '' Set.Icc (0 : ℝ≥0) 1)) =
          fun ω ↦ ⨆ q : ℚ, ‖brownianSkorokhodX (min 1 (q : ℝ).toNNReal) ω‖ := by
        ext ω
        exact continuous_min_rat_image_sSup
          (((continuous_const.add (brownianSkorokhodY_props ω).1).sub
            (brownianSkorokhodA_continuous ω)).smul continuous_const).norm 1
      rw [heq]
      refine measurable_iSup_rat_nonneg (fun q ↦ ?_) (fun _ _ ↦ norm_nonneg _) (fun ω ↦
        ⟨1, by rintro _ ⟨q, rfl⟩; exact hX_bnd ω _ ⟨bot_le, min_le_left _ _⟩⟩)
      exact ((hadapt_X (min 1 (q : ℝ).toNNReal)).mono (ℱ.le _)).measurable.norm
    refine MemLp.of_bound hmeas.aestronglyMeasurable 1 (ae_of_all P fun ω ↦ ?_)
    have hne : ((fun s ↦ ‖brownianSkorokhodX s ω‖) '' Set.Icc (0 : ℝ≥0) 1).Nonempty :=
      ⟨‖brownianSkorokhodX 0 ω‖, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩
    have hbdd : BddAbove ((fun s ↦ ‖brownianSkorokhodX s ω‖) '' Set.Icc (0 : ℝ≥0) 1) :=
      ⟨1, by rintro _ ⟨s, hs, rfl⟩; exact hX_bnd ω s hs⟩
    have hsup_le1 : sSup ((fun s ↦ ‖brownianSkorokhodX s ω‖) '' Set.Icc (0 : ℝ≥0) 1) ≤ 1 :=
      csSup_le hne (by rintro _ ⟨s, hs, rfl⟩; exact hX_bnd ω s hs)
    have hsup_nn : 0 ≤ sSup ((fun s ↦ ‖brownianSkorokhodX s ω‖) '' Set.Icc (0 : ℝ≥0) 1) :=
      le_trans (norm_nonneg _) (le_csSup hbdd ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩)
    rw [Real.norm_of_nonneg hsup_nn]
    exact hsup_le1
  have hA_prop : ∀ ω, brownianSkorokhodA 0 ω = 0 ∧
      MonotoneOn (fun s ↦ brownianSkorokhodA s ω) (Set.Icc 0 1) ∧
      IsCadlag (fun s ↦ brownianSkorokhodA s ω) := fun ω ↦ by
    have hy0 : -brownianSkorokhodY (0 : ℝ).toNNReal ω = 0 := by
      simpa using neg_eq_zero.mpr (brownianSkorokhodY_props ω).2.1
    have hy_cad : IsCadlag (fun r : ℝ≥0 ↦ -brownianSkorokhodY (r : ℝ).toNNReal ω) :=
      (((brownianSkorokhodY_props ω).1.comp
        (continuous_real_toNNReal.comp NNReal.continuous_coe)).neg).isCadlag
    refine ⟨skorokhodRegulator_zero le_rfl hy0, fun s₁ hs₁ s₂ hs₂ hle ↦ ?_,
      (brownianSkorokhodA_continuous ω).isCadlag⟩
    exact monotoneOn_skorokhodRegulator 0 hy_cad (NNReal.coe_nonneg s₁) (NNReal.coe_nonneg s₂)
      (NNReal.coe_le_coe.mpr hle)
  have hSkor_refl : ∀ ω, ∀ s ∈ Set.Icc (0 : ℝ≥0) 1,
      let μA := (stieltjesOfSegment (fun u ↦ brownianSkorokhodA u ω) 0 1).measure
      μA {r ∈ Set.Ioc (0 : ℝ) (s : ℝ) | brownianSkorokhodX r.toNNReal ω ≠ unitVecE1_1d} = 0 ∧
      IntegrableOn (fun r : ℝ ↦ (frontier G).indicator (fun _ ↦ (1 : ℝ))
        (brownianSkorokhodX r.toNNReal ω)) (Set.Ioc 0 (s : ℝ)) μA ∧
      IntegrableOn (fun r : ℝ ↦ gradient φ (brownianSkorokhodX r.toNNReal ω))
        (Set.Ioc 0 (s : ℝ)) μA ∧
      brownianSkorokhodA s ω = ∫ r in Set.Ioc 0 (s : ℝ),
        (frontier G).indicator (fun _ ↦ (1 : ℝ)) (brownianSkorokhodX r.toNNReal ω) ∂μA ∧
      (-brownianSkorokhodA s ω) • unitVecE1_1d = ∫ r in Set.Ioc 0 (s : ℝ),
        gradient φ (brownianSkorokhodX r.toNNReal ω) ∂μA := fun ω s hs ↦ by
    let μA := (stieltjesOfSegment (fun u ↦ brownianSkorokhodA u ω) 0 1).measure
    have hA0 : brownianSkorokhodA 0 ω = 0 := (hA_prop ω).1
    have hA_mono : MonotoneOn (fun u ↦ brownianSkorokhodA u ω) (Set.Icc 0 1) := (hA_prop ω).2.1
    have hA_rc : ∀ u ∈ Set.Ico (0 : ℝ≥0) 1,
        ContinuousWithinAt (fun r ↦ brownianSkorokhodA r ω) (Set.Ici u) u := fun u _ ↦
      (brownianSkorokhodA_continuous ω).continuousWithinAt
    have hy0 : -brownianSkorokhodY (0 : ℝ).toNNReal ω = 0 := by
      simpa using neg_eq_zero.mpr (brownianSkorokhodY_props ω).2.1
    have hy_cad : IsCadlag (fun r : ℝ≥0 ↦ -brownianSkorokhodY (r : ℝ).toNNReal ω) :=
      (((brownianSkorokhodY_props ω).1.comp
        (continuous_real_toNNReal.comp NNReal.continuous_coe)).neg).isCadlag
    rcases isSkorokhodSolution_skorokhodReflect (le_rfl : (0 : ℝ) ≤ 0) hy0
        (y := fun u : ℝ ↦ -brownianSkorokhodY u.toNNReal ω) hy_cad with
      ⟨hZ_nn, _, _, _, _, hF_ex⟩
    obtain ⟨F, hFI, hF_null⟩ := hF_ex (s : ℝ) (NNReal.coe_nonneg s)
    have hμA_Ioc : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ 1 →
        μA (Set.Ioc a b) = ENNReal.ofReal (F b - F a) := fun {a b} ha hab hb1 ↦ by
      have ha' : Real.toNNReal a ∈ Set.Icc (0 : ℝ≥0) 1 :=
        ⟨bot_le, (Real.toNNReal_le_toNNReal hab).trans (Real.toNNReal_le_iff_le_coe.mpr hb1)⟩
      have hb' : Real.toNNReal b ∈ Set.Icc (0 : ℝ≥0) 1 :=
        ⟨bot_le, Real.toNNReal_le_iff_le_coe.mpr hb1⟩
      have hFb : brownianSkorokhodA (Real.toNNReal b) ω = F b := by
        rw [hFI b (ha.trans hab)]
        unfold brownianSkorokhodA
        rw [Real.coe_toNNReal b (ha.trans hab)]
      have hFa : brownianSkorokhodA (Real.toNNReal a) ω = F a := by
        rw [hFI a ha]
        unfold brownianSkorokhodA
        rw [Real.coe_toNNReal a ha]
      rw [StieltjesFunction.measure_Ioc]
      conv_lhs =>
        rw [← Real.coe_toNNReal b (ha.trans hab), ← Real.coe_toNNReal a ha,
          stieltjesOfSegment_apply zero_le_one hA0 hA_mono hA_rc bot_le hb'.2,
          stieltjesOfSegment_apply zero_le_one hA0 hA_mono hA_rc bot_le ha'.2, hFb, hFa]
    have hμ_val : μA (Set.Ioc (0 : ℝ) (s : ℝ)) = ENNReal.ofReal (brownianSkorokhodA s ω) :=
      stieltjesOfSegment_measure_Ioc zero_le_one hA0 hA_mono hA_rc hs.1 hs.2
    have hμ_rest_eq : μA.restrict (Set.Ioc 0 (s : ℝ)) = F.measure.restrict (Set.Ioc 0 (s : ℝ)) := by
      have hfin1 : μA (Set.Ioc 0 (s : ℝ)) < ⊤ := hμ_val ▸ ENNReal.ofReal_lt_top
      have : IsFiniteMeasure (μA.restrict (Set.Ioc 0 (s : ℝ))) := ⟨by simpa using hfin1⟩
      refine Measure.ext_of_Ioc_finite _ _ ?_ fun a b hab ↦ ?_
      · simp only [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
        rw [hμA_Ioc le_rfl (NNReal.coe_nonneg s) hs.2, ← StieltjesFunction.measure_Ioc]
      · simp only [Measure.restrict_apply measurableSet_Ioc, Set.Ioc_inter_Ioc]
        by_cases hlt : max a 0 < min b (s : ℝ)
        · rw [hμA_Ioc (le_max_right _ _) hlt.le ((min_le_right _ _).trans hs.2),
            StieltjesFunction.measure_Ioc]
        · rw [Set.Ioc_eq_empty hlt, measure_empty, measure_empty]
    have hS_null : μA {r ∈ Set.Ioc (0 : ℝ) (s : ℝ) |
        brownianSkorokhodX r.toNNReal ω ≠ unitVecE1_1d} = 0 := by
      let S_ref : Set ℝ :=
        {r | 0 < -brownianSkorokhodY r.toNNReal ω + brownianSkorokhodA r.toNNReal ω}
      have hS_meas : MeasurableSet S_ref :=
        measurableSet_lt measurable_const (((((brownianSkorokhodY_props ω).1.comp
          continuous_real_toNNReal).neg).add
          ((brownianSkorokhodA_continuous ω).comp continuous_real_toNNReal)).measurable)
      have hsub : {r ∈ Set.Ioc (0 : ℝ) (s : ℝ) | brownianSkorokhodX r.toNNReal ω ≠ unitVecE1_1d} ⊆
          Set.Ioc 0 (s : ℝ) ∩ S_ref := by
        intro r ⟨hr_mem, hne⟩
        refine ⟨hr_mem, ?_⟩
        change 0 < -brownianSkorokhodY r.toNNReal ω + brownianSkorokhodA r.toNNReal ω
        refine lt_of_le_of_ne ?_ fun h0 ↦ hne ?_
        · have hZ := hZ_nn r hr_mem.1.le
          rw [skorokhodReflect_apply] at hZ
          have hAr : skorokhodRegulator 0 (fun u ↦ -brownianSkorokhodY u.toNNReal ω) r =
              brownianSkorokhodA r.toNNReal ω := by
            unfold brownianSkorokhodA; rw [Real.coe_toNNReal r hr_mem.1.le]
          linarith
        · have hY_eq : 1 + brownianSkorokhodY r.toNNReal ω - brownianSkorokhodA r.toNNReal ω = 1 :=
            by linarith
          simp [brownianSkorokhodX, hY_eq]
      have hset_eq : Set.Ioc 0 (s : ℝ) ∩ S_ref = {u | u ∈ Set.Ioc 0 (s : ℝ) ∧
          0 < skorokhodReflect 0 (fun u ↦ -brownianSkorokhodY u.toNNReal ω) u} := by
        ext r; refine and_congr_right fun hr ↦ ?_
        change 0 < -brownianSkorokhodY r.toNNReal ω + brownianSkorokhodA r.toNNReal ω ↔ _
        rw [skorokhodReflect_apply, zero_add]
        have hAr : skorokhodRegulator 0 (fun u ↦ -brownianSkorokhodY u.toNNReal ω) r =
            brownianSkorokhodA r.toNNReal ω := by
          unfold brownianSkorokhodA; rw [Real.coe_toNNReal r hr.1.le]
        rw [hAr]
      have hnull_int : μA (Set.Ioc 0 (s : ℝ) ∩ S_ref) = 0 := by
        rw [Set.inter_comm, ← Measure.restrict_apply hS_meas, hμ_rest_eq,
          Measure.restrict_apply hS_meas, Set.inter_comm, hset_eq]
        exact hF_null
      exact measure_mono_null hsub hnull_int
    have hae_X : ∀ᵐ r ∂(μA.restrict (Set.Ioc 0 (s : ℝ))),
        brownianSkorokhodX r.toNNReal ω = unitVecE1_1d := by
      have hm_set : MeasurableSet {r : ℝ | brownianSkorokhodX r.toNNReal ω ≠ unitVecE1_1d} :=
        (measurableSet_singleton unitVecE1_1d).compl.preimage
          ((((continuous_const.add ((brownianSkorokhodY_props ω).1.comp
            continuous_real_toNNReal)).sub
            ((brownianSkorokhodA_continuous ω).comp continuous_real_toNNReal)).smul
            continuous_const).measurable)
      rw [ae_iff, Measure.restrict_apply hm_set, Set.inter_comm]
      exact hS_null
    have hfin_μ : μA (Set.Ioc (0 : ℝ) (s : ℝ)) ≠ ⊤ := hμ_val ▸ ENNReal.ofReal_ne_top
    have hae_ind : (fun r : ℝ ↦ (frontier G).indicator (fun _ ↦ (1 : ℝ))
        (brownianSkorokhodX r.toNNReal ω)) =ᵐ[μA.restrict (Set.Ioc 0 (s : ℝ))] fun _ ↦ 1 :=
      hae_X.mono fun r hr ↦ by
        dsimp only; rw [hr]; exact Set.indicator_of_mem unitVecE1_1d_mem_frontier _
    have hae_grad : (fun r : ℝ ↦ gradient φ (brownianSkorokhodX r.toNNReal ω)) =ᵐ[μA.restrict
        (Set.Ioc 0 (s : ℝ))] fun _ ↦ -unitVecE1_1d := hae_X.mono fun r hr ↦ by
      dsimp only [φ]
      rw [hr, gradient_ballDefiningFn_of_norm_eq one_ne_zero norm_unitVecE1_1d]
      simp
    have hval_1 : ∫ r in Set.Ioc (0 : ℝ) (s : ℝ), (1 : ℝ) ∂μA = brownianSkorokhodA s ω := by
      rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real, hμ_val,
        ENNReal.toReal_ofReal (brownianSkorokhodA_bounds s ω).1]
    have hval_grad : ∫ r in Set.Ioc (0 : ℝ) (s : ℝ), (-unitVecE1_1d) ∂μA =
        (-brownianSkorokhodA s ω) • unitVecE1_1d := by
      rw [setIntegral_const, Measure.real, hμ_val,
        ENNReal.toReal_ofReal (brownianSkorokhodA_bounds s ω).1, smul_neg, neg_smul]
    refine ⟨hS_null, (integrableOn_const hfin_μ).congr_fun_ae hae_ind.symm,
      (integrableOn_const hfin_μ).congr_fun_ae hae_grad.symm,
      (integral_congr_ae hae_ind).trans hval_1 |>.symm,
      (integral_congr_ae hae_grad).trans hval_grad |>.symm⟩
  let I_W : ℝ≥0 → CanonicalOmega 1 1 → EuclideanSpace ℝ (Fin 1) :=
    fun s ω ↦ brownianSkorokhodY s ω • unitVecE1_1d
  have hIW_spec : ∀ i j : Fin 1,
      BrownianIntegrable ℱ P (fun r ω ↦
        if (0 : ℝ≥0) < r ∧ r ≤ 1 then (partialExpectation P (fun ω' ω₀ ↦
          brownianSkorokhodSigma (ω', ω₀) (r : ℝ) (brownianSkorokhodX r ω')
            (brownianSkorokhodX r ω₀)) ω) i j else 0) ∧
      ∀ᵐ ω ∂P, ∀ s : ℝ≥0, (I_W s ω).ofLp i = ∑ l : Fin 1,
        ((isReflectedMFSDEFrame_iff.mp hF).2.2.2.2.2.2.2.2.1.coord_isFilteredPreBrownianReal
          l).itoIntegral (fun r ω' ↦ if (0 : ℝ≥0) < r ∧ r ≤ 1 then
            (partialExpectation P (fun ω'' ω₀ ↦
              brownianSkorokhodSigma (ω'', ω₀) (r : ℝ) (brownianSkorokhodX r ω'')
                (brownianSkorokhodX r ω₀)) ω') i l else 0) s ω := by
    intro i j
    fin_cases i; fin_cases j
    have hσbar : ∀ (r : ℝ≥0) (ω : CanonicalOmega 1 1),
        (partialExpectation P (fun ω' ω₀ ↦
          brownianSkorokhodSigma (ω', ω₀) (r : ℝ) (brownianSkorokhodX r ω')
            (brownianSkorokhodX r ω₀)) ω) 0 0 = brownianSkorokhodH r ω := fun r ω ↦ by
      have hpe : partialExpectation P (fun ω' ω₀ ↦
          brownianSkorokhodSigma (ω', ω₀) (r : ℝ) (brownianSkorokhodX r ω')
            (brownianSkorokhodX r ω₀)) ω =
          Matrix.of fun _ _ ↦ brownianSkorokhodH r ω := by
        change partialExpectation P
          (fun _ ω₀ ↦ Matrix.of fun (_ _ : Fin 1) ↦ brownianSkorokhodH (r : ℝ).toNNReal ω₀) ω = _
        rw [partialExpectation_const_left, Real.toNNReal_coe]
      rw [hpe, Matrix.of_apply]
    simp only [Fin.zero_eta, Fin.isValue] at hσbar ⊢
    simp_rw [hσbar]
    let H1 : ℝ≥0 → CanonicalOmega 1 1 → ℝ := fun r ω ↦
      if r ≤ 1 then brownianSkorokhodH r ω else 0
    let H0 : ℝ≥0 → CanonicalOmega 1 1 → ℝ := fun r ω ↦
      if r ≤ 0 then brownianSkorokhodH r ω else 0
    have hsplit_H : (fun r ω ↦ if (0 : ℝ≥0) < r ∧ r ≤ 1 then brownianSkorokhodH r ω else 0) =
        H1 - H0 := by
      ext r ω
      rcases eq_or_lt_of_le (bot_le : (0 : ℝ≥0) ≤ r) with rfl | hr0
      · simp [H1, H0]
      · have hr0' : (0 : ℝ≥0) < r := hr0
        by_cases hr1 : r ≤ 1
        · simp [H1, H0, hr0', hr0'.ne', hr1]
        · simp [H1, H0, hr0'.ne', hr1]
    have hH1 : BrownianIntegrable ℱ P H1 := brownianIntegrable_H.ite_le_const 1
    have hH0 : BrownianIntegrable ℱ P H0 := brownianIntegrable_H.ite_le_const 0
    have hHIoc : BrownianIntegrable ℱ P
        (fun r ω ↦ if (0 : ℝ≥0) < r ∧ r ≤ 1 then brownianSkorokhodH r ω else 0) :=
      hsplit_H ▸ hH1.sub hH0
    have hI_H1 : hW.itoIntegral H1 ≡ᵐ[P]
        fun s ω ↦ hW.itoIntegral brownianSkorokhodH (min s 1) ω :=
      hW.itoIntegral_indicator_Iic_indist hcW brownianIntegrable_H 1
    have hI_H0 : hW.itoIntegral H0 ≡ᵐ[P] fun _ _ ↦ 0 := by
      rw [show P = canonicalMeasure 1 1 diracLevyMeasure from rfl,
        indist_iff_forall_ae_eq (hW.ae_continuous_itoIntegral hcW hH0)
          (ae_of_all P fun _ ↦ continuous_const)]
      intro t
      filter_upwards [hW.itoIntegral_eq_zero_on_event_ae hcW hH0 t] with ω hω
      exact hω fun s hs ↦ by simp [H0, hs.1.ne']
    have hI_diff := (hW.itoIntegral_sub_indist hcW hH1 hH0).trans (by
      filter_upwards [hI_H1, hI_H0] with ω h1 h0 s
      simp only [Pi.sub_apply] at h1 ⊢
      rw [h1 s, h0 s, sub_zero, min_comm])
    refine ⟨hHIoc, ?_⟩
    filter_upwards [brownianSkorokhodY_ae_eq, hI_diff] with ω hY hI s
    simp only [Fin.sum_univ_one, Fin.isValue]
    change (I_W s ω).ofLp 0 = hW.itoIntegral (fun r ω' ↦ if (0 : ℝ≥0) < r ∧ r ≤ 1 then
      (partialExpectation P (fun ω'' ω₀ ↦ brownianSkorokhodSigma (ω'', ω₀) (r : ℝ)
        (brownianSkorokhodX r ω'') (brownianSkorokhodX r ω₀)) ω') 0 0 else 0) s ω
    simp_rw [hσbar]
    rw [hsplit_H, hI s]
    simp [I_W, unitVecE1_1d_ofLp_zero, hY s]
  refine (isContReflectedMFSDEJumpSolution_iff hF).mpr
    ⟨?_, ae_of_all P fun ω ↦ (brownianSkorokhodA_continuous ω).continuousOn⟩
  refine (isCadlagReflectedMFSDEJumpSolution_iff hF).mpr
    ⟨zero_le_one, stronglyMeasurable_const, memLp_const _,
      ae_of_all P fun _ ↦ unitVecE1_1d_mem_closure,
      hadapt_X, fun s ↦ (brownianSkorokhodA_adapted s), hcad_X, hX_G, hX_L4,
      ae_of_all P hA_prop,
      ae_of_all P fun ω s hs ↦ (hSkor_refl ω s hs).2.2.2.1,
      I_W, 0, hIW_spec, by simpa [partialExpectation_const_left] using
        isCompensated_zero_vector_of_frame hF, ?_⟩
  refine ae_of_all P fun ω s hs ↦ ?_
  rcases hSkor_refl ω s hs with ⟨_, _, hint_grad, _, hgrad_val⟩
  simp only [partialExpectation_const_left]
  refine ⟨integrableOn_zero, hint_grad, ?_⟩
  dsimp only [φ] at hgrad_val
  simp only [Pi.zero_apply, integral_zero, add_zero, sub_zero, NNReal.coe_zero]
  rw [← hgrad_val, show I_W 0 ω = 0 by simp [I_W, (brownianSkorokhodY_props ω).2.1], sub_zero]
  dsimp only [brownianSkorokhodX, I_W]; module

/-- Exact lower bound `𝔼[A_θ²] ≥ θ/4` for small `θ > 0`, refuting Theorem 4.1(iv)
(`\label{prop estim X}`) even with continuous `A` on convex `Metric.ball 0 1 ⊂ ℝ¹`. -/
theorem brownianSkorokhod_not_theta_sq (C : ℝ) (_ : 0 < C) :
    ¬ (∀ θ : ℝ≥0, θ ≤ 1 - 0 →
      (canonicalMeasure 1 1 diracLevyMeasure)[fun ω ↦
        (brownianSkorokhodA (0 + θ) ω) ^ 2 |
        canonicalFiltration 1 1 diracLevyMeasure 0] ≤ᵐ[canonicalMeasure 1 1 diracLevyMeasure]
      fun _ ↦ C * (θ : ℝ) ^ 2) := by
  intro hbound
  let hF := isReflectedMFSDEFrame_canonical (d := 1) (k := 1) (T := 1) one_pos one_pos one_pos
    diracLevyMeasure diracLevyMeasure_isLevyIntensity
  let P := canonicalMeasure 1 1 diracLevyMeasure
  let ℱ := canonicalFiltration 1 1 diracLevyMeasure
  let hW := isFilteredPreBrownian_1d
  let W₀ := canonicalBrownian 1 1 0
  have hcW : ∀ᵐ ω ∂P, Continuous (fun t ↦ W₀ t ω) := ae_of_all P frame_1d_W0_continuous
  let C₁ : ℝ := max C 1
  have hC1_pos : 0 < C₁ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let θ_real : ℝ := min (1 / 16384 : ℝ) (1 / (8 * C₁))
  have hθ_pos : 0 < θ_real := lt_min (by norm_num) (by positivity)
  let θ : ℝ≥0 := ⟨θ_real, hθ_pos.le⟩
  have hθ_le1 : θ ≤ 1 := NNReal.coe_le_coe.mp ((min_le_left _ _).trans (by norm_num))
  have hθ_le_sub : θ ≤ 1 - 0 := by simpa using hθ_le1
  have hbound_θ := hbound θ hθ_le_sub
  have hA_int : Integrable (fun ω ↦ (brownianSkorokhodA (0 + θ) ω) ^ 2) P := by
    have hm := (brownianSkorokhodA_adapted (0 + θ)).mono (ℱ.le _)
    exact Integrable.of_bound (hm.pow 2).aestronglyMeasurable 1 (ae_of_all P fun ω ↦ by
      have hb := brownianSkorokhodA_bounds (0 + θ) ω
      rw [Real.norm_of_nonneg (sq_nonneg _)]; nlinarith)
  have hint_le : ∫ ω, (brownianSkorokhodA θ ω) ^ 2 ∂P ≤ C * (θ : ℝ) ^ 2 := by
    have h1 := integral_condExp (ℱ.le 0) (f := fun ω ↦ (brownianSkorokhodA (0 + θ) ω) ^ 2) (μ := P)
    have h2 : ∫ ω, P[fun ω ↦ (brownianSkorokhodA (0 + θ) ω) ^ 2 | ℱ 0] ω ∂P ≤
        ∫ _ : CanonicalOmega 1 1, C * (θ : ℝ) ^ 2 ∂P :=
      integral_mono_ae integrable_condExp (integrable_const _) hbound_θ
    rw [h1] at h2
    have hconst : ∫ _ : CanonicalOmega 1 1, C * (θ : ℝ) ^ 2 ∂P = C * (θ : ℝ) ^ 2 := by
      simp [P, integral_const]
    simpa [zero_add] using h2.trans_eq hconst
  let E : Set (CanonicalOmega 1 1) := {ω | brownianSkorokhodM θ ω ≤ 1 / 8}
  have hE_meas : MeasurableSet E := measurableSet_le
    (measurable_brownianSkorokhodM_joint.comp (measurable_const.prodMk measurable_id))
    measurable_const
  have h1 : BrownianIntegrable ℱ P (fun _ _ ↦ (1 : ℝ)) :=
    TauCeti.brownianIntegrable_const_iff.mpr ⟨stronglyMeasurable_const, memLp_const _⟩
  have hae_E_eq : ∀ᵐ ω ∂P, ω ∈ E → brownianSkorokhodY θ ω = W₀ θ ω := by
    have hsub := hW.itoIntegral_sub_indist hcW brownianIntegrable_H h1
    have hone := hW.itoIntegral_one_indist hcW
    have hloc := hW.itoIntegral_eq_zero_on_event_ae hcW (brownianIntegrable_H.sub h1) θ
    filter_upwards [brownianSkorokhodY_ae_eq, hsub.ae_eq_eval θ, hone.ae_eq_eval θ, hloc] with
      ω hY hsub_ω hone_ω hloc_ω hω_E
    have hzero : ∀ r ∈ Set.Ioc 0 θ, brownianSkorokhodH r ω - 1 = 0 := fun r hr ↦ by
      have hm_le : brownianSkorokhodM r ω ≤ 1 / 8 :=
        (brownianSkorokhodM_mono ω hr.2).trans hω_E
      dsimp only [brownianSkorokhodH]
      rw [min_eq_left (by linarith : (1 : ℝ) ≤ 2 - 8 * brownianSkorokhodM r ω),
        max_eq_right zero_le_one, sub_self]
    have h0 := hloc_ω hzero
    have hsub' : hW.itoIntegral (brownianSkorokhodH - fun _ _ ↦ (1 : ℝ)) θ ω =
        hW.itoIntegral brownianSkorokhodH θ ω - hW.itoIntegral 1 θ ω := hsub_ω
    have hone' : hW.itoIntegral 1 θ ω = W₀ θ ω := hone_ω
    rw [hY θ, min_eq_right hθ_le1]
    change hW.itoIntegral brownianSkorokhodH θ ω = W₀ θ ω
    linarith
  have hae_A_ge : ∀ᵐ ω ∂P,
      E.indicator (fun ω ↦ (max 0 (W₀ θ ω)) ^ 2) ω ≤ (brownianSkorokhodA θ ω) ^ 2 := by
    filter_upwards [hae_E_eq] with ω hω
    by_cases hωE : ω ∈ E
    · rw [Set.indicator_of_mem hωE]
      have hAY : max 0 (brownianSkorokhodY θ ω) ≤ brownianSkorokhodA θ ω := by
        rw [brownianSkorokhodA_eq_iSup]
        have hbdd : BddAbove (Set.range fun q : ℚ ↦
            max 0 (brownianSkorokhodY (min θ (q : ℝ).toNNReal) ω)) := ⟨1 / 4, by
          rintro _ ⟨q, rfl⟩
          exact max_le (by norm_num)
            (le_trans (le_abs_self _) ((brownianSkorokhodY_props ω).2.2 _))⟩
        obtain ⟨q, hq⟩ := exists_rat_gt (θ : ℝ)
        have hmin : min θ (q : ℝ).toNNReal = θ := min_eq_left (NNReal.coe_le_coe.mp (by
          rw [Real.coe_toNNReal _ (θ.coe_nonneg.trans hq.le)]; exact hq.le))
        simpa [hmin] using le_ciSup hbdd q
      rw [hω hωE] at hAY
      exact pow_le_pow_left₀ (le_max_left _ _) hAY 2
    · rw [Set.indicator_of_notMem hωE]; exact sq_nonneg _
  have hlaw_Wθ : HasLaw (W₀ θ) (gaussianReal 0 θ) P := hW.hasLaw_eval θ
  have hpos_le : ∀ x : ℝ, ‖(max 0 x) ^ 2‖ ≤ x ^ 2 := fun x ↦ by
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    rcases le_total 0 x with hx | hx
    · rw [max_eq_right hx]
    · rw [max_eq_left hx, zero_pow (by decide)]; exact sq_nonneg x
  have hint_g_pos : Integrable (fun x : ℝ ↦ (max 0 x) ^ 2) (gaussianReal 0 θ) :=
    (TauCeti.integrable_pow_gaussianReal 0 θ 2).mono'
      ((continuous_const.max continuous_id).pow 2).aestronglyMeasurable
      (ae_of_all _ hpos_le)
  have hint_g_neg : Integrable (fun x : ℝ ↦ (max 0 (-x)) ^ 2) (gaussianReal 0 θ) :=
    (TauCeti.integrable_pow_gaussianReal 0 θ 2).mono'
      ((continuous_const.max continuous_neg).pow 2).aestronglyMeasurable
      (ae_of_all _ fun x ↦ by simpa only [neg_sq] using hpos_le (-x))
  have hsym_g : ∫ x : ℝ, (max 0 (-x)) ^ 2 ∂gaussianReal 0 θ =
      ∫ x : ℝ, (max 0 x) ^ 2 ∂gaussianReal 0 θ := by
    have hmap_neg : (gaussianReal 0 θ).map (fun x : ℝ ↦ -x) = gaussianReal 0 θ := by
      simpa using gaussianReal_map_neg (μ := 0) (v := θ)
    conv_rhs => rw [← hmap_neg]
    exact (integral_map (f := fun x : ℝ ↦ (max 0 x) ^ 2) measurable_neg.aemeasurable
      ((continuous_const.max continuous_id).pow 2).aestronglyMeasurable).symm
  have hint_g_val : ∫ x : ℝ, (max 0 x) ^ 2 ∂gaussianReal 0 θ = (θ : ℝ) / 2 := by
    have hsum : (fun x : ℝ ↦ (max 0 x) ^ 2 + (max 0 (-x)) ^ 2) = fun x : ℝ ↦ x ^ 2 := by
      ext x; rcases le_total 0 x with hx | hx
      · rw [max_eq_right hx, max_eq_left (neg_nonpos.mpr hx), zero_pow (by decide), add_zero]
      · rw [max_eq_left hx, max_eq_right (neg_nonneg.mpr hx), zero_pow (by decide), zero_add,
          neg_sq]
    have hadd : (∫ x : ℝ, (max 0 x) ^ 2 ∂gaussianReal 0 θ) +
        (∫ x : ℝ, (max 0 (-x)) ^ 2 ∂gaussianReal 0 θ) = (θ : ℝ) := by
      rw [← integral_add hint_g_pos hint_g_neg, hsum, TauCeti.Probability.integral_sq_gaussianReal]
      ring
    linarith [hsym_g]
  have hint_posW : Integrable (fun ω ↦ (max 0 (W₀ θ ω)) ^ 2) P :=
    (integrable_map_measure ((continuous_const.max continuous_id).pow 2).aestronglyMeasurable
      hlaw_Wθ.aemeasurable).mp (hlaw_Wθ.map_eq ▸ hint_g_pos)
  have hint_posW_val : ∫ ω, (max 0 (W₀ θ ω)) ^ 2 ∂P = (θ : ℝ) / 2 := by
    have heq := integral_map (f := fun x : ℝ ↦ (max 0 x) ^ 2) hlaw_Wθ.aemeasurable
      ((continuous_const.max continuous_id).pow 2).aestronglyMeasurable
    rw [hlaw_Wθ.map_eq, hint_g_val] at heq; exact heq.symm
  have hint_E_le : ∫ ω in E, (max 0 (W₀ θ ω)) ^ 2 ∂P ≤ C * (θ : ℝ) ^ 2 := by
    rw [← integral_indicator hE_meas]
    exact (integral_mono_ae (hint_posW.indicator hE_meas) (zero_add θ ▸ hA_int) hae_A_ge).trans
      hint_le
  have hdoob : ∫ ω, (brownianSkorokhodM θ ω) ^ 2 ∂P ≤ 4 * (θ : ℝ) ∧
      Integrable (fun ω ↦ (brownianSkorokhodM θ ω) ^ 2) P := by
    have hone := hW.itoIntegral_one_indist hcW
    have hae_eq : (fun ω ↦ (brownianSkorokhodM θ ω) ^ 2) =ᵐ[P] fun ω ↦
        (sSup ((fun u ↦ |hW.itoIntegral (fun _ _ ↦ (1 : ℝ)) u ω|) '' Set.Icc 0 θ)) ^ 2 := by
      filter_upwards [hone] with ω hω
      rw [brownianSkorokhodM_eq_sSup]
      have hcongr : (fun u ↦ |W₀ u ω|) = fun u ↦ |hW.itoIntegral (fun _ _ ↦ (1 : ℝ)) u ω| :=
        funext fun u ↦ congrArg abs (hω u).symm
      rw [hcongr]
    have hmem_doob := hW.memLp_sSup_abs_itoIntegral hcW h1 θ
    have hle_doob := hW.integral_sq_sSup_abs_itoIntegral_le hcW h1 θ
    have hrhs_doob : 4 * ∫ _ : ℝ≥0 × CanonicalOmega 1 1, (1 : ℝ) ^ 2 ∂((timeMeasure θ).prod P) =
        4 * (θ : ℝ) := by
      simp only [one_pow, integral_const, smul_eq_mul, mul_one, Measure.real]
      rw [← Set.univ_prod_univ, Measure.prod_prod, timeMeasure_univ, measure_univ, mul_one,
        ENNReal.coe_toReal]
    refine ⟨?_, hmem_doob.integrable_sq.congr hae_eq.symm⟩
    rw [integral_congr_ae hae_eq]; exact hle_doob.trans_eq hrhs_doob
  have hEc_prob : P.real Eᶜ ≤ 256 * (θ : ℝ) := by
    let S : Set (CanonicalOmega 1 1) := {ω | (1 / 64 : ℝ) ≤ (brownianSkorokhodM θ ω) ^ 2}
    have hsub : Eᶜ ⊆ S := fun ω hω ↦ by
      have hgt : (1 / 8 : ℝ) < brownianSkorokhodM θ ω := lt_of_not_ge hω
      change (1 / 64 : ℝ) ≤ (brownianSkorokhodM θ ω) ^ 2; nlinarith
    have hmarkov := mul_meas_ge_le_integral_of_nonneg (ae_of_all P fun ω ↦ sq_nonneg _)
      hdoob.2 (1 / 64 : ℝ)
    have hmono : P.real Eᶜ ≤ P.real S := measureReal_mono hsub
    linarith [hdoob.1]
  have hmem_W2 : MemLp (fun ω ↦ (W₀ θ ω) ^ 2) 2 P := by
    have hmem_x2 : MemLp (fun x : ℝ ↦ x ^ 2) 2 (gaussianReal 0 θ) := by
      refine (memLp_two_iff_integrable_sq (continuous_pow 2).aestronglyMeasurable).mpr ?_
      rw [show (fun x : ℝ ↦ (x ^ 2) ^ 2) = fun x : ℝ ↦ x ^ 4 from funext fun x ↦ by ring]
      exact TauCeti.integrable_pow_gaussianReal 0 θ 4
    exact (memLp_map_measure_iff (continuous_pow 2).aestronglyMeasurable
      hlaw_Wθ.aemeasurable).mp (hlaw_Wθ.map_eq.symm ▸ hmem_x2)
  have hint_W4 : ∫ ω, ((W₀ θ ω) ^ 2) ^ (2 : ℝ) ∂P = 3 * (θ : ℝ) ^ 2 := by
    have heq1 : (fun ω ↦ ((W₀ θ ω) ^ 2) ^ (2 : ℝ)) = fun ω ↦ (W₀ θ ω - 0) ^ 4 :=
      funext fun ω ↦ by rw [Real.rpow_two, sub_zero]; ring
    have heq2 := integral_map (f := fun x : ℝ ↦ (x - 0) ^ 4) hlaw_Wθ.aemeasurable
      ((continuous_id.sub continuous_const).pow 4).aestronglyMeasurable
    rw [heq1, ← heq2, hlaw_Wθ.map_eq, TauCeti.Probability.integral_sub_pow_four_gaussianReal]
  have hint_Ec_le : ∫ ω in Eᶜ, (max 0 (W₀ θ ω)) ^ 2 ∂P ≤ (θ : ℝ) / 4 := by
    let f : CanonicalOmega 1 1 → ℝ := Eᶜ.indicator (fun _ ↦ 1)
    let g : CanonicalOmega 1 1 → ℝ := fun ω ↦ (W₀ θ ω) ^ 2
    have hfg_le : ∫ ω in Eᶜ, (max 0 (W₀ θ ω)) ^ 2 ∂P ≤ ∫ ω, f ω * g ω ∂P := by
      have hind_eq : (fun ω ↦ f ω * g ω) = Eᶜ.indicator g := by
        ext ω; by_cases hω : ω ∈ Eᶜ <;> simp [f, g, hω]
      rw [hind_eq, integral_indicator hE_meas.compl]
      refine setIntegral_mono_on hint_posW.integrableOn
        (hmem_W2.integrable one_le_two).integrableOn hE_meas.compl fun ω _ ↦ ?_
      rcases le_total 0 (W₀ θ ω) with hx | hx
      · rw [max_eq_right hx]
      · rw [max_eq_left hx, zero_pow (by decide)]; exact sq_nonneg _
    have hpq : (2 : ℝ).HolderConjugate 2 := Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
    have hf_mem : MemLp f (ENNReal.ofReal 2) P := by
      rw [ENNReal.ofReal_ofNat]; exact (memLp_const 1).indicator hE_meas.compl.nullMeasurableSet
    have hg_mem : MemLp g (ENNReal.ofReal 2) P := by rw [ENNReal.ofReal_ofNat]; exact hmem_W2
    have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg hpq
      (ae_of_all P fun _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
      (ae_of_all P fun _ ↦ sq_nonneg _) hf_mem hg_mem
    have hf_sq : ∫ ω, f ω ^ (2 : ℝ) ∂P = P.real Eᶜ := by
      have heq : (fun ω ↦ f ω ^ (2 : ℝ)) = f := funext fun ω ↦ by
        by_cases hω : ω ∈ Eᶜ <;> simp [f, hω, Real.zero_rpow two_ne_zero]
      rw [heq, integral_indicator hE_meas.compl, setIntegral_const, smul_eq_mul, mul_one]
    have hsqrt1 : (P.real Eᶜ) ^ (1 / 2 : ℝ) ≤ 16 * Real.sqrt (θ : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      exact (Real.sqrt_le_sqrt hEc_prob).trans_eq (by
        rw [show (256 : ℝ) * (θ : ℝ) = 16 ^ 2 * (θ : ℝ) by ring, Real.sqrt_mul (by norm_num),
          Real.sqrt_sq (by norm_num)])
    have hsqrt2 : (3 * (θ : ℝ) ^ 2) ^ (1 / 2 : ℝ) ≤ 2 * (θ : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      exact (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (θ : ℝ)])).trans_eq
        (Real.sqrt_sq (by positivity))
    have hsqrt_θ : Real.sqrt (θ : ℝ) ≤ 1 / 128 := by
      have hsq : Real.sqrt (1 / 16384 : ℝ) = 1 / 128 := by
        rw [show (1 / 16384 : ℝ) = (1 / 128) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      exact (Real.sqrt_le_sqrt (min_le_left _ _)).trans_eq hsq
    rw [hf_sq, hint_W4] at hcs
    have hprod : (P.real Eᶜ) ^ (1 / 2 : ℝ) * (3 * (θ : ℝ) ^ 2) ^ (1 / 2 : ℝ) ≤
        (16 * Real.sqrt (θ : ℝ)) * (2 * (θ : ℝ)) :=
      mul_le_mul hsqrt1 hsqrt2 (Real.rpow_nonneg (by positivity) _) (by positivity)
    exact hfg_le.trans (hcs.trans (hprod.trans (by nlinarith [θ.coe_nonneg])))
  have hsplit := integral_add_compl hE_meas hint_posW
  have hC_le : C * (θ : ℝ) ^ 2 ≤ C₁ * (θ : ℝ) ^ 2 :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
  have hC1_theta : C₁ * (θ : ℝ) ≤ 1 / 8 :=
    (mul_le_mul_of_nonneg_left (min_le_right _ _) hC1_pos.le).trans_eq
      (by field_simp [hC1_pos.ne'])
  have hC1_le : C₁ * (θ : ℝ) ^ 2 ≤ (θ : ℝ) / 8 := by nlinarith [θ.coe_nonneg]
  linarith [show (0 : ℝ) < (θ : ℝ) from hθ_pos]

end BrownianSkorokhod

end Papers.arxiv_2606_18433
