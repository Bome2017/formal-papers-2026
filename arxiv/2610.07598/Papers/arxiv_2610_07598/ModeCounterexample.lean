module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nangao Zhang, "Stability threshold of the
   Poiseuille flow in 2D Navier-Stokes Boussinesq equations", arXiv:2610.07598,
   https://arxiv.org/abs/2610.07598. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2610.07598/README.md.
-/

public import Papers.arxiv_2610_07598.FunctionalInequalities

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.Ordered
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.Order.ProjIcc
import Papers.arxiv_2610_07598.ModeCounterexamplePoincare
import Papers.arxiv_2610_07598.SobolevBounds

/-!
# Channel Single-Mode Counterexample for Literal `\eqref{4.48}`

Constructs a global classical single-mode solution `(ω₁, φ₁)` of
`IsSingleModeEvolution .channel 1 1 1 ω₁ φ₁ 0 0 0` on `[-1, 1]` via Banach contraction around the
principal Dirichlet mode `cos(π y / 2)`, proves `dyFun (φ₁ 0) 1 ≠ 0`, and deduces that the literal
boundary-free identity `\eqref{4.48}` in Lemma 4.2 fails on `[-1, 1]` for Nangao Zhang,
*Stability threshold of the Poiseuille flow in 2D Navier-Stokes Boussinesq equations*
(`arXiv:2610.07598`, `arXiv:2610.07598v1`), under standard Lean axioms.

## Main declarations

* `exists_channel_counterexample_literal_modeCross`: exhibits a global classical single-mode
  solution `(ω₁, φ₁)` of `\eqref{4.1}` on `[-1, 1]` with `0 < channelBdrySq (dyFun (φ₁ 0))` and
  strict failure of the literal boundary-free identity `\eqref{4.48}`.

## Source correspondence

Corresponds to `arXiv:2610.07598` (`arXiv:2610.07598v1`):
* Section 4, `\eqref{4.1}` and Lemma 4.2 `\eqref{4.48}` on the finite channel `[-1, 1]`.
-/

public section

namespace Papers.arxiv_2610_07598

open MeasureTheory Set Complex Filter
open scoped Topology Interval NNReal

/-! ### 1. `L²` / `L^∞` Scaffolding and Complete Subspace `OrthEvenMap` -/

private lemma yNorm_add_le {D : VerticalDomain} {f g : ℝ → ℂ}
    (hf : MemLp f 2 D.measure) (hg : MemLp g 2 D.measure) :
    yNorm D (fun y ↦ f y + g y) ≤ yNorm D f + yNorm D g := by
  have haddL : yInnerRe D (fun y ↦ f y + g y) (fun y ↦ f y + g y) =
      yInnerRe D f (fun y ↦ f y + g y) + yInnerRe D g (fun y ↦ f y + g y) :=
    yInnerRe_add_left hf hg (hf.add hg)
  have haddR1 : yInnerRe D f (fun y ↦ f y + g y) = yNormSq D f + yInnerRe D f g := by
    rw [yInnerRe_add_right hf hf hg, yInnerRe_self_eq_yNormSq]
  have haddR2 : yInnerRe D g (fun y ↦ f y + g y) = yInnerRe D f g + yNormSq D g := by
    rw [yInnerRe_add_right hg hf hg, yInnerRe_self_eq_yNormSq, yInnerRe_comm]
  have hsq : yNormSq D (fun y ↦ f y + g y) ≤ (yNorm D f + yNorm D g) ^ 2 := by
    rw [← yInnerRe_self_eq_yNormSq, haddL, haddR1, haddR2, ← sq_yNorm, ← sq_yNorm]
    have hcs := abs_yInnerRe_le_yNorm_mul_yNorm hf hg
    linarith [(le_abs_self (yInnerRe D f g)).trans hcs]
  have hrhs : 0 ≤ yNorm D f + yNorm D g := add_nonneg (yNorm_nonneg D f) (yNorm_nonneg D g)
  rw [yNorm_def, ← Real.sqrt_sq hrhs]
  exact Real.sqrt_le_sqrt hsq

private lemma yNorm_sub_le {D : VerticalDomain} {f g : ℝ → ℂ}
    (hf : MemLp f 2 D.measure) (hg : MemLp g 2 D.measure) :
    yNorm D (fun y ↦ f y - g y) ≤ yNorm D f + yNorm D g := by
  have hneg : yNorm D (fun y ↦ -g y) = yNorm D g := by
    rw [yNorm_def, yNorm_def, yNormSq_def, yNormSq_def]
    congr 1; exact integral_congr_ae (.of_forall fun y ↦ by simp)
  have hadd : yNorm D (fun y ↦ f y + (-g y)) ≤ yNorm D f + yNorm D (fun y ↦ -g y) :=
    yNorm_add_le hf hg.neg
  simpa [sub_eq_add_neg, hneg] using hadd

private lemma yNorm_const_mul {D : VerticalDomain} (c : ℂ) (f : ℝ → ℂ) :
    yNorm D (fun y ↦ c * f y) = ‖c‖ * yNorm D f := by
  rw [yNorm_def, yNorm_def, yNormSq_def, yNormSq_def]
  have hfn : (fun y ↦ ‖c * f y‖ ^ 2) = fun y ↦ ‖c‖ ^ 2 * ‖f y‖ ^ 2 := by
    ext y; rw [norm_mul, mul_pow]
  rw [hfn, integral_const_mul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]

private lemma norm_le_ySupNorm_of_continuous {f : ℝ → ℂ} (hf : Continuous f)
    {y : ℝ} (hy : y ∈ Icc (-1 : ℝ) 1) : ‖f y‖ ≤ ySupNorm .channel f := by
  by_contra hgt
  push Not at hgt
  let ε : ℝ := (‖f y‖ - ySupNorm .channel f) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hcont_norm : ContinuousAt (fun z ↦ ‖f z‖) y := hf.norm.continuousAt
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hcont_norm ε hε
  let a : ℝ := max (-1 : ℝ) (y - δ / 2)
  let b : ℝ := min (1 : ℝ) (y + δ / 2)
  have hab : a < b := by
    simp only [a, b, max_lt_iff, lt_min_iff]
    constructor <;> constructor <;> linarith [hy.1, hy.2]
  have hsub : Ioo a b ⊆ Icc (-1 : ℝ) 1 := fun z hz ↦
    ⟨(le_max_left (-1) _).trans hz.1.le, hz.2.le.trans (min_le_left 1 _)⟩
  have hmem_top : MemLp f ⊤ VerticalDomain.channel.measure := by
    rw [VerticalDomain.measure_def, VerticalDomain.domainSet_channel]
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf.continuousOn
    exact MemLp.of_bound hf.aestronglyMeasurable C
      ((ae_restrict_iff' measurableSet_Icc).mpr (.of_forall hC))
  have hae : ∀ᵐ z ∂(volume.restrict (Ioo a b)), ‖f z‖ ≤ ySupNorm .channel f := by
    have h1 := ae_norm_le_ySupNorm hmem_top
    rw [VerticalDomain.measure_def, VerticalDomain.domainSet_channel] at h1
    exact ae_mono (Measure.restrict_mono hsub le_rfl) h1
  have hgt_on : ∀ z ∈ Ioo a b, ySupNorm .channel f < ‖f z‖ := fun z hz ↦ by
    have hz_ball : dist z y < δ := by
      rw [Real.dist_eq, abs_sub_lt_iff]
      have ha_ge : y - δ / 2 ≤ a := le_max_right _ _
      have hb_le : b ≤ y + δ / 2 := min_le_right _ _
      constructor <;> linarith [hz.1, hz.2]
    have hdist : |‖f z‖ - ‖f y‖| < ε := by
      simpa [Real.dist_eq] using hball hz_ball
    have h1 := (abs_lt.mp hdist).1
    dsimp [ε] at h1
    linarith
  have hvol_pos : 0 < volume (Ioo a b) := by
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
  have hzero : volume {z ∈ Ioo a b | ¬ ‖f z‖ ≤ ySupNorm .channel f} = 0 := by
    rw [ae_iff, Measure.restrict_apply' measurableSet_Ioo, Set.inter_comm] at hae
    exact hae
  have heq : {z ∈ Ioo a b | ¬ ‖f z‖ ≤ ySupNorm .channel f} = Ioo a b := by
    ext z
    simp only [Set.mem_ofPred_eq, not_le, and_iff_left_iff_imp]
    exact hgt_on z
  rw [heq] at hzero
  exact hvol_pos.ne' hzero

private noncomputable def extIcc (η : C(Icc (-1 : ℝ) 1, ℂ)) (y : ℝ) : ℂ :=
  η (Set.projIcc (-1) 1 (by norm_num) y)

private lemma continuous_extIcc (η : C(Icc (-1 : ℝ) 1, ℂ)) : Continuous (extIcc η) :=
  η.continuous.comp continuous_projIcc

private lemma dyFun_eq_deriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (h : ℝ → F) : dyFun h = deriv h :=
  funext fun y ↦ dyFun_apply h y

private lemma hasDerivAt_ofReal_c (y : ℝ) : HasDerivAt (fun z : ℝ ↦ (z : ℂ)) 1 y := by
  simpa using (hasDerivAt_id y).ofReal_comp

private lemma extIcc_of_mem (η : C(Icc (-1 : ℝ) 1, ℂ)) {y : ℝ} (hy : y ∈ Icc (-1 : ℝ) 1) :
    extIcc η y = η ⟨y, hy⟩ := by
  simp [extIcc, Set.projIcc_of_mem (by norm_num : (-1 : ℝ) ≤ 1) hy]

private lemma projIcc_neg_val (y : ℝ) :
    ((Set.projIcc (-1 : ℝ) 1 (by norm_num) (-y) : Icc (-1 : ℝ) 1) : ℝ) =
      -(Set.projIcc (-1 : ℝ) 1 (by norm_num) y : ℝ) := by
  simp only [Set.coe_projIcc]
  by_cases h1 : y ≤ -1 <;> by_cases h2 : y ≤ 1 <;> simp only [min_def, max_def] <;> split_ifs <;>
    linarith

private lemma norm_extIcc_le (η : C(Icc (-1 : ℝ) 1, ℂ)) (y : ℝ) : ‖extIcc η y‖ ≤ ‖η‖ :=
  η.norm_coe_le_norm (Set.projIcc (-1) 1 (by norm_num) y)

private lemma yNormSq_extIcc_le (η : C(Icc (-1 : ℝ) 1, ℂ)) :
    yNormSq .channel (extIcc η) ≤ 2 * ‖η‖ ^ 2 := by
  rw [yNormSq_channel_eq_intervalIntegral]
  have hint1 : IntervalIntegrable (fun y ↦ ‖extIcc η y‖ ^ 2) volume (-1) 1 :=
    ((continuous_extIcc η).norm.pow 2).intervalIntegrable _ _
  have hint2 : IntervalIntegrable (fun _ : ℝ ↦ ‖η‖ ^ 2) volume (-1) 1 :=
    continuous_const.intervalIntegrable _ _
  have hle := intervalIntegral.integral_mono_on (by norm_num : (-1 : ℝ) ≤ 1) hint1 hint2
    fun y _ ↦ pow_le_pow_left₀ (norm_nonneg _) (norm_extIcc_le η y) 2
  simpa [show (1 : ℝ) - (-1 : ℝ) = 2 by norm_num] using hle

private lemma yNorm_extIcc_le (η : C(Icc (-1 : ℝ) 1, ℂ)) :
    yNorm .channel (extIcc η) ≤ Real.sqrt 2 * ‖η‖ := by
  rw [yNorm_def]
  have h := Real.sqrt_le_sqrt (yNormSq_extIcc_le η)
  rwa [Real.sqrt_mul (by norm_num), Real.sqrt_sq (norm_nonneg η)] at h

private def OrthEvenSet : Set C(Icc (-1 : ℝ) 1, ℂ) :=
  {η | η ⟨-1, by norm_num⟩ = 0 ∧ η ⟨1, by norm_num⟩ = 0 ∧
    (∀ y (hy : y ∈ Icc (-1 : ℝ) 1),
      η ⟨-y, ⟨by linarith [hy.2], by linarith [hy.1]⟩⟩ = η ⟨y, hy⟩) ∧
    yInner .channel (extIcc η) e0 = 0 ∧
    ‖η‖ ≤ (1 / 3 : ℝ)}

private lemma continuous_eval_at (x : Icc (-1 : ℝ) 1) :
    Continuous (fun η : C(Icc (-1 : ℝ) 1, ℂ) ↦ η x) := by
  refine LipschitzWith.continuous (K := 1) (LipschitzWith.of_dist_le_mul fun η₁ η₂ ↦ ?_)
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  exact (η₁ - η₂).norm_coe_le_norm x

private lemma continuous_yInner_extIcc_e0 :
    Continuous (fun η : C(Icc (-1 : ℝ) 1, ℂ) ↦ yInner .channel (extIcc η) e0) := by
  refine LipschitzWith.continuous (K := ⟨Real.sqrt 2, Real.sqrt_nonneg _⟩)
    (LipschitzWith.of_dist_le_mul fun η₁ η₂ ↦ ?_)
  rw [dist_eq_norm, dist_eq_norm]
  have hsub : yInner .channel (extIcc η₁) e0 - yInner .channel (extIcc η₂) e0 =
      yInner .channel (extIcc (η₁ - η₂)) e0 := by
    have hmem1 := memLp_channel_of_continuous (continuous_extIcc η₁) 2
    have hmem2 := memLp_channel_of_continuous (continuous_extIcc η₂) 2
    have hmem_e0 := memLp_channel_of_continuous continuous_e0 2
    rw [← yInner_sub_left hmem1 hmem2 hmem_e0]
    rfl
  rw [hsub]
  have hcs := norm_yInner_le_yNorm_mul_yNorm
    (memLp_channel_of_continuous (continuous_extIcc (η₁ - η₂)) 2)
    (memLp_channel_of_continuous continuous_e0 2)
  rw [yNorm_e0, mul_one] at hcs
  exact hcs.trans (yNorm_extIcc_le (η₁ - η₂))

private lemma isClosed_orthEvenSet : IsClosed OrthEvenSet := by
  have h1 : IsClosed {η : C(Icc (-1 : ℝ) 1, ℂ) | η ⟨-1, by norm_num⟩ = 0} :=
    isClosed_eq (continuous_eval_at ⟨-1, by norm_num⟩) continuous_const
  have h2 : IsClosed {η : C(Icc (-1 : ℝ) 1, ℂ) | η ⟨1, by norm_num⟩ = 0} :=
    isClosed_eq (continuous_eval_at ⟨1, by norm_num⟩) continuous_const
  have h3 : IsClosed
      (⋂ p : Icc (-1 : ℝ) 1,
        {η : C(Icc (-1 : ℝ) 1, ℂ) |
          η ⟨-p.1, ⟨by linarith [p.2.2], by linarith [p.2.1]⟩⟩ = η p}) :=
    isClosed_iInter fun p ↦ isClosed_eq
      (continuous_eval_at ⟨-p.1, ⟨by linarith [p.2.2], by linarith [p.2.1]⟩⟩)
      (continuous_eval_at p)
  have h4 : IsClosed {η : C(Icc (-1 : ℝ) 1, ℂ) | yInner .channel (extIcc η) e0 = 0} :=
    isClosed_eq continuous_yInner_extIcc_e0 continuous_const
  have h5 : IsClosed {η : C(Icc (-1 : ℝ) 1, ℂ) | ‖η‖ ≤ (1 / 3 : ℝ)} :=
    isClosed_le continuous_norm continuous_const
  have heq : OrthEvenSet =
      {η : C(Icc (-1 : ℝ) 1, ℂ) | η ⟨-1, by norm_num⟩ = 0} ∩
        ({η | η ⟨1, by norm_num⟩ = 0} ∩
          ((⋂ p : Icc (-1 : ℝ) 1,
            {η | η ⟨-p.1, ⟨by linarith [p.2.2], by linarith [p.2.1]⟩⟩ = η p}) ∩
            ({η | yInner .channel (extIcc η) e0 = 0} ∩
              {η | ‖η‖ ≤ (1 / 3 : ℝ)}))) := by
    ext η
    simp only [OrthEvenSet, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, Subtype.forall]
  rw [heq]
  exact h1.inter (h2.inter (h3.inter (h4.inter h5)))

private abbrev OrthEvenMap : Type := OrthEvenSet

private instance instCompleteSpaceOrthEvenMap : CompleteSpace OrthEvenMap :=
  isClosed_orthEvenSet.completeSpace_coe

private noncomputable def orthZero : OrthEvenMap :=
  ⟨0, by
    refine ⟨rfl, rfl, fun _ _ ↦ rfl, ?_, by norm_num⟩
    change yInner .channel (fun _ ↦ 0) e0 = 0
    exact yInner_zero_left .channel e0⟩

private lemma extIcc_orthZero (y : ℝ) : extIcc orthZero.1 y = 0 := rfl

private instance instNonemptyOrthEvenMap : Nonempty OrthEvenMap := ⟨orthZero⟩

private lemma orth_even (η : OrthEvenMap) (y : ℝ) :
    extIcc η.1 (-y) = extIcc η.1 y := by
  have hval := projIcc_neg_val y
  let q : Icc (-1 : ℝ) 1 := Set.projIcc (-1) 1 (by norm_num) y
  have hq : Set.projIcc (-1) 1 (by norm_num) (-y) =
      ⟨-q.1, ⟨by linarith [q.2.2], by linarith [q.2.1]⟩⟩ := Subtype.ext hval
  change η.1 (Set.projIcc (-1) 1 (by norm_num) (-y)) = η.1 q
  rw [hq]
  exact η.2.2.2.1 q.1 q.2

private lemma orth_orth (η : OrthEvenMap) : yInner .channel (extIcc η.1) e0 = 0 :=
  η.2.2.2.2.1

private lemma orth_norm_le (η : OrthEvenMap) : ‖η.1‖ ≤ (1 / 3 : ℝ) :=
  η.2.2.2.2.2

/-! ### 2. `Q_⊥` Projection, Contraction Setup, and Quantitative Bounds -/

private noncomputable def μ0Real : ℝ := -(1 + (Real.pi / 2) ^ 2)

private noncomputable def μ0 : ℂ := (μ0Real : ℂ)

private lemma abs_μ0Real_gt : (346 / 100 : ℝ) < |μ0Real| := by
  have hpi : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hpos : 0 < 1 + (Real.pi / 2) ^ 2 := by positivity
  rw [μ0Real, abs_neg, abs_of_pos hpos]
  nlinarith

private lemma abs_μ0Real_lt : |μ0Real| < (349 / 100 : ℝ) := by
  have hpos : 0 < 1 + (Real.pi / 2) ^ 2 := by positivity
  rw [μ0Real, abs_neg, abs_of_pos hpos]
  nlinarith [Real.pi_pos, Real.pi_lt_d2]

private lemma resolventR_e0_eq (y : ℝ) : resolventR e0 y = μ0⁻¹ * e0 y := by
  have heq : μ0⁻¹ = (-((1 + (Real.pi / 2) ^ 2)⁻¹ : ℝ) : ℂ) := by
    dsimp [μ0, μ0Real]; push_cast; rw [inv_neg]
  rw [heq]; exact resolventR_e0 y

private lemma modeLap_one_e0 (y : ℝ) : modeLap 1 e0 y = μ0 * e0 y := by
  rw [modeLap_apply, congrFun dyyFun_e0 y]
  dsimp [μ0, μ0Real]; push_cast; ring

private noncomputable def qPerp (w : ℝ → ℂ) (y : ℝ) : ℂ :=
  w y - yInner .channel w e0 * e0 y

private lemma continuous_qPerp {w : ℝ → ℂ} (hw : Continuous w) : Continuous (qPerp w) :=
  hw.sub (continuous_const.mul continuous_e0)

private lemma yInner_qPerp_e0 {w : ℝ → ℂ} (hw : Continuous w) :
    yInner .channel (qPerp w) e0 = 0 := by
  have hw_mem := memLp_channel_of_continuous hw 2
  have he0_mem := memLp_channel_of_continuous continuous_e0 2
  have hq : qPerp w = fun y ↦ w y - yInner .channel w e0 * e0 y := rfl
  rw [hq, yInner_sub_left hw_mem (he0_mem.const_mul _) he0_mem,
    yInner_const_mul_left, yInner_e0_self, mul_one, sub_self]

private lemma qPerp_sub {w₁ w₂ : ℝ → ℂ} (hw₁ : Continuous w₁) (hw₂ : Continuous w₂) (y : ℝ) :
    qPerp (fun z ↦ w₁ z - w₂ z) y = qPerp w₁ y - qPerp w₂ y := by
  have h1 := memLp_channel_of_continuous hw₁ 2
  have h2 := memLp_channel_of_continuous hw₂ 2
  have he0 := memLp_channel_of_continuous continuous_e0 2
  dsimp only [qPerp]
  rw [yInner_sub_left h1 h2 he0]
  ring

private lemma yNorm_qPerp_le {w : ℝ → ℂ} (hw : Continuous w) :
    yNorm .channel (qPerp w) ≤ yNorm .channel w := by
  have hw_mem := memLp_channel_of_continuous hw 2
  have he0_mem := memLp_channel_of_continuous continuous_e0 2
  let c : ℂ := yInner .channel w e0
  have hce0_mem : MemLp (fun y ↦ c * e0 y) 2 VerticalDomain.channel.measure :=
    he0_mem.const_mul c
  have hq_def : qPerp w = fun y ↦ w y - c * e0 y := rfl
  have h1 : yInner .channel (fun y ↦ w y - c * e0 y) (fun y ↦ w y - c * e0 y) =
      yInner .channel w (fun y ↦ w y - c * e0 y) -
        yInner .channel (fun y ↦ c * e0 y) (fun y ↦ w y - c * e0 y) :=
    yInner_sub_left hw_mem hce0_mem (hw_mem.sub hce0_mem)
  have h2 : yInner .channel w (fun y ↦ w y - c * e0 y) =
      yInner .channel w w - yInner .channel w (fun y ↦ c * e0 y) :=
    yInner_sub_right hw_mem hw_mem hce0_mem
  have h3 : yInner .channel (fun y ↦ c * e0 y) (fun y ↦ w y - c * e0 y) =
      yInner .channel (fun y ↦ c * e0 y) w -
        yInner .channel (fun y ↦ c * e0 y) (fun y ↦ c * e0 y) :=
    yInner_sub_right hce0_mem hw_mem hce0_mem
  have hcalc : (yNormSq .channel (qPerp w) : ℂ) =
      (yNormSq .channel w : ℂ) - c * starRingEnd ℂ c := by
    rw [← yInner_self_eq_yNormSq, hq_def, h1, h2, h3,
      yInner_const_mul_right, yInner_const_mul_left, yInner_const_mul_left,
      yInner_const_mul_right, yInner_e0_self, yInner_self_eq_yNormSq,
      yInner_comm .channel e0 w]
    change (yNormSq .channel w : ℂ) - starRingEnd ℂ c * c -
        (c * starRingEnd ℂ c - c * (starRingEnd ℂ c * 1)) =
      (yNormSq .channel w : ℂ) - c * starRingEnd ℂ c
    ring
  have hre := congrArg Complex.re hcalc
  have hc_norm : (c * starRingEnd ℂ c).re = ‖c‖ ^ 2 := by
    rw [Complex.mul_conj']; norm_cast
  rw [Complex.ofReal_re, Complex.sub_re, Complex.ofReal_re, hc_norm] at hre
  have hsq_le : yNormSq .channel (qPerp w) ≤ yNormSq .channel w := by
    linarith [sq_nonneg ‖c‖]
  rw [yNorm_def, yNorm_def]
  exact Real.sqrt_le_sqrt hsq_le

private lemma yNormSq_y2_e0_le :
    yNormSq .channel (fun y ↦ ((y : ℂ) ^ 2) * e0 y) ≤ (2 / 5 : ℝ) := by
  rw [yNormSq_channel_eq_intervalIntegral]
  have hle : ∀ y ∈ Icc (-1 : ℝ) 1, ‖((y : ℂ) ^ 2) * e0 y‖ ^ 2 ≤ y ^ 4 := fun y _ ↦ by
    rw [e0_def, e0Real_def, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_real, Real.norm_eq_abs, mul_pow]
    have hcos : |Real.cos (Real.pi / 2 * y)| ^ 2 ≤ 1 := by
      have h1 := Real.abs_cos_le_one (Real.pi / 2 * y)
      nlinarith [abs_nonneg (Real.cos (Real.pi / 2 * y))]
    calc
      (|y| ^ 2) ^ 2 * |Real.cos (Real.pi / 2 * y)| ^ 2 ≤ (|y| ^ 2) ^ 2 * 1 :=
        mul_le_mul_of_nonneg_left hcos (by positivity)
      _ = y ^ 4 := by rw [sq_abs]; ring
  have hint1 : IntervalIntegrable (fun y : ℝ ↦ ‖((y : ℂ) ^ 2) * e0 y‖ ^ 2) volume (-1) 1 := by
    have hc : Continuous (fun y : ℝ ↦ ((y : ℂ) ^ 2) * e0 y) := by
      have := continuous_e0; fun_prop
    exact (hc.norm.pow 2).intervalIntegrable _ _
  have hint2 : IntervalIntegrable (fun y : ℝ ↦ y ^ 4) volume (-1) 1 :=
    (continuous_pow 4 : Continuous fun y : ℝ ↦ y ^ 4).intervalIntegrable (-1) 1
  have hmon := intervalIntegral.integral_mono_on (by norm_num : (-1 : ℝ) ≤ 1) hint1 hint2
    (fun y hy ↦ hle y hy)
  have heval : ∫ y in (-1 : ℝ)..1, y ^ 4 = (2 / 5 : ℝ) := by
    have hprim : ∀ y : ℝ, HasDerivAt (fun z : ℝ ↦ z ^ 5 / 5) (y ^ 4) y := fun y ↦ by
      simpa using ((hasDerivAt_pow 5 y).div_const 5).congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ ↦ hprim y) hint2]
    norm_num
  linarith

private lemma yNorm_y2_e0_le :
    yNorm .channel (fun y ↦ ((y : ℂ) ^ 2) * e0 y) ≤ (16 / 25 : ℝ) := by
  rw [yNorm_def, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 16 / 25)]
  exact Real.sqrt_le_sqrt (yNormSq_y2_e0_le.trans (by norm_num))

private noncomputable def ωFun (η : OrthEvenMap) (y : ℝ) : ℂ :=
  e0 y + extIcc η.1 y

private lemma continuous_ωFun (η : OrthEvenMap) : Continuous (ωFun η) :=
  continuous_e0.add (continuous_extIcc η.1)

private noncomputable def forcingF (η : OrthEvenMap) (y : ℝ) : ℂ :=
  Complex.I * ((y : ℂ) ^ 2) * ωFun η y - 2 * Complex.I * resolventR (ωFun η) y

private lemma continuous_resolventR {h : ℝ → ℂ} (hh : Continuous h) : Continuous (resolventR h) :=
  continuous_iff_continuousAt.mpr fun y ↦ (hasDerivAt_resolventR hh y).continuousAt

private lemma continuous_forcingF (η : OrthEvenMap) : Continuous (forcingF η) := by
  have h1 : Continuous (fun y : ℝ ↦ Complex.I * ((y : ℂ) ^ 2) * ωFun η y) := by
    have hω := continuous_ωFun η; fun_prop
  have h2 : Continuous (fun y : ℝ ↦ 2 * Complex.I * resolventR (ωFun η) y) :=
    continuous_const.mul (continuous_resolventR (continuous_ωFun η))
  exact h1.sub h2

private lemma forcingF_even (η : OrthEvenMap) (y : ℝ) : forcingF η (-y) = forcingF η y := by
  have hω_even : ∀ z : ℝ, ωFun η (-z) = ωFun η z := fun z ↦ by
    simp only [ωFun, e0_neg z, orth_even η z]
  have hres_even := resolventR_even (continuous_ωFun η) hω_even y
  simp only [forcingF, hω_even y, hres_even]
  push_cast; ring

private noncomputable def eigVal (η : OrthEvenMap) : ℂ :=
  μ0 - yInner .channel (forcingF η) e0

private noncomputable def rhsPre (η : OrthEvenMap) (y : ℝ) : ℂ :=
  eigVal η * extIcc η.1 y + forcingF η y

private lemma continuous_rhsPre (η : OrthEvenMap) : Continuous (rhsPre η) :=
  (continuous_const.mul (continuous_extIcc η.1)).add (continuous_forcingF η)

private noncomputable def rhsRaw (η : OrthEvenMap) (y : ℝ) : ℂ :=
  eigVal η * extIcc η.1 y + (eigVal η - μ0) * e0 y + forcingF η y

private lemma rhsRaw_eq_qPerp (η : OrthEvenMap) (y : ℝ) :
    rhsRaw η y = qPerp (rhsPre η) y := by
  have h1 := memLp_channel_of_continuous (continuous_extIcc η.1) 2
  have h2 := memLp_channel_of_continuous (continuous_forcingF η) 2
  have he0 := memLp_channel_of_continuous continuous_e0 2
  have hpre : yInner .channel (rhsPre η) e0 =
      yInner .channel (fun y ↦ eigVal η * extIcc η.1 y + forcingF η y) e0 := rfl
  dsimp only [qPerp]
  rw [hpre, yInner_add_left (h1.const_mul _) h2 he0, yInner_const_mul_left, orth_orth η, mul_zero,
    zero_add]
  have heig : eigVal η - μ0 = -yInner .channel (forcingF η) e0 := by
    dsimp [eigVal]; ring
  rw [rhsRaw, rhsPre, heig]
  ring

private lemma continuous_rhsRaw (η : OrthEvenMap) : Continuous (rhsRaw η) := by
  have heq : rhsRaw η = qPerp (rhsPre η) := funext (rhsRaw_eq_qPerp η)
  rw [heq]
  exact continuous_qPerp (continuous_rhsPre η)

private lemma rhsRaw_even (η : OrthEvenMap) (y : ℝ) : rhsRaw η (-y) = rhsRaw η y := by
  simp only [rhsRaw, orth_even η y, e0_neg y, forcingF_even η y]

private lemma yInner_rhsRaw_e0 (η : OrthEvenMap) :
    yInner .channel (rhsRaw η) e0 = 0 := by
  have heq : rhsRaw η = qPerp (rhsPre η) := funext (rhsRaw_eq_qPerp η)
  rw [heq]
  exact yInner_qPerp_e0 (continuous_rhsPre η)

private lemma sqrt_two_lt : Real.sqrt 2 < (1415 / 1000 : ℝ) := by
  rw [Real.sqrt_lt' (by norm_num)]
  norm_num

private lemma eigVal_orthZero_norm_lt : ‖eigVal orthZero‖ < (37 / 10 : ℝ) := by
  have hω0 : ωFun orthZero = e0 := funext fun y ↦ by simp [ωFun, extIcc_orthZero]
  have hF0 : forcingF orthZero = fun y : ℝ ↦
      Complex.I * (((y : ℂ) ^ 2) * e0 y) - (2 * Complex.I * μ0⁻¹) * e0 y :=
    funext fun y ↦ by
      simp only [forcingF, hω0, resolventR_e0_eq y]
      ring
  let cInt : ℝ := ∫ y, y ^ 2 * e0Real y ^ 2 ∂VerticalDomain.channel.measure
  have hy2_e0_mem : MemLp (fun y : ℝ ↦ ((y : ℂ) ^ 2) * e0 y) 2 VerticalDomain.channel.measure :=
    memLp_channel_of_continuous (by have := continuous_e0; fun_prop) 2
  have he0_mem : MemLp e0 2 VerticalDomain.channel.measure :=
    memLp_channel_of_continuous continuous_e0 2
  have hy_e0_eq : yInner .channel (fun y ↦ ((y : ℂ) ^ 2) * e0 y) e0 = (cInt : ℂ) := by
    rw [yInner_def]
    have hfn : (fun y : ℝ ↦ (((y : ℂ) ^ 2) * e0 y) * starRingEnd ℂ (e0 y)) =
        fun y : ℝ ↦ ((y ^ 2 * e0Real y ^ 2 : ℝ) : ℂ) := funext fun y ↦ by
      rw [e0_def, Complex.conj_ofReal]
      push_cast; ring
    rw [hfn, integral_complex_ofReal]
  have hcInt_abs : |cInt| ≤ (16 / 25 : ℝ) := by
    have hre : cInt = yInnerRe .channel (fun y ↦ ((y : ℂ) ^ 2) * e0 y) e0 := by
      rw [yInnerRe_apply, hy_e0_eq, Complex.ofReal_re]
    rw [hre]
    have hcs := abs_yInnerRe_le_yNorm_mul_yNorm hy2_e0_mem he0_mem
    rw [yNorm_e0, mul_one] at hcs
    exact hcs.trans yNorm_y2_e0_le
  have hyF0 : yInner .channel (forcingF orthZero) e0 =
      Complex.I * ((cInt - 2 * μ0Real⁻¹ : ℝ) : ℂ) := by
    rw [hF0, yInner_sub_left (hy2_e0_mem.const_mul Complex.I) (he0_mem.const_mul _) he0_mem,
      yInner_const_mul_left, yInner_const_mul_left, hy_e0_eq, yInner_e0_self, mul_one]
    dsimp [μ0]
    push_cast; ring
  let r0 : ℝ := cInt - 2 * μ0Real⁻¹
  have heig_eq : eigVal orthZero = (μ0Real : ℂ) + ((-r0 : ℝ) : ℂ) * Complex.I := by
    dsimp [eigVal, μ0, r0]
    rw [hyF0]
    push_cast; ring
  have hnorm_sq : ‖eigVal orthZero‖ ^ 2 = μ0Real ^ 2 + r0 ^ 2 := by
    rw [heig_eq, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im,
      Complex.mul_im, add_zero, zero_add]
    ring
  have hinv_lt : |2 * μ0Real⁻¹| < (58 / 100 : ℝ) := by
    have h1 := abs_μ0Real_gt
    rw [abs_mul, abs_of_nonneg (by norm_num), abs_inv]
    have h2 : |μ0Real|⁻¹ < (346 / 100 : ℝ)⁻¹ := inv_strictAnti₀ (by norm_num) h1
    linarith
  have hr0_abs : |r0| < (122 / 100 : ℝ) := by
    have htri : |r0| ≤ |cInt| + |2 * μ0Real⁻¹| := by
      simpa [r0, sub_eq_add_neg] using abs_add_le cInt (-(2 * μ0Real⁻¹))
    linarith
  have hr0_sq : r0 ^ 2 < (122 / 100 : ℝ) ^ 2 := by
    rw [← sq_abs r0]; nlinarith [abs_nonneg r0]
  have hμ_sq : μ0Real ^ 2 < (349 / 100 : ℝ) ^ 2 := by
    rw [← sq_abs μ0Real]; nlinarith [abs_nonneg μ0Real, abs_μ0Real_lt]
  have htot : ‖eigVal orthZero‖ ^ 2 < (37 / 10 : ℝ) ^ 2 := by linarith
  rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 37 / 10)]
  exact Real.sqrt_lt_sqrt (sq_nonneg _) htot

private lemma eigVal_sub_norm_le (η₁ η₂ : OrthEvenMap) :
    ‖eigVal η₁ - eigVal η₂‖ ≤ (16 / 25 : ℝ) * yNorm .channel (extIcc (η₁.1 - η₂.1)) := by
  let δ : ℝ → ℂ := extIcc (η₁.1 - η₂.1)
  have hδ_cont : Continuous δ := continuous_extIcc (η₁.1 - η₂.1)
  have hδ_orth : yInner .channel δ e0 = 0 := by
    have hsub : δ = fun y ↦ extIcc η₁.1 y - extIcc η₂.1 y := rfl
    rw [hsub, yInner_sub_left (memLp_channel_of_continuous (continuous_extIcc η₁.1) 2)
      (memLp_channel_of_continuous (continuous_extIcc η₂.1) 2)
      (memLp_channel_of_continuous continuous_e0 2),
      orth_orth η₁, orth_orth η₂, sub_zero]
  have hω_sub : (fun y : ℝ ↦ ωFun η₁ y - ωFun η₂ y) = δ := funext fun y ↦ by
    simp only [ωFun, δ, extIcc]; change _ = η₁.1 _ - η₂.1 _; ring
  have hres_sub : ∀ y : ℝ, resolventR (ωFun η₁) y - resolventR (ωFun η₂) y = resolventR δ y :=
    fun y ↦ by
      rw [← hω_sub, resolventR_sub (continuous_ωFun η₁) (continuous_ωFun η₂) y]
  have hres_orth : yInner .channel (resolventR δ) e0 = 0 :=
    yInner_resolventR_e0 hδ_cont hδ_orth
  have hF_sub : (fun y : ℝ ↦ forcingF η₁ y - forcingF η₂ y) =
      fun y : ℝ ↦ Complex.I * (((y : ℂ) ^ 2) * δ y) - (2 * Complex.I) * resolventR δ y :=
    funext fun y ↦ by
      simp only [forcingF]
      have hω12 : ωFun η₁ y = ωFun η₂ y + δ y := by
        have h := congrFun hω_sub y; linear_combination h
      have hr12 : resolventR (ωFun η₁) y = resolventR (ωFun η₂) y + resolventR δ y := by
        linear_combination hres_sub y
      rw [hω12, hr12]; ring
  have heig_sub : eigVal η₁ - eigVal η₂ =
      -(Complex.I * yInner .channel (fun y ↦ ((y : ℂ) ^ 2) * δ y) e0) := by
    have hF1 := memLp_channel_of_continuous (continuous_forcingF η₁) 2
    have hF2 := memLp_channel_of_continuous (continuous_forcingF η₂) 2
    have hy2δ_cont : Continuous (fun y : ℝ ↦ ((y : ℂ) ^ 2) * δ y) := by fun_prop
    have hy2δ : MemLp (fun y : ℝ ↦ ((y : ℂ) ^ 2) * δ y) 2 VerticalDomain.channel.measure :=
      memLp_channel_of_continuous hy2δ_cont 2
    have hres_mem := memLp_channel_of_continuous (continuous_resolventR hδ_cont) 2
    have he0_mem := memLp_channel_of_continuous continuous_e0 2
    have hdiff : yInner .channel (forcingF η₁) e0 - yInner .channel (forcingF η₂) e0 =
        yInner .channel (fun y ↦ forcingF η₁ y - forcingF η₂ y) e0 :=
      (yInner_sub_left hF1 hF2 he0_mem).symm
    have heig_eq : eigVal η₁ - eigVal η₂ =
        -(yInner .channel (forcingF η₁) e0 - yInner .channel (forcingF η₂) e0) := by
      dsimp [eigVal]; ring
    rw [heig_eq, hdiff, hF_sub,
      yInner_sub_left (hy2δ.const_mul Complex.I) (hres_mem.const_mul _) he0_mem,
      yInner_const_mul_left, yInner_const_mul_left, hres_orth, mul_zero, sub_zero]
  have hy2_swap : yInner .channel (fun y ↦ ((y : ℂ) ^ 2) * δ y) e0 =
      yInner .channel δ (fun y ↦ ((y : ℂ) ^ 2) * e0 y) := by
    rw [yInner_def, yInner_def]
    congr 1; ext y
    rw [map_mul, map_pow, Complex.conj_ofReal]
    ring
  rw [heig_sub, norm_neg, norm_mul, Complex.norm_I, one_mul, hy2_swap]
  have hy2_e0_cont : Continuous (fun y : ℝ ↦ ((y : ℂ) ^ 2) * e0 y) := by
    have := continuous_e0; fun_prop
  have hcs := norm_yInner_le_yNorm_mul_yNorm (memLp_channel_of_continuous hδ_cont 2)
    (memLp_channel_of_continuous hy2_e0_cont 2)
  calc
    ‖yInner .channel δ (fun y ↦ ((y : ℂ) ^ 2) * e0 y)‖
        ≤ yNorm .channel δ * yNorm .channel (fun y ↦ ((y : ℂ) ^ 2) * e0 y) := hcs
    _ ≤ yNorm .channel δ * (16 / 25 : ℝ) :=
        mul_le_mul_of_nonneg_left yNorm_y2_e0_le (yNorm_nonneg _ _)
    _ = (16 / 25 : ℝ) * yNorm .channel (extIcc (η₁.1 - η₂.1)) := by dsimp [δ]; ring

private lemma eigVal_norm_le (η : OrthEvenMap) : ‖eigVal η‖ ≤ (401 / 100 : ℝ) := by
  have htri : ‖eigVal η‖ ≤ ‖eigVal orthZero‖ + ‖eigVal η - eigVal orthZero‖ := by
    simpa [sub_eq_add_neg] using norm_add_le (eigVal orthZero) (eigVal η - eigVal orthZero)
  have hdiff := eigVal_sub_norm_le η orthZero
  have hext : extIcc (η.1 - orthZero.1) = extIcc η.1 := funext fun y ↦ by
    change η.1 _ - (0 : ℂ) = η.1 _; simp
  rw [hext] at hdiff
  have hyN : yNorm .channel (extIcc η.1) ≤ (472 / 1000 : ℝ) := by
    have h1 := (yNorm_extIcc_le η.1).trans
      (mul_le_mul_of_nonneg_left (orth_norm_le η) (Real.sqrt_nonneg 2))
    linarith [h1, sqrt_two_lt]
  linarith [eigVal_orthZero_norm_lt, hdiff, hyN]

private lemma rhsRaw_orthZero_yNorm_le :
    yNorm .channel (rhsRaw orthZero) ≤ (16 / 25 : ℝ) := by
  have hω0 : ωFun orthZero = e0 := funext fun y ↦ by simp [ωFun, extIcc_orthZero]
  have hF0 : forcingF orthZero = fun y : ℝ ↦
      Complex.I * (((y : ℂ) ^ 2) * e0 y) - (2 * Complex.I * μ0⁻¹) * e0 y :=
    funext fun y ↦ by
      simp only [forcingF, hω0, resolventR_e0_eq y]
      ring
  let y2e0 : ℝ → ℂ := fun y ↦ ((y : ℂ) ^ 2) * e0 y
  have hy2_cont : Continuous y2e0 := by have := continuous_e0; fun_prop
  have hy2_mem : MemLp y2e0 2 VerticalDomain.channel.measure :=
    memLp_channel_of_continuous hy2_cont 2
  have he0_mem : MemLp e0 2 VerticalDomain.channel.measure :=
    memLp_channel_of_continuous continuous_e0 2
  have hrhs0 : rhsRaw orthZero = fun y ↦ Complex.I * qPerp y2e0 y := funext fun y ↦ by
    have hyF : yInner .channel (forcingF orthZero) e0 =
        Complex.I * yInner .channel y2e0 e0 - 2 * Complex.I * μ0⁻¹ := by
      rw [hF0, yInner_sub_left (hy2_mem.const_mul Complex.I) (he0_mem.const_mul _) he0_mem,
        yInner_const_mul_left, yInner_const_mul_left, yInner_e0_self, mul_one]
    have heig : eigVal orthZero - μ0 = -yInner .channel (forcingF orthZero) e0 := by
      dsimp [eigVal]; ring
    simp only [rhsRaw, extIcc_orthZero, mul_zero, zero_add, heig, hyF, qPerp]
    rw [congrFun hF0 y]
    ring
  rw [hrhs0, yNorm_const_mul, Complex.norm_I, one_mul]
  exact (yNorm_qPerp_le hy2_cont).trans yNorm_y2_e0_le

private lemma rhsRaw_sub_yNorm_le (η₁ η₂ : OrthEvenMap) :
    yNorm .channel (fun y ↦ rhsRaw η₁ y - rhsRaw η₂ y) ≤
      (541 / 100 : ℝ) * yNorm .channel (extIcc (η₁.1 - η₂.1)) := by
  let δ : ℝ → ℂ := extIcc (η₁.1 - η₂.1)
  have hδ_cont : Continuous δ := continuous_extIcc (η₁.1 - η₂.1)
  have hδ_even : ∀ y : ℝ, δ (-y) = δ y := fun y ↦ by
    change extIcc η₁.1 (-y) - extIcc η₂.1 (-y) = extIcc η₁.1 y - extIcc η₂.1 y
    rw [orth_even η₁ y, orth_even η₂ y]
  have hδ_orth : yInner .channel δ e0 = 0 := by
    have hsub : δ = fun y ↦ extIcc η₁.1 y - extIcc η₂.1 y := rfl
    rw [hsub, yInner_sub_left (memLp_channel_of_continuous (continuous_extIcc η₁.1) 2)
      (memLp_channel_of_continuous (continuous_extIcc η₂.1) 2)
      (memLp_channel_of_continuous continuous_e0 2),
      orth_orth η₁, orth_orth η₂, sub_zero]
  have hqp : (fun y ↦ rhsRaw η₁ y - rhsRaw η₂ y) =
      qPerp (fun y ↦ rhsPre η₁ y - rhsPre η₂ y) := funext fun y ↦ by
    rw [rhsRaw_eq_qPerp η₁ y, rhsRaw_eq_qPerp η₂ y,
      ← qPerp_sub (continuous_rhsPre η₁) (continuous_rhsPre η₂) y]
  rw [hqp]
  have hle_pre : yNorm .channel (qPerp (fun y ↦ rhsPre η₁ y - rhsPre η₂ y)) ≤
      yNorm .channel (fun y ↦ rhsPre η₁ y - rhsPre η₂ y) :=
    yNorm_qPerp_le ((continuous_rhsPre η₁).sub (continuous_rhsPre η₂))
  have hω_sub : (fun y : ℝ ↦ ωFun η₁ y - ωFun η₂ y) = δ := funext fun y ↦ by
    simp only [ωFun, δ, extIcc]; change _ = η₁.1 _ - η₂.1 _; ring
  have hres_sub : ∀ y : ℝ, resolventR (ωFun η₁) y - resolventR (ωFun η₂) y = resolventR δ y :=
    fun y ↦ by rw [← hω_sub, resolventR_sub (continuous_ωFun η₁) (continuous_ωFun η₂) y]
  have hsplit : (fun y : ℝ ↦ rhsPre η₁ y - rhsPre η₂ y) = fun y : ℝ ↦
      ((eigVal η₁ - eigVal η₂) * extIcc η₁.1 y + eigVal η₂ * δ y) +
        (Complex.I * ((y : ℂ) ^ 2) * δ y - (2 * Complex.I) * resolventR δ y) :=
    funext fun y ↦ by
      simp only [rhsPre, forcingF]
      have h1 : extIcc η₁.1 y = extIcc η₂.1 y + δ y := by
        change η₁.1 _ = η₂.1 _ + (η₁.1 _ - η₂.1 _); ring
      have h2 : ωFun η₁ y = ωFun η₂ y + δ y := by
        have h := congrFun hω_sub y; linear_combination h
      have h3 : resolventR (ωFun η₁) y = resolventR (ωFun η₂) y + resolventR δ y := by
        linear_combination hres_sub y
      rw [h1, h2, h3]; ring
  have hm1 : MemLp (fun y ↦ (eigVal η₁ - eigVal η₂) * extIcc η₁.1 y) 2
      VerticalDomain.channel.measure :=
    (memLp_channel_of_continuous (continuous_extIcc η₁.1) 2).const_mul _
  have hm2 : MemLp (fun y ↦ eigVal η₂ * δ y) 2 VerticalDomain.channel.measure :=
    (memLp_channel_of_continuous hδ_cont 2).const_mul _
  have hm3 : MemLp (fun y : ℝ ↦ Complex.I * ((y : ℂ) ^ 2) * δ y) 2
      VerticalDomain.channel.measure :=
    memLp_channel_of_continuous (by fun_prop) 2
  have hm4 : MemLp (fun y ↦ (2 * Complex.I) * resolventR δ y) 2
      VerticalDomain.channel.measure :=
    (memLp_channel_of_continuous (continuous_resolventR hδ_cont) 2).const_mul _
  have htri : yNorm .channel (fun y ↦ rhsPre η₁ y - rhsPre η₂ y) ≤
      (yNorm .channel (fun y ↦ (eigVal η₁ - eigVal η₂) * extIcc η₁.1 y) +
        yNorm .channel (fun y ↦ eigVal η₂ * δ y)) +
      (yNorm .channel (fun y : ℝ ↦ Complex.I * ((y : ℂ) ^ 2) * δ y) +
        yNorm .channel (fun y ↦ (2 * Complex.I) * resolventR δ y)) := by
    rw [hsplit]
    exact (yNorm_add_le (hm1.add hm2) (hm3.sub hm4)).trans
      (add_le_add (yNorm_add_le hm1 hm2) (yNorm_sub_le hm3 hm4))
  have hb1 : yNorm .channel (fun y ↦ (eigVal η₁ - eigVal η₂) * extIcc η₁.1 y) ≤
      (31 / 100 : ℝ) * yNorm .channel δ := by
    rw [yNorm_const_mul]
    have hη1 : yNorm .channel (extIcc η₁.1) ≤ (472 / 1000 : ℝ) := by
      have h1 := (yNorm_extIcc_le η₁.1).trans
        (mul_le_mul_of_nonneg_left (orth_norm_le η₁) (Real.sqrt_nonneg 2))
      linarith [h1, sqrt_two_lt]
    calc
      ‖eigVal η₁ - eigVal η₂‖ * yNorm .channel (extIcc η₁.1)
          ≤ ((16 / 25 : ℝ) * yNorm .channel δ) * (472 / 1000 : ℝ) :=
            mul_le_mul (eigVal_sub_norm_le η₁ η₂) hη1 (yNorm_nonneg _ _)
              (mul_nonneg (by norm_num) (yNorm_nonneg _ _))
      _ ≤ (31 / 100 : ℝ) * yNorm .channel δ := by linarith [yNorm_nonneg .channel δ]
  have hb2 : yNorm .channel (fun y ↦ eigVal η₂ * δ y) ≤ (401 / 100 : ℝ) * yNorm .channel δ := by
    rw [yNorm_const_mul]
    exact mul_le_mul_of_nonneg_right (eigVal_norm_le η₂) (yNorm_nonneg _ _)
  have hb3 : yNorm .channel (fun y : ℝ ↦ Complex.I * ((y : ℂ) ^ 2) * δ y) ≤
      yNorm .channel δ := by
    have hsq : yNormSq .channel (fun y : ℝ ↦ Complex.I * ((y : ℂ) ^ 2) * δ y) ≤
        yNormSq .channel δ := by
      rw [yNormSq_channel_eq_intervalIntegral, yNormSq_channel_eq_intervalIntegral]
      refine intervalIntegral.integral_mono_on (by norm_num : (-1 : ℝ) ≤ 1) ?_ ?_ fun y hy ↦ ?_
      · have hc : Continuous (fun y : ℝ ↦ Complex.I * ((y : ℂ) ^ 2) * δ y) := by fun_prop
        exact (hc.norm.pow 2).intervalIntegrable _ _
      · exact (hδ_cont.norm.pow 2).intervalIntegrable _ _
      · simp only [norm_mul, Complex.norm_I, one_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
          mul_pow]
        have hy2 : (|y| ^ 2) ^ 2 ≤ 1 := by
          have h1 : |y| ≤ 1 := abs_le.mpr ⟨hy.1, hy.2⟩
          have h2 : |y| ^ 2 ≤ 1 := by nlinarith [abs_nonneg y]
          nlinarith [sq_nonneg (|y| ^ 2)]
        exact mul_le_of_le_one_left (sq_nonneg _) hy2
    rw [yNorm_def, yNorm_def]
    exact Real.sqrt_le_sqrt hsq
  have hb4 : yNorm .channel (fun y ↦ (2 * Complex.I) * resolventR δ y) ≤
      (9 / 100 : ℝ) * yNorm .channel δ := by
    rw [yNorm_const_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one]
    have hres := (yNorm_resolventR_le_of_even_orth hδ_cont hδ_even hδ_orth).1
    have hc3 := c3_lt_inv23
    have hy_nn := yNorm_nonneg .channel δ
    nlinarith
  linarith

private noncomputable def stepRaw (η : OrthEvenMap) : C(Icc (-1 : ℝ) 1, ℂ) :=
  ContinuousMap.restrict (Icc (-1 : ℝ) 1)
    ⟨resolventR (rhsRaw η), continuous_resolventR (continuous_rhsRaw η)⟩

private lemma stepRaw_dist_le (η₁ η₂ : OrthEvenMap) :
    dist (stepRaw η₁) (stepRaw η₂) ≤ (4 / 5 : ℝ) * dist η₁ η₂ := by
  have hdiff_cont : Continuous (fun y ↦ rhsRaw η₁ y - rhsRaw η₂ y) :=
    (continuous_rhsRaw η₁).sub (continuous_rhsRaw η₂)
  have hdiff_even : ∀ y : ℝ, rhsRaw η₁ (-y) - rhsRaw η₂ (-y) = rhsRaw η₁ y - rhsRaw η₂ y :=
    fun y ↦ by rw [rhsRaw_even η₁ y, rhsRaw_even η₂ y]
  have hdiff_orth : yInner .channel (fun y ↦ rhsRaw η₁ y - rhsRaw η₂ y) e0 = 0 := by
    rw [yInner_sub_left (memLp_channel_of_continuous (continuous_rhsRaw η₁) 2)
      (memLp_channel_of_continuous (continuous_rhsRaw η₂) 2)
      (memLp_channel_of_continuous continuous_e0 2),
      yInner_rhsRaw_e0 η₁, yInner_rhsRaw_e0 η₂, sub_zero]
  have hsup := ySupNorm_resolventR_le_of_even_orth hdiff_cont hdiff_even hdiff_orth
  have hres_cont : Continuous (resolventR (fun y ↦ rhsRaw η₁ y - rhsRaw η₂ y)) :=
    continuous_resolventR hdiff_cont
  have hdist_pt : ∀ x : Icc (-1 : ℝ) 1,
      dist (stepRaw η₁ x) (stepRaw η₂ x) ≤
        c3 ^ (3 / 4 : ℝ) * yNorm .channel (fun y ↦ rhsRaw η₁ y - rhsRaw η₂ y) := fun x ↦ by
    rw [dist_eq_norm]
    simp only [stepRaw, ContinuousMap.restrict_apply, ContinuousMap.coe_mk]
    rw [← resolventR_sub (continuous_rhsRaw η₁) (continuous_rhsRaw η₂) x.1]
    exact (norm_le_ySupNorm_of_continuous hres_cont x.2).trans hsup
  have hbound : c3 ^ (3 / 4 : ℝ) * yNorm .channel (fun y ↦ rhsRaw η₁ y - rhsRaw η₂ y) ≤
      (4 / 5 : ℝ) * dist η₁ η₂ := by
    have h1 : c3 ^ (3 / 4 : ℝ) * yNorm .channel (fun y ↦ rhsRaw η₁ y - rhsRaw η₂ y) ≤
        (1 / 10 : ℝ) * yNorm .channel (fun y ↦ rhsRaw η₁ y - rhsRaw η₂ y) :=
      mul_le_mul_of_nonneg_right c3_rpow_three_quarters_lt.le (yNorm_nonneg _ _)
    have h2 := rhsRaw_sub_yNorm_le η₁ η₂
    have h3 : yNorm .channel (extIcc (η₁.1 - η₂.1)) ≤ (1415 / 1000 : ℝ) * dist η₁ η₂ := by
      have hy := yNorm_extIcc_le (η₁.1 - η₂.1)
      rw [Subtype.dist_eq, dist_eq_norm]
      exact hy.trans (mul_le_mul_of_nonneg_right sqrt_two_lt.le (norm_nonneg _))
    linarith [dist_nonneg (x := η₁) (y := η₂)]
  exact (ContinuousMap.dist_le (mul_nonneg (by norm_num) dist_nonneg)).mpr
    fun x ↦ (hdist_pt x).trans hbound

private lemma stepRaw_orthZero_norm_le : ‖stepRaw orthZero‖ ≤ (8 / 125 : ℝ) := by
  have hsup := ySupNorm_resolventR_le_of_even_orth (continuous_rhsRaw orthZero)
    (rhsRaw_even orthZero) (yInner_rhsRaw_e0 orthZero)
  have hres_cont : Continuous (resolventR (rhsRaw orthZero)) :=
    continuous_resolventR (continuous_rhsRaw orthZero)
  refine (ContinuousMap.norm_le _ (by norm_num)).mpr fun x ↦ ?_
  simp only [stepRaw, ContinuousMap.restrict_apply, ContinuousMap.coe_mk]
  have h1 := (norm_le_ySupNorm_of_continuous hres_cont x.2).trans hsup
  have h2 : c3 ^ (3 / 4 : ℝ) * yNorm .channel (rhsRaw orthZero) ≤
      (1 / 10 : ℝ) * (16 / 25 : ℝ) :=
    mul_le_mul c3_rpow_three_quarters_lt.le rhsRaw_orthZero_yNorm_le (yNorm_nonneg _ _)
      (by norm_num)
  linarith

private noncomputable def stepMap (η : OrthEvenMap) : OrthEvenMap :=
  ⟨stepRaw η,
    by simp [stepRaw, resolventR_neg_one],
    by simp [stepRaw, resolventR_one _ (continuous_rhsRaw η)],
    fun y hy ↦ by
      simp only [stepRaw, ContinuousMap.restrict_apply, ContinuousMap.coe_mk]
      exact resolventR_even (continuous_rhsRaw η) (rhsRaw_even η) y,
    by
      have hcongr : yInner .channel (extIcc (stepRaw η)) e0 =
          yInner .channel (resolventR (rhsRaw η)) e0 := by
        refine yInner_congr_domainSet (fun y hy ↦ ?_) (fun _ _ ↦ rfl)
        rw [VerticalDomain.domainSet_channel] at hy
        rw [extIcc_of_mem (stepRaw η) hy]
        rfl
      rw [hcongr]
      exact yInner_resolventR_e0 (continuous_rhsRaw η) (yInner_rhsRaw_e0 η),
    by
      have htri : ‖stepRaw η‖ ≤ dist (stepRaw η) (stepRaw orthZero) + ‖stepRaw orthZero‖ := by
        rw [dist_eq_norm]
        simpa [sub_eq_add_neg] using norm_add_le (stepRaw η - stepRaw orthZero) (stepRaw orthZero)
      have hdist := stepRaw_dist_le η orthZero
      have hη0 : dist η orthZero ≤ (1 / 3 : ℝ) := by
        rw [Subtype.dist_eq, dist_eq_norm]
        change ‖η.1 - (0 : C(Icc (-1 : ℝ) 1, ℂ))‖ ≤ 1 / 3
        rw [sub_zero]
        exact orth_norm_le η
      have h0 := stepRaw_orthZero_norm_le
      linarith⟩

private lemma contractingWith_stepMap :
    ContractingWith (⟨4 / 5, by norm_num⟩ : ℝ≥0) stepMap := by
  refine ⟨NNReal.coe_lt_coe.mp (by norm_num : ((⟨4 / 5, by norm_num⟩ : ℝ≥0) : ℝ) < 1),
    LipschitzWith.of_dist_le_mul fun η₁ η₂ ↦ ?_⟩
  rw [Subtype.dist_eq]
  exact stepRaw_dist_le η₁ η₂

/-! ### 3. Fixed-Point Global Solution `(ω₁, φ₁)` and Counterexample to Literal `\eqref{4.48}` -/

private lemma dyFun_const_mul {g : ℝ → ℂ} (hg : Differentiable ℝ g) (c : ℂ) :
    dyFun (fun y ↦ c * g y) = fun y ↦ c * dyFun g y := funext fun y ↦ by
  rw [dyFun_apply, ((hg y).hasDerivAt.const_mul c).deriv, ← dyFun_apply]

private lemma dyyFun_const_mul {g : ℝ → ℂ} (hg : Differentiable ℝ g)
    (hdg : Differentiable ℝ (dyFun g)) (c : ℂ) :
    dyyFun (fun y ↦ c * g y) = fun y ↦ c * dyyFun g y := funext fun y ↦ by
  rw [← dyFun_dyFun, dyFun_const_mul hg c, dyFun_const_mul hdg c, dyFun_dyFun]

private lemma modeProfileRegular_const_mul {g : ℝ → ℂ} (reg : ModeProfileRegular .channel g)
    (c : ℂ) : ModeProfileRegular .channel (fun y ↦ c * g y) where
  memLp_g := reg.memLp_g.const_mul c
  memLp_dy := by rw [dyFun_const_mul reg.diff_g c]; exact reg.memLp_dy.const_mul c
  memLp_dyy := by
    rw [dyyFun_const_mul reg.diff_g reg.diff_dy c]; exact reg.memLp_dyy.const_mul c
  memLp_y_g := by simpa [mul_left_comm] using reg.memLp_y_g.const_mul c
  memLp_y_dy := by
    rw [dyFun_const_mul reg.diff_g c]; simpa [mul_left_comm] using reg.memLp_y_dy.const_mul c
  memLp_y2_g := by simpa [mul_left_comm] using reg.memLp_y2_g.const_mul c
  diff_g := fun y ↦ (reg.diff_g y).const_mul c
  diff_dy := by rw [dyFun_const_mul reg.diff_g c]; exact fun y ↦ (reg.diff_dy y).const_mul c
  bdry_zero := fun y hy ↦ by simp [reg.bdry_zero y hy]

private lemma timeDiffL2_exp_mul (lam : ℂ) {g : ℝ → ℂ} (hg : Continuous g) :
    TimeDiffL2 .channel (fun t y ↦ Complex.exp (lam * (t : ℂ)) * g y) := by
  have hderiv : ∀ s y : ℝ,
      HasDerivAt (fun τ : ℝ ↦ Complex.exp (lam * (τ : ℂ)) * g y)
        (lam * Complex.exp (lam * (s : ℂ)) * g y) s := fun s y ↦ by
    have hlin : HasDerivAt (fun τ : ℝ ↦ lam * (τ : ℂ)) lam s := by
      simpa using (hasDerivAt_ofReal_c s).const_mul lam
    refine (hlin.cexp.mul_const (g y)).congr_deriv ?_
    ring
  refine ⟨fun t _ y ↦ (hderiv t y).differentiableAt,
    fun t _ ↦ memLp_channel_of_continuous (continuous_const.mul hg) 2,
    fun t _ ↦ ?_,
    fun t _ ↦ ?_⟩
  · have heq : (fun y ↦ deriv (fun s : ℝ ↦ Complex.exp (lam * (s : ℂ)) * g y) t) =
        fun y ↦ (lam * Complex.exp (lam * (t : ℂ))) * g y := funext fun y ↦ by
      rw [(hderiv t y).deriv]
    rw [heq]
    exact memLp_channel_of_continuous (continuous_const.mul hg) 2
  · refine ⟨1, by norm_num, fun y ↦ (1 + ‖lam‖) * Real.exp (|lam.re| * (|t| + 1)) * ‖g y‖,
      memLp_channel_of_continuous (continuous_const.mul hg.norm) 2, fun s hst ↦ ?_⟩
    refine ⟨fun y ↦ (hderiv s y).differentiableAt, fun y _ ↦ ?_⟩
    have hs_abs : |s| ≤ |t| + 1 := by
      have h1 : |s| - |t| ≤ |s - t| := abs_sub_abs_le_abs_sub s t
      linarith
    have hre_le : (lam * (s : ℂ)).re ≤ |lam.re| * (|t| + 1) := by
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      exact (le_abs_self _).trans
        (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hs_abs (abs_nonneg _))
    have hexp_le : ‖Complex.exp (lam * (s : ℂ))‖ ≤ Real.exp (|lam.re| * (|t| + 1)) := by
      rw [Complex.norm_exp]
      exact Real.exp_le_exp.mpr hre_le
    have hnn : 0 ≤ Real.exp (|lam.re| * (|t| + 1)) * ‖g y‖ := by positivity
    constructor
    · rw [norm_mul]
      have h1 := mul_le_mul_of_nonneg_right hexp_le (norm_nonneg (g y))
      nlinarith [norm_nonneg lam]
    · rw [(hderiv s y).deriv, norm_mul, norm_mul]
      have h1 : ‖lam‖ * ‖Complex.exp (lam * (s : ℂ))‖ * ‖g y‖ ≤
          ‖lam‖ * Real.exp (|lam.re| * (|t| + 1)) * ‖g y‖ := by gcongr
      nlinarith [norm_nonneg lam]

private lemma yInnerRe_mul_I_modeLap_one {g : ℝ → ℂ} (reg : ModeProfileRegular .channel g) :
    yInnerRe .channel (fun y ↦ Complex.I * g y) (modeLap 1 g) = 0 := by
  have hml : modeLap 1 g = fun y ↦ dyyFun g y - g y := funext fun y ↦ by
    rw [modeLap_apply]; simp
  have h1 : yInnerRe .channel (fun y ↦ Complex.I * g y) (dyyFun g) = 0 := by
    have hgI_diff : Differentiable ℝ (fun y ↦ Complex.I * g y) := fun y ↦
      (reg.diff_g y).const_mul Complex.I
    have hdyI := dyFun_const_mul reg.diff_g Complex.I
    rw [yInnerRe_comm, ← dyFun_dyFun g,
      yInnerRe_dyFun_left reg.diff_dy hgI_diff reg.memLp_dy (reg.memLp_g.const_mul Complex.I)
        (dyFun_dyFun g ▸ reg.memLp_dyy) (hdyI ▸ reg.memLp_dy.const_mul Complex.I)
        (fun y hy ↦ Or.inr (by simp [reg.bdry_zero y hy])),
      hdyI]
    have hzero : yInnerRe .channel (dyFun g) (fun y ↦ Complex.I * dyFun g y) = 0 := by
      simpa using yInnerRe_mul_I_self .channel (fun _ ↦ 1) (dyFun g)
    rw [hzero, neg_zero]
  have h2 : yInnerRe .channel (fun y ↦ Complex.I * g y) g = 0 := by
    simpa using yInnerRe_I_mul_self .channel (fun _ ↦ 1) g
  rw [hml, yInnerRe_sub_right (reg.memLp_g.const_mul Complex.I) reg.memLp_dyy reg.memLp_g, h1, h2,
    sub_zero]

private lemma yInnerRe_modeCross_id {ωStar φStar : ℝ → ℂ} {lam : ℂ}
    (reg_ω : ModeProfileRegular .channel ωStar) (reg_φ : ModeProfileRegular .channel φStar)
    (hpoiss : ∀ y ∈ VerticalDomain.channel.domainSet, modeLap 1 φStar y = ωStar y)
    (hmode : ∀ y ∈ VerticalDomain.channel.domainSet,
      lam * ωStar y + Complex.I * ((y : ℂ) ^ 2) * ωStar y - 2 * Complex.I * φStar y -
        modeLap 1 ωStar y = 0) :
    yInnerRe .channel (fun y ↦ Complex.I * (y : ℂ) * (lam * ωStar y)) (dyFun ωStar) +
      yInnerRe .channel (fun y ↦ Complex.I * (y : ℂ) * ωStar y)
        (dyFun (fun y ↦ lam * ωStar y)) +
      2 * yNormSq .channel (fun y ↦ (y : ℂ) * ωStar y) +
      4 * yNormSq .channel (dyFun φStar) =
      -2 * yInnerRe .channel (fun y ↦ Complex.I * (y : ℂ) * dyFun ωStar y) (modeLap 1 ωStar) +
        2 * VerticalDomain.channel.channelBdrySq (dyFun φStar) := by
  have hpde : ∀ y ∈ VerticalDomain.channel.domainSet,
      lam * ωStar y =
        modeLap 1 ωStar y - Complex.I * ((y : ℂ) ^ 2) * ωStar y + 2 * Complex.I * φStar y :=
    fun y hy ↦ by have h := hmode y hy; linear_combination h
  have hM_mem : MemLp (modeLap 1 ωStar) 2 VerticalDomain.channel.measure := by
    have heq : modeLap 1 ωStar = fun y ↦ dyyFun ωStar y - ωStar y := funext fun y ↦ by
      rw [modeLap_apply]; simp
    rw [heq]; exact reg_ω.memLp_dyy.sub reg_ω.memLp_g
  have hy2ω_mem : MemLp (fun y : ℝ ↦ Complex.I * ((y : ℂ) ^ 2) * ωStar y) 2
      VerticalDomain.channel.measure := by
    simpa [mul_assoc] using reg_ω.memLp_y2_g.const_mul Complex.I
  have hφ_mem : MemLp (fun y : ℝ ↦ 2 * Complex.I * φStar y) 2 VerticalDomain.channel.measure :=
    reg_φ.memLp_g.const_mul _
  have hIyM_mem : MemLp (fun y : ℝ ↦ Complex.I * (y : ℂ) * modeLap 1 ωStar y) 2
      VerticalDomain.channel.measure := by
    have hmeas : AEStronglyMeasurable (fun y : ℝ ↦ Complex.I * (y : ℂ) * modeLap 1 ωStar y)
        VerticalDomain.channel.measure :=
      ((continuous_const.mul continuous_ofReal).aestronglyMeasurable).mul
        hM_mem.aestronglyMeasurable
    refine hM_mem.mono hmeas ?_
    rw [VerticalDomain.measure_def, VerticalDomain.domainSet_channel]
    refine (ae_restrict_iff' measurableSet_Icc).mpr (.of_forall fun y hy ↦ ?_)
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (abs_le.mpr ⟨hy.1, hy.2⟩)
  have hIy3ω_mem : MemLp (fun y : ℝ ↦ Complex.I * (y : ℂ) *
      (Complex.I * ((y : ℂ) ^ 2) * ωStar y)) 2 VerticalDomain.channel.measure :=
    memLp_channel_of_continuous (by have := reg_ω.diff_g.continuous; fun_prop) 2
  have hIyφ_mem : MemLp (fun y : ℝ ↦ Complex.I * (y : ℂ) * (2 * Complex.I * φStar y)) 2
      VerticalDomain.channel.measure := by
    have heq : (fun y : ℝ ↦ Complex.I * (y : ℂ) * (2 * Complex.I * φStar y)) =
        fun y : ℝ ↦ (Complex.I * (2 * Complex.I)) * ((y : ℂ) * φStar y) :=
      funext fun y ↦ by ring
    rw [heq]
    exact reg_φ.memLp_y_g.const_mul _
  have hterm1_eq : yInnerRe .channel (fun y ↦ Complex.I * (y : ℂ) * (lam * ωStar y))
      (dyFun ωStar) =
      yInnerRe .channel (fun y ↦ Complex.I * (y : ℂ) * modeLap 1 ωStar y) (dyFun ωStar) +
      yInnerRe .channel (fun y ↦ ((y : ℂ) ^ 3) * ωStar y) (dyFun ωStar) -
      2 * yInnerRe .channel (fun y ↦ (y : ℂ) * φStar y) (dyFun ωStar) := by
    rw [yInnerRe_congr_domainSet (fun y hy ↦ by rw [hpde y hy]) (fun _ _ ↦ rfl)]
    have hsplit_fn : (fun y : ℝ ↦ Complex.I * (y : ℂ) *
        (modeLap 1 ωStar y - Complex.I * ((y : ℂ) ^ 2) * ωStar y + 2 * Complex.I * φStar y)) =
        fun y : ℝ ↦ (Complex.I * (y : ℂ) * modeLap 1 ωStar y -
          Complex.I * (y : ℂ) * (Complex.I * ((y : ℂ) ^ 2) * ωStar y)) +
          Complex.I * (y : ℂ) * (2 * Complex.I * φStar y) := funext fun y ↦ by ring
    have hI2 : (fun y : ℝ ↦ Complex.I * (y : ℂ) * (Complex.I * ((y : ℂ) ^ 2) * ωStar y)) =
        fun y : ℝ ↦ -(((y : ℂ) ^ 3) * ωStar y) := funext fun y ↦ by
      rw [show Complex.I * (y : ℂ) * (Complex.I * ((y : ℂ) ^ 2) * ωStar y) =
        (Complex.I * Complex.I) * ((y : ℂ) ^ 3 * ωStar y) by ring, Complex.I_mul_I]; ring
    have hIφ : (fun y : ℝ ↦ Complex.I * (y : ℂ) * (2 * Complex.I * φStar y)) =
        fun y : ℝ ↦ ((-2 : ℝ) : ℂ) * ((y : ℂ) * φStar y) := funext fun y ↦ by
      rw [show Complex.I * (y : ℂ) * (2 * Complex.I * φStar y) =
        2 * (Complex.I * Complex.I) * ((y : ℂ) * φStar y) by ring, Complex.I_mul_I]
      push_cast; ring
    have haddL : yInnerRe .channel (fun y : ℝ ↦ (Complex.I * (y : ℂ) * modeLap 1 ωStar y -
        Complex.I * (y : ℂ) * (Complex.I * ((y : ℂ) ^ 2) * ωStar y)) +
        Complex.I * (y : ℂ) * (2 * Complex.I * φStar y)) (dyFun ωStar) =
        yInnerRe .channel (fun y : ℝ ↦ Complex.I * (y : ℂ) * modeLap 1 ωStar y -
          Complex.I * (y : ℂ) * (Complex.I * ((y : ℂ) ^ 2) * ωStar y)) (dyFun ωStar) +
        yInnerRe .channel (fun y : ℝ ↦ Complex.I * (y : ℂ) * (2 * Complex.I * φStar y))
          (dyFun ωStar) :=
      yInnerRe_add_left (hIyM_mem.sub hIy3ω_mem) hIyφ_mem reg_ω.memLp_dy
    have hsubL : yInnerRe .channel (fun y : ℝ ↦ Complex.I * (y : ℂ) * modeLap 1 ωStar y -
        Complex.I * (y : ℂ) * (Complex.I * ((y : ℂ) ^ 2) * ωStar y)) (dyFun ωStar) =
        yInnerRe .channel (fun y : ℝ ↦ Complex.I * (y : ℂ) * modeLap 1 ωStar y) (dyFun ωStar) -
        yInnerRe .channel (fun y : ℝ ↦ Complex.I * (y : ℂ) * (Complex.I * ((y : ℂ) ^ 2) * ωStar y))
          (dyFun ωStar) :=
      yInnerRe_sub_left hIyM_mem hIy3ω_mem reg_ω.memLp_dy
    rw [hsplit_fn, haddL, hsubL, hI2, yInnerRe_neg_left, hIφ, yInnerRe_const_mul_left]
    ring
  have hterm1a : yInnerRe .channel (fun y ↦ Complex.I * (y : ℂ) * modeLap 1 ωStar y)
      (dyFun ωStar) =
      -yInnerRe .channel (fun y ↦ Complex.I * (y : ℂ) * dyFun ωStar y) (modeLap 1 ωStar) := by
    rw [yInnerRe_comm, yInnerRe_apply, yInnerRe_apply, yInner_def, yInner_def,
      ← Complex.neg_re, ← integral_neg]
    congr 1; congr 1; ext y
    rw [map_mul, map_mul, Complex.conj_I, Complex.conj_ofReal]
    ring
  have hterm1b : yInnerRe .channel (fun y ↦ ((y : ℂ) ^ 3) * ωStar y) (dyFun ωStar) =
      yInnerRe .channel (fun y ↦ Complex.I * (y : ℂ) * dyFun ωStar y)
        (fun y ↦ Complex.I * ((y : ℂ) ^ 2) * ωStar y) := by
    rw [yInnerRe_comm, yInnerRe_apply, yInnerRe_apply, yInner_def, yInner_def]
    congr 1; congr 1; ext y
    simp only [map_mul, map_pow, Complex.conj_I, Complex.conj_ofReal]
    rw [show dyFun ωStar y * ((y : ℂ) ^ 3 * starRingEnd ℂ (ωStar y)) =
      -(Complex.I * Complex.I) * ((y : ℂ) ^ 3 * dyFun ωStar y * starRingEnd ℂ (ωStar y)) by
        rw [Complex.I_mul_I]; ring]
    ring
  have hdy_Iyω : dyFun (fun y : ℝ ↦ Complex.I * (y : ℂ) * ωStar y) =
      fun y : ℝ ↦ Complex.I * (y : ℂ) * dyFun ωStar y + Complex.I * ωStar y := funext fun y ↦ by
    have hlin : HasDerivAt (fun z : ℝ ↦ Complex.I * (z : ℂ)) Complex.I y := by
      simpa using (hasDerivAt_ofReal_c y).const_mul Complex.I
    have hd : HasDerivAt (fun z : ℝ ↦ Complex.I * (z : ℂ) * ωStar z)
        (Complex.I * ωStar y + Complex.I * (y : ℂ) * deriv ωStar y) y :=
      hlin.mul (reg_ω.diff_g y).hasDerivAt
    rw [dyFun_apply, hd.deriv, ← dyFun_apply]; ring
  have hdy_lam := dyFun_const_mul reg_ω.diff_g lam
  have hterm2_ibp : yInnerRe .channel (fun y ↦ Complex.I * (y : ℂ) * ωStar y)
      (dyFun (fun y ↦ lam * ωStar y)) =
      -yInnerRe .channel (fun y ↦ Complex.I * (y : ℂ) * dyFun ωStar y + Complex.I * ωStar y)
        (fun y ↦ lam * ωStar y) := by
    have hIyω_diff : Differentiable ℝ (fun y : ℝ ↦ Complex.I * (y : ℂ) * ωStar y) := fun y ↦
      ((hasDerivAt_ofReal_c y).differentiableAt.const_mul Complex.I).mul (reg_ω.diff_g y)
    have hIyω_mem : MemLp (fun y : ℝ ↦ Complex.I * (y : ℂ) * ωStar y) 2
        VerticalDomain.channel.measure := by
      simpa [mul_assoc] using reg_ω.memLp_y_g.const_mul Complex.I
    have hdy_Iyω_mem : MemLp (dyFun (fun y : ℝ ↦ Complex.I * (y : ℂ) * ωStar y)) 2
        VerticalDomain.channel.measure := by
      have heq : (fun y : ℝ ↦ Complex.I * (y : ℂ) * dyFun ωStar y + Complex.I * ωStar y) =
          (fun x : ℝ ↦ Complex.I * ((x : ℂ) * dyFun ωStar x)) +
            (fun x : ℝ ↦ Complex.I * ωStar x) := funext fun y ↦ by simp [mul_assoc]
      rw [hdy_Iyω, heq]
      exact (reg_ω.memLp_y_dy.const_mul Complex.I).add (reg_ω.memLp_g.const_mul Complex.I)
    rw [yInnerRe_comm,
      yInnerRe_dyFun_left (fun y ↦ (reg_ω.diff_g y).const_mul lam) hIyω_diff
        (reg_ω.memLp_g.const_mul lam) hIyω_mem (hdy_lam ▸ reg_ω.memLp_dy.const_mul lam)
        hdy_Iyω_mem (fun y hy ↦ Or.inr (by simp [reg_ω.bdry_zero y hy])),
      yInnerRe_comm, hdy_Iyω]
  have hIydy_mem : MemLp (fun y : ℝ ↦ Complex.I * (y : ℂ) * dyFun ωStar y) 2
      VerticalDomain.channel.measure := by
    simpa [mul_assoc] using reg_ω.memLp_y_dy.const_mul Complex.I
  have hIω_mem : MemLp (fun y : ℝ ↦ Complex.I * ωStar y) 2 VerticalDomain.channel.measure :=
    reg_ω.memLp_g.const_mul Complex.I
  have hdyω_sum_mem : MemLp (fun y : ℝ ↦ Complex.I * (y : ℂ) * dyFun ωStar y + Complex.I * ωStar y)
      2 VerticalDomain.channel.measure := hIydy_mem.add hIω_mem
  have hterm2_eq : yInnerRe .channel (fun y ↦ Complex.I * (y : ℂ) * ωStar y)
      (dyFun (fun y ↦ lam * ωStar y)) =
      -yInnerRe .channel (fun y ↦ Complex.I * (y : ℂ) * dyFun ωStar y) (modeLap 1 ωStar) +
      yInnerRe .channel (fun y ↦ Complex.I * (y : ℂ) * dyFun ωStar y + Complex.I * ωStar y)
        (fun y ↦ Complex.I * ((y : ℂ) ^ 2) * ωStar y) -
      2 * yInnerRe .channel (fun y ↦ (y : ℂ) * dyFun ωStar y + ωStar y) φStar := by
    have haddR : yInnerRe .channel
        (fun y : ℝ ↦ Complex.I * (y : ℂ) * dyFun ωStar y + Complex.I * ωStar y)
        (fun y : ℝ ↦ modeLap 1 ωStar y - Complex.I * ((y : ℂ) ^ 2) * ωStar y +
          2 * Complex.I * φStar y) =
        yInnerRe .channel (fun y : ℝ ↦ Complex.I * (y : ℂ) * dyFun ωStar y + Complex.I * ωStar y)
          (fun y : ℝ ↦ modeLap 1 ωStar y - Complex.I * ((y : ℂ) ^ 2) * ωStar y) +
        yInnerRe .channel (fun y : ℝ ↦ Complex.I * (y : ℂ) * dyFun ωStar y + Complex.I * ωStar y)
          (fun y : ℝ ↦ 2 * Complex.I * φStar y) :=
      yInnerRe_add_right hdyω_sum_mem (hM_mem.sub hy2ω_mem) hφ_mem
    have hsubR : yInnerRe .channel
        (fun y : ℝ ↦ Complex.I * (y : ℂ) * dyFun ωStar y + Complex.I * ωStar y)
        (fun y : ℝ ↦ modeLap 1 ωStar y - Complex.I * ((y : ℂ) ^ 2) * ωStar y) =
        yInnerRe .channel (fun y : ℝ ↦ Complex.I * (y : ℂ) * dyFun ωStar y + Complex.I * ωStar y)
          (modeLap 1 ωStar) -
        yInnerRe .channel (fun y : ℝ ↦ Complex.I * (y : ℂ) * dyFun ωStar y + Complex.I * ωStar y)
          (fun y : ℝ ↦ Complex.I * ((y : ℂ) ^ 2) * ωStar y) :=
      yInnerRe_sub_right hdyω_sum_mem hM_mem hy2ω_mem
    rw [hterm2_ibp, yInnerRe_congr_domainSet (fun _ _ ↦ rfl) (fun y hy ↦ hpde y hy),
      haddR, hsubR, yInnerRe_add_left hIydy_mem hIω_mem hM_mem,
      yInnerRe_mul_I_modeLap_one reg_ω, add_zero]
    have h2c : yInnerRe .channel
        (fun y ↦ Complex.I * (y : ℂ) * dyFun ωStar y + Complex.I * ωStar y)
        (fun y ↦ 2 * Complex.I * φStar y) =
        2 * yInnerRe .channel (fun y ↦ (y : ℂ) * dyFun ωStar y + ωStar y) φStar := by
      rw [yInnerRe_apply, yInnerRe_apply, yInner_def, yInner_def]
      have hfn : (fun y : ℝ ↦ (Complex.I * (y : ℂ) * dyFun ωStar y + Complex.I * ωStar y) *
          starRingEnd ℂ (2 * Complex.I * φStar y)) =
          fun y : ℝ ↦ (2 : ℝ) • (((y : ℂ) * dyFun ωStar y + ωStar y) * starRingEnd ℂ (φStar y)) :=
        funext fun y ↦ by
          rw [map_mul, map_mul, Complex.conj_I, Complex.conj_ofNat]
          simp only [real_smul]; ring_nf; rw [Complex.I_sq]; push_cast; ring
      rw [hfn, integral_smul, Complex.real_smul, Complex.re_ofReal_mul]
    rw [h2c]; ring
  have hshear : yInnerRe .channel (fun y ↦ ((y : ℂ) ^ 3) * ωStar y) (dyFun ωStar) +
      yInnerRe .channel (fun y ↦ Complex.I * (y : ℂ) * dyFun ωStar y + Complex.I * ωStar y)
        (fun y ↦ Complex.I * ((y : ℂ) ^ 2) * ωStar y) =
      -2 * yNormSq .channel (fun y ↦ (y : ℂ) * ωStar y) := by
    rw [hterm1b]
    have hadd := yInnerRe_add_left hIydy_mem hdyω_sum_mem hy2ω_mem
    have hsum_fn : (fun y : ℝ ↦ Complex.I * (y : ℂ) * dyFun ωStar y +
        (Complex.I * (y : ℂ) * dyFun ωStar y + Complex.I * ωStar y)) =
        fun y : ℝ ↦ 2 * Complex.I * (1 : ℂ) * (y : ℂ) * dyFun ωStar y +
          Complex.I * (1 : ℂ) * ωStar y := funext fun y ↦ by ring
    have hsub_fn : (fun y : ℝ ↦ Complex.I * ((y : ℂ) ^ 2) * ωStar y) =
        fun y : ℝ ↦ Complex.I * (1 : ℂ) * ((y : ℂ) ^ 2) * ωStar y := funext fun y ↦ by ring
    rw [← hadd, hsum_fn, hsub_fn]
    simpa using yInnerRe_shear_commutator (k := 1) reg_ω
  have hphi_ibp1 : yInnerRe .channel (fun y ↦ (y : ℂ) * φStar y) (dyFun ωStar) =
      -yInnerRe .channel (fun y ↦ φStar y + (y : ℂ) * dyFun φStar y) ωStar := by
    have hyφ_diff : Differentiable ℝ (fun y : ℝ ↦ (y : ℂ) * φStar y) := fun y ↦
      (hasDerivAt_ofReal_c y).differentiableAt.mul (reg_φ.diff_g y)
    have hdy_yφ : dyFun (fun y : ℝ ↦ (y : ℂ) * φStar y) =
        fun y : ℝ ↦ φStar y + (y : ℂ) * dyFun φStar y := funext fun y ↦ by
      have hd : HasDerivAt (fun z : ℝ ↦ (z : ℂ) * φStar z)
          (1 * φStar y + (y : ℂ) * deriv φStar y) y :=
        (hasDerivAt_ofReal_c y).mul (reg_φ.diff_g y).hasDerivAt
      rw [dyFun_apply, hd.deriv, ← dyFun_apply]; ring
    have hdy_yφ_mem : MemLp (dyFun (fun y : ℝ ↦ (y : ℂ) * φStar y)) 2
        VerticalDomain.channel.measure := by
      rw [hdy_yφ]; exact reg_φ.memLp_g.add reg_φ.memLp_y_dy
    rw [yInnerRe_comm,
      yInnerRe_dyFun_left reg_ω.diff_g hyφ_diff reg_ω.memLp_g reg_φ.memLp_y_g reg_ω.memLp_dy
        hdy_yφ_mem (fun y hy ↦ Or.inr (by simp [reg_φ.bdry_zero y hy])),
      yInnerRe_comm, hdy_yφ]
  have hphi_ibp2 : yInnerRe .channel (fun y ↦ (y : ℂ) * dyFun ωStar y + ωStar y) φStar =
      -yInnerRe .channel (fun y ↦ (y : ℂ) * dyFun φStar y) ωStar := by
    have hyω_diff : Differentiable ℝ (fun y : ℝ ↦ (y : ℂ) * ωStar y) := fun y ↦
      (hasDerivAt_ofReal_c y).differentiableAt.mul (reg_ω.diff_g y)
    have hdy_yω : dyFun (fun y : ℝ ↦ (y : ℂ) * ωStar y) =
        fun y : ℝ ↦ (y : ℂ) * dyFun ωStar y + ωStar y := funext fun y ↦ by
      have hd : HasDerivAt (fun z : ℝ ↦ (z : ℂ) * ωStar z)
          (1 * ωStar y + (y : ℂ) * deriv ωStar y) y :=
        (hasDerivAt_ofReal_c y).mul (reg_ω.diff_g y).hasDerivAt
      rw [dyFun_apply, hd.deriv, ← dyFun_apply]; ring
    have hdy_yω_mem : MemLp (dyFun (fun y : ℝ ↦ (y : ℂ) * ωStar y)) 2
        VerticalDomain.channel.measure := by
      rw [hdy_yω]; exact reg_ω.memLp_y_dy.add reg_ω.memLp_g
    have hswap : yInnerRe .channel (fun y ↦ (y : ℂ) * ωStar y) (dyFun φStar) =
        yInnerRe .channel (fun y ↦ (y : ℂ) * dyFun φStar y) ωStar := by
      rw [yInnerRe_comm, yInnerRe_apply, yInnerRe_apply, yInner_def, yInner_def]
      congr 1; congr 1; ext y
      rw [map_mul, Complex.conj_ofReal]; ring
    rw [← hdy_yω,
      yInnerRe_dyFun_left hyω_diff reg_φ.diff_g reg_ω.memLp_y_g reg_φ.memLp_g
        hdy_yω_mem reg_φ.memLp_dy (fun y hy ↦ Or.inr (reg_φ.bdry_zero y hy)),
      hswap]
  have hphi_comb : -2 * yInnerRe .channel (fun y ↦ (y : ℂ) * φStar y) (dyFun ωStar) -
      2 * yInnerRe .channel (fun y ↦ (y : ℂ) * dyFun ωStar y + ωStar y) φStar =
      -4 * yNormSq .channel (dyFun φStar) +
        2 * VerticalDomain.channel.channelBdrySq (dyFun φStar) := by
    rw [hphi_ibp1, hphi_ibp2, yInnerRe_add_left reg_φ.memLp_g reg_φ.memLp_y_dy reg_ω.memLp_g]
    have h1 : yInnerRe .channel φStar ωStar =
        -yNormSq .channel (dyFun φStar) - yNormSq .channel φStar := by
      rw [yInnerRe_congr_domainSet (fun _ _ ↦ rfl) (fun y hy ↦ (hpoiss y hy).symm),
        yInnerRe_modeLap_self (k := 1) reg_φ.diff_g reg_φ.diff_dy reg_φ.memLp_g reg_φ.memLp_dy
          reg_φ.memLp_dyy reg_φ.bdry_zero, modeGradSq_def]
      simp only [Int.cast_one, one_pow, one_mul]; ring
    have h2 : yInnerRe .channel (fun y ↦ (y : ℂ) * dyFun φStar y) ωStar =
        (1 / 2 : ℝ) * (VerticalDomain.channel.channelBdrySq (dyFun φStar) -
          yNormSq .channel (dyFun φStar)) + (1 / 2 : ℝ) * yNormSq .channel φStar := by
      rw [yInnerRe_congr_domainSet (fun _ _ ↦ rfl) (fun y hy ↦ (hpoiss y hy).symm)]
      have hml_φ : modeLap 1 φStar = fun y ↦ dyyFun φStar y - φStar y := funext fun y ↦ by
        rw [modeLap_apply]; simp
      rw [hml_φ, yInnerRe_sub_right reg_φ.memLp_y_dy reg_φ.memLp_dyy reg_φ.memLp_g]
      have ha := two_mul_yInnerRe_y_mul_dyFun reg_φ.diff_dy reg_φ.memLp_dy reg_φ.memLp_y_dy
        (dyFun_dyFun φStar ▸ reg_φ.memLp_dyy)
      rw [dyFun_dyFun] at ha
      have hb_swap : yInnerRe .channel (fun y ↦ (y : ℂ) * dyFun φStar y) φStar =
          yInnerRe .channel (fun y ↦ (y : ℂ) * φStar y) (dyFun φStar) := by
        rw [yInnerRe_comm, yInnerRe_apply, yInnerRe_apply, yInner_def, yInner_def]
        congr 1; congr 1; ext y
        rw [map_mul, Complex.conj_ofReal]; ring
      have hb := yInnerRe_y_mul_dyFun reg_φ.diff_g reg_φ.memLp_g reg_φ.memLp_y_g reg_φ.memLp_dy
        reg_φ.bdry_zero
      rw [hb_swap, hb]; linarith
    rw [h1, h2]; ring
  linarith [hterm1_eq, hterm1a, hterm2_eq, hshear, hphi_comb]

private lemma isSingleModeEvolution_exp_eig {ωStar φStar : ℝ → ℂ} {lam : ℂ}
    (reg_ω : ModeProfileRegular .channel ωStar) (reg_φ : ModeProfileRegular .channel φStar)
    (hpoiss : ∀ y : ℝ, modeLap 1 φStar y = ωStar y)
    (hmode : ∀ y ∈ VerticalDomain.channel.domainSet,
      lam * ωStar y + Complex.I * ((y : ℂ) ^ 2) * ωStar y - 2 * Complex.I * φStar y -
        modeLap 1 ωStar y = 0) :
    IsSingleModeEvolution .channel 1 1 1
      (fun t y ↦ Complex.exp (lam * (t : ℂ)) * ωStar y)
      (fun t y ↦ Complex.exp (lam * (t : ℂ)) * φStar y) 0 0 0 := by
  let ω₁ : ℝ → ℝ → ℂ := fun t y ↦ Complex.exp (lam * (t : ℂ)) * ωStar y
  let φ₁ : ℝ → ℝ → ℂ := fun t y ↦ Complex.exp (lam * (t : ℂ)) * φStar y
  have hdt : ∀ {g : ℝ → ℂ} (t y : ℝ),
      HasDerivAt (fun s : ℝ ↦ Complex.exp (lam * (s : ℂ)) * g y)
        (lam * (Complex.exp (lam * (t : ℂ)) * g y)) t := fun {g} t y ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ lam * (s : ℂ)) lam t := by
      simpa using (hasDerivAt_ofReal_c t).const_mul lam
    refine (hlin.cexp.mul_const (g y)).congr_deriv ?_; ring
  have hdt_fun : ∀ {g : ℝ → ℂ} (t : ℝ),
      (fun y ↦ deriv (fun s : ℝ ↦ Complex.exp (lam * (s : ℂ)) * g y) t) =
        fun y ↦ (lam * Complex.exp (lam * (t : ℂ))) * g y := fun {g} t ↦ funext fun y ↦ by
    rw [(hdt t y).deriv]; ring
  have h0_diff : Differentiable ℝ (0 : ℝ → ℂ) := fun _ ↦ differentiableAt_const (0 : ℂ)
  have h0_dy : dyFun (0 : ℝ → ℂ) = fun _ ↦ 0 := funext fun y ↦ by
    rw [dyFun_apply]; exact deriv_const y (0 : ℂ)
  have h0_dyy : dyyFun (0 : ℝ → ℂ) = fun _ ↦ 0 := funext fun y ↦ by
    rw [← dyFun_dyFun, h0_dy, dyFun_apply]; exact deriv_const y (0 : ℂ)
  have h0_dy_mem : MemLp (dyFun (0 : ℝ → ℂ)) 2 VerticalDomain.channel.measure := by
    rw [h0_dy]; exact memLp_channel_of_continuous continuous_const 2
  have h0_time : TimeDiffL2 .channel (0 : ℝ → ℝ → ℂ) := by
    have heq : (fun t y : ℝ ↦ Complex.exp (0 * (t : ℂ)) * (0 : ℂ)) = (0 : ℝ → ℝ → ℂ) := by
      ext t y; simp
    rw [← heq]; exact timeDiffL2_exp_mul 0 (g := fun _ : ℝ ↦ (0 : ℂ)) continuous_const
  exact
    { hk := one_ne_zero
      reg_ω := fun t _ ↦ modeProfileRegular_const_mul reg_ω _
      reg_φ := fun t _ ↦ modeProfileRegular_const_mul reg_φ _
      reg_θ := fun _ _ ↦ by
        change ModeProfileRegular .channel (0 : ℝ → ℂ)
        exact modeProfileRegular_channel_of_cont h0_diff
          (by rw [h0_dy]; exact h0_diff) (by rw [h0_dyy]; exact continuous_const) (fun _ _ ↦ rfl)
      poisson_eq := fun t _ y _ ↦ by
        rw [modeLap_apply, dyyFun_const_mul reg_φ.diff_g reg_φ.diff_dy _]
        have hml := hpoiss y
        rw [modeLap_apply] at hml
        simp only [Int.cast_one, one_pow, Complex.ofReal_one, one_mul] at hml ⊢
        linear_combination Complex.exp (lam * (t : ℂ)) * hml
      vort_mode_eq := fun t _ y hy ↦ by
        have hml : modeLap 1 (ω₁ t) y = Complex.exp (lam * (t : ℂ)) * modeLap 1 ωStar y := by
          rw [modeLap_apply, dyyFun_const_mul reg_ω.diff_g reg_ω.diff_dy _, modeLap_apply]
          dsimp only [ω₁]; push_cast; ring
        rw [(hdt t y).deriv, hml]
        simp only [Pi.zero_apply, Complex.ofReal_one, Int.cast_one, mul_one, one_mul,
          mul_zero, add_zero]
        linear_combination Complex.exp (lam * (t : ℂ)) * hmode y hy
      temp_mode_eq := fun _ _ _ _ ↦ by simp
      diff_Nω := fun _ _ ↦ h0_diff
      diff_Nθ := fun _ _ ↦ h0_diff
      bdry_Nω := fun _ _ _ _ ↦ rfl
      bdry_Nθ := fun _ _ _ _ ↦ rfl
      memLp_Nω := fun _ _ ↦ memLp_channel_of_continuous continuous_const 2
      memLp_dy_Nω := fun _ _ ↦ h0_dy_mem
      memLp_Nθ := fun _ _ ↦ memLp_channel_of_continuous continuous_const 2
      memLp_dy_Nθ := fun _ _ ↦ h0_dy_mem
      time_θ := h0_time
      time_dy_θ := by
        rw [show (fun t ↦ dyFun ((0 : ℝ → ℝ → ℂ) t)) = 0 from funext fun _ ↦ h0_dy]; exact h0_time
      time_y_θ := by
        rw [show (fun t y : ℝ ↦ (y : ℂ) * (0 : ℝ → ℝ → ℂ) t y) = 0 by ext; simp]; exact h0_time
      time_ω := timeDiffL2_exp_mul lam reg_ω.diff_g.continuous
      time_dy_ω := by
        rw [show (fun t ↦ dyFun (ω₁ t)) =
          fun t y : ℝ ↦ Complex.exp (lam * (t : ℂ)) * dyFun ωStar y from
          funext fun t ↦ dyFun_const_mul reg_ω.diff_g _]
        exact timeDiffL2_exp_mul lam reg_ω.diff_dy.continuous
      time_y_ω := by
        rw [show (fun t y : ℝ ↦ (y : ℂ) * ω₁ t y) =
          fun t y : ℝ ↦ Complex.exp (lam * (t : ℂ)) * ((y : ℂ) * ωStar y) by
          ext t y; dsimp [ω₁]; ring]
        exact timeDiffL2_exp_mul lam (continuous_ofReal.mul reg_ω.diff_g.continuous)
      time_φ := timeDiffL2_exp_mul lam reg_φ.diff_g.continuous
      time_dy_φ := by
        rw [show (fun t ↦ dyFun (φ₁ t)) =
          fun t y : ℝ ↦ Complex.exp (lam * (t : ℂ)) * dyFun φStar y from
          funext fun t ↦ dyFun_const_mul reg_φ.diff_g _]
        exact timeDiffL2_exp_mul lam reg_φ.diff_dy.continuous
      bdry_dt_θ := fun _ _ _ _ ↦ by simp
      bdry_dt_ω := fun t _ y hy ↦ by
        rw [(hdt t y).deriv, reg_ω.bdry_zero y hy, mul_zero, mul_zero]
      bdry_dt_φ := fun t _ y hy ↦ by
        rw [(hdt t y).deriv, reg_φ.bdry_zero y hy, mul_zero, mul_zero]
      diff_dt_θ := fun _ _ ↦ by simp
      dt_dy_θ := fun _ _ _ ↦ by
        simp only [Pi.zero_apply, deriv_const']; change 0 = dyFun (0 : ℝ → ℂ) _; rw [h0_dy]
      diff_dt_ω := fun t _ ↦ by
        rw [hdt_fun (g := ωStar) t]; exact fun y ↦ (reg_ω.diff_g y).const_mul _
      dt_dy_ω := fun t _ y ↦ by
        have h1 : (fun s : ℝ ↦ dyFun (ω₁ s) y) =
            fun s : ℝ ↦ Complex.exp (lam * (s : ℂ)) * dyFun ωStar y :=
          funext fun s ↦ congrFun (dyFun_const_mul reg_ω.diff_g _) y
        rw [h1, (hdt t y).deriv, hdt_fun (g := ωStar) t, dyFun_const_mul reg_ω.diff_g _]; ring
      diff_dt_φ := fun t _ ↦ by
        rw [hdt_fun (g := φStar) t]; exact fun y ↦ (reg_φ.diff_g y).const_mul _
      diff_dy_dt_φ := fun t _ ↦ by
        rw [hdt_fun (g := φStar) t, dyFun_const_mul reg_φ.diff_g _]
        exact fun y ↦ (reg_φ.diff_dy y).const_mul _
      memLp_dyy_dt_φ := fun t _ ↦ by
        rw [hdt_fun (g := φStar) t, dyyFun_const_mul reg_φ.diff_g reg_φ.diff_dy _]
        exact reg_φ.memLp_dyy.const_mul _
      dt_dy_φ := fun t _ y ↦ by
        have h1 : (fun s : ℝ ↦ dyFun (φ₁ s) y) =
            fun s : ℝ ↦ Complex.exp (lam * (s : ℂ)) * dyFun φStar y :=
          funext fun s ↦ congrFun (dyFun_const_mul reg_φ.diff_g _) y
        rw [h1, (hdt t y).deriv, hdt_fun (g := φStar) t, dyFun_const_mul reg_φ.diff_g _]; ring
      dt_poisson_eq := fun t _ y _ ↦ by
        rw [hdt_fun (g := φStar) t, modeLap_apply, dyyFun_const_mul reg_φ.diff_g reg_φ.diff_dy _,
          (hdt t y).deriv]
        have hml := hpoiss y
        rw [modeLap_apply] at hml
        simp only [Int.cast_one, one_pow, Complex.ofReal_one, one_mul] at hml ⊢
        linear_combination (lam * Complex.exp (lam * (t : ℂ))) * hml }

theorem exists_channel_counterexample_literal_modeCross :
    ∃ (ω₁ φ₁ : ℝ → ℝ → ℂ),
      IsSingleModeEvolution .channel 1 1 1 ω₁ φ₁ 0 0 0 ∧
      0 < VerticalDomain.channel.channelBdrySq (dyFun (φ₁ 0)) ∧
      deriv (fun t ↦ yInnerRe .channel (fun y ↦ Complex.I * (y : ℂ) * ω₁ t y)
        (dyFun (ω₁ t))) 0 +
        2 * yNormSq .channel (fun y ↦ (y : ℂ) * ω₁ 0 y) +
        4 * yNormSq .channel (dyFun (φ₁ 0)) ≠
      -2 * yInnerRe .channel
        (fun y ↦ Complex.I * (y : ℂ) * dyFun (ω₁ 0) y) (modeLap 1 (ω₁ 0)) := by
  let ηStar : OrthEvenMap := contractingWith_stepMap.fixedPoint stepMap
  have hfix : stepMap ηStar = ηStar := contractingWith_stepMap.fixedPoint_isFixedPt
  let lamStar : ℂ := eigVal ηStar
  let ωStar : ℝ → ℂ := fun y ↦ e0 y + resolventR (rhsRaw ηStar) y
  let φStar : ℝ → ℂ := resolventR ωStar
  let ω₁ : ℝ → ℝ → ℂ := fun t y ↦ Complex.exp (lamStar * (t : ℂ)) * ωStar y
  let φ₁ : ℝ → ℝ → ℂ := fun t y ↦ Complex.exp (lamStar * (t : ℂ)) * φStar y
  have hωStar_diff : Differentiable ℝ ωStar := fun y ↦
    (hasDerivAt_e0 y).differentiableAt.add
      ((hasDerivAt_resolventR (continuous_rhsRaw ηStar) y).differentiableAt)
  have hres_reg := modeProfileRegular_resolventR (continuous_rhsRaw ηStar)
  have hωStar_dy : dyFun ωStar = fun y ↦ dyFun e0 y + dyFun (resolventR (rhsRaw ηStar)) y :=
    funext fun y ↦ by
      rw [dyFun_apply, dyFun_apply, dyFun_apply]
      exact ((hasDerivAt_e0 y).congr_deriv ((hasDerivAt_e0 y).deriv.symm) |>.add
        ((hasDerivAt_resolventR (continuous_rhsRaw ηStar) y).congr_deriv
          ((hasDerivAt_resolventR (continuous_rhsRaw ηStar) y).deriv.symm))).deriv
  have he0_dy_diff : Differentiable ℝ (dyFun e0) := by rw [dyFun_e0]; fun_prop
  have hωStar_dy_diff : Differentiable ℝ (dyFun ωStar) := by
    rw [hωStar_dy]; exact fun y ↦ (he0_dy_diff y).add (hres_reg.diff_dy y)
  have hωStar_dyy : dyyFun ωStar = fun y ↦ dyyFun e0 y + dyyFun (resolventR (rhsRaw ηStar)) y :=
    funext fun y ↦ by
      rw [dyyFun_apply, ← dyFun_eq_deriv ωStar, hωStar_dy, dyyFun_apply, ← dyFun_eq_deriv e0,
        dyyFun_apply, ← dyFun_eq_deriv (resolventR (rhsRaw ηStar))]
      exact ((he0_dy_diff y).hasDerivAt.add (hres_reg.diff_dy y).hasDerivAt).deriv
  have hωStar_dyy_cont : Continuous (dyyFun ωStar) := by
    rw [hωStar_dyy]
    have hc_e0 : Continuous (dyyFun e0) := by
      rw [dyyFun_e0]; exact continuous_const.mul continuous_e0
    have hc_res : Continuous (dyyFun (resolventR (rhsRaw ηStar))) := by
      have heq : dyyFun (resolventR (rhsRaw ηStar)) =
          fun y ↦ resolventR (rhsRaw ηStar) y + rhsRaw ηStar y := funext fun y ↦ by
        have h := modeLap_one_resolventR (continuous_rhsRaw ηStar) y
        rw [modeLap_apply] at h
        simp only [Int.cast_one, one_pow, Complex.ofReal_one, one_mul] at h
        linear_combination h
      rw [heq]
      exact (continuous_resolventR (continuous_rhsRaw ηStar)).add (continuous_rhsRaw ηStar)
    exact hc_e0.add hc_res
  have hωStar_bdry : ∀ y ∈ VerticalDomain.channel.boundarySet, ωStar y = 0 := fun y hy ↦ by
    simp only [ωStar, e0_bdry y hy, resolventR_bdry (continuous_rhsRaw ηStar) hy, add_zero]
  have hωStar_reg : ModeProfileRegular .channel ωStar :=
    modeProfileRegular_channel_of_cont hωStar_diff hωStar_dy_diff hωStar_dyy_cont hωStar_bdry
  have hφStar_reg : ModeProfileRegular .channel φStar :=
    modeProfileRegular_resolventR hωStar_diff.continuous
  have hωStar_Icc : ∀ y ∈ Icc (-1 : ℝ) 1, ωStar y = ωFun ηStar y := fun y hy ↦ by
    have hpt : resolventR (rhsRaw ηStar) y = ηStar.1 ⟨y, hy⟩ := by
      have h1 : (stepMap ηStar).1 ⟨y, hy⟩ = ηStar.1 ⟨y, hy⟩ :=
        congrFun (congrArg DFunLike.coe (congrArg Subtype.val hfix)) ⟨y, hy⟩
      simpa [stepMap, stepRaw] using h1
    rw [ωFun, extIcc_of_mem ηStar.1 hy]; exact congrArg (e0 y + ·) hpt
  have hφStar_Icc : ∀ y ∈ Icc (-1 : ℝ) 1, φStar y = resolventR (ωFun ηStar) y := fun y hy ↦
    resolventR_congr_Icc hωStar_Icc hy
  have hmode_ωStar : ∀ y ∈ VerticalDomain.channel.domainSet,
      lamStar * ωStar y + Complex.I * ((y : ℂ) ^ 2) * ωStar y - 2 * Complex.I * φStar y -
        modeLap 1 ωStar y = 0 := fun y hy ↦ by
    rw [VerticalDomain.domainSet_channel] at hy
    have hml_ωStar : modeLap 1 ωStar y = μ0 * e0 y + rhsRaw ηStar y := by
      have hsum : modeLap 1 ωStar y = modeLap 1 e0 y + modeLap 1 (resolventR (rhsRaw ηStar)) y := by
        rw [modeLap_apply, modeLap_apply, modeLap_apply, hωStar_dyy]
        dsimp only [ωStar]; push_cast; ring
      rw [hsum, modeLap_one_e0 y, modeLap_one_resolventR (continuous_rhsRaw ηStar) y]
    rw [hml_ωStar, hωStar_Icc y hy, hφStar_Icc y hy]
    dsimp only [lamStar, ωFun, rhsRaw, forcingF]; ring
  have hmode_ev : IsSingleModeEvolution .channel 1 1 1 ω₁ φ₁ 0 0 0 :=
    isSingleModeEvolution_exp_eig hωStar_reg hφStar_reg
      (fun y ↦ modeLap_one_resolventR hωStar_diff.continuous y) hmode_ωStar
  have hbdry_pos : 0 < VerticalDomain.channel.channelBdrySq (dyFun (φ₁ 0)) := by
    have hφ0_eq : φ₁ 0 = φStar := funext fun y ↦ by simp [φ₁]
    rw [hφ0_eq]
    have hdy_1 :
        dyFun φStar 1 = dyFun (resolventR e0) 1 + dyFun (resolventR (extIcc ηStar.1)) 1 := by
      rw [dyFun_resolventR hωStar_diff.continuous, resolventRDeriv_one_congr_Icc hωStar_Icc,
        ← dyFun_resolventR (continuous_ωFun ηStar)]
      have hadd_res : resolventR (ωFun ηStar) =
          fun y ↦ resolventR e0 y + resolventR (extIcc ηStar.1) y := funext fun y ↦
        resolventR_add continuous_e0 (continuous_extIcc ηStar.1) y
      have h1 := hasDerivAt_resolventR continuous_e0 1
      have h2 := hasDerivAt_resolventR (continuous_extIcc ηStar.1) 1
      have h12 : HasDerivAt (fun y : ℝ ↦ resolventR e0 y + resolventR (extIcc ηStar.1) y)
          (resolventRDeriv e0 1 + resolventRDeriv (extIcc ηStar.1) 1) 1 := h1.add h2
      rw [hadd_res, dyFun_apply, h12.deriv, ← h1.deriv, ← h2.deriv, ← dyFun_apply, ← dyFun_apply]
    have hlow : (44 / 100 : ℝ) < ‖dyFun (resolventR e0) 1‖ := by
      have he0_res_dy : dyFun (resolventR e0) 1 =
          (((Real.pi / 2) / (1 + (Real.pi / 2) ^ 2) : ℝ) : ℂ) := by
        have hfn : resolventR e0 = fun y ↦ μ0⁻¹ * e0 y := funext resolventR_e0_eq
        have hsin : Real.sin (Real.pi / 2 * 1) = 1 := by rw [mul_one, Real.sin_pi_div_two]
        rw [hfn, dyFun_apply, ((hasDerivAt_e0 1).const_mul μ0⁻¹).deriv, hsin]
        dsimp [μ0, μ0Real]; have hden : (1 + (Real.pi / 2) ^ 2 : ℝ) ≠ 0 := by positivity
        push_cast; field_simp
      rw [he0_res_dy, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      have hpi1 : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
      have hpi2 : Real.pi < (3.15 : ℝ) := Real.pi_lt_d2
      have hden : 1 + (Real.pi / 2) ^ 2 < (349 / 100 : ℝ) := by nlinarith
      have hnum : (157 / 100 : ℝ) < Real.pi / 2 := by linarith
      exact lt_trans (by norm_num) (div_lt_div₀ hnum hden.le (by positivity) (by positivity))
    have hupp : ‖dyFun (resolventR (extIcc ηStar.1)) 1‖ < (31 / 100 : ℝ) := by
      let w := resolventR (extIcc ηStar.1)
      have hw_reg := modeProfileRegular_resolventR (continuous_extIcc ηStar.1)
      have hgn := ySupNorm_dyFun_sq_le hw_reg.diff_g hw_reg.diff_dy hw_reg.memLp_dy
        hw_reg.memLp_dyy hw_reg.bdry_zero
      have hor := yNorm_resolventR_le_of_even_orth (continuous_extIcc ηStar.1)
        (orth_even ηStar) (orth_orth ηStar)
      have hc3_sqrt : Real.sqrt c3 < (21 / 100 : ℝ) := by
        rw [Real.sqrt_lt' (by norm_num)]; exact c3_lt_inv23.trans (by norm_num)
      have hy_sq : yNorm .channel (extIcc ηStar.1) ^ 2 ≤ (2 / 9 : ℝ) := by
        rw [sq_yNorm]
        exact (yNormSq_extIcc_le ηStar.1).trans
          (by nlinarith [orth_norm_le ηStar, norm_nonneg ηStar.1])
      have hsup_sq : ySupNorm .channel (dyFun w) ^ 2 < (31 / 100 : ℝ) ^ 2 := by
        have h1 : yNorm .channel (dyFun w) * yNorm .channel (dyyFun w) ≤
            (Real.sqrt c3 * yNorm .channel (extIcc ηStar.1)) * yNorm .channel (extIcc ηStar.1) :=
          mul_le_mul hor.2.1 hor.2.2 (yNorm_nonneg _ _)
            (mul_nonneg (Real.sqrt_nonneg _) (yNorm_nonneg _ _))
        have h2c : 2 * Real.sqrt c3 < 2 * (21 / 100 : ℝ) := by linarith
        have hy_nn : 0 ≤ yNorm .channel (extIcc ηStar.1) ^ 2 := sq_nonneg _
        nlinarith
      have hsup_lt : ySupNorm .channel (dyFun w) < (31 / 100 : ℝ) := by
        rw [← Real.sqrt_sq (ySupNorm_nonneg _ _), ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 31 / 100)]
        exact Real.sqrt_lt_sqrt (sq_nonneg _) hsup_sq
      exact (norm_le_ySupNorm_of_continuous hw_reg.diff_dy.continuous
        (by norm_num : (1 : ℝ) ∈ Icc (-1) 1)).trans_lt hsup_lt
    have hpos_1 : (13 / 100 : ℝ) < ‖dyFun φStar 1‖ := by
      have htri := norm_add_le (dyFun φStar 1) (-dyFun (resolventR (extIcc ηStar.1)) 1)
      rw [show dyFun φStar 1 + -dyFun (resolventR (extIcc ηStar.1)) 1 =
        dyFun (resolventR e0) 1 by rw [hdy_1]; ring, norm_neg] at htri
      linarith
    rw [VerticalDomain.channelBdrySq_channel]
    nlinarith [sq_nonneg ‖dyFun φStar (-1)‖]
  have hderiv_id :
      deriv (fun t ↦ yInnerRe .channel (fun y ↦ Complex.I * (y : ℂ) * ω₁ t y)
        (dyFun (ω₁ t))) 0 =
        yInnerRe .channel (fun y ↦ Complex.I * (y : ℂ) * (lamStar * ωStar y)) (dyFun ωStar) +
          yInnerRe .channel (fun y ↦ Complex.I * (y : ℂ) * ωStar y)
            (dyFun (fun y ↦ lamStar * ωStar y)) := by
    let I0 : ℝ := yInnerRe .channel (fun y ↦ Complex.I * (y : ℂ) * ωStar y) (dyFun ωStar)
    have hfn : (fun t ↦ yInnerRe .channel (fun y ↦ Complex.I * (y : ℂ) * ω₁ t y)
        (dyFun (ω₁ t))) = fun t ↦ Real.exp (2 * lamStar.re * t) * I0 := funext fun t ↦ by
      have hdy_t := dyFun_const_mul hωStar_reg.diff_g (Complex.exp (lamStar * (t : ℂ)))
      have hl_t : (fun y : ℝ ↦ Complex.I * (y : ℂ) * ω₁ t y) =
          fun y : ℝ ↦ Complex.exp (lamStar * (t : ℂ)) * (Complex.I * (y : ℂ) * ωStar y) :=
        funext fun y ↦ by dsimp [ω₁]; ring
      rw [show ω₁ t = fun y ↦ Complex.exp (lamStar * (t : ℂ)) * ωStar y from rfl,
        hdy_t, hl_t, yInnerRe_apply, yInner_const_mul_left, yInner_const_mul_right, ← mul_assoc]
      have hnorm :
          Complex.exp (lamStar * (t : ℂ)) * starRingEnd ℂ (Complex.exp (lamStar * (t : ℂ))) =
            ((Real.exp (2 * lamStar.re * t) : ℝ) : ℂ) := by
        rw [Complex.mul_conj', Complex.norm_exp, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, mul_zero, sub_zero, ← Complex.ofReal_pow, ← Real.exp_nat_mul]
        congr 2; ring
      rw [hnorm, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        ← yInnerRe_apply]
    have hder : HasDerivAt (fun t : ℝ ↦ Real.exp (2 * lamStar.re * t) * I0)
        ((2 * lamStar.re) * I0) 0 := by
      have hlin : HasDerivAt (fun t : ℝ ↦ 2 * lamStar.re * t) (2 * lamStar.re) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul (2 * lamStar.re)
      simpa using (hlin.exp.mul_const I0).congr_deriv (by simp)
    have hinner_sum :
        yInnerRe .channel (fun y ↦ Complex.I * (y : ℂ) * (lamStar * ωStar y)) (dyFun ωStar) +
          yInnerRe .channel (fun y ↦ Complex.I * (y : ℂ) * ωStar y)
            (dyFun (fun y ↦ lamStar * ωStar y)) = (2 * lamStar.re) * I0 := by
      have hdy_lam := dyFun_const_mul hωStar_reg.diff_g lamStar
      have hl_lam : (fun y : ℝ ↦ Complex.I * (y : ℂ) * (lamStar * ωStar y)) =
          fun y : ℝ ↦ lamStar * (Complex.I * (y : ℂ) * ωStar y) := funext fun y ↦ by ring
      rw [hdy_lam, hl_lam, yInnerRe_apply, yInnerRe_apply, yInner_const_mul_left,
        yInner_const_mul_right, ← Complex.add_re, ← add_mul]
      have hconj : lamStar + starRingEnd ℂ lamStar = ((2 * lamStar.re : ℝ) : ℂ) := by
        apply Complex.ext <;> simp; ring
      rw [hconj, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        ← yInnerRe_apply]
    rw [hfn, hder.deriv, hinner_sum]
  have hω0_eq : ω₁ 0 = ωStar := funext fun y ↦ by simp [ω₁]
  have hφ0_eq : φ₁ 0 = φStar := funext fun y ↦ by simp [φ₁]
  have hid := yInnerRe_modeCross_id hωStar_reg hφStar_reg
    (fun y hy ↦ by
      have h := hmode_ev.poisson_eq 0 le_rfl y hy
      rwa [hφ0_eq, hω0_eq] at h)
    hmode_ωStar
  refine ⟨ω₁, φ₁, hmode_ev, hbdry_pos, ?_⟩
  rw [hderiv_id, hω0_eq, hφ0_eq, hid]
  intro heq; linarith [hφ0_eq ▸ hbdry_pos]

end Papers.arxiv_2610_07598
