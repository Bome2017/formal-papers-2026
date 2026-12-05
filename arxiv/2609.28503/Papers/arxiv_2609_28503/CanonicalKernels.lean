module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yan Ru Pei, "Uniform displacement bounds
   and Gibbs limits for periodic one-dimensional Riesz gases", arXiv:2609.28503 (v1),
   https://arxiv.org/abs/2609.28503. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.RandomMeasure.CountingMeasure
public import Mathlib.Probability.Kernel.Composition.Comp
public import Mathlib.Probability.Kernel.Proper
public import Papers.arxiv_2609_28503.RelativePotential

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Probability.Kernel.Integral
import Mathlib.Probability.Kernel.MeasurableIntegral

/-!
# Measurable Exterior Potential and Canonical Gibbs Kernels

Formalization of Section 5.2 and  of Yan Ru Pei
(`arXiv:2609.28503v1`), under standard Lean axioms: measurable partial and limiting exterior
potentials $W_\eta \in C(\overline\Lambda)$, canonical energy,
partition function, inside Gibbs law, resampling kernel
$\gamma_\Lambda$, canonical $\sigma$-algebra $\mathcal C_\Lambda$,
properness, reference-point and cutoff-center invariance, finite
deletion, and nested consistency.
-/

public section

namespace Papers.arxiv_2609_28503

open Filter MeasureTheory Set
open CountingMeasure (dirac)
open scoped BigOperators CompactlySupported ENNReal NNReal ProbabilityTheory Topology

/-! ### 1. Measurable exterior potential $W_{\Lambda, x_*}$ -/

/-- Partial exterior relative potential
$\int_{[-m, m]} \delta(x, x_0; y)\,d\eta(y)$ on `CountingMeasure ℝ`. -/
noncomputable def partialExteriorPotential (a x₀ : ℝ) (m : ℕ) (η : CountingMeasure ℝ) (x : ℝ) :
    ℝ := ∫ y in Icc (-(m : ℝ)) (m : ℝ), deltaLine a x x₀ y ∂(η : Measure ℝ)
theorem partialExteriorPotential_def (a x₀ : ℝ) (m : ℕ) (η : CountingMeasure ℝ) (x : ℝ) :
    partialExteriorPotential a x₀ m η x =
      ∫ y in Icc (-(m : ℝ)) (m : ℝ), deltaLine a x x₀ y ∂(η : Measure ℝ) := by rfl
private lemma cont_deltaLine {a : ℝ} (ha0 : 0 < a) (x x' : ℝ) :
    Continuous fun y : ℝ ↦ deltaLine a x x' y := by
  simp_rw [deltaLine_def, lineKernel_def]; fun_prop (disch := exact Or.inr ha0.le)
private lemma abs_deltaLine {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (x x' y : ℝ) :
    |deltaLine a x x' y| ≤ |x - x'| ^ a := by
  simpa [deltaLine_def, sub_sub_sub_cancel_right] using
    lineKernel_sub_le_abs_rpow ha0 ha1 (x - y) (x' - y)
private lemma int_deltaLine {a : ℝ} (ha0 : 0 < a) (η : CountingMeasure ℝ) (u v x x' : ℝ) :
    IntegrableOn (deltaLine a x x') (Icc u v) (η : Measure ℝ) :=
  (cont_deltaLine ha0 x x').continuousOn.integrableOn_compact isCompact_Icc
theorem partialExteriorPotential_sub_le {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (x₀ : ℝ) (m : ℕ)
    (η : CountingMeasure ℝ) (x x' : ℝ) :
    |partialExteriorPotential a x₀ m η x - partialExteriorPotential a x₀ m η x'| ≤
      |x - x'| ^ a * (η : Measure ℝ).real (Icc (-(m : ℝ)) (m : ℝ)) := by
  rw [partialExteriorPotential_def, partialExteriorPotential_def, ← integral_sub
    (int_deltaLine ha0 η _ _ x x₀) (int_deltaLine ha0 η _ _ x' x₀), setIntegral_congr_fun
    measurableSet_Icc (g := deltaLine a x x') fun y _ ↦ (by simp only [deltaLine_def]; ring),
    ← Real.norm_eq_abs]
  exact norm_setIntegral_le_of_norm_le_const isCompact_Icc.measure_lt_top fun y _ ↦
    Real.norm_eq_abs _ ▸ abs_deltaLine ha0 ha1 x x' y
theorem continuous_partialExteriorPotential {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (x₀ : ℝ) (m : ℕ)
    (η : CountingMeasure ℝ) : Continuous (partialExteriorPotential a x₀ m η) :=
  continuous_iff_continuousAt.mpr fun x ↦ tendsto_iff_norm_sub_tendsto_zero.mpr <| squeeze_zero
    (fun _ ↦ norm_nonneg _) (fun x' ↦ Real.norm_eq_abs _ ▸ partialExteriorPotential_sub_le ha0 ha1
      x₀ m η x' x) (by
        simpa [ha0.ne'] using (((continuous_abs.comp (continuous_sub_right x)).rpow_const fun _ ↦
          Or.inr ha0.le).mul_const _).tendsto x)
theorem measurable_partialExteriorPotential {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (x₀ : ℝ) (m : ℕ)
    (x : ℝ) : Measurable fun η : CountingMeasure ℝ ↦ partialExteriorPotential a x₀ m η x := by
  let J := Icc (-(m + 1 : ℝ)) (m + 1)
  let t (n : ℕ) (y : ℝ) := max 0 (min 1 (1 - (n + 1 : ℝ) * (|y| - m)))
  have ht0 (n : ℕ) y (h : 1 ≤ (n + 1 : ℝ) * (|y| - m)) : t n y = 0 :=
    max_eq_left <| min_le_of_right_le <| sub_nonpos.mpr h
  have htJ (n : ℕ) y (hy : y ∉ J) : t n y = 0 :=
    ht0 n y <| by nlinarith [not_le.mp (mt abs_le.mp hy)]
  let f : ℕ → C_c(ℝ, ℝ) := fun n ↦ ⟨⟨fun y ↦ t n y * deltaLine a x x₀ y,
    (by fun_prop : Continuous (t n)).mul (cont_deltaLine ha0 x x₀)⟩,
    (HasCompactSupport.of_support_subset_isCompact (isCompact_Icc : IsCompact J) fun y hy ↦
      not_not.mp (mt (htJ n y) hy)).mul_right⟩
  refine measurable_of_tendsto_metrizable (f := fun n (η : CountingMeasure ℝ) ↦ ∫ y, f n y
    ∂(η : Measure ℝ)) (fun n ↦ (CountingMeasure.continuous_integral (f n)).measurable)
    (tendsto_pi_nhds.mpr fun η ↦ ?_)
  simp_rw [partialExteriorPotential_def, ← integral_indicator measurableSet_Icc]
  refine tendsto_integral_of_dominated_convergence (J.indicator fun _ ↦ |x - x₀| ^ a)
    (fun n ↦ (f n).continuous.aestronglyMeasurable) ((integrableOn_const
      isCompact_Icc.measure_lt_top.ne).integrable_indicator measurableSet_Icc)
    (fun n ↦ ae_of_all _ fun y ↦ ?_) (ae_of_all _ fun y ↦ ?_)
  · by_cases hy : y ∈ J
    · rw [indicator_of_mem hy, Real.norm_eq_abs]; change |t n y * deltaLine a x x₀ y| ≤ _
      rw [abs_mul, abs_of_nonneg (le_max_left _ _)]; exact (mul_le_of_le_one_left (abs_nonneg _)
        (max_le zero_le_one (min_le_left _ _))).trans (abs_deltaLine ha0 ha1 x x₀ y)
    · rw [indicator_of_notMem hy]; simp [f, htJ n y hy]
  · by_cases hy : y ∈ Icc (-(m : ℝ)) m
    · rw [indicator_of_mem hy]; exact tendsto_const_nhds.congr fun n ↦ by
        simp [f, t, min_eq_left (by nlinarith [abs_le.mpr (mem_Icc.mp hy)] :
          1 ≤ 1 - (n + 1 : ℝ) * (|y| - m))]
    · obtain ⟨N, hN⟩ := exists_nat_gt (1 / (|y| - m)); rw [indicator_of_notMem hy]
      exact tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ mul_eq_zero_of_left (ht0 n y
        <| (div_lt_iff₀ (sub_pos.mpr (not_le.mp (mt abs_le.mp hy)))).mp (hN.trans_le
          (by exact_mod_cast hn.trans (Nat.le_succ _) : (N : ℝ) ≤ n + 1)) |>.le) _
theorem measurable_uncurry_partialExteriorPotential {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (x₀ : ℝ)
    (m : ℕ) :
    Measurable fun p : CountingMeasure ℝ × ℝ ↦ partialExteriorPotential a x₀ m p.1 p.2 := by
  let P := partialExteriorPotential a x₀ m
  let app (k : ℕ) (x : ℝ) : ℝ := (⌊(2 : ℝ) ^ k * x⌋ : ℝ) / (2 : ℝ) ^ k
  refine measurable_of_tendsto_metrizable (f := fun k (p : CountingMeasure ℝ × ℝ) ↦
    P p.1 (app k p.2)) (fun k s hs ↦ ?_) (tendsto_pi_nhds.mpr fun ⟨η, x⟩ ↦ ?_)
  · rw [show (fun p : CountingMeasure ℝ × ℝ ↦ P p.1 (app k p.2)) ⁻¹' s = ⋃ n : ℤ,
        {η | P η ((n : ℝ) / (2 : ℝ) ^ k) ∈ s} ×ˢ {x : ℝ | ⌊(2 : ℝ) ^ k * x⌋ = n} by
      ext ⟨η, x⟩; simp [app]]
    exact .iUnion fun n ↦ (measurable_partialExteriorPotential ha0 ha1 x₀ m _ hs).prod
      ((Int.measurable_floor.comp (measurable_const.mul measurable_id)) (measurableSet_singleton n))
  · refine (continuous_partialExteriorPotential ha0 ha1 x₀ m η).continuousAt.tendsto.comp
      (tendsto_iff_norm_sub_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num : (1 / 2 : ℝ) < 1)))
    let y := (2 : ℝ) ^ k * x; have h2 : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    rw [Real.norm_eq_abs, show app k x - x = ((⌊y⌋ : ℝ) - y) / (2 : ℝ) ^ k by
      dsimp [app, y]; field_simp [h2.ne'], abs_div, abs_of_pos h2, one_div]
    exact (div_le_div_of_nonneg_right (b := 1) (abs_le.mpr ⟨by linarith [Int.lt_floor_add_one y],
      by linarith [Int.floor_le y]⟩) h2.le).trans_eq (by rw [one_div, inv_pow])

/-- Uniform Cauchy convergence set of partial exterior potentials on `Icc b c`. -/
def isConvergentExterior (a b c x₀ : ℝ) : Set (CountingMeasure ℝ) :=
  {η | ∀ k : ℕ, ∃ M : ℕ, ∀ m n : ℕ, M ≤ m → M ≤ n → ∀ q : ℚ, (q : ℝ) ∈ Icc b c →
    |partialExteriorPotential a x₀ m η q - partialExteriorPotential a x₀ n η q| ≤ 1 / (k + 1 : ℝ)}
theorem isConvergentExterior_def (a b c x₀ : ℝ) : isConvergentExterior a b c x₀ =
    {η | ∀ k : ℕ, ∃ M : ℕ, ∀ m n : ℕ, M ≤ m → M ≤ n → ∀ q : ℚ, (q : ℝ) ∈ Icc b c →
      |partialExteriorPotential a x₀ m η q - partialExteriorPotential a x₀ n η q| ≤
        1 / (k + 1 : ℝ)} := by rfl
theorem measurableSet_isConvergentExterior {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (b c x₀ : ℝ) :
    MeasurableSet (isConvergentExterior a b c x₀) := by
  let p := partialExteriorPotential a x₀
  rw [show isConvergentExterior a b c x₀ = ⋂ k : ℕ, ⋃ M : ℕ, ⋂ (m : ℕ) (n : ℕ) (_ : M ≤ m)
      (_ : M ≤ n) (q : ℚ) (_ : (q : ℝ) ∈ Icc b c), {η | |p m η q - p n η q| ≤ 1 / (k + 1 : ℝ)}
      by ext η; rw [isConvergentExterior_def]; simp only [p, mem_iInter, mem_iUnion, mem_ofPred_eq]]
  exact .iInter fun _ ↦ .iUnion fun _ ↦ .iInter fun m ↦ .iInter fun n ↦ .iInter fun _ ↦
    .iInter fun _ ↦ .iInter fun q ↦ .iInter fun _ ↦ measurableSet_le (continuous_abs.measurable.comp
      ((measurable_partialExteriorPotential ha0 ha1 x₀ m q).sub
        (measurable_partialExteriorPotential ha0 ha1 x₀ n q))) measurable_const
theorem mem_isConvergentExterior_iff {a b c x₀ : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hbc : b < c)
    {η : CountingMeasure ℝ} : η ∈ isConvergentExterior a b c x₀ ↔ ∀ ε : ℝ, 0 < ε → ∃ M : ℕ,
      ∀ m n : ℕ, M ≤ m → M ≤ n → ∀ x ∈ Icc b c,
        |partialExteriorPotential a x₀ m η x - partialExteriorPotential a x₀ n η x| ≤ ε := by
  refine ⟨fun hη ε hε ↦ ?_, fun h k ↦ ⟨_, fun m n hm hn q hq ↦
    (h (1 / (k + 1 : ℝ)) (by positivity)).choose_spec m n hm hn q hq⟩⟩
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε; obtain ⟨M, hM⟩ := hη k
  refine ⟨M, fun m n hm hn x hx ↦ le_trans (le_of_forall_pos_le_add fun δ hδ ↦ ?_) hk.le⟩
  obtain ⟨ρ, _, hb⟩ := Metric.continuousWithinAt_iff.mp (((continuous_partialExteriorPotential ha0
    ha1 x₀ m η).sub (continuous_partialExteriorPotential ha0 ha1 x₀ n η)).abs.continuousOn x hx)
    δ hδ
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show max b (x - ρ) < min c (x + ρ) by
    simp only [lt_min_iff, max_lt_iff]
    exact ⟨⟨hbc, by linarith [hx.2]⟩, ⟨by linarith [hx.1], by linarith⟩⟩)
  simp only [max_lt_iff, lt_min_iff] at hq1 hq2
  have hd := hb ⟨hq1.1.le, hq2.1.le⟩ (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
  rw [Real.dist_eq, abs_lt] at hd; dsimp only [Pi.sub_apply] at hd
  linarith [hM m n hm hn q ⟨hq1.1.le, hq2.1.le⟩]

/-- Measurable limiting exterior potential $W_{\Lambda, x_0}(x; \eta)$, set to the uniform limit
on `isConvergentExterior a b c x₀ ×ˢ Icc b c` and `0` outside. -/
noncomputable def canonicalExteriorPotential (a b c x₀ : ℝ) (η : CountingMeasure ℝ) (x : ℝ) :
    ℝ := @ite ℝ (η ∈ isConvergentExterior a b c x₀ ∧ x ∈ Icc b c) (Classical.propDecidable _)
  (limUnder atTop (fun m ↦ partialExteriorPotential a x₀ m η x)) 0
theorem canonicalExteriorPotential_def (a b c x₀ : ℝ) (η : CountingMeasure ℝ) (x : ℝ) :
    canonicalExteriorPotential a b c x₀ η x =
      @ite ℝ (η ∈ isConvergentExterior a b c x₀ ∧ x ∈ Icc b c) (Classical.propDecidable _)
        (limUnder atTop (fun m ↦ partialExteriorPotential a x₀ m η x)) 0 := by rfl
theorem canonicalExteriorPotential_eq_zero_of_notMem {a b c x₀ : ℝ} {η : CountingMeasure ℝ}
    {x : ℝ} (h : ¬ (η ∈ isConvergentExterior a b c x₀ ∧ x ∈ Icc b c)) :
    canonicalExteriorPotential a b c x₀ η x = 0 := by
  rw [canonicalExteriorPotential_def]; split_ifs; rfl
theorem canonicalExteriorPotential_eq_lim {a b c x₀ : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hbc : b < c) {η : CountingMeasure ℝ} (hη : η ∈ isConvergentExterior a b c x₀) :
    TendstoUniformlyOn (fun m ↦ partialExteriorPotential a x₀ m η)
      (canonicalExteriorPotential a b c x₀ η) atTop (Icc b c) := by
  have hc := (mem_isConvergentExterior_iff ha0 ha1 hbc).mp hη
  have hpt x (hx : x ∈ Icc b c) : Tendsto (fun m ↦ partialExteriorPotential a x₀ m η x) atTop
      (𝓝 (canonicalExteriorPotential a b c x₀ η x)) := by
    obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun ε hε ↦ by
      obtain ⟨M, hM⟩ := hc (ε / 2) (half_pos hε); exact ⟨M, fun m hm n hn ↦
        Real.dist_eq _ _ ▸ (hM m n hm hn x hx).trans_lt (half_lt_self hε)⟩)
    rw [canonicalExteriorPotential_def]; split_ifs with h'
    exacts [hL.limUnder_eq ▸ hL, absurd ⟨hη, hx⟩ h']
  rw [Metric.tendstoUniformlyOn_iff]; intro ε hε; obtain ⟨M, hM⟩ := hc (ε / 2) (half_pos hε)
  filter_upwards [eventually_ge_atTop M] with m hm x hx; rw [Real.dist_eq]
  exact (le_of_tendsto (((hpt x hx).sub tendsto_const_nhds).abs)
    (eventually_atTop.mpr ⟨M, fun n hn ↦ hM n m hn hm x hx⟩)).trans_lt (half_lt_self hε)
theorem mem_isConvergentExterior_of_tendstoUniformlyOn {a b c x₀ : ℝ} (ha0 : 0 < a)
    (ha1 : a < 1) (hbc : b < c) {η : CountingMeasure ℝ} {W : ℝ → ℝ}
    (hW : TendstoUniformlyOn (fun m ↦ partialExteriorPotential a x₀ m η) W atTop (Icc b c)) :
    η ∈ isConvergentExterior a b c x₀ := by
  rw [mem_isConvergentExterior_iff ha0 ha1 hbc]; intro ε hε; obtain ⟨M, hM⟩ := eventually_atTop.mp
    (Metric.tendstoUniformlyOn_iff.mp hW (ε / 2) (half_pos hε))
  refine ⟨M, fun m n hm hn x hx ↦ (abs_sub_le _ (W x) _).trans ?_⟩
  have h1 := Real.dist_eq _ _ ▸ hM m hm x hx; have h2 := Real.dist_eq _ _ ▸ hM n hn x hx
  rw [abs_sub_comm (W x)] at h1; linarith
theorem canonicalExteriorPotential_eq_of_tendstoUniformlyOn {a b c x₀ : ℝ} (ha0 : 0 < a)
    (ha1 : a < 1) (hbc : b < c) {η : CountingMeasure ℝ} {W : ℝ → ℝ}
    (hW : TendstoUniformlyOn (fun m ↦ partialExteriorPotential a x₀ m η) W atTop (Icc b c))
    {x : ℝ} (hx : x ∈ Icc b c) : canonicalExteriorPotential a b c x₀ η x = W x :=
  tendsto_nhds_unique ((canonicalExteriorPotential_eq_lim ha0 ha1 hbc
    (mem_isConvergentExterior_of_tendstoUniformlyOn ha0 ha1 hbc hW)).tendsto_at hx)
    (hW.tendsto_at hx)
theorem continuousOn_canonicalExteriorPotential {a b c x₀ : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hbc : b < c) (η : CountingMeasure ℝ) :
    ContinuousOn (canonicalExteriorPotential a b c x₀ η) (Icc b c) := by
  by_cases hη : η ∈ isConvergentExterior a b c x₀
  · exact (canonicalExteriorPotential_eq_lim ha0 ha1 hbc hη).continuousOn (Frequently.of_forall
      fun m ↦ (continuous_partialExteriorPotential ha0 ha1 x₀ m η).continuousOn)
  · exact continuousOn_const.congr fun x _ ↦
      canonicalExteriorPotential_eq_zero_of_notMem fun h ↦ hη h.1
theorem measurable_canonicalExteriorPotential {a b c x₀ : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hbc : b < c) :
    Measurable fun p : CountingMeasure ℝ × ℝ ↦ canonicalExteriorPotential a b c x₀ p.1 p.2 := by
  classical
  let s := (isConvergentExterior a b c x₀) ×ˢ (Icc b c)
  refine measurable_of_tendsto_metrizable (f := fun m p ↦ if p ∈ s then
      partialExteriorPotential a x₀ m p.1 p.2 else 0) (fun m ↦ .ite
      ((measurableSet_isConvergentExterior ha0 ha1 b c x₀).prod measurableSet_Icc)
      (measurable_uncurry_partialExteriorPotential ha0 ha1 x₀ m) measurable_const)
    (tendsto_pi_nhds.mpr fun ⟨η, x⟩ ↦ ?_)
  by_cases hp : (η, x) ∈ s
  · exact ((canonicalExteriorPotential_eq_lim ha0 ha1 hbc hp.1).tendsto_at hp.2).congr'
      (Eventually.of_forall fun m ↦ (ite_eq_left_iff.mpr fun h ↦ absurd hp h).symm)
  · rw [canonicalExteriorPotential_eq_zero_of_notMem hp]; exact tendsto_const_nhds.congr'
      (Eventually.of_forall fun m ↦ (ite_eq_right_iff.mpr fun h ↦ absurd h hp).symm)
theorem measurable_canonicalExteriorPotential_apply {a b c x₀ : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hbc : b < c) (x : ℝ) :
    Measurable fun η : CountingMeasure ℝ ↦ canonicalExteriorPotential a b c x₀ η x :=
  (measurable_canonicalExteriorPotential (x₀ := x₀) ha0 ha1 hbc).comp measurable_prodMk_right
theorem measurable_canonicalExteriorPotential_subtype {a b c x₀ : ℝ} (ha0 : 0 < a)
    (ha1 : a < 1) (hbc : b < c) : Measurable fun p : CountingMeasure ℝ × Icc b c ↦
      canonicalExteriorPotential a b c x₀ p.1 p.2.1 :=
  (measurable_canonicalExteriorPotential (x₀ := x₀) ha0 ha1 hbc).comp
    (measurable_id.prodMap measurable_subtype_coe)

/-! ### 2. Canonical energy, partition function, inside law, and resampling kernel -/

/-- Open canonical box $\Lambda^k = (b, c)^k \subset \mathbb{R}^k$. -/
def canonicalBox (b c : ℝ) (k : ℕ) : Set (Fin k → ℝ) := Set.univ.pi (fun _ : Fin k ↦ Ioo b c)
theorem canonicalBox_def (b c : ℝ) (k : ℕ) :
    canonicalBox b c k = Set.univ.pi (fun _ : Fin k ↦ Ioo b c) := by rfl
@[simp] theorem mem_canonicalBox {b c : ℝ} {k : ℕ} {x : Fin k → ℝ} :
    x ∈ canonicalBox b c k ↔ ∀ i : Fin k, x i ∈ Ioo b c := by simp [canonicalBox_def]
theorem measurableSet_canonicalBox (b c : ℝ) (k : ℕ) : MeasurableSet (canonicalBox b c k) :=
  MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo
theorem volume_canonicalBox {b c : ℝ} (hbc : b ≤ c) (k : ℕ) :
    volume (canonicalBox b c k) = ENNReal.ofReal ((c - b) ^ k) := by
  rw [canonicalBox_def, volume_pi_pi]
  simp [Real.volume_Ioo, ENNReal.ofReal_pow (sub_nonneg.mpr hbc)]

/-- Canonical energy $E_{\Lambda, k}(x; W) = \sum_{i < j} g(x_i - x_j) + \sum_{i = 1}^k W(x_i)$
(`eq:canonical-energy`). -/
noncomputable def canonicalEnergy (a : ℝ) (k : ℕ) (W : ℝ → ℝ) (x : Fin k → ℝ) : ℝ :=
  (∑ i : Fin k, ∑ j : Fin k, if i < j then lineKernel a (x i - x j) else 0) + ∑ i : Fin k, W (x i)
theorem canonicalEnergy_def (a : ℝ) (k : ℕ) (W : ℝ → ℝ) (x : Fin k → ℝ) :
    canonicalEnergy a k W x = (∑ i : Fin k, ∑ j : Fin k,
      if i < j then lineKernel a (x i - x j) else 0) + ∑ i : Fin k, W (x i) := by rfl
private lemma cont_pairTerm {a : ℝ} (ha0 : 0 < a) (k : ℕ) (i j : Fin k) :
    Continuous fun x : Fin k → ℝ ↦ if i < j then lineKernel a (x i - x j) else 0 := by
  by_cases h : i < j
  · simp only [h, ↓reduceIte, lineKernel_def]; fun_prop (disch := exact Or.inr ha0.le)
  · simp only [h, ↓reduceIte, continuous_const]
theorem continuousOn_canonicalEnergy {a b c : ℝ} (ha0 : 0 < a) (k : ℕ) {W : ℝ → ℝ}
    (hW : ContinuousOn W (Icc b c)) :
    ContinuousOn (canonicalEnergy a k W) (Set.univ.pi (fun _ : Fin k ↦ Icc b c)) :=
  (funext (canonicalEnergy_def a k W)) ▸ ((continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _
    fun j _ ↦ cont_pairTerm ha0 k i j).continuousOn.add (continuousOn_finsetSum _ fun i _ ↦
      hW.comp (continuous_apply i).continuousOn fun _ hx ↦ hx i (mem_univ i)))

/-- Unnormalized canonical Boltzmann weight $\exp(-\beta E_{\Lambda, k}(x; W))$. -/
noncomputable def canonicalInsideWeight (a β : ℝ) (k : ℕ) (W : ℝ → ℝ) (x : Fin k → ℝ) : ℝ :=
  Real.exp (-β * canonicalEnergy a k W x)
theorem canonicalInsideWeight_def (a β : ℝ) (k : ℕ) (W : ℝ → ℝ) (x : Fin k → ℝ) :
    canonicalInsideWeight a β k W x = Real.exp (-β * canonicalEnergy a k W x) := by rfl
private lemma meas_weight {a β : ℝ} (ha0 : 0 < a) (k : ℕ) {W : ℝ → ℝ} (hW : Measurable W) :
    Measurable (canonicalInsideWeight a β k W) := by
  rw [funext (canonicalInsideWeight_def a β k W)]; simp_rw [canonicalEnergy_def]
  exact Real.measurable_exp.comp (measurable_const.mul ((Finset.measurable_sum _ fun i _ ↦
    Finset.measurable_sum _ fun j _ ↦ (cont_pairTerm ha0 k i j).measurable).add
      (Finset.measurable_sum _ fun i _ ↦ hW.comp (measurable_pi_apply i))))
private lemma meas_dens {a β b c : ℝ} (ha0 : 0 < a) (k : ℕ) {W : ℝ → ℝ}
    (hW : ContinuousOn W (Icc b c)) (Z : ℝ) : Measurable fun x ↦
      ENNReal.ofReal (canonicalInsideWeight a β k ((Icc b c).indicator W) x / Z) :=
  ((meas_weight ha0 k ((show (Icc b c).indicator W = (Icc b c).piecewise W 0 by ext; simp
    [Set.piecewise, Set.indicator]) ▸ hW.measurable_piecewise continuousOn_const
    measurableSet_Icc)).div_const Z).ennreal_ofReal

/-- Canonical inside partition function $Z_{\Lambda, k}(W) = \int_{\Lambda^k} e^{-\beta E}\,dx$.
-/
noncomputable def canonicalPartitionFn (a β b c : ℝ) (k : ℕ) (W : ℝ → ℝ) : ℝ :=
  ∫ x in canonicalBox b c k, canonicalInsideWeight a β k W x
theorem canonicalPartitionFn_def (a β b c : ℝ) (k : ℕ) (W : ℝ → ℝ) :
    canonicalPartitionFn a β b c k W =
      ∫ x in canonicalBox b c k, canonicalInsideWeight a β k W x := by rfl
theorem canonicalPartitionFn_zero (a β b c : ℝ) (hbc : b ≤ c) (W : ℝ → ℝ) :
    canonicalPartitionFn a β b c 0 W = 1 := by
  rw [canonicalPartitionFn_def, setIntegral_congr_fun (measurableSet_canonicalBox b c 0)
    (g := fun _ ↦ 1) fun _ _ ↦ by rw [canonicalInsideWeight_def, canonicalEnergy_def]; simp,
    setIntegral_const, smul_eq_mul, mul_one, measureReal_def, volume_canonicalBox hbc 0]; simp
private lemma energy_ind {a b c : ℝ} {k : ℕ} {W : ℝ → ℝ} {x : Fin k → ℝ}
    (hx : x ∈ canonicalBox b c k) :
    canonicalEnergy a k ((Icc b c).indicator W) x = canonicalEnergy a k W x := by
  rw [canonicalEnergy_def, canonicalEnergy_def, Finset.sum_congr rfl fun i _ ↦
    indicator_of_mem (Ioo_subset_Icc_self (mem_canonicalBox.mp hx i)) W]
private lemma weight_ind {a β b c : ℝ} {k : ℕ} {W : ℝ → ℝ} {x : Fin k → ℝ}
    (hx : x ∈ canonicalBox b c k) :
    canonicalInsideWeight a β k ((Icc b c).indicator W) x =
      canonicalInsideWeight a β k W x := by
  simp only [canonicalInsideWeight_def, energy_ind hx]
theorem integrableOn_canonicalInsideWeight (a β b c : ℝ) (ha0 : 0 < a) (k : ℕ) {W : ℝ → ℝ}
    (hW : ContinuousOn W (Icc b c)) :
    IntegrableOn (canonicalInsideWeight a β k W) (canonicalBox b c k) :=
  ((Real.continuous_exp.continuousOn.comp (continuousOn_const.mul
    (continuousOn_canonicalEnergy ha0 k hW)) (mapsTo_univ _ _)).congr fun x _ ↦
      (canonicalInsideWeight_def a β k W x).symm).integrableOn_compact
    (isCompact_univ_pi fun _ ↦ isCompact_Icc) |>.mono_set
    (Set.pi_mono fun _ _ ↦ Ioo_subset_Icc_self)
theorem canonicalPartitionFn_pos {a β b c : ℝ} (ha0 : 0 < a) (hbc : b < c) (k : ℕ) {W : ℝ → ℝ}
    (hW : ContinuousOn W (Icc b c)) : 0 < canonicalPartitionFn a β b c k W := by
  rw [canonicalPartitionFn_def, setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun _ ↦
      canonicalInsideWeight_def a β k W _ ▸ (Real.exp_pos _).le)
    (integrableOn_canonicalInsideWeight a β b c ha0 k hW), show Function.support
      (canonicalInsideWeight a β k W) = Set.univ from Set.eq_univ_iff_forall.mpr fun _ ↦ by
      rw [Function.mem_support, canonicalInsideWeight_def]; exact (Real.exp_pos _).ne',
    univ_inter, volume_canonicalBox hbc.le k, ENNReal.ofReal_pos]
  exact pow_pos (sub_pos.mpr hbc) k

/-- Normalized canonical inside Gibbs law on $\Lambda^k$ for
an arbitrary potential $W$. -/
noncomputable def canonicalGibbsInsideLaw (a β b c : ℝ) (k : ℕ) (W : ℝ → ℝ) :
    Measure (Fin k → ℝ) := (volume.restrict (canonicalBox b c k)).withDensity fun x ↦
  ENNReal.ofReal (canonicalInsideWeight a β k ((Icc b c).indicator W) x /
    canonicalPartitionFn a β b c k W)
theorem canonicalGibbsInsideLaw_def (a β b c : ℝ) (k : ℕ) (W : ℝ → ℝ) :
    canonicalGibbsInsideLaw a β b c k W = (volume.restrict (canonicalBox b c k)).withDensity
      (fun x ↦ ENNReal.ofReal (canonicalInsideWeight a β k ((Icc b c).indicator W) x /
        canonicalPartitionFn a β b c k W)) := by rfl
private lemma gibbsLaw_aux {a β b c : ℝ} (ha0 : 0 < a) (hbc : b < c) (k : ℕ) {W : ℝ → ℝ}
    (hW : ContinuousOn W (Icc b c)) : IsProbabilityMeasure (canonicalGibbsInsideLaw a β b c k W) ∧
      ∀ f : (Fin k → ℝ) → ℝ, ∫ x, f x ∂(canonicalGibbsInsideLaw a β b c k W) =
        (canonicalPartitionFn a β b c k W)⁻¹ *
          ∫ x in canonicalBox b c k, canonicalInsideWeight a β k W x * f x := by
  let Z := canonicalPartitionFn a β b c k W
  have hZ := canonicalPartitionFn_pos (β := β) ha0 hbc k hW
  have hw := (integrableOn_canonicalInsideWeight a β b c ha0 k hW).congr_fun
    (fun _ hx ↦ (weight_ind hx).symm) (measurableSet_canonicalBox b c k)
  rw [canonicalGibbsInsideLaw_def]; refine ⟨⟨?_⟩, fun f ↦ ?_⟩
  · rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (hw.div_const Z) (ae_of_all _ fun _ ↦
        div_nonneg (Real.exp_pos _).le hZ.le), integral_div, setIntegral_congr_fun
        (measurableSet_canonicalBox b c k) fun _ hx ↦ weight_ind hx]
    change ENNReal.ofReal (Z / Z) = 1; rw [div_self hZ.ne', ENNReal.ofReal_one]
  · rw [integral_withDensity_eq_integral_toReal_smul (meas_dens ha0 k hW Z)
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top), ← integral_const_mul]
    refine setIntegral_congr_fun (measurableSet_canonicalBox b c k) fun x hx ↦ ?_
    rw [weight_ind hx, ENNReal.toReal_ofReal (div_nonneg (canonicalInsideWeight_def a β k W x ▸
      (Real.exp_pos _).le) hZ.le), smul_eq_mul, div_eq_inv_mul, mul_assoc]
theorem isProbabilityMeasure_canonicalGibbsInsideLaw {a β b c : ℝ} (ha0 : 0 < a) (hbc : b < c)
    (k : ℕ) {W : ℝ → ℝ} (hW : ContinuousOn W (Icc b c)) :
    IsProbabilityMeasure (canonicalGibbsInsideLaw a β b c k W) := (gibbsLaw_aux ha0 hbc k hW).1
theorem integral_canonicalGibbsInsideLaw {a β b c : ℝ} (ha0 : 0 < a) (hbc : b < c) (k : ℕ)
    {W : ℝ → ℝ} (hW : ContinuousOn W (Icc b c)) (f : (Fin k → ℝ) → ℝ) :
    ∫ x, f x ∂(canonicalGibbsInsideLaw a β b c k W) = (canonicalPartitionFn a β b c k W)⁻¹ *
      ∫ x in canonicalBox b c k, canonicalInsideWeight a β k W x * f x :=
  (gibbsLaw_aux ha0 hbc k hW).2 f
private lemma lint_insideLaw {a β b c : ℝ} (ha0 : 0 < a) (hbc : b < c) (k : ℕ) {W : ℝ → ℝ}
    (hW : ContinuousOn W (Icc b c)) {f : (Fin k → ℝ) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂(canonicalGibbsInsideLaw a β b c k W) =
      (ENNReal.ofReal (canonicalPartitionFn a β b c k W))⁻¹ *
        ∫⁻ x in canonicalBox b c k, ENNReal.ofReal (canonicalInsideWeight a β k W x) * f x := by
  let Z := canonicalPartitionFn a β b c k W
  have hZ := canonicalPartitionFn_pos (β := β) ha0 hbc k hW
  rw [canonicalGibbsInsideLaw_def, lintegral_withDensity_eq_lintegral_mul _ (meas_dens ha0 k hW _)
    hf]; dsimp only [Pi.mul_apply]
  rw [setLIntegral_congr_fun (measurableSet_canonicalBox b c k) (g := fun x ↦
      (ENNReal.ofReal Z)⁻¹ * (ENNReal.ofReal (canonicalInsideWeight a β k W x) * f x))
      fun x hx ↦ by
      rw [weight_ind hx, div_eq_inv_mul, ENNReal.ofReal_mul (inv_nonneg.mpr hZ.le),
        ENNReal.ofReal_inv_of_pos hZ, mul_assoc],
    lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hZ).ne')]

/-- Canonical inside Gibbs law on $\Lambda^k$ for exterior configuration $\eta$. -/
noncomputable def canonicalInsideLaw (a β b c x₀ : ℝ) (k : ℕ) (η : CountingMeasure ℝ) :
    Measure (Fin k → ℝ) :=
  canonicalGibbsInsideLaw a β b c k (canonicalExteriorPotential a b c x₀ η)
theorem canonicalInsideLaw_def (a β b c x₀ : ℝ) (k : ℕ) (η : CountingMeasure ℝ) :
    canonicalInsideLaw a β b c x₀ k η =
      canonicalGibbsInsideLaw a β b c k (canonicalExteriorPotential a b c x₀ η) := by rfl
theorem isProbabilityMeasure_canonicalInsideLaw {a β b c x₀ : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hbc : b < c) (k : ℕ) (η : CountingMeasure ℝ) :
    IsProbabilityMeasure (canonicalInsideLaw a β b c x₀ k η) :=
  isProbabilityMeasure_canonicalGibbsInsideLaw ha0 hbc k
    (continuousOn_canonicalExteriorPotential ha0 ha1 hbc η)
theorem integral_canonicalInsideLaw {a β b c x₀ : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hbc : b < c)
    (k : ℕ) (η : CountingMeasure ℝ) (f : (Fin k → ℝ) → ℝ) :
    ∫ x, f x ∂(canonicalInsideLaw a β b c x₀ k η) =
      (canonicalPartitionFn a β b c k (canonicalExteriorPotential a b c x₀ η))⁻¹ *
        ∫ x in canonicalBox b c k,
          canonicalInsideWeight a β k (canonicalExteriorPotential a b c x₀ η) x * f x :=
  integral_canonicalGibbsInsideLaw ha0 hbc k
    (continuousOn_canonicalExteriorPotential ha0 ha1 hbc η) f

/-- Local replacement map $T_\Lambda(\omega, x) = \omega|_{\Lambda^c} + \sum_{i=1}^k \delta_{x_i}$
for resampling $k$ particles inside $\Lambda = (b, c)$. -/
noncomputable def resampleMap (b c : ℝ) (k : ℕ) (ω : CountingMeasure ℝ) (x : Fin k → ℝ) :
    CountingMeasure ℝ := ω.restrict (Ioo b c)ᶜ + ∑ i : Fin k, CountingMeasure.dirac (x i)
theorem resampleMap_def (b c : ℝ) (k : ℕ) (ω : CountingMeasure ℝ) (x : Fin k → ℝ) :
    resampleMap b c k ω x =
      ω.restrict (Ioo b c)ᶜ + ∑ i : Fin k, CountingMeasure.dirac (x i) := by rfl
private lemma cont_dirac : Continuous (dirac : ℝ → CountingMeasure ℝ) :=
  continuous_iff_continuousAt.mpr fun x ↦ CountingMeasure.tendsto_iff_forall_integral_tendsto.mpr
    fun f ↦ by simpa [CountingMeasure.toMeasure_dirac] using f.continuous.tendsto x
theorem measurable_resampleMap (b c : ℝ) (k : ℕ) :
    Measurable fun p : CountingMeasure ℝ × (Fin k → ℝ) ↦ resampleMap b c k p.1 p.2 :=
  (funext fun p : CountingMeasure ℝ × (Fin k → ℝ) ↦ resampleMap_def b c k p.1 p.2) ▸
    ((CountingMeasure.measurable_restrict measurableSet_Ioo.compl).comp measurable_fst).add
      (Finset.measurable_sum _ fun i _ ↦ cont_dirac.measurable.comp
        ((measurable_pi_apply i).comp measurable_snd))
private lemma meas_res (b c : ℝ) (k : ℕ) (ω : CountingMeasure ℝ) :
    Measurable (resampleMap b c k ω) := (measurable_resampleMap b c k).comp measurable_prodMk_left
private lemma res_add_dirac {b c : ℝ} {k : ℕ} {η : CountingMeasure ℝ}
    (hη0 : (η : Measure ℝ) (Ioo b c) = 0) {x : Fin k → ℝ} (hx : x ∈ canonicalBox b c k) :
    (η + ∑ i : Fin k, dirac (x i)).restrict (Ioo b c)ᶜ = η := by
  apply CountingMeasure.toMeasure_injective
  rw [CountingMeasure.toMeasure_restrict, CountingMeasure.toMeasure_add,
    CountingMeasure.toMeasure_sum, Measure.restrict_add, Measure.restrict_eq_self_of_ae_mem
      (ae_iff.mpr (by rw [show {a : ℝ | a ∉ (Ioo b c)ᶜ} = Ioo b c by ext; simp]; exact hη0)),
    Measure.restrict_eq_zero.mpr ?_, add_zero]
  rw [sum_apply]; exact Finset.sum_eq_zero fun i _ ↦ by
    rw [CountingMeasure.toMeasure_dirac, Measure.dirac_apply' _ measurableSet_Ioo.compl]
    exact indicator_of_notMem (not_not.mpr (mem_canonicalBox.mp hx i)) (1 : ℝ → ℝ≥0∞)
private lemma countNat_Ioo_cast (η : CountingMeasure ℝ) (u v : ℝ) :
    ((η.countNat (Ioo u v) : ℕ) : ℝ≥0∞) = (η : Measure ℝ) (Ioo u v) :=
  CountingMeasure.natCast_countNat_eq_measure_of_isCompact_closure
    measurableSet_Ioo isCompact_closure_Ioo
private lemma cnt_add_dirac {b c : ℝ} {k : ℕ} {η : CountingMeasure ℝ}
    (hη0 : (η : Measure ℝ) (Ioo b c) = 0) {x : Fin k → ℝ} (hx : x ∈ canonicalBox b c k) :
    (η + ∑ i : Fin k, dirac (x i)).countNat (Ioo b c) = k := by
  have hm : ((η + ∑ i : Fin k, dirac (x i) : CountingMeasure ℝ) : Measure ℝ) (Ioo b c) = k := by
    rw [CountingMeasure.toMeasure_add, CountingMeasure.toMeasure_sum, add_apply, hη0, zero_add,
      sum_apply]; simp [CountingMeasure.toMeasure_dirac, Measure.dirac_apply' _ measurableSet_Ioo,
        fun i ↦ indicator_of_mem (mem_canonicalBox.mp hx i) (1 : ℝ → ℝ≥0∞)]
  exact_mod_cast (countNat_Ioo_cast _ b c).trans hm
private lemma res_Ioo_zero (ω : CountingMeasure ℝ) (b c : ℝ) :
    ((ω.restrict (Ioo b c)ᶜ : CountingMeasure ℝ) : Measure ℝ) (Ioo b c) = 0 := by
  rw [CountingMeasure.toMeasure_restrict, Measure.restrict_apply measurableSet_Ioo,
    inter_compl_self, measure_empty]
theorem resampleMap_restrict_compl {b c : ℝ} {k : ℕ} (ω : CountingMeasure ℝ) {x : Fin k → ℝ}
    (hx : x ∈ canonicalBox b c k) :
    (resampleMap b c k ω x).restrict (Ioo b c)ᶜ = ω.restrict (Ioo b c)ᶜ :=
  res_add_dirac (res_Ioo_zero ω b c) hx
theorem resampleMap_countNat {b c : ℝ} {k : ℕ} (ω : CountingMeasure ℝ) {x : Fin k → ℝ}
    (hx : x ∈ canonicalBox b c k) : (resampleMap b c k ω x).countNat (Ioo b c) = k :=
  cnt_add_dirac (res_Ioo_zero ω b c) hx
private lemma meas_nat {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {g : α → ℕ}
    (hg : Measurable g) {f : ℕ → α → β} (hf : ∀ k, Measurable (f k)) :
    Measurable fun a ↦ f (g a) a := fun s hs ↦ by
  rw [show (fun a ↦ f (g a) a) ⁻¹' s = ⋃ k : ℕ, {a | g a = k} ∩ {a | f k a ∈ s} by ext a; simp]
  exact .iUnion fun k ↦ (hg (measurableSet_singleton k)).inter (hf k hs)
private lemma law_zero_map {a β b c x₀ : ℝ} (hbc : b ≤ c) (ω : CountingMeasure ℝ) :
    (canonicalInsideLaw a β b c x₀ 0 (ω.restrict (Ioo b c)ᶜ)).map (resampleMap b c 0 ω) =
      Measure.dirac (ω.restrict (Ioo b c)ᶜ) := by
  have hbox : canonicalBox b c 0 = Set.univ := by ext x; simp [canonicalBox_def]
  rw [show resampleMap b c 0 ω = fun _ ↦ ω.restrict (Ioo b c)ᶜ from funext fun _ ↦ by
      rw [resampleMap_def, Finset.univ_eq_empty, Finset.sum_empty, add_zero],
    canonicalInsideLaw_def, canonicalGibbsInsideLaw_def, canonicalPartitionFn_zero a β b c hbc,
    show (fun x : Fin 0 → ℝ ↦ ENNReal.ofReal (canonicalInsideWeight a β 0 ((Icc b c).indicator
      (canonicalExteriorPotential a b c x₀ (ω.restrict (Ioo b c)ᶜ))) x / 1)) = 1 from
      funext fun _ ↦ by rw [canonicalInsideWeight_def, canonicalEnergy_def]; simp,
    hbox, Measure.restrict_univ, withDensity_one, Measure.map_const, ← hbox,
    volume_canonicalBox hbc 0]; simp
private lemma meas_extWeight {a β b c x₀ : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hbc : b < c) (k : ℕ) :
    Measurable fun p : CountingMeasure ℝ × (Fin k → ℝ) ↦
      ENNReal.ofReal (canonicalInsideWeight a β k (canonicalExteriorPotential a b c x₀ p.1) p.2) :=
  by
  simp_rw [canonicalInsideWeight_def, canonicalEnergy_def]
  exact (Real.measurable_exp.comp (measurable_const.mul ((Finset.measurable_sum _ fun i _ ↦
    Finset.measurable_sum _ fun j _ ↦ (cont_pairTerm ha0 k i j).measurable.comp
      measurable_snd).add (Finset.measurable_sum _ fun i _ ↦
    (measurable_canonicalExteriorPotential (x₀ := x₀) ha0 ha1 hbc).comp
      (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)))))).ennreal_ofReal
private noncomputable def sectorMeas (a β b c x₀ : ℝ) (k : ℕ) (η : CountingMeasure ℝ) :
    Measure (CountingMeasure ℝ) :=
  (canonicalInsideLaw a β b c x₀ k η).map (fun x ↦ η + ∑ i : Fin k, dirac (x i))
private lemma meas_sectorMeas {a β b c x₀ : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hbc : b < c) (k : ℕ) :
    Measurable (sectorMeas a β b c x₀ k) := by
  let κ : ProbabilityTheory.Kernel (CountingMeasure ℝ) (Fin k → ℝ) :=
    ProbabilityTheory.Kernel.const _ (volume.restrict (canonicalBox b c k))
  let W := canonicalExteriorPotential a b c x₀
  let Z η := ENNReal.ofReal (canonicalPartitionFn a β b c k (W η))
  let w (p : CountingMeasure ℝ × (Fin k → ℝ)) :=
    ENNReal.ofReal (canonicalInsideWeight a β k (W p.1) p.2)
  have hw : Measurable w := meas_extWeight ha0 ha1 hbc k
  have hZ : Measurable Z := (funext fun η ↦ by
    dsimp only [Z]; rw [ProbabilityTheory.Kernel.const_apply, canonicalPartitionFn_def,
      ofReal_integral_eq_lintegral_ofReal (integrableOn_canonicalInsideWeight a β b c ha0 k
        (continuousOn_canonicalExteriorPotential ha0 ha1 hbc η))
        (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)] :
    Z = fun η ↦ ∫⁻ x, w (η, x) ∂κ η) ▸ Measurable.lintegral_kernel_prod_right' hw
  let addFn (p : CountingMeasure ℝ × (Fin k → ℝ)) := p.1 + ∑ i : Fin k, dirac (p.2 i)
  have hadd : Measurable addFn := measurable_fst.add (Finset.measurable_sum _ fun i _ ↦
    cont_dirac.measurable.comp ((measurable_pi_apply i).comp measurable_snd))
  refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
  rw [show (fun η ↦ sectorMeas a β b c x₀ k η s) = fun η ↦ (Z η)⁻¹ *
      ∫⁻ x, w (η, x) * s.indicator 1 (addFn (η, x)) ∂κ η from funext fun η ↦ by
    have hadd_η : Measurable fun x ↦ addFn (η, x) := hadd.comp measurable_prodMk_left
    rw [sectorMeas, Measure.map_apply hadd_η hs, ← lintegral_indicator_one (hadd_η hs),
      canonicalInsideLaw_def, lint_insideLaw ha0 hbc k
        (continuousOn_canonicalExteriorPotential ha0 ha1 hbc η)
        (measurable_one.indicator (hadd_η hs))]; rfl]
  exact hZ.inv.mul (Measurable.lintegral_kernel_prod_right'
    (hw.mul ((measurable_one.indicator hs).comp hadd)))

/-- Canonical Gibbs resampling Markov kernel $\gamma_\Lambda$ on `CountingMeasure ℝ` for
$\Lambda = (b, c)$. -/
noncomputable def canonicalGibbsKernel (a β b c x₀ : ℝ) (ha0 : 0 < a) (ha1 : a < 1)
    (hbc : b < c) : ProbabilityTheory.Kernel (CountingMeasure ℝ) (CountingMeasure ℝ) where
  toFun ω := let k := ω.countNat (Ioo b c); if k = 0 then Measure.dirac (ω.restrict (Ioo b c)ᶜ)
    else (canonicalInsideLaw a β b c x₀ k (ω.restrict (Ioo b c)ᶜ)).map (resampleMap b c k ω)
  measurable' := (funext fun ω ↦ by
    dsimp only; split_ifs with hk
    · rw [hk, ← law_zero_map hbc.le ω, sectorMeas, funext (resampleMap_def b c 0 ω)]
    · rw [sectorMeas, funext (resampleMap_def b c _ ω)] :
    (fun ω : CountingMeasure ℝ ↦ let k := ω.countNat (Ioo b c)
      if k = 0 then Measure.dirac (ω.restrict (Ioo b c)ᶜ)
      else (canonicalInsideLaw a β b c x₀ k (ω.restrict (Ioo b c)ᶜ)).map
        (resampleMap b c k ω)) =
      fun ω ↦ sectorMeas a β b c x₀ (ω.countNat (Ioo b c)) (ω.restrict (Ioo b c)ᶜ)) ▸ meas_nat
    (CountingMeasure.measurable_countNat measurableSet_Ioo) fun k ↦ (meas_sectorMeas ha0 ha1 hbc
      k).comp (CountingMeasure.measurable_restrict measurableSet_Ioo.compl)
theorem canonicalGibbsKernel_def (a β b c x₀ : ℝ) (ha0 : 0 < a) (ha1 : a < 1) (hbc : b < c)
    (ω : CountingMeasure ℝ) : canonicalGibbsKernel a β b c x₀ ha0 ha1 hbc ω =
      let k := ω.countNat (Ioo b c)
      if k = 0 then Measure.dirac (ω.restrict (Ioo b c)ᶜ)
      else (canonicalInsideLaw a β b c x₀ k (ω.restrict (Ioo b c)ᶜ)).map
        (resampleMap b c k ω) := by rfl
theorem canonicalGibbsKernel_apply_eq_map (a β b c x₀ : ℝ) (ha0 : 0 < a) (ha1 : a < 1)
    (hbc : b < c) (ω : CountingMeasure ℝ) : canonicalGibbsKernel a β b c x₀ ha0 ha1 hbc ω =
      (canonicalInsideLaw a β b c x₀ (ω.countNat (Ioo b c)) (ω.restrict (Ioo b c)ᶜ)).map
        (resampleMap b c (ω.countNat (Ioo b c)) ω) := by
  rw [canonicalGibbsKernel_def]; dsimp only; split_ifs with hk
  exacts [hk ▸ (law_zero_map hbc.le ω).symm, rfl]
theorem canonicalGibbsKernel_apply_zero {a β b c x₀ : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hbc : b < c)
    {ω : CountingMeasure ℝ} (h0 : ω.countNat (Ioo b c) = 0) :
    canonicalGibbsKernel a β b c x₀ ha0 ha1 hbc ω = Measure.dirac (ω.restrict (Ioo b c)ᶜ) := by
  rw [canonicalGibbsKernel_def]; dsimp only; simp [h0]
instance isMarkovKernel_canonicalGibbsKernel (a β b c x₀ : ℝ) (ha0 : 0 < a) (ha1 : a < 1)
    (hbc : b < c) : ProbabilityTheory.IsMarkovKernel (canonicalGibbsKernel a β b c x₀ ha0 ha1 hbc)
    where
  isProbabilityMeasure ω := canonicalGibbsKernel_apply_eq_map a β b c x₀ ha0 ha1 hbc ω ▸
    (Measure.isProbabilityMeasure_map_iff (meas_res b c _ ω).aemeasurable).mpr
      (isProbabilityMeasure_canonicalInsideLaw ha0 ha1 hbc _ _)
theorem integral_canonicalGibbsKernel (a β b c x₀ : ℝ) (ha0 : 0 < a) (ha1 : a < 1) (hbc : b < c)
    (ω : CountingMeasure ℝ) {F : CountingMeasure ℝ → ℝ} (hF : Measurable F) :
    ∫ ω', F ω' ∂(canonicalGibbsKernel a β b c x₀ ha0 ha1 hbc ω) =
      (canonicalPartitionFn a β b c (ω.countNat (Ioo b c))
        (canonicalExteriorPotential a b c x₀ (ω.restrict (Ioo b c)ᶜ)))⁻¹ *
        ∫ x in canonicalBox b c (ω.countNat (Ioo b c)), canonicalInsideWeight a β
          (ω.countNat (Ioo b c)) (canonicalExteriorPotential a b c x₀ (ω.restrict (Ioo b c)ᶜ)) x *
          F (resampleMap b c (ω.countNat (Ioo b c)) ω x) := by
  rw [canonicalGibbsKernel_apply_eq_map, integral_map (meas_res b c _ ω).aemeasurable
    hF.stronglyMeasurable.aestronglyMeasurable, integral_canonicalInsideLaw ha0 ha1 hbc]
private lemma lint_kernel {a β b c x₀ : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hbc : b < c)
    (ω : CountingMeasure ℝ) {f : CountingMeasure ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω', f ω' ∂(canonicalGibbsKernel a β b c x₀ ha0 ha1 hbc ω) =
      (ENNReal.ofReal (canonicalPartitionFn a β b c (ω.countNat (Ioo b c))
        (canonicalExteriorPotential a b c x₀ (ω.restrict (Ioo b c)ᶜ))))⁻¹ *
        ∫⁻ x in canonicalBox b c (ω.countNat (Ioo b c)), ENNReal.ofReal (canonicalInsideWeight a β
          (ω.countNat (Ioo b c))
          (canonicalExteriorPotential a b c x₀ (ω.restrict (Ioo b c)ᶜ)) x) *
          f (resampleMap b c (ω.countNat (Ioo b c)) ω x) := by
  rw [canonicalGibbsKernel_apply_eq_map, lintegral_map hf (meas_res b c _ ω),
    canonicalInsideLaw_def]
  exact lint_insideLaw ha0 hbc _ (continuousOn_canonicalExteriorPotential ha0 ha1 hbc _)
    (hf.comp (meas_res b c _ ω))

/-! ### 3. Canonical $\sigma$-algebra, properness, invariances, and nested consistency -/

/-- Canonical $\sigma$-algebra
$\mathcal C_\Lambda = \sigma\{\omega|_{\Lambda^c}, \omega(\Lambda)\}$ (`eq:canonical-sigma`). -/
@[instance_reducible]
noncomputable def canonicalSigma (b c : ℝ) : MeasurableSpace (CountingMeasure ℝ) :=
  MeasurableSpace.comap (fun ω : CountingMeasure ℝ ↦ (ω.restrict (Ioo b c)ᶜ,
    ω.countNat (Ioo b c))) (inferInstance : MeasurableSpace (CountingMeasure ℝ × ℕ))
theorem canonicalSigma_def (b c : ℝ) : canonicalSigma b c = MeasurableSpace.comap
    (fun ω : CountingMeasure ℝ ↦ (ω.restrict (Ioo b c)ᶜ, ω.countNat (Ioo b c)))
    (inferInstance : MeasurableSpace (CountingMeasure ℝ × ℕ)) := by rfl
theorem canonicalSigma_le (b c : ℝ) :
    canonicalSigma b c ≤ (inferInstance : MeasurableSpace (CountingMeasure ℝ)) :=
  ((CountingMeasure.measurable_restrict measurableSet_Ioo.compl).prodMk
    (CountingMeasure.measurable_countNat measurableSet_Ioo)).comap_le
private lemma meas_obs (b c : ℝ) : @Measurable (CountingMeasure ℝ) (CountingMeasure ℝ × ℕ)
    (canonicalSigma b c) inferInstance (fun ω ↦ (ω.restrict (Ioo b c)ᶜ, ω.countNat (Ioo b c))) :=
  fun s hs ↦ ⟨s, hs, rfl⟩
private lemma mem_canonicalSigma_iff {b c : ℝ} {B : Set (CountingMeasure ℝ)}
    (hB : MeasurableSet[canonicalSigma b c] B) {ω ω' : CountingMeasure ℝ}
    (h : ω'.restrict (Ioo b c)ᶜ = ω.restrict (Ioo b c)ᶜ ∧
      ω'.countNat (Ioo b c) = ω.countNat (Ioo b c)) : ω' ∈ B ↔ ω ∈ B := by
  obtain ⟨S, -, hS⟩ := id hB; rw [← hS, mem_preimage, mem_preimage, h.1, h.2]
theorem canonicalGibbsKernel_preserves_exterior (a β b c x₀ : ℝ) (ha0 : 0 < a) (ha1 : a < 1)
    (hbc : b < c) (ω : CountingMeasure ℝ) :
    ∀ᵐ ω' ∂(canonicalGibbsKernel a β b c x₀ ha0 ha1 hbc ω),
      ω'.restrict (Ioo b c)ᶜ = ω.restrict (Ioo b c)ᶜ ∧
        ω'.countNat (Ioo b c) = ω.countNat (Ioo b c) := by
  have hm : MeasurableSet {ω' : CountingMeasure ℝ | ω'.restrict (Ioo b c)ᶜ =
      ω.restrict (Ioo b c)ᶜ ∧ ω'.countNat (Ioo b c) = ω.countNat (Ioo b c)} :=
    (CountingMeasure.measurable_restrict measurableSet_Ioo.compl (measurableSet_singleton _)).inter
      (CountingMeasure.measurable_countNat measurableSet_Ioo (measurableSet_singleton _))
  rw [canonicalGibbsKernel_apply_eq_map, ae_map_iff (meas_res b c _ ω).aemeasurable hm,
    canonicalInsideLaw_def, canonicalGibbsInsideLaw_def, ae_withDensity_iff (meas_dens ha0 _
      (continuousOn_canonicalExteriorPotential ha0 ha1 hbc _) _)]
  exact (ae_restrict_mem (measurableSet_canonicalBox b c _)).mono fun x hx _ ↦
    ⟨resampleMap_restrict_compl ω hx, resampleMap_countNat ω hx⟩
theorem measurable_integral_canonicalGibbsKernel (a β b c x₀ : ℝ) (ha0 : 0 < a) (ha1 : a < 1)
    (hbc : b < c) {F : CountingMeasure ℝ → ℝ} (hF : Measurable F) : Measurable[canonicalSigma b c]
      (fun ω ↦ ∫ ω', F ω' ∂(canonicalGibbsKernel a β b c x₀ ha0 ha1 hbc ω)) :=
  let κG : ProbabilityTheory.Kernel (CountingMeasure ℝ × ℕ) (CountingMeasure ℝ) :=
    ⟨fun p ↦ sectorMeas a β b c x₀ p.2 p.1,
      meas_nat measurable_snd fun k ↦ (meas_sectorMeas ha0 ha1 hbc k).comp measurable_fst⟩
  (funext fun ω ↦ by dsimp [Function.comp_def]; rw [canonicalGibbsKernel_apply_eq_map]; rfl :
    (fun ω ↦ ∫ ω', F ω' ∂(canonicalGibbsKernel a β b c x₀ ha0 ha1 hbc ω)) =
      (fun p ↦ ∫ ω', F ω' ∂(κG p)) ∘ fun ω ↦ (ω.restrict (Ioo b c)ᶜ, ω.countNat (Ioo b c))) ▸
    hF.stronglyMeasurable.integral_kernel.measurable.comp (meas_obs b c)
theorem canonicalGibbsKernel_properness (a β b c x₀ : ℝ) (ha0 : 0 < a) (ha1 : a < 1)
    (hbc : b < c) (ω : CountingMeasure ℝ) (F H : CountingMeasure ℝ → ℝ)
    (hH : Measurable[canonicalSigma b c] H) :
    ∫ ω', F ω' * H ω' ∂(canonicalGibbsKernel a β b c x₀ ha0 ha1 hbc ω) =
      H ω * ∫ ω', F ω' ∂(canonicalGibbsKernel a β b c x₀ ha0 ha1 hbc ω) := by
  rw [integral_congr_ae ((canonicalGibbsKernel_preserves_exterior a β b c x₀ ha0 ha1 hbc ω).mono
    fun ω' hω' ↦ congrArg (F ω' * ·) ((mem_canonicalSigma_iff (hH (measurableSet_singleton _))
      hω').mpr rfl)), integral_mul_const, mul_comm]
theorem measurable_canonicalGibbsKernel_canonicalSigma (a β b c x₀ : ℝ) (ha0 : 0 < a)
    (ha1 : a < 1) (hbc : b < c) : @Measurable (CountingMeasure ℝ) (Measure (CountingMeasure ℝ))
      (canonicalSigma b c) inferInstance (canonicalGibbsKernel a β b c x₀ ha0 ha1 hbc) :=
  (funext fun ω ↦ by dsimp [Function.comp_def]; rw [canonicalGibbsKernel_apply_eq_map]; rfl :
    (canonicalGibbsKernel a β b c x₀ ha0 ha1 hbc :
      CountingMeasure ℝ → Measure (CountingMeasure ℝ)) = (fun p : CountingMeasure ℝ × ℕ ↦
        sectorMeas a β b c x₀ p.2 p.1) ∘ fun ω ↦ (ω.restrict (Ioo b c)ᶜ, ω.countNat (Ioo b c))) ▸
    (meas_nat measurable_snd fun k ↦ (meas_sectorMeas (a := a) (β := β) (b := b) (c := c)
      (x₀ := x₀) ha0 ha1 hbc k).comp measurable_fst).comp (meas_obs b c)
theorem canonicalGibbsKernel_isProper (a β b c x₀ : ℝ) (ha0 : 0 < a) (ha1 : a < 1) (hbc : b < c) :
    ProbabilityTheory.Kernel.IsProper (@ProbabilityTheory.Kernel.mk (CountingMeasure ℝ)
      (CountingMeasure ℝ) (canonicalSigma b c) inferInstance
      (fun ω ↦ canonicalGibbsKernel a β b c x₀ ha0 ha1 hbc ω)
      (measurable_canonicalGibbsKernel_canonicalSigma a β b c x₀ ha0 ha1 hbc)) := by
  classical
  refine ProbabilityTheory.Kernel.IsProper.of_inter_eq_indicator_mul (canonicalSigma_le b c)
    fun A hA B hB ω ↦ ?_
  change (canonicalGibbsKernel a β b c x₀ ha0 ha1 hbc ω) (A ∩ B) =
    B.indicator 1 ω * (canonicalGibbsKernel a β b c x₀ ha0 ha1 hbc ω) A
  rw [← lintegral_indicator_one (hA.inter (canonicalSigma_le b c _ hB)), show (A ∩ B).indicator
      (1 : CountingMeasure ℝ → ℝ≥0∞) = fun ω' ↦ B.indicator 1 ω' * A.indicator 1 ω' from
    funext fun ω' ↦ by by_cases h1 : ω' ∈ A <;> by_cases h2 : ω' ∈ B <;> simp [h1, h2],
    lintegral_congr_ae (g := fun ω' ↦ B.indicator (1 : CountingMeasure ℝ → ℝ≥0∞) ω *
      A.indicator 1 ω') ((canonicalGibbsKernel_preserves_exterior a β b c x₀ ha0 ha1 hbc ω).mono
        fun ω' hω' ↦ by by_cases hωB : ω ∈ B <;> simp [hωB, mem_canonicalSigma_iff hB hω']),
    lintegral_const_mul _ (measurable_one.indicator hA), lintegral_indicator_one hA]
theorem canonicalGibbsInsideLaw_add_const (a β b c : ℝ) (k : ℕ) {W W' : ℝ → ℝ} (C : ℝ)
    (hdiff : ∀ x ∈ Icc b c, W' x = W x + C) :
    canonicalGibbsInsideLaw a β b c k W' = canonicalGibbsInsideLaw a β b c k W := by
  have hE x (hx : x ∈ canonicalBox b c k) :
      canonicalEnergy a k W' x = canonicalEnergy a k W x + k * C := by
    rw [canonicalEnergy_def, canonicalEnergy_def, Finset.sum_congr rfl fun i _ ↦
      hdiff (x i) (Ioo_subset_Icc_self (mem_canonicalBox.mp hx i)), Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
  have hZ : canonicalPartitionFn a β b c k W' =
      Real.exp (-β * (k * C)) * canonicalPartitionFn a β b c k W := by
    rw [canonicalPartitionFn_def, canonicalPartitionFn_def, ← integral_const_mul]
    exact setIntegral_congr_fun (measurableSet_canonicalBox b c k) fun x hx ↦ by
      simp_rw [canonicalInsideWeight_def, hE x hx, mul_add, Real.exp_add]; ring
  rw [canonicalGibbsInsideLaw_def, canonicalGibbsInsideLaw_def]
  refine withDensity_congr_ae (ae_restrict_of_forall_mem (measurableSet_canonicalBox b c k)
    fun x hx ↦ ?_)
  simp_rw [canonicalInsideWeight_def, energy_ind hx, hE x hx, hZ, mul_add, Real.exp_add,
    mul_comm (Real.exp (-β * canonicalEnergy a k W x)), mul_div_mul_left _ _ (Real.exp_pos _).ne']

/-! #### Reference-point invariance -/

private lemma pep_cocycle {a : ℝ} (ha0 : 0 < a) (x₀ x₁ : ℝ) (m : ℕ) (η : CountingMeasure ℝ)
    (x : ℝ) : partialExteriorPotential a x₀ m η x =
      partialExteriorPotential a x₁ m η x + partialExteriorPotential a x₀ m η x₁ := by
  rw [partialExteriorPotential_def, partialExteriorPotential_def, partialExteriorPotential_def,
    ← integral_add (int_deltaLine ha0 η _ _ x x₁) (int_deltaLine ha0 η _ _ x₁ x₀)]
  exact setIntegral_congr_fun measurableSet_Icc fun _ _ ↦ by simp only [deltaLine_def]; ring
private lemma conv_of_mem {a b c x₀ x₁ : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hbc : b < c)
    (hx₁ : x₁ ∈ Icc b c) {η : CountingMeasure ℝ} (hη : η ∈ isConvergentExterior a b c x₀) :
    η ∈ isConvergentExterior a b c x₁ ∧ ∀ x ∈ Icc b c, canonicalExteriorPotential a b c x₁ η x =
      canonicalExteriorPotential a b c x₀ η x - canonicalExteriorPotential a b c x₀ η x₁ :=
  have hlim := canonicalExteriorPotential_eq_lim ha0 ha1 hbc hη
  have hdiff : TendstoUniformlyOn (fun m ↦ partialExteriorPotential a x₁ m η) (fun x ↦
      canonicalExteriorPotential a b c x₀ η x - canonicalExteriorPotential a b c x₀ η x₁)
      atTop (Icc b c) := Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ by
    obtain ⟨M₁, hM₁⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hlim _ (half_pos hε))
    obtain ⟨M₂, hM₂⟩ := eventually_atTop.mp
      (Metric.tendsto_nhds.mp (hlim.tendsto_at hx₁) _ (half_pos hε))
    refine eventually_atTop.mpr ⟨max M₁ M₂, fun m hm x hx ↦ ?_⟩
    have h1 := hM₁ m ((le_max_left _ _).trans hm) x hx
    have h2 := hM₂ m ((le_max_right _ _).trans hm); rw [Real.dist_eq, abs_lt] at h1 h2 ⊢
    constructor <;> linarith [pep_cocycle ha0 x₀ x₁ m η x]
  ⟨mem_isConvergentExterior_of_tendstoUniformlyOn ha0 ha1 hbc hdiff, fun x hx ↦
    canonicalExteriorPotential_eq_of_tendstoUniformlyOn ha0 ha1 hbc hdiff hx⟩
theorem mem_isConvergentExterior_iff_of_mem_Icc {a b c x₀ x₁ : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hbc : b < c) (hx₀ : x₀ ∈ Icc b c) (hx₁ : x₁ ∈ Icc b c) (η : CountingMeasure ℝ) :
    η ∈ isConvergentExterior a b c x₀ ↔ η ∈ isConvergentExterior a b c x₁ :=
  ⟨fun h ↦ (conv_of_mem ha0 ha1 hbc hx₁ h).1, fun h ↦ (conv_of_mem ha0 ha1 hbc hx₀ h).1⟩
theorem canonicalExteriorPotential_cocycle {a b c x₀ x₁ : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hbc : b < c) (hx₀ : x₀ ∈ Icc b c) (hx₁ : x₁ ∈ Icc b c) (η : CountingMeasure ℝ)
    {x : ℝ} (hx : x ∈ Icc b c) : canonicalExteriorPotential a b c x₀ η x =
      canonicalExteriorPotential a b c x₁ η x + canonicalExteriorPotential a b c x₀ η x₁ := by
  by_cases hη : η ∈ isConvergentExterior a b c x₀
  · linarith [(conv_of_mem ha0 ha1 hbc hx₁ hη).2 x hx]
  · have hη' := mt (mem_isConvergentExterior_iff_of_mem_Icc ha0 ha1 hbc hx₀ hx₁ η).mpr hη
    simp [canonicalExteriorPotential_eq_zero_of_notMem fun h ↦ hη h.1,
      canonicalExteriorPotential_eq_zero_of_notMem fun h ↦ hη' h.1]
theorem canonicalGibbsKernel_ref_invariance_of_cocycle {a β b c x₀ x₁ : ℝ} (ha0 : 0 < a)
    (ha1 : a < 1) (hbc : b < c) {ω : CountingMeasure ℝ} (hcoc : ∃ C : ℝ, ∀ x ∈ Icc b c,
      canonicalExteriorPotential a b c x₀ (ω.restrict (Ioo b c)ᶜ) x =
        canonicalExteriorPotential a b c x₁ (ω.restrict (Ioo b c)ᶜ) x + C) :
    canonicalGibbsKernel a β b c x₀ ha0 ha1 hbc ω =
      canonicalGibbsKernel a β b c x₁ ha0 ha1 hbc ω := by
  obtain ⟨C, hC⟩ := hcoc; rw [canonicalGibbsKernel_apply_eq_map, canonicalGibbsKernel_apply_eq_map,
    canonicalInsideLaw_def, canonicalInsideLaw_def,
    canonicalGibbsInsideLaw_add_const a β b c _ C hC]
theorem canonicalGibbsKernel_ref_invariance {a β b c x₀ x₁ : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hbc : b < c) (hx₀ : x₀ ∈ Icc b c) (hx₁ : x₁ ∈ Icc b c) :
    canonicalGibbsKernel a β b c x₀ ha0 ha1 hbc =
      canonicalGibbsKernel a β b c x₁ ha0 ha1 hbc :=
  ProbabilityTheory.Kernel.ext fun ω ↦ canonicalGibbsKernel_ref_invariance_of_cocycle ha0 ha1 hbc
    ⟨canonicalExteriorPotential a b c x₀ (ω.restrict (Ioo b c)ᶜ) x₁, fun _ hx ↦
      canonicalExteriorPotential_cocycle ha0 ha1 hbc hx₀ hx₁ _ hx⟩

/-! #### Shifted cutoff invariance, `IsGoodPVConfig`, finite deletion, and consistency -/

/-- Partial exterior potential with shifted spatial cutoff center $z$ and radius $L$:
$\int_{[z - L, z + L]} \delta(x, x_0; y)\,d\eta(y)$. -/
noncomputable def shiftedPartialExteriorPotential (a x₀ z L : ℝ) (η : CountingMeasure ℝ)
    (x : ℝ) : ℝ := ∫ y in Icc (z - L) (z + L), deltaLine a x x₀ y ∂(η : Measure ℝ)
theorem shiftedPartialExteriorPotential_def (a x₀ z L : ℝ) (η : CountingMeasure ℝ) (x : ℝ) :
    shiftedPartialExteriorPotential a x₀ z L η x =
      ∫ y in Icc (z - L) (z + L), deltaLine a x x₀ y ∂(η : Measure ℝ) := by rfl

/-- Intrinsic good spatial principal-value class on `CountingMeasure ℝ`: shifted spatial cutoff
integrals converge locally uniformly in $(x, x', z)$ to a common limit $\Phi(x, x')$. -/
def IsGoodPVConfig (a : ℝ) (ω : CountingMeasure ℝ) : Prop :=
  ∃ Φ : ℝ → ℝ → ℝ, ∀ R Z ε : ℝ, 0 ≤ R → 0 ≤ Z → 0 < ε → ∃ L₀ : ℝ, ∀ L : ℝ, L₀ ≤ L →
    ∀ x ∈ Icc (-R) R, ∀ x' ∈ Icc (-R) R, ∀ z ∈ Icc (-Z) Z,
      |shiftedPartialExteriorPotential a x' z L ω x - Φ x x'| ≤ ε
theorem isGoodPVConfig_def (a : ℝ) (ω : CountingMeasure ℝ) : IsGoodPVConfig a ω =
    ∃ Φ : ℝ → ℝ → ℝ, ∀ R Z ε : ℝ, 0 ≤ R → 0 ≤ Z → 0 < ε → ∃ L₀ : ℝ, ∀ L : ℝ, L₀ ≤ L →
      ∀ x ∈ Icc (-R) R, ∀ x' ∈ Icc (-R) R, ∀ z ∈ Icc (-Z) Z,
        |shiftedPartialExteriorPotential a x' z L ω x - Φ x x'| ≤ ε := by rfl
private lemma Ioo_sub_Icc (b c : ℝ) : Ioo b c ⊆ Icc (-(max |b| |c|)) (max |b| |c|) := fun _ hy ↦
  ⟨by linarith [hy.1, (abs_le.mp (le_max_left |b| |c|)).1],
   by linarith [hy.2, (abs_le.mp (le_max_right |b| |c|)).2]⟩
private lemma spep_res_compl {a : ℝ} (ha0 : 0 < a) (ω : CountingMeasure ℝ) {B : Set ℝ}
    (hB : MeasurableSet B) {M : ℝ} (hBM : B ⊆ Icc (-M) M) {z L : ℝ} (hL : M + |z| ≤ L)
    (x x' : ℝ) : shiftedPartialExteriorPotential a x' z L ω x =
      (∫ y in B, deltaLine a x x' y ∂(ω : Measure ℝ)) +
        shiftedPartialExteriorPotential a x' z L (ω.restrict Bᶜ) x := by
  have hsub : B ⊆ Icc (z - L) (z + L) := fun y hy ↦
    ⟨by linarith [(hBM hy).1, (abs_le.mp (le_refl |z|)).2],
     by linarith [(hBM hy).2, (abs_le.mp (le_refl |z|)).1]⟩
  have h1 := (Measure.restrict_add_restrict_compl hB
    (μ := (ω : Measure ℝ).restrict (Icc (z - L) (z + L)))).symm
  rw [Measure.restrict_restrict hB, inter_eq_left.mpr hsub, Measure.restrict_restrict hB.compl,
    inter_comm Bᶜ _, ← Measure.restrict_restrict measurableSet_Icc] at h1
  have hint := int_deltaLine ha0 ω (z - L) (z + L) x x'
  rw [shiftedPartialExteriorPotential_def, shiftedPartialExteriorPotential_def, h1,
    CountingMeasure.toMeasure_restrict]
  exact integral_add_measure (hint.mono_set hsub)
    (by rw [Measure.restrict_restrict measurableSet_Icc]; exact hint.mono_set inter_subset_left)
private lemma spep_add_dirac {a : ℝ} (ha0 : 0 < a) (η : CountingMeasure ℝ) {y₀ z L : ℝ}
    (hL : |y₀| + |z| ≤ L) (x x' : ℝ) : shiftedPartialExteriorPotential a x' z L (η + dirac y₀) x =
      shiftedPartialExteriorPotential a x' z L η x + deltaLine a x x' y₀ := by
  have hym : y₀ ∈ Icc (z - L) (z + L) :=
    ⟨by linarith [(abs_le.mp (le_refl |y₀|)).1, (abs_le.mp (le_refl |z|)).2],
     by linarith [(abs_le.mp (le_refl |y₀|)).2, (abs_le.mp (le_refl |z|)).1]⟩
  rw [shiftedPartialExteriorPotential_def, shiftedPartialExteriorPotential_def,
    CountingMeasure.toMeasure_add, CountingMeasure.toMeasure_dirac, Measure.restrict_add,
    integral_add_measure (int_deltaLine ha0 η (z - L) (z + L) x x')
      ((cont_deltaLine ha0 x x').continuousOn.integrableOn_compact isCompact_Icc),
    setIntegral_dirac (deltaLine a x x') y₀ (Icc (z - L) (z + L)),
    ite_eq_left_iff.mpr fun h ↦ absurd hym h]
private lemma good_of_shifted {a : ℝ} {ω η : CountingMeasure ℝ} (hω : IsGoodPVConfig a ω)
    (extra : ℝ → ℝ → ℝ) (M : ℝ) (heq : ∀ ⦃x x' z L : ℝ⦄, M + |z| ≤ L →
      shiftedPartialExteriorPotential a x' z L η x =
        shiftedPartialExteriorPotential a x' z L ω x + extra x x') : IsGoodPVConfig a η := by
  obtain ⟨Φ, hΦ⟩ := hω; refine ⟨fun x x' ↦ Φ x x' + extra x x', fun R Z ε hR hZ hε ↦ ?_⟩
  obtain ⟨L₀, hL₀⟩ := hΦ R Z ε hR hZ hε; refine ⟨max L₀ (M + Z), fun L hL x hx x' hx' z hz ↦ ?_⟩
  rw [heq (by linarith [le_max_right L₀ (M + Z), abs_le.mpr hz]), add_sub_add_right_eq_sub]
  exact hL₀ L ((le_max_left _ _).trans hL) x hx x' hx' z hz
theorem isGoodPVConfig_restrict_compl {a : ℝ} (ha0 : 0 < a) {ω : CountingMeasure ℝ}
    (hω : IsGoodPVConfig a ω) {B : Set ℝ} (hB : MeasurableSet B) {M : ℝ} (hBM : B ⊆ Icc (-M) M) :
    IsGoodPVConfig a (ω.restrict Bᶜ) :=
  good_of_shifted hω (fun x x' ↦ -∫ y in B, deltaLine a x x' y ∂(ω : Measure ℝ)) M
    fun x x' _ _ hL ↦ by linarith [spep_res_compl ha0 ω hB hBM hL x x']
theorem isGoodPVConfig_add_dirac {a : ℝ} (ha0 : 0 < a) {η : CountingMeasure ℝ}
    (hη : IsGoodPVConfig a η) (y₀ : ℝ) : IsGoodPVConfig a (η + CountingMeasure.dirac y₀) :=
  good_of_shifted hη (fun x x' ↦ deltaLine a x x' y₀) |y₀| fun _ _ _ _ hL ↦
    spep_add_dirac ha0 η hL _ _
theorem isGoodPVConfig_add_sum_dirac {a : ℝ} (ha0 : 0 < a) {η : CountingMeasure ℝ}
    (hη : IsGoodPVConfig a η) {ι : Type*} (s : Finset ι) (u : ι → ℝ) :
    IsGoodPVConfig a (η + ∑ i ∈ s, CountingMeasure.dirac (u i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hη
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj, add_comm (dirac (u j)), ← add_assoc]
    exact isGoodPVConfig_add_dirac ha0 ih (u j)
theorem isGoodPVConfig_resampleMap {a : ℝ} (ha0 : 0 < a) {b c : ℝ} {ω : CountingMeasure ℝ}
    (hω : IsGoodPVConfig a ω) (k : ℕ) (x : Fin k → ℝ) :
    IsGoodPVConfig a (resampleMap b c k ω x) :=
  resampleMap_def b c k ω x ▸ isGoodPVConfig_add_sum_dirac ha0
    (isGoodPVConfig_restrict_compl ha0 hω measurableSet_Ioo (Ioo_sub_Icc b c)) _ x
theorem ae_isGoodPVConfig_canonicalGibbsKernel {a β b c x₀ : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hbc : b < c) {ω : CountingMeasure ℝ} (hω : IsGoodPVConfig a ω) :
    ∀ᵐ ω' ∂(canonicalGibbsKernel a β b c x₀ ha0 ha1 hbc ω), IsGoodPVConfig a ω' :=
  (canonicalGibbsKernel_preserves_exterior a β b c x₀ ha0 ha1 hbc ω).mono fun ω' hω' ↦
    good_of_shifted (isGoodPVConfig_restrict_compl ha0 hω measurableSet_Ioo (Ioo_sub_Icc b c))
      (fun x x' ↦ ∫ y in Ioo b c, deltaLine a x x' y ∂(ω' : Measure ℝ)) (max |b| |c|)
      fun x x' _ _ hL ↦ by
        rw [spep_res_compl ha0 ω' measurableSet_Ioo (Ioo_sub_Icc b c) hL x x', hω'.1, add_comm]
theorem isGoodPVConfig_tendstoUniformlyOn_shifted {a b c x₀ z : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hbc : b < c) {η : CountingMeasure ℝ} (hη : IsGoodPVConfig a η) :
    η ∈ isConvergentExterior a b c x₀ ∧
      TendstoUniformlyOn (fun L : ℝ ↦ shiftedPartialExteriorPotential a x₀ z L η)
        (canonicalExteriorPotential a b c x₀ η) atTop (Icc b c) := by
  obtain ⟨Φ, hΦ⟩ := hη; set R := max (max |b| |c|) |x₀|
  have hx₀R : x₀ ∈ Icc (-R) R := abs_le.mp (le_max_right _ _)
  have hsubR : Icc b c ⊆ Icc (-R) R := Icc_subset_Icc
    (by linarith [(abs_le.mp ((le_max_left |b| |c|).trans (le_max_left _ |x₀|))).1])
    (by linarith [(abs_le.mp ((le_max_right |b| |c|).trans (le_max_left _ |x₀|))).2])
  have hgen z' (hz' : |z'| ≤ |z|) : TendstoUniformlyOn (fun L : ℝ ↦
      shiftedPartialExteriorPotential a x₀ z' L η) (fun x ↦ Φ x x₀) atTop (Icc b c) :=
    Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ by
      obtain ⟨L₀, hL₀⟩ := hΦ R |z| (ε / 2) (by positivity) (abs_nonneg z) (half_pos hε)
      filter_upwards [eventually_ge_atTop L₀] with L hL x hx
      rw [Real.dist_eq, abs_sub_comm]
      exact (hL₀ L hL x (hsubR hx) x₀ hx₀R z' (abs_le.mp hz')).trans_lt (half_lt_self hε)
  have hnat : TendstoUniformlyOn (fun m : ℕ ↦ partialExteriorPotential a x₀ m η)
      (fun x ↦ Φ x x₀) atTop (Icc b c) := fun u hu ↦ by
    simpa [partialExteriorPotential_def, shiftedPartialExteriorPotential_def] using
      tendsto_natCast_atTop_atTop.eventually ((hgen 0 (by simp)) u hu)
  refine ⟨mem_isConvergentExterior_of_tendstoUniformlyOn ha0 ha1 hbc hnat,
    (hgen z le_rfl).congr_right fun x hx ↦
      (canonicalExteriorPotential_eq_of_tendstoUniformlyOn ha0 ha1 hbc hnat hx).symm⟩
private lemma tend_shifted {a b c x₀ : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hbc : b < c)
    {η : CountingMeasure ℝ} (hη : IsGoodPVConfig a η) {x : ℝ} (hx : x ∈ Icc b c) :
    Tendsto (fun m : ℕ ↦ shiftedPartialExteriorPotential a x₀ 0 (m : ℝ) η x) atTop
      (𝓝 (canonicalExteriorPotential a b c x₀ η x)) :=
  ((isGoodPVConfig_tendstoUniformlyOn_shifted (b := b) (c := c) (z := 0) (x₀ := x₀) ha0 ha1 hbc
    hη).2.tendsto_at hx).comp tendsto_natCast_atTop_atTop
theorem canonicalGibbsInsideLaw_cutoff_invariance {a β b c x₀ z : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hbc : b < c) (k : ℕ) {ω : CountingMeasure ℝ} (hω : IsGoodPVConfig a ω) {W : ℝ → ℝ}
    (hW : TendstoUniformlyOn (fun L : ℝ ↦ shiftedPartialExteriorPotential a x₀ z L
      (ω.restrict (Ioo b c)ᶜ)) W atTop (Icc b c)) :
    canonicalGibbsInsideLaw a β b c k W = canonicalGibbsInsideLaw a β b c k
      (canonicalExteriorPotential a b c x₀ (ω.restrict (Ioo b c)ᶜ)) :=
  canonicalGibbsInsideLaw_add_const a β b c k 0 fun x hx ↦ by
    rw [add_zero]; exact tendsto_nhds_unique (hW.tendsto_at hx)
      ((isGoodPVConfig_tendstoUniformlyOn_shifted (b := b) (c := c) (x₀ := x₀) (z := z) ha0 ha1
        hbc (isGoodPVConfig_restrict_compl ha0 hω measurableSet_Ioo
          (Ioo_sub_Icc b c))).2.tendsto_at hx)
theorem canonicalGibbsKernel_ref_invariance_of_isGoodPVConfig {a β b c x₀ x₁ : ℝ} (ha0 : 0 < a)
    (ha1 : a < 1) (hbc : b < c) {ω : CountingMeasure ℝ} (hω : IsGoodPVConfig a ω) :
    canonicalGibbsKernel a β b c x₀ ha0 ha1 hbc ω =
      canonicalGibbsKernel a β b c x₁ ha0 ha1 hbc ω := by
  have hη := isGoodPVConfig_restrict_compl ha0 hω measurableSet_Ioo (Ioo_sub_Icc b c)
  obtain ⟨Φ, hΦ⟩ := id hη
  have htend u v : Tendsto (fun m : ℕ ↦ shiftedPartialExteriorPotential a v 0 (m : ℝ)
      (ω.restrict (Ioo b c)ᶜ) u) atTop (𝓝 (Φ u v)) := Metric.tendsto_atTop.mpr fun ε hε ↦ by
    obtain ⟨L₀, hL₀⟩ := hΦ (max |u| |v|) 0 (ε / 2) (by positivity) le_rfl (half_pos hε)
    obtain ⟨M, hM⟩ := exists_nat_ge L₀
    exact ⟨M, fun m hm ↦ Real.dist_eq _ _ ▸ (hL₀ m (hM.trans (Nat.cast_le.mpr hm)) u
      (abs_le.mp (le_max_left _ _)) v (abs_le.mp (le_max_right _ _)) 0
      ⟨neg_zero.le, le_rfl⟩).trans_lt (half_lt_self hε)⟩
  refine canonicalGibbsKernel_ref_invariance_of_cocycle ha0 ha1 hbc ⟨Φ x₁ x₀, fun x hx ↦ ?_⟩
  rw [tendsto_nhds_unique (tend_shifted ha0 ha1 hbc hη hx) (htend x x₀),
    tendsto_nhds_unique (tend_shifted ha0 ha1 hbc hη hx) (htend x x₁)]
  exact tendsto_nhds_unique (htend x x₀) (((htend x x₁).add (htend x₁ x₀)).congr fun m ↦ by
    simp_rw [shiftedPartialExteriorPotential_def, zero_sub, zero_add]
    exact (pep_cocycle ha0 x₀ x₁ m _ x).symm)
theorem canonicalExteriorPotential_restrict_compl {a b c x₀ : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hbc : b < c) {η : CountingMeasure ℝ} (hη : IsGoodPVConfig a η) {B : Set ℝ}
    (hB : MeasurableSet B) {M : ℝ} (hBM : B ⊆ Icc (-M) M) {x : ℝ} (hx : x ∈ Icc b c) :
    canonicalExteriorPotential a b c x₀ η x = (∫ y in B, deltaLine a x x₀ y ∂(η : Measure ℝ)) +
      canonicalExteriorPotential a b c x₀ (η.restrict Bᶜ) x := by
  obtain ⟨m₀, hm₀⟩ := exists_nat_ge M
  exact tendsto_nhds_unique (tend_shifted ha0 ha1 hbc hη hx) ((tendsto_const_nhds.add
    (tend_shifted ha0 ha1 hbc (isGoodPVConfig_restrict_compl ha0 hη hB hBM) hx)).congr'
      ((eventually_ge_atTop m₀).mono fun m hm ↦ (spep_res_compl ha0 η hB hBM
        (by simpa using hm₀.trans (Nat.cast_le.mpr hm)) x x₀).symm))
theorem canonicalExteriorPotential_add_sum_dirac {a b c x₀ : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hbc : b < c) {η : CountingMeasure ℝ} (hη : IsGoodPVConfig a η) {ι : Type*} (s : Finset ι)
    (u : ι → ℝ) {x : ℝ} (hx : x ∈ Icc b c) :
    canonicalExteriorPotential a b c x₀ (η + ∑ i ∈ s, CountingMeasure.dirac (u i)) x =
      canonicalExteriorPotential a b c x₀ η x + ∑ i ∈ s, deltaLine a x x₀ (u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    have hηs := isGoodPVConfig_add_sum_dirac ha0 hη s u; obtain ⟨m₀, hm₀⟩ := exists_nat_ge |u j|
    have hstep := tendsto_nhds_unique (tend_shifted ha0 ha1 hbc
      (isGoodPVConfig_add_dirac ha0 hηs (u j)) hx) (((tend_shifted ha0 ha1 hbc hηs
      hx).add tendsto_const_nhds).congr' ((eventually_ge_atTop m₀).mono fun m hm ↦
        (spep_add_dirac ha0 _ (by simpa using hm₀.trans (Nat.cast_le.mpr hm)) x x₀).symm))
    rw [Finset.sum_insert hj, add_comm (dirac (u j)), ← add_assoc, hstep, ih,
      Finset.sum_insert hj]; ring
theorem canonicalExteriorPotential_eqOn_of_subset {a b b' c c' x₀ : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hb : b' ≤ b) (hbc : b < c) (hc : c ≤ c') {η : CountingMeasure ℝ} (hη : IsGoodPVConfig a η) :
    EqOn (canonicalExteriorPotential a b c x₀ η) (canonicalExteriorPotential a b' c' x₀ η)
      (Icc b c) := fun _ hx ↦ tendsto_nhds_unique (tend_shifted ha0 ha1 hbc hη hx)
  (tend_shifted ha0 ha1 (hb.trans_lt (hbc.trans_le hc)) hη ⟨hb.trans hx.1, hx.2.trans hc⟩)
theorem canonicalExteriorPotential_finite_deletion {a b b' c c' x₀ : ℝ} (ha0 : 0 < a)
    (ha1 : a < 1) (hb : b' ≤ b) (hbc : b < c) (hc : c ≤ c') {ω : CountingMeasure ℝ}
    (hω : IsGoodPVConfig a ω) {x : ℝ} (hx : x ∈ Icc b c) :
    canonicalExteriorPotential a b c x₀ (ω.restrict (Ioo b c)ᶜ) x =
      canonicalExteriorPotential a b c x₀ (ω.restrict (Ioo b' c')ᶜ) x +
        ∫ y in Ioo b' c' \ Ioo b c, deltaLine a x x₀ y ∂(ω : Measure ℝ) := by
  have hη := isGoodPVConfig_restrict_compl ha0 hω measurableSet_Ioo (Ioo_sub_Icc b c)
  have hrest : (ω.restrict (Ioo b c)ᶜ).restrict (Ioo b' c' \ Ioo b c)ᶜ =
      ω.restrict (Ioo b' c')ᶜ := by
    rw [CountingMeasure.restrict_restrict ω (measurableSet_Ioo.diff measurableSet_Ioo).compl]
    congr 1; ext y; simp only [mem_inter_iff, mem_compl_iff, Set.mem_sdiff, mem_Ioo]
    exact ⟨fun ⟨h1, h2⟩ h3 ↦ h1 ⟨h3, h2⟩,
      fun h1 ↦ ⟨fun h ↦ h1 h.1, fun h ↦ h1 ⟨hb.trans_lt h.1, h.2.trans_le hc⟩⟩⟩
  rw [canonicalExteriorPotential_restrict_compl (B := Ioo b' c' \ Ioo b c) ha0 ha1 hbc hη
      (measurableSet_Ioo.diff measurableSet_Ioo) (fun _ hy ↦ Ioo_sub_Icc b' c' hy.1) hx
      (x₀ := x₀), hrest, CountingMeasure.toMeasure_restrict, Measure.restrict_restrict
      (measurableSet_Ioo.diff measurableSet_Ioo),
    (inter_eq_left (s := Ioo b' c' \ Ioo b c) (t := (Ioo b c)ᶜ)).mpr fun _ hy ↦ hy.2]; ring
theorem canonicalGibbsKernel_comp_inner {a β b b' c c' x₀ : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hb : b' ≤ b) (hbc : b < c) (hc : c ≤ c') :
    (canonicalGibbsKernel a β b' c' x₀ ha0 ha1 (hb.trans_lt (hbc.trans_le hc))).comp
      (canonicalGibbsKernel a β b c x₀ ha0 ha1 hbc) =
      canonicalGibbsKernel a β b' c' x₀ ha0 ha1 (hb.trans_lt (hbc.trans_le hc)) := by
  have hb'c' : b' < c' := hb.trans_lt (hbc.trans_le hc)
  have hsub : Ioo b c ⊆ Ioo b' c' := fun _ hy ↦ ⟨hb.trans_lt hy.1, hy.2.trans_le hc⟩
  ext ω s hs; rw [ProbabilityTheory.Kernel.comp_apply' _ _ ω hs]
  refine (lintegral_congr_ae ((canonicalGibbsKernel_preserves_exterior a β b c x₀ ha0 ha1 hbc
    ω).mono fun ω' hω' ↦ ?_)).trans (by rw [lintegral_const, measure_univ, mul_one])
  have hcpl : (Ioo b' c')ᶜ ⊆ (Ioo b c)ᶜ := compl_subset_compl.mpr hsub
  have hrest' : ω'.restrict (Ioo b' c')ᶜ = ω.restrict (Ioo b' c')ᶜ := by
    rw [← inter_eq_left.mpr hcpl, ← CountingMeasure.restrict_restrict _ measurableSet_Ioo.compl,
      hω'.1, CountingMeasure.restrict_restrict _ measurableSet_Ioo.compl, inter_eq_left.mpr hcpl]
  have hpart (η : CountingMeasure ℝ) : (η : Measure ℝ) (Ioo b' c') = (η : Measure ℝ) (Ioo b c) +
      ((η.restrict (Ioo b c)ᶜ : CountingMeasure ℝ) : Measure ℝ) (Ioo b' c' \ Ioo b c) := by
    rw [CountingMeasure.toMeasure_restrict, Measure.restrict_apply
      (measurableSet_Ioo.diff measurableSet_Ioo), (inter_eq_left (s := Ioo b' c' \ Ioo b c)
      (t := (Ioo b c)ᶜ)).mpr fun _ h ↦ h.2, ← measure_union disjoint_sdiff_self_right
      (measurableSet_Ioo.diff measurableSet_Ioo), union_sdiff_cancel hsub]
  have hcnt' : ω'.countNat (Ioo b' c') = ω.countNat (Ioo b' c') := by exact_mod_cast (by
    rw [countNat_Ioo_cast, countNat_Ioo_cast, hpart ω', hpart ω, hω'.1, ← countNat_Ioo_cast,
      ← countNat_Ioo_cast, hω'.2] :
    ((ω'.countNat (Ioo b' c') : ℕ) : ℝ≥0∞) = ω.countNat (Ioo b' c'))
  rw [canonicalGibbsKernel_apply_eq_map, canonicalGibbsKernel_apply_eq_map]
  change sectorMeas a β b' c' x₀ (ω'.countNat (Ioo b' c')) (ω'.restrict (Ioo b' c')ᶜ) s =
    sectorMeas a β b' c' x₀ (ω.countNat (Ioo b' c')) (ω.restrict (Ioo b' c')ᶜ) s
  rw [hrest', hcnt']
private lemma energy_split {a : ℝ} {k' : ℕ} (W : ℝ → ℝ) (I : Finset (Fin k'))
    (e₁ : Fin I.card ≃o ↥I) (e₂ : Fin Iᶜ.card ≃o ↥Iᶜ) (y : Fin k' → ℝ)
    (x : Fin I.card → ℝ) (u : Fin Iᶜ.card → ℝ) (hx : ∀ i, y (e₁ i).1 = x i)
    (hu : ∀ j, y (e₂ j).1 = u j) : canonicalEnergy a k' W y = canonicalEnergy a I.card
      (fun z ↦ W z + ∑ j : Fin Iᶜ.card, lineKernel a (z - u j)) x +
      canonicalEnergy a Iᶜ.card W u := by
  classical
  let f (p q : Fin k') := if p < q then lineKernel a (y p - y q) else 0
  have sum_sub (A B : Finset (Fin k')) :
      ∑ p ∈ A, ∑ q ∈ B, f p q = ∑ p : ↥A, ∑ q : ↥B, f p.1 q.1 :=
    (Finset.sum_coe_sort A _).symm.trans <| Finset.sum_congr rfl fun _ _ ↦
      (Finset.sum_coe_sort B _).symm
  have hdiag (A : Finset (Fin k')) (e : Fin A.card ≃o ↥A) (z : Fin A.card → ℝ)
      (hz : ∀ i, y (e i).1 = z i) : ∑ p : ↥A, ∑ q : ↥A, f p.1 q.1 =
        ∑ i, ∑ j, if i < j then lineKernel a (z i - z j) else 0 :=
    (Equiv.sum_comp e.toEquiv _).symm.trans <| Finset.sum_congr rfl fun i _ ↦
      (Equiv.sum_comp e.toEquiv _).symm.trans <| Finset.sum_congr rfl fun j _ ↦ by
        dsimp [f]; rw [if_congr (show (e i).1 < (e j).1 ↔ i < j from e.lt_iff_lt)
          (by rw [hz, hz]) rfl]
  have hIO : ∑ p : ↥I, ∑ q : ↥Iᶜ, (f p.1 q.1 + f q.1 p.1) =
      ∑ i, ∑ j, lineKernel a (x i - u j) :=
    (Equiv.sum_comp e₁.toEquiv _).symm.trans <| Finset.sum_congr rfl fun i _ ↦
      (Equiv.sum_comp e₂.toEquiv _).symm.trans <| Finset.sum_congr rfl fun j _ ↦ by
        dsimp [f]
        rcases lt_or_gt_of_ne (show (e₁ i).1 ≠ (e₂ j).1 from fun h ↦
            Finset.mem_compl.mp (e₂ j).2 (h ▸ (e₁ i).2)) with h | h
        · simp only [h, ↓reduceIte, not_lt.mpr h.le, hx, hu, add_zero]
        · simp only [not_lt.mpr h.le, ↓reduceIte, h, hx, hu, zero_add]
          rw [show u j - x i = -(x i - u j) by ring, lineKernel_neg]
  rw [canonicalEnergy_def, canonicalEnergy_def, canonicalEnergy_def,
    ← Finset.sum_add_sum_compl I (fun p ↦ W (y p)), ← Finset.sum_coe_sort I,
    ← Finset.sum_coe_sort Iᶜ, ← Equiv.sum_comp e₁.toEquiv, ← Equiv.sum_comp e₂.toEquiv,
    show ∑ p, ∑ q, f p q = (∑ p : ↥I, ∑ q : ↥I, f p.1 q.1) +
      (∑ p : ↥Iᶜ, ∑ q : ↥Iᶜ, f p.1 q.1) + ∑ p : ↥I, ∑ q : ↥Iᶜ, (f p.1 q.1 + f q.1 p.1) by
      rw [← Finset.sum_add_sum_compl I]
      simp_rw [← Finset.sum_add_sum_compl I (f _), Finset.sum_add_distrib, sum_sub]
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
        (f := fun (p : ↥Iᶜ) (q : ↥I) ↦ f p.1 q.1)]; ring,
    hdiag I e₁ x hx, hdiag Iᶜ e₂ u hu, hIO]
  simp only [OrderIso.coe_toEquiv, hx, hu, Finset.sum_add_distrib]; ring
theorem canonicalGibbsKernel_comp_outer {a β b b' c c' x₀ : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hb : b' ≤ b) (hbc : b < c) (hc : c ≤ c') {ω : CountingMeasure ℝ}
    (hω : IsGoodPVConfig a ω) :
    ((canonicalGibbsKernel a β b c x₀ ha0 ha1 hbc).comp
      (canonicalGibbsKernel a β b' c' x₀ ha0 ha1 (hb.trans_lt (hbc.trans_le hc)))) ω =
      canonicalGibbsKernel a β b' c' x₀ ha0 ha1 (hb.trans_lt (hbc.trans_le hc)) ω := by
  classical
  have hb'c' : b' < c' := hb.trans_lt (hbc.trans_le hc)
  have hsub : Ioo b c ⊆ Ioo b' c' := fun _ hy ↦ ⟨hb.trans_lt hy.1, hy.2.trans_le hc⟩
  let k' := ω.countNat (Ioo b' c'); let η_Δ := ω.restrict (Ioo b' c')ᶜ
  let W_Δ := canonicalExteriorPotential a b' c' x₀ η_Δ
  let γ_Λ := canonicalGibbsKernel a β b c x₀ ha0 ha1 hbc; let res := resampleMap b' c' k' ω
  have hη_Δ := isGoodPVConfig_restrict_compl ha0 hω measurableSet_Ioo (Ioo_sub_Icc b' c')
  ext s hs; let ind : CountingMeasure ℝ → ℝ≥0∞ := s.indicator 1
  have hrm_Δ := meas_res b' c' k' ω
  rw [ProbabilityTheory.Kernel.comp_apply' _ _ ω hs, lint_kernel ha0 ha1 hb'c' ω
    (γ_Λ.measurable_coe hs), ← lintegral_indicator_one hs,
    lint_kernel ha0 ha1 hb'c' ω (measurable_one.indicator hs)]; congr 1
  let piece (I : Finset (Fin k')) : Set (Fin k' → ℝ) :=
    Set.univ.pi fun i ↦ if i ∈ I then Ioo b c else Ioo b' c' \ Ioo b c
  have hp_m (I : Finset (Fin k')) : MeasurableSet (piece I) := .univ_pi fun _ ↦ by
    split_ifs; exacts [measurableSet_Ioo, measurableSet_Ioo.diff measurableSet_Ioo]
  have hp_d : ((Finset.univ : Finset (Finset (Fin k'))) : Set _).PairwiseDisjoint piece :=
    fun I _ J _ hIJ ↦ Set.disjoint_left.mpr fun y hI hJ ↦ hIJ <| Finset.ext fun i ↦ by
      have h1 := hI i (mem_univ i); have h2 := hJ i (mem_univ i)
      by_cases hi : i ∈ I <;> by_cases hj : i ∈ J <;>
        simp only [hi, hj, ↓reduceIte, Set.mem_sdiff] at h1 h2
      exacts [iff_of_true hi hj, absurd h1 h2.2, absurd h2 h1.2, iff_of_false hi hj]
  have hbox : canonicalBox b' c' k' = ⋃ I ∈ Finset.univ, piece I := by
    ext y; simp only [mem_canonicalBox, mem_iUnion, Finset.mem_univ, exists_true_left, piece,
      Set.mem_pi, mem_univ, true_implies]
    refine ⟨fun hy ↦ ⟨Finset.univ.filter (y · ∈ Ioo b c), fun i ↦ ?_⟩, fun ⟨I, hI⟩ i ↦ ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; split_ifs with hi
      exacts [hi, ⟨hy i, hi⟩]
    · have ha := hI i; split_ifs at ha; exacts [hsub ha, ha.1]
  rw [hbox, lintegral_biUnion_finset hp_d (fun I _ ↦ hp_m I),
    lintegral_biUnion_finset hp_d (fun I _ ↦ hp_m I)]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  let e₁ := I.orderIsoOfFin rfl; let e₂ := Iᶜ.orderIsoOfFin rfl
  let e₂' : Fin Iᶜ.card ≃ {i : Fin k' // ¬ i ∈ I} :=
    e₂.toEquiv.trans (Equiv.subtypeEquivRight fun _ ↦ Finset.mem_compl)
  let e : (Fin I.card → ℝ) × (Fin Iᶜ.card → ℝ) ≃ᵐ (Fin k' → ℝ) :=
    ((MeasurableEquiv.arrowCongr' e₁.toEquiv (.refl ℝ)).prodCongr
      (MeasurableEquiv.arrowCongr' e₂' (.refl ℝ))).trans
      (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin k' ↦ ℝ) (fun i ↦ i ∈ I)).symm
  have he_mp : MeasurePreserving e volume volume := by
    have h2 := (volume_preserving_arrowCongr' e₁.toEquiv (.refl ℝ) (.id volume)).prod
      (volume_preserving_arrowCongr' e₂' (.refl ℝ) (.id volume))
    simp_rw [← Measure.volume_eq_prod] at h2
    rw [Subsingleton.elim (Finset.Subtype.fintype I) (Subtype.fintype fun i ↦ i ∈ I)] at h2
    exact (volume_preserving_piEquivPiSubtypeProd (fun _ : Fin k' ↦ ℝ) (· ∈ I)).symm.comp h2
  let outBox : Set (Fin Iᶜ.card → ℝ) := Set.univ.pi fun _ ↦ Ioo b' c' \ Ioo b c
  have hout_m : MeasurableSet outBox := .univ_pi fun _ ↦ measurableSet_Ioo.diff measurableSet_Ioo
  have hx' (x u i) : e (x, u) (e₁ i).1 = x i := by
    simp [e, MeasurableEquiv.piEquivPiSubtypeProd_symm_apply, MeasurableEquiv.prodCongr,
      MeasurableEquiv.arrowCongr', (e₁ i).2]
  have hu' (x u j) : e (x, u) (e₂ j).1 = u j := by
    simp only [e, e₂', Finset.mem_compl.mp (e₂ j).2, ↓reduceDIte, MeasurableEquiv.trans_apply,
      MeasurableEquiv.piEquivPiSubtypeProd_symm_apply, MeasurableEquiv.prodCongr,
      MeasurableEquiv.arrowCongr', MeasurableEquiv.coe_mk, Equiv.prodCongr_apply, Prod.map_apply,
      Equiv.arrowCongr'_apply, Equiv.symm_trans, Equiv.trans_apply, OrderIso.coe_symm_toEquiv,
      EquivLike.coe_coe, MeasurableEquiv.refl_apply]
    exact congrArg u (e₂.injective (OrderIso.apply_symm_apply _ _))
  have hpre : e ⁻¹' piece I = canonicalBox b c I.card ×ˢ outBox := by
    ext ⟨x, u⟩; simp only [mem_preimage, piece, mem_prod, mem_canonicalBox, outBox, Set.mem_pi,
      mem_univ, true_implies]
    refine ⟨fun h ↦ ⟨fun i ↦ hx' x u i ▸ by simpa [(e₁ i).2] using h (e₁ i).1,
      fun j ↦ hu' x u j ▸ by simpa [Finset.mem_compl.mp (e₂ j).2] using h (e₂ j).1⟩,
      fun ⟨h1, h2⟩ p ↦ ?_⟩
    by_cases hp : p ∈ I
    · obtain ⟨i, hi⟩ := e₁.surjective ⟨p, hp⟩
      rw [show p = (e₁ i).1 from congrArg (·.1) hi.symm, hx' x u i]; simp [(e₁ i).2, h1 i]
    · obtain ⟨j, hj⟩ := e₂'.surjective ⟨p, hp⟩
      rw [show p = (e₂ j).1 from congrArg (·.1) hj.symm, hu' x u j]
      simp [Finset.mem_compl.mp (e₂ j).2, h2 j]
  let wΔ (y) := ENNReal.ofReal (canonicalInsideWeight a β k' W_Δ y)
  have hwΔ_m : Measurable wΔ := (meas_weight ha0 k' ((measurable_canonicalExteriorPotential
    (x₀ := x₀) ha0 ha1 hb'c').comp measurable_prodMk_left)).ennreal_ofReal
  rw [← he_mp.setLIntegral_comp_preimage_emb e.measurableEmbedding,
    ← he_mp.setLIntegral_comp_preimage_emb e.measurableEmbedding, hpre, Measure.volume_eq_prod,
    setLIntegral_prod_symm (fun z ↦ wΔ (e z) * γ_Λ (res (e z)) s) ((hwΔ_m.comp e.measurable).mul
      (((γ_Λ.measurable_coe hs).comp hrm_Δ).comp e.measurable)).aemeasurable,
    setLIntegral_prod_symm (fun z ↦ wΔ (e z) * ind (res (e z))) ((hwΔ_m.comp e.measurable).mul
      (((measurable_one.indicator hs).comp hrm_Δ).comp e.measurable)).aemeasurable]
  refine setLIntegral_congr_fun hout_m fun u hu ↦ ?_
  let ω_u : CountingMeasure ℝ := η_Δ + ∑ j : Fin Iᶜ.card, dirac (u j)
  let W_u := canonicalExteriorPotential a b c x₀ ω_u
  let box := canonicalBox b c I.card; let Z_u := canonicalPartitionFn a β b c I.card W_u
  let w_u (x) := ENNReal.ofReal (canonicalInsideWeight a β I.card W_u x)
  have hW_u := continuousOn_canonicalExteriorPotential (x₀ := x₀) ha0 ha1 hbc ω_u
  have hres_eu (x : Fin I.card → ℝ) : res (e (x, u)) = ω_u + ∑ i : Fin I.card, dirac (x i) := by
    dsimp only [res]; rw [resampleMap_def]
    change η_Δ + ∑ p : Fin k', dirac (e (x, u) p) = _
    rw [← Finset.sum_add_sum_compl I, add_comm (∑ p ∈ I, _), ← Finset.sum_coe_sort I,
      ← Finset.sum_coe_sort Iᶜ, ← Equiv.sum_comp e₂.toEquiv, ← Equiv.sum_comp e₁.toEquiv]
    simp only [OrderIso.coe_toEquiv, hx', hu']; rw [← add_assoc]
  have hω_u : (ω_u : Measure ℝ) (Ioo b c) = 0 := by
    rw [CountingMeasure.toMeasure_add, CountingMeasure.toMeasure_sum, add_apply,
      CountingMeasure.toMeasure_restrict, Measure.restrict_apply measurableSet_Ioo,
      (disjoint_compl_right.mono_left hsub).inter_eq, measure_empty, zero_add, sum_apply]
    exact Finset.sum_eq_zero fun j _ ↦ by
      rw [CountingMeasure.toMeasure_dirac, Measure.dirac_apply' _ measurableSet_Ioo]
      exact indicator_of_notMem (hu j (mem_univ j)).2 _
  have hγ_Λ (x) (hx_box : x ∈ box) : γ_Λ (res (e (x, u))) s =
      (ENNReal.ofReal Z_u)⁻¹ * ∫⁻ x' in box, w_u x' * ind (res (e (x', u))) := by
    rw [← lintegral_indicator_one hs, lint_kernel ha0 ha1 hbc _ (measurable_one.indicator hs),
      hres_eu x, cnt_add_dirac hω_u hx_box, res_add_dirac hω_u hx_box,
      show resampleMap b c I.card (ω_u + ∑ i, dirac (x i)) = fun x' ↦ res (e (x', u)) from
        funext fun x' ↦ by rw [resampleMap_def, res_add_dirac hω_u hx_box, hres_eu x']]
  let C_u := ∑ j : Fin Iᶜ.card, lineKernel a (x₀ - u j)
  let B_u := Real.exp (-β * ((I.card : ℝ) * C_u + canonicalEnergy a Iᶜ.card W_Δ u))
  have hw_rel x (hx_box : x ∈ box) : wΔ (e (x, u)) = ENNReal.ofReal B_u * w_u x := by
    have hW_rel z (hz : z ∈ Icc b c) :
        W_u z = W_Δ z + (∑ j : Fin Iᶜ.card, lineKernel a (z - u j)) - C_u := by
      rw [show W_u z = canonicalExteriorPotential a b c x₀ η_Δ z + ∑ j, deltaLine a z x₀ (u j) from
        canonicalExteriorPotential_add_sum_dirac ha0 ha1 hbc hη_Δ Finset.univ u hz,
        canonicalExteriorPotential_eqOn_of_subset ha0 ha1 hb hbc hc hη_Δ hz]
      simp_rw [deltaLine_def, Finset.sum_sub_distrib]; dsimp [C_u]; ring
    have hsum_w : ∑ i : Fin I.card, W_u (x i) = ∑ i : Fin I.card,
        (W_Δ (x i) + ∑ j : Fin Iᶜ.card, lineKernel a (x i - u j)) - (I.card : ℝ) * C_u := by
      rw [Finset.sum_congr rfl fun i _ ↦
        hW_rel (x i) (Ioo_subset_Icc_self (mem_canonicalBox.mp hx_box i))]
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    have hE : canonicalEnergy a k' W_Δ (e (x, u)) = canonicalEnergy a I.card W_u x +
        ((I.card : ℝ) * C_u + canonicalEnergy a Iᶜ.card W_Δ u) := by
      rw [energy_split W_Δ I e₁ e₂ (e (x, u)) x u (hx' x u) (hu' x u)]
      simp only [canonicalEnergy_def]; linarith
    dsimp only [wΔ, w_u, B_u]; rw [canonicalInsideWeight_def, canonicalInsideWeight_def, hE,
      mul_add, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le, mul_comm]
  let L_u := (ENNReal.ofReal Z_u)⁻¹ * ∫⁻ x' in box, w_u x' * ind (res (e (x', u)))
  have hw_u_m : Measurable w_u := (meas_weight ha0 I.card ((measurable_canonicalExteriorPotential
    (x₀ := x₀) ha0 ha1 hbc).comp measurable_prodMk_left)).ennreal_ofReal
  have hZ_int : ∫⁻ x in box, w_u x = ENNReal.ofReal Z_u := by
    rw [← ofReal_integral_eq_lintegral_ofReal
      (integrableOn_canonicalInsideWeight a β b c ha0 I.card hW_u)
      (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]; rfl
  rw [setLIntegral_congr_fun (measurableSet_canonicalBox b c I.card) (g := fun x ↦
      (ENNReal.ofReal B_u * L_u) * w_u x) fun x hx_b ↦ by rw [hw_rel x hx_b, hγ_Λ x hx_b]; ring,
    lintegral_const_mul _ hw_u_m, hZ_int, mul_assoc (ENNReal.ofReal B_u), show L_u *
      ENNReal.ofReal Z_u = ∫⁻ x' in box, w_u x' * ind (res (e (x', u))) from by
        dsimp [L_u]; rw [mul_comm, ← mul_assoc, ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr
          (canonicalPartitionFn_pos (β := β) ha0 hbc I.card hW_u)).ne' ENNReal.ofReal_ne_top,
          one_mul], ← lintegral_const_mul' (ENNReal.ofReal B_u)
      (fun x' ↦ w_u x' * ind (res (e (x', u)))) ENNReal.ofReal_ne_top]
  exact setLIntegral_congr_fun (measurableSet_canonicalBox b c I.card) fun x' hx_b ↦ by
    rw [← mul_assoc, ← hw_rel x' hx_b]

end Papers.arxiv_2609_28503
