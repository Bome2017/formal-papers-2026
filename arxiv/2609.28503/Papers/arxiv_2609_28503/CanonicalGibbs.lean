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
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Papers.arxiv_2609_28503.CanonicalKernels
public import Papers.arxiv_2609_28503.FiniteDisplacements
public import Papers.arxiv_2609_28503.StationaryMatching
public import Papers.arxiv_2609_28503.WeakLimitFluctuations

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Papers.arxiv_2609_28503.CircleInvariance
import Papers.arxiv_2609_28503.CircleToLine
import Papers.arxiv_2609_28503.CircleToLineDeletion
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.MeasureTheory.Measure.Measurability

/-!
# Canonical DLR Gibbs Property and Joint Non-Vacuity Witnesses

Formalization of Section 6.3, Theorem , and unconditional joint non-vacuity witnesses for all
four main results of Yan Ru
Pei, "Uniform displacement bounds and Gibbs limits for periodic one-dimensional Riesz gases"
(`arXiv:2609.28503v1`), under standard Lean axioms.

## Main Declarations

- `ae_isGoodPVConfig_of_weak_limit`: every weak accumulation point $\mu$ of $(\mu_N)_{N \ge 1}$
  is supported on the spatial principal-value class `IsGoodPVConfig a`.
- `bind_canonicalGibbsKernel_eq_of_weak_limit`: canonical DLR invariance identity
  $\mu \gamma_\Lambda = \mu$ for every bounded open interval $\Lambda = (b, c)$ and reference
  point $x_0$.
- `condExp_canonicalSigma_eq_canonicalGibbsKernel_of_weak_limit`: canonical conditional
  expectation identity $\mathbb{E}_\mu[F \mid \xi|_{\Lambda^c}, \xi(\Lambda)] = \gamma_\Lambda F$
  a.s..
- `canonical_gibbs_property_of_weak_limit`: full Canonical Gibbs Property theorem, combining
  a.s. uniform principal-value convergence,
  canonical conditioning, explicit Gibbs density, reference-point and cutoff-center invariance,
  and nested-interval consistency.
- `witness_main_theorems_nonvacuous`: unconditional joint non-vacuity witness simultaneously
  instantiating , , , and
   (with strictly positive limiting Fourier second moment).
-/

public section

noncomputable section

namespace Papers.arxiv_2609_28503

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators CompactlySupported ENNReal NNReal Topology

/-! ### 1. Measurable Principal-Value Event and Full Measure under Weak Limits -/

private lemma log_le_rpow_div_self {r t : ℝ} (hr : 0 < r) (ht : 0 < t) :
    Real.log t ≤ t ^ r / r := by
  have h1 : Real.log (t ^ r) ≤ t ^ r - 1 :=
    Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos ht r)
  rw [Real.log_rpow ht] at h1
  rw [le_div_iff₀ hr]; linarith

private def shellDecayTerm (a : ℝ) (Z n : ℕ) (η : CountingMeasure ℝ) : ℝ :=
  ((η : Measure ℝ).real (Icc ((n : ℝ) - (Z : ℝ)) ((n : ℝ) + (Z : ℝ))) +
    (η : Measure ℝ).real (Icc (-((n : ℝ) + (Z : ℝ))) (-((n : ℝ) - (Z : ℝ))))) *
    ((n + 1 : ℕ) : ℝ) ^ (a - 1)

private def goodPVMeasurableSet (a : ℝ) : Set (CountingMeasure ℝ) :=
  (⋂ m : ℕ, isConvergentExterior a (-((m + 1 : ℕ) : ℝ)) ((m + 1 : ℕ) : ℝ) 0) ∩
    {η : CountingMeasure ℝ | ∀ Z : ℕ, Tendsto (fun n : ℕ ↦ shellDecayTerm a Z n η) atTop (𝓝 0)}

private lemma measurable_measureReal_Icc (u v : ℝ) :
    Measurable fun η : CountingMeasure ℝ ↦ (η : Measure ℝ).real (Icc u v) :=
  ENNReal.measurable_toReal.comp
    ((Measure.measurable_coe measurableSet_Icc).comp CountingMeasure.measurable_toMeasure)

private lemma measurableSet_goodPVMeasurableSet {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    MeasurableSet (goodPVMeasurableSet a) := by
  refine (MeasurableSet.iInter fun m ↦
    measurableSet_isConvergentExterior ha0 ha1 _ _ 0).inter ?_
  have hrew : {η : CountingMeasure ℝ |
      ∀ Z : ℕ, Tendsto (fun n : ℕ ↦ shellDecayTerm a Z n η) atTop (𝓝 0)} =
      ⋂ Z : ℕ, ⋂ k : ℕ, ⋃ N₀ : ℕ, ⋂ (n : ℕ) (_ : N₀ ≤ n),
        {η : CountingMeasure ℝ | shellDecayTerm a Z n η ≤ 1 / (k + 1 : ℝ)} := by
    ext η
    simp only [mem_ofPred_eq, mem_iInter, mem_iUnion]
    have hnn (Z n : ℕ) : 0 ≤ shellDecayTerm a Z n η := by
      dsimp only [shellDecayTerm]; positivity
    constructor
    · intro h Z k
      obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
        (Metric.tendsto_nhds.mp (h Z) (1 / (k + 1 : ℝ)) (by positivity))
      refine ⟨N₀, fun n hn ↦ ?_⟩
      have hlt := hN₀ n hn
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hnn Z n)] at hlt
      exact hlt.le
    · intro h Z
      rw [Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
      obtain ⟨N₀, hN₀⟩ := h Z k
      refine eventually_atTop.mpr ⟨N₀, fun n hn ↦ ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hnn Z n)]
      exact (hN₀ n hn).trans_lt hk
  rw [hrew]
  refine .iInter fun Z ↦ .iInter fun _ ↦ .iUnion fun _ ↦ .iInter fun n ↦ .iInter fun _ ↦ ?_
  exact measurableSet_le
    (((measurable_measureReal_Icc _ _).add (measurable_measureReal_Icc _ _)).mul measurable_const)
    measurable_const

private lemma isGoodPVConfig_of_mem_goodPVMeasurableSet {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    {η : CountingMeasure ℝ} (hη : η ∈ goodPVMeasurableSet a) : IsGoodPVConfig a η := by
  obtain ⟨hconv, hshell⟩ := hη
  rw [mem_iInter] at hconv
  let W_lim (x : ℝ) : ℝ := limUnder atTop (fun m : ℕ ↦ partialExteriorPotential a 0 m η x)
  rw [isGoodPVConfig_def]
  refine ⟨fun x x' ↦ W_lim x - W_lim x', fun R Z ε hR hZ hε ↦ ?_⟩
  let M : ℕ := ⌈R⌉₊
  have hMR : R ≤ ((M + 1 : ℕ) : ℝ) := by
    push_cast; linarith [Nat.le_ceil R]
  have hM_lt : -((M + 1 : ℕ) : ℝ) < ((M + 1 : ℕ) : ℝ) := by push_cast; linarith
  have hlim_M := canonicalExteriorPotential_eq_lim ha0 ha1 hM_lt (hconv M)
  have hW_eq (x : ℝ) (hx : x ∈ Icc (-R) R) :
      canonicalExteriorPotential a (-((M + 1 : ℕ) : ℝ)) ((M + 1 : ℕ) : ℝ) 0 η x = W_lim x := by
    have hxM : x ∈ Icc (-((M + 1 : ℕ) : ℝ)) ((M + 1 : ℕ) : ℝ) :=
      ⟨by linarith [hx.1], by linarith [hx.2]⟩
    rw [canonicalExteriorPotential_def]
    split_ifs with h'
    · rfl
    · exact absurd ⟨hconv M, hxM⟩ h'
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hlim_M (ε / 4)
    (by positivity))
  let Z' : ℕ := ⌈Z⌉₊ + 2
  have hZ_le : Z + 1 ≤ (Z' : ℝ) := by dsimp [Z']; push_cast; linarith [Nat.le_ceil Z]
  let C_R : ℝ := 2 * R * a * (1 / 2 : ℝ) ^ (a - 1) * (1 / 2 : ℝ) ^ (a - 1)
  have hCR_nn : 0 ≤ C_R := by positivity
  have htend_scaled : Tendsto (fun n : ℕ ↦ C_R * shellDecayTerm a Z' n η) atTop (𝓝 0) := by
    simpa [mul_zero] using (hshell Z').const_mul C_R
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp htend_scaled (ε / 4)
    (by positivity))
  let L₀ : ℝ := max (max (N₁ : ℝ) (N₂ : ℝ)) (4 * R + 2 * (Z' : ℝ) + 4)
  refine ⟨L₀, fun L hL x hx x' hx' z hz ↦ ?_⟩
  have hL_nn : 0 ≤ L := by
    have : 4 * R + 2 * (Z' : ℝ) + 4 ≤ L := (le_max_right _ _).trans hL
    linarith
  let n : ℕ := ⌊L⌋₊
  have hn_le : (n : ℝ) ≤ L := Nat.floor_le hL_nn
  have hL_lt : L < (n : ℝ) + 1 := Nat.lt_floor_add_one L
  have hn_N₁ : N₁ ≤ n := Nat.le_floor ((le_max_left _ _).trans ((le_max_left _ _).trans hL))
  have hn_N₂ : N₂ ≤ n := Nat.le_floor ((le_max_right _ _).trans ((le_max_left _ _).trans hL))
  have hn_big : 4 * R + 2 * (Z' : ℝ) + 3 ≤ (n : ℝ) := by
    have : 4 * R + 2 * (Z' : ℝ) + 4 ≤ L := (le_max_right _ _).trans hL
    linarith
  have happrox (u : ℝ) (hu : u ∈ Icc (-R) R) :
      |shiftedPartialExteriorPotential a 0 z L η u - W_lim u| ≤ ε / 2 := by
    have h1 : |partialExteriorPotential a 0 n η u - W_lim u| ≤ ε / 4 := by
      have huM : u ∈ Icc (-((M + 1 : ℕ) : ℝ)) ((M + 1 : ℕ) : ℝ) :=
        ⟨by linarith [hu.1], by linarith [hu.2]⟩
      have hd := hN₁ n hn_N₁ u huM
      rw [Real.dist_eq, hW_eq u hu, abs_sub_comm] at hd
      exact hd.le
    have h2 : |shiftedPartialExteriorPotential a 0 z L η u -
        partialExteriorPotential a 0 n η u| ≤ ε / 4 := by
      let A : Set ℝ := Icc (z - L) (z + L)
      let B : Set ℝ := Icc (-(n : ℝ)) (n : ℝ)
      let S_pos : Set ℝ := Icc ((n : ℝ) - (Z' : ℝ)) ((n : ℝ) + (Z' : ℝ))
      let S_neg : Set ℝ := Icc (-((n : ℝ) + (Z' : ℝ))) (-((n : ℝ) - (Z' : ℝ)))
      let S_ann : Set ℝ := S_pos ∪ S_neg
      have hS_ann_m : MeasurableSet S_ann := measurableSet_Icc.union measurableSet_Icc
      have hS_ann_fin : (η : Measure ℝ) S_ann < ∞ :=
        (measure_union_le S_pos S_neg).trans_lt (ENNReal.add_lt_top.mpr
          ⟨isCompact_Icc.measure_lt_top, isCompact_Icc.measure_lt_top⟩)
      have hcont_d : Continuous fun y : ℝ ↦ deltaLine a u 0 y := by
        simp_rw [deltaLine_def, lineKernel_def]; fun_prop (disch := exact Or.inr ha0.le)
      have hA_int : Integrable (A.indicator (deltaLine a u 0)) (η : Measure ℝ) :=
        (hcont_d.continuousOn.integrableOn_compact isCompact_Icc).integrable_indicator
          measurableSet_Icc
      have hB_int : Integrable (B.indicator (deltaLine a u 0)) (η : Measure ℝ) :=
        (hcont_d.continuousOn.integrableOn_compact isCompact_Icc).integrable_indicator
          measurableSet_Icc
      have hdiff_eq : shiftedPartialExteriorPotential a 0 z L η u -
          partialExteriorPotential a 0 n η u =
          ∫ y, (A.indicator (deltaLine a u 0) y - B.indicator (deltaLine a u 0) y)
            ∂(η : Measure ℝ) := by
        rw [shiftedPartialExteriorPotential_def, partialExteriorPotential_def,
          ← integral_indicator measurableSet_Icc, ← integral_indicator measurableSet_Icc,
          ← integral_sub hA_int hB_int]
      have hpt (y : ℝ) : |A.indicator (deltaLine a u 0) y - B.indicator (deltaLine a u 0) y| ≤
          S_ann.indicator (fun _ ↦ C_R * ((n + 1 : ℕ) : ℝ) ^ (a - 1)) y := by
        have hsub_ann (hy : (y ∈ A ∧ y ∉ B) ∨ (y ∉ A ∧ y ∈ B)) : y ∈ S_ann := by
          rcases hy with ⟨hyA, hyB⟩ | ⟨hyA, hyB⟩
          · rw [mem_Icc, not_and_or, not_le, not_le] at hyB
            rcases hyB with hlt | hgt
            · exact Or.inr ⟨by linarith [hyA.1, hz.1], by linarith⟩
            · exact Or.inl ⟨by linarith, by linarith [hyA.2, hz.2]⟩
          · rw [mem_Icc, not_and_or, not_le, not_le] at hyA
            rcases hyA with hlt | hgt
            · exact Or.inr ⟨by linarith [hyB.1], by linarith [hz.2]⟩
            · exact Or.inl ⟨by linarith [hz.1], by linarith [hyB.2]⟩
        have hfar (hy : y ∈ S_ann) : |deltaLine a u 0 y| ≤ C_R * ((n + 1 : ℕ) : ℝ) ^ (a - 1) := by
          have hy_abs : (n : ℝ) - (Z' : ℝ) ≤ |y| := by
            rcases hy with hpos | hneg
            · exact hpos.1.trans (le_abs_self y)
            · have : (n : ℝ) - (Z' : ℝ) ≤ -y := by linarith [hneg.2]
              exact this.trans (neg_le_abs y)
          have h2R1 : 2 * R + 1 ≤ |y| := by linarith
          have hhalf : ((n + 1 : ℕ) : ℝ) / 2 ≤ |y| := by push_cast; linarith
          have hrect := rectSupNorm_deltaLine_le_of_far ha0 ha1 hR h2R1
          have h0R : (0 : ℝ) ∈ Icc (-R) R := ⟨by linarith, hR⟩
          have habs := (abs_le_rectSupNorm (continuous_deltaLine ha0 y).continuousOn hu h0R).trans
            hrect
          have hpow : |y| ^ (a - 1) ≤ (1 / 2 : ℝ) ^ (a - 1) * ((n + 1 : ℕ) : ℝ) ^ (a - 1) := by
            have h1 := Real.rpow_le_rpow_of_nonpos (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) / 2)
              hhalf (by linarith : a - 1 ≤ 0)
            rwa [div_eq_mul_inv, ← one_div, Real.mul_rpow (by positivity) (by positivity),
              mul_comm] at h1
          exact habs.trans ((mul_le_mul_of_nonneg_left hpow (by positivity)).trans_eq
            (by dsimp [C_R]; ring))
        by_cases hyA : y ∈ A <;> by_cases hyB : y ∈ B
        · simp only [indicator_of_mem hyA, indicator_of_mem hyB, sub_self, abs_zero]
          exact indicator_nonneg (fun _ _ ↦ by positivity) y
        · have hyS := hsub_ann (Or.inl ⟨hyA, hyB⟩)
          simp only [indicator_of_mem hyA, indicator_of_notMem hyB, sub_zero,
            indicator_of_mem hyS]
          exact hfar hyS
        · have hyS := hsub_ann (Or.inr ⟨hyA, hyB⟩)
          simp only [indicator_of_notMem hyA, indicator_of_mem hyB, zero_sub, abs_neg,
            indicator_of_mem hyS]
          exact hfar hyS
        · simp only [indicator_of_notMem hyA, indicator_of_notMem hyB, sub_self, abs_zero]
          exact indicator_nonneg (fun _ _ ↦ by positivity) y
      have hbound : |shiftedPartialExteriorPotential a 0 z L η u -
          partialExteriorPotential a 0 n η u| ≤ C_R * shellDecayTerm a Z' n η := by
        rw [hdiff_eq]
        refine (abs_integral_le_integral_abs).trans ?_
        have hint_S : Integrable (S_ann.indicator fun _ ↦ C_R * ((n + 1 : ℕ) : ℝ) ^ (a - 1))
            (η : Measure ℝ) :=
          (integrableOn_const hS_ann_fin.ne).integrable_indicator hS_ann_m
        refine (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _) hint_S
          (ae_of_all _ hpt)).trans ?_
        rw [integral_indicator hS_ann_m, setIntegral_const, smul_eq_mul]
        have hm_le : (η : Measure ℝ).real S_ann ≤
            (η : Measure ℝ).real S_pos + (η : Measure ℝ).real S_neg :=
          measureReal_union_le S_pos S_neg
        calc (η : Measure ℝ).real S_ann * (C_R * ((n + 1 : ℕ) : ℝ) ^ (a - 1))
            ≤ ((η : Measure ℝ).real S_pos + (η : Measure ℝ).real S_neg) *
                (C_R * ((n + 1 : ℕ) : ℝ) ^ (a - 1)) :=
              mul_le_mul_of_nonneg_right hm_le (by positivity)
          _ = C_R * shellDecayTerm a Z' n η := by dsimp [shellDecayTerm, S_pos, S_neg]; ring
      have hlt := hN₂ n hn_N₂
      rw [Real.dist_eq, sub_zero,
        abs_of_nonneg (mul_nonneg hCR_nn (by dsimp [shellDecayTerm]; positivity))] at hlt
      exact hbound.trans hlt.le
    have htri := abs_sub_le (shiftedPartialExteriorPotential a 0 z L η u)
      (partialExteriorPotential a 0 n η u) (W_lim u)
    linarith
  have hcoc : shiftedPartialExteriorPotential a x' z L η x =
      shiftedPartialExteriorPotential a 0 z L η x -
        shiftedPartialExteriorPotential a 0 z L η x' := by
    have hcont (u : ℝ) : Continuous fun y : ℝ ↦ deltaLine a u 0 y := by
      simp_rw [deltaLine_def, lineKernel_def]; fun_prop (disch := exact Or.inr ha0.le)
    rw [shiftedPartialExteriorPotential_def, shiftedPartialExteriorPotential_def,
      shiftedPartialExteriorPotential_def,
      ← integral_sub ((hcont x).continuousOn.integrableOn_compact isCompact_Icc)
        ((hcont x').continuousOn.integrableOn_compact isCompact_Icc)]
    exact setIntegral_congr_fun measurableSet_Icc fun y _ ↦ by simp only [deltaLine_def]; ring
  rw [hcoc, show (shiftedPartialExteriorPotential a 0 z L η x -
      shiftedPartialExteriorPotential a 0 z L η x') - (W_lim x - W_lim x') =
      (shiftedPartialExteriorPotential a 0 z L η x - W_lim x) -
        (shiftedPartialExteriorPotential a 0 z L η x' - W_lim x') by ring]
  exact (abs_sub _ _).trans (by linarith [happrox x hx, happrox x' hx'])

private lemma measureReal_matchingMeasure_Icc_le_of_log_envelope {U B b : ℝ}
    (hU : U ∈ Icc 0 1) (hB : 0 ≤ B) (hb : 0 ≤ b) {q : ℤ → ℝ}
    (hq : ∀ j : ℤ, |q j| ≤ B + b * Real.log (2 + |(j : ℝ)|))
    (c Z : ℝ) (hZ : 0 ≤ Z) :
    let J₀ : ℝ := max 4 ((8 * (B + 2 * b + 1)) ^ 2)
    let M : ℝ := B + b * Real.log (2 + max J₀ (2 * (|c| + Z + 1)))
    (matchingMeasure (fun k ↦ (k : ℝ) + U + q k) : Measure ℝ).real (Icc (c - Z) (c + Z)) ≤
      2 * (Z + 1 + M) + 3 := by
  intro J₀ M
  let y : ℤ → ℝ := fun k ↦ (k : ℝ) + U + q k
  have hy_abs := tendsto_abs_atTop_of_log_envelope (U := U) hq
  have hfin := finite_labelSet_of_tendsto_abs hy_abs (Metric.isBounded_Icc (c - Z) (c + Z))
  have hreal_eq : (matchingMeasure y : Measure ℝ).real (Icc (c - Z) (c + Z)) =
      ((labelCutoffFinset y (Icc (c - Z) (c + Z))).card : ℝ) := by
    have hint := setIntegral_matchingMeasure_eq_sum hy_abs measurableSet_Icc
      (Metric.isBounded_Icc (c - Z) (c + Z)) (fun _ ↦ (1 : ℝ))
    rw [setIntegral_const, smul_eq_mul, mul_one, Finset.sum_const, nsmul_eq_mul, mul_one] at hint
    exact hint
  rw [hreal_eq]
  have hJ₀_pos : 0 < J₀ := lt_of_lt_of_le (by norm_num) (le_max_left 4 _)
  have hM_nn : 0 ≤ M := add_nonneg hB (mul_nonneg hb (Real.log_nonneg
    (by linarith [le_max_left J₀ (2 * (|c| + Z + 1))])))
  have hsub : labelCutoffFinset y (Icc (c - Z) (c + Z)) ⊆
      Finset.Icc (⌊c - (Z + 1 + M)⌋) (⌈c + (Z + 1 + M)⌉) := by
    intro j hj
    have hyj := (mem_labelCutoffFinset hfin).mp hj
    have hyj_abs : |y j| ≤ |c| + Z := by
      have h1 : |y j - c| ≤ Z := abs_le.mpr ⟨by linarith [hyj.1], by linarith [hyj.2]⟩
      have h2 := abs_add_le (y j - c) c
      rw [sub_add_cancel] at h2
      linarith
    have hj_le : |(j : ℝ)| ≤ max J₀ (2 * (|c| + Z + 1)) := by
      by_cases hjJ : |(j : ℝ)| ≤ J₀
      · exact hjJ.trans (le_max_left _ _)
      · push Not at hjJ
        have hsqrt : Real.sqrt (2 + |(j : ℝ)|) ≤ |(j : ℝ)| / (4 * (B + 2 * b + 1)) := by
          have h4 : 4 ≤ |(j : ℝ)| := (le_max_left _ _).trans hjJ.le
          have hsq : (8 * (B + 2 * b + 1)) ^ 2 ≤ |(j : ℝ)| := (le_max_right _ _).trans hjJ.le
          have h2j : 2 + |(j : ℝ)| ≤ 2 * |(j : ℝ)| := by linarith
          rw [Real.sqrt_le_left (by positivity)]
          have hden : 0 < 4 * (B + 2 * b + 1) := by positivity
          rw [div_pow, le_div_iff₀ (pow_pos hden 2)]
          have : (4 * (B + 2 * b + 1)) ^ 2 * 2 ≤ (8 * (B + 2 * b + 1)) ^ 2 := by nlinarith
          nlinarith
        have hlog : Real.log (2 + |(j : ℝ)|) ≤ 2 * Real.sqrt (2 + |(j : ℝ)|) := by
          have h := log_le_rpow_div_self (r := (1 / 2 : ℝ)) (by norm_num) (by positivity :
            0 < 2 + |(j : ℝ)|)
          rw [← Real.sqrt_eq_rpow] at h
          linarith
        have hqj : |q j| ≤ |(j : ℝ)| / 2 := by
          have h4 : 4 ≤ |(j : ℝ)| := (le_max_left _ _).trans hjJ.le
          have hsq : (8 * (B + 2 * b + 1)) ^ 2 ≤ |(j : ℝ)| := (le_max_right _ _).trans hjJ.le
          have h1 : B ≤ |(j : ℝ)| / 4 := by nlinarith
          have h2 : b * Real.log (2 + |(j : ℝ)|) ≤ |(j : ℝ)| / 4 := by
            have h3 : b * (2 * Real.sqrt (2 + |(j : ℝ)|)) ≤
                b * (2 * (|(j : ℝ)| / (4 * (B + 2 * b + 1)))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsqrt (by norm_num)) hb
            have h4' : b * (2 * (|(j : ℝ)| / (4 * (B + 2 * b + 1)))) ≤ |(j : ℝ)| / 4 := by
              have hden : 0 < 4 * (B + 2 * b + 1) := by positivity
              rw [show b * (2 * (|(j : ℝ)| / (4 * (B + 2 * b + 1)))) =
                  (2 * b * |(j : ℝ)|) / (4 * (B + 2 * b + 1)) by ring,
                div_le_div_iff₀ hden (by norm_num : (0 : ℝ) < 4)]
              nlinarith [abs_nonneg (j : ℝ)]
            exact (mul_le_mul_of_nonneg_left hlog hb).trans (h3.trans h4')
          exact (hq j).trans (by linarith)
        have hU1 : |U| ≤ 1 := abs_le.mpr ⟨by linarith [hU.1], hU.2⟩
        have hrev : |(j : ℝ)| - |U + q j| ≤ |y j| := by
          have h := abs_sub_abs_le_abs_sub (j : ℝ) (-(U + q j))
          rw [abs_neg, show (j : ℝ) - -(U + q j) = y j by dsimp [y]; ring] at h
          exact h
        have hUq : |U + q j| ≤ 1 + |(j : ℝ)| / 2 :=
          (abs_add_le U (q j)).trans (add_le_add hU1 hqj)
        exact (by linarith : |(j : ℝ)| ≤ 2 * (|c| + Z + 1)).trans (le_max_right _ _)
    have hqj_M : |q j| ≤ M := (hq j).trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) (by linarith)) hb))
    have hq_b := abs_le.mp hqj_M
    rw [Finset.mem_Icc]
    refine ⟨Int.floor_le_iff.mpr ?_, Int.le_ceil_iff.mpr ?_⟩
    · linarith [hyj.1, hU.2, hq_b.2]
    · linarith [hyj.2, hU.1, hq_b.1]
  have hcard : ((labelCutoffFinset y (Icc (c - Z) (c + Z))).card : ℝ) ≤
      ((Finset.Icc (⌊c - (Z + 1 + M)⌋) (⌈c + (Z + 1 + M)⌉)).card : ℝ) :=
    Nat.cast_le.mpr (Finset.card_le_card hsub)
  refine hcard.trans ?_
  rw [Int.card_Icc]
  have hlo : c - (Z + 1 + M) - 1 < (⌊c - (Z + 1 + M)⌋ : ℝ) := by
    linarith [Int.lt_floor_add_one (c - (Z + 1 + M))]
  have hhi : (⌈c + (Z + 1 + M)⌉ : ℝ) < c + (Z + 1 + M) + 1 := Int.ceil_lt_add_one _
  have hnonneg : (0 : ℤ) ≤ ⌈c + (Z + 1 + M)⌉ + 1 - ⌊c - (Z + 1 + M)⌋ := by
    have : (⌊c - (Z + 1 + M)⌋ : ℝ) ≤ (⌈c + (Z + 1 + M)⌉ : ℝ) :=
      (Int.floor_le _).trans ((by linarith : c - (Z + 1 + M) ≤ c + (Z + 1 + M)).trans
        (Int.le_ceil _))
    have : ⌊c - (Z + 1 + M)⌋ ≤ ⌈c + (Z + 1 + M)⌉ := by exact_mod_cast this
    omega
  rw [← Int.cast_natCast, Int.toNat_of_nonneg hnonneg]
  push_cast
  linarith

private lemma mem_goodPVMeasurableSet_of_log_envelope {a U B b : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hU : U ∈ Icc 0 1) (hB : 0 ≤ B) (hb : 0 ≤ b) {q : ℤ → ℝ}
    (hq : ∀ j : ℤ, |q j| ≤ B + b * Real.log (2 + |(j : ℝ)|)) :
    matchingMeasure (fun k ↦ (k : ℝ) + U + q k) ∈ goodPVMeasurableSet a := by
  have hgood := isGoodPVConfig_of_log_envelope ha0 ha1 hU hB hb hq
  refine ⟨mem_iInter.mpr fun m ↦ (isGoodPVConfig_tendstoUniformlyOn_shifted
    (b := -((m + 1 : ℕ) : ℝ)) (c := ((m + 1 : ℕ) : ℝ)) (x₀ := 0) (z := 0) ha0 ha1
    (by push_cast; linarith) hgood).1, fun Z ↦ ?_⟩
  let r : ℝ := (1 - a) / 2
  have hr : 0 < r := by dsimp [r]; linarith
  let J₀ : ℝ := max 4 ((8 * (B + 2 * b + 1)) ^ 2)
  let C_Z : ℝ := 2 + J₀ + 2 * ((Z : ℝ) + 1)
  have hCZ_pos : 0 < C_Z := by dsimp [C_Z, J₀]; positivity
  have hdom (n : ℕ) : shellDecayTerm a Z n (matchingMeasure (fun k ↦ (k : ℝ) + U + q k)) ≤
      (4 * ((Z : ℝ) + 1 + B) + 6) * ((n + 1 : ℕ) : ℝ) ^ (a - 1) +
        (4 * b / r * C_Z ^ r) * ((n + 1 : ℕ) : ℝ) ^ (-r) := by
    have hpos := measureReal_matchingMeasure_Icc_le_of_log_envelope hU hB hb hq (n : ℝ) (Z : ℝ)
      (Nat.cast_nonneg Z)
    have hneg := measureReal_matchingMeasure_Icc_le_of_log_envelope hU hB hb hq (-(n : ℝ)) (Z : ℝ)
      (Nat.cast_nonneg Z)
    rw [show -(n : ℝ) - (Z : ℝ) = -((n : ℝ) + (Z : ℝ)) by ring,
      show -(n : ℝ) + (Z : ℝ) = -((n : ℝ) - (Z : ℝ)) by ring, abs_neg] at hneg
    have harg : 2 + max J₀ (2 * (|(n : ℝ)| + (Z : ℝ) + 1)) ≤ C_Z * ((n + 1 : ℕ) : ℝ) := by
      rw [abs_of_nonneg (Nat.cast_nonneg n)]
      have h1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
      have hJ : J₀ ≤ J₀ * ((n + 1 : ℕ) : ℝ) := le_mul_of_one_le_right (by dsimp [J₀]; positivity) h1
      have hmax : max J₀ (2 * ((n : ℝ) + (Z : ℝ) + 1)) ≤ J₀ + 2 * ((n : ℝ) + (Z : ℝ) + 1) :=
        max_le (by linarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) Z])
          (by linarith [show 0 ≤ J₀ by dsimp [J₀]; positivity])
      dsimp [C_Z]
      push_cast
      nlinarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) Z,
        show 0 ≤ J₀ by dsimp [J₀]; positivity]
    have hlog_le : Real.log (2 + max J₀ (2 * (|(n : ℝ)| + (Z : ℝ) + 1))) ≤
        (C_Z ^ r / r) * ((n + 1 : ℕ) : ℝ) ^ r := by
      have h1 := log_le_rpow_div_self hr (by positivity :
        0 < 2 + max J₀ (2 * (|(n : ℝ)| + (Z : ℝ) + 1)))
      have h2 := Real.rpow_le_rpow (by positivity) harg hr.le
      rw [Real.mul_rpow hCZ_pos.le (by positivity)] at h2
      exact h1.trans ((div_le_div_of_nonneg_right h2 hr.le).trans_eq (by ring))
    have hrpow_mul : ((n + 1 : ℕ) : ℝ) ^ r * ((n + 1 : ℕ) : ℝ) ^ (a - 1) =
        ((n + 1 : ℕ) : ℝ) ^ (-r) := by
      rw [← Real.rpow_add (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ))]
      congr 1; dsimp [r]; ring
    dsimp only [shellDecayTerm]
    have hsum_le :
        (matchingMeasure (fun k ↦ (k : ℝ) + U + q k) : Measure ℝ).real
            (Icc ((n : ℝ) - (Z : ℝ)) ((n : ℝ) + (Z : ℝ))) +
          (matchingMeasure (fun k ↦ (k : ℝ) + U + q k) : Measure ℝ).real
            (Icc (-((n : ℝ) + (Z : ℝ))) (-((n : ℝ) - (Z : ℝ)))) ≤
        (4 * ((Z : ℝ) + 1 + B) + 6) + (4 * b / r * C_Z ^ r) * ((n + 1 : ℕ) : ℝ) ^ r := by
      have htmp : 4 * b * Real.log (2 + max J₀ (2 * (|(n : ℝ)| + (Z : ℝ) + 1))) ≤
          (4 * b / r * C_Z ^ r) * ((n + 1 : ℕ) : ℝ) ^ r := by
        calc 4 * b * Real.log (2 + max J₀ (2 * (|(n : ℝ)| + (Z : ℝ) + 1)))
            ≤ 4 * b * ((C_Z ^ r / r) * ((n + 1 : ℕ) : ℝ) ^ r) :=
              mul_le_mul_of_nonneg_left hlog_le (by positivity)
          _ = (4 * b / r * C_Z ^ r) * ((n + 1 : ℕ) : ℝ) ^ r := by ring
      linarith
    calc _ ≤ ((4 * ((Z : ℝ) + 1 + B) + 6) + (4 * b / r * C_Z ^ r) * ((n + 1 : ℕ) : ℝ) ^ r) *
            ((n + 1 : ℕ) : ℝ) ^ (a - 1) :=
          mul_le_mul_of_nonneg_right hsum_le (by positivity)
      _ = (4 * ((Z : ℝ) + 1 + B) + 6) * ((n + 1 : ℕ) : ℝ) ^ (a - 1) +
            (4 * b / r * C_Z ^ r) * (((n + 1 : ℕ) : ℝ) ^ r * ((n + 1 : ℕ) : ℝ) ^ (a - 1)) := by
          ring
      _ = _ := by rw [hrpow_mul]
  refine squeeze_zero (fun n ↦ by dsimp [shellDecayTerm]; positivity) hdom ?_
  have ht1 : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ (a - 1)) atTop (𝓝 0) :=
    ((tendsto_rpow_neg_atTop (by linarith : 0 < -(a - 1))).comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))).congr fun n ↦ by
        dsimp [Function.comp_def]; rw [neg_neg]
  have ht2 : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ (-r)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hr).comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  simpa using (ht1.const_mul (4 * ((Z : ℝ) + 1 + B) + 6)).add (ht2.const_mul (4 * b / r * C_Z ^ r))

/-- Every weak accumulation point $\mu$ of $(\mu_N)_{N \ge 1}$ in
`ProbabilityMeasure (CountingMeasure ℝ)` is supported on the spatial principal-value class
`IsGoodPVConfig a`. -/
theorem ae_isGoodPVConfig_of_weak_limit {a β : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hβ : 0 < β)
    {μ : ProbabilityMeasure (CountingMeasure ℝ)}
    (hμ : MapClusterPt μ atTop
      (fun n : ℕ ↦ periodicEnsembleProb a β ha0 (by omega : 1 ≤ n + 1))) :
    ∀ᵐ ω ∂(μ : Measure (CountingMeasure ℝ)), IsGoodPVConfig a ω := by
  rcases ordered_lattice_matching_of_weak_limit ha0 ha1 hβ hμ with
    ⟨U, q, ξ, _, hU_mem, hq_meas, hξ_meas, hξ_law, _, _, hq_shift, _, _, hξ_rep, _, _, _, _, _, _,
      _, _, htail, _, _⟩
  let P₀ : Measure ℝ := volume.restrict (Ico (0 : ℝ) 1)
  have _ : IsProbabilityMeasure P₀ :=
    ProbabilityMeasure.isProbabilityMeasure_volume_restrict_Ico_zero_one
  have hq_law := marginal_eq_of_shift_invariant hq_meas hq_shift
  let c_tail : ℝ := expTailRate / Real.sqrt (constC a / β)
  have hc_pos : 0 < c_tail :=
    div_pos expTailRate_pos (Real.sqrt_pos.mpr (div_pos (constC_pos ha0 ha1) hβ))
  have hq_tail : ∀ j : ℤ, ∀ t ≥ 0, P₀.real {ω | t < |q j ω|} ≤ 2 * Real.exp (-c_tail * t) := by
    intro j t ht
    have hS : MeasurableSet {x : ℝ | t < |x|} :=
      measurableSet_lt measurable_const continuous_abs.measurable
    have heq : P₀.real {ω | t < |q j ω|} = P₀.real {ω | t < |q 0 ω|} := by
      rw [measureReal_def, measureReal_def,
        show {ω | t < |q j ω|} = (q j) ⁻¹' {x | t < |x|} from rfl,
        show {ω | t < |q 0 ω|} = (q 0) ⁻¹' {x | t < |x|} from rfl,
        ← Measure.map_apply (hq_meas j) hS, hq_law j, Measure.map_apply (hq_meas 0) hS]
    rw [heq]
    exact (htail t ht).trans_eq (by dsimp [c_tail]; congr 2; ring)
  have hae_S : ∀ᵐ ω ∂P₀, ξ ω ∈ goodPVMeasurableSet a := by
    filter_upwards [hξ_rep, ae_log_envelope_of_exp_tail hc_pos
      (by rw [div_lt_div_iff_of_pos_right hc_pos]; norm_num : 1 / c_tail < 2 / c_tail)
      hq_tail] with ω hξω ⟨B, hB, hqω⟩
    rw [hξω]
    exact mem_goodPVMeasurableSet_of_log_envelope ha0 ha1 (Ico_subset_Icc_self (hU_mem ω)) hB
      (by positivity) hqω
  have hae_map : ∀ᵐ η ∂(μ : Measure (CountingMeasure ℝ)), η ∈ goodPVMeasurableSet a := by
    rw [← hξ_law]
    exact (ae_map_iff hξ_meas.aemeasurable
      (measurableSet_goodPVMeasurableSet ha0 ha1)).mpr hae_S
  exact hae_map.mono fun _ h ↦ isGoodPVConfig_of_mem_goodPVMeasurableSet ha0 ha1 h

/-! ### 2. Canonical DLR Invariance and Conditional Expectation -/

private lemma measurable_matchingMeasure :
    Measurable (matchingMeasure : (ℤ → ℝ) → CountingMeasure ℝ) := by
  rw [show (matchingMeasure : (ℤ → ℝ) → CountingMeasure ℝ) = CountingMeasure.ofMeasure ∘
      fun y : ℤ → ℝ ↦ Measure.sum fun j : ℤ ↦ Measure.dirac (y j) from
    funext fun y ↦ by rw [Function.comp_apply, matchingMeasure_def]]
  exact CountingMeasure.measurable_ofMeasure.comp TauCeti.MeasureTheory.measurable_sum_dirac

/-- Canonical DLR invariance identity $\mu \gamma_\Lambda = \mu$ for every weak accumulation point
$\mu$ of $(\mu_N)_{N \ge 1}$, every bounded open interval $\Lambda = (b, c)$, and every reference
point $x_0 \in \mathbb{R}$. -/
theorem bind_canonicalGibbsKernel_eq_of_weak_limit {a β b c x₀ : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hβ : 0 < β) (hbc : b < c)
    {μ : ProbabilityMeasure (CountingMeasure ℝ)}
    (hμ : MapClusterPt μ atTop
      (fun n : ℕ ↦ periodicEnsembleProb a β ha0 (by omega : 1 ≤ n + 1))) :
    (μ : Measure (CountingMeasure ℝ)).bind
      (canonicalGibbsKernel a β b c x₀ ha0 ha1 hbc) =
    (μ : Measure (CountingMeasure ℝ)) := by
  let κ := canonicalGibbsKernel a β b c x₀ ha0 ha1 hbc
  have hprob_bind : IsProbabilityMeasure ((μ : Measure (CountingMeasure ℝ)).bind κ) :=
    isProbabilityMeasure_bind κ.measurable.aemeasurable
      (ae_of_all _ fun _ ↦ inferInstance)
  let μ_bind : ProbabilityMeasure (CountingMeasure ℝ) :=
    ⟨(μ : Measure (CountingMeasure ℝ)).bind κ, hprob_bind⟩
  suffices hprob_eq : μ_bind = μ from congrArg Subtype.val hprob_eq
  rw [ProbabilityTheory.probabilityMeasure_eq_iff_forall_laplace_compactlySupported]
  intro f hf
  obtain ⟨R_f, hR_f⟩ := f.hasCompactSupport.isBounded.subset_ball (0 : ℝ)
  let R : ℝ := max (max (max |b| |c|) R_f) 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hsub_bc : Ioo b c ⊆ Icc (-R) R := fun y hy ↦ by
    have hb : -R ≤ b := by
      linarith [(abs_le.mp (((le_max_left |b| |c|).trans (le_max_left _ R_f)).trans
        (le_max_left _ 1))).1]
    have hc : c ≤ R := by
      linarith [(abs_le.mp (((le_max_right |b| |c|).trans (le_max_left _ R_f)).trans
        (le_max_left _ 1))).2]
    exact ⟨hb.trans hy.1.le, hy.2.le.trans hc⟩
  have hsupp_f : tsupport f ⊆ Icc (-R) R := fun x hx ↦ by
    have hbx : |x| < R_f := by simpa [Metric.mem_ball, Real.dist_eq] using hR_f hx
    have hRf_R : R_f ≤ R := (le_max_right _ R_f).trans (le_max_left _ 1)
    exact abs_le.mp (hbx.le.trans hRf_R)
  let F : CountingMeasure ℝ → ℝ := fun ω ↦ Real.exp (-∫ x, f x ∂(ω : Measure ℝ))
  obtain ⟨hF_cont, hF_bd, hF_loc⟩ := laplaceCylinder_local f hf hsupp_f
  have hF_int_bind : Integrable F ((μ : Measure (CountingMeasure ℝ)).bind κ) :=
    Integrable.of_bound hF_cont.measurable.aestronglyMeasurable 1
      (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact hF_bd ω)
  change ∫ ω, F ω ∂((μ : Measure (CountingMeasure ℝ)).bind κ) =
    ∫ ω, F ω ∂(μ : Measure (CountingMeasure ℝ))
  rw [Measure.integral_bind κ.measurable.aemeasurable hF_int_bind]
  rcases exists_jointSkorokhod_matching_of_weak_limit ha0 ha1 hβ hμ with
    ⟨N_seq, hN_lim, hN2, U_seq, q_seq, ξ_seq, U, q, ξ,
      hU_seq_meas, hU_seq_mem, hq_seq_meas, hξ_seq_meas, hjoint,
      hU_meas, hU_mem, hq_meas, hξ_meas, hξ_law, hU_lim, hq_lim, hξ_lim,
      _, _, hq_shift, _, _, hξ_rep, _, hbind_vol, _, _, _, _, _, _, htail, _, _⟩
  let P₀ : Measure ℝ := volume.restrict (Ico (0 : ℝ) 1)
  have _ : IsProbabilityMeasure P₀ :=
    ProbabilityMeasure.isProbabilityMeasure_volume_restrict_Ico_zero_one
  have hm_joint (k : ℕ) :
      Measurable fun ω ↦ (U_seq k ω, fun j ↦ q_seq k j ω, ξ_seq k ω) :=
    (hU_seq_meas k).prodMk ((Measurable.of_eval (hq_seq_meas k)).prodMk (hξ_seq_meas k))
  have hm_unroot (k : ℕ) : Measurable fun z ↦
      (unrootedPhase z, unrootedDisp (N_seq k) z, unrootedMeasure (N_seq k) z) :=
    (measurable_unrootedPhase (N_seq k)).prodMk ((measurable_unrootedDisp (N_seq k)).prodMk
      (measurable_unrootedMeasure (Nat.le_of_succ_le (hN2 k))))
  have hξ_seq_law (k : ℕ) : P₀.map (ξ_seq k) = periodicEnsembleLaw a β (N_seq k) := by
    rw [show P₀.map (ξ_seq k) = (P₀.map fun ω ↦ (U_seq k ω, fun j ↦ q_seq k j ω,
        ξ_seq k ω)).map (Prod.snd ∘ Prod.snd) from
      (Measure.map_map (measurable_snd.comp measurable_snd) (hm_joint k)).symm,
      hjoint k, toMeasure_jointUnrootedLaw,
      Measure.map_map (measurable_snd.comp measurable_snd) (hm_unroot k)]
    exact map_unrootedMeasure_unrootingLaw ha0 β (Nat.le_of_succ_le (hN2 k))
  have hq_seq_law (k : ℕ) (j : ℤ) : P₀.map (q_seq k j) =
      (unrootingLaw a β (N_seq k)).map (fun z ↦ unrootedDisp (N_seq k) z j) := by
    let proj_q : ℝ × (ℤ → ℝ) × CountingMeasure ℝ → ℝ := fun p ↦ p.2.1 j
    have hproj : Measurable proj_q :=
      (measurable_pi_apply j).comp (measurable_fst.comp measurable_snd)
    rw [show P₀.map (q_seq k j) = (P₀.map fun ω ↦ (U_seq k ω, fun i ↦ q_seq k i ω,
        ξ_seq k ω)).map proj_q from (Measure.map_map hproj (hm_joint k)).symm,
      hjoint k, toMeasure_jointUnrootedLaw, Measure.map_map hproj (hm_unroot k)]
    rfl
  have hq_seq_sq (k : ℕ) (j : ℤ) : Integrable (fun ω ↦ (q_seq k j ω) ^ 2) P₀ :=
    (integrable_map_measure (continuous_pow 2).aestronglyMeasurable
      (hq_seq_meas k j).aemeasurable).mp (by
        rw [hq_seq_law k j, integrable_map_measure (continuous_pow 2).aestronglyMeasurable
          (measurable_unrootedDisp_eval (N_seq k) j).aemeasurable]
        exact integrable_continuous_comp_unrootedDisp ha0 β (Nat.le_of_succ_le (hN2 k)) j
          (continuous_pow 2))
  have hq_seq_bd (k : ℕ) (j : ℤ) : ∫ ω, (q_seq k j ω) ^ 2 ∂P₀ ≤ constC a / β := by
    rw [← integral_map (hq_seq_meas k j).aemeasurable (continuous_pow 2).aestronglyMeasurable,
      hq_seq_law k j, integral_map (measurable_unrootedDisp_eval (N_seq k) j).aemeasurable
        (continuous_pow 2).aestronglyMeasurable]
    exact integral_sq_unrootedDisp_unrootingLaw_le ha0 ha1 hβ (hN2 k) j
  have hq_per (k : ℕ) : ∀ᵐ ω ∂P₀, ∀ j : ℤ, q_seq k (j + (N_seq k : ℤ)) ω = q_seq k j ω := by
    refine ae_all_iff.mpr fun j ↦ ?_
    let S : Set (ℝ × (ℤ → ℝ) × CountingMeasure ℝ) :=
      {p | p.2.1 (j + (N_seq k : ℤ)) = p.2.1 j}
    have hS : MeasurableSet S := measurableSet_eq_fun
      ((measurable_pi_apply (j + (N_seq k : ℤ))).comp (measurable_fst.comp measurable_snd))
      ((measurable_pi_apply j).comp (measurable_fst.comp measurable_snd))
    refine ae_iff.mpr ?_
    rw [show {ω | ¬ q_seq k (j + (N_seq k : ℤ)) ω = q_seq k j ω} =
      (fun ω ↦ (U_seq k ω, fun i ↦ q_seq k i ω, ξ_seq k ω)) ⁻¹' Sᶜ from rfl,
      ← Measure.map_apply (hm_joint k) hS.compl, hjoint k, toMeasure_jointUnrootedLaw,
      Measure.map_apply (hm_unroot k) hS.compl]
    have hemp : (fun z ↦ (unrootedPhase z, unrootedDisp (N_seq k) z,
        unrootedMeasure (N_seq k) z)) ⁻¹' Sᶜ = ∅ := by
      ext z; simp only [mem_preimage, mem_compl_iff, S, mem_ofPred_eq, mem_empty_iff_false,
        iff_false, not_not]
      exact unrootedDisp_add_natCast (Nat.le_of_succ_le (hN2 k)) z j
    rw [hemp, measure_empty]
  have hξ_seq_match (k : ℕ) : ∀ᵐ ω ∂P₀,
      ξ_seq k ω = matchingMeasure (fun j : ℤ ↦ (j : ℝ) + U_seq k ω + q_seq k j ω) := by
    let S : Set (ℝ × (ℤ → ℝ) × CountingMeasure ℝ) :=
      {p | p.2.2 = matchingMeasure (fun j : ℤ ↦ (j : ℝ) + p.1 + p.2.1 j)}
    have hS : MeasurableSet S := measurableSet_eq_fun (measurable_snd.comp measurable_snd)
      (measurable_matchingMeasure.comp (measurable_pi_iff.mpr fun j ↦
        (measurable_const.add measurable_fst).add
          ((measurable_pi_apply j).comp (measurable_fst.comp measurable_snd))))
    refine ae_iff.mpr ?_
    rw [show {ω | ¬ ξ_seq k ω = matchingMeasure (fun j ↦ (j : ℝ) + U_seq k ω + q_seq k j ω)} =
      (fun ω ↦ (U_seq k ω, fun j ↦ q_seq k j ω, ξ_seq k ω)) ⁻¹' Sᶜ from rfl,
      ← Measure.map_apply (hm_joint k) hS.compl, hjoint k, toMeasure_jointUnrootedLaw,
      Measure.map_apply (hm_unroot k) hS.compl]
    have hemp : (fun z ↦ (unrootedPhase z, unrootedDisp (N_seq k) z,
        unrootedMeasure (N_seq k) z)) ⁻¹' Sᶜ = ∅ := by
      ext z; simp only [mem_preimage, mem_compl_iff, S, mem_ofPred_eq, mem_empty_iff_false,
        iff_false, not_not]
      rw [show (fun j : ℤ ↦ (j : ℝ) + unrootedPhase z + unrootedDisp (N_seq k) z j) =
        unrootedPos (N_seq k) z from funext fun j ↦ (unrootedPos_def (N_seq k) z j).symm]
      exact unrootedMeasure_eq_matchingMeasure (Nat.le_of_succ_le (hN2 k)) z
    rw [hemp, measure_empty]
  have hq_law := marginal_eq_of_shift_invariant hq_meas hq_shift
  let c_tail : ℝ := expTailRate / Real.sqrt (constC a / β)
  have hc_pos : 0 < c_tail :=
    div_pos expTailRate_pos (Real.sqrt_pos.mpr (div_pos (constC_pos ha0 ha1) hβ))
  have hq_tail : ∀ j : ℤ, ∀ t ≥ 0, P₀.real {ω | t < |q j ω|} ≤ 2 * Real.exp (-c_tail * t) := by
    intro j t ht
    have hS : MeasurableSet {x : ℝ | t < |x|} :=
      measurableSet_lt measurable_const continuous_abs.measurable
    have heq : P₀.real {ω | t < |q j ω|} = P₀.real {ω | t < |q 0 ω|} := by
      rw [measureReal_def, measureReal_def,
        show {ω | t < |q j ω|} = (q j) ⁻¹' {x | t < |x|} from rfl,
        show {ω | t < |q 0 ω|} = (q 0) ⁻¹' {x | t < |x|} from rfl,
        ← Measure.map_apply (hq_meas j) hS, hq_law j, Measure.map_apply (hq_meas 0) hS]
    rw [heq]
    exact (htail t ht).trans_eq (by dsimp [c_tail]; congr 2; ring)
  have hpt_zero (r : ℝ) : ∀ᵐ ω ∂P₀, (ξ ω : Measure ℝ) {r} = 0 := by
    have hm : Measurable fun ω : ℝ ↦ (ξ ω : Measure ℝ) {r} :=
      ((Measure.measurable_coe (measurableSet_singleton r)).comp
        CountingMeasure.measurable_toMeasure).comp hξ_meas
    have hlin : ∫⁻ ω, (ξ ω : Measure ℝ) {r} ∂P₀ = 0 := by
      rw [← lintegral_map (f := fun η : CountingMeasure ℝ ↦ (η : Measure ℝ) {r})
        ((Measure.measurable_coe (measurableSet_singleton r)).comp
          CountingMeasure.measurable_toMeasure) hξ_meas,
        ← Measure.bind_apply (measurableSet_singleton r)
          CountingMeasure.measurable_toMeasure.aemeasurable,
        hbind_vol, Real.volume_singleton]
    exact (lintegral_eq_zero_iff hm).mp hlin
  have hl1 := tendsto_l1_finiteCanonicalKernel_integral (β := β) (x₀ := x₀)
    ha0 ha1 hbc (div_pos (constC_pos ha0 ha1) hβ).le hc_pos hN_lim
    hU_seq_meas (fun n ω ↦ Ico_subset_Icc_self (hU_seq_mem n ω))
    hq_seq_meas hq_seq_sq hq_seq_bd hq_per hξ_seq_meas hξ_seq_match
    hU_meas (fun ω ↦ Ico_subset_Icc_self (hU_mem ω)) hq_meas hq_tail
    hξ_meas hξ_rep hU_lim hq_lim hξ_lim (hpt_zero b) (hpt_zero c) hF_cont hF_bd
  have hlim_rhs : Tendsto (fun n ↦ ∫ ω, F (ξ_seq n ω) ∂P₀) atTop
      (𝓝 (∫ ω, F ω ∂(μ : Measure (CountingMeasure ℝ)))) := by
    rw [← hξ_law, integral_map hξ_meas.aemeasurable hF_cont.measurable.aestronglyMeasurable]
    exact tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun n ↦ (hF_cont.measurable.comp (hξ_seq_meas n)).aestronglyMeasurable) (integrable_const _)
      (fun n ↦ ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact hF_bd _)
      (hξ_lim.mono fun ω hω ↦ (hF_cont.tendsto (ξ ω)).comp hω)
  have hlim_lhs : Tendsto (fun n ↦
        ∫ ω, (∫ ω', F ω' ∂(finiteCanonicalKernel a β b c x₀ (N_seq n) (ξ_seq n ω))) ∂P₀)
      atTop (𝓝 (∫ ω, (∫ ω', F ω' ∂(κ ω)) ∂(μ : Measure (CountingMeasure ℝ)))) := by
    have hm_κ : Measurable fun η : CountingMeasure ℝ ↦ ∫ ω', F ω' ∂(κ η) :=
      hF_cont.stronglyMeasurable.integral_kernel.measurable
    rw [← hξ_law, integral_map hξ_meas.aemeasurable hm_κ.aestronglyMeasurable]
    refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    filter_upwards [Metric.tendsto_nhds.mp hl1 ε hε] with n hn
    let κ_n : ProbabilityTheory.Kernel (CountingMeasure ℝ) (CountingMeasure ℝ) :=
      ⟨finiteCanonicalKernel a β b c x₀ (N_seq n),
        measurable_finiteCanonicalKernel ha0 hbc (N_seq n)⟩
    have hm_n : Measurable fun η : CountingMeasure ℝ ↦
        ∫ ω', F ω' ∂(finiteCanonicalKernel a β b c x₀ (N_seq n) η) :=
      (hF_cont.stronglyMeasurable.integral_kernel (κ := κ_n)).measurable
    have hi_n : Integrable (fun ω ↦
        ∫ ω', F ω' ∂(finiteCanonicalKernel a β b c x₀ (N_seq n) (ξ_seq n ω))) P₀ :=
      Integrable.of_bound (hm_n.comp (hξ_seq_meas n)).aestronglyMeasurable 1
        (ae_of_all _ fun ω ↦ by
          have _ := isProbabilityMeasure_finiteCanonicalKernel (β := β) (x₀ := x₀) ha0 hbc
            (N_seq n) (ξ_seq n ω)
          rw [Real.norm_eq_abs]
          refine (abs_integral_le_integral_abs).trans ((integral_mono_of_nonneg
            (ae_of_all _ fun _ ↦ abs_nonneg _) (integrable_const 1)
            (ae_of_all _ hF_bd)).trans_eq (by simp)))
    have hi_lim : Integrable (fun ω ↦ ∫ ω', F ω' ∂(κ (ξ ω))) P₀ :=
      Integrable.of_bound (hm_κ.comp hξ_meas).aestronglyMeasurable 1
        (ae_of_all _ fun ω ↦ by
          rw [Real.norm_eq_abs]
          refine (abs_integral_le_integral_abs).trans ((integral_mono_of_nonneg
            (ae_of_all _ fun _ ↦ abs_nonneg _) (integrable_const 1)
            (ae_of_all _ hF_bd)).trans_eq (by simp)))
    rw [Real.dist_eq, ← integral_sub hi_n hi_lim]
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)] at hn
    exact (abs_integral_le_integral_abs).trans_lt hn
  have hev_eq : (fun n ↦
        ∫ ω, (∫ ω', F ω' ∂(finiteCanonicalKernel a β b c x₀ (N_seq n) (ξ_seq n ω))) ∂P₀) =ᶠ[atTop]
      fun n ↦ ∫ ω, F (ξ_seq n ω) ∂P₀ := by
    filter_upwards [(tendsto_natCast_atTop_atTop.comp hN_lim).eventually
      (eventually_gt_atTop (2 * R))] with n hn
    let κ_n : ProbabilityTheory.Kernel (CountingMeasure ℝ) (CountingMeasure ℝ) :=
      ⟨finiteCanonicalKernel a β b c x₀ (N_seq n),
        measurable_finiteCanonicalKernel ha0 hbc (N_seq n)⟩
    have hm_n : Measurable fun η : CountingMeasure ℝ ↦
        ∫ ω', F ω' ∂(finiteCanonicalKernel a β b c x₀ (N_seq n) η) :=
      (hF_cont.stronglyMeasurable.integral_kernel (κ := κ_n)).measurable
    rw [← integral_map (hξ_seq_meas n).aemeasurable hm_n.aestronglyMeasurable,
      ← integral_map (hξ_seq_meas n).aemeasurable hF_cont.measurable.aestronglyMeasurable,
      hξ_seq_law n]
    exact integral_finiteCanonicalKernel_eq_periodicEnsembleLaw ha0 hbc hR_pos hsub_bc hn
      hF_cont.measurable hF_bd hF_loc
  exact tendsto_nhds_unique (hlim_lhs.congr' hev_eq) hlim_rhs

/-- Canonical conditional expectation identity
$\mathbb{E}_\mu[F \mid \xi|_{\Lambda^c}, \xi(\Lambda)] = \gamma_\Lambda F$ a.s. for every
bounded measurable observable $F$. -/
theorem condExp_canonicalSigma_eq_canonicalGibbsKernel_of_weak_limit {a β b c x₀ : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hβ : 0 < β) (hbc : b < c)
    {μ : ProbabilityMeasure (CountingMeasure ℝ)}
    (hμ : MapClusterPt μ atTop
      (fun n : ℕ ↦ periodicEnsembleProb a β ha0 (by omega : 1 ≤ n + 1)))
    {F : CountingMeasure ℝ → ℝ} (hF_meas : Measurable F) {C_F : ℝ}
    (hF_bd : ∀ ω, |F ω| ≤ C_F) :
    (μ : Measure (CountingMeasure ℝ))[F | canonicalSigma b c] =ᵐ[(μ : Measure (CountingMeasure ℝ))]
      fun ω ↦ ∫ ω', F ω' ∂(canonicalGibbsKernel a β b c x₀ ha0 ha1 hbc ω) := by
  let κ := canonicalGibbsKernel a β b c x₀ ha0 ha1 hbc
  let g : CountingMeasure ℝ → ℝ := fun ω ↦ ∫ ω', F ω' ∂(κ ω)
  have hCF_nn : 0 ≤ C_F := (abs_nonneg (F 0)).trans (hF_bd 0)
  have hg_bd (ω : CountingMeasure ℝ) : |g ω| ≤ C_F :=
    (abs_integral_le_integral_abs).trans ((integral_mono_of_nonneg
      (ae_of_all _ fun _ ↦ abs_nonneg _) (integrable_const C_F)
      (ae_of_all _ hF_bd)).trans_eq (by simp))
  have hg_meas_σ : Measurable[canonicalSigma b c] g :=
    measurable_integral_canonicalGibbsKernel a β b c x₀ ha0 ha1 hbc hF_meas
  have hF_int : Integrable F (μ : Measure (CountingMeasure ℝ)) :=
    Integrable.of_bound hF_meas.aestronglyMeasurable C_F
      (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact hF_bd ω)
  have hg_int : Integrable g (μ : Measure (CountingMeasure ℝ)) :=
    Integrable.of_bound (hg_meas_σ.mono (canonicalSigma_le b c) le_rfl).aestronglyMeasurable C_F
      (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact hg_bd ω)
  have hbind := bind_canonicalGibbsKernel_eq_of_weak_limit (b := b) (c := c) (x₀ := x₀)
    ha0 ha1 hβ hbc hμ
  refine (ae_eq_condExp_of_forall_setIntegral_eq (canonicalSigma_le b c) hF_int
    (fun s _ _ ↦ hg_int.integrableOn) (fun s hs _ ↦ ?_)
    hg_meas_σ.stronglyMeasurable.aestronglyMeasurable).symm
  have hs0 : MeasurableSet s := canonicalSigma_le b c s hs
  let H : CountingMeasure ℝ → ℝ := s.indicator (fun _ ↦ (1 : ℝ))
  have hH_meas_σ : Measurable[canonicalSigma b c] H := measurable_const.indicator hs
  have hH_meas : Measurable H := hH_meas_σ.mono (canonicalSigma_le b c) le_rfl
  have hFH_int : Integrable (fun ω ↦ F ω * H ω) (μ : Measure (CountingMeasure ℝ)) :=
    Integrable.of_bound (hF_meas.mul hH_meas).aestronglyMeasurable C_F
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        by_cases hω : ω ∈ s
        · simp [H, hω, hF_bd ω]
        · simp [H, hω, hCF_nn])
  have hF_ind (ω : CountingMeasure ℝ) : s.indicator F ω = F ω * H ω := by
    by_cases hω : ω ∈ s <;> simp [H, hω]
  have hg_ind (ω : CountingMeasure ℝ) : s.indicator g ω = H ω * g ω := by
    by_cases hω : ω ∈ s <;> simp [H, hω]
  rw [← integral_indicator hs0, ← integral_indicator hs0]
  simp_rw [hF_ind, hg_ind]
  conv_rhs => rw [← hbind]
  rw [Measure.integral_bind κ.measurable.aemeasurable (hbind.symm ▸ hFH_int)]
  exact integral_congr_ae (ae_of_all _ fun ω ↦
    (canonicalGibbsKernel_properness a β b c x₀ ha0 ha1 hbc ω F H hH_meas_σ).symm)

/-! ### 3. Canonical Gibbs Property -/

/-- **Canonical Gibbs Property**: for fixed $a \in (0, 1)$ and $\beta > 0$, every weak
accumulation point
$\mu$ of the periodic ensembles $(\mu_N)_{N \ge 1}$ satisfies:
1. Almost surely under $\mu$, the configuration belongs to the spatial principal-value class
   `IsGoodPVConfig a`, so the relative exterior potential $W_\eta(x)$ exists as a uniform limit on
   $[b, c]$ as the real radius $L \to \infty$ for every bounded open interval $\Lambda = (b, c)$,
   reference point $x_0$, and cutoff center $z$.
2. Canonical DLR invariance $\mu \gamma_\Lambda = \mu$ and conditional expectation identity
   $\mathbb{E}_\mu[F \mid \mathcal{C}_\Lambda] = \gamma_\Lambda F$ a.s. for every bounded
   measurable $F$.
3. Explicit Gibbs density representation  on $\Lambda^k$, reference-point and
   cutoff-center invariance, and nested-interval consistency for $b' \le b < c \le c'$ on the
   full-measure class `IsGoodPVConfig a`. -/
theorem canonical_gibbs_property_of_weak_limit {a β : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hβ : 0 < β) {μ : ProbabilityMeasure (CountingMeasure ℝ)}
    (hμ : MapClusterPt μ atTop
      (fun n : ℕ ↦ periodicEnsembleProb a β ha0 (by omega : 1 ≤ n + 1))) :
    (∀ᵐ ω ∂(μ : Measure (CountingMeasure ℝ)), IsGoodPVConfig a ω) ∧
    (∀ (b c x₀ z : ℝ), b < c → ∀ᵐ ω ∂(μ : Measure (CountingMeasure ℝ)),
      TendstoUniformlyOn
        (fun L : ℝ ↦ shiftedPartialExteriorPotential a x₀ z L (ω.restrict (Ioo b c)ᶜ))
        (canonicalExteriorPotential a b c x₀ (ω.restrict (Ioo b c)ᶜ)) atTop (Icc b c)) ∧
    (∀ (b c x₀ : ℝ) (hbc : b < c),
      (μ : Measure (CountingMeasure ℝ)).bind
        (canonicalGibbsKernel a β b c x₀ ha0 ha1 hbc) =
      (μ : Measure (CountingMeasure ℝ))) ∧
    (∀ (b c x₀ : ℝ) (hbc : b < c) (F : CountingMeasure ℝ → ℝ),
      Measurable F → (∃ C_F : ℝ, ∀ ω, |F ω| ≤ C_F) →
      (μ : Measure (CountingMeasure ℝ))[F | canonicalSigma b c] =ᵐ[
        (μ : Measure (CountingMeasure ℝ))]
        fun ω ↦ ∫ ω', F ω' ∂(canonicalGibbsKernel a β b c x₀ ha0 ha1 hbc ω)) ∧
    (∀ (b c x₀ : ℝ) (hbc : b < c) (ω : CountingMeasure ℝ),
      canonicalGibbsKernel a β b c x₀ ha0 ha1 hbc ω =
        (canonicalGibbsInsideLaw a β b c (ω.countNat (Ioo b c))
          (canonicalExteriorPotential a b c x₀ (ω.restrict (Ioo b c)ᶜ))).map
          (resampleMap b c (ω.countNat (Ioo b c)) ω)) ∧
    (∀ (b c x₀ x₁ : ℝ) (hbc : b < c) (ω : CountingMeasure ℝ), IsGoodPVConfig a ω →
      canonicalGibbsKernel a β b c x₀ ha0 ha1 hbc ω =
        canonicalGibbsKernel a β b c x₁ ha0 ha1 hbc ω) ∧
    (∀ (b c x₀ z : ℝ), b < c → ∀ (k : ℕ) (ω : CountingMeasure ℝ) (W : ℝ → ℝ),
      IsGoodPVConfig a ω →
      TendstoUniformlyOn
        (fun L : ℝ ↦ shiftedPartialExteriorPotential a x₀ z L (ω.restrict (Ioo b c)ᶜ))
        W atTop (Icc b c) →
      canonicalGibbsInsideLaw a β b c k W =
        canonicalGibbsInsideLaw a β b c k
          (canonicalExteriorPotential a b c x₀ (ω.restrict (Ioo b c)ᶜ))) ∧
    (∀ (b b' c c' x₀ : ℝ) (hb : b' ≤ b) (hbc : b < c) (hc : c ≤ c') (ω : CountingMeasure ℝ),
      IsGoodPVConfig a ω →
      ((canonicalGibbsKernel a β b' c' x₀ ha0 ha1 (hb.trans_lt (hbc.trans_le hc))).comp
          (canonicalGibbsKernel a β b c x₀ ha0 ha1 hbc)) ω =
        canonicalGibbsKernel a β b' c' x₀ ha0 ha1 (hb.trans_lt (hbc.trans_le hc)) ω ∧
      ((canonicalGibbsKernel a β b c x₀ ha0 ha1 hbc).comp
          (canonicalGibbsKernel a β b' c' x₀ ha0 ha1 (hb.trans_lt (hbc.trans_le hc)))) ω =
        canonicalGibbsKernel a β b' c' x₀ ha0 ha1 (hb.trans_lt (hbc.trans_le hc)) ω) := by
  have hgood := ae_isGoodPVConfig_of_weak_limit ha0 ha1 hβ hμ
  refine ⟨hgood, fun b c x₀ z hbc ↦ ?_,
    fun b c x₀ hbc ↦ bind_canonicalGibbsKernel_eq_of_weak_limit ha0 ha1 hβ hbc hμ,
    fun b c x₀ hbc F hF ⟨C_F, hF_bd⟩ ↦
      condExp_canonicalSigma_eq_canonicalGibbsKernel_of_weak_limit ha0 ha1 hβ hbc hμ hF hF_bd,
    fun b c x₀ hbc ω ↦ by
      rw [canonicalGibbsKernel_apply_eq_map, canonicalInsideLaw_def],
    fun b c x₀ x₁ hbc ω hω ↦
      canonicalGibbsKernel_ref_invariance_of_isGoodPVConfig ha0 ha1 hbc hω,
    fun b c x₀ z hbc k ω W hω hW ↦
      canonicalGibbsInsideLaw_cutoff_invariance ha0 ha1 hbc k hω hW,
    fun b b' c c' x₀ hb hbc hc ω hω ↦
      ⟨congrArg (fun κ ↦ κ ω) (canonicalGibbsKernel_comp_inner ha0 ha1 hb hbc hc),
       canonicalGibbsKernel_comp_outer ha0 ha1 hb hbc hc hω⟩⟩
  refine hgood.mono fun ω hω ↦ ?_
  have hsub : Ioo b c ⊆ Icc (-(max |b| |c|)) (max |b| |c|) := fun _ hy ↦
    ⟨by linarith [hy.1, (abs_le.mp (le_max_left |b| |c|)).1],
     by linarith [hy.2, (abs_le.mp (le_max_right |b| |c|)).2]⟩
  exact (isGoodPVConfig_tendstoUniformlyOn_shifted ha0 ha1 hbc
    (isGoodPVConfig_restrict_compl ha0 hω measurableSet_Ioo hsub)).2

/-! ### 4. Unconditional Joint Non-Vacuity Witness for All Four Main Results -/

/-- Unconditional joint non-vacuity witness simultaneously instantiating all four main results
(, , , and  with
strictly positive limiting Fourier second moment) at $a = 1/2$, $\beta_1 = 1$,
$\beta_2 = 2\pi^2 C_{1/2} + 1$, $N = 2$, $\Lambda = (0, 1)$, and $x_0 = 1/2$. -/
theorem witness_main_theorems_nonvacuous :
    let a : ℝ := 1 / 2
    let β₁ : ℝ := 1
    let β₂ : ℝ := 2 * Real.pi ^ 2 * constC a + 1
    ∃ (ha0 : 0 < a) (ha1 : a < 1) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
      (μ₁ μ₂ : ProbabilityMeasure (CountingMeasure ℝ)),
      MapClusterPt μ₁ atTop
        (fun n : ℕ ↦ periodicEnsembleProb a β₁ ha0 (by omega : 1 ≤ n + 1)) ∧
      MapClusterPt μ₂ atTop
        (fun n : ℕ ↦ periodicEnsembleProb a β₂ ha0 (by omega : 1 ≤ n + 1)) ∧
      (∀ i : Fin 2,
        ∫ y, (extendGrounded (N := 2) y i - (i.1 : ℝ)) ^ 2 ∂(palmLaw a β₁ 2) ≤ constC a / β₁ ∧
        (∀ t ≥ 0, (palmLaw a β₁ 2).real
          {y : Fin 1 → ℝ | t < |extendGrounded (N := 2) y i - (i.1 : ℝ)|} ≤
            2 * Real.exp (-expTailRate * t / Real.sqrt (constC a / β₁))) ∧
        ∫ y, Real.exp (expTailRate * |extendGrounded (N := 2) y i - (i.1 : ℝ)| /
          (2 * Real.sqrt (constC a / β₁))) ∂(palmLaw a β₁ 2) ≤ 3) ∧
      (∃ (U : ℝ → ℝ) (q : ℤ → ℝ → ℝ) (ξ : ℝ → CountingMeasure ℝ),
        let P₀ : Measure ℝ := volume.restrict (Ico (0 : ℝ) 1)
        P₀.map ξ = (μ₁ : Measure (CountingMeasure ℝ)) ∧
        (∀ᵐ ω ∂P₀, StrictMono (fun j : ℤ ↦ (j : ℝ) + U ω + q j ω)) ∧
        (ξ =ᵐ[P₀] fun ω ↦ matchingMeasure (fun j : ℤ ↦ (j : ℝ) + U ω + q j ω)) ∧
        ∫ ω, (q 0 ω) ^ 2 ∂P₀ ≤ constC a / β₁) ∧
      ((∀ᵐ ω ∂(μ₁ : Measure (CountingMeasure ℝ)), IsGoodPVConfig a ω) ∧
        (μ₁ : Measure (CountingMeasure ℝ)).bind
          (canonicalGibbsKernel a β₁ 0 1 (1 / 2) ha0 ha1 zero_lt_one) =
            (μ₁ : Measure (CountingMeasure ℝ))) ∧
      ((∀ u v : ℝ, u ≤ v →
          variance (fun ω : CountingMeasure ℝ ↦ (ω : Measure ℝ).real (Icc u v))
            (μ₂ : Measure (CountingMeasure ℝ)) ≤ fluctuationBoundConst (constC a / β₂)) ∧
        ∃ L_lim : ℝ, 0 < L_lim ∧
          Tendsto (fun n : ℕ ↦ ∫ ω : CountingMeasure ℝ, ‖fourierAvg ω n‖ ^ 2
            ∂(μ₂ : Measure (CountingMeasure ℝ))) atTop (𝓝 L_lim)) := by
  let a : ℝ := 1 / 2
  let β₁ : ℝ := 1
  let β₂ : ℝ := 2 * Real.pi ^ 2 * constC a + 1
  have ha0 : 0 < a := by norm_num [a]
  have ha1 : a < 1 := by norm_num [a]
  have hβ₁ : 0 < β₁ := by norm_num [β₁]
  have hC_pos : 0 < constC a := constC_pos ha0 ha1
  have hβ₂ : 0 < β₂ := by dsimp [β₂]; positivity
  obtain ⟨μ₁, hμ₁⟩ := exists_weak_limit_periodicEnsembleProb (a := a) (β := β₁) ha0
  obtain ⟨μ₂, hμ₂⟩ := exists_weak_limit_periodicEnsembleProb (a := a) (β := β₂) ha0
  rcases ordered_lattice_matching_of_weak_limit ha0 ha1 hβ₁ hμ₁ with
    ⟨U, q, ξ, _, _, _, _, hξ_law, _, _, _, _, hmono, hξ_rep, _, _, _, _, _, _, _, hq_bd, _, _, _⟩
  have hdlr := canonical_gibbs_property_of_weak_limit ha0 ha1 hβ₁ hμ₁
  rcases number_fluctuations_and_fourier_bound_of_weak_limit ha0 ha1 hβ₂ hμ₂ with
    ⟨_, _, _, hvar_Icc, _, L_lim, _, _, _, hL_tend, _, hL_pos⟩
  exact ⟨ha0, ha1, hβ₁, hβ₂, μ₁, μ₂, hμ₁, hμ₂,
    fun i ↦ ⟨integral_sq_extendGrounded_sub_palmLaw_le ha0 ha1 hβ₁ le_rfl i,
      fun t ht ↦ prob_abs_extendGrounded_sub_gt_le_palmLaw ha0 ha1 hβ₁ le_rfl i ht,
      (integral_exp_abs_extendGrounded_sub_le_palmLaw ha0 ha1 hβ₁ le_rfl i).2⟩,
    ⟨U, q, ξ, hξ_law, hmono, hξ_rep, hq_bd⟩,
    ⟨hdlr.1, hdlr.2.2.1 0 1 (1 / 2) zero_lt_one⟩,
    ⟨hvar_Icc, L_lim, hL_pos (by dsimp [β₂]; linarith), hL_tend⟩⟩

end Papers.arxiv_2609_28503
