module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zemer Kosloff, Dalibor Volny, "Strong
   invariance principles in deterministic systems", arXiv:2610.22073v1,
   https://arxiv.org/abs/2610.22073v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.FunctionalLimit.Donsker
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.Probability.IdentDistrib

import PaperLib.Probability.FunctionalLimit.EtemadiMaximal
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-!
# Base Definitions and Etemadi Bounds for Almost Sure Weak Invariance Principle

Provides `SatisfiesASIP`, `SatisfiesASWIP`, the rescaled glued Brownian paths `brownianScaled`,
harmonic-sum and dyadic-logarithmic index estimates, and Etemadi maximal `L¹` and Gaussian tail
bounds used to prove Lacey–Philipp's ASWIP theorem.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal BigOperators Topology RealInnerProductSpace

namespace Papers.arxiv_2610_22073

/-! ### 1. Definitions of ASIP and ASWIP -/

/-- **Almost Sure Strong Invariance Principle (ASIP)** (Section 1, lines 152–163):
a real stochastic process `(W_k)_{k ∈ ℕ}` on `(Ω, P)` satisfies the ASIP with rate
`(rate_n)_{n ∈ ℕ}` if there exists a probability space `(Ω', P')` and processes `(W'_k)_{k ∈ ℕ}`,
`(Y_k)_{k ∈ ℕ}` such that `(W'_k)_{k ∈ ℕ}` has the same joint law as `(W_k)_{k ∈ ℕ}`,
`(Y_k)_{k ∈ ℕ}` is an i.i.d. sequence of standard normal `N(0, 1)` random variables, and
`P'`-almost surely `|∑_{k=0}^{n-1} W'_k - ∑_{k=1}^n Y_k| = o(rate_n)`. -/
@[expose] def SatisfiesASIP {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (W : ℕ → Ω → ℝ) (rate : ℕ → ℝ) : Prop :=
  ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω') (_ : IsProbabilityMeasure P')
    (W' Y : ℕ → Ω' → ℝ),
    (∀ k, Measurable (W' k)) ∧
    (∀ k, Measurable (Y k)) ∧
    P'.map (fun ω' k ↦ W' k ω') = P.map (fun ω k ↦ W k ω) ∧
    iIndepFun Y P' ∧
    (∀ k, P'.map (Y k) = gaussianReal 0 1) ∧
    ∀ᵐ ω' ∂P', Tendsto (fun n : ℕ ↦
      |∑ k ∈ Finset.range n, W' k ω' - ∑ k ∈ Finset.Icc 1 n, Y k ω'| / rate n)
      atTop (nhds 0)

/-- **Almost Sure Weak Invariance Principle (ASWIP)** (Section 1, lines 146–150):
for `P`-almost every `ω`, the logarithmic empirical averages
`(log n)⁻¹ ∑_{k=1}^n k⁻¹ δ_{s_k(·, ω)}` of the normalized broken-line Donsker walks
`s_k(·, ω) = donskerWalk k (fun i ω' ↦ W (i + 1) ω') ω` converge weakly on `C([0, 1], ℝ)` to
standard Wiener measure `stdWienerMeasure`. -/
@[expose] def SatisfiesASWIP {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (W : ℕ → Ω → ℝ) : Prop :=
  ∀ᵐ ω ∂P, Tendsto (β := FiniteMeasure C(unitInterval, ℝ))
    (fun n : ℕ ↦
      ((Real.log n)⁻¹).toNNReal •
        ∑ k ∈ Finset.Icc 1 n, ((k : ℝ)⁻¹).toNNReal •
          ⟨Measure.dirac (donskerWalk k (fun i ω' ↦ W (i + 1) ω') ω), inferInstance⟩)
    atTop (nhds ⟨(stdWienerMeasure : Measure C(unitInterval, ℝ)), inferInstance⟩)

/-! ### 2. Rescaled Glued Brownian Motion on `C([0, 1], ℝ)` -/

/-- Rescaled Brownian path `t ↦ (√k)⁻¹ * gluedWienerProcess (k * t) ω` on `unitInterval`. -/
@[expose] def brownianScaled (k : ℕ) (ω : ℕ → C(unitInterval, ℝ)) : C(unitInterval, ℝ) where
  toFun t := (Real.sqrt k)⁻¹ * gluedWienerProcess ((k : ℝ≥0) * unitInterval.toNNReal t) ω
  continuous_toFun := continuous_const.mul
    ((continuous_gluedWienerProcess ω).comp (continuous_const.mul unitInterval.toNNReal_continuous))

/-- Definitional expansion of `brownianScaled`. -/
theorem brownianScaled_def (k : ℕ) (ω : ℕ → C(unitInterval, ℝ)) :
    brownianScaled k ω =
      ⟨fun t ↦ (Real.sqrt k)⁻¹ * gluedWienerProcess ((k : ℝ≥0) * unitInterval.toNNReal t) ω,
        continuous_const.mul ((continuous_gluedWienerProcess ω).comp
          (continuous_const.mul unitInterval.toNNReal_continuous))⟩ := by
  rfl

/-- Pointwise evaluation of `brownianScaled k ω` at `t : unitInterval`. -/
@[simp, grind =]
theorem brownianScaled_apply (k : ℕ) (ω : ℕ → C(unitInterval, ℝ)) (t : unitInterval) :
    brownianScaled k ω t =
      (Real.sqrt k)⁻¹ * gluedWienerProcess ((k : ℝ≥0) * unitInterval.toNNReal t) ω := by
  rfl

/-! ### 3. Harmonic Sum and Dyadic-Logarithmic Index Estimates -/

section HarmonicHelpers

/-- Partial harmonic sum `∑_{k=1}^n k⁻¹`. -/
@[expose] def harmonicSum (n : ℕ) : ℝ := ∑ k ∈ Finset.Icc 1 n, (k : ℝ)⁻¹

lemma harmonicSum_def (n : ℕ) : harmonicSum n = ∑ k ∈ Finset.Icc 1 n, (k : ℝ)⁻¹ := by
  unfold harmonicSum; rfl

private lemma harmonicSum_succ (n : ℕ) :
    harmonicSum (n + 1) = harmonicSum n + ((n + 1 : ℕ) : ℝ)⁻¹ := by
  rw [harmonicSum, Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1), harmonicSum]

lemma harmonicSum_pos {n : ℕ} (hn : 1 ≤ n) : 0 < harmonicSum n :=
  (by norm_num : (0 : ℝ) < ((1 : ℕ) : ℝ)⁻¹).trans_le (Finset.single_le_sum
    (f := fun k : ℕ ↦ (k : ℝ)⁻¹) (fun _ _ ↦ by positivity) (Finset.mem_Icc.mpr ⟨le_rfl, hn⟩))

lemma sum_Icc_sub_sum_Icc {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) (f : ℕ → ℝ) :
    ∑ k ∈ Finset.Icc 1 b, f k - ∑ k ∈ Finset.Icc 1 a, f k = ∑ k ∈ Finset.Icc (a + 1) b, f k := by
  have hu : Finset.Icc 1 b = Finset.Icc 1 a ∪ Finset.Icc (a + 1) b := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  rw [hu, Finset.sum_union (Finset.disjoint_left.mpr fun k h1 h2 ↦ by
    simp only [Finset.mem_Icc] at h1 h2; omega)]; ring

private lemma log_succ_le_harmonicSum : ∀ n : ℕ, Real.log (n + 1 : ℕ) ≤ harmonicSum n
  | 0 => by simp [harmonicSum]
  | n + 1 => by
      have ih := log_succ_le_harmonicSum n
      have h1 : (0 : ℝ) < (n + 1 : ℕ) := by positivity
      have h2 : (0 : ℝ) < (n + 2 : ℕ) := by positivity
      have hle := Real.log_le_sub_one_of_pos (div_pos h2 h1)
      rw [Real.log_div h2.ne' h1.ne'] at hle; push_cast at ih hle
      rw [show ((n : ℝ) + 2) / (n + 1) - 1 = ((n : ℝ) + 1)⁻¹ from by field_simp; ring] at hle
      rw [harmonicSum_succ]; push_cast
      rw [show (n : ℝ) + 1 + 1 = n + 2 by ring]; linarith

private lemma log_le_harmonicSum (n : ℕ) : Real.log n ≤ harmonicSum n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [harmonicSum]
  · exact (Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))
      (by exact_mod_cast Nat.le_succ n)).trans (log_succ_le_harmonicSum n)

lemma harmonicSum_le_log_add_one : ∀ {n : ℕ}, 1 ≤ n → harmonicSum n ≤ Real.log n + 1
  | 0, hn => by omega
  | 1, _ => by simp [harmonicSum]
  | n + 2, _ => by
      have ih := harmonicSum_le_log_add_one (n := n + 1) (by omega)
      have h1 : (0 : ℝ) < (n + 1 : ℕ) := by positivity
      have h2 : (0 : ℝ) < (n + 2 : ℕ) := by positivity
      have hle := Real.log_le_sub_one_of_pos (div_pos h1 h2)
      rw [Real.log_div h1.ne' h2.ne'] at hle; push_cast at ih hle
      rw [show ((n : ℝ) + 1) / (n + 2) - 1 = -((n + 2 : ℝ)⁻¹) from by field_simp; ring] at hle
      rw [harmonicSum_succ]; push_cast
      rw [show (n : ℝ) + 1 + 1 = n + 2 by ring]; linarith

lemma one_le_two_mul_log {n : ℕ} (hn : 2 ≤ n) : 1 ≤ 2 * Real.log n := by
  have hlog := Real.log_lt_log (Real.exp_pos 1)
    (Real.exp_one_lt_three.trans (by norm_num : (3 : ℝ) < 2 ^ 2))
  rw [Real.log_exp, Real.log_pow] at hlog; norm_num at hlog
  linarith [Real.log_le_log zero_lt_two (Nat.cast_le.mpr hn)]

private lemma log_pos_of_two_le {n : ℕ} (hn : 2 ≤ n) : 0 < Real.log n :=
  Real.log_pos (by exact_mod_cast hn : (1 : ℝ) < n)

lemma tendsto_harmonicSum_div_log :
    Tendsto (fun n : ℕ ↦ harmonicSum n / Real.log n) atTop (𝓝 1) := by
  have hupper : Tendsto (fun n : ℕ ↦ 1 + (Real.log n)⁻¹) atTop (𝓝 1) := by
    simpa only [add_zero, Function.comp_def] using tendsto_const_nhds.add
      (tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [Filter.Ici_mem_atTop 2] with n (hn : 2 ≤ n)
    exact (one_le_div (log_pos_of_two_le hn)).mpr (log_le_harmonicSum n)
  · filter_upwards [Filter.Ici_mem_atTop 2] with n (hn : 2 ≤ n)
    have hpos := log_pos_of_two_le hn
    rw [div_le_iff₀ hpos, add_mul, one_mul, inv_mul_cancel₀ hpos.ne']
    exact harmonicSum_le_log_add_one (by omega)

lemma tendsto_harmonicSum_atTop : Tendsto harmonicSum atTop atTop :=
  tendsto_atTop_mono log_le_harmonicSum (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

/-- Subsequence index `⌈exp ((m + 2)²)⌉₊` for Borel–Cantelli ASWIP convergence. -/
@[expose] def dyadicLogIdx (m : ℕ) : ℕ := ⌈Real.exp ((m + 2 : ℝ) ^ 2)⌉₊

lemma two_le_dyadicLogIdx (m : ℕ) : 2 ≤ dyadicLogIdx m :=
  Nat.lt_ceil.mpr (by simpa using Real.one_lt_exp_iff.mpr (by positivity : (0 : ℝ) < (m + 2) ^ 2))

lemma strictMono_dyadicLogIdx : StrictMono dyadicLogIdx := by
  refine strictMono_nat_of_lt_succ fun m ↦ Nat.lt_ceil.mpr
    ((Nat.ceil_lt_add_one (Real.exp_pos _).le).trans ?_)
  have hexp_ge : (1 : ℝ) < Real.exp ((m + 2 : ℝ) ^ 2) := Real.one_lt_exp_iff.mpr (by positivity)
  have hexp_diff : (2 : ℝ) < Real.exp (2 * m + 5) :=
    Real.exp_one_gt_two.trans_le (Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α := ℝ) m]))
  rw [show Real.exp (((m + 1 : ℕ) + 2 : ℝ) ^ 2) = Real.exp ((m + 2 : ℝ) ^ 2) * Real.exp (2 * m + 5)
    by rw [← Real.exp_add]; congr 1; push_cast; ring]
  nlinarith

lemma sq_le_log_dyadicLogIdx (m : ℕ) : (m + 2 : ℝ) ^ 2 ≤ Real.log (dyadicLogIdx m) := by
  unfold dyadicLogIdx; simpa using Real.log_le_log (Real.exp_pos _) (Nat.le_ceil _)

lemma tendsto_harmonicSum_dyadicLogIdx_sub_div :
    Tendsto (fun m : ℕ ↦ (harmonicSum (dyadicLogIdx (m + 1)) - harmonicSum (dyadicLogIdx m)) /
      Real.log (dyadicLogIdx m)) atTop (𝓝 0) := by
  have hinv : Tendsto (fun m : ℕ ↦ (m + 2 : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hupper : Tendsto (fun m : ℕ ↦ (Real.log 2 + 2 * (m : ℝ) + 6) / (m + 2 : ℝ) ^ 2)
      atTop (𝓝 0) := by
    rw [show (fun m : ℕ ↦ (Real.log 2 + 2 * (m : ℝ) + 6) / (m + 2 : ℝ) ^ 2) =
        fun m : ℕ ↦ (Real.log 2 + 2) * (m + 2 : ℝ)⁻¹ ^ 2 + 2 * (m + 2 : ℝ)⁻¹ from
      funext fun m ↦ by field_simp [(by positivity : (m : ℝ) + 2 ≠ 0)]; ring]
    simpa only [zero_pow two_ne_zero, mul_zero, add_zero] using
      ((hinv.pow 2).const_mul (Real.log 2 + 2)).add (hinv.const_mul 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper (fun m ↦
    div_nonneg (sub_nonneg.mpr ((monotone_nat_of_le_succ fun k ↦ by
      rw [harmonicSum_succ]; exact le_add_of_nonneg_right (by positivity))
      (strictMono_dyadicLogIdx (Nat.lt_succ_self m)).le))
      (log_pos_of_two_le (two_le_dyadicLogIdx m)).le) fun m ↦ ?_
  have hm_pos : (0 : ℝ) < (m + 2 : ℝ) ^ 2 := by positivity
  have hceil : (dyadicLogIdx (m + 1) : ℝ) < 2 * Real.exp (((m + 1 : ℕ) + 2 : ℝ) ^ 2) := by
    have : (1 : ℝ) ≤ Real.exp (((m + 1 : ℕ) + 2 : ℝ) ^ 2) := Real.one_le_exp (by positivity)
    unfold dyadicLogIdx
    linarith [Nat.ceil_lt_add_one (Real.exp_pos (((m + 1 : ℕ) + 2 : ℝ) ^ 2)).le]
  have hlog := Real.log_lt_log (by have := two_le_dyadicLogIdx (m + 1); positivity) hceil
  rw [Real.log_mul two_ne_zero (Real.exp_pos _).ne', Real.log_exp] at hlog
  have h1 := harmonicSum_le_log_add_one (n := dyadicLogIdx (m + 1))
    (by have := two_le_dyadicLogIdx (m + 1); omega)
  have hnum : harmonicSum (dyadicLogIdx (m + 1)) - harmonicSum (dyadicLogIdx m) ≤
      Real.log 2 + 2 * (m : ℝ) + 6 := by
    have hsq : ((m + 1 : ℕ) + 2 : ℝ) ^ 2 - (m + 2 : ℝ) ^ 2 = 2 * (m : ℝ) + 5 := by push_cast; ring
    linarith [log_le_harmonicSum (dyadicLogIdx m), sq_le_log_dyadicLogIdx m]
  have : 0 < Real.log 2 := Real.log_pos one_lt_two
  exact (div_le_div_of_nonneg_right hnum (hm_pos.trans_le (sq_le_log_dyadicLogIdx m)).le).trans
    (div_le_div_of_nonneg_left (by positivity) hm_pos (sq_le_log_dyadicLogIdx m))

end HarmonicHelpers

/-! ### 4. Etemadi Maximal `L¹` Bound for Glued Brownian Motion -/

section BrownianSupBound

/-- Pathwise supremum `sup_{0 ≤ t ≤ T} |gluedWienerProcess t ω|` on `[0, T]`. -/
@[expose] def brownianSup (T : ℝ≥0) (ω : ℕ → C(unitInterval, ℝ)) : ℝ :=
  sSup ((fun t : ℝ ↦ |gluedWienerProcess t.toNNReal ω|) '' Set.Icc 0 (T : ℝ))

private lemma bddAbove_abs_gluedWienerProcess_Icc (T : ℝ≥0) (ω : ℕ → C(unitInterval, ℝ)) :
    BddAbove ((fun t : ℝ ↦ |gluedWienerProcess t.toNNReal ω|) '' Set.Icc 0 (T : ℝ)) :=
  (isCompact_Icc.image
    (((continuous_gluedWienerProcess ω).comp continuous_real_toNNReal).abs)).bddAbove

lemma brownianSup_nonneg (T : ℝ≥0) (ω : ℕ → C(unitInterval, ℝ)) : 0 ≤ brownianSup T ω :=
  Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact abs_nonneg _)

lemma abs_gluedWienerProcess_le_brownianSup {T u : ℝ≥0} (hu : u ≤ T)
    (ω : ℕ → C(unitInterval, ℝ)) : |gluedWienerProcess u ω| ≤ brownianSup T ω :=
  le_csSup (bddAbove_abs_gluedWienerProcess_Icc T ω)
    ⟨(u : ℝ), ⟨u.coe_nonneg, NNReal.coe_le_coe.mpr hu⟩, by simp⟩

private lemma measurable_brownianSup (T : ℝ≥0) : Measurable (brownianSup T) := by
  let D : Set ℝ := (Set.Icc (0 : ℝ) T ∩ Set.range ((↑) : ℚ → ℝ)) ∪ {(T : ℝ)}
  have hD_sub : D ⊆ Set.Icc (0 : ℝ) T :=
    union_subset inter_subset_left (singleton_subset_iff.mpr ⟨T.coe_nonneg, le_rfl⟩)
  have hD_ct : D.Countable := ((Set.countable_range ((↑) : ℚ → ℝ)).mono
    (inter_subset_right : Set.Icc (0 : ℝ) T ∩ _ ⊆ _)).union (Set.countable_singleton _)
  obtain ⟨q, hq⟩ := hD_ct.exists_eq_range ⟨(T : ℝ), Or.inr rfl⟩
  have hpre (r : ℝ) : (brownianSup T) ⁻¹' Set.Ioi r =
      ⋃ i : ℕ, {ω : ℕ → C(unitInterval, ℝ) | r < |gluedWienerProcess (q i).toNNReal ω|} := by
    ext ω; simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_iUnion, Set.mem_ofPred_eq]
    refine ⟨fun hlt ↦ ?_, fun ⟨i, hi⟩ ↦ hi.trans_le (le_csSup
      (bddAbove_abs_gluedWienerProcess_Icc T ω) ⟨q i, hD_sub (hq ▸ Set.mem_range_self i), rfl⟩)⟩
    obtain ⟨_, ⟨t, ht, rfl⟩, hrt⟩ := (lt_csSup_iff (bddAbove_abs_gluedWienerProcess_Icc T ω)
      ⟨0, 0, ⟨le_rfl, T.coe_nonneg⟩, by simp⟩).mp hlt
    rcases eq_or_lt_of_le ht.2 with rfl | ht_lt
    · have hT_mem : (T : ℝ) ∈ Set.range q := hq ▸ Or.inr rfl
      obtain ⟨i, hi⟩ := hT_mem; exact ⟨i, hi.symm ▸ hrt⟩
    · have hcont : ContinuousAt (fun u : ℝ ↦ |gluedWienerProcess u.toNNReal ω|) t :=
        ((continuous_gluedWienerProcess ω).comp continuous_real_toNNReal).abs.continuousAt
      obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (hcont.eventually (isOpen_Ioi.mem_nhds hrt))
      obtain ⟨a, hat, ha_lt⟩ := exists_rat_btwn (lt_min ht_lt (lt_add_of_pos_right t hδ))
      have ha_mem : (a : ℝ) ∈ Set.range q :=
        hq ▸ Or.inl ⟨⟨ht.1.trans hat.le, ha_lt.le.trans (min_le_left _ _)⟩, a, rfl⟩
      obtain ⟨i, hi⟩ := ha_mem
      refine ⟨i, hi.symm ▸ hball (Metric.mem_ball.mpr ?_)⟩
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hat)]; linarith [ha_lt.trans_le (min_le_right _ _)]
  rw [measurable_iff_comap_le, BorelSpace.measurable_eq (α := ℝ), borel_eq_generateFrom_Ioi,
    MeasurableSpace.comap_generateFrom, MeasurableSpace.generateFrom_le_iff]
  rintro _ ⟨_, ⟨r, rfl⟩, rfl⟩; rw [hpre r]
  exact MeasurableSet.iUnion fun i ↦ measurableSet_lt measurable_const
    (continuous_abs.measurable.comp (measurable_gluedWienerProcess _))

lemma hasLaw_gluedWienerProcess (u : ℝ≥0) :
    HasLaw (gluedWienerProcess u) (gaussianReal 0 u) stdWienerInfinitePi := by
  simpa only [tsub_zero, show gluedWienerProcess u - gluedWienerProcess 0 = gluedWienerProcess u
    from funext fun ω ↦ by simp [gluedWienerProcess_zero]] using
    hasLaw_sub_gluedWienerProcess (zero_le : (0 : ℝ≥0) ≤ u)

private lemma measureReal_abs_gluedWienerProcess_gt_le {u : ℝ≥0} {α : ℝ} (hα : 0 < α) :
    stdWienerInfinitePi.real {ω | α < |gluedWienerProcess u ω|} ≤ (u : ℝ) / α ^ 2 := by
  have hlaw := hasLaw_gluedWienerProcess u
  have hmem : MemLp (gluedWienerProcess u) 2 stdWienerInfinitePi :=
    (memLp_id_gaussianReal (μ := 0) (v := u) 2).comp_measurePreserving
      ⟨measurable_gluedWienerProcess u, hlaw.map_eq⟩
  have hint : ∫ ω, gluedWienerProcess u ω ∂stdWienerInfinitePi = 0 := by
    rw [hlaw.integral_eq, integral_id_gaussianReal]
  have hcheb : stdWienerInfinitePi {ω | α < |gluedWienerProcess u ω|} ≤
      ENNReal.ofReal ((u : ℝ) / α ^ 2) := by
    rw [← variance_id_gaussianReal (μ := 0) (v := u), ← hlaw.variance_eq]
    exact (measure_mono fun ω hω ↦ by
      simpa only [Set.mem_ofPred_eq, hint, sub_zero] using le_of_lt hω).trans
      (meas_ge_le_variance_div_sq hmem hα)
  simpa only [measureReal_def, ENNReal.toReal_ofReal (div_nonneg u.coe_nonneg (sq_nonneg α))]
    using ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb

/-- Universal `L¹` Etemadi maximal constant `3 * (1 + ∑_m 3 / (m + 1)²)`. -/
@[expose] def brownianSupConst : ℝ := 3 * (1 + ∑' m : ℕ, (3 : ℝ) / ((m + 1 : ℝ) ^ 2))

private lemma summable_three_div_nat_add_one_sq :
    Summable (fun m : ℕ ↦ (3 : ℝ) / ((m + 1 : ℝ) ^ 2)) :=
  (((by simpa only [one_div] using Real.summable_nat_pow_inv.mpr one_lt_two :
    Summable (fun m : ℕ ↦ (1 : ℝ) / (m : ℝ) ^ 2)).comp_injective Nat.succ_injective).mul_left
    3).congr fun m ↦ by dsimp only [Function.comp_apply]; push_cast; ring

lemma brownianSupConst_pos : 0 < brownianSupConst := by
  have : 0 ≤ ∑' m : ℕ, (3 : ℝ) / ((m + 1 : ℝ) ^ 2) := tsum_nonneg fun _ ↦ by positivity
  unfold brownianSupConst; linarith

private lemma lintegral_brownianSup_le {j : ℕ} (hj : 1 ≤ j) :
    ∫⁻ ω, ENNReal.ofReal (brownianSup (j : ℝ≥0) ω) ∂stdWienerInfinitePi ≤
      ENNReal.ofReal (brownianSupConst * Real.sqrt j) := by
  have hj_pos : (0 : ℝ) < j := Nat.cast_pos.mpr hj
  let a : ℝ := 3 * Real.sqrt j; have ha_pos : 0 < a := by positivity
  let ind (m : ℕ) (ω : ℕ → C(unitInterval, ℝ)) : ℝ≥0∞ :=
    {ω' | a * (m + 1 : ℝ) < brownianSup (j : ℝ≥0) ω'}.indicator 1 ω
  have hind_meas (m : ℕ) : Measurable (ind m) :=
    measurable_const.indicator (measurableSet_lt measurable_const (measurable_brownianSup j))
  have hpt (ω : ℕ → C(unitInterval, ℝ)) :
      ENNReal.ofReal (brownianSup (j : ℝ≥0) ω) ≤ ENNReal.ofReal a * (1 + ∑' m : ℕ, ind m ω) := by
    have hex : ∃ k : ℕ, brownianSup (j : ℝ≥0) ω ≤ a * (k + 1 : ℝ) := by
      obtain ⟨k, hk⟩ := exists_nat_gt (brownianSup (j : ℝ≥0) ω / a)
      exact ⟨k, by nlinarith [(div_lt_iff₀ ha_pos).mp hk]⟩
    classical
    let k : ℕ := Nat.find hex
    have hsum_le : (k : ℝ≥0∞) ≤ ∑' m : ℕ, ind m ω := by
      have heq : ∑ _m ∈ Finset.range k, (1 : ℝ≥0∞) = ∑ m ∈ Finset.range k, ind m ω :=
        Finset.sum_congr rfl fun m hm ↦ (Set.indicator_of_mem
          (lt_of_not_ge (Nat.find_min hex (Finset.mem_range.mp hm))) (fun _ ↦ (1 : ℝ≥0∞))).symm
      simpa using heq.trans_le (sum_le_tsum _)
    refine (ENNReal.ofReal_le_ofReal (show brownianSup (j : ℝ≥0) ω ≤
      a * (1 + k : ℝ) by linarith [Nat.find_spec hex])).trans ?_
    rw [ENNReal.ofReal_mul ha_pos.le, ENNReal.ofReal_add zero_le_one (Nat.cast_nonneg k),
      ENNReal.ofReal_one, ENNReal.ofReal_natCast]
    exact mul_le_mul_right (add_le_add_right hsum_le 1) _
  have htail (m : ℕ) :
      ∫⁻ ω, ind m ω ∂stdWienerInfinitePi ≤ ENNReal.ofReal ((3 : ℝ) / (m + 1 : ℝ) ^ 2) := by
    rw [lintegral_indicator_one (measurableSet_lt measurable_const (measurable_brownianSup j)),
      ← MeasureTheory.ofReal_measureReal]; apply ENNReal.ofReal_le_ofReal
    let X : ℝ → (ℕ → C(unitInterval, ℝ)) → ℝ := fun t ω ↦ gluedWienerProcess t.toNNReal ω
    have hetem := measureReal_sSup_Icc_gt_three_mul_le_of_isCadlag (P := stdWienerInfinitePi)
      (X := X) (T := (j : ℝ)) (Nat.cast_nonneg j)
      (by simpa [X] using hasIndepIncrements_gluedWienerProcess)
      (fun t _ ↦ (measurable_gluedWienerProcess _).aemeasurable) (fun ω ↦ by simp [X])
      (fun ω ↦ Continuous.isCadlag <| by
        simpa only [X, Real.toNNReal_coe] using continuous_gluedWienerProcess ω)
      (α := (m + 1 : ℝ) * Real.sqrt j) (by positivity)
    rw [show {ω' | a * (m + 1 : ℝ) < brownianSup (j : ℝ≥0) ω'} =
        {ω' | 3 * ((m + 1 : ℝ) * Real.sqrt j) < sSup ((fun t : ℝ ↦ ‖X t ω'‖) '' Set.Icc 0 (j : ℝ))}
      from by ext ω'; simp only [Set.mem_ofPred_eq, Real.norm_eq_abs, a, brownianSup, X,
        NNReal.coe_natCast, mul_assoc]; rw [mul_comm (Real.sqrt j) (m + 1 : ℝ)]]
    have hsup_le : (⨆ t ∈ Set.Icc (0 : ℝ) (j : ℝ),
          stdWienerInfinitePi.real {ω | (m + 1 : ℝ) * Real.sqrt j < |X t ω|}) ≤
        (j : ℝ) / ((m + 1 : ℝ) * Real.sqrt j) ^ 2 := Real.iSup_le (fun t ↦ Real.iSup_le (fun ht ↦
      (measureReal_abs_gluedWienerProcess_gt_le (u := t.toNNReal) (α := (m + 1 : ℝ) * Real.sqrt j)
        (by positivity)).trans (div_le_div_of_nonneg_right
        (by rw [Real.coe_toNNReal t ht.1]; exact ht.2) (sq_nonneg _))) (by positivity))
        (by positivity)
    refine hetem.trans ((mul_le_mul_of_nonneg_left hsup_le zero_le_three).trans_eq ?_)
    rw [mul_pow, Real.sq_sqrt hj_pos.le]; field_simp [(by positivity : (m + 1 : ℝ) ≠ 0), hj_pos.ne']
  have hind_m : Measurable (fun ω ↦ ∑' m : ℕ, ind m ω) := by
    rw [show (fun ω ↦ ∑' m : ℕ, ind m ω) = fun ω ↦ ⨆ s : Finset ℕ, ∑ m ∈ s, ind m ω from
      funext fun _ ↦ tsum_eq_iSup_sum]
    exact Measurable.iSup fun s ↦ Finset.measurable_sum s fun m _ ↦ hind_meas m
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_const_mul (ENNReal.ofReal a) (hind_m.const_add (1 : ℝ≥0∞)),
    lintegral_add_left (measurable_const : Measurable fun _ ↦ (1 : ℝ≥0∞)) _, lintegral_const,
    measure_univ, one_mul, lintegral_tsum fun m ↦ (hind_meas m).aemeasurable]
  refine (mul_le_mul_right (add_le_add_right (tsum_le_tsum htail) 1) _).trans_eq ?_
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) summable_three_div_nat_add_one_sq,
    ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (tsum_nonneg fun _ ↦ by positivity),
    ← ENNReal.ofReal_mul ha_pos.le]; congr 1; unfold brownianSupConst a; ring

lemma integrable_brownianSup (j : ℕ) :
    Integrable (brownianSup (j : ℝ≥0)) stdWienerInfinitePi := by
  rcases eq_or_ne j 0 with rfl | hj
  · rw [Nat.cast_zero, show brownianSup (0 : ℝ≥0) = 0 from funext fun ω ↦ by simp [brownianSup]]
    exact integrable_zero _ _ _
  · refine ⟨(measurable_brownianSup j).aestronglyMeasurable, ?_⟩
    change ∫⁻ ω, ‖brownianSup (j : ℝ≥0) ω‖ₑ ∂stdWienerInfinitePi < ⊤
    simp_rw [Real.eNorm_of_nonneg (brownianSup_nonneg j _)]
    exact (lintegral_brownianSup_le (Nat.pos_of_ne_zero hj)).trans_lt ENNReal.ofReal_lt_top

lemma integral_brownianSup_le {j : ℕ} (hj : 1 ≤ j) :
    ∫ ω, brownianSup (j : ℝ≥0) ω ∂stdWienerInfinitePi ≤ brownianSupConst * Real.sqrt j := by
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun ω ↦ brownianSup_nonneg j ω)
    (measurable_brownianSup j).aestronglyMeasurable]
  simpa only [ENNReal.toReal_ofReal (mul_nonneg brownianSupConst_pos.le (Real.sqrt_nonneg j))]
    using ENNReal.toReal_mono ENNReal.ofReal_ne_top (lintegral_brownianSup_le hj)

lemma ae_eventually_not_mem_of_measure_le_div_sq
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} (A : ℕ → Set Ω') (C : ℝ) (hC : 0 ≤ C)
    (hA : ∀ m : ℕ, P' (A m) ≤ ENNReal.ofReal (C / (m + 2 : ℝ) ^ 2)) :
    ∀ᵐ ω ∂P', ∀ᶠ m : ℕ in atTop, ω ∉ A m := by
  have hs : Summable (fun m : ℕ ↦ C / (m + 2 : ℝ) ^ 2) :=
    (((by simpa only [one_div] using Real.summable_nat_pow_inv.mpr one_lt_two :
      Summable (fun m : ℕ ↦ (1 : ℝ) / (m : ℝ) ^ 2)).comp_injective
      (fun a b hab ↦ Nat.add_right_cancel hab : Function.Injective (· + 2))).mul_left C).congr
      fun m ↦ by dsimp only [Function.comp_apply]; push_cast; ring
  exact ae_eventually_notMem <| ne_top_of_le_ne_top (by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hs]; exact ENNReal.ofReal_ne_top)
    (tsum_le_tsum hA)

lemma measureReal_abs_ge_two_log_le_of_gaussianReal
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → ℝ} {v : ℝ≥0} (hv : (v : ℝ) ≤ 1) (hZ : HasLaw Z (gaussianReal 0 v) P') (r : ℕ) :
    P'.real {ω | 2 * Real.log (r + 2 : ℝ) < |Z ω|} ≤ 2 * Real.exp (1 / 2) / (r + 2 : ℝ) ^ 2 := by
  have hhalf {W : Ω' → ℝ} (hW : HasLaw W (gaussianReal 0 v) P') :
      P'.real {ω | 2 * Real.log (r + 2 : ℝ) ≤ W ω} ≤ Real.exp (1 / 2) / (r + 2 : ℝ) ^ 2 := by
    have hint : Integrable (fun ω ↦ Real.exp (1 * W ω)) P' :=
      (integrable_map_measure (by fun_prop : AEStronglyMeasurable (fun x : ℝ ↦ Real.exp (1 * x)) _)
        hW.aemeasurable).mp (hW.map_eq ▸ integrable_exp_mul_gaussianReal 1)
    have hmgf := (measure_ge_le_exp_mul_mgf (2 * Real.log (r + 2 : ℝ)) zero_le_one hint).trans_eq
      (by rw [mgf_gaussianReal hW 1])
    have hexp_a : Real.exp (-(2 * Real.log (r + 2 : ℝ))) = ((r + 2 : ℝ) ^ 2)⁻¹ := by
      rw [Real.exp_neg, ← Real.log_rpow (by positivity : (0 : ℝ) < r + 2), Real.rpow_two,
        Real.exp_log (by positivity)]
    refine (hmgf.trans_eq (by congr 1; ring)).trans ((mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hv zero_le_two))
      (by positivity)).trans_eq (by rw [neg_one_mul, hexp_a]; ring))
  have hsub : {ω | 2 * Real.log (r + 2 : ℝ) < |Z ω|} ⊆
      {ω | 2 * Real.log (r + 2 : ℝ) ≤ Z ω} ∪ {ω | 2 * Real.log (r + 2 : ℝ) ≤ -Z ω} := fun ω hω ↦ by
    rw [Set.mem_ofPred_eq] at hω
    rcases le_abs.mp hω.le with h | h <;> [exact Or.inl h; exact Or.inr h]
  have h2 := hhalf (W := fun ω ↦ -Z ω) (by simpa [Pi.neg_def] using gaussianReal_neg hZ)
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans ?_)
  linarith [hhalf hZ, h2, show 2 * (Real.exp (1 / 2) / (r + 2 : ℝ) ^ 2) =
    2 * Real.exp (1 / 2) / (r + 2 : ℝ) ^ 2 by ring]

end BrownianSupBound

end Papers.arxiv_2610_22073
