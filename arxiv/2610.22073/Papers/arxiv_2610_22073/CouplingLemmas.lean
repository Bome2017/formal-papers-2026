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

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Kernel.CondDistrib
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Papers.arxiv_2610_22073.IndepZAsymptotics
public import TauCeti.MeasureTheory.OptimalTransport.Coupling

import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import TauCeti.MeasureTheory.OptimalTransport.Compactness

/-!
# Almost Sure Approximation, Erratum Counterexample, and Coupling Lemmas (Section 3)

Formalizes Corollary 2.6, the compiling counterexample for the unscaled `S_n(f)` statement in
Theorem 2.5(d), and the two coupling pillars of Section 3 of `arXiv:2610.22073`:

- `erratum_thm_main_unscaled_Snf_counterexample`: concrete Bernoulli-shift counterexample
  showing that `n² · μ(|S_n(f) - ∑_{j=1}^n Z_j| > √n · b_n) → 0` fails for the unscaled
  `f = (1 / σ) F_raw` (`specialFun`), whereas `thm_main` proves it for `F_raw` (`specialFunRaw`).
- `ae_tendsto_birkhoffSum_sub_sum_indepZ` (**Corollary 2.6**, lines 270–275):
  `μ`-almost surely `|S_n(F_raw) - ∑_{j=1}^n Z_j| / (√n · (log₂ log₂ n)⁻¹/ᵖ) → 0` for `p > 2`.
- `berkes_philipp_gluing` (**Lemma 3.1**, `\label{lem: Berkes Philipp}`, `[MR515811, Lemma A.1]`):
  gluing two probability distributions `F` on `E₁ × E₂` and `G` on `E₂ × E₃` with matching `E₂`
  marginal on standard Borel spaces via regular conditional distributions (`condDistrib`) and
  kernel composition products (`compProd`).
- `gouezel_sequence_coupling` (**Lemma 3.2**, `\label{lem: Gouezel}`, `[MR2663640, Lemma 3.2]`):
  extracting a joint coupling of infinite random sequences from finite-horizon couplings via
  Prokhorov compactness (`TauCeti.isCompact_setOfPred_isCoupling`) and Portmanteau's theorem.

## Main declarations

- `Papers.«arxiv-2610.22073».erratum_thm_main_unscaled_Snf_counterexample`
- `Papers.«arxiv-2610.22073».ae_tendsto_birkhoffSum_sub_sum_indepZ`
- `Papers.«arxiv-2610.22073».berkes_philipp_gluing`
- `Papers.«arxiv-2610.22073».gouezel_sequence_coupling`

## Source correspondence

`Strong_invariance_principle-2.tex` (`arXiv:2610.22073`):
- Section 2.1 Corollary 2.6 (lines 270–275): `ae_tendsto_birkhoffSum_sub_sum_indepZ`.
- Section 3 Lemma 3.1 (lines 541–543): `berkes_philipp_gluing`.
- Section 3 Lemma 3.2 (lines 545–554): `gouezel_sequence_coupling`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal BigOperators Topology

namespace Papers.arxiv_2610_22073

open scoped Papers.arxiv_2610_22073

/-! ### 1. Erratum Counterexample for Unscaled `S_n(f)` and Corollary 2.6 -/

section Corollary26

variable {X : Type*} [MeasurableSpace X] {T : X → X} {μ : Measure X}

/-- **Erratum Counterexample for Unscaled `S_n(f)` in Theorem 2.5(d)** (Section 2.1, lines 201,
251–266): on the concrete Bernoulli-shift system (`BernoulliShiftSpace`, `bernoulliShiftMeasure`,
`bernoulliShiftMap`), `f = (1 / σ) F_raw` has asymptotic variance `1` while `Z_j` has asymptotic
variance `σ² ≠ 1` (`σ = √2 ln 2 < 1`). Consequently, for `b_n = (log₂ log₂ n)⁻¹/⁴`,
`n² · μ(|S_n(f) - ∑_{j=1}^n Z_j| > √n · b_n)` does NOT converge to `0`. -/
theorem erratum_thm_main_unscaled_Snf_counterexample :
    ∃ (b : ℕ → ℝ),
      (∀ n : ℕ, 0 < b n) ∧
      Tendsto b atTop (nhds 0) ∧
      Tendsto (fun n : ℕ ↦ b n * Real.sqrt (log2 (log2 n) / lg3 n)) atTop atTop ∧
      ¬ Tendsto (fun n : ℕ ↦
        (n : ℝ) ^ 2 *
          (bernoulliShiftMeasure {x | Real.sqrt n * b n <
            |birkhoffSum (specialFun bernoulliShift_rademacherFamily bernoulliShiftMap)
              bernoulliShiftMap n x -
              ∑ j ∈ Finset.Icc 1 n,
                indepZ bernoulliShift_rademacherFamily bernoulliShiftMap j x|}).toReal)
        atTop (nhds 0) := by
  let b : ℕ → ℝ := fun n ↦ if 16 ≤ n then (log2 (log2 n)) ^ (-(1 / 4 : ℝ)) else 1
  have hb_pos : ∀ n : ℕ, 0 < b n := by
    intro n
    dsimp [b]
    split_ifs with hn16
    · have hn_real : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn16
      have hlogn : 4 ≤ log2 n := by rw [← log2_sixteen]; exact log2_le_log2 (by norm_num) hn_real
      have hloglogn : 2 ≤ log2 (log2 n) := by
        rw [← log2_four]
        exact log2_le_log2 (by norm_num) hlogn
      exact Real.rpow_pos_of_pos (by linarith) _
    · norm_num
  have hloglog_lim : Tendsto (fun n : ℕ ↦ log2 (log2 n)) atTop atTop := by
    have hlog_lim : Tendsto (fun n : ℕ ↦ log2 n) atTop atTop := by
      rw [tendsto_atTop]
      intro B
      refine (eventually_ge_atTop (Nat.ceil ((2 : ℝ) ^ max B 1) + 1)).mono fun n hj ↦ ?_
      have hpow_le : (2 : ℝ) ^ max B 1 ≤ (n : ℝ) := by
        calc (2 : ℝ) ^ max B 1 ≤ (Nat.ceil ((2 : ℝ) ^ max B 1) : ℝ) := Nat.le_ceil _
          _ ≤ (n : ℝ) := by exact_mod_cast (by omega : Nat.ceil ((2 : ℝ) ^ max B 1) ≤ n)
      have h1 := log2_le_log2 (Real.rpow_pos_of_pos (by norm_num) _) hpow_le
      rw [log2_rpow] at h1
      exact (le_max_left B 1).trans h1
    rw [tendsto_atTop] at hlog_lim ⊢
    intro B
    have hN' := hlog_lim ((2 : ℝ) ^ max B 1)
    rw [eventually_atTop] at hN'
    rcases hN' with ⟨N, hN⟩
    refine eventually_atTop.mpr ⟨max N 16, fun n hn ↦ ?_⟩
    have hnN : N ≤ n := (le_max_left _ _).trans hn
    have hn16 : 16 ≤ n := (le_max_right _ _).trans hn
    have hn_real : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn16
    have hlogn : 4 ≤ log2 n := by rw [← log2_sixteen]; exact log2_le_log2 (by norm_num) hn_real
    have h1 := log2_le_log2 (Real.rpow_pos_of_pos (by norm_num) _) (hN n hnN)
    rw [log2_rpow] at h1
    exact (le_max_left B 1).trans h1
  have hb_zero : Tendsto b atTop (nhds 0) := by
    have hrpow : Tendsto (fun n : ℕ ↦ (log2 (log2 n)) ^ (-(1 / 4 : ℝ))) atTop (nhds 0) :=
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp hloglog_lim
    refine hrpow.congr' ?_
    filter_upwards [eventually_ge_atTop 16] with n hn16
    simp [b, hn16]
  have hb_scale : Tendsto (fun n : ℕ ↦ b n * Real.sqrt (log2 (log2 n) / lg3 n)) atTop atTop := by
    have hdom : Tendsto (fun n : ℕ ↦ (log2 (log2 n)) ^ ((1 : ℝ) / 8)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 8)).comp hloglog_lim
    have hev_pow : ∀ᶠ n : ℕ in atTop,
        (((1 / 8 : ℝ))⁻¹ / Real.log 2) ≤ (log2 (log2 n)) ^ ((1 : ℝ) / 8) :=
      hdom.eventually (eventually_ge_atTop _)
    refine tendsto_atTop_mono' atTop ?_ hdom
    filter_upwards [eventually_ge_atTop 256, hev_pow] with n hn256 hpow_bd
    have hn_real : (256 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn256
    have hlog256 : log2 256 = 8 := by
      have : (256 : ℝ) = (2 : ℝ) ^ (8 : ℕ) := by norm_num
      rw [this, log2_pow]; norm_num
    have hlogn : 8 ≤ log2 n := by rw [← hlog256]; exact log2_le_log2 (by norm_num) hn_real
    have hloglogn : 3 ≤ log2 (log2 n) := by
      have : log2 8 = 3 := by
        have : (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) := by norm_num
        rw [this, log2_pow]; norm_num
      rw [← this]; exact log2_le_log2 (by norm_num) hlogn
    have hlg3_pos : 0 < lg3 n := by
      have h16 : (16 : ℝ) ≤ (n : ℝ) := by linarith
      have h1 : 1 ≤ lg3 n := by
        rw [← lg3_sixteen]
        exact lg3_monotoneOn (mem_Ici.mpr (by norm_num)) (mem_Ici.mpr (by linarith)) h16
      linarith
    have hlg3_le : lg3 n ≤ (log2 (log2 n)) ^ ((1 : ℝ) / 4) := by
      have hy_pos : 0 < log2 (log2 n) := by linarith
      have hlog_pow : Real.log ((log2 (log2 n)) ^ ((1 : ℝ) / 8)) =
          ((1 : ℝ) / 8) * Real.log (log2 (log2 n)) := Real.log_rpow hy_pos _
      have hlog_le1 : Real.log ((log2 (log2 n)) ^ ((1 : ℝ) / 8)) ≤
          (log2 (log2 n)) ^ ((1 : ℝ) / 8) := by
        linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hy_pos ((1 : ℝ) / 8))]
      have hlog_le2 : Real.log (log2 (log2 n)) ≤
          (((1 / 8 : ℝ))⁻¹) * (log2 (log2 n)) ^ ((1 : ℝ) / 8) := by
        rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]
        linarith
      have hmul_le : (((1 / 8 : ℝ))⁻¹ / Real.log 2) * (log2 (log2 n)) ^ ((1 : ℝ) / 8) ≤
          (log2 (log2 n)) ^ ((1 : ℝ) / 8) * (log2 (log2 n)) ^ ((1 : ℝ) / 8) :=
        mul_le_mul_of_nonneg_right hpow_bd (Real.rpow_nonneg hy_pos.le _)
      have hcomb : (log2 (log2 n)) ^ ((1 : ℝ) / 8) * (log2 (log2 n)) ^ ((1 : ℝ) / 8) =
          (log2 (log2 n)) ^ ((1 : ℝ) / 4) := by
        rw [← Real.rpow_add hy_pos]; norm_num
      rw [lg3_def, log2_def (log2 (log2 n)), div_le_iff₀ log_two_pos, mul_comm]
      have hdiv : Real.log (log2 (log2 n)) ≤
          Real.log 2 * ((((1 / 8 : ℝ))⁻¹ / Real.log 2) * (log2 (log2 n)) ^ ((1 : ℝ) / 8)) := by
        have hcancel : Real.log 2 * (((1 / 8 : ℝ))⁻¹ / Real.log 2) = ((1 / 8 : ℝ))⁻¹ :=
          mul_div_cancel₀ _ log_two_pos.ne'
        calc Real.log (log2 (log2 n))
            ≤ (((1 / 8 : ℝ))⁻¹) * (log2 (log2 n)) ^ ((1 : ℝ) / 8) := hlog_le2
          _ = (Real.log 2 * (((1 / 8 : ℝ))⁻¹ / Real.log 2)) *
                (log2 (log2 n)) ^ ((1 : ℝ) / 8) := by rw [hcancel]
          _ = Real.log 2 * ((((1 / 8 : ℝ))⁻¹ / Real.log 2) *
                (log2 (log2 n)) ^ ((1 : ℝ) / 8)) := by ring
      calc Real.log (log2 (log2 n))
          ≤ Real.log 2 * ((((1 / 8 : ℝ))⁻¹ / Real.log 2) *
              (log2 (log2 n)) ^ ((1 : ℝ) / 8)) := hdiv
        _ ≤ Real.log 2 * ((log2 (log2 n)) ^ ((1 : ℝ) / 8) *
              (log2 (log2 n)) ^ ((1 : ℝ) / 8)) :=
            mul_le_mul_of_nonneg_left hmul_le log_two_pos.le
        _ = Real.log 2 * (log2 (log2 n)) ^ ((1 : ℝ) / 4) := by rw [hcomb]
    have h16 : 16 ≤ n := by omega
    simp only [b, h16, ite_true]
    have hsqrt_eq : Real.sqrt (log2 (log2 n) / lg3 n) =
        (log2 (log2 n)) ^ ((1 : ℝ) / 2) / Real.sqrt (lg3 n) := by
      rw [Real.sqrt_div (by linarith), Real.sqrt_eq_rpow]
    have hsqrt_lg3_le : Real.sqrt (lg3 n) ≤ (log2 (log2 n)) ^ ((1 : ℝ) / 8) := by
      rw [Real.sqrt_eq_rpow]
      calc (lg3 n) ^ ((1 : ℝ) / 2)
          ≤ ((log2 (log2 n)) ^ ((1 : ℝ) / 4)) ^ ((1 : ℝ) / 2) :=
            Real.rpow_le_rpow hlg3_pos.le hlg3_le (by norm_num)
        _ = (log2 (log2 n)) ^ ((1 : ℝ) / 8) := by
            rw [← Real.rpow_mul (by linarith)]; norm_num
    rw [hsqrt_eq, ← mul_div_assoc, ← Real.rpow_add (by linarith)]
    have hexp1 : -(1 / 4 : ℝ) + (1 : ℝ) / 2 = (1 : ℝ) / 4 := by norm_num
    rw [hexp1, le_div_iff₀ (Real.sqrt_pos.mpr hlg3_pos)]
    calc (log2 (log2 n)) ^ ((1 : ℝ) / 8) * Real.sqrt (lg3 n)
        ≤ (log2 (log2 n)) ^ ((1 : ℝ) / 8) * (log2 (log2 n)) ^ ((1 : ℝ) / 8) :=
          mul_le_mul_of_nonneg_left hsqrt_lg3_le (Real.rpow_nonneg (by linarith) _)
      _ = (log2 (log2 n)) ^ ((1 : ℝ) / 8 + (1 : ℝ) / 8) := by
          rw [← Real.rpow_add (by linarith)]
      _ = (log2 (log2 n)) ^ ((1 : ℝ) / 4) := by norm_num
  refine ⟨b, hb_pos, hb_zero, hb_scale, fun hlim ↦ ?_⟩
  let fam := bernoulliShift_rademacherFamily
  let T := bernoulliShiftMap
  let μ := bernoulliShiftMeasure
  have hT := measurePreserving_bernoulliShiftMap
  have hraw := (thm_main fam hT).2.2.2 (Eventually.of_forall hb_pos) hb_scale
  have hraw_prob : Tendsto (fun n : ℕ ↦
      (μ {x | Real.sqrt n * b n <
        |birkhoffSum (specialFunRaw fam T) T n x -
          ∑ j ∈ Finset.Icc 1 n, indepZ fam T j x|}).toReal)
      atTop (nhds 0) := by
    have hdiv : Tendsto (fun n : ℕ ↦
        ((n : ℝ) ^ 2 *
          (μ {x | Real.sqrt n * b n <
            |birkhoffSum (specialFunRaw fam T) T n x -
              ∑ j ∈ Finset.Icc 1 n, indepZ fam T j x|}).toReal) / ((n : ℝ) ^ 2))
        atTop (nhds 0) := by
      simpa using hraw.div_atTop
        ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop)
    refine hdiv.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn1
    have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    field_simp [hn_ne]
  have hunscaled_prob : Tendsto (fun n : ℕ ↦
      (μ {x | Real.sqrt n * b n <
        |birkhoffSum (specialFun fam T) T n x -
          ∑ j ∈ Finset.Icc 1 n, indepZ fam T j x|}).toReal)
      atTop (nhds 0) := by
    have hdiv : Tendsto (fun n : ℕ ↦
        ((n : ℝ) ^ 2 *
          (μ {x | Real.sqrt n * b n <
            |birkhoffSum (specialFun fam T) T n x -
              ∑ j ∈ Finset.Icc 1 n, indepZ fam T j x|}).toReal) / ((n : ℝ) ^ 2))
        atTop (nhds 0) := by
      simpa using hlim.div_atTop
        ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop)
    refine hdiv.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn1
    have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    field_simp [hn_ne]
  have hvar_lim := tendsto_integral_sq_indepZ fam hT
  have hev_v : ∀ᶠ j : ℕ in atTop, sigmaSq / 2 ≤ ∫ x, (indepZ fam T j x) ^ 2 ∂μ :=
    hvar_lim.eventually (eventually_ge_nhds (by linarith [sigmaSq_pos]))
  rw [eventually_atTop] at hev_v
  rcases hev_v with ⟨J₀, hJ₀⟩
  have hZ_lower : ∀ᶠ n : ℕ in atTop,
      (1 / 40 : ℝ) ≤
        (μ {x | (sigma / 4) * Real.sqrt n <
          |∑ j ∈ Finset.Icc 1 n, indepZ fam T j x|}).toReal := by
    filter_upwards [eventually_ge_atTop (2 * max J₀ 16 + 1)] with n hn
    let W : BernoulliShiftSpace → ℝ := fun x ↦ ∑ j ∈ Finset.Icc 1 n, indepZ fam T j x
    let V : ℝ := ∫ x, W x ^ 2 ∂μ
    let sBase := (Finset.Icc 1 n).sigma fun j ↦ (kWindow j) ×ˢ ({false, true} : Finset Bool)
    let φ : ((j : ℕ) × ℕ × Bool) → Σ _ : ℕ, ℕ :=
      fun q ↦ ⟨q.2.1, if q.2.2 then q.1 + dSeq q.2.1 else q.1⟩
    have hφ_inj : Set.InjOn φ sBase := by
      intro q₁ hq₁ q₂ hq₂ heq
      simp only [Finset.mem_coe, sBase, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_product,
        kWindow_def, Finset.mem_filter] at hq₁ hq₂
      have hk_eq : q₁.2.1 = q₂.2.1 := congrArg (fun p : Σ _ : ℕ, ℕ ↦ p.1) heq
      have ht_eq : (if q₁.2.2 then q₁.1 + dSeq q₁.2.1 else q₁.1) =
          (if q₂.2.2 then q₂.1 + dSeq q₂.2.1 else q₂.1) :=
        congrArg (fun p : Σ _ : ℕ, ℕ ↦ p.2) heq
      have hd_pos : 0 < dSeq q₁.2.1 := dSeq_pos q₁.2.1
      rcases q₁ with ⟨j₁, k₁, b₁⟩
      rcases q₂ with ⟨j₂, k₂, b₂⟩
      dsimp only at hk_eq ht_eq hq₁ hq₂ hd_pos
      subst hk_eq
      cases b₁ <;> cases b₂ <;> simp only [ite_true, Bool.false_eq_true, ite_false] at ht_eq
      · subst ht_eq; rfl
      · omega
      · omega
      · have hj_eq : j₁ = j₂ := by omega
        subst hj_eq; rfl
    let wBase : ((j : ℕ) × ℕ × Bool) → ℝ :=
      fun q ↦ if q.2.2 then -aSeq q.2.1 else aSeq q.2.1
    let w : (Σ _ : ℕ, ℕ) → ℝ :=
      fun p ↦ ∑ q ∈ sBase.filter (fun q ↦ φ q = p), wBase q
    have hW_eq : ∀ x, W x = ∑ p ∈ sBase.image φ, w p * fam.hBar p.1 (T^[p.2] x) := by
      intro x
      have hfib : ∑ p ∈ sBase.image φ, w p * fam.hBar p.1 (T^[p.2] x) =
          ∑ p ∈ sBase.image φ,
            ∑ q ∈ sBase.filter (fun q ↦ φ q = p), wBase q * fam.hBar (φ q).1 (T^[(φ q).2] x) := by
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        dsimp [w]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun q hq ↦ ?_
        rw [(Finset.mem_filter.mp hq).2]
      rw [hfib, Finset.sum_fiberwise_of_maps_to (fun q hq ↦ Finset.mem_image_of_mem φ hq)
        (fun q ↦ wBase q * fam.hBar (φ q).1 (T^[(φ q).2] x))]
      dsimp [W, sBase, φ]
      rw [Finset.sum_sigma]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [indepZ_eq_sum_aSeq, Finset.sum_product, kWindow_def]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [Finset.sum_insert (by decide : false ∉ ({true} : Finset Bool)),
        Finset.sum_singleton, wBase, ite_true, Bool.false_eq_true, ite_false]
      ring
    have hs_bnd : ∀ p ∈ sBase.image φ, p.2 ≤ 2 * dSeq p.1 + pSeq p.1 := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨q, hq, rfl⟩
      simp only [sBase, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_product,
        kWindow_def, Finset.mem_filter] at hq
      dsimp [φ]
      split_ifs <;> omega
    have hw_sq_eq : ∑ p ∈ sBase.image φ, w p ^ 2 =
        ∑ j ∈ Finset.Icc 1 n, ∫ x, (indepZ fam T j x) ^ 2 ∂μ := by
      rw [Finset.sum_image hφ_inj]
      have hw_sq : ∀ q ∈ sBase, w (φ q) ^ 2 = wBase q ^ 2 := by
        intro q hq
        have hfilt : sBase.filter (fun q' ↦ φ q' = φ q) = {q} := by
          ext q'
          constructor
          · intro h
            rw [Finset.mem_filter] at h
            rw [Finset.mem_singleton]
            exact hφ_inj (Finset.mem_coe.mpr h.1) (Finset.mem_coe.mpr hq) h.2
          · intro h
            rw [Finset.mem_singleton] at h
            subst h
            exact Finset.mem_filter.mpr ⟨hq, rfl⟩
        simp [w, hfilt]
      rw [Finset.sum_congr rfl hw_sq]
      dsimp [sBase]
      rw [Finset.sum_sigma]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [indepZ_integral_sq fam hT j, Finset.sum_product, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [Finset.sum_insert (by decide : false ∉ ({true} : Finset Bool)),
        Finset.sum_singleton, wBase, ite_true, Bool.false_eq_true, ite_false, neg_sq]
      ring
    have hV_eq : V = ∑ j ∈ Finset.Icc 1 n, ∫ x, (indepZ fam T j x) ^ 2 ∂μ := by
      dsimp [V]
      simp_rw [hW_eq]
      rw [rademacher_finset_integral_sq fam hT (sBase.image φ) hs_bnd w, hw_sq_eq]
    have hV_ge : (n : ℝ) * (sigmaSq / 4) ≤ V := by
      let J := max J₀ 16
      have hsub : Finset.Icc J n ⊆ Finset.Icc 1 n := by
        intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
      have hcard_ge : (n : ℝ) / 2 ≤ ((Finset.Icc J n).card : ℝ) := by
        simp only [Nat.card_Icc]
        have : n ≤ 2 * (n + 1 - J) := by omega
        have : (n : ℝ) ≤ 2 * ((n + 1 - J : ℕ) : ℝ) := by exact_mod_cast this
        linarith
      have hhalf_nn : 0 ≤ sigmaSq / 2 := (half_pos sigmaSq_pos).le
      calc (n : ℝ) * (sigmaSq / 4)
          = ((n : ℝ) / 2) * (sigmaSq / 2) := by ring
        _ ≤ ((Finset.Icc J n).card : ℝ) * (sigmaSq / 2) := by gcongr
        _ = ∑ _ ∈ Finset.Icc J n, (sigmaSq / 2) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ j ∈ Finset.Icc J n, ∫ x, (indepZ fam T j x) ^ 2 ∂μ :=
            Finset.sum_le_sum fun j hj ↦ hJ₀ j ((le_max_left J₀ 16).trans (Finset.mem_Icc.mp hj).1)
        _ ≤ V := by
            rw [hV_eq]
            exact Finset.sum_le_sum_of_subset_of_nonneg hsub
              fun _ _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
    have hV_pos : 0 < V :=
      lt_of_lt_of_le
        (mul_pos (by exact_mod_cast (by omega : 0 < n)) (div_pos sigmaSq_pos (by norm_num)))
        hV_ge
    have hW6 : ∫ x, W x ^ 6 ∂μ ≤ 15 * V ^ 3 := by
      simp_rw [hW_eq]
      rw [hV_eq, ← hw_sq_eq]
      exact rademacher_finset_sixth_moment_le fam hT (sBase.image φ) hs_bnd w
    have hW_meas : Measurable W := by
      dsimp [W]
      exact Finset.measurable_sum _ fun j _ ↦ measurable_indepZ fam hT.measurable j
    let M_W : ℝ := ∑ p ∈ sBase.image φ, |w p|
    have hM_nn : 0 ≤ M_W := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hae_W : ∀ᵐ x ∂μ, |W x| ≤ M_W := by
      have hall : ∀ᵐ x ∂μ, ∀ p ∈ sBase.image φ, |fam.hBar p.1 (T^[p.2] x)| = 1 :=
        (eventually_all_finset (sBase.image φ)).mpr fun p _ ↦
          (fam.isRademacher_shift hT p.1 p.2).ae_abs_eq_one
      filter_upwards [hall] with x hx
      rw [hW_eq]
      calc |∑ p ∈ sBase.image φ, w p * fam.hBar p.1 (T^[p.2] x)|
          ≤ ∑ p ∈ sBase.image φ, |w p * fam.hBar p.1 (T^[p.2] x)| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ p ∈ sBase.image φ, |w p| * |fam.hBar p.1 (T^[p.2] x)| := by
            simp_rw [abs_mul]
        _ = M_W := Finset.sum_congr rfl fun p hp ↦ by rw [hx p hp, mul_one]
    have hW_int : ∀ m : ℕ, Integrable (fun x ↦ W x ^ m) μ := by
      intro m
      refine Integrable.of_bound (hW_meas.pow_const m).aestronglyMeasurable (M_W ^ m) ?_
      filter_upwards [hae_W] with x hx
      rw [Real.norm_eq_abs, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) hx m
    have hW4_le : ∫ x, W x ^ 4 ∂μ ≤ 10 * V ^ 2 := by
      have hpt : ∀ x, W x ^ 4 ≤ V * W x ^ 2 + (1 / (4 * V)) * W x ^ 6 := by
        intro x
        have hsq : 0 ≤ (1 / (4 * V)) * W x ^ 2 * (W x ^ 2 - 2 * V) ^ 2 := by positivity
        have hid : (1 / (4 * V)) * W x ^ 2 * (W x ^ 2 - 2 * V) ^ 2 =
            V * W x ^ 2 + (1 / (4 * V)) * W x ^ 6 - W x ^ 4 := by
          field_simp [hV_pos.ne']; ring
        linarith
      calc ∫ x, W x ^ 4 ∂μ
          ≤ ∫ x, (V * W x ^ 2 + (1 / (4 * V)) * W x ^ 6) ∂μ :=
            integral_mono (hW_int 4) (((hW_int 2).const_mul _).add ((hW_int 6).const_mul _)) hpt
        _ = V * (∫ x, W x ^ 2 ∂μ) + (1 / (4 * V)) * (∫ x, W x ^ 6 ∂μ) := by
            rw [integral_add ((hW_int 2).const_mul _) ((hW_int 6).const_mul _),
              integral_const_mul, integral_const_mul]
        _ = V * V + (1 / (4 * V)) * (∫ x, W x ^ 6 ∂μ) := rfl
        _ ≤ V * V + (1 / (4 * V)) * (15 * V ^ 3) := by gcongr
        _ = (19 / 4 : ℝ) * V ^ 2 := by field_simp [hV_pos.ne']; ring
        _ ≤ 10 * V ^ 2 := by nlinarith
    let E : Set BernoulliShiftSpace := {x | (sigma / 4) * Real.sqrt n < |W x|}
    have hE_meas : MeasurableSet E := measurableSet_lt measurable_const hW_meas.norm
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hEc_le : ∫ x in Eᶜ, W x ^ 2 ∂μ ≤ V / 2 := by
      have hbd : ∀ x ∈ Eᶜ, W x ^ 2 ≤ V / 2 := by
        intro x hx
        simp only [E, mem_compl_iff, mem_ofPred_eq, not_lt] at hx
        have hsq : |W x| ^ 2 ≤ ((sigma / 4) * Real.sqrt n) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) hx 2
        rw [sq_abs, mul_pow, div_pow, Real.sq_sqrt hn_pos.le, sigma_sq] at hsq
        linarith [sigmaSq_pos]
      calc ∫ x in Eᶜ, W x ^ 2 ∂μ
          ≤ ∫ _ in Eᶜ, (V / 2) ∂μ :=
            setIntegral_mono_on (hW_int 2).integrableOn (integrableOn_const (by simp))
              hE_meas.compl hbd
        _ = (μ Eᶜ).toReal * (V / 2) := by rw [setIntegral_const, Measure.real, smul_eq_mul]
        _ ≤ 1 * (V / 2) := by
            gcongr
            exact ENNReal.toReal_le_of_le_ofReal zero_le_one
              (by simpa using (prob_le_one : μ Eᶜ ≤ 1))
        _ = V / 2 := one_mul _
    have hE_int_ge : V / 2 ≤ ∫ x in E, W x ^ 2 ∂μ := by
      have hsplit_int := integral_add_compl hE_meas (hW_int 2)
      change (∫ x in E, W x ^ 2 ∂μ) + (∫ x in Eᶜ, W x ^ 2 ∂μ) = V at hsplit_int
      linarith
    have hcs_pt : ∀ x, 40 * V * (E.indicator (fun _ ↦ (1 : ℝ)) x * W x ^ 2) ≤
        400 * V ^ 2 * E.indicator (fun _ ↦ (1 : ℝ)) x + W x ^ 4 := by
      intro x
      by_cases hx : x ∈ E
      · simp only [hx, indicator_of_mem, one_mul, mul_one]
        nlinarith [sq_nonneg (W x ^ 2 - 20 * V)]
      · simp only [hx, not_false_eq_true, indicator_of_notMem, zero_mul, mul_zero]
        positivity
    have hcs_int : 40 * V * (∫ x in E, W x ^ 2 ∂μ) ≤
        400 * V ^ 2 * (μ E).toReal + ∫ x, W x ^ 4 ∂μ := by
      have hint_lhs : Integrable (fun x ↦ 40 * V * (E.indicator (fun _ ↦ (1 : ℝ)) x * W x ^ 2)) μ :=
        ((hW_int 2).indicator hE_meas).const_mul _ |>.congr
          (Eventually.of_forall fun x ↦ by simp [Set.indicator_apply]; ring)
      have hint_rhs : Integrable
          (fun x ↦ 400 * V ^ 2 * E.indicator (fun _ ↦ (1 : ℝ)) x + W x ^ 4) μ :=
        (((integrable_const (1 : ℝ)).indicator hE_meas).const_mul _).add (hW_int 4)
      have hmono := integral_mono hint_lhs hint_rhs hcs_pt
      rw [integral_const_mul, integral_add
        (((integrable_const (1 : ℝ)).indicator hE_meas).const_mul _) (hW_int 4),
        integral_const_mul, integral_indicator hE_meas, setIntegral_const, Measure.real,
        smul_eq_mul, mul_one] at hmono
      have hind_eq : ∫ x, E.indicator (fun _ ↦ (1 : ℝ)) x * W x ^ 2 ∂μ = ∫ x in E, W x ^ 2 ∂μ := by
        rw [← integral_indicator hE_meas]
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        simp [Set.indicator_apply]
      rwa [hind_eq] at hmono
    have h1 : 20 * V ^ 2 ≤ 400 * V ^ 2 * (μ E).toReal + 10 * V ^ 2 := by nlinarith
    have hV2_pos : 0 < 400 * V ^ 2 := by positivity
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 40)]
    nlinarith
  have h1_sub_sig : 0 < 1 - sigma := sub_pos.mpr sigma_lt_one
  have hb_small : ∀ᶠ n : ℕ in atTop,
      (1 / sigma + 1) * b n ≤ ((1 - sigma) / sigma) * (sigma / 4) := by
    have hlim0 : Tendsto (fun n : ℕ ↦ (1 / sigma + 1) * b n) atTop (nhds 0) := by
      simpa using hb_zero.const_mul (1 / sigma + 1)
    have hrhs_pos : 0 < ((1 - sigma) / sigma) * (sigma / 4) :=
      mul_pos (div_pos h1_sub_sig sigma_pos) (div_pos sigma_pos (by norm_num))
    exact hlim0.eventually (eventually_le_nhds hrhs_pos)
  have hcontr : ∀ᶠ n : ℕ in atTop,
      (1 / 40 : ℝ) ≤
        (μ {x | Real.sqrt n * b n <
          |birkhoffSum (specialFunRaw fam T) T n x -
            ∑ j ∈ Finset.Icc 1 n, indepZ fam T j x|}).toReal +
        (μ {x | Real.sqrt n * b n <
          |birkhoffSum (specialFun fam T) T n x -
            ∑ j ∈ Finset.Icc 1 n, indepZ fam T j x|}).toReal := by
    filter_upwards [hZ_lower, hb_small, eventually_ge_atTop 1] with n hlow hbs hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
    have hsub_sets : {x | (sigma / 4) * Real.sqrt n < |∑ j ∈ Finset.Icc 1 n, indepZ fam T j x|} ⊆
        {x | Real.sqrt n * b n <
          |birkhoffSum (specialFunRaw fam T) T n x -
            ∑ j ∈ Finset.Icc 1 n, indepZ fam T j x|} ∪
        {x | Real.sqrt n * b n <
          |birkhoffSum (specialFun fam T) T n x -
            ∑ j ∈ Finset.Icc 1 n, indepZ fam T j x|} := by
      intro x hx
      rw [mem_ofPred_eq] at hx
      rw [mem_union, mem_ofPred_eq, mem_ofPred_eq]
      by_contra hnot
      push Not at hnot
      set Sraw := birkhoffSum (specialFunRaw fam T) T n x
      set Sunsc := birkhoffSum (specialFun fam T) T n x
      set Zsum := ∑ j ∈ Finset.Icc 1 n, indepZ fam T j x
      have hSunsc : Sunsc = (1 / sigma) * Sraw := by
        dsimp [Sunsc, Sraw]
        exact birkhoffSum_const_mul (1 / sigma) (specialFunRaw fam T) T n x
      have hid : ((1 - sigma) / sigma) * Zsum =
          (Sunsc - Zsum) - (1 / sigma) * (Sraw - Zsum) := by
        rw [hSunsc]; field_simp [sigma_pos.ne']; ring
      have habs_id : ((1 - sigma) / sigma) * |Zsum| ≤
          |Sunsc - Zsum| + (1 / sigma) * |Sraw - Zsum| := by
        have h1 : |((1 - sigma) / sigma) * Zsum| = ((1 - sigma) / sigma) * |Zsum| := by
          rw [abs_mul, abs_of_pos (div_pos h1_sub_sig sigma_pos)]
        rw [← h1, hid]
        calc |(Sunsc - Zsum) - (1 / sigma) * (Sraw - Zsum)|
            ≤ |Sunsc - Zsum| + |(1 / sigma) * (Sraw - Zsum)| := abs_sub _ _
          _ = |Sunsc - Zsum| + (1 / sigma) * |Sraw - Zsum| := by
              rw [abs_mul, abs_of_pos (one_div_pos.mpr sigma_pos)]
      have hmul1 : ((1 - sigma) / sigma) * ((sigma / 4) * Real.sqrt n) <
          ((1 - sigma) / sigma) * |Zsum| :=
        mul_lt_mul_of_pos_left hx (div_pos h1_sub_sig sigma_pos)
      have hmul2 : ((1 / sigma + 1) * b n) * Real.sqrt n ≤
          (((1 - sigma) / sigma) * (sigma / 4)) * Real.sqrt n :=
        mul_le_mul_of_nonneg_right hbs hsqrt_pos.le
      have hrhs_le : |Sunsc - Zsum| + (1 / sigma) * |Sraw - Zsum| ≤
          ((1 / sigma + 1) * b n) * Real.sqrt n := by
        have h3 : (1 / sigma) * |Sraw - Zsum| ≤ (1 / sigma) * (Real.sqrt n * b n) :=
          mul_le_mul_of_nonneg_left hnot.1 (one_div_nonneg.mpr sigma_pos.le)
        linarith [hnot.2]
      linarith
    have hunion :
        μ {x | (sigma / 4) * Real.sqrt n < |∑ j ∈ Finset.Icc 1 n, indepZ fam T j x|} ≤
          μ {x | Real.sqrt n * b n <
            |birkhoffSum (specialFunRaw fam T) T n x -
              ∑ j ∈ Finset.Icc 1 n, indepZ fam T j x|} +
          μ {x | Real.sqrt n * b n <
            |birkhoffSum (specialFun fam T) T n x -
              ∑ j ∈ Finset.Icc 1 n, indepZ fam T j x|} :=
      (measure_mono hsub_sets).trans (measure_union_le _ _)
    have hfin1 : μ {x | Real.sqrt n * b n <
        |birkhoffSum (specialFunRaw fam T) T n x -
          ∑ j ∈ Finset.Icc 1 n, indepZ fam T j x|} ≠ ∞ := measure_ne_top μ _
    have hfin2 : μ {x | Real.sqrt n * b n <
        |birkhoffSum (specialFun fam T) T n x -
          ∑ j ∈ Finset.Icc 1 n, indepZ fam T j x|} ≠ ∞ := measure_ne_top μ _
    have htoReal : (μ {x | (sigma / 4) * Real.sqrt n <
        |∑ j ∈ Finset.Icc 1 n, indepZ fam T j x|}).toReal ≤
        (μ {x | Real.sqrt n * b n <
          |birkhoffSum (specialFunRaw fam T) T n x -
            ∑ j ∈ Finset.Icc 1 n, indepZ fam T j x|}).toReal +
        (μ {x | Real.sqrt n * b n <
          |birkhoffSum (specialFun fam T) T n x -
            ∑ j ∈ Finset.Icc 1 n, indepZ fam T j x|}).toReal := by
      calc (μ {x | (sigma / 4) * Real.sqrt n <
              |∑ j ∈ Finset.Icc 1 n, indepZ fam T j x|}).toReal
          ≤ (μ {x | Real.sqrt n * b n <
                |birkhoffSum (specialFunRaw fam T) T n x -
                  ∑ j ∈ Finset.Icc 1 n, indepZ fam T j x|} +
              μ {x | Real.sqrt n * b n <
                |birkhoffSum (specialFun fam T) T n x -
                  ∑ j ∈ Finset.Icc 1 n, indepZ fam T j x|}).toReal :=
            ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin1, hfin2⟩) hunion
        _ = _ := ENNReal.toReal_add hfin1 hfin2
    linarith
  have hsum_zero : Tendsto (fun n : ℕ ↦
      (μ {x | Real.sqrt n * b n <
        |birkhoffSum (specialFunRaw fam T) T n x -
          ∑ j ∈ Finset.Icc 1 n, indepZ fam T j x|}).toReal +
      (μ {x | Real.sqrt n * b n <
        |birkhoffSum (specialFun fam T) T n x -
          ∑ j ∈ Finset.Icc 1 n, indepZ fam T j x|}).toReal)
      atTop (nhds 0) := by
    simpa using hraw_prob.add hunscaled_prob
  have hge0 := ge_of_tendsto hsum_zero hcontr
  linarith

/-- **Corollary 2.6** (Section 2.1, lines 270–275):
for every `p > 2`, `μ`-almost surely
`S_n(F_raw) = ∑_{j=1}^n Z_j + o(√n · (log₂ log₂ n)⁻¹/ᵖ)`. -/
theorem ae_tendsto_birkhoffSum_sub_sum_indepZ [IsProbabilityMeasure μ]
    (fam : KosloffVolnyRademacherFamily T μ) (hT : MeasurePreserving T μ μ)
    {p : ℝ} (hp : 2 < p) :
    ∀ᵐ x ∂μ, Tendsto (fun n : ℕ ↦
      |birkhoffSum (specialFunRaw fam T) T n x - ∑ j ∈ Finset.Icc 1 n, indepZ fam T j x| /
        (Real.sqrt n * (log2 (log2 n)) ^ (-1 / p))) atTop (nhds 0) := by
  let p' : ℝ := (2 + p) / 2
  have hp'2 : 2 < p' := by dsimp [p']; linarith
  have hp'p : p' < p := by dsimp [p']; linarith
  let b : ℕ → ℝ := fun n ↦ if 16 ≤ n then (log2 (log2 n)) ^ (-1 / p') else 1
  have hb_pos : ∀ᶠ n in atTop, 0 < b n := by
    filter_upwards [eventually_ge_atTop 16] with n hn16
    have hn_real : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn16
    have hlogn : 4 ≤ log2 n := by rw [← log2_sixteen]; exact log2_le_log2 (by norm_num) hn_real
    have hloglogn : 2 ≤ log2 (log2 n) := by rw [← log2_four]; exact log2_le_log2 (by norm_num) hlogn
    simp only [b, hn16, ite_true]
    exact Real.rpow_pos_of_pos (by linarith) _
  have hlog_lim : Tendsto (fun n : ℕ ↦ log2 n) atTop atTop := by
    rw [tendsto_atTop]
    intro B
    refine (eventually_ge_atTop (Nat.ceil ((2 : ℝ) ^ max B 1) + 1)).mono fun n hj ↦ ?_
    have hpow_le : (2 : ℝ) ^ max B 1 ≤ (n : ℝ) := by
      calc (2 : ℝ) ^ max B 1 ≤ (Nat.ceil ((2 : ℝ) ^ max B 1) : ℝ) := Nat.le_ceil _
        _ ≤ (n : ℝ) := by exact_mod_cast (by omega : Nat.ceil ((2 : ℝ) ^ max B 1) ≤ n)
    have h1 := log2_le_log2 (Real.rpow_pos_of_pos (by norm_num) _) hpow_le
    rw [log2_rpow] at h1
    exact (le_max_left B 1).trans h1
  have hloglog_lim : Tendsto (fun n : ℕ ↦ log2 (log2 n)) atTop atTop := by
    rw [tendsto_atTop] at hlog_lim ⊢
    intro B
    have hN' := hlog_lim ((2 : ℝ) ^ max B 1)
    rw [eventually_atTop] at hN'
    rcases hN' with ⟨N, hN⟩
    refine eventually_atTop.mpr ⟨max N 16, fun n hn ↦ ?_⟩
    have hnN : N ≤ n := (le_max_left _ _).trans hn
    have hn16 : 16 ≤ n := (le_max_right _ _).trans hn
    have hn_real : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn16
    have hlogn : 4 ≤ log2 n := by rw [← log2_sixteen]; exact log2_le_log2 (by norm_num) hn_real
    have h1 := log2_le_log2 (Real.rpow_pos_of_pos (by norm_num) _) (hN n hnN)
    rw [log2_rpow] at h1
    exact (le_max_left B 1).trans h1
  let δ : ℝ := (p' - 2) / (2 * p')
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  have hb_scale : Tendsto (fun n : ℕ ↦ b n * Real.sqrt (log2 (log2 n) / lg3 n)) atTop atTop := by
    have hdom : Tendsto (fun n : ℕ ↦ (log2 (log2 n)) ^ (δ / 2)) atTop atTop :=
      (tendsto_rpow_atTop (by positivity : 0 < δ / 2)).comp hloglog_lim
    have hpow_half : Tendsto (fun n : ℕ ↦ (log2 (log2 n)) ^ (δ / 2)) atTop atTop := hdom
    have hev_pow : ∀ᶠ n : ℕ in atTop,
        ((δ / 2)⁻¹ / Real.log 2) ≤ (log2 (log2 n)) ^ (δ / 2) :=
      hpow_half.eventually (eventually_ge_atTop _)
    refine tendsto_atTop_mono' atTop ?_ hdom
    filter_upwards [eventually_ge_atTop 256, hev_pow] with n hn256 hpow_bd
    have hn_real : (256 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn256
    have hlog256 : log2 256 = 8 := by
      have : (256 : ℝ) = (2 : ℝ) ^ (8 : ℕ) := by norm_num
      rw [this, log2_pow]; norm_num
    have hlogn : 8 ≤ log2 n := by rw [← hlog256]; exact log2_le_log2 (by norm_num) hn_real
    have hloglogn : 3 ≤ log2 (log2 n) := by
      have : log2 8 = 3 := by
        have : (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) := by norm_num
        rw [this, log2_pow]; norm_num
      rw [← this]; exact log2_le_log2 (by norm_num) hlogn
    have hlg3_pos : 0 < lg3 n := by
      have h1 : 1 ≤ lg3 n := by
        rw [← lg3_sixteen]
        exact lg3_monotoneOn (mem_Ici.mpr (by norm_num)) (mem_Ici.mpr (by linarith)) (by linarith)
      linarith
    have hlg3_le : lg3 n ≤ (log2 (log2 n)) ^ δ := by
      have hy_pos : 0 < log2 (log2 n) := by linarith
      have hlog_pow : Real.log ((log2 (log2 n)) ^ (δ / 2)) =
          (δ / 2) * Real.log (log2 (log2 n)) := Real.log_rpow hy_pos _
      have hlog_le1 : Real.log ((log2 (log2 n)) ^ (δ / 2)) ≤ (log2 (log2 n)) ^ (δ / 2) := by
        linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hy_pos (δ / 2))]
      have hlog_le2 : Real.log (log2 (log2 n)) ≤ (δ / 2)⁻¹ * (log2 (log2 n)) ^ (δ / 2) := by
        rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]
        linarith
      have hmul_le : ((δ / 2)⁻¹ / Real.log 2) * (log2 (log2 n)) ^ (δ / 2) ≤
          (log2 (log2 n)) ^ (δ / 2) * (log2 (log2 n)) ^ (δ / 2) :=
        mul_le_mul_of_nonneg_right hpow_bd (Real.rpow_nonneg hy_pos.le _)
      have hcomb : (log2 (log2 n)) ^ (δ / 2) * (log2 (log2 n)) ^ (δ / 2) =
          (log2 (log2 n)) ^ δ := by
        rw [← Real.rpow_add hy_pos]; congr 1; ring
      rw [lg3_def, log2_def (log2 (log2 n)), div_le_iff₀ log_two_pos, mul_comm]
      have hdiv : Real.log (log2 (log2 n)) ≤
          Real.log 2 * (((δ / 2)⁻¹ / Real.log 2) * (log2 (log2 n)) ^ (δ / 2)) := by
        have hcancel : Real.log 2 * ((δ / 2)⁻¹ / Real.log 2) = (δ / 2)⁻¹ :=
          mul_div_cancel₀ _ log_two_pos.ne'
        calc Real.log (log2 (log2 n)) ≤ (δ / 2)⁻¹ * (log2 (log2 n)) ^ (δ / 2) := hlog_le2
          _ = (Real.log 2 * ((δ / 2)⁻¹ / Real.log 2)) * (log2 (log2 n)) ^ (δ / 2) := by
              rw [hcancel]
          _ = Real.log 2 * (((δ / 2)⁻¹ / Real.log 2) * (log2 (log2 n)) ^ (δ / 2)) := by ring
      calc Real.log (log2 (log2 n))
          ≤ Real.log 2 * (((δ / 2)⁻¹ / Real.log 2) * (log2 (log2 n)) ^ (δ / 2)) := hdiv
        _ ≤ Real.log 2 * ((log2 (log2 n)) ^ (δ / 2) * (log2 (log2 n)) ^ (δ / 2)) :=
            mul_le_mul_of_nonneg_left hmul_le log_two_pos.le
        _ = Real.log 2 * (log2 (log2 n)) ^ δ := by rw [hcomb]
    have h16 : 16 ≤ n := by omega
    simp only [b, h16, ite_true]
    have hsqrt_eq : Real.sqrt (log2 (log2 n) / lg3 n) =
        (log2 (log2 n)) ^ ((1 : ℝ) / 2) / Real.sqrt (lg3 n) := by
      rw [Real.sqrt_div (by linarith), Real.sqrt_eq_rpow]
    have hsqrt_lg3_le : Real.sqrt (lg3 n) ≤ (log2 (log2 n)) ^ (δ / 2) := by
      rw [Real.sqrt_eq_rpow]
      calc (lg3 n) ^ ((1 : ℝ) / 2)
          ≤ ((log2 (log2 n)) ^ δ) ^ ((1 : ℝ) / 2) :=
            Real.rpow_le_rpow hlg3_pos.le hlg3_le (by norm_num)
        _ = (log2 (log2 n)) ^ (δ / 2) := by
            rw [← Real.rpow_mul (by linarith)]; ring_nf
    rw [hsqrt_eq, ← mul_div_assoc, ← Real.rpow_add (by linarith)]
    have hexp1 : -1 / p' + (1 : ℝ) / 2 = δ := by dsimp [δ]; field_simp [hp'2.ne']; ring
    rw [hexp1, le_div_iff₀ (Real.sqrt_pos.mpr hlg3_pos)]
    calc (log2 (log2 n)) ^ (δ / 2) * Real.sqrt (lg3 n)
        ≤ (log2 (log2 n)) ^ (δ / 2) * (log2 (log2 n)) ^ (δ / 2) :=
          mul_le_mul_of_nonneg_left hsqrt_lg3_le (Real.rpow_nonneg (by linarith) _)
      _ = (log2 (log2 n)) ^ (δ / 2 + δ / 2) := by rw [← Real.rpow_add (by linarith)]
      _ = (log2 (log2 n)) ^ δ := by ring_nf
  have hmain := (thm_main fam hT).2.2.2 hb_pos hb_scale
  let E : ℕ → Set X := fun n ↦
    {x | Real.sqrt n * b n <
      |birkhoffSum (specialFunRaw fam T) T n x - ∑ j ∈ Finset.Icc 1 n, indepZ fam T j x|}
  have hreal_sum : Summable (fun n : ℕ ↦ (μ (E n)).toReal) := by
    have hdom_sum : Summable (fun n : ℕ ↦ 1 / ((n : ℝ) ^ 2)) :=
      Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)
    have hev_le : ∀ᶠ n : ℕ in atTop, (μ (E n)).toReal ≤ 1 / ((n : ℝ) ^ 2) := by
      have hlt1 := hmain.eventually (eventually_lt_nhds zero_lt_one)
      filter_upwards [hlt1, eventually_ge_atTop 1] with n hn_lt hn1
      have hn_pos : (0 : ℝ) < (n : ℝ) ^ 2 := by
        have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
        positivity
      rw [le_div_iff₀ hn_pos, mul_comm]
      linarith
    rw [eventually_atTop] at hev_le
    rcases hev_le with ⟨N₀, hN₀⟩
    rw [← summable_nat_add_iff N₀]
    exact Summable.of_nonneg_of_le (fun _ ↦ ENNReal.toReal_nonneg)
      (fun n ↦ hN₀ (n + N₀) (by omega)) ((summable_nat_add_iff N₀).mpr hdom_sum)
  have htsum_ne_top : (∑' n : ℕ, μ (E n)) ≠ ∞ := by
    have hfin : ∀ n : ℕ, μ (E n) ≠ ∞ := fun n ↦ measure_ne_top μ _
    have h1 : ∀ n : ℕ, ENNReal.ofReal ((μ (E n)).toReal) = μ (E n) :=
      fun n ↦ ENNReal.ofReal_toReal (hfin n)
    have htsum_eq : (∑' n : ℕ, μ (E n)) =
        ∑' n : ℕ, ENNReal.ofReal ((μ (E n)).toReal) := tsum_congr fun n ↦ (h1 n).symm
    rw [htsum_eq, ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ ENNReal.toReal_nonneg) hreal_sum]
    exact ENNReal.ofReal_ne_top
  have hbc := measure_limsup_atTop_eq_zero htsum_ne_top
  have hae : ∀ᵐ x ∂μ, x ∉ limsup E atTop := by
    rw [ae_iff]
    simpa using hbc
  filter_upwards [hae] with x hx
  have hnot_freq : ∃ N : ℕ, ∀ n ≥ N, x ∉ E n := by
    by_contra hall
    push Not at hall
    apply hx
    rw [Filter.limsup_eq_iInf_iSup_of_nat, Set.iInf_eq_iInter, Set.mem_iInter]
    intro N
    rcases hall N with ⟨n, hn, hxn⟩
    rw [Set.iSup_eq_iUnion, Set.mem_iUnion]
    refine ⟨n, ?_⟩
    rw [Set.iSup_eq_iUnion, Set.mem_iUnion]
    exact ⟨hn, hxn⟩
  rcases hnot_freq with ⟨N, hN⟩
  have hdom0 : Tendsto (fun n : ℕ ↦ (log2 (log2 n)) ^ (1 / p - 1 / p')) atTop (nhds 0) := by
    have hexp_neg : 0 < -(1 / p - 1 / p') := by
      have : 1 / p < 1 / p' := one_div_lt_one_div_of_lt (by positivity) hp'p
      linarith
    have h1 := (tendsto_rpow_neg_atTop hexp_neg).comp hloglog_lim
    refine h1.congr fun n ↦ ?_
    dsimp [Function.comp]
    rw [neg_neg]
  have hnonneg_den : ∀ n : ℕ, 0 ≤ (log2 (log2 n)) ^ (-1 / p) := by
    intro n
    refine Real.rpow_nonneg ?_ _
    by_cases hn2 : 2 ≤ n
    · have hn_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
      have hlogn : 1 ≤ log2 n := by rw [← log2_two]; exact log2_le_log2 (by norm_num) hn_real
      rw [log2_def]
      exact div_nonneg (Real.log_nonneg hlogn) log_two_pos.le
    · interval_cases n <;> simp [log2_def]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom0
    (Eventually.of_forall fun k ↦
      div_nonneg (abs_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (hnonneg_den k))) ?_
  filter_upwards [eventually_ge_atTop (max N 16)] with n hn
  have hnN : N ≤ n := (le_max_left _ _).trans hn
  have hn16 : 16 ≤ n := (le_max_right _ _).trans hn
  have hn_real : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn16
  have hlogn : 4 ≤ log2 n := by rw [← log2_sixteen]; exact log2_le_log2 (by norm_num) hn_real
  have hloglogn : 2 ≤ log2 (log2 n) := by rw [← log2_four]; exact log2_le_log2 (by norm_num) hlogn
  have hnotE : x ∉ E n := hN n hnN
  simp only [E, mem_ofPred_eq, not_lt, b, hn16, ite_true] at hnotE
  have hden_pos : 0 < Real.sqrt n * (log2 (log2 n)) ^ (-1 / p) := by
    have : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by linarith)
    have : 0 < (log2 (log2 n)) ^ (-1 / p) := Real.rpow_pos_of_pos (by linarith) _
    positivity
  rw [div_le_iff₀ hden_pos]
  calc |birkhoffSum (specialFunRaw fam T) T n x - ∑ j ∈ Finset.Icc 1 n, indepZ fam T j x|
      ≤ Real.sqrt n * (log2 (log2 n)) ^ (-1 / p') := hnotE
    _ = (log2 (log2 n)) ^ (1 / p - 1 / p') *
          (Real.sqrt n * (log2 (log2 n)) ^ (-1 / p)) := by
        have hrp : (log2 (log2 n)) ^ (1 / p - 1 / p') * (log2 (log2 n)) ^ (-1 / p) =
            (log2 (log2 n)) ^ (-1 / p') := by
          rw [← Real.rpow_add (by linarith)]
          congr 1; ring
        calc Real.sqrt n * (log2 (log2 n)) ^ (-1 / p')
            = Real.sqrt n *
                ((log2 (log2 n)) ^ (1 / p - 1 / p') * (log2 (log2 n)) ^ (-1 / p)) := by rw [hrp]
          _ = (log2 (log2 n)) ^ (1 / p - 1 / p') *
                (Real.sqrt n * (log2 (log2 n)) ^ (-1 / p)) := by ring

end Corollary26

/-! ### 2. Berkes–Philipp Gluing (Lemma 3.1) and Gouëzel Sequence Coupling (Lemma 3.2) -/

section CouplingTools

/-- **Berkes–Philipp Gluing Lemma** (**Lemma 3.1**, `\label{lem: Berkes Philipp}`,
`[MR515811, Lemma A.1]`): given probability distributions `F` on `E₁ × E₂` and `G` on `E₂ × E₃`
on nonempty standard Borel spaces (in particular, separable Banach spaces) whose `E₂`-marginals
agree (`F.map Prod.snd = G.map Prod.fst`), there exists a probability measure `P` on
`E₁ × E₂ × E₃` whose `(E₁, E₂)`-marginal is `F` and whose `(E₂, E₃)`-marginal is `G`. -/
theorem berkes_philipp_gluing {E₁ E₂ E₃ : Type*}
    [MeasurableSpace E₁] [StandardBorelSpace E₁] [Nonempty E₁]
    [MeasurableSpace E₂]
    [MeasurableSpace E₃] [StandardBorelSpace E₃] [Nonempty E₃]
    (F : Measure (E₁ × E₂)) [IsProbabilityMeasure F]
    (G : Measure (E₂ × E₃)) [IsProbabilityMeasure G]
    (hmarg : F.map Prod.snd = G.map Prod.fst) :
    ∃ (P : Measure (E₁ × E₂ × E₃)),
      IsProbabilityMeasure P ∧
      P.map (fun x ↦ (x.1, x.2.1)) = F ∧
      P.map (fun x ↦ (x.2.1, x.2.2)) = G := by
  let μ₂ : Measure E₂ := F.map Prod.snd
  have hμ₂ : IsProbabilityMeasure μ₂ :=
    ⟨by rw [Measure.map_apply measurable_snd MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  let κ₁ : Kernel E₂ E₁ := condDistrib Prod.fst Prod.snd F
  let κ₃ : Kernel E₂ E₃ := condDistrib Prod.snd Prod.fst G
  let Q : Measure (E₂ × E₁ × E₃) := μ₂ ⊗ₘ (κ₁ ×ₖ κ₃)
  have hQ_prob : IsProbabilityMeasure Q := by
    refine ⟨?_⟩
    rw [Measure.compProd_apply_univ, measure_univ]
  let φ : E₂ × E₁ × E₃ → E₁ × E₂ × E₃ := fun p ↦ (p.2.1, p.1, p.2.2)
  have hφ_meas : Measurable φ :=
    (measurable_fst.comp measurable_snd).prodMk
      (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  let P : Measure (E₁ × E₂ × E₃) := Q.map φ
  have hP_prob : IsProbabilityMeasure P :=
    ⟨by rw [Measure.map_apply hφ_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  refine ⟨P, hP_prob, ?_, ?_⟩
  · refine Measure.ext fun s hs ↦ ?_
    have h1 : Measurable (fun x : E₁ × E₂ × E₃ ↦ (x.1, x.2.1)) :=
      measurable_fst.prodMk (measurable_fst.comp measurable_snd)
    dsimp [P]
    rw [Measure.map_apply h1 hs, Measure.map_apply hφ_meas (h1 hs)]
    have hpre : φ ⁻¹' ((fun x : E₁ × E₂ × E₃ ↦ (x.1, x.2.1)) ⁻¹' s) =
        {p : E₂ × E₁ × E₃ | (p.2.1, p.1) ∈ s} := rfl
    have hset_q1 : MeasurableSet {p : E₂ × E₁ × E₃ | (p.2.1, p.1) ∈ s} := hφ_meas (h1 hs)
    dsimp [Q]
    rw [hpre, Measure.compProd_apply hset_q1]
    have hinner : ∀ y : E₂,
        (κ₁ ×ₖ κ₃) y (Prod.mk y ⁻¹' {p : E₂ × E₁ × E₃ | (p.2.1, p.1) ∈ s}) =
          κ₁ y {x₁ : E₁ | (x₁, y) ∈ s} := by
      intro y
      have hset : Prod.mk y ⁻¹' {p : E₂ × E₁ × E₃ | (p.2.1, p.1) ∈ s} =
          {x₁ : E₁ | (x₁, y) ∈ s} ×ˢ (Set.univ : Set E₃) := by
        ext q; simp
      have hs_y : MeasurableSet {x₁ : E₁ | (x₁, y) ∈ s} :=
        hs.preimage (measurable_id.prodMk measurable_const)
      rw [hset, Kernel.prod_apply, Measure.prod_prod, measure_univ, mul_one]
    simp_rw [hinner]
    have hcomp1 : μ₂ ⊗ₘ κ₁ = F.map (fun p : E₁ × E₂ ↦ (p.2, p.1)) :=
      compProd_map_condDistrib measurable_snd.aemeasurable measurable_fst.aemeasurable
    have hset1 : MeasurableSet {p : E₂ × E₁ | (p.2, p.1) ∈ s} :=
      hs.preimage (measurable_snd.prodMk measurable_fst)
    calc ∫⁻ y, κ₁ y {x₁ : E₁ | (x₁, y) ∈ s} ∂μ₂
        = (μ₂ ⊗ₘ κ₁) {p : E₂ × E₁ | (p.2, p.1) ∈ s} := (Measure.compProd_apply hset1).symm
      _ = (F.map (fun p : E₁ × E₂ ↦ (p.2, p.1))) {p : E₂ × E₁ | (p.2, p.1) ∈ s} := by
          rw [hcomp1]
      _ = F s := by
          rw [Measure.map_apply (measurable_snd.prodMk measurable_fst) hset1]
          rfl
  · refine Measure.ext fun s hs ↦ ?_
    have h2 : Measurable (fun x : E₁ × E₂ × E₃ ↦ (x.2.1, x.2.2)) :=
      (measurable_fst.comp measurable_snd).prodMk (measurable_snd.comp measurable_snd)
    dsimp [P]
    rw [Measure.map_apply h2 hs, Measure.map_apply hφ_meas (h2 hs)]
    have hpre : φ ⁻¹' ((fun x : E₁ × E₂ × E₃ ↦ (x.2.1, x.2.2)) ⁻¹' s) =
        {p : E₂ × E₁ × E₃ | (p.1, p.2.2) ∈ s} := rfl
    have hset_q2 : MeasurableSet {p : E₂ × E₁ × E₃ | (p.1, p.2.2) ∈ s} := hφ_meas (h2 hs)
    dsimp [Q]
    rw [hpre, Measure.compProd_apply hset_q2]
    have hinner : ∀ y : E₂,
        (κ₁ ×ₖ κ₃) y (Prod.mk y ⁻¹' {p : E₂ × E₁ × E₃ | (p.1, p.2.2) ∈ s}) =
          κ₃ y {x₃ : E₃ | (y, x₃) ∈ s} := by
      intro y
      have hset : Prod.mk y ⁻¹' {p : E₂ × E₁ × E₃ | (p.1, p.2.2) ∈ s} =
          (Set.univ : Set E₁) ×ˢ {x₃ : E₃ | (y, x₃) ∈ s} := by
        ext q; simp
      rw [hset, Kernel.prod_apply, Measure.prod_prod, measure_univ, one_mul]
    simp_rw [hinner]
    have hcomp3 : (G.map Prod.fst) ⊗ₘ κ₃ = G.map (fun p : E₂ × E₃ ↦ (p.1, p.2)) :=
      compProd_map_condDistrib measurable_fst.aemeasurable measurable_snd.aemeasurable
    calc ∫⁻ y, κ₃ y {x₃ : E₃ | (y, x₃) ∈ s} ∂μ₂
        = ∫⁻ y, κ₃ y {x₃ : E₃ | (y, x₃) ∈ s} ∂(G.map Prod.fst) := by dsimp [μ₂]; rw [hmarg]
      _ = ((G.map Prod.fst) ⊗ₘ κ₃) s := (Measure.compProd_apply hs).symm
      _ = (G.map id) s := by rw [hcomp3]; rfl
      _ = G s := by rw [Measure.map_id]

/-- **Gouëzel Sequence Coupling Lemma** (**Lemma 3.2**, `\label{lem: Gouezel}`,
`[MR2663640, Lemma 3.2]`): if two sequences of Polish-space-valued random variables admit
couplings at every finite horizon `N` satisfying `P_N(dist(Z_n, Z'_n) > u_n) ≤ v_n` for all
`1 ≤ n ≤ N`, then by Prokhorov compactness (`TauCeti.isCompact_setOfPred_isCoupling`) on the
countable product space and Portmanteau's theorem (`le_liminf_measure_open_of_tendsto`) there
exists a joint coupling `P` of the entire infinite sequences satisfying
`P(dist(Z_n, Z'_n) > u_n) ≤ v_n` for all `n ≥ 1`. -/
theorem gouezel_sequence_coupling {E : ℕ → Type*}
    [∀ k, PseudoMetricSpace (E k)] [∀ k, PolishSpace (E k)]
    [∀ k, MeasurableSpace (E k)] [∀ k, BorelSpace (E k)]
    (μ₁ : ProbabilityMeasure (∀ k : ℕ, E k))
    (μ₂ : ProbabilityMeasure (∀ k : ℕ, E k))
    (u v : ℕ → ℝ)
    (hfin : ∀ N : ℕ, ∃ π : ProbabilityMeasure ((∀ k : ℕ, E k) × (∀ k : ℕ, E k)),
      TauCeti.IsCoupling π.toMeasure μ₁.toMeasure μ₂.toMeasure ∧
      ∀ n : ℕ, 1 ≤ n → n ≤ N →
        π.toMeasure {p | u n < dist (p.1 n) (p.2 n)} ≤ ENNReal.ofReal (v n)) :
    ∃ π : ProbabilityMeasure ((∀ k : ℕ, E k) × (∀ k : ℕ, E k)),
      TauCeti.IsCoupling π.toMeasure μ₁.toMeasure μ₂.toMeasure ∧
      ∀ n : ℕ, 1 ≤ n →
        π.toMeasure {p | u n < dist (p.1 n) (p.2 n)} ≤ ENNReal.ofReal (v n) := by
  choose πs hπs_coup hπs_tail using hfin
  let K : Set (ProbabilityMeasure ((∀ k : ℕ, E k) × (∀ k : ℕ, E k))) :=
    {π | TauCeti.IsCoupling π.toMeasure μ₁.toMeasure μ₂.toMeasure}
  have hK_comp : IsCompact K :=
    TauCeti.isCompact_setOfPred_isCoupling
      isTightMeasureSet_singleton isTightMeasureSet_singleton
  obtain ⟨π, hπ_mem, φ, hφ_mono, hφ_lim⟩ := hK_comp.tendsto_subseq hπs_coup
  refine ⟨π, hπ_mem, fun n hn1 ↦ ?_⟩
  let U : Set ((∀ k : ℕ, E k) × (∀ k : ℕ, E k)) := {p | u n < dist (p.1 n) (p.2 n)}
  have hc1 : Continuous (fun p : (∀ k : ℕ, E k) × (∀ k : ℕ, E k) ↦ p.1 n) :=
    (continuous_apply n).comp continuous_fst
  have hc2 : Continuous (fun p : (∀ k : ℕ, E k) × (∀ k : ℕ, E k) ↦ p.2 n) :=
    (continuous_apply n).comp continuous_snd
  have hU_open : IsOpen U :=
    isOpen_lt continuous_const (hc1.dist hc2)
  have hport : π.toMeasure U ≤ atTop.liminf (fun m ↦ (πs (φ m)).toMeasure U) :=
    ProbabilityMeasure.le_liminf_measure_open_of_tendsto hφ_lim hU_open
  have hev_le : ∀ᶠ m : ℕ in atTop, (πs (φ m)).toMeasure U ≤ ENNReal.ofReal (v n) := by
    filter_upwards [hφ_mono.tendsto_atTop.eventually (eventually_ge_atTop n)] with m hm
    exact hπs_tail (φ m) n hn1 hm
  have hliminf_le : atTop.liminf (fun m ↦ (πs (φ m)).toMeasure U) ≤ ENNReal.ofReal (v n) :=
    Filter.liminf_le_of_le (by isBoundedDefault) fun b hb ↦ by
      obtain ⟨m, hm1, hm2⟩ := (hev_le.and hb).exists
      exact hm2.trans hm1
  exact hport.trans hliminf_le

end CouplingTools

end Papers.arxiv_2610_22073
