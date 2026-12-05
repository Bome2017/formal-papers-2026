module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Claude Gravel, "Algorithms, Complexity, and
   Entropy of the Bernard-Letac Fair-Sampling Construction", arXiv:2608.20234 (v2),
   https://arxiv.org/abs/2608.20234. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_20234.Defs
public import Papers.arxiv_2608_20234.FairnessStopping
public import Papers.arxiv_2608_20234.StoppingTimeProduct
public import Papers.arxiv_2608_20234.RenyiAndMonotonicity
public import Papers.arxiv_2608_20234.ShannonLimit
public import Papers.arxiv_2608_20234.LowerBound

import PaperLib.InformationTheory.Entropy.Shannon
import PaperLib.InformationTheory.Renyi.Entropy
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Efficiency Analysis and Asymptotic Regimes (`cor:efficiency`, `prop:unified`)

Formalization of Corollary `cor:efficiency` (L853–863) and Proposition `prop:unified` (L867–885)
from Section 3 of `arXiv:2608.20234v2` (*Algorithms, Complexity, and Entropy of the Bernard--Letac
Fair-Sampling Construction* by Claude Gravel).

## Main declarations

- `efficiency`, `efficiency_def`: algorithmic efficiency
  `η(p) = log p / (productET π p * (shannonEntropy π).toReal)`.
- `continuousOn_productET`: continuity of `productET π` on `(1, ∞)`.
- `cor_efficiency`: positivity and continuity of `η(p)` on `(1, ∞)`, strict `< 1` at primes,
  vanishing limits `η(p) → 0` as `p → 1⁺` and `p → ∞`, existence of an interior maximizer
  `p⋆ ∈ (1, ∞)`, and strict comparison against the first-order Rényi approximation.
- `tendsto_productET_sub_div_simple_atTop`: asymptotic `E(T) - p ~ p * exp ((1 - p) * H_p(π))`
  as `p → ∞`.
- `shannonEntropy_lt_of_apply_gt`, `expectedHittingTime_uniform_lt`, `prop_unified`:
  unified six-regime asymptotic summary (`p → 1⁺`, moderate `p`, moderate first-order
  approximation, `p → ∞`, near-degenerate `π`, and uniform `π`).

## Source correspondence (`manuscript_arxiv_v2.tex`)

- Section 3 (`\label{cor:efficiency}`, L853–863): `efficiency`, `cor_efficiency`.
- Section 3 (`\label{prop:unified}`, L867–885): `prop_unified`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators ENNReal Topology
open MeasureTheory Filter Topology

namespace Papers.arxiv_2608_20234

/-! ### Efficiency `η(p)` and continuity of `productET π` -/

section EfficiencySection

variable {I : Type*}

/-- Algorithmic efficiency `η(p) = log p / (E(T) * H(π))` for the continuous-parameter
Bernard--Letac expected hitting time `productET π p`. -/
noncomputable def efficiency (π : PMF I) (p : ℝ) : ℝ :=
  Real.log p / (productET π p * (shannonEntropy π).toReal)

/-- Definitional unfolding of `efficiency`. -/
lemma efficiency_def (π : PMF I) (p : ℝ) :
    efficiency π p = Real.log p / (productET π p * (shannonEntropy π).toReal) := by rfl

private lemma shannonEntropy_toReal_pos {π : PMF I} (hπ : IsNonDegenerate π)
    (hH : shannonEntropy π ≠ ⊤) : 0 < (shannonEntropy π).toReal := by
  refine ENNReal.toReal_pos (fun h0 ↦ ?_) hH
  rw [shannonEntropy_def, ← InformationTheory.pmfRenyiEntropy_one] at h0
  obtain ⟨a, ha⟩ := (InformationTheory.pmfRenyiEntropy_eq_zero_iff 1 π).mp h0
  have h1 := (isNonDegenerate_def π).mp hπ a
  simp [ha] at h1

private lemma renyiOrderSum_antitoneOn (π : PMF I) (n : ℕ) :
    AntitoneOn (fun p : ℝ ↦ renyiOrderSum π p n) (Set.Ici 1) := by
  intro a ha b _ hab
  have ha1 : 1 ≤ a := Set.mem_Ici.mp ha
  have hpow : a ^ n ≤ b ^ n := pow_le_pow_left₀ (zero_le_one.trans ha1) hab n
  have hs1 := summable_rpow_toReal π (q := b ^ n) (one_le_pow₀ (ha1.trans hab))
  have hs2 := summable_rpow_toReal π (q := a ^ n) (one_le_pow₀ ha1)
  dsimp only
  rw [renyiOrderSum_def, powerSum_def, renyiOrderSum_def, powerSum_def]
  refine hs1.tsum_le_tsum (fun i ↦ ?_) hs2
  by_cases hi : (π i).toReal = 0
  · simp [hi, Real.zero_rpow (zero_lt_one.trans_le (one_le_pow₀ ha1)).ne',
      Real.zero_rpow (zero_lt_one.trans_le (one_le_pow₀ (ha1.trans hab))).ne']
  · have hpos : 0 < (π i).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hi)
    have hle1 : (π i).toReal ≤ 1 := by
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top (π.coe_le_one i)
    exact Real.rpow_le_rpow_of_exponent_ge hpos hle1 hpow

private lemma renyiOrderSum_continuousOn (π : PMF I) (n : ℕ) :
    ContinuousOn (fun p : ℝ ↦ renyiOrderSum π p n) (Set.Ici 1) := by
  have hrew : (fun p : ℝ ↦ renyiOrderSum π p n) =
      fun p : ℝ ↦ ∑' i : I, (π i).toReal ^ (p ^ n) := by
    ext p; rw [renyiOrderSum_def, powerSum_def]
  rw [hrew]
  refine continuousOn_tsum (u := fun i : I ↦ (π i).toReal) (fun i ↦ ?_)
    (ENNReal.summable_toReal π.tsum_coe_ne_top) fun i p hp ↦ ?_
  · by_cases hi : (π i).toReal = 0
    · refine (continuousOn_const (c := (0 : ℝ))).congr fun p hp ↦ ?_
      have hp_pos : p ^ n ≠ 0 := (zero_lt_one.trans_le (one_le_pow₀ (Set.mem_Ici.mp hp))).ne'
      simp [hi, Real.zero_rpow hp_pos]
    · exact ((Continuous.rpow continuous_const (continuous_id.pow n))
        fun _ ↦ Or.inl hi).continuousOn
  · rw [Real.norm_of_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _)]
    by_cases hi : (π i).toReal = 0
    · have hp_pos : p ^ n ≠ 0 := (zero_lt_one.trans_le (one_le_pow₀ (Set.mem_Ici.mp hp))).ne'
      simp [hi, Real.zero_rpow hp_pos]
    · have hpos : 0 < (π i).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hi)
      have hle1 : (π i).toReal ≤ 1 := by
        simpa using ENNReal.toReal_mono ENNReal.one_ne_top (π.coe_le_one i)
      simpa using Real.rpow_le_rpow_of_exponent_ge hpos hle1 (one_le_pow₀ (Set.mem_Ici.mp hp))

private lemma factor_ge_one_loc {u p : ℝ} (hp : 1 < p) (hu0 : 0 ≤ u) (hu1 : u < 1) :
    1 ≤ (1 - u ^ p) / (1 - u) := by
  rw [le_div_iff₀ (sub_pos.mpr hu1), one_mul]
  have hu_le : u ^ p ≤ u := by
    by_cases h0 : u = 0
    · simp [h0, Real.zero_rpow (zero_lt_one.trans hp).ne']
    · simpa using Real.rpow_le_rpow_of_exponent_ge
        (lt_of_le_of_ne hu0 (Ne.symm h0)) hu1.le hp.le
  linarith

private lemma factor_pos_loc {u p : ℝ} (hp : 1 < p) (hu0 : 0 ≤ u) (hu1 : u < 1) :
    0 < (1 - u ^ p) / (1 - u) :=
  zero_lt_one.trans_le (factor_ge_one_loc hp hu0 hu1)

/-- Continuity of `productET π` as a function of the continuous parameter `p ∈ (1, ∞)`. -/
theorem continuousOn_productET {π : PMF I} (hπ : IsNonDegenerate π) :
    ContinuousOn (productET π) (Set.Ioi 1) := by
  refine continuousOn_iff_continuous_domRestrict.mpr
    (continuous_iff_continuousAt.mpr fun ⟨p₀, hp₀⟩ ↦ ?_)
  have hp₀1 : 1 < p₀ := Set.mem_Ioi.mp hp₀
  set a : ℝ := (1 + p₀) / 2
  have ha1 : 1 < a := by dsimp [a]; linarith
  have hap₀ : a < p₀ := by dsimp [a]; linarith
  have hU_le1 : ∀ {p : ℝ} {n : ℕ}, 1 < p → renyiOrderSum π p (n + 1) ≤ renyiOrderSum π p 1 :=
    fun {p} {n} hp ↦ (renyiOrderSum_le_pow_pow π hp.le n).trans (by
      simpa using Real.rpow_le_rpow_of_exponent_ge (renyiOrderSum_pos π hp.le 1)
        (renyiOrderSum_lt_one hπ hp le_rfl).le (one_le_pow₀ hp.le))
  let term : ℕ → ℝ → ℝ := fun n p ↦
    Real.log ((1 - (renyiOrderSum π p (n + 1)) ^ p) / (1 - renyiOrderSum π p (n + 1)))
  let u : ℕ → ℝ := fun n ↦ renyiOrderSum π a (n + 1) / (1 - renyiOrderSum π a 1)
  have hsum_cont : ContinuousOn (fun p : ℝ ↦ ∑' n : ℕ, term n p) (Set.Ici a) := by
    refine continuousOn_tsum (u := u) (fun n ↦ ?_)
      ((summable_renyiOrderSum_succ hπ ha1).div_const _) fun n p hp ↦ ?_
    · have hU : ContinuousOn (fun p : ℝ ↦ renyiOrderSum π p (n + 1)) (Set.Ici a) :=
        (renyiOrderSum_continuousOn π (n + 1)).mono fun _ h ↦ ha1.le.trans h
      have hnum : ContinuousOn (fun p : ℝ ↦ 1 - (renyiOrderSum π p (n + 1)) ^ p) (Set.Ici a) :=
        continuousOn_const.sub (hU.rpow continuousOn_id fun p hp ↦
          Or.inl (renyiOrderSum_pos π (ha1.le.trans hp) (n + 1)).ne')
      have hden : ContinuousOn (fun p : ℝ ↦ 1 - renyiOrderSum π p (n + 1)) (Set.Ici a) :=
        continuousOn_const.sub hU
      refine (hnum.div hden fun p hp ↦ sub_ne_zero.mpr
        (renyiOrderSum_lt_one hπ (ha1.trans_le hp) (Nat.le_add_left 1 n)).ne').log
        fun p hp ↦ ?_
      exact (factor_pos_loc (ha1.trans_le hp)
        (renyiOrderSum_pos π (ha1.le.trans hp) (n + 1)).le
        (renyiOrderSum_lt_one hπ (ha1.trans_le hp) (Nat.le_add_left 1 n))).ne'
    · have hp1 : 1 < p := ha1.trans_le (Set.mem_Ici.mp hp)
      have hv_pos := renyiOrderSum_pos π hp1.le (n + 1)
      have hv_lt := renyiOrderSum_lt_one hπ hp1 (Nat.le_add_left 1 n)
      have hfac_ge := factor_ge_one_loc hp1 hv_pos.le hv_lt
      rw [Real.norm_of_nonneg (Real.log_nonneg hfac_ge)]
      have hlog := Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hfac_ge)
      have hdiff : (1 - (renyiOrderSum π p (n + 1)) ^ p) / (1 - renyiOrderSum π p (n + 1)) - 1 =
          (renyiOrderSum π p (n + 1) - (renyiOrderSum π p (n + 1)) ^ p) /
            (1 - renyiOrderSum π p (n + 1)) := by
        have : 1 - renyiOrderSum π p (n + 1) ≠ 0 := sub_ne_zero.mpr hv_lt.ne'
        field_simp; ring
      have hU_ant : renyiOrderSum π p (n + 1) ≤ renyiOrderSum π a (n + 1) :=
        renyiOrderSum_antitoneOn π (n + 1) ha1.le (ha1.le.trans hp) hp
      have hden_ge : 1 - renyiOrderSum π a 1 ≤ 1 - renyiOrderSum π p (n + 1) := by
        have h1 : renyiOrderSum π p 1 ≤ renyiOrderSum π a 1 :=
          renyiOrderSum_antitoneOn π 1 ha1.le (ha1.le.trans hp) hp
        linarith [hU_le1 (n := n) hp1]
      have hpow_nn : 0 ≤ (renyiOrderSum π p (n + 1)) ^ p := Real.rpow_nonneg hv_pos.le p
      refine hlog.trans (hdiff ▸ div_le_div₀ (by linarith) (by linarith)
        (sub_pos.mpr (renyiOrderSum_lt_one hπ ha1 le_rfl)) hden_ge)
  have hprod_cont : ContinuousOn (fun p : ℝ ↦ Real.exp (Real.log p + ∑' n : ℕ, term n p))
      (Set.Ici a) :=
    ((Real.continuousOn_log.mono fun _ hp ↦ (zero_lt_one.trans (ha1.trans_le hp)).ne').add
      hsum_cont).rexp
  have hcongr : Set.EqOn (fun p : ℝ ↦ Real.exp (Real.log p + ∑' n : ℕ, term n p))
      (productET π) (Set.Ici a) := fun p hp ↦ by
    have hp1 : 1 < p := ha1.trans_le hp
    dsimp only [term]
    rw [← log_productET_eq hπ hp1,
      Real.exp_log ((zero_lt_one.trans hp1).trans (lt_productET hπ hp1))]
  have hcont_at : ContinuousAt (productET π) p₀ :=
    (hprod_cont.congr hcongr.symm).continuousAt (Ici_mem_nhds hap₀)
  exact hcont_at.comp continuous_subtype_val.continuousAt

/-- **Efficiency Corollary (`\label{cor:efficiency}`, L853–863):**
for non-degenerate `π : PMF I` with finite Shannon entropy `shannonEntropy π ≠ ⊤`,
1. `efficiency π` is continuous and strictly positive on `(1, ∞)`;
2. `efficiency π p → 0` as `p → 1⁺` and `efficiency π p → 0` as `p → ∞`;
3. `efficiency π` attains a global maximum on `(1, ∞)` at an interior point `p⋆ ∈ (1, ∞)`;
4. at every prime `p`, `efficiency π p < 1`;
5. for every `p > 1`, the first-order Rényi approximation strictly underestimates
   `efficiency π p`. -/
theorem cor_efficiency {π : PMF I} (hπ : IsNonDegenerate π) (hH : shannonEntropy π ≠ ⊤) :
    ContinuousOn (efficiency π) (Set.Ioi 1) ∧
    (∀ p ∈ Set.Ioi (1 : ℝ), 0 < efficiency π p) ∧
    Tendsto (efficiency π) (𝓝[>] 1) (𝓝 0) ∧
    Tendsto (efficiency π) atTop (𝓝 0) ∧
    (∃ pStar ∈ Set.Ioi (1 : ℝ), ∀ p ∈ Set.Ioi (1 : ℝ), efficiency π p ≤ efficiency π pStar) ∧
    (∀ {p : ℕ} [Fact p.Prime] [Countable I] [MeasurableSpace I] [DiscreteMeasurableSpace I],
      efficiency π (p : ℝ) =
        Real.log p / (expectedHittingTime p π * (shannonEntropy π).toReal) ∧
      efficiency π (p : ℝ) < 1) ∧
    (∀ p ∈ Set.Ioi (1 : ℝ),
      (1 - Real.exp ((1 - p) * (renyiEntropy (ENNReal.ofReal p) π).toReal)) * Real.log p /
        (p * (shannonEntropy π).toReal) < efficiency π p) := by
  have hH_pos : 0 < (shannonEntropy π).toReal := shannonEntropy_toReal_pos hπ hH
  have hET_pos : ∀ p ∈ Set.Ioi (1 : ℝ), 0 < productET π p := fun p hp ↦
    (zero_lt_one.trans (Set.mem_Ioi.mp hp)).trans (lt_productET hπ (Set.mem_Ioi.mp hp))
  have hcont : ContinuousOn (efficiency π) (Set.Ioi 1) := by
    refine (Real.continuousOn_log.mono fun p hp ↦
      (zero_lt_one.trans (Set.mem_Ioi.mp hp)).ne').div
      ((continuousOn_productET hπ).mul continuousOn_const) fun p hp ↦ ?_
    exact (mul_pos (hET_pos p hp) hH_pos).ne'
  have hpos : ∀ p ∈ Set.Ioi (1 : ℝ), 0 < efficiency π p := fun p hp ↦
    div_pos (Real.log_pos (Set.mem_Ioi.mp hp)) (mul_pos (hET_pos p hp) hH_pos)
  have htend1 : Tendsto (efficiency π) (𝓝[>] 1) (𝓝 0) := by
    have hlog : Tendsto Real.log (𝓝[>] 1) (𝓝 0) := by
      simpa [ContinuousWithinAt, Real.log_one] using
        (Real.continuousAt_log one_ne_zero).continuousWithinAt
    have hden : Tendsto (fun p : ℝ ↦ productET π p * (shannonEntropy π).toReal) (𝓝[>] 1)
        (𝓝 (shannonLimit π * (shannonEntropy π).toReal)) :=
      (tendsto_productET_nhdsGT_one hπ).mul tendsto_const_nhds
    have hden_ne : shannonLimit π * (shannonEntropy π).toReal ≠ 0 :=
      (mul_pos (zero_lt_one.trans (one_lt_shannonLimit hπ)) hH_pos).ne'
    have hdiv := hlog.div hden hden_ne
    rw [zero_div] at hdiv
    exact hdiv.congr fun p ↦ (efficiency_def π p).symm
  have htend_top : Tendsto (efficiency π) atTop (𝓝 0) := by
    have hlog_div : Tendsto (fun p : ℝ ↦ Real.log p / p) atTop (𝓝 0) := by
      simpa [Real.rpow_one] using (isLittleO_log_rpow_atTop zero_lt_one).tendsto_div_nhds_zero
    have hden : Tendsto (fun p : ℝ ↦ (productET π p / p) * (shannonEntropy π).toReal) atTop
        (𝓝 (1 * (shannonEntropy π).toReal)) :=
      (tendsto_productET_div_atTop hπ).mul tendsto_const_nhds
    have hdiv := hlog_div.div hden (by simpa using hH_pos.ne')
    rw [zero_div] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with p hp
    have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
    dsimp only [Pi.div_apply]; rw [efficiency_def]; field_simp
  have hmax : ∃ pStar ∈ Set.Ioi (1 : ℝ), ∀ p ∈ Set.Ioi (1 : ℝ),
      efficiency π p ≤ efficiency π pStar := by
    set M := efficiency π 2
    have hM : 0 < M := hpos 2 (by norm_num)
    obtain ⟨δ, hδ_pos, hδ_spec⟩ := Metric.tendsto_nhdsWithin_nhds.mp htend1 M hM
    set a : ℝ := min 2 (1 + δ / 2)
    have ha1 : 1 < a := lt_min (by norm_num) (by linarith)
    have ha2 : a ≤ 2 := min_le_left _ _
    have ha_lt : ∀ p ∈ Set.Ioo (1 : ℝ) a, efficiency π p < M := fun p hp ↦ by
      have hdist : dist p 1 < δ := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hp.1)]
        linarith [hp.2.trans_le (min_le_right 2 (1 + δ / 2))]
      have h1 := hδ_spec hp.1 hdist
      rw [Real.dist_eq, sub_zero, abs_of_pos (hpos p hp.1)] at h1; exact h1
    obtain ⟨B₀, hB₀⟩ := Filter.eventually_atTop.mp (htend_top.eventually (eventually_lt_nhds hM))
    set b : ℝ := max 2 B₀
    have hab : a ≤ b := ha2.trans (le_max_left 2 B₀)
    have hsub : Set.Icc a b ⊆ Set.Ioi 1 := fun _ hx ↦ ha1.trans_le hx.1
    obtain ⟨pStar, hpStar_mem, hpStar_max⟩ := isCompact_Icc.exists_isMaxOn
      ⟨2, ha2, le_max_left 2 B₀⟩ (hcont.mono hsub)
    have hMpStar : M ≤ efficiency π pStar := hpStar_max ⟨ha2, le_max_left 2 B₀⟩
    refine ⟨pStar, hsub hpStar_mem, fun p hp ↦ ?_⟩
    by_cases hpa : p < a
    · exact ((ha_lt p ⟨Set.mem_Ioi.mp hp, hpa⟩).le).trans hMpStar
    · by_cases hpb : b < p
      · exact ((hB₀ p ((le_max_right 2 B₀).trans hpb.le)).le).trans hMpStar
      · exact hpStar_max ⟨not_lt.mp hpa, not_lt.mp hpb⟩
  refine ⟨hcont, hpos, htend1, htend_top, hmax, ?_, ?_⟩
  · intro p hpFact _ _ _
    have hfair := thm_BL_Hm (I := I) hpFact.out.one_le
    have hET := thm_ET (p := p) hπ
    have hlt := prop_lower_bound_strict_real hpFact.out.two_le hπ hfair
      (hittingTime_Hm_lintegral_ne_top hpFact.out.one_le hπ)
    rw [← expectedHittingTime_def] at hlt
    have heq : efficiency π (p : ℝ) =
        Real.log p / (expectedHittingTime p π * (shannonEntropy π).toReal) := by
      rw [efficiency_def, hET]
    refine ⟨heq, ?_⟩
    have hETp : 0 < expectedHittingTime p π :=
      hET ▸ hET_pos p (Set.mem_Ioi.mpr (by exact_mod_cast hpFact.out.one_lt))
    rw [heq, div_lt_one (mul_pos hETp hH_pos)]
    exact (div_lt_iff₀ hH_pos).mp hlt
  · intro p hp
    have hp1 : 1 < p := Set.mem_Ioi.mp hp
    have hU1_eq := renyiOrderSum_one_eq_exp_renyiEntropy π hp1
    have hlt := productET_lt_simpleApprox hπ hp1
    rw [hU1_eq] at hlt
    have h1U_pos : 0 < 1 - Real.exp ((1 - p) * (renyiEntropy (ENNReal.ofReal p) π).toReal) := by
      rw [← hU1_eq]; exact sub_pos.mpr (renyiOrderSum_lt_one hπ hp1 le_rfl)
    have hmul : productET π p * (shannonEntropy π).toReal <
        (p / (1 - Real.exp ((1 - p) * (renyiEntropy (ENNReal.ofReal p) π).toReal))) *
          (shannonEntropy π).toReal :=
      mul_lt_mul_of_pos_right hlt hH_pos
    have hdiv := div_lt_div_of_pos_left (Real.log_pos hp1) (mul_pos (hET_pos p hp) hH_pos) hmul
    rw [efficiency_def]
    refine hdiv.trans_eq' ?_
    have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
    have hH0 : (shannonEntropy π).toReal ≠ 0 := hH_pos.ne'
    have h1U0 : 1 - Real.exp ((1 - p) * (renyiEntropy (ENNReal.ofReal p) π).toReal) ≠ 0 :=
      h1U_pos.ne'
    field_simp

end EfficiencySection

/-! ### Unified Six-Regime Asymptotic Summary -/

section UnifiedRegimes

variable {I : Type*}

private lemma add_one_le_pow_loc {p : ℝ} (hp : 2 ≤ p) : ∀ n : ℕ, (n + 1 : ℝ) ≤ p ^ n
  | 0 => by simp
  | n + 1 => by
    have ih := add_one_le_pow_loc hp n
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hmul : 2 * ((n : ℝ) + 1) ≤ p * p ^ n := mul_le_mul hp ih (by linarith) (by linarith)
    rw [pow_succ']; push_cast; linarith

private lemma factor_sub_one_le_loc {u p : ℝ} (hp : 2 ≤ p) (hu0 : 0 < u) (hu1 : u < 1) :
    (1 - u ^ p) / (1 - u) - 1 ≤ (p - 1) * u := by
  have hp1 : 1 < p := one_lt_two.trans_le hp
  have hu_diff : (1 - u ^ p) / (1 - u) - 1 = u * (1 - u ^ (p - 1)) / (1 - u) := by
    have h1 : 1 - u ≠ 0 := sub_ne_zero.mpr hu1.ne'
    have hup : u ^ p = u * u ^ (p - 1) := by
      nth_rw 1 [show p = 1 + (p - 1) by ring]; rw [Real.rpow_add hu0, Real.rpow_one]
    rw [hup]; field_simp; ring
  have hmvt : (1 - u ^ (p - 1)) / (1 - u) ≤ p - 1 := by
    let f : ℝ → ℝ := fun t ↦ t ^ (p - 1)
    have hcont : ContinuousOn f (Set.Icc u 1) :=
      ContinuousOn.rpow_const continuousOn_id fun t ht ↦ Or.inl (hu0.trans_le ht.1).ne'
    have hderiv : ∀ t ∈ Set.Ioo u 1, HasDerivAt f ((p - 1) * t ^ ((p - 1) - 1)) t :=
      fun t ht ↦ (Real.hasDerivAt_rpow_const (Or.inl (hu0.trans ht.1).ne'))
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f _ hu1 hcont hderiv
    have hc_le : c ^ ((p - 1) - 1) ≤ 1 :=
      Real.rpow_le_one (hu0.trans hc.1).le hc.2.le (by linarith)
    have hval : (1 - u ^ (p - 1)) / (1 - u) = (f 1 - f u) / (1 - u) := by
      simp [f, Real.one_rpow]
    rw [hval, ← hslope]
    exact mul_le_of_le_one_right (by linarith) hc_le
  rw [hu_diff, mul_div_assoc]
  exact (mul_le_mul_of_nonneg_left hmvt hu0.le).trans_eq (mul_comm _ _)

private lemma tendsto_rpow_mul_iSup_loc {π : PMF I} (hπ : IsNonDegenerate π) (s : ℝ) :
    Tendsto (fun p : ℝ ↦ p ^ s * (⨆ i : I, (π i).toReal) ^ (p - 1)) atTop (𝓝 0) := by
  set q : ℝ := ⨆ i : I, (π i).toReal
  have hq_pos : 0 < q := iSup_toReal_pos π
  have hb : 0 < -Real.log q := neg_pos.mpr (Real.log_neg hq_pos (iSup_toReal_lt_one hπ))
  have hbase := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero s (-Real.log q) hb).const_mul q⁻¹
  rw [mul_zero] at hbase
  refine hbase.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with p _
  have hq_eq : q ^ (p - 1) = q⁻¹ * Real.exp (-(-Real.log q) * p) := by
    rw [Real.rpow_sub hq_pos, Real.rpow_one, Real.rpow_def_of_pos hq_pos, div_eq_mul_inv,
      mul_comm q⁻¹]
    congr 2; ring
  rw [hq_eq]; ring

/-- Exact first-order large-`p` correction asymptotic (`\label{prop:unified}`, Row 4):
as `p → ∞`, `(productET π p - p) / (p * exp ((1 - p) * H_p(π))) → 1`. -/
theorem tendsto_productET_sub_div_simple_atTop {π : PMF I} (hπ : IsNonDegenerate π) :
    Tendsto (fun p : ℝ ↦
      (productET π p - p) / (p * Real.exp ((1 - p) * (renyiEntropy (ENNReal.ofReal p) π).toReal)))
      atTop (𝓝 1) := by
  set q : ℝ := ⨆ i : I, (π i).toReal
  have hq_pos : 0 < q := iSup_toReal_pos π
  have hq_lt1 : q < 1 := iSup_toReal_lt_one hπ
  have hq0 : Tendsto (fun p : ℝ ↦ q ^ (p - 1)) atTop (𝓝 0) := by
    simpa using tendsto_rpow_mul_iSup_loc hπ 0
  have hq1 : Tendsto (fun p : ℝ ↦ p * q ^ (p - 1)) atTop (𝓝 0) := by
    simpa using tendsto_rpow_mul_iSup_loc hπ 1
  have hrem_tend : Tendsto (fun p : ℝ ↦ 4 * (p - 1) * q ^ (p - 1)) atTop (𝓝 0) :=
    (by simpa using (hq1.sub hq0).const_mul 4 :
      Tendsto (fun p : ℝ ↦ 4 * (p * q ^ (p - 1) - q ^ (p - 1))) atTop (𝓝 0)).congr
      fun p ↦ by ring
  have hU1_tend : Tendsto (fun p : ℝ ↦ renyiOrderSum π p 1) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hq0 ?_ ?_
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with p hp; exact (renyiOrderSum_pos π hp 1).le
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with p hp; exact renyiOrderSum_le_max π hp
  have hU1p_tend : Tendsto (fun p : ℝ ↦ (renyiOrderSum π p 1) ^ (p - 1)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hq0 ?_ ?_
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with p hp
      exact Real.rpow_nonneg (renyiOrderSum_pos π hp 1).le _
    · filter_upwards [eventually_ge_atTop (2 : ℝ)] with p hp
      have hp1 : 1 ≤ p := by linarith
      have hU_lt1 : renyiOrderSum π p 1 < 1 := renyiOrderSum_lt_one hπ (by linarith) le_rfl
      have hle1 : (renyiOrderSum π p 1) ^ (p - 1) ≤ renyiOrderSum π p 1 := by
        simpa using Real.rpow_le_rpow_of_exponent_ge (renyiOrderSum_pos π hp1 1) hU_lt1.le
          (by linarith : (1 : ℝ) ≤ p - 1)
      exact hle1.trans (renyiOrderSum_le_max π hp1)
  let T : ℝ → ℝ := fun p ↦ ∏' n : ℕ,
    (1 - (renyiOrderSum π p (n + 2)) ^ p) / (1 - renyiOrderSum π p (n + 2))
  have hT_props : ∀ p : ℝ, 1 < p →
      Multipliable (fun n : ℕ ↦
        (1 - (renyiOrderSum π p (n + 2)) ^ p) / (1 - renyiOrderSum π p (n + 2))) ∧
      1 ≤ T p ∧
      Real.log (T p) = ∑' n : ℕ, Real.log
        ((1 - (renyiOrderSum π p (n + 2)) ^ p) / (1 - renyiOrderSum π p (n + 2))) := by
    intro p hp
    have hlog : Summable (fun n : ℕ ↦ Real.log
        ((1 - (renyiOrderSum π p (n + 2)) ^ p) / (1 - renyiOrderSum π p (n + 2)))) :=
      (summable_nat_add_iff 1).mpr (summable_log_productET_factor hπ hp)
    have hpos_f : ∀ n : ℕ, 0 <
        (1 - (renyiOrderSum π p (n + 2)) ^ p) / (1 - renyiOrderSum π p (n + 2)) := fun n ↦
      factor_pos_loc hp (renyiOrderSum_pos π hp.le (n + 2)).le
        (renyiOrderSum_lt_one hπ hp (Nat.le_add_left 1 (n + 1)))
    have hmult := Real.multipliable_of_summable_log hpos_f hlog
    have hge1 : 1 ≤ T p := ge_of_tendsto hmult.tendsto_prod_tprod_nat (Eventually.of_forall fun _ ↦
      Finset.one_le_prod₀ fun n _ ↦ factor_ge_one_loc hp (renyiOrderSum_pos π hp.le (n + 2)).le
        (renyiOrderSum_lt_one hπ hp (Nat.le_add_left 1 (n + 1))))
    have hlog_eq : Real.log (T p) = ∑' n : ℕ, Real.log
        ((1 - (renyiOrderSum π p (n + 2)) ^ p) / (1 - renyiOrderSum π p (n + 2))) := by
      dsimp only [T]
      rw [← Real.rexp_tsum_eq_tprod hpos_f hlog, Real.log_exp]
    exact ⟨hmult, hge1, hlog_eq⟩
  have hT_div_tend : Tendsto (fun p : ℝ ↦ (T p - 1) / renyiOrderSum π p 1) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrem_tend ?_ ?_
    · filter_upwards [eventually_gt_atTop (1 : ℝ)] with p hp
      exact div_nonneg (sub_nonneg.mpr (hT_props p hp).2.1) (renyiOrderSum_pos π hp.le 1).le
    · filter_upwards [eventually_ge_atTop (2 : ℝ),
        hU1_tend.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 2⁻¹)),
        hrem_tend.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 2⁻¹))]
        with p hp2 hU12 hrem12
      have hp1 : 1 < p := by linarith
      obtain ⟨_, hT1, hlog_T⟩ := hT_props p hp1
      set U1 := renyiOrderSum π p 1
      have hU1_pos := renyiOrderSum_pos π hp1.le 1
      have hU1_lt := renyiOrderSum_lt_one hπ hp1 le_rfl
      have hU1p_le : U1 ^ p ≤ 2⁻¹ :=
        (Real.rpow_le_rpow_of_exponent_ge hU1_pos hU1_lt.le hp1.le).trans (by simpa using hU12)
      have hU_geom : ∀ n : ℕ, renyiOrderSum π p (n + 2) ≤ U1 ^ p * (2⁻¹ : ℝ) ^ n := fun n ↦ by
        have hpow := renyiOrderSum_le_pow_pow π hp1.le (n + 1)
        have hmul_le : p * (n + 1 : ℕ) ≤ p ^ (n + 1) := by
          rw [pow_succ']
          refine mul_le_mul_of_nonneg_left ?_ (by linarith)
          push_cast; exact add_one_le_pow_loc hp2 n
        have hexp : U1 ^ (p ^ (n + 1)) ≤ U1 ^ (p * ((n + 1 : ℕ) : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_ge hU1_pos hU1_lt.le hmul_le
        conv_rhs at hexp => rw [Real.rpow_mul hU1_pos.le, Real.rpow_natCast, pow_succ']
        exact (hpow.trans hexp).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (Real.rpow_nonneg hU1_pos.le p) hU1p_le n)
          (Real.rpow_nonneg hU1_pos.le p))
      have hlog_sum : Summable (fun n : ℕ ↦ Real.log
          ((1 - (renyiOrderSum π p (n + 2)) ^ p) / (1 - renyiOrderSum π p (n + 2)))) :=
        (summable_nat_add_iff 1).mpr (summable_log_productET_factor hπ hp1)
      have hlog_le_U : Real.log (T p) ≤ 2 * (p - 1) * U1 ^ p := by
        rw [hlog_T]
        have hterm : ∀ n : ℕ, Real.log
            ((1 - (renyiOrderSum π p (n + 2)) ^ p) / (1 - renyiOrderSum π p (n + 2))) ≤
            (p - 1) * (U1 ^ p * (2⁻¹ : ℝ) ^ n) := fun n ↦ by
          have hv_pos := renyiOrderSum_pos π hp1.le (n + 2)
          have hv_lt := renyiOrderSum_lt_one hπ hp1 (Nat.le_add_left 1 (n + 1))
          have hfac_pos := factor_pos_loc hp1 hv_pos.le hv_lt
          have h1 := (Real.log_le_sub_one_of_pos hfac_pos).trans
            (factor_sub_one_le_loc hp2 hv_pos hv_lt)
          exact h1.trans (mul_le_mul_of_nonneg_left (hU_geom n) (by linarith))
        have hs_geom : Summable (fun n : ℕ ↦ (p - 1) * (U1 ^ p * (2⁻¹ : ℝ) ^ n)) :=
          ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _).mul_left _
        refine (hlog_sum.tsum_le_tsum hterm hs_geom).trans_eq ?_
        rw [tsum_mul_left, tsum_mul_left, tsum_geometric_inv_two]; ring
      have hU1pm1_le : U1 ^ (p - 1) ≤ q ^ (p - 1) :=
        (Real.rpow_le_rpow_of_exponent_ge hU1_pos hU1_lt.le (by linarith : (1 : ℝ) ≤ p - 1)).trans
          (by rw [Real.rpow_one]; exact renyiOrderSum_le_max π hp1.le)
      set x := Real.log (T p)
      have hx_nn : 0 ≤ x := Real.log_nonneg hT1
      have hx12 : x ≤ 2⁻¹ := by
        have h21 : 2 * (p - 1) * U1 ^ p ≤ 2 * (p - 1) * U1 ^ (p - 1) := by
          have : U1 ^ p ≤ U1 ^ (p - 1) := Real.rpow_le_rpow_of_exponent_ge hU1_pos hU1_lt.le
            (by linarith)
          exact mul_le_mul_of_nonneg_left this (by linarith)
        have h22 : 2 * (p - 1) * U1 ^ (p - 1) ≤ 4 * (p - 1) * q ^ (p - 1) := by nlinarith
        linarith
      have hexp_inv : 1 - x ≤ (Real.exp x)⁻¹ := by
        rw [← Real.exp_neg]; linarith [Real.add_one_le_exp (-x)]
      have h1x : 0 < 1 - x := by linarith
      have hexp_le : Real.exp x ≤ (1 - x)⁻¹ := by simpa using inv_anti₀ h1x hexp_inv
      have hT_sub : T p - 1 ≤ 2 * x := by
        calc T p - 1 = Real.exp x - 1 := by dsimp [x]; rw [Real.exp_log (zero_lt_one.trans_le hT1)]
          _ ≤ (1 - x)⁻¹ - 1 := sub_le_sub_right hexp_le 1
          _ = x / (1 - x) := by field_simp [h1x.ne']; ring
          _ ≤ x / (2⁻¹ : ℝ) := div_le_div_of_nonneg_left hx_nn (by norm_num) (by linarith)
          _ = 2 * x := by ring
      have hdiv_le : (T p - 1) / U1 ≤ 4 * (p - 1) * U1 ^ (p - 1) := by
        have h1 : (T p - 1) / U1 ≤ 2 * (2 * (p - 1) * U1 ^ p) / U1 :=
          div_le_div_of_nonneg_right (hT_sub.trans (mul_le_mul_of_nonneg_left hlog_le_U
            two_pos.le)) hU1_pos.le
        have h2 : 2 * (2 * (p - 1) * U1 ^ p) / U1 = 4 * (p - 1) * U1 ^ (p - 1) := by
          have hup : U1 ^ p = U1 * U1 ^ (p - 1) := by
            nth_rw 1 [show p = 1 + (p - 1) by ring]; rw [Real.rpow_add hU1_pos, Real.rpow_one]
          rw [hup, show 2 * (2 * (p - 1) * (U1 * U1 ^ (p - 1))) / U1 =
            4 * (p - 1) * U1 ^ (p - 1) * (U1 / U1) by ring, div_self hU1_pos.ne', mul_one]
        exact h1.trans_eq h2
      exact hdiv_le.trans (mul_le_mul_of_nonneg_left hU1pm1_le (by linarith))
  have hT_tend : Tendsto T atTop (𝓝 1) := by
    have hmul := hT_div_tend.mul hU1_tend
    rw [zero_mul] at hmul
    have hadd := hmul.add (tendsto_const_nhds (x := (1 : ℝ)))
    rw [zero_add] at hadd
    refine hadd.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with p hp
    have : renyiOrderSum π p 1 ≠ 0 := (renyiOrderSum_pos π hp.le 1).ne'
    change (T p - 1) / renyiOrderSum π p 1 * renyiOrderSum π p 1 + 1 = T p
    field_simp; ring
  have hmain : Tendsto (fun p : ℝ ↦
      ((1 - (renyiOrderSum π p 1) ^ (p - 1)) / (1 - renyiOrderSum π p 1)) * T p +
        (T p - 1) / renyiOrderSum π p 1) atTop (𝓝 1) := by
    have h1 := ((tendsto_const_nhds (x := (1 : ℝ))).sub hU1p_tend).div
      ((tendsto_const_nhds (x := (1 : ℝ))).sub hU1_tend) (by norm_num)
    simpa using (h1.mul hT_tend).add hT_div_tend
  refine hmain.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with p hp
  obtain ⟨hmult, _, _⟩ := hT_props p hp
  have hsplit : productET π p = p *
      (((1 - (renyiOrderSum π p 1) ^ p) / (1 - renyiOrderSum π p 1)) * T p) := by
    rw [productET_def, tprod_eq_zero_mul' (f := fun n ↦
      (1 - (renyiOrderSum π p (n + 1)) ^ p) / (1 - renyiOrderSum π p (n + 1))) hmult]
  have hU1_eq := renyiOrderSum_one_eq_exp_renyiEntropy π hp
  set U1 := renyiOrderSum π p 1
  have hU1_pos : U1 ≠ 0 := (renyiOrderSum_pos π hp.le 1).ne'
  have h1U : 1 - U1 ≠ 0 := sub_ne_zero.mpr (renyiOrderSum_lt_one hπ hp le_rfl).ne'
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have hUp : U1 ^ p = U1 * U1 ^ (p - 1) := by
    nth_rw 1 [show p = 1 + (p - 1) by ring]
    rw [Real.rpow_add (renyiOrderSum_pos π hp.le 1), Real.rpow_one]
  rw [← hU1_eq, hsplit, hUp]
  field_simp; ring

/-- Near-degenerate entropy decay (`\label{prop:unified}`, Row 5): on any finite alphabet `J`,
if `π' j₀ → 1`, then `H(π') → 0`. -/
theorem shannonEntropy_lt_of_apply_gt {J : Type*} [Finite J] (j₀ : J) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ < 1, ∀ π' : PMF J, δ < (π' j₀).toReal → (shannonEntropy π').toReal < ε := by
  classical
  let _ := Fintype.ofFinite J
  have : Nonempty J := ⟨j₀⟩
  have hc : 0 < (Fintype.card J : ℝ) := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨j₀⟩)
  set η : ℝ := ε / (Fintype.card J : ℝ)
  have hη : 0 < η := div_pos hε hc
  have hcont0 : ContinuousAt Real.negMulLog 0 := Real.continuous_negMulLog.continuousAt
  have hcont1 : ContinuousAt Real.negMulLog 1 := Real.continuous_negMulLog.continuousAt
  obtain ⟨δ₀, hδ₀, hspec0⟩ := Metric.tendsto_nhds_nhds.mp hcont0 η hη
  obtain ⟨δ₁, hδ₁, hspec1⟩ := Metric.tendsto_nhds_nhds.mp hcont1 η hη
  set r : ℝ := min (min δ₀ δ₁) (2⁻¹ : ℝ)
  have hr : 0 < r := lt_min (lt_min hδ₀ hδ₁) (by norm_num)
  have hr0 : r ≤ δ₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hr1 : r ≤ δ₁ := (min_le_left _ _).trans (min_le_right _ _)
  refine ⟨1 - r, by linarith, fun π' hpi ↦ ?_⟩
  have htoReal : (shannonEntropy π').toReal = ∑ j : J, Real.negMulLog (π' j).toReal := by
    rw [shannonEntropy_def, InformationTheory.toReal_pmfShannonEntropy,
      InformationTheory.pmfShannonEntropyReal_def]
  have hle1 : (π' j₀).toReal ≤ 1 := by
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top (π'.coe_le_one j₀)
  have hterm0 : Real.negMulLog (π' j₀).toReal < η := by
    have hdist : dist (π' j₀).toReal 1 < δ₁ := by
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hle1)]
      linarith
    have h1 := hspec1 hdist
    rw [Real.negMulLog_one, Real.dist_eq, sub_zero] at h1
    exact (le_abs_self _).trans_lt h1
  have hterm_other : ∀ j : J, j ≠ j₀ → Real.negMulLog (π' j).toReal < η := fun j hne ↦ by
    have hsum_le : (π' j).toReal + (π' j₀).toReal ≤ 1 := by
      have htot : ∑ k : J, (π' k).toReal = 1 :=
        (tsum_fintype (fun k ↦ (π' k).toReal)).symm.trans (tsum_toReal_eq_one π')
      rw [← Finset.add_sum_erase _ (fun k ↦ (π' k).toReal) (Finset.mem_univ j₀)] at htot
      have hle_sum := Finset.single_le_sum (f := fun k ↦ (π' k).toReal)
        (fun _ _ ↦ ENNReal.toReal_nonneg) (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ j⟩)
      linarith
    have hdist : dist (π' j).toReal 0 < δ₀ := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg]
      linarith
    have h1 := hspec0 hdist
    rw [Real.negMulLog_zero, Real.dist_eq, sub_zero] at h1
    exact (le_abs_self _).trans_lt h1
  rw [htoReal]
  calc ∑ j : J, Real.negMulLog (π' j).toReal
      < ∑ _j : J, η := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ ↦ by
        by_cases hj : j = j₀
        · subst hj; exact hterm0
        · exact hterm_other j hj
    _ = ε := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; dsimp [η]; field_simp

/-- Uniform-source strict upper bound (`\label{prop:unified}`, Row 6):
for finite `J` with `2 ≤ |J|` and prime `p`,
`expectedHittingTime p (PMF.uniformFintype J) < p / (1 - |J|^{1 - p})`. -/
theorem expectedHittingTime_uniform_lt {J : Type*} [Fintype J] [Nonempty J] [MeasurableSpace J]
    [DiscreteMeasurableSpace J] {p : ℕ} [hp : Fact p.Prime] (hcard : 2 ≤ Fintype.card J) :
    expectedHittingTime p (PMF.uniformFintype J) <
      (p : ℝ) / (1 - (Fintype.card J : ℝ) ^ (1 - (p : ℝ))) := by
  have hlt := expectedHittingTime_lt_simpleApprox (p := p) (isNonDegenerate_uniformFintype hcard)
  rwa [← renyiOrderSum_one_eq_exp_renyiEntropy_nat _ hp.out.one_lt,
    renyiOrderSum_uniformFintype, pow_one] at hlt

/-- **Unified Asymptotic Regimes (`\label{prop:unified}`, L867–885):**
combines all six asymptotic regimes of the Bernard--Letac sampler for prime `p`, non-degenerate
`π : PMF I`, and finite alphabet `J` (`2 ≤ |J|`):
1. `p → 1⁺`: `productET π r → shannonLimit π > 1` (depending on full `π`, `≠ 1/H` in general);
2. moderate `p`: exact Rényi-`p^n` product representation;
3. moderate `p` (approx.): first-order Rényi-`p` estimate strictly overestimates `E(T)`;
4. `p → ∞`: `productET π r / r → 1`, `productET π r - r → 0`, and
   `(productET π r - r) / (r * exp ((1 - r) * H_r(π))) → 1`;
5. near-degenerate `π`: `E(T) → ∞` and `H(π') → 0` as `π' i₀ → 1`;
6. uniform `π`: exact product formula, strict bound `< p / (1 - |J|^{1 - p})`, and constant
   Rényi entropy `H_α = log |J|` for every order `α`. -/
theorem prop_unified [Countable I] [MeasurableSpace I] [DiscreteMeasurableSpace I]
    {J : Type*} [Fintype J] [Nonempty J] [MeasurableSpace J] [DiscreteMeasurableSpace J]
    {p : ℕ} [hp : Fact p.Prime] {π : PMF I} (hπ : IsNonDegenerate π)
    (hcard : 2 ≤ Fintype.card J) :
    (Tendsto (productET π) (𝓝[>] 1) (𝓝 (shannonLimit π)) ∧
      1 < shannonLimit π ∧
      (∃ π₁ π₂ : PMF (Fin 5), IsNonDegenerate π₁ ∧ IsNonDegenerate π₂ ∧
        shannonEntropy π₁ = shannonEntropy π₂ ∧ shannonLimit π₁ < shannonLimit π₂) ∧
      (let π_bin := PMF.uniformFintype (Fin 2)
       2.83 < shannonLimit π_bin ∧ shannonLimit π_bin < 2.86 ∧
       1.44 < (shannonEntropy π_bin).toReal⁻¹ ∧ (shannonEntropy π_bin).toReal⁻¹ < 1.45 ∧
       shannonLimit π_bin ≠ (shannonEntropy π_bin).toReal⁻¹)) ∧
    (renyiOrderSum π (p : ℝ) 1 =
        Real.exp ((1 - (p : ℝ)) * (renyiEntropy (p : ℝ≥0∞) π).toReal) ∧
      expectedHittingTime p π = productET π (p : ℝ)) ∧
    ((p : ℝ) / (1 - renyiOrderSum π (p : ℝ) 1) =
        expectedHittingTime p π * (1 - (renyiOrderSum π (p : ℝ) 1) ^ (p : ℝ))⁻¹ *
          ∏' n : ℕ, (1 - renyiOrderSum π (p : ℝ) (n + 2)) /
            (1 - (renyiOrderSum π (p : ℝ) (n + 2)) ^ (p : ℝ)) ∧
      expectedHittingTime p π <
        (p : ℝ) / (1 - Real.exp ((1 - (p : ℝ)) * (renyiEntropy (p : ℝ≥0∞) π).toReal))) ∧
    (Tendsto (fun r : ℝ ↦ productET π r / r) atTop (𝓝 1) ∧
      Tendsto (fun r : ℝ ↦ productET π r - r) atTop (𝓝 0) ∧
      Tendsto (fun r : ℝ ↦
        (productET π r - r) /
          (r * Real.exp ((1 - r) * (renyiEntropy (ENNReal.ofReal r) π).toReal)))
        atTop (𝓝 1)) ∧
    ((∀ (i₀ : I) (M : ℝ), ∃ δ < 1, ∀ π' : PMF I, IsNonDegenerate π' → δ < (π' i₀).toReal →
        M < expectedHittingTime p π') ∧
      (∀ (j₀ : J) (ε : ℝ), 0 < ε → ∃ δ < 1, ∀ π' : PMF J, δ < (π' j₀).toReal →
        (shannonEntropy π').toReal < ε)) ∧
    (expectedHittingTime p (PMF.uniformFintype J) =
        (p : ℝ) * ∏' n : ℕ, (1 - (Fintype.card J : ℝ) ^ ((p : ℝ) * (1 - (p : ℝ) ^ (n + 1)))) /
          (1 - (Fintype.card J : ℝ) ^ (1 - (p : ℝ) ^ (n + 1))) ∧
      expectedHittingTime p (PMF.uniformFintype J) <
        (p : ℝ) / (1 - (Fintype.card J : ℝ) ^ (1 - (p : ℝ))) ∧
      ∀ α : ℝ≥0∞, renyiEntropy α (PMF.uniformFintype J) =
        ENNReal.ofReal (Real.log (Fintype.card J))) := by
  have hET := thm_ET_renyi (p := p) hπ
  refine ⟨thm_shannon_limit hπ, ⟨hET.1, hET.2.1⟩, ⟨hET.2.2.1, hET.2.2.2⟩,
    ⟨tendsto_productET_div_atTop hπ, tendsto_productET_sub_atTop hπ,
      tendsto_productET_sub_div_simple_atTop hπ⟩,
    ⟨fun i₀ M ↦ exists_lt_one_lt_expectedHittingTime_of_lt i₀ M,
      fun j₀ ε hε ↦ shannonEntropy_lt_of_apply_gt j₀ hε⟩,
    ⟨prop_ET_uniform hcard, expectedHittingTime_uniform_lt hcard, fun α ↦ ?_⟩⟩
  rw [renyiEntropy_def]
  exact InformationTheory.pmfRenyiEntropy_of_apply_eq_inv_card α fun j ↦ PMF.uniformFintype_apply j

end UnifiedRegimes

end Papers.arxiv_2608_20234
