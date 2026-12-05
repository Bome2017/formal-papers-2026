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
public import PaperLib.Analysis.Convex.SchurConcave
public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.InformationTheory.Renyi.Entropy

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Rényi Entropy Link, Overestimation, and Monotonicity of Expected Stopping Time

Formalization of `thm:ET-renyi` and `prop:ET-monotone` from Section 3 of `arXiv:2608.20234v2`
(*Algorithms, Complexity, and Entropy of the Bernard--Letac Fair-Sampling Construction* by Claude
Gravel).

## Main declarations

- `renyiOrderSum_one_eq_exp_renyiEntropy`, `summable_log_productET_factor`, `log_productET_eq`,
  `one_lt_productET_div`, `lt_productET`, `lt_expectedHittingTime`: Rényi entropy link and log
  representation `eq:logET`.
- `log_productET_div_le`, `tendsto_productET_div_atTop`, `tendsto_productET_sub_atTop`:
  quantitative log bound and asymptotic limits as `p → ∞`.
- `renyiOrderSum_succ_lt_pow`, `multipliable_productET_tail_inv`,
  `simpleApprox_eq_productET_mul_corrections`, `telescoping_productET_partial`,
  `multipliable_telescoping_ratio`, `productET_div_simpleApprox_eq_tprod`,
  `productET_lt_simpleApprox`, `expectedHittingTime_lt_simpleApprox`, `thm_ET_renyi`: Rényi
  reading and strict overestimation of the first-order renewal approximation (`thm:ET-renyi`).
- `pmfOfSimplex`, `nondegenerateSimplex`, `isSchurConvexOn_productET_simplex`,
  `productET_le_of_majorizedBy`, `expectedHittingTime_le_of_majorizedBy`,
  `majorizedBy_uniformFintype`, `productET_uniformFintype_le`, `binaryPMF`,
  `shannonEntropy_binaryPMF_strictAnti`, `productET_binaryPMF_strictMono`,
  `exists_fin3_shannonEntropy_lt_and_expectedHittingTime_lt`,
  `exists_lt_one_lt_productET_of_lt`, `tendsto_productET_atTop_of_tendsto_apply_one`,
  `prop_ET_monotone`: monotonicity, Schur-convexity, binary family vs general `Fin 3`
  non-monotonicity, near-degenerate blowup, and asymptotic `E(T)/p → 1` (`prop:ET-monotone`).

## Source correspondence (`manuscript_arxiv_v2.tex`)

- Section 3 (`\label{prop:ET-monotone}`, L630–652; `\label{eq:logET}`, L644–646;
  `\label{thm:ET-renyi}`, L689–718).

## Formalization Notes

None.
-/

public section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Filter Topology

namespace Papers.arxiv_2608_20234

/-! ### Rényi entropy link and auxiliary bounds for `g(u) = (1 - u^p) / (1 - u)` -/

section RenyiAndLogRep

variable {I : Type*}

/-- Rényi entropy reading of the first-order power sum:
`U_1(π) = exp ((1 - p) * H_p(π))` for `1 < p`. -/
theorem renyiOrderSum_one_eq_exp_renyiEntropy (π : PMF I) {p : ℝ} (hp : 1 < p) :
    renyiOrderSum π p 1 =
      Real.exp ((1 - p) * (renyiEntropy (ENNReal.ofReal p) π).toReal) := by
  set α : ℝ≥0∞ := ENNReal.ofReal p; have hp0 : 0 < p := zero_lt_one.trans hp
  have hα_gt : 1 < α := ENNReal.one_lt_ofReal.mpr hp
  have hα_toReal : α.toReal = p := ENNReal.toReal_ofReal hp0.le
  have hfin : renyiEntropy α π ≠ ∞ :=
    renyiEntropy_def α π ▸ InformationTheory.pmfRenyiEntropy_ne_top_of_one_lt hα_gt π
  have hexp := InformationTheory.exp_one_sub_mul_pmfRenyiEntropy
    (zero_lt_one.trans hα_gt).ne' hα_gt.ne' ENNReal.ofReal_ne_top π
  rw [hα_toReal, ← renyiEntropy_def] at hexp
  have hlhs : EReal.exp (((1 - p : ℝ) : EReal) * (renyiEntropy α π : EReal)) =
      ENNReal.ofReal (Real.exp ((1 - p) * (renyiEntropy α π).toReal)) := by
    rw [← EReal.coe_ennreal_toReal hfin, ← EReal.coe_mul, EReal.exp_coe]
  have hrhs : (∑' x : I, π x ^ p) = ENNReal.ofReal (renyiOrderSum π p 1) := by
    have hpt : ∀ x : I, π x ^ p = ENNReal.ofReal ((π x).toReal ^ p) := fun x ↦ by
      rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hp0.le,
        ENNReal.ofReal_toReal (π.apply_ne_top x)]
    simp_rw [hpt]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ Real.rpow_nonneg ENNReal.toReal_nonneg p)
      (summable_rpow_toReal π hp.le)]
    congr 1; simp [renyiOrderSum_def, powerSum_def]
  rw [hlhs, hrhs] at hexp
  exact ((ENNReal.ofReal_eq_ofReal_iff (Real.exp_pos _).le
    (renyiOrderSum_pos π hp.le 1).le).mp hexp).symm

/-- Prime-modulus specialization of `renyiOrderSum_one_eq_exp_renyiEntropy`. -/
theorem renyiOrderSum_one_eq_exp_renyiEntropy_nat (π : PMF I) {p : ℕ} (hp : 1 < p) :
    renyiOrderSum π (p : ℝ) 1 =
      Real.exp ((1 - (p : ℝ)) * (renyiEntropy (p : ℝ≥0∞) π).toReal) := by
  simpa [ENNReal.ofReal_natCast] using
    renyiOrderSum_one_eq_exp_renyiEntropy π (by exact_mod_cast hp : (1 : ℝ) < p)

private lemma factor_gt_one {p u : ℝ} (hp : 1 < p) (hu0 : 0 < u) (hu1 : u < 1) :
    1 < (1 - u ^ p) / (1 - u) := by
  have hpow : u ^ p < u := by simpa using Real.rpow_lt_rpow_of_exponent_gt hu0 hu1 hp
  rw [one_lt_div (sub_pos.mpr hu1)]; linarith

private lemma factor_ge_one {p u : ℝ} (hp : 1 < p) (hu0 : 0 ≤ u) (hu1 : u < 1) :
    1 ≤ (1 - u ^ p) / (1 - u) := by
  rcases eq_or_lt_of_le hu0 with rfl | hpos
  · simp [Real.zero_rpow (zero_lt_one.trans hp).ne']
  · exact (factor_gt_one hp hpos hu1).le

private lemma factor_le_one_add_mul {p u : ℝ} (hp : 2 ≤ p) (hu0 : 0 ≤ u) (hu1 : u < 1) :
    (1 - u ^ p) / (1 - u) ≤ 1 + (p - 1) * u := by
  have hbern := _root_.one_add_mul_self_le_rpow_one_add
    (s := u - 1) (by linarith) (by linarith : 1 ≤ p - 1)
  rw [show 1 + (u - 1) = u by ring] at hbern
  have hmul : u * (1 + (p - 1) * (u - 1)) ≤ u ^ p := by
    rcases eq_or_lt_of_le hu0 with rfl | hpos
    · simp [Real.zero_rpow (by linarith : p ≠ 0)]
    · calc u * (1 + (p - 1) * (u - 1)) ≤ u * u ^ (p - 1) :=
            mul_le_mul_of_nonneg_left hbern hu0
        _ = u ^ (1 : ℝ) * u ^ (p - 1) := by rw [Real.rpow_one]
        _ = u ^ p := by rw [← Real.rpow_add hpos]; congr 1; ring
  rw [div_le_iff₀ (sub_pos.mpr hu1)]; nlinarith

private lemma factor_strictMonoOn {p : ℝ} (hp : 1 < p) :
    StrictMonoOn (fun u : ℝ ↦ (1 - u ^ p) / (1 - u)) (Set.Ico 0 1) := by
  intro u hu v hv huv
  rcases hu with ⟨hu0, hu1⟩; rcases hv with ⟨_, hv1⟩
  set t : ℝ := (v - u) / (1 - u); have h1u : 0 < 1 - u := sub_pos.mpr hu1
  have ht0 : 0 < t := div_pos (sub_pos.mpr huv) h1u
  have ht1 : t < 1 := (div_lt_one h1u).mpr (by linarith)
  have h1t : 0 < 1 - t := sub_pos.mpr ht1
  have hconv := (_root_.strictConvexOn_rpow hp).2
    (Set.mem_Ici.mpr hu0) (Set.mem_Ici.mpr zero_le_one) hu1.ne h1t ht0 (sub_add_cancel 1 t)
  simp only [smul_eq_mul, Real.one_rpow, mul_one] at hconv
  have hv_eq : (1 - t) * u + t = v := by dsimp [t]; field_simp; ring
  have h1v_eq : 1 - v = (1 - t) * (1 - u) := by dsimp [t]; field_simp; ring
  rw [hv_eq] at hconv; have hnum : (1 - t) * (1 - u ^ p) < 1 - v ^ p := by linarith
  calc (1 - u ^ p) / (1 - u)
      = ((1 - t) * (1 - u ^ p)) / ((1 - t) * (1 - u)) := by field_simp [h1t.ne', h1u.ne']
    _ < (1 - v ^ p) / (1 - v) := by
        rw [← h1v_eq]; exact div_lt_div_of_pos_right hnum (sub_pos.mpr hv1)

private lemma factor_tendsto_nhdsLT_one {p : ℝ} :
    Tendsto (fun u : ℝ ↦ (1 - u ^ p) / (1 - u)) (𝓝[<] 1) (𝓝 p) := by
  have hd : HasDerivAt (fun u : ℝ ↦ u ^ p) p 1 := by
    simpa using Real.hasDerivAt_rpow_const (p := p) (x := (1 : ℝ)) (Or.inl one_ne_zero)
  refine (hd.tendsto_slope.mono_left (nhdsWithin_mono _ fun _ hx ↦ ne_of_lt hx)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u (hu : u < 1)
  have hne : u - 1 ≠ 0 := sub_ne_zero.mpr hu.ne
  rw [slope_def_field, Real.one_rpow]; field_simp; ring

private lemma factor_renyiOrderSum_ge_one (π : PMF I) (hπ : IsNonDegenerate π) {p : ℝ}
    (hp : 1 < p) (n : ℕ) :
    1 ≤ (1 - (renyiOrderSum π p (n + 1)) ^ p) / (1 - renyiOrderSum π p (n + 1)) :=
  factor_ge_one hp (renyiOrderSum_pos π hp.le (n + 1)).le
    (renyiOrderSum_lt_one hπ hp (Nat.le_add_left 1 n))

private lemma factor_renyiOrderSum_pos (π : PMF I) (hπ : IsNonDegenerate π) {p : ℝ}
    (hp : 1 < p) (n : ℕ) :
    0 < (1 - (renyiOrderSum π p (n + 1)) ^ p) / (1 - renyiOrderSum π p (n + 1)) :=
  lt_of_lt_of_le zero_lt_one (factor_renyiOrderSum_ge_one π hπ hp n)

/-- Summability of the logarithmic terms in `\label{eq:logET}` for `1 < p` and non-degenerate
`π`. -/
theorem summable_log_productET_factor {π : PMF I} (hπ : IsNonDegenerate π) {p : ℝ} (hp : 1 < p) :
    Summable (fun n : ℕ ↦
      Real.log ((1 - (renyiOrderSum π p (n + 1)) ^ p) / (1 - renyiOrderSum π p (n + 1)))) := by
  have hU1 := renyiOrderSum_lt_one hπ hp le_rfl
  refine Summable.of_nonneg_of_le (fun n ↦ Real.log_nonneg (factor_renyiOrderSum_ge_one π hπ hp n))
    (fun n ↦ ?_) ((summable_renyiOrderSum_succ hπ hp).div_const (1 - renyiOrderSum π p 1))
  set u := renyiOrderSum π p (n + 1); have hu_pos := renyiOrderSum_pos π hp.le (n + 1)
  have hu_lt := renyiOrderSum_lt_one hπ hp (Nat.le_add_left 1 n)
  have hlog := Real.log_le_sub_one_of_pos (factor_renyiOrderSum_pos π hπ hp n)
  have hu_le1 : u ≤ renyiOrderSum π p 1 := by
    simpa using (renyiOrderSum_le_pow_pow π hp.le n).trans
      (Real.rpow_le_rpow_of_exponent_ge (renyiOrderSum_pos π hp.le 1) hU1.le (one_le_pow₀ hp.le))
  have hpow_le : u ^ p ≤ u := by
    simpa using Real.rpow_le_rpow_of_exponent_ge hu_pos hu_lt.le hp.le
  have hdiff : (1 - u ^ p) / (1 - u) - 1 = (u - u ^ p) / (1 - u) := by
    have : 1 - u ≠ 0 := sub_ne_zero.mpr hu_lt.ne'; field_simp; ring
  refine hlog.trans (hdiff ▸ ?_)
  exact div_le_div₀ hu_pos.le (by linarith [Real.rpow_nonneg hu_pos.le p]) (sub_pos.mpr hU1)
    (by linarith)

/-- Logarithmic representation `\label{eq:logET}`:
`log (productET π p) = log p + ∑' n, log ((1 - U_{n+1}(π)^p) / (1 - U_{n+1}(π)))`. -/
theorem log_productET_eq {π : PMF I} (hπ : IsNonDegenerate π) {p : ℝ} (hp : 1 < p) :
    Real.log (productET π p) = Real.log p + ∑' n : ℕ,
      Real.log ((1 - (renyiOrderSum π p (n + 1)) ^ p) / (1 - renyiOrderSum π p (n + 1))) := by
  have htprod : Real.exp (∑' n : ℕ, Real.log ((1 - (renyiOrderSum π p (n + 1)) ^ p) /
      (1 - renyiOrderSum π p (n + 1)))) = ∏' n : ℕ,
        (1 - (renyiOrderSum π p (n + 1)) ^ p) / (1 - renyiOrderSum π p (n + 1)) :=
    Real.rexp_tsum_eq_tprod (factor_renyiOrderSum_pos π hπ hp)
      (summable_log_productET_factor hπ hp)
  have hprod_pos : 0 < ∏' n : ℕ,
      (1 - (renyiOrderSum π p (n + 1)) ^ p) / (1 - renyiOrderSum π p (n + 1)) :=
    htprod ▸ Real.exp_pos _
  rw [productET_def, Real.log_mul (zero_lt_one.trans hp).ne' hprod_pos.ne', ← htprod, Real.log_exp]

/-- Strict inequality `1 < productET π p / p` for `1 < p` and non-degenerate `π`. -/
theorem one_lt_productET_div {π : PMF I} (hπ : IsNonDegenerate π) {p : ℝ} (hp : 1 < p) :
    1 < productET π p / p := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hsum := summable_log_productET_factor hπ hp
  have hlog0 : 0 < Real.log ((1 - (renyiOrderSum π p 1) ^ p) / (1 - renyiOrderSum π p 1)) :=
    Real.log_pos (factor_gt_one hp (renyiOrderSum_pos π hp.le 1)
      (renyiOrderSum_lt_one hπ hp le_rfl))
  have htsum_pos : 0 < ∑' n : ℕ, Real.log
      ((1 - (renyiOrderSum π p (n + 1)) ^ p) / (1 - renyiOrderSum π p (n + 1))) :=
    hlog0.trans_le (hsum.le_tsum 0 fun n _ ↦
      Real.log_nonneg (factor_renyiOrderSum_ge_one π hπ hp n))
  have htprod : Real.exp (∑' n : ℕ, Real.log ((1 - (renyiOrderSum π p (n + 1)) ^ p) /
      (1 - renyiOrderSum π p (n + 1)))) = productET π p / p := by
    rw [Real.rexp_tsum_eq_tprod (factor_renyiOrderSum_pos π hπ hp) hsum, productET_def,
      mul_div_cancel_left₀ _ hp_pos.ne']
  rwa [← htprod, Real.one_lt_exp_iff]

/-- Strict inequality `p < productET π p` (`\label{prop:ET-monotone}`(a)). -/
theorem lt_productET {π : PMF I} (hπ : IsNonDegenerate π) {p : ℝ} (hp : 1 < p) :
    p < productET π p := by
  simpa using (one_lt_div (zero_lt_one.trans hp)).mp (one_lt_productET_div hπ hp)

/-- Strict inequality `p < expectedHittingTime p π` for prime `p`
(`\label{prop:ET-monotone}`(a)). -/
theorem lt_expectedHittingTime [Countable I] [MeasurableSpace I] [DiscreteMeasurableSpace I]
    {p : ℕ} [hp : Fact p.Prime] {π : PMF I} (hπ : IsNonDegenerate π) :
    (p : ℝ) < expectedHittingTime p π := by
  rw [thm_ET hπ]; exact lt_productET hπ (by exact_mod_cast hp.out.one_lt)

end RenyiAndLogRep

/-! ### Quantitative log bound and large-`p` asymptotics -/

section LargePAsymptotics

variable {I : Type*}

private lemma add_one_le_pow_of_two_le {p : ℝ} (hp : 2 ≤ p) : ∀ n : ℕ, (n + 1 : ℝ) ≤ p ^ n
  | 0 => by simp
  | n + 1 => by
    have ih := add_one_le_pow_of_two_le hp n
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hmul : 2 * ((n : ℝ) + 1) ≤ p * p ^ n := mul_le_mul hp ih (by linarith) (by linarith)
    rw [pow_succ']; push_cast; linarith

/-- Explicit quantitative log bound from the proof of `\label{prop:ET-monotone}`(d):
for `2 ≤ p` and `U_1(π) ≤ 1/2`,
`log (productET π p / p) ≤ 2 * (p - 1) * (⨆ i, (π i).toReal) ^ (p - 1)`. -/
theorem log_productET_div_le {π : PMF I} (hπ : IsNonDegenerate π) {p : ℝ} (hp : 2 ≤ p)
    (hU1_le : renyiOrderSum π p 1 ≤ 2⁻¹) :
    Real.log (productET π p / p) ≤ 2 * (p - 1) * (⨆ i : I, (π i).toReal) ^ (p - 1) := by
  have hp1 : 1 < p := one_lt_two.trans_le hp; have hp_pos : 0 < p := zero_lt_one.trans hp1
  have hlog_eq : Real.log (productET π p / p) = ∑' n : ℕ, Real.log
      ((1 - (renyiOrderSum π p (n + 1)) ^ p) / (1 - renyiOrderSum π p (n + 1))) := by
    rw [Real.log_div (hp_pos.trans (lt_productET hπ hp1)).ne' hp_pos.ne',
      log_productET_eq hπ hp1, add_sub_cancel_left]
  have hlog_le_U : ∀ n : ℕ,
      Real.log ((1 - (renyiOrderSum π p (n + 1)) ^ p) / (1 - renyiOrderSum π p (n + 1))) ≤
        (p - 1) * renyiOrderSum π p (n + 1) := fun n ↦ by
    have hlog := Real.log_le_sub_one_of_pos (factor_renyiOrderSum_pos π hπ hp1 n)
    have hfac := factor_le_one_add_mul hp (renyiOrderSum_pos π hp1.le (n + 1)).le
      (renyiOrderSum_lt_one hπ hp1 (Nat.le_add_left 1 n))
    linarith
  have htsum_log :
      Real.log (productET π p / p) ≤ (p - 1) * ∑' n : ℕ, renyiOrderSum π p (n + 1) := by
    rw [hlog_eq, ← tsum_mul_left]
    exact (summable_log_productET_factor hπ hp1).tsum_le_tsum hlog_le_U
      ((summable_renyiOrderSum_succ hπ hp1).mul_left (p - 1))
  set U1 := renyiOrderSum π p 1; have hU1_pos : 0 < U1 := renyiOrderSum_pos π hp1.le 1
  have hU1_lt : U1 < 1 := renyiOrderSum_lt_one hπ hp1 le_rfl
  have hU_le_geom : ∀ n : ℕ, renyiOrderSum π p (n + 1) ≤ U1 * (2⁻¹ : ℝ) ^ n := fun n ↦ by
    have hpow := renyiOrderSum_le_pow_pow π hp1.le n
    have hexp : U1 ^ (p ^ n) ≤ U1 ^ ((n + 1 : ℕ) : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge hU1_pos hU1_lt.le
        (by push_cast; exact add_one_le_pow_of_two_le hp n)
    rw [Real.rpow_natCast, pow_succ'] at hexp
    exact (hpow.trans hexp).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hU1_pos.le hU1_le n) hU1_pos.le)
  have htsum_U : ∑' n : ℕ, renyiOrderSum π p (n + 1) ≤ 2 * U1 := by
    have hs_geom : Summable (fun n : ℕ ↦ U1 * (2⁻¹ : ℝ) ^ n) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left U1
    refine ((summable_renyiOrderSum_succ hπ hp1).tsum_le_tsum hU_le_geom hs_geom).trans_eq ?_
    rw [tsum_mul_left, tsum_geometric_inv_two, mul_comm]
  calc Real.log (productET π p / p)
      ≤ (p - 1) * ∑' n : ℕ, renyiOrderSum π p (n + 1) := htsum_log
    _ ≤ (p - 1) * (2 * U1) := mul_le_mul_of_nonneg_left htsum_U (by linarith)
    _ ≤ (p - 1) * (2 * (⨆ i : I, (π i).toReal) ^ (p - 1)) := by
        gcongr; exact renyiOrderSum_le_max π hp1.le
    _ = 2 * (p - 1) * (⨆ i : I, (π i).toReal) ^ (p - 1) := by ring

private lemma tendsto_rpow_mul_iSup_sub_one {π : PMF I} (hπ : IsNonDegenerate π) (s : ℝ) :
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

/-- Asymptotic decay `productET π p - p → 0` as `p → ∞` for fixed non-degenerate `π`
(`\label{prop:ET-monotone}`(a)). -/
theorem tendsto_productET_sub_atTop {π : PMF I} (hπ : IsNonDegenerate π) :
    Tendsto (fun p : ℝ ↦ productET π p - p) atTop (𝓝 0) := by
  set q : ℝ := ⨆ i : I, (π i).toReal
  have h0 : Tendsto (fun p : ℝ ↦ q ^ (p - 1)) atTop (𝓝 0) := by
    simpa using tendsto_rpow_mul_iSup_sub_one hπ 0
  have h1 : Tendsto (fun p : ℝ ↦ p * q ^ (p - 1)) atTop (𝓝 0) := by
    simpa using tendsto_rpow_mul_iSup_sub_one hπ 1
  have h2 : Tendsto (fun p : ℝ ↦ p ^ 2 * q ^ (p - 1)) atTop (𝓝 0) := by
    simpa using tendsto_rpow_mul_iSup_sub_one hπ 2
  have heps : Tendsto (fun p : ℝ ↦ 2 * (p - 1) * q ^ (p - 1)) atTop (𝓝 0) :=
    (by simpa using (h1.sub h0).const_mul 2 :
      Tendsto (fun p : ℝ ↦ 2 * (p * q ^ (p - 1) - q ^ (p - 1))) atTop (𝓝 0)).congr
      fun p ↦ by ring
  have hbound : Tendsto (fun p : ℝ ↦ 4 * p * (p - 1) * q ^ (p - 1)) atTop (𝓝 0) :=
    (by simpa using (h2.sub h1).const_mul 4 :
      Tendsto (fun p : ℝ ↦ 4 * (p ^ 2 * q ^ (p - 1) - p * q ^ (p - 1))) atTop (𝓝 0)).congr
      fun p ↦ by ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound ?_ ?_
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with p hp
    exact (sub_pos.mpr (lt_productET hπ hp)).le
  · filter_upwards [eventually_ge_atTop (2 : ℝ),
      h0.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 2⁻¹)),
      heps.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 2⁻¹))] with p hp2 hq12 heps12
    have hp1 : 1 < p := by linarith
    set x : ℝ := Real.log (productET π p / p)
    have hx_nn : 0 ≤ x := Real.log_nonneg (one_lt_productET_div hπ hp1).le
    have hx_le : x ≤ 2 * (p - 1) * q ^ (p - 1) :=
      log_productET_div_le hπ hp2 ((renyiOrderSum_le_max π hp1.le).trans hq12)
    have hx12 : x ≤ 2⁻¹ := hx_le.trans heps12
    have hexp_inv : 1 - x ≤ (Real.exp x)⁻¹ := by
      rw [← Real.exp_neg]; linarith [Real.add_one_le_exp (-x)]
    have h1x : 0 < 1 - x := by linarith
    have hexp_le : Real.exp x ≤ (1 - x)⁻¹ := by simpa using inv_anti₀ h1x hexp_inv
    have hexp_sub : Real.exp x - 1 ≤ 2 * x := by
      calc Real.exp x - 1 ≤ (1 - x)⁻¹ - 1 := sub_le_sub_right hexp_le 1
        _ = x / (1 - x) := by field_simp [h1x.ne']; ring
        _ ≤ x / (2⁻¹ : ℝ) := div_le_div_of_nonneg_left hx_nn (by norm_num) (by linarith)
        _ = 2 * x := by ring
    have hprod_eq : productET π p - p = p * (Real.exp x - 1) := by
      dsimp only [x]; rw [Real.exp_log (zero_lt_one.trans (one_lt_productET_div hπ hp1))]
      rw [mul_sub, mul_one, mul_div_cancel₀ _ (zero_lt_one.trans hp1).ne']
    calc productET π p - p = p * (Real.exp x - 1) := hprod_eq
      _ ≤ p * (2 * x) := mul_le_mul_of_nonneg_left hexp_sub (by linarith)
      _ ≤ p * (2 * (2 * (p - 1) * q ^ (p - 1))) := by gcongr
      _ = 4 * p * (p - 1) * q ^ (p - 1) := by ring

/-- Asymptotic limit `productET π p / p → 1` as `p → ∞` for fixed non-degenerate `π`
(`\label{prop:ET-monotone}`(d)). -/
theorem tendsto_productET_div_atTop {π : PMF I} (hπ : IsNonDegenerate π) :
    Tendsto (fun p : ℝ ↦ productET π p / p) atTop (𝓝 1) := by
  have hdiv : Tendsto (fun p : ℝ ↦ (productET π p - p) / p + 1) atTop (𝓝 (0 + 1)) :=
    ((tendsto_productET_sub_atTop hπ).div_atTop tendsto_id).add tendsto_const_nhds
  rw [zero_add] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with p hp
  have : p ≠ 0 := hp.ne'; field_simp; ring

end LargePAsymptotics

/-! ### Rényi reading and first-order overestimation -/

section TheoremETRenyi

variable {I : Type*}

/-- Strict power-sum recursion `U_{n+1}(π) < U_n(π)^p` for `1 < p` and non-degenerate `π`. -/
theorem renyiOrderSum_succ_lt_pow {π : PMF I} (hπ : IsNonDegenerate π) {p : ℝ} (hp : 1 < p)
    (n : ℕ) : renyiOrderSum π p (n + 1) < (renyiOrderSum π p n) ^ p := by
  let f : I → ℝ := fun i ↦ (π i).toReal ^ (p ^ n)
  have hf_nn : ∀ i : I, 0 ≤ f i := fun _ ↦ Real.rpow_nonneg ENNReal.toReal_nonneg _
  have hf_sum : Summable f := summable_rpow_toReal π (one_le_pow₀ hp.le)
  set S : ℝ := renyiOrderSum π p n
  have hS_eq : ∑' i : I, f i = S := by rw [← powerSum_def, ← renyiOrderSum_def]
  have hS_pos : 0 < S := renyiOrderSum_pos π hp.le n
  obtain ⟨i₀, i₁, hne, hpi₀, hpi₁⟩ := hπ.exists_ne_pos
  have hf₀ : 0 < f i₀ := Real.rpow_pos_of_pos (ENNReal.toReal_pos hpi₀.ne' (π.apply_ne_top i₀)) _
  have hf₁ : 0 < f i₁ := Real.rpow_pos_of_pos (ENNReal.toReal_pos hpi₁.ne' (π.apply_ne_top i₁)) _
  have hpair_le : f i₀ + f i₁ ≤ S := by
    classical
    have hsum_pair := hf_sum.sum_le_tsum ({i₀, i₁} : Finset I) (fun _ _ ↦ hf_nn _)
    rwa [Finset.sum_pair hne, hS_eq] at hsum_pair
  have hf_pow : ∀ {x : ℝ}, 0 < x → x ^ p = x * x ^ (p - 1) := fun {x} hx ↦ by
    nth_rw 1 [show p = 1 + (p - 1) by ring]; rw [Real.rpow_add hx, Real.rpow_one]
  let g : I → ℝ := fun i ↦ (f i) ^ p; let h : I → ℝ := fun i ↦ f i * S ^ (p - 1)
  have hg_eq : ∀ i : I, g i = (π i).toReal ^ (p ^ (n + 1)) := fun i ↦ by
    dsimp only [g, f]; rw [← Real.rpow_mul ENNReal.toReal_nonneg, pow_succ]
  have hg_le : ∀ i : I, g i ≤ h i := fun i ↦ by
    dsimp only [g, h]
    rcases eq_or_lt_of_le (hf_nn i) with h0 | hpos
    · simp [← h0, Real.zero_rpow (zero_lt_one.trans hp).ne']
    · have hi_le : f i ≤ S := hS_eq ▸ hf_sum.le_tsum i (fun _ _ ↦ hf_nn _)
      rw [hf_pow hpos]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hf_nn i) hi_le (sub_nonneg.mpr hp.le))
        (hf_nn i)
  have hg_lt : g i₀ < h i₀ := by
    dsimp only [g, h]; rw [hf_pow hf₀]
    exact mul_lt_mul_of_pos_left
      (Real.rpow_lt_rpow (hf_nn i₀) (by linarith) (sub_pos.mpr hp)) hf₀
  have hg_fun : g = fun i : I ↦ (π i).toReal ^ (p ^ (n + 1)) := funext hg_eq
  have hg_sum : Summable g := hg_fun ▸ summable_rpow_toReal π (one_le_pow₀ hp.le (n := n + 1))
  have htsum_lt := Summable.tsum_lt_tsum hg_le hg_lt hg_sum (hf_sum.mul_right (S ^ (p - 1)))
  have hrhs : ∑' i : I, h i = S ^ p := by
    dsimp only [h]; rw [tsum_mul_right, hS_eq, ← hf_pow hS_pos]
  rw [renyiOrderSum_def, powerSum_def]
  simpa only [hg_eq, hrhs] using htsum_lt

private lemma productET_tail_props {π : PMF I} (hπ : IsNonDegenerate π) {p : ℝ} (hp : 1 < p) :
    Multipliable (fun n : ℕ ↦
      (1 - (renyiOrderSum π p (n + 2)) ^ p) / (1 - renyiOrderSum π p (n + 2))) ∧
    1 ≤ ∏' n : ℕ,
      (1 - (renyiOrderSum π p (n + 2)) ^ p) / (1 - renyiOrderSum π p (n + 2)) := by
  have hlog : Summable (fun n : ℕ ↦
      Real.log ((1 - (renyiOrderSum π p (n + 2)) ^ p) / (1 - renyiOrderSum π p (n + 2)))) :=
    (summable_nat_add_iff 1).mpr (summable_log_productET_factor hπ hp)
  have hshift := Real.multipliable_of_summable_log
    (fun n ↦ factor_renyiOrderSum_pos π hπ hp (n + 1)) hlog
  refine ⟨hshift, ge_of_tendsto hshift.tendsto_prod_tprod_nat (Eventually.of_forall fun _ ↦ ?_)⟩
  exact Finset.one_le_prod₀ fun n _ ↦ factor_renyiOrderSum_ge_one π hπ hp (n + 1)

/-- Multipliability of the inverse tail product `∏' n, (1 - U_{n+2}) / (1 - U_{n+2}^p)` in the
proof of `\label{thm:ET-renyi}`. -/
theorem multipliable_productET_tail_inv {π : PMF I} (hπ : IsNonDegenerate π) {p : ℝ}
    (hp : 1 < p) :
    Multipliable (fun n : ℕ ↦
      (1 - renyiOrderSum π p (n + 2)) / (1 - (renyiOrderSum π p (n + 2)) ^ p)) := by
  obtain ⟨hshift, hge1⟩ := productET_tail_props hπ hp
  exact (hshift.inv₀ (zero_lt_one.trans_le hge1).ne').congr fun _ ↦ inv_div _ _

/-- Exact factorization identity from the proof of `\label{thm:ET-renyi}`:
`p / (1 - U_1) = productET π p * (1 - U_1^p)⁻¹ * ∏' n, (1 - U_{n+2}) / (1 - U_{n+2}^p)`. -/
theorem simpleApprox_eq_productET_mul_corrections {π : PMF I} (hπ : IsNonDegenerate π) {p : ℝ}
    (hp : 1 < p) :
    p / (1 - renyiOrderSum π p 1) =
      productET π p * (1 - (renyiOrderSum π p 1) ^ p)⁻¹ *
        ∏' n : ℕ, (1 - renyiOrderSum π p (n + 2)) / (1 - (renyiOrderSum π p (n + 2)) ^ p) := by
  obtain ⟨hshift, hge1⟩ := productET_tail_props hπ hp
  set T := ∏' n : ℕ, (1 - (renyiOrderSum π p (n + 2)) ^ p) / (1 - renyiOrderSum π p (n + 2))
  have hT_ne : T ≠ 0 := (zero_lt_one.trans_le hge1).ne'
  have htail_inv : (∏' n : ℕ,
      (1 - renyiOrderSum π p (n + 2)) / (1 - (renyiOrderSum π p (n + 2)) ^ p)) = T⁻¹ :=
    (tprod_congr fun _ ↦ (inv_div _ _).symm).trans (hshift.tprod_inv₀ hT_ne)
  have hsplit : productET π p =
      p * (((1 - (renyiOrderSum π p 1) ^ p) / (1 - renyiOrderSum π p 1)) * T) := by
    rw [productET_def, tprod_eq_zero_mul' (f := fun n ↦
      (1 - (renyiOrderSum π p (n + 1)) ^ p) / (1 - renyiOrderSum π p (n + 1))) hshift]
  set U1 := renyiOrderSum π p 1
  have h1 : 1 - U1 ≠ 0 := sub_ne_zero.mpr (renyiOrderSum_lt_one hπ hp le_rfl).ne'
  have hU1p_lt : U1 ^ p < 1 :=
    Real.rpow_lt_one (renyiOrderSum_pos π hp.le 1).le (renyiOrderSum_lt_one hπ hp le_rfl)
      (zero_lt_one.trans hp)
  have h2 : 1 - U1 ^ p ≠ 0 := sub_ne_zero.mpr hU1p_lt.ne'
  rw [htail_inv, hsplit]
  calc p / (1 - U1)
      = p * ((1 - U1 ^ p) / (1 - U1)) * (1 - U1 ^ p)⁻¹ * (T * T⁻¹) := by
          rw [mul_inv_cancel₀ hT_ne, mul_one]; field_simp
    _ = p * (((1 - U1 ^ p) / (1 - U1)) * T) * (1 - U1 ^ p)⁻¹ * T⁻¹ := by ring

private lemma tendsto_renyiOrderSum_one_atTop {π : PMF I} (hπ : IsNonDegenerate π) :
    Tendsto (fun p : ℝ ↦ renyiOrderSum π p 1) atTop (𝓝 0) := by
  have h0 : Tendsto (fun p : ℝ ↦ (⨆ i : I, (π i).toReal) ^ (p - 1)) atTop (𝓝 0) := by
    simpa using tendsto_rpow_mul_iSup_sub_one hπ 0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0 ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with p hp; exact (renyiOrderSum_pos π hp 1).le
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with p hp; exact renyiOrderSum_le_max π hp

private lemma tendsto_renyiOrderSum_one_pow_atTop {π : PMF I} (hπ : IsNonDegenerate π) :
    Tendsto (fun p : ℝ ↦ (renyiOrderSum π p 1) ^ p) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_renyiOrderSum_one_atTop hπ) ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with p hp
    exact Real.rpow_nonneg (renyiOrderSum_pos π hp 1).le p
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with p hp
    simpa using Real.rpow_le_rpow_of_exponent_ge (renyiOrderSum_pos π hp.le 1)
      (renyiOrderSum_lt_one hπ hp le_rfl).le hp.le

/-- First correction factor `(1 - U_1(π)^p)⁻¹ → 1` as `p → ∞`. -/
theorem tendsto_one_sub_renyiOrderSum_pow_inv {π : PMF I} (hπ : IsNonDegenerate π) :
    Tendsto (fun p : ℝ ↦ (1 - (renyiOrderSum π p 1) ^ p)⁻¹) atTop (𝓝 1) := by
  have hsub : Tendsto (fun p : ℝ ↦ 1 - (renyiOrderSum π p 1) ^ p) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_renyiOrderSum_one_pow_atTop hπ)
  simpa using hsub.inv₀ one_ne_zero

/-- Second correction factor `∏' n, (1 - U_{n+2}(π)) / (1 - U_{n+2}(π)^p) → 1` as `p → ∞`. -/
theorem tendsto_productET_tail_inv {π : PMF I} (hπ : IsNonDegenerate π) :
    Tendsto (fun p : ℝ ↦
      ∏' n : ℕ, (1 - renyiOrderSum π p (n + 2)) / (1 - (renyiOrderSum π p (n + 2)) ^ p))
      atTop (𝓝 1) := by
  have hnum : Tendsto (fun p : ℝ ↦
      (1 - (renyiOrderSum π p 1) ^ p) / (1 - renyiOrderSum π p 1)) atTop (𝓝 1) := by
    conv_rhs => rw [← div_one (1 : ℝ), ← sub_zero (1 : ℝ)]
    exact (((tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_renyiOrderSum_one_pow_atTop hπ)).div ((tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_renyiOrderSum_one_atTop hπ)) (sub_ne_zero.mpr one_ne_zero)).congr fun _ ↦ rfl
  have hratio : Tendsto (fun p : ℝ ↦
      ((1 - (renyiOrderSum π p 1) ^ p) / (1 - renyiOrderSum π p 1)) / (productET π p / p))
      atTop (𝓝 1) := by
    conv_rhs => rw [← div_one (1 : ℝ)]
    exact (hnum.div (tendsto_productET_div_atTop hπ) one_ne_zero).congr fun _ ↦ rfl
  refine hratio.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with p hp
  have hp_ne : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have hU1_lt := renyiOrderSum_lt_one hπ hp le_rfl
  have hU1p_lt : (renyiOrderSum π p 1) ^ p < 1 :=
    Real.rpow_lt_one (renyiOrderSum_pos π hp.le 1).le hU1_lt (zero_lt_one.trans hp)
  have h1 : 1 - renyiOrderSum π p 1 ≠ 0 := sub_ne_zero.mpr hU1_lt.ne'
  have h2 : 1 - (renyiOrderSum π p 1) ^ p ≠ 0 := sub_ne_zero.mpr hU1p_lt.ne'
  have hprod_ne : productET π p ≠ 0 := ((zero_lt_one.trans hp).trans (lt_productET hπ hp)).ne'
  have hfac := simpleApprox_eq_productET_mul_corrections hπ hp
  set U1 := renyiOrderSum π p 1
  set E := productET π p
  set P := ∏' n : ℕ, (1 - renyiOrderSum π p (n + 2)) / (1 - (renyiOrderSum π p (n + 2)) ^ p)
  change p / (1 - U1) = E * (1 - U1 ^ p)⁻¹ * P at hfac
  change (1 - U1 ^ p) / (1 - U1) / (E / p) = P
  calc (1 - U1 ^ p) / (1 - U1) / (E / p)
      = (p / (1 - U1)) * (1 - U1 ^ p) / E := by field_simp
    _ = (E * (1 - U1 ^ p)⁻¹ * P) * (1 - U1 ^ p) / E := by rw [hfac]
    _ = P := by field_simp

/-- Finite telescoping identity from the proof of `\label{thm:ET-renyi}` (L710–712). -/
theorem telescoping_productET_partial (π : PMF I) (p : ℝ) (h1 : 1 - renyiOrderSum π p 1 ≠ 0)
    (N : ℕ) :
    (1 - renyiOrderSum π p 1) * ∏ n ∈ Finset.range (N + 1),
        (1 - (renyiOrderSum π p (n + 1)) ^ p) / (1 - renyiOrderSum π p (n + 1)) =
      (1 - (renyiOrderSum π p (N + 1)) ^ p) * ∏ n ∈ Finset.range N,
        (1 - (renyiOrderSum π p (n + 1)) ^ p) / (1 - renyiOrderSum π p (n + 2)) := by
  induction N with
  | zero =>
    simp only [zero_add, Finset.prod_range_one, Finset.prod_range_zero, mul_one]
    exact mul_div_cancel₀ _ h1
  | succ N ih =>
    rw [Finset.prod_range_succ, ← mul_assoc, ih, Finset.prod_range_succ (f := fun n ↦
      (1 - (renyiOrderSum π p (n + 1)) ^ p) / (1 - renyiOrderSum π p (n + 2)))]
    ring

/-- Multipliability of the strict-sub-1 telescoping product `∏' n, (1 - U_{n+1}^p) / (1 - U_{n+2})`
in the proof of `\label{thm:ET-renyi}`. -/
theorem multipliable_telescoping_ratio {π : PMF I} (hπ : IsNonDegenerate π) {p : ℝ} (hp : 1 < p) :
    Multipliable (fun n : ℕ ↦
      (1 - (renyiOrderSum π p (n + 1)) ^ p) / (1 - renyiOrderSum π p (n + 2))) := by
  let a : ℕ → ℝ := fun n ↦
    (1 - (renyiOrderSum π p (n + 1)) ^ p) / (1 - renyiOrderSum π p (n + 2)) - 1
  have hU1 := renyiOrderSum_lt_one hπ hp le_rfl
  have hneg_sum : Summable (fun n ↦ -a n) := by
    refine Summable.of_nonneg_of_le (fun n ↦ ?_) (fun n ↦ ?_)
      ((summable_renyiOrderSum_succ hπ hp).div_const (1 - renyiOrderSum π p 1))
    · have hlt := renyiOrderSum_succ_lt_pow hπ hp (n + 1)
      have h12 : 0 < 1 - renyiOrderSum π p (n + 2) :=
        sub_pos.mpr (renyiOrderSum_lt_one hπ hp (Nat.le_add_left 1 (n + 1)))
      dsimp only [a]; rw [neg_nonneg, sub_nonpos, div_le_one h12]; linarith
    · have h12 : 0 < 1 - renyiOrderSum π p (n + 2) :=
        sub_pos.mpr (renyiOrderSum_lt_one hπ hp (Nat.le_add_left 1 (n + 1)))
      have hu2_le : renyiOrderSum π p (n + 2) ≤ renyiOrderSum π p 1 := by
        simpa using (renyiOrderSum_le_pow_pow π hp.le (n + 1)).trans
          (Real.rpow_le_rpow_of_exponent_ge (renyiOrderSum_pos π hp.le 1) hU1.le
            (one_le_pow₀ hp.le))
      have hdiff : -a n =
          ((renyiOrderSum π p (n + 1)) ^ p - renyiOrderSum π p (n + 2)) /
            (1 - renyiOrderSum π p (n + 2)) := by
        dsimp only [a]; field_simp [h12.ne']; ring
      have hpow_le : (renyiOrderSum π p (n + 1)) ^ p ≤ renyiOrderSum π p (n + 1) := by
        simpa using Real.rpow_le_rpow_of_exponent_ge (renyiOrderSum_pos π hp.le (n + 1))
          (renyiOrderSum_lt_one hπ hp (Nat.le_add_left 1 n)).le hp.le
      rw [hdiff]
      calc ((renyiOrderSum π p (n + 1)) ^ p - renyiOrderSum π p (n + 2)) /
            (1 - renyiOrderSum π p (n + 2))
          ≤ renyiOrderSum π p (n + 1) / (1 - renyiOrderSum π p (n + 2)) :=
            div_le_div_of_nonneg_right (by linarith [(renyiOrderSum_pos π hp.le (n + 2)).le]) h12.le
        _ ≤ renyiOrderSum π p (n + 1) / (1 - renyiOrderSum π p 1) :=
            div_le_div_of_nonneg_left (renyiOrderSum_pos π hp.le (n + 1)).le
              (sub_pos.mpr hU1) (by linarith)
  have hsum : Summable a := by simpa using hneg_sum.neg
  simpa [a] using Real.multipliable_one_add_of_summable hsum

/-- Ratio identity from `\label{thm:ET-renyi}` (L715):
`productET π p / (p / (1 - U_1)) = ∏' n, (1 - U_{n+1}^p) / (1 - U_{n+2})`. -/
theorem productET_div_simpleApprox_eq_tprod {π : PMF I} (hπ : IsNonDegenerate π) {p : ℝ}
    (hp : 1 < p) :
    productET π p / (p / (1 - renyiOrderSum π p 1)) =
      ∏' n : ℕ, (1 - (renyiOrderSum π p (n + 1)) ^ p) / (1 - renyiOrderSum π p (n + 2)) := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have h1 : 1 - renyiOrderSum π p 1 ≠ 0 := sub_ne_zero.mpr (renyiOrderSum_lt_one hπ hp le_rfl).ne'
  have hprod : Tendsto (fun N : ℕ ↦ ∏ n ∈ Finset.range (N + 1),
      (1 - (renyiOrderSum π p (n + 1)) ^ p) / (1 - renyiOrderSum π p (n + 1)))
      atTop (𝓝 (productET π p / p)) := by
    rw [productET_def, mul_div_cancel_left₀ _ hp_pos.ne']
    exact (multipliable_productET hπ hp).tendsto_prod_tprod_nat.comp (tendsto_add_atTop_nat 1)
  have hlhs_tend :=
    ((tendsto_const_nhds (x := 1 - renyiOrderSum π p 1)).mul hprod).congr fun _ ↦ rfl
  have hUp_0 : Tendsto (fun N : ℕ ↦ (renyiOrderSum π p (N + 1)) ^ p) atTop (𝓝 0) := by
    rw [← Real.zero_rpow hp_pos.ne']
    exact (Real.continuousAt_rpow_const 0 p (Or.inr hp_pos.le)).tendsto.comp
      (summable_renyiOrderSum_succ hπ hp).tendsto_atTop_zero
  have hrhs_tend : Tendsto (fun N : ℕ ↦ (1 - (renyiOrderSum π p (N + 1)) ^ p) *
      ∏ n ∈ Finset.range N, (1 - (renyiOrderSum π p (n + 1)) ^ p) / (1 - renyiOrderSum π p (n + 2)))
      atTop (𝓝 (∏' n : ℕ,
        (1 - (renyiOrderSum π p (n + 1)) ^ p) / (1 - renyiOrderSum π p (n + 2)))) := by
    simpa only [sub_zero, one_mul] using ((tendsto_const_nhds (x := (1 : ℝ))).sub hUp_0).mul
      (multipliable_telescoping_ratio hπ hp).tendsto_prod_tprod_nat
  have heq_seq : (fun N : ℕ ↦ (1 - renyiOrderSum π p 1) * ∏ n ∈ Finset.range (N + 1),
        (1 - (renyiOrderSum π p (n + 1)) ^ p) / (1 - renyiOrderSum π p (n + 1))) =
      fun N : ℕ ↦ (1 - (renyiOrderSum π p (N + 1)) ^ p) * ∏ n ∈ Finset.range N,
        (1 - (renyiOrderSum π p (n + 1)) ^ p) / (1 - renyiOrderSum π p (n + 2)) :=
    funext (telescoping_productET_partial π p h1)
  have hlim := tendsto_nhds_unique (heq_seq ▸ hlhs_tend) hrhs_tend
  rw [← hlim]; field_simp

/-- Strict overestimation of the first-order renewal formula:
`productET π p < p / (1 - U_1(π))` for every `1 < p` and non-degenerate `π`. -/
theorem productET_lt_simpleApprox {π : PMF I} (hπ : IsNonDegenerate π) {p : ℝ} (hp : 1 < p) :
    productET π p < p / (1 - renyiOrderSum π p 1) := by
  let a : ℕ → ℝ := fun n ↦
    (1 - (renyiOrderSum π p (n + 1)) ^ p) / (1 - renyiOrderSum π p (n + 2))
  have ha_pos : ∀ n : ℕ, 0 < a n := fun n ↦ div_pos
    (sub_pos.mpr (Real.rpow_lt_one (renyiOrderSum_pos π hp.le (n + 1)).le
      (renyiOrderSum_lt_one hπ hp (Nat.le_add_left 1 n)) (zero_lt_one.trans hp)))
    (sub_pos.mpr (renyiOrderSum_lt_one hπ hp (Nat.le_add_left 1 (n + 1))))
  have ha_lt : ∀ n : ℕ, a n < 1 := fun n ↦
    (div_lt_one (sub_pos.mpr (renyiOrderSum_lt_one hπ hp (Nat.le_add_left 1 (n + 1))))).mpr
      (by linarith [renyiOrderSum_succ_lt_pow hπ hp (n + 1)])
  have hle_a0 : ∀ N : ℕ, ∏ n ∈ Finset.range (N + 1), a n ≤ a 0 := fun N ↦ by
    rw [Finset.prod_range_succ']
    exact mul_le_of_le_one_left (ha_pos 0).le
      (Finset.prod_le_one₀ (fun n _ ↦ (ha_pos _).le) fun n _ ↦ (ha_lt _).le)
  have htprod_lt : (∏' n : ℕ, a n) < 1 := by
    have htend : Tendsto (fun N : ℕ ↦ ∏ n ∈ Finset.range (N + 1), a n) atTop (𝓝 (∏' n : ℕ, a n)) :=
      (multipliable_telescoping_ratio hπ hp).tendsto_prod_tprod_nat.comp (tendsto_add_atTop_nat 1)
    exact (le_of_tendsto htend (Eventually.of_forall hle_a0)).trans_lt (ha_lt 0)
  rw [← productET_div_simpleApprox_eq_tprod hπ hp] at htprod_lt
  exact (div_lt_one (div_pos (zero_lt_one.trans hp)
    (sub_pos.mpr (renyiOrderSum_lt_one hπ hp le_rfl)))).mp htprod_lt

/-- Prime-modulus strict overestimation:
`expectedHittingTime p π < p / (1 - exp ((1 - p) * H_p(π)))`. -/
theorem expectedHittingTime_lt_simpleApprox [Countable I] [MeasurableSpace I]
    [DiscreteMeasurableSpace I] {p : ℕ} [hp : Fact p.Prime] {π : PMF I}
    (hπ : IsNonDegenerate π) :
    expectedHittingTime p π <
      (p : ℝ) / (1 - Real.exp ((1 - (p : ℝ)) * (renyiEntropy (p : ℝ≥0∞) π).toReal)) := by
  rw [thm_ET hπ, ← renyiOrderSum_one_eq_exp_renyiEntropy_nat π hp.out.one_lt]
  exact productET_lt_simpleApprox hπ (by exact_mod_cast hp.out.one_lt)

/-- **Rényi entropy reading and strict overestimation:**
for prime `p` and non-degenerate `π : PMF I`,
1. `U_1(π) = exp ((1 - p) * H_p(π))`,
2. `E(T) = productET π p = p * ∏' n, (1 - U_{n+1}^p) / (1 - U_{n+1})`,
3. `p / (1 - U_1) = E(T) * (1 - U_1^p)⁻¹ * ∏' n, (1 - U_{n+2}) / (1 - U_{n+2}^p)`, and
4. `E(T) < p / (1 - exp ((1 - p) * H_p(π)))` strictly. -/
theorem thm_ET_renyi [Countable I] [MeasurableSpace I] [DiscreteMeasurableSpace I]
    {p : ℕ} [hp : Fact p.Prime] {π : PMF I} (hπ : IsNonDegenerate π) :
    renyiOrderSum π (p : ℝ) 1 =
        Real.exp ((1 - (p : ℝ)) * (renyiEntropy (p : ℝ≥0∞) π).toReal) ∧
      expectedHittingTime p π = productET π (p : ℝ) ∧
      (p : ℝ) / (1 - renyiOrderSum π (p : ℝ) 1) =
        expectedHittingTime p π * (1 - (renyiOrderSum π (p : ℝ) 1) ^ (p : ℝ))⁻¹ *
          ∏' n : ℕ, (1 - renyiOrderSum π (p : ℝ) (n + 2)) /
            (1 - (renyiOrderSum π (p : ℝ) (n + 2)) ^ (p : ℝ)) ∧
      expectedHittingTime p π <
        (p : ℝ) / (1 - Real.exp ((1 - (p : ℝ)) * (renyiEntropy (p : ℝ≥0∞) π).toReal)) := by
  refine ⟨renyiOrderSum_one_eq_exp_renyiEntropy_nat π hp.out.one_lt, thm_ET hπ, ?_,
    expectedHittingTime_lt_simpleApprox hπ⟩
  rw [thm_ET hπ]
  exact simpleApprox_eq_productET_mul_corrections hπ (by exact_mod_cast hp.out.one_lt)

end TheoremETRenyi

/-! ### Monotonicity, Schur-convexity, binary vs `Fin 3`, and blowup -/

section MonotonicityProp

variable {I : Type*}

/-- Uniform-alphabet limit `productET (PMF.uniformFintype (Fin (N + 2))) p → p` as `N → ∞`
(`\label{prop:ET-monotone}`(a)). -/
theorem tendsto_productET_uniform_atTop_card {p : ℝ} (hp : 1 < p) :
    Tendsto (fun N : ℕ ↦ productET (PMF.uniformFintype (Fin (N + 2))) p) atTop (𝓝 p) := by
  have hpow : Tendsto (fun N : ℕ ↦ ((N + 2 : ℕ) : ℝ) ^ (1 - p)) atTop (𝓝 0) := by
    simp_rw [show 1 - p = -(p - 1) by ring]
    exact (tendsto_rpow_neg_atTop (sub_pos.mpr hp)).comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2))
  have happrox : Tendsto (fun N : ℕ ↦ p / (1 - ((N + 2 : ℕ) : ℝ) ^ (1 - p))) atTop (𝓝 p) := by
    conv_rhs => rw [← div_one p, ← sub_zero (1 : ℝ)]
    exact ((tendsto_const_nhds (x := p)).div ((tendsto_const_nhds (x := (1 : ℝ))).sub hpow)
      (sub_ne_zero.mpr one_ne_zero)).congr fun _ ↦ rfl
  have hmul := (tendsto_productET_uniform_div_simpleApprox_card hp).mul happrox
  rw [one_mul] at hmul
  refine hmul.congr' ?_
  filter_upwards [hpow.eventually (Iio_mem_nhds one_pos)] with N hN
  exact div_mul_cancel₀ _ (div_ne_zero (zero_lt_one.trans hp).ne' (by linarith))

/-- Prime-modulus uniform-alphabet limit `expectedHittingTime p (uniformFintype (Fin (N + 2))) → p`
as `N → ∞` (`\label{prop:ET-monotone}`(a)). -/
theorem tendsto_expectedHittingTime_uniform_atTop_card {p : ℕ} [hp : Fact p.Prime] :
    Tendsto (fun N : ℕ ↦ expectedHittingTime p (PMF.uniformFintype (Fin (N + 2))))
      atTop (𝓝 (p : ℝ)) :=
  (tendsto_productET_uniform_atTop_card (p := (p : ℝ))
    (by exact_mod_cast hp.out.one_lt)).congr fun N ↦
    (thm_ET (isNonDegenerate_uniformFintype (I := Fin (N + 2)) (by simp))).symm

/-- Construct a `PMF (Fin n)` from a point `x : Fin n → ℝ` on the probability simplex. -/
noncomputable def pmfOfSimplex {n : ℕ} (x : Fin n → ℝ) (hx₀ : ∀ i, 0 ≤ x i)
    (hx₁ : ∑ i, x i = 1) : PMF (Fin n) :=
  PMF.ofFintype (fun i ↦ ENNReal.ofReal (x i))
    (by rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hx₀ i, hx₁, ENNReal.ofReal_one])

/-- Evaluation of `pmfOfSimplex` at index `i`. -/
@[simp, grind =] lemma pmfOfSimplex_apply {n : ℕ} (x : Fin n → ℝ) (hx₀ : ∀ i, 0 ≤ x i)
    (hx₁ : ∑ i, x i = 1) (i : Fin n) :
    pmfOfSimplex x hx₀ hx₁ i = ENNReal.ofReal (x i) := by rw [pmfOfSimplex, PMF.ofFintype_apply]

/-- Real-valued mass `(pmfOfSimplex x hx₀ hx₁ i).toReal = x i`. -/
lemma toReal_pmfOfSimplex_apply {n : ℕ} (x : Fin n → ℝ) (hx₀ : ∀ i, 0 ≤ x i)
    (hx₁ : ∑ i, x i = 1) (i : Fin n) :
    (pmfOfSimplex x hx₀ hx₁ i).toReal = x i :=
  ENNReal.toReal_ofReal (hx₀ i)

/-- `pmfOfSimplex x hx₀ hx₁` is non-degenerate iff every coordinate is strictly less than `1`. -/
lemma isNonDegenerate_pmfOfSimplex_iff {n : ℕ} (x : Fin n → ℝ) (hx₀ : ∀ i, 0 ≤ x i)
    (hx₁ : ∑ i, x i = 1) :
    IsNonDegenerate (pmfOfSimplex x hx₀ hx₁) ↔ ∀ i, x i < 1 := by
  rw [isNonDegenerate_def]
  refine forall_congr' fun i ↦ ?_
  rw [pmfOfSimplex_apply, ← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff one_pos]

/-- `renyiOrderSum` of `pmfOfSimplex` as a finite coordinate sum. -/
lemma renyiOrderSum_pmfOfSimplex {n : ℕ} (x : Fin n → ℝ) (hx₀ : ∀ i, 0 ≤ x i)
    (hx₁ : ∑ i, x i = 1) (p : ℝ) (k : ℕ) :
    renyiOrderSum (pmfOfSimplex x hx₀ hx₁) p k = ∑ i : Fin n, (x i) ^ (p ^ k) := by
  rw [renyiOrderSum_def, powerSum_def, tsum_fintype]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [toReal_pmfOfSimplex_apply]

/-- `productET` of `pmfOfSimplex` as a product over finite coordinate sums. -/
lemma productET_pmfOfSimplex {n : ℕ} (x : Fin n → ℝ) (hx₀ : ∀ i, 0 ≤ x i)
    (hx₁ : ∑ i, x i = 1) (p : ℝ) :
    productET (pmfOfSimplex x hx₀ hx₁) p =
      p * ∏' k : ℕ,
        (1 - (∑ i : Fin n, (x i) ^ (p ^ (k + 1))) ^ p) /
          (1 - ∑ i : Fin n, (x i) ^ (p ^ (k + 1))) := by
  rw [productET_def]; congr 1; exact tprod_congr fun k ↦ by rw [renyiOrderSum_pmfOfSimplex]

/-- Non-degenerate probability simplex `{x : Fin n → ℝ | (∀ i, 0 ≤ x i ∧ x i < 1) ∧ ∑ i, x i = 1}`
excluding degenerate vertices where `1 - U_k(x) = 0`. -/
def nondegenerateSimplex (n : ℕ) : Set (Fin n → ℝ) :=
  {x : Fin n → ℝ | (∀ i, 0 ≤ x i ∧ x i < 1) ∧ ∑ i, x i = 1}

/-- Definitional unfolding of `nondegenerateSimplex`. -/
lemma nondegenerateSimplex_def (n : ℕ) (x : Fin n → ℝ) :
    x ∈ nondegenerateSimplex n ↔ (∀ i, 0 ≤ x i ∧ x i < 1) ∧ ∑ i, x i = 1 := Iff.rfl

/-- Membership characterization for `nondegenerateSimplex`. -/
@[simp, grind =] lemma mem_nondegenerateSimplex (n : ℕ) (x : Fin n → ℝ) :
    x ∈ nondegenerateSimplex n ↔ (∀ i, 0 ≤ x i ∧ x i < 1) ∧ ∑ i, x i = 1 := Iff.rfl

/-- **Schur-convexity of `log (productET)` on `nondegenerateSimplex n`**
(`\label{prop:ET-monotone}`(b)). -/
theorem isSchurConvexOn_log_productET_simplex (n : ℕ) {p : ℝ} (hp : 1 < p) :
    TauCeti.IsSchurConvexOn (nondegenerateSimplex n) (fun x ↦ Real.log (p * ∏' k : ℕ,
      (1 - (∑ i : Fin n, (x i) ^ (p ^ (k + 1))) ^ p) /
        (1 - ∑ i : Fin n, (x i) ^ (p ^ (k + 1))))) := by
  let U : ℕ → (Fin n → ℝ) → ℝ := fun k x ↦ ∑ i : Fin n, (x i) ^ (p ^ (k + 1))
  have hU_schur : ∀ k : ℕ, TauCeti.IsSchurConvexOn (nondegenerateSimplex n) (U k) := fun k ↦
    (convexOn_rpow (one_le_pow₀ hp.le)).isSchurConvexOn_sum.mono fun _ hx i ↦ (hx.1 i).1
  have hU_maps : ∀ k : ℕ, Set.MapsTo (U k) (nondegenerateSimplex n) (Set.Ico 0 1) := by
    intro k x hx
    let π := pmfOfSimplex x (fun i ↦ (hx.1 i).1) hx.2
    have hπ : IsNonDegenerate π := (isNonDegenerate_pmfOfSimplex_iff _ _ _).mpr fun i ↦ (hx.1 i).2
    dsimp only [U]; rw [← renyiOrderSum_pmfOfSimplex x (fun i ↦ (hx.1 i).1) hx.2 p (k + 1)]
    exact ⟨(renyiOrderSum_pos π hp.le (k + 1)).le, renyiOrderSum_lt_one hπ hp (Nat.le_add_left 1 k)⟩
  have hlogg_mono : MonotoneOn (fun u : ℝ ↦ Real.log ((1 - u ^ p) / (1 - u))) (Set.Ico 0 1) :=
    fun u hu v hv huv ↦ Real.log_le_log (lt_of_lt_of_le zero_lt_one (factor_ge_one hp hu.1 hu.2))
      ((factor_strictMonoOn hp).monotoneOn hu hv huv)
  have hterm_schur : ∀ k : ℕ, TauCeti.IsSchurConvexOn (nondegenerateSimplex n)
      (fun x ↦ Real.log ((1 - (U k x) ^ p) / (1 - U k x))) := fun k ↦
    (hU_schur k).comp_monotoneOn hlogg_mono (hU_maps k)
  have hpartial : ∀ N : ℕ, TauCeti.IsSchurConvexOn (nondegenerateSimplex n)
      (fun x ↦ Real.log p + ∑ k ∈ Finset.range N,
        Real.log ((1 - (U k x) ^ p) / (1 - U k x))) := by
    intro N; induction N with
    | zero => simpa using TauCeti.isSchurConvexOn_const (nondegenerateSimplex n) (Real.log p)
    | succ N ih =>
      rw [TauCeti.isSchurConvexOn_iff]; intro x hx y hy hxy
      have hadd := TauCeti.isSchurConvexOn_iff.mp (ih.add (hterm_schur N)) hx hy hxy
      dsimp only [Pi.add_apply] at hadd; simp_rw [Finset.sum_range_succ, ← add_assoc]; exact hadd
  have h_tend : ∀ {z : Fin n → ℝ} (hz : z ∈ nondegenerateSimplex n),
      Tendsto (fun N : ℕ ↦ Real.log p + ∑ k ∈ Finset.range N,
        Real.log ((1 - (U k z) ^ p) / (1 - U k z)))
        atTop (𝓝 (Real.log (productET (pmfOfSimplex z (fun i ↦ (hz.1 i).1) hz.2) p))) := by
    intro z hz
    have hπz : IsNonDegenerate (pmfOfSimplex z (fun i ↦ (hz.1 i).1) hz.2) :=
      (isNonDegenerate_pmfOfSimplex_iff _ _ _).mpr fun i ↦ (hz.1 i).2
    rw [log_productET_eq hπz hp]
    simp_rw [U, ← renyiOrderSum_pmfOfSimplex z (fun i ↦ (hz.1 i).1) hz.2 p]
    exact ((tendsto_const_nhds (x := Real.log p)).add
      (summable_log_productET_factor hπz hp).tendsto_sum_tsum_nat).congr fun _ ↦ rfl
  rw [TauCeti.isSchurConvexOn_iff]
  intro x hx y hy hxy
  rw [← productET_pmfOfSimplex x (fun i ↦ (hx.1 i).1) hx.2 p,
    ← productET_pmfOfSimplex y (fun i ↦ (hy.1 i).1) hy.2 p]
  exact le_of_tendsto_of_tendsto (h_tend hx) (h_tend hy)
    (Eventually.of_forall fun N ↦ TauCeti.isSchurConvexOn_iff.mp (hpartial N) hx hy hxy)

/-- **Schur-convexity of `productET` on `nondegenerateSimplex n`**
(`\label{prop:ET-monotone}`(b)). -/
theorem isSchurConvexOn_productET_simplex (n : ℕ) {p : ℝ} (hp : 1 < p) :
    TauCeti.IsSchurConvexOn (nondegenerateSimplex n) (fun x ↦ p * ∏' k : ℕ,
      (1 - (∑ i : Fin n, (x i) ^ (p ^ (k + 1))) ^ p) /
        (1 - ∑ i : Fin n, (x i) ^ (p ^ (k + 1)))) := by
  rw [TauCeti.isSchurConvexOn_iff]
  intro x hx y hy hxy
  have hπx : IsNonDegenerate (pmfOfSimplex x (fun i ↦ (hx.1 i).1) hx.2) :=
    (isNonDegenerate_pmfOfSimplex_iff _ _ _).mpr fun i ↦ (hx.1 i).2
  have hπy : IsNonDegenerate (pmfOfSimplex y (fun i ↦ (hy.1 i).1) hy.2) :=
    (isNonDegenerate_pmfOfSimplex_iff _ _ _).mpr fun i ↦ (hy.1 i).2
  have hlog := TauCeti.isSchurConvexOn_iff.mp
    (isSchurConvexOn_log_productET_simplex n hp) hx hy hxy
  rw [← productET_pmfOfSimplex x (fun i ↦ (hx.1 i).1) hx.2 p,
    ← productET_pmfOfSimplex y (fun i ↦ (hy.1 i).1) hy.2 p] at hlog ⊢
  exact (Real.log_le_log_iff ((zero_lt_one.trans hp).trans (lt_productET hπx hp))
    ((zero_lt_one.trans hp).trans (lt_productET hπy hp))).mp hlog

private lemma pmfOfSimplex_toReal_eq {n : ℕ} (π : PMF (Fin n)) :
    pmfOfSimplex (fun i ↦ (π i).toReal) (fun _ ↦ ENNReal.toReal_nonneg)
      (by simpa [tsum_fintype] using tsum_toReal_eq_one π) = π := by
  ext i; rw [pmfOfSimplex_apply, ENNReal.ofReal_toReal (π.apply_ne_top i)]

private lemma toReal_mem_nondegenerateSimplex {n : ℕ} {π : PMF (Fin n)} (hπ : IsNonDegenerate π) :
    (fun i ↦ (π i).toReal) ∈ nondegenerateSimplex n := by
  refine ⟨fun i ↦ ⟨ENNReal.toReal_nonneg, ?_⟩, by simpa [tsum_fintype] using tsum_toReal_eq_one π⟩
  simpa using (ENNReal.toReal_lt_toReal (π.apply_ne_top i) ENNReal.one_ne_top).mpr
    ((isNonDegenerate_def π).mp hπ i)

/-- Majorization monotonicity of `productET` for non-degenerate `PMF (Fin n)`
(`\label{prop:ET-monotone}`(b)). -/
theorem productET_le_of_majorizedBy {n : ℕ} {π₁ π₂ : PMF (Fin n)} (hπ₁ : IsNonDegenerate π₁)
    (hπ₂ : IsNonDegenerate π₂) {p : ℝ} (hp : 1 < p)
    (hmaj : TauCeti.MajorizedBy (fun i ↦ (π₁ i).toReal) (fun i ↦ (π₂ i).toReal)) :
    productET π₁ p ≤ productET π₂ p := by
  have h := TauCeti.isSchurConvexOn_iff.mp (isSchurConvexOn_productET_simplex n hp)
    (toReal_mem_nondegenerateSimplex hπ₁) (toReal_mem_nondegenerateSimplex hπ₂) hmaj
  have h1 := productET_pmfOfSimplex (fun i ↦ (π₁ i).toReal) (fun _ ↦ ENNReal.toReal_nonneg)
    (by simpa [tsum_fintype] using tsum_toReal_eq_one π₁) p
  have h2 := productET_pmfOfSimplex (fun i ↦ (π₂ i).toReal) (fun _ ↦ ENNReal.toReal_nonneg)
    (by simpa [tsum_fintype] using tsum_toReal_eq_one π₂) p
  rw [pmfOfSimplex_toReal_eq π₁] at h1; rw [pmfOfSimplex_toReal_eq π₂] at h2; linarith

/-- Majorization monotonicity of `expectedHittingTime` for prime `p` and non-degenerate
`PMF (Fin n)` (`\label{prop:ET-monotone}`(b)). -/
theorem expectedHittingTime_le_of_majorizedBy {n : ℕ} {π₁ π₂ : PMF (Fin n)}
    (hπ₁ : IsNonDegenerate π₁) (hπ₂ : IsNonDegenerate π₂) {p : ℕ} [hp : Fact p.Prime]
    (hmaj : TauCeti.MajorizedBy (fun i ↦ (π₁ i).toReal) (fun i ↦ (π₂ i).toReal)) :
    expectedHittingTime p π₁ ≤ expectedHittingTime p π₂ := by
  rw [thm_ET hπ₁, thm_ET hπ₂]
  exact productET_le_of_majorizedBy hπ₁ hπ₂ (by exact_mod_cast hp.out.one_lt) hmaj

/-- The uniform distribution on `Fin n` is majorized by every distribution on `Fin n`. -/
theorem majorizedBy_uniformFintype {n : ℕ} [Nonempty (Fin n)] (π : PMF (Fin n)) :
    TauCeti.MajorizedBy (fun i ↦ (PMF.uniformFintype (Fin n) i).toReal)
      (fun i ↦ (π i).toReal) := by
  let u : Fin n → ℝ := fun i ↦ (PMF.uniformFintype (Fin n) i).toReal
  let x : Fin n → ℝ := fun i ↦ (π i).toReal
  have hu_const : ∀ i : Fin n, u i = (n : ℝ)⁻¹ := fun i ↦ by simp [u, PMF.uniformFintype_apply]
  have hu_sum : ∑ i : Fin n, u i = 1 := by
    simpa only [u, tsum_fintype] using tsum_toReal_eq_one (PMF.uniformFintype (Fin n))
  have hx_sum : ∑ i : Fin n, x i = 1 := by simpa [tsum_fintype] using tsum_toReal_eq_one π
  rw [TauCeti.majorizedBy_iff_weaklySubmajorizedBy_and_sum_eq]
  refine ⟨TauCeti.weaklySubmajorizedBy_def.mpr fun k ↦ ?_, hu_sum.trans hx_sum.symm⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by simpa using Fintype.card_pos (α := Fin n))
  let y : Fin n → ℝ := TauCeti.decSort x
  have hy_sum : ∑ i : Fin n, y i = 1 := by simpa [y, TauCeti.sum_decSort] using hx_sum
  rw [← TauCeti.prefixSum_min k, ← TauCeti.prefixSum_min k (TauCeti.decSort x)]
  set m : ℕ := min k n; have hm_le : m ≤ n := min_le_right k n
  change TauCeti.prefixSum m (TauCeti.decSort u) ≤ TauCeti.prefixSum m y
  rw [TauCeti.decSort_eq_self_of_antitone (fun _ _ _ ↦ by simp [hu_const])]
  let A : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ i.val < m
  let B : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ ¬ i.val < m
  have hA_card : A.card = m := by
    have hbij : A = Finset.univ.map (Fin.castLEEmb hm_le) := by
      ext i; simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Fin.castLEEmb_apply]
      exact ⟨fun hi ↦ ⟨⟨i, hi⟩, rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.isLt⟩
    rw [hbij, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hB_card : B.card = n - m := by
    have hsplit := (Finset.univ : Finset (Fin n)).card_filter_add_card_filter_not (·.val < m)
    change A.card + B.card = (Finset.univ : Finset (Fin n)).card at hsplit
    rw [hA_card, Finset.card_univ, Fintype.card_fin] at hsplit; omega
  have hsum_AB : (∑ i ∈ A, y i) + (∑ j ∈ B, y j) = 1 := by
    simpa [A, B, hy_sum] using Finset.sum_filter_add_sum_filter_not
      (Finset.univ : Finset (Fin n)) (fun i : Fin n ↦ i.val < m) y
  have hdouble : (m : ℝ) * (∑ j ∈ B, y j) ≤ ((n - m : ℕ) : ℝ) * (∑ i ∈ A, y i) := by
    have hsum_le : ∑ _i ∈ A, ∑ j ∈ B, y j ≤ ∑ i ∈ A, ∑ _j ∈ B, y i :=
      Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun j hj ↦ TauCeti.decSort_antitone x
        (Fin.le_def.mpr (by
          have hi' := (Finset.mem_filter.mp hi).2; have hj' := (Finset.mem_filter.mp hj).2; omega))
    simp only [Finset.sum_const, nsmul_eq_mul, hA_card, hB_card] at hsum_le
    rwa [← Finset.mul_sum] at hsum_le
  rw [Nat.cast_sub hm_le] at hdouble
  have hm_le_nA : (m : ℝ) ≤ (n : ℝ) * (∑ i ∈ A, y i) := by nlinarith
  have hu_pfx : TauCeti.prefixSum m u = (m : ℝ) * (n : ℝ)⁻¹ := by
    rw [TauCeti.prefixSum_def, Finset.sum_congr rfl fun i _ ↦ hu_const i, Finset.sum_const,
      hA_card, nsmul_eq_mul]
  rw [hu_pfx, TauCeti.prefixSum_def]; rwa [mul_inv_le_iff₀ hn_pos, mul_comm]

/-- Uniform distribution minimizes `productET` on `Fin n` (`\label{prop:ET-monotone}`(b)). -/
theorem productET_uniformFintype_le {n : ℕ} [Nonempty (Fin n)] {π : PMF (Fin n)}
    (hπ : IsNonDegenerate π) {p : ℝ} (hp : 1 < p) :
    productET (PMF.uniformFintype (Fin n)) p ≤ productET π p := by
  obtain ⟨i₀, i₁, hne, _, _⟩ := hπ.exists_ne_pos
  exact productET_le_of_majorizedBy
    (isNonDegenerate_uniformFintype (Fintype.one_lt_card_iff.mpr ⟨i₀, i₁, hne⟩))
    hπ hp (majorizedBy_uniformFintype π)

/-- Uniform distribution minimizes `expectedHittingTime` on `Fin n` for prime `p`
(`\label{prop:ET-monotone}`(b)). -/
theorem expectedHittingTime_uniformFintype_le {n : ℕ} [Nonempty (Fin n)] {π : PMF (Fin n)}
    (hπ : IsNonDegenerate π) {p : ℕ} [hp : Fact p.Prime] :
    expectedHittingTime p (PMF.uniformFintype (Fin n)) ≤ expectedHittingTime p π := by
  obtain ⟨i₀, i₁, hne, _, _⟩ := hπ.exists_ne_pos
  have h2 : 2 ≤ Fintype.card (Fin n) := Fintype.one_lt_card_iff.mpr ⟨i₀, i₁, hne⟩
  rw [thm_ET (isNonDegenerate_uniformFintype h2), thm_ET hπ]
  exact productET_uniformFintype_le hπ (by exact_mod_cast hp.out.one_lt)

/-- Binary probability distribution `(a, 1 - a)` on `Fin 2` for `a ∈ [0, 1]`. -/
noncomputable def binaryPMF (a : ℝ) (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1) : PMF (Fin 2) :=
  pmfOfSimplex ![a, 1 - a] (fun i ↦ by fin_cases i <;> dsimp <;> linarith)
    (by simp [Fin.sum_univ_two])

/-- Mass of `binaryPMF` at `0`. -/
@[simp, grind =] lemma toReal_binaryPMF_zero (a : ℝ) (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1) :
    (binaryPMF a ha₀ ha₁ 0).toReal = a := by rw [binaryPMF, toReal_pmfOfSimplex_apply]; rfl

/-- Mass of `binaryPMF` at `1`. -/
@[simp, grind =] lemma toReal_binaryPMF_one (a : ℝ) (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1) :
    (binaryPMF a ha₀ ha₁ 1).toReal = 1 - a := by rw [binaryPMF, toReal_pmfOfSimplex_apply]; rfl

/-- `binaryPMF a` is non-degenerate whenever `0 < a` and `a < 1`. -/
lemma isNonDegenerate_binaryPMF {a : ℝ} (ha₀ : 0 < a) (ha₁ : a < 1) :
    IsNonDegenerate (binaryPMF a ha₀.le ha₁.le) := by
  rw [binaryPMF, isNonDegenerate_pmfOfSimplex_iff]; intro i; fin_cases i <;> dsimp <;> linarith

private lemma binaryPMF_eq_mix {a b : ℝ} (ha : 2⁻¹ ≤ a) (hab : a < b) (hb : b < 1) :
    ∃ (t u : ℝ≥0) (_ : 0 < t) (_ : 0 < u) (htu : t + u = 1),
      (t : ℝ) * b + (u : ℝ) * (1 - b) = a ∧
      binaryPMF a (by linarith) (hab.trans hb).le =
        (binaryPMF b (by linarith) hb.le).mix htu
          (binaryPMF (1 - b) (by linarith) (by linarith)) := by
  have hden : 0 < 2 * b - 1 := by linarith
  let tR : ℝ := (a + b - 1) / (2 * b - 1); let uR : ℝ := (b - a) / (2 * b - 1)
  have htR : 0 < tR := div_pos (by linarith) hden; have huR : 0 < uR := div_pos (by linarith) hden
  let t : ℝ≥0 := ⟨tR, htR.le⟩; let u : ℝ≥0 := ⟨uR, huR.le⟩
  have htuR : tR + uR = 1 := by
    dsimp [tR, uR]; rw [← add_div, show a + b - 1 + (b - a) = 2 * b - 1 by ring, div_self hden.ne']
  have htu : t + u = 1 := NNReal.coe_injective htuR
  have hcomb0 : tR * b + uR * (1 - b) = a := by
    dsimp [tR, uR]; rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div,
      show (a + b - 1) * b + (b - a) * (1 - b) = a * (2 * b - 1) by ring,
      mul_div_cancel_right₀ _ hden.ne']
  have hcomb1 : tR * (1 - b) + uR * b = 1 - a := by linarith
  refine ⟨t, u, htR, huR, htu, hcomb0, ?_⟩
  ext i
  simp only [PMF.mix_apply, binaryPMF, pmfOfSimplex_apply, ← ENNReal.ofReal_coe_nnreal]
  fin_cases i
  · change ENNReal.ofReal a =
      ENNReal.ofReal tR * ENNReal.ofReal b + ENNReal.ofReal uR * ENNReal.ofReal (1 - b)
    rw [← ENNReal.ofReal_mul htR.le, ← ENNReal.ofReal_mul huR.le, ← ENNReal.ofReal_add
      (mul_nonneg htR.le (by linarith)) (mul_nonneg huR.le (by linarith)), hcomb0]
  · change ENNReal.ofReal (1 - a) =
      ENNReal.ofReal tR * ENNReal.ofReal (1 - b) + ENNReal.ofReal uR * ENNReal.ofReal (1 - (1 - b))
    rw [sub_sub_cancel, ← ENNReal.ofReal_mul htR.le, ← ENNReal.ofReal_mul huR.le,
      ← ENNReal.ofReal_add (mul_nonneg htR.le (by linarith)) (mul_nonneg huR.le (by linarith)),
      hcomb1]

/-- Along the binary family `binaryPMF a` (`1/2 ≤ a < 1`), real Shannon entropy is strictly
decreasing (`\label{prop:ET-monotone}`(b)). -/
theorem pmfShannonEntropyReal_binaryPMF_strictAnti {a b : ℝ} (ha : 2⁻¹ ≤ a) (hab : a < b)
    (hb : b < 1) :
    InformationTheory.pmfShannonEntropyReal (binaryPMF b (by linarith) hb.le) <
      InformationTheory.pmfShannonEntropyReal (binaryPMF a (by linarith) (hab.trans hb).le) := by
  obtain ⟨t, u, ht, hu, htu, _, hmix⟩ := binaryPMF_eq_mix ha hab hb
  let qb := binaryPMF b (by linarith) hb.le
  let qb' := binaryPMF (1 - b) (by linarith) (by linarith)
  have hne : qb ≠ qb' := fun h ↦ by
    have h0 := congrArg (fun r : PMF (Fin 2) ↦ (r 0).toReal) h
    simp only [qb, qb', toReal_binaryPMF_zero] at h0; linarith
  have hsymm : InformationTheory.pmfShannonEntropyReal qb' =
      InformationTheory.pmfShannonEntropyReal qb := by
    simp only [InformationTheory.pmfShannonEntropyReal_def, Fin.sum_univ_two, qb, qb',
      toReal_binaryPMF_zero, toReal_binaryPMF_one, sub_sub_cancel]; ring
  have hlt := lt_of_le_of_ne (InformationTheory.add_mul_pmfShannonEntropyReal_le_mix htu qb qb')
    ((InformationTheory.add_mul_pmfShannonEntropyReal_eq_mix_iff ht hu htu qb qb').not.mpr hne)
  rwa [← hmix, hsymm, ← add_mul, show (t : ℝ) + (u : ℝ) = 1 from by exact_mod_cast htu, one_mul]
    at hlt

/-- Along the binary family `binaryPMF a` (`1/2 ≤ a < 1`), Shannon entropy is strictly decreasing
(`\label{prop:ET-monotone}`(b)). -/
theorem shannonEntropy_binaryPMF_strictAnti {a b : ℝ} (ha : 2⁻¹ ≤ a) (hab : a < b) (hb : b < 1) :
    shannonEntropy (binaryPMF b (by linarith) hb.le) <
      shannonEntropy (binaryPMF a (by linarith) (hab.trans hb).le) := by
  rw [shannonEntropy_def, shannonEntropy_def,
    InformationTheory.pmfShannonEntropy_eq_ofReal_pmfShannonEntropyReal,
    InformationTheory.pmfShannonEntropy_eq_ofReal_pmfShannonEntropyReal]
  have hlt := pmfShannonEntropyReal_binaryPMF_strictAnti ha hab hb
  exact (ENNReal.ofReal_lt_ofReal_iff
    ((InformationTheory.pmfShannonEntropyReal_nonneg _).trans_lt hlt)).mpr hlt

/-- Along the binary family `binaryPMF a` (`1/2 ≤ a < 1`), `productET` is strictly increasing
(equivalently, strictly decreasing in Shannon entropy; `\label{prop:ET-monotone}`(b)). -/
theorem productET_binaryPMF_strictMono {a b p : ℝ} (hp : 1 < p) (ha : 2⁻¹ ≤ a) (hab : a < b)
    (hb : b < 1) :
    productET (binaryPMF a (by linarith) (hab.trans hb).le) p <
      productET (binaryPMF b (by linarith) hb.le) p := by
  let πa := binaryPMF a (by linarith) (hab.trans hb).le; let πb := binaryPMF b (by linarith) hb.le
  have hπa : IsNonDegenerate πa := isNonDegenerate_binaryPMF (by linarith) (hab.trans hb)
  have hπb : IsNonDegenerate πb := isNonDegenerate_binaryPMF (by linarith) hb
  have hmaj : TauCeti.MajorizedBy (fun i ↦ (πa i).toReal) (fun i ↦ (πb i).toReal) := by
    rw [show (fun i : Fin 2 ↦ (πa i).toReal) = ![a, 1 - a] by ext i; fin_cases i <;> simp [πa],
      show (fun i : Fin 2 ↦ (πb i).toReal) = ![b, 1 - b] by ext i; fin_cases i <;> simp [πb],
      TauCeti.majorizedBy_fin2_iff_between]
    exact ⟨(min_le_right b (1 - b)).trans (by linarith), hab.le.trans (le_max_left b (1 - b)),
      by ring⟩
  have hU_le : ∀ k : ℕ, renyiOrderSum πa p (k + 1) ≤ renyiOrderSum πb p (k + 1) := fun k ↦ by
    rw [renyiOrderSum_def, powerSum_def, tsum_fintype, renyiOrderSum_def, powerSum_def,
      tsum_fintype]
    exact (TauCeti.isSchurConvexOn_iff.mp
      (convexOn_rpow (one_le_pow₀ hp.le)).isSchurConvexOn_sum)
      (fun _ ↦ ENNReal.toReal_nonneg) (fun _ ↦ ENNReal.toReal_nonneg) hmaj
  obtain ⟨t, u, ht, hu, htu, hcomb, _⟩ := binaryPMF_eq_mix ha hab hb
  have htu_real : (t : ℝ) + (u : ℝ) = 1 := by exact_mod_cast htu
  have htR : (0 : ℝ) < (t : ℝ) := NNReal.coe_pos.mpr ht
  have huR : (0 : ℝ) < (u : ℝ) := NNReal.coe_pos.mpr hu
  have hconv1 := (_root_.strictConvexOn_rpow hp).2
    (Set.mem_Ici.mpr (by linarith : 0 ≤ b)) (Set.mem_Ici.mpr (by linarith : 0 ≤ 1 - b))
    (by linarith : b ≠ 1 - b) htR huR htu_real
  have hconv2 := (_root_.strictConvexOn_rpow hp).2
    (Set.mem_Ici.mpr (by linarith : 0 ≤ 1 - b)) (Set.mem_Ici.mpr (by linarith : 0 ≤ b))
    (by linarith : 1 - b ≠ b) htR huR htu_real
  simp only [smul_eq_mul] at hconv1 hconv2
  rw [hcomb] at hconv1; rw [show (t : ℝ) * (1 - b) + (u : ℝ) * b = 1 - a by linarith] at hconv2
  have hU1_lt : renyiOrderSum πa p 1 < renyiOrderSum πb p 1 := by
    rw [renyiOrderSum_def, powerSum_def, tsum_fintype, Fin.sum_univ_two,
      renyiOrderSum_def, powerSum_def, tsum_fintype, Fin.sum_univ_two]
    simp only [πa, πb, toReal_binaryPMF_zero, toReal_binaryPMF_one, pow_one]
    calc a ^ p + (1 - a) ^ p
        < ((t : ℝ) * b ^ p + (u : ℝ) * (1 - b) ^ p) +
          ((t : ℝ) * (1 - b) ^ p + (u : ℝ) * b ^ p) := add_lt_add hconv1 hconv2
      _ = ((t : ℝ) + (u : ℝ)) * (b ^ p + (1 - b) ^ p) := by ring
      _ = b ^ p + (1 - b) ^ p := by rw [htu_real, one_mul]
  let ga : ℕ → ℝ := fun n ↦
    (1 - (renyiOrderSum πa p (n + 1)) ^ p) / (1 - renyiOrderSum πa p (n + 1))
  let gb : ℕ → ℝ := fun n ↦
    (1 - (renyiOrderSum πb p (n + 1)) ^ p) / (1 - renyiOrderSum πb p (n + 1))
  have hga0_lt : ga 0 < gb 0 := factor_strictMonoOn hp
    ⟨(renyiOrderSum_pos πa hp.le 1).le, renyiOrderSum_lt_one hπa hp le_rfl⟩
    ⟨(renyiOrderSum_pos πb hp.le 1).le, renyiOrderSum_lt_one hπb hp le_rfl⟩ hU1_lt
  have hga_le : ∀ n : ℕ, ga n ≤ gb n := fun n ↦
    (factor_strictMonoOn hp).monotoneOn
      ⟨(renyiOrderSum_pos πa hp.le (n + 1)).le, renyiOrderSum_lt_one hπa hp (Nat.le_add_left 1 n)⟩
      ⟨(renyiOrderSum_pos πb hp.le (n + 1)).le, renyiOrderSum_lt_one hπb hp (Nat.le_add_left 1 n)⟩
      (hU_le n)
  have hga_ge1 : ∀ n : ℕ, 1 ≤ ga n := fun n ↦ factor_renyiOrderSum_ge_one πa hπa hp n
  have ha_shift : Multipliable (fun n : ℕ ↦ ga (n + 1)) := Real.multipliable_of_summable_log
    (fun n ↦ factor_renyiOrderSum_pos πa hπa hp (n + 1))
    ((summable_nat_add_iff 1).mpr (summable_log_productET_factor hπa hp))
  have hb_shift : Multipliable (fun n : ℕ ↦ gb (n + 1)) := Real.multipliable_of_summable_log
    (fun n ↦ factor_renyiOrderSum_pos πb hπb hp (n + 1))
    ((summable_nat_add_iff 1).mpr (summable_log_productET_factor hπb hp))
  have htail_le : (∏' n : ℕ, ga (n + 1)) ≤ ∏' n : ℕ, gb (n + 1) :=
    le_of_tendsto_of_tendsto ha_shift.tendsto_prod_tprod_nat hb_shift.tendsto_prod_tprod_nat
      (Eventually.of_forall fun _ ↦ Finset.prod_le_prod₀
        (fun n _ ↦ (zero_lt_one.trans_le (hga_ge1 (n + 1))).le) fun n _ ↦ hga_le (n + 1))
  have htail_pos : 0 < ∏' n : ℕ, ga (n + 1) := zero_lt_one.trans_le <|
    ge_of_tendsto ha_shift.tendsto_prod_tprod_nat
      (Eventually.of_forall fun _ ↦ Finset.one_le_prod₀ fun n _ ↦ hga_ge1 (n + 1))
  rw [productET_def, productET_def]
  change p * (∏' n : ℕ, ga n) < p * (∏' n : ℕ, gb n)
  rw [tprod_eq_zero_mul' ha_shift, tprod_eq_zero_mul' hb_shift]
  have hmul_lt : ga 0 * (∏' n : ℕ, ga (n + 1)) < gb 0 * (∏' n : ℕ, gb (n + 1)) :=
    (mul_lt_mul_of_pos_right hga0_lt htail_pos).trans_le
      (mul_le_mul_of_nonneg_left htail_le ((zero_lt_one.trans_le (hga_ge1 0)).trans hga0_lt).le)
  exact mul_lt_mul_of_pos_left hmul_lt (zero_lt_one.trans hp)

/-- Prime-modulus strict monotonicity of `expectedHittingTime` along the binary family
(`\label{prop:ET-monotone}`(b)). -/
theorem expectedHittingTime_binaryPMF_strictMono {a b : ℝ} {p : ℕ} [hp : Fact p.Prime]
    (ha : 2⁻¹ ≤ a) (hab : a < b) (hb : b < 1) :
    expectedHittingTime p (binaryPMF a (by linarith) (hab.trans hb).le) <
      expectedHittingTime p (binaryPMF b (by linarith) hb.le) := by
  rw [thm_ET (isNonDegenerate_binaryPMF (by linarith) (hab.trans hb)),
    thm_ET (isNonDegenerate_binaryPMF (by linarith) hb)]
  exact productET_binaryPMF_strictMono (by exact_mod_cast hp.out.one_lt) ha hab hb

private lemma prod_one_add_le_inv_one_sub' {a : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k) : ∀ M : ℕ,
    (∑ k ∈ Finset.range M, a k) < 1 →
      ∏ k ∈ Finset.range M, (1 + a k) ≤ (1 - ∑ k ∈ Finset.range M, a k)⁻¹
  | 0, _ => by simp
  | M + 1, hlt => by
    rw [Finset.sum_range_succ] at hlt ⊢; rw [Finset.prod_range_succ]
    set S := ∑ k ∈ Finset.range M, a k
    have hS : 0 ≤ S := Finset.sum_nonneg fun k _ ↦ ha k; have haM := ha M
    refine (mul_le_mul_of_nonneg_right
      (prod_one_add_le_inv_one_sub' ha M (by linarith)) (by linarith)).trans ?_
    rw [inv_mul_le_iff₀ (by linarith), le_mul_inv_iff₀ (by linarith)]; nlinarith

private lemma renyiOrderSum_add_le_pow_pow {π : PMF I} {p : ℝ} (hp : 1 ≤ p) (k m : ℕ) :
    renyiOrderSum π p (k + m) ≤ (renyiOrderSum π p k) ^ (p ^ m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← add_assoc]
    refine (renyiOrderSum_succ_le_pow π hp (k + m)).trans
      ((Real.rpow_le_rpow (renyiOrderSum_pos π hp (k + m)).le ih (zero_le_one.trans hp)).trans_eq
        ?_)
    rw [← Real.rpow_mul (renyiOrderSum_pos π hp k).le, pow_succ]

private lemma add_two_le_two_pow_succ : ∀ m : ℕ, m + 2 ≤ 2 ^ (m + 1)
  | 0 => by norm_num
  | m + 1 => by have ih := add_two_le_two_pow_succ m; rw [pow_succ']; omega

/-- Explicit `Fin 3` counterexample at `p = 2` (`\label{prop:ET-monotone}`(b)):
`(9/20, 9/20, 1/10)` has strictly smaller Shannon entropy AND strictly smaller expected stopping
time than `(3/5, 1/5, 1/5)`, showing `E(T)` is not a monotone function of Shannon entropy alone. -/
theorem exists_fin3_shannonEntropy_lt_and_expectedHittingTime_lt :
    ∃ π₁ π₂ : PMF (Fin 3), IsNonDegenerate π₁ ∧ IsNonDegenerate π₂ ∧
      shannonEntropy π₁ < shannonEntropy π₂ ∧
      expectedHittingTime 2 π₁ < expectedHittingTime 2 π₂ := by
  let x₁ : Fin 3 → ℝ := ![9 / 20, 9 / 20, 1 / 10]; let x₂ : Fin 3 → ℝ := ![3 / 5, 1 / 5, 1 / 5]
  have hx₁₀ : ∀ i : Fin 3, 0 ≤ x₁ i := fun i ↦ by fin_cases i <;> norm_num [x₁]
  have hx₂₀ : ∀ i : Fin 3, 0 ≤ x₂ i := fun i ↦ by fin_cases i <;> norm_num [x₂]
  have hx₁₁ : ∑ i : Fin 3, x₁ i = 1 := by simp [x₁, Fin.sum_univ_three]; norm_num
  have hx₂₁ : ∑ i : Fin 3, x₂ i = 1 := by simp [x₂, Fin.sum_univ_three]; norm_num
  let π₁ : PMF (Fin 3) := pmfOfSimplex x₁ hx₁₀ hx₁₁
  let π₂ : PMF (Fin 3) := pmfOfSimplex x₂ hx₂₀ hx₂₁
  have hπ₁ : IsNonDegenerate π₁ :=
    (isNonDegenerate_pmfOfSimplex_iff _ _ _).mpr fun i ↦ by fin_cases i <;> norm_num [x₁]
  have hπ₂ : IsNonDegenerate π₂ :=
    (isNonDegenerate_pmfOfSimplex_iff _ _ _).mpr fun i ↦ by fin_cases i <;> norm_num [x₂]
  have hH1 : 20 * InformationTheory.pmfShannonEntropyReal π₁ =
      38 * Real.log 2 + 20 * Real.log 5 - 36 * Real.log 3 := by
    rw [InformationTheory.pmfShannonEntropyReal_def, Fin.sum_univ_three]
    simp only [π₁, toReal_pmfOfSimplex_apply, x₁, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Real.negMulLog]
    have hlog920 : Real.log (9 / 20 : ℝ) = 2 * Real.log 3 - (2 * Real.log 2 + Real.log 5) := by
      rw [Real.log_div (by norm_num) (by norm_num), show (9 : ℝ) = 3 ^ 2 by norm_num, Real.log_pow,
        show (20 : ℝ) = 2 ^ 2 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num),
        Real.log_pow]; push_cast; ring
    have hlog110 : Real.log (1 / 10 : ℝ) = -(Real.log 2 + Real.log 5) := by
      rw [Real.log_div (by norm_num) (by norm_num), Real.log_one, zero_sub,
        show (10 : ℝ) = 2 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    rw [hlog920, hlog110]; ring
  have hH2 : 20 * InformationTheory.pmfShannonEntropyReal π₂ =
      20 * Real.log 5 - 12 * Real.log 3 := by
    rw [InformationTheory.pmfShannonEntropyReal_def, Fin.sum_univ_three]
    simp only [π₂, toReal_pmfOfSimplex_apply, x₂, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Real.negMulLog]
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num),
      Real.log_one, zero_sub]; ring
  have hlog_pow_lt : 19 * Real.log 2 < 12 * Real.log 3 := by
    have h := Real.log_lt_log (by positivity) (by norm_num : ((2 : ℝ) ^ 19) < ((3 : ℝ) ^ 12))
    rwa [Real.log_pow, Real.log_pow] at h
  have hH_real_lt : InformationTheory.pmfShannonEntropyReal π₁ <
      InformationTheory.pmfShannonEntropyReal π₂ := by linarith
  have hH_lt : shannonEntropy π₁ < shannonEntropy π₂ := by
    rw [shannonEntropy_def, shannonEntropy_def,
      InformationTheory.pmfShannonEntropy_eq_ofReal_pmfShannonEntropyReal,
      InformationTheory.pmfShannonEntropy_eq_ofReal_pmfShannonEntropyReal]
    exact (ENNReal.ofReal_lt_ofReal_iff
      ((InformationTheory.pmfShannonEntropyReal_nonneg π₁).trans_lt hH_real_lt)).mpr hH_real_lt
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hfac_eq : ∀ (π : PMF (Fin 3)), IsNonDegenerate π → ∀ n : ℕ,
      (1 - (renyiOrderSum π 2 (n + 1)) ^ (2 : ℝ)) / (1 - renyiOrderSum π 2 (n + 1)) =
        1 + renyiOrderSum π 2 (n + 1) := fun π hπ n ↦ by
    set u := renyiOrderSum π 2 (n + 1)
    have h1u : 1 - u ≠ 0 :=
      sub_ne_zero.mpr (renyiOrderSum_lt_one hπ (by norm_num) (Nat.le_add_left 1 n)).ne'
    rw [Real.rpow_two, show 1 - u ^ 2 = (1 + u) * (1 - u) by ring, mul_div_cancel_right₀ _ h1u]
  have hU1_1 : renyiOrderSum π₁ 2 1 = 83 / 200 := by
    rw [renyiOrderSum_pmfOfSimplex, Fin.sum_univ_three]; norm_num [x₁]
  have hU2_1 : renyiOrderSum π₁ 2 2 = 6569 / 80000 := by
    rw [renyiOrderSum_pmfOfSimplex, Fin.sum_univ_three]; norm_num [x₁]
  have hU1_2 : renyiOrderSum π₂ 2 1 = 11 / 25 := by
    rw [renyiOrderSum_pmfOfSimplex, Fin.sum_univ_three]; norm_num [x₂]
  have hU2_2 : renyiOrderSum π₂ 2 2 = 83 / 625 := by
    rw [renyiOrderSum_pmfOfSimplex, Fin.sum_univ_three]; norm_num [x₂]
  have hET2_ge : (50976 / 15625 : ℝ) ≤ expectedHittingTime 2 π₂ := by
    rw [thm_ET hπ₂]
    have htend : Tendsto (fun M : ℕ ↦ (2 : ℝ) * ∏ n ∈ Finset.range (M + 2),
        (1 - (renyiOrderSum π₂ 2 (n + 1)) ^ (2 : ℝ)) / (1 - renyiOrderSum π₂ 2 (n + 1)))
        atTop (𝓝 (productET π₂ 2)) :=
      (tendsto_productET_range hπ₂ (by norm_num : (1 : ℝ) < 2)).comp (tendsto_add_atTop_nat 2)
    refine ge_of_tendsto htend (Eventually.of_forall fun M ↦ ?_)
    simp_rw [hfac_eq π₂ hπ₂]
    rw [add_comm M 2, Finset.prod_range_add, ← mul_assoc, Finset.prod_range_succ,
      Finset.prod_range_one, hU1_2, hU2_2,
      show (2 : ℝ) * ((1 + 11 / 25) * (1 + 83 / 625)) = 50976 / 15625 by norm_num]
    exact le_mul_of_one_le_right (by norm_num) (Finset.one_le_prod₀ fun k _ ↦ by
      linarith [(renyiOrderSum_pos π₂ (p := 2) (by norm_num) (2 + k + 1)).le])
  have hET1_le :
      expectedHittingTime 2 π₁ ≤ (2 : ℝ) * (283 / 200) * (86569 / 80000) * (90 / 89) := by
    rw [thm_ET hπ₁]
    have htend : Tendsto (fun M : ℕ ↦ (2 : ℝ) * ∏ n ∈ Finset.range (M + 2),
        (1 - (renyiOrderSum π₁ 2 (n + 1)) ^ (2 : ℝ)) / (1 - renyiOrderSum π₁ 2 (n + 1)))
        atTop (𝓝 (productET π₁ 2)) :=
      (tendsto_productET_range hπ₁ (by norm_num : (1 : ℝ) < 2)).comp (tendsto_add_atTop_nat 2)
    refine le_of_tendsto htend (Eventually.of_forall fun M ↦ ?_)
    simp_rw [hfac_eq π₁ hπ₁]
    rw [add_comm M 2, Finset.prod_range_add, ← mul_assoc, Finset.prod_range_succ,
      Finset.prod_range_one, hU1_1, hU2_1, show (2 : ℝ) * ((1 + 83 / 200) * (1 + 6569 / 80000)) =
        2 * (283 / 200) * (86569 / 80000) by norm_num]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    let a : ℕ → ℝ := fun m ↦ renyiOrderSum π₁ 2 (m + 3)
    have ha_le : ∀ m : ℕ, a m ≤ (1 / 100 : ℝ) * (1 / 10 : ℝ) ^ m := fun m ↦ by
      dsimp only [a]; rw [show m + 3 = 2 + (m + 1) by ring]
      have hU2_pos : 0 < renyiOrderSum π₁ 2 2 := renyiOrderSum_pos π₁ (by norm_num) 2
      have hU2_lt : renyiOrderSum π₁ 2 2 < 1 := renyiOrderSum_lt_one hπ₁ (by norm_num) (by omega)
      have hexp : (renyiOrderSum π₁ 2 2) ^ ((2 : ℝ) ^ (m + 1)) ≤
          (renyiOrderSum π₁ 2 2) ^ ((m + 2 : ℕ) : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge hU2_pos hU2_lt.le
          (by exact_mod_cast add_two_le_two_pow_succ m)
      rw [Real.rpow_natCast] at hexp
      refine ((renyiOrderSum_add_le_pow_pow (π := π₁) (p := 2) (by norm_num) 2 (m + 1)).trans
        hexp).trans ((pow_le_pow_left₀ hU2_pos.le
          (by rw [hU2_1]; norm_num : renyiOrderSum π₁ 2 2 ≤ 1 / 10) (m + 2)).trans_eq ?_)
      rw [add_comm m 2, pow_add]; norm_num
    have hsum_le : ∑ m ∈ Finset.range M, a m ≤ 1 / 90 := by
      have hs : Summable (fun m : ℕ ↦ (1 / 100 : ℝ) * (1 / 10 : ℝ) ^ m) :=
        (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
      refine (Finset.sum_le_sum fun m _ ↦ ha_le m).trans
        ((hs.sum_le_tsum _ fun _ _ ↦ by positivity).trans_eq ?_)
      rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
    have hsum_lt : ∑ m ∈ Finset.range M, a m < 1 := hsum_le.trans_lt (by norm_num)
    rw [show (∏ m ∈ Finset.range M, (1 + renyiOrderSum π₁ 2 (2 + m + 1))) =
        ∏ m ∈ Finset.range M, (1 + a m) from
      Finset.prod_congr rfl fun m _ ↦ by dsimp only [a]; congr 2; ring]
    refine (prod_one_add_le_inv_one_sub' (fun m ↦ (renyiOrderSum_pos π₁ (by norm_num) _).le) M
      hsum_lt).trans ?_
    rw [inv_le_iff_one_le_mul₀ (sub_pos.mpr hsum_lt)]; linarith
  exact ⟨π₁, π₂, hπ₁, hπ₂, hH_lt, by linarith⟩

/-- Near-degenerate blowup (`\label{prop:ET-monotone}`(c)):
for any `M : ℝ`, if `(π i₀).toReal` is sufficiently close to `1`, then `M < productET π p`. -/
theorem exists_lt_one_lt_productET_of_lt (i₀ : I) {p : ℝ} (hp : 1 < p) (M : ℝ) :
    ∃ δ < 1, ∀ π : PMF I, IsNonDegenerate π → δ < (π i₀).toReal → M < productET π p := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  set c : ℝ := (1 + p) / 2
  have hc1 : 1 < c := by dsimp [c]; linarith
  obtain ⟨N, hN⟩ :=
    ((tendsto_pow_atTop_atTop_of_one_lt hc1).eventually (eventually_gt_atTop (max M 0 / p))).exists
  have hMN : M < p * c ^ N := by
    have h := mul_lt_mul_of_pos_left hN hp_pos
    rw [mul_div_cancel₀ _ hp_pos.ne'] at h; exact (le_max_left M 0).trans_lt h
  obtain ⟨η, hη_pos, hη_spec⟩ := Metric.tendsto_nhdsWithin_nhds.mp
    (factor_tendsto_nhdsLT_one (p := p)) (p - c) (by dsimp [c]; linarith)
  set η' : ℝ := min η (2⁻¹ : ℝ); have hη'_pos : 0 < η' := lt_min hη_pos (by norm_num)
  have hη'_lt1 : 0 < 1 - η' := by have : η' ≤ 2⁻¹ := min_le_right _ _; linarith
  have hpn_pos : 0 < p ^ (N + 1) := pow_pos hp_pos _
  set δ : ℝ := (1 - η') ^ ((p ^ (N + 1))⁻¹)
  refine ⟨δ, Real.rpow_lt_one hη'_lt1.le (by linarith) (inv_pos.mpr hpn_pos), fun π hπ hpi₀ ↦ ?_⟩
  have hpi₀_lt1 : (π i₀).toReal < 1 := by
    simpa using (ENNReal.toReal_lt_toReal (π.apply_ne_top i₀) ENNReal.one_ne_top).mpr
      ((isNonDegenerate_def π).mp hπ i₀)
  have hδ_pos : 0 < δ := Real.rpow_pos_of_pos hη'_lt1 _
  have hpow_gt : 1 - η' < (π i₀).toReal ^ (p ^ (N + 1)) := by
    have h := Real.rpow_lt_rpow hδ_pos.le hpi₀ hpn_pos
    rwa [← Real.rpow_mul hη'_lt1.le, inv_mul_cancel₀ hpn_pos.ne', Real.rpow_one] at h
  have hfac_gt : ∀ n ∈ Finset.range N,
      c < (1 - (renyiOrderSum π p (n + 1)) ^ p) / (1 - renyiOrderSum π p (n + 1)) := by
    intro n hn; have hn_lt : n < N := Finset.mem_range.mp hn
    have hpn_le : p ^ (n + 1) ≤ p ^ (N + 1) := by gcongr; exact hp.le
    have hU_ge_term : (π i₀).toReal ^ (p ^ (n + 1)) ≤ renyiOrderSum π p (n + 1) := by
      rw [renyiOrderSum_def, powerSum_def]
      exact (summable_rpow_toReal π (one_le_pow₀ hp.le)).le_tsum i₀
        fun _ _ ↦ Real.rpow_nonneg ENNReal.toReal_nonneg _
    have hU_gt : 1 - η' < renyiOrderSum π p (n + 1) :=
      hpow_gt.trans_le ((Real.rpow_le_rpow_of_exponent_ge (hδ_pos.trans hpi₀) hpi₀_lt1.le
        hpn_le).trans hU_ge_term)
    have hU_lt : renyiOrderSum π p (n + 1) < 1 := renyiOrderSum_lt_one hπ hp (Nat.le_add_left 1 n)
    have hη'_le : η' ≤ η := min_le_left η (2⁻¹ : ℝ)
    have hdist : dist (renyiOrderSum π p (n + 1)) 1 < η := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hU_lt)]; linarith
    have hdiff := hη_spec hU_lt hdist; rw [Real.dist_eq, abs_lt] at hdiff; linarith
  have hprod_ge : p * c ^ N ≤ productET π p := by
    have htend : Tendsto (fun M' : ℕ ↦ p * ∏ n ∈ Finset.range (M' + N),
        (1 - (renyiOrderSum π p (n + 1)) ^ p) / (1 - renyiOrderSum π p (n + 1)))
        atTop (𝓝 (productET π p)) :=
      (tendsto_productET_range hπ hp).comp (tendsto_add_atTop_nat N)
    refine ge_of_tendsto htend (Eventually.of_forall fun M' ↦ ?_)
    rw [add_comm M' N, Finset.prod_range_add, ← mul_assoc]
    have h1 : p * c ^ N ≤ p * ∏ n ∈ Finset.range N,
        (1 - (renyiOrderSum π p (n + 1)) ^ p) / (1 - renyiOrderSum π p (n + 1)) := by
      refine mul_le_mul_of_nonneg_left ?_ hp_pos.le
      calc c ^ N = ∏ _n ∈ Finset.range N, c := by rw [Finset.prod_const, Finset.card_range]
        _ ≤ ∏ n ∈ Finset.range N,
              (1 - (renyiOrderSum π p (n + 1)) ^ p) / (1 - renyiOrderSum π p (n + 1)) :=
            Finset.prod_le_prod₀ (fun _ _ ↦ by linarith) fun n hn ↦ (hfac_gt n hn).le
    exact h1.trans (le_mul_of_one_le_right ((by positivity : 0 ≤ p * c ^ N).trans h1)
      (Finset.one_le_prod₀ fun k _ ↦ factor_renyiOrderSum_ge_one π hπ hp (N + k)))
  exact hMN.trans_le hprod_ge

/-- Prime-modulus near-degenerate blowup (`\label{prop:ET-monotone}`(c)). -/
theorem exists_lt_one_lt_expectedHittingTime_of_lt [Countable I] [MeasurableSpace I]
    [DiscreteMeasurableSpace I] (i₀ : I) {p : ℕ} [hp : Fact p.Prime] (M : ℝ) :
    ∃ δ < 1, ∀ π : PMF I, IsNonDegenerate π → δ < (π i₀).toReal →
      M < expectedHittingTime p π := by
  obtain ⟨δ, hδ, hspec⟩ :=
    exists_lt_one_lt_productET_of_lt i₀ (p := (p : ℝ)) (by exact_mod_cast hp.out.one_lt) M
  exact ⟨δ, hδ, fun π hπ hpi₀ ↦ (thm_ET (p := p) hπ).symm ▸ hspec π hπ hpi₀⟩

/-- `Tendsto` formulation of near-degenerate blowup (`\label{prop:ET-monotone}`(c)):
along any filter `l` where `π a` is eventually non-degenerate and `(π a i₀).toReal → 1`,
`productET (π a) p → ∞`. -/
theorem tendsto_productET_atTop_of_tendsto_apply_one {α : Type*} {l : Filter α} (i₀ : I)
    {p : ℝ} (hp : 1 < p) (π : α → PMF I) (hπ : ∀ᶠ a in l, IsNonDegenerate (π a))
    (hlim : Tendsto (fun a ↦ (π a i₀).toReal) l (𝓝 1)) :
    Tendsto (fun a ↦ productET (π a) p) l atTop := by
  rw [Filter.tendsto_atTop]; intro M
  obtain ⟨δ, hδ, hspec⟩ := exists_lt_one_lt_productET_of_lt i₀ hp M
  filter_upwards [hπ, hlim.eventually (Ioi_mem_nhds hδ)] with a ha hpi₀
  exact (hspec (π a) ha hpi₀).le

/-- Prime-modulus `Tendsto` formulation of near-degenerate blowup
(`\label{prop:ET-monotone}`(c)). -/
theorem tendsto_expectedHittingTime_atTop_of_tendsto_apply_one [Countable I] [MeasurableSpace I]
    [DiscreteMeasurableSpace I] {α : Type*} {l : Filter α} (i₀ : I) {p : ℕ} [hp : Fact p.Prime]
    (π : α → PMF I) (hπ : ∀ᶠ a in l, IsNonDegenerate (π a))
    (hlim : Tendsto (fun a ↦ (π a i₀).toReal) l (𝓝 1)) :
    Tendsto (fun a ↦ expectedHittingTime p (π a)) l atTop := by
  refine (tendsto_productET_atTop_of_tendsto_apply_one i₀ (p := (p : ℝ))
    (by exact_mod_cast hp.out.one_lt) π hπ hlim).congr' ?_
  filter_upwards [hπ] with a ha; exact (thm_ET ha).symm

/-- **Monotonicity and asymptotics of `E(T)`:**
for prime `p` and non-degenerate `π : PMF I`,
- (a) `p < E(T)`, with `E(T) → p` for uniform sources as `|I| → ∞` and `productET π r - r → 0` as
  `r → ∞`;
- (b) `productET` is Schur-convex on `nondegenerateSimplex n`, minimized by `PMF.uniformFintype`,
  strictly increasing along `binaryPMF` (strictly decreasing in Shannon entropy), while on `Fin 3`
  at `p = 2` there exist `π₁, π₂` with `H(π₁) < H(π₂)` and `E[T(π₁)] < E[T(π₂)]`;
- (c) `productET π' p → ∞` as `(π' i₀).toReal → 1`;
- (d) `productET π r / r → 1` as `r → ∞`. -/
theorem prop_ET_monotone [Countable I] [MeasurableSpace I] [DiscreteMeasurableSpace I]
    {p : ℕ} [hp : Fact p.Prime] {π : PMF I} (hπ : IsNonDegenerate π) :
    ((p : ℝ) < expectedHittingTime p π ∧
      Tendsto (fun N : ℕ ↦ expectedHittingTime p (PMF.uniformFintype (Fin (N + 2))))
        atTop (𝓝 (p : ℝ)) ∧
      Tendsto (fun r : ℝ ↦ productET π r - r) atTop (𝓝 0)) ∧
    ((∀ n : ℕ, TauCeti.IsSchurConvexOn (nondegenerateSimplex n) (fun x ↦ (p : ℝ) * ∏' k : ℕ,
        (1 - (∑ i : Fin n, (x i) ^ ((p : ℝ) ^ (k + 1))) ^ (p : ℝ)) /
          (1 - ∑ i : Fin n, (x i) ^ ((p : ℝ) ^ (k + 1))))) ∧
      (∀ {a b : ℝ} (ha : 2⁻¹ ≤ a) (hab : a < b) (hb : b < 1),
        shannonEntropy (binaryPMF b (by linarith) (by linarith)) <
          shannonEntropy (binaryPMF a (by linarith) (by linarith)) ∧
        expectedHittingTime p (binaryPMF a (by linarith) (by linarith)) <
          expectedHittingTime p (binaryPMF b (by linarith) (by linarith))) ∧
      (∃ π₁ π₂ : PMF (Fin 3), IsNonDegenerate π₁ ∧ IsNonDegenerate π₂ ∧
        shannonEntropy π₁ < shannonEntropy π₂ ∧
        expectedHittingTime 2 π₁ < expectedHittingTime 2 π₂)) ∧
    (∀ (i₀ : I) (M : ℝ), ∃ δ < 1, ∀ π' : PMF I, IsNonDegenerate π' → δ < (π' i₀).toReal →
      M < expectedHittingTime p π') ∧
    Tendsto (fun r : ℝ ↦ productET π r / r) atTop (𝓝 1) := by
  have hp_real : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  refine ⟨⟨lt_expectedHittingTime hπ, tendsto_expectedHittingTime_uniform_atTop_card,
      tendsto_productET_sub_atTop hπ⟩,
    ⟨fun n ↦ isSchurConvexOn_productET_simplex n hp_real,
      fun {a b} ha hab hb ↦ ⟨shannonEntropy_binaryPMF_strictAnti ha hab hb,
        expectedHittingTime_binaryPMF_strictMono ha hab hb⟩,
      exists_fin3_shannonEntropy_lt_and_expectedHittingTime_lt⟩,
    fun i₀ M ↦ exists_lt_one_lt_expectedHittingTime_of_lt i₀ M,
    tendsto_productET_div_atTop hπ⟩

end MonotonicityProp

end Papers.arxiv_2608_20234
