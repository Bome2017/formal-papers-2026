module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gopal Datt, Ritesh Pal, "On φ-Normality
   of Harmonic Mappings and Their Families", arXiv:2609.19829 (v1),
   https://arxiv.org/abs/2609.19829. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Nevanlinna.Counting
public import PaperLib.Analysis.Nevanlinna.RationalFunction
public import Mathlib.Analysis.Calculus.LogDeriv
public import Mathlib.Analysis.Complex.ValueDistribution.CharacteristicFunction
public import Mathlib.Analysis.Complex.ValueDistribution.LogCounting.Truncated
public import Mathlib.Data.Set.Card
public import Papers.arxiv_2609_19829.Defs

import PaperLib.Analysis.Complex.NevanlinnaLogDeriv
import PaperLib.Analysis.MeromorphicDifference.GrowthOrder
import PaperLib.Analysis.MeromorphicDifference.Valiron
import PaperLib.Analysis.Nevanlinna.LogDeriv
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.ValueDistribution.FirstMainTheorem
import Mathlib.Analysis.Complex.ValueDistribution.SecondMainTheorem
import Mathlib.Analysis.Meromorphic.LogDeriv
import Mathlib.Analysis.Meromorphic.NormalForm
import Mathlib.Analysis.Meromorphic.RCLike

/-!
# Nevanlinna Fundamental Theorems and Value-Distribution Lemmas for `arXiv:2609.19829v1`

Formalization of the Nevanlinna theory results in Section 2 of Gopal Datt and Ritesh Pal,
*On φ-Normality of Harmonic Mappings and Their Families* (`arXiv:2609.19829v1`):

* `firstFundamentalTheorem`: Lemma 2.4 (`T(r, (f - a)⁻¹) = T(r, f) + O(1)`).
* `entire_polynomial_or_transcendental`, `meromorphic_isRational_or_isTranscendental`, and
  `proximity_logDeriv_isSmallError_of_nonconst`: rational-or-transcendental dichotomy and
  `m(r, f' / f) = S(r, f)` for all non-constant meromorphic functions.
* `secondFundamentalTheorem`: Lemma 2.5 (Second Fundamental Theorem `SecFunThe`).
* `truncatedLogCounting_mul_le_logCounting_of_hasZeroMultiplicityGe`,
  `atMost_two_multTwo_entire`, `atMost_two_multTwo_entire_triple`,
  `atMost_one_multThree_entire`, `atMost_one_multThree_entire_pair`: multiplicity bridge and
  holomorphic three-value / two-value theorems (Lemmas 2.6 and 2.8).
-/

namespace Papers.arxiv_2609_19829

open Asymptotics Complex Filter MeasureTheory MeromorphicOn Metric Polynomial Real Set Topology
open ValueDistribution

public section

/-! ### Lemma 2.4: First Fundamental Theorem -/

/-- Quantitative First Fundamental Theorem bound:
`|characteristic (fun z ↦ (f z - a)⁻¹) ⊤ r - characteristic f ⊤ r| ≤ C`. -/
private lemma abs_characteristic_inv_sub_sub_characteristic_le {f : ℂ → ℂ} (hf : Meromorphic f)
    (a : ℂ) :
    ∃ C ≥ 0, ∀ r : ℝ,
      |characteristic (fun z ↦ (f z - a)⁻¹) ⊤ r - characteristic f ⊤ r| ≤ C := by
  let g : ℂ → ℂ := fun z ↦ f z - a
  have hg : Meromorphic g := hf.sub (Meromorphic.const a)
  set C₁ := max |Real.log ‖g 0‖| |Real.log ‖meromorphicTrailingCoeffAt g 0‖|
  set C₂ := Real.posLog ‖a‖ + Real.log 2
  have hC₁ : 0 ≤ C₁ := le_max_of_le_left (abs_nonneg _)
  have hC₂ : 0 ≤ C₂ := add_nonneg posLog_nonneg (Real.log_nonneg one_le_two)
  refine ⟨C₁ + C₂, add_nonneg hC₁ hC₂, fun r ↦ ?_⟩
  have h1 : |characteristic g ⊤ r - characteristic (fun z ↦ (f z - a)⁻¹) ⊤ r| ≤ C₁ :=
    characteristic_sub_characteristic_inv_le hg (R := r)
  have h2 : |characteristic f ⊤ r - characteristic g ⊤ r| ≤ C₂ :=
    abs_characteristic_sub_characteristic_shift_le (a₀ := a) (r := r) hf
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith

/-- **Lemma 2.4 (First Fundamental Theorem)** (`Results_on_harmonic.tex:706-714`): for any
meromorphic function `f : ℂ → ℂ` and `a : ℂ`, `T(r, (f - a)⁻¹) - T(r, f) = O(1)` as `r → ∞`. -/
theorem firstFundamentalTheorem {f : ℂ → ℂ} (hf : Meromorphic f) (a : ℂ) :
    (characteristic (fun z ↦ (f z - a)⁻¹) ⊤ - characteristic f ⊤) =O[atTop] (1 : ℝ → ℝ) := by
  obtain ⟨C, _, hC⟩ := abs_characteristic_inv_sub_sub_characteristic_le hf a
  exact isBigO_of_le' (c := C) _ fun r ↦ by simpa using hC r

/-! ### Meromorphic Transcendental-or-Rational Dichotomy -/

private lemma not_codiscrete_const_of_differentiable {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hne : ¬ ∃ c : ℂ, f = fun _ ↦ c) :
    ¬ ∃ c : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ c := by
  rintro ⟨c, hc⟩
  apply hne
  refine ⟨c, funext fun z ↦ ?_⟩
  have hnhds : f =ᶠ[𝓝[≠] z] fun _ ↦ c :=
    eventuallyEq_codiscrete_iff_forall_eventuallyEq_nhdsNE.mp hc z
  exact ((hf.continuous.continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
    continuousAt_const).mp hnhds).eq_of_nhds

private lemma frequently_characteristic_le_mul_log_of_not_transcendental {f : ℂ → ℂ}
    (hf : Meromorphic f) (hne : ¬ ∃ c : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ c)
    (hnt : ¬ IsTranscendental f) :
    ∃ M > 0, ∃ᶠ R : ℝ in atTop, characteristic f ⊤ R ≤ M * Real.log R := by
  have hT_top : Tendsto (characteristic f ⊤) atTop atTop :=
    tendsto_characteristic_top_atTop hf hne
  have hpos : ∀ᶠ r : ℝ in atTop, 0 < characteristic f ⊤ r := hT_top.eventually_gt_atTop 0
  have hnot_lim : ¬ Tendsto (fun r : ℝ ↦ Real.log r / characteristic f ⊤ r) atTop (𝓝 0) :=
    fun hlim ↦ hnt ((isTranscendental_def f).mpr ⟨hf, hpos, hlim⟩)
  rw [Metric.tendsto_atTop] at hnot_lim
  push Not at hnot_lim
  obtain ⟨ε, hε, hfreq⟩ := hnot_lim
  refine ⟨ε⁻¹, inv_pos.mpr hε, frequently_atTop.mpr fun R₀ ↦ ?_⟩
  obtain ⟨R₁, hR₁⟩ := eventually_atTop.mp hpos
  obtain ⟨R, hRge, hRdist⟩ := hfreq (max (max R₀ (Real.exp 1)) R₁)
  have hR_exp : Real.exp 1 ≤ R := (le_max_right R₀ _).trans ((le_max_left _ R₁).trans hRge)
  have hlog_pos : 0 < Real.log R := by
    have := Real.log_le_log (Real.exp_pos 1) hR_exp
    rw [Real.log_exp] at this
    linarith
  have hT_pos : 0 < characteristic f ⊤ R := hR₁ R ((le_max_right _ R₁).trans hRge)
  have hdiv_ge : ε ≤ Real.log R / characteristic f ⊤ R := by
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hlog_pos.le hT_pos.le)] at hRdist
  refine ⟨R, (le_max_left R₀ _).trans ((le_max_left _ R₁).trans hRge), ?_⟩
  have hmul : ε * characteristic f ⊤ R ≤ Real.log R := (le_div_iff₀ hT_pos).mp hdiv_ge
  have hinv := mul_le_mul_of_nonneg_left hmul (inv_pos.mpr hε).le
  rwa [← mul_assoc, inv_mul_cancel₀ hε.ne', one_mul] at hinv

private lemma exists_polynomial_eval_of_iteratedDeriv_eq_zero :
    ∀ (n : ℕ) {f : ℂ → ℂ}, Differentiable ℂ f → (∀ z : ℂ, iteratedDeriv n f z = 0) →
      ∃ P : ℂ[X], ∀ z : ℂ, f z = P.eval z
  | 0, f, _, hz => ⟨0, fun z ↦ by simpa using hz z⟩
  | n + 1, f, hf, hz => by
      have hd_eq : ∀ z : ℂ, iteratedDeriv n (deriv f) z = 0 := fun z ↦ by
        rw [← iteratedDeriv_succ']; exact hz z
      obtain ⟨Q, hQ⟩ := exists_polynomial_eval_of_iteratedDeriv_eq_zero n hf.deriv hd_eq
      let P : ℂ[X] :=
        (∑ i ∈ Q.support, C (Q.coeff i / ((i : ℂ) + 1)) * X ^ (i + 1)) + C (f 0)
      have hP_deriv : P.derivative = Q := by
        simp only [P, derivative_add, derivative_C, add_zero, derivative_sum, derivative_C_mul,
          derivative_X_pow, Nat.add_sub_cancel]
        have hterm : ∀ i ∈ Q.support,
            C (Q.coeff i / ((i : ℂ) + 1)) * (C ((i + 1 : ℕ) : ℂ) * X ^ i) =
              C (Q.coeff i) * X ^ i := by
          intro i _
          have hne : (i : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero i
          push_cast
          rw [← mul_assoc, ← map_mul, div_mul_cancel₀ _ hne]
        rw [Finset.sum_congr rfl hterm, ← Q.as_sum_support_C_mul_X_pow]
      have hP0 : P.eval 0 = f 0 := by
        have hs0 : (∑ i ∈ Q.support, C (Q.coeff i / ((i : ℂ) + 1)) * X ^ (i + 1)).eval 0 = 0 := by
          rw [← Polynomial.coe_evalRingHom, map_sum]
          exact Finset.sum_eq_zero fun i _ ↦ by simp
        rw [eval_add, hs0, zero_add, eval_C]
      have hdiff0 : ∀ z : ℂ, deriv (fun w ↦ f w - P.eval w) z = 0 := fun z ↦ by
        have hd := ((hf z).hasDerivAt.sub (P.hasDerivAt z)).deriv
        change deriv (fun w ↦ f w - P.eval w) z = deriv f z - P.derivative.eval z at hd
        rw [hd, hQ z, hP_deriv, sub_self]
      refine ⟨P, fun z ↦ ?_⟩
      have hconst := is_const_of_deriv_eq_zero (hf.sub P.differentiable) hdiff0 z 0
      exact sub_eq_zero.mp (by simpa [hP0] using hconst)

/-- An entire non-constant function `f : ℂ → ℂ` is either a non-constant polynomial or
transcendental meromorphic. -/
theorem entire_polynomial_or_transcendental {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hne : ¬ ∃ c : ℂ, f = fun _ ↦ c) :
    (∃ P : ℂ[X], 1 ≤ P.natDegree ∧ ∀ z : ℂ, f z = P.eval z) ∨ IsTranscendental f := by
  by_cases htr : IsTranscendental f
  · exact Or.inr htr
  · left
    have hm : Meromorphic f := fun z ↦ (hf.analyticAt z).meromorphicAt
    have hne_cod := not_codiscrete_const_of_differentiable hf hne
    obtain ⟨M, _, hfreq⟩ :=
      frequently_characteristic_le_mul_log_of_not_transcendental hm hne_cod htr
    set n : ℕ := Nat.ceil (3 * M) + 1
    have hn_gt : 3 * M < (n : ℝ) := by
      have : 3 * M ≤ Nat.ceil (3 * M) := Nat.le_ceil _
      push_cast [n]; linarith
    have hiter : ∀ z : ℂ, iteratedDeriv n f z = 0 := fun z ↦ by
      refine norm_le_zero_iff.mp (le_of_forall_gt_imp_ge_of_dense fun δ hδ ↦ ?_)
      have htend : Tendsto (fun R : ℝ ↦ (n.factorial : ℝ) * 4 ^ n * R ^ (-((n : ℝ) - 3 * M)))
          atTop (𝓝 0) := by
        simpa using (tendsto_rpow_neg_atTop (sub_pos.mpr hn_gt)).const_mul
          ((n.factorial : ℝ) * 4 ^ n)
      obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp (htend.eventually (Iio_mem_nhds hδ))
      obtain ⟨R, hTR, hRge⟩ :=
        (hfreq.and_eventually (eventually_ge_atTop (max (max (4 * ‖z‖ + 4) 1) R₀))).exists
      have hR4 : 0 < R / 4 := by
        have := (le_max_left (4 * ‖z‖ + 4) 1).trans ((le_max_left _ R₀).trans hRge)
        linarith [norm_nonneg z]
      have hR1 : 1 ≤ R := (le_max_right (4 * ‖z‖ + 4) 1).trans ((le_max_left _ R₀).trans hRge)
      have hR_pos : 0 < R := zero_lt_one.trans_le hR1
      have hball : ∀ w ∈ sphere z (R / 4), ‖f w‖ ≤ R ^ (3 * M) := fun w hw ↦ by
        have hwz : ‖w - z‖ = R / 4 := mem_sphere_iff_norm.mp hw
        have hw_le : ‖w‖ ≤ R / 2 := by
          have := (le_max_left (4 * ‖z‖ + 4) 1).trans ((le_max_left _ R₀).trans hRge)
          calc ‖w‖ = ‖(w - z) + z‖ := by ring_nf
            _ ≤ ‖w - z‖ + ‖z‖ := norm_add_le _ _
            _ ≤ R / 2 := by linarith
        have hwR : ‖w‖ < R := by linarith
        have hpl := posLog_norm_le_characteristic_of_differentiable hf w hwR
        have hratio : (R + ‖w‖) / (R - ‖w‖) ≤ 3 := by
          rw [div_le_iff₀ (sub_pos.mpr hwR)]
          linarith
        have hT0 : 0 ≤ characteristic f ⊤ R := characteristic_nonneg hR1
        have hpl_le : Real.posLog ‖f w‖ ≤ 3 * M * Real.log R := by
          calc Real.posLog ‖f w‖ ≤ (R + ‖w‖) / (R - ‖w‖) * characteristic f ⊤ R := hpl
            _ ≤ 3 * characteristic f ⊤ R := mul_le_mul_of_nonneg_right hratio hT0
            _ ≤ 3 * (M * Real.log R) := mul_le_mul_of_nonneg_left hTR (by norm_num)
            _ = 3 * M * Real.log R := by ring
        rcases le_or_gt ‖f w‖ 1 with hle1 | hgt1
        · exact hle1.trans (Real.one_le_rpow hR1 (by positivity))
        · rw [Real.posLog_eq_log (by rw [abs_of_nonneg (norm_nonneg _)]; exact hgt1.le),
            ← Real.log_rpow hR_pos] at hpl_le
          exact (Real.log_le_log_iff (zero_lt_one.trans hgt1) (Real.rpow_pos_of_pos hR_pos _)).mp
            hpl_le
      have hcauchy :=
        Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hR4 hf.diffContOnCl hball
      have hpow : R ^ (3 * M) / (R / 4) ^ n = 4 ^ n * R ^ (-((n : ℝ) - 3 * M)) := by
        calc R ^ (3 * M) / (R / 4) ^ n
            = 4 ^ n * (R ^ (3 * M) / R ^ (n : ℝ)) := by
              rw [div_pow, div_div_eq_mul_div, Real.rpow_natCast]; ring
          _ = 4 ^ n * R ^ (-((n : ℝ) - 3 * M)) := by
              rw [← Real.rpow_sub hR_pos]; ring_nf
      rw [mul_div_assoc, hpow, ← mul_assoc] at hcauchy
      exact hcauchy.trans (hR₀ R ((le_max_right _ R₀).trans hRge)).le
    obtain ⟨P, hP⟩ := exists_polynomial_eval_of_iteratedDeriv_eq_zero n hf hiter
    refine ⟨P, ?_, hP⟩
    by_contra! hdeg
    have hdeg0 : P.natDegree = 0 := by omega
    rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0] at hP
    exact hne ⟨P.coeff 0, funext fun z ↦ by simpa using hP z⟩

private lemma finite_poles_of_frequently_characteristic_le {f : ℂ → ℂ}
    {M : ℝ} (hfreq : ∃ᶠ R : ℝ in atTop, characteristic f ⊤ R ≤ M * Real.log R) :
    {p : ℂ | 0 < poleMultiplicity f p}.Finite := by
  have hub : ∀ r : ℝ, 1 ≤ r → unintegratedCounting f r ≤ 2 * M := fun r hr ↦ by
    obtain ⟨R, hTR, hRge⟩ :=
      (hfreq.and_eventually (eventually_ge_atTop (max (r ^ 2) 2))).exists
    have hRr2 : r ^ 2 ≤ R := (le_max_left _ 2).trans hRge
    have hR2 : 2 ≤ R := (le_max_right _ 2).trans hRge
    have hrR : r ≤ R := by nlinarith [hr]
    have hR1 : 1 ≤ R := by linarith
    have hr_pos : 0 < r := zero_lt_one.trans_le hr
    have hR_pos : 0 < R := zero_lt_one.trans_le hR1
    have hlogR : 0 < Real.log R := Real.log_pos (by linarith)
    have hsq : R ≤ (R / r) ^ 2 := by
      rw [div_pow, le_div_iff₀ (pow_pos hr_pos 2)]
      nlinarith [mul_le_mul_of_nonneg_left hRr2 hR_pos.le]
    have hlog_div : Real.log R / 2 ≤ Real.log (R / r) := by
      have h1 := Real.log_le_log hR_pos hsq
      rw [Real.log_pow] at h1
      linarith
    have hlog_div_pos : 0 < Real.log (R / r) := by linarith
    have hun := unintegratedCounting_mul_log_div_le_logCounting_sub f hr_pos hrR
    have hNR_le : logCounting f ⊤ R ≤ characteristic f ⊤ R := by
      have hm : 0 ≤ proximity f ⊤ R := proximity_nonneg R
      change logCounting f ⊤ R ≤ proximity f ⊤ R + logCounting f ⊤ R
      linarith
    have hNr_nn : 0 ≤ logCounting f ⊤ r := logCounting_nonneg hr
    have hprod_le : unintegratedCounting f r * (Real.log R / 2) ≤ M * Real.log R := by
      calc unintegratedCounting f r * (Real.log R / 2)
          ≤ unintegratedCounting f r * Real.log (R / r) :=
            mul_le_mul_of_nonneg_left hlog_div (unintegratedCounting_nonneg f r)
        _ ≤ logCounting f ⊤ R - logCounting f ⊤ r := hun
        _ ≤ characteristic f ⊤ R := by linarith
        _ ≤ M * Real.log R := hTR
    nlinarith
  by_contra hinf
  obtain ⟨s, hs_sub, hs_card⟩ :=
    Set.Infinite.exists_subset_card_eq hinf (Nat.floor (2 * M) + 1)
  let r : ℝ := 1 + ∑ p ∈ s, ‖p‖
  have hr1 : 1 ≤ r := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  have hs_le : (s.card : ℝ) ≤ unintegratedCounting f r := by
    classical
    have hfin_ball : {z : ℂ | z ∈ closedBall (0 : ℂ) r ∧ 0 < poleMultiplicity f z}.Finite := by
      have hloc := ((divisor f univ).toClosedBall r).finiteSupport
        (isCompact_closedBall (0 : ℂ) |r|)
      refine hloc.subset fun z hz ↦ ?_
      have hzr : z ∈ closedBall (0 : ℂ) |r| := closedBall_subset_closedBall (le_abs_self r) hz.1
      rw [Function.mem_support, Function.locallyFinsuppWithin.toClosedBall_eval_within _ hzr]
      intro h0
      have hpm : poleMultiplicity f z = 0 := by simp [poleMultiplicity_def, h0]
      linarith [hz.2]
    have hmem_ball : ∀ p ∈ s, p ∈ closedBall (0 : ℂ) r := fun p hp ↦ by
      rw [mem_closedBall_zero_iff]
      have := Finset.single_le_sum (fun x _ ↦ norm_nonneg x) hp
      linarith
    have hsub_fin : s ⊆ hfin_ball.toFinset := fun p hp ↦
      hfin_ball.mem_toFinset.mpr ⟨hmem_ball p hp, hs_sub hp⟩
    have hun_eq : unintegratedCounting f r =
        ∑ z ∈ hfin_ball.toFinset, (poleMultiplicity f z : ℝ) := by
      rw [unintegratedCounting_def, finsum_mem_eq_sum_of_subset _ (t := hfin_ball.toFinset)
        (fun z hz ↦ hfin_ball.mem_toFinset.mpr ⟨hz.1,
          Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hz⟩)
        (fun z hz ↦ (hfin_ball.mem_toFinset.mp hz).1)]
    calc (s.card : ℝ) = ∑ _ ∈ s, (1 : ℝ) := by simp
      _ ≤ ∑ p ∈ s, (poleMultiplicity f p : ℝ) := by
          refine Finset.sum_le_sum fun p hp ↦ ?_
          exact_mod_cast Nat.succ_le_of_lt (hs_sub hp)
      _ ≤ ∑ z ∈ hfin_ball.toFinset, (poleMultiplicity f z : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_fin fun _ _ _ ↦ Nat.cast_nonneg _
      _ = unintegratedCounting f r := hun_eq.symm
  have hlt : 2 * M < (s.card : ℝ) := by
    rw [hs_card]; push_cast; exact Nat.lt_floor_add_one (2 * M)
  linarith [hub r hr1]

private lemma meromorphicOrderAt_poly_eval_ne_top {P : ℂ[X]} (hP : P ≠ 0) (z : ℂ) :
    meromorphicOrderAt P.eval z ≠ ⊤ := by
  rw [ne_eq, (P.differentiable.analyticAt z).meromorphicOrderAt_eq, ENat.map_eq_top_iff,
    analyticOrderAt_eq_top]
  intro hev
  obtain ⟨ε, hε, hball⟩ := Metric.nhds_basis_ball.mem_iff.mp hev
  have hinf : (ball z ε).Infinite := by
    have hinj : Function.Injective (fun n : ℕ ↦ z + ((ε / ((n : ℝ) + 2) : ℝ) : ℂ)) := by
      intro m n hmn
      have h1 : (ε / ((m : ℝ) + 2) : ℝ) = ε / ((n : ℝ) + 2) :=
        Complex.ofReal_injective (add_left_cancel hmn)
      have hm2 : (m : ℝ) + 2 ≠ 0 := by positivity
      have hn2 : (n : ℝ) + 2 ≠ 0 := by positivity
      have h2 : ε * ((n : ℝ) + 2) = ε * ((m : ℝ) + 2) := by
        have := (div_eq_div_iff hm2 hn2).mp h1
        linarith
      have h3 : (n : ℝ) + 2 = (m : ℝ) + 2 := mul_left_cancel₀ hε.ne' h2
      exact Nat.cast_injective (add_right_cancel h3).symm
    refine (Set.infinite_range_of_injective hinj).mono ?_
    rintro _ ⟨n, rfl⟩
    dsimp only
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
      Real.norm_of_nonneg (by positivity : 0 ≤ ε / ((n : ℝ) + 2))]
    exact div_lt_self hε (by linarith)
  have hsub : ball z ε ⊆ (P.roots.toFinset : Set ℂ) := fun w hw ↦ by
    rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hP, IsRoot]
    exact hball hw
  exact hinf (P.roots.toFinset.finite_toSet.subset hsub)

/-- Every meromorphic function `f : ℂ → ℂ` is either a rational function or transcendental. -/
theorem meromorphic_isRational_or_isTranscendental {f : ℂ → ℂ} (hf : Meromorphic f) :
    IsRationalFunction f ∨ IsTranscendental f := by
  by_cases htr : IsTranscendental f
  · exact Or.inr htr
  · left
    rw [isRationalFunction_def]
    by_cases hconst : ∃ c : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ c
    · obtain ⟨c, hc⟩ := hconst
      exact ⟨RatFunc.C c, hc.mono fun z hz ↦ by simp [hz]⟩
    · obtain ⟨M, hM, hfreq⟩ :=
        frequently_characteristic_le_mul_log_of_not_transcendental hf hconst htr
      have hfin := finite_poles_of_frequently_characteristic_le hfreq
      let poles : Finset ℂ := hfin.toFinset
      let Q : ℂ[X] := ∏ p ∈ poles, (X - C p) ^ poleMultiplicity f p
      have hQ_ne : Q ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p _ ↦
        pow_ne_zero _ (X_sub_C_ne_zero p)
      let h0 : ℂ → ℂ := fun z ↦ Q.eval z * f z
      have hh0_mero : Meromorphic h0 :=
        Meromorphic.fun_mul (fun z ↦ (Q.differentiable.analyticAt z).meromorphicAt) hf
      let g : ℂ → ℂ := toMeromorphicNFOn h0 univ
      have hg_eq : h0 =ᶠ[codiscrete ℂ] g := toMeromorphicNFOn_eqOn_codiscrete hh0_mero.meromorphicOn
      have hQ_eval : Q.eval = fun z ↦ ∏ p ∈ poles, (z - p) ^ poleMultiplicity f p := by
        ext z; simp [Q, eval_prod, eval_pow, eval_sub]
      have hf_ntop : ∀ z : ℂ, meromorphicOrderAt f z ≠ ⊤ := by
        rw [← not_exists]
        intro htop
        rw [hf.exists_meromorphicOrderAt_eq_top_iff_eventually_zero] at htop
        exact hconst ⟨0, htop⟩
      have hQ_ntop : ∀ z : ℂ, meromorphicOrderAt Q.eval z ≠ ⊤ :=
        meromorphicOrderAt_poly_eval_ne_top hQ_ne
      have hp_ntop : ∀ p ∈ poles, ∀ z ∈ (univ : Set ℂ),
          meromorphicOrderAt (fun w ↦ (w - p) ^ poleMultiplicity f p) z ≠ ⊤ := fun p _ z _ ↦ by
        have hpeq : (fun w : ℂ ↦ (w - p) ^ poleMultiplicity f p) =
            ((X - C p) ^ poleMultiplicity f p).eval := by ext w; simp
        rw [hpeq]
        exact meromorphicOrderAt_poly_eval_ne_top (pow_ne_zero _ (X_sub_C_ne_zero p)) z
      have hdiv_nonneg : 0 ≤ divisor g univ := by
        rw [MeromorphicOn.divisor_of_toMeromorphicNFOn hh0_mero.meromorphicOn]
        have hdiv_Q : divisor Q.eval univ =
            ∑ p ∈ poles, poleMultiplicity f p • divisor (· - p) univ := by
          rw [hQ_eval, divisor_fun_prod (fun p _ ↦ by fun_prop) hp_ntop]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          exact divisor_fun_pow (by fun_prop) (poleMultiplicity f p)
        have hdiv_h0 : divisor h0 univ = divisor Q.eval univ + divisor f univ :=
          divisor_fun_mul (fun z _ ↦ (Q.differentiable.analyticAt z).meromorphicAt)
            hf.meromorphicOn (fun z _ ↦ hQ_ntop z) (fun z _ ↦ hf_ntop z)
        intro z
        change (0 : ℤ) ≤ divisor h0 univ z
        rw [hdiv_h0, Function.locallyFinsuppWithin.coe_add, Pi.add_apply, hdiv_Q,
          Function.locallyFinsuppWithin.coe_sum, Finset.sum_apply]
        have hsum_val : (∑ p ∈ poles, (poleMultiplicity f p • divisor (· - p) univ) z) =
            (poleMultiplicity f z : ℤ) := by
          by_cases hz : z ∈ poles
          · rw [Finset.sum_eq_single z]
            · simp [divisor_sub_const_self (mem_univ z)]
            · intro p _ hpz
              simp [divisor_sub_const_of_ne hpz.symm]
            · intro hnot; exact absurd hz hnot
          · have hpm0 : poleMultiplicity f z = 0 := by
              by_contra hpos
              exact hz (hfin.mem_toFinset.mpr (Nat.pos_of_ne_zero hpos))
            rw [hpm0, Int.ofNat_zero]
            refine Finset.sum_eq_zero fun p hp ↦ ?_
            have hpz : z ≠ p := fun h ↦ hz (h ▸ hp)
            simp [divisor_sub_const_of_ne hpz]
        rw [hsum_val, poleMultiplicity_def]
        omega
      have hg_an : AnalyticOnNhd ℂ g univ :=
        (meromorphicNFOn_toMeromorphicNFOn h0 univ).divisor_nonneg_iff_analyticOnNhd.mp hdiv_nonneg
      have hg_diff : Differentiable ℂ g := fun z ↦ (hg_an z (mem_univ z)).differentiableAt
      have hg_not_tr : ¬ IsTranscendental g := by
        intro hg_tr
        have hQ_char : characteristic Q.eval ⊤ =O[atTop] Real.log := by
          have heq : Q.eval = evalRatFunc (algebraMap ℂ[X] (RatFunc ℂ) Q) :=
            funext fun z ↦ (evalRatFunc_algebraMap Q z).symm
          rw [heq]
          exact isBigO_characteristic_evalRatFunc_log _
        obtain ⟨C_Q, hCQ_pos, hCQ⟩ := hQ_char.exists_pos
        have hbound_g : ∃ᶠ R : ℝ in atTop,
            characteristic g ⊤ R ≤ (C_Q + M) * Real.log R ∧ Real.exp 1 ≤ R := by
          have hev := (eventually_ge_atTop (Real.exp 1)).and hCQ.bound
          exact (hfreq.and_eventually hev).mono fun R ⟨hTR, hRexp, hQR⟩ ↦ by
            have hR1 : 1 ≤ R := (Real.one_le_exp zero_le_one).trans hRexp
            have hlog_nn : 0 ≤ Real.log R := Real.log_nonneg hR1
            have hQg : characteristic Q.eval ⊤ R ≤ C_Q * Real.log R := by
              rw [Real.norm_of_nonneg (characteristic_nonneg hR1),
                Real.norm_of_nonneg hlog_nn] at hQR
              exact hQR
            have hcg : characteristic g ⊤ R = characteristic h0 ⊤ R :=
              characteristic_congr_codiscrete hg_eq.symm (by linarith)
            have hch0 : characteristic h0 ⊤ R ≤ characteristic Q.eval ⊤ R + characteristic f ⊤ R :=
              characteristic_mul_top_le hR1
                (fun z ↦ (Q.differentiable.analyticAt z).meromorphicAt) hQ_ntop hf hf_ntop
            exact ⟨by linarith, hRexp⟩
        have hlim : ∀ᶠ R : ℝ in atTop,
            dist (Real.log R / characteristic g ⊤ R) 0 < (C_Q + M)⁻¹ :=
          hg_tr.2.2.eventually (Metric.ball_mem_nhds 0 (inv_pos.mpr (add_pos hCQ_pos hM)))
        obtain ⟨R, ⟨hRg, hRexp⟩, hTg_pos, hdist⟩ :=
          (hbound_g.and_eventually (hg_tr.2.1.and hlim)).exists
        have hlog_pos : 0 < Real.log R := by
          have := Real.log_le_log (Real.exp_pos 1) hRexp
          rw [Real.log_exp] at this
          linarith
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hlog_pos.le hTg_pos.le)] at hdist
        have h1 : Real.log R < (C_Q + M)⁻¹ * characteristic g ⊤ R := (div_lt_iff₀ hTg_pos).mp hdist
        have h2 := mul_lt_mul_of_pos_left h1 (add_pos hCQ_pos hM)
        rw [← mul_assoc, mul_inv_cancel₀ (add_pos hCQ_pos hM).ne', one_mul] at h2
        linarith
      obtain ⟨P, hP⟩ : ∃ P : ℂ[X], ∀ z : ℂ, g z = P.eval z := by
        by_cases hg_const : ∃ c : ℂ, g = fun _ ↦ c
        · obtain ⟨c, hc⟩ := hg_const; exact ⟨C c, fun z ↦ by simp [hc]⟩
        · obtain ⟨P, _, hP⟩ := (entire_polynomial_or_transcendental hg_diff hg_const).resolve_right
            hg_not_tr
          exact ⟨P, hP⟩
      let r : RatFunc ℂ := algebraMap ℂ[X] (RatFunc ℂ) P / algebraMap ℂ[X] (RatFunc ℂ) Q
      refine ⟨r, ?_⟩
      have hQ_nz : ∀ᶠ z in codiscrete ℂ, Q.eval z ≠ 0 :=
        MeromorphicOn.codiscreteWithin_setOfPred_ne_zero
          (fun z _ ↦ (Q.differentiable.analyticAt z).meromorphicAt) fun z _ ↦ hQ_ntop z
      filter_upwards [hg_eq, hQ_nz, evalRatFunc_eq_div_eventuallyEq hQ_ne (p := P) rfl]
        with z hzg hQz hrz
      rw [hrz, ← hP z, ← hzg]
      exact (mul_div_cancel_left₀ (f z) hQz).symm

/-- For every non-constant meromorphic function `f : ℂ → ℂ`,
`m(r, f' / f) = S(r, f)`. -/
theorem proximity_logDeriv_isSmallError_of_nonconst {f : ℂ → ℂ} (hf : Meromorphic f)
    (hne : ¬ ∃ c : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ c) :
    IsSmallError f (fun r ↦ proximity (logDeriv f) ⊤ r) := by
  rcases meromorphic_isRational_or_isTranscendental hf with hrat | htr
  · obtain ⟨r, hr⟩ := (isRationalFunction_def f).mp hrat
    have hr_ne : r ≠ 0 := fun h0 ↦ by
      subst h0
      exact hne ⟨0, hr.mono fun z hz ↦ by simpa using hz⟩
    have hlog_eq : logDeriv f =ᶠ[codiscrete ℂ] logDeriv (evalRatFunc r) :=
      logDeriv_congr_codiscrete hr
    set p := r.num
    set q := r.denom
    have hp : p ≠ 0 := RatFunc.num_ne_zero hr_ne
    have hq : q ≠ 0 := RatFunc.denom_ne_zero r
    have hp_o := (Polynomial.isLittleO_cobounded_of_degree_lt (Polynomial.degree_derivative_lt hp))
      |>.bound (show (0 : ℝ) < 1 / 2 by norm_num)
    have hq_o := (Polynomial.isLittleO_cobounded_of_degree_lt (Polynomial.degree_derivative_lt hq))
      |>.bound (show (0 : ℝ) < 1 / 2 by norm_num)
    obtain ⟨R₁, _, hR₁⟩ := (Filter.hasBasis_cobounded_norm (E := ℂ)).eventually_iff.mp hp_o
    obtain ⟨R₂, _, hR₂⟩ := (Filter.hasBasis_cobounded_norm (E := ℂ)).eventually_iff.mp hq_o
    let R_roots : ℝ := ∑ a ∈ p.roots.toFinset ∪ q.roots.toFinset, ‖a‖ + 1
    let R₀ : ℝ := max (max R₁ R₂) (max R_roots 1)
    have hev0 : (fun R ↦ proximity (logDeriv f) ⊤ R) =ᶠ[atTop] fun _ ↦ (0 : ℝ) := by
      filter_upwards [eventually_ge_atTop R₀] with R hR
      have hR_pos : 0 < R := zero_lt_one.trans_le ((le_max_right R_roots 1).trans
        ((le_max_right (max R₁ R₂) _).trans hR))
      rw [proximity_congr_codiscrete hlog_eq hR_pos.ne', proximity_top]
      have hsphere : ∀ z ∈ sphere (0 : ℂ) R, Real.posLog ‖logDeriv (evalRatFunc r) z‖ = 0 := by
        intro z hz
        rw [mem_sphere_zero_iff_norm] at hz
        have hz_R₁ : R₁ ≤ ‖z‖ := by
          rw [hz]; exact (le_max_left R₁ R₂).trans ((le_max_left _ _).trans hR)
        have hz_R₂ : R₂ ≤ ‖z‖ := by
          rw [hz]; exact (le_max_right R₁ R₂).trans ((le_max_left _ _).trans hR)
        have hz_roots : R_roots ≤ ‖z‖ := by
          rw [hz]; exact (le_max_left R_roots 1).trans ((le_max_right _ _).trans hR)
        have hpz : p.eval z ≠ 0 := fun h0 ↦ by
          have hmem : z ∈ p.roots.toFinset ∪ q.roots.toFinset :=
            Finset.mem_union_left _ (Multiset.mem_toFinset.mpr ((mem_roots hp).mpr h0))
          have hle := Finset.single_le_sum (fun x _ ↦ norm_nonneg x) hmem
          linarith
        have hqz : q.eval z ≠ 0 := fun h0 ↦ by
          have hmem : z ∈ p.roots.toFinset ∪ q.roots.toFinset :=
            Finset.mem_union_right _ (Multiset.mem_toFinset.mpr ((mem_roots hq).mpr h0))
          have hle := Finset.single_le_sum (fun x _ ↦ norm_nonneg x) hmem
          linarith
        have hev_rat : evalRatFunc r = p.eval / q.eval := by
          funext w; exact evalRatFunc_def r w
        rw [hev_rat, logDeriv_div z hpz hqz p.differentiable.differentiableAt
          q.differentiable.differentiableAt]
        have hnp : ‖logDeriv p.eval z‖ ≤ 1 / 2 := by
          rw [logDeriv_apply, (p.hasDerivAt z).deriv, norm_div]
          exact (div_le_iff₀ (norm_pos_iff.mpr hpz)).mpr (hR₁ hz_R₁)
        have hnq : ‖logDeriv q.eval z‖ ≤ 1 / 2 := by
          rw [logDeriv_apply, (q.hasDerivAt z).deriv, norm_div]
          exact (div_le_iff₀ (norm_pos_iff.mpr hqz)).mpr (hR₂ hz_R₂)
        have hnorm_le : ‖logDeriv p.eval z - logDeriv q.eval z‖ ≤ 1 := by
          linarith [norm_sub_le (logDeriv p.eval z) (logDeriv q.eval z)]
        exact (Real.posLog_eq_zero_iff _).mpr (by
          rw [abs_of_nonneg (norm_nonneg _)]; exact hnorm_le)
      calc circleAverage (fun z ↦ Real.posLog ‖logDeriv (evalRatFunc r) z‖) 0 R
          = circleAverage (fun _ ↦ (0 : ℝ)) 0 R :=
            circleAverage_congr_sphere (c := (0 : ℂ)) (R := R) fun z hz ↦ by
              rw [abs_of_pos hR_pos] at hz; exact hsphere z hz
        _ = 0 := circleAverage_const 0 0 R
    exact (IsSmallError.zero f).congr_eventually hev0.symm
  · rw [show logDeriv f = fun z ↦ deriv f z / f z from funext fun z ↦ logDeriv_apply f z]
    exact PaperLib.ValueDistribution.proximity_deriv_div_isSmallError htr

/-! ### Lemma 2.5: Second Fundamental Theorem -/

private lemma isSmallError_const_of_nonconst {f : ℂ → ℂ} (hf : Meromorphic f)
    (hne : ¬ ∃ c : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ c) (C : ℝ) :
    IsSmallError f (fun _ ↦ C) := by
  refine ⟨∅, hasZeroUpperDensity_empty, fun ε hε ↦ ?_⟩
  have htop := (tendsto_characteristic_top_atTop hf hne).eventually_ge_atTop (|C| / ε)
  refine htop.mono fun r hr _ ↦ ?_
  simpa using (div_le_iff₀' hε).mp hr

private lemma isSmallError_of_abs_characteristic_sub_le {f g : ℂ → ℂ} {C : ℝ}
    (hf : Meromorphic f) (hne : ¬ ∃ c : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ c)
    (hdiff : ∀ r : ℝ, |characteristic g ⊤ r - characteristic f ⊤ r| ≤ C)
    {S : ℝ → ℝ} (hS : IsSmallError g S) :
    IsSmallError f S := by
  obtain ⟨E, hE, hSE⟩ := hS
  refine ⟨E, hE, fun ε hε ↦ ?_⟩
  have hT_top := (tendsto_characteristic_top_atTop hf hne).eventually_ge_atTop (max C 1)
  filter_upwards [hSE (ε / 2) (half_pos hε), hT_top] with r hrS hrT hrE
  have hC_le : C ≤ characteristic f ⊤ r := (le_max_left C 1).trans hrT
  have hT_nn : 0 ≤ characteristic f ⊤ r := (zero_le_one.trans (le_max_right C 1)).trans hrT
  have hg_le : characteristic g ⊤ r ≤ 2 * characteristic f ⊤ r := by
    have := (abs_le.mp (hdiff r)).2
    linarith
  calc |S r| ≤ (ε / 2) * characteristic g ⊤ r := hrS hrE
    _ ≤ (ε / 2) * (2 * characteristic f ⊤ r) :=
        mul_le_mul_of_nonneg_left hg_le (half_pos hε).le
    _ = ε * characteristic f ⊤ r := by ring

private lemma deriv_not_codiscrete_zero_of_not_const {f : ℂ → ℂ} (hf : Meromorphic f)
    (hne : ¬ ∃ c : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ c) :
    ¬ (deriv f =ᶠ[codiscrete ℂ] 0) := by
  intro hd0
  have hd_top : ∀ z : ℂ, meromorphicOrderAt (deriv f) z = ⊤ :=
    (hf.deriv.exists_meromorphicOrderAt_eq_top_iff_eventually_zero.mpr hd0 |> fun h ↦
      fun z ↦ (hf.deriv.exists_meromorphicOrderAt_eq_top_iff_forall.mp h) z)
  let g : ℂ → ℂ := toMeromorphicNFOn f univ
  have hg_eq : f =ᶠ[codiscrete ℂ] g := toMeromorphicNFOn_eqOn_codiscrete hf.meromorphicOn
  have hdiv_nn : 0 ≤ divisor g univ := by
    rw [MeromorphicOn.divisor_of_toMeromorphicNFOn hf.meromorphicOn]
    intro z
    change (0 : ℤ) ≤ divisor f univ z
    rw [hf.meromorphicOn.divisor_apply (mem_univ z)]
    by_cases hneg : meromorphicOrderAt f z < 0
    · by_cases htop : meromorphicOrderAt f z = ⊤
      · simp [htop] at hneg
      · lift meromorphicOrderAt f z to ℤ using htop with n hn
        have hn_lt : n < 0 := by exact_mod_cast (hn.symm ▸ hneg : (n : WithTop ℤ) < 0)
        have hderiv_ord := meromorphicOrderAt_deriv_eq_sub_one (𝕜 := ℂ)
          (Int.cast_ne_zero.mpr hn_lt.ne) hn.symm
        rw [hd_top z] at hderiv_ord
        exact absurd hderiv_ord WithTop.top_ne_coe
    · exact WithTop.untop₀_nonneg.mpr (not_lt.mp hneg)
  have hg_an : AnalyticOnNhd ℂ g univ :=
    (meromorphicNFOn_toMeromorphicNFOn f univ).divisor_nonneg_iff_analyticOnNhd.mp hdiv_nn
  have hg_diff : Differentiable ℂ g := fun z ↦ (hg_an z (mem_univ z)).differentiableAt
  have hdg_eq : deriv g =ᶠ[codiscrete ℂ] 0 := by
    have h1 := Filter.EventuallyEq.codiscrete_deriv hg_eq
    exact h1.symm.trans hd0
  have hdg_zero : ∀ z : ℂ, deriv g z = 0 := fun z ↦ by
    have hnhds : deriv g =ᶠ[𝓝[≠] z] 0 :=
      eventuallyEq_codiscrete_iff_forall_eventuallyEq_nhdsNE.mp hdg_eq z
    exact ((hg_diff.deriv.continuous.continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
      continuousAt_const).mp hnhds).eq_of_nhds
  exact hne ⟨g 0, hg_eq.mono fun z hz ↦ hz.trans (is_const_of_deriv_eq_zero hg_diff hdg_zero z 0)⟩

private lemma sft_divisor_ineq {f : ℂ → ℂ} (hf : Meromorphic f)
    (hne : ¬ ∃ c : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ c) (t : Finset ℂ) :
    (∑ a ∈ t, (divisor (f · - a) univ)⁺) + (divisor (deriv f) univ)⁻ -
        (divisor f univ)⁻ - (divisor (deriv f) univ)⁺ ≤
      (divisor f univ)⁻.truncate₁ + ∑ a ∈ t, (divisor (f · - a) univ)⁺.truncate₁ := by
  classical
  have hne_deriv : ¬ (deriv f =ᶠ[codiscrete ℂ] 0) := deriv_not_codiscrete_zero_of_not_const hf hne
  have hf_ntop : ∀ z : ℂ, meromorphicOrderAt f z ≠ ⊤ := fun z htop ↦
    hne ⟨0, hf.exists_meromorphicOrderAt_eq_top_iff_eventually_zero.mp ⟨z, htop⟩⟩
  have hfa_mero : ∀ a : ℂ, Meromorphic (fun w ↦ f w - a) := fun a z ↦
    (hf z).sub (Meromorphic.const a z)
  have hfa_ntop : ∀ a : ℂ, ∀ z : ℂ, meromorphicOrderAt (f · - a) z ≠ ⊤ := fun a z htop ↦
    hne ⟨a, ((hfa_mero a).exists_meromorphicOrderAt_eq_top_iff_eventually_zero.mp
      ⟨z, htop⟩).mono fun w hw ↦ sub_eq_zero.mp hw⟩
  have hdf_ntop : ∀ z : ℂ, meromorphicOrderAt (deriv f) z ≠ ⊤ := fun z htop ↦
    hne_deriv (hf.deriv.exists_meromorphicOrderAt_eq_top_iff_eventually_zero.mp ⟨z, htop⟩)
  intro z
  simp only [Function.locallyFinsuppWithin.coe_sub, Function.locallyFinsuppWithin.coe_add,
    Function.locallyFinsuppWithin.coe_sum, Pi.sub_apply, Pi.add_apply, Finset.sum_apply]
  have hcancel : (divisor (deriv f) univ)⁻ z - (divisor (deriv f) univ)⁺ z =
      -(divisor (deriv f) univ z) := by
    rw [Function.locallyFinsuppWithin.negPart_apply, Function.locallyFinsuppWithin.posPart_apply,
      negPart_def, posPart_def]
    omega
  rcases lt_or_ge (meromorphicOrderAt f z) 0 with hneg | hnn
  · lift meromorphicOrderAt f z to ℤ using hf_ntop z with k hk
    have hk_neg : k < 0 := by exact_mod_cast (hk.symm ▸ hneg : (k : WithTop ℤ) < 0)
    have hdf_ord : meromorphicOrderAt (deriv f) z = ↑(k - 1) :=
      meromorphicOrderAt_deriv_eq_sub_one (Int.cast_ne_zero.mpr hk_neg.ne) hk.symm
    have hD_f : divisor f univ z = k := by
      rw [hf.meromorphicOn.divisor_apply (mem_univ z), ← hk]; simp
    have hD_df : divisor (deriv f) univ z = k - 1 := by
      rw [hf.deriv.meromorphicOn.divisor_apply (mem_univ z), hdf_ord, WithTop.untop₀_coe]
    have hfa_neg : ∀ a : ℂ, divisor (f · - a) univ z = k := fun a ↦ by
      have hm_sub : meromorphicOrderAt (f · - a) z = meromorphicOrderAt f z := by
        rw [show (fun w ↦ f w - a) = f + fun _ ↦ -a from rfl]
        refine meromorphicOrderAt_add_eq_left_of_lt (Meromorphic.const (-a) z) ?_
        rw [← hk]
        exact lt_of_lt_of_le (WithTop.coe_lt_zero.mpr hk_neg)
          (analyticAt_const.meromorphicOrderAt_nonneg)
      rw [(hfa_mero a).meromorphicOn.divisor_apply (mem_univ z), hm_sub, ← hk, WithTop.untop₀_coe]
    have hsum0 : ∑ a ∈ t, ((divisor (f · - a) univ)⁺ z) = 0 :=
      Finset.sum_eq_zero fun a _ ↦ by
        rw [Function.locallyFinsuppWithin.posPart_apply, posPart_def, hfa_neg a]
        omega
    have htsum0 : ∑ a ∈ t, ((divisor (f · - a) univ)⁺.truncate₁ z) = 0 :=
      Finset.sum_eq_zero fun a _ ↦ by
        rw [Function.locallyFinsuppWithin.truncate_apply,
          Function.locallyFinsuppWithin.posPart_apply, posPart_def, hfa_neg a]
        omega
    have hf_neg : (divisor f univ)⁻ z = -k := by
      rw [Function.locallyFinsuppWithin.negPart_apply, negPart_def, hD_f]; omega
    have hf_tr : (divisor f univ)⁻.truncate₁ z = 1 := by
      rw [Function.locallyFinsuppWithin.truncate_apply, hf_neg]; omega
    linarith
  · have hD_f_nn : 0 ≤ divisor f univ z := by
      rw [hf.meromorphicOn.divisor_apply (mem_univ z)]
      exact WithTop.untop₀_nonneg.mpr hnn
    have hf_neg0 : (divisor f univ)⁻ z = 0 := by
      rw [Function.locallyFinsuppWithin.negPart_apply, negPart_def]; omega
    have hf_tr0 : (divisor f univ)⁻.truncate₁ z = 0 := by
      rw [Function.locallyFinsuppWithin.truncate_apply, hf_neg0]; simp
    let g : ℂ → ℂ := toMeromorphicNFOn f univ
    have hg_eq : f =ᶠ[𝓝[≠] z] g :=
      (hf.meromorphicOn.toMeromorphicNFOn_eq_self_on_nhdsNE (mem_univ z)).symm
    have hg_nf : MeromorphicNFAt g z := meromorphicNFOn_toMeromorphicNFOn f univ (mem_univ z)
    have hg_an : AnalyticAt ℂ g z := by
      rw [← hg_nf.meromorphicOrderAt_nonneg_iff_analyticAt, meromorphicOrderAt_congr hg_eq.symm]
      exact hnn
    have hga_an : ∀ a : ℂ, AnalyticAt ℂ (fun w ↦ g w - a) z := fun a ↦
      hg_an.sub analyticAt_const
    have hga_eq : ∀ a : ℂ, (fun w ↦ f w - a) =ᶠ[𝓝[≠] z] fun w ↦ g w - a := fun a ↦
      hg_eq.mono fun w hw ↦ congrArg (· - a) hw
    by_cases hhit : ∃ a₀ ∈ t, g z = a₀
    · obtain ⟨a₀, ha₀, hga₀⟩ := hhit
      have hother : ∀ a ∈ t, a ≠ a₀ →
          (divisor (f · - a) univ)⁺ z = 0 ∧ (divisor (f · - a) univ)⁺.truncate₁ z = 0 := by
        intro a _ ha_ne
        have hnz : g z - a ≠ 0 := sub_ne_zero.mpr (hga₀ ▸ ha_ne.symm)
        have hord0 : meromorphicOrderAt (f · - a) z = 0 := by
          rw [meromorphicOrderAt_congr (hga_eq a), (hga_an a).meromorphicOrderAt_eq,
            (hga_an a).analyticOrderAt_eq_zero.mpr hnz]
          simp
        have hDa0 : divisor (f · - a) univ z = 0 := by
          rw [(hfa_mero a).meromorphicOn.divisor_apply (mem_univ z), hord0]; simp
        rw [Function.locallyFinsuppWithin.truncate_apply,
          Function.locallyFinsuppWithin.posPart_apply, posPart_def, hDa0]
        simp
      have hsum_eq : ∑ a ∈ t, (divisor (f · - a) univ)⁺ z = (divisor (f · - a₀) univ)⁺ z :=
        Finset.sum_eq_single a₀ (fun a ha hane ↦ (hother a ha hane).1)
          fun hnot ↦ absurd ha₀ hnot
      have htsum_eq : ∑ a ∈ t, (divisor (f · - a) univ)⁺.truncate₁ z =
          (divisor (f · - a₀) univ)⁺.truncate₁ z :=
        Finset.sum_eq_single a₀ (fun a ha hane ↦ (hother a ha hane).2)
          fun hnot ↦ absurd ha₀ hnot
      have hord_pos : 0 < meromorphicOrderAt (f · - a₀) z := by
        rw [meromorphicOrderAt_congr (hga_eq a₀), (hga_an a₀).meromorphicOrderAt_eq]
        have h1 : ((1 : ℕ) : ℕ∞) ≤ analyticOrderAt (fun w ↦ g w - a₀) z := by
          rw [← Nat.cast_one, natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (hga_an a₀)]
          intro i hi
          obtain rfl : i = 0 := by omega
          simp [hga₀]
        cases h_an : analyticOrderAt (fun w ↦ g w - a₀) z with
        | top =>
            exfalso
            apply hfa_ntop a₀ z
            rw [meromorphicOrderAt_congr (hga_eq a₀), (hga_an a₀).meromorphicOrderAt_eq, h_an]
            simp
        | coe m =>
            rw [h_an] at h1
            have hm : 1 ≤ m := by exact_mod_cast h1
            simp; omega
      lift meromorphicOrderAt (f · - a₀) z to ℤ using hfa_ntop a₀ z with m hm
      have hm_pos : 0 < m := by exact_mod_cast (hm.symm ▸ hord_pos : (0 : WithTop ℤ) < m)
      have hdf_eq : deriv (fun w ↦ f w - a₀) =ᶠ[𝓝[≠] z] deriv f := by
        filter_upwards [eventually_mem_nhdsWithin] with w _
        by_cases hfd : DifferentiableAt ℂ f w
        · simp [deriv_sub_const]
        · have : ¬ DifferentiableAt ℂ (fun u ↦ f u - a₀) w := fun hd ↦ by
            have := hd.add_const a₀
            exact hfd (by simpa using this)
          simp [deriv_zero_of_not_differentiableAt hfd,
            deriv_zero_of_not_differentiableAt this]
      have hdf_ord : meromorphicOrderAt (deriv f) z = ↑(m - 1) := by
        rw [← meromorphicOrderAt_congr hdf_eq]
        exact meromorphicOrderAt_deriv_eq_sub_one (𝕜 := ℂ) (Int.cast_ne_zero.mpr hm_pos.ne') hm.symm
      have hDa0 : divisor (f · - a₀) univ z = m := by
        rw [(hfa_mero a₀).meromorphicOn.divisor_apply (mem_univ z), ← hm, WithTop.untop₀_coe]
      have hDdf : divisor (deriv f) univ z = m - 1 := by
        rw [hf.deriv.meromorphicOn.divisor_apply (mem_univ z), hdf_ord, WithTop.untop₀_coe]
      have hpos_m : (divisor (f · - a₀) univ)⁺ z = m := by
        rw [Function.locallyFinsuppWithin.posPart_apply, posPart_def, hDa0]; omega
      have htr_m : (divisor (f · - a₀) univ)⁺.truncate₁ z = 1 := by
        rw [Function.locallyFinsuppWithin.truncate_apply, hpos_m]; omega
      linarith
    · push Not at hhit
      have hother : ∀ a ∈ t,
          (divisor (f · - a) univ)⁺ z = 0 ∧ (divisor (f · - a) univ)⁺.truncate₁ z = 0 := by
        intro a ha
        have hnz : g z - a ≠ 0 := sub_ne_zero.mpr (hhit a ha)
        have hord0 : meromorphicOrderAt (f · - a) z = 0 := by
          rw [meromorphicOrderAt_congr (hga_eq a), (hga_an a).meromorphicOrderAt_eq,
            (hga_an a).analyticOrderAt_eq_zero.mpr hnz]
          simp
        have hDa0 : divisor (f · - a) univ z = 0 := by
          rw [(hfa_mero a).meromorphicOn.divisor_apply (mem_univ z), hord0]; simp
        rw [Function.locallyFinsuppWithin.truncate_apply,
          Function.locallyFinsuppWithin.posPart_apply, posPart_def, hDa0]
        simp
      have hsum0 : ∑ a ∈ t, (divisor (f · - a) univ)⁺ z = 0 :=
        Finset.sum_eq_zero fun a ha ↦ (hother a ha).1
      have htsum0 : ∑ a ∈ t, (divisor (f · - a) univ)⁺.truncate₁ z = 0 :=
        Finset.sum_eq_zero fun a ha ↦ (hother a ha).2
      have hDdf_nn : 0 ≤ divisor (deriv f) univ z := by
        rw [hf.deriv.meromorphicOn.divisor_apply (mem_univ z)]
        apply WithTop.untop₀_nonneg.mpr
        rw [meromorphicOrderAt_congr hg_eq.nhdsNE_deriv]
        exact hg_an.deriv.meromorphicOrderAt_nonneg
      linarith

private lemma secondFundamentalTheorem_of_top_mem {f : ℂ → ℂ} (hf : Meromorphic f)
    (hne : ¬ ∃ c : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ c) {s : Finset (WithTop ℂ)}
    (hs : 3 ≤ s.card) (htop : (⊤ : WithTop ℂ) ∈ s) :
    ∃ S : ℝ → ℝ, IsSmallError f S ∧
      ∀ᶠ r : ℝ in atTop,
        ((s.card : ℝ) - 2) * characteristic f ⊤ r ≤
          (∑ a ∈ s, truncatedLogCounting f a r) + S r := by
  classical
  let t : Finset ℂ := s.preimage ((↑) : ℂ → WithTop ℂ) fun _ _ _ _ h ↦ WithTop.coe_injective h
  have hs_eq : insert ⊤ (t.image (↑)) = s := by
    ext x
    cases x with
    | top => simp [htop]
    | coe a =>
        simp only [Finset.mem_insert, WithTop.coe_ne_top, false_or, Finset.mem_image,
          WithTop.coe_eq_coe, exists_eq_right]
        exact Finset.mem_preimage
  have htop_not_t : (⊤ : WithTop ℂ) ∉ t.image (↑) := by simp
  have hcard_eq : s.card = t.card + 1 := by
    rw [← hs_eq, Finset.card_insert_of_notMem htop_not_t,
      Finset.card_image_of_injective _ WithTop.coe_injective]
  have ht_card2 : 2 ≤ t.card := by omega
  have ht_pos : (0 : ℝ) < t.card := by exact_mod_cast (by omega : 0 < t.card)
  have hne_deriv : ¬ (deriv f =ᶠ[codiscrete ℂ] 0) := deriv_not_codiscrete_zero_of_not_const hf hne
  have hf_ntop : ∀ z : ℂ, meromorphicOrderAt f z ≠ ⊤ := fun z htop' ↦
    hne ⟨0, hf.exists_meromorphicOrderAt_eq_top_iff_eventually_zero.mp ⟨z, htop'⟩⟩
  have hfa_ntop : ∀ a : ℂ, ∀ z : ℂ, meromorphicOrderAt (f · - a) z ≠ ⊤ := fun a z htop' ↦
    hne ⟨a, ((hf.sub (Meromorphic.const a)).exists_meromorphicOrderAt_eq_top_iff_eventually_zero.mp
      ⟨z, htop'⟩).mono fun w hw ↦ sub_eq_zero.mp hw⟩
  have hdf_ntop : ∀ z : ℂ, meromorphicOrderAt (deriv f) z ≠ ⊤ := fun z htop' ↦
    hne_deriv (hf.deriv.exists_meromorphicOrderAt_eq_top_iff_eventually_zero.mp ⟨z, htop'⟩)
  obtain ⟨C₀, hC₀⟩ := Real.exists_sum_posLog_inv_norm_sub_le t
  let F : ℂ → ℂ := fun z ↦ ∑ a ∈ t, (f z - a)⁻¹
  let L : ℂ → ℂ := fun z ↦ ∑ a ∈ t, logDeriv (f · - a) z
  have hF_mero : Meromorphic F := Meromorphic.fun_sum fun a _ ↦ (hf.sub (Meromorphic.const a)).inv
  have hL_mero : Meromorphic L :=
    Meromorphic.fun_sum fun a _ ↦ (hf.sub (Meromorphic.const a)).logDeriv
  have hFL_eq : F =ᶠ[codiscrete ℂ] L * (deriv f)⁻¹ := by
    have h1 : ∀ᶠ z in codiscrete ℂ, AnalyticAt ℂ f z :=
      hf.meromorphicOn.analyticAt_mem_codiscreteWithin
    have h2 : ∀ᶠ z in codiscrete ℂ, deriv f z ≠ 0 :=
      hf.deriv.meromorphicOn.eventually_codiscreteWithin_apply_ne_zero fun z _ ↦ hdf_ntop z
    have h3 : ∀ᶠ z in codiscrete ℂ, ∀ a ∈ t, f z - a ≠ 0 :=
      (eventually_all_finset t).2 fun a _ ↦
        (hf.sub (Meromorphic.const a)).meromorphicOn.eventually_codiscreteWithin_apply_ne_zero
          fun z _ ↦ hfa_ntop a z
    filter_upwards [h1, h2, h3] with z hfz hdz hfaz
    have hL_val : L z = deriv f z * F z := by
      simp only [L, F, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [logDeriv_apply, show deriv (fun w ↦ f w - a) z = deriv f z from
        ((hfz.differentiableAt.hasDerivAt).sub_const a).deriv, div_eq_mul_inv]
    rw [Pi.mul_apply, Pi.inv_apply, hL_val, mul_assoc, mul_comm (F z), ← mul_assoc,
      mul_inv_cancel₀ hdz, one_mul]
  let C_df : ℝ := max |Real.log ‖deriv f 0‖| |Real.log ‖meromorphicTrailingCoeffAt (deriv f) 0‖|
  let C_a : ℂ → ℝ := fun a ↦
    max |Real.log ‖f 0 - a‖| |Real.log ‖meromorphicTrailingCoeffAt (fun z ↦ f z - a) 0‖| +
      (Real.posLog ‖a‖ + Real.log 2)
  let C_tot : ℝ := Real.log t.card + C₀ + C_df + ∑ a ∈ t, C_a a
  let S : ℝ → ℝ := fun r ↦
    proximity (logDeriv f) ⊤ r + (∑ a ∈ t, proximity (logDeriv (f · - a)) ⊤ r) + C_tot
  refine ⟨S, ?_, ?_⟩
  · have hS1 : IsSmallError f (fun r ↦ proximity (logDeriv f) ⊤ r) :=
      proximity_logDeriv_isSmallError_of_nonconst hf hne
    have hS2 : IsSmallError f (fun r ↦ ∑ a ∈ t, proximity (logDeriv (f · - a)) ⊤ r) := by
      refine IsSmallError.sum t fun a _ ↦ ?_
      have hne_a : ¬ ∃ c : ℂ, (f · - a) =ᶠ[codiscrete ℂ] fun _ ↦ c := fun ⟨c, hc⟩ ↦
        hne ⟨c + a, hc.mono fun z hz ↦ by dsimp at hz; linear_combination hz⟩
      exact isSmallError_of_abs_characteristic_sub_le hf hne
        (fun r ↦ by
          rw [abs_sub_comm]
          exact abs_characteristic_sub_characteristic_shift_le hf)
        (proximity_logDeriv_isSmallError_of_nonconst (hf.sub (Meromorphic.const a)) hne_a)
    exact (hS1.add hS2).add (isSmallError_const_of_nonconst hf hne C_tot)
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr1
    have hr0 : r ≠ 0 := (zero_lt_one.trans_le hr1).ne'
    have hcirc : ∑ a ∈ t, proximity f (a : WithTop ℂ) r ≤
        proximity (deriv f) 0 r + (∑ a ∈ t, proximity (logDeriv (f · - a)) ⊤ r) +
          Real.log t.card + C₀ := by
      have hint_a : ∀ a ∈ t, CircleIntegrable (fun z ↦ Real.posLog ‖f z - a‖⁻¹) 0 r :=
        fun a _ ↦ by
          simpa [norm_inv] using
            ((hf.sub (Meromorphic.const a)).inv.meromorphicOn.circleIntegrable_posLog_norm (c := 0)
              (R := r))
      have hsum_prox : ∑ a ∈ t, proximity f (a : WithTop ℂ) r =
          circleAverage (fun z ↦ ∑ a ∈ t, Real.posLog ‖f z - a‖⁻¹) 0 r := by
        simp only [proximity_coe]
        rw [← circleAverage_sum hint_a]
        congr 1; ext z; simp
      have hsum_fn : (fun z ↦ ∑ a ∈ t, Real.posLog ‖f z - a‖⁻¹) =
          ∑ a ∈ t, fun z ↦ Real.posLog ‖f z - a‖⁻¹ := by
        ext z; simp
      have hF_bound : circleAverage (fun z ↦ ∑ a ∈ t, Real.posLog ‖f z - a‖⁻¹) 0 r ≤
          proximity F ⊤ r + C₀ := by
        rw [proximity_top, ← circleAverage_const C₀ 0 r,
          ← circleAverage_add (hF_mero.meromorphicOn.circleIntegrable_posLog_norm)
            (circleIntegrable_const C₀ 0 r)]
        exact circleAverage_mono
          (hsum_fn ▸ CircleIntegrable.sum t hint_a)
          ((hF_mero.meromorphicOn.circleIntegrable_posLog_norm).add
            (circleIntegrable_const C₀ 0 r))
          fun z _ ↦ hC₀ (f z)
      have hF_prox : proximity F ⊤ r ≤
          proximity L ⊤ r + proximity (deriv f) 0 r := by
        rw [proximity_congr_codiscrete hFL_eq hr0, ← proximity_inv (f := deriv f)]
        exact proximity_mul_top_le hL_mero hf.deriv.inv r
      have hL_prox : proximity L ⊤ r ≤
          (∑ a ∈ t, proximity (logDeriv (f · - a)) ⊤ r) + Real.log t.card := by
        have hL_fn : L = ∑ a ∈ t, fun z ↦ logDeriv (f · - a) z := by ext z; simp [L]
        have h := proximity_sum_top_le t (fun a z ↦ logDeriv (f · - a) z)
          (fun a _ ↦ (hf.sub (Meromorphic.const a)).logDeriv) r
        rw [← hL_fn] at h
        simpa only [Pi.add_apply, Finset.sum_apply] using h
      linarith
    have hfft_df : proximity (deriv f) 0 r ≤
        proximity (deriv f) ⊤ r + logCounting (deriv f) ⊤ r - logCounting (deriv f) 0 r + C_df := by
      have h1 := (abs_le.mp (characteristic_sub_characteristic_inv_le hf.deriv (R := r))).1
      rw [characteristic, characteristic, Pi.add_apply, Pi.add_apply, proximity_inv,
        logCounting_inv] at h1
      linarith
    have hprox_df : proximity (deriv f) ⊤ r ≤ proximity (logDeriv f) ⊤ r + proximity f ⊤ r :=
      proximity_deriv_top_le hf hr0
    have hfft_t : (t.card : ℝ) * characteristic f ⊤ r - ∑ a ∈ t, C_a a ≤
        (∑ a ∈ t, proximity f (a : WithTop ℂ) r) +
          ∑ a ∈ t, logCounting f (a : WithTop ℂ) r := by
      have hterm : ∀ a ∈ t, characteristic f ⊤ r - C_a a ≤
          proximity f (a : WithTop ℂ) r + logCounting f (a : WithTop ℂ) r := fun a _ ↦ by
        have h1 : |characteristic (fun z ↦ f z - a) ⊤ r -
            characteristic (fun z ↦ (f z - a)⁻¹) ⊤ r| ≤
            max |Real.log ‖f 0 - a‖|
              |Real.log ‖meromorphicTrailingCoeffAt (fun z ↦ f z - a) 0‖| :=
          characteristic_sub_characteristic_inv_le (hf.sub (Meromorphic.const a)) (R := r)
        have h2 : |characteristic f ⊤ r - characteristic (fun z ↦ f z - a) ⊤ r| ≤
            Real.posLog ‖a‖ + Real.log 2 :=
          abs_characteristic_sub_characteristic_shift_le hf
        have h1r := (abs_le.mp h1).2
        have h2r := (abs_le.mp h2).2
        have hch : characteristic (fun z ↦ (f z - a)⁻¹) ⊤ r =
            proximity f (a : WithTop ℂ) r + logCounting f (a : WithTop ℂ) r := by
          rw [show (fun z ↦ (f z - a)⁻¹) = (f - fun _ ↦ a)⁻¹ from rfl, characteristic,
            Pi.add_apply, proximity_inv, ← proximity_coe_eq_proximity_sub_const_zero,
            logCounting_inv, ← logCounting_coe_eq_logCounting_sub_const_zero]
        dsimp only [C_a]
        linarith
      calc (t.card : ℝ) * characteristic f ⊤ r - ∑ a ∈ t, C_a a
          = ∑ a ∈ t, (characteristic f ⊤ r - C_a a) := by
            rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ a ∈ t, (proximity f (a : WithTop ℂ) r + logCounting f (a : WithTop ℂ) r) :=
            Finset.sum_le_sum hterm
        _ = (∑ a ∈ t, proximity f (a : WithTop ℂ) r) +
            ∑ a ∈ t, logCounting f (a : WithTop ℂ) r := Finset.sum_add_distrib
    have hrem : (∑ a ∈ t, logCounting f (a : WithTop ℂ) r) + logCounting (deriv f) ⊤ r -
        logCounting f ⊤ r - logCounting (deriv f) 0 r ≤
        truncatedLogCounting f ⊤ r + ∑ a ∈ t, truncatedLogCounting f (a : WithTop ℂ) r := by
      have hle := Function.locallyFinsuppWithin.logCounting_le (sft_divisor_ineq hf hne t) hr1
      simp only [Function.locallyFinsuppWithin.logCounting.map_sub,
        Function.locallyFinsuppWithin.logCounting.map_add,
        map_sum, Pi.sub_apply, Pi.add_apply, Finset.sum_apply] at hle
      simpa only [logCounting_coe, logCounting_top, logCounting_zero, truncatedLogCounting_top,
        truncatedLogCounting_coe] using hle
    have hsum_trunc : ∑ a ∈ s, truncatedLogCounting f a r =
        truncatedLogCounting f ⊤ r + ∑ a ∈ t, truncatedLogCounting f (a : WithTop ℂ) r := by
      rw [← hs_eq, Finset.sum_insert htop_not_t,
        Finset.sum_image (fun _ _ _ _ h ↦ WithTop.coe_injective h)]
    have hprox_top : proximity f ⊤ r = characteristic f ⊤ r - logCounting f ⊤ r := by
      rw [characteristic, Pi.add_apply]; ring
    have hcard_r : ((s.card : ℝ) - 2) = (t.card : ℝ) - 1 := by
      rw [hcard_eq]; push_cast; ring
    rw [hcard_r, hsum_trunc]
    dsimp only [S, C_tot]
    linarith

private lemma truncatedLogCounting_inv_sub_eq {f : ℂ → ℂ} (hf : Meromorphic f)
    (hne : ¬ ∃ c : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ c) {a₀ a : ℂ} (ha : a ≠ a₀) :
    truncatedLogCounting (fun z ↦ (f z - a₀)⁻¹) (((a - a₀)⁻¹ : ℂ) : WithTop ℂ) =
      truncatedLogCounting f (a : WithTop ℂ) := by
  let g : ℂ → ℂ := fun z ↦ (f z - a₀)⁻¹
  let b : ℂ := (a - a₀)⁻¹
  have hb : b ≠ 0 := inv_ne_zero (sub_ne_zero.mpr ha)
  have hg : Meromorphic g := (hf.sub (Meromorphic.const a₀)).inv
  have hgb_mero : Meromorphic (fun w ↦ g w - b) := hg.sub (Meromorphic.const b)
  have hfa_mero : Meromorphic (fun w ↦ f w - a) := hf.sub (Meromorphic.const a)
  have hfa₀_ntop : ∀ z : ℂ, meromorphicOrderAt (f · - a₀) z ≠ ⊤ := fun z htop ↦
    hne ⟨a₀,
      ((hf.sub (Meromorphic.const a₀)).exists_meromorphicOrderAt_eq_top_iff_eventually_zero.mp
        ⟨z, htop⟩).mono fun w hw ↦ sub_eq_zero.mp hw⟩
  have hdiv : (divisor (fun z ↦ g z - b) univ)⁺ = (divisor (fun z ↦ f z - a) univ)⁺ := by
    ext z
    rw [Function.locallyFinsuppWithin.posPart_apply, Function.locallyFinsuppWithin.posPart_apply,
      posPart_def, posPart_def]
    have hne_nhds : ∀ᶠ w in 𝓝[≠] z, f w - a₀ ≠ 0 :=
      (meromorphicOrderAt_ne_top_iff_eventually_ne_zero (hf.sub (Meromorphic.const a₀) z)).mp
        (hfa₀_ntop z)
    have hgb_eq : (fun w ↦ g w - b) =ᶠ[𝓝[≠] z] fun w ↦ (-b) * (f w - a) * g w := by
      filter_upwards [hne_nhds] with w hw
      dsimp only [g, b]
      field_simp [sub_ne_zero.mpr ha, hw]
      ring
    have hga_ord : meromorphicOrderAt g z = -meromorphicOrderAt (f · - a₀) z := by
      rw [show g = (fun w ↦ f w - a₀)⁻¹ from rfl, meromorphicOrderAt_inv]
    lift meromorphicOrderAt (f · - a₀) z to ℤ using hfa₀_ntop z with k hk
    have hga_k : meromorphicOrderAt g z = ((-k : ℤ) : WithTop ℤ) := by
      rw [hga_ord]; rfl
    rcases lt_trichotomy k 0 with hk_neg | rfl | hk_pos
    · have hfa_ord : meromorphicOrderAt (f · - a) z = (k : WithTop ℤ) := by
        rw [show (fun w ↦ f w - a) = (fun w ↦ f w - a₀) + fun _ ↦ (a₀ - a) from
          funext fun _ ↦ by simp only [Pi.add_apply]; ring]
        rw [meromorphicOrderAt_add_eq_left_of_lt (Meromorphic.const _ z) ?_, ← hk]
        rw [← hk]
        exact lt_of_lt_of_le (WithTop.coe_lt_zero.mpr hk_neg)
          analyticAt_const.meromorphicOrderAt_nonneg
      have hgb_ord : meromorphicOrderAt (fun w ↦ g w - b) z = 0 := by
        have hg_pos : (0 : WithTop ℤ) < meromorphicOrderAt g z := by
          rw [hga_k]; exact WithTop.coe_pos.mpr (by omega)
        rw [show (fun w ↦ g w - b) = (fun _ ↦ -b) + g from
          funext fun _ ↦ by simp only [Pi.add_apply]; ring]
        have hconst0 : meromorphicOrderAt (fun _ : ℂ ↦ -b) z = 0 := by
          rw [(analyticAt_const : AnalyticAt ℂ (fun _ ↦ -b) z).meromorphicOrderAt_eq,
            (analyticAt_const : AnalyticAt ℂ (fun _ ↦ -b) z).analyticOrderAt_eq_zero.mpr
              (neg_ne_zero.mpr hb)]
          simp
        exact (meromorphicOrderAt_add_eq_left_of_lt (hg z) (hconst0 ▸ hg_pos)).trans hconst0
      have hD1 : divisor (fun w ↦ g w - b) univ z = 0 := by
        rw [hgb_mero.meromorphicOn.divisor_apply (mem_univ z), hgb_ord]; simp
      have hD2 : divisor (fun w ↦ f w - a) univ z ≤ 0 := by
        rw [hfa_mero.meromorphicOn.divisor_apply (mem_univ z), hfa_ord]
        simp only [WithTop.untop₀_coe]; omega
      omega
    · have hord_g0 : meromorphicOrderAt g z = 0 := by simpa using hga_k
      have hgb_ord : meromorphicOrderAt (fun w ↦ g w - b) z = meromorphicOrderAt (f · - a) z := by
        rw [meromorphicOrderAt_congr hgb_eq,
          show (fun w ↦ -b * (f w - a) * g w) = ((fun _ ↦ -b) * fun w ↦ f w - a) * g from rfl,
          meromorphicOrderAt_mul (((Meromorphic.const (-b) z)).mul (hfa_mero z)) (hg z),
          meromorphicOrderAt_mul (Meromorphic.const (-b) z) (hfa_mero z),
          (analyticAt_const : AnalyticAt ℂ (fun _ ↦ -b) z).meromorphicOrderAt_eq,
          (analyticAt_const : AnalyticAt ℂ (fun _ ↦ -b) z).analyticOrderAt_eq_zero.mpr
            (neg_ne_zero.mpr hb),
          hord_g0]
        simp
      rw [hgb_mero.meromorphicOn.divisor_apply (mem_univ z),
        hfa_mero.meromorphicOn.divisor_apply (mem_univ z), hgb_ord]
    · have hfa_ord : meromorphicOrderAt (f · - a) z = 0 := by
        rw [show (fun w ↦ f w - a) = (fun _ ↦ a₀ - a) + fun w ↦ f w - a₀ from
          funext fun _ ↦ by simp only [Pi.add_apply]; ring]
        have hconst0 : meromorphicOrderAt (fun _ : ℂ ↦ a₀ - a) z = 0 := by
          rw [(analyticAt_const : AnalyticAt ℂ (fun _ ↦ a₀ - a) z).meromorphicOrderAt_eq,
            (analyticAt_const : AnalyticAt ℂ (fun _ ↦ a₀ - a) z).analyticOrderAt_eq_zero.mpr
              (sub_ne_zero.mpr ha.symm)]
          simp
        have hpos : (0 : WithTop ℤ) < meromorphicOrderAt (f · - a₀) z := by
          rw [← hk]; exact WithTop.coe_pos.mpr hk_pos
        exact (meromorphicOrderAt_add_eq_left_of_lt (hf.sub (Meromorphic.const a₀) z)
          (hconst0 ▸ hpos)).trans hconst0
      have hgb_ord : meromorphicOrderAt (fun w ↦ g w - b) z = ((-k : ℤ) : WithTop ℤ) := by
        have hg_neg : meromorphicOrderAt g z < 0 := by
          rw [hga_k]; exact WithTop.coe_lt_zero.mpr (by omega)
        rw [show (fun w ↦ g w - b) = g + fun _ ↦ -b from
            funext fun _ ↦ by simp only [Pi.add_apply]; ring,
          meromorphicOrderAt_add_eq_left_of_lt (Meromorphic.const (-b) z)
            (lt_of_lt_of_le hg_neg analyticAt_const.meromorphicOrderAt_nonneg),
          hga_k]
      have hD1 : divisor (fun w ↦ g w - b) univ z ≤ 0 := by
        rw [hgb_mero.meromorphicOn.divisor_apply (mem_univ z), hgb_ord]
        simp only [WithTop.untop₀_coe]; omega
      have hD2 : divisor (fun w ↦ f w - a) univ z = 0 := by
        rw [hfa_mero.meromorphicOn.divisor_apply (mem_univ z), hfa_ord]; simp
      omega
  rw [truncatedLogCounting_coe, truncatedLogCounting_coe, hdiv]

/-- **Lemma 2.5 (Second Fundamental Theorem `SecFunThe`)** (`Results_on_harmonic.tex:717-728`):
for any non-constant meromorphic function `f : ℂ → ℂ` and any finite set `s : Finset (WithTop ℂ)`
of at least `3` values, there exists a small error function `S` (`IsSmallError f S`) such that
eventually `((s.card : ℝ) - 2) * T(r, f) ≤ ∑ a ∈ s, N̄(r, 1 / (f - a)) + S(r)`. -/
theorem secondFundamentalTheorem {f : ℂ → ℂ} (hf : Meromorphic f)
    (hne : ¬ ∃ c : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ c) (s : Finset (WithTop ℂ))
    (hs : 3 ≤ s.card) :
    ∃ S : ℝ → ℝ, IsSmallError f S ∧
      ∀ᶠ r : ℝ in atTop,
        ((s.card : ℝ) - 2) * characteristic f ⊤ r ≤
          (∑ a ∈ s, truncatedLogCounting f a r) + S r := by
  by_cases htop : (⊤ : WithTop ℂ) ∈ s
  · exact secondFundamentalTheorem_of_top_mem hf hne hs htop
  · have hne_empty : s.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨x₀, hx₀⟩ := hne_empty
    cases x₀ with
    | top => exact absurd hx₀ htop
    | coe a₀ =>
        let g : ℂ → ℂ := fun z ↦ (f z - a₀)⁻¹
        have hg : Meromorphic g := (hf.sub (Meromorphic.const a₀)).inv
        have hg_ne : ¬ ∃ c : ℂ, g =ᶠ[codiscrete ℂ] fun _ ↦ c := by
          rintro ⟨c, hc⟩
          by_cases hc0 : c = 0
          · subst hc0
            exact hne ⟨a₀, hc.mono fun z hz ↦ by
              dsimp only [g] at hz
              rw [inv_eq_zero, sub_eq_zero] at hz
              exact hz⟩
          · exact hne ⟨a₀ + c⁻¹, hc.mono fun z hz ↦ by
              dsimp only [g] at hz
              have : f z - a₀ = c⁻¹ := by rw [← hz, inv_inv]
              linear_combination this⟩
        let φ : WithTop ℂ → WithTop ℂ := fun x ↦ match x with
          | ⊤ => 0
          | (a : ℂ) => if a = a₀ then ⊤ else (((a - a₀)⁻¹ : ℂ) : WithTop ℂ)
        have hinj : Set.InjOn φ s := by
          intro x hx y hy hxy
          cases x with
          | top => exact absurd hx htop
          | coe a =>
              cases y with
              | top => exact absurd hy htop
              | coe b =>
                  dsimp only [φ] at hxy
                  by_cases ha : a = a₀ <;> by_cases hb : b = a₀
                  · rw [ha, hb]
                  · simp [ha, hb] at hxy
                  · simp [ha, hb] at hxy
                  · simp only [ha, ↓reduceIte, hb] at hxy
                    have h1 : (a - a₀)⁻¹ = (b - a₀)⁻¹ := WithTop.coe_injective hxy
                    have h2 := congrArg Inv.inv h1
                    simp only [inv_inv] at h2
                    exact congrArg WithTop.some (by linear_combination h2)
        let s' : Finset (WithTop ℂ) := s.image φ
        have hs'_card : s'.card = s.card := Finset.card_image_of_injOn hinj
        have htop_s' : (⊤ : WithTop ℂ) ∈ s' :=
          Finset.mem_image.mpr ⟨(a₀ : WithTop ℂ), hx₀, by simp [φ]⟩
        obtain ⟨S', hS', hbound'⟩ :=
          secondFundamentalTheorem_of_top_mem hg hg_ne (hs'_card ▸ hs) htop_s'
        obtain ⟨C, _, hC⟩ := abs_characteristic_inv_sub_sub_characteristic_le hf a₀
        have hS'_f : IsSmallError f S' :=
          isSmallError_of_abs_characteristic_sub_le hf hne hC hS'
        let C_err : ℝ := ((s.card : ℝ) - 2) * C
        refine ⟨fun r ↦ S' r + C_err, hS'_f.add (isSmallError_const_of_nonconst hf hne C_err), ?_⟩
        filter_upwards [hbound'] with r hr
        have hsum_eq : ∑ b ∈ s', truncatedLogCounting g b r =
            ∑ x ∈ s, truncatedLogCounting f x r := by
          rw [Finset.sum_image hinj]
          refine Finset.sum_congr rfl fun x hx ↦ ?_
          cases x with
          | top => exact absurd hx htop
          | coe a =>
              by_cases ha : a = a₀
              · subst ha
                simp only [φ, ↓reduceIte]
                rw [show g = (fun z ↦ f z - a)⁻¹ from rfl, truncatedLogCounting_inv,
                  truncatedLogCounting_zero, truncatedLogCounting_coe]
              · simp only [φ, ha, ↓reduceIte]
                rw [truncatedLogCounting_inv_sub_eq hf hne ha]
        have hT_le : characteristic f ⊤ r - C ≤ characteristic g ⊤ r := by
          have := (abs_le.mp (hC r)).1
          linarith
        have hc2_nn : 0 ≤ (s.card : ℝ) - 2 := by
          have : (3 : ℝ) ≤ s.card := by exact_mod_cast hs
          linarith
        have hmul := mul_le_mul_of_nonneg_left hT_le hc2_nn
        rw [hs'_card] at hr
        rw [← hsum_eq]
        dsimp only [C_err]
        linarith

/-! ### Multiplicity Bridge and Lemmas 2.6 & 2.8 -/

/-- **Holomorphic multiplicity bridge** (`Results_on_harmonic.tex:766-774`): for an entire
function `f`, if every zero of `f - a` has multiplicity at least `m`, then for `1 ≤ r`,
`m * N̄(r, 1 / (f - a)) ≤ N(r, 1 / (f - a))`. -/
theorem truncatedLogCounting_mul_le_logCounting_of_hasZeroMultiplicityGe {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) {a : ℂ} {m : ℕ}
    (hmul : HasZeroMultiplicityGe f Set.univ a m) {r : ℝ} (hr : 1 ≤ r) :
    (m : ℝ) * truncatedLogCounting f (a : WithTop ℂ) r ≤ logCounting f (a : WithTop ℂ) r := by
  let D : Function.locallyFinsupp ℂ ℤ := (divisor (f · - a) univ)⁺
  have hle : m • D.truncate₁ ≤ D := by
    intro z
    rw [Function.locallyFinsuppWithin.coe_nsmul, Pi.smul_apply, nsmul_eq_mul,
      Function.locallyFinsuppWithin.truncate_apply]
    have hD_nn : 0 ≤ D z := by
      dsimp only [D]; rw [Function.locallyFinsuppWithin.posPart_apply]; exact posPart_nonneg _
    rcases le_or_gt (D z) 0 with hdz0 | hdz_pos
    · have hDz : D z = 0 := le_antisymm hdz0 hD_nn
      rw [hDz]; simp
    · have hdiv_pos : 0 < divisor (f · - a) univ z := by
        dsimp only [D] at hdz_pos
        rw [Function.locallyFinsuppWithin.posPart_apply, posPart_def] at hdz_pos
        omega
      have hf_an : AnalyticAt ℂ (fun w ↦ f w - a) z := (hf.sub_const a).analyticAt z
      have hf_mero : Meromorphic (fun w ↦ f w - a) :=
        fun w ↦ ((hf.sub_const a).analyticAt w).meromorphicAt
      have hntop : meromorphicOrderAt (fun w ↦ f w - a) z ≠ ⊤ := fun htop ↦ by
        rw [hf_mero.meromorphicOn.divisor_apply (mem_univ z), htop] at hdiv_pos
        simp at hdiv_pos
      have han_ntop : analyticOrderAt (fun w ↦ f w - a) z ≠ ⊤ := fun htop ↦ by
        apply hntop
        rw [hf_an.meromorphicOrderAt_eq, htop]
        simp
      lift analyticOrderAt (fun w ↦ f w - a) z to ℕ using han_ntop with k hk
      have hdiv_eq : divisor (f · - a) univ z = k := by
        rw [hf_mero.meromorphicOn.divisor_apply (mem_univ z), hf_an.meromorphicOrderAt_eq, ← hk]
        simp
      have hk_pos : 1 ≤ k := by omega
      have hfz : f z = a := by
        have h1 : (1 : ℕ∞) ≤ analyticOrderAt (fun w ↦ f w - a) z := by
          rw [← hk]; exact_mod_cast hk_pos
        have := (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hf_an).mp h1 0
          Nat.zero_lt_one
        simpa [sub_eq_zero] using this
      have hm_le_an : (m : ℕ∞) ≤ analyticOrderAt (fun w ↦ f w - a) z := by
        rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hf_an]
        intro i hi
        rcases Nat.eq_zero_or_pos i with rfl | hi_pos
        · simp [hfz]
        · have h1 := (hasZeroMultiplicityGe_iff f Set.univ a m).mp hmul z (mem_univ z) hfz i
            hi_pos hi
          rw [iteratedDeriv_fun_sub (hf.contDiff.contDiffAt) contDiffAt_const,
            iteratedDeriv_const, ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hi_pos.ne', sub_zero]
          exact h1
      have hmk : m ≤ k := by
        rw [← hk] at hm_le_an
        exact_mod_cast hm_le_an
      have hDz_eq : D z = k := by
        dsimp only [D]; rw [Function.locallyFinsuppWithin.posPart_apply, posPart_def, hdiv_eq]
        omega
      rw [hDz_eq]
      have hmin : min (k : ℤ) 1 = 1 := by omega
      rw [hmin, mul_one]
      exact_mod_cast hmk
  have hlog := Function.locallyFinsuppWithin.logCounting_le hle hr
  rw [Function.locallyFinsuppWithin.logCounting.map_nsmul, Pi.smul_apply, nsmul_eq_mul] at hlog
  simpa only [truncatedLogCounting_coe, logCounting_coe, D] using hlog

private lemma finite_hasZeroMultiplicityGe_contradiction {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hne : ¬ ∃ c : ℂ, f = fun _ ↦ c) {m : ℕ} (hm : 2 ≤ m) {t : Finset ℂ}
    (ht_deg : (t.card : ℝ) < ((t.card : ℝ) - 1) * m)
    (ht_mul : ∀ a ∈ t, HasZeroMultiplicityGe f Set.univ a m) :
    False := by
  have hne_cod := not_codiscrete_const_of_differentiable hf hne
  have hf_mero : Meromorphic f := fun z ↦ (hf.analyticAt z).meromorphicAt
  let s : Finset (WithTop ℂ) := insert ⊤ (t.image (↑))
  have htop_not : (⊤ : WithTop ℂ) ∉ t.image (↑) := by simp
  have hs_card : s.card = t.card + 1 := by
    rw [Finset.card_insert_of_notMem htop_not,
      Finset.card_image_of_injective _ WithTop.coe_injective]
  have ht2 : 2 ≤ t.card := by
    by_contra! ht_lt
    have : (t.card : ℝ) ≤ 1 := by exact_mod_cast (by omega : t.card ≤ 1)
    nlinarith [show (2 : ℝ) ≤ m from by exact_mod_cast hm]
  have hs3 : 3 ≤ s.card := by omega
  obtain ⟨S, ⟨E, hE, hSE⟩, hsft⟩ := secondFundamentalTheorem hf_mero hne_cod s hs3
  choose C _ hC using fun a : ℂ ↦ abs_characteristic_inv_sub_sub_characteristic_le hf_mero a
  let C_tot : ℝ := ∑ a ∈ t, C a / (m : ℝ)
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  let δ : ℝ := (t.card : ℝ) - 1 - (t.card : ℝ) / (m : ℝ)
  have hδ_pos : 0 < δ := by
    dsimp only [δ]
    rw [sub_pos, div_lt_iff₀ hm_pos]
    exact ht_deg
  have hS_bound : ∀ᶠ r : ℝ in atTop, r ∉ E → |S r| ≤ (δ / 3) * characteristic f ⊤ r :=
    hSE (δ / 3) (by positivity)
  have hT_large : ∀ᶠ r : ℝ in atTop, C_tot < (δ / 3) * characteristic f ⊤ r :=
    ((tendsto_characteristic_top_atTop hf_mero hne_cod).const_mul_atTop
      (by positivity : 0 < δ / 3)).eventually_gt_atTop C_tot
  have hT_pos : ∀ᶠ r : ℝ in atTop, 0 < characteristic f ⊤ r :=
    (tendsto_characteristic_top_atTop hf_mero hne_cod).eventually_gt_atTop 0
  have hev_all := (hsft.and (eventually_ge_atTop (1 : ℝ))).and (hS_bound.and (hT_large.and hT_pos))
  obtain ⟨r, hr_notE, ⟨hr_sft, hr1⟩, hr_S, hr_C, hr_Tpos⟩ :=
    (hE.frequently_notMem.and_eventually hev_all).exists
  have htrunc_top : truncatedLogCounting f ⊤ r = 0 := by
    have hle := truncatedLogCounting_le (f := f) (a := ⊤) hr1
    rw [logCounting_top_of_differentiable hf r] at hle
    exact le_antisymm hle (truncatedLogCounting_nonneg hr1)
  have htrunc_a : ∀ a ∈ t,
      truncatedLogCounting f (a : WithTop ℂ) r ≤
        (1 / (m : ℝ)) * characteristic f ⊤ r + C a / (m : ℝ) := fun a ha ↦ by
    have hmul_le :=
      truncatedLogCounting_mul_le_logCounting_of_hasZeroMultiplicityGe hf (ht_mul a ha) hr1
    have hN_le_ch : logCounting f (a : WithTop ℂ) r ≤
        characteristic (fun z ↦ (f z - a)⁻¹) ⊤ r := by
      rw [show (fun z ↦ (f z - a)⁻¹) = (f - fun _ ↦ a)⁻¹ from rfl, characteristic, Pi.add_apply,
        proximity_inv, ← proximity_coe_eq_proximity_sub_const_zero, logCounting_inv,
        ← logCounting_coe_eq_logCounting_sub_const_zero]
      exact le_add_of_nonneg_left (proximity_nonneg r)
    have hch_le : characteristic (fun z ↦ (f z - a)⁻¹) ⊤ r ≤ characteristic f ⊤ r + C a := by
      linarith [(abs_le.mp (hC a r)).2]
    have htot : (m : ℝ) * truncatedLogCounting f (a : WithTop ℂ) r ≤
        characteristic f ⊤ r + C a := hmul_le.trans (hN_le_ch.trans hch_le)
    calc truncatedLogCounting f (a : WithTop ℂ) r
        ≤ (characteristic f ⊤ r + C a) / (m : ℝ) := (le_div_iff₀' hm_pos).mpr htot
      _ = (1 / (m : ℝ)) * characteristic f ⊤ r + C a / (m : ℝ) := by ring
  have hsum_trunc : ∑ a ∈ s, truncatedLogCounting f a r =
      ∑ a ∈ t, truncatedLogCounting f (a : WithTop ℂ) r := by
    rw [Finset.sum_insert htop_not, htrunc_top, zero_add,
      Finset.sum_image (fun _ _ _ _ h ↦ WithTop.coe_injective h)]
  have hsum_le : ∑ a ∈ t, truncatedLogCounting f (a : WithTop ℂ) r ≤
      ((t.card : ℝ) / (m : ℝ)) * characteristic f ⊤ r + C_tot := by
    calc ∑ a ∈ t, truncatedLogCounting f (a : WithTop ℂ) r
        ≤ ∑ a ∈ t, ((1 / (m : ℝ)) * characteristic f ⊤ r + C a / (m : ℝ)) :=
          Finset.sum_le_sum htrunc_a
      _ = ((t.card : ℝ) / (m : ℝ)) * characteristic f ⊤ r + C_tot := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
          dsimp only [C_tot]; ring
  have hr_Sr : S r ≤ (δ / 3) * characteristic f ⊤ r := (abs_le.mp (hr_S hr_notE)).2
  rw [hsum_trunc, hs_card] at hr_sft
  have hcard_r : (((t.card + 1 : ℕ) : ℝ) - 2) = (t.card : ℝ) - 1 := by push_cast; ring
  rw [hcard_r] at hr_sft
  nlinarith

/-- **Lemma 2.6** (`Results_on_harmonic.tex:734-737`, triple form): for any non-constant entire
function `f : ℂ → ℂ` and any three pairwise distinct values `a₁, a₂, a₃ : ℂ`, `f - a₁`,
`f - a₂`, and `f - a₃` cannot all have only zeros of multiplicity at least `2`. -/
theorem atMost_two_multTwo_entire_triple {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hne : ¬ ∃ c : ℂ, f = fun _ ↦ c) {a₁ a₂ a₃ : ℂ} (h12 : a₁ ≠ a₂) (h13 : a₁ ≠ a₃)
    (h23 : a₂ ≠ a₃) :
    ¬ (HasZeroMultiplicityGe f Set.univ a₁ 2 ∧ HasZeroMultiplicityGe f Set.univ a₂ 2 ∧
      HasZeroMultiplicityGe f Set.univ a₃ 2) := by
  rintro ⟨hm1, hm2, hm3⟩
  let t : Finset ℂ := {a₁, a₂, a₃}
  have ht_card : t.card = 3 := by
    simp [t, h12, h13, h23]
  refine finite_hasZeroMultiplicityGe_contradiction hf hne (m := 2) le_rfl (t := t) ?_ ?_
  · rw [ht_card]; norm_num
  · intro a ha
    simp only [t, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl <;> assumption

/-- **Lemma 2.6** (`Results_on_harmonic.tex:734-737`): a non-constant entire function
`f : ℂ → ℂ` has at most two values `a : ℂ` for which all zeros of `f - a` have multiplicity
at least `2`. -/
theorem atMost_two_multTwo_entire {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hne : ¬ ∃ c : ℂ, f = fun _ ↦ c) :
    {a : ℂ | HasZeroMultiplicityGe f Set.univ a 2}.encard ≤ 2 := by
  let S : Set ℂ := {a : ℂ | HasZeroMultiplicityGe f Set.univ a 2}
  change S.encard ≤ 2
  by_cases hS : S.Nonempty
  · obtain ⟨a₁, ha₁⟩ := hS
    have hdiff : (S \ {a₁}).encard ≤ 1 := by
      rw [Set.encard_le_one_iff]
      intro a₂ a₃ ⟨ha₂, hne2⟩ ⟨ha₃, hne3⟩
      by_contra h23
      exact atMost_two_multTwo_entire_triple hf hne (Ne.symm hne2) (Ne.symm hne3) h23
        ⟨ha₁, ha₂, ha₃⟩
    have hle := Set.encard_le_encard_sdiff_add_encard S {a₁}
    rw [Set.encard_singleton] at hle
    exact hle.trans (add_le_add hdiff le_rfl)
  · rw [Set.not_nonempty_iff_eq_empty.mp hS]
    simp

/-- **Lemma 2.8 (`twovaluelemma`)** (`Results_on_harmonic.tex:750-754`, pair form): for any
non-constant entire function `f : ℂ → ℂ` and any two distinct values `a₁ ≠ a₂`, `f - a₁` and
`f - a₂` cannot both have only zeros of multiplicity at least `3`. -/
theorem atMost_one_multThree_entire_pair {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hne : ¬ ∃ c : ℂ, f = fun _ ↦ c) {a₁ a₂ : ℂ} (h12 : a₁ ≠ a₂) :
    ¬ (HasZeroMultiplicityGe f Set.univ a₁ 3 ∧ HasZeroMultiplicityGe f Set.univ a₂ 3) := by
  rintro ⟨hm1, hm2⟩
  let t : Finset ℂ := {a₁, a₂}
  have ht_card : t.card = 2 := by simp [t, h12]
  refine finite_hasZeroMultiplicityGe_contradiction hf hne (m := 3) (by omega) (t := t) ?_ ?_
  · rw [ht_card]; norm_num
  · intro a ha
    simp only [t, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl <;> assumption

/-- **Lemma 2.8 (`twovaluelemma`)** (`Results_on_harmonic.tex:750-754`): a non-constant entire
function `f : ℂ → ℂ` has at most one value `a : ℂ` for which all zeros of `f - a` have
multiplicity at least `3`. -/
theorem atMost_one_multThree_entire {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hne : ¬ ∃ c : ℂ, f = fun _ ↦ c) :
    {a : ℂ | HasZeroMultiplicityGe f Set.univ a 3}.encard ≤ 1 := by
  rw [Set.encard_le_one_iff]
  intro a₁ a₂ ha₁ ha₂
  by_contra h12
  exact atMost_one_multThree_entire_pair hf hne h12 ⟨ha₁, ha₂⟩

end

end Papers.arxiv_2609_19829
