module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: JungHo Lee, Edward H. Kennedy, "Minimax
   Rates for Learning Smooth Populations of Parameters", arXiv:2610.04135,
   https://arxiv.org/abs/2610.04135. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_04135.HomogeneousLowerBound

/-!
# Homogeneous-Trial Small-$t$ and Combined Minimax Lower Bounds

Formalizes Sections 3.3–3.4 and their proofs from Lee and Kennedy (`arXiv:2610.04135`):

1. **Small-$t$ indistinguishable perturbation and lower bound** (`perturbationHomoSmall`,
   `trial_perturbation_bound`, `trialLowerBoundAmplitude`, `trialLowerBoundPlus`,
   `trialLowerBoundMinus`, `trial_lower_bound`): proves Lemma 6
   and Theorem 3.
2. **Combined bias–variance lower bound** (`lower_bound_bias_variance`): proves Corollary 1
combining Theorems 2 and 3.

## Main declarations

* `perturbationHomoSmall`, `perturbationHomoSmall_def`, `perturbationHomoSmall_self`,
  `integral_perturbationHomoSmall`, `binomialMixtureOp_perturbationHomoSmall`,
  `trial_perturbation_bound`, `trialLowerBoundAmplitude`, `trialLowerBoundAmplitude_def`,
  `trialLowerBoundPlus`, `trialLowerBoundPlus_def`, `trialLowerBoundPlus_apply`,
  `trialLowerBoundMinus`, `trialLowerBoundMinus_def`, `trialLowerBoundMinus_apply`,
  `trial_lower_bound`
* `lower_bound_bias_variance`

## Source correspondence

* `main.tex` (`arXiv:2610.04135`):
  - `\label{lem:trial_perturbation}`, `\label{thm:trial_lower_bound}`:
    `perturbationHomoSmall`, `trial_perturbation_bound`, `trialLowerBoundAmplitude`,
    `trialLowerBoundPlus`, `trialLowerBoundMinus`, `trial_lower_bound`.
  - `\label{cor:lower_bound_bias_variance}`: `lower_bound_bias_variance`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Finset MeasureTheory Polynomial Real Set
open scoped BigOperators Nat ENNReal

namespace Papers.arxiv_2610_04135

/-! ### Section 1: Small-$t$ Unobservable Perturbation and Lower Bound (Lemma 6 & Theorem 3) -/

section TrialLowerBound

/-- Small-$t$ unobservable perturbation:
$g_{J_{\mathrm{small}}}(q) = w_R(q) \sum_{k \in J_{\mathrm{small}}} \phi_k(u)\phi_k(q) /
\sum_{k \in J_{\mathrm{small}}} \phi_k(u)^2$. -/
@[expose] def perturbationHomoSmall (t R W₀ : ℕ) (u q : ℝ) : ℝ :=
  taperPoly R u q *
    (∑ k ∈ smallBlockHomo t R W₀,
      Polynomial.shiftedLegendreOrthonormal k u *
        Polynomial.shiftedLegendreOrthonormal k q) /
    (∑ k ∈ smallBlockHomo t R W₀,
      (Polynomial.shiftedLegendreOrthonormal k u) ^ 2)

/-- Definitional unfolding of `perturbationHomoSmall`. -/
lemma perturbationHomoSmall_def (t R W₀ : ℕ) (u q : ℝ) :
    perturbationHomoSmall t R W₀ u q =
      taperPoly R u q *
        (∑ k ∈ smallBlockHomo t R W₀,
          Polynomial.shiftedLegendreOrthonormal k u *
            Polynomial.shiftedLegendreOrthonormal k q) /
        (∑ k ∈ smallBlockHomo t R W₀,
          (Polynomial.shiftedLegendreOrthonormal k u) ^ 2) := rfl

/-- Normalization `perturbationHomoSmall t R W₀ u u = 1` when $u \in (0, 1)$ and the block
denominator is positive. -/
theorem perturbationHomoSmall_self {t R W₀ : ℕ} {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1)
    (hden : 0 < ∑ k ∈ smallBlockHomo t R W₀, (Polynomial.shiftedLegendreOrthonormal k u) ^ 2) :
    perturbationHomoSmall t R W₀ u u = 1 := by
  rw [perturbationHomoSmall_def, taperPoly_self hu0 hu1 R, one_mul,
    show (∑ k ∈ smallBlockHomo t R W₀,
        Polynomial.shiftedLegendreOrthonormal k u * Polynomial.shiftedLegendreOrthonormal k u) =
      ∑ k ∈ smallBlockHomo t R W₀, (Polynomial.shiftedLegendreOrthonormal k u) ^ 2 from
      Finset.sum_congr rfl fun k _ ↦ by ring, div_self hden.ne']

private lemma perturbationHomoSmall_eq_sum (t R W₀ : ℕ) (u : ℝ) :
    perturbationHomoSmall t R W₀ u =
      fun q ↦ ∑ k ∈ smallBlockHomo t R W₀,
        (Polynomial.shiftedLegendreOrthonormal k u /
          ∑ j ∈ smallBlockHomo t R W₀, (Polynomial.shiftedLegendreOrthonormal j u) ^ 2) *
          (taperPoly R u q * Polynomial.shiftedLegendreOrthonormal k q) := by
  ext q; rw [perturbationHomoSmall_def, Finset.mul_sum, Finset.sum_div]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

private lemma perturbationHomoSmall_eq_normalized (t R W₀ : ℕ) (u : ℝ) :
    perturbationHomoSmall t R W₀ u = normalizedTaperedLegendreSum (smallBlockHomo t R W₀)
      (fun _ ↦ 1) (∑ k ∈ smallBlockHomo t R W₀, (Polynomial.shiftedLegendreOrthonormal k u) ^ 2)
      R u := by
  ext q; rw [perturbationHomoSmall_def, normalizedTaperedLegendreSum_def, div_eq_inv_mul]
  simp only [one_mul]

/-- Zero mean $\int_0^1 g_{J_{\mathrm{small}}}(q)\,dq = 0$. -/
theorem integral_perturbationHomoSmall (t R W₀ : ℕ) (u : ℝ) :
    ∫ q in (0 : ℝ)..1, perturbationHomoSmall t R W₀ u q = 0 := by
  rw [perturbationHomoSmall_eq_sum, intervalIntegral.integral_finsetSum
    (f := fun k q ↦ (Polynomial.shiftedLegendreOrthonormal k u /
      ∑ j ∈ smallBlockHomo t R W₀, (Polynomial.shiftedLegendreOrthonormal j u) ^ 2) *
      (taperPoly R u q * Polynomial.shiftedLegendreOrthonormal k q))
    fun k _ ↦ (continuous_const.mul ((continuous_taperPoly R u).mul
      (Polynomial.continuous_shiftedLegendreOrthonormal k))).intervalIntegrable 0 1]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  have hk2R : 2 * R < k := by have := ((mem_smallBlockHomo_iff t R W₀ k).mp hk).1; omega
  rw [intervalIntegral.integral_const_mul,
    integral_taperPoly_mul_shiftedLegendreOrthonormal_eq_zero hk2R u, mul_zero]

private lemma binomialMixtureOp_finset_sum {ι : Type*} (t x : ℕ) (s : Finset ι)
    (f : ι → ℝ → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    binomialMixtureOp t (fun q ↦ ∑ i ∈ s, f i q) x =
      ∑ i ∈ s, binomialMixtureOp t (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [binomialMixtureOp_def]
  | @insert a s ha ih =>
    have hf_a := hf a (Finset.mem_insert_self a s)
    have hf' : ∀ i ∈ s, Continuous (f i) := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hf_s : Continuous (fun q ↦ ∑ i ∈ s, f i q) := by
      clear ha ih hf
      induction s using Finset.induction_on with
      | empty => simp [continuous_const]
      | @insert b s' hb ih' =>
        have hfun' : (fun q ↦ ∑ i ∈ insert b s', f i q) = fun q ↦ f b q + ∑ i ∈ s', f i q := by
          ext q; rw [Finset.sum_insert hb]
        rw [hfun']
        exact (hf' b (Finset.mem_insert_self b s')).add
          (ih' fun i hi ↦ hf' i (Finset.mem_insert_of_mem hi))
    have hfun : (fun q ↦ ∑ i ∈ insert a s, f i q) = f a + fun q ↦ ∑ i ∈ s, f i q := by
      ext q; rw [Finset.sum_insert ha, Pi.add_apply]
    rw [hfun, binomialMixtureOp_add t x
      (hf_a.intervalIntegrable 0 1) (hf_s.intervalIntegrable 0 1),
      Finset.sum_insert ha, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Binomial-mixture annihilation $\mathcal{B}_t g_{J_{\mathrm{small}}}(x) = 0$ for every
$x \in \mathbb{N}$. -/
theorem binomialMixtureOp_perturbationHomoSmall (t R W₀ : ℕ) (u : ℝ) (x : ℕ) :
    binomialMixtureOp t (perturbationHomoSmall t R W₀ u) x = 0 := by
  rw [perturbationHomoSmall_eq_sum]
  refine (binomialMixtureOp_finset_sum t x (smallBlockHomo t R W₀) _
    fun k _ ↦ continuous_const.mul ((continuous_taperPoly R u).mul
      (Polynomial.continuous_shiftedLegendreOrthonormal k))).trans ?_
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  have hkt : t + 2 * R < k := Nat.lt_of_succ_le ((mem_smallBlockHomo_iff t R W₀ k).mp hk).1
  change binomialMixtureOp t
      ((Polynomial.shiftedLegendreOrthonormal k u /
          ∑ j ∈ smallBlockHomo t R W₀, (Polynomial.shiftedLegendreOrthonormal j u) ^ 2) •
        fun q ↦ taperPoly R u q * Polynomial.shiftedLegendreOrthonormal k q) x = 0
  rw [binomialMixtureOp_smul,
    binomialMixtureOp_taperPoly_mul_shiftedLegendreOrthonormal_eq_zero hkt u x, mul_zero]

private lemma exists_perturbationHomoSmall_iteratedDeriv_bound {δ : ℝ}
    (hδ : δ ∈ Set.Ioo (0 : ℝ) (1 / 2)) {r R W₀ : ℕ} (hR : r + 2 ≤ R) (hW₀ : 1 ≤ W₀)
    {c_blk : ℝ} (hc_blk : 0 < c_blk)
    (hblock : ∀ u ∈ Set.Icc δ (1 - δ), ∀ a : ℕ,
      c_blk * (W₀ : ℝ) ≤ ∑ k ∈ indexBlock a W₀, (Polynomial.shiftedLegendreOrthonormal k u) ^ 2) :
    ∃ C > 0, ∀ t : ℕ, 1 ≤ t → ∀ u ∈ Set.Icc δ (1 - δ), ∀ j ≤ r + 1, ∀ q ∈ Set.Icc (0 : ℝ) 1,
      |iteratedDeriv j (perturbationHomoSmall t R W₀ u) q| ≤ C * (t : ℝ) ^ j := by
  obtain ⟨C_td, hC_td_pos, hC_td⟩ := exists_tapered_legendre_iteratedDeriv_bound hδ R r hR
  obtain ⟨C_φ, hC_φ_pos, hC_φ⟩ := exists_shiftedLegendreOrthonormal_bound hδ
  let M_scale : ℝ := ((1 + 2 * R + W₀ : ℕ) : ℝ) ^ (r + 1)
  have hM_scale_pos : 0 < M_scale := by positivity
  refine ⟨C_td * C_φ * M_scale / c_blk, by positivity, fun t ht u hu j hj q hq ↦ ?_⟩
  let den : ℝ := ∑ k ∈ smallBlockHomo t R W₀, (Polynomial.shiftedLegendreOrthonormal k u) ^ 2
  have hden_ge : c_blk * (W₀ : ℝ) ≤ den := hblock u hu (t + 2 * R)
  have hW₀_pos : (0 : ℝ) < (W₀ : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hW₀)
  have hden_pos : 0 < den := lt_of_lt_of_le (mul_pos hc_blk hW₀_pos) hden_ge
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one ht)
  rw [perturbationHomoSmall_eq_normalized]
  refine (abs_iteratedDeriv_normalizedTaperedLegendreSum_le (smallBlockHomo t R W₀)
    (fun _ ↦ 1) hden_pos (fun _ _ ↦ zero_le_one) hu hq hj
    (fun k hk ↦ by have := ((mem_smallBlockHomo_iff t R W₀ k).mp hk).1; omega)
    hC_φ hC_td).trans ?_
  have hsum_t :
      (∑ k ∈ smallBlockHomo t R W₀, (1 : ℝ) * (k : ℝ) ^ j) ≤
        (W₀ : ℝ) * (M_scale * (t : ℝ) ^ j) := by
    refine (Finset.sum_le_sum fun k hk ↦ ?_).trans_eq
      (by rw [Finset.sum_const, card_smallBlockHomo, nsmul_eq_mul])
    have hk_hi := ((mem_smallBlockHomo_iff t R W₀ k).mp hk).2
    have hk_le : (k : ℝ) ≤ ((1 + 2 * R + W₀ : ℕ) : ℝ) * (t : ℝ) := by
      exact_mod_cast (show k ≤ (1 + 2 * R + W₀) * t by nlinarith)
    rw [one_mul]
    exact (pow_le_pow_left₀ (Nat.cast_nonneg k) hk_le j).trans
      ((mul_pow _ _ j).le.trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_cast; omega) hj) (pow_nonneg ht_pos.le j)))
  calc C_td * C_φ * (den⁻¹ * ∑ k ∈ smallBlockHomo t R W₀, (1 : ℝ) * (k : ℝ) ^ j)
      ≤ C_td * C_φ * ((c_blk * (W₀ : ℝ))⁻¹ * ((W₀ : ℝ) * (M_scale * (t : ℝ) ^ j))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul (inv_anti₀ (mul_pos hc_blk hW₀_pos) hden_ge)
          hsum_t (Finset.sum_nonneg fun _ _ ↦ by positivity)
          (inv_nonneg.mpr (mul_pos hc_blk hW₀_pos).le))
          (by positivity)
    _ = C_td * C_φ * M_scale / c_blk * (t : ℝ) ^ j := by field_simp [hc_blk.ne', hW₀_pos.ne']

/-- **Lemma 6**: for $R \ge \lfloor s \rfloor^* + 2$, there
exists $C > 0$ such that $\|g_{J_{\mathrm{small}}}\|_{C^s([0, 1])} \le C t^s$ uniformly over
$t \ge 1$ and $u \in [\delta, 1 - \delta]$. -/
theorem trial_perturbation_bound {s : ℝ} (hs : 0 < s) {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {R W₀ : ℕ} (hR : Real.holderIntPart s + 2 ≤ R) (hW₀ : 1 ≤ W₀)
    {c_blk : ℝ} (hc_blk : 0 < c_blk)
    (hblock : ∀ u ∈ Set.Icc δ (1 - δ), ∀ a : ℕ,
      c_blk * (W₀ : ℝ) ≤ ∑ k ∈ indexBlock a W₀, (Polynomial.shiftedLegendreOrthonormal k u) ^ 2) :
    ∃ C > 0, ∀ t : ℕ, 1 ≤ t → ∀ u ∈ Set.Icc δ (1 - δ),
      Real.holderNormIcc s (perturbationHomoSmall t R W₀ u) ≤ C * (t : ℝ) ^ s := by
  obtain ⟨C_d, hC_d_pos, hderiv⟩ :=
    exists_perturbationHomoSmall_iteratedDeriv_bound hδ hR hW₀ hc_blk hblock
  refine ⟨((Real.holderIntPart s : ℝ) + 3) * C_d, by positivity, fun t ht u hu ↦ ?_⟩
  have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  rw [perturbationHomoSmall_eq_normalized]
  exact holderNormIcc_le_of_iteratedDeriv_bounds hs hC_d_pos.le ht1
    (contDiff_normalizedTaperedLegendreSum _ _ _ R u _)
    (fun j hj q hq ↦ by
      rw [← perturbationHomoSmall_eq_normalized]; exact hderiv t ht u hu j hj q hq)

/-- Small-$t$ perturbation amplitude $\Delta_t = c t^{-s}$ from Definition 2. -/
@[expose] def trialLowerBoundAmplitude (c s : ℝ) (t : ℕ) : ℝ :=
  c * (t : ℝ) ^ (-s)

/-- Definitional unfolding of `trialLowerBoundAmplitude`. -/
lemma trialLowerBoundAmplitude_def (c s : ℝ) (t : ℕ) :
    trialLowerBoundAmplitude c s t = c * (t : ℝ) ^ (-s) := rfl

/-- Upper hypothesis density $p_{+, \Delta_t}(q) = 1 + \Delta_t g_{J_{\mathrm{small}}}(q)$
from Definition 2. -/
@[expose] def trialLowerBoundPlus (c s : ℝ) (t R W₀ : ℕ) (u q : ℝ) : ℝ :=
  1 + trialLowerBoundAmplitude c s t * perturbationHomoSmall t R W₀ u q

/-- Definitional unfolding of `trialLowerBoundPlus`. -/
lemma trialLowerBoundPlus_def (c s : ℝ) (t R W₀ : ℕ) (u : ℝ) :
    trialLowerBoundPlus c s t R W₀ u =
      fun q ↦ 1 + trialLowerBoundAmplitude c s t * perturbationHomoSmall t R W₀ u q := rfl

/-- Pointwise evaluation of `trialLowerBoundPlus`. -/
@[simp, grind =]
theorem trialLowerBoundPlus_apply (c s : ℝ) (t R W₀ : ℕ) (u q : ℝ) :
    trialLowerBoundPlus c s t R W₀ u q =
      1 + trialLowerBoundAmplitude c s t * perturbationHomoSmall t R W₀ u q := rfl

/-- Lower hypothesis density $p_{-, \Delta_t}(q) = 1 - \Delta_t g_{J_{\mathrm{small}}}(q)$
from Definition 2. -/
@[expose] def trialLowerBoundMinus (c s : ℝ) (t R W₀ : ℕ) (u q : ℝ) : ℝ :=
  1 - trialLowerBoundAmplitude c s t * perturbationHomoSmall t R W₀ u q

/-- Definitional unfolding of `trialLowerBoundMinus`. -/
lemma trialLowerBoundMinus_def (c s : ℝ) (t R W₀ : ℕ) (u : ℝ) :
    trialLowerBoundMinus c s t R W₀ u =
      fun q ↦ 1 - trialLowerBoundAmplitude c s t * perturbationHomoSmall t R W₀ u q := rfl

/-- Pointwise evaluation of `trialLowerBoundMinus`. -/
@[simp, grind =]
theorem trialLowerBoundMinus_apply (c s : ℝ) (t R W₀ : ℕ) (u q : ℝ) :
    trialLowerBoundMinus c s t R W₀ u q =
      1 - trialLowerBoundAmplitude c s t * perturbationHomoSmall t R W₀ u q := rfl

/-- **Theorem 3 (`\label{thm:trial_lower_bound}`, small-$t$ lower bound)**:
for $u \in [\delta, 1 - \delta]$ and $L, p_{\max} > 1$, there exists $c_{\mathrm{lb}} > 0$ such
that for all $n \ge 1$ and $t \ge 1$, $c_{\mathrm{lb}} t^{-s} \le \mathcal{R}_{n,t}$. -/
theorem trial_lower_bound {s : ℝ} (hs : 0 < s) {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {u : ℝ} (hu : u ∈ Set.Icc δ (1 - δ)) {L pMax : ℝ} (hL : 1 < L) (hpMax : 1 < pMax) :
    ∃ c_lb > 0, ∀ n : ℕ, 1 ≤ n → ∀ t : ℕ, 1 ≤ t →
      c_lb * (t : ℝ) ^ (-s) ≤ minimaxRisk n t s L pMax u := by
  let R : ℕ := Real.holderIntPart s + 2
  obtain ⟨W₀, c_blk, _, hW₀, hc_blk, _, hblock⟩ := exists_legendre_block_bounds hδ
  have hblock_W₀ : ∀ u' ∈ Set.Icc δ (1 - δ), ∀ a : ℕ,
      c_blk * (W₀ : ℝ) ≤ ∑ k ∈ indexBlock a W₀, (Polynomial.shiftedLegendreOrthonormal k u') ^ 2 :=
    fun u' hu' a ↦ (hblock u' hu' a W₀ le_rfl).1
  obtain ⟨C_d, hC_d_pos, hderiv⟩ :=
    exists_perturbationHomoSmall_iteratedDeriv_bound hδ le_rfl hW₀ hc_blk hblock_W₀
  obtain ⟨C_H, hC_H_pos, hholder⟩ :=
    trial_perturbation_bound hs hδ le_rfl hW₀ hc_blk hblock_W₀
  have hmargin : 0 < min (L - 1) (pMax - 1) := lt_min (sub_pos.mpr hL) (sub_pos.mpr hpMax)
  let c : ℝ := min ((min (L - 1) (pMax - 1)) / C_H) ((1 / 2) / C_H)
  have hc_pos : 0 < c := lt_min (div_pos hmargin hC_H_pos) (div_pos (by norm_num) hC_H_pos)
  refine ⟨c, hc_pos, fun n _ t ht ↦ ?_⟩
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one ht)
  have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have hu0 : 0 < u := lt_of_lt_of_le hδ.1 hu.1
  have hu1 : u < 1 := by linarith [hδ.1, hu.2]
  let Δ : ℝ := trialLowerBoundAmplitude c s t
  have hΔ_nn : 0 ≤ Δ := mul_nonneg hc_pos.le (Real.rpow_nonneg ht_pos.le _)
  have hden_pos :
      0 < ∑ k ∈ smallBlockHomo t R W₀, (Polynomial.shiftedLegendreOrthonormal k u) ^ 2 :=
    lt_of_lt_of_le (mul_pos hc_blk (Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hW₀)))
      (hblock_W₀ u hu (t + 2 * R))
  obtain ⟨hg_cd, hpPlus_mem, hpMinus_mem, hpMinus_ge, hsep⟩ :=
    symmetric_perturbation_two_hypotheses hs hL hpMax hC_d_pos hC_H_pos ht_pos ht1 hΔ_nn le_rfl
      (by rw [perturbationHomoSmall_eq_normalized]
          exact contDiff_normalizedTaperedLegendreSum _ _ _ R u _)
      (hderiv t ht u hu) (hholder t ht u hu)
      (integral_perturbationHomoSmall t R W₀ u)
      (perturbationHomoSmall_self hu0 hu1 hden_pos)
  have heq_law := binomialMixtureMeasure_eq_of_perturbation_zero t
    ((mem_holderDensityClass_iff s L pMax _).mp hpPlus_mem).2.2.1.continuousOn
    ((mem_holderDensityClass_iff s L pMax _).mp hpPlus_mem).1
    ((mem_holderDensityClass_iff s L pMax _).mp hpMinus_mem).2.2.1.continuousOn
    (fun q hq ↦ le_trans (by norm_num) (hpMinus_ge q hq))
    hg_cd.continuousOn (fun _ _ ↦ ⟨rfl, rfl⟩) (binomialMixtureOp_perturbationHomoSmall t R W₀ u)
  exact minimaxRisk_ge_of_eq_laws n t hpPlus_mem hpMinus_mem ⟨hu0.le, hu1.le⟩ hsep heq_law

end TrialLowerBound

/-! ### Section 6: Combined Bias–Variance Lower Bound (Corollary 1) -/

section CombinedLowerBound

/-- **Corollary 1**: combining Theorems 2 and 3 yields
$\mathcal{R}_{n,t} \gtrsim \min_{m \in \mathcal{M}_t} \{m^{-s} + \sqrt{S_m(u)/n}\}$ uniformly over
$n \ge 1$, $t \ge t_0$, and $u \in [\delta, 1 - \delta]$. -/
theorem lower_bound_bias_variance {s : ℝ} (hs : 0 < s)
    {δ : ℝ} {R W₀ : ℕ} {c_blk C_blk ρ : ℝ} {m₀ t₀ : ℕ}
    (h : IsAdmissibleHomoConstants δ (Real.holderIntPart s) R W₀ c_blk C_blk ρ m₀ t₀)
    {u : ℝ} (hu : u ∈ Set.Icc δ (1 - δ))
    {L pMax : ℝ} (hL : 1 < L) (hpMax : 1 < pMax) :
    ∃ c_lb > 0, ∀ n : ℕ, 1 ≤ n → ∀ t : ℕ, t₀ ≤ t →
      ∃ m ∈ admissibleDegreesHomo ρ m₀ t,
        c_lb * ((m : ℝ) ^ (-s) + Real.sqrt (invEigenSum t m u / (n : ℝ))) ≤
          minimaxRisk n t s L pMax u := by
  obtain ⟨c₁, hc₁_pos, hstat⟩ := stat_lower_bound hs h hu hL hpMax
  obtain ⟨c₂, hc₂_pos, htrial⟩ := trial_lower_bound hs h.hδ hu hL hpMax
  obtain ⟨C_φ, _, hC_φ⟩ := exists_shiftedLegendreOrthonormal_bound h.hδ
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr h.hρ.2
  have hm₀_ge4 : 4 ≤ m₀ := by
    have := h.hW₀; have := (le_max_left _ _).trans h.hm₀; omega
  have hm₀_pos : (0 : ℝ) < (m₀ : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2ρ_pos : 0 < (2 / ρ) ^ s := Real.rpow_pos_of_pos (div_pos zero_lt_two h.hρ.1) s
  let C_m₀ : ℝ := C_φ ^ 2 * ((m₀ : ℝ) + 1) * Real.exp (2 * ρ * (m₀ : ℝ) / (1 - ρ))
  have hC_m₀_nn : 0 ≤ C_m₀ := by positivity
  let k₁ : ℝ := c₁ / (1 + Real.sqrt C_m₀ * (m₀ : ℝ) ^ s)
  let k₂ : ℝ := c₁ / ((2 : ℝ) ^ s + 1)
  let k₃ : ℝ := ((2 / ρ) ^ s / c₂ + 1 / c₁)⁻¹
  have hk₁_pos : 0 < k₁ := by positivity
  have hk₂_pos : 0 < k₂ := by positivity
  have hk₃_pos : 0 < k₃ :=
    inv_pos.mpr (add_pos (div_pos h2ρ_pos hc₂_pos) (div_pos zero_lt_one hc₁_pos))
  let c_lb : ℝ := min k₁ (min k₂ k₃)
  refine ⟨c_lb, lt_min hk₁_pos (lt_min hk₂_pos hk₃_pos), fun n hn t ht ↦ ?_⟩
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have ht1 : 1 ≤ t := one_le_of_ge_t₀ h ht
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one ht1)
  let a : ℕ → ℝ := fun k ↦ (k : ℝ) ^ (-s)
  let b : ℕ → ℝ := fun k ↦ Real.sqrt (invEigenSum t k u / (n : ℝ))
  let M : ℕ := Nat.floor (ρ * (t : ℝ))
  have hm₀_mem : m₀ ∈ admissibleDegreesHomo ρ m₀ t :=
    (nonempty_admissibleDegreesHomo h ht).choose_spec |> fun hm' ↦
      (mem_admissibleDegreesHomo_iff ρ m₀ t m₀).mpr
        ⟨le_rfl, (le_of_mem_admissibleDegreesHomo hm').trans
          ((mem_admissibleDegreesHomo_iff ρ m₀ t _).mp hm').2⟩
  have hM_mem : M ∈ admissibleDegreesHomo ρ m₀ t :=
    (mem_admissibleDegreesHomo_iff ρ m₀ t M).mpr
      ⟨((mem_admissibleDegreesHomo_iff ρ m₀ t m₀).mp hm₀_mem).2, le_rfl⟩
  by_cases hcross : ∃ k ∈ admissibleDegreesHomo ρ m₀ t, a k ≤ b k
  · let crossSet : Finset ℕ := (admissibleDegreesHomo ρ m₀ t).filter (fun k ↦ a k ≤ b k)
    have hcross_ne : crossSet.Nonempty := by
      obtain ⟨k, hk, hkab⟩ := hcross; exact ⟨k, Finset.mem_filter.mpr ⟨hk, hkab⟩⟩
    let mStar : ℕ := crossSet.min' hcross_ne
    have hmStar_mem := (Finset.mem_filter.mp (Finset.min'_mem crossSet hcross_ne)).1
    have hmStar_ab := (Finset.mem_filter.mp (Finset.min'_mem crossSet hcross_ne)).2
    have hmStar_ge := le_of_mem_admissibleDegreesHomo hmStar_mem
    have hmStar_le_M := ((mem_admissibleDegreesHomo_iff ρ m₀ t mStar).mp hmStar_mem).2
    rcases eq_or_lt_of_le hmStar_ge with hmStar_eq | hmStar_gt
    · rw [← hmStar_eq] at hmStar_ab
      refine ⟨m₀, hm₀_mem, ?_⟩
      have hm₀_le_ρt := cast_le_mul_of_mem_admissibleDegreesHomo h.hρ.1.le hm₀_mem
      have hm₀_t : m₀ ≤ t := (Nat.le_add_right m₀ (2 * R)).trans
        (add_two_mul_le_of_mem_admissibleDegreesHomo h ht hm₀_mem)
      have hSm₀_le : invEigenSum t m₀ u ≤ C_m₀ := by
        rw [invEigenSum_def]
        have hconst :
            (∑ _ ∈ Finset.range (m₀ + 1),
              Real.exp (2 * ρ * (m₀ : ℝ) / (1 - ρ)) * C_φ ^ 2) = C_m₀ := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
          dsimp only [C_m₀]; ring
        refine (Finset.sum_le_sum fun k hk ↦ ?_).trans_eq hconst
        have hlam_le := inv_anti₀ (bernsteinDurrmeyerEigenval_pos hm₀_t)
          (bernsteinDurrmeyerEigenval_antitone t
            (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
        have hexp :
            (bernsteinDurrmeyerEigenval t m₀)⁻¹ ≤
              Real.exp (2 * ρ * (m₀ : ℝ) / (1 - ρ)) := by
          refine (inv_bernsteinDurrmeyerEigenval_le_exp h.hρ.1 h.hρ.2 hm₀_le_ρt).trans
            (Real.exp_le_exp.mpr ?_)
          have hsq : (m₀ : ℝ) ^ 2 / (t : ℝ) ≤ ρ * (m₀ : ℝ) := by
            rw [div_le_iff₀ ht_pos]; nlinarith [hm₀_pos]
          calc (2 / (1 - ρ)) * ((m₀ : ℝ) ^ 2 / (t : ℝ))
              ≤ (2 / (1 - ρ)) * (ρ * (m₀ : ℝ)) :=
                mul_le_mul_of_nonneg_left hsq (by positivity)
            _ = 2 * ρ * (m₀ : ℝ) / (1 - ρ) := by ring
        have hphi_sq : (Polynomial.shiftedLegendreOrthonormal k u) ^ 2 ≤ C_φ ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hC_φ k u hu) 2
        exact mul_le_mul (hlam_le.trans hexp) hphi_sq (sq_nonneg _) (Real.exp_pos _).le
      have hbm₀_le : b m₀ ≤ (Real.sqrt C_m₀ * (m₀ : ℝ) ^ s) * a m₀ := by
        have hsqrt := Real.sqrt_le_sqrt
          ((div_le_self (invEigenSum_nonneg t m₀ u) hn1).trans hSm₀_le)
        refine hsqrt.trans_eq ?_
        dsimp only [a]
        rw [mul_assoc (Real.sqrt C_m₀), ← Real.rpow_add hm₀_pos, add_neg_cancel,
          Real.rpow_zero, mul_one]
      have hstat_m₀ : c₁ * a m₀ ≤ minimaxRisk n t s L pMax u := by
        have h := hstat n hn t ht m₀ hm₀_mem; rwa [min_eq_left hmStar_ab] at h
      calc c_lb * (a m₀ + b m₀)
          ≤ k₁ * ((1 + Real.sqrt C_m₀ * (m₀ : ℝ) ^ s) * a m₀) :=
            mul_le_mul (min_le_left _ _) (by linarith)
              (add_nonneg (Real.rpow_nonneg hm₀_pos.le _) (Real.sqrt_nonneg _)) hk₁_pos.le
        _ ≤ minimaxRisk n t s L pMax u := by
            rw [show k₁ * ((1 + Real.sqrt C_m₀ * (m₀ : ℝ) ^ s) * a m₀) = c₁ * a m₀ by
              dsimp only [k₁]; field_simp [(by positivity : 1 + Real.sqrt C_m₀ * (m₀ : ℝ) ^ s ≠ 0)]]
            exact hstat_m₀
    · let mPrev : ℕ := mStar - 1
      have hmPrev_mem : mPrev ∈ admissibleDegreesHomo ρ m₀ t :=
        (mem_admissibleDegreesHomo_iff ρ m₀ t mPrev).mpr ⟨by omega, by omega⟩
      refine ⟨mPrev, hmPrev_mem, ?_⟩
      have hmPrev_lt : b mPrev < a mPrev := by
        by_contra hle; push Not at hle
        have := Finset.min'_le crossSet mPrev (Finset.mem_filter.mpr ⟨hmPrev_mem, hle⟩); omega
      have hmPrev_pos : (0 : ℝ) < (mPrev : ℝ) := Nat.cast_pos.mpr (by omega)
      have hmStar_pos : (0 : ℝ) < (mStar : ℝ) := Nat.cast_pos.mpr (by omega)
      have haPrev_le : a mPrev ≤ (2 : ℝ) ^ s * a mStar := by
        have hpos_rpow := Real.rpow_le_rpow hmStar_pos.le
          (by exact_mod_cast (show mStar ≤ 2 * mPrev by omega) : (mStar : ℝ) ≤ 2 * (mPrev : ℝ))
          hs.le
        rw [Real.mul_rpow zero_le_two hmPrev_pos.le] at hpos_rpow
        have h1 : a mPrev * (mStar : ℝ) ^ s ≤ (2 : ℝ) ^ s :=
          (mul_le_mul_of_nonneg_left hpos_rpow (Real.rpow_nonneg hmPrev_pos.le _)).trans_eq (by
            rw [mul_comm ((mPrev : ℝ) ^ (-s)), mul_assoc ((2 : ℝ) ^ s),
              ← Real.rpow_add hmPrev_pos, add_neg_cancel, Real.rpow_zero, mul_one])
        have h2 := (le_mul_inv_iff₀ (Real.rpow_pos_of_pos hmStar_pos s)).mpr h1
        rwa [← Real.rpow_neg hmStar_pos.le] at h2
      have hstat_Star : c₁ * a mStar ≤ minimaxRisk n t s L pMax u := by
        have h := hstat n hn t ht mStar hmStar_mem; rwa [min_eq_left hmStar_ab] at h
      have hstat_Prev : c₁ * b mPrev ≤ minimaxRisk n t s L pMax u := by
        have h := hstat n hn t ht mPrev hmPrev_mem; rwa [min_eq_right hmPrev_lt.le] at h
      have hden_ne : (2 : ℝ) ^ s + 1 ≠ 0 := by positivity
      calc c_lb * (a mPrev + b mPrev)
          ≤ k₂ * ((2 : ℝ) ^ s * a mStar + b mPrev) :=
            mul_le_mul ((min_le_right _ _).trans (min_le_left _ _)) (by linarith)
              (add_nonneg (Real.rpow_nonneg hmPrev_pos.le _) (Real.sqrt_nonneg _)) hk₂_pos.le
        _ ≤ ((2 : ℝ) ^ s * minimaxRisk n t s L pMax u + minimaxRisk n t s L pMax u) /
              ((2 : ℝ) ^ s + 1) := by
            rw [show k₂ * ((2 : ℝ) ^ s * a mStar + b mPrev) =
                ((2 : ℝ) ^ s * (c₁ * a mStar) + c₁ * b mPrev) / ((2 : ℝ) ^ s + 1) by
              dsimp only [k₂]; field_simp [hden_ne]]
            exact div_le_div_of_nonneg_right
              (add_le_add (mul_le_mul_of_nonneg_left hstat_Star (by positivity)) hstat_Prev)
              (by positivity)
        _ = minimaxRisk n t s L pMax u := by field_simp [hden_ne]
  · push Not at hcross
    refine ⟨M, hM_mem, ?_⟩
    have hM_lt : b M < a M := hcross M hM_mem
    have hM_ge_m₀ := le_of_mem_admissibleDegreesHomo hM_mem
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
    have hρt_ge1 : 1 ≤ ρ * (t : ℝ) := by
      have := cast_le_mul_of_mem_admissibleDegreesHomo h.hρ.1.le hm₀_mem
      have : (1 : ℝ) ≤ (m₀ : ℝ) := by exact_mod_cast (by omega : 1 ≤ m₀)
      linarith
    have hM_ge_half : (ρ / 2) * (t : ℝ) ≤ (M : ℝ) := by
      have hfl : ρ * (t : ℝ) - 1 < (M : ℝ) := Nat.sub_one_lt_floor (ρ * (t : ℝ))
      have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : 1 ≤ M)
      linarith
    have haM_le : a M ≤ (2 / ρ) ^ s * (t : ℝ) ^ (-s) := by
      have h1 := Real.rpow_le_rpow (mul_pos (half_pos h.hρ.1) ht_pos).le hM_ge_half hs.le
      rw [Real.mul_rpow (half_pos h.hρ.1).le ht_pos.le] at h1
      have h2 : a M * ((ρ / 2) ^ s * (t : ℝ) ^ s) ≤ 1 :=
        (mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hM_pos.le _)).trans_eq (by
          rw [← Real.rpow_add hM_pos, neg_add_cancel, Real.rpow_zero])
      calc a M ≤ 1 / ((ρ / 2) ^ s * (t : ℝ) ^ s) :=
            (le_div_iff₀ (mul_pos (Real.rpow_pos_of_pos (half_pos h.hρ.1) s)
              (Real.rpow_pos_of_pos ht_pos s))).mpr h2
        _ = (2 / ρ) ^ s * (t : ℝ) ^ (-s) := by
            rw [one_div, mul_inv, ← Real.inv_rpow (half_pos h.hρ.1).le, inv_div,
              ← Real.rpow_neg ht_pos.le]
    have hstat_M : c₁ * b M ≤ minimaxRisk n t s L pMax u := by
      have h := hstat n hn t ht M hM_mem; rwa [min_eq_right hM_lt.le] at h
    have htrial_t := htrial n hn t ht1
    have hcoef_pos : 0 < (2 / ρ) ^ s / c₂ + 1 / c₁ := by positivity
    calc c_lb * (a M + b M)
        ≤ k₃ * ((2 / ρ) ^ s * (t : ℝ) ^ (-s) + b M) :=
          mul_le_mul ((min_le_right _ _).trans (min_le_right _ _)) (by linarith)
            (add_nonneg (Real.rpow_nonneg hM_pos.le _) (Real.sqrt_nonneg _)) hk₃_pos.le
      _ ≤ k₃ * ((2 / ρ) ^ s * (minimaxRisk n t s L pMax u / c₂) +
            minimaxRisk n t s L pMax u / c₁) :=
          mul_le_mul_of_nonneg_left (add_le_add
            (mul_le_mul_of_nonneg_left ((le_div_iff₀ hc₂_pos).mpr
              (by linarith [mul_comm c₂ ((t : ℝ) ^ (-s))])) (by positivity))
            ((le_div_iff₀ hc₁_pos).mpr (by linarith [mul_comm c₁ (b M)]))) hk₃_pos.le
      _ = minimaxRisk n t s L pMax u := by
          dsimp only [k₃]
          rw [show ((2 / ρ) ^ s / c₂ + 1 / c₁)⁻¹ *
                ((2 / ρ) ^ s * (minimaxRisk n t s L pMax u / c₂) +
                  minimaxRisk n t s L pMax u / c₁) =
              (((2 / ρ) ^ s / c₂ + 1 / c₁)⁻¹ * ((2 / ρ) ^ s / c₂ + 1 / c₁)) *
                minimaxRisk n t s L pMax u by ring,
            inv_mul_cancel₀ hcoef_pos.ne', one_mul]

end CombinedLowerBound

end Papers.arxiv_2610_04135
