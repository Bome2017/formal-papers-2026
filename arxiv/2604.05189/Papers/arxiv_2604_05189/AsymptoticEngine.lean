module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bosco Nyandwi, Christian Hägg, Celestin
   Kurujyibwami, Leon Fidele Ruganzu Uwimbabazi, "Voronoi limit measures for iterates of
   constant-coefficient differential operators on rational functions with simple poles",
   arXiv:2604.05189v1, https://arxiv.org/abs/2604.05189. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_05189.LimitPotential

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Unified Asymptotic Engine for Differential Operator Iterates

Under the unified hypotheses $\deg B \ge 1$, $bm - r > 0$, and either $r = 0$ or $\deg A < \deg B$,
this module establishes the core potential-theoretic convergence and divergence theorems for
iterates $P(D)^n(A/B)$ under standard Lean axioms:

- **Pointwise convergence**: $\widehat{\mathcal{L}}_{\mu_n}(z) \to \Theta_{m,r}(z)$ at every point
  $z \notin V_S \cup S$.
- **Local $L^1(\mathbb{C})$ and vague convergence**: $\widehat{\mathcal{L}}_{\mu_n} \to
  \Theta_{m,r}$ in $L^1_{\mathrm{loc}}(\mathbb{C})$ (both real and extended-real) and vague
  convergence $\mu_n \to \mu_{c,r}$ on $\mathbb{C}$.
- **Divergence for $r < m$**: the factorial shift $(\log((mn)!) - \log((rn)!))/d_n \to +\infty$,
  the unshifted potentials $\mathcal{L}_{\mu_n}(z)$ diverge to $+\infty$ off $V_S \cup S$, and the
  unshifted potentials have no limit in $L^1_{\mathrm{loc}}(\mathbb{C})$.
- **Transfer and away-from-Voronoi lemmas**: invariance of $L^1_{\mathrm{loc}}$ and vague limits
  under eventual equality of iterate numerators (for passing to the proper part), and vanishing of
  $\mu_n(K)$ on compact sets $K$ disjoint from $V_S$.

## Main declarations

- `Papers.arxiv_2604_05189.tendsto_shiftedLogPotential_pointwise`,
  `Papers.arxiv_2604_05189.tendstoL1Loc_shiftedLogPotential`,
  `Papers.arxiv_2604_05189.tendstoVaguely_zeroCountingMeasure_iterNum`.
- `Papers.arxiv_2604_05189.tendsto_factorial_shift_div_natDegree_iterNum_atTop`,
  `Papers.arxiv_2604_05189.tendsto_logPotential_iterNum_atTop`,
  `Papers.arxiv_2604_05189.not_exists_tendstoL1Loc_logPotential_iterNum`.
- `Papers.arxiv_2604_05189.transfer_asymptotics_of_eventually_iterNum_eq`,
  `Papers.arxiv_2604_05189.away_from_voronoi_of_tendstoVaguely`.

## Source correspondence

Reference: `Paper3BoscoArxiv.tex` (`arXiv:2604.05189v1`).

- Section 4.4, Theorem 13 (`\label{thr5:mainm}`, Steps 1–3) and Section 5.3, Theorem 18
  (`\label{thr:r_positive}`, Steps 1–3): `tendsto_shiftedLogPotential_pointwise`,
  `tendstoL1Loc_shiftedLogPotential`, `tendstoVaguely_zeroCountingMeasure_iterNum`,
  `tendsto_factorial_shift_div_natDegree_iterNum_atTop`, `tendsto_logPotential_iterNum_atTop`,
  `not_exists_tendstoL1Loc_logPotential_iterNum`, `transfer_asymptotics_of_eventually_iterNum_eq`.
- Corollaries 15 and 19 (`\label{cor:away_from_V}`, `\label{cor:away_from_V_r}`):
  `away_from_voronoi_of_tendstoVaguely`.

-/

public section

open Filter MeasureTheory Metric Polynomial Set
open scoped Distributions ENNReal Laplacian Topology

namespace Papers.arxiv_2604_05189

/-! ### Unified Asymptotic Engine ($\deg B \ge 1$ and $bm - r > 0$) -/

private lemma locallyIntegrable_shiftedLogPotential (q A B : Polynomial ℂ) (n : ℕ) :
    LocallyIntegrable (shiftedLogPotential q A B n) volume := by
  rw [funext (shiftedLogPotential_def q A B n)]
  have := isFiniteMeasure_zeroCountingMeasure (iterNum q A B n)
  obtain ⟨R, _, hR⟩ := exists_closedBall_compl_zeroCountingMeasure_eq_zero (iterNum q A B n)
  exact (locallyIntegrable_logPotential ⟨R, hR⟩).sub (locallyIntegrable_const _)

private lemma shiftedERealLogPotential_ae_eq_coe (q A B : Polynomial ℂ) (n : ℕ) :
    shiftedERealLogPotential q A B n =ᵐ[volume]
      fun z ↦ (shiftedLogPotential q A B n z : EReal) := by
  have := isFiniteMeasure_zeroCountingMeasure (iterNum q A B n)
  obtain ⟨R, _, hR⟩ := exists_closedBall_compl_zeroCountingMeasure_eq_zero (iterNum q A B n)
  filter_upwards [erealLogPotential_ae_eq_coe_logPotential ⟨R, hR⟩] with z hz
  rw [shiftedERealLogPotential_def, shiftedLogPotential_def, hz, EReal.coe_sub]

private lemma tendsto_nat_div_add_mul {a d : ℕ} (hd : 0 < d) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) / ((a + n * d : ℕ) : ℝ)) atTop (nhds ((d : ℝ)⁻¹)) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.2 hd
  have h1 : Tendsto (fun n : ℕ ↦ (a : ℝ) * (n : ℝ)⁻¹) atTop (nhds 0) := by
    simpa only [mul_zero, Function.comp_def] using
      tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  have hden : Tendsto (fun n : ℕ ↦ (d : ℝ) + (a : ℝ) * (n : ℝ)⁻¹) atTop (nhds (d : ℝ)) := by
    simpa only [add_zero] using tendsto_const_nhds.add h1
  refine (hden.inv₀ hd_pos.ne').congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hden_ne : (a : ℝ) + (n : ℝ) * (d : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp [hn_ne, hden_ne]
  ring

private lemma tendsto_const_div_add_mul (c : ℝ) {a d : ℕ} (hd : 0 < d) :
    Tendsto (fun n : ℕ ↦ c / ((a + n * d : ℕ) : ℝ)) atTop (nhds 0) := by
  refine tendsto_const_nhds.div_atTop
    (tendsto_atTop_mono (fun n ↦ ?_)
      ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const (Nat.cast_pos.2 hd)))
  push_cast
  linarith [Nat.cast_nonneg (α := ℝ) a]

private lemma tendsto_mul_nat_add_one_div_add_mul (m : ℕ) {a d : ℕ} (hd : 0 < d) :
    Tendsto (fun n : ℕ ↦ ((m * n + 1 : ℕ) : ℝ) / ((a + n * d : ℕ) : ℝ)) atTop
      (nhds ((m : ℝ) / (d : ℝ))) := by
  have hsum := ((tendsto_const_nhds (x := (m : ℝ))).mul
    (tendsto_nat_div_add_mul (a := a) hd)).add (tendsto_const_div_add_mul 1 (a := a) hd)
  rw [add_zero, ← div_eq_mul_inv] at hsum
  exact hsum.congr fun n ↦ by push_cast; ring

private lemma tendsto_factorial_shift_div_add_mul_atTop {a d m r : ℕ} (hr_lt : r < m)
    (hd : 0 < d) :
    Tendsto (fun n : ℕ ↦
        (Real.log (((m * n).factorial : ℝ)) - Real.log (((r * n).factorial : ℝ))) /
          ((a + n * d : ℕ) : ℝ))
      atTop atTop := by
  have hlog_n : Tendsto (fun n : ℕ ↦ Real.log (n.factorial : ℝ) / ((a + n * d : ℕ) : ℝ))
      atTop atTop := by
    rw [Filter.tendsto_atTop]
    intro K
    set B₀ : ℝ := max K 0 + 1
    have hB₀_pos : 0 < B₀ := by positivity
    obtain ⟨M, hM_gt⟩ := exists_nat_gt (Real.exp (2 * (d : ℝ) * B₀))
    have hM_pos_real : 0 < (M : ℝ) := (Real.exp_pos _).trans hM_gt
    have hM_ge_one : 1 ≤ M := Nat.succ_le_of_lt (Nat.cast_pos.1 hM_pos_real)
    have hlogM : 2 * (d : ℝ) * B₀ ≤ Real.log (M : ℝ) := by
      rw [← Real.log_exp (2 * (d : ℝ) * B₀)]
      exact Real.log_le_log (Real.exp_pos _) hM_gt.le
    have hpow_le : ∀ k : ℕ, M ^ k ≤ (M + k).factorial := fun k ↦ by
      induction k with
      | zero => exact Nat.factorial_pos M
      | succ k ih =>
        rw [pow_succ, ← Nat.add_assoc, Nat.factorial_succ, mul_comm (M + k + 1)]
        exact Nat.mul_le_mul ih (by omega)
    filter_upwards [eventually_ge_atTop (2 * M + a + 1)] with n hn
    have hfac_ge : ((M : ℝ)) ^ (n - M) ≤ (n.factorial : ℝ) := by
      exact_mod_cast (Nat.add_sub_of_le (by omega : M ≤ n) ▸ hpow_le (n - M))
    have hlog_ge : ((n - M : ℕ) : ℝ) * Real.log (M : ℝ) ≤ Real.log (n.factorial : ℝ) := by
      rw [← Real.log_pow]
      exact Real.log_le_log (pow_pos hM_pos_real _) hfac_ge
    have hden_pos : 0 < ((a + n * d : ℕ) : ℝ) := Nat.cast_pos.2 (by nlinarith)
    have hden_le : ((a + n * d : ℕ) : ℝ) ≤ 2 * (d : ℝ) * ((n - M : ℕ) : ℝ) := by
      have h1 : 2 * d * (n - M) = 2 * d * n - 2 * d * M := Nat.mul_sub_left_distrib (2 * d) n M
      have h2 : 2 * d * n = 2 * (n * d) := by ring
      have h3 : (2 * M + a) * d < n * d := Nat.mul_lt_mul_of_pos_right (by omega) hd
      have h3' : 2 * d * M + a * d < n * d := by linarith
      have h4 : a ≤ a * d := Nat.le_mul_of_pos_right a hd
      exact_mod_cast (show a + n * d ≤ 2 * d * (n - M) by omega)
    refine ((le_max_left K 0).trans (le_add_of_nonneg_right zero_le_one)).trans ?_
    rw [le_div_iff₀ hden_pos]
    calc B₀ * ((a + n * d : ℕ) : ℝ)
        ≤ B₀ * (2 * (d : ℝ) * ((n - M : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hden_le hB₀_pos.le
      _ = ((n - M : ℕ) : ℝ) * (2 * (d : ℝ) * B₀) := by ring
      _ ≤ ((n - M : ℕ) : ℝ) * Real.log (M : ℝ) :=
          mul_le_mul_of_nonneg_left hlogM (Nat.cast_nonneg _)
      _ ≤ Real.log (n.factorial : ℝ) := hlog_ge
  refine tendsto_atTop_mono (fun n ↦ ?_) hlog_n
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have hdvd : (r * n).factorial * n.factorial ≤ (m * n).factorial :=
    (Nat.le_of_dvd (Nat.factorial_pos _)
      (Nat.factorial_mul_factorial_dvd_factorial_add (r * n) n)).trans
      (Nat.factorial_le (by nlinarith))
  have hcast : (((r * n).factorial : ℝ) * (n.factorial : ℝ)) ≤ ((m * n).factorial : ℝ) := by
    exact_mod_cast hdvd
  have hpos_rn : (0 : ℝ) < ((r * n).factorial : ℝ) := Nat.cast_pos.2 (Nat.factorial_pos _)
  have hpos_n : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.2 (Nat.factorial_pos _)
  have hlog_le := Real.log_le_log (mul_pos hpos_rn hpos_n) hcast
  rw [Real.log_mul hpos_rn.ne' hpos_n.ne'] at hlog_le
  linarith

private lemma limitPotential_poleSet_eval_eq {B q : Polynomial ℂ} (hB_monic : B.Monic)
    (hB_sep : B.Separable) (hB_deg : 1 ≤ B.natDegree) {z : ℂ} (hzB : B.eval z ≠ 0) :
    limitPotential (poleSet B) q z =
      ((q.natDegree : ℝ) /
          ((B.natDegree : ℝ) * (q.natDegree : ℝ) - (q.natTrailingDegree : ℝ))) *
        (-Real.log (poleDist (poleSet B) z) + Real.log ‖B.eval z‖) -
      (((B.natDegree : ℝ) * (q.natDegree : ℝ) - (q.natTrailingDegree : ℝ))⁻¹) *
        Real.log ‖q.trailingCoeff‖ := by
  have hcard : (poleSet B).card = B.natDegree := card_poleSet_eq_natDegree hB_monic hB_sep
  rw [limitPotential_def, hcard]
  congr 1
  by_cases hb2 : 2 ≤ B.natDegree
  · have hb1_ne : (B.natDegree : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ (B.natDegree : ℝ) := Nat.ofNat_le_cast.2 hb2
      linarith
    rw [bogvadHaggPotential_poleSet_of_eval_ne_zero hB_monic hB_sep hzB]
    field_simp [hb1_ne]
  · obtain ⟨w₀, hw₀⟩ := Finset.card_eq_one.1 (hcard.trans (by omega : B.natDegree = 1))
    have hB_eq : B = X - C w₀ := by
      rw [eq_prod_poleSet hB_monic hB_sep, hw₀, Finset.prod_singleton]
    have heval : ‖B.eval z‖ = poleDist {w₀} z := by
      rw [poleDist_singleton, hB_eq, eval_sub, eval_X, eval_C]
    rw [hw₀, bogvadHaggPotential_singleton, mul_zero, heval, neg_add_cancel, mul_zero]

/-- Pointwise convergence of the factorial-shifted logarithmic potentials
$\widehat{\mathcal{L}}_{\mu_n}(z)$ to `limitPotential (poleSet B) q z` at every point
$z \notin V_S \cup S$ whenever $\deg B \ge 1$ and $bm - r > 0$. -/
theorem tendsto_shiftedLogPotential_pointwise {A B q : Polynomial ℂ} (hcop : IsCoprime A B)
    (hB_monic : B.Monic) (hB_sep : B.Separable) (hB_deg : 1 ≤ B.natDegree) (hq : q.Monic)
    (hm : 1 ≤ q.natDegree) (hcase : q.natTrailingDegree = 0 ∨ A.natDegree < B.natDegree)
    (hbmr : 0 < B.natDegree * q.natDegree - q.natTrailingDegree) {z : ℂ}
    (hz : z ∉ voronoiDiagram (poleSet B) ∪ (poleSet B : Set ℂ)) :
    Tendsto (fun n ↦ shiftedLogPotential q A B n z) atTop
      (nhds (limitPotential (poleSet B) q z)) := by
  have hzB : B.eval z ≠ 0 := by
    rw [ne_eq, ← mem_poleSet_iff hB_monic.ne_zero]
    exact fun hmem ↦ hz (Set.mem_union_right _ (Finset.mem_coe.2 hmem))
  have hA_ne : A ≠ 0 := ne_zero_of_isCoprime_of_pos_natDegree hcop hB_deg
  have htc_ne : q.trailingCoeff ≠ 0 := trailingCoeff_ne_zero.mpr hq.ne_zero
  have hAlc_ne : A.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hA_ne
  have hgrowth :=
    tendsto_log_norm_diffOp_iterate_ratEval_div_nat hcop hB_monic hB_sep hB_deg hq hm hz
  have h1 := (tendsto_nat_div_add_mul (a := A.natDegree) hbmr).mul hgrowth
  have h2 := (tendsto_mul_nat_add_one_div_add_mul q.natDegree (a := A.natDegree) hbmr).mul_const
    (Real.log ‖B.eval z‖)
  have h3 := (tendsto_nat_div_add_mul (a := A.natDegree) hbmr).mul_const
    (Real.log ‖q.trailingCoeff‖)
  have h4 := tendsto_const_div_add_mul (Real.log ‖A.leadingCoeff‖) (a := A.natDegree) hbmr
  have h5 : Tendsto
      (fun n : ℕ ↦
        (Real.log ‖(descPochhammer ℂ (q.natTrailingDegree * n)).eval
            ((A.natDegree : ℂ) - (B.natDegree : ℂ))‖ -
          Real.log (((q.natTrailingDegree * n).factorial : ℝ))) /
          ((A.natDegree + n * (B.natDegree * q.natDegree - q.natTrailingDegree) : ℕ) : ℝ))
      atTop (nhds 0) := by
    rcases hcase with hr0 | hab
    · exact tendsto_const_nhds.congr fun n ↦ by simp [hr0]
    · exact tendsto_inv_mul_log_descPochhammer_sub_log_factorial hab hbmr
  have hcomb := (((h1.add h2).sub h3).sub h4).sub h5
  have hlim_eq :
      (((B.natDegree * q.natDegree - q.natTrailingDegree : ℕ) : ℝ)⁻¹ *
            (-(q.natDegree : ℝ) * Real.log (poleDist (poleSet B) z)) +
          ((q.natDegree : ℝ) / ((B.natDegree * q.natDegree - q.natTrailingDegree : ℕ) : ℝ)) *
            Real.log ‖B.eval z‖ -
          ((B.natDegree * q.natDegree - q.natTrailingDegree : ℕ) : ℝ)⁻¹ *
            Real.log ‖q.trailingCoeff‖ - 0 - 0) =
        limitPotential (poleSet B) q z := by
    have hd_cast : ((B.natDegree * q.natDegree - q.natTrailingDegree : ℕ) : ℝ) =
        (B.natDegree : ℝ) * (q.natDegree : ℝ) - (q.natTrailingDegree : ℝ) := by
      rw [Nat.cast_sub ((natTrailingDegree_le_natDegree q).trans (Nat.le_mul_of_pos_left _ hB_deg)),
        Nat.cast_mul]
    rw [sub_zero, sub_zero, limitPotential_poleSet_eval_eq hB_monic hB_sep hB_deg hzB, hd_cast]
    ring
  rw [hlim_eq] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [eventually_ge_atTop 1,
    eventually_diffOp_iterate_ratEval_ne_zero hcop hB_monic hB_sep hB_deg hq hm hz,
    eventually_iterNum_eval_ne_zero hcop hB_monic hB_sep hB_deg hq hm hz] with n hn hdiff_ne hAn_ne
  have hdeg_eq := natDegree_iterNum hq.ne_zero hcop hB_monic hB_deg hcase n
  have hdn_ge : 1 ≤ (iterNum q A B n).natDegree := by
    rw [hdeg_eq]; exact (Nat.mul_pos hn hbmr).trans_le (Nat.le_add_left _ _)
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdn_ne : ((A.natDegree + n * (B.natDegree * q.natDegree - q.natTrailingDegree) : ℕ) : ℝ) ≠
      0 := Nat.cast_ne_zero.mpr (by rw [← hdeg_eq]; omega)
  have hff_ne :
      (descPochhammer ℂ (q.natTrailingDegree * n)).eval
        ((A.natDegree : ℂ) - (B.natDegree : ℂ)) ≠ 0 := by
    rcases hcase with hr0 | hab
    · simp [hr0]
    · rw [show (A.natDegree : ℂ) - (B.natDegree : ℂ) = -((B.natDegree - A.natDegree : ℕ) : ℂ) by
        rw [show (B.natDegree : ℂ) = (A.natDegree : ℂ) + ((B.natDegree - A.natDegree : ℕ) : ℂ) from
          mod_cast (Nat.add_sub_of_le hab.le).symm]; ring]
      exact descPochhammer_eval_neg_nat_ne_zero (Nat.sub_pos_of_lt hab) _
  have hlc_log : Real.log ‖(iterNum q A B n).leadingCoeff‖ =
      (n : ℝ) * Real.log ‖q.trailingCoeff‖ + Real.log ‖A.leadingCoeff‖ +
        Real.log ‖(descPochhammer ℂ (q.natTrailingDegree * n)).eval
          ((A.natDegree : ℂ) - (B.natDegree : ℂ))‖ := by
    rw [leadingCoeff_iterNum hq.ne_zero hcop hB_monic hB_deg hcase n, norm_mul, norm_mul,
      norm_pow, Real.log_mul (mul_pos (pow_pos (norm_pos_iff.2 htc_ne) n)
        (norm_pos_iff.2 hAlc_ne)).ne' (norm_pos_iff.2 hff_ne).ne',
      Real.log_mul (pow_pos (norm_pos_iff.2 htc_ne) n).ne' (norm_pos_iff.2 hAlc_ne).ne',
      Real.log_pow]
  have heval_div :
      (iterNum q A B n).eval z / ((q.natDegree * n).factorial : ℂ) =
        (((diffOp q)^[n] (ratEval A B)) z / ((q.natDegree * n).factorial : ℂ)) *
          (B.eval z) ^ (q.natDegree * n + 1) := by
    rw [diffOp_iterate_ratEval q A B n hzB]
    have hBpow_ne : (B.eval z) ^ (q.natDegree * n + 1) ≠ 0 := pow_ne_zero _ hzB
    field_simp [hBpow_ne]
  have hfac_pos : (0 : ℝ) < ((q.natDegree * n).factorial : ℝ) :=
    Nat.cast_pos.2 (Nat.factorial_pos _)
  have hquot_ne : ((diffOp q)^[n] (ratEval A B)) z / ((q.natDegree * n).factorial : ℂ) ≠ 0 :=
    div_ne_zero hdiff_ne (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  have heval_log :
      Real.log ‖(iterNum q A B n).eval z‖ - Real.log (((q.natDegree * n).factorial : ℝ)) =
        Real.log ‖((diffOp q)^[n] (ratEval A B)) z / ((q.natDegree * n).factorial : ℂ)‖ +
          ((q.natDegree * n + 1 : ℕ) : ℝ) * Real.log ‖B.eval z‖ := by
    have hlog_div : Real.log ‖(iterNum q A B n).eval z / ((q.natDegree * n).factorial : ℂ)‖ =
        Real.log ‖(iterNum q A B n).eval z‖ - Real.log (((q.natDegree * n).factorial : ℝ)) := by
      rw [norm_div, Complex.norm_natCast, Real.log_div (norm_pos_iff.2 hAn_ne).ne' hfac_pos.ne']
    rw [← hlog_div, heval_div, norm_mul, norm_pow,
      Real.log_mul (norm_pos_iff.2 hquot_ne).ne' (pow_pos (norm_pos_iff.2 hzB) _).ne',
      Real.log_pow]
  rw [shiftedLogPotential_def, logPotential_zeroCountingMeasure_of_eval_ne_zero hdn_ge hAn_ne,
    hdeg_eq, hlc_log]
  field_simp [hn_ne, hdn_ne]
  linarith [heval_log]

private lemma engine_succ_l1_and_vague {A B q : Polynomial ℂ} (hcop : IsCoprime A B)
    (hB_monic : B.Monic) (hB_sep : B.Separable) (hB_deg : 1 ≤ B.natDegree) (hq : q.Monic)
    (hm : 1 ≤ q.natDegree) (hcase : q.natTrailingDegree = 0 ∨ A.natDegree < B.natDegree)
    (hbmr : 0 < B.natDegree * q.natDegree - q.natTrailingDegree) :
    TendstoL1Loc (shiftedLogPotential q A B) (limitPotential (poleSet B) q) ∧
      MeasureTheory.TendstoVaguely (fun n ↦ (iterNum q A B n).zeroCountingMeasure) Filter.atTop
        (canonicalLimitMeasure (poleSet B) q.natDegree q.natTrailingDegree) := by
  have hprob_succ :
      ∀ k : ℕ, IsProbabilityMeasure (iterNum q A B (k + 1)).zeroCountingMeasure := fun k ↦ by
    refine Polynomial.isProbabilityMeasure_zeroCountingMeasure ?_
    rw [natDegree_iterNum hq.ne_zero hcop hB_monic hB_deg hcase (k + 1)]
    exact (Nat.mul_pos (Nat.succ_pos k) hbmr).trans_le (Nat.le_add_left _ _)
  have hsupp_succ : ∀ k : ℕ,
      ∃ R, (iterNum q A B (k + 1)).zeroCountingMeasure (closedBall 0 R)ᶜ = 0 :=
    fun _ ↦ ⟨_, (exists_closedBall_compl_zeroCountingMeasure_eq_zero _).choose_spec.2⟩
  have hae_notMem : ∀ᵐ z ∂volume, z ∉ voronoiDiagram (poleSet B) ∪ (poleSet B : Set ℂ) := by
    rw [ae_iff]
    simp only [Classical.not_not]
    exact volume_voronoiDiagram_union_poles_eq_zero (poleSet B)
  have hae_succ : ∀ᵐ z ∂volume,
      Tendsto (fun k : ℕ ↦
          logPotential (iterNum q A B (k + 1)).zeroCountingMeasure z -
            (Real.log (((q.natDegree * (k + 1)).factorial : ℝ)) -
              Real.log (((q.natTrailingDegree * (k + 1)).factorial : ℝ))) /
              ((iterNum q A B (k + 1)).natDegree : ℝ))
        atTop (nhds (limitPotential (poleSet B) q z)) := by
    filter_upwards [hae_notMem] with z hz
    exact ((tendsto_add_atTop_iff_nat 1).2
      (tendsto_shiftedLogPotential_pointwise hcop hB_monic hB_sep hB_deg hq hm hcase hbmr
        hz)).congr fun k ↦ shiftedLogPotential_def q A B (k + 1) z
  have hl1_succ := tendstoL1Loc_shifted_logPotential hprob_succ hsupp_succ
    (continuous_limitPotential (poleSet B) q).locallyIntegrable hae_succ
  have hl1 : TendstoL1Loc (shiftedLogPotential q A B) (limitPotential (poleSet B) q) := by
    rw [tendstoL1Loc_iff]
    refine ⟨locallyIntegrable_shiftedLogPotential q A B,
      (continuous_limitPotential (poleSet B) q).locallyIntegrable, fun K hK ↦ ?_⟩
    have hl1_K := (tendstoL1Loc_iff.1 hl1_succ).2.2 K hK
    refine (tendsto_add_atTop_iff_nat 1).1 (hl1_K.congr fun k ↦ ?_)
    exact setIntegral_congr_fun hK.measurableSet fun z _ ↦ by rw [← shiftedLogPotential_def]
  have hriesz :
      ∀ φ : 𝓓((⊤ : TopologicalSpace.Opens ℂ), ℝ),
        (2 * Real.pi)⁻¹ * ∫ z, limitPotential (poleSet B) q z * Δ (φ : ℂ → ℝ) z =
          ∫ z, φ z ∂(canonicalLimitMeasure (poleSet B) q.natDegree q.natTrailingDegree) := by
    have hcard : (poleSet B).card = B.natDegree := card_poleSet_eq_natDegree hB_monic hB_sep
    by_cases hb2 : 2 ≤ B.natDegree
    · exact (isDistributionalRieszMeasure_iff.1
        (isDistributionalRieszMeasure_limitPotential (hcard.symm ▸ hb2) q)).2.2
    · have hc1 : (poleSet B).card = 1 := by omega
      rw [canonicalLimitMeasure_one_card hc1]
      exact (isDistributionalRieszMeasure_iff.1
        (isDistributionalRieszMeasure_limitPotential_of_card_eq_one hc1 q)).2.2
  have hv_succ :=
    (tendstoVaguely_of_tendstoL1Loc_shifted_logPotential hprob_succ hsupp_succ hl1_succ hriesz).1
  obtain ⟨hμ_comp, -, hv_int⟩ := MeasureTheory.tendstoVaguely_iff.mp hv_succ
  refine ⟨hl1, MeasureTheory.tendstoVaguely_iff.mpr ⟨hμ_comp,
    Eventually.of_forall fun n ↦ isFiniteMeasureOnCompacts_zeroCountingMeasure _,
    fun φ ↦ (tendsto_add_atTop_iff_nat 1).1 (hv_int φ)⟩⟩

/-- Local $L^1(\mathbb{C})$ convergence (both real and extended-real) of the factorial-shifted
logarithmic potentials to `limitPotential (poleSet B) q` whenever $\deg B \ge 1$ and $bm - r > 0$.
-/
theorem tendstoL1Loc_shiftedLogPotential {A B q : Polynomial ℂ} (hcop : IsCoprime A B)
    (hB_monic : B.Monic) (hB_sep : B.Separable) (hB_deg : 1 ≤ B.natDegree) (hq : q.Monic)
    (hm : 1 ≤ q.natDegree) (hcase : q.natTrailingDegree = 0 ∨ A.natDegree < B.natDegree)
    (hbmr : 0 < B.natDegree * q.natDegree - q.natTrailingDegree) :
    TendstoL1Loc (shiftedLogPotential q A B) (limitPotential (poleSet B) q) ∧
      TendstoL1LocEReal (shiftedERealLogPotential q A B) (limitPotential (poleSet B) q) := by
  have hl1 := (engine_succ_l1_and_vague hcop hB_monic hB_sep hB_deg hq hm hcase hbmr).1
  exact ⟨hl1, tendstoL1LocEReal_of_tendstoL1Loc (shiftedERealLogPotential_ae_eq_coe q A B) hl1⟩

/-- Vague convergence of the zero-counting measures `(iterNum q A B n).zeroCountingMeasure` to
`canonicalLimitMeasure (poleSet B) q.natDegree q.natTrailingDegree` whenever $\deg B \ge 1$ and
$bm - r > 0$. -/
theorem tendstoVaguely_zeroCountingMeasure_iterNum {A B q : Polynomial ℂ} (hcop : IsCoprime A B)
    (hB_monic : B.Monic) (hB_sep : B.Separable) (hB_deg : 1 ≤ B.natDegree) (hq : q.Monic)
    (hm : 1 ≤ q.natDegree) (hcase : q.natTrailingDegree = 0 ∨ A.natDegree < B.natDegree)
    (hbmr : 0 < B.natDegree * q.natDegree - q.natTrailingDegree) :
    MeasureTheory.TendstoVaguely (fun n ↦ (iterNum q A B n).zeroCountingMeasure) Filter.atTop
      (canonicalLimitMeasure (poleSet B) q.natDegree q.natTrailingDegree) :=
  (engine_succ_l1_and_vague hcop hB_monic hB_sep hB_deg hq hm hcase hbmr).2

/-- Divergence of the factorial renormalization shift
$(\log((mn)!) - \log((rn)!)) / \deg(\widetilde{A}_n) \to +\infty$ whenever $r < m$. -/
theorem tendsto_factorial_shift_div_natDegree_iterNum_atTop {A B q : Polynomial ℂ}
    (hcop : IsCoprime A B) (hB_monic : B.Monic) (hB_deg : 1 ≤ B.natDegree) (hq : q.Monic)
    (hcase : q.natTrailingDegree = 0 ∨ A.natDegree < B.natDegree)
    (hr_lt : q.natTrailingDegree < q.natDegree) :
    Tendsto (fun n ↦
        (Real.log (((q.natDegree * n).factorial : ℝ)) -
          Real.log (((q.natTrailingDegree * n).factorial : ℝ))) /
          ((iterNum q A B n).natDegree : ℝ))
      atTop atTop := by
  have hbmr : 0 < B.natDegree * q.natDegree - q.natTrailingDegree :=
    Nat.sub_pos_of_lt (by nlinarith)
  refine (tendsto_factorial_shift_div_add_mul_atTop (a := A.natDegree) hr_lt hbmr).congr fun n ↦ ?_
  rw [natDegree_iterNum hq.ne_zero hcop hB_monic hB_deg hcase n]

/-- Pointwise divergence to $+\infty$ (and `⊤` in `EReal`) of the unshifted logarithmic potentials
off $V_S \cup S$ whenever $r < m$. -/
theorem tendsto_logPotential_iterNum_atTop {A B q : Polynomial ℂ} (hcop : IsCoprime A B)
    (hB_monic : B.Monic) (hB_sep : B.Separable) (hB_deg : 1 ≤ B.natDegree) (hq : q.Monic)
    (hm : 1 ≤ q.natDegree) (hcase : q.natTrailingDegree = 0 ∨ A.natDegree < B.natDegree)
    (hr_lt : q.natTrailingDegree < q.natDegree) {z : ℂ}
    (hz : z ∉ voronoiDiagram (poleSet B) ∪ (poleSet B : Set ℂ)) :
    Tendsto (fun n ↦ logPotential (iterNum q A B n).zeroCountingMeasure z) atTop atTop ∧
      Tendsto (fun n ↦ erealLogPotential (iterNum q A B n).zeroCountingMeasure z) atTop
        (nhds ⊤) := by
  have hbmr : 0 < B.natDegree * q.natDegree - q.natTrailingDegree :=
    Nat.sub_pos_of_lt (by nlinarith)
  have hpt := tendsto_shiftedLogPotential_pointwise hcop hB_monic hB_sep hB_deg hq hm hcase hbmr hz
  have hshift :=
    tendsto_factorial_shift_div_natDegree_iterNum_atTop hcop hB_monic hB_deg hq hcase hr_lt
  have hreal : Tendsto (fun n ↦ logPotential (iterNum q A B n).zeroCountingMeasure z)
      atTop atTop :=
    (hpt.add_atTop hshift).congr fun n ↦ by rw [shiftedLogPotential_def]; ring
  refine ⟨hreal, (EReal.tendsto_coe_nhds_top_iff.2 hreal).congr' ?_⟩
  filter_upwards [eventually_ge_atTop 1,
    eventually_iterNum_eval_ne_zero hcop hB_monic hB_sep hB_deg hq hm hz] with n hn hAn_ne
  have hdn_ge : 1 ≤ (iterNum q A B n).natDegree := by
    rw [natDegree_iterNum hq.ne_zero hcop hB_monic hB_deg hcase n]
    exact (Nat.mul_pos hn hbmr).trans_le (Nat.le_add_left _ _)
  rw [erealLogPotential_zeroCountingMeasure hdn_ge z,
    logPotential_zeroCountingMeasure_of_eval_ne_zero hdn_ge hAn_ne,
    ENNReal.log_ofReal_of_pos (norm_pos_iff.2 hAn_ne), ← EReal.coe_mul, ← EReal.coe_sub]

private lemma not_exists_tendstoL1Loc_of_shift_atTop {u_sh : ℕ → ℂ → ℝ} {c : ℕ → ℝ} {v : ℂ → ℝ}
    (hl1_sh : TendstoL1Loc u_sh v) (hc : Tendsto c atTop atTop) :
    ¬ ∃ w : ℂ → ℝ, TendstoL1Loc (fun n z ↦ u_sh n z + c n) w := by
  rintro ⟨w, hw⟩
  rw [tendstoL1Loc_iff] at hl1_sh hw
  let K : Set ℂ := closedBall (0 : ℂ) 1
  have hK : IsCompact K := isCompact_closedBall 0 1
  have hvol_pos : 0 < volume.real K := by
    have hpos : 0 < volume K :=
      (isOpen_ball.measure_pos volume ⟨0, mem_ball_self zero_lt_one⟩).trans_le
        (measure_mono ball_subset_closedBall)
    exact ENNReal.toReal_pos hpos.ne' hK.measure_lt_top.ne
  have hint_diff : IntegrableOn (fun z ↦ |w z - v z|) K volume :=
    ((hw.2.1.integrableOn_isCompact hK).sub (hl1_sh.2.1.integrableOn_isCompact hK)).abs
  let C₀ : ℝ := ∫ z in K, |w z - v z|
  have hlim_sum : Tendsto
      (fun n ↦ (∫ z in K, |(u_sh n z + c n) - w z|) +
        (∫ z in K, |u_sh n z - v z|) + C₀) atTop (nhds C₀) := by
    simpa using ((hw.2.2 K hK).add (hl1_sh.2.2 K hK)).add_const C₀
  have hle_ev : ∀ n, c n * volume.real K ≤
      (∫ z in K, |(u_sh n z + c n) - w z|) + (∫ z in K, |u_sh n z - v z|) + C₀ := fun n ↦ by
    have hint1 : IntegrableOn (fun z ↦ |(u_sh n z + c n) - w z|) K volume :=
      (((hw.1 n).integrableOn_isCompact hK).sub (hw.2.1.integrableOn_isCompact hK)).abs
    have hint2 : IntegrableOn (fun z ↦ |u_sh n z - v z|) K volume :=
      (((hl1_sh.1 n).integrableOn_isCompact hK).sub (hl1_sh.2.1.integrableOn_isCompact hK)).abs
    calc c n * volume.real K
        = ∫ _z in K, c n := by rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ z in K, ((|(u_sh n z + c n) - w z| + |u_sh n z - v z|) + |w z - v z|) := by
          refine setIntegral_mono_on (integrableOn_const hK.measure_lt_top.ne)
            ((hint1.add hint2).add hint_diff) hK.measurableSet fun z _ ↦ ?_
          have hc_abs : |c n| = |((u_sh n z + c n) - w z) - (u_sh n z - v z) + (w z - v z)| :=
            congrArg abs (by ring)
          have h1 := abs_add_le (((u_sh n z + c n) - w z) - (u_sh n z - v z)) (w z - v z)
          have h2 := abs_sub ((u_sh n z + c n) - w z) (u_sh n z - v z)
          linarith [le_abs_self (c n)]
      _ = (∫ z in K, |(u_sh n z + c n) - w z|) + (∫ z in K, |u_sh n z - v z|) + C₀ := by
          rw [integral_add (f := fun z ↦ |(u_sh n z + c n) - w z| + |u_sh n z - v z|)
            (g := fun z ↦ |w z - v z|) (hint1.add hint2) hint_diff,
            integral_add (f := fun z ↦ |(u_sh n z + c n) - w z|)
              (g := fun z ↦ |u_sh n z - v z|) hint1 hint2]
  exact not_tendsto_atTop_of_tendsto_nhds hlim_sum
    (tendsto_atTop_mono hle_ev (hc.atTop_mul_const hvol_pos))

/-- When $r < m$, the unshifted logarithmic potentials of `iterNum q A B n` have no limit in
$L^1_{\mathrm{loc}}(\mathbb{C})$. -/
theorem not_exists_tendstoL1Loc_logPotential_iterNum {A B q : Polynomial ℂ} (hcop : IsCoprime A B)
    (hB_monic : B.Monic) (hB_sep : B.Separable) (hB_deg : 1 ≤ B.natDegree) (hq : q.Monic)
    (hm : 1 ≤ q.natDegree) (hcase : q.natTrailingDegree = 0 ∨ A.natDegree < B.natDegree)
    (hr_lt : q.natTrailingDegree < q.natDegree) :
    ¬ ∃ v : ℂ → ℝ,
        TendstoL1Loc (fun n ↦ logPotential (iterNum q A B n).zeroCountingMeasure) v := by
  have hbmr : 0 < B.natDegree * q.natDegree - q.natTrailingDegree :=
    Nat.sub_pos_of_lt (by nlinarith)
  have hl1 := (tendstoL1Loc_shiftedLogPotential hcop hB_monic hB_sep hB_deg hq hm hcase hbmr).1
  have hshift :=
    tendsto_factorial_shift_div_natDegree_iterNum_atTop hcop hB_monic hB_deg hq hcase hr_lt
  have hfn : (fun n : ℕ ↦ logPotential (iterNum q A B n).zeroCountingMeasure) =
      fun n z ↦ shiftedLogPotential q A B n z +
        (Real.log (((q.natDegree * n).factorial : ℝ)) -
          Real.log (((q.natTrailingDegree * n).factorial : ℝ))) /
          ((iterNum q A B n).natDegree : ℝ) := by
    ext n z; rw [shiftedLogPotential_def]; ring
  rw [hfn]
  exact not_exists_tendstoL1Loc_of_shift_atTop hl1 hshift

/-- Transfers `TendstoL1Loc`, `TendstoL1LocEReal`, and `MeasureTheory.TendstoVaguely` limits
between two numerators `A₁` and `A₂` whose iterate numerators `iterNum q A₁ B n` and
`iterNum q A₂ B n` eventually coincide. -/
theorem transfer_asymptotics_of_eventually_iterNum_eq {q A₁ A₂ B : Polynomial ℂ}
    {v : ℂ → ℝ} {μ : Measure ℂ} (hev : ∀ᶠ n in atTop, iterNum q A₁ B n = iterNum q A₂ B n)
    (hl1 : TendstoL1Loc (shiftedLogPotential q A₂ B) v)
    (hvague : MeasureTheory.TendstoVaguely
      (fun n ↦ (iterNum q A₂ B n).zeroCountingMeasure) Filter.atTop μ) :
    TendstoL1Loc (shiftedLogPotential q A₁ B) v ∧
      TendstoL1LocEReal (shiftedERealLogPotential q A₁ B) v ∧
      MeasureTheory.TendstoVaguely
        (fun n ↦ (iterNum q A₁ B n).zeroCountingMeasure) Filter.atTop μ := by
  have hl1' : TendstoL1Loc (shiftedLogPotential q A₁ B) v := by
    rw [tendstoL1Loc_iff] at hl1 ⊢
    refine ⟨locallyIntegrable_shiftedLogPotential q A₁ B, hl1.2.1, fun K hK ↦ ?_⟩
    refine (hl1.2.2 K hK).congr' ?_
    filter_upwards [hev] with n hn
    refine setIntegral_congr_fun hK.measurableSet fun z _ ↦ ?_
    rw [shiftedLogPotential_def, shiftedLogPotential_def, hn]
  have hvague' : MeasureTheory.TendstoVaguely
      (fun n ↦ (iterNum q A₁ B n).zeroCountingMeasure) Filter.atTop μ := by
    obtain ⟨hμ_comp, -, hv_int⟩ := MeasureTheory.tendstoVaguely_iff.mp hvague
    refine MeasureTheory.tendstoVaguely_iff.mpr ⟨hμ_comp,
      Eventually.of_forall fun n ↦ isFiniteMeasureOnCompacts_zeroCountingMeasure _, fun φ ↦ ?_⟩
    refine (hv_int φ).congr' ?_
    filter_upwards [hev] with n hn
    rw [hn]
  exact ⟨hl1',
    tendstoL1LocEReal_of_tendstoL1Loc (shiftedERealLogPotential_ae_eq_coe q A₁ B) hl1', hvague'⟩

/-- If `(Q n).zeroCountingMeasure` converges vaguely to a Borel measure `μ` supported in the
Voronoi diagram `voronoiDiagram S`, then for every compact set `K ⊆ ℂ` disjoint from
`voronoiDiagram S` the measure `(Q n).zeroCountingMeasure K` and the fraction of roots of `Q n` in
`K` tend to `0`. -/
theorem away_from_voronoi_of_tendstoVaguely {Q : ℕ → Polynomial ℂ} {μ : Measure ℂ}
    {S : Finset ℂ} (hsupp : μ.support ⊆ voronoiDiagram S)
    (hv : MeasureTheory.TendstoVaguely (fun n ↦ (Q n).zeroCountingMeasure) Filter.atTop μ)
    {K : Set ℂ} (hK : IsCompact K) (hKV : Disjoint K (voronoiDiagram S)) :
    Tendsto (fun n ↦ (Q n).zeroCountingMeasure K) atTop (nhds 0) ∧
      Tendsto (fun n ↦ (Q n).zeroCountingMeasure.real K) atTop (nhds 0) ∧
      ∀ [DecidablePred (· ∈ K)],
        Tendsto (fun n ↦ (Multiset.countP (· ∈ K) (Q n).roots : ℝ) / ((Q n).natDegree : ℝ))
          atTop (nhds 0) := by
  obtain ⟨hreal, henn⟩ := tendsto_measure_compact_eq_zero_of_tendstoVaguely
    (fun n ↦ isFiniteMeasure_zeroCountingMeasure (Q n)) hv (isClosed_voronoiDiagram S)
    hsupp hK hKV
  refine ⟨henn, hreal, fun {_} ↦ hreal.congr fun n ↦ Polynomial.zeroCountingMeasure_real_apply _ _⟩

end Papers.arxiv_2604_05189

end
