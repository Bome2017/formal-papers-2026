module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yue Bi, Michèle Wigger, "Necessity of
   Cooperative Transmissions for Wireless MapReduce", arXiv:2601.11844 (v1),
   https://arxiv.org/abs/2601.11844. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_11844.ConverseBlockBound

import Mathlib.Order.LiminfLimsup

/-!
# Section V Non-Cooperative Sub-IVA Converse and Theorem 2 (`\eqref{eqn:split_converse}`)

Asymptotic rate, $\mathrm{SDoF}_{\mathrm{nc}}$, and $\mathrm{NDT}$ converse for Section V of Bi
and Wigger (`arXiv:2601.11844v1`), building on the finite-blocklength subsystem bound
`sum_subsysSubIvaSet_log_le` (`ConverseBlockBound`):

1. **Subsystem rate-sum upper bound & Lemma 2 (`sum_subsysSubIvaSet_rate_le`,
   `limsup_sum_subsysSubIvaSet_le_one`, `limsup_sum_cyclicSubsysSubIvaSet_le_one`)**:
   $\sum_{a \in \mathcal{V}(\sigma)} R_a \le \log_2(1 + 2(\mathsf{K}-1)^2 \mathsf{H}_{\max}^2
   \mathsf{P}) + C_{\mu, \mathsf{K}} / \log 2$, giving high-SNR subsystem DoF $\le 1$.
2. **Non-cooperative $\mathrm{SDoF}$ converse (`nonCoopSDoF_le`)**: averages over all
   $\mathsf{K}!$ permutations $\sigma \in \mathfrak{S}_{\mathsf{K}}$ (`sum_perm_subsysSubIvaSet_eq`)
   to establish
   $\mathrm{SDoF}_{\mathrm{nc}}(\mathsf{r}) \le \frac{\mathsf{K}(\mathsf{K}-1)\mathsf{r}}
   {(\mathsf{K}-2)\mathsf{r} + \mathsf{K} - 1}$.
3. **Theorem 2 (`nonCoopCombinatorialNDT_ge`)**: bridges `nonCoopSDoF_le` to prove
   $\Delta \ge \frac{1}{\mathsf{K}}(1 - \frac{\mathsf{r}}{\mathsf{K}}) \cdot
   \frac{(\mathsf{K}-2)\mathsf{r} + \mathsf{K} - 1}{\mathsf{r}(\mathsf{K}-1)}$ for all achievable
   non-cooperative NDTs.

## Source correspondence

In `isit2026_ver7.tex` (`arXiv:2601.11844v1`):
- Section V, Lemma 2 `\label{lma:upper_bound_lemma}`, line 947: `sum_subsysSubIvaSet_rate_le`,
  `limsup_sum_subsysSubIvaSet_le_one`, `limsup_sum_cyclicSubsysSubIvaSet_le_one`.
- Section V, `\eqref{eq:Su}`–line 988: `nonCoopSDoF_le`.
- Section III, Theorem 2 `\label{thm:split_converse}`, `\eqref{eqn:split_converse}`:
  `nonCoopCombinatorialNDT_ge`.

## Formalization Notes

- Section V, line 951: averaging over all $\mathsf{K}!$ node orderings $\sigma \in
  \mathfrak{S}_{\mathsf{K}}$ (`sum_perm_subsysSubIvaSet_eq`) replaces the nonuniform fixed-cycle
  averaging remark.
-/

public section

noncomputable section

namespace Papers.arxiv_2601_11844

open MeasureTheory ProbabilityTheory InformationTheory TauCeti TauCeti.Probability
open scoped ENNReal NNReal Matrix ComplexOrder

/-- **Subsystem rate-sum upper bound** (Section V, Lemma 2): for any `2 ≤ K`, bounded fading law
`IsBoundedFadingLaw H_max μ`, power `P ≥ 0`, achievable rate tuple `R ∈ C_nc(P)`, and permutation
$\sigma \in \mathfrak{S}_{\mathsf{K}}$,
$$\sum_{a \in \mathcal{V}(\sigma)} R_a \le
\log_2(1 + 2(\mathsf{K}-1)^2 \mathsf{H}_{\max}^2 \mathsf{P}) +
\frac{C_{\mu, \mathsf{K}}}{\log 2}.$$ -/
theorem sum_subsysSubIvaSet_rate_le {K r H_max : ℕ} (hK : 2 ≤ K) {μ : Measure ℝ}
    (hμ : IsBoundedFadingLaw H_max μ) {P : ℝ} (hP0 : 0 ≤ P)
    {R : SubIvaIdx K r → ℝ} (hR : IsAchievableNonCoopRateTuple K r μ P R)
    (σ : Equiv.Perm (Fin K)) :
    ∑ a ∈ subsysSubIvaSet σ, R a ≤
      Real.logb 2 (1 + 2 * ((K : ℝ) - 1) ^ 2 * (H_max : ℝ) ^ 2 * P) +
        fadingNoiseConst H_max K μ / Real.log 2 := by
  classical
  let _ : IsProbabilityMeasure μ := hμ.isProb
  rcases isAchievableNonCoopRateTuple_iff.mp hR with
    ⟨hR_nn, n, L, hL, code, hn_top, hn1, hPow, hlim, herr⟩
  have hKR : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hKm1_pos : (0 : ℝ) < (K : ℝ) - 1 := by linarith
  have hH_nn : (0 : ℝ) ≤ H_max := Nat.cast_nonneg H_max
  let B_P : ℝ := Real.logb 2 (1 + 2 * ((K : ℝ) - 1) ^ 2 * (H_max : ℝ) ^ 2 * P) +
    fadingNoiseConst H_max K μ / Real.log 2
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hB_nn : 0 ≤ B_P := add_nonneg
    (Real.logb_nonneg (by norm_num)
      (by linarith [show 0 ≤ 2 * ((K : ℝ) - 1) ^ 2 * (H_max : ℝ) ^ 2 * P by positivity]))
    (div_nonneg (fadingNoiseConst_nonneg H_max K μ) hlog2_pos.le)
  let V_card : ℕ := (subsysSubIvaSet (r := r) σ).card
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  let η : ℝ := δ / (2 * ((V_card : ℝ) + 1))
  have hη : 0 < η := by positivity
  have hcoord : ∀ a ∈ subsysSubIvaSet (r := r) σ,
      ∀ᶠ l in Filter.atTop, R a - η < Real.logb 2 (L l a) / (n l : ℝ) := by
    intro a _
    have hlt : ((R a - η : ℝ) : EReal) <
        Filter.liminf (fun l ↦ ((Real.logb 2 (L l a) / (n l : ℝ) : ℝ) : EReal)) Filter.atTop :=
      (EReal.coe_lt_coe_iff.mpr (by linarith)).trans_le (hlim a)
    filter_upwards [Filter.eventually_lt_of_lt_liminf hlt] with l hl
    exact EReal.coe_lt_coe_iff.mp hl
  have hall_a : ∀ᶠ l in Filter.atTop, ∀ a ∈ subsysSubIvaSet (r := r) σ,
      R a - η < Real.logb 2 (L l a) / (n l : ℝ) :=
    (Filter.eventually_all_finset (subsysSubIvaSet (r := r) σ)).mpr hcoord
  have hev_err_half : ∀ᶠ l in Filter.atTop, (code l).errorProb (hL l) μ < 1 / 2 :=
    herr.eventually (Iio_mem_nhds (by norm_num))
  have hten_rhs : Filter.Tendsto (fun l : ℕ ↦
      (B_P + (V_card : ℝ) / (n l : ℝ)) / (1 - (code l).errorProb (hL l) μ))
      Filter.atTop (nhds ((B_P + 0) / (1 - 0))) := by
    have h1 : Filter.Tendsto (fun l : ℕ ↦ (V_card : ℝ) / (n l : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hn_top)
    have h2 : Filter.Tendsto (fun l : ℕ ↦ 1 - (code l).errorProb (hL l) μ)
        Filter.atTop (nhds (1 - 0)) := tendsto_const_nhds.sub herr
    exact (tendsto_const_nhds.add h1).div h2 (by norm_num)
  rw [add_zero, sub_zero, div_one] at hten_rhs
  have hev_rhs_lt : ∀ᶠ l in Filter.atTop,
      (B_P + (V_card : ℝ) / (n l : ℝ)) / (1 - (code l).errorProb (hL l) μ) < B_P + δ / 2 :=
    hten_rhs.eventually (gt_mem_nhds (by linarith))
  obtain ⟨l, hl_a, hl_err, hl_rhs⟩ := (hall_a.and (hev_err_half.and hev_rhs_lt)).exists
  have hn_pos : (0 : ℝ) < n l := Nat.cast_pos.mpr (hn1 l)
  let S_l : ℝ := ∑ a ∈ subsysSubIvaSet (r := r) σ, Real.logb 2 (L l a) / (n l : ℝ)
  have hlog_bound := sum_subsysSubIvaSet_log_le hK (hL l) (code l) σ hμ (hPow l)
  have hdiv_bound : S_l * (1 - (code l).errorProb (hL l) μ) ≤
      B_P + (V_card : ℝ) / (n l : ℝ) := by
    have hmul : (∑ a ∈ subsysSubIvaSet (r := r) σ, Real.log (L l a : ℝ)) *
          (1 - (code l).errorProb (hL l) μ) ≤
        (n l : ℝ) * Real.log (1 + 2 * ((K : ℝ) - 1) ^ 2 * (H_max : ℝ) ^ 2 * P) +
          (n l : ℝ) * fadingNoiseConst H_max K μ + (V_card : ℝ) * Real.log 2 := by
      linarith
    have hden_pos : 0 < (n l : ℝ) * Real.log 2 := mul_pos hn_pos hlog2_pos
    have hdiv := div_le_div_of_nonneg_right hmul hden_pos.le
    have hS_eq : S_l * (1 - (code l).errorProb (hL l) μ) =
        ((∑ a ∈ subsysSubIvaSet (r := r) σ, Real.log (L l a : ℝ)) *
          (1 - (code l).errorProb (hL l) μ)) / ((n l : ℝ) * Real.log 2) := by
      dsimp only [S_l, Real.logb]
      have hterm : ∀ a, Real.log (L l a : ℝ) / Real.log 2 / (n l : ℝ) =
          Real.log (L l a : ℝ) / ((n l : ℝ) * Real.log 2) := fun a ↦ by
        rw [div_div, mul_comm]
      simp_rw [hterm]
      rw [← Finset.sum_div, div_mul_eq_mul_div]
    have hR_eq :
        ((n l : ℝ) * Real.log (1 + 2 * ((K : ℝ) - 1) ^ 2 * (H_max : ℝ) ^ 2 * P) +
            (n l : ℝ) * fadingNoiseConst H_max K μ + (V_card : ℝ) * Real.log 2) /
          ((n l : ℝ) * Real.log 2) =
          B_P + (V_card : ℝ) / (n l : ℝ) := by
      dsimp only [B_P, Real.logb]
      field_simp [hn_pos.ne', hlog2_pos.ne']
    rw [← hS_eq, hR_eq] at hdiv
    exact hdiv
  have h1m_pos : 0 < 1 - (code l).errorProb (hL l) μ := by linarith
  have hS_le : S_l ≤ B_P + δ / 2 := (le_div_iff₀ h1m_pos).mpr hdiv_bound |>.trans hl_rhs.le
  have hsum_R_le : ∑ a ∈ subsysSubIvaSet (r := r) σ, R a - δ / 2 ≤ S_l := by
    have hle1 : ∑ a ∈ subsysSubIvaSet (r := r) σ, (R a - η) ≤ S_l :=
      Finset.sum_le_sum fun a ha ↦ (hl_a a ha).le
    have heq1 : ∑ a ∈ subsysSubIvaSet (r := r) σ, (R a - η) =
        (∑ a ∈ subsysSubIvaSet (r := r) σ, R a) - (V_card : ℝ) * η := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    have hVη : (V_card : ℝ) * η ≤ δ / 2 := by
      dsimp only [η]
      have hpos : (0 : ℝ) < (V_card : ℝ) + 1 := by positivity
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith
    linarith
  linarith

private lemma limsup_logb2_const_mul_add_div_le_one {H_max K : ℕ} (hK : 2 ≤ K) (hH : 0 < H_max)
    (C_noise : ℝ) {f : ℝ → ℝ}
    (hf_nn : ∀ᶠ P : ℝ in Filter.atTop, 0 ≤ f P)
    (hf_le : ∀ᶠ P : ℝ in Filter.atTop,
      f P ≤ Real.logb 2 (1 + 2 * ((K : ℝ) - 1) ^ 2 * (H_max : ℝ) ^ 2 * P) + C_noise) :
    Filter.limsup (fun P : ℝ ↦ f P / Real.logb 2 P) Filter.atTop ≤ 1 := by
  have hKR : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hKm1_pos : (0 : ℝ) < (K : ℝ) - 1 := by linarith
  have hH_pos : (0 : ℝ) < H_max := Nat.cast_pos.mpr hH
  let C : ℝ := 2 * ((K : ℝ) - 1) ^ 2 * (H_max : ℝ) ^ 2
  have hC_pos : 0 < C := by positivity
  have hlogP_top : Filter.Tendsto (fun P : ℝ ↦ Real.logb 2 P) Filter.atTop Filter.atTop := by
    simp only [Real.logb]
    exact Filter.Tendsto.atTop_div_const (Real.log_pos (by norm_num)) Real.tendsto_log_atTop
  have hlim_up :
      Filter.Tendsto (fun P : ℝ ↦ (Real.logb 2 ((C + 1) * P) + C_noise) / Real.logb 2 P)
        Filter.atTop (nhds 1) := by
    have hev : ∀ᶠ P : ℝ in Filter.atTop,
        (Real.logb 2 ((C + 1) * P) + C_noise) / Real.logb 2 P =
          1 + (Real.logb 2 (C + 1) + C_noise) / Real.logb 2 P := by
      filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with P hP2
      have hP0 : 0 < P := by linarith
      have hlogP : Real.logb 2 P ≠ 0 := (Real.logb_pos (by norm_num) (by linarith)).ne'
      rw [Real.logb_mul (by positivity) hP0.ne', add_div, add_div, div_self hlogP]
      ring
    have hlim : Filter.Tendsto (fun P : ℝ ↦
          1 + (Real.logb 2 (C + 1) + C_noise) / Real.logb 2 P) Filter.atTop (nhds (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hlogP_top)
    rw [add_zero] at hlim
    exact hlim.congr' (hev.mono fun _ h ↦ h.symm)
  have hbd : Filter.IsBoundedUnder (· ≥ ·) Filter.atTop (fun P : ℝ ↦ f P / Real.logb 2 P) := by
    refine ⟨(0 : ℝ), Filter.eventually_map.mpr ?_⟩
    filter_upwards [hf_nn, Filter.eventually_gt_atTop (1 : ℝ)] with P hP_nn hP1
    exact div_nonneg hP_nn (Real.logb_nonneg (by norm_num) hP1.le)
  have hcob : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop (fun P : ℝ ↦ f P / Real.logb 2 P) :=
    hbd.isCoboundedUnder_le
  have hle_eps : ∀ ε > 0, Filter.limsup (fun P : ℝ ↦ f P / Real.logb 2 P) Filter.atTop ≤ 1 + ε := by
    intro ε hε
    have hev_u := hlim_up.eventually (gt_mem_nhds (by linarith : 1 < 1 + ε))
    refine Filter.limsup_le_of_le hcob ?_
    filter_upwards [hf_le, hev_u, Filter.eventually_gt_atTop (1 : ℝ)] with P hP_le hP_u hP1
    have hlogP : 0 < Real.logb 2 P := Real.logb_pos (by norm_num) hP1
    have h1CP : 1 + C * P ≤ (C + 1) * P := by nlinarith
    have hlog_le : Real.logb 2 (1 + C * P) ≤ Real.logb 2 ((C + 1) * P) := by
      simp only [Real.logb]
      exact div_le_div_of_nonneg_right
        (Real.log_le_log (by positivity) h1CP) (Real.log_nonneg (by norm_num))
    calc f P / Real.logb 2 P
        ≤ (Real.logb 2 (1 + C * P) + C_noise) / Real.logb 2 P :=
          div_le_div_of_nonneg_right hP_le hlogP.le
      _ ≤ (Real.logb 2 ((C + 1) * P) + C_noise) / Real.logb 2 P :=
          div_le_div_of_nonneg_right (add_le_add hlog_le le_rfl) hlogP.le
      _ ≤ 1 + ε := hP_u.le
  exact le_of_forall_pos_le_add fun ε hε ↦ hle_eps ε hε

/-- High-SNR subsystem DoF upper bound for any node ordering $\sigma \in \mathfrak{S}_{\mathsf{K}}$:
$$\varlimsup_{\mathsf{P} \to \infty} \sup_{\mathbf{R} \in \mathcal{C}_{\mathrm{nc}}(\mathsf{P})}
\frac{\sum_{a \in \mathcal{V}(\sigma)} R_a}{\log_2 \mathsf{P}} \le 1.$$ -/
theorem limsup_sum_subsysSubIvaSet_le_one {K r H_max : ℕ} (hK : 2 ≤ K) {μ : Measure ℝ}
    (hμ : IsBoundedFadingLaw H_max μ) (σ : Equiv.Perm (Fin K)) :
    Filter.limsup (fun P : ℝ ↦
      sSup ((fun R : SubIvaIdx K r → ℝ ↦ ∑ a ∈ subsysSubIvaSet σ, R a) ''
        achievableNonCoopRates K r μ P) / Real.logb 2 P) Filter.atTop ≤ 1 := by
  let _ : IsProbabilityMeasure μ := hμ.isProb
  have hKR : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hKm1_pos : (0 : ℝ) < (K : ℝ) - 1 := by linarith
  have hH_nn : (0 : ℝ) ≤ H_max := Nat.cast_nonneg H_max
  let C_noise : ℝ := fadingNoiseConst H_max K μ / Real.log 2
  have hB_nn : ∀ P ≥ (0 : ℝ), 0 ≤ Real.logb 2 (1 + 2 * ((K : ℝ) - 1) ^ 2 * (H_max : ℝ) ^ 2 * P) +
      C_noise := fun P hP0 ↦ add_nonneg
    (Real.logb_nonneg (by norm_num)
      (by linarith [show 0 ≤ 2 * ((K : ℝ) - 1) ^ 2 * (H_max : ℝ) ^ 2 * P by positivity]))
    (div_nonneg (fadingNoiseConst_nonneg H_max K μ) (Real.log_pos (by norm_num)).le)
  refine limsup_logb2_const_mul_add_div_le_one hK hμ.pos_H_max C_noise ?_ ?_
  · filter_upwards with P
    refine Real.sSup_nonneg ?_
    rintro x ⟨R, hR, rfl⟩
    exact Finset.sum_nonneg fun a _ ↦
      (isAchievableNonCoopRateTuple_iff.mp (mem_achievableNonCoopRates_iff.mp hR)).1 a
  · filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with P hP0
    refine Real.sSup_le ?_ (hB_nn P hP0)
    rintro x ⟨R, hR, rfl⟩
    exact sum_subsysSubIvaSet_rate_le hK hμ hP0 (mem_achievableNonCoopRates_iff.mp hR) σ

/-- **Lemma 2** on the cyclic subsystem $\mathcal{V}(t, j)$:
$$\varlimsup_{\mathsf{P} \to \infty} \sup_{\mathbf{R} \in \mathcal{C}_{\mathrm{nc}}(\mathsf{P})}
\frac{\sum_{a \in \mathcal{V}(t, j)} R_a}{\log_2 \mathsf{P}} \le 1.$$ -/
theorem limsup_sum_cyclicSubsysSubIvaSet_le_one {K r H_max : ℕ} (hK : 2 ≤ K)
    {μ : Measure ℝ} (hμ : IsBoundedFadingLaw H_max μ) (t j : Fin K) (hjt : j ≠ t) :
    Filter.limsup (fun P : ℝ ↦
      sSup ((fun R : SubIvaIdx K r → ℝ ↦ ∑ a ∈ cyclicSubsysSubIvaSet hK t j hjt, R a) ''
        achievableNonCoopRates K r μ P) / Real.logb 2 P) Filter.atTop ≤ 1 := by
  simpa only [cyclicSubsysSubIvaSet_def] using
    limsup_sum_subsysSubIvaSet_le_one hK hμ (cyclicSubsysPerm hK t j hjt)

/-- **Section V Non-Cooperative SDoF Converse** (`\eqref{eq:Su}`–line 988): under
$3 \le \mathsf{K}$, $1 \le \mathsf{r} < \mathsf{K}$, and bounded fading,
$$\mathrm{SDoF}_{\mathrm{nc}}(\mathsf{r}) \le
\frac{\mathsf{K}(\mathsf{K}-1)\mathsf{r}}{(\mathsf{K}-2)\mathsf{r} + \mathsf{K} - 1}.$$ -/
theorem nonCoopSDoF_le {K r H_max : ℕ} (hK : 3 ≤ K) (hr1 : 1 ≤ r) (hrK : r < K)
    {μ : Measure ℝ} (hμ : IsBoundedFadingLaw H_max μ) :
    nonCoopSDoF K r μ ≤
      ((K : ℝ) * ((K : ℝ) - 1) * (r : ℝ)) / (((K : ℝ) - 2) * (r : ℝ) + (K : ℝ) - 1) := by
  let _ : IsProbabilityMeasure μ := hμ.isProb
  let B_nc : ℝ := ((K : ℝ) * ((K : ℝ) - 1) * (r : ℝ)) / (((K : ℝ) - 2) * (r : ℝ) + (K : ℝ) - 1)
  have hKR : (3 : ℝ) ≤ K := by exact_mod_cast hK
  have hKm1_pos : (0 : ℝ) < (K : ℝ) - 1 := by linarith
  have hH_nn : (0 : ℝ) ≤ H_max := Nat.cast_nonneg H_max
  have hrR_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr1
  have hden_pos : 0 < ((K : ℝ) - 2) * (r : ℝ) + (K : ℝ) - 1 := by nlinarith
  have hBnc_pos : 0 < B_nc := by dsimp [B_nc]; positivity
  let C_noise : ℝ := fadingNoiseConst H_max K μ / Real.log 2
  have hlogP_top : Filter.Tendsto (fun P : ℝ ↦ Real.logb 2 P) Filter.atTop Filter.atTop := by
    simp only [Real.logb]
    exact Filter.Tendsto.atTop_div_const (Real.log_pos (by norm_num)) Real.tendsto_log_atTop
  have hB_nn : ∀ P ≥ (0 : ℝ), 0 ≤ Real.logb 2 (1 + 2 * ((K : ℝ) - 1) ^ 2 * (H_max : ℝ) ^ 2 * P) +
      C_noise := fun P hP0 ↦ add_nonneg
    (Real.logb_nonneg (by norm_num)
      (by linarith [show 0 ≤ 2 * ((K : ℝ) - 1) ^ 2 * (H_max : ℝ) ^ 2 * P by positivity]))
    (div_nonneg (fadingNoiseConst_nonneg H_max K μ) (Real.log_pos (by norm_num)).le)
  let N_sub : ℝ := ((Nat.choose (K - 2) r + r * Nat.choose (K - 1) r : ℕ) : ℝ)
  let N_tot : ℝ := ((r * Nat.choose K r * (K - r) : ℕ) : ℝ)
  have hN_tot_pos : 0 < N_tot := by
    dsimp only [N_tot]
    exact_mod_cast Nat.mul_pos (Nat.mul_pos hr1 (Nat.choose_pos hrK.le)) (Nat.sub_pos_of_lt hrK)
  have hN_sub_pos : 0 < N_sub := by
    have h1 : 0 < Nat.choose (K - 1) r := Nat.choose_pos (by omega)
    dsimp only [N_sub]
    exact_mod_cast Nat.add_pos_right _ (Nat.mul_pos hr1 h1)
  have hratio_eq : N_tot / N_sub = B_nc := subIva_card_div_subsys_card_eq hK hrK
  have hsSup_le : ∀ P ≥ (0 : ℝ),
      sSup ((fun R : SubIvaIdx K r → ℝ ↦ ∑ a, R a) '' achievableNonCoopRates K r μ P) ≤
        B_nc * (Real.logb 2 (1 + 2 * ((K : ℝ) - 1) ^ 2 * (H_max : ℝ) ^ 2 * P) + C_noise) := by
    intro P hP0
    refine Real.sSup_le ?_ (mul_nonneg hBnc_pos.le (hB_nn P hP0))
    rintro x ⟨R, hR, rfl⟩
    let B_P : ℝ := Real.logb 2 (1 + 2 * ((K : ℝ) - 1) ^ 2 * (H_max : ℝ) ^ 2 * P) + C_noise
    have hsum_perm :
        (∑ σ : Equiv.Perm (Fin K), ∑ a ∈ subsysSubIvaSet σ, R a) ≤ (Nat.factorial K : ℝ) * B_P := by
      calc ∑ σ : Equiv.Perm (Fin K), ∑ a ∈ subsysSubIvaSet σ, R a
          ≤ ∑ _σ : Equiv.Perm (Fin K), B_P := Finset.sum_le_sum fun σ _ ↦
            sum_subsysSubIvaSet_rate_le (by omega) hμ hP0 (mem_achievableNonCoopRates_iff.mp hR) σ
        _ = (Nat.factorial K : ℝ) * B_P := by simp [Fintype.card_perm]
    rw [sum_perm_subsysSubIvaSet_eq hK hr1 hrK R] at hsum_perm
    have hfact_pos : (0 : ℝ) < (Nat.factorial K : ℝ) := by exact_mod_cast Nat.factorial_pos K
    have hcoef_eq :
        ((Nat.factorial K * (Nat.choose (K - 2) r + r * Nat.choose (K - 1) r) : ℕ) : ℝ) /
            ((r * Nat.choose K r * (K - r) : ℕ) : ℝ) =
          (Nat.factorial K : ℝ) * (N_sub / N_tot) := by
      push_cast [N_sub, N_tot]
      ring
    rw [hcoef_eq, mul_assoc] at hsum_perm
    have hsub_le := le_of_mul_le_mul_left hsum_perm hfact_pos
    have hB_inv : N_sub / N_tot = B_nc⁻¹ := by rw [← hratio_eq, inv_div]
    rw [hB_inv, inv_mul_le_iff₀ hBnc_pos] at hsub_le
    exact hsub_le
  have hcob : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop
      (fun P : ℝ ↦ sSup ((fun R : SubIvaIdx K r → ℝ ↦ ∑ a, R a) ''
        achievableNonCoopRates K r μ P) / Real.logb 2 P) :=
    (isBoundedUnder_nonCoopSDoFRatio_ge K r μ).isCoboundedUnder_le
  let C : ℝ := 2 * ((K : ℝ) - 1) ^ 2 * (H_max : ℝ) ^ 2
  have hC_pos : 0 < C := by
    have : (0 : ℝ) < H_max := Nat.cast_pos.mpr hμ.pos_H_max
    positivity
  have hlim_up :
      Filter.Tendsto (fun P : ℝ ↦ B_nc * ((Real.logb 2 ((C + 1) * P) + C_noise) / Real.logb 2 P))
        Filter.atTop (nhds B_nc) := by
    have hev : ∀ᶠ P : ℝ in Filter.atTop,
        (Real.logb 2 ((C + 1) * P) + C_noise) / Real.logb 2 P =
          1 + (Real.logb 2 (C + 1) + C_noise) / Real.logb 2 P := by
      filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with P hP2
      have hP0 : 0 < P := by linarith
      have hlogP : Real.logb 2 P ≠ 0 := (Real.logb_pos (by norm_num) (by linarith)).ne'
      rw [Real.logb_mul (by positivity) hP0.ne', add_div, add_div, div_self hlogP]
      ring
    have hlim : Filter.Tendsto (fun P : ℝ ↦
          1 + (Real.logb 2 (C + 1) + C_noise) / Real.logb 2 P) Filter.atTop (nhds (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hlogP_top)
    rw [add_zero] at hlim
    simpa using tendsto_const_nhds.mul (hlim.congr' (hev.mono fun _ h ↦ h.symm))
  rw [nonCoopSDoF_def]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hev_u := hlim_up.eventually (gt_mem_nhds (by linarith : B_nc < B_nc + ε))
  refine Filter.limsup_le_of_le hcob ?_
  filter_upwards [hev_u, Filter.eventually_gt_atTop (1 : ℝ)] with P hP_u hP1
  have hlogP : 0 < Real.logb 2 P := Real.logb_pos (by norm_num) hP1
  have h1CP : 1 + C * P ≤ (C + 1) * P := by nlinarith
  have hlog_le : Real.logb 2 (1 + C * P) ≤ Real.logb 2 ((C + 1) * P) := by
    simp only [Real.logb]
    exact div_le_div_of_nonneg_right
      (Real.log_le_log (by positivity) h1CP) (Real.log_nonneg (by norm_num))
  calc sSup ((fun R : SubIvaIdx K r → ℝ ↦ ∑ a, R a) ''
          achievableNonCoopRates K r μ P) / Real.logb 2 P
      ≤ (B_nc * (Real.logb 2 (1 + C * P) + C_noise)) / Real.logb 2 P :=
        div_le_div_of_nonneg_right (hsSup_le P (by linarith)) hlogP.le
    _ ≤ B_nc * ((Real.logb 2 ((C + 1) * P) + C_noise) / Real.logb 2 P) := by
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right (add_le_add hlog_le le_rfl) hlogP.le) hBnc_pos.le
    _ ≤ B_nc + ε := hP_u.le

/-- **Theorem 2 (`\label{thm:split_converse}`, `\eqref{eqn:split_converse}`)**: under
$3 \le \mathsf{K}$, $1 \le \mathsf{r} < \mathsf{K}$, and bounded fading
`IsBoundedFadingLaw H_max μ`,
every achievable non-cooperative sub-IVA NDT satisfies
$$\Delta \ge \frac{1}{\mathsf{K}}\left(1 - \frac{\mathsf{r}}{\mathsf{K}}\right) \cdot
\frac{(\mathsf{K}-2)\mathsf{r} + \mathsf{K} - 1}{\mathsf{r}(\mathsf{K}-1)},$$
and whenever the achievable non-cooperative NDT set is nonempty,
$\Delta_{\mathrm{nc}}(\mathsf{r})$ satisfies the same lower bound. -/
theorem nonCoopCombinatorialNDT_ge {K r H_max : ℕ} (hK : 3 ≤ K) (hr1 : 1 ≤ r) (hrK : r < K)
    {μ : Measure ℝ} (hμ : IsBoundedFadingLaw H_max μ) :
    (∀ Δ : ℝ, IsAchievableNonCoopNDT K r μ Δ → nonCoopConverseNDTBound K r ≤ Δ) ∧
      ({Δ | IsAchievableNonCoopNDT K r μ Δ}.Nonempty →
        nonCoopConverseNDTBound K r ≤ nonCoopCombinatorialNDT K r μ) := by
  let B_nc : ℝ := ((K : ℝ) * ((K : ℝ) - 1) * (r : ℝ)) / (((K : ℝ) - 2) * (r : ℝ) + (K : ℝ) - 1)
  have hKR : (3 : ℝ) ≤ K := by exact_mod_cast hK
  have hKm1 : (0 : ℝ) < (K : ℝ) - 1 := by linarith
  have hrR_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr1
  have hden_pos : 0 < ((K : ℝ) - 2) * (r : ℝ) + (K : ℝ) - 1 := by nlinarith
  have hBnc_pos : 0 < B_nc := by dsimp [B_nc]; positivity
  have heq_bound : (1 - (r : ℝ) / (K : ℝ)) / B_nc = nonCoopConverseNDTBound K r := by
    rw [nonCoopConverseNDTBound_def]
    dsimp only [B_nc]
    have hKne : (K : ℝ) ≠ 0 := by linarith
    have hKm1 : (K : ℝ) - 1 ≠ 0 := by linarith
    field_simp [hKne, hKm1, hrR_pos.ne', hden_pos.ne']
  have hbridge := div_le_nonCoopCombinatorialNDT_of_nonCoopSDoF_le hr1 hrK hμ hBnc_pos
    (nonCoopSDoF_le hK hr1 hrK hμ)
  rwa [heq_bound] at hbridge

end Papers.arxiv_2601_11844
