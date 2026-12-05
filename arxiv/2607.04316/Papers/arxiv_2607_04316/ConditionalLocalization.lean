module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Netzer Moriya, "A Gaussian-Perron
   Prime-Side Defect and Local Profiles Near Critical-Line Zeros of the Riemann Zeta Function",
   arXiv:2607.04316, https://arxiv.org/abs/2607.04316. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_04316.DampingGeometry
public import Papers.arxiv_2607_04316.ExplicitFormula

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Conditional Full Nonlocal Remainder Localization and Local Profile

This module formalizes Section 7 and Appendix A1 of Netzer Moriya, *"A Gaussian–Perron Prime-Side
Defect and Local Profiles Near Critical-Line Zeros of the Riemann Zeta Function"*
(`arXiv:2607.04316`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2607_04316.exists_ne_one_and_riemannZeta_ne_zero_near_zero`: for any non-trivial
  zero $\rho_0$ and compact $K \subset \mathbb{C} \setminus \{0\}$, the scaled point
  $s = \rho_0 + \lambda / \log X$ avoids $1$ and all zeros of $\zeta$ for large $X$.
- `Papers.arxiv_2607_04316.exists_tail_zero_sum_const`,
  `Papers.arxiv_2607_04316.tail_nonSelectedZeroSum_bound`: unit-interval zero-counting shell
  summation and Appendix A1 exponential tail bound for non-selected zeros with
  $|\gamma' - \gamma_0| > M$.
- `Papers.arxiv_2607_04316.pole_term_bound`: exponential decay of the pole residue contribution
  at $1$ under the pole-damping condition.
- `Papers.arxiv_2607_04316.shifted_contour_verticalIntegrable_and_bound`: absolute vertical
  integrability and $O(Y^{-1/2} e^{-Y(d - \alpha^2 d^2)})$ decay of the shifted contour integral
  under a polylogarithmic bound on $\zeta'/\zeta$ along $\mathrm{Re}(z) = -d$.
- `Papers.arxiv_2607_04316.full_remainder_localization`,
  `Papers.arxiv_2607_04316.conditional_full_local_profile`: Theorem
  `thm:full-remainder-localization` — exponential localization of the full nonlocal remainder
  $\mathcal{E}_{\rho_0,X,\alpha}(\rho_0 + \lambda / \log X)$ and the resulting full local profile
  for $\Delta_{X,\alpha}(\rho_0 + \lambda / \log X)$.
- `Papers.arxiv_2607_04316.cor_conditional_full_profile`,
  `Papers.arxiv_2607_04316.tendstoUniformlyOn_primeForceDefect_conditional`: Corollary
  `cor:conditional-full-profile` — $O_K(1 / \log X)$ approximation and uniform convergence on
  compact subsets of $\mathbb{C} \setminus \{0\}$.

## Source correspondence

- `nRHD_8.tex`:
  - Section 7, `\eqref{eq:remainder-bound}`,
    `\eqref{eq:full-profile}` and Appendix A1:
    `tail_nonSelectedZeroSum_bound`, `pole_term_bound`,
    `shifted_contour_verticalIntegrable_and_bound`, `full_remainder_localization`,
    `conditional_full_local_profile`
  - Section 7, `\label{cor:conditional-full-profile}`:
    `cor_conditional_full_profile`, `tendstoUniformlyOn_primeForceDefect_conditional`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_04316

open Complex Real Filter Topology Set MeasureTheory

/-! ### 1. Local nonvanishing and compact-set helpers -/

private lemma exists_pos_norm_le_compact {K : Set ℂ} (hK : IsCompact K) :
    ∃ R > 0, ∀ lam ∈ K, ‖lam‖ ≤ R := by
  rcases hK.isBounded.subset_closedBall (0 : ℂ) with ⟨R, hR⟩
  refine ⟨max R 1, lt_of_lt_of_le zero_lt_one (le_max_right R 1), fun lam hlam ↦ ?_⟩
  have hmem : lam ∈ Metric.closedBall (0 : ℂ) R := hR hlam
  rw [Metric.mem_closedBall, dist_zero_right] at hmem
  exact hmem.trans (le_max_left R 1)

private lemma exists_annulus_bounds_compact {K : Set ℂ} (hK : IsCompact K) (hK0 : (0 : ℂ) ∉ K) :
    ∃ r > 0, ∃ R > 0, ∀ lam ∈ K, r ≤ ‖lam‖ ∧ ‖lam‖ ≤ R := by
  obtain ⟨R, hR, hRbd⟩ := exists_pos_norm_le_compact hK
  by_cases hne : K.Nonempty
  · obtain ⟨w, hwK, hwmin⟩ := hK.exists_isMinOn hne continuous_norm.continuousOn
    have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr fun h ↦ hK0 (h ▸ hwK)
    exact ⟨‖w‖, hw_pos, R, hR, fun lam hlam ↦ ⟨hwmin hlam, hRbd lam hlam⟩⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    exact ⟨1, zero_lt_one, R, hR, fun _ hlam ↦ (hne ▸ hlam).elim⟩

private lemma exp_le_props_loc {Y₀ X : ℝ} (hY₀ : 0 < Y₀) (hX : Real.exp Y₀ ≤ X) :
    1 < X ∧ 0 < X ∧ Y₀ ≤ Real.log X := by
  have hX1 : 1 < X := lt_of_lt_of_le (Real.one_lt_exp_iff.mpr hY₀) hX
  have hlog : Y₀ ≤ Real.log X := by
    have := Real.log_le_log (Real.exp_pos Y₀) hX
    rwa [Real.log_exp] at this
  exact ⟨hX1, zero_lt_one.trans hX1, hlog⟩

/-- Near any non-trivial zero $\rho_0$ and for $\lambda$ in a compact subset
$K \subset \mathbb{C} \setminus \{0\}$, the scaled point $s = \rho_0 + \lambda / \log X$ avoids
both the pole $1$ and all zeros of `riemannZeta` for all sufficiently large $X$. -/
theorem exists_ne_one_and_riemannZeta_ne_zero_near_zero {ρ₀ : ℂ} (hρ₀ : IsNontrivialZero ρ₀)
    {K : Set ℂ} (hK : IsCompact K) (hK0 : (0 : ℂ) ∉ K) :
    ∃ Y₀ > 0, ∀ X : ℝ, Real.exp Y₀ ≤ X → ∀ lam ∈ K,
      ρ₀ + lam / (Real.log X : ℂ) ≠ 1 ∧
      riemannZeta (ρ₀ + lam / (Real.log X : ℂ)) ≠ 0 := by
  obtain ⟨r, hr, R, hR, hbounds⟩ := exists_annulus_bounds_compact hK hK0
  have hρ₀_ne1 : ρ₀ ≠ 1 := hρ₀.ne_one
  have han : AnalyticAt ℂ riemannZeta ρ₀ := analyticOn_riemannZeta ρ₀ hρ₀_ne1
  have hnot_ev0 : ¬(∀ᶠ z in 𝓝 ρ₀, riemannZeta z = 0) := by
    intro h0
    exact analyticOrderAt_riemannZeta_ne_top hρ₀_ne1 (analyticOrderAt_eq_top.mpr h0)
  have hev_ne : ∀ᶠ z in 𝓝[≠] ρ₀, riemannZeta z ≠ 0 :=
    han.eventually_eq_zero_or_eventually_ne_zero.resolve_left hnot_ev0
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev_ne
  obtain ⟨δ, hδ_pos, hδ⟩ := hev_ne
  have h1_pos : 0 < ‖(1 : ℂ) - ρ₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hρ₀_ne1.symm)
  set ε : ℝ := min δ (‖(1 : ℂ) - ρ₀‖ / 2)
  have hε_pos : 0 < ε := lt_min hδ_pos (by positivity)
  set Y₀ : ℝ := max 1 (2 * R / ε)
  have hY₀_pos : 0 < Y₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨Y₀, hY₀_pos, fun X hX lam hlam ↦ ?_⟩
  obtain ⟨_, _, hlog_ge⟩ := exp_le_props_loc hY₀_pos hX
  set Y : ℝ := Real.log X
  have hY_pos : 0 < Y := lt_of_lt_of_le hY₀_pos hlog_ge
  obtain ⟨hlam_lo, hlam_hi⟩ := hbounds lam hlam
  have hdiff_eq : (ρ₀ + lam / (Y : ℂ)) - ρ₀ = lam / (Y : ℂ) := by ring
  have hdist_pos : 0 < ‖lam / (Y : ℂ)‖ := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hY_pos.le]
    exact div_pos (lt_of_lt_of_le hr hlam_lo) hY_pos
  have hdist_lt : ‖lam / (Y : ℂ)‖ < ε := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hY_pos.le, div_lt_iff₀ hY_pos]
    have h2 : 2 * R ≤ Y * ε := (div_le_iff₀ hε_pos).mp (le_trans (le_max_right _ _) hlog_ge)
    linarith
  have hne_ρ₀ : ρ₀ + lam / (Y : ℂ) ≠ ρ₀ := by
    intro h
    have h0 : lam / (Y : ℂ) = 0 := by linear_combination h
    rw [h0, norm_zero] at hdist_pos
    exact lt_irrefl 0 hdist_pos
  have hne1 : ρ₀ + lam / (Y : ℂ) ≠ 1 := by
    intro h
    have heq : (1 : ℂ) - ρ₀ = lam / (Y : ℂ) := by linear_combination -h
    have hle : ‖lam / (Y : ℂ)‖ < ‖(1 : ℂ) - ρ₀‖ / 2 := lt_of_lt_of_le hdist_lt (min_le_right _ _)
    rw [← heq] at hle
    linarith
  have hζne : riemannZeta (ρ₀ + lam / (Y : ℂ)) ≠ 0 := by
    refine hδ ?_ hne_ρ₀
    rw [dist_eq_norm, hdiff_eq]
    exact lt_of_lt_of_le hdist_lt (min_le_left _ _)
  exact ⟨hne1, hζne⟩

/-! ### 2. Reusable shell-summation tail bound for non-trivial zeros -/

private lemma summable_shell_poly_exp {A : ℝ} (hA : 0 < A) (γ₀ : ℝ) :
    Summable (fun k : ℕ ↦
      ((k : ℝ) + 2) * (|γ₀| + (k : ℝ) + 3) * Real.exp (-A * (k : ℝ) ^ 2)) := by
  rw [← summable_nat_add_iff 1]
  let C : ℝ := 6 * (|γ₀| + 4) / A ^ 2
  have hbase : Summable (fun k : ℕ ↦ C * (1 / ((k + 1 : ℕ) : ℝ) ^ 2)) := by
    have hpow : Summable (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) ^ 2)) :=
      Real.summable_one_div_nat_pow.mpr one_lt_two
    exact ((summable_nat_add_iff 1).mpr hpow).mul_left C
  refine Summable.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_) hbase
  set r : ℝ := ((k + 1 : ℕ) : ℝ)
  have hr1 : 1 ≤ r := by simp [r]
  have hr_pos : 0 < r := by positivity
  have h1 : r + 2 ≤ 3 * r := by linarith
  have h2 : |γ₀| + r + 3 ≤ (|γ₀| + 4) * r := by nlinarith [abs_nonneg γ₀]
  have hmul : (r + 2) * (|γ₀| + r + 3) ≤ 3 * (|γ₀| + 4) * r ^ 2 := by
    have := mul_le_mul h1 h2 (by positivity) (by positivity)
    linarith
  have hexp_ge : (A * r ^ 2) ^ 2 / 2 ≤ Real.exp (A * r ^ 2) := by
    have hsum := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ A * r ^ 2) 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, pow_zero, pow_one,
      Nat.cast_one, Nat.cast_ofNat, div_one] at hsum
    linarith [show (0 : ℝ) ≤ 1 + A * r ^ 2 by positivity]
  have hexp_inv : Real.exp (-A * r ^ 2) ≤ 2 / (A ^ 2 * r ^ 4) := by
    rw [show -A * r ^ 2 = -(A * r ^ 2) by ring, Real.exp_neg]
    have hinv := inv_anti₀ (by positivity : 0 < (A * r ^ 2) ^ 2 / 2) hexp_ge
    calc (Real.exp (A * r ^ 2))⁻¹ ≤ ((A * r ^ 2) ^ 2 / 2)⁻¹ := hinv
      _ = 2 / (A ^ 2 * r ^ 4) := by field_simp
  calc (r + 2) * (|γ₀| + r + 3) * Real.exp (-A * r ^ 2)
      ≤ (3 * (|γ₀| + 4) * r ^ 2) * (2 / (A ^ 2 * r ^ 4)) :=
        mul_le_mul hmul hexp_inv (Real.exp_nonneg _) (by positivity)
    _ = C * (1 / r ^ 2) := by dsimp [C]; field_simp [hA.ne', hr_pos.ne']; ring

/-- Unit-interval zero-counting shell summation for Gaussian-damped tails of non-trivial zeros:
if a set $S$ of non-trivial zeros satisfies $|\mathrm{Im}(\rho) - \gamma_0| \ge M \ge 1$ and each
term is bounded by $A_0 m_\rho \exp(-c_{\mathrm{tail}} Y (\mathrm{Im}(\rho) - \gamma_0)^2)$ for
$Y \ge 1$, then the total sum is bounded by
$C_{\mathrm{tail}}(\gamma_0, c_{\mathrm{tail}}) \cdot A_0 \exp(-(c_{\mathrm{tail}}/2) M^2 Y)$. -/
theorem exists_tail_zero_sum_const (γ₀ : ℝ) {c_tail : ℝ} (hc_tail : 0 < c_tail) :
    ∃ C_tail > 0, ∀ (M A₀ Y : ℝ), 1 ≤ M → 0 ≤ A₀ → 1 ≤ Y →
      ∀ (S : Set ℂ) (f : ℂ → ℝ),
        (∀ ρ ∈ S, IsNontrivialZero ρ ∧ M ≤ |ρ.im - γ₀|) →
        (∀ ρ ∈ S, 0 ≤ f ρ ∧ f ρ ≤ A₀ * (zeroMult ρ : ℝ) *
          Real.exp (-c_tail * Y * (ρ.im - γ₀) ^ 2)) →
        Summable (Set.indicator S f) ∧
        ∑' ρ : ℂ, Set.indicator S f ρ ≤
          C_tail * A₀ * Real.exp (-(c_tail / 2) * M ^ 2 * Y) := by
  classical
  obtain ⟨C_z, hCz_pos, hCz⟩ := exists_sum_zeroMult_abs_sub_le_of_nonneg
  have hA_pos : 0 < c_tail / 2 := by positivity
  let g : ℕ → ℝ := fun k ↦
    ((k : ℝ) + 2) * (|γ₀| + (k : ℝ) + 3) * Real.exp (-(c_tail / 2) * (k : ℝ) ^ 2)
  have hg_sum : Summable g := summable_shell_poly_exp hA_pos γ₀
  have hg_nn : ∀ k : ℕ, 0 ≤ g k := fun k ↦ by dsimp [g]; positivity
  have hg0_pos : 0 < g 0 := by dsimp [g]; positivity
  have htsum_pos : 0 < ∑' k : ℕ, g k :=
    lt_of_lt_of_le hg0_pos (hg_sum.le_tsum 0 fun k _ ↦ hg_nn k)
  let C_tail : ℝ := C_z * (∑' k : ℕ, g k)
  refine ⟨C_tail, mul_pos hCz_pos htsum_pos, fun M A₀ Y hM hA₀ hY S f hS hf ↦ ?_⟩
  have hnn : ∀ ρ : ℂ, 0 ≤ Set.indicator S f ρ := fun ρ ↦
    Set.indicator_nonneg (fun z hz ↦ (hf z hz).1) ρ
  have hfin : ∀ F : Finset ℂ,
      ∑ ρ ∈ F, Set.indicator S f ρ ≤ C_tail * A₀ * Real.exp (-(c_tail / 2) * M ^ 2 * Y) := by
    intro F
    let F₀ : Finset ℂ := F.filter (· ∈ S)
    have hF_eq : ∑ ρ ∈ F, Set.indicator S f ρ = ∑ ρ ∈ F₀, f ρ := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun ρ _ ↦ Set.indicator_apply _ _ _
    rw [hF_eq]
    let K : ℕ := F₀.sup (fun ρ ↦ ⌊|ρ.im - γ₀|⌋₊) + 1
    have hmaps : ∀ ρ ∈ F₀, ⌊|ρ.im - γ₀|⌋₊ ∈ Finset.range K := fun ρ hρ ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := fun z : ℂ ↦ ⌊|z.im - γ₀|⌋₊) hρ))
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    have hshell : ∀ k ∈ Finset.range K,
        ∑ ρ ∈ F₀.filter (fun ρ ↦ ⌊|ρ.im - γ₀|⌋₊ = k), f ρ ≤
          (A₀ * Real.exp (-(c_tail / 2) * M ^ 2 * Y) * C_z) * g k := by
      intro k _
      let B_k : Finset ℂ := (finite_nontrivialZeros_abs_im_sub_le γ₀ ((k : ℝ) + 1)).toFinset
      have hsub : F₀.filter (fun ρ ↦ ⌊|ρ.im - γ₀|⌋₊ = k) ⊆ B_k := by
        intro ρ hρ
        have hρS : ρ ∈ S := (Finset.mem_filter.mp (Finset.mem_filter.mp hρ).1).2
        have hfl : ⌊|ρ.im - γ₀|⌋₊ = k := (Finset.mem_filter.mp hρ).2
        have hlt : |ρ.im - γ₀| < (k : ℝ) + 1 := by
          rw [← hfl]
          exact Nat.lt_floor_add_one _
        exact (finite_nontrivialZeros_abs_im_sub_le γ₀ ((k : ℝ) + 1)).mem_toFinset.mpr
          ⟨(hS ρ hρS).1, hlt.le⟩
      have hterm : ∀ ρ ∈ F₀.filter (fun ρ ↦ ⌊|ρ.im - γ₀|⌋₊ = k),
          f ρ ≤ (A₀ * Real.exp (-(c_tail / 2) * M ^ 2 * Y) *
            Real.exp (-(c_tail / 2) * (k : ℝ) ^ 2)) * (zeroMult ρ : ℝ) := by
        intro ρ hρ
        have hρS : ρ ∈ S := (Finset.mem_filter.mp (Finset.mem_filter.mp hρ).1).2
        have hfl : ⌊|ρ.im - γ₀|⌋₊ = k := (Finset.mem_filter.mp hρ).2
        have hk_le : (k : ℝ) ≤ |ρ.im - γ₀| := by
          rw [← hfl]
          exact Nat.floor_le (abs_nonneg _)
        have hM_le : M ≤ |ρ.im - γ₀| := (hS ρ hρS).2
        have hMsq : M ^ 2 ≤ (ρ.im - γ₀) ^ 2 := by
          have := pow_le_pow_left₀ (by linarith) hM_le 2
          rwa [sq_abs] at this
        have hksq : (k : ℝ) ^ 2 ≤ (ρ.im - γ₀) ^ 2 := by
          have := pow_le_pow_left₀ (Nat.cast_nonneg k) hk_le 2
          rwa [sq_abs] at this
        have hexp_arg : -c_tail * Y * (ρ.im - γ₀) ^ 2 ≤
            -(c_tail / 2) * M ^ 2 * Y + -(c_tail / 2) * (k : ℝ) ^ 2 := by
          have h1 : (c_tail / 2) * M ^ 2 * Y ≤ (c_tail / 2) * Y * (ρ.im - γ₀) ^ 2 := by
            have := mul_le_mul_of_nonneg_left hMsq (by positivity : 0 ≤ (c_tail / 2) * Y)
            linarith
          have h2 : (c_tail / 2) * (k : ℝ) ^ 2 ≤ (c_tail / 2) * Y * (ρ.im - γ₀) ^ 2 := by
            have hkY : (k : ℝ) ^ 2 ≤ Y * (ρ.im - γ₀) ^ 2 := by nlinarith [sq_nonneg (ρ.im - γ₀)]
            have := mul_le_mul_of_nonneg_left hkY hA_pos.le
            linarith
          linarith
        have hexp : Real.exp (-c_tail * Y * (ρ.im - γ₀) ^ 2) ≤
            Real.exp (-(c_tail / 2) * M ^ 2 * Y) * Real.exp (-(c_tail / 2) * (k : ℝ) ^ 2) := by
          rw [← Real.exp_add]
          exact Real.exp_le_exp.mpr hexp_arg
        calc f ρ ≤ A₀ * (zeroMult ρ : ℝ) * Real.exp (-c_tail * Y * (ρ.im - γ₀) ^ 2) :=
              (hf ρ hρS).2
          _ ≤ A₀ * (zeroMult ρ : ℝ) *
                (Real.exp (-(c_tail / 2) * M ^ 2 * Y) * Real.exp (-(c_tail / 2) * (k : ℝ) ^ 2)) :=
              mul_le_mul_of_nonneg_left hexp (by positivity)
          _ = (A₀ * Real.exp (-(c_tail / 2) * M ^ 2 * Y) *
                Real.exp (-(c_tail / 2) * (k : ℝ) ^ 2)) * (zeroMult ρ : ℝ) := by ring
      have hcount : ∑ ρ ∈ B_k, (zeroMult ρ : ℝ) ≤
          C_z * ((k : ℝ) + 2) * (|γ₀| + (k : ℝ) + 3) := by
        have hbd := hCz γ₀ ((k : ℝ) + 1) (by positivity)
        have hlog : Real.log (|γ₀| + ((k : ℝ) + 1) + 2) ≤ |γ₀| + (k : ℝ) + 3 :=
          (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
        have hcast : (∑ ρ ∈ B_k, (zeroMult ρ : ℝ)) =
            ((∑ ρ ∈ B_k, zeroMult ρ : ℕ) : ℝ) := by simp
        rw [hcast]
        calc ((∑ ρ ∈ B_k, zeroMult ρ : ℕ) : ℝ)
            ≤ C_z * (((k : ℝ) + 1) + 1) * Real.log (|γ₀| + ((k : ℝ) + 1) + 2) := hbd
          _ ≤ C_z * (((k : ℝ) + 1) + 1) * (|γ₀| + (k : ℝ) + 3) :=
              mul_le_mul_of_nonneg_left hlog (by positivity)
          _ = C_z * ((k : ℝ) + 2) * (|γ₀| + (k : ℝ) + 3) := by ring
      have hfac_nn : 0 ≤ A₀ * Real.exp (-(c_tail / 2) * M ^ 2 * Y) *
          Real.exp (-(c_tail / 2) * (k : ℝ) ^ 2) := by positivity
      calc ∑ ρ ∈ F₀.filter (fun ρ ↦ ⌊|ρ.im - γ₀|⌋₊ = k), f ρ
          ≤ ∑ ρ ∈ F₀.filter (fun ρ ↦ ⌊|ρ.im - γ₀|⌋₊ = k),
              (A₀ * Real.exp (-(c_tail / 2) * M ^ 2 * Y) *
                Real.exp (-(c_tail / 2) * (k : ℝ) ^ 2)) * (zeroMult ρ : ℝ) :=
            Finset.sum_le_sum hterm
        _ = (A₀ * Real.exp (-(c_tail / 2) * M ^ 2 * Y) *
              Real.exp (-(c_tail / 2) * (k : ℝ) ^ 2)) *
              ∑ ρ ∈ F₀.filter (fun ρ ↦ ⌊|ρ.im - γ₀|⌋₊ = k), (zeroMult ρ : ℝ) := by
            rw [← Finset.mul_sum]
        _ ≤ (A₀ * Real.exp (-(c_tail / 2) * M ^ 2 * Y) *
              Real.exp (-(c_tail / 2) * (k : ℝ) ^ 2)) * ∑ ρ ∈ B_k, (zeroMult ρ : ℝ) :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Nat.cast_nonneg _) hfac_nn
        _ ≤ (A₀ * Real.exp (-(c_tail / 2) * M ^ 2 * Y) *
              Real.exp (-(c_tail / 2) * (k : ℝ) ^ 2)) *
              (C_z * ((k : ℝ) + 2) * (|γ₀| + (k : ℝ) + 3)) :=
            mul_le_mul_of_nonneg_left hcount hfac_nn
        _ = (A₀ * Real.exp (-(c_tail / 2) * M ^ 2 * Y) * C_z) * g k := by dsimp [g]; ring
    calc ∑ k ∈ Finset.range K, ∑ ρ ∈ F₀.filter (fun ρ ↦ ⌊|ρ.im - γ₀|⌋₊ = k), f ρ
        ≤ ∑ k ∈ Finset.range K, (A₀ * Real.exp (-(c_tail / 2) * M ^ 2 * Y) * C_z) * g k :=
          Finset.sum_le_sum hshell
      _ = (A₀ * Real.exp (-(c_tail / 2) * M ^ 2 * Y) * C_z) * ∑ k ∈ Finset.range K, g k := by
          rw [← Finset.mul_sum]
      _ ≤ (A₀ * Real.exp (-(c_tail / 2) * M ^ 2 * Y) * C_z) * ∑' k : ℕ, g k :=
          mul_le_mul_of_nonneg_left (hg_sum.sum_le_tsum (Finset.range K) fun k _ ↦ hg_nn k)
            (by positivity)
      _ = C_tail * A₀ * Real.exp (-(c_tail / 2) * M ^ 2 * Y) := by dsimp [C_tail]; ring
  exact ⟨summable_of_sum_le hnn hfin, Real.tsum_le_of_sum_le hnn hfin⟩

/-- Exponential tail bound and absolute summability for crossed non-selected zeros with
$|\gamma' - \gamma_0| > M$ when $M \ge M_0(\alpha)$ and $\mathrm{Re}(\rho_0) = \frac{1}{2}$. -/
theorem tail_nonSelectedZeroSum_bound {ρ₀ : ℂ} (hρ₀_re : ρ₀.re = 1 / 2)
    {K : Set ℂ} (hK : IsCompact K) {α M : ℝ} (hα : 0 < α) (hM : largeHeightThreshold α ≤ M) :
    ∃ C > 0, ∃ Y₀ > 0, ∀ X : ℝ, Real.exp Y₀ ≤ X → ∀ lam ∈ K, ∀ c d : ℝ,
      let S : Set ℂ :=
        {ρ : ℂ | IsNontrivialZero ρ ∧ ρ ≠ ρ₀ ∧
          -d < (ρ - (ρ₀ + lam / (Real.log X : ℂ))).re ∧
          (ρ - (ρ₀ + lam / (Real.log X : ℂ))).re < c ∧ M < |ρ.im - ρ₀.im|}
      Summable (Set.indicator S (fun ρ ↦ ‖zeroTerm X α (ρ₀ + lam / (Real.log X : ℂ)) ρ‖)) ∧
      ∑' ρ : ℂ, Set.indicator S (fun ρ ↦ ‖zeroTerm X α (ρ₀ + lam / (Real.log X : ℂ)) ρ‖) ρ ≤
        C * Real.exp (-(α ^ 2 / 4) * M ^ 2 * Real.log X) := by
  obtain ⟨R, hRpos, hR⟩ := exists_pos_norm_le_compact hK
  obtain ⟨Y_tail, hY_tail_pos, htail⟩ := norm_gaussianPerronKernel_large_height_le hρ₀_re hK hα
  have hα2_half : 0 < α ^ 2 / 2 := by positivity
  obtain ⟨C_tail, hCtail_pos, hshell⟩ := exists_tail_zero_sum_const ρ₀.im hα2_half
  have hM1 : 1 ≤ M := le_trans (one_le_largeHeightThreshold α) hM
  set Y₀ : ℝ := max Y_tail (max 1 (2 * R))
  have hY₀_pos : 0 < Y₀ := lt_of_lt_of_le hY_tail_pos (le_max_left _ _)
  refine ⟨2 * C_tail, by positivity, Y₀, hY₀_pos, fun X hX lam hlam c d ↦ ?_⟩
  have hX_tail : Real.exp Y_tail ≤ X := le_trans (Real.exp_le_exp.mpr (le_max_left _ _)) hX
  obtain ⟨_, _, hlog_ge⟩ := exp_le_props_loc hY₀_pos hX
  set Y : ℝ := Real.log X
  have hY1 : 1 ≤ Y := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hlog_ge
  have hY2R : 2 * R ≤ Y := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hlog_ge
  have hY_pos : 0 < Y := lt_of_lt_of_le zero_lt_one hY1
  set s : ℂ := ρ₀ + lam / (Y : ℂ)
  let S : Set ℂ := {ρ : ℂ | IsNontrivialZero ρ ∧ ρ ≠ ρ₀ ∧
    -d < (ρ - s).re ∧ (ρ - s).re < c ∧ M < |ρ.im - ρ₀.im|}
  have hf_bd : ∀ ρ ∈ S, 0 ≤ ‖zeroTerm X α s ρ‖ ∧
      ‖zeroTerm X α s ρ‖ ≤
        2 * (zeroMult ρ : ℝ) * Real.exp (-(α ^ 2 / 2) * Y * (ρ.im - ρ₀.im) ^ 2) := by
    intro ρ hρ
    refine ⟨norm_nonneg _, ?_⟩
    have hnt := (isNontrivialZero_iff ρ).mp hρ.1
    have him_ge : largeHeightThreshold α ≤ |ρ.im - ρ₀.im| := le_trans hM hρ.2.2.2.2.le
    have hkern := htail X hX_tail lam hlam ρ hnt.2.1 hnt.2.2 him_ge
    have hdenom : (1 / 2 : ℝ) ≤ ‖ρ - s‖ := by
      have him_eq : (ρ - s).im = (ρ.im - ρ₀.im) - lam.im / Y := by
        simp only [s, Complex.sub_im, Complex.add_im, Complex.div_ofReal_im]
        ring
      have hlam_im : |lam.im / Y| ≤ 1 / 2 := by
        rw [abs_div, abs_of_pos hY_pos, div_le_iff₀ hY_pos]
        have := le_trans (Complex.abs_im_le_norm lam) (hR lam hlam)
        linarith
      have htri : |ρ.im - ρ₀.im| - |lam.im / Y| ≤ |(ρ - s).im| := by
        rw [him_eq]
        exact abs_sub_abs_le_abs_sub (ρ.im - ρ₀.im) (lam.im / Y)
      have h1 : (1 : ℝ) ≤ |ρ.im - ρ₀.im| := le_trans hM1 hρ.2.2.2.2.le
      exact (by linarith : (1 / 2 : ℝ) ≤ |(ρ - s).im|).trans (Complex.abs_im_le_norm (ρ - s))
    rw [zeroTerm_def, norm_mul, norm_div, Complex.norm_natCast]
    have hdiv : ‖gaussianPerronKernel X α (ρ - s)‖ / ‖ρ - s‖ ≤
        2 * Real.exp (-(α ^ 2 / 2) * Y * (ρ.im - ρ₀.im) ^ 2) := by
      calc ‖gaussianPerronKernel X α (ρ - s)‖ / ‖ρ - s‖
          ≤ Real.exp (-(α ^ 2 / 2) * Y * (ρ.im - ρ₀.im) ^ 2) / (1 / 2) :=
            div_le_div₀ (Real.exp_nonneg _) hkern (by norm_num) hdenom
        _ = 2 * Real.exp (-(α ^ 2 / 2) * Y * (ρ.im - ρ₀.im) ^ 2) := by ring
    calc (zeroMult ρ : ℝ) * (‖gaussianPerronKernel X α (ρ - s)‖ / ‖ρ - s‖)
        ≤ (zeroMult ρ : ℝ) * (2 * Real.exp (-(α ^ 2 / 2) * Y * (ρ.im - ρ₀.im) ^ 2)) :=
          mul_le_mul_of_nonneg_left hdiv (Nat.cast_nonneg _)
      _ = 2 * (zeroMult ρ : ℝ) * Real.exp (-(α ^ 2 / 2) * Y * (ρ.im - ρ₀.im) ^ 2) := by ring
  obtain ⟨hsum, hbd⟩ := hshell M 2 Y hM1 (by norm_num) hY1 S (fun ρ ↦ ‖zeroTerm X α s ρ‖)
    (fun ρ hρ ↦ ⟨hρ.1, hρ.2.2.2.2.le⟩) hf_bd
  refine ⟨hsum, ?_⟩
  simpa only [show -(α ^ 2 / 2 / 2) = -(α ^ 2 / 4) by ring, mul_comm C_tail 2] using hbd

/-! ### 3. Exponential decay of the pole contribution -/

/-- Exponential decay of the pole contribution at $1$: if
$Q_\alpha(1; \rho_0 + \lambda / \log X) \le -\eta_{\mathrm{pole}}$ uniformly on a compact
set $K \subset \mathbb{C}$ for large $X$ and $\mathrm{Re}(\rho_0) = \frac{1}{2}$, then
$\lVert \mathcal{P}_{X,\alpha}(\rho_0 + \lambda / \log X) \rVert \le
C e^{-\eta_{\mathrm{pole}} \log X}$
uniformly for $\lambda \in K$ and all $c, d \in \mathbb{R}$. -/
theorem pole_term_bound {ρ₀ : ℂ} (hρ₀_re : ρ₀.re = 1 / 2) {K : Set ℂ} (hK : IsCompact K)
    (α η_pole : ℝ)
    (hpole : ∃ Y_p > 0, ∀ X : ℝ, Real.exp Y_p ≤ X → ∀ lam ∈ K,
      gaussianDamping α 1 (ρ₀ + lam / (Real.log X : ℂ)) ≤ -η_pole) :
    ∃ C > 0, ∃ Y₀ > 0, ∀ X : ℝ, Real.exp Y₀ ≤ X → ∀ lam ∈ K, ∀ c d : ℝ,
      ‖poleContribution X α c d (ρ₀ + lam / (Real.log X : ℂ))‖ ≤
        C * Real.exp (-η_pole * Real.log X) := by
  obtain ⟨R, hRpos, hR⟩ := exists_pos_norm_le_compact hK
  obtain ⟨Y_p, hYp_pos, hYp⟩ := hpole
  set Y₀ : ℝ := max Y_p (4 * R)
  have hY₀_pos : 0 < Y₀ := lt_of_lt_of_le hYp_pos (le_max_left _ _)
  refine ⟨4, by norm_num, Y₀, hY₀_pos, fun X hX lam hlam c d ↦ ?_⟩
  have hXp : Real.exp Y_p ≤ X := le_trans (Real.exp_le_exp.mpr (le_max_left _ _)) hX
  obtain ⟨_, hXpos, hlog_ge⟩ := exp_le_props_loc hY₀_pos hX
  set Y : ℝ := Real.log X
  have hY_pos : 0 < Y := lt_of_lt_of_le hY₀_pos hlog_ge
  set s : ℂ := ρ₀ + lam / (Y : ℂ)
  have h1s_re : (1 / 4 : ℝ) ≤ (1 - s).re := by
    have hre : (1 - s).re = 1 / 2 - lam.re / Y := by
      simp only [s, Complex.sub_re, Complex.one_re, Complex.add_re, Complex.div_ofReal_re, hρ₀_re]
      ring
    have h4R : 4 * R ≤ Y := le_trans (le_max_right _ _) hlog_ge
    have hlam_re : |lam.re / Y| ≤ 1 / 4 := by
      rw [abs_div, abs_of_pos hY_pos, div_le_iff₀ hY_pos]
      have := le_trans (Complex.abs_re_le_norm lam) (hR lam hlam)
      linarith
    linarith [(abs_le.mp hlam_re).2]
  have h1s_norm : (1 / 4 : ℝ) ≤ ‖(1 : ℂ) - s‖ := h1s_re.trans (Complex.re_le_norm _)
  have hdamp := hYp X hXp lam hlam
  have hkern : ‖gaussianPerronKernel X α (1 - s)‖ ≤ Real.exp (-η_pole * Y) := by
    rw [norm_gaussianPerronKernel_eq_exp_gaussianDamping hXpos]
    apply Real.exp_le_exp.mpr
    have := mul_le_mul_of_nonneg_left hdamp hY_pos.le
    linarith
  by_cases hmem : -d < (1 - s).re ∧ (1 - s).re < c
  · rw [poleContribution_of_mem hmem.1 hmem.2, norm_neg, norm_div]
    calc ‖gaussianPerronKernel X α (1 - s)‖ / ‖(1 : ℂ) - s‖
        ≤ Real.exp (-η_pole * Y) / (1 / 4) :=
          div_le_div₀ (Real.exp_nonneg _) hkern (by norm_num) h1s_norm
      _ = 4 * Real.exp (-η_pole * Y) := by ring
  · rw [poleContribution_of_notMem hmem, norm_zero]
    positivity

/-! ### 4. Shifted contour vertical integrability and Gaussian decay -/

/-- Absolute vertical integrability and explicit Gaussian decay of the shifted contour integral
along $\mathrm{Re}(z) = -d$: whenever $X > 1$, $\alpha > 0$, $d > 0$,
$\log X \ge \max(1, 1/\alpha^2)$, and $(\zeta'/\zeta)(s - d + iv)$ avoids poles with
$\lVert (\zeta'/\zeta)(s - d + iv) \rVert \le C_\zeta \log^A(B_0 + |v|)$ ($B_0 \ge 2$, $A > 0$),
the integrand is vertically integrable on $\mathrm{Re}(z) = -d$ and satisfies
$$\left\lVert \frac{1}{2\pi i} \int_{-d - i\infty}^{-d + i\infty} F_s(z)\,dz \right\rVert
  \le \frac{C_\zeta \log^A(B_0 + 1) e^{A^2/2} \sqrt{2\pi}}{2\pi d \alpha}
      (\log X)^{-1/2} e^{-(\log X)(d - \alpha^2 d^2)}.$$ -/
theorem shifted_contour_verticalIntegrable_and_bound {X α d C_ζ A B₀ : ℝ} {s : ℂ}
    (hX : 1 < X) (hα : 0 < α) (hd : 0 < d) (hY_ge : max 1 (1 / α ^ 2) ≤ Real.log X)
    (hCζ : 0 < C_ζ) (hA : 0 < A) (hB₀ : 2 ≤ B₀)
    (havoid : ∀ v : ℝ,
      s + ((-d : ℂ) + (v : ℂ) * Complex.I) ≠ 1 ∧
      riemannZeta (s + ((-d : ℂ) + (v : ℂ) * Complex.I)) ≠ 0)
    (hbd : ∀ v : ℝ,
      ‖logDeriv riemannZeta (s + ((-d : ℂ) + (v : ℂ) * Complex.I))‖ ≤
        C_ζ * (Real.log (B₀ + |v|)) ^ A) :
    Complex.VerticalIntegrable (defectIntegrand X α s) (-d) ∧
    ‖verticalLineIntegral (-d) (defectIntegrand X α s)‖ ≤
      (C_ζ * (Real.log (B₀ + 1)) ^ A * Real.exp (A ^ 2 / 2) * Real.sqrt (2 * Real.pi) /
          (2 * Real.pi * d * α)) *
        (Real.sqrt (Real.log X))⁻¹ * Real.exp (-Real.log X * (d - α ^ 2 * d ^ 2)) := by
  set Y : ℝ := Real.log X
  have hY1 : 1 ≤ Y := le_trans (le_max_left _ _) hY_ge
  have hY_pos : 0 < Y := lt_of_lt_of_le zero_lt_one hY1
  have hX_pos : 0 < X := zero_lt_one.trans hX
  have hαsqY_ge1 : 1 ≤ α ^ 2 * Y := by
    have h1 := le_trans (le_max_right _ _) hY_ge
    have h2 := (div_le_iff₀ (sq_pos_of_pos hα)).mp h1
    linarith
  have hαsqrtY_ge1 : 1 ≤ α * Real.sqrt Y := by
    have hsq : 1 ≤ (α * Real.sqrt Y) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hY_pos.le]
      exact hαsqY_ge1
    nlinarith [mul_pos hα (Real.sqrt_pos.mpr hY_pos)]
  have hlogB1_ge1 : 1 ≤ Real.log (B₀ + 1) := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (B₀ + 1) := Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  set M_pre : ℝ :=
    (C_ζ * (Real.log (B₀ + 1)) ^ A * Real.exp (A ^ 2 / 2) / d) *
      Real.exp (-Y * (d - α ^ 2 * d ^ 2))
  set b : ℝ := α ^ 2 * Y / 2
  have hb_pos : 0 < b := by positivity
  have hcont : Continuous (fun v : ℝ ↦
      defectIntegrand X α s ((-d : ℂ) + (v : ℂ) * Complex.I)) := by
    rw [continuous_iff_continuousAt]
    intro v
    set z : ℂ := (-d : ℂ) + (v : ℂ) * Complex.I
    set w : ℂ := s + z
    have hne1 : w ≠ 1 := (havoid v).1
    have hζne : riemannZeta w ≠ 0 := (havoid v).2
    have hz_ne : z ≠ 0 := by
      intro h0
      have hre := congrArg Complex.re h0
      simp only [z, Complex.add_re, Complex.neg_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero,
        Complex.zero_re] at hre
      linarith
    have hpath : Continuous (fun t : ℝ ↦ (-d : ℂ) + (t : ℂ) * Complex.I) := by fun_prop
    have hw_cont : Continuous (fun t : ℝ ↦ s + ((-d : ℂ) + (t : ℂ) * Complex.I)) := by fun_prop
    have hld_cont : ContinuousAt (logDeriv riemannZeta) w := by
      have han : AnalyticAt ℂ riemannZeta w := analyticOn_riemannZeta w hne1
      change ContinuousAt (fun u ↦ deriv riemannZeta u / riemannZeta u) w
      exact (han.deriv.continuousAt).div han.continuousAt hζne
    have hkern_cont : Continuous (fun t : ℝ ↦
        gaussianPerronKernel X α ((-d : ℂ) + (t : ℂ) * Complex.I)) := by
      simp_rw [gaussianPerronKernel_def]
      refine Continuous.mul ?_ ?_
      · refine Continuous.cpow continuous_const hpath fun t ↦ ?_
        exact Or.inl (by simp [hX_pos])
      · fun_prop
    simp_rw [defectIntegrand_def]
    have hcomp :
        ContinuousAt (fun t : ℝ ↦ logDeriv riemannZeta (s + ((-d : ℂ) + (t : ℂ) * Complex.I))) v :=
      ContinuousAt.comp (f := fun t : ℝ ↦ s + ((-d : ℂ) + (t : ℂ) * Complex.I))
        hld_cont hw_cont.continuousAt
    exact hcomp.mul ((hkern_cont.continuousAt (x := v)).div (hpath.continuousAt (x := v)) hz_ne)
  have hpt : ∀ v : ℝ,
      ‖defectIntegrand X α s ((-d : ℂ) + (v : ℂ) * Complex.I)‖ ≤
        M_pre * Real.exp (-b * v ^ 2) := by
    intro v
    set z : ℂ := (-d : ℂ) + (v : ℂ) * Complex.I
    have hz_norm : d ≤ ‖z‖ := by
      have hre : |z.re| = d := by
        simp only [z, Complex.add_re, Complex.neg_re, Complex.ofReal_re, Complex.mul_re,
          Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero,
          add_zero, abs_neg, abs_of_pos hd]
      exact hre ▸ Complex.abs_re_le_norm z
    have hkern_eq : ‖gaussianPerronKernel X α z‖ =
        Real.exp (-Y * (d - α ^ 2 * d ^ 2)) * Real.exp (-(α ^ 2 * Y) * v ^ 2) := by
      have h1 := norm_gaussianPerronKernel_add_mul_I hX_pos α (-d) v
      have hz_eq : ((-d : ℝ) : ℂ) + (v : ℂ) * Complex.I = z := by simp [z]
      rw [hz_eq] at h1
      rw [h1, Real.rpow_def_of_pos hX_pos, ← Real.exp_add, ← Real.exp_add]
      congr 1
      dsimp only [Y]
      ring
    have hlog_nn : 0 ≤ Real.log (B₀ + |v|) := Real.log_nonneg (by linarith [abs_nonneg v])
    have hlog_le : Real.log (B₀ + |v|) ≤ Real.log (B₀ + 1) * (1 + |v|) := by
      have hprod : B₀ + |v| ≤ (B₀ + 1) * (1 + |v|) := by nlinarith [abs_nonneg v]
      have h1 : Real.log (B₀ + |v|) ≤ Real.log (B₀ + 1) + Real.log (1 + |v|) := by
        calc Real.log (B₀ + |v|) ≤ Real.log ((B₀ + 1) * (1 + |v|)) :=
              Real.log_le_log (by linarith [abs_nonneg v]) hprod
          _ = Real.log (B₀ + 1) + Real.log (1 + |v|) :=
              Real.log_mul (by linarith) (by linarith [abs_nonneg v])
      have h2 : Real.log (1 + |v|) ≤ |v| := by
        linarith [Real.log_le_sub_one_of_pos (by linarith [abs_nonneg v] : 0 < 1 + |v|)]
      nlinarith [abs_nonneg v]
    have hpow_le : (Real.log (B₀ + |v|)) ^ A ≤
        (Real.log (B₀ + 1)) ^ A * Real.exp (A * (α * Real.sqrt Y * |v|)) := by
      have h1v_le : 1 + |v| ≤ Real.exp (α * Real.sqrt Y * |v|) := by
        have hstep : |v| ≤ α * Real.sqrt Y * |v| := by nlinarith [abs_nonneg v]
        linarith [Real.add_one_le_exp (α * Real.sqrt Y * |v|)]
      calc (Real.log (B₀ + |v|)) ^ A
          ≤ (Real.log (B₀ + 1) * (1 + |v|)) ^ A :=
            Real.rpow_le_rpow hlog_nn hlog_le hA.le
        _ = (Real.log (B₀ + 1)) ^ A * (1 + |v|) ^ A :=
            Real.mul_rpow (by linarith) (by linarith [abs_nonneg v])
        _ ≤ (Real.log (B₀ + 1)) ^ A * (Real.exp (α * Real.sqrt Y * |v|)) ^ A :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (by linarith [abs_nonneg v]) h1v_le hA.le) (by positivity)
        _ = (Real.log (B₀ + 1)) ^ A * Real.exp (A * (α * Real.sqrt Y * |v|)) := by
            rw [← Real.exp_mul]; ring_nf
    have hgauss_absorb :
        Real.exp (A * (α * Real.sqrt Y * |v|)) * Real.exp (-(α ^ 2 * Y) * v ^ 2) ≤
          Real.exp (A ^ 2 / 2) * Real.exp (-b * v ^ 2) := by
      rw [← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      set u : ℝ := α * Real.sqrt Y * |v|
      have hu_sq : u ^ 2 = α ^ 2 * Y * v ^ 2 := by
        dsimp only [u]
        rw [mul_pow, mul_pow, Real.sq_sqrt hY_pos.le, sq_abs]
      have hquad : 0 ≤ (u - A) ^ 2 / 2 := by positivity
      dsimp only [b]
      nlinarith
    rw [defectIntegrand_def, norm_mul, norm_div, hkern_eq]
    have hdiv_le :
        Real.exp (-Y * (d - α ^ 2 * d ^ 2)) * Real.exp (-(α ^ 2 * Y) * v ^ 2) / ‖z‖ ≤
          (Real.exp (-Y * (d - α ^ 2 * d ^ 2)) / d) * Real.exp (-(α ^ 2 * Y) * v ^ 2) := by
      have h := div_le_div_of_nonneg_left (by positivity :
        0 ≤ Real.exp (-Y * (d - α ^ 2 * d ^ 2)) * Real.exp (-(α ^ 2 * Y) * v ^ 2)) hd hz_norm
      linarith [show Real.exp (-Y * (d - α ^ 2 * d ^ 2)) * Real.exp (-(α ^ 2 * Y) * v ^ 2) / d =
        (Real.exp (-Y * (d - α ^ 2 * d ^ 2)) / d) * Real.exp (-(α ^ 2 * Y) * v ^ 2) by ring]
    calc ‖logDeriv riemannZeta (s + z)‖ *
          (Real.exp (-Y * (d - α ^ 2 * d ^ 2)) * Real.exp (-(α ^ 2 * Y) * v ^ 2) / ‖z‖)
        ≤ (C_ζ * (Real.log (B₀ + |v|)) ^ A) *
            ((Real.exp (-Y * (d - α ^ 2 * d ^ 2)) / d) * Real.exp (-(α ^ 2 * Y) * v ^ 2)) :=
          mul_le_mul (hbd v) hdiv_le (by positivity)
            (mul_nonneg hCζ.le (Real.rpow_nonneg hlog_nn A))
      _ ≤ (C_ζ * ((Real.log (B₀ + 1)) ^ A * Real.exp (A * (α * Real.sqrt Y * |v|)))) *
            ((Real.exp (-Y * (d - α ^ 2 * d ^ 2)) / d) * Real.exp (-(α ^ 2 * Y) * v ^ 2)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le hCζ.le) (by positivity)
      _ = (C_ζ * (Real.log (B₀ + 1)) ^ A * (Real.exp (-Y * (d - α ^ 2 * d ^ 2)) / d)) *
            (Real.exp (A * (α * Real.sqrt Y * |v|)) * Real.exp (-(α ^ 2 * Y) * v ^ 2)) := by
          ring
      _ ≤ (C_ζ * (Real.log (B₀ + 1)) ^ A * (Real.exp (-Y * (d - α ^ 2 * d ^ 2)) / d)) *
            (Real.exp (A ^ 2 / 2) * Real.exp (-b * v ^ 2)) :=
          mul_le_mul_of_nonneg_left hgauss_absorb (by positivity)
      _ = M_pre * Real.exp (-b * v ^ 2) := by dsimp only [M_pre]; ring
  have hmaj_int : Integrable (fun v : ℝ ↦ M_pre * Real.exp (-b * v ^ 2)) volume :=
    (integrable_exp_neg_mul_sq hb_pos).const_mul M_pre
  have hint : Complex.VerticalIntegrable (defectIntegrand X α s) (-d) := by
    have hvi : Integrable (fun v : ℝ ↦
        defectIntegrand X α s ((-d : ℂ) + (v : ℂ) * Complex.I)) volume :=
      hmaj_int.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall hpt)
    simpa [Complex.VerticalIntegrable, Complex.ofReal_neg] using hvi
  refine ⟨hint, ?_⟩
  rw [verticalLineIntegral_def, norm_mul]
  have hpi_norm : ‖(1 : ℂ) / (2 * (Real.pi : ℂ))‖ = 1 / (2 * Real.pi) := by
    rw [norm_div, norm_one, norm_mul, Complex.norm_two, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le]
  rw [hpi_norm]
  have hint_norm : ‖∫ v : ℝ, defectIntegrand X α s (((-d : ℝ) : ℂ) + (v : ℂ) * Complex.I)‖ ≤
      M_pre * Real.sqrt (Real.pi / b) := by
    calc ‖∫ v : ℝ, defectIntegrand X α s (((-d : ℝ) : ℂ) + (v : ℂ) * Complex.I)‖
        ≤ ∫ v : ℝ, ‖defectIntegrand X α s (((-d : ℝ) : ℂ) + (v : ℂ) * Complex.I)‖ :=
          MeasureTheory.norm_integral_le_integral_norm _
      _ ≤ ∫ v : ℝ, M_pre * Real.exp (-b * v ^ 2) := by
          refine MeasureTheory.integral_mono hint.norm hmaj_int fun v ↦ ?_
          simpa [Complex.ofReal_neg] using hpt v
      _ = M_pre * ∫ v : ℝ, Real.exp (-b * v ^ 2) := MeasureTheory.integral_const_mul _ _
      _ = M_pre * Real.sqrt (Real.pi / b) := by rw [integral_gaussian b]
  have hsqrt_eq : Real.sqrt (Real.pi / b) = Real.sqrt (2 * Real.pi) / (α * Real.sqrt Y) := by
    have hdiv : Real.pi / b = (2 * Real.pi) / (α ^ 2 * Y) := by
      dsimp only [b]
      field_simp [hα.ne', hY_pos.ne']
    rw [hdiv, Real.sqrt_div (by positivity), Real.sqrt_mul (sq_nonneg α),
      Real.sqrt_sq hα.le]
  calc (1 / (2 * Real.pi)) *
        ‖∫ v : ℝ, defectIntegrand X α s (((-d : ℝ) : ℂ) + (v : ℂ) * Complex.I)‖
      ≤ (1 / (2 * Real.pi)) * (M_pre * Real.sqrt (Real.pi / b)) :=
        mul_le_mul_of_nonneg_left hint_norm (by positivity)
    _ = (C_ζ * (Real.log (B₀ + 1)) ^ A * Real.exp (A ^ 2 / 2) * Real.sqrt (2 * Real.pi) /
          (2 * Real.pi * d * α)) *
        (Real.sqrt Y)⁻¹ * Real.exp (-Y * (d - α ^ 2 * d ^ 2)) := by
        rw [hsqrt_eq]
        dsimp only [M_pre]
        field_simp [Real.pi_pos.ne', hd.ne', hα.ne', (Real.sqrt_pos.mpr hY_pos).ne']

/-! ### 5. Conditional full nonlocal remainder localization (`thm:full-remainder-localization`) -/

private lemma nonSelectedZeroSum_exp_bound {ρ₀ : ℂ} (hρ₀_re : ρ₀.re = 1 / 2)
    {K : Set ℂ} (hK : IsCompact K) {α c d M κ : ℝ}
    (hα : 0 < α) (hM : largeHeightThreshold α ≤ M) (hκ : 0 < κ)
    (hdamp : ∃ Y_d > 0, ∀ X : ℝ, Real.exp Y_d ≤ X → ∀ lam ∈ K, ∀ ρ' : ℂ,
      IsNontrivialZero ρ' → ρ' ≠ ρ₀ → |ρ'.im - ρ₀.im| ≤ M →
      -d < (ρ' - (ρ₀ + lam / (Real.log X : ℂ))).re →
      (ρ' - (ρ₀ + lam / (Real.log X : ℂ))).re < c →
      gaussianDamping α ρ' ρ₀ ≤ -κ) :
    ∃ C_z > 0, ∃ c_z > 0, ∃ Y_z > 0, ∀ X : ℝ, Real.exp Y_z ≤ X → ∀ lam ∈ K,
      riemannZeta (ρ₀ + lam / (Real.log X : ℂ)) ≠ 0 →
      ‖nonSelectedZeroSum ρ₀ X α c d (ρ₀ + lam / (Real.log X : ℂ))‖ ≤
        C_z * Real.exp (-c_z * Real.log X) := by
  classical
  obtain ⟨Y_d, hYd_pos, hYd⟩ := hdamp
  let Z : Finset ℂ :=
    ((finite_nontrivialZeros_abs_im_sub_le ρ₀.im M).toFinset.erase ρ₀).filter
      (fun ρ' ↦ gaussianDamping α ρ' ρ₀ ≤ -κ)
  have hρ₀_notZ : ρ₀ ∉ Z := fun h ↦
    (Finset.notMem_erase ρ₀ _) (Finset.mem_filter.mp h).1
  have hZ_damp : ∀ ρ' ∈ Z, gaussianDamping α ρ' ρ₀ ≤ -κ := fun _ h ↦
    (Finset.mem_filter.mp h).2
  obtain ⟨C_win, hCwin_pos, Y_win, hYwin_pos, hwin⟩ :=
    finite_window_damping_of_margin hK α ρ₀ Z hρ₀_notZ zeroMult hκ hZ_damp
  obtain ⟨C_tail, hCtail_pos, Y_tail, hYtail_pos, htail⟩ :=
    tail_nonSelectedZeroSum_bound hρ₀_re hK hα hM
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_trans (one_le_largeHeightThreshold α) hM)
  let c_z : ℝ := min (κ / 2) ((α ^ 2 / 4) * M ^ 2)
  have hcz_pos : 0 < c_z := lt_min (by positivity) (by positivity)
  let Y_z : ℝ := max Y_d (max Y_win Y_tail)
  have hYz_pos : 0 < Y_z := lt_of_lt_of_le hYd_pos (le_max_left _ _)
  refine ⟨C_win + C_tail, by positivity, c_z, hcz_pos, Y_z, hYz_pos, fun X hX lam hlam hsζ ↦ ?_⟩
  have hX_d : Real.exp Y_d ≤ X := le_trans (Real.exp_le_exp.mpr (le_max_left _ _)) hX
  have hX_win : Real.exp Y_win ≤ X :=
    le_trans (Real.exp_le_exp.mpr (le_trans (le_max_left _ _) (le_max_right _ _))) hX
  have hX_tail : Real.exp Y_tail ≤ X :=
    le_trans (Real.exp_le_exp.mpr (le_trans (le_max_right _ _) (le_max_right _ _))) hX
  obtain ⟨hX1, _, hlog_ge⟩ := exp_le_props_loc hYz_pos hX
  have hY_pos : 0 < Real.log X := lt_of_lt_of_le hYz_pos hlog_ge
  let s : ℂ := ρ₀ + lam / (Real.log X : ℂ)
  let S_ns : Set ℂ :=
    {ρ : ℂ | IsNontrivialZero ρ ∧ ρ ≠ ρ₀ ∧ -d < (ρ - s).re ∧ (ρ - s).re < c}
  let S_win : Set ℂ := {ρ : ℂ | ρ ∈ S_ns ∧ |ρ.im - ρ₀.im| ≤ M}
  let S_tail : Set ℂ :=
    {ρ : ℂ | IsNontrivialZero ρ ∧ ρ ≠ ρ₀ ∧ -d < (ρ - s).re ∧ (ρ - s).re < c ∧ M < |ρ.im - ρ₀.im|}
  have hsum_ns : Summable (fun ρ : ℂ ↦ Set.indicator S_ns (fun ρ ↦ ‖zeroTerm X α s ρ‖) ρ) :=
    summable_norm_nonSelectedZeroTerm ρ₀ hX1 hα hsζ c d
  have hsum_win : Summable (fun ρ : ℂ ↦ Set.indicator S_win (fun ρ ↦ ‖zeroTerm X α s ρ‖) ρ) := by
    refine hsum_ns.of_nonneg_of_le (fun ρ ↦ Set.indicator_nonneg (fun _ _ ↦ norm_nonneg _) ρ)
      fun ρ ↦ ?_
    by_cases h : ρ ∈ S_win
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem h.1]
    · rw [Set.indicator_of_notMem h]
      exact Set.indicator_nonneg (fun _ _ ↦ norm_nonneg _) ρ
  have hsum_tail :
      Summable (fun ρ : ℂ ↦ Set.indicator S_tail (fun ρ ↦ ‖zeroTerm X α s ρ‖) ρ) := by
    refine hsum_ns.of_nonneg_of_le (fun ρ ↦ Set.indicator_nonneg (fun _ _ ↦ norm_nonneg _) ρ)
      fun ρ ↦ ?_
    by_cases h : ρ ∈ S_tail
    · have hmem : ρ ∈ S_ns := ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
      rw [Set.indicator_of_mem h, Set.indicator_of_mem hmem]
    · rw [Set.indicator_of_notMem h]
      exact Set.indicator_nonneg (fun _ _ ↦ norm_nonneg _) ρ
  have hsplit : ∀ ρ : ℂ,
      Set.indicator S_ns (fun ρ ↦ ‖zeroTerm X α s ρ‖) ρ =
        Set.indicator S_win (fun ρ ↦ ‖zeroTerm X α s ρ‖) ρ +
        Set.indicator S_tail (fun ρ ↦ ‖zeroTerm X α s ρ‖) ρ := by
    intro ρ
    by_cases hns : ρ ∈ S_ns
    · by_cases hMle : |ρ.im - ρ₀.im| ≤ M
      · have hw : ρ ∈ S_win := ⟨hns, hMle⟩
        have ht : ρ ∉ S_tail := fun h ↦ not_lt.mpr hMle h.2.2.2.2
        rw [Set.indicator_of_mem hns, Set.indicator_of_mem hw, Set.indicator_of_notMem ht, add_zero]
      · have hw : ρ ∉ S_win := fun h ↦ hMle h.2
        have ht : ρ ∈ S_tail := ⟨hns.1, hns.2.1, hns.2.2.1, hns.2.2.2, lt_of_not_ge hMle⟩
        rw [Set.indicator_of_mem hns, Set.indicator_of_notMem hw, Set.indicator_of_mem ht, zero_add]
    · have hw : ρ ∉ S_win := fun h ↦ hns h.1
      have ht : ρ ∉ S_tail := fun h ↦ hns ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
      rw [Set.indicator_of_notMem hns, Set.indicator_of_notMem hw, Set.indicator_of_notMem ht,
        add_zero]
  have hwin_le :
      ∑' ρ : ℂ, Set.indicator S_win (fun ρ ↦ ‖zeroTerm X α s ρ‖) ρ ≤
        C_win * Real.exp (-c_z * Real.log X) := by
    have hsub_Z : ∀ ρ : ℂ, ρ ∈ S_win → ρ ∈ Z := fun ρ ⟨⟨hnt, hne, hlo', hhi'⟩, him⟩ ↦
      Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hne,
        (finite_nontrivialZeros_abs_im_sub_le ρ₀.im M).mem_toFinset.mpr ⟨hnt, him⟩⟩,
        hYd X hX_d lam hlam ρ hnt hne him hlo' hhi'⟩
    have htsum_eq : ∑' ρ : ℂ, Set.indicator S_win (fun ρ ↦ ‖zeroTerm X α s ρ‖) ρ =
        ∑ ρ ∈ Z, Set.indicator S_win (fun ρ ↦ ‖zeroTerm X α s ρ‖) ρ :=
      tsum_eq_sum fun ρ hρ ↦ Set.indicator_of_notMem (fun h ↦ hρ (hsub_Z ρ h)) _
    have hsum_le : ∑ ρ ∈ Z, Set.indicator S_win (fun ρ ↦ ‖zeroTerm X α s ρ‖) ρ ≤
        ∑ ρ ∈ Z, ‖(zeroMult ρ : ℂ) * gaussianPerronKernel X α (ρ - s) / (ρ - s)‖ := by
      refine Finset.sum_le_sum fun ρ _ ↦ ?_
      have heq : ‖zeroTerm X α s ρ‖ =
          ‖(zeroMult ρ : ℂ) * gaussianPerronKernel X α (ρ - s) / (ρ - s)‖ := by
        rw [zeroTerm_def, mul_div_assoc]
      rw [← heq]
      by_cases h : ρ ∈ S_win
      · rw [Set.indicator_of_mem h]
      · rw [Set.indicator_of_notMem h]
        exact norm_nonneg _
    have hexp_le : Real.exp (-κ * Real.log X / 2) ≤ Real.exp (-c_z * Real.log X) := by
      apply Real.exp_le_exp.mpr
      rw [show -κ * Real.log X / 2 = -((κ / 2) * Real.log X) by ring, neg_mul]
      exact neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left _ _) hY_pos.le)
    calc ∑' ρ : ℂ, Set.indicator S_win (fun ρ ↦ ‖zeroTerm X α s ρ‖) ρ
        = ∑ ρ ∈ Z, Set.indicator S_win (fun ρ ↦ ‖zeroTerm X α s ρ‖) ρ := htsum_eq
      _ ≤ ∑ ρ ∈ Z, ‖(zeroMult ρ : ℂ) * gaussianPerronKernel X α (ρ - s) / (ρ - s)‖ := hsum_le
      _ ≤ C_win * Real.exp (-κ * Real.log X / 2) := hwin X hX_win lam hlam
      _ ≤ C_win * Real.exp (-c_z * Real.log X) := mul_le_mul_of_nonneg_left hexp_le hCwin_pos.le
  have htail_le :
      ∑' ρ : ℂ, Set.indicator S_tail (fun ρ ↦ ‖zeroTerm X α s ρ‖) ρ ≤
        C_tail * Real.exp (-c_z * Real.log X) := by
    have hexp_le : Real.exp (-(α ^ 2 / 4) * M ^ 2 * Real.log X) ≤ Real.exp (-c_z * Real.log X) := by
      apply Real.exp_le_exp.mpr
      rw [show -(α ^ 2 / 4) * M ^ 2 * Real.log X = -((α ^ 2 / 4 * M ^ 2) * Real.log X) by ring,
        neg_mul]
      exact neg_le_neg (mul_le_mul_of_nonneg_right (min_le_right _ _) hY_pos.le)
    exact (htail X hX_tail lam hlam c d).2.trans (mul_le_mul_of_nonneg_left hexp_le hCtail_pos.le)
  have hnorm_tsum : ‖nonSelectedZeroSum ρ₀ X α c d s‖ ≤
      ∑' ρ : ℂ, Set.indicator S_ns (fun ρ ↦ ‖zeroTerm X α s ρ‖) ρ := by
    rw [nonSelectedZeroSum_def]
    have hpt_eq : (fun ρ : ℂ ↦ ‖Set.indicator S_ns (zeroTerm X α s) ρ‖) =
        (fun ρ : ℂ ↦ Set.indicator S_ns (fun ρ ↦ ‖zeroTerm X α s ρ‖) ρ) := by
      ext ρ
      by_cases h : ρ ∈ S_ns
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem h]
      · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, norm_zero]
    have h := norm_tsum_le_tsum_norm (f := fun ρ ↦ Set.indicator S_ns (zeroTerm X α s) ρ)
      (by rwa [hpt_eq])
    rwa [hpt_eq] at h
  calc ‖nonSelectedZeroSum ρ₀ X α c d s‖
      ≤ ∑' ρ : ℂ, Set.indicator S_ns (fun ρ ↦ ‖zeroTerm X α s ρ‖) ρ := hnorm_tsum
    _ = (∑' ρ : ℂ, Set.indicator S_win (fun ρ ↦ ‖zeroTerm X α s ρ‖) ρ) +
          (∑' ρ : ℂ, Set.indicator S_tail (fun ρ ↦ ‖zeroTerm X α s ρ‖) ρ) := by
        rw [show (fun ρ ↦ Set.indicator S_ns (fun ρ ↦ ‖zeroTerm X α s ρ‖) ρ) =
          (fun ρ ↦ Set.indicator S_win (fun ρ ↦ ‖zeroTerm X α s ρ‖) ρ +
            Set.indicator S_tail (fun ρ ↦ ‖zeroTerm X α s ρ‖) ρ) from funext hsplit,
          hsum_win.tsum_add hsum_tail]
    _ ≤ C_win * Real.exp (-c_z * Real.log X) + C_tail * Real.exp (-c_z * Real.log X) :=
        add_le_add hwin_le htail_le
    _ = (C_win + C_tail) * Real.exp (-c_z * Real.log X) := by ring

/-- **Conditional full nonlocal remainder localization**: for a simple critical-line zero
$\rho_0 = \frac{1}{2} + i\gamma_0$ ($\gamma_0 > 0$) and compact
$K \subset \mathbb{C} \setminus \{0\}$, under:
(i) finite-window Gaussian damping of crossed non-selected zeros with $|\gamma' - \gamma_0| \le M$
($M \ge M_0(\alpha)$),
(ii) uniform exponential damping of the pole at $1$,
(iii) explicit-formula contour parameters $c > \frac{1}{2}$, $0 < d < 1/\alpha^2$, and
$d < 2 + \mathrm{Re}(\rho_0 + \lambda / \log X)$ uniformly on $K$, and
(iv) shifted-contour avoidance and polylogarithmic growth of $\zeta'/\zeta$ along
$w = s - d + iv$,
the full nonlocal remainder decays exponentially in $Y = \log X$, uniformly for $\lambda \in K$:
$$|\mathcal{E}_{\rho_0,X,\alpha}(\rho_0 + \lambda / \log X)| \le C e^{-c_K \log X}.$$ -/
theorem full_remainder_localization {ρ₀ : ℂ} (hρ₀_simple : IsSimpleNontrivialZero ρ₀)
    (hρ₀_re : ρ₀.re = 1 / 2) (hγ₀ : 0 < ρ₀.im)
    {K : Set ℂ} (hK : IsCompact K) (hK0 : (0 : ℂ) ∉ K)
    {α c d M κ η_pole A : ℝ}
    (hα : 0 < α) (hc : 1 / 2 < c) (hd_pos : 0 < d) (hd_lt_inv : d < 1 / α ^ 2)
    (hM : largeHeightThreshold α ≤ M) (hκ : 0 < κ)
    (hdamp : ∃ Y_d > 0, ∀ X : ℝ, Real.exp Y_d ≤ X → ∀ lam ∈ K, ∀ ρ' : ℂ,
      IsNontrivialZero ρ' → ρ' ≠ ρ₀ → |ρ'.im - ρ₀.im| ≤ M →
      -d < (ρ' - (ρ₀ + lam / (Real.log X : ℂ))).re →
      (ρ' - (ρ₀ + lam / (Real.log X : ℂ))).re < c →
      gaussianDamping α ρ' ρ₀ ≤ -κ)
    (hη_pole : 0 < η_pole)
    (hpole : ∃ Y_p > 0, ∀ X : ℝ, Real.exp Y_p ≤ X → ∀ lam ∈ K,
      gaussianDamping α 1 (ρ₀ + lam / (Real.log X : ℂ)) ≤ -η_pole)
    (hd_triv : ∃ Y_t > 0, ∀ X : ℝ, Real.exp Y_t ≤ X → ∀ lam ∈ K,
      d < 2 + (ρ₀ + lam / (Real.log X : ℂ)).re)
    (hA : 0 < A)
    (hcontour : ∃ C_ζ > 0, ∃ Y_c > 0, ∀ X : ℝ, Real.exp Y_c ≤ X → ∀ lam ∈ K, ∀ v : ℝ,
      let w : ℂ := (ρ₀ + lam / (Real.log X : ℂ)) + ((-d : ℂ) + (v : ℂ) * Complex.I)
      w ≠ 1 ∧ riemannZeta w ≠ 0 ∧
        ‖logDeriv riemannZeta w‖ ≤ C_ζ * (Real.log (2 + |v| + ρ₀.im)) ^ A) :
    ∃ C > 0, ∃ c_K > 0, ∃ Y₀ > 0, ∀ X : ℝ, Real.exp Y₀ ≤ X → ∀ lam ∈ K,
      |nonlocalRemainder ρ₀ X α (ρ₀ + lam / (Real.log X : ℂ))| ≤
        C * Real.exp (-c_K * Real.log X) := by
  have hρ₀ : IsNontrivialZero ρ₀ := (isSimpleNontrivialZero_iff ρ₀).mp hρ₀_simple |>.1
  obtain ⟨R, hRpos, hR⟩ := exists_pos_norm_le_compact hK
  obtain ⟨Y_nz, hYnz_pos, hnz⟩ := exists_ne_one_and_riemannZeta_ne_zero_near_zero hρ₀ hK hK0
  obtain ⟨Y_t, hYt_pos, hYt⟩ := hd_triv
  obtain ⟨C_ζ, hCζ_pos, Y_c, hYc_pos, hYc⟩ := hcontour
  obtain ⟨C_z, hCz_pos, c_z, hcz_pos, Y_z, hYz_pos, hzero_bd⟩ :=
    nonSelectedZeroSum_exp_bound hρ₀_re hK hα hM hκ hdamp
  obtain ⟨C_pole, hCpole_pos, Y_pole, hYpole_pos, hpole_bd⟩ :=
    pole_term_bound hρ₀_re hK α η_pole hpole
  have hd_damp_pos : 0 < d - α ^ 2 * d ^ 2 := by
    have hmul := (lt_div_iff₀ (sq_pos_of_pos hα)).mp hd_lt_inv
    nlinarith
  let c_R : ℝ := d - α ^ 2 * d ^ 2
  let c_K : ℝ := min c_z (min η_pole c_R)
  have hcK_pos : 0 < c_K := lt_min hcz_pos (lt_min hη_pole hd_damp_pos)
  let C_R : ℝ :=
    C_ζ * (Real.log ((2 + ρ₀.im) + 1)) ^ A * Real.exp (A ^ 2 / 2) * Real.sqrt (2 * Real.pi) /
      (2 * Real.pi * d * α)
  have hCR_pos : 0 < C_R := by
    have hlog_pos : 0 < Real.log ((2 + ρ₀.im) + 1) := Real.log_pos (by linarith)
    positivity
  let Y_geom : ℝ :=
    max (max 1 (1 / α ^ 2)) (max (2 * R / d) (max (2 * R / c) (2 * R / (c - 1 / 2))))
  let Y₀ : ℝ := max (max (max Y_nz Y_z) (max Y_t Y_c)) (max Y_pole Y_geom)
  have hY₀_pos : 0 < Y₀ := lt_of_lt_of_le hYnz_pos
    (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _))
  refine ⟨R * (C_z + C_pole + C_R), by positivity, c_K, hcK_pos, Y₀, hY₀_pos,
    fun X hX lam hlam ↦ ?_⟩
  have hle_exp : ∀ Y' : ℝ, Y' ≤ Y₀ → Real.exp Y' ≤ X := fun Y' hY' ↦
    le_trans (Real.exp_le_exp.mpr hY') hX
  have hX_nz : Real.exp Y_nz ≤ X :=
    hle_exp _ (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _))
  have hX_z : Real.exp Y_z ≤ X :=
    hle_exp _ (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _))
  have hX_t : Real.exp Y_t ≤ X :=
    hle_exp _ (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _))
  have hX_c : Real.exp Y_c ≤ X :=
    hle_exp _ (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _))
  have hX_pole : Real.exp Y_pole ≤ X :=
    hle_exp _ (le_trans (le_max_left _ _) (le_max_right _ _))
  have hYgeom_le : Y_geom ≤ Y₀ := le_trans (le_max_right _ _) (le_max_right _ _)
  obtain ⟨hX1, _, hlog_ge⟩ := exp_le_props_loc hY₀_pos hX
  have hYgeom : Y_geom ≤ Real.log X := le_trans hYgeom_le hlog_ge
  have hY_ge_inv : max 1 (1 / α ^ 2) ≤ Real.log X := le_trans (le_max_left _ _) hYgeom
  have hY1 : 1 ≤ Real.log X := le_trans (le_max_left _ _) hY_ge_inv
  have hY_pos : 0 < Real.log X := lt_of_lt_of_le zero_lt_one hY1
  let s : ℂ := ρ₀ + lam / (Real.log X : ℂ)
  have hs_re : s.re = 1 / 2 + lam.re / Real.log X := by
    simp only [s, Complex.add_re, Complex.div_ofReal_re, hρ₀_re]
  have hlam_re_abs : |lam.re| ≤ R := le_trans (Complex.abs_re_le_norm lam) (hR lam hlam)
  have hs_shift_le : |s.re - 1 / 2| ≤ R := by
    rw [hs_re, show 1 / 2 + lam.re / Real.log X - 1 / 2 = lam.re / Real.log X by ring,
      abs_div, abs_of_pos hY_pos]
    exact (div_le_self (abs_nonneg _) hY1).trans hlam_re_abs
  have hlam_div_lt_d : |lam.re / Real.log X| < d := by
    rw [abs_div, abs_of_pos hY_pos, div_lt_iff₀ hY_pos]
    have h1 : 2 * R / d ≤ Real.log X :=
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hYgeom
    have h2 : 2 * R ≤ Real.log X * d := (div_le_iff₀ hd_pos).mp h1
    linarith
  have hlam_div_lt_c : |lam.re / Real.log X| < c := by
    rw [abs_div, abs_of_pos hY_pos, div_lt_iff₀ hY_pos]
    have h1 : 2 * R / c ≤ Real.log X :=
      le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hYgeom
    have h2 : 2 * R ≤ Real.log X * c := (div_le_iff₀ (by linarith)).mp h1
    linarith
  have hlam_div_lt_ch : |lam.re / Real.log X| < c - 1 / 2 := by
    rw [abs_div, abs_of_pos hY_pos, div_lt_iff₀ hY_pos]
    have h1 : 2 * R / (c - 1 / 2) ≤ Real.log X :=
      le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hYgeom
    have h2 : 2 * R ≤ Real.log X * (c - 1 / 2) := (div_le_iff₀ (by linarith)).mp h1
    linarith
  have hlo : -d < (ρ₀ - s).re := by
    have h : (ρ₀ - s).re = -(lam.re / Real.log X) := by simp [hs_re, hρ₀_re]
    rw [h]
    linarith [(abs_lt.mp hlam_div_lt_d).2]
  have hhi : (ρ₀ - s).re < c := by
    have h : (ρ₀ - s).re = -(lam.re / Real.log X) := by simp [hs_re, hρ₀_re]
    rw [h]
    linarith [(abs_lt.mp hlam_div_lt_c).1]
  have hc_max : max 0 (1 - s.re) < c := by
    rw [max_lt_iff]
    refine ⟨by linarith, ?_⟩
    rw [hs_re]
    linarith [(abs_lt.mp hlam_div_lt_ch).1]
  obtain ⟨hs1, hsζ⟩ := hnz X hX_nz lam hlam
  have hcont_v : ∀ v : ℝ,
      s + ((-d : ℂ) + (v : ℂ) * Complex.I) ≠ 1 ∧
      riemannZeta (s + ((-d : ℂ) + (v : ℂ) * Complex.I)) ≠ 0 :=
    fun v ↦ ⟨(hYc X hX_c lam hlam v).1, (hYc X hX_c lam hlam v).2.1⟩
  have hcont_bd : ∀ v : ℝ,
      ‖logDeriv riemannZeta (s + ((-d : ℂ) + (v : ℂ) * Complex.I))‖ ≤
        C_ζ * (Real.log ((2 + ρ₀.im) + |v|)) ^ A := fun v ↦ by
    have h := (hYc X hX_c lam hlam v).2.2
    simpa only [show 2 + |v| + ρ₀.im = (2 + ρ₀.im) + |v| by ring] using h
  obtain ⟨hint, hR_bd⟩ := shifted_contour_verticalIntegrable_and_bound
    hX1 hα hd_pos hY_ge_inv hCζ_pos hA (by linarith) hcont_v hcont_bd
  have hns_exp : ‖nonSelectedZeroSum ρ₀ X α c d s‖ ≤ C_z * Real.exp (-c_K * Real.log X) := by
    have hexp_le : Real.exp (-c_z * Real.log X) ≤ Real.exp (-c_K * Real.log X) := by
      apply Real.exp_le_exp.mpr
      rw [neg_mul, neg_mul]
      exact neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left _ _) hY_pos.le)
    exact (hzero_bd X hX_z lam hlam hsζ).trans (mul_le_mul_of_nonneg_left hexp_le hCz_pos.le)
  have hpole_exp : ‖poleContribution X α c d s‖ ≤ C_pole * Real.exp (-c_K * Real.log X) := by
    have hexp_le : Real.exp (-η_pole * Real.log X) ≤ Real.exp (-c_K * Real.log X) := by
      apply Real.exp_le_exp.mpr
      rw [neg_mul, neg_mul]
      exact neg_le_neg
        (mul_le_mul_of_nonneg_right (le_trans (min_le_right _ _) (min_le_left _ _)) hY_pos.le)
    exact (hpole_bd X hX_pole lam hlam c d).trans (mul_le_mul_of_nonneg_left hexp_le hCpole_pos.le)
  have hR_exp : ‖verticalLineIntegral (-d) (defectIntegrand X α s)‖ ≤
      C_R * Real.exp (-c_K * Real.log X) := by
    have hsqrt_inv : (Real.sqrt (Real.log X))⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hY1)
    have hexp_le : Real.exp (-Real.log X * c_R) ≤ Real.exp (-c_K * Real.log X) := by
      apply Real.exp_le_exp.mpr
      rw [show -Real.log X * c_R = -(c_R * Real.log X) by ring, neg_mul]
      exact neg_le_neg
        (mul_le_mul_of_nonneg_right (le_trans (min_le_right _ _) (min_le_right _ _)) hY_pos.le)
    calc ‖verticalLineIntegral (-d) (defectIntegrand X α s)‖
        ≤ C_R * (Real.sqrt (Real.log X))⁻¹ * Real.exp (-Real.log X * c_R) := hR_bd
      _ ≤ C_R * 1 * Real.exp (-c_K * Real.log X) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hsqrt_inv hCR_pos.le) hexp_le
            (Real.exp_nonneg _) (by positivity)
      _ = C_R * Real.exp (-c_K * Real.log X) := by ring
  have htriv : trivialZeroContribution X α c d s = 0 :=
    trivialZeroContribution_eq_zero_of_lt (hYt X hX_t lam hlam)
  rw [explicit_nonlocal_remainder_of_verticalIntegrable hX1 hα hs1 hsζ hc_max hd_pos hcont_v hint
    hρ₀_simple hlo hhi, htriv, Complex.zero_re, mul_zero, add_zero]
  have hfactor :
      (s.re - 1 / 2) * (nonSelectedZeroSum ρ₀ X α c d s).re +
          (s.re - 1 / 2) * (poleContribution X α c d s).re +
          (s.re - 1 / 2) * (verticalLineIntegral (-d) (defectIntegrand X α s)).re =
        (s.re - 1 / 2) *
          ((nonSelectedZeroSum ρ₀ X α c d s).re + (poleContribution X α c d s).re +
            (verticalLineIntegral (-d) (defectIntegrand X α s)).re) := by
    ring
  rw [hfactor, abs_mul]
  have hsum_re :
      |(nonSelectedZeroSum ρ₀ X α c d s).re + (poleContribution X α c d s).re +
          (verticalLineIntegral (-d) (defectIntegrand X α s)).re| ≤
        (C_z + C_pole + C_R) * Real.exp (-c_K * Real.log X) := by
    have h1 := (Complex.abs_re_le_norm (nonSelectedZeroSum ρ₀ X α c d s)).trans hns_exp
    have h2 := (Complex.abs_re_le_norm (poleContribution X α c d s)).trans hpole_exp
    have h3 :=
      (Complex.abs_re_le_norm (verticalLineIntegral (-d) (defectIntegrand X α s))).trans hR_exp
    have htri1 := abs_add_le
      ((nonSelectedZeroSum ρ₀ X α c d s).re + (poleContribution X α c d s).re)
      (verticalLineIntegral (-d) (defectIntegrand X α s)).re
    have htri2 := abs_add_le (nonSelectedZeroSum ρ₀ X α c d s).re (poleContribution X α c d s).re
    linarith
  calc |s.re - 1 / 2| *
        |(nonSelectedZeroSum ρ₀ X α c d s).re + (poleContribution X α c d s).re +
          (verticalLineIntegral (-d) (defectIntegrand X α s)).re|
      ≤ R * ((C_z + C_pole + C_R) * Real.exp (-c_K * Real.log X)) :=
        mul_le_mul hs_shift_le hsum_re (abs_nonneg _) hRpos.le
    _ = R * (C_z + C_pole + C_R) * Real.exp (-c_K * Real.log X) := by ring

/-- **Conditional full local profile**: combining `full_remainder_localization` with
`singleZeroLocal_critical_asymp` gives
$$\left|\Delta_{X,\alpha}\!\left(\rho_0 + \frac{\lambda}{\log X}\right)
  - \left(-a\,\mathrm{Re}\!\left(\frac{e^{-\lambda}}{\lambda}\right)\right)\right|
  \le C \left(\frac{1}{\log X} + e^{-c_K \log X}\right)$$
uniformly for $\lambda \in K$. -/
theorem conditional_full_local_profile {ρ₀ : ℂ} (hρ₀_simple : IsSimpleNontrivialZero ρ₀)
    (hρ₀_re : ρ₀.re = 1 / 2) (hγ₀ : 0 < ρ₀.im)
    {K : Set ℂ} (hK : IsCompact K) (hK0 : (0 : ℂ) ∉ K)
    {α c d M κ η_pole A : ℝ}
    (hα : 0 < α) (hc : 1 / 2 < c) (hd_pos : 0 < d) (hd_lt_inv : d < 1 / α ^ 2)
    (hM : largeHeightThreshold α ≤ M) (hκ : 0 < κ)
    (hdamp : ∃ Y_d > 0, ∀ X : ℝ, Real.exp Y_d ≤ X → ∀ lam ∈ K, ∀ ρ' : ℂ,
      IsNontrivialZero ρ' → ρ' ≠ ρ₀ → |ρ'.im - ρ₀.im| ≤ M →
      -d < (ρ' - (ρ₀ + lam / (Real.log X : ℂ))).re →
      (ρ' - (ρ₀ + lam / (Real.log X : ℂ))).re < c →
      gaussianDamping α ρ' ρ₀ ≤ -κ)
    (hη_pole : 0 < η_pole)
    (hpole : ∃ Y_p > 0, ∀ X : ℝ, Real.exp Y_p ≤ X → ∀ lam ∈ K,
      gaussianDamping α 1 (ρ₀ + lam / (Real.log X : ℂ)) ≤ -η_pole)
    (hd_triv : ∃ Y_t > 0, ∀ X : ℝ, Real.exp Y_t ≤ X → ∀ lam ∈ K,
      d < 2 + (ρ₀ + lam / (Real.log X : ℂ)).re)
    (hA : 0 < A)
    (hcontour : ∃ C_ζ > 0, ∃ Y_c > 0, ∀ X : ℝ, Real.exp Y_c ≤ X → ∀ lam ∈ K, ∀ v : ℝ,
      let w : ℂ := (ρ₀ + lam / (Real.log X : ℂ)) + ((-d : ℂ) + (v : ℂ) * Complex.I)
      w ≠ 1 ∧ riemannZeta w ≠ 0 ∧
        ‖logDeriv riemannZeta w‖ ≤ C_ζ * (Real.log (2 + |v| + ρ₀.im)) ^ A) :
    ∃ C > 0, ∃ c_K > 0, ∃ Y₀ > 0, ∀ X : ℝ, Real.exp Y₀ ≤ X → ∀ lam ∈ K,
      |primeForceDefect X α (ρ₀ + lam / (Real.log X : ℂ)) - criticalLineProfile lam| ≤
        C * (1 / Real.log X + Real.exp (-c_K * Real.log X)) := by
  obtain ⟨C₁, hC₁, Y₁, hY₁, hloc⟩ := singleZeroLocal_critical_asymp hK hK0 α hρ₀_re
  obtain ⟨C₂, hC₂, c_K, hcK, Y₂, hY₂, hrem⟩ := full_remainder_localization hρ₀_simple hρ₀_re hγ₀
    hK hK0 hα hc hd_pos hd_lt_inv hM hκ hdamp hη_pole hpole hd_triv hA hcontour
  refine ⟨max C₁ C₂, lt_of_lt_of_le hC₁ (le_max_left _ _), c_K, hcK, max Y₁ Y₂,
    lt_of_lt_of_le hY₁ (le_max_left _ _), fun X hX lam hlam ↦ ?_⟩
  have hX₁ : Real.exp Y₁ ≤ X := le_trans (Real.exp_le_exp.mpr (le_max_left _ _)) hX
  have hX₂ : Real.exp Y₂ ≤ X := le_trans (Real.exp_le_exp.mpr (le_max_right _ _)) hX
  obtain ⟨_, _, hlog_ge⟩ := exp_le_props_loc (lt_of_lt_of_le hY₁ (le_max_left _ _)) hX
  have hY_pos : 0 < Real.log X := lt_of_lt_of_le (lt_of_lt_of_le hY₁ (le_max_left _ _)) hlog_ge
  rw [primeForceDefect_eq_local_add_remainder ρ₀,
    show singleZeroLocal ρ₀ X α (ρ₀ + lam / (Real.log X : ℂ)) +
        nonlocalRemainder ρ₀ X α (ρ₀ + lam / (Real.log X : ℂ)) - criticalLineProfile lam =
      (singleZeroLocal ρ₀ X α (ρ₀ + lam / (Real.log X : ℂ)) - criticalLineProfile lam) +
        nonlocalRemainder ρ₀ X α (ρ₀ + lam / (Real.log X : ℂ)) by ring]
  have h1 := hloc X hX₁ lam hlam
  have h2 := hrem X hX₂ lam hlam
  calc |(singleZeroLocal ρ₀ X α (ρ₀ + lam / (Real.log X : ℂ)) - criticalLineProfile lam) +
          nonlocalRemainder ρ₀ X α (ρ₀ + lam / (Real.log X : ℂ))|
      ≤ |singleZeroLocal ρ₀ X α (ρ₀ + lam / (Real.log X : ℂ)) - criticalLineProfile lam| +
          |nonlocalRemainder ρ₀ X α (ρ₀ + lam / (Real.log X : ℂ))| := abs_add_le _ _
    _ ≤ C₁ / Real.log X + C₂ * Real.exp (-c_K * Real.log X) := add_le_add h1 h2
    _ ≤ max C₁ C₂ * (1 / Real.log X) + max C₁ C₂ * Real.exp (-c_K * Real.log X) := by
        refine add_le_add ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_nonneg _))
        rw [show C₁ / Real.log X = C₁ * (1 / Real.log X) by ring]
        exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    _ = max C₁ C₂ * (1 / Real.log X + Real.exp (-c_K * Real.log X)) := by ring

/-! ### 6. Conditional full local profile corollary (`cor:conditional-full-profile`) -/

/-- **Conditional full local profile corollary**: under the hypotheses of
`full_remainder_localization`, the exponential error is absorbed into $O_K(1 / \log X)$, giving
$$\left|\Delta_{X,\alpha}\!\left(\rho_0 + \frac{\lambda}{\log X}\right)
  - \left(-a\,\mathrm{Re}\!\left(\frac{e^{-\lambda}}{\lambda}\right)\right)\right|
  \le \frac{C}{\log X}$$
uniformly for $\lambda \in K$. -/
theorem cor_conditional_full_profile {ρ₀ : ℂ} (hρ₀_simple : IsSimpleNontrivialZero ρ₀)
    (hρ₀_re : ρ₀.re = 1 / 2) (hγ₀ : 0 < ρ₀.im)
    {K : Set ℂ} (hK : IsCompact K) (hK0 : (0 : ℂ) ∉ K)
    {α c d M κ η_pole A : ℝ}
    (hα : 0 < α) (hc : 1 / 2 < c) (hd_pos : 0 < d) (hd_lt_inv : d < 1 / α ^ 2)
    (hM : largeHeightThreshold α ≤ M) (hκ : 0 < κ)
    (hdamp : ∃ Y_d > 0, ∀ X : ℝ, Real.exp Y_d ≤ X → ∀ lam ∈ K, ∀ ρ' : ℂ,
      IsNontrivialZero ρ' → ρ' ≠ ρ₀ → |ρ'.im - ρ₀.im| ≤ M →
      -d < (ρ' - (ρ₀ + lam / (Real.log X : ℂ))).re →
      (ρ' - (ρ₀ + lam / (Real.log X : ℂ))).re < c →
      gaussianDamping α ρ' ρ₀ ≤ -κ)
    (hη_pole : 0 < η_pole)
    (hpole : ∃ Y_p > 0, ∀ X : ℝ, Real.exp Y_p ≤ X → ∀ lam ∈ K,
      gaussianDamping α 1 (ρ₀ + lam / (Real.log X : ℂ)) ≤ -η_pole)
    (hd_triv : ∃ Y_t > 0, ∀ X : ℝ, Real.exp Y_t ≤ X → ∀ lam ∈ K,
      d < 2 + (ρ₀ + lam / (Real.log X : ℂ)).re)
    (hA : 0 < A)
    (hcontour : ∃ C_ζ > 0, ∃ Y_c > 0, ∀ X : ℝ, Real.exp Y_c ≤ X → ∀ lam ∈ K, ∀ v : ℝ,
      let w : ℂ := (ρ₀ + lam / (Real.log X : ℂ)) + ((-d : ℂ) + (v : ℂ) * Complex.I)
      w ≠ 1 ∧ riemannZeta w ≠ 0 ∧
        ‖logDeriv riemannZeta w‖ ≤ C_ζ * (Real.log (2 + |v| + ρ₀.im)) ^ A) :
    ∃ C > 0, ∃ Y₀ > 0, ∀ X : ℝ, Real.exp Y₀ ≤ X → ∀ lam ∈ K,
      |primeForceDefect X α (ρ₀ + lam / (Real.log X : ℂ)) - criticalLineProfile lam| ≤
        C / Real.log X := by
  obtain ⟨C, hC, c_K, hcK, Y₀, hY₀, hbd⟩ := conditional_full_local_profile hρ₀_simple hρ₀_re hγ₀
    hK hK0 hα hc hd_pos hd_lt_inv hM hκ hdamp hη_pole hpole hd_triv hA hcontour
  refine ⟨C * (1 + 1 / c_K), by positivity, Y₀, hY₀, fun X hX lam hlam ↦ ?_⟩
  obtain ⟨_, _, hlog_ge⟩ := exp_le_props_loc hY₀ hX
  have hY_pos : 0 < Real.log X := lt_of_lt_of_le hY₀ hlog_ge
  have hexp_le : Real.exp (-c_K * Real.log X) ≤ 1 / (c_K * Real.log X) := by
    rw [show -c_K * Real.log X = -(c_K * Real.log X) by ring, Real.exp_neg, one_div]
    exact inv_anti₀ (mul_pos hcK hY_pos)
      (by linarith [Real.add_one_le_exp (c_K * Real.log X)])
  calc |primeForceDefect X α (ρ₀ + lam / (Real.log X : ℂ)) - criticalLineProfile lam|
      ≤ C * (1 / Real.log X + Real.exp (-c_K * Real.log X)) := hbd X hX lam hlam
    _ ≤ C * (1 / Real.log X + 1 / (c_K * Real.log X)) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl hexp_le) hC.le
    _ = C * (1 + 1 / c_K) / Real.log X := by field_simp [hcK.ne', hY_pos.ne']

/-- Uniform convergence of the full prime-force defect $\Delta_{X,\alpha}(\rho_0 + \lambda /
\log X)$ to `criticalLineProfile` on compact subsets $K \subset \mathbb{C} \setminus \{0\}$ under
the hypotheses of `full_remainder_localization`. -/
theorem tendstoUniformlyOn_primeForceDefect_conditional {ρ₀ : ℂ}
    (hρ₀_simple : IsSimpleNontrivialZero ρ₀) (hρ₀_re : ρ₀.re = 1 / 2) (hγ₀ : 0 < ρ₀.im)
    {K : Set ℂ} (hK : IsCompact K) (hK0 : (0 : ℂ) ∉ K)
    {α c d M κ η_pole A : ℝ}
    (hα : 0 < α) (hc : 1 / 2 < c) (hd_pos : 0 < d) (hd_lt_inv : d < 1 / α ^ 2)
    (hM : largeHeightThreshold α ≤ M) (hκ : 0 < κ)
    (hdamp : ∃ Y_d > 0, ∀ X : ℝ, Real.exp Y_d ≤ X → ∀ lam ∈ K, ∀ ρ' : ℂ,
      IsNontrivialZero ρ' → ρ' ≠ ρ₀ → |ρ'.im - ρ₀.im| ≤ M →
      -d < (ρ' - (ρ₀ + lam / (Real.log X : ℂ))).re →
      (ρ' - (ρ₀ + lam / (Real.log X : ℂ))).re < c →
      gaussianDamping α ρ' ρ₀ ≤ -κ)
    (hη_pole : 0 < η_pole)
    (hpole : ∃ Y_p > 0, ∀ X : ℝ, Real.exp Y_p ≤ X → ∀ lam ∈ K,
      gaussianDamping α 1 (ρ₀ + lam / (Real.log X : ℂ)) ≤ -η_pole)
    (hd_triv : ∃ Y_t > 0, ∀ X : ℝ, Real.exp Y_t ≤ X → ∀ lam ∈ K,
      d < 2 + (ρ₀ + lam / (Real.log X : ℂ)).re)
    (hA : 0 < A)
    (hcontour : ∃ C_ζ > 0, ∃ Y_c > 0, ∀ X : ℝ, Real.exp Y_c ≤ X → ∀ lam ∈ K, ∀ v : ℝ,
      let w : ℂ := (ρ₀ + lam / (Real.log X : ℂ)) + ((-d : ℂ) + (v : ℂ) * Complex.I)
      w ≠ 1 ∧ riemannZeta w ≠ 0 ∧
        ‖logDeriv riemannZeta w‖ ≤ C_ζ * (Real.log (2 + |v| + ρ₀.im)) ^ A) :
    TendstoUniformlyOn
      (fun X lam ↦ primeForceDefect X α (ρ₀ + lam / (Real.log X : ℂ)))
      criticalLineProfile atTop K := by
  obtain ⟨C, hC, Y₀, hY₀, hbd⟩ := cor_conditional_full_profile hρ₀_simple hρ₀_re hγ₀
    hK hK0 hα hc hd_pos hd_lt_inv hM hκ hdamp hη_pole hpole hd_triv hA hcontour
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  rw [eventually_atTop]
  have hM_pos : 0 < max Y₀ (C / ε + 1) := lt_of_lt_of_le hY₀ (le_max_left _ _)
  refine ⟨Real.exp (max Y₀ (C / ε + 1)), fun X hX lam hlam ↦ ?_⟩
  have hY₀_le : Real.exp Y₀ ≤ X := le_trans (Real.exp_le_exp.mpr (le_max_left _ _)) hX
  obtain ⟨_, _, hlog_ge⟩ := exp_le_props_loc hM_pos hX
  have hlog_pos : 0 < Real.log X := lt_of_lt_of_le hM_pos hlog_ge
  have hC_div_lt : C / ε < Real.log X :=
    lt_of_lt_of_le (lt_add_one (C / ε)) (le_trans (le_max_right _ _) hlog_ge)
  have hdiv_lt : C / Real.log X < ε := by
    rw [div_lt_iff₀ hlog_pos]
    linarith [(div_lt_iff₀ hε).mp hC_div_lt]
  rw [Real.dist_eq, abs_sub_comm]
  exact lt_of_le_of_lt (hbd X hY₀_le lam hlam) hdiv_lt

end Papers.arxiv_2607_04316
