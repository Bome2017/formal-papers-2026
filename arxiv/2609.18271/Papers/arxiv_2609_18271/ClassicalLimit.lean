module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Henrik Bachmann, "A $q$-recurrence for a
   finite Apéry limit", arXiv:2609.18271, https://arxiv.org/abs/2609.18271. Original paper
   copyright (c) 2026 Henrik Bachmann, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_18271.Recurrence
public import Papers.arxiv_2609_18271.DoubleSumAndWronskian
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.Order.Interval.Set.UnorderedInterval
public import Mathlib.Topology.Order.Basic
import PaperLib.NumberTheory.LSeries.DirichletEta.Series
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Classical Limit of the Apéry Recurrence Solutions

Formalization of Section 2.2 (`cor:classical-limit`) of Henrik Bachmann, *A $q$-recurrence for a
finite Apéry limit* (`arXiv:2609.18271`), under standard Lean axioms.

## Main declarations

- `riemannZeta_natCast_im`, `tsum_altOdd_eq_riemannZeta`, `tendsto_altCubicSum_complex`,
  `tendsto_altCubicSum_real`: Dirichlet eta identities relating alternating harmonic-type sums to
  $\zeta(w)$ and showing $E_m \to \frac{3}{4}\zeta(3)$.
- `classicalPair_succ_elim`, `transCoeff_pos`, `elimR_pos`, `betaSucc_pos`, `alphaSucc_pos`,
  `classicalPair_snd_pos`, `classicalRatio`, `classicalRatio_mem_Icc`: positivity of second
  coordinates and weighted-average bounds $x_m^{(k)} \in [0, 1]$ for $m \ge k$.
- `rhoCoeff_succ_pos`, `classicalRatio_succ_mem_uIcc`, `tendsto_classicalRatio`,
  `classicalRatio_next_mem_uIcc`, `uIcc_classicalRatio_antitone`,
  `limit_mem_uIcc_classicalRatio`: row-wise convergence $x_m^{(k)} \to \frac{3}{4}\zeta(3)$ and
  nested-interval trapping of $\frac{3}{4}\zeta(3)$ between $x_m^{(k)}$ and $x_{m+1}^{(k)}$.
- `seqA_pos`, `two_mul_seqA_le_succ`, `wronskian_pos`, `seqC_div_seqA_strictMono`,
  `classicalRatio_diag`, `classicalRatio_diag_sub_tendsto_zero`,
  `classicalRatio_pred_sub_diag_eq`, `classicalRatio_pred_sub_diag_bounds`,
  `classicalRatio_step_B_bounds`, `limit_sub_classicalRatio_diag_bounds`: growth of $A_n$,
  monotonicity of $C_n / A_n$, and diagonal squeezing estimates.
- `tendsto_classicalRatio_diag`, `tendsto_seqC_div_seqA_real`, `tendsto_seqC_div_seqA_complex`:
  Panzer's conjectured limit $\lim_{n \to \infty} C_n / A_n = \zeta(3) / 7$.

## Source correspondence

- Section 2.2 (`cor:classical-limit`): `classicalPair_succ_elim`, `classicalPair_snd_pos`,
  `classicalRatio`, `classicalRatio_mem_Icc`, `tendsto_classicalRatio`,
  `limit_mem_uIcc_classicalRatio`, `seqA_pos`, `two_mul_seqA_le_succ`, `wronskian_pos`,
  `seqC_div_seqA_strictMono`, `classicalRatio_pred_sub_diag_eq`, `classicalRatio_step_B_bounds`,
  `limit_sub_classicalRatio_diag_bounds`, `tendsto_seqC_div_seqA_real`,
  `tendsto_seqC_div_seqA_complex`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_18271

open PaperLib.DirichletEta

/-! ### Alternating zeta and Dirichlet eta identities -/

/-- For every natural number `w`, the value $\zeta(w)$ is real. -/
theorem riemannZeta_natCast_im (w : ℕ) : (riemannZeta (w : ℂ)).im = 0 := by
  have h := riemannZeta_conj (w : ℂ)
  rw [map_natCast] at h
  exact Complex.conj_eq_iff_im.mp h.symm

/-- For every integer `w ≥ 2`, the alternating Dirichlet series
$\sum_{n=0}^{\infty} (-1)^n / (n + 1)^w$ equals $(1 - 2^{1 - w}) \zeta(w)$. -/
theorem tsum_altOdd_eq_riemannZeta {w : ℕ} (hw : 2 ≤ w) :
    ∑' n : ℕ, (-1 : ℂ) ^ n / ((n : ℂ) + 1) ^ w =
      (1 - (2 : ℂ) ^ (1 - (w : ℂ))) * riemannZeta (w : ℂ) := by
  have hre : 1 < ((w : ℂ)).re := by
    rw [Complex.natCast_re]
    exact_mod_cast (by omega : 1 < w)
  have h := tsum_dirichletEtaTerm_eq_one_sub_two_cpow_mul_riemannZeta hre
  have hfun : (fun n : ℕ ↦ (-1 : ℂ) ^ n / ((n : ℂ) + 1) ^ w) = dirichletEtaTerm (w : ℂ) := by
    ext n
    rw [dirichletEtaTerm_def, Complex.cpow_natCast]
  rw [hfun]
  exact h

/-- Complex limit $\lim_{m \to \infty} E_m = \frac{3}{4} \zeta(3)$. -/
theorem tendsto_altCubicSum_complex :
    Filter.Tendsto (fun m ↦ ((altCubicSum m : ℚ) : ℂ)) Filter.atTop
      (nhds ((3 / 4 : ℂ) * riemannZeta 3)) := by
  have h0 : 0 < (3 : ℂ).re := by norm_num
  have h1 : (3 : ℂ) ≠ 1 := by norm_num
  have ht := tendsto_sum_dirichletEtaTerm_of_ne_one h0 h1
  have hcoeff : 1 - (2 : ℂ) ^ (1 - (3 : ℂ)) = (3 / 4 : ℂ) := by
    rw [show (1 : ℂ) - (3 : ℂ) = ((-2 : ℤ) : ℂ) by norm_num, Complex.cpow_intCast]
    norm_num
  rw [hcoeff] at ht
  refine ht.congr fun m ↦ ?_
  rw [altCubicSum_def]
  push_cast
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [dirichletEtaTerm_def, show (3 : ℂ) = ((3 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]

/-- Real limit $\lim_{m \to \infty} E_m = \frac{3}{4} \mathrm{Re}\zeta(3)$. -/
theorem tendsto_altCubicSum_real :
    Filter.Tendsto (fun m ↦ (altCubicSum m : ℝ)) Filter.atTop
      (nhds ((3 / 4 : ℝ) * (riemannZeta 3).re)) := by
  have h := (Complex.continuous_re.tendsto _).comp tendsto_altCubicSum_complex
  have hlim : ((3 / 4 : ℂ) * riemannZeta 3).re = (3 / 4 : ℝ) * (riemannZeta 3).re := by
    simp [Complex.mul_re]
  rw [hlim] at h
  exact h.congr fun m ↦ by
    change (((altCubicSum m : ℚ) : ℂ)).re = (altCubicSum m : ℝ)
    rw [← Complex.ofReal_ratCast, Complex.ofReal_re]

/-! ### Positivity and weighted-average representation -/

private lemma elimR_eq_alphaSucc_add_rhoCoeff (m k : ℕ) :
    elimR m k = alphaSucc m k + rhoCoeff (m + 1) k := by
  rw [elimR_eq, alphaSucc_def, rhoCoeff_def]
  push_cast
  ring

/-- Elimination form of the transformation: for `m ≥ 1`,
$U_m^{(k+1)} = T_m^{(k)} (R_m^{(k)} U_m^{(k)} + \beta_{m+1}^{(k)} U_{m-1}^{(k)})$. -/
theorem classicalPair_succ_elim (m k : ℕ) (hm : 1 ≤ m) :
    (classicalPair m (k + 1)).1 =
      transCoeff m k *
        (elimR m k * (classicalPair m k).1 + betaSucc m k * (classicalPair (m - 1) k).1) ∧
    (classicalPair m (k + 1)).2 =
      transCoeff m k *
        (elimR m k * (classicalPair m k).2 + betaSucc m k * (classicalPair (m - 1) k).2) := by
  have hrec := classicalPair_recurrence k m hm
  have hR := elimR_eq_alphaSucc_add_rhoCoeff m k
  refine ⟨?_, ?_⟩
  · rw [classicalPair_succ]
    dsimp only
    rw [hrec.1, hR]
    ring
  · rw [classicalPair_succ]
    dsimp only
    rw [hrec.2, hR]
    ring

/-- For `m ≥ k + 1`, the scaling factor $T_m^{(k)}$ is strictly positive. -/
theorem transCoeff_pos {m k : ℕ} (h : k + 1 ≤ m) : 0 < transCoeff m k := by
  rw [transCoeff_def]
  have hden : (0 : ℚ) < 2 * (m : ℚ) - 2 * (k : ℚ) - 1 := by
    have hm : ((k : ℚ) + 1) ≤ (m : ℚ) := by exact_mod_cast h
    linarith
  positivity

/-- For `m ≥ k + 1`, the elimination coefficient $R_m^{(k)}$ is strictly positive. -/
theorem elimR_pos {m k : ℕ} (h : k + 1 ≤ m) : 0 < elimR m k := by
  rw [elimR_eq]
  have hm : ((k : ℚ) + 1) ≤ (m : ℚ) := by exact_mod_cast h
  have h1 : (0 : ℚ) < (m : ℚ) + 2 * (k : ℚ) + 2 := by positivity
  have h2 : (0 : ℚ) < 2 * (m : ℚ) - 2 * (k : ℚ) - 1 := by linarith
  have h3 : (0 : ℚ) < (m : ℚ) ^ 2 + 2 * ((k : ℚ) + 1) * (m : ℚ) + 4 * ((k : ℚ) + 1) ^ 2 := by
    positivity
  positivity

/-- For `m ≥ k + 1`, the recurrence coefficient $\beta_{m+1}^{(k)}$ is strictly positive. -/
theorem betaSucc_pos {m k : ℕ} (h : k + 1 ≤ m) : 0 < betaSucc m k := by
  rw [betaSucc_def]
  have hm : ((k : ℚ) + 1) ≤ (m : ℚ) := by exact_mod_cast h
  have hm_pos : (0 : ℚ) < (m : ℚ) := by linarith
  have hfac : (0 : ℚ) < 4 * (m : ℚ) ^ 2 - (2 * (k : ℚ) + 1) ^ 2 := by
    have hdiff : (0 : ℚ) < 2 * (m : ℚ) - (2 * (k : ℚ) + 1) := by linarith
    have hsum : (0 : ℚ) < 2 * (m : ℚ) + (2 * (k : ℚ) + 1) := by positivity
    nlinarith
  positivity

/-- The recurrence coefficient $\alpha_{m+1}^{(k)}$ is strictly positive for all `m, k`. -/
theorem alphaSucc_pos (m k : ℕ) : 0 < alphaSucc m k := by
  rw [alphaSucc_def]
  positivity

/-- For `m ≥ k`, the second coordinate $(U_m^{(k)})_2$ is strictly positive. -/
theorem classicalPair_snd_pos {m k : ℕ} (hmk : k ≤ m) : 0 < (classicalPair m k).2 := by
  induction k generalizing m with
  | zero =>
    rw [classicalPair_zero]
    exact weightH_pos m
  | succ k ih =>
    have hm1 : 1 ≤ m := by omega
    rw [(classicalPair_succ_elim m k hm1).2]
    have ht : 0 < transCoeff m k := transCoeff_pos hmk
    have hR : 0 < elimR m k := elimR_pos hmk
    have hb : 0 < betaSucc m k := betaSucc_pos hmk
    have hu1 : 0 < (classicalPair m k).2 := ih (by omega)
    have hu0 : 0 < (classicalPair (m - 1) k).2 := ih (by omega)
    positivity

/-- Ratio $x_m^{(k)} = (U_m^{(k)})_1 / (U_m^{(k)})_2$ of the two coordinates of `classicalPair`. -/
def classicalRatio (m k : ℕ) : ℚ :=
  (classicalPair m k).1 / (classicalPair m k).2

/-- Unapplied definitional equation for `classicalRatio`. -/
theorem classicalRatio_def :
    classicalRatio = fun m k ↦ (classicalPair m k).1 / (classicalPair m k).2 := by rfl

/-- Evaluation lemma for `classicalRatio`. -/
@[simp]
theorem classicalRatio_apply (m k : ℕ) :
    classicalRatio m k = (classicalPair m k).1 / (classicalPair m k).2 := by rfl

/-- On row `k = 0`, the ratio reduces to the truncated alternating sum $x_m^{(0)} = E_m$. -/
theorem classicalRatio_zero (m : ℕ) : classicalRatio m 0 = altCubicSum m := by
  rw [classicalRatio_apply, classicalPair_zero]
  exact mul_div_cancel_left₀ (altCubicSum m) (weightH_ne_zero m)

private lemma altCubicSum_succ (m : ℕ) :
    altCubicSum (m + 1) = altCubicSum m + (-1 : ℚ) ^ m / ((m : ℚ) + 1) ^ 3 := by
  rw [altCubicSum_def, altCubicSum_def, Finset.sum_range_succ]

private lemma altCubicSum_even_nonneg (k : ℕ) : 0 ≤ altCubicSum (2 * k) := by
  induction k with
  | zero =>
    rw [Nat.mul_zero, altCubicSum_def]
    simp
  | succ k ih =>
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, altCubicSum_succ, altCubicSum_succ]
    have heven : (-1 : ℚ) ^ (2 * k) = 1 := by rw [pow_mul]; norm_num
    have hodd : (-1 : ℚ) ^ (2 * k + 1) = -1 := by rw [pow_succ, heven]; ring
    rw [heven, hodd]
    have h1 : (0 : ℚ) < ((2 * k : ℕ) : ℚ) + 1 := by positivity
    have h2 : ((2 * k : ℕ) : ℚ) + 1 ≤ ((2 * k + 1 : ℕ) : ℚ) + 1 := by push_cast; linarith
    have hpow : (((2 * k : ℕ) : ℚ) + 1) ^ 3 ≤ (((2 * k + 1 : ℕ) : ℚ) + 1) ^ 3 :=
      pow_le_pow_left₀ h1.le h2 3
    have hdiv : 1 / (((2 * k + 1 : ℕ) : ℚ) + 1) ^ 3 ≤ 1 / (((2 * k : ℕ) : ℚ) + 1) ^ 3 :=
      one_div_le_one_div_of_le (by positivity) hpow
    linarith [neg_div ((((2 * k + 1 : ℕ) : ℚ) + 1) ^ 3) (1 : ℚ)]

private lemma altCubicSum_odd_le_one (k : ℕ) : altCubicSum (2 * k + 1) ≤ 1 := by
  induction k with
  | zero =>
    rw [altCubicSum_def]
    simp
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = (2 * k + 2) + 1 by omega, altCubicSum_succ, altCubicSum_succ]
    have hodd : (-1 : ℚ) ^ (2 * k + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
    have heven : (-1 : ℚ) ^ (2 * k + 2) = 1 := by rw [pow_succ, hodd]; ring
    rw [hodd, heven]
    have h1 : (0 : ℚ) < ((2 * k + 1 : ℕ) : ℚ) + 1 := by positivity
    have h2 : ((2 * k + 1 : ℕ) : ℚ) + 1 ≤ ((2 * k + 2 : ℕ) : ℚ) + 1 := by push_cast; linarith
    have hpow : (((2 * k + 1 : ℕ) : ℚ) + 1) ^ 3 ≤ (((2 * k + 2 : ℕ) : ℚ) + 1) ^ 3 :=
      pow_le_pow_left₀ h1.le h2 3
    have hdiv : 1 / (((2 * k + 2 : ℕ) : ℚ) + 1) ^ 3 ≤ 1 / (((2 * k + 1 : ℕ) : ℚ) + 1) ^ 3 :=
      one_div_le_one_div_of_le (by positivity) hpow
    linarith [neg_div ((((2 * k + 1 : ℕ) : ℚ) + 1) ^ 3) (1 : ℚ)]

private lemma altCubicSum_even_le_odd (k : ℕ) : altCubicSum (2 * k) ≤ altCubicSum (2 * k + 1) := by
  rw [altCubicSum_succ]
  have heven : (-1 : ℚ) ^ (2 * k) = 1 := by rw [pow_mul]; norm_num
  rw [heven]
  have hpos : (0 : ℚ) ≤ 1 / (((2 * k : ℕ) : ℚ) + 1) ^ 3 := by positivity
  linarith

/-- Every truncated alternating cubic sum $E_m$ lies in $[0, 1]$. -/
theorem altCubicSum_mem_Icc (m : ℕ) : 0 ≤ altCubicSum m ∧ altCubicSum m ≤ 1 := by
  rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
  · exact ⟨altCubicSum_even_nonneg k, (altCubicSum_even_le_odd k).trans (altCubicSum_odd_le_one k)⟩
  · exact ⟨(altCubicSum_even_nonneg k).trans (altCubicSum_even_le_odd k),
      altCubicSum_odd_le_one k⟩

private lemma ratio_comb_mem_uIcc {u1 v1 u2 v2 w1 w2 c : ℚ}
    (hv1 : 0 < v1) (hv2 : 0 < v2) (hw1 : 0 < w1) (hw2 : 0 < w2) (hc : c ≠ 0) :
    (c * (w1 * u1 + w2 * u2)) / (c * (w1 * v1 + w2 * v2)) ∈ Set.uIcc (u1 / v1) (u2 / v2) := by
  have ha : 0 < w1 * v1 := mul_pos hw1 hv1
  have hb : 0 < w2 * v2 := mul_pos hw2 hv2
  have hab : 0 < w1 * v1 + w2 * v2 := add_pos ha hb
  have hEq : (c * (w1 * u1 + w2 * u2)) / (c * (w1 * v1 + w2 * v2)) =
      (w1 * v1 * (u1 / v1) + w2 * v2 * (u2 / v2)) / (w1 * v1 + w2 * v2) := by
    field_simp
  rw [hEq, Set.uIcc, Set.mem_Icc]
  refine ⟨?_, ?_⟩
  · rw [le_div_iff₀ hab]
    have h1 : min (u1 / v1) (u2 / v2) ≤ u1 / v1 := min_le_left _ _
    have h2 : min (u1 / v1) (u2 / v2) ≤ u2 / v2 := min_le_right _ _
    nlinarith
  · rw [div_le_iff₀ hab]
    have h1 : u1 / v1 ≤ max (u1 / v1) (u2 / v2) := le_max_left _ _
    have h2 : u2 / v2 ≤ max (u1 / v1) (u2 / v2) := le_max_right _ _
    nlinarith

/-- For `m ≥ k`, the ratio $x_m^{(k)}$ lies in $[0, 1]$. -/
theorem classicalRatio_mem_Icc {m k : ℕ} (hmk : k ≤ m) :
    0 ≤ classicalRatio m k ∧ classicalRatio m k ≤ 1 := by
  induction k generalizing m with
  | zero =>
    rw [classicalRatio_zero]
    exact altCubicSum_mem_Icc m
  | succ k ih =>
    have hm1 : 1 ≤ m := by omega
    have helim := classicalPair_succ_elim m k hm1
    have hmem : classicalRatio m (k + 1) ∈
        Set.uIcc (classicalRatio m k) (classicalRatio (m - 1) k) := by
      rw [classicalRatio_apply, classicalRatio_apply, classicalRatio_apply, helim.1, helim.2]
      exact ratio_comb_mem_uIcc (classicalPair_snd_pos (by omega))
        (classicalPair_snd_pos (by omega)) (elimR_pos hmk) (betaSucc_pos hmk)
        (transCoeff_ne_zero m k)
    have hsub := Set.uIcc_subset_Icc (ih (m := m) (by omega)) (ih (m := m - 1) (by omega))
    exact hsub hmem

/-! ### Row-wise convergence and nested intervals -/

/-- For `m ≥ 2k + 2`, the shift coefficient $\rho_{m+1}^{(k)}$ is strictly positive. -/
theorem rhoCoeff_succ_pos {m k : ℕ} (h : 2 * k + 2 ≤ m) : 0 < rhoCoeff (m + 1) k := by
  rw [rhoCoeff_def]
  have hm : 2 * (k : ℚ) + 2 ≤ (m : ℚ) := by exact_mod_cast h
  have h1 : (0 : ℚ) < ((m + 1 : ℕ) : ℚ) - 2 * (k : ℚ) - 2 := by push_cast; linarith
  have h2 : (0 : ℚ) < 2 * ((m + 1 : ℕ) : ℚ) + 2 * (k : ℚ) + 1 := by positivity
  have h3 : (0 : ℚ) < ((m + 1 : ℕ) : ℚ) ^ 2 - 2 * ((k : ℚ) + 1) * ((m + 1 : ℕ) : ℚ) +
      4 * ((k : ℚ) + 1) ^ 2 := by
    have hsq : ((m + 1 : ℕ) : ℚ) ^ 2 - 2 * ((k : ℚ) + 1) * ((m + 1 : ℕ) : ℚ) +
        4 * ((k : ℚ) + 1) ^ 2 =
        (((m + 1 : ℕ) : ℚ) - ((k : ℚ) + 1)) ^ 2 + 3 * ((k : ℚ) + 1) ^ 2 := by ring
    rw [hsq]
    positivity
  positivity

/-- For `m ≥ 2k + 2`, the transformed ratio $x_m^{(k+1)}$ lies between $x_m^{(k)}$ and
$x_{m+1}^{(k)}$. -/
theorem classicalRatio_succ_mem_uIcc {m k : ℕ} (h : 2 * k + 2 ≤ m) :
    classicalRatio m (k + 1) ∈ Set.uIcc (classicalRatio m k) (classicalRatio (m + 1) k) := by
  rw [Set.uIcc_comm, classicalRatio_apply, classicalRatio_apply, classicalRatio_apply,
    classicalPair_succ]
  dsimp only
  have hmem := ratio_comb_mem_uIcc
    (u1 := (classicalPair (m + 1) k).1) (v1 := (classicalPair (m + 1) k).2)
    (u2 := (classicalPair m k).1) (v2 := (classicalPair m k).2)
    (w1 := 1) (w2 := rhoCoeff (m + 1) k) (c := transCoeff m k)
    (classicalPair_snd_pos (by omega)) (classicalPair_snd_pos (by omega))
    zero_lt_one (rhoCoeff_succ_pos h) (transCoeff_ne_zero m k)
  simpa only [one_mul] using hmem

private lemma ratCast_mem_uIcc {q a b : ℚ} (h : q ∈ Set.uIcc a b) :
    (q : ℝ) ∈ Set.uIcc (a : ℝ) (b : ℝ) := by
  rw [Set.uIcc, Set.mem_Icc] at h ⊢
  rcases le_total a b with hab | hba
  · rw [min_eq_left hab, max_eq_right hab] at h
    have hab' : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
    rw [min_eq_left hab', max_eq_right hab']
    exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩
  · rw [min_eq_right hba, max_eq_left hba] at h
    have hba' : (b : ℝ) ≤ (a : ℝ) := by exact_mod_cast hba
    rw [min_eq_right hba', max_eq_left hba']
    exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩

/-- For every fixed `k`, the row ratios converge: $\lim_{m \to \infty} x_m^{(k)} =
\frac{3}{4} \mathrm{Re}\zeta(3)$. -/
theorem tendsto_classicalRatio (k : ℕ) :
    Filter.Tendsto (fun m ↦ (classicalRatio m k : ℝ)) Filter.atTop
      (nhds ((3 / 4 : ℝ) * (riemannZeta 3).re)) := by
  induction k with
  | zero =>
    simpa only [classicalRatio_zero] using tendsto_altCubicSum_real
  | succ k ih =>
    have ih_shift : Filter.Tendsto (fun m ↦ (classicalRatio (m + 1) k : ℝ)) Filter.atTop
        (nhds ((3 / 4 : ℝ) * (riemannZeta 3).re)) :=
      ih.comp (Filter.tendsto_add_atTop_nat 1)
    have hmin : Filter.Tendsto
        (fun m ↦ min (classicalRatio m k : ℝ) (classicalRatio (m + 1) k : ℝ))
        Filter.atTop (nhds ((3 / 4 : ℝ) * (riemannZeta 3).re)) := by
      simpa only [min_self] using ih.min ih_shift
    have hmax : Filter.Tendsto
        (fun m ↦ max (classicalRatio m k : ℝ) (classicalRatio (m + 1) k : ℝ))
        Filter.atTop (nhds ((3 / 4 : ℝ) * (riemannZeta 3).re)) := by
      simpa only [max_self] using ih.max ih_shift
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hmin hmax ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop (2 * k + 2)] with m hm
      exact (ratCast_mem_uIcc (classicalRatio_succ_mem_uIcc hm)).1
    · filter_upwards [Filter.eventually_ge_atTop (2 * k + 2)] with m hm
      exact (ratCast_mem_uIcc (classicalRatio_succ_mem_uIcc hm)).2

/-- For `m ≥ k + 1`, the ratio $x_{m+1}^{(k)}$ lies between $x_{m-1}^{(k)}$ and $x_m^{(k)}$. -/
theorem classicalRatio_next_mem_uIcc {m k : ℕ} (h : k + 1 ≤ m) :
    classicalRatio (m + 1) k ∈ Set.uIcc (classicalRatio (m - 1) k) (classicalRatio m k) := by
  have hrec := classicalPair_recurrence k m (by omega)
  rw [Set.uIcc_comm, classicalRatio_apply, classicalRatio_apply, classicalRatio_apply,
    hrec.1, hrec.2]
  have hmem := ratio_comb_mem_uIcc
    (u1 := (classicalPair m k).1) (v1 := (classicalPair m k).2)
    (u2 := (classicalPair (m - 1) k).1) (v2 := (classicalPair (m - 1) k).2)
    (w1 := alphaSucc m k) (w2 := betaSucc m k) (c := 1)
    (classicalPair_snd_pos (by omega)) (classicalPair_snd_pos (by omega))
    (alphaSucc_pos m k) (betaSucc_pos h) one_ne_zero
  simpa only [one_mul] using hmem

/-- For `m ≥ k`, the closed intervals with endpoints $x_{m+j}^{(k)}$ and $x_{m+j+1}^{(k)}$ are
nested inside the interval with endpoints $x_m^{(k)}$ and $x_{m+1}^{(k)}$. -/
theorem uIcc_classicalRatio_antitone {m k : ℕ} (hmk : k ≤ m) (j : ℕ) :
    Set.uIcc (classicalRatio (m + j) k) (classicalRatio (m + j + 1) k) ⊆
      Set.uIcc (classicalRatio m k) (classicalRatio (m + 1) k) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hstep :
        Set.uIcc (classicalRatio (m + j + 1) k) (classicalRatio (m + j + 2) k) ⊆
          Set.uIcc (classicalRatio (m + j) k) (classicalRatio (m + j + 1) k) := by
      refine Set.uIcc_subset_uIcc Set.right_mem_uIcc ?_
      simpa only [Nat.add_sub_cancel] using
        classicalRatio_next_mem_uIcc (m := m + j + 1) (k := k) (by omega)
    simpa only [Nat.add_assoc] using hstep.trans ih

/-- For every `m ≥ k`, the row limit $\frac{3}{4} \mathrm{Re}\zeta(3)$ belongs to the closed
interval with endpoints $x_m^{(k)}$ and $x_{m+1}^{(k)}$. -/
theorem limit_mem_uIcc_classicalRatio {m k : ℕ} (hmk : k ≤ m) :
    (3 / 4 : ℝ) * (riemannZeta 3).re ∈
      Set.uIcc (classicalRatio m k : ℝ) (classicalRatio (m + 1) k : ℝ) := by
  refine isClosed_Icc.mem_of_tendsto (tendsto_classicalRatio k) ?_
  filter_upwards [Filter.eventually_ge_atTop m] with n hn
  have hmem : classicalRatio n k ∈ Set.uIcc (classicalRatio m k) (classicalRatio (m + 1) k) := by
    have hsub := uIcc_classicalRatio_antitone hmk (n - m)
    rw [Nat.add_sub_of_le hn] at hsub
    exact hsub Set.left_mem_uIcc
  exact ratCast_mem_uIcc hmem

/-! ### Growth of `seqA`, monotonicity of `seqC / seqA`, and diagonal squeezing -/

private lemma seqA_pos_and_double (n : ℕ) : 0 < seqA n ∧ 2 * seqA n ≤ seqA (n + 1) := by
  induction n with
  | zero =>
    rw [seqA_zero, seqA_one]
    norm_num
  | succ n ih =>
    have hpos : 0 < seqA (n + 1) := by linarith [ih.1, ih.2]
    refine ⟨hpos, ?_⟩
    rw [isAperyRecurrence_seqA.step n]
    have hden : (0 : ℚ) < ((n : ℚ) + 2) ^ 4 := by positivity
    rw [le_div_iff₀ hden]
    have hA_nonneg : 0 ≤ recCoeffA (n + 1) := by
      rw [recCoeffA_def]
      have hm : (1 : ℚ) ≤ ((n + 1 : ℕ) : ℚ) := by push_cast; linarith
      have h16 : (0 : ℚ) ≤ 16 * ((n + 1 : ℕ) : ℚ) ^ 2 - 1 := by nlinarith
      positivity
    have hbound : recCoeffA (n + 1) * seqA n ≤ (recCoeffA (n + 1) / 2) * seqA (n + 1) := by
      have : seqA n ≤ seqA (n + 1) / 2 := by linarith [ih.2]
      have := mul_le_mul_of_nonneg_left this hA_nonneg
      linarith
    have hpoly : 0 < recCoeffP (n + 1) - recCoeffA (n + 1) / 2 - 2 * ((n : ℚ) + 2) ^ 4 := by
      have hid : recCoeffP (n + 1) - recCoeffA (n + 1) / 2 - 2 * ((n : ℚ) + 2) ^ 4 =
          31 * ((n + 1 : ℕ) : ℚ) ^ 4 + 122 * ((n + 1 : ℕ) : ℚ) ^ 3 +
            95 * ((n + 1 : ℕ) : ℚ) ^ 2 + 32 * ((n + 1 : ℕ) : ℚ) + 4 := by
        rw [recCoeffP_def, recCoeffA_def]
        push_cast
        ring
      rw [hid]
      positivity
    nlinarith

/-- Every term $A_n$ of the Apéry sequence is strictly positive. -/
theorem seqA_pos (n : ℕ) : 0 < seqA n :=
  (seqA_pos_and_double n).1

/-- The Apéry sequence grows at least geometrically with ratio $2$: $2 A_n \le A_{n+1}$. -/
theorem two_mul_seqA_le_succ (n : ℕ) : 2 * seqA n ≤ seqA (n + 1) :=
  (seqA_pos_and_double n).2

/-- Every Wronskian $W_n = A_n C_{n+1} - A_{n+1} C_n$ is strictly positive. -/
theorem wronskian_pos (n : ℕ) : 0 < wronskian n := by
  induction n with
  | zero =>
    rw [wronskian_zero]
    norm_num
  | succ n ih =>
    rw [wronskian_succ (n + 1) (by omega), Nat.add_sub_cancel]
    have hA : 0 < recCoeffA (n + 1) := by
      rw [recCoeffA_def]
      have hm : (1 : ℚ) ≤ ((n + 1 : ℕ) : ℚ) := by push_cast; linarith
      have h16 : (0 : ℚ) < 16 * ((n + 1 : ℕ) : ℚ) ^ 2 - 1 := by nlinarith
      positivity
    positivity

/-- The quotient sequence $n \mapsto C_n / A_n$ is strictly increasing. -/
theorem seqC_div_seqA_strictMono : StrictMono (fun n ↦ seqC n / seqA n) := by
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  have hA0 : 0 < seqA n := seqA_pos n
  have hA1 : 0 < seqA (n + 1) := seqA_pos (n + 1)
  have hW : 0 < wronskian n := wronskian_pos n
  have hsub : seqC (n + 1) / seqA (n + 1) - seqC n / seqA n =
      wronskian n / (seqA n * seqA (n + 1)) := by
    rw [wronskian_apply]
    field_simp
  have hpos : 0 < wronskian n / (seqA n * seqA (n + 1)) := by positivity
  linarith

/-- On the diagonal, $x_n^{(n)} = \frac{21}{4} \frac{C_n}{A_n}$. -/
theorem classicalRatio_diag (n : ℕ) : classicalRatio n n = (21 / 4 : ℚ) * (seqC n / seqA n) := by
  rw [classicalRatio_apply, ← classicalDiag_def, (classicalDiag_eq n).1, (classicalDiag_eq n).2]
  have hfac : 0 < n.factorial := Nat.factorial_pos n
  have hscale : ((n.factorial : ℚ) ^ 7 / (2 : ℚ) ^ n) ≠ 0 := by positivity
  have hA : seqA n ≠ 0 := (seqA_pos n).ne'
  field_simp

/-- Successive differences $x_{n+1}^{(n+1)} - x_n^{(n)}$ tend to $0$. -/
theorem classicalRatio_diag_sub_tendsto_zero :
    Filter.Tendsto
      (fun n ↦ (classicalRatio (n + 1) (n + 1) : ℝ) - (classicalRatio n n : ℝ))
      Filter.atTop (nhds 0) := by
  have hmono : Monotone (fun n : ℕ ↦ (classicalRatio n n : ℝ)) := by
    intro a b hab
    have hq : classicalRatio a a ≤ classicalRatio b b := by
      rw [classicalRatio_diag, classicalRatio_diag]
      exact mul_le_mul_of_nonneg_left (seqC_div_seqA_strictMono.monotone hab) (by norm_num)
    exact Rat.cast_le.mpr hq
  have hbdd : BddAbove (Set.range (fun n : ℕ ↦ (classicalRatio n n : ℝ))) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨n, rfl⟩
    have hq : classicalRatio n n ≤ (1 : ℚ) := (classicalRatio_mem_Icc (le_refl n)).2
    simpa only [Rat.cast_one] using (Rat.cast_le (K := ℝ)).mpr hq
  have hconv := tendsto_atTop_ciSup hmono hbdd
  have hshift : Filter.Tendsto (fun n ↦ (classicalRatio (n + 1) (n + 1) : ℝ)) Filter.atTop
      (nhds (⨆ n : ℕ, (classicalRatio n n : ℝ))) :=
    hconv.comp (Filter.tendsto_add_atTop_nat 1)
  have hsub := hshift.sub hconv
  rw [sub_self] at hsub
  exact hsub

private lemma ratio_sub_of_linear_comb {u1 u2 d1 d2 e1 e2 α β : ℚ}
    (hu2 : u2 ≠ 0) (hd2 : d2 ≠ 0) (he2 : e2 ≠ 0) (hα : α ≠ 0)
    (h1 : d1 = α * u1 + β * e1) (h2 : d2 = α * u2 + β * e2) :
    u1 / u2 - d1 / d2 = (β * e2 / (d2 - β * e2)) * (d1 / d2 - e1 / e2) := by
  have hden : d2 - β * e2 = α * u2 := by linear_combination h2
  rw [hden]
  field_simp
  rw [h1, h2]
  ring

/-- Exact difference identity relating $x_n^{(n-1)} - x_n^{(n)}$ to $x_n^{(n)} - x_{n-1}^{(n-1)}$
for `n ≥ 1`. -/
theorem classicalRatio_pred_sub_diag_eq {n : ℕ} (hn : 1 ≤ n) :
    classicalRatio n (n - 1) - classicalRatio n n =
      ((4 * (n : ℚ) - 1) * seqA (n - 1)) /
          (4 * (n : ℚ) * seqA n - (4 * (n : ℚ) - 1) * seqA (n - 1)) *
        (classicalRatio n n - classicalRatio (n - 1) (n - 1)) := by
  cases n with
  | zero => omega
  | succ m =>
    simp only [Nat.add_sub_cancel]
    have hA := classicalDiag_step_A (m + 1) (by omega)
    simp only [Nat.add_sub_cancel] at hA
    have hu2 : 0 < (classicalPair (m + 1) m).2 := classicalPair_snd_pos (by omega)
    have hd2 : 0 < (classicalDiag (m + 1)).2 := by
      rw [classicalDiag_def]; exact classicalPair_snd_pos (le_refl _)
    have he2 : 0 < (classicalDiag m).2 := by
      rw [classicalDiag_def]; exact classicalPair_snd_pos (le_refl _)
    have hα : (0 : ℚ) < 21 * ((m + 1 : ℕ) : ℚ) ^ 3 / 2 := by positivity
    have hdiff_pos :
        0 < (classicalDiag (m + 1)).2 -
          (((m + 1 : ℕ) : ℚ) ^ 6 * (4 * ((m + 1 : ℕ) : ℚ) - 1) / 8) * (classicalDiag m).2 := by
      rw [hA.2]
      have : (21 * ((m + 1 : ℕ) : ℚ) ^ 3 / 2) * (classicalPair (m + 1) m).2 +
          (((m + 1 : ℕ) : ℚ) ^ 6 * (4 * ((m + 1 : ℕ) : ℚ) - 1) / 8) * (classicalDiag m).2 -
          (((m + 1 : ℕ) : ℚ) ^ 6 * (4 * ((m + 1 : ℕ) : ℚ) - 1) / 8) * (classicalDiag m).2 =
          (21 * ((m + 1 : ℕ) : ℚ) ^ 3 / 2) * (classicalPair (m + 1) m).2 := by ring
      rw [this]
      positivity
    have hstep :
        classicalRatio (m + 1) m - classicalRatio (m + 1) (m + 1) =
          ((((m + 1 : ℕ) : ℚ) ^ 6 * (4 * ((m + 1 : ℕ) : ℚ) - 1) / 8) * (classicalDiag m).2) /
              ((classicalDiag (m + 1)).2 -
                (((m + 1 : ℕ) : ℚ) ^ 6 * (4 * ((m + 1 : ℕ) : ℚ) - 1) / 8) *
                  (classicalDiag m).2) *
            (classicalRatio (m + 1) (m + 1) - classicalRatio m m) := by
      rw [classicalRatio_apply, classicalRatio_apply, classicalRatio_apply,
        ← classicalDiag_def, ← classicalDiag_def]
      exact ratio_sub_of_linear_comb hu2.ne' hd2.ne' he2.ne' hα.ne' hA.1 hA.2
    have hfrac :
        ((((m + 1 : ℕ) : ℚ) ^ 6 * (4 * ((m + 1 : ℕ) : ℚ) - 1) / 8) * (classicalDiag m).2) /
            ((classicalDiag (m + 1)).2 -
              (((m + 1 : ℕ) : ℚ) ^ 6 * (4 * ((m + 1 : ℕ) : ℚ) - 1) / 8) *
                (classicalDiag m).2) =
          ((4 * ((m + 1 : ℕ) : ℚ) - 1) * seqA m) /
            (4 * ((m + 1 : ℕ) : ℚ) * seqA (m + 1) -
              (4 * ((m + 1 : ℕ) : ℚ) - 1) * seqA m) := by
      have hseq_den :
          0 < 4 * ((m + 1 : ℕ) : ℚ) * seqA (m + 1) - (4 * ((m + 1 : ℕ) : ℚ) - 1) * seqA m := by
        have h2 := two_mul_seqA_le_succ m
        have hAm := seqA_pos m
        have hm1 : (1 : ℚ) ≤ ((m + 1 : ℕ) : ℚ) := by push_cast; linarith
        nlinarith
      have hden1 : (classicalDiag (m + 1)).2 -
          (((m + 1 : ℕ) : ℚ) ^ 6 * (4 * ((m + 1 : ℕ) : ℚ) - 1) / 8) * (classicalDiag m).2 ≠ 0 :=
        hdiff_pos.ne'
      have hden2 : 4 * ((m + 1 : ℕ) : ℚ) * seqA (m + 1) -
          (4 * ((m + 1 : ℕ) : ℚ) - 1) * seqA m ≠ 0 := hseq_den.ne'
      rw [div_eq_div_iff hden1 hden2, (classicalDiag_eq (m + 1)).2, (classicalDiag_eq m).2,
        Nat.factorial_succ m]
      have h2m : (2 : ℚ) ^ m ≠ 0 := by positivity
      push_cast
      field_simp
      ring
    rw [hstep, hfrac]

/-- For `n ≥ 1`, $0 \le x_n^{(n-1)} - x_n^{(n)} \le x_n^{(n)} - x_{n-1}^{(n-1)}$. -/
theorem classicalRatio_pred_sub_diag_bounds {n : ℕ} (hn : 1 ≤ n) :
    0 ≤ classicalRatio n (n - 1) - classicalRatio n n ∧
      classicalRatio n (n - 1) - classicalRatio n n ≤
        classicalRatio n n - classicalRatio (n - 1) (n - 1) := by
  rw [classicalRatio_pred_sub_diag_eq hn]
  have hA_prev : 0 < seqA (n - 1) := seqA_pos (n - 1)
  have h2 : 2 * seqA (n - 1) ≤ seqA n := by
    simpa only [Nat.sub_add_cancel hn] using two_mul_seqA_le_succ (n - 1)
  have hn1 : (1 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
  have hnum : 0 < (4 * (n : ℚ) - 1) * seqA (n - 1) := by nlinarith
  have hden : (4 * (n : ℚ) - 1) * seqA (n - 1) ≤
      4 * (n : ℚ) * seqA n - (4 * (n : ℚ) - 1) * seqA (n - 1) := by nlinarith
  have hden_pos : 0 < 4 * (n : ℚ) * seqA n - (4 * (n : ℚ) - 1) * seqA (n - 1) := by linarith
  have hfrac_nonneg :
      0 ≤ ((4 * (n : ℚ) - 1) * seqA (n - 1)) /
        (4 * (n : ℚ) * seqA n - (4 * (n : ℚ) - 1) * seqA (n - 1)) := by positivity
  have hfrac_le_one :
      ((4 * (n : ℚ) - 1) * seqA (n - 1)) /
        (4 * (n : ℚ) * seqA n - (4 * (n : ℚ) - 1) * seqA (n - 1)) ≤ 1 :=
    (div_le_one hden_pos).mpr hden
  have hdiag_inc : 0 ≤ classicalRatio n n - classicalRatio (n - 1) (n - 1) := by
    rw [classicalRatio_diag, classicalRatio_diag]
    have hlt : seqC (n - 1) / seqA (n - 1) < seqC n / seqA n :=
      seqC_div_seqA_strictMono (by omega)
    linarith
  refine ⟨mul_nonneg hfrac_nonneg hdiag_inc, ?_⟩
  nlinarith

/-- For `n ≥ 1`, $x_n^{(n)} \le x_{n+1}^{(n)} \le x_n^{(n-1)}$. -/
theorem classicalRatio_step_B_bounds {n : ℕ} (hn : 1 ≤ n) :
    classicalRatio n n ≤ classicalRatio (n + 1) n ∧
      classicalRatio (n + 1) n ≤ classicalRatio n (n - 1) := by
  have hB := classicalPair_step_B n hn
  have hmem : classicalRatio (n + 1) n ∈
      Set.uIcc (classicalRatio n n) (classicalRatio n (n - 1)) := by
    rw [classicalRatio_apply, classicalRatio_apply, classicalRatio_apply, ← classicalDiag_def,
      hB.1, hB.2]
    have hw1 : (0 : ℚ) < (3 * (n : ℚ) + 1) * (7 * (n : ℚ) ^ 2 + 4 * (n : ℚ) + 1) / 4 := by
      positivity
    have hw2 : (0 : ℚ) < 8 * (n : ℚ) ^ 6 * (4 * (n : ℚ) + 1) := by
      have hn_pos : (0 : ℚ) < (n : ℚ) := by exact_mod_cast (by omega : 0 < n)
      positivity
    have hv1 : 0 < (classicalDiag n).2 := by
      rw [classicalDiag_def]; exact classicalPair_snd_pos (le_refl n)
    have hv2 : 0 < (classicalPair n (n - 1)).2 := classicalPair_snd_pos (by omega)
    simpa only [one_mul] using ratio_comb_mem_uIcc hv1 hv2 hw1 hw2 one_ne_zero
  have hle : classicalRatio n n ≤ classicalRatio n (n - 1) := by
    linarith [(classicalRatio_pred_sub_diag_bounds hn).1]
  rwa [Set.uIcc_of_le hle, Set.mem_Icc] at hmem

/-- For `n ≥ 1`, the diagonal error is trapped between $0$ and $x_n^{(n)} - x_{n-1}^{(n-1)}$:
$0 \le \frac{3}{4} \mathrm{Re}\zeta(3) - x_n^{(n)} \le x_n^{(n)} - x_{n-1}^{(n-1)}$. -/
theorem limit_sub_classicalRatio_diag_bounds {n : ℕ} (hn : 1 ≤ n) :
    0 ≤ (3 / 4 : ℝ) * (riemannZeta 3).re - (classicalRatio n n : ℝ) ∧
      (3 / 4 : ℝ) * (riemannZeta 3).re - (classicalRatio n n : ℝ) ≤
        (classicalRatio n n : ℝ) - (classicalRatio (n - 1) (n - 1) : ℝ) := by
  have hB := classicalRatio_step_B_bounds hn
  have hdiff := classicalRatio_pred_sub_diag_bounds hn
  have hlim := limit_mem_uIcc_classicalRatio (m := n) (k := n) (le_refl n)
  have hle : (classicalRatio n n : ℝ) ≤ (classicalRatio (n + 1) n : ℝ) := by
    exact_mod_cast hB.1
  rw [Set.uIcc_of_le hle, Set.mem_Icc] at hlim
  have hB2 : (classicalRatio (n + 1) n : ℝ) ≤ (classicalRatio n (n - 1) : ℝ) := by
    exact_mod_cast hB.2
  have hdiff2 : (classicalRatio n (n - 1) : ℝ) - (classicalRatio n n : ℝ) ≤
      (classicalRatio n n : ℝ) - (classicalRatio (n - 1) (n - 1) : ℝ) := by
    exact_mod_cast hdiff.2
  exact ⟨by linarith [hlim.1], by linarith [hlim.2]⟩

/-! ### Main corollary: Panzer's classical limit -/

/-- The diagonal ratios converge: $\lim_{n \to \infty} x_n^{(n)} =
\frac{3}{4} \mathrm{Re}\zeta(3)$. -/
theorem tendsto_classicalRatio_diag :
    Filter.Tendsto (fun n ↦ (classicalRatio n n : ℝ)) Filter.atTop
      (nhds ((3 / 4 : ℝ) * (riemannZeta 3).re)) := by
  have hdiff : Filter.Tendsto
      (fun n ↦ (classicalRatio n n : ℝ) - (classicalRatio (n - 1) (n - 1) : ℝ))
      Filter.atTop (nhds 0) := by
    rw [← Filter.tendsto_add_atTop_iff_nat 1]
    simpa only [Nat.add_sub_cancel] using classicalRatio_diag_sub_tendsto_zero
  have herr : Filter.Tendsto
      (fun n ↦ (3 / 4 : ℝ) * (riemannZeta 3).re - (classicalRatio n n : ℝ))
      Filter.atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdiff ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      exact (limit_sub_classicalRatio_diag_bounds hn).1
    · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      exact (limit_sub_classicalRatio_diag_bounds hn).2
  have h := (tendsto_const_nhds (x := (3 / 4 : ℝ) * (riemannZeta 3).re)).sub herr
  rw [sub_zero] at h
  exact h.congr fun n ↦ by ring

/-- Classical limit (real form): $\lim_{n \to \infty} C_n / A_n = \mathrm{Re}\zeta(3) / 7$. -/
theorem tendsto_seqC_div_seqA_real :
    Filter.Tendsto (fun n ↦ ((seqC n / seqA n : ℚ) : ℝ)) Filter.atTop
      (nhds ((riemannZeta 3).re / 7)) := by
  have h := tendsto_classicalRatio_diag.const_mul (4 / 21 : ℝ)
  have hlim : (4 / 21 : ℝ) * ((3 / 4 : ℝ) * (riemannZeta 3).re) = (riemannZeta 3).re / 7 := by
    ring
  rw [hlim] at h
  refine h.congr fun n ↦ ?_
  rw [classicalRatio_diag]
  push_cast
  ring

/-- Classical limit (complex form): $\lim_{n \to \infty} C_n / A_n = \zeta(3) / 7$. -/
theorem tendsto_seqC_div_seqA_complex :
    Filter.Tendsto (fun n ↦ ((seqC n / seqA n : ℚ) : ℂ)) Filter.atTop
      (nhds (riemannZeta 3 / 7)) := by
  have h := (Complex.continuous_ofReal.tendsto _).comp tendsto_seqC_div_seqA_real
  have hzeta : (((riemannZeta 3).re : ℝ) : ℂ) = riemannZeta 3 := by
    apply Complex.ext
    · simp
    · simpa using (riemannZeta_natCast_im 3).symm
  have hlim : (((riemannZeta 3).re / 7 : ℝ) : ℂ) = riemannZeta 3 / 7 := by
    rw [Complex.ofReal_div, Complex.ofReal_ofNat, hzeta]
  rw [hlim] at h
  exact h.congr fun n ↦ by
    change (((seqC n / seqA n : ℚ) : ℝ) : ℂ) = ((seqC n / seqA n : ℚ) : ℂ)
    exact Complex.ofReal_ratCast _

end Papers.arxiv_2609_18271
