module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiang Fang, Feng Guo, Aman Mishra, P.
   Muthukumar, "Critical Norm Profiles for Finite-Prime Composition Operators on the Hardy Space
   of Dirichlet Series", arXiv:2608.26041 (v1), https://arxiv.org/abs/2608.26041. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2608_26041.CoefficientRealization

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import TauCeti.NumberTheory.LSeries.RiemannZeta

/-!
# Fixed-$\sigma$ Perturbative Expansion for Finite-Prime Composition Operators

This module establishes the fixed-$\sigma$ small-$R$ asymptotic expansion of $\|C_\varphi\|^2$ for
finite-prime symbols $\varphi(s) = \sigma + \sum_{j=1}^d r_j p_j^{-s}$ on $\mathcal{H}^2$ under
standard Lean axioms, decomposing $S_{\sigma, \boldsymbol{r}} = T_{\sigma, \boldsymbol{r}}^*
T_{\sigma, \boldsymbol{r}}$ into rank-one operators and analyzing $S_{\sigma, \boldsymbol{r}}^{(2)}$
to obtain
$\|C_\varphi\|^2 = \zeta(2\sigma) + \zeta'(2\sigma)^2 / \zeta(2\sigma) \sum_j r_j^2 + O(R^4)$.

## Main declarations
* `Papers.«arxiv-2608.26041».inputGramOp`, `norm_inputGramOp_eq_sq`, `logDirichletVec`,
  `rankOneSelf`, `norm_rankOneSelf`, `sum_multiDegFinset_norm_rankOneSelf_le`,
  `summable_norm_inputGramOp_rankOne`, `hasSum_inputGramOp_rankOne`, `inputGramOp_eq_tsum`.
* `Papers.«arxiv-2608.26041».tailInputGramOp`, `norm_tailInputGramOp_le`,
  `exists_tailInputGramOp_bound`, `isBigO_tailInputGramOp_pow_four`.
* `Papers.«arxiv-2608.26041».baseDirichletVec0`, `baseDirichletVec1`, `rankTwoApproxOp`,
  `inputGramOp_eq_rankTwoApproxOp_add_tailInputGramOp`, `norm_rankTwoApproxOp_eq`,
  `exists_rankTwoApproxOp_sub_bound`, `isBigO_rankTwoApproxOp_sub`,
  `isBigO_rankTwoApproxOp_sum_sq_sub`, `isBigO_rankTwoApproxOp_sum_sq_sub_pow_four`.
* `Papers.«arxiv-2608.26041».exists_fixed_sigma_norm_sq_expansion`,
  `exists_fixed_sigma_norm_sq_expansion_complex`, `isBigO_fixed_sigma_norm_sq_expansion`,
  `isBigO_fixed_sigma_norm_sq_expansion_complex`.

## Source correspondence
In `arXiv:2608.26041v1` (`Affine26Aug2026.tex`):
* Section 4 (lines 2285–2681): Equation (4.1) and Lemma 4.1 (`inputGramOp`, `logDirichletVec`,
  `rankOneSelf`, `inputGramOp_eq_tsum`), Lemma 4.2 (`tailInputGramOp`,
  `exists_tailInputGramOp_bound`, `isBigO_tailInputGramOp_pow_four`), Lemma 4.3
  (`rankTwoApproxOp`, `norm_rankTwoApproxOp_eq`, `isBigO_rankTwoApproxOp_sub`), and Theorem 4.4
  (`exists_fixed_sigma_norm_sq_expansion`, `isBigO_fixed_sigma_norm_sq_expansion_complex`).

## Formalization notes
None.
-/

public section
open Complex Filter Finset Asymptotics
open scoped Topology ENNReal ComplexConjugate InnerProductSpace
namespace Papers.arxiv_2608_26041

/-! ### 1. Input Gram operator and rank-one series expansion -/

/-- The positive input Gram operator $S_{\sigma, \boldsymbol{r}} =
T_{\sigma, \boldsymbol{r}}^* T_{\sigma, \boldsymbol{r}}$ on $\ell^2(\mathbb{N}^+)$. -/
noncomputable def inputGramOp {d : ℕ} (σ : ℝ) (r : Fin d → ℝ) (hσ : 1 / 2 < σ)
    (hr0 : ∀ j, 0 ≤ r j) (hr : ∑ j, r j ≤ σ - 1 / 2) :
    lp (fun _ : ℕ+ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ+ ↦ ℂ) 2 :=
  (coeffOp σ r hσ hr0 hr).adjoint.comp (coeffOp σ r hσ hr0 hr)
/-- Unfolding lemma for `inputGramOp`. -/
theorem inputGramOp_def {d : ℕ} (σ : ℝ) (r : Fin d → ℝ) (hσ : 1 / 2 < σ)
    (hr0 : ∀ j, 0 ≤ r j) (hr : ∑ j, r j ≤ σ - 1 / 2) : inputGramOp σ r hσ hr0 hr =
      (coeffOp σ r hσ hr0 hr).adjoint.comp (coeffOp σ r hσ hr0 hr) := by rfl
/-- By the $C^*$-identity, $\|S_{\sigma, \boldsymbol{r}}\| = \|T_{\sigma, \boldsymbol{r}}\|^2$. -/
theorem norm_inputGramOp_eq_sq {d : ℕ} (σ : ℝ) (r : Fin d → ℝ) (hσ : 1 / 2 < σ)
    (hr0 : ∀ j, 0 ≤ r j) (hr : ∑ j, r j ≤ σ - 1 / 2) :
    ‖inputGramOp σ r hσ hr0 hr‖ = ‖coeffOp σ r hσ hr0 hr‖ ^ 2 := by
  rw [inputGramOp_def, ContinuousLinearMap.norm_adjoint_comp_self, sq]
private def pnatSuccEquivLocal : ℕ ≃ ℕ+ :=
  ⟨fun k ↦ ⟨k + 1, k.succ_pos⟩, fun n ↦ (n : ℕ) - 1, fun _ ↦ by simp,
    fun n ↦ Subtype.ext (Nat.sub_add_cancel n.pos)⟩
@[simp] private lemma coe_pnatSuccEquivLocal (k : ℕ) : (pnatSuccEquivLocal k : ℕ) = k + 1 := rfl
private lemma hasSum_pnat_rpow_neg_zeta_re {s : ℝ} (hs : 1 < s) :
    HasSum (fun n : ℕ+ ↦ ((n : ℕ) : ℝ) ^ (-s)) (riemannZeta (s : ℂ)).re := by
  rw [← pnatSuccEquivLocal.hasSum_iff]
  exact (TauCeti.hasSum_nat_add_one_rpow_neg_riemannZeta_re hs).congr_fun fun k ↦ by
    simp [Function.comp_apply]
private lemma one_le_riemannZeta_re_of_one_lt {s : ℝ} (hs : 1 < s) :
    1 ≤ (riemannZeta (s : ℂ)).re := by
  have hsum := hasSum_pnat_rpow_neg_zeta_re hs; rw [← hsum.tsum_eq]
  simpa using hsum.summable.sum_le_tsum ({(1 : ℕ+)} : Finset ℕ+)
    (fun n _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _)
private lemma log_pow_even_le_rpow (n : ℕ+) (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    (Real.log (n : ℕ)) ^ (2 * m) ≤ (((2 * m).factorial : ℝ) / ε ^ (2 * m)) * ((n : ℕ) : ℝ) ^ ε := by
  have hn_pos : (0 : ℝ) < (n : ℕ) := Nat.cast_pos.mpr n.pos
  have hx_nn : 0 ≤ ε * Real.log (n : ℕ) :=
    mul_nonneg hε.le (Real.log_nonneg (by exact_mod_cast n.pos))
  set x : ℝ := ε * Real.log (n : ℕ)
  have hterm : x ^ (2 * m) / ((2 * m).factorial : ℝ) ≤
      ∑ k ∈ Finset.range (2 * m + 1), x ^ k / (k.factorial : ℝ) :=
    Finset.single_le_sum (fun k _ ↦ div_nonneg (pow_nonneg hx_nn k) (Nat.cast_nonneg _))
      (Finset.mem_range.mpr (Nat.lt_succ_self (2 * m)))
  have hexp : ∑ k ∈ Finset.range (2 * m + 1), x ^ k / (k.factorial : ℝ) ≤ ((n : ℕ) : ℝ) ^ ε :=
    (Real.sum_le_exp_of_nonneg hx_nn (2 * m + 1)).trans_eq
      (by rw [Real.rpow_def_of_pos hn_pos, mul_comm])
  have hx_le : ε ^ (2 * m) * (Real.log (n : ℕ)) ^ (2 * m) / ((2 * m).factorial : ℝ) ≤
      ((n : ℕ) : ℝ) ^ ε := by simpa [x, mul_pow] using hterm.trans hexp
  rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos (2 * m)))] at hx_le
  rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hε (2 * m))]; linarith
private lemma logDirichletVec_term_sq_le (σ : ℝ) {ε : ℝ} (hε : 0 < ε) {d : ℕ}
    (α : Fin d → ℕ) (n : ℕ+) :
    (((n : ℕ) : ℝ) ^ (-σ) * ((Real.log (n : ℕ)) ^ multiDeg α / (multiFact α : ℝ))) ^ 2 ≤
      (((2 * multiDeg α).factorial : ℝ) / ((multiFact α : ℝ) ^ 2 * ε ^ (2 * multiDeg α))) *
        ((n : ℕ) : ℝ) ^ (-(2 * σ - ε)) := by
  set m := multiDeg α; have hn_pos : (0 : ℝ) < (n : ℕ) := Nat.cast_pos.mpr n.pos
  have hrpow : (((n : ℕ) : ℝ) ^ (-σ)) ^ 2 * ((n : ℕ) : ℝ) ^ ε =
      ((n : ℕ) : ℝ) ^ (-(2 * σ - ε)) := by
    rw [← Real.rpow_natCast (((n : ℕ) : ℝ) ^ (-σ)) 2, ← Real.rpow_mul hn_pos.le,
      ← Real.rpow_add hn_pos]; congr 1; push_cast; ring
  have hrew : (((n : ℕ) : ℝ) ^ (-σ) * ((Real.log (n : ℕ)) ^ m / (multiFact α : ℝ))) ^ 2 =
      (((n : ℕ) : ℝ) ^ (-σ)) ^ 2 / (multiFact α : ℝ) ^ 2 * (Real.log (n : ℕ)) ^ (2 * m) := by
    rw [mul_pow, div_pow, ← pow_mul, mul_comm m 2]; ring
  rw [hrew]
  calc (((n : ℕ) : ℝ) ^ (-σ)) ^ 2 / (multiFact α : ℝ) ^ 2 * (Real.log (n : ℕ)) ^ (2 * m)
      ≤ (((n : ℕ) : ℝ) ^ (-σ)) ^ 2 / (multiFact α : ℝ) ^ 2 *
          ((((2 * m).factorial : ℝ) / ε ^ (2 * m)) * ((n : ℕ) : ℝ) ^ ε) :=
        mul_le_mul_of_nonneg_left (log_pow_even_le_rpow n m hε) (by positivity)
    _ = (((2 * m).factorial : ℝ) / ((multiFact α : ℝ) ^ 2 * ε ^ (2 * m))) *
          ((((n : ℕ) : ℝ) ^ (-σ)) ^ 2 * ((n : ℕ) : ℝ) ^ ε) := by ring
    _ = (((2 * m).factorial : ℝ) / ((multiFact α : ℝ) ^ 2 * ε ^ (2 * m))) *
          ((n : ℕ) : ℝ) ^ (-(2 * σ - ε)) := by rw [hrpow]
/-- Logarithmic Dirichlet vector $u_\alpha \in \ell^2(\mathbb{N}^+)$ with entries
$(u_\alpha)_n = n^{-\sigma} (\log n)^{|\alpha|} / \alpha!$ for $\sigma > 1/2$. -/
noncomputable def logDirichletVec {d : ℕ} (σ : ℝ) (hσ : 1 / 2 < σ) (α : Fin d → ℕ) :
    lp (fun _ : ℕ+ ↦ ℂ) 2 :=
  ⟨fun n ↦ ((((n : ℕ) : ℝ) ^ (-σ) *
      ((Real.log (n : ℕ)) ^ multiDeg α / (multiFact α : ℝ)) : ℝ) : ℂ), by
    refine memℓp_gen ?_; set ε : ℝ := σ - 1 / 2; have hε0 : 0 < ε := sub_pos.mpr hσ
    have hsum := (hasSum_pnat_rpow_neg_zeta_re (by dsimp [ε]; linarith : 1 < 2 * σ - ε)).summable
    set K : ℝ := ((2 * multiDeg α).factorial : ℝ) / ((multiFact α : ℝ) ^ 2 * ε ^ (2 * multiDeg α))
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) (hsum.mul_left K)
    rw [show (2 : ℝ≥0∞).toReal = (2 : ℕ) by norm_num, Real.rpow_natCast, Complex.norm_real,
      Real.norm_eq_abs, sq_abs]
    exact logDirichletVec_term_sq_le σ hε0 α n⟩
/-- Coordinate formula for `logDirichletVec`. -/
@[simp, grind =] theorem logDirichletVec_apply {d : ℕ} (σ : ℝ) (hσ : 1 / 2 < σ) (α : Fin d → ℕ)
    (n : ℕ+) : (logDirichletVec σ hσ α) n = ((((n : ℕ) : ℝ) ^ (-σ) *
      ((Real.log (n : ℕ)) ^ multiDeg α / (multiFact α : ℝ)) : ℝ) : ℂ) := by rfl
private lemma norm_logDirichletVec_sq_le {d : ℕ} (σ : ℝ) (hσ : 1 / 2 < σ) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 2 * σ - 1) (α : Fin d → ℕ) :
    ‖logDirichletVec σ hσ α‖ ^ 2 ≤
      (((2 * multiDeg α).factorial : ℝ) / ((multiFact α : ℝ) ^ 2 * ε ^ (2 * multiDeg α))) *
        (riemannZeta ((2 * σ - ε : ℝ) : ℂ)).re := by
  have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by simp
  have h2eq : (2 : ℝ≥0∞).toReal = (2 : ℕ) := by norm_num
  have hnorm_tsum : ‖logDirichletVec σ hσ α‖ ^ 2 =
      ∑' n : ℕ+, ‖(logDirichletVec σ hσ α) n‖ ^ 2 := by
    simpa [h2eq] using lp.norm_rpow_eq_tsum h2 (logDirichletVec σ hσ α)
  have hsum_vec : Summable (fun n : ℕ+ ↦ ‖(logDirichletVec σ hσ α) n‖ ^ 2) := by
    simpa [h2eq] using (lp.memℓp (logDirichletVec σ hσ α)).summable h2
  have hsum_z := hasSum_pnat_rpow_neg_zeta_re (by linarith : 1 < 2 * σ - ε)
  set K : ℝ := ((2 * multiDeg α).factorial : ℝ) / ((multiFact α : ℝ) ^ 2 * ε ^ (2 * multiDeg α))
  rw [hnorm_tsum, ← hsum_z.tsum_eq, ← tsum_mul_left]
  refine Summable.tsum_le_tsum (fun n ↦ ?_) hsum_vec (hsum_z.summable.mul_left K)
  rw [logDirichletVec_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  exact logDirichletVec_term_sq_le σ hε0 α n
/-- Rank-one self-outer-product $u \otimes u : a \mapsto \langle u, a \rangle_{\mathbb{C}} u$. -/
noncomputable def rankOneSelf {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (u : E) : E →L[ℂ] E := (innerSL ℂ u).smulRight u
/-- Unfolding lemma for `rankOneSelf`. -/
theorem rankOneSelf_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (u : E) :
    rankOneSelf u = (innerSL ℂ u).smulRight u := by rfl
/-- Applying `rankOneSelf u` to `a` returns `⟪u, a⟫_ℂ • u`. -/
@[simp, grind =] theorem rankOneSelf_apply {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (u a : E) : rankOneSelf u a = ⟪u, a⟫_ℂ • u := by rfl
/-- The operator norm of the rank-one self-outer-product `rankOneSelf u` equals `‖u‖ ^ 2`. -/
theorem norm_rankOneSelf {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (u : E) :
    ‖rankOneSelf u‖ = ‖u‖ ^ 2 := by
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ (sq_nonneg ‖u‖) fun a ↦ ?_) ?_
  · rw [rankOneSelf_apply, norm_smul]
    calc ‖⟪u, a⟫_ℂ‖ * ‖u‖ ≤ (‖u‖ * ‖a‖) * ‖u‖ :=
          mul_le_mul_of_nonneg_right (norm_inner_le_norm u a) (norm_nonneg u)
      _ = ‖u‖ ^ 2 * ‖a‖ := by ring
  · rcases eq_or_ne u 0 with rfl | hu
    · simp
    · have hle := ContinuousLinearMap.le_opNorm (rankOneSelf u) u
      rw [rankOneSelf_apply, inner_self_eq_norm_sq_to_K, norm_smul, norm_pow, RCLike.norm_ofReal,
        abs_norm] at hle
      exact le_of_mul_le_mul_right hle (norm_pos_iff.mpr hu)

private lemma sum_sq_le_sq_sum_of_nonneg {ι : Type*} (s : Finset ι) (g : ι → ℝ)
    (hg : ∀ i ∈ s, 0 ≤ g i) : ∑ i ∈ s, (g i) ^ 2 ≤ (∑ i ∈ s, g i) ^ 2 := by
  calc ∑ i ∈ s, (g i) ^ 2
      ≤ ∑ i ∈ s, g i * (∑ j ∈ s, g j) := Finset.sum_le_sum fun i hi ↦ by
        rw [sq]; exact mul_le_mul_of_nonneg_left (Finset.single_le_sum hg hi) (hg i hi)
    _ = (∑ i ∈ s, g i) ^ 2 := by rw [← Finset.sum_mul, sq]
private lemma sum_multiDegFinset_div_multiFact {d : ℕ} (r : Fin d → ℝ) (m : ℕ) :
    ∑ α ∈ multiDegFinset d m, multiPow r α / (multiFact α : ℝ) =
      (∑ j, r j) ^ m / (m.factorial : ℝ) := by
  have hpow := sum_multiDeg_eq_pow r m
  have hset : Finset.filter (fun α : Fin d → ℕ ↦ multiDeg α = m)
      (Fintype.piFinset fun _ ↦ Finset.range (m + 1)) = multiDegFinset d m := by
    ext α; simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
      mem_multiDegFinset_iff, and_iff_right_iff_imp]; intro hm j
    have hj : α j ≤ ∑ i, α i := Finset.single_le_sum (fun i _ ↦ Nat.zero_le (α i)) (mem_univ j)
    rw [← multiDeg_def, hm] at hj; omega
  rw [hset] at hpow
  rw [eq_div_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)), hpow, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by field_simp
private lemma two_mul_factorial_div_sq_le_four_pow (m : ℕ) :
    ((2 * m).factorial : ℝ) / ((m.factorial : ℝ) ^ 2) ≤ (4 : ℝ) ^ m := by
  have hchoose_nat : (2 * m).choose m ≤ 4 ^ m := by
    have hle : (2 * m).choose m ≤ ∑ k ∈ Finset.range (2 * m + 1), (2 * m).choose k :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (by omega))
    rwa [Nat.sum_range_choose (2 * m), pow_mul] at hle
  have hfac_nat : (2 * m).choose m * m.factorial * m.factorial = (2 * m).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_mul_of_pos_left m two_pos)
    rwa [show 2 * m - m = m by omega] at h
  rw [div_le_iff₀ (pow_pos (Nat.cast_pos.mpr (Nat.factorial_pos m)) 2)]
  have hcast : ((2 * m).factorial : ℝ) = ((2 * m).choose m : ℝ) * (m.factorial : ℝ) ^ 2 := by
    rw [sq, ← mul_assoc]; exact_mod_cast hfac_nat.symm
  rw [hcast]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hchoose_nat) (sq_nonneg _)

/-- Homogeneous degree-$m$ bound for the squared norms of the scaled logarithmic Dirichlet vectors:
for $2 \sum_j r_j < \varepsilon < 2\sigma - 1$,
$\sum_{|\alpha| = m} \boldsymbol{r}^{2\alpha} \|u_\alpha\|^2 \le
\mathrm{Re}\,\zeta(2\sigma - \varepsilon)\,(4 R^2 / \varepsilon^2)^m$. -/
theorem sum_multiDegFinset_norm_rankOneSelf_le {d : ℕ} (σ : ℝ) (r : Fin d → ℝ)
    (hσ : 1 / 2 < σ) (hr0 : ∀ j, 0 ≤ r j) {ε : ℝ}
    (hε_low : 2 * (∑ j, r j) < ε) (hε_high : ε < 2 * σ - 1) (m : ℕ) :
    ∑ α ∈ multiDegFinset d m, multiPow r α ^ 2 * ‖logDirichletVec σ hσ α‖ ^ 2 ≤
      (riemannZeta ((2 * σ - ε : ℝ) : ℂ)).re * (4 * (∑ j, r j) ^ 2 / ε ^ 2) ^ m := by
  have hR_nn : 0 ≤ ∑ j, r j := Finset.sum_nonneg fun j _ ↦ hr0 j
  have hε0 : 0 < ε := by linarith
  have hz_pos : 0 ≤ (riemannZeta ((2 * σ - ε : ℝ) : ℂ)).re := by
    linarith [one_le_riemannZeta_re_of_one_lt (by linarith : 1 < 2 * σ - ε)]
  set Z : ℝ := (riemannZeta ((2 * σ - ε : ℝ) : ℂ)).re; set R : ℝ := ∑ j, r j
  have hpt : ∀ α ∈ multiDegFinset d m, multiPow r α ^ 2 * ‖logDirichletVec σ hσ α‖ ^ 2 ≤
      (Z * (((2 * m).factorial : ℝ) / ε ^ (2 * m))) *
        (multiPow r α / (multiFact α : ℝ)) ^ 2 := fun α hα ↦ by
    have hnorm := norm_logDirichletVec_sq_le σ hσ hε0 hε_high α
    rw [mem_multiDegFinset_iff.mp hα] at hnorm
    calc multiPow r α ^ 2 * ‖logDirichletVec σ hσ α‖ ^ 2
        ≤ multiPow r α ^ 2 *
            ((((2 * m).factorial : ℝ) / ((multiFact α : ℝ) ^ 2 * ε ^ (2 * m))) * Z) :=
          mul_le_mul_of_nonneg_left hnorm (sq_nonneg _)
      _ = (Z * (((2 * m).factorial : ℝ) / ε ^ (2 * m))) *
            (multiPow r α / (multiFact α : ℝ)) ^ 2 := by ring
  have hsum_sq : ∑ α ∈ multiDegFinset d m, (multiPow r α / (multiFact α : ℝ)) ^ 2 ≤
      R ^ (2 * m) / ((m.factorial : ℝ) ^ 2) :=
    (sum_sq_le_sq_sum_of_nonneg _ _ fun α _ ↦
      div_nonneg (multiPow_nonneg hr0 α) (Nat.cast_nonneg _)).trans_eq
      (by rw [sum_multiDegFinset_div_multiFact r m, div_pow, ← pow_mul, mul_comm m 2])
  calc ∑ α ∈ multiDegFinset d m, multiPow r α ^ 2 * ‖logDirichletVec σ hσ α‖ ^ 2
      ≤ (Z * (((2 * m).factorial : ℝ) / ε ^ (2 * m))) *
          ∑ α ∈ multiDegFinset d m, (multiPow r α / (multiFact α : ℝ)) ^ 2 := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum hpt
    _ ≤ (Z * (((2 * m).factorial : ℝ) / ε ^ (2 * m))) * (R ^ (2 * m) / ((m.factorial : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_left hsum_sq (by positivity)
    _ = Z * (((2 * m).factorial : ℝ) / ((m.factorial : ℝ) ^ 2)) * ((R ^ 2 / ε ^ 2) ^ m) := by
        rw [div_pow, ← pow_mul, ← pow_mul]; ring
    _ ≤ Z * (4 : ℝ) ^ m * ((R ^ 2 / ε ^ 2) ^ m) := by
        gcongr; exact two_mul_factorial_div_sq_le_four_pow m
    _ = Z * (4 * R ^ 2 / ε ^ 2) ^ m := by rw [mul_assoc, ← mul_pow]; ring_nf

private lemma norm_smul_rankOneSelf_logDirichletVec {d : ℕ} (σ : ℝ) (r : Fin d → ℝ)
    (hσ : 1 / 2 < σ) (α : Fin d → ℕ) :
    ‖(multiPow r α ^ 2 : ℝ) • rankOneSelf (logDirichletVec σ hσ α)‖ =
      multiPow r α ^ 2 * ‖logDirichletVec σ hσ α‖ ^ 2 := by
  rw [norm_smul, Real.norm_of_nonneg (sq_nonneg _), norm_rankOneSelf]

/-- Absolute operator-norm summability of the rank-one series
$\sum_{\alpha \in \mathbb{N}^d} \boldsymbol{r}^{2\alpha} (u_\alpha \otimes u_\alpha)$ when
$\sigma > 1/2$, $r_j \ge 0$, and $\sum_j r_j < \sigma - 1/2$. -/
theorem summable_norm_inputGramOp_rankOne {d : ℕ} (σ : ℝ) (r : Fin d → ℝ)
    (hσ : 1 / 2 < σ) (hr0 : ∀ j, 0 ≤ r j) (hr : ∑ j, r j < σ - 1 / 2) :
    Summable fun α : Fin d → ℕ ↦
      ‖(multiPow r α ^ 2 : ℝ) • rankOneSelf (logDirichletVec σ hσ α)‖ := by
  set R : ℝ := ∑ j, r j; have hR_nn : 0 ≤ R := Finset.sum_nonneg fun j _ ↦ hr0 j
  set ε : ℝ := (2 * R + (2 * σ - 1)) / 2
  have hε_low : 2 * R < ε := by change 2 * R < (2 * R + (2 * σ - 1)) / 2; linarith
  have hε_high : ε < 2 * σ - 1 := by change (2 * R + (2 * σ - 1)) / 2 < 2 * σ - 1; linarith
  have hε0 : 0 < ε := by linarith
  set Z : ℝ := (riemannZeta ((2 * σ - ε : ℝ) : ℂ)).re
  have hZ_nn : 0 ≤ Z := by
    linarith [one_le_riemannZeta_re_of_one_lt (by linarith : 1 < 2 * σ - ε)]
  set q : ℝ := 4 * R ^ 2 / ε ^ 2; have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := by
    rw [show q = (2 * R) ^ 2 / ε ^ 2 by dsimp [q]; ring, div_lt_one (pow_pos hε0 2)]
    exact pow_lt_pow_left₀ hε_low (by positivity) two_ne_zero
  have hgeom := hasSum_geometric_of_lt_one hq0 hq1
  refine summable_of_sum_le (fun _ ↦ norm_nonneg _) (c := Z * (1 - q)⁻¹) fun F ↦ ?_
  let M : ℕ := F.sup multiDeg
  have hsub : F ⊆ (Finset.range (M + 1)).biUnion (multiDegFinset d) := fun α hα ↦
    Finset.mem_biUnion.mpr ⟨multiDeg α,
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup hα)), mem_multiDegFinset_iff.mpr rfl⟩
  calc ∑ α ∈ F, ‖(multiPow r α ^ 2 : ℝ) • rankOneSelf (logDirichletVec σ hσ α)‖
      ≤ ∑ m ∈ Finset.range (M + 1), ∑ α ∈ multiDegFinset d m,
          ‖(multiPow r α ^ 2 : ℝ) • rankOneSelf (logDirichletVec σ hσ α)‖ := by
        rw [← Finset.sum_biUnion (fun _ _ _ _ hij ↦ Finset.disjoint_left.mpr fun _ hi hj ↦
          hij ((mem_multiDegFinset_iff.mp hi).symm.trans (mem_multiDegFinset_iff.mp hj)))]
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ norm_nonneg _
    _ = ∑ m ∈ Finset.range (M + 1),
          ∑ α ∈ multiDegFinset d m, multiPow r α ^ 2 * ‖logDirichletVec σ hσ α‖ ^ 2 :=
        Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun α _ ↦
          norm_smul_rankOneSelf_logDirichletVec σ r hσ α
    _ ≤ ∑ m ∈ Finset.range (M + 1), Z * q ^ m := Finset.sum_le_sum fun m _ ↦
        sum_multiDegFinset_norm_rankOneSelf_le σ r hσ hr0 hε_low hε_high m
    _ = Z * ∑ m ∈ Finset.range (M + 1), q ^ m := by rw [← Finset.mul_sum]
    _ ≤ Z * (1 - q)⁻¹ := mul_le_mul_of_nonneg_left
        (hgeom.tsum_eq ▸ hgeom.summable.sum_le_tsum _ fun _ _ ↦ pow_nonneg hq0 _) hZ_nn

private lemma coeffOp_apply_eq_inner_logDirichletVec {d : ℕ} (σ : ℝ) (r : Fin d → ℝ)
    (hσ : 1 / 2 < σ) (hr0 : ∀ j, 0 ≤ r j) (hr : ∑ j, r j ≤ σ - 1 / 2)
    (a : lp (fun _ : ℕ+ ↦ ℂ) 2) (α : Fin d → ℕ) :
    (coeffOp σ r hσ hr0 hr a) α =
      (((-1 : ℝ) ^ multiDeg α * multiPow r α : ℝ) : ℂ) * ⟪logDirichletVec σ hσ α, a⟫_ℂ := by
  rw [coeffOp_apply, lp.inner_eq_tsum, ← tsum_mul_left]; refine tsum_congr fun n ↦ ?_
  rw [RCLike.inner_apply, logDirichletVec_apply, conj_ofReal,
    show (n : ℂ) = (((n : ℕ) : ℝ) : ℂ) by norm_cast,
    ← ofReal_neg, ← ofReal_cpow (Nat.cast_nonneg _),
    show (-Real.log (n : ℕ)) ^ multiDeg α =
      (-1 : ℝ) ^ multiDeg α * (Real.log (n : ℕ)) ^ multiDeg α by rw [← mul_pow, neg_one_mul]]
  push_cast; ring

/-- Operator-norm series decomposition
$S_{\sigma, \boldsymbol{r}} = \sum_{\alpha \in \mathbb{N}^d} \boldsymbol{r}^{2\alpha}
(u_\alpha \otimes u_\alpha)$ as an unconditional `HasSum` in the Banach space of bounded operators
on $\ell^2(\mathbb{N}^+)$. -/
theorem hasSum_inputGramOp_rankOne {d : ℕ} (σ : ℝ) (r : Fin d → ℝ)
    (hσ : 1 / 2 < σ) (hr0 : ∀ j, 0 ≤ r j) (hr : ∑ j, r j < σ - 1 / 2) :
    HasSum (fun α : Fin d → ℕ ↦
      (multiPow r α ^ 2 : ℝ) • rankOneSelf (logDirichletVec σ hσ α))
      (inputGramOp σ r hσ hr0 hr.le) := by
  let f : (Fin d → ℕ) → (lp (fun _ : ℕ+ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ+ ↦ ℂ) 2) :=
    fun α ↦ (multiPow r α ^ 2 : ℝ) • rankOneSelf (logDirichletVec σ hσ α)
  obtain ⟨S', hS'⟩ := (summable_norm_inputGramOp_rankOne σ r hσ hr0 hr).of_norm
  suffices h_eq : S' = inputGramOp σ r hσ hr0 hr.le by rwa [← h_eq]
  refine ContinuousLinearMap.ext fun a ↦ ext_inner_left ℂ fun b ↦ ?_
  have hinn_S' : HasSum (fun α ↦ ⟪b, f α a⟫_ℂ) ⟪b, S' a⟫_ℂ :=
    (innerSL ℂ b).hasSum ((ContinuousLinearMap.apply ℂ (lp (fun _ : ℕ+ ↦ ℂ) 2) a).hasSum hS')
  have hinn_gram : HasSum (fun α : Fin d → ℕ ↦
      ⟪(coeffOp σ r hσ hr0 hr.le b) α, (coeffOp σ r hσ hr0 hr.le a) α⟫_ℂ)
      ⟪b, inputGramOp σ r hσ hr0 hr.le a⟫_ℂ := by
    rw [inputGramOp_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]
    exact lp.hasSum_inner (𝕜 := ℂ) (coeffOp σ r hσ hr0 hr.le b) (coeffOp σ r hσ hr0 hr.le a)
  refine hinn_S'.unique (hinn_gram.congr_fun fun α ↦ ?_)
  have hf_app : f α a = ((multiPow r α ^ 2 : ℝ) : ℂ) •
      (⟪logDirichletVec σ hσ α, a⟫_ℂ • logDirichletVec σ hσ α) := by
    dsimp only [f]; rw [smul_apply, rankOneSelf_apply]; rfl
  rw [hf_app, inner_smul_right, inner_smul_right,
    coeffOp_apply_eq_inner_logDirichletVec σ r hσ hr0 hr.le a α,
    coeffOp_apply_eq_inner_logDirichletVec σ r hσ hr0 hr.le b α, RCLike.inner_apply,
    map_mul, conj_ofReal, ← inner_conj_symm (𝕜 := ℂ) b (logDirichletVec σ hσ α)]
  have hsign : (-1 : ℂ) ^ multiDeg α * (-1 : ℂ) ^ multiDeg α = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  push_cast
  linear_combination (multiPow r α : ℂ) ^ 2 * ⟪logDirichletVec σ hσ α, a⟫_ℂ *
    conj ⟪logDirichletVec σ hσ α, b⟫_ℂ * hsign.symm

/-- `tsum` identity $S_{\sigma, \boldsymbol{r}} = \sum_{\alpha \in \mathbb{N}^d}
\boldsymbol{r}^{2\alpha} (u_\alpha \otimes u_\alpha)$ in operator norm. -/
theorem inputGramOp_eq_tsum {d : ℕ} (σ : ℝ) (r : Fin d → ℝ)
    (hσ : 1 / 2 < σ) (hr0 : ∀ j, 0 ≤ r j) (hr : ∑ j, r j < σ - 1 / 2) :
    inputGramOp σ r hσ hr0 hr.le =
      ∑' α : Fin d → ℕ, (multiPow r α ^ 2 : ℝ) • rankOneSelf (logDirichletVec σ hσ α) :=
  (hasSum_inputGramOp_rankOne σ r hσ hr0 hr).tsum_eq.symm

/-! ### 2. Degree-$|\alpha| \ge 2$ tail operator and $O(R^4)$ bound -/

/-- The tail operator $\sum_{|\alpha| \ge 2} \boldsymbol{r}^{2\alpha} (u_\alpha \otimes u_\alpha)$
on $\ell^2(\mathbb{N}^+)$ collecting all multi-indices of total degree at least $2$. -/
noncomputable def tailInputGramOp {d : ℕ} (σ : ℝ) (hσ : 1 / 2 < σ) (r : Fin d → ℝ) :
    lp (fun _ : ℕ+ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ+ ↦ ℂ) 2 :=
  ∑' α : {α : Fin d → ℕ // 2 ≤ multiDeg α},
    (multiPow r α.1 ^ 2 : ℝ) • rankOneSelf (logDirichletVec σ hσ α.1)

/-- Unfolding lemma for `tailInputGramOp`. -/
theorem tailInputGramOp_def {d : ℕ} (σ : ℝ) (hσ : 1 / 2 < σ) (r : Fin d → ℝ) :
    tailInputGramOp σ hσ r = ∑' α : {α : Fin d → ℕ // 2 ≤ multiDeg α},
      (multiPow r α.1 ^ 2 : ℝ) • rankOneSelf (logDirichletVec σ hσ α.1) := by rfl

private lemma geom_sum_shift_two_le {q : ℝ} (hq0 : 0 ≤ q) (hq4 : q ≤ 1 / 4) (N : ℕ) :
    ∑ k ∈ Finset.range N, q ^ (k + 2) ≤ (4 / 3 : ℝ) * q ^ 2 := by
  have htele : ∀ n : ℕ, (1 - q) * ∑ k ∈ Finset.range n, q ^ k = 1 - q ^ n := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, mul_add, ih, pow_succ]; ring
  have hsum_nn : 0 ≤ ∑ k ∈ Finset.range N, q ^ k :=
    Finset.sum_nonneg fun k _ ↦ pow_nonneg hq0 k
  have hle1 : (1 - q) * ∑ k ∈ Finset.range N, q ^ k ≤ 1 := by
    rw [htele N]; linarith [pow_nonneg hq0 N]
  have h34 : (3 / 4 : ℝ) * ∑ k ∈ Finset.range N, q ^ k ≤ 1 :=
    (mul_le_mul_of_nonneg_right (by linarith : (3 / 4 : ℝ) ≤ 1 - q) hsum_nn).trans hle1
  have hfac : ∑ k ∈ Finset.range N, q ^ (k + 2) = q ^ 2 * ∑ k ∈ Finset.range N, q ^ k := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by rw [pow_add, mul_comm]
  rw [hfac, mul_comm (4 / 3 : ℝ) (q ^ 2)]
  exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg q)

/-- Explicit uniform $O(R^4)$ operator-norm bound for `tailInputGramOp`: with
$\varepsilon = (2\sigma - 1)/2$ and $R_0 = \varepsilon / 4$, whenever $r_j \ge 0$ and
$\sum_j r_j \le R_0$,
$\|\mathrm{tailInputGramOp}\,\sigma\,h\sigma\,r\| \le
\frac{64}{3}\,\frac{\mathrm{Re}\,\zeta(2\sigma - \varepsilon)}{\varepsilon^4}\,(\sum_j r_j)^4$. -/
theorem norm_tailInputGramOp_le {d : ℕ} (σ : ℝ) (hσ : 1 / 2 < σ) (r : Fin d → ℝ)
    (hr0 : ∀ j, 0 ≤ r j) (hR : ∑ j, r j ≤ ((2 * σ - 1) / 2) / 4) :
    let ε := (2 * σ - 1) / 2
    ‖tailInputGramOp σ hσ r‖ ≤
      ((64 / 3) * (riemannZeta ((2 * σ - ε : ℝ) : ℂ)).re / ε ^ 4) * (∑ j, r j) ^ 4 := by
  intro ε; have hε_def : ε = (2 * σ - 1) / 2 := rfl
  have hε0 : 0 < ε := by linarith
  have hε_high : ε < 2 * σ - 1 := by linarith
  set R : ℝ := ∑ j, r j; have hR_def : R = ∑ j, r j := rfl
  have hR_nn : 0 ≤ R := Finset.sum_nonneg fun j _ ↦ hr0 j
  have hR_le : R ≤ ε / 4 := by linarith [hR]
  have hε_low : 2 * R < ε := by linarith
  have hr_lt : R < σ - 1 / 2 := by linarith
  have hsum_sub : Summable (fun α : {α : Fin d → ℕ // 2 ≤ multiDeg α} ↦
      ‖(multiPow r α.1 ^ 2 : ℝ) • rankOneSelf (logDirichletVec σ hσ α.1)‖) :=
    (summable_norm_inputGramOp_rankOne σ r hσ hr0 hr_lt).subtype _
  set Z : ℝ := (riemannZeta ((2 * σ - ε : ℝ) : ℂ)).re
  have hZ_nn : 0 ≤ Z := by
    linarith [one_le_riemannZeta_re_of_one_lt (by linarith : 1 < 2 * σ - ε)]
  set q : ℝ := 4 * R ^ 2 / ε ^ 2; have hq0 : 0 ≤ q := by positivity
  have hq4 : q ≤ 1 / 4 := by
    have hR_sq : R ^ 2 ≤ (ε / 4) ^ 2 := pow_le_pow_left₀ hR_nn hR_le 2
    rw [show q = 4 * R ^ 2 / ε ^ 2 from rfl, div_le_iff₀ (pow_pos hε0 2)]; linarith
  rw [tailInputGramOp_def]
  refine (norm_tsum_le_tsum_norm hsum_sub).trans (hsum_sub.tsum_le_of_sum_le fun F ↦ ?_)
  let F' : Finset (Fin d → ℕ) := F.map ⟨Subtype.val, Subtype.val_injective⟩
  let M : ℕ := F'.sup multiDeg
  have hsub : F' ⊆ (Finset.Ico 2 (M + 1)).biUnion (multiDegFinset d) := fun α hα ↦ by
    rcases Finset.mem_map.mp hα with ⟨⟨α, hα2⟩, _, rfl⟩
    exact Finset.mem_biUnion.mpr ⟨multiDeg α,
      Finset.mem_Ico.mpr ⟨hα2, Nat.lt_succ_of_le (Finset.le_sup hα)⟩,
      mem_multiDegFinset_iff.mpr rfl⟩
  have hIco_le : ∑ m ∈ Finset.Ico 2 (M + 1), q ^ m ≤ (4 / 3 : ℝ) * q ^ 2 := by
    have himg : Finset.Ico 2 (M + 1) ⊆ (Finset.range (M + 1)).image (fun k ↦ k + 2) := fun m hm ↦ by
      rcases Finset.mem_Ico.mp hm with ⟨hm2, hmM⟩
      exact Finset.mem_image.mpr ⟨m - 2, Finset.mem_range.mpr (by omega), by omega⟩
    exact ((Finset.sum_le_sum_of_subset_of_nonneg himg fun _ _ _ ↦ pow_nonneg hq0 _).trans_eq
      (Finset.sum_image fun _ _ _ _ h ↦ by omega)).trans (geom_sum_shift_two_le hq0 hq4 (M + 1))
  calc ∑ x ∈ F, ‖(multiPow r x.1 ^ 2 : ℝ) • rankOneSelf (logDirichletVec σ hσ x.1)‖
      = ∑ α ∈ F', ‖(multiPow r α ^ 2 : ℝ) • rankOneSelf (logDirichletVec σ hσ α)‖ := by simp [F']
    _ ≤ ∑ m ∈ Finset.Ico 2 (M + 1), ∑ α ∈ multiDegFinset d m,
          ‖(multiPow r α ^ 2 : ℝ) • rankOneSelf (logDirichletVec σ hσ α)‖ := by
        rw [← Finset.sum_biUnion (fun _ _ _ _ hij ↦ Finset.disjoint_left.mpr fun _ hi hj ↦
          hij ((mem_multiDegFinset_iff.mp hi).symm.trans (mem_multiDegFinset_iff.mp hj)))]
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ norm_nonneg _
    _ = ∑ m ∈ Finset.Ico 2 (M + 1),
          ∑ α ∈ multiDegFinset d m, multiPow r α ^ 2 * ‖logDirichletVec σ hσ α‖ ^ 2 :=
        Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun α _ ↦
          norm_smul_rankOneSelf_logDirichletVec σ r hσ α
    _ ≤ ∑ m ∈ Finset.Ico 2 (M + 1), Z * q ^ m := Finset.sum_le_sum fun m _ ↦
        sum_multiDegFinset_norm_rankOneSelf_le σ r hσ hr0 hε_low hε_high m
    _ = Z * ∑ m ∈ Finset.Ico 2 (M + 1), q ^ m := by rw [← Finset.mul_sum]
    _ ≤ Z * ((4 / 3 : ℝ) * q ^ 2) := mul_le_mul_of_nonneg_left hIco_le hZ_nn
    _ = ((64 / 3) * Z / ε ^ 4) * R ^ 4 := by dsimp [q]; field_simp [hε0.ne']; ring

/-- Uniform neighborhood bound for the degree-$|\alpha| \ge 2$ tail operator: with
$\varepsilon = (2\sigma - 1)/2$ and $R_0 = \varepsilon / 4$, there exists $C > 0$ such that
$\|\mathrm{tailInputGramOp}\,\sigma\,h\sigma\,r\| \le C (\sum_j r_j)^4$ for all nonnegative $r$
with $\sum_j r_j \le R_0$. -/
theorem exists_tailInputGramOp_bound {d : ℕ} (σ : ℝ) (hσ : 1 / 2 < σ) :
    let ε := (2 * σ - 1) / 2
    let R₀ := ε / 4
    ∃ C > 0, ∀ (r : Fin d → ℝ), (∀ j, 0 ≤ r j) → ∑ j, r j ≤ R₀ →
      ‖tailInputGramOp σ hσ r‖ ≤ C * (∑ j, r j) ^ 4 := by
  intro ε R₀; have hε_def : ε = (2 * σ - 1) / 2 := rfl
  have hε0 : 0 < ε := by linarith [hε_def]
  have hZ_pos : 0 < (riemannZeta ((2 * σ - ε : ℝ) : ℂ)).re := by
    linarith [one_le_riemannZeta_re_of_one_lt (by linarith [hε_def] : 1 < 2 * σ - ε)]
  exact ⟨(64 / 3) * (riemannZeta ((2 * σ - ε : ℝ) : ℂ)).re / ε ^ 4, by positivity,
    fun r hr0 hR ↦ norm_tailInputGramOp_le σ hσ r hr0 hR⟩

private lemma isBigO_pow_four_of_bound {d : ℕ} {E : Type*} [SeminormedAddCommGroup E]
    {g : (Fin d → ℝ) → E} (R₀ C : ℝ) (hR₀ : 0 < R₀)
    (hg : ∀ r : Fin d → ℝ, (∀ j, 0 ≤ r j) → ∑ j, r j ≤ R₀ → ‖g r‖ ≤ C * (∑ j, r j) ^ 4) :
    g =O[𝓝[Set.Ici 0] 0] (fun r : Fin d → ℝ ↦ (∑ j, r j) ^ 4) := by
  have hcont : Continuous (fun r : Fin d → ℝ ↦ ∑ j, r j) := by fun_prop
  have hev_R : ∀ᶠ r : Fin d → ℝ in 𝓝[Set.Ici 0] 0, ∑ j, r j < R₀ :=
    nhdsWithin_le_nhds (hcont.tendsto' 0 0 (by simp) (Iio_mem_nhds hR₀))
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [self_mem_nhdsWithin, hev_R] with r hr0 hrR
  rw [Real.norm_of_nonneg (pow_nonneg (Finset.sum_nonneg fun j _ ↦ hr0 j) 4)]
  exact hg r (fun j ↦ hr0 j) hrR.le
/-- Asymptotic $O(R^4)$ bound for `tailInputGramOp` on the nonnegative orthant as $r \to 0$. -/
theorem isBigO_tailInputGramOp_pow_four {d : ℕ} (σ : ℝ) (hσ : 1 / 2 < σ) :
    (fun r : Fin d → ℝ ↦ ‖tailInputGramOp σ hσ r‖)
      =O[𝓝[Set.Ici 0] 0] (fun r : Fin d → ℝ ↦ (∑ j, r j) ^ 4) := by
  obtain ⟨C, _, hC⟩ := exists_tailInputGramOp_bound (d := d) σ hσ
  refine isBigO_pow_four_of_bound (((2 * σ - 1) / 2) / 4) C (by linarith) fun r hr0 hR ↦ ?_
  rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hC r hr0 hR

/-! ### 3. Rank-two approximation and largest-eigenvalue expansion -/

/-- Degree-$0$ base Dirichlet vector $u_0 = (n^{-\sigma})_{n \ge 1} \in \ell^2(\mathbb{N}^+)$. -/
noncomputable def baseDirichletVec0 (σ : ℝ) (hσ : 1 / 2 < σ) : lp (fun _ : ℕ+ ↦ ℂ) 2 :=
  ⟨fun n ↦ ((((n : ℕ) : ℝ) ^ (-σ) : ℝ) : ℂ), memℓp_gen <|
    ((lp.memℓp (logDirichletVec (d := 1) σ hσ 0)).summable (by simp)).congr fun n ↦ by
      simp [multiDeg_zero, multiFact_zero]⟩
/-- Coordinate formula for `baseDirichletVec0`. -/
@[simp, grind =] theorem baseDirichletVec0_apply (σ : ℝ) (hσ : 1 / 2 < σ) (n : ℕ+) :
    (baseDirichletVec0 σ hσ) n = ((((n : ℕ) : ℝ) ^ (-σ) : ℝ) : ℂ) := by rfl
/-- Degree-$1$ base vector $u_1 = ((\log n)\,n^{-\sigma})_{n \ge 1} \in \ell^2(\mathbb{N}^+)$. -/
noncomputable def baseDirichletVec1 (σ : ℝ) (hσ : 1 / 2 < σ) : lp (fun _ : ℕ+ ↦ ℂ) 2 :=
  ⟨fun n ↦ ((((n : ℕ) : ℝ) ^ (-σ) * Real.log (n : ℕ) : ℝ) : ℂ), memℓp_gen <|
    ((lp.memℓp (logDirichletVec (d := 1) σ hσ (Pi.single 0 1))).summable (by simp)).congr
      fun n ↦ by simp [multiDeg_single, multiFact_single]⟩
/-- Coordinate formula for `baseDirichletVec1`. -/
@[simp, grind =] theorem baseDirichletVec1_apply (σ : ℝ) (hσ : 1 / 2 < σ) (n : ℕ+) :
    (baseDirichletVec1 σ hσ) n = ((((n : ℕ) : ℝ) ^ (-σ) * Real.log (n : ℕ) : ℝ) : ℂ) := by rfl
/-- For the zero multi-index, `logDirichletVec σ hσ 0` equals `baseDirichletVec0 σ hσ`. -/
@[simp] theorem logDirichletVec_zero {d : ℕ} (σ : ℝ) (hσ : 1 / 2 < σ) :
    logDirichletVec σ hσ (0 : Fin d → ℕ) = baseDirichletVec0 σ hσ := by
  ext n; simp [multiDeg_zero, multiFact_zero]
/-- For `Pi.single j 1`, `logDirichletVec` equals `baseDirichletVec1`. -/
@[simp] theorem logDirichletVec_single_one {d : ℕ} (σ : ℝ) (hσ : 1 / 2 < σ) (j : Fin d) :
    logDirichletVec σ hσ (Pi.single j 1) = baseDirichletVec1 σ hσ := by
  ext n; simp [multiDeg_single, multiFact_single]
/-- Rank-two operator $S_{\sigma, \boldsymbol{r}}^{(2)} = (u_0 \otimes u_0) + Q (u_1 \otimes u_1)$
on $\ell^2(\mathbb{N}^+)$ parametrized by $Q \in \mathbb{R}$. -/
noncomputable def rankTwoApproxOp (σ : ℝ) (hσ : 1 / 2 < σ) (Q : ℝ) :
    lp (fun _ : ℕ+ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ+ ↦ ℂ) 2 :=
  rankOneSelf (baseDirichletVec0 σ hσ) + Q • rankOneSelf (baseDirichletVec1 σ hσ)
/-- Unfolding lemma for `rankTwoApproxOp`. -/
theorem rankTwoApproxOp_def (σ : ℝ) (hσ : 1 / 2 < σ) (Q : ℝ) : rankTwoApproxOp σ hσ Q =
    rankOneSelf (baseDirichletVec0 σ hσ) + Q • rankOneSelf (baseDirichletVec1 σ hσ) := by rfl
/-- Pointwise evaluation of `rankTwoApproxOp`. -/
@[simp, grind =] theorem rankTwoApproxOp_apply (σ : ℝ) (hσ : 1 / 2 < σ) (Q : ℝ)
    (a : lp (fun _ : ℕ+ ↦ ℂ) 2) : rankTwoApproxOp σ hσ Q a =
      ⟪baseDirichletVec0 σ hσ, a⟫_ℂ • baseDirichletVec0 σ hσ +
        Q • (⟪baseDirichletVec1 σ hσ, a⟫_ℂ • baseDirichletVec1 σ hσ) := by rfl

/-- Decomposition of `inputGramOp` into its degree-$\le 1$ rank-two part
`rankTwoApproxOp σ hσ (∑ j, r j ^ 2)` plus the degree-$\ge 2$ tail `tailInputGramOp σ hσ r`. -/
theorem inputGramOp_eq_rankTwoApproxOp_add_tailInputGramOp {d : ℕ} (σ : ℝ) (r : Fin d → ℝ)
    (hσ : 1 / 2 < σ) (hr0 : ∀ j, 0 ≤ r j) (hr : ∑ j, r j < σ - 1 / 2) :
    inputGramOp σ r hσ hr0 hr.le =
      rankTwoApproxOp σ hσ (∑ j, r j ^ 2) + tailInputGramOp σ hσ r := by
  let f : (Fin d → ℕ) → (lp (fun _ : ℕ+ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ+ ↦ ℂ) 2) :=
    fun α ↦ (multiPow r α ^ 2 : ℝ) • rankOneSelf (logDirichletVec σ hσ α)
  have hf_sum : Summable f := (summable_norm_inputGramOp_rankOne σ r hσ hr0 hr).of_norm
  let F₀₁ : Finset (Fin d → ℕ) := multiDegFinset d 0 ∪ multiDegFinset d 1
  have hmem_F₀₁ : ∀ α : Fin d → ℕ, α ∉ F₀₁ ↔ 2 ≤ multiDeg α := fun α ↦ by
    simp only [F₀₁, Finset.mem_union, mem_multiDegFinset_iff]; omega
  rw [inputGramOp_eq_tsum σ r hσ hr0 hr, ← hf_sum.sum_add_tsum_compl (s := F₀₁)]
  congr 1
  · have hdisj : Disjoint (multiDegFinset d 0) (multiDegFinset d 1) :=
      Finset.disjoint_left.mpr fun α h0 h1 ↦ by
        have h01 := (mem_multiDegFinset_iff.mp h0).symm.trans (mem_multiDegFinset_iff.mp h1)
        omega
    have h0set : multiDegFinset d 0 = {0} := by
      ext α; simp only [mem_multiDegFinset_iff, Finset.mem_singleton, multiDeg_def,
        Finset.sum_eq_zero_iff, Finset.mem_univ, forall_true_left]
      exact ⟨fun h ↦ funext h, fun h j ↦ by rw [h]; rfl⟩
    have h1set : multiDegFinset d 1 = Finset.univ.image (fun j : Fin d ↦ Pi.single j 1) := by
      ext α; simp only [mem_multiDegFinset_iff, Finset.mem_image, Finset.mem_univ, true_and]
      refine ⟨fun h1 ↦ ?_, fun ⟨j, hj⟩ ↦ hj ▸ multiDeg_single j 1⟩
      have hex : ∃ j, α j ≠ 0 := by by_contra! hall; rw [multiDeg_def] at h1; simp [hall] at h1
      rcases hex with ⟨j, _⟩; refine ⟨j, ?_⟩
      have hsum := Finset.add_sum_erase Finset.univ α (Finset.mem_univ j)
      rw [← multiDeg_def, h1] at hsum; have hj1 : α j = 1 := by omega
      have hall0 := Finset.sum_eq_zero_iff.mp (by omega : ∑ i ∈ Finset.univ.erase j, α i = 0)
      ext i; rcases eq_or_ne i j with rfl | hij
      · simp [hj1]
      · rw [Pi.single_eq_of_ne hij, hall0 i (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩)]
    rw [Finset.sum_union hdisj, h0set, Finset.sum_singleton, h1set,
      Finset.sum_image (fun j₁ _ j₂ _ h ↦ by
        by_contra hne; simpa [Pi.single_eq_of_ne hne] using congrFun h j₁)]
    have hpow1 : ∀ j : Fin d, multiPow r (Pi.single j 1) = r j := fun j ↦ by
      rw [multiPow_def, Finset.prod_eq_single j
        (fun i _ hij ↦ by simp [Pi.single_eq_of_ne hij]) (by simp)]; simp
    simp only [f, multiPow_zero, one_pow, one_smul, logDirichletVec_zero, hpow1,
      logDirichletVec_single_one, ← Finset.sum_smul, rankTwoApproxOp_def]
  · rw [tailInputGramOp_def]
    let e : {α : Fin d → ℕ // α ∈ (↑F₀₁ : Set (Fin d → ℕ))ᶜ} ≃
        {α : Fin d → ℕ // 2 ≤ multiDeg α} :=
      Equiv.subtypeEquivRight fun α ↦ by simp only [Set.mem_compl_iff, Finset.mem_coe, hmem_F₀₁]
    exact e.tsum_eq fun x ↦ f x.1

private lemma iteratedDeriv_riemannZeta_two_mul_eq_ofReal (m : ℕ) {σ : ℝ} (hσ : 1 / 2 < σ) :
    iteratedDeriv m riemannZeta (2 * (σ : ℂ)) =
      ((∑' n : ℕ+, (-Real.log (n : ℕ)) ^ m * ((n : ℕ) : ℝ) ^ (-2 * σ) : ℝ) : ℂ) := by
  have h2σ : 1 < (2 * (σ : ℂ)).re := by simp; linarith
  rw [iteratedDeriv_riemannZeta_eq_tsum m h2σ, ofReal_tsum]; refine tsum_congr fun n ↦ ?_
  rw [← natCast_log, show (n : ℂ) = (((n : ℕ) : ℝ) : ℂ) by norm_cast,
    show -(2 * (σ : ℂ)) = ((-2 * σ : ℝ) : ℂ) by push_cast; ring,
    ← ofReal_cpow (Nat.cast_nonneg _)]
  push_cast; rfl
private lemma iteratedDeriv_riemannZeta_two_mul_im (m : ℕ) {σ : ℝ} (hσ : 1 / 2 < σ) :
    (iteratedDeriv m riemannZeta (2 * (σ : ℂ))).im = 0 := by
  rw [iteratedDeriv_riemannZeta_two_mul_eq_ofReal m hσ, ofReal_im]
private lemma ofReal_riemannZeta_two_mul_re {σ : ℝ} (hσ : 1 / 2 < σ) :
    ((riemannZeta (2 * (σ : ℂ))).re : ℂ) = riemannZeta (2 * (σ : ℂ)) := by
  have him := iteratedDeriv_riemannZeta_two_mul_im 0 hσ; rw [iteratedDeriv_zero] at him
  exact Complex.ext rfl him.symm
private lemma ofReal_deriv_riemannZeta_two_mul_re {σ : ℝ} (hσ : 1 / 2 < σ) :
    ((deriv riemannZeta (2 * (σ : ℂ))).re : ℂ) = deriv riemannZeta (2 * (σ : ℂ)) := by
  have him := iteratedDeriv_riemannZeta_two_mul_im 1 hσ; rw [iteratedDeriv_one] at him
  exact Complex.ext rfl him.symm
private lemma inner_baseDirichletVec (σ : ℝ) (hσ : 1 / 2 < σ) :
    ⟪baseDirichletVec0 σ hσ, baseDirichletVec0 σ hσ⟫_ℂ =
        ((riemannZeta (2 * (σ : ℂ))).re : ℂ) ∧
      ⟪baseDirichletVec1 σ hσ, baseDirichletVec0 σ hσ⟫_ℂ =
        ((-(deriv riemannZeta (2 * (σ : ℂ))).re : ℝ) : ℂ) ∧
      ⟪baseDirichletVec0 σ hσ, baseDirichletVec1 σ hσ⟫_ℂ =
        ((-(deriv riemannZeta (2 * (σ : ℂ))).re : ℝ) : ℂ) ∧
      ⟪baseDirichletVec1 σ hσ, baseDirichletVec1 σ hσ⟫_ℂ =
        ((iteratedDeriv 2 riemannZeta (2 * (σ : ℂ))).re : ℂ) := by
  have hrpow : ∀ n : ℕ+, ((n : ℕ) : ℝ) ^ (-σ) * ((n : ℕ) : ℝ) ^ (-σ) =
      ((n : ℕ) : ℝ) ^ (-2 * σ) := fun n ↦ by
    rw [← Real.rpow_add (Nat.cast_pos.mpr n.pos)]; congr 1; ring
  have h0_re : (riemannZeta (2 * (σ : ℂ))).re =
      ∑' n : ℕ+, (-Real.log (n : ℕ)) ^ 0 * ((n : ℕ) : ℝ) ^ (-2 * σ) := by
    have h0 := iteratedDeriv_riemannZeta_two_mul_eq_ofReal 0 hσ
    rw [iteratedDeriv_zero] at h0; rw [h0, ofReal_re]
  have h1_re : -(deriv riemannZeta (2 * (σ : ℂ))).re =
      ∑' n : ℕ+, Real.log (n : ℕ) * ((n : ℕ) : ℝ) ^ (-2 * σ) := by
    have h1 := iteratedDeriv_riemannZeta_two_mul_eq_ofReal 1 hσ; rw [iteratedDeriv_one] at h1
    rw [h1, ofReal_re, ← tsum_neg]; exact tsum_congr fun n ↦ by simp
  have h2_re : (iteratedDeriv 2 riemannZeta (2 * (σ : ℂ))).re =
      ∑' n : ℕ+, (-Real.log (n : ℕ)) ^ 2 * ((n : ℕ) : ℝ) ^ (-2 * σ) := by
    rw [iteratedDeriv_riemannZeta_two_mul_eq_ofReal 2 hσ, ofReal_re]
  have hu10 : ⟪baseDirichletVec1 σ hσ, baseDirichletVec0 σ hσ⟫_ℂ =
      ((-(deriv riemannZeta (2 * (σ : ℂ))).re : ℝ) : ℂ) := by
    rw [lp.inner_eq_tsum, h1_re, ofReal_tsum]; refine tsum_congr fun n ↦ ?_
    rw [RCLike.inner_apply, baseDirichletVec0_apply, baseDirichletVec1_apply, conj_ofReal,
      ← ofReal_mul]; congr 1; linear_combination Real.log (n : ℕ) * hrpow n
  refine ⟨?_, hu10, ?_, ?_⟩
  · rw [lp.inner_eq_tsum, h0_re, ofReal_tsum]; refine tsum_congr fun n ↦ ?_
    rw [RCLike.inner_apply, baseDirichletVec0_apply, conj_ofReal, ← ofReal_mul]
    congr 1; simp [hrpow n]
  · rw [← inner_conj_symm, hu10, conj_ofReal]
  · rw [lp.inner_eq_tsum, h2_re, ofReal_tsum]; refine tsum_congr fun n ↦ ?_
    rw [RCLike.inner_apply, baseDirichletVec1_apply, conj_ofReal, ← ofReal_mul]
    congr 1; linear_combination (Real.log (n : ℕ)) ^ 2 * hrpow n
private lemma neg_deriv_riemannZeta_two_mul_re_pos {σ : ℝ} (hσ : 1 / 2 < σ) :
    0 < -(deriv riemannZeta (2 * (σ : ℂ))).re := by
  have h1 := iteratedDeriv_riemannZeta_two_mul_eq_ofReal 1 hσ; rw [iteratedDeriv_one] at h1
  have hre : -(deriv riemannZeta (2 * (σ : ℂ))).re =
      ∑' n : ℕ+, Real.log (n : ℕ) * ((n : ℕ) : ℝ) ^ (-2 * σ) := by
    rw [h1, ofReal_re, ← tsum_neg]; exact tsum_congr fun n ↦ by simp
  have hsum : Summable (fun n : ℕ+ ↦ Real.log (n : ℕ) * ((n : ℕ) : ℝ) ^ (-2 * σ)) := by
    have hnorm : Summable (fun n : ℕ+ ↦ ‖(baseDirichletVec1 σ hσ) n‖ *
        ‖(baseDirichletVec0 σ hσ) n‖) :=
      (lp.summable_inner (𝕜 := ℂ) (baseDirichletVec1 σ hσ)
        (baseDirichletVec0 σ hσ)).norm.congr fun n ↦ by simp [RCLike.inner_apply, mul_comm]
    refine hnorm.congr fun n ↦ ?_
    have hlog_nn : 0 ≤ Real.log (n : ℕ) := Real.log_nonneg (by exact_mod_cast n.pos)
    rw [baseDirichletVec1_apply, baseDirichletVec0_apply, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) hlog_nn),
      Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
    have hrp : ((n : ℕ) : ℝ) ^ (-σ) * ((n : ℕ) : ℝ) ^ (-σ) = ((n : ℕ) : ℝ) ^ (-2 * σ) := by
      rw [← Real.rpow_add (Nat.cast_pos.mpr n.pos)]; congr 1; ring
    linear_combination Real.log (n : ℕ) * hrp
  rw [hre]
  have hle := hsum.sum_le_tsum ({(2 : ℕ+)} : Finset ℕ+) fun n _ ↦
    mul_nonneg (Real.log_nonneg (by exact_mod_cast n.pos)) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  rw [Finset.sum_singleton] at hle
  exact (mul_pos (Real.log_pos (by norm_num)) (Real.rpow_pos_of_pos (by norm_num) _)).trans_le hle
private noncomputable def stdBasis2_0 : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, 0]
private noncomputable def stdBasis2_1 : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![0, 1]
private noncomputable def rankTwoFactorOp (σ : ℝ) (hσ : 1 / 2 < σ) (Q : ℝ) :
    EuclideanSpace ℂ (Fin 2) →L[ℂ] lp (fun _ : ℕ+ ↦ ℂ) 2 :=
  (innerSL ℂ stdBasis2_0).smulRight (baseDirichletVec0 σ hσ) +
    (Real.sqrt Q : ℂ) • (innerSL ℂ stdBasis2_1).smulRight (baseDirichletVec1 σ hσ)
private lemma rankTwoFactorOp_apply (σ : ℝ) (hσ : 1 / 2 < σ) (Q : ℝ)
    (ξ : EuclideanSpace ℂ (Fin 2)) : rankTwoFactorOp σ hσ Q ξ =
      ξ 0 • baseDirichletVec0 σ hσ + ((Real.sqrt Q : ℂ) * ξ 1) • baseDirichletVec1 σ hσ := by
  have hi0 : ⟪stdBasis2_0, ξ⟫_ℂ = ξ 0 := by simp [stdBasis2_0, PiLp.inner_apply, Fin.sum_univ_two]
  have hi1 : ⟪stdBasis2_1, ξ⟫_ℂ = ξ 1 := by simp [stdBasis2_1, PiLp.inner_apply, Fin.sum_univ_two]
  rw [rankTwoFactorOp, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, innerSL_apply_apply, hi0, hi1,
    mul_smul]
private lemma rankTwoFactorOp_adjoint_apply (σ : ℝ) (hσ : 1 / 2 < σ) (Q : ℝ)
    (a : lp (fun _ : ℕ+ ↦ ℂ) 2) : (rankTwoFactorOp σ hσ Q).adjoint a =
      ⟪baseDirichletVec0 σ hσ, a⟫_ℂ • stdBasis2_0 +
        ((Real.sqrt Q : ℂ) * ⟪baseDirichletVec1 σ hσ, a⟫_ℂ) • stdBasis2_1 := by
  let L : lp (fun _ : ℕ+ ↦ ℂ) 2 →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
    (innerSL ℂ (baseDirichletVec0 σ hσ)).smulRight stdBasis2_0 +
      (Real.sqrt Q : ℂ) • (innerSL ℂ (baseDirichletVec1 σ hσ)).smulRight stdBasis2_1
  have hadj : (rankTwoFactorOp σ hσ Q).adjoint = L := by
    symm; rw [ContinuousLinearMap.eq_adjoint_iff]; intro b ξ
    have hi0 : ⟪stdBasis2_0, ξ⟫_ℂ = ξ 0 := by simp [stdBasis2_0, PiLp.inner_apply, Fin.sum_univ_two]
    have hi1 : ⟪stdBasis2_1, ξ⟫_ℂ = ξ 1 := by simp [stdBasis2_1, PiLp.inner_apply, Fin.sum_univ_two]
    simp only [L, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
      rankTwoFactorOp_apply, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      hi0, hi1, conj_ofReal, inner_conj_symm]; ring
  rw [hadj, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, innerSL_apply_apply, mul_smul]
private lemma rankTwoApproxOp_eq_comp_adjoint (σ : ℝ) (hσ : 1 / 2 < σ) {Q : ℝ} (hQ : 0 ≤ Q) :
    rankTwoApproxOp σ hσ Q =
      (rankTwoFactorOp σ hσ Q).comp (rankTwoFactorOp σ hσ Q).adjoint := by
  ext a
  rw [ContinuousLinearMap.comp_apply, rankTwoFactorOp_adjoint_apply, rankTwoFactorOp_apply,
    rankTwoApproxOp_apply]
  have hc0 : (⟪baseDirichletVec0 σ hσ, a⟫_ℂ • stdBasis2_0 +
      ((Real.sqrt Q : ℂ) * ⟪baseDirichletVec1 σ hσ, a⟫_ℂ) • stdBasis2_1) 0 =
      ⟪baseDirichletVec0 σ hσ, a⟫_ℂ := by simp [stdBasis2_0, stdBasis2_1]
  have hc1 : (⟪baseDirichletVec0 σ hσ, a⟫_ℂ • stdBasis2_0 +
      ((Real.sqrt Q : ℂ) * ⟪baseDirichletVec1 σ hσ, a⟫_ℂ) • stdBasis2_1) 1 =
      (Real.sqrt Q : ℂ) * ⟪baseDirichletVec1 σ hσ, a⟫_ℂ := by simp [stdBasis2_0, stdBasis2_1]
  rw [hc0, hc1, ← mul_assoc, ← ofReal_mul, Real.mul_self_sqrt hQ, mul_smul]; rfl

/-- Exact largest-eigenvalue formula for the operator norm of `rankTwoApproxOp σ hσ Q` ($Q \ge 0$):
$\|S_{\sigma, \boldsymbol{r}}^{(2)}\| = (A + Q C + \sqrt{(A - Q C)^2 + 4 Q B_1^2}) / 2$ where
$A = \mathrm{Re}\,\zeta(2\sigma)$, $B_1 = -\mathrm{Re}\,\zeta'(2\sigma)$, and
$C = \mathrm{Re}\,\zeta''(2\sigma)$. -/
theorem norm_rankTwoApproxOp_eq (σ : ℝ) (hσ : 1 / 2 < σ) {Q : ℝ} (hQ : 0 ≤ Q) :
    let A := (riemannZeta (2 * (σ : ℂ))).re
    let B₁ := -(deriv riemannZeta (2 * (σ : ℂ))).re
    let C := (iteratedDeriv 2 riemannZeta (2 * (σ : ℂ))).re
    ‖rankTwoApproxOp σ hσ Q‖ =
      (A + Q * C + Real.sqrt ((A - Q * C) ^ 2 + 4 * Q * B₁ ^ 2)) / 2 := by
  intro A B₁ C; set B := rankTwoFactorOp σ hσ Q
  have hnorm_B : ‖rankTwoApproxOp σ hσ Q‖ = ‖B‖ ^ 2 := by
    rw [rankTwoApproxOp_eq_comp_adjoint σ hσ hQ]
    calc ‖B.comp B.adjoint‖
        = ‖B.adjoint.adjoint.comp B.adjoint‖ := by rw [ContinuousLinearMap.adjoint_adjoint]
      _ = ‖B.adjoint‖ * ‖B.adjoint‖ := ContinuousLinearMap.norm_adjoint_comp_self B.adjoint
      _ = ‖B‖ ^ 2 := by rw [LinearIsometryEquiv.norm_map, sq]
  rw [hnorm_B]; obtain ⟨hu00, hu10, hu01, hu11⟩ := inner_baseDirichletVec σ hσ
  change ⟪baseDirichletVec0 σ hσ, baseDirichletVec0 σ hσ⟫_ℂ = (A : ℂ) at hu00
  change ⟪baseDirichletVec1 σ hσ, baseDirichletVec0 σ hσ⟫_ℂ = (B₁ : ℂ) at hu10
  change ⟪baseDirichletVec0 σ hσ, baseDirichletVec1 σ hσ⟫_ℂ = (B₁ : ℂ) at hu01
  change ⟪baseDirichletVec1 σ hσ, baseDirichletVec1 σ hσ⟫_ℂ = (C : ℂ) at hu11
  have hA_pos : 0 < A := by
    have h1 := one_le_riemannZeta_re_of_one_lt (by linarith : 1 < 2 * σ)
    rw [show ((2 * σ : ℝ) : ℂ) = 2 * (σ : ℂ) by push_cast; rfl] at h1; linarith
  have hB₁_pos : 0 < B₁ := neg_deriv_riemannZeta_two_mul_re_pos hσ
  set q : ℝ := Real.sqrt Q; have hq_nn : 0 ≤ q := Real.sqrt_nonneg Q
  have hq_sq : q ^ 2 = Q := Real.sq_sqrt hQ
  have hD_sq_pos : 0 < (A - Q * C) ^ 2 + 4 * Q * B₁ ^ 2 := by
    rcases eq_or_lt_of_le hQ with hQ0 | hQ_pos
    · rw [← hQ0]; ring_nf; positivity
    · have h4 : 0 < 4 * Q * B₁ ^ 2 := by positivity
      linarith [sq_nonneg (A - Q * C)]
  set D : ℝ := Real.sqrt ((A - Q * C) ^ 2 + 4 * Q * B₁ ^ 2)
  have hD_pos : 0 < D := Real.sqrt_pos.mpr hD_sq_pos
  have hD_sq : D ^ 2 = (A - Q * C) ^ 2 + 4 * Q * B₁ ^ 2 := Real.sq_sqrt hD_sq_pos.le
  set lam : ℝ := (A + Q * C + D) / 2; have hlam_def : lam = (A + Q * C + D) / 2 := rfl
  have habs_le_D : |A - Q * C| ≤ D := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [mul_nonneg hQ (sq_nonneg B₁)])
  have hlam_sub_A : 0 ≤ lam - A := by linarith [le_of_abs_le habs_le_D, hlam_def]
  have hlam_sub_QC : 0 ≤ lam - Q * C := by linarith [neg_le_of_abs_le habs_le_D, hlam_def]
  have hlam_pos : 0 < lam := by linarith
  have hprod_lam : (lam - A) * (lam - Q * C) = (q * B₁) ^ 2 := by
    have h1 : (lam - A) * (lam - Q * C) = (D ^ 2 - (A - Q * C) ^ 2) / 4 := by rw [hlam_def]; ring
    rw [h1, hD_sq, mul_pow, hq_sq]; ring
  have hsqrt_prod : Real.sqrt (lam - A) * Real.sqrt (lam - Q * C) = q * B₁ := by
    rw [← Real.sqrt_mul hlam_sub_A, hprod_lam, Real.sqrt_sq (mul_nonneg hq_nn hB₁_pos.le)]
  have hquad : ∀ ξ : EuclideanSpace ℂ (Fin 2), ‖B ξ‖ ^ 2 =
      A * ‖ξ 0‖ ^ 2 + 2 * (q * B₁) * (conj (ξ 0) * ξ 1).re + Q * C * ‖ξ 1‖ ^ 2 := fun ξ ↦ by
    have hinner : ⟪B ξ, B ξ⟫_ℂ = (A : ℂ) * (conj (ξ 0) * ξ 0) +
        ((q * B₁ : ℝ) : ℂ) * (conj (ξ 0) * ξ 1 + conj (ξ 1) * ξ 0) +
        ((Q * C : ℝ) : ℂ) * (conj (ξ 1) * ξ 1) := by
      rw [rankTwoFactorOp_apply]
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        hu00, hu10, hu01, hu11, map_mul, conj_ofReal]
      have hq2c : (q : ℂ) ^ 2 = (Q : ℂ) := by exact_mod_cast hq_sq
      push_cast; linear_combination (C : ℂ) * conj (ξ 1) * ξ 1 * hq2c
    have hre_eq : ‖B ξ‖ ^ 2 = (⟪B ξ, B ξ⟫_ℂ).re := norm_sq_eq_re_inner (𝕜 := ℂ) (B ξ)
    have hn0 : (conj (ξ 0) * ξ 0).re = ‖ξ 0‖ ^ 2 := by
      rw [mul_comm, Complex.mul_conj, ofReal_re, Complex.normSq_eq_norm_sq]
    have hn1 : (conj (ξ 1) * ξ 1).re = ‖ξ 1‖ ^ 2 := by
      rw [mul_comm, Complex.mul_conj, ofReal_re, Complex.normSq_eq_norm_sq]
    have hsymm : (conj (ξ 1) * ξ 0).re = (conj (ξ 0) * ξ 1).re := by
      have hc : conj (conj (ξ 0) * ξ 1) = conj (ξ 1) * ξ 0 := by simp [mul_comm]
      rw [← hc, conj_re]
    rw [hre_eq, hinner, add_re, add_re, re_ofReal_mul, re_ofReal_mul, re_ofReal_mul, add_re,
      hn0, hn1, hsymm]; ring
  refine le_antisymm ?_ ?_
  · have hop : ‖B‖ ≤ Real.sqrt lam :=
      ContinuousLinearMap.opNorm_le_bound B (Real.sqrt_nonneg lam) fun ξ ↦ by
        have hre_le : (conj (ξ 0) * ξ 1).re ≤ ‖ξ 0‖ * ‖ξ 1‖ :=
          (Complex.re_le_norm _).trans_eq (by rw [norm_mul, RCLike.norm_conj])
        have hid : lam * (‖ξ 0‖ ^ 2 + ‖ξ 1‖ ^ 2) -
            (A * ‖ξ 0‖ ^ 2 + 2 * (q * B₁) * (‖ξ 0‖ * ‖ξ 1‖) + Q * C * ‖ξ 1‖ ^ 2) =
            (Real.sqrt (lam - A) * ‖ξ 0‖ - Real.sqrt (lam - Q * C) * ‖ξ 1‖) ^ 2 := by
          rw [sub_sq, mul_pow, mul_pow, Real.sq_sqrt hlam_sub_A, Real.sq_sqrt hlam_sub_QC]
          linear_combination 2 * ‖ξ 0‖ * ‖ξ 1‖ * hsqrt_prod
        have hdiff : 0 ≤ lam * ‖ξ‖ ^ 2 -
            (A * ‖ξ 0‖ ^ 2 + 2 * (q * B₁) * (‖ξ 0‖ * ‖ξ 1‖) + Q * C * ‖ξ 1‖ ^ 2) := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, hid]; exact sq_nonneg _
        have hsq_le : ‖B ξ‖ ^ 2 ≤ (Real.sqrt lam * ‖ξ‖) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hlam_pos.le, hquad ξ]
          linarith [mul_le_mul_of_nonneg_left hre_le (by positivity : 0 ≤ 2 * (q * B₁))]
        rw [sq, sq] at hsq_le; exact nonneg_le_nonneg_of_sq_le_sq (by positivity) hsq_le
    exact (pow_le_pow_left₀ (norm_nonneg B) hop 2).trans_eq (Real.sq_sqrt hlam_pos.le)
  · let ξ₀ : EuclideanSpace ℂ (Fin 2) :=
      WithLp.toLp 2 ![(Real.sqrt (lam - Q * C) : ℂ), (Real.sqrt (lam - A) : ℂ)]
    have hn0 : ‖ξ₀ 0‖ = Real.sqrt (lam - Q * C) := by
      change ‖(Real.sqrt (lam - Q * C) : ℂ)‖ = _
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have hn1 : ‖ξ₀ 1‖ = Real.sqrt (lam - A) := by
      change ‖(Real.sqrt (lam - A) : ℂ)‖ = _
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have hnorm_ξ₀ : ‖ξ₀‖ ^ 2 = D := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, hn0, hn1, Real.sq_sqrt hlam_sub_QC,
        Real.sq_sqrt hlam_sub_A, hlam_def]; ring
    have hre01 : (conj (ξ₀ 0) * ξ₀ 1).re = q * B₁ := by
      change (conj (Real.sqrt (lam - Q * C) : ℂ) * (Real.sqrt (lam - A) : ℂ)).re = _
      rw [conj_ofReal, ← ofReal_mul, ofReal_re, mul_comm, hsqrt_prod]
    have hB_ξ₀ : ‖B ξ₀‖ ^ 2 = lam * D := by
      rw [hquad ξ₀, hn0, hn1, Real.sq_sqrt hlam_sub_QC, Real.sq_sqrt hlam_sub_A, hre01]
      have h1 : A * (lam - Q * C) + 2 * (q * B₁) * (q * B₁) + Q * C * (lam - A) =
          lam * (2 * lam - A - Q * C) - 2 * ((lam - A) * (lam - Q * C) - (q * B₁) ^ 2) := by ring
      have h2 : 2 * lam - A - Q * C = D := by rw [hlam_def]; ring
      rw [h1, hprod_lam, sub_self, mul_zero, sub_zero, h2]
    have hop_le : ‖B ξ₀‖ ^ 2 ≤ ‖B‖ ^ 2 * ‖ξ₀‖ ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (ContinuousLinearMap.le_opNorm B ξ₀) 2
    rw [hB_ξ₀, hnorm_ξ₀] at hop_le; exact le_of_mul_le_mul_right hop_le hD_pos

/-- Explicit uniform $O(Q^2)$ remainder bound for `‖rankTwoApproxOp σ hσ Q‖` on $[0, Q_0]$. -/
theorem exists_rankTwoApproxOp_sub_bound (σ : ℝ) (hσ : 1 / 2 < σ) :
    ∃ Q₀ > 0, ∃ K > 0, ∀ {Q : ℝ}, 0 ≤ Q → Q ≤ Q₀ →
      |‖rankTwoApproxOp σ hσ Q‖ - ((riemannZeta (2 * (σ : ℂ))).re +
        (deriv riemannZeta (2 * (σ : ℂ))).re ^ 2 / (riemannZeta (2 * (σ : ℂ))).re * Q)| ≤
        K * Q ^ 2 := by
  set A : ℝ := (riemannZeta (2 * (σ : ℂ))).re
  set B₁ : ℝ := -(deriv riemannZeta (2 * (σ : ℂ))).re
  set C : ℝ := (iteratedDeriv 2 riemannZeta (2 * (σ : ℂ))).re
  have hA_pos : 0 < A := by
    have h1 := one_le_riemannZeta_re_of_one_lt (by linarith : 1 < 2 * σ)
    rw [show ((2 * σ : ℝ) : ℂ) = 2 * (σ : ℂ) by push_cast; rfl] at h1; linarith
  set M₁ : ℝ := |2 * B₁ ^ 2 / A - C| + 1; have hM₁_pos : 0 < M₁ := by positivity
  set Q₀ : ℝ := A / (2 * M₁); have hQ₀_pos : 0 < Q₀ := by positivity
  set K : ℝ := (|C ^ 2 - (2 * B₁ ^ 2 / A - C) ^ 2| + 1) / A; have hK_pos : 0 < K := by positivity
  refine ⟨Q₀, hQ₀_pos, K, hK_pos, fun {Q} hQ0 hQQ₀ ↦ ?_⟩
  rw [norm_rankTwoApproxOp_eq σ hσ hQ0]
  set D : ℝ := Real.sqrt ((A - Q * C) ^ 2 + 4 * Q * B₁ ^ 2)
  set L : ℝ := A + (2 * B₁ ^ 2 / A - C) * Q; have hL_def : L = A + (2 * B₁ ^ 2 / A - C) * Q := rfl
  have hD_nn : 0 ≤ D := Real.sqrt_nonneg _
  have hD_sq : D ^ 2 = (A - Q * C) ^ 2 + 4 * Q * B₁ ^ 2 := Real.sq_sqrt (by positivity)
  have hL_low : A / 2 ≤ L := by
    have habs : |(2 * B₁ ^ 2 / A - C) * Q| ≤ A / 2 := by
      rw [abs_mul, abs_of_nonneg hQ0]
      calc |2 * B₁ ^ 2 / A - C| * Q ≤ M₁ * Q₀ :=
            mul_le_mul (by change |2 * B₁ ^ 2 / A - C| ≤ |2 * B₁ ^ 2 / A - C| + 1; linarith)
              hQQ₀ hQ0 hM₁_pos.le
        _ = A / 2 := by dsimp [Q₀]; field_simp [hM₁_pos.ne']
    linarith [neg_le_of_abs_le habs, hL_def]
  have hDL_pos : 0 < D + L := by linarith
  have hDL_low : A / 2 ≤ D + L := by linarith
  have hdiff_eq : (A + Q * C + D) / 2 -
      (A + (deriv riemannZeta (2 * (σ : ℂ))).re ^ 2 / A * Q) = (D - L) / 2 := by
    have hB_sq : (deriv riemannZeta (2 * (σ : ℂ))).re ^ 2 = B₁ ^ 2 := by dsimp [B₁]; ring
    rw [hB_sq, hL_def]; ring
  have hsq_diff : D ^ 2 - L ^ 2 = (C ^ 2 - (2 * B₁ ^ 2 / A - C) ^ 2) * Q ^ 2 := by
    rw [hD_sq, hL_def]; field_simp [hA_pos.ne']; ring
  rw [hdiff_eq, abs_div, Nat.abs_ofNat, div_le_iff₀ two_pos]
  have hrat : |D - L| * (D + L) = |C ^ 2 - (2 * B₁ ^ 2 / A - C) ^ 2| * Q ^ 2 := by
    rw [← abs_of_pos hDL_pos, ← abs_mul, show (D - L) * (D + L) = D ^ 2 - L ^ 2 by ring,
      hsq_diff, abs_mul, abs_of_nonneg (sq_nonneg Q)]
  have hDL_bound : |D - L| * (A / 2) ≤ (|C ^ 2 - (2 * B₁ ^ 2 / A - C) ^ 2| + 1) * Q ^ 2 :=
    (mul_le_mul_of_nonneg_left hDL_low (abs_nonneg _)).trans
      (hrat.trans_le (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg Q)))
  have hgoal : (K * Q ^ 2) * 2 =
      ((|C ^ 2 - (2 * B₁ ^ 2 / A - C) ^ 2| + 1) * Q ^ 2) / (A / 2) := by
    dsimp [K]; field_simp [hA_pos.ne']
  rw [hgoal, le_div_iff₀ (half_pos hA_pos)]; exact hDL_bound
/-- Second-order Taylor expansion of `‖rankTwoApproxOp σ hσ Q‖` as $Q \to 0^+$. -/
theorem isBigO_rankTwoApproxOp_sub (σ : ℝ) (hσ : 1 / 2 < σ) :
    (fun Q : ℝ ↦ ‖rankTwoApproxOp σ hσ Q‖ - ((riemannZeta (2 * (σ : ℂ))).re +
      (deriv riemannZeta (2 * (σ : ℂ))).re ^ 2 / (riemannZeta (2 * (σ : ℂ))).re * Q))
      =O[𝓝[Set.Ici 0] 0] (fun Q : ℝ ↦ Q ^ 2) := by
  obtain ⟨Q₀, hQ₀_pos, K, _, hK⟩ := exists_rankTwoApproxOp_sub_bound σ hσ
  refine Asymptotics.IsBigO.of_bound K ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hQ₀_pos)] with Q hQ0 hQQ₀
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg Q)]; exact hK hQ0 hQQ₀.le
/-- Specialization of `isBigO_rankTwoApproxOp_sub` along $Q = \sum_j r_j^2$ as $r \to 0$. -/
theorem isBigO_rankTwoApproxOp_sum_sq_sub {d : ℕ} (σ : ℝ) (hσ : 1 / 2 < σ) :
    (fun r : Fin d → ℝ ↦ ‖rankTwoApproxOp σ hσ (∑ j, r j ^ 2)‖ -
      ((riemannZeta (2 * (σ : ℂ))).re +
        (deriv riemannZeta (2 * (σ : ℂ))).re ^ 2 / (riemannZeta (2 * (σ : ℂ))).re * ∑ j, r j ^ 2))
      =O[𝓝[Set.Ici 0] 0] (fun r : Fin d → ℝ ↦ (∑ j, r j ^ 2) ^ 2) := by
  have hcont : Continuous (fun r : Fin d → ℝ ↦ ∑ j, r j ^ 2) := by fun_prop
  exact (isBigO_rankTwoApproxOp_sub σ hσ).comp_tendsto
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((hcont.tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds)
      (Eventually.of_forall fun r ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg (r j)))
/-- Specialization of `isBigO_rankTwoApproxOp_sub` along $Q = \sum_j r_j^2$ with $O(R^4)$ error. -/
theorem isBigO_rankTwoApproxOp_sum_sq_sub_pow_four {d : ℕ} (σ : ℝ) (hσ : 1 / 2 < σ) :
    (fun r : Fin d → ℝ ↦ ‖rankTwoApproxOp σ hσ (∑ j, r j ^ 2)‖ -
      ((riemannZeta (2 * (σ : ℂ))).re +
        (deriv riemannZeta (2 * (σ : ℂ))).re ^ 2 / (riemannZeta (2 * (σ : ℂ))).re * ∑ j, r j ^ 2))
      =O[𝓝[Set.Ici 0] 0] (fun r : Fin d → ℝ ↦ (∑ j, r j) ^ 4) := by
  refine (isBigO_rankTwoApproxOp_sum_sq_sub (d := d) σ hσ).trans (Asymptotics.IsBigO.of_bound 1 ?_)
  filter_upwards [self_mem_nhdsWithin] with r hr0
  have hR_nn : 0 ≤ ∑ j, r j := Finset.sum_nonneg fun j _ ↦ hr0 j
  rw [one_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (pow_nonneg hR_nn 4)]
  exact (pow_le_pow_left₀ (Finset.sum_nonneg fun j _ ↦ sq_nonneg (r j))
    (sum_sq_le_sq_sum_of_nonneg Finset.univ r fun j _ ↦ hr0 j) 2).trans_eq (by ring)

/-! ### 4. Fixed-$\sigma$ squared-norm asymptotic expansion for $C_\varphi$ -/

/-- Explicit neighborhood form of the fixed-$\sigma$ squared-norm expansion for $C_\varphi$ with
$\varphi(s) = \sigma + \sum_{j=1}^d r_j p_j^{-s}$ and remainder $O((\sum_j r_j)^4)$. -/
theorem exists_fixed_sigma_norm_sq_expansion {d : ℕ} (p : Fin d → ℕ)
    (hp : ∀ j, Nat.Prime (p j)) (hp_inj : Function.Injective p) (σ : ℝ) (hσ : 1 / 2 < σ) :
    ∃ R₀ > 0, ∃ hR₀ : R₀ < σ - 1 / 2, ∃ C > 0,
      ∀ (r : Fin d → ℝ) (hr0 : ∀ j, 0 ≤ r j) (hR : ∑ j, r j ≤ R₀),
        |‖finitePrimeCompositionOp p hp hp_inj σ r hσ hr0 (hR.trans hR₀.le)‖ ^ 2 -
          ((riemannZeta (2 * (σ : ℂ))).re +
            (deriv riemannZeta (2 * (σ : ℂ))).re ^ 2 / (riemannZeta (2 * (σ : ℂ))).re *
              ∑ j, r j ^ 2)| ≤ C * (∑ j, r j) ^ 4 := by
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := exists_tailInputGramOp_bound (d := d) σ hσ
  obtain ⟨Q₀, hQ₀_pos, C₂, hC₂_pos, hC₂⟩ := exists_rankTwoApproxOp_sub_bound σ hσ
  set R₁ : ℝ := ((2 * σ - 1) / 2) / 4
  have hR₁_pos : 0 < R₁ := by change 0 < ((2 * σ - 1) / 2) / 4; linarith
  have hR₁_lt : R₁ < σ - 1 / 2 := by change ((2 * σ - 1) / 2) / 4 < σ - 1 / 2; linarith
  set R₀ : ℝ := min R₁ (Real.sqrt Q₀)
  have hR₀_pos : 0 < R₀ := lt_min hR₁_pos (Real.sqrt_pos.mpr hQ₀_pos)
  have hR₀_lt : R₀ < σ - 1 / 2 := (min_le_left _ _).trans_lt hR₁_lt
  refine ⟨R₀, hR₀_pos, hR₀_lt, C₁ + C₂, add_pos hC₁_pos hC₂_pos, fun r hr0 hR ↦ ?_⟩
  set R : ℝ := ∑ j, r j; set Q : ℝ := ∑ j, r j ^ 2
  have hR_nn : 0 ≤ R := Finset.sum_nonneg fun j _ ↦ hr0 j
  have hQ_nn : 0 ≤ Q := Finset.sum_nonneg fun j _ ↦ sq_nonneg (r j)
  have hQ_le_R : Q ≤ R ^ 2 := sum_sq_le_sq_sum_of_nonneg Finset.univ r fun j _ ↦ hr0 j
  have hQ_le_Q₀ : Q ≤ Q₀ := (hQ_le_R.trans
    (pow_le_pow_left₀ hR_nn (hR.trans (min_le_right _ _)) 2)).trans_eq (Real.sq_sqrt hQ₀_pos.le)
  have hQ2_le_R4 : Q ^ 2 ≤ R ^ 4 := (pow_le_pow_left₀ hQ_nn hQ_le_R 2).trans_eq (by ring)
  have hr_lt : R < σ - 1 / 2 := hR.trans_lt hR₀_lt
  have hnorm_eq : ‖finitePrimeCompositionOp p hp hp_inj σ r hσ hr0 (hR.trans hR₀_lt.le)‖ ^ 2 =
      ‖inputGramOp σ r hσ hr0 hr_lt.le‖ := by
    rw [norm_finitePrimeCompositionOp_eq_norm_coeffOp, norm_inputGramOp_eq_sq]
  have htail_diff : |‖inputGramOp σ r hσ hr0 hr_lt.le‖ - ‖rankTwoApproxOp σ hσ Q‖| ≤
      C₁ * R ^ 4 := by
    refine (abs_norm_sub_norm_le _ _).trans ?_
    rw [inputGramOp_eq_rankTwoApproxOp_add_tailInputGramOp σ r hσ hr0 hr_lt, add_sub_cancel_left]
    exact hC₁ r hr0 (hR.trans (min_le_left _ _))
  have happrox_diff : |‖rankTwoApproxOp σ hσ Q‖ - ((riemannZeta (2 * (σ : ℂ))).re +
      (deriv riemannZeta (2 * (σ : ℂ))).re ^ 2 / (riemannZeta (2 * (σ : ℂ))).re * Q)| ≤
      C₂ * R ^ 4 :=
    (hC₂ hQ_nn hQ_le_Q₀).trans (mul_le_mul_of_nonneg_left hQ2_le_R4 hC₂_pos.le)
  rw [hnorm_eq]
  exact (abs_sub_le _ ‖rankTwoApproxOp σ hσ Q‖ _).trans
    ((add_le_add htail_diff happrox_diff).trans_eq (by ring))
private lemma ofReal_fixed_sigma_main_term (σ : ℝ) (hσ : 1 / 2 < σ) (Q : ℝ) :
    (((riemannZeta (2 * (σ : ℂ))).re +
      (deriv riemannZeta (2 * (σ : ℂ))).re ^ 2 / (riemannZeta (2 * (σ : ℂ))).re * Q : ℝ) : ℂ) =
      riemannZeta (2 * (σ : ℂ)) +
        deriv riemannZeta (2 * (σ : ℂ)) ^ 2 / riemannZeta (2 * (σ : ℂ)) * (Q : ℂ) := by
  push_cast; rw [ofReal_riemannZeta_two_mul_re hσ, ofReal_deriv_riemannZeta_two_mul_re hσ]
/-- Complex-valued explicit neighborhood form of the fixed-$\sigma$ squared-norm expansion for
$C_\varphi$, written directly in terms of $\zeta(2\sigma)$ and $\zeta'(2\sigma)$. -/
theorem exists_fixed_sigma_norm_sq_expansion_complex {d : ℕ} (p : Fin d → ℕ)
    (hp : ∀ j, Nat.Prime (p j)) (hp_inj : Function.Injective p) (σ : ℝ) (hσ : 1 / 2 < σ) :
    ∃ R₀ > 0, ∃ hR₀ : R₀ < σ - 1 / 2, ∃ C > 0,
      ∀ (r : Fin d → ℝ) (hr0 : ∀ j, 0 ≤ r j) (hR : ∑ j, r j ≤ R₀),
        ‖(((‖finitePrimeCompositionOp p hp hp_inj σ r hσ hr0 (hR.trans hR₀.le)‖ ^ 2 : ℝ) : ℂ) -
          (riemannZeta (2 * (σ : ℂ)) + deriv riemannZeta (2 * (σ : ℂ)) ^ 2 /
            riemannZeta (2 * (σ : ℂ)) * ((∑ j, r j ^ 2 : ℝ) : ℂ)))‖ ≤ C * (∑ j, r j) ^ 4 := by
  obtain ⟨R₀, hR₀_pos, hR₀_lt, C, hC_pos, hC⟩ :=
    exists_fixed_sigma_norm_sq_expansion p hp hp_inj σ hσ
  refine ⟨R₀, hR₀_pos, hR₀_lt, C, hC_pos, fun r hr0 hR ↦ ?_⟩
  rw [← ofReal_fixed_sigma_main_term σ hσ (∑ j, r j ^ 2), ← ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs]; exact hC r hr0 hR
/-- Real-valued `IsBigO` fixed-$\sigma$ squared-norm expansion for $C_\varphi$ as $r \to 0$. -/
theorem isBigO_fixed_sigma_norm_sq_expansion {d : ℕ} (p : Fin d → ℕ)
    (hp : ∀ j, Nat.Prime (p j)) (hp_inj : Function.Injective p) (σ : ℝ) (hσ : 1 / 2 < σ) :
    (fun r : Fin d → ℝ ↦
      (if h : (∀ j, 0 ≤ r j) ∧ ∑ j, r j ≤ σ - 1 / 2 then
        ‖finitePrimeCompositionOp p hp hp_inj σ r hσ h.1 h.2‖ ^ 2 else 0) -
        ((riemannZeta (2 * (σ : ℂ))).re +
          (deriv riemannZeta (2 * (σ : ℂ))).re ^ 2 / (riemannZeta (2 * (σ : ℂ))).re *
            ∑ j, r j ^ 2))
      =O[𝓝[Set.Ici 0] 0] (fun r : Fin d → ℝ ↦ (∑ j, r j) ^ 4) := by
  obtain ⟨R₀, hR₀_pos, hR₀_lt, C, _, hC⟩ := exists_fixed_sigma_norm_sq_expansion p hp hp_inj σ hσ
  refine isBigO_pow_four_of_bound R₀ C hR₀_pos fun r hr0 hR ↦ ?_
  have hcond : (∀ j, 0 ≤ r j) ∧ ∑ j, r j ≤ σ - 1 / 2 := ⟨hr0, hR.trans hR₀_lt.le⟩
  split_ifs; rw [Real.norm_eq_abs]; exact hC r hr0 hR
/-- Complex-valued `IsBigO` fixed-$\sigma$ squared-norm expansion for $C_\varphi$ as $r \to 0$. -/
theorem isBigO_fixed_sigma_norm_sq_expansion_complex {d : ℕ} (p : Fin d → ℕ)
    (hp : ∀ j, Nat.Prime (p j)) (hp_inj : Function.Injective p) (σ : ℝ) (hσ : 1 / 2 < σ) :
    (fun r : Fin d → ℝ ↦
      (((if h : (∀ j, 0 ≤ r j) ∧ ∑ j, r j ≤ σ - 1 / 2 then
        ‖finitePrimeCompositionOp p hp hp_inj σ r hσ h.1 h.2‖ ^ 2 else 0) : ℝ) : ℂ) -
        (riemannZeta (2 * (σ : ℂ)) + deriv riemannZeta (2 * (σ : ℂ)) ^ 2 /
          riemannZeta (2 * (σ : ℂ)) * ((∑ j, r j ^ 2 : ℝ) : ℂ)))
      =O[𝓝[Set.Ici 0] 0] (fun r : Fin d → ℝ ↦ (∑ j, r j) ^ 4) := by
  obtain ⟨R₀, hR₀_pos, hR₀_lt, C, _, hC⟩ :=
    exists_fixed_sigma_norm_sq_expansion_complex p hp hp_inj σ hσ
  refine isBigO_pow_four_of_bound R₀ C hR₀_pos fun r hr0 hR ↦ ?_
  have hcond : (∀ j, 0 ≤ r j) ∧ ∑ j, r j ≤ σ - 1 / 2 := ⟨hr0, hR.trans hR₀_lt.le⟩
  split_ifs; exact hC r hr0 hR

end Papers.arxiv_2608_26041
