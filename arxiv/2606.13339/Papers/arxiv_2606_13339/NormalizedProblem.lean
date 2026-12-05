module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zirong Liu, Heping Wang, "A Note About
   Algebraic $(s, t)$-Weak Tractability Of Linear Tensor Product Problems In The Worst-Case
   Setting", arXiv:2606.13339, https://arxiv.org/abs/2606.13339. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_13339.Complexity
public import Papers.arxiv_2606_13339.EigenvalueDecay

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Normalized Problem $S'$, Lemma 2.1, Lemma 2.2, and Complexity Bounds

This module formalizes under standard Lean axioms the normalized univariate operator
$S_1' = \lambda_1^{-1/2} S_1$, the scaling identities relating absolute and normalized
information complexity (`wt8.tex` lines 402, 557, 581), the operator-level **Lemma 2.1**
(`\label{lem1}`) and **Lemma 2.2** (`\label{lem2}`), the curse-of-dimensionality exponential
lower bound for $\lambda_1 > 1, \lambda_2 > 0$, and the three-term logarithmic upper bound `(3.2)`
used in the proof of Theorem 1.1 and Remark 1.

## Main declarations

* `Papers.«arxiv-2606.13339».infoComplexity_abs_tensorOp_eq_nor`,
  `Papers.«arxiv-2606.13339».infoComplexity_abs_mul_sqrt_univariateEigenvalue_one`,
  `Papers.«arxiv-2606.13339».infoComplexity_nor_one_eq_jCount`: information complexity scaling
  relations and univariate counting identity `(2.1)`.
* `Papers.«arxiv-2606.13339».normalizedOp`,
  `Papers.«arxiv-2606.13339».univariateEigenvalue_normalizedOp`,
  `Papers.«arxiv-2606.13339».topMultiplicity_normalizedOp`,
  `Papers.«arxiv-2606.13339».infoComplexity_abs_tensorOp_normalizedOp_eq_nor`: normalized operator
  $S_1' = \lambda_1^{-1/2} S_1$ and invariance of normalized complexity (`wt8.tex` lines 565–581).
* `Papers.«arxiv-2606.13339».hasLogDecay_univariateEigenvalue_iff`: **Lemma 2.1** (`\label{lem1}`),
  equivalence between `(1.3)` and $\lim_{\varepsilon \to 0^+} \ln j(\varepsilon) /
  (\ln \varepsilon^{-1})^t = 0$.
* `Papers.«arxiv-2606.13339».truncIndex`,
  `Papers.«arxiv-2606.13339».infoComplexity_nor_normalizedOp_le`,
  `Papers.«arxiv-2606.13339».infoComplexity_nor_normalizedOp_le_factorial`: **Lemma 2.2**
  (`\label{lem2}`, equations `(2.3)` and `(3.1)`).
* `Papers.«arxiv-2606.13339».exists_exp_lower_bound_infoComplexity_abs`: exponential lower bound
  $n^{\mathrm{ABS}}(\varepsilon, S_d) \ge c(1 + a)^d$ for $\lambda_1 > 1, \lambda_2 > 0$.
* `Papers.«arxiv-2606.13339».log_infoComplexity_abs_le_sum_bRatio`,
  `Papers.«arxiv-2606.13339».tendsto_sum_bRatio_div_rpow`: upper bounds on
  $\ln n^{\mathrm{ABS}}(\varepsilon, S_d)$ in terms of $b(x)$ (`(3.2)`).

## Source correspondence

From `wt8.tex`:
* Line 402: `infoComplexity_abs_tensorOp_eq_nor`,
  `infoComplexity_abs_mul_sqrt_univariateEigenvalue_one`.
* Lines 554–581: `infoComplexity_nor_one_eq_jCount`, `normalizedOp`,
  `univariateEigenvalue_normalizedOp`, `topMultiplicity_normalizedOp`,
  `infoComplexity_abs_tensorOp_normalizedOp_eq_nor`.
* Lines 586–591 (`\label{lem1}`, equation `(2.2)`): `hasLogDecay_univariateEigenvalue_iff`.
* Lines 658–666 (`\label{lem2}`, equation `(2.3)`): `truncIndex`,
  `infoComplexity_nor_normalizedOp_le`, `infoComplexity_nor_normalizedOp_le_factorial`.
* Lines 736–738 and 770–846 (`(3.1)`, `(3.2)`): `exists_exp_lower_bound_infoComplexity_abs`,
  `log_infoComplexity_abs_le_sum_bRatio`, `tendsto_sum_bRatio_div_rpow`.
-/

@[expose] public section

open Filter Topology
open scoped ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2606_13339

section NormalizedProblem

variable {H₁ G₁ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
  [NormedAddCommGroup G₁] [InnerProductSpace ℝ G₁]

/-- Scaling relation `wt8.tex` line 402:
$n^{\mathrm{ABS}}(\varepsilon, S_d) = n^{\mathrm{NOR}}(\varepsilon / \lambda_1^{d/2}, S_d)$
whenever $\lambda_1 > 0$. -/
theorem infoComplexity_abs_tensorOp_eq_nor [CompleteSpace H₁] (S₁ : H₁ →L[ℝ] G₁)
    (hpos : 0 < univariateEigenvalue S₁ 1) (ε : ℝ) (d : ℕ+) :
    infoComplexity .abs ε (tensorOp S₁ d) =
      infoComplexity .nor (ε / (univariateEigenvalue S₁ 1) ^ ((d : ℝ) / 2)) (tensorOp S₁ d) := by
  have hinit : initialError (tensorOp S₁ d) = (univariateEigenvalue S₁ 1) ^ ((d : ℝ) / 2) :=
    (initialError_tensorOp_eq S₁ d).2
  rw [← infoComplexity_abs_mul_initialError, hinit,
    div_mul_cancel₀ _ (Real.rpow_pos_of_pos hpos _).ne']

/-- Univariate scaling relation `wt8.tex` line 402:
$n^{\mathrm{ABS}}(\lambda_1^{1/2} \varepsilon, S_1) = n^{\mathrm{NOR}}(\varepsilon, S_1)$. -/
theorem infoComplexity_abs_mul_sqrt_univariateEigenvalue_one [CompleteSpace H₁]
    (S₁ : H₁ →L[ℝ] G₁) (ε : ℝ) :
    infoComplexity .abs (Real.sqrt (univariateEigenvalue S₁ 1) * ε) S₁ =
      infoComplexity .nor ε S₁ := by
  rw [mul_comm, ← infoComplexity_abs_mul_initialError, initialError_eq_norm,
    univariateEigenvalue_one, Real.sqrt_sq (norm_nonneg S₁)]

/-- Equation `(2.1)` (`wt8.tex` line 557): when $S_1$ is compact and $\lambda_1 > 0$,
$n^{\mathrm{NOR}}(\varepsilon, S_1) = j(\varepsilon)$ for all $\varepsilon > 0$. -/
theorem infoComplexity_nor_one_eq_jCount [CompleteSpace H₁] {S₁ : H₁ →L[ℝ] G₁}
    (hS₁ : IsCompactOperator S₁) (hpos : 0 < univariateEigenvalue S₁ 1) {ε : ℝ} (hε : 0 < ε) :
    infoComplexity .nor ε S₁ = jCount (univariateEigenvalue S₁) ε := by
  have hS₁_pos : 0 < ‖S₁‖ := by
    rw [univariateEigenvalue_one, sq] at hpos
    exact pos_of_mul_pos_left hpos (norm_nonneg S₁)
  have hinit : 0 < critFactor .nor (tensorOp S₁ 1) := by
    rw [critFactor_nor, initialError_eq_norm, norm_tensorOp, show ((1 : ℕ+) : ℕ) = 1 from rfl,
      pow_one]
    exact hS₁_pos
  rcases lt_or_ge ε 1 with hlt1 | hge1
  · have hmem : ε ∈ Set.Ioo (0 : ℝ) 1 := ⟨hε, hlt1⟩
    have hncard := infoComplexity_eq_ncard hS₁ .nor hε 1 hinit
    rw [jCount_of_mem_Ioo hmem]
    have hcri : critFactor .nor (tensorOp S₁ 1) = Real.sqrt (univariateEigenvalue S₁ 1) := by
      rw [critFactor_nor, initialError_eq_norm, norm_tensorOp, show ((1 : ℕ+) : ℕ) = 1 from rfl,
        pow_one, univariateEigenvalue_one, Real.sqrt_sq (norm_nonneg S₁)]
    rw [hcri, Real.sq_sqrt hpos.le] at hncard
    have hprod : ∀ f : Fin ((1 : ℕ+) : ℕ) → ℝ, ∏ k, f k = f 0 := fun f ↦
      Finset.prod_eq_single (s := Finset.univ) 0 (fun i _ hi ↦ absurd (Fin.eq_zero i) hi)
        (fun h ↦ absurd (Finset.mem_univ 0) h)
    refine hncard.trans (Set.ncard_congr (fun bsj _ ↦ bsj 0) (fun bsj hbsj ↦ ?_)
      (fun _ _ _ _ h ↦ funext fun i ↦ by rw [Fin.eq_zero i]; exact h)
      (fun j hj ↦ ⟨fun _ ↦ j, ?_, rfl⟩))
    · simp only [Set.mem_ofPred_eq, tensorProductEigenvalue_def, hprod] at hbsj
      exact hbsj
    · simp only [Set.mem_ofPred_eq, tensorProductEigenvalue_def, hprod]
      exact hj
  · rw [jCount_eq_zero_of_one_le hge1]
    exact infoComplexity_nor_eq_zero_of_one_le S₁ 1 hge1

/-- Normalized univariate operator $S_1' = \lambda_1^{-1/2} S_1$ (`wt8.tex` line 565). -/
noncomputable def normalizedOp (S₁ : H₁ →L[ℝ] G₁) : H₁ →L[ℝ] G₁ :=
  (Real.sqrt (univariateEigenvalue S₁ 1))⁻¹ • S₁

/-- Definitional formula for `normalizedOp`. -/
theorem normalizedOp_def (S₁ : H₁ →L[ℝ] G₁) :
    normalizedOp S₁ = (Real.sqrt (univariateEigenvalue S₁ 1))⁻¹ • S₁ := rfl

/-- Ordered univariate squared singular values of $S_1'$ satisfy
$\lambda_j' = \lambda_j / \lambda_1$ when $\lambda_1 > 0$. -/
theorem univariateEigenvalue_normalizedOp (S₁ : H₁ →L[ℝ] G₁)
    (hpos : 0 < univariateEigenvalue S₁ 1) (j : ℕ+) :
    univariateEigenvalue (normalizedOp S₁) j =
      univariateEigenvalue S₁ j / univariateEigenvalue S₁ 1 := by
  rw [normalizedOp_def, univariateEigenvalue_smul, inv_pow, Real.sq_sqrt hpos.le,
    inv_mul_eq_div]

/-- Top eigenvalue multiplicity is invariant under normalization: $m(S_1') = m(S_1)$ when
$\lambda_1 > 0$. -/
theorem topMultiplicity_normalizedOp (S₁ : H₁ →L[ℝ] G₁)
    (hpos : 0 < univariateEigenvalue S₁ 1) :
    topMultiplicity (normalizedOp S₁) = topMultiplicity S₁ := by
  have hne : (Real.sqrt (univariateEigenvalue S₁ 1))⁻¹ ≠ 0 :=
    inv_ne_zero (Real.sqrt_pos.mpr hpos).ne'
  exact topMultiplicity_smul hne S₁

/-- Identities of `wt8.tex` line 581:
$n^{\mathrm{ABS}}(\varepsilon, S_d') = n^{\mathrm{NOR}}(\varepsilon, S_d')
  = n^{\mathrm{NOR}}(\varepsilon, S_d)$. -/
theorem infoComplexity_abs_tensorOp_normalizedOp_eq_nor [CompleteSpace H₁] (S₁ : H₁ →L[ℝ] G₁)
    (hpos : 0 < univariateEigenvalue S₁ 1) (ε : ℝ) (d : ℕ+) :
    infoComplexity .abs ε (tensorOp (normalizedOp S₁) d) =
        infoComplexity .nor ε (tensorOp (normalizedOp S₁) d) ∧
      infoComplexity .nor ε (tensorOp (normalizedOp S₁) d) =
        infoComplexity .nor ε (tensorOp S₁ d) := by
  have hsqrt_pos : 0 < Real.sqrt (univariateEigenvalue S₁ 1) := Real.sqrt_pos.mpr hpos
  have hS₁_pos : 0 < ‖S₁‖ := by
    rw [univariateEigenvalue_one, sq] at hpos
    exact pos_of_mul_pos_left hpos (norm_nonneg S₁)
  have hnorm1 : ‖normalizedOp S₁‖ = 1 := by
    rw [normalizedOp_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hsqrt_pos.le),
      univariateEigenvalue_one, Real.sqrt_sq (norm_nonneg S₁), inv_mul_cancel₀ hS₁_pos.ne']
  have hnormd : ‖tensorOp (normalizedOp S₁) d‖ = 1 := by
    rw [norm_tensorOp, hnorm1, one_pow]
  refine ⟨infoComplexity_abs_eq_nor hnormd ε, ?_⟩
  rw [normalizedOp_def, tensorOp_smul]
  exact infoComplexity_nor_smul (pow_pos (inv_pos.mpr hsqrt_pos) _) ε (tensorOp S₁ d)

/-- **Lemma 2.1 (`\label{lem1}`, equation `(2.2)`).** For a compact operator $S_1 : H_1 \to G_1$ and
$t > 0$, the logarithmic decay condition `(1.3)` holds for $\{\lambda_j\}$ if and only if
$\lim_{\varepsilon \to 0^+} \ln j(\varepsilon) / (\ln \varepsilon^{-1})^t = 0$. -/
theorem hasLogDecay_univariateEigenvalue_iff {S₁ : H₁ →L[ℝ] G₁} (hS₁ : IsCompactOperator S₁)
    {t : ℝ} (ht : 0 < t) :
    HasLogDecay (univariateEigenvalue S₁) t ↔
      Tendsto
        (fun ε : ℝ ↦
          Real.log (jCount (univariateEigenvalue S₁) ε : ℝ) / (Real.log ε⁻¹) ^ t)
        (𝓝[>] 0) (𝓝 0) :=
  hasLogDecay_iff_tendsto_jCount (antitone_univariateEigenvalue S₁)
    (tendsto_univariateEigenvalue_atTop_zero hS₁) ht

/-- Operator-level truncation index $a_\varepsilon(d)$ (`wt8.tex` line 665). -/
noncomputable def truncIndex (S₁ : H₁ →L[ℝ] G₁) (ε : ℝ) (d : ℕ+) : ℕ :=
  seqTruncIndex (univariateEigenvalue S₁) (topMultiplicity S₁) ε d

/-- Definitional formula for `truncIndex`. -/
theorem truncIndex_def (S₁ : H₁ →L[ℝ] G₁) (ε : ℝ) (d : ℕ+) :
    truncIndex S₁ ε d = seqTruncIndex (univariateEigenvalue S₁) (topMultiplicity S₁) ε d := rfl

private lemma rpow_half_sq_eq_pow {x : ℝ} (hx : 0 ≤ x) (d : ℕ+) :
    (x ^ ((d : ℝ) / 2)) ^ 2 = x ^ (d : ℕ) := by
  rw [← Real.rpow_natCast (x ^ ((d : ℝ) / 2)), ← Real.rpow_mul hx,
    show ((d : ℝ) / 2) * ((2 : ℕ) : ℝ) = ((d : ℕ) : ℝ) by push_cast; ring,
    Real.rpow_natCast]

/-- **Lemma 2.2 (`\label{lem2}`, equation `(2.3)`).** For a compact operator $S_1 : H_1 \to G_1$
with $\lambda_1 > 0$ and $\varepsilon \in (0, 1)$,
$$n^{\mathrm{NOR}}(\varepsilon, S_d') \le P(d, a_\varepsilon(d)) m^{d - a_\varepsilon(d)}
  \prod_{k=1}^{a_\varepsilon(d)} j(\varepsilon^{1/k}).$$ -/
theorem infoComplexity_nor_normalizedOp_le [CompleteSpace H₁] {S₁ : H₁ →L[ℝ] G₁}
    (hS₁ : IsCompactOperator S₁) (hpos : 0 < univariateEigenvalue S₁ 1)
    {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (d : ℕ+) :
    infoComplexity .nor ε (tensorOp (normalizedOp S₁) d) ≤
      (d : ℕ).descFactorial (truncIndex S₁ ε d) *
        (topMultiplicity S₁ : ℕ) ^ ((d : ℕ) - truncIndex S₁ ε d) *
        ∏ k ∈ Finset.Icc 1 (truncIndex S₁ ε d),
          jCount (univariateEigenvalue S₁) (ε ^ (1 / (k : ℝ))) := by
  rw [(infoComplexity_abs_tensorOp_normalizedOp_eq_nor S₁ hpos ε d).2]
  have hcri : 0 < critFactor .nor (tensorOp S₁ d) := by
    rw [critFactor_nor, (initialError_tensorOp_eq S₁ d).2]
    exact Real.rpow_pos_of_pos hpos _
  rw [infoComplexity_eq_ncard hS₁ .nor hε.1 d hcri, critFactor_nor,
    (initialError_tensorOp_eq S₁ d).2, rpow_half_sq_eq_pow hpos.le d]
  exact ncard_superlevel_prod_le (antitone_univariateEigenvalue S₁)
    (tendsto_univariateEigenvalue_atTop_zero hS₁) hpos
    (fun _ hj ↦ univariateEigenvalue_eq_one_of_le_topMultiplicity S₁ hj)
    (univariateEigenvalue_topMultiplicity_add_one_lt hS₁ hpos) d hε

/-- Simplified factorial upper bound `(3.1)` (`wt8.tex` line 770):
$n^{\mathrm{NOR}}(\varepsilon, S_d') \le d!\, m^d \prod_{k=1}^d j(\varepsilon^{1/k})$. -/
theorem infoComplexity_nor_normalizedOp_le_factorial [CompleteSpace H₁] {S₁ : H₁ →L[ℝ] G₁}
    (hS₁ : IsCompactOperator S₁) (hpos : 0 < univariateEigenvalue S₁ 1)
    {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (d : ℕ+) :
    infoComplexity .nor ε (tensorOp (normalizedOp S₁) d) ≤
      (d : ℕ).factorial * (topMultiplicity S₁ : ℕ) ^ (d : ℕ) *
        ∏ k ∈ Finset.Icc 1 (d : ℕ),
          jCount (univariateEigenvalue S₁) (ε ^ (1 / (k : ℝ))) := by
  rw [(infoComplexity_abs_tensorOp_normalizedOp_eq_nor S₁ hpos ε d).2]
  have hcri : 0 < critFactor .nor (tensorOp S₁ d) := by
    rw [critFactor_nor, (initialError_tensorOp_eq S₁ d).2]
    exact Real.rpow_pos_of_pos hpos _
  rw [infoComplexity_eq_ncard hS₁ .nor hε.1 d hcri, critFactor_nor,
    (initialError_tensorOp_eq S₁ d).2, rpow_half_sq_eq_pow hpos.le d]
  exact ncard_superlevel_prod_le_factorial (antitone_univariateEigenvalue S₁)
    (tendsto_univariateEigenvalue_atTop_zero hS₁) hpos
    (fun _ hj ↦ univariateEigenvalue_eq_one_of_le_topMultiplicity S₁ hj)
    (univariateEigenvalue_topMultiplicity_add_one_lt hS₁ hpos) d hε

/-- **Curse of dimensionality lower bound** (`wt8.tex` lines 736–738): when $S_1$ is compact,
$\lambda_1 > 1$, and $\lambda_2 > 0$, there exist $c > 0$ and $a > 0$ such that
$n^{\mathrm{ABS}}(\varepsilon, S_d) \ge c (1 + a)^d$ for all $\varepsilon \in (0, 1)$ and
$d \in \mathbb{N}_+$. -/
theorem exists_exp_lower_bound_infoComplexity_abs [CompleteSpace H₁] {S₁ : H₁ →L[ℝ] G₁}
    (hS₁ : IsCompactOperator S₁) (hlam1 : 1 < univariateEigenvalue S₁ 1)
    (hlam2 : 0 < univariateEigenvalue S₁ 2) :
    ∃ c > 0, ∃ a > 0, ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∀ d : ℕ+,
      c * (1 + a) ^ (d : ℕ) ≤ (infoComplexity .abs ε (tensorOp S₁ d) : ℝ) := by
  obtain ⟨c, hc, a, ha, hbound⟩ := exists_exp_lower_bound_superlevel_prod
    (antitone_univariateEigenvalue S₁) (tendsto_univariateEigenvalue_atTop_zero hS₁) hlam1 hlam2
  refine ⟨c, hc, a, ha, fun ε hε d ↦ ?_⟩
  have hcri : 0 < critFactor .abs (tensorOp S₁ d) := by simp
  rw [infoComplexity_eq_ncard hS₁ .abs hε.1 d hcri]
  simpa [critFactor_abs, tensorProductEigenvalue_def] using hbound ε hε d

private lemma rpow_add_le_two_rpow_mul {u v t : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (ht : 1 < t) :
    (u + v) ^ t ≤ (2 : ℝ) ^ t * (u ^ t + v ^ t) := by
  have hconv := convexOn_rpow (by linarith : 1 ≤ t)
  have hmid := hconv.2 (Set.mem_Ici.mpr hu) (Set.mem_Ici.mpr hv)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hmid
  have hsum_eq : u + v = 2 * ((1 / 2 : ℝ) * u + (1 / 2 : ℝ) * v) := by ring
  rw [hsum_eq, Real.mul_rpow zero_le_two (by positivity)]
  calc (2 : ℝ) ^ t * ((1 / 2 : ℝ) * u + (1 / 2 : ℝ) * v) ^ t
      ≤ (2 : ℝ) ^ t * ((1 / 2 : ℝ) * u ^ t + (1 / 2 : ℝ) * v ^ t) :=
        mul_le_mul_of_nonneg_left hmid (Real.rpow_nonneg zero_le_two t)
    _ ≤ (2 : ℝ) ^ t * (u ^ t + v ^ t) := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg zero_le_two t)
        have hu_nn : 0 ≤ u ^ t := Real.rpow_nonneg hu t
        have hv_nn : 0 ≤ v ^ t := Real.rpow_nonneg hv t
        linarith

/-- Logarithmic upper bound on $n^{\mathrm{ABS}}(\varepsilon, S_d)$ in terms of the weighted
sum $\sum_{k=1}^d b((\varepsilon / \lambda_1^{d/2})^{1/k}) k^{-t}$ (`wt8.tex` line 789). -/
theorem log_infoComplexity_abs_le_sum_bRatio [CompleteSpace H₁] {S₁ : H₁ →L[ℝ] G₁}
    (hS₁ : IsCompactOperator S₁) (hlam1 : 1 < univariateEigenvalue S₁ 1) {t : ℝ} (ht : 1 < t)
    {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (d : ℕ+) :
    Real.log (infoComplexity .abs ε (tensorOp S₁ d) : ℝ) ≤
      (d : ℝ) * Real.log ((topMultiplicity S₁ : ℝ) * (d : ℝ)) +
        ((2 : ℝ) ^ t * (Real.log ε⁻¹) ^ t +
          (d : ℝ) ^ t * (Real.log (univariateEigenvalue S₁ 1)) ^ t) *
          ∑ k ∈ Finset.Icc 1 (d : ℕ),
            bRatio (univariateEigenvalue S₁) t
              ((ε / (univariateEigenvalue S₁ 1) ^ ((d : ℝ) / 2)) ^ (1 / (k : ℝ))) *
              (1 / (k : ℝ) ^ t) := by
  have hpos1 : 0 < univariateEigenvalue S₁ 1 := zero_lt_one.trans hlam1
  let r : ℝ := (univariateEigenvalue S₁ 1) ^ (-(1 / 2 : ℝ))
  have hr_lt1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg hlam1 (by norm_num)
  let ε' : ℝ := ε / (univariateEigenvalue S₁ 1) ^ ((d : ℝ) / 2)
  have hd_half_ge : (1 / 2 : ℝ) ≤ (d : ℝ) / 2 := by
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast d.pos
    linarith
  have hpow_ge : (univariateEigenvalue S₁ 1) ^ (1 / 2 : ℝ) ≤
      (univariateEigenvalue S₁ 1) ^ ((d : ℝ) / 2) :=
    Real.rpow_le_rpow_of_exponent_le hlam1.le hd_half_ge
  have hε'_pos : 0 < ε' := div_pos hε.1 (Real.rpow_pos_of_pos hpos1 _)
  have hε'_le_r : ε' ≤ r := by
    calc ε' ≤ 1 / (univariateEigenvalue S₁ 1) ^ ((d : ℝ) / 2) :=
          div_le_div_of_nonneg_right hε.2.le (Real.rpow_nonneg hpos1.le _)
      _ ≤ 1 / (univariateEigenvalue S₁ 1) ^ (1 / 2 : ℝ) :=
          one_div_le_one_div_of_le (Real.rpow_pos_of_pos hpos1 _) hpow_ge
      _ = r := by rw [one_div, ← Real.rpow_neg hpos1.le]
  have hε'_mem : ε' ∈ Set.Ioo (0 : ℝ) 1 := ⟨hε'_pos, hε'_le_r.trans_lt hr_lt1⟩
  have hxk_mem : ∀ k ∈ Finset.Icc 1 (d : ℕ), ε' ^ (1 / (k : ℝ)) ∈ Set.Ioo (0 : ℝ) 1 := by
    intro k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast Nat.succ_le_iff.mp (Finset.mem_Icc.mp hk).1
    exact ⟨Real.rpow_pos_of_pos hε'_pos _,
      Real.rpow_lt_one hε'_pos.le hε'_mem.2 (one_div_pos.mpr hk_pos)⟩
  have hcard_le :
      infoComplexity .abs ε (tensorOp S₁ d) ≤
        (d : ℕ).factorial * (topMultiplicity S₁ : ℕ) ^ (d : ℕ) *
          ∏ k ∈ Finset.Icc 1 (d : ℕ),
            jCount (univariateEigenvalue S₁) (ε' ^ (1 / (k : ℝ))) := by
    rw [infoComplexity_abs_tensorOp_eq_nor S₁ hpos1 ε d,
      ← (infoComplexity_abs_tensorOp_normalizedOp_eq_nor S₁ hpos1 ε' d).2]
    exact infoComplexity_nor_normalizedOp_le_factorial hS₁ hpos1 hε'_mem d
  have hlog_n_le :
      Real.log (infoComplexity .abs ε (tensorOp S₁ d) : ℝ) ≤
        Real.log ((d : ℕ).factorial : ℝ) + (d : ℝ) * Real.log (topMultiplicity S₁ : ℝ) +
          ∑ k ∈ Finset.Icc 1 (d : ℕ),
            Real.log (jCount (univariateEigenvalue S₁) (ε' ^ (1 / (k : ℝ))) : ℝ) := by
    rcases eq_or_ne (infoComplexity .abs ε (tensorOp S₁ d)) 0 with h0 | hne
    · rw [h0, Nat.cast_zero, Real.log_zero]
      have h1 : 0 ≤ Real.log ((d : ℕ).factorial : ℝ) :=
        Real.log_nonneg (by exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos _))
      have h2 : 0 ≤ (d : ℝ) * Real.log (topMultiplicity S₁ : ℝ) :=
        mul_nonneg (Nat.cast_nonneg _)
          (Real.log_nonneg (by exact_mod_cast (topMultiplicity S₁).pos))
      have h3 : 0 ≤ ∑ k ∈ Finset.Icc 1 (d : ℕ),
          Real.log (jCount (univariateEigenvalue S₁) (ε' ^ (1 / (k : ℝ))) : ℝ) :=
        Finset.sum_nonneg fun k _ ↦ Real.log_natCast_nonneg _
      linarith
    · have hn_pos : (0 : ℝ) < (infoComplexity .abs ε (tensorOp S₁ d) : ℝ) :=
        Nat.cast_pos.mpr (Nat.pos_of_ne_zero hne)
      have h1 := Real.log_le_log hn_pos (Nat.cast_le.mpr hcard_le)
      push_cast at h1
      have hfac_ne : ((d : ℕ).factorial : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.factorial_pos _)).ne'
      have hm_ne : ((topMultiplicity S₁ : ℝ) ^ (d : ℕ)) ≠ 0 :=
        (pow_pos (Nat.cast_pos.mpr (topMultiplicity S₁).pos) _).ne'
      have hprod_ne : (∏ k ∈ Finset.Icc 1 (d : ℕ),
          (jCount (univariateEigenvalue S₁) (ε' ^ (1 / (k : ℝ))) : ℝ)) ≠ 0 := by
        refine Finset.prod_ne_zero_iff.mpr fun k hk ↦ (Nat.cast_pos.mpr ?_).ne'
        exact one_le_jCount (antitone_univariateEigenvalue S₁)
          (tendsto_univariateEigenvalue_atTop_zero hS₁) hpos1 (hxk_mem k hk)
      rw [Real.log_mul (mul_ne_zero hfac_ne hm_ne) hprod_ne, Real.log_mul hfac_ne hm_ne,
        Real.log_pow, Real.log_prod fun k hk ↦ (Nat.cast_pos.mpr <|
          one_le_jCount (antitone_univariateEigenvalue S₁)
            (tendsto_univariateEigenvalue_atTop_zero hS₁) hpos1 (hxk_mem k hk)).ne'] at h1
      exact h1
  have hfac_log : Real.log ((d : ℕ).factorial : ℝ) ≤ (d : ℝ) * Real.log (d : ℝ) := by
    have h1 := Real.log_le_log (Nat.cast_pos.mpr (Nat.factorial_pos _))
      (Nat.cast_le.mpr (Nat.factorial_le_pow (d : ℕ)))
    push_cast at h1
    rwa [Real.log_pow] at h1
  have hmd_log :
      (d : ℝ) * Real.log (d : ℝ) + (d : ℝ) * Real.log (topMultiplicity S₁ : ℝ) =
        (d : ℝ) * Real.log ((topMultiplicity S₁ : ℝ) * (d : ℝ)) := by
    rw [Real.log_mul (Nat.cast_pos.mpr (topMultiplicity S₁).pos).ne'
      (Nat.cast_pos.mpr d.pos).ne']; ring
  have hlog_ε'_inv :
      Real.log ε'⁻¹ = Real.log ε⁻¹ + ((d : ℝ) / 2) * Real.log (univariateEigenvalue S₁ 1) := by
    have hinv : ε'⁻¹ = ε⁻¹ * (univariateEigenvalue S₁ 1) ^ ((d : ℝ) / 2) := by
      dsimp only [ε']; field_simp
    rw [hinv, Real.log_mul (inv_ne_zero hε.1.ne') (Real.rpow_pos_of_pos hpos1 _).ne',
      Real.log_rpow hpos1]
  have hterm_le : ∀ k ∈ Finset.Icc 1 (d : ℕ),
      Real.log (jCount (univariateEigenvalue S₁) (ε' ^ (1 / (k : ℝ))) : ℝ) ≤
        bRatio (univariateEigenvalue S₁) t (ε' ^ (1 / (k : ℝ))) * (1 / (k : ℝ) ^ t) *
          ((2 : ℝ) ^ t * (Real.log ε⁻¹) ^ t +
            (d : ℝ) ^ t * (Real.log (univariateEigenvalue S₁ 1)) ^ t) := by
    intro k hk
    have hmem := hxk_mem k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast Nat.succ_le_iff.mp (Finset.mem_Icc.mp hk).1
    rw [log_jCount_eq_bRatio_mul t hmem]
    have hlog_xk : Real.log ((ε' ^ (1 / (k : ℝ)))⁻¹) = (1 / (k : ℝ)) * Real.log ε'⁻¹ := by
      rw [← Real.rpow_neg hε'_pos.le, Real.log_rpow hε'_pos, Real.log_inv ε']; ring
    rw [hlog_xk, Real.mul_rpow (one_div_nonneg.mpr hk_pos.le)
      (Real.log_nonneg ((one_lt_inv₀ hε'_mem.1).mpr hε'_mem.2).le),
      Real.div_rpow zero_le_one hk_pos.le t, Real.one_rpow]
    have hhalf_nn : 0 ≤ (d : ℝ) / 2 := div_nonneg (Nat.cast_nonneg _) zero_le_two
    have hlog1_nn : 0 ≤ Real.log (univariateEigenvalue S₁ 1) := (Real.log_pos hlam1).le
    have hconv := rpow_add_le_two_rpow_mul
      (Real.log_nonneg ((one_lt_inv₀ hε.1).mpr hε.2).le)
      (mul_nonneg hhalf_nn hlog1_nn) ht
    rw [← hlog_ε'_inv] at hconv
    have h2d : (2 : ℝ) ^ t * (((d : ℝ) / 2) * Real.log (univariateEigenvalue S₁ 1)) ^ t =
        (d : ℝ) ^ t * (Real.log (univariateEigenvalue S₁ 1)) ^ t := by
      rw [Real.mul_rpow hhalf_nn hlog1_nn, ← mul_assoc,
        ← Real.mul_rpow zero_le_two hhalf_nn, mul_div_cancel₀ _ two_ne_zero]
    have hb_nn : 0 ≤ bRatio (univariateEigenvalue S₁) t (ε' ^ (1 / (k : ℝ))) := by
      rw [bRatio_def]; exact div_nonneg Real.posLog_nonneg (Real.rpow_nonneg
        (Real.log_nonneg ((one_lt_inv₀ hmem.1).mpr hmem.2).le) t)
    have hmul_le :
        (Real.log ε'⁻¹) ^ t ≤
          (2 : ℝ) ^ t * (Real.log ε⁻¹) ^ t +
            (d : ℝ) ^ t * (Real.log (univariateEigenvalue S₁ 1)) ^ t := by
      linarith
    calc bRatio (univariateEigenvalue S₁) t (ε' ^ (1 / (k : ℝ))) *
            ((1 / (k : ℝ) ^ t) * (Real.log ε'⁻¹) ^ t)
        ≤ bRatio (univariateEigenvalue S₁) t (ε' ^ (1 / (k : ℝ))) *
            ((1 / (k : ℝ) ^ t) *
              ((2 : ℝ) ^ t * (Real.log ε⁻¹) ^ t +
                (d : ℝ) ^ t * (Real.log (univariateEigenvalue S₁ 1)) ^ t)) := by
          gcongr
      _ = _ := by ring
  have hsum_le :
      (∑ k ∈ Finset.Icc 1 (d : ℕ),
        Real.log (jCount (univariateEigenvalue S₁) (ε' ^ (1 / (k : ℝ))) : ℝ)) ≤
        ((2 : ℝ) ^ t * (Real.log ε⁻¹) ^ t +
          (d : ℝ) ^ t * (Real.log (univariateEigenvalue S₁ 1)) ^ t) *
          ∑ k ∈ Finset.Icc 1 (d : ℕ),
            bRatio (univariateEigenvalue S₁) t (ε' ^ (1 / (k : ℝ))) * (1 / (k : ℝ) ^ t) := by
    calc ∑ k ∈ Finset.Icc 1 (d : ℕ),
          Real.log (jCount (univariateEigenvalue S₁) (ε' ^ (1 / (k : ℝ))) : ℝ)
        ≤ ∑ k ∈ Finset.Icc 1 (d : ℕ),
            bRatio (univariateEigenvalue S₁) t (ε' ^ (1 / (k : ℝ))) * (1 / (k : ℝ) ^ t) *
              ((2 : ℝ) ^ t * (Real.log ε⁻¹) ^ t +
                (d : ℝ) ^ t * (Real.log (univariateEigenvalue S₁ 1)) ^ t) :=
          Finset.sum_le_sum hterm_le
      _ = _ := by rw [← Finset.sum_mul, mul_comm]
  linarith

/-- Convergence $\sum_{k=1}^d b((\varepsilon / \lambda_1^{d/2})^{1/k}) k^{-t} \to 0$ along
`tractabilityFilter` under `HasLogDecay (univariateEigenvalue S₁) t` for $\lambda_1 > 1, t > 1$. -/
theorem tendsto_sum_bRatio_div_rpow {S₁ : H₁ →L[ℝ] G₁} (hS₁ : IsCompactOperator S₁)
    (hlam1 : 1 < univariateEigenvalue S₁ 1) {t : ℝ} (ht : 1 < t)
    (hdecay : HasLogDecay (univariateEigenvalue S₁) t) :
    Tendsto
      (fun p : IBCDomain ↦
        ∑ k ∈ Finset.Icc 1 (p.2 : ℕ),
          bRatio (univariateEigenvalue S₁) t
            (((p.1 : ℝ) / (univariateEigenvalue S₁ 1) ^ ((p.2 : ℝ) / 2)) ^ (1 / (k : ℝ))) *
            (1 / (k : ℝ) ^ t))
      tractabilityFilter (𝓝 0) := by
  have hpos1 : 0 < univariateEigenvalue S₁ 1 := zero_lt_one.trans hlam1
  let r : ℝ := (univariateEigenvalue S₁ 1) ^ (-(1 / 2 : ℝ))
  have hr_mem : r ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨Real.rpow_pos_of_pos hpos1 _, Real.rpow_lt_one_of_one_lt_of_neg hlam1 (by norm_num)⟩
  obtain ⟨M, hM, hbM⟩ := exists_bdd_bRatio_on_Ioc (antitone_univariateEigenvalue S₁)
    (tendsto_univariateEigenvalue_atTop_zero hS₁) (zero_lt_one.trans ht) hdecay hr_mem
  have hsum_t : Summable (fun k : ℕ ↦ 1 / (k : ℝ) ^ t) :=
    Real.summable_one_div_nat_rpow.mpr ht
  set ζ : ℝ := ∑' k : ℕ, 1 / (k : ℝ) ^ t
  have hlog_lam1 : 0 < Real.log (univariateEigenvalue S₁ 1) := Real.log_pos hlam1
  rw [tendsto_tractabilityFilter_nhds_zero_iff]
  intro δ hδ
  let δ' : ℝ := δ / (ζ + M + 1)
  have hδ' : 0 < δ' := by positivity
  have hpart_lim : Tendsto (fun n : ℕ ↦ ζ - ∑ k ∈ Finset.range n, 1 / (k : ℝ) ^ t) atTop (𝓝 0) := by
    simpa [ζ, sub_self] using (tendsto_const_nhds (x := ζ)).sub hsum_t.hasSum.tendsto_sum_nat
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp ((tendsto_order.mp hpart_lim).2 δ' hδ')
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.eventually_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp
      ((tendsto_order.mp (tendsto_bRatio_nhdsGT_zero (antitone_univariateEigenvalue S₁)
        (tendsto_univariateEigenvalue_atTop_zero hS₁) (zero_lt_one.trans ht) hdecay)).2 δ' hδ'))
  let η : ℝ := min (δ₁ / 2) (1 / 2)
  have hη_pos : 0 < η := lt_min (half_pos hδ₁_pos) (by norm_num)
  have hη_lt1 : η < 1 := (min_le_right _ _).trans_lt (by norm_num)
  let target : ℝ := η ^ (N₀ + 1)
  have htarget_pos : 0 < target := pow_pos hη_pos _
  let D₃ : ℕ := Nat.ceil (2 * Real.log target⁻¹ / Real.log (univariateEigenvalue S₁ 1)) + 1
  refine ⟨(D₃ : ℝ) + target⁻¹ + 1, fun ε hε d hR ↦ ?_⟩
  let ε' : ℝ := ε / (univariateEigenvalue S₁ 1) ^ ((d : ℝ) / 2)
  have hε'_pos : 0 < ε' := div_pos hε.1 (Real.rpow_pos_of_pos hpos1 _)
  have hε'_le_pow : ε' ≤ (univariateEigenvalue S₁ 1) ^ (-((d : ℝ) / 2)) := by
    calc ε' ≤ 1 / (univariateEigenvalue S₁ 1) ^ ((d : ℝ) / 2) :=
          div_le_div_of_nonneg_right hε.2.le (Real.rpow_nonneg hpos1.le _)
      _ = (univariateEigenvalue S₁ 1) ^ (-((d : ℝ) / 2)) := by
          rw [one_div, ← Real.rpow_neg hpos1.le]
  have hxk_mem : ∀ k ∈ Finset.Icc 1 (d : ℕ), ε' ^ (1 / (k : ℝ)) ∈ Set.Ioc (0 : ℝ) r := by
    intro k hk
    have hk_mem := Finset.mem_Icc.mp hk
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_mem.1
    have hkd : (k : ℝ) ≤ (d : ℝ) := by exact_mod_cast hk_mem.2
    have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
    refine ⟨Real.rpow_pos_of_pos hε'_pos _, ?_⟩
    have hexp_le : -((d : ℝ) / 2) * (1 / (k : ℝ)) ≤ -(1 / 2 : ℝ) := by
      have h1 : (1 : ℝ) ≤ (d : ℝ) / (k : ℝ) := (one_le_div hk_pos).mpr hkd
      have h2 : -((d : ℝ) / 2) * (1 / (k : ℝ)) = -((d : ℝ) / (k : ℝ)) / 2 := by ring
      linarith
    calc ε' ^ (1 / (k : ℝ))
        ≤ ((univariateEigenvalue S₁ 1) ^ (-((d : ℝ) / 2))) ^ (1 / (k : ℝ)) :=
          Real.rpow_le_rpow hε'_pos.le hε'_le_pow (one_div_nonneg.mpr hk_pos.le)
      _ = (univariateEigenvalue S₁ 1) ^ (-((d : ℝ) / 2) * (1 / (k : ℝ))) :=
          (Real.rpow_mul hpos1.le _ _).symm
      _ ≤ r := Real.rpow_le_rpow_of_exponent_le hlam1.le hexp_le
  have hsum_nn : 0 ≤ ∑ k ∈ Finset.Icc 1 (d : ℕ),
      bRatio (univariateEigenvalue S₁) t (ε' ^ (1 / (k : ℝ))) * (1 / (k : ℝ) ^ t) :=
    Finset.sum_nonneg fun k hk ↦ mul_nonneg (hbM _ (hxk_mem k hk)).1 (by positivity)
  rw [abs_of_nonneg hsum_nn]
  have hε'_lt_target : ε' < target := by
    rcases le_or_gt D₃ (d : ℕ) with hd3 | hd3
    · have hlog_ge : 2 * Real.log target⁻¹ / Real.log (univariateEigenvalue S₁ 1) < (d : ℝ) := by
        have h1 : (D₃ : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd3
        have h2 : 2 * Real.log target⁻¹ / Real.log (univariateEigenvalue S₁ 1) ≤
            (Nat.ceil (2 * Real.log target⁻¹ / Real.log (univariateEigenvalue S₁ 1)) : ℝ) :=
          Nat.le_ceil _
        have h3 : (D₃ : ℝ) =
            (Nat.ceil (2 * Real.log target⁻¹ / Real.log (univariateEigenvalue S₁ 1)) : ℝ) + 1 := by
          dsimp only [D₃]; push_cast; ring
        linarith
      have hmul := (div_lt_iff₀ hlog_lam1).mp hlog_ge
      have hlog_pow :
          Real.log target⁻¹ < Real.log ((univariateEigenvalue S₁ 1) ^ ((d : ℝ) / 2)) := by
        rw [Real.log_rpow hpos1]; linarith
      have hpow_gt := (Real.log_lt_log_iff (inv_pos.mpr htarget_pos)
        (Real.rpow_pos_of_pos hpos1 _)).mp hlog_pow
      rw [inv_lt_comm₀ htarget_pos (Real.rpow_pos_of_pos hpos1 _)] at hpow_gt
      calc ε' < 1 / (univariateEigenvalue S₁ 1) ^ ((d : ℝ) / 2) :=
            div_lt_div_of_pos_right hε.2 (Real.rpow_pos_of_pos hpos1 _)
        _ < target := by rwa [one_div]
    · have hεinv_gt : target⁻¹ < ε⁻¹ := by
        have hd_lt_D3 : (d : ℝ) < (D₃ : ℝ) := by exact_mod_cast hd3
        linarith
      have hε_lt_target : ε < target := (inv_lt_inv₀ htarget_pos hε.1).mp hεinv_gt
      have hpow_gt1 : 1 < (univariateEigenvalue S₁ 1) ^ ((d : ℝ) / 2) :=
        Real.one_lt_rpow hlam1 (by positivity)
      exact (div_lt_self hε.1 hpow_gt1).trans hε_lt_target
  have hb_small : ∀ k ∈ Finset.Icc 1 N₀,
      bRatio (univariateEigenvalue S₁) t (ε' ^ (1 / (k : ℝ))) < δ' := by
    intro k hk
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
    have hk_le : (k : ℝ) ≤ ((N₀ + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_succ_of_le (Finset.mem_Icc.mp hk).2
    have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
    have hxk_pos : 0 < ε' ^ (1 / (k : ℝ)) := Real.rpow_pos_of_pos hε'_pos _
    have hxk_lt_η : ε' ^ (1 / (k : ℝ)) < η := by
      calc ε' ^ (1 / (k : ℝ))
          < target ^ (1 / (k : ℝ)) :=
            Real.rpow_lt_rpow hε'_pos.le hε'_lt_target (one_div_pos.mpr hk_pos)
        _ = η ^ (((N₀ + 1 : ℕ) : ℝ) / (k : ℝ)) := by
            dsimp only [target]
            rw [← Real.rpow_natCast, ← Real.rpow_mul hη_pos.le, mul_one_div]
        _ ≤ η ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge hη_pos hη_lt1.le ((one_le_div hk_pos).mpr hk_le)
        _ = η := Real.rpow_one η
    have hdist : dist (ε' ^ (1 / (k : ℝ))) 0 < δ₁ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hxk_pos]
      exact hxk_lt_η.trans_le ((min_le_left _ _).trans (half_lt_self hδ₁_pos).le)
    exact hδ₁ hdist hxk_pos
  have hsum_le_ζ : (∑ k ∈ Finset.Icc 1 (d : ℕ), 1 / (k : ℝ) ^ t) ≤ ζ := by
    rw [show Finset.Icc 1 (d : ℕ) = (Finset.range ((d : ℕ) + 1)).erase 0 by
      ext k; simp; omega]
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
      (fun _ _ _ ↦ by positivity)).trans (hsum_t.sum_le_tsum _ fun _ _ ↦ by positivity)
  have htail_lt : (∑' k : ℕ, 1 / ((k + (N₀ + 1) : ℕ) : ℝ) ^ t) < δ' := by
    have h1 := hN₀ (N₀ + 1) (Nat.le_add_right N₀ 1)
    have hsplit := hsum_t.sum_add_tsum_nat_add (N₀ + 1)
    change (∑ k ∈ Finset.range (N₀ + 1), 1 / (k : ℝ) ^ t) +
      (∑' k : ℕ, 1 / ((k + (N₀ + 1) : ℕ) : ℝ) ^ t) = ζ at hsplit
    linarith
  have hsum_split :
      (∑ k ∈ Finset.Icc 1 (d : ℕ),
        bRatio (univariateEigenvalue S₁) t (ε' ^ (1 / (k : ℝ))) * (1 / (k : ℝ) ^ t)) =
      (∑ k ∈ (Finset.Icc 1 (d : ℕ)).filter (· ≤ N₀),
        bRatio (univariateEigenvalue S₁) t (ε' ^ (1 / (k : ℝ))) * (1 / (k : ℝ) ^ t)) +
      (∑ k ∈ (Finset.Icc 1 (d : ℕ)).filter (fun k ↦ ¬ k ≤ N₀),
        bRatio (univariateEigenvalue S₁) t (ε' ^ (1 / (k : ℝ))) * (1 / (k : ℝ) ^ t)) :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have hhead_le :
      (∑ k ∈ (Finset.Icc 1 (d : ℕ)).filter (· ≤ N₀),
        bRatio (univariateEigenvalue S₁) t (ε' ^ (1 / (k : ℝ))) * (1 / (k : ℝ) ^ t)) ≤
        δ' * ζ := by
    calc ∑ k ∈ (Finset.Icc 1 (d : ℕ)).filter (· ≤ N₀),
          bRatio (univariateEigenvalue S₁) t (ε' ^ (1 / (k : ℝ))) * (1 / (k : ℝ) ^ t)
        ≤ ∑ k ∈ (Finset.Icc 1 (d : ℕ)).filter (· ≤ N₀), δ' * (1 / (k : ℝ) ^ t) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hk_mem := Finset.mem_filter.mp hk
          exact mul_le_mul_of_nonneg_right
            (hb_small k (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk_mem.1).1, hk_mem.2⟩)).le
            (by positivity)
      _ = δ' * ∑ k ∈ (Finset.Icc 1 (d : ℕ)).filter (· ≤ N₀), 1 / (k : ℝ) ^ t := by
          rw [← Finset.mul_sum]
      _ ≤ δ' * ζ := mul_le_mul_of_nonneg_left
          ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ ↦ by positivity)).trans hsum_le_ζ) hδ'.le
  have htail_le :
      (∑ k ∈ (Finset.Icc 1 (d : ℕ)).filter (fun k ↦ ¬ k ≤ N₀),
        bRatio (univariateEigenvalue S₁) t (ε' ^ (1 / (k : ℝ))) * (1 / (k : ℝ) ^ t)) ≤
        M * δ' := by
    have hsub_image :
        (Finset.Icc 1 (d : ℕ)).filter (fun k ↦ ¬ k ≤ N₀) ⊆
          (Finset.range ((d : ℕ) + 1)).image (· + (N₀ + 1)) := by
      intro k hk
      obtain ⟨hk_Icc, hk_not⟩ := Finset.mem_filter.mp hk
      have hk_le_d : k ≤ (d : ℕ) := (Finset.mem_Icc.mp hk_Icc).2
      have hk_ge : N₀ + 1 ≤ k := Nat.not_le.mp hk_not
      exact Finset.mem_image.mpr ⟨k - (N₀ + 1), Finset.mem_range.mpr (by omega), by omega⟩
    have hshift_sum : Summable (fun m : ℕ ↦ 1 / ((m + (N₀ + 1) : ℕ) : ℝ) ^ t) :=
      hsum_t.comp_injective (add_left_injective (N₀ + 1))
    calc ∑ k ∈ (Finset.Icc 1 (d : ℕ)).filter (fun k ↦ ¬ k ≤ N₀),
          bRatio (univariateEigenvalue S₁) t (ε' ^ (1 / (k : ℝ))) * (1 / (k : ℝ) ^ t)
        ≤ ∑ k ∈ (Finset.Icc 1 (d : ℕ)).filter (fun k ↦ ¬ k ≤ N₀), M * (1 / (k : ℝ) ^ t) :=
          Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_right
            (hbM _ (hxk_mem k (Finset.mem_filter.mp hk).1)).2 (by positivity)
      _ = M * ∑ k ∈ (Finset.Icc 1 (d : ℕ)).filter (fun k ↦ ¬ k ≤ N₀), 1 / (k : ℝ) ^ t := by
          rw [← Finset.mul_sum]
      _ ≤ M * ∑ k ∈ (Finset.range ((d : ℕ) + 1)).image (· + (N₀ + 1)), 1 / (k : ℝ) ^ t :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg hsub_image fun _ _ _ ↦ by positivity) hM
      _ = M * ∑ m ∈ Finset.range ((d : ℕ) + 1), 1 / ((m + (N₀ + 1) : ℕ) : ℝ) ^ t := by
          rw [Finset.sum_image (fun _ _ _ _ h ↦ add_right_cancel h)]
      _ ≤ M * ∑' m : ℕ, 1 / ((m + (N₀ + 1) : ℕ) : ℝ) ^ t :=
          mul_le_mul_of_nonneg_left (hshift_sum.sum_le_tsum _ fun _ _ ↦ by positivity) hM
      _ ≤ M * δ' := mul_le_mul_of_nonneg_left htail_lt.le hM
  have hbd : δ' * (ζ + M) < δ := by
    dsimp only [δ']
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith [mul_pos hδ (by norm_num : (0 : ℝ) < 1)]
  linarith

end NormalizedProblem

end Papers.arxiv_2606_13339
