module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zach Hunter, Aleksa Milojević, Benny
   Sudakov, Istvan Tomon, "Communication Complexity of Disjointness under Product
   Distributions", arXiv:2603.19490 (v1), https://arxiv.org/abs/2603.19490v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.CommunicationComplexity.Distributional
public import PaperLib.InformationTheory.KullbackLeibler.Substate
public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2603_19490.ProductDistributional

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Distributional Complexity of Disjointness under Bounded Mutual Information

This module formalizes Section 4 and Theorem 1 of Zach Hunter, Aleksa Milojević, Benny Sudakov,
and Istvan Tomon, *Communication Complexity of Disjointness under Product Distributions*
(`arXiv:2603.19490v1`), deriving the $O(\sqrt{n(k + 1)/\varepsilon})$ distributional
communication complexity upper bound for set disjointness under arbitrary joint distributions
with bounded mutual information $I(A : B) \le k$:

1. **Subset-supremum total variation and the Substate theorem**: `pmfTVDist_eq_sup'_abs_sum_sub`
   identifies normalized total variation distance on finite probability mass functions with
   $\max_{S} |\mu(S) - \nu(S)|$, and `substate_theorem` restates the Classical Substate Theorem
   of Jain, Radhakrishnan, and Sen (2002) in this form via `InformationTheory.exists_substate_pmf`.
2. **Distributional complexity under bounded mutual information**:
   `distCommComplexity_disjFn_le_of_mutualInfoBits_le` combines the Substate theorem at
   error $\varepsilon / 2$ with the product-distribution communication tree
   `exists_product_disj_commTree` at error
   $\varepsilon' = \varepsilon \cdot 2^{-(8(k+1)/\varepsilon + 1)}$ to establish
   $D^\mu_\varepsilon(\mathsf{DISJ}_n) \le 3632 \sqrt{n(k + 1)/\varepsilon}$ for all
   $\varepsilon \in (0, 1/2)$ and $I(A : B)_\mu \le k$.
3. **Concrete non-vacuity witnesses on $n = 3$**: `exists_disj_product_nonvacuous_witness` and
   `exists_disj_correlated_nonvacuous_witness` verify joint satisfiability of the hypotheses in
   both the uniform product-distribution regime ($\varepsilon = 27/64$, $k = 0$) and a genuinely
   correlated diagonal coupling regime ($I(A : B) = 3$, $\varepsilon = 1/4$, $k = 3$).

## Main declarations

- `Papers.arxiv_2603_19490.pmfTVDist_eq_sup'_abs_sum_sub`.
- `Papers.arxiv_2603_19490.substate_theorem`.
- `Papers.arxiv_2603_19490.distCommComplexity_disjFn_le_of_mutualInfoBits_le`.
- `Papers.arxiv_2603_19490.exists_disj_product_nonvacuous_witness`.
- `Papers.arxiv_2603_19490.exists_disj_correlated_nonvacuous_witness`.

## Source correspondence

- `main.tex` (`arXiv:2603.19490v1`), Section 1
  (`\label{thm:main_MI}`, lines 165–168) and Section 4 (`\label{sec:mutual}`, lines 246–265):
  - Total variation distance $\|\mu - \nu\|_{\mathrm{TV}} =
    \max_{S \subseteq \mathcal{A} \times \mathcal{B}} |\mu(S) - \nu(S)|$ (line 250):
    `pmfTVDist_eq_sup'_abs_sum_sub`.
  - Substate theorem (`\label{thm:substate}`, lines 252–254): `substate_theorem`.
  - Distributional communication complexity bound
    $D^\mu_\varepsilon(\mathsf{DISJ}_n) \le O(\sqrt{n(k + 1)/\varepsilon})$
    (`\label{thm:main_MI}`, lines 165–168, proof lines 258–264):
    `distCommComplexity_disjFn_le_of_mutualInfoBits_le`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators ENNReal

namespace Papers.arxiv_2603_19490

/-! ### Total variation distance and the Substate theorem -/

/-- Normalized total variation distance on a finite type $\alpha$ coincides with the maximum
absolute difference $|\mu(S) - \nu(S)|$ over all subsets $S \subseteq \alpha$. -/
theorem pmfTVDist_eq_sup'_abs_sum_sub {α : Type*} [Fintype α] (μ ν : PMF α) :
    InformationTheory.pmfTVDist μ ν =
      (Finset.univ : Finset (Finset α)).sup' Finset.univ_nonempty
        (fun S ↦ |∑ x ∈ S, (μ x).toReal - ∑ x ∈ S, (ν x).toReal|) := by
  classical
  refine le_antisymm ?_
    (Finset.sup'_le _ _ fun S _ ↦ InformationTheory.abs_sum_sub_le_pmfTVDist μ ν S)
  let d : α → ℝ := fun x ↦ (μ x).toReal - (ν x).toReal
  let P : Finset α := Finset.univ.filter (fun x ↦ 0 ≤ d x)
  have hsum_all : ∑ x : α, d x = 0 := by
    simp only [d, Finset.sum_sub_distrib, μ.sum_toReal_eq_one, ν.sum_toReal_eq_one, sub_self]
  have hsplit : ∑ x ∈ P, d x + ∑ x ∈ Pᶜ, d x = 0 := by
    rw [Finset.sum_add_sum_compl, hsum_all]
  have hcompl : ∑ x ∈ Pᶜ, d x = -(∑ x ∈ P, d x) := eq_neg_of_add_eq_zero_right hsplit
  have hP_pos : ∑ x ∈ P, |d x| = ∑ x ∈ P, d x :=
    Finset.sum_congr rfl fun x hx ↦ abs_of_nonneg (Finset.mem_filter.mp hx).2
  have hPc_neg : ∑ x ∈ Pᶜ, |d x| = -(∑ x ∈ Pᶜ, d x) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hnot : ¬ 0 ≤ d x := fun h0 ↦
      Finset.mem_compl.mp hx (Finset.mem_filter.mpr ⟨Finset.mem_univ x, h0⟩)
    exact abs_of_neg (not_le.mp hnot)
  have htv_eq : InformationTheory.pmfTVDist μ ν = ∑ x ∈ P, d x := by
    rw [InformationTheory.pmfTVDist_def, ← Finset.sum_add_sum_compl P (fun x ↦ |d x|),
      hP_pos, hPc_neg, hcompl, neg_neg]
    ring
  rw [htv_eq]
  have habs : ∑ x ∈ P, d x ≤ |∑ x ∈ P, (μ x).toReal - ∑ x ∈ P, (ν x).toReal| := by
    rw [← Finset.sum_sub_distrib]
    exact le_abs_self _
  exact habs.trans (Finset.le_sup'
    (fun S : Finset α ↦ |∑ x ∈ S, (μ x).toReal - ∑ x ∈ S, (ν x).toReal|)
    (Finset.mem_univ P))

/-- **Classical Substate Theorem** (Jain, Radhakrishnan, and Sen, 2002): for every joint
probability mass function $\mu$ on a finite product space $\alpha \times \beta$ with
$I(A : B)_\mu \le k$ and every $\varepsilon > 0$, there exists a joint probability mass function
$\nu$ on $\alpha \times \beta$ satisfying
$\max_{S \subseteq \alpha \times \beta} |\mu(S) - \nu(S)| \le \varepsilon$ and
$I_\infty(\nu) \le 4(k + 1)/\varepsilon$. -/
theorem substate_theorem {α β : Type*} [Fintype α] [Fintype β]
    (μ : PMF (α × β)) {ε k : ℝ} (hε : 0 < ε)
    (hI : InformationTheory.mutualInfoBits μ ≤ k) :
    ∃ ν : PMF (α × β),
      (Finset.univ : Finset (Finset (α × β))).sup' Finset.univ_nonempty
        (fun S ↦ |∑ p ∈ S, (μ p).toReal - ∑ p ∈ S, (ν p).toReal|) ≤ ε ∧
      InformationTheory.maxMutualInfoBits ν ≤ 4 * (k + 1) / ε := by
  obtain ⟨ν, htv, hmax⟩ := InformationTheory.exists_substate_pmf μ hε hI
  exact ⟨ν, (pmfTVDist_eq_sup'_abs_sum_sub μ ν).symm.trans_le htv, hmax⟩

/-! ### Distributional complexity under bounded mutual information -/

/-- Distributional communication complexity of $n$-bit set disjointness under any joint
distribution $\mu$ on $2^{[n]} \times 2^{[n]}$ with base-2 mutual information
$I(A : B)_\mu \le k$ satisfies
$D^\mu_\varepsilon(\mathsf{DISJ}_n) \le O(\sqrt{n(k + 1)/\varepsilon})$
for all $\varepsilon \in (0, 1/2)$ (with explicit constant $3632$). -/
theorem distCommComplexity_disjFn_le_of_mutualInfoBits_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (μ : PMF (Finset (Fin n) × Finset (Fin n))) (ε k : ℝ),
      0 < ε → ε < 1 / 2 → InformationTheory.mutualInfoBits μ ≤ k →
      (CommunicationComplexity.distCommComplexity μ ε
        (CommunicationComplexity.disjFn n) : ℝ) ≤
        C * Real.sqrt ((n : ℝ) * (k + 1) / ε) := by
  classical
  refine ⟨3632, by norm_num, fun n μ ε k hε₀ hε₁ hI ↦ ?_⟩
  have hk₀ : 0 ≤ k := (InformationTheory.mutualInfoBits_nonneg μ).trans hI
  obtain ⟨ν, htv, hmax⟩ := InformationTheory.exists_substate_pmf μ (half_pos hε₀) hI
  set M : ℝ := 8 * (k + 1) / ε
  have hM_pos : 0 < M := by positivity
  have hmax_M : InformationTheory.maxMutualInfoBits ν ≤ M := by
    have h4 : 4 * (k + 1) / (ε / 2) = M := by dsimp [M]; ring
    linarith
  set νA : PMF (Finset (Fin n)) := ν.map Prod.fst
  set νB : PMF (Finset (Fin n)) := ν.map Prod.snd
  set ε' : ℝ := ε * (2 : ℝ) ^ (-(M + 1))
  have hε'_pos : 0 < ε' := by positivity
  have hpow_lt_one : (2 : ℝ) ^ (-(M + 1)) < 1 := by
    have hexp : -(M + 1) < (0 : ℝ) := by linarith
    simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hexp
  have hε'_lt : ε' < 1 / 2 := by
    have h1 : ε' < ε * 1 := mul_lt_mul_of_pos_left hpow_lt_one hε₀
    linarith
  obtain ⟨T, hdepth, herr_prod⟩ := exists_product_disj_commTree n νA νB hε'_pos hε'_lt
  have herr_ν :
      CommunicationComplexity.distTreeError ν T (CommunicationComplexity.disjFn n) ≤
        (2 : ℝ) ^ M *
          CommunicationComplexity.distTreeError (νA.prod νB) T
            (CommunicationComplexity.disjFn n) := by
    rw [CommunicationComplexity.distTreeError_def, CommunicationComplexity.distTreeError_def,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun p _ ↦ ?_
    split_ifs with heval
    · simp
    · have hpt := InformationTheory.toReal_le_two_rpow_maxMutualInfoBits_mul ν p.1 p.2
      have hpow_le : (2 : ℝ) ^ InformationTheory.maxMutualInfoBits ν ≤ (2 : ℝ) ^ M :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hmax_M
      have hprod_toReal : ((νA.prod νB) p).toReal = (νA p.1).toReal * (νB p.2).toReal := by
        rw [PMF.prod_apply, ENNReal.toReal_mul]
      have hmarg_nn : 0 ≤ (νA p.1).toReal * (νB p.2).toReal :=
        mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
      calc (ν p).toReal
          ≤ (2 : ℝ) ^ InformationTheory.maxMutualInfoBits ν *
              (νA p.1).toReal * (νB p.2).toReal := hpt
        _ = (2 : ℝ) ^ InformationTheory.maxMutualInfoBits ν *
              ((νA p.1).toReal * (νB p.2).toReal) := by ring
        _ ≤ (2 : ℝ) ^ M * ((νA p.1).toReal * (νB p.2).toReal) :=
            mul_le_mul_of_nonneg_right hpow_le hmarg_nn
        _ = (2 : ℝ) ^ M * ((νA.prod νB) p).toReal := by rw [hprod_toReal]
  have herr_ν_half :
      CommunicationComplexity.distTreeError ν T (CommunicationComplexity.disjFn n) ≤ ε / 2 := by
    calc CommunicationComplexity.distTreeError ν T (CommunicationComplexity.disjFn n)
        ≤ (2 : ℝ) ^ M *
            CommunicationComplexity.distTreeError (νA.prod νB) T
              (CommunicationComplexity.disjFn n) := herr_ν
      _ ≤ (2 : ℝ) ^ M * ε' :=
          mul_le_mul_of_nonneg_left herr_prod (Real.rpow_nonneg (by norm_num) M)
      _ = ε * ((2 : ℝ) ^ M * (2 : ℝ) ^ (-(M + 1))) := by dsimp [ε']; ring
      _ = ε * (2 : ℝ) ^ (M + -(M + 1)) := by rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      _ = ε * (2 : ℝ) ^ (-1 : ℝ) := by
          have hexp : M + -(M + 1) = (-1 : ℝ) := by ring
          rw [hexp]
      _ = ε / 2 := by
          rw [Real.rpow_neg_one]
          ring
  let S : Finset (Finset (Fin n) × Finset (Fin n)) :=
    Finset.univ.filter (fun p ↦ T.reachLabel p.1 p.2 ≠ CommunicationComplexity.disjFn n p)
  have herr_eq_sum : ∀ ρ : PMF (Finset (Fin n) × Finset (Fin n)),
      CommunicationComplexity.distTreeError ρ T (CommunicationComplexity.disjFn n) =
        ∑ p ∈ S, (ρ p).toReal := by
    intro ρ
    rw [CommunicationComplexity.distTreeError_def, Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases h : T.reachLabel p.1 p.2 = CommunicationComplexity.disjFn n p <;> simp [h]
  have herr_μ :
      CommunicationComplexity.distTreeError μ T (CommunicationComplexity.disjFn n) ≤ ε := by
    have hdiff :
        CommunicationComplexity.distTreeError μ T (CommunicationComplexity.disjFn n) -
          CommunicationComplexity.distTreeError ν T (CommunicationComplexity.disjFn n) ≤
          ε / 2 := by
      rw [herr_eq_sum μ, herr_eq_sum ν]
      exact (le_abs_self _).trans ((InformationTheory.abs_sum_sub_le_pmfTVDist μ ν S).trans htv)
    linarith
  have hlog_inv : Real.logb 2 (1 / ε') = Real.logb 2 (1 / ε) + M + 1 := by
    have hinv_eq : 1 / ε' = (1 / ε) * (2 : ℝ) ^ (M + 1) := by
      dsimp [ε']
      rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), one_div, mul_inv, inv_inv, one_div]
    rw [hinv_eq,
      Real.logb_mul (one_div_pos.mpr hε₀).ne' (Real.rpow_pos_of_pos (by norm_num) (M + 1)).ne',
      Real.logb_rpow (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)]
    ring
  have hlog_le : Real.logb 2 (1 / ε) ≤ 2 * (k + 1) / ε := by
    have hlog_nat : Real.log (1 / ε) ≤ 1 / ε := by
      linarith [Real.log_le_sub_one_of_pos (one_div_pos.mpr hε₀)]
    have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hlog2_pos : 0 < Real.log 2 := by linarith
    have hdiv1 : Real.logb 2 (1 / ε) ≤ 2 / ε := by
      rw [Real.logb, div_le_iff₀ hlog2_pos]
      have hmul : (2 / ε) * (1 / 2) ≤ (2 / ε) * Real.log 2 :=
        mul_le_mul_of_nonneg_left hlog2_gt.le (by positivity)
      have hid : (2 / ε) * (1 / 2) = 1 / ε := by field_simp [hε₀.ne']
      linarith
    have h2le : 2 / ε ≤ 2 * (k + 1) / ε :=
      div_le_div_of_nonneg_right (by linarith) hε₀.le
    exact hdiv1.trans h2le
  have hone_le : (1 : ℝ) ≤ (k + 1) / ε := by
    rw [le_div_iff₀ hε₀]
    linarith
  have hlog'_le : Real.logb 2 (1 / ε') ≤ 11 * ((k + 1) / ε) := by
    have hM_eq : M = 8 * ((k + 1) / ε) := by dsimp [M]; ring
    have hlog_le' : Real.logb 2 (1 / ε) ≤ 2 * ((k + 1) / ε) := by
      linarith [show 2 * (k + 1) / ε = 2 * ((k + 1) / ε) by ring]
    linarith
  have hsqrt_le : Real.sqrt ((n : ℝ) * Real.logb 2 (1 / ε')) ≤
      4 * Real.sqrt ((n : ℝ) * (k + 1) / ε) := by
    have harg : (n : ℝ) * Real.logb 2 (1 / ε') ≤ 16 * ((n : ℝ) * (k + 1) / ε) := by
      have hmul : (n : ℝ) * Real.logb 2 (1 / ε') ≤ (n : ℝ) * (11 * ((k + 1) / ε)) :=
        mul_le_mul_of_nonneg_left hlog'_le (Nat.cast_nonneg n)
      have hnn : 0 ≤ (n : ℝ) * (k + 1) / ε := by positivity
      have heq : (n : ℝ) * (11 * ((k + 1) / ε)) = 11 * ((n : ℝ) * (k + 1) / ε) := by ring
      linarith
    calc Real.sqrt ((n : ℝ) * Real.logb 2 (1 / ε'))
        ≤ Real.sqrt (16 * ((n : ℝ) * (k + 1) / ε)) := Real.sqrt_le_sqrt harg
      _ = Real.sqrt 16 * Real.sqrt ((n : ℝ) * (k + 1) / ε) := Real.sqrt_mul (by norm_num) _
      _ = 4 * Real.sqrt ((n : ℝ) * (k + 1) / ε) := by
          rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hcc_nat :
      CommunicationComplexity.distCommComplexity μ ε (CommunicationComplexity.disjFn n) ≤
        2 * T.depth :=
    CommunicationComplexity.distCommComplexity_le_of_commTree hε₀.le T herr_μ
  have hcc_real :
      (CommunicationComplexity.distCommComplexity μ ε
        (CommunicationComplexity.disjFn n) : ℝ) ≤ 2 * (T.depth : ℝ) := by
    exact_mod_cast hcc_nat
  linarith

/-! ### Concrete non-vacuity witnesses on $n = 3$ -/

private lemma sum_disjoint_finset_fin (n : ℕ) :
    (∑ A : Finset (Fin n), ∑ B : Finset (Fin n),
      if Disjoint A B then (1 : ℝ) else 0) = (3 : ℝ) ^ n := by
  classical
  have hinner (A : Finset (Fin n)) :
      (∑ B : Finset (Fin n), if Disjoint A B then (1 : ℝ) else 0) =
        (2 : ℝ) ^ (Finset.univ \ A).card := by
    have hfilt :
        (∑ B : Finset (Fin n), if Disjoint A B then (1 : ℝ) else 0) =
          ((Finset.univ.filter (fun B : Finset (Fin n) ↦ Disjoint A B)).card : ℝ) := by
      rw [← Finset.sum_filter]
      simp
    rw [hfilt]
    have hset :
        Finset.univ.filter (fun B : Finset (Fin n) ↦ Disjoint A B) =
          (Finset.univ \ A).powerset := by
      ext B
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powerset,
        Finset.subset_iff, Finset.mem_sdiff, Finset.disjoint_left]
      exact ⟨fun h x hxB hxA ↦ h hxA hxB, fun h x hxA hxB ↦ h hxB hxA⟩
    rw [hset, Finset.card_powerset]
    push_cast
    rfl
  simp_rw [hinner]
  have hbin := Fintype.sum_pow_mul_eq_add_pow (Fin n) (1 : ℝ) (2 : ℝ)
  simp only [one_pow, one_mul, Fintype.card_fin] at hbin
  have hcard (A : Finset (Fin n)) : (Finset.univ \ A).card = n - A.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ, Fintype.card_fin]
  simp_rw [hcard]
  linarith [show (1 + 2 : ℝ) ^ n = (3 : ℝ) ^ n by norm_num]

private noncomputable def uniformFinset3 : PMF (Finset (Fin 3)) :=
  PMF.ofFintype (fun _ : Finset (Fin 3) ↦ (8⁻¹ : ℝ≥0∞)) (by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num))

private lemma uniformFinset3_toReal (A : Finset (Fin 3)) :
    (uniformFinset3 A).toReal = 1 / 8 := by
  simp only [uniformFinset3, PMF.ofFintype_apply]
  norm_num

private noncomputable def diagFinset3PMF : PMF (Finset (Fin 3) × Finset (Fin 3)) :=
  PMF.ofFintype (fun p : Finset (Fin 3) × Finset (Fin 3) ↦
    if p.1 = p.2 then (8⁻¹ : ℝ≥0∞) else 0) (by
    classical
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const,
      Finset.card_univ, Fintype.card_finset, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num))

private lemma diagFinset3PMF_toReal (A B : Finset (Fin 3)) :
    (diagFinset3PMF (A, B)).toReal = if A = B then (1 / 8 : ℝ) else 0 := by
  simp only [diagFinset3PMF, PMF.ofFintype_apply]
  split_ifs <;> norm_num

private lemma diagFinset3PMF_map_fst (A : Finset (Fin 3)) :
    (diagFinset3PMF.map Prod.fst A).toReal = 1 / 8 := by
  classical
  rw [PMF.map_fst_apply_fintype]
  have hsum : (∑ B : Finset (Fin 3), diagFinset3PMF (A, B)) = (8⁻¹ : ℝ≥0∞) := by
    simp [diagFinset3PMF]
  rw [hsum]
  norm_num

private lemma diagFinset3PMF_map_snd (B : Finset (Fin 3)) :
    (diagFinset3PMF.map Prod.snd B).toReal = 1 / 8 := by
  classical
  rw [PMF.map_snd_apply_fintype]
  have hsum : (∑ A : Finset (Fin 3), diagFinset3PMF (A, B)) = (8⁻¹ : ℝ≥0∞) := by
    simp [diagFinset3PMF, eq_comm]
  rw [hsum]
  norm_num

/-- Concrete non-vacuity witness on $n = 3$ for the independent product-distribution regime:
the uniform distribution $\mu_3$ on $2^{[3]}$ and $\varepsilon = 27 / 64 \in (2^{-3}, 1/2)$
simultaneously satisfy all hypotheses of the disjoint rectangle extraction lemma, the strong
distributional complexity bound, and the mutual-information complexity bound (with $k = 0$). -/
theorem exists_disj_product_nonvacuous_witness :
    ∃ (μA μB : PMF (Finset (Fin 3))) (ε : ℝ),
      (2 : ℝ) ^ (-(3 : ℤ)) < ε ∧ ε < 1 / 2 ∧
      (ε ≤ ∑ A : Finset (Fin 3), ∑ B : Finset (Fin 3),
        if Disjoint A B then (μA A).toReal * (μB B).toReal else 0) ∧
      InformationTheory.mutualInfoBits (μA.prod μB) ≤ 0 := by
  refine ⟨uniformFinset3, uniformFinset3, 27 / 64, ?_, by norm_num, ?_, ?_⟩
  · norm_num
  · have hsum :
        (∑ A : Finset (Fin 3), ∑ B : Finset (Fin 3),
          if Disjoint A B then (uniformFinset3 A).toReal * (uniformFinset3 B).toReal else 0) =
          27 / 64 := by
      have hfactor :
          (∑ A : Finset (Fin 3), ∑ B : Finset (Fin 3),
            if Disjoint A B then (uniformFinset3 A).toReal * (uniformFinset3 B).toReal else 0) =
            (1 / 64 : ℝ) * ∑ A : Finset (Fin 3), ∑ B : Finset (Fin 3),
              if Disjoint A B then (1 : ℝ) else 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun A _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun B _ ↦ ?_
        rw [uniformFinset3_toReal, uniformFinset3_toReal]
        split_ifs <;> ring
      rw [hfactor, sum_disjoint_finset_fin 3]
      norm_num
    linarith
  · rw [InformationTheory.mutualInfoBits_prod]

/-- Concrete non-vacuity witness on $n = 3$ for the correlated mutual-information regime:
the diagonal coupling $\mu$ on $2^{[3]} \times 2^{[3]}$ satisfies $I(A : B)_\mu = 3 > 0$,
inhabiting the bounded mutual-information complexity theorem at $\varepsilon = 1 / 4$ and
$k = 3$ outside the independent product-distribution setting. -/
theorem exists_disj_correlated_nonvacuous_witness :
    ∃ (μ : PMF (Finset (Fin 3) × Finset (Fin 3))) (ε k : ℝ),
      0 < ε ∧ ε < 1 / 2 ∧
      0 < InformationTheory.mutualInfoBits μ ∧
      InformationTheory.mutualInfoBits μ ≤ k := by
  classical
  refine ⟨diagFinset3PMF, 1 / 4, 3, by norm_num, by norm_num, ?_⟩
  have hmi : InformationTheory.mutualInfoBits diagFinset3PMF = 3 := by
    rw [InformationTheory.mutualInfoBits_def]
    have hlog8 : Real.logb 2 8 = 3 := by
      rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num,
        Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
      ring
    have hinner (A : Finset (Fin 3)) :
        (∑ B : Finset (Fin 3), (diagFinset3PMF (A, B)).toReal *
          Real.logb 2 ((diagFinset3PMF (A, B)).toReal /
            ((diagFinset3PMF.map Prod.fst A).toReal *
              (diagFinset3PMF.map Prod.snd B).toReal))) = 3 / 8 := by
      rw [Finset.sum_eq_single A]
      · simp only [diagFinset3PMF_toReal, ↓reduceIte, diagFinset3PMF_map_fst,
          diagFinset3PMF_map_snd]
        have hdiv : ((1 / 8 : ℝ) / ((1 / 8 : ℝ) * (1 / 8 : ℝ))) = 8 := by norm_num
        rw [hdiv, hlog8]
        ring
      · intro B _ hBA
        simp [diagFinset3PMF_toReal, hBA.symm]
      · intro hA
        exact absurd (Finset.mem_univ A) hA
    simp_rw [hinner]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_fin]
    norm_num
  rw [hmi]
  exact ⟨by norm_num, le_rfl⟩

end Papers.arxiv_2603_19490
