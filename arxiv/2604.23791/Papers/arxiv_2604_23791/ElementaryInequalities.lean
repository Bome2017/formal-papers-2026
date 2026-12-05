module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chatchawan Panraksa, "Finite-sample
   Borel--Cantelli inequalities under mixing conditions", arXiv:2604.23791,
   https://arxiv.org/abs/2604.23791, DOI: https://doi.org/10.1016/j.spl.2026.110902. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.TimeSeries.MixingCovariance

import Mathlib.Probability.Distributions.Bernoulli

/-!
# Elementary Mixing Inequalities and Residue-Class Blocking

This module formalizes the elementary exponential, approximate-independence, and covariance
inequalities under $\varphi$-mixing and $\alpha$-mixing together with the residue-class blocking
partition of $\{1, \dots, N\}$ from Section 2 (`sec:prelim`, Lemmas 2.3--2.5 and the blocking
construction) of Chatchawan Panraksa, *Finite-sample Borel--Cantelli inequalities under mixing
conditions* (`arXiv:2604.23791v3`, `manuscript.tex`).

## Main declarations

- **Product-to-exponential inequalities**:
  - `Papers.«arxiv-2604.23791».prod_one_sub_le_exp_neg_sum`,
    `Papers.«arxiv-2604.23791».prod_Icc_one_sub_le_exp_neg_sum`: finite-product upper bounds
    $\prod_{j} (1 - x_j) \le \exp(-\sum_{j} x_j)$ for $x_j \in [0, 1]$.
- **Approximate independence under $\varphi$-mixing**:
  - `Papers.«arxiv-2604.23791».measureReal_biInter_compl_le_prod_min_of_finset_phiMixing`,
    `Papers.«arxiv-2604.23791».prod_min_one_sub_add_le_exp_neg_sum_posPart`,
    `Papers.«arxiv-2604.23791».measureReal_biInter_compl_le_exp_of_finset_phiMixing`: ordered
    finite-set joint non-occurrence bounds under one-sided $\varphi$-mixing control.
  - `Papers.«arxiv-2604.23791».measureReal_biInter_Icc_compl_le_of_phiMixing`,
    `Papers.«arxiv-2604.23791».measureReal_biInter_Icc_compl_le_prod_min_of_phiMixing`,
    `Papers.«arxiv-2604.23791».measureReal_biInter_Icc_compl_le_exp_of_phiMixing`,
    `Papers.«arxiv-2604.23791».measureReal_biInter_Icc_compl_le_of_phiMixing_of_two_le`: interval
    $\{1, \dots, M\}$ joint non-occurrence chain and its $M \ge 2$ specialization.
  - `Papers.«arxiv-2604.23791».measureReal_biInter_Icc_compl_le_unpenalized_first_of_phiMixing`:
    unpenalized first-factor refinement retaining $(1 - \mathbb{P}(C_1))$ at $j = 1$.
  - `Papers.«arxiv-2604.23791».exists_counterexample_phi_approx_indep_neg_phiStar`: fair-coin
    Bernoulli witness at $M = 1$ refuting both inequalities when $\varphi_{\star} < 0$.
- **Strong-mixing event, covariance, and recursion bounds**:
  - `Papers.«arxiv-2604.23791».abs_measureReal_inter_sub_mul_le_of_alphaMixing`,
    `Papers.«arxiv-2604.23791».abs_covariance_indicator_le_of_alphaMixing`,
    `Papers.«arxiv-2604.23791».abs_covariance_le_four_mul_eLpNorm_top_of_alphaMixing`: event-level,
    indicator-covariance, and $L^\infty$ Davydov covariance bounds under $\alpha$-mixing.
  - `Papers.«arxiv-2604.23791».measureReal_biInter_compl_le_prod_add_of_finset_alphaMixing`,
    `Papers.«arxiv-2604.23791».measureReal_biInter_compl_le_exp_add_card_of_finset_alphaMixing`:
    ordered finite-set additive-error recursion bounds under $\alpha$-mixing.
- **Residue-class spacing partition**:
  - `Papers.«arxiv-2604.23791».spacedClass`,
    `Papers.«arxiv-2604.23791».spacedClass_def`,
    `Papers.«arxiv-2604.23791».mem_spacedClass`,
    `Papers.«arxiv-2604.23791».spacedClass_subset_Icc`,
    `Papers.«arxiv-2604.23791».pairwiseDisjoint_spacedClass`,
    `Papers.«arxiv-2604.23791».biUnion_spacedClass_eq_Icc`,
    `Papers.«arxiv-2604.23791».sum_spacedClass_eq_sum_Icc`,
    `Papers.«arxiv-2604.23791».exists_spacedClass_sum_ge_div`,
    `Papers.«arxiv-2604.23791».gap_of_mem_spacedClass`,
    `Papers.«arxiv-2604.23791».card_spacedClass_le_ceil`: definition and partition,
    averaging, gap, and cardinality properties of
    $J_r(L) = \{k \in \{1, \dots, N\} : k \equiv r \pmod{L + 1}\}$.

## Source correspondence

Corresponds to `manuscript.tex` (`arXiv:2604.23791v3`, Section 2, `sec:prelim`):

- Lemma 2.3 (`lem:prodexp`):
  `prod_one_sub_le_exp_neg_sum`, `prod_Icc_one_sub_le_exp_neg_sum`.
- Lemma 2.4 (`lem:phiapprox`, eq. (3), `eq:phiapprox`):
  `measureReal_biInter_compl_le_prod_min_of_finset_phiMixing`,
  `prod_min_one_sub_add_le_exp_neg_sum_posPart`,
  `measureReal_biInter_compl_le_exp_of_finset_phiMixing`,
  `measureReal_biInter_Icc_compl_le_of_phiMixing`,
  `measureReal_biInter_Icc_compl_le_prod_min_of_phiMixing`,
  `measureReal_biInter_Icc_compl_le_exp_of_phiMixing`,
  `measureReal_biInter_Icc_compl_le_of_phiMixing_of_two_le`,
  `exists_counterexample_phi_approx_indep_neg_phiStar`,
  and the unpenalized-first-factor refinement
  `measureReal_biInter_Icc_compl_le_unpenalized_first_of_phiMixing`.
- Lemma 2.5 (`lem:alpha`):
  `abs_measureReal_inter_sub_mul_le_of_alphaMixing`,
  `abs_covariance_indicator_le_of_alphaMixing` (plus supplemental $L^\infty$ Davydov bound
  `abs_covariance_le_four_mul_eLpNorm_top_of_alphaMixing` and finite-set additive-error recursion
  lemmas `measureReal_biInter_compl_le_prod_add_of_finset_alphaMixing`,
  `measureReal_biInter_compl_le_exp_add_card_of_finset_alphaMixing`).
- Section 2, blocking construction (`sec:prelim`):
  `spacedClass`, `spacedClass_def`, `mem_spacedClass`, `spacedClass_subset_Icc`,
  `pairwiseDisjoint_spacedClass`, `biUnion_spacedClass_eq_Icc`, `sum_spacedClass_eq_sum_Icc`,
  `exists_spacedClass_sum_ge_div`, `gap_of_mem_spacedClass`, `card_spacedClass_le_ceil`.

## Formalization Notes

- **Base-case sign condition $\varphi_{\star} \ge 0$ at $M = 1$ in Lemma 2.4 (`lem:phiapprox`,
  `manuscript.tex`)**: For $M \ge 2$, the index range $1 \le r \le M - 1$ is nonempty, so
  $\varphi_{\star} \ge 0$ follows automatically from the nonnegativity of the $\varphi$-mixing
  coefficient (`measureReal_biInter_Icc_compl_le_of_phiMixing_of_two_le`). When $M = 1$, however,
  the range $1 \le r \le M - 1$ is empty and $\varphi_{\star}$ is unconstrained by the mixing
  premise; the base-case step
  $\mathbb{P}(C_1^c) = 1 - u_1 \le \min(1, 1 - u_1 + \varphi_{\star})$ then requires the explicit
  nonnegativity condition $0 \le \varphi_{\star}$ (included in
  `measureReal_biInter_Icc_compl_le_of_phiMixing`). On a fair Bernoulli trial (`Bool`) with
  $C_1 = \{\mathrm{true}\}$ and $\varphi_{\star} = -1/2$, both inequalities in eq. (3)
  (`eq:phiapprox`) fail ($1/2 > 0$ and $1/2 > e^{-1}$; see
  `exists_counterexample_phi_approx_indep_neg_phiStar`). By contrast, the unpenalized first-factor
  bound $\mathbb{P}(\bigcap_{j=1}^M C_j^c) \le (1 - u_1)\prod_{j=2}^M \min(1, 1 - u_j +
  \varphi_{\star})$ holds for all $M \ge 1$ without assuming $0 \le \varphi_{\star}$
  (`measureReal_biInter_Icc_compl_le_unpenalized_first_of_phiMixing`).
-/

@[expose] public section

namespace Papers.arxiv_2604_23791

open MeasureTheory ProbabilityTheory
open scoped ENNReal

/-! ### Product-to-exponential inequalities -/

section ProductToExp

/-- For any finite family of scalars $x_j \in [0, 1]$ indexed by `s`, the finite product of
$1 - x_j$ is bounded above by $\exp(-\sum_{j \in s} x_j)$. -/
theorem prod_one_sub_le_exp_neg_sum {ι : Type*} {s : Finset ι} {x : ι → ℝ}
    (hx : ∀ j ∈ s, x j ∈ Set.Icc (0 : ℝ) 1) :
    ∏ j ∈ s, (1 - x j) ≤ Real.exp (-∑ j ∈ s, x j) := by
  calc
    ∏ j ∈ s, (1 - x j) ≤ ∏ j ∈ s, Real.exp (-x j) := by
      refine Finset.prod_le_prod₀ (fun j hj ↦ ?_) (fun j hj ↦ ?_)
      · exact sub_nonneg.mpr (hx j hj).2
      · linarith [Real.add_one_le_exp (-x j)]
    _ = Real.exp (∑ j ∈ s, -x j) := (Real.exp_sum s fun j ↦ -x j).symm
    _ = Real.exp (-∑ j ∈ s, x j) := by rw [Finset.sum_neg_distrib]

/-- For every integer $M \ge 1$ and scalars $x_1, \dots, x_M \in [0, 1]$,
$\prod_{j=1}^M (1 - x_j) \le \exp(-\sum_{j=1}^M x_j)$. -/
theorem prod_Icc_one_sub_le_exp_neg_sum {M : ℕ} {x : ℕ → ℝ} (hM : 1 ≤ M)
    (hx : ∀ j ∈ Finset.Icc 1 M, x j ∈ Set.Icc (0 : ℝ) 1) :
    ∏ j ∈ Finset.Icc 1 M, (1 - x j) ≤ Real.exp (-∑ j ∈ Finset.Icc 1 M, x j) := by
  induction M, hM using Nat.le_induction with
  | base =>
    simp only [Finset.Icc_self, Finset.prod_singleton, Finset.sum_singleton]
    linarith [Real.add_one_le_exp (-x 1)]
  | succ m hm ih =>
    have hsub : Finset.Icc 1 m ⊆ Finset.Icc 1 (m + 1) :=
      Finset.Icc_subset_Icc_right (Nat.le_succ m)
    have h1_exp : 1 - x (m + 1) ≤ Real.exp (-x (m + 1)) := by
      linarith [Real.add_one_le_exp (-x (m + 1))]
    have hprod_nonneg : 0 ≤ ∏ j ∈ Finset.Icc 1 m, (1 - x j) :=
      Finset.prod_nonneg fun j hj ↦ sub_nonneg.mpr (hx j (hsub hj)).2
    have hIcc : insert (m + 1) (Finset.Icc 1 m) = Finset.Icc 1 (m + 1) := by
      ext k; simp; omega
    have hnotmem : m + 1 ∉ Finset.Icc 1 m := by simp
    rw [← hIcc, Finset.prod_insert hnotmem, Finset.sum_insert hnotmem]
    calc
      (1 - x (m + 1)) * ∏ j ∈ Finset.Icc 1 m, (1 - x j)
          ≤ Real.exp (-x (m + 1)) * Real.exp (-∑ j ∈ Finset.Icc 1 m, x j) :=
        mul_le_mul h1_exp (ih fun j hj ↦ hx j (hsub hj)) hprod_nonneg (Real.exp_nonneg _)
      _ = Real.exp (-x (m + 1) + -∑ j ∈ Finset.Icc 1 m, x j) := (Real.exp_add _ _).symm
      _ = Real.exp (-(x (m + 1) + ∑ j ∈ Finset.Icc 1 m, x j)) := by ring_nf

end ProductToExp

/-! ### Approximate independence under $\varphi$-mixing -/

section PhiApproxIndep

private lemma filter_lt_max'_eq_erase {S : Finset ℕ} (hS : S.Nonempty) :
    S.filter (· < S.max' hS) = S.erase (S.max' hS) := by
  ext x
  simp only [Finset.mem_filter, Finset.mem_erase]
  constructor
  · rintro ⟨hx, hlt⟩
    exact ⟨hlt.ne, hx⟩
  · rintro ⟨hne, hx⟩
    exact ⟨hx, lt_of_le_of_ne (S.le_max' x hx) hne⟩

private lemma filter_lt_erase_max'_eq {S : Finset ℕ} (hS : S.Nonempty) {k : ℕ}
    (hk : k ∈ S.erase (S.max' hS)) :
    (S.erase (S.max' hS)).filter (· < k) = S.filter (· < k) := by
  have hk_lt : k < S.max' hS :=
    lt_of_le_of_ne (S.le_max' k (Finset.mem_of_mem_erase hk)) (Finset.ne_of_mem_erase hk)
  ext x
  simp only [Finset.mem_filter, Finset.mem_erase]
  constructor
  · rintro ⟨⟨_, hx⟩, hxk⟩
    exact ⟨hx, hxk⟩
  · rintro ⟨hx, hxk⟩
    exact ⟨⟨(hxk.trans hk_lt).ne, hx⟩, hxk⟩

private lemma measurableSet_biInter_compl_sSup {Ω : Type*} {mA : ℕ → MeasurableSpace Ω}
    {C : ℕ → Set Ω} {S : Finset ℕ} {T : Set ℕ} (hST : (↑S : Set ℕ) ⊆ T)
    (hC : ∀ k ∈ S, MeasurableSet[mA k] (C k)) :
    MeasurableSet[sSup (mA '' T)] (⋂ k ∈ S, (C k)ᶜ) := by
  refine @Finset.measurableSet_biInter _ _ (sSup (mA '' T)) _ _ fun k hk ↦ ?_
  have hle : mA k ≤ sSup (mA '' T) := le_sSup ⟨k, hST hk, rfl⟩
  exact hle _ (hC k hk).compl

private lemma measureReal_inter_compl_le_mul_min_of_phiMixing
    {Ω : Type*} {mD mC mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {D C : Set Ω} {φ_star : ℝ}
    (hmC : mC ≤ mΩ) (hD : MeasurableSet[mD] D) (hC : MeasurableSet[mC] C)
    (hφ : phiMixing mD mC P ≤ φ_star) :
    P.real (D ∩ Cᶜ) ≤ P.real D * min 1 (1 - P.real C + φ_star) := by
  have hcompl : P.real Cᶜ = 1 - P.real C := probReal_compl_eq_one_sub (hmC C hC)
  have h1 : P.real (D ∩ Cᶜ) ≤ P.real D * 1 := by
    simpa using measureReal_mono (μ := P) Set.inter_subset_left
  have h2 : P.real (D ∩ Cᶜ) ≤ P.real D * (1 - P.real C + φ_star) := by
    have hmul := (le_abs_self _).trans (mul_le_phiMixing_mul (μ := P) hD hC.compl)
    have hphiD : phiMixing mD mC P * P.real D ≤ φ_star * P.real D :=
      mul_le_mul_of_nonneg_right hφ measureReal_nonneg
    rw [hcompl] at hmul
    linarith
  rw [mul_min_of_nonneg _ _ measureReal_nonneg]
  exact le_min h1 h2

/-- Ordered finite-set $\varphi$-mixing approximate-independence product bound: if each index
$k \in S$ with a nonempty predecessor set $\{i \in S : i < k\}$ has one-sided $\varphi$-mixing
coefficient at most $\varphi_{\star} \ge 0$ relative to the $\sigma$-algebra generated by earlier
sub-$\sigma$-algebras, then
$\mathbb{P}(\bigcap_{k \in S} C_k^c) \le \prod_{k \in S} \min(1, 1 - \mathbb{P}(C_k) +
\varphi_{\star})$. -/
theorem measureReal_biInter_compl_le_prod_min_of_finset_phiMixing
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {S : Finset ℕ} {mA : ℕ → MeasurableSpace Ω} {C : ℕ → Set Ω} {φ_star : ℝ}
    (hφ_nonneg : 0 ≤ φ_star)
    (hmA : ∀ k ∈ S, mA k ≤ mΩ)
    (hC : ∀ k ∈ S, MeasurableSet[mA k] (C k))
    (hφ : ∀ k ∈ S, (S.filter (· < k)).Nonempty →
      phiMixing (sSup (mA '' ↑(S.filter (· < k)))) (mA k) P ≤ φ_star) :
    P.real (⋂ k ∈ S, (C k)ᶜ) ≤ ∏ k ∈ S, min 1 (1 - P.real (C k) + φ_star) := by
  generalize hn : S.card = n
  induction n generalizing S with
  | zero =>
    rw [Finset.card_eq_zero.mp hn]
    simp
  | succ n ih =>
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    set m := S.max' hSne
    have hm : m ∈ S := S.max'_mem hSne
    set S' := S.erase m
    have hS'_sub : S' ⊆ S := Finset.erase_subset m S
    have hS'_card : S'.card = n := by
      rw [Finset.card_erase_of_mem hm, hn]
      rfl
    have ihS' : P.real (⋂ k ∈ S', (C k)ᶜ) ≤ ∏ k ∈ S', min 1 (1 - P.real (C k) + φ_star) := by
      refine ih (fun k hk ↦ hmA k (hS'_sub hk)) (fun k hk ↦ hC k (hS'_sub hk))
        (fun k hk hne ↦ ?_) hS'_card
      have heq : S'.filter (· < k) = S.filter (· < k) := filter_lt_erase_max'_eq hSne hk
      rw [heq] at hne ⊢
      exact hφ k (hS'_sub hk) hne
    have hinsert : insert m S' = S := Finset.insert_erase hm
    have hm_notMem : m ∉ S' := Finset.notMem_erase m S
    have hbi : (⋂ k ∈ S, (C k)ᶜ) = (C m)ᶜ ∩ ⋂ k ∈ S', (C k)ᶜ := by
      rw [← hinsert, Finset.set_biInter_insert]
    have hpr : (∏ k ∈ S, min 1 (1 - P.real (C k) + φ_star)) =
        min 1 (1 - P.real (C m) + φ_star) * ∏ k ∈ S', min 1 (1 - P.real (C k) + φ_star) := by
      rw [← hinsert, Finset.prod_insert hm_notMem]
    rw [hbi, hpr]
    rcases S'.eq_empty_or_nonempty with hS'0 | hS'ne
    · rw [hS'0]
      simp only [Finset.notMem_empty, Set.iInter_of_empty, Set.iInter_univ, Set.inter_univ,
        Finset.prod_empty, mul_one]
      rw [probReal_compl_eq_one_sub (hmA m hm _ (hC m hm))]
      exact le_min (by linarith [measureReal_nonneg (μ := P) (s := C m)]) (by linarith)
    · have hflt : S.filter (· < m) = S' := filter_lt_max'_eq_erase hSne
      have hne_flt : (S.filter (· < m)).Nonempty := hflt.symm ▸ hS'ne
      have hphi_m : phiMixing (sSup (mA '' ↑S')) (mA m) P ≤ φ_star := by
        simpa only [hflt] using hφ m hm hne_flt
      have hD_meas : MeasurableSet[sSup (mA '' ↑S')] (⋂ k ∈ S', (C k)ᶜ) :=
        measurableSet_biInter_compl_sSup Set.Subset.rfl fun k hk ↦ hC k (hS'_sub hk)
      have hstep := measureReal_inter_compl_le_mul_min_of_phiMixing
        (hmA m hm) hD_meas (hC m hm) hphi_m
      have hmin_nonneg : 0 ≤ min 1 (1 - P.real (C m) + φ_star) := by
        have hCm_le : P.real (C m) ≤ 1 :=
          (measureReal_mono (Set.subset_univ (C m))).trans probReal_univ.le
        exact le_min zero_le_one (by linarith)
      rw [Set.inter_comm]
      calc
        P.real ((⋂ k ∈ S', (C k)ᶜ) ∩ (C m)ᶜ)
            ≤ P.real (⋂ k ∈ S', (C k)ᶜ) * min 1 (1 - P.real (C m) + φ_star) := hstep
        _ ≤ (∏ k ∈ S', min 1 (1 - P.real (C k) + φ_star)) *
              min 1 (1 - P.real (C m) + φ_star) :=
            mul_le_mul_of_nonneg_right ihS' hmin_nonneg
        _ = min 1 (1 - P.real (C m) + φ_star) *
              ∏ k ∈ S', min 1 (1 - P.real (C k) + φ_star) := mul_comm _ _

/-- For $0 \le \varphi_{\star}$ and any family $u_k \in [0, 1]$ indexed by a finite set `S`,
$\prod_{k \in S} \min(1, 1 - u_k + \varphi_{\star}) \le
\exp(-\sum_{k \in S} \max(u_k - \varphi_{\star}, 0))$. -/
theorem prod_min_one_sub_add_le_exp_neg_sum_posPart
    {ι : Type*} {S : Finset ι} {u : ι → ℝ} {φ_star : ℝ}
    (hφ_nonneg : 0 ≤ φ_star) (hu : ∀ k ∈ S, u k ∈ Set.Icc (0 : ℝ) 1) :
    ∏ k ∈ S, min 1 (1 - u k + φ_star) ≤ Real.exp (-∑ k ∈ S, max (u k - φ_star) 0) := by
  calc
    ∏ k ∈ S, min 1 (1 - u k + φ_star)
        ≤ ∏ k ∈ S, Real.exp (-max (u k - φ_star) 0) := by
          refine Finset.prod_le_prod₀ (fun k hk ↦ ?_) (fun k hk ↦ ?_)
          · exact le_min zero_le_one (by linarith [(hu k hk).2])
          · rcases le_or_gt (u k) φ_star with hle | hgt
            · rw [max_eq_right (by linarith), neg_zero, Real.exp_zero]
              exact min_le_left _ _
            · rw [max_eq_left (by linarith)]
              exact (min_le_right _ _).trans (by linarith [Real.add_one_le_exp (-(u k - φ_star))])
    _ = Real.exp (∑ k ∈ S, -max (u k - φ_star) 0) :=
        (Real.exp_sum S fun k ↦ -max (u k - φ_star) 0).symm
    _ = Real.exp (-∑ k ∈ S, max (u k - φ_star) 0) := by rw [Finset.sum_neg_distrib]

/-- Ordered finite-set $\varphi$-mixing approximate-independence exponential bound: under the
hypotheses of `measureReal_biInter_compl_le_prod_min_of_finset_phiMixing`,
$\mathbb{P}(\bigcap_{k \in S} C_k^c) \le
\exp(-\sum_{k \in S} \max(\mathbb{P}(C_k) - \varphi_{\star}, 0))$. -/
theorem measureReal_biInter_compl_le_exp_of_finset_phiMixing
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {S : Finset ℕ} {mA : ℕ → MeasurableSpace Ω} {C : ℕ → Set Ω} {φ_star : ℝ}
    (hφ_nonneg : 0 ≤ φ_star)
    (hmA : ∀ k ∈ S, mA k ≤ mΩ)
    (hC : ∀ k ∈ S, MeasurableSet[mA k] (C k))
    (hφ : ∀ k ∈ S, (S.filter (· < k)).Nonempty →
      phiMixing (sSup (mA '' ↑(S.filter (· < k)))) (mA k) P ≤ φ_star) :
    P.real (⋂ k ∈ S, (C k)ᶜ) ≤ Real.exp (-∑ k ∈ S, max (P.real (C k) - φ_star) 0) := by
  refine (measureReal_biInter_compl_le_prod_min_of_finset_phiMixing hφ_nonneg hmA hC hφ).trans ?_
  exact prod_min_one_sub_add_le_exp_neg_sum_posPart hφ_nonneg fun k _ ↦
    ⟨measureReal_nonneg, (measureReal_mono (Set.subset_univ (C k))).trans probReal_univ.le⟩

/-- Unpenalized first-factor $\varphi$-mixing approximate-independence bound on $\{1, \dots, M\}$:
for every $M \ge 1$, without any sign assumption on $\varphi_{\star}$,
$\mathbb{P}(\bigcap_{j=1}^M C_j^c) \le (1 - \mathbb{P}(C_1))
\prod_{j=2}^M \min(1, 1 - \mathbb{P}(C_j) + \varphi_{\star})$. -/
theorem measureReal_biInter_Icc_compl_le_unpenalized_first_of_phiMixing
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {M : ℕ} {mA : ℕ → MeasurableSpace Ω} {C : ℕ → Set Ω} {φ_star : ℝ}
    (hM : 1 ≤ M)
    (hmA : ∀ j ∈ Finset.Icc 1 M, mA j ≤ mΩ)
    (hC : ∀ j ∈ Finset.Icc 1 M, MeasurableSet[mA j] (C j))
    (hφ : ∀ r ∈ Finset.Icc 1 (M - 1),
      phiMixing (sSup (mA '' Set.Icc 1 r)) (mA (r + 1)) P ≤ φ_star) :
    P.real (⋂ j ∈ Finset.Icc 1 M, (C j)ᶜ) ≤
      (1 - P.real (C 1)) * ∏ j ∈ Finset.Icc 2 M, min 1 (1 - P.real (C j) + φ_star) := by
  induction M, hM using Nat.le_induction with
  | base =>
    have h1 : 1 ∈ Finset.Icc 1 1 := Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩
    have hempty : Finset.Icc 2 1 = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hempty, Finset.prod_empty, mul_one, Finset.Icc_self]
    simp only [Finset.mem_singleton, Set.iInter_iInter_eq_left]
    exact (probReal_compl_eq_one_sub (hmA 1 h1 _ (hC 1 h1))).le
  | succ m hm ih =>
    have hsub : Finset.Icc 1 m ⊆ Finset.Icc 1 (m + 1) :=
      Finset.Icc_subset_Icc_right (Nat.le_succ m)
    have hsub_pred : Finset.Icc 1 (m - 1) ⊆ Finset.Icc 1 m :=
      Finset.Icc_subset_Icc_right (Nat.sub_le m 1)
    have ihm : P.real (⋂ j ∈ Finset.Icc 1 m, (C j)ᶜ) ≤
        (1 - P.real (C 1)) * ∏ j ∈ Finset.Icc 2 m, min 1 (1 - P.real (C j) + φ_star) :=
      ih (fun j hj ↦ hmA j (hsub hj)) (fun j hj ↦ hC j (hsub hj))
        (fun r hr ↦ hφ r (by simpa using hsub_pred hr))
    have hm_mem_pred : m ∈ Finset.Icc 1 ((m + 1) - 1) := Finset.mem_Icc.mpr ⟨hm, by omega⟩
    have hphi_m : phiMixing (sSup (mA '' Set.Icc 1 m)) (mA (m + 1)) P ≤ φ_star :=
      hφ m hm_mem_pred
    have hφ_nonneg : 0 ≤ φ_star := (phiMixing_nonneg _ _ P).trans hphi_m
    have hcoe : (↑(Finset.Icc 1 m) : Set ℕ) = Set.Icc 1 m := Finset.coe_Icc 1 m
    have hD_meas : MeasurableSet[sSup (mA '' Set.Icc 1 m)] (⋂ j ∈ Finset.Icc 1 m, (C j)ᶜ) :=
      measurableSet_biInter_compl_sSup hcoe.le fun j hj ↦ hC j (hsub hj)
    have hm1_mem : m + 1 ∈ Finset.Icc 1 (m + 1) := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
    have hstep := measureReal_inter_compl_le_mul_min_of_phiMixing
      (hmA (m + 1) hm1_mem) hD_meas (hC (m + 1) hm1_mem) hphi_m
    have hmin_nonneg : 0 ≤ min 1 (1 - P.real (C (m + 1)) + φ_star) := by
      have hle1 : P.real (C (m + 1)) ≤ 1 :=
        (measureReal_mono (Set.subset_univ (C (m + 1)))).trans probReal_univ.le
      exact le_min zero_le_one (by linarith)
    have hnotmem2 : m + 1 ∉ Finset.Icc 2 m := by simp
    have hIcc1 : insert (m + 1) (Finset.Icc 1 m) = Finset.Icc 1 (m + 1) := by
      ext k; simp; omega
    have hIcc2 : insert (m + 1) (Finset.Icc 2 m) = Finset.Icc 2 (m + 1) := by
      ext k; simp; omega
    rw [← hIcc1, ← hIcc2, Finset.set_biInter_insert, Finset.prod_insert hnotmem2, Set.inter_comm]
    calc
      P.real ((⋂ j ∈ Finset.Icc 1 m, (C j)ᶜ) ∩ (C (m + 1))ᶜ)
          ≤ P.real (⋂ j ∈ Finset.Icc 1 m, (C j)ᶜ) *
              min 1 (1 - P.real (C (m + 1)) + φ_star) := hstep
      _ ≤ ((1 - P.real (C 1)) * ∏ j ∈ Finset.Icc 2 m, min 1 (1 - P.real (C j) + φ_star)) *
            min 1 (1 - P.real (C (m + 1)) + φ_star) :=
          mul_le_mul_of_nonneg_right ihm hmin_nonneg
      _ = (1 - P.real (C 1)) * (min 1 (1 - P.real (C (m + 1)) + φ_star) *
            ∏ j ∈ Finset.Icc 2 m, min 1 (1 - P.real (C j) + φ_star)) := by ring

/-- Product-form $\varphi$-mixing approximate-independence bound on $\{1, \dots, M\}$ for
$M \ge 1$ and $0 \le \varphi_{\star}$. -/
theorem measureReal_biInter_Icc_compl_le_prod_min_of_phiMixing
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {M : ℕ} {mA : ℕ → MeasurableSpace Ω} {C : ℕ → Set Ω} {φ_star : ℝ}
    (hM : 1 ≤ M) (hφ_nonneg : 0 ≤ φ_star)
    (hmA : ∀ j ∈ Finset.Icc 1 M, mA j ≤ mΩ)
    (hC : ∀ j ∈ Finset.Icc 1 M, MeasurableSet[mA j] (C j))
    (hφ : ∀ r ∈ Finset.Icc 1 (M - 1),
      phiMixing (sSup (mA '' Set.Icc 1 r)) (mA (r + 1)) P ≤ φ_star) :
    P.real (⋂ j ∈ Finset.Icc 1 M, (C j)ᶜ) ≤
      ∏ j ∈ Finset.Icc 1 M, min 1 (1 - P.real (C j) + φ_star) := by
  have hunpen := measureReal_biInter_Icc_compl_le_unpenalized_first_of_phiMixing hM hmA hC hφ
  have h1_le : 1 - P.real (C 1) ≤ min 1 (1 - P.real (C 1) + φ_star) :=
    le_min (by linarith [measureReal_nonneg (μ := P) (s := C 1)]) (by linarith)
  have hprod_nonneg : 0 ≤ ∏ j ∈ Finset.Icc 2 M, min 1 (1 - P.real (C j) + φ_star) := by
    refine Finset.prod_nonneg fun j _ ↦ ?_
    have hle1 : P.real (C j) ≤ 1 :=
      (measureReal_mono (Set.subset_univ (C j))).trans probReal_univ.le
    exact le_min zero_le_one (by linarith)
  have hnotmem : (1 : ℕ) ∉ Finset.Icc 2 M := by simp
  have hinsert : insert 1 (Finset.Icc 2 M) = Finset.Icc 1 M := by
    ext k; simp; omega
  calc
    P.real (⋂ j ∈ Finset.Icc 1 M, (C j)ᶜ)
        ≤ (1 - P.real (C 1)) * ∏ j ∈ Finset.Icc 2 M, min 1 (1 - P.real (C j) + φ_star) := hunpen
    _ ≤ min 1 (1 - P.real (C 1) + φ_star) *
          ∏ j ∈ Finset.Icc 2 M, min 1 (1 - P.real (C j) + φ_star) :=
        mul_le_mul_of_nonneg_right h1_le hprod_nonneg
    _ = ∏ j ∈ insert 1 (Finset.Icc 2 M), min 1 (1 - P.real (C j) + φ_star) := by
        rw [Finset.prod_insert hnotmem]
    _ = ∏ j ∈ Finset.Icc 1 M, min 1 (1 - P.real (C j) + φ_star) := by rw [hinsert]

/-- Two-step $\varphi$-mixing approximate-independence chain on $\{1, \dots, M\}$ for $M \ge 1$
and $0 \le \varphi_{\star}$:
$\mathbb{P}(\bigcap_{j=1}^M C_j^c) \le \prod_{j=1}^M \min(1, 1 - \mathbb{P}(C_j) + \varphi_{\star})
\le \exp(-\sum_{j=1}^M \max(\mathbb{P}(C_j) - \varphi_{\star}, 0))$. -/
theorem measureReal_biInter_Icc_compl_le_of_phiMixing
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {M : ℕ} {mA : ℕ → MeasurableSpace Ω} {C : ℕ → Set Ω} {φ_star : ℝ}
    (hM : 1 ≤ M) (hφ_nonneg : 0 ≤ φ_star)
    (hmA : ∀ j ∈ Finset.Icc 1 M, mA j ≤ mΩ)
    (hC : ∀ j ∈ Finset.Icc 1 M, MeasurableSet[mA j] (C j))
    (hφ : ∀ r ∈ Finset.Icc 1 (M - 1),
      phiMixing (sSup (mA '' Set.Icc 1 r)) (mA (r + 1)) P ≤ φ_star) :
    P.real (⋂ j ∈ Finset.Icc 1 M, (C j)ᶜ) ≤
        ∏ j ∈ Finset.Icc 1 M, min 1 (1 - P.real (C j) + φ_star) ∧
      (∏ j ∈ Finset.Icc 1 M, min 1 (1 - P.real (C j) + φ_star)) ≤
        Real.exp (-∑ j ∈ Finset.Icc 1 M, max (P.real (C j) - φ_star) 0) :=
  ⟨measureReal_biInter_Icc_compl_le_prod_min_of_phiMixing hM hφ_nonneg hmA hC hφ,
    prod_min_one_sub_add_le_exp_neg_sum_posPart hφ_nonneg fun j _ ↦
      ⟨measureReal_nonneg, (measureReal_mono (Set.subset_univ (C j))).trans probReal_univ.le⟩⟩

/-- Exponential-form $\varphi$-mixing approximate-independence bound on $\{1, \dots, M\}$ for
$M \ge 1$ and $0 \le \varphi_{\star}$. -/
theorem measureReal_biInter_Icc_compl_le_exp_of_phiMixing
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {M : ℕ} {mA : ℕ → MeasurableSpace Ω} {C : ℕ → Set Ω} {φ_star : ℝ}
    (hM : 1 ≤ M) (hφ_nonneg : 0 ≤ φ_star)
    (hmA : ∀ j ∈ Finset.Icc 1 M, mA j ≤ mΩ)
    (hC : ∀ j ∈ Finset.Icc 1 M, MeasurableSet[mA j] (C j))
    (hφ : ∀ r ∈ Finset.Icc 1 (M - 1),
      phiMixing (sSup (mA '' Set.Icc 1 r)) (mA (r + 1)) P ≤ φ_star) :
    P.real (⋂ j ∈ Finset.Icc 1 M, (C j)ᶜ) ≤
      Real.exp (-∑ j ∈ Finset.Icc 1 M, max (P.real (C j) - φ_star) 0) := by
  have hchain := measureReal_biInter_Icc_compl_le_of_phiMixing hM hφ_nonneg hmA hC hφ
  exact hchain.1.trans hchain.2

/-- For $M \ge 2$, the nonnegativity $0 \le \varphi_{\star}$ is automatic from the $r = 1$
$\varphi$-mixing bound, so the full two-step approximate-independence chain holds without any
explicit sign hypothesis on $\varphi_{\star}$. -/
theorem measureReal_biInter_Icc_compl_le_of_phiMixing_of_two_le
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {M : ℕ} {mA : ℕ → MeasurableSpace Ω} {C : ℕ → Set Ω} {φ_star : ℝ}
    (hM : 2 ≤ M)
    (hmA : ∀ j ∈ Finset.Icc 1 M, mA j ≤ mΩ)
    (hC : ∀ j ∈ Finset.Icc 1 M, MeasurableSet[mA j] (C j))
    (hφ : ∀ r ∈ Finset.Icc 1 (M - 1),
      phiMixing (sSup (mA '' Set.Icc 1 r)) (mA (r + 1)) P ≤ φ_star) :
    P.real (⋂ j ∈ Finset.Icc 1 M, (C j)ᶜ) ≤
        ∏ j ∈ Finset.Icc 1 M, min 1 (1 - P.real (C j) + φ_star) ∧
      (∏ j ∈ Finset.Icc 1 M, min 1 (1 - P.real (C j) + φ_star)) ≤
        Real.exp (-∑ j ∈ Finset.Icc 1 M, max (P.real (C j) - φ_star) 0) := by
  have h1_mem : 1 ∈ Finset.Icc 1 (M - 1) := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
  have hφ_nonneg : 0 ≤ φ_star := (phiMixing_nonneg _ _ P).trans (hφ 1 h1_mem)
  exact measureReal_biInter_Icc_compl_le_of_phiMixing (by omega) hφ_nonneg hmA hC hφ

/-- Counterexample showing that at $M = 1$, omitting $0 \le \varphi_{\star}$ makes both the
product inequality and the exponential inequality fail on `Bool` equipped with the fair Bernoulli
probability measure, $C_1 = \{\mathrm{true}\}$, and $\varphi_{\star} = -1/2$. -/
theorem exists_counterexample_phi_approx_indep_neg_phiStar :
    ∃ (P : Measure Bool) (mA : ℕ → MeasurableSpace Bool) (C : ℕ → Set Bool) (φ_star : ℝ),
      IsProbabilityMeasure P ∧
      φ_star < 0 ∧
      (∀ j ∈ Finset.Icc 1 1, mA j ≤ (inferInstance : MeasurableSpace Bool)) ∧
      (∀ j ∈ Finset.Icc 1 1, MeasurableSet[mA j] (C j)) ∧
      (∀ r ∈ Finset.Icc 1 (1 - 1),
        phiMixing (sSup (mA '' Set.Icc 1 r)) (mA (r + 1)) P ≤ φ_star) ∧
      ¬ P.real (⋂ j ∈ Finset.Icc 1 1, (C j)ᶜ) ≤
          ∏ j ∈ Finset.Icc 1 1, min 1 (1 - P.real (C j) + φ_star) ∧
      ¬ P.real (⋂ j ∈ Finset.Icc 1 1, (C j)ᶜ) ≤
          Real.exp (-∑ j ∈ Finset.Icc 1 1, max (P.real (C j) - φ_star) 0) := by
  let p : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
  let P : Measure Bool := bernoulliMeasure true false p
  refine ⟨P, fun _ ↦ (⊤ : MeasurableSpace Bool), fun _ ↦ ({true} : Set Bool), -1 / 2,
    inferInstance, by norm_num, ?_, ?_, ?_, ?_, ?_⟩
  · intro _ _ s _
    trivial
  · intro _ _
    trivial
  · intro r hr
    simp at hr
  · have htrue : P.real {true} = 1 / 2 := by
      simp [P, p]
    have hcompl : P.real ({true} : Set Bool)ᶜ = 1 / 2 := by
      rw [probReal_compl_eq_one_sub (MeasurableSet.singleton true), htrue]
      norm_num
    simp only [Finset.Icc_self, Finset.mem_singleton, Set.iInter_iInter_eq_left,
      Finset.prod_singleton, htrue, hcompl]
    norm_num
  · have htrue : P.real {true} = 1 / 2 := by
      simp [P, p]
    have hcompl : P.real ({true} : Set Bool)ᶜ = 1 / 2 := by
      rw [probReal_compl_eq_one_sub (MeasurableSet.singleton true), htrue]
      norm_num
    simp only [Finset.Icc_self, Finset.mem_singleton, Set.iInter_iInter_eq_left,
      Finset.sum_singleton, htrue, hcompl]
    have hmax : max ((1 : ℝ) / 2 - (-1 / 2)) 0 = 1 := by norm_num
    rw [hmax, not_le]
    have hexp1 : (2 : ℝ) < Real.exp 1 := by
      linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
    rw [Real.exp_neg]
    have hinv : (Real.exp 1)⁻¹ < (2 : ℝ)⁻¹ := inv_strictAnti₀ (by norm_num) hexp1
    linarith

end PhiApproxIndep

/-! ### Strong-mixing event, covariance, and recursion bounds -/

section AlphaMixingBounds

/-- Event-level strong-mixing inequality: if
$\alpha(\mathcal{A}, \mathcal{B}; P) \le \alpha_{\star}$ under a finite measure `P`, then
$|P(A \cap B) - P(A) P(B)| \le \alpha_{\star}$ for every $A \in \mathcal{A}$ and
$B \in \mathcal{B}$. -/
theorem abs_measureReal_inter_sub_mul_le_of_alphaMixing
    {Ω : Type*} {mA mB mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
    {α_star : ℝ} {A B : Set Ω}
    (hα : alphaMixing mA mB P ≤ α_star)
    (hA : MeasurableSet[mA] A) (hB : MeasurableSet[mB] B) :
    |P.real (A ∩ B) - P.real A * P.real B| ≤ α_star :=
  (le_alphaMixing hA hB).trans hα

/-- Sharp indicator-covariance strong-mixing bound without the factor $4$: on a probability space,
if $\alpha(\mathcal{A}, \mathcal{B}; P) \le \alpha_{\star}$, then
$|\mathrm{Cov}(\mathbf{1}_A, \mathbf{1}_B)| \le \alpha_{\star}$ for every $A \in \mathcal{A}$ and
$B \in \mathcal{B}$. -/
theorem abs_covariance_indicator_le_of_alphaMixing
    {Ω : Type*} {mA mB mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {α_star : ℝ} {A B : Set Ω}
    (hmA : mA ≤ mΩ) (hmB : mB ≤ mΩ)
    (hα : alphaMixing mA mB P ≤ α_star)
    (hA : MeasurableSet[mA] A) (hB : MeasurableSet[mB] B) :
    |cov[A.indicator (1 : Ω → ℝ), B.indicator (1 : Ω → ℝ); P]| ≤ α_star := by
  have hAm : MeasurableSet A := hmA A hA
  have hBm : MeasurableSet B := hmB B hB
  have hX : MemLp (A.indicator (1 : Ω → ℝ)) 2 P :=
    (memLp_const (1 : ℝ)).indicator hAm.nullMeasurableSet
  have hY : MemLp (B.indicator (1 : Ω → ℝ)) 2 P :=
    (memLp_const (1 : ℝ)).indicator hBm.nullMeasurableSet
  have hmul : A.indicator (1 : Ω → ℝ) * B.indicator (1 : Ω → ℝ) =
      (A ∩ B).indicator (1 : Ω → ℝ) := by
    ext ω
    by_cases hωA : ω ∈ A <;> by_cases hωB : ω ∈ B <;> simp [hωA, hωB]
  rw [covariance_eq_sub hX hY, hmul, integral_indicator_one (hAm.inter hBm),
    integral_indicator_one hAm, integral_indicator_one hBm]
  exact abs_measureReal_inter_sub_mul_le_of_alphaMixing hα hA hB

private lemma ae_abs_le_eLpNorm_top_toReal {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {X : Ω → ℝ} (hX_lp : MemLp X ⊤ P) :
    ∀ᵐ ω ∂P, |X ω| ≤ (eLpNorm X ⊤ P).toReal := by
  have htop : eLpNormEssSup X P ≠ ⊤ := by
    simpa only [eLpNorm_exponent_top hX_lp.aestronglyMeasurable] using hX_lp.eLpNorm_ne_top
  filter_upwards [ae_le_eLpNormEssSup (f := X) (μ := P)] with ω hω
  have hle := ENNReal.toReal_mono htop hω
  rwa [toReal_eNorm, Real.norm_eq_abs,
    ← eLpNorm_exponent_top hX_lp.aestronglyMeasurable] at hle

/-- Bounded $L^\infty$ Davydov covariance inequality under $\alpha$-mixing: for `mA`-measurable
$X \in L^\infty(P)$ and `mB`-measurable $Y \in L^\infty(P)$ on a probability space with
$\alpha(\mathcal{A}, \mathcal{B}; P) \le \alpha_{\star}$,
$|\mathrm{Cov}(X, Y)| \le 4 \alpha_{\star} \|X\|_\infty \|Y\|_\infty$. -/
theorem abs_covariance_le_four_mul_eLpNorm_top_of_alphaMixing
    {Ω : Type*} {mA mB mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {α_star : ℝ} {X Y : Ω → ℝ}
    (hmA : mA ≤ mΩ) (hmB : mB ≤ mΩ)
    (hα : alphaMixing mA mB P ≤ α_star)
    (hX : Measurable[mA] X) (hY : Measurable[mB] Y)
    (hX_lp : MemLp X ⊤ P) (hY_lp : MemLp Y ⊤ P) :
    |cov[X, Y; P]| ≤ 4 * α_star * (eLpNorm X ⊤ P).toReal * (eLpNorm Y ⊤ P).toReal := by
  have hcov := abs_covariance_le_four_mul_alphaMixing hmA hmB
    hX.stronglyMeasurable hY.stronglyMeasurable
    (ae_abs_le_eLpNorm_top_toReal hX_lp) (ae_abs_le_eLpNorm_top_toReal hY_lp)
  have hmono : 4 * alphaMixing mA mB P * (eLpNorm X ⊤ P).toReal * (eLpNorm Y ⊤ P).toReal ≤
      4 * α_star * (eLpNorm X ⊤ P).toReal * (eLpNorm Y ⊤ P).toReal := by
    refine mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith) ENNReal.toReal_nonneg) ENNReal.toReal_nonneg
  exact hcov.trans hmono

/-- Iterated product-plus-telescoping-error bound for joint non-occurrence over an ordered finite
index set `S` under $\alpha$-mixing:
$\mathbb{P}(\bigcap_{k \in S} C_k^c) \le \prod_{k \in S} (1 - \mathbb{P}(C_k)) +
\alpha_{\star} \sum_{k \in S} \prod_{i \in S,\, k < i} (1 - \mathbb{P}(C_i))$. -/
theorem measureReal_biInter_compl_le_prod_add_of_finset_alphaMixing
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {S : Finset ℕ} {mA : ℕ → MeasurableSpace Ω} {C : ℕ → Set Ω} {α_star : ℝ}
    (hα_nonneg : 0 ≤ α_star)
    (hmA : ∀ k ∈ S, mA k ≤ mΩ)
    (hC : ∀ k ∈ S, MeasurableSet[mA k] (C k))
    (hα : ∀ k ∈ S, (S.filter (· < k)).Nonempty →
      alphaMixing (sSup (mA '' ↑(S.filter (· < k)))) (mA k) P ≤ α_star) :
    P.real (⋂ k ∈ S, (C k)ᶜ) ≤
      (∏ k ∈ S, (1 - P.real (C k))) +
        α_star * ∑ k ∈ S, ∏ i ∈ S.filter (k < ·), (1 - P.real (C i)) := by
  generalize hn : S.card = n
  induction n generalizing S with
  | zero =>
    rw [Finset.card_eq_zero.mp hn]
    simp
  | succ n ih =>
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    set m := S.max' hSne
    have hm : m ∈ S := S.max'_mem hSne
    set S' := S.erase m
    have hS'_sub : S' ⊆ S := Finset.erase_subset m S
    have hS'_card : S'.card = n := by
      rw [Finset.card_erase_of_mem hm, hn]
      rfl
    have ihS' : P.real (⋂ k ∈ S', (C k)ᶜ) ≤
        (∏ k ∈ S', (1 - P.real (C k))) +
          α_star * ∑ k ∈ S', ∏ i ∈ S'.filter (k < ·), (1 - P.real (C i)) := by
      refine ih (fun k hk ↦ hmA k (hS'_sub hk)) (fun k hk ↦ hC k (hS'_sub hk))
        (fun k hk hne ↦ ?_) hS'_card
      have heq : S'.filter (· < k) = S.filter (· < k) := filter_lt_erase_max'_eq hSne hk
      rw [heq] at hne ⊢
      exact hα k (hS'_sub hk) hne
    have hinsert : insert m S' = S := Finset.insert_erase hm
    have hm_notMem : m ∉ S' := Finset.notMem_erase m S
    have hCm_compl : P.real (C m)ᶜ = 1 - P.real (C m) :=
      probReal_compl_eq_one_sub (hmA m hm _ (hC m hm))
    have h1_sub_nonneg : 0 ≤ 1 - P.real (C m) := by
      have hle1 : P.real (C m) ≤ 1 :=
        (measureReal_mono (Set.subset_univ (C m))).trans probReal_univ.le
      linarith
    have hflt_m : S.filter (m < ·) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro x hx
      exact not_lt.mpr (S.le_max' x hx)
    have hsum_split : ∑ k ∈ S, ∏ i ∈ S.filter (k < ·), (1 - P.real (C i)) =
        1 + (1 - P.real (C m)) * ∑ k ∈ S', ∏ i ∈ S'.filter (k < ·), (1 - P.real (C i)) := by
      nth_rw 1 [← hinsert]
      rw [Finset.sum_insert hm_notMem, hflt_m, Finset.prod_empty, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_lt : k < m :=
        lt_of_le_of_ne (S.le_max' k (hS'_sub hk)) (Finset.ne_of_mem_erase hk)
      have hflt_k : S.filter (k < ·) = insert m (S'.filter (k < ·)) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase, S']
        constructor
        · rintro ⟨hx, hkx⟩
          by_cases hxm : x = m
          · exact Or.inl hxm
          · exact Or.inr ⟨⟨hxm, hx⟩, hkx⟩
        · rintro (rfl | ⟨⟨_, hx⟩, hkx⟩)
          · exact ⟨hm, hk_lt⟩
          · exact ⟨hx, hkx⟩
      have hm_notMem_flt : m ∉ S'.filter (k < ·) := fun hmem ↦
        hm_notMem (Finset.mem_filter.mp hmem).1
      rw [hflt_k, Finset.prod_insert hm_notMem_flt]
    have hbi : (⋂ k ∈ S, (C k)ᶜ) = (C m)ᶜ ∩ ⋂ k ∈ S', (C k)ᶜ := by
      rw [← hinsert, Finset.set_biInter_insert]
    have hpr : (∏ k ∈ S, (1 - P.real (C k))) =
        (1 - P.real (C m)) * ∏ k ∈ S', (1 - P.real (C k)) := by
      rw [← hinsert, Finset.prod_insert hm_notMem]
    rw [hsum_split, hbi, hpr]
    rcases S'.eq_empty_or_nonempty with hS'0 | hS'ne
    · rw [hS'0]
      simp only [Finset.notMem_empty, Set.iInter_of_empty, Set.iInter_univ, Set.inter_univ,
        Finset.prod_empty, mul_one, Finset.sum_empty, mul_zero, add_zero]
      rw [hCm_compl]
      linarith
    · have hflt : S.filter (· < m) = S' := filter_lt_max'_eq_erase hSne
      have hne_flt : (S.filter (· < m)).Nonempty := hflt.symm ▸ hS'ne
      have hα_m : alphaMixing (sSup (mA '' ↑S')) (mA m) P ≤ α_star := by
        simpa only [hflt] using hα m hm hne_flt
      have hD_meas : MeasurableSet[sSup (mA '' ↑S')] (⋂ k ∈ S', (C k)ᶜ) :=
        measurableSet_biInter_compl_sSup Set.Subset.rfl fun k hk ↦ hC k (hS'_sub hk)
      have hstep : P.real ((⋂ k ∈ S', (C k)ᶜ) ∩ (C m)ᶜ) ≤
          P.real (⋂ k ∈ S', (C k)ᶜ) * (1 - P.real (C m)) + α_star := by
        have habs := (le_abs_self _).trans
          (abs_measureReal_inter_sub_mul_le_of_alphaMixing hα_m hD_meas (hC m hm).compl)
        rw [hCm_compl] at habs
        linarith
      rw [Set.inter_comm]
      calc
        P.real ((⋂ k ∈ S', (C k)ᶜ) ∩ (C m)ᶜ)
            ≤ P.real (⋂ k ∈ S', (C k)ᶜ) * (1 - P.real (C m)) + α_star := hstep
        _ ≤ ((∏ k ∈ S', (1 - P.real (C k))) +
              α_star * ∑ k ∈ S', ∏ i ∈ S'.filter (k < ·), (1 - P.real (C i))) *
              (1 - P.real (C m)) + α_star := by
            linarith [mul_le_mul_of_nonneg_right ihS' h1_sub_nonneg]
        _ = (1 - P.real (C m)) * (∏ k ∈ S', (1 - P.real (C k))) +
              α_star * (1 + (1 - P.real (C m)) *
                ∑ k ∈ S', ∏ i ∈ S'.filter (k < ·), (1 - P.real (C i))) := by ring

/-- Exponential-plus-cardinality joint non-occurrence bound over an ordered finite index set `S`
under $\alpha$-mixing:
$\mathbb{P}(\bigcap_{k \in S} C_k^c) \le \exp(-\sum_{k \in S} \mathbb{P}(C_k)) +
|S| \alpha_{\star}$. -/
theorem measureReal_biInter_compl_le_exp_add_card_of_finset_alphaMixing
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {S : Finset ℕ} {mA : ℕ → MeasurableSpace Ω} {C : ℕ → Set Ω} {α_star : ℝ}
    (hα_nonneg : 0 ≤ α_star)
    (hmA : ∀ k ∈ S, mA k ≤ mΩ)
    (hC : ∀ k ∈ S, MeasurableSet[mA k] (C k))
    (hα : ∀ k ∈ S, (S.filter (· < k)).Nonempty →
      alphaMixing (sSup (mA '' ↑(S.filter (· < k)))) (mA k) P ≤ α_star) :
    P.real (⋂ k ∈ S, (C k)ᶜ) ≤
      Real.exp (-∑ k ∈ S, P.real (C k)) + (S.card : ℝ) * α_star := by
  have hrec := measureReal_biInter_compl_le_prod_add_of_finset_alphaMixing hα_nonneg hmA hC hα
  have hprod_exp : ∏ k ∈ S, (1 - P.real (C k)) ≤ Real.exp (-∑ k ∈ S, P.real (C k)) :=
    prod_one_sub_le_exp_neg_sum fun k _ ↦
      ⟨measureReal_nonneg, (measureReal_mono (Set.subset_univ (C k))).trans probReal_univ.le⟩
  have hsum_le : ∑ k ∈ S, ∏ i ∈ S.filter (k < ·), (1 - P.real (C i)) ≤ (S.card : ℝ) := by
    calc
      ∑ k ∈ S, ∏ i ∈ S.filter (k < ·), (1 - P.real (C i))
          ≤ ∑ _k ∈ S, (1 : ℝ) := by
            refine Finset.sum_le_sum fun k _ ↦ Finset.prod_le_one₀ (fun i _ ↦ ?_) (fun i _ ↦ ?_)
            · have hle1 : P.real (C i) ≤ 1 :=
                (measureReal_mono (Set.subset_univ (C i))).trans probReal_univ.le
              linarith
            · linarith [measureReal_nonneg (μ := P) (s := C i)]
      _ = (S.card : ℝ) := by simp
  calc
    P.real (⋂ k ∈ S, (C k)ᶜ)
        ≤ (∏ k ∈ S, (1 - P.real (C k))) +
            α_star * ∑ k ∈ S, ∏ i ∈ S.filter (k < ·), (1 - P.real (C i)) := hrec
    _ ≤ Real.exp (-∑ k ∈ S, P.real (C k)) + α_star * (S.card : ℝ) :=
        add_le_add hprod_exp (mul_le_mul_of_nonneg_left hsum_le hα_nonneg)
    _ = Real.exp (-∑ k ∈ S, P.real (C k)) + (S.card : ℝ) * α_star := by ring

end AlphaMixingBounds

/-! ### Residue-class spacing partition -/

section BlockingConstruction

/-- The $r$-th residue-class spacing block
$J_r(L) = \{k \in \{1, \dots, N\} : k \equiv r \pmod{L + 1}\}$ of $\{1, \dots, N\}$ at spacing
parameter $L \ge 0$. -/
def spacedClass (N L r : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter (fun k ↦ k % (L + 1) = r % (L + 1))

/-- Definitional equality for `spacedClass`. -/
lemma spacedClass_def (N L r : ℕ) :
    spacedClass N L r = (Finset.Icc 1 N).filter (fun k ↦ k % (L + 1) = r % (L + 1)) :=
  rfl

@[simp, grind =]
lemma mem_spacedClass {N L r k : ℕ} :
    k ∈ spacedClass N L r ↔ 1 ≤ k ∧ k ≤ N ∧ k % (L + 1) = r % (L + 1) := by
  simp [spacedClass, and_assoc]

/-- Every residue class `spacedClass N L r` is a subset of `Finset.Icc 1 N`. -/
lemma spacedClass_subset_Icc (N L r : ℕ) :
    spacedClass N L r ⊆ Finset.Icc 1 N :=
  Finset.filter_subset _ _

/-- The $L + 1$ spaced classes `spacedClass N L r` for $r \in \{1, \dots, L + 1\}$ are pairwise
disjoint. -/
theorem pairwiseDisjoint_spacedClass (N L : ℕ) :
    Set.PairwiseDisjoint (↑(Finset.Icc 1 (L + 1))) (spacedClass N L) := by
  intro r₁ hr₁ r₂ hr₂ hne
  rw [Finset.mem_coe, Finset.mem_Icc] at hr₁ hr₂
  change Disjoint (spacedClass N L r₁) (spacedClass N L r₂)
  rw [Finset.disjoint_left]
  intro k hk₁ hk₂
  have hmod : r₁ % (L + 1) = r₂ % (L + 1) :=
    (mem_spacedClass.mp hk₁).2.2.symm.trans (mem_spacedClass.mp hk₂).2.2
  rcases eq_or_lt_of_le hr₁.2 with rfl | hr₁_lt <;>
    rcases eq_or_lt_of_le hr₂.2 with rfl | hr₂_lt
  · exact hne rfl
  · rw [Nat.mod_self, Nat.mod_eq_of_lt hr₂_lt] at hmod
    omega
  · rw [Nat.mod_eq_of_lt hr₁_lt, Nat.mod_self] at hmod
    omega
  · rw [Nat.mod_eq_of_lt hr₁_lt, Nat.mod_eq_of_lt hr₂_lt] at hmod
    exact hne hmod

/-- The disjoint union of `spacedClass N L r` over $r \in \{1, \dots, L + 1\}$ equals
`Finset.Icc 1 N`. -/
theorem biUnion_spacedClass_eq_Icc (N L : ℕ) :
    (Finset.Icc 1 (L + 1)).biUnion (spacedClass N L) = Finset.Icc 1 N := by
  refine Finset.Subset.antisymm (Finset.biUnion_subset.mpr fun r _ ↦ spacedClass_subset_Icc N L r)
    fun k hk ↦ ?_
  rw [Finset.mem_Icc] at hk
  rw [Finset.mem_biUnion]
  by_cases h0 : k % (L + 1) = 0
  · refine ⟨L + 1, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩,
      mem_spacedClass.mpr ⟨hk.1, hk.2, ?_⟩⟩
    rw [h0, Nat.mod_self]
  · have hlt : k % (L + 1) < L + 1 := Nat.mod_lt k (Nat.succ_pos L)
    refine ⟨k % (L + 1), Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
      mem_spacedClass.mpr ⟨hk.1, hk.2, ?_⟩⟩
    rw [Nat.mod_mod]

/-- Summing a function across the $L + 1$ residue classes `spacedClass N L r` recovers its sum
over `Finset.Icc 1 N`. -/
theorem sum_spacedClass_eq_sum_Icc {M : Type*} [AddCommMonoid M] (N L : ℕ) (f : ℕ → M) :
    ∑ r ∈ Finset.Icc 1 (L + 1), ∑ k ∈ spacedClass N L r, f k = ∑ k ∈ Finset.Icc 1 N, f k := by
  rw [← Finset.sum_biUnion (pairwiseDisjoint_spacedClass N L), biUnion_spacedClass_eq_Icc]

/-- Pigeonhole averaging across the $L + 1$ spaced classes: for any $f : \mathbb{N} \to \mathbb{R}$,
some residue class $r \in \{1, \dots, L + 1\}$ has class sum at least
$\frac{1}{L + 1} \sum_{k=1}^N f(k)$. -/
theorem exists_spacedClass_sum_ge_div (N L : ℕ) (f : ℕ → ℝ) :
    ∃ r ∈ Finset.Icc 1 (L + 1),
      (∑ k ∈ Finset.Icc 1 N, f k) / ((L : ℝ) + 1) ≤ ∑ k ∈ spacedClass N L r, f k := by
  have hne : (Finset.Icc 1 (L + 1)).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  obtain ⟨r₀, hr₀, hmax⟩ :=
    Finset.exists_max_image (Finset.Icc 1 (L + 1)) (fun r ↦ ∑ k ∈ spacedClass N L r, f k) hne
  refine ⟨r₀, hr₀, ?_⟩
  have hLpos : (0 : ℝ) < (L : ℝ) + 1 := by positivity
  rw [div_le_iff₀ hLpos, ← sum_spacedClass_eq_sum_Icc N L f]
  calc
    ∑ r ∈ Finset.Icc 1 (L + 1), ∑ k ∈ spacedClass N L r, f k
        ≤ ∑ _r ∈ Finset.Icc 1 (L + 1), ∑ k ∈ spacedClass N L r₀, f k :=
          Finset.sum_le_sum fun r hr ↦ hmax r hr
    _ = ((Finset.Icc 1 (L + 1)).card : ℝ) * ∑ k ∈ spacedClass N L r₀, f k := by
          simp
    _ = (∑ k ∈ spacedClass N L r₀, f k) * ((L : ℝ) + 1) := by
          have hcard : (Finset.Icc 1 (L + 1)).card = L + 1 := by simp
          rw [hcard]
          push_cast
          ring

/-- Any two distinct ordered elements $k_1 < k_2$ of the same spaced class `spacedClass N L r` are
separated by at least $L + 1$: $k_1 + (L + 1) \le k_2$. -/
theorem gap_of_mem_spacedClass {N L r k₁ k₂ : ℕ}
    (hk₁ : k₁ ∈ spacedClass N L r) (hk₂ : k₂ ∈ spacedClass N L r) (hlt : k₁ < k₂) :
    k₁ + (L + 1) ≤ k₂ := by
  have hmod : k₁ % (L + 1) = k₂ % (L + 1) :=
    (mem_spacedClass.mp hk₁).2.2.trans (mem_spacedClass.mp hk₂).2.2.symm
  have hd₁ := Nat.div_add_mod k₁ (L + 1)
  have hd₂ := Nat.div_add_mod k₂ (L + 1)
  have hdiv_lt : k₁ / (L + 1) < k₂ / (L + 1) := by
    by_contra hge
    have hmul : (L + 1) * (k₂ / (L + 1)) ≤ (L + 1) * (k₁ / (L + 1)) :=
      Nat.mul_le_mul_left (L + 1) (not_lt.mp hge)
    omega
  have hmul_step : (L + 1) * (k₁ / (L + 1)) + (L + 1) ≤ (L + 1) * (k₂ / (L + 1)) := by
    calc
      (L + 1) * (k₁ / (L + 1)) + (L + 1) = (L + 1) * (k₁ / (L + 1) + 1) := by ring
      _ ≤ (L + 1) * (k₂ / (L + 1)) := Nat.mul_le_mul_left (L + 1) hdiv_lt
  omega

private lemma one_add_pred_card_mul_le_max'_of_gap {L : ℕ} {S : Finset ℕ} (hS : S.Nonempty)
    (h1 : ∀ k ∈ S, 1 ≤ k)
    (hgap : ∀ k₁ ∈ S, ∀ k₂ ∈ S, k₁ < k₂ → k₁ + (L + 1) ≤ k₂) :
    1 + (S.card - 1) * (L + 1) ≤ S.max' hS := by
  generalize hn : S.card = n
  induction n generalizing S with
  | zero =>
    exfalso
    have hpos := Finset.card_pos.mpr hS
    omega
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · simpa using h1 (S.max' hS) (S.max'_mem hS)
    · set b := S.max' hS
      have hb : b ∈ S := S.max'_mem hS
      set S' := S.erase b
      have hS'_sub : S' ⊆ S := Finset.erase_subset b S
      have hS'_card : S'.card = n := by
        rw [Finset.card_erase_of_mem hb, hn]
        rfl
      have hS'ne : S'.Nonempty := Finset.card_pos.mp (by omega)
      set a := S'.max' hS'ne
      have ha_S' : a ∈ S' := S'.max'_mem hS'ne
      have ha_S : a ∈ S := hS'_sub ha_S'
      have ha_lt_b : a < b := lt_of_le_of_ne (S.le_max' a ha_S) (Finset.ne_of_mem_erase ha_S')
      have ih_a : 1 + (n - 1) * (L + 1) ≤ a :=
        ih hS'ne (fun k hk ↦ h1 k (hS'_sub hk))
          (fun k₁ hk₁ k₂ hk₂ ↦ hgap k₁ (hS'_sub hk₁) k₂ (hS'_sub hk₂)) hS'_card
      have hstep : a + (L + 1) ≤ b := hgap a ha_S b hb ha_lt_b
      have hmul : n * (L + 1) = (n - 1) * (L + 1) + (L + 1) := by
        cases n with
        | zero => omega
        | succ m => simp [Nat.succ_mul]
      change 1 + n * (L + 1) ≤ b
      calc
        1 + n * (L + 1) = 1 + ((n - 1) * (L + 1) + (L + 1)) := by rw [hmul]
        _ = (1 + (n - 1) * (L + 1)) + (L + 1) := by ring
        _ ≤ a + (L + 1) := Nat.add_le_add_right ih_a (L + 1)
        _ ≤ b := hstep

/-- Every spaced class `spacedClass N L r` has cardinality at most $\lceil N / (L + 1) \rceil$. -/
theorem card_spacedClass_le_ceil (N L r : ℕ) :
    ((spacedClass N L r).card : ℝ) ≤ (⌈(N : ℝ) / ((L : ℝ) + 1)⌉ : ℝ) := by
  set S := spacedClass N L r
  have hLpos : (0 : ℝ) < (L : ℝ) + 1 := by positivity
  rcases S.eq_empty_or_nonempty with hS0 | hSne
  · rw [hS0, Finset.card_empty, Nat.cast_zero]
    exact (div_nonneg (Nat.cast_nonneg N) hLpos.le).trans (Int.le_ceil _)
  · have h1 : 1 ≤ S.card := Finset.card_pos.mpr hSne
    have hmax_le_N : S.max' hSne ≤ N := (mem_spacedClass.mp (S.max'_mem hSne)).2.1
    have hnat : 1 + (S.card - 1) * (L + 1) ≤ N :=
      (one_add_pred_card_mul_le_max'_of_gap hSne (fun k hk ↦ (mem_spacedClass.mp hk).1)
        (fun _ hk₁ _ hk₂ hlt ↦ gap_of_mem_spacedClass hk₁ hk₂ hlt)).trans hmax_le_N
    have hreal : 1 + ((S.card : ℝ) - 1) * ((L : ℝ) + 1) ≤ (N : ℝ) := by
      have hcast : ((1 + (S.card - 1) * (L + 1) : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hnat
      rwa [Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_sub h1, Nat.cast_add,
        Nat.cast_one] at hcast
    have hlt_div : (S.card : ℝ) - 1 < (N : ℝ) / ((L : ℝ) + 1) := by
      rw [lt_div_iff₀ hLpos]
      linarith
    have hceil := Int.le_ceil ((N : ℝ) / ((L : ℝ) + 1))
    by_contra! hgt
    have hgt_int : ⌈(N : ℝ) / ((L : ℝ) + 1)⌉ < (S.card : ℤ) := by
      exact_mod_cast hgt
    have hle_pred_int : ⌈(N : ℝ) / ((L : ℝ) + 1)⌉ ≤ (S.card : ℤ) - 1 := by omega
    have hle_pred_real : (⌈(N : ℝ) / ((L : ℝ) + 1)⌉ : ℝ) ≤ (S.card : ℝ) - 1 := by
      exact_mod_cast hle_pred_int
    linarith

end BlockingConstruction

end Papers.arxiv_2604_23791
