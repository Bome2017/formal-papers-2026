module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaimin Shah, Martina Cardone, Alex Dytso,
   "Functional Properties of the Focal-Entropy", arXiv:2603.02533 (v1),
   https://arxiv.org/abs/2603.02533v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.Majorization
public import PaperLib.Analysis.Convex.SchurConcave
public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.InformationTheory.Renyi.Entropy
public import PaperLib.InformationTheory.Coding.SeparableCode.EntropyBound
public import Papers.arxiv_2603_02533.ThreeBins

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.Set.Card
import TauCeti.InformationTheory.KullbackLeibler.Finite
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Majorization and Schur-Concavity Corollaries (`arXiv:2603.02533`, Section 4.5)

Formalization of Section 4.5 and Appendix C.8 of Jaimin Shah, Martina Cardone, and Alex Dytso,
*Functional Properties of the Focal-Entropy* (`arXiv:2603.02533v1`), proved in Lean under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

When the over-suppression regime is absent ($p_{\min} > p_{\gamma,a}$), the ordered probability
differences $d_i = p_{(i)} - p_{(i)}^\star$ cross from nonnegative to negative at most once and
sum to zero, so every partial sum $\sum_{i \le k} d_i$ is nonnegative and the data distribution
$P_X$ majorizes the focal-entropy minimizer $P_\gamma^\star$. Combining majorization with
Schur-concavity yields monotonicity of Shannon entropy and Rényi entropy of every order
$\alpha \in [0, \infty]$, together with monotonicity of Kullback–Leibler divergence to the
uniform distribution.

## Main declarations

* **Single-crossing partial sums and majorization**: `sum_Iic_nonneg_of_single_sign_change`,
  `majorizedBy_of_antitone_of_single_sign_change`, `supportDiffVec_neg_of_le_of_neg`,
  `sum_Iic_supportDiffVec_nonneg`, `focalOptim_majorizedBy_support`,
  `focalOptim_zero_majorizedBy_support`, `pmfProbVec`, `pmfProbVec_def`, `pmfProbVec_apply`,
  `pmfProbVec_nonneg`, `sum_pmfProbVec`, `focalOptim_majorizedBy_equiv`,
  `focalOptim_majorizedBy_fintype`.
* **Schur-concavity bridges and entropy increase**: `isSchurConcaveOn_shannonSum`,
  `isSchurConcaveOn_rpowSum_of_le_one`, `isSchurConvexOn_rpowSum_of_one_le`,
  `isSchurConcaveOn_renyiReal`, `pmfShannonEntropyReal_le_of_majorizedBy`,
  `pmfShannonEntropy_le_of_majorizedBy`, `pmfHartleyEntropy_le_of_majorizedBy`,
  `pmfMinEntropy_le_of_majorizedBy`, `pmfRenyiEntropy_le_of_majorizedBy`,
  `pmfRenyiEntropy_le_focalOptim_of_finite`, `pmfShannonEntropy_le_focalOptim_of_finite`,
  `pmfRenyiEntropy_le_focalOptim`, `pmfShannonEntropy_le_focalOptim`,
  `pmfShannonEntropyReal_le_focalOptim`.
* **Non-uniformity decrease (KL divergence to uniform)**: `isSchurConvexOn_klUniformSum`,
  `pmfCrossEntropy_uniformOfFinset`, `pmfShannonEntropy_add_klDiv_uniformOfFinset`,
  `klDiv_toMeasure_uniformOfFinset`, `klDiv_toMeasure_uniformFintype`, `discreteKLDiv_uniform_eq`,
  `klDiv_focalOptim_uniformOfFinset_support_le`, `klDiv_focalOptim_uniformFintype_le`,
  `discreteKLDiv_focalOptim_uniform_le`, `exists_fin_three_majorization_witness`.

## Source correspondence

* `AISTATS_arXiv_v2.tex` (Section 4.5, ll. 931–975; Appendix C.8,
  ll. 1817–1846):
  - Majorization definition (`\begin{definition}[Majorization]`, ll. 934–940): canonical
    `TauCeti.MajorizedBy` from `PaperLib.Analysis.Convex.Majorization`
    (`TauCeti.MajorizedBy x y` denotes $y \succ x$).
  - Proposition 16 (`prop:Majorization`, ll. 944–947) and Appendix C.8 (`app:Majorization`,
    ll. 1817–1846): `sum_Iic_nonneg_of_single_sign_change`, `supportDiffVec_neg_of_le_of_neg`,
    `sum_Iic_supportDiffVec_nonneg`, `focalOptim_majorizedBy_support`,
    `focalOptim_majorizedBy_equiv`, `focalOptim_majorizedBy_fintype`.
  - Corollary 3 (`cor:SchurConvexity`, Bullet 1, Eq. (49) `eq:SchurEntropy` & Rényi extension,
    ll. 952–961): `isSchurConcaveOn_shannonSum`, `isSchurConcaveOn_renyiReal`,
    `pmfShannonEntropyReal_le_of_majorizedBy`, `pmfRenyiEntropy_le_of_majorizedBy`,
    `pmfShannonEntropyReal_le_focalOptim`, `pmfShannonEntropy_le_focalOptim`,
    `pmfShannonEntropy_le_focalOptim_of_finite`, `pmfRenyiEntropy_le_focalOptim`,
    `pmfRenyiEntropy_le_focalOptim_of_finite`.
  - Corollary 3 (`cor:SchurConvexity`, Bullet 2, Eq. (50) `eq:SchurKL`, ll. 963–969):
    `isSchurConvexOn_klUniformSum`, `klDiv_toMeasure_uniformOfFinset`,
    `klDiv_toMeasure_uniformFintype`, `discreteKLDiv_uniform_eq`,
    `klDiv_focalOptim_uniformOfFinset_support_le`, `klDiv_focalOptim_uniformFintype_le`,
    `discreteKLDiv_focalOptim_uniform_le`.

## Formalization Notes

None for Section 4.5.
-/

@[expose] public section
noncomputable section
open InformationTheory MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

namespace PMF
export _root_.PaperLib.PMF (uniformOfFinset)
end PMF

namespace Papers.arxiv_2603_02533

section Helpers
variable {X : Type*}
private lemma ite_true_of {Q : Prop} [Decidable Q] {α : Type*} (a b : α) (h : Q) :
    (if Q then a else b) = a := ite_eq_left_iff.mpr fun hn ↦ absurd h hn
private lemma ite_false_of {Q : Prop} [Decidable Q] {α : Type*} (a b : α) (h : ¬ Q) :
    (if Q then a else b) = b := ite_eq_right_iff.mpr fun hp ↦ absurd hp h
private lemma pmf_tsum_toReal (P : PMF X) : (∑' x : X, (P x).toReal) = 1 := by
  rw [← ENNReal.tsum_toReal_eq P.apply_ne_top, P.tsum_coe, ENNReal.toReal_one]
private lemma pmf_toReal_pos {P : PMF X} {x : X} (hx : x ∈ P.support) : 0 < (P x).toReal :=
  ENNReal.toReal_pos ((P.mem_support_iff x).mp hx) (P.apply_ne_top x)
private lemma pmf_toReal_lt_one {P : PMF X} (hN : P.support.Nontrivial) (x : X) :
    (P x).toReal < 1 := by
  classical
  have hsum : Summable (fun y : X ↦ (P y).toReal) :=
    ENNReal.summable_toReal (P.tsum_coe ▸ ENNReal.one_ne_top)
  by_cases hx : x ∈ P.support
  · obtain ⟨y, hy, hyx⟩ := hN.exists_ne x
    have h := hsum.sum_le_tsum {x, y} fun _ _ ↦ ENNReal.toReal_nonneg
    rw [Finset.sum_pair hyx.symm, pmf_tsum_toReal P] at h; linarith [pmf_toReal_pos hy]
  · rw [(P.apply_eq_zero_iff x).mpr hx, ENNReal.toReal_zero]; exact zero_lt_one
private lemma neg_focalAlphaStar_div_lt_upper {γ : ℝ} (hγ : 0 ≤ γ) {P : PMF X}
    (hN : P.support.Nontrivial) {p : ℝ} (hp : p ∈ Ioo 0 1) :
    -focalAlphaStar γ P / p < focalDerivUpper γ :=
  (eq_or_lt_of_le hγ).elim (fun h0 ↦ by
    rw [← h0, focalAlphaStar_zero hN, focalDerivUpper_zero, div_lt_iff₀ hp.1]; linarith [hp.2])
    fun hγ_pos ↦ focalDerivUpper_of_pos hγ_pos ▸
      div_neg_of_neg_of_pos (neg_lt_zero.mpr (focalAlphaStar_pos hγ_pos.le hN)) hp.1
private lemma sum_equiv_toReal {n : ℕ} (e : Fin n ≃ X) (P : PMF X) :
    ∑ i : Fin n, (P (e i)).toReal = 1 := by
  let _ : Fintype X := Fintype.ofEquiv (Fin n) e
  rw [Equiv.sum_comp e (fun x : X ↦ (P x).toReal), P.sum_toReal_eq_one]
private lemma majorizedBy_comp_equiv {m n : ℕ} {x y : Fin n → ℝ} (hxy : TauCeti.MajorizedBy x y)
    (e : Fin m ≃ Fin n) : TauCeti.MajorizedBy (x ∘ e) (y ∘ e) := by
  obtain rfl : m = n := by simpa using Fintype.card_congr e
  exact (hxy.comp_perm_left e).comp_perm_right e
private def restrictPMF (p : PMF X) (S : Finset X) (hsub : p.support ⊆ ↑S) : PMF S :=
  PMF.ofFintype (fun x : S ↦ p x.1) (by
    have htsum : (∑' x : X, p x) = ∑ x ∈ S, p x :=
      tsum_eq_sum fun x hx ↦ (p.apply_eq_zero_iff x).mpr fun hm ↦ hx (hsub hm)
    rw [Finset.sum_coe_sort S p, ← htsum, p.tsum_coe])
private lemma restrictPMF_apply (p : PMF X) (S : Finset X) (hsub : p.support ⊆ ↑S) (x : S) :
    restrictPMF p S hsub x = p x.1 := PMF.ofFintype_apply _ x
private lemma pmfRenyiEntropy_restrictPMF (α : ℝ≥0∞) (p : PMF X) (S : Finset X)
    (hsub : p.support ⊆ ↑S) :
    pmfRenyiEntropy α (restrictPMF p S hsub) = pmfRenyiEntropy α p := by
  classical
  set q := restrictPMF p S hsub
  by_cases h0 : α = 0
  · subst h0; rw [pmfRenyiEntropy_zero, pmfRenyiEntropy_zero, pmfHartleyEntropy_def,
      pmfHartleyEntropy_def]
    have himg : Subtype.val '' q.support = p.support := by
      ext x; exact ⟨fun ⟨y, hy, heq⟩ ↦ heq ▸ (p.mem_support_iff y.1).mpr
        ((q.mem_support_iff y).mp hy), fun hx ↦ ⟨⟨x, hsub hx⟩,
          (q.mem_support_iff _).mpr ((p.mem_support_iff x).mp hx), rfl⟩⟩
    rw [← himg, Subtype.val_injective.encard_image]
  · by_cases h1 : α = 1
    · subst h1; rw [pmfRenyiEntropy_one, pmfRenyiEntropy_one, pmfShannonEntropy_def,
        pmfShannonEntropy_def, tsum_fintype]
      have htsum : (∑' x : X, ENNReal.ofReal (-(p x).toReal * Real.log (p x).toReal)) =
          ∑ x ∈ S, ENNReal.ofReal (-(p x).toReal * Real.log (p x).toReal) :=
        tsum_eq_sum fun x hx ↦ by
          rw [(p.apply_eq_zero_iff x).mpr fun hm ↦ hx (hsub hm), ENNReal.toReal_zero]; simp
      rw [htsum, ← Finset.sum_coe_sort S]
      exact Finset.sum_congr rfl fun y _ ↦ by rw [restrictPMF_apply]
    · by_cases htop : α = ∞
      · subst htop; rw [pmfRenyiEntropy_top, pmfRenyiEntropy_top, pmfMinEntropy_def,
          pmfMinEntropy_def]
        have hsup : (⨆ y : S, q y) = ⨆ x : X, p x :=
          le_antisymm (iSup_le fun y ↦ le_iSup p y.1) (iSup_le fun x ↦
            if hx : x ∈ S then le_iSup q ⟨x, hx⟩ else by
              rw [(p.apply_eq_zero_iff x).mpr fun hm ↦ hx (hsub hm)]; exact zero_le)
        rw [hsup]
      · rw [pmfRenyiEntropy_of_ne h0 h1 htop, pmfRenyiEntropy_of_ne h0 h1 htop, tsum_fintype]
        have hr0 : 0 < α.toReal := ENNReal.toReal_pos h0 htop
        have htsum : (∑' x : X, p x ^ α.toReal) = ∑ x ∈ S, p x ^ α.toReal :=
          tsum_eq_sum fun x hx ↦ by
            rw [(p.apply_eq_zero_iff x).mpr fun hm ↦ hx (hsub hm), ENNReal.zero_rpow_of_pos hr0]
        rw [htsum, ← Finset.sum_coe_sort S]; congr 3
end Helpers

section Majorization
variable {X : Type*} {γ : ℝ} {P : PMF X}
/-- A zero-sum vector `d : Fin n → ℝ` whose entries cross from nonnegative to negative at most
once has nonnegative partial sums $\sum_{i \le k} d_i \ge 0$ for every $k$. -/
theorem sum_Iic_nonneg_of_single_sign_change {n : ℕ} {d : Fin n → ℝ} (hsum : ∑ i, d i = 0)
    (hsign : ∀ ⦃i j : Fin n⦄, i ≤ j → d i < 0 → d j ≤ 0) (k : Fin n) :
    0 ≤ ∑ i ∈ Finset.Iic k, d i := by
  by_cases hneg : ∃ i ∈ Finset.Iic k, d i < 0
  · obtain ⟨i₀, hi₀k, hdi₀⟩ := hneg
    have hcompl : ∑ j ∈ (Finset.Iic k)ᶜ, d j ≤ 0 := Finset.sum_nonpos fun j hj ↦
      hsign ((Finset.mem_Iic.mp hi₀k).trans (not_le.mp (Finset.mem_Iic.not.mp
        (Finset.mem_compl.mp hj))).le) hdi₀
    linarith [Finset.sum_add_sum_compl (Finset.Iic k) d]
  · push Not at hneg; exact Finset.sum_nonneg hneg
/-- Two antitone tuples `x, y : Fin n → ℝ` with equal total sum such that `y - x` crosses from
nonnegative to negative at most once satisfy `TauCeti.MajorizedBy x y` ($y \succ x$). -/
theorem majorizedBy_of_antitone_of_single_sign_change {n : ℕ} {x y : Fin n → ℝ} (hx : Antitone x)
    (hy : Antitone y) (hsum : ∑ i, x i = ∑ i, y i)
    (hsign : ∀ ⦃i j : Fin n⦄, i ≤ j → y i - x i < 0 → y j - x j ≤ 0) :
    TauCeti.MajorizedBy x y := by
  rw [TauCeti.majorizedBy_iff_weaklySubmajorizedBy_and_sum_eq,
    TauCeti.weaklySubmajorizedBy_iff_forall_fin, TauCeti.decSort_eq_self_of_antitone hx,
    TauCeti.decSort_eq_self_of_antitone hy]
  refine ⟨fun k ↦ ?_, hsum⟩
  have hk := sum_Iic_nonneg_of_single_sign_change (d := fun i ↦ y i - x i)
    (by rw [Finset.sum_sub_distrib, hsum, sub_self]) hsign k
  rw [Finset.sum_sub_distrib] at hk; linarith
/-- When $p_{\min} > p_{\gamma,a}$ and $\gamma > 0$, negativity of $d_i$ propagates downward to
all $j \ge i$ on the support. -/
theorem supportDiffVec_neg_of_le_of_neg (hγ : 0 < γ) (hS : P.support.Finite)
    (hmin : focalLowerRoot γ P < supportMinProb P hS) {i j : Fin hS.toFinset.card} (hij : i ≤ j)
    (hneg : supportDiffVec γ P hS i < 0) : supportDiffVec γ P hS j < 0 := by
  by_cases hN : P.support.Nontrivial
  · have hi_lt_ub : supportSortedProb P hS i < focalUpperRoot γ P := not_le.mp fun hge ↦
      not_le.mpr hneg (supportDiffVec_nonneg_of_upperRoot_le hγ hS hN hge)
    obtain ⟨x, hx, hpx, _, _⟩ := exists_mem_support_eq_supportSortedProb hγ.le P hS j
    exact supportDiffVec_neg_of_mem_Ioo hγ hS hN
      ⟨hmin.trans_le (hpx ▸ supportMinProb_le_toReal P hS hx),
        (supportSortedProb_antitone P hS hij).trans_lt hi_lt_ub⟩
  · exfalso
    rw [(supportDiffVec_eq_zero_iff hγ.le P hS).mpr
      (focalOptim_of_subsingleton γ (Set.not_nontrivial_iff.mp hN)), Pi.zero_apply] at hneg
    exact lt_irrefl 0 hneg
/-- When $p_{\min} > p_{\gamma,a}$ and $\gamma > 0$, every partial sum $\sum_{i \le k} d_i$ of
`supportDiffVec` is nonnegative. -/
theorem sum_Iic_supportDiffVec_nonneg (hγ : 0 < γ) (hS : P.support.Finite)
    (hmin : focalLowerRoot γ P < supportMinProb P hS) (k : Fin hS.toFinset.card) :
    0 ≤ ∑ i ∈ Finset.Iic k, supportDiffVec γ P hS i :=
  sum_Iic_nonneg_of_single_sign_change (sum_supportDiffVec hγ.le P hS)
    (fun _ _ hij hneg ↦ (supportDiffVec_neg_of_le_of_neg hγ hS hmin hij hneg).le) k
/-- When $\gamma > 0$ and $p_{\min} > p_{\gamma,a}$ on a finite support, the data distribution
$P_X$ majorizes the focal-entropy minimizer $P_\gamma^\star$ on its support ($P_X \succ
P_\gamma^\star$). -/
theorem focalOptim_majorizedBy_support (hγ : 0 < γ) (hS : P.support.Finite)
    (hmin : focalLowerRoot γ P < supportMinProb P hS) :
    TauCeti.MajorizedBy (supportSortedOptimProb γ P hS) (supportSortedProb P hS) :=
  majorizedBy_of_antitone_of_single_sign_change (supportSortedOptimProb_antitone γ P hS)
    (supportSortedProb_antitone P hS)
    ((sum_supportSortedOptimProb hγ.le P hS).trans (sum_supportSortedProb P hS).symm)
    fun _ _ hij hneg ↦ (supportDiffVec_neg_of_le_of_neg hγ hS hmin hij hneg).le
/-- At $\gamma = 0$, $P_0^\star = P_X$, so `supportSortedOptimProb 0 P hS` is trivially majorized
by `supportSortedProb P hS`. -/
theorem focalOptim_zero_majorizedBy_support (P : PMF X) (hS : P.support.Finite) :
    TauCeti.MajorizedBy (supportSortedOptimProb 0 P hS) (supportSortedProb P hS) := by
  rw [supportSortedOptimProb_def, focalOptim_zero, ← supportSortedProb_def]
  exact TauCeti.MajorizedBy.refl _
/-- Probability mass vector of `P : PMF X` on a finite type `X`, indexed by
`Fin (Fintype.card X)` via `(Fintype.equivFin X).symm`. -/
def pmfProbVec [Fintype X] (P : PMF X) : Fin (Fintype.card X) → ℝ :=
  fun i ↦ (P ((Fintype.equivFin X).symm i)).toReal
/-- Definitional unfolding of `pmfProbVec`. -/
theorem pmfProbVec_def [Fintype X] (P : PMF X) :
    pmfProbVec P = fun i ↦ (P ((Fintype.equivFin X).symm i)).toReal := rfl
/-- Coordinate evaluation of `pmfProbVec`. -/
@[simp, grind =] theorem pmfProbVec_apply [Fintype X] (P : PMF X) (i : Fin (Fintype.card X)) :
    pmfProbVec P i = (P ((Fintype.equivFin X).symm i)).toReal := rfl
/-- Every coordinate of `pmfProbVec P` is nonnegative. -/
theorem pmfProbVec_nonneg [Fintype X] (P : PMF X) (i : Fin (Fintype.card X)) :
    0 ≤ pmfProbVec P i := ENNReal.toReal_nonneg
/-- Coordinates of `pmfProbVec P` sum to `1`. -/
theorem sum_pmfProbVec [Fintype X] (P : PMF X) : ∑ i, pmfProbVec P i = 1 :=
  sum_equiv_toReal (Fintype.equivFin X).symm P
/-- Under any equivalence `e : Fin n ≃ X`, when $\gamma > 0$ and $p_{\min} > p_{\gamma,a}$, the
full probability vector of $P_X$ majorizes that of $P_\gamma^\star$ (including zero-mass outcomes
outside `P.support`). -/
theorem focalOptim_majorizedBy_equiv {n : ℕ} (e : Fin n ≃ X) (hγ : 0 < γ) (hS : P.support.Finite)
    (hmin : focalLowerRoot γ P < supportMinProb P hS) :
    TauCeti.MajorizedBy (fun i ↦ (focalOptim γ P (e i)).toReal) (fun i ↦ (P (e i)).toReal) := by
  set u : Fin n → ℝ := fun i ↦ (P (e i)).toReal
  set v : Fin n → ℝ := fun i ↦ (focalOptim γ P (e i)).toReal
  by_cases hN : P.support.Nontrivial
  · set α := focalAlphaStar γ P
    have hα : 0 < α := focalAlphaStar_pos hγ.le hN
    let g : ℝ → ℝ := fun p ↦ if p ≤ 0 then 0 else focalLossDerivInvExt γ (-α / p)
    have hg_mono : Monotone g := fun p₁ p₂ hp₁₂ ↦ by
      dsimp only [g]; by_cases hp₁ : p₁ ≤ 0
      · rw [ite_true_of _ _ hp₁]; by_cases hp₂ : p₂ ≤ 0
        · rw [ite_true_of _ _ hp₂]
        · rw [ite_false_of _ _ hp₂, focalLossDerivInvExt_def]
          split_ifs with ht <;> [exact focalLossDerivInv_nonneg hγ.le ht; exact zero_le_one]
      · rw [ite_false_of _ _ hp₁, ite_false_of _ _ (not_le.mpr ((not_le.mp hp₁).trans_le hp₁₂))]
        have hdiv := div_le_div_of_nonneg_left hα.le (not_le.mp hp₁) hp₁₂
        exact focalLossDerivInvExt_monotone hγ.le
          (by linarith [show -α / p₁ = -(α / p₁) by ring, show -α / p₂ = -(α / p₂) by ring])
    have hvu : v = g ∘ u := funext fun i ↦ by
      dsimp only [v, u, g, Function.comp_apply]
      by_cases hx : e i ∈ P.support
      · have hp : (P (e i)).toReal ∈ Ioo 0 1 := ⟨pmf_toReal_pos hx, pmf_toReal_lt_one hN (e i)⟩
        rw [toReal_focalOptim_of_mem_support hγ.le hN hx, ite_false_of _ _ (not_le.mpr hp.1),
          focalLossDerivInvExt_of_lt (neg_focalAlphaStar_div_lt_upper hγ.le hN hp)]
      · rw [focalOptim_apply_of_not_mem_support γ P hx, (P.apply_eq_zero_iff (e i)).mpr hx,
          ENNReal.toReal_zero, ite_true_of _ _ le_rfl]
    have hsort_v : TauCeti.decSort v = g ∘ TauCeti.decSort u := by
      rw [hvu, TauCeti.decSort_comp_monotone hg_mono u]
    have hdiff : ∀ k : Fin n, TauCeti.decSort u k - TauCeti.decSort v k =
        focalPointwiseDiff γ P (e (Tuple.sortDesc u k)) := fun k ↦ by
      have hu_k : TauCeti.decSort u k = u (Tuple.sortDesc u k) :=
        congr_fun (TauCeti.decSort_eq_comp_sortDesc u) k
      have hv_k : TauCeti.decSort v k = v (Tuple.sortDesc u k) := by
        rw [hsort_v, Function.comp_apply, hu_k, hvu, Function.comp_apply]
      rw [hu_k, hv_k, focalPointwiseDiff_def]
    have hsum_eq : ∑ i, v i = ∑ i, u i :=
      (sum_equiv_toReal e (focalOptim γ P)).trans (sum_equiv_toReal e P).symm
    rw [TauCeti.majorizedBy_iff_weaklySubmajorizedBy_and_sum_eq,
      TauCeti.weaklySubmajorizedBy_iff_forall_fin]
    refine ⟨fun k ↦ ?_, hsum_eq⟩
    have hk := sum_Iic_nonneg_of_single_sign_change
      (d := fun i ↦ TauCeti.decSort u i - TauCeti.decSort v i)
      (by simp [Finset.sum_sub_distrib, hsum_eq]) (fun i j hij hneg ↦ ?_) k
    · rw [Finset.sum_sub_distrib] at hk; linarith
    · rw [hdiff j]; set xj := e (Tuple.sortDesc u j)
      by_cases hxj : xj ∈ P.support
      · set xi := e (Tuple.sortDesc u i)
        have hle_ij : (P xj).toReal ≤ (P xi).toReal := by
          have h := TauCeti.decSort_antitone u hij; rwa [TauCeti.decSort_eq_comp_sortDesc] at h
        have hxi : xi ∈ P.support := (P.mem_support_iff xi).mpr fun h0 ↦
          not_lt.mpr (hle_ij.trans_eq (by simp [h0])) (pmf_toReal_pos hxj)
        rw [hdiff i] at hneg
        exact ((focalPointwiseDiff_neg_iff hγ hN hxj).mpr
          ⟨hmin.trans_le (supportMinProb_le_toReal P hS hxj),
            hle_ij.trans_lt ((focalPointwiseDiff_neg_iff hγ hN hxi).mp hneg).2⟩).le
      · rw [focalPointwiseDiff_def, (P.apply_eq_zero_iff xj).mpr hxj,
          focalOptim_apply_of_not_mem_support γ P hxj, ENNReal.toReal_zero, sub_self]
  · have heq : focalOptim γ P = P := focalOptim_of_subsingleton γ (Set.not_nontrivial_iff.mp hN)
    simpa only [v, u, heq] using TauCeti.MajorizedBy.refl u
/-- On a finite type `X`, when $\gamma > 0$ and $p_{\min} > p_{\gamma,a}$, `pmfProbVec P`
majorizes `pmfProbVec (focalOptim γ P)`. -/
theorem focalOptim_majorizedBy_fintype [Fintype X] (hγ : 0 < γ)
    (hmin : focalLowerRoot γ P < supportMinProb P P.support.toFinite) :
    TauCeti.MajorizedBy (pmfProbVec (focalOptim γ P)) (pmfProbVec P) :=
  focalOptim_majorizedBy_equiv (Fintype.equivFin X).symm hγ P.support.toFinite hmin
end Majorization

section SchurEntropy
variable {X : Type*} {γ : ℝ} {P Q : PMF X}
/-- The discrete Shannon entropy functional $x \mapsto \sum_i -x_i \log x_i$ is Schur-concave on
the nonnegative orthant $\{x : \mathrm{Fin}\,n \to \mathbb{R} \mid \forall i,\, 0 \le x_i\}$. -/
theorem isSchurConcaveOn_shannonSum (n : ℕ) :
    TauCeti.IsSchurConcaveOn {x : Fin n → ℝ | ∀ i, 0 ≤ x i}
      (fun x ↦ ∑ i, Real.negMulLog (x i)) :=
  Real.concaveOn_negMulLog.isSchurConcaveOn_sum
/-- For $0 \le r \le 1$, the power-sum functional $x \mapsto \sum_i x_i^r$ is Schur-concave on the
nonnegative orthant. -/
theorem isSchurConcaveOn_rpowSum_of_le_one {n : ℕ} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    TauCeti.IsSchurConcaveOn {x : Fin n → ℝ | ∀ i, 0 ≤ x i} (fun x ↦ ∑ i, (x i) ^ r) :=
  (Real.concaveOn_rpow hr0 hr1).isSchurConcaveOn_sum
/-- For $1 \le r$, the power-sum functional $x \mapsto \sum_i x_i^r$ is Schur-convex on the
nonnegative orthant. -/
theorem isSchurConvexOn_rpowSum_of_one_le {n : ℕ} {r : ℝ} (hr1 : 1 ≤ r) :
    TauCeti.IsSchurConvexOn {x : Fin n → ℝ | ∀ i, 0 ≤ x i} (fun x ↦ ∑ i, (x i) ^ r) :=
  (convexOn_rpow hr1).isSchurConvexOn_sum
/-- For every $r > 0$ with $r \ne 1$, the real Rényi functional
$x \mapsto (1 - r)^{-1} \log(\sum_i x_i^r)$ is Schur-concave on nonnegative tuples with positive
total mass. -/
theorem isSchurConcaveOn_renyiReal {n : ℕ} {r : ℝ} (hr0 : 0 < r) (hr1 : r ≠ 1) :
    TauCeti.IsSchurConcaveOn {x : Fin n → ℝ | (∀ i, 0 ≤ x i) ∧ 0 < ∑ i, x i}
      (fun x ↦ (1 - r)⁻¹ * Real.log (∑ i, (x i) ^ r)) := by
  set s : Set (Fin n → ℝ) := {x : Fin n → ℝ | (∀ i, 0 ≤ x i) ∧ 0 < ∑ i, x i}
  have hsub : s ⊆ {x : Fin n → ℝ | ∀ i, 0 ≤ x i} := fun _ hx ↦ hx.1
  have hmaps : MapsTo (fun x : Fin n → ℝ ↦ ∑ i, (x i) ^ r) s (Ioi 0) := fun x hx ↦ by
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx.2.ne'
    exact (Real.rpow_pos_of_pos (lt_of_le_of_ne (hx.1 i₀) (Ne.symm hi₀)) r).trans_le
      (Finset.single_le_sum (fun j _ ↦ Real.rpow_nonneg (hx.1 j) r) (Finset.mem_univ i₀))
  rcases lt_or_gt_of_ne hr1 with hlt | hgt
  · exact ((isSchurConcaveOn_rpowSum_of_le_one (n := n) hr0.le hlt.le).mono hsub).comp_monotoneOn
      (fun _ ha _ _ hab ↦ mul_le_mul_of_nonneg_left (Real.log_le_log ha hab)
        (inv_nonneg.mpr (sub_nonneg.mpr hlt.le))) hmaps
  · exact ((isSchurConvexOn_rpowSum_of_one_le (n := n) hgt.le).mono hsub).comp_antitoneOn
      (fun _ ha _ _ hab ↦ mul_le_mul_of_nonpos_left (Real.log_le_log ha hab)
        (inv_nonpos.mpr (sub_nonpos.mpr hgt.le))) hmaps
/-- Schur-concavity of real Shannon entropy on a finite type: if `P` majorizes `Q`, then
`pmfShannonEntropyReal P ≤ pmfShannonEntropyReal Q`. -/
theorem pmfShannonEntropyReal_le_of_majorizedBy [Fintype X]
    (hmaj : TauCeti.MajorizedBy (pmfProbVec Q) (pmfProbVec P)) :
    pmfShannonEntropyReal P ≤ pmfShannonEntropyReal Q := by
  have hsum : ∀ R : PMF X, pmfShannonEntropyReal R = ∑ i, Real.negMulLog (pmfProbVec R i) :=
    fun R ↦ by rw [pmfShannonEntropyReal_def,
      ← Equiv.sum_comp (Fintype.equivFin X).symm (fun x : X ↦ Real.negMulLog (R x).toReal)]; rfl
  rw [hsum P, hsum Q]
  exact TauCeti.isSchurConcaveOn_iff.mp (isSchurConcaveOn_shannonSum (Fintype.card X))
    (pmfProbVec_nonneg Q) (pmfProbVec_nonneg P) hmaj
/-- Schur-concavity of extended-real Shannon entropy on a finite type: if `P` majorizes `Q`, then
`pmfShannonEntropy P ≤ pmfShannonEntropy Q`. -/
theorem pmfShannonEntropy_le_of_majorizedBy [Fintype X]
    (hmaj : TauCeti.MajorizedBy (pmfProbVec Q) (pmfProbVec P)) :
    pmfShannonEntropy P ≤ pmfShannonEntropy Q := by
  rw [pmfShannonEntropy_eq_ofReal_pmfShannonEntropyReal,
    pmfShannonEntropy_eq_ofReal_pmfShannonEntropyReal]
  exact ENNReal.ofReal_le_ofReal (pmfShannonEntropyReal_le_of_majorizedBy hmaj)
private lemma card_support_le_of_majorizedBy_nonneg {n : ℕ} {u v : Fin n → ℝ}
    (hu : ∀ i, 0 ≤ u i) (hmaj : TauCeti.MajorizedBy v u) :
    (Finset.univ.filter fun i : Fin n ↦ u i ≠ 0).card ≤
      (Finset.univ.filter fun i : Fin n ↦ v i ≠ 0).card := by
  set Sv := Finset.univ.filter fun i : Fin n ↦ v i ≠ 0; set m := Sv.card
  have hsum_v : ∑ i, v i = ∑ i ∈ Sv, v i :=
    (Finset.sum_subset (Finset.subset_univ Sv) fun i _ hi ↦ by simpa [Sv] using hi).symm
  have hle1 : ∑ i ∈ Sv, v i ≤ TauCeti.prefixSum m (TauCeti.decSort v) := by
    simpa [m] using TauCeti.sum_le_prefixSum_decSort v Sv
  have hle2 := TauCeti.weaklySubmajorizedBy_def.mp hmaj.weaklySubmajorizedBy m
  set Fm := Finset.univ.filter fun i : Fin n ↦ i.val < m
  have hps_u := TauCeti.prefixSum_def m (TauCeti.decSort u)
  have hdu_nn : ∀ i : Fin n, 0 ≤ TauCeti.decSort u i := fun i ↦ by
    rw [TauCeti.decSort_eq_comp_sortDesc]; exact hu _
  have hcompl_le : ∑ i ∈ Fmᶜ, TauCeti.decSort u i ≤ 0 := by
    have htot := Finset.sum_add_sum_compl Fm (TauCeti.decSort u)
    rw [TauCeti.sum_decSort, ← hmaj.sum_eq, hsum_v] at htot; linarith
  have hcompl_zero : ∀ i ∈ Fmᶜ, TauCeti.decSort u i = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hdu_nn i).mp
      (le_antisymm hcompl_le (Finset.sum_nonneg fun i _ ↦ hdu_nn i))
  have hsub_du : (Finset.univ.filter fun i : Fin n ↦ TauCeti.decSort u i ≠ 0) ⊆ Fm := fun i hi ↦ by
    by_contra him; exact (Finset.mem_filter.mp hi).2 (hcompl_zero i (Finset.mem_compl.mpr him))
  have hcard_Fm : Fm.card ≤ m := by
    calc Fm.card = (Fm.image Fin.val).card :=
          (Finset.card_image_of_injective Fm Fin.val_injective).symm
      _ ≤ (Finset.range m).card := Finset.card_le_card fun k hk ↦ by
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hk
          exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
      _ = m := Finset.card_range m
  have hcard_perm : (Finset.univ.filter fun i : Fin n ↦ u i ≠ 0).card =
      (Finset.univ.filter fun i : Fin n ↦ TauCeti.decSort u i ≠ 0).card :=
    Finset.card_equiv (Tuple.sortDesc u).symm fun i ↦ by simp [TauCeti.decSort_eq_comp_sortDesc]
  exact hcard_perm ▸ (Finset.card_le_card hsub_du).trans hcard_Fm
/-- Schur-concavity of Hartley entropy ($\alpha = 0$) on a finite type: if `P` majorizes `Q`,
then `pmfHartleyEntropy P ≤ pmfHartleyEntropy Q`. -/
theorem pmfHartleyEntropy_le_of_majorizedBy [Fintype X]
    (hmaj : TauCeti.MajorizedBy (pmfProbVec Q) (pmfProbVec P)) :
    pmfHartleyEntropy P ≤ pmfHartleyEntropy Q := by
  have hencard : ∀ R : PMF X, R.support.encard =
      ((Finset.univ.filter fun i : Fin (Fintype.card X) ↦ pmfProbVec R i ≠ 0).card : ℕ∞) :=
    fun R ↦ by
      set F := Finset.univ.filter fun i : Fin (Fintype.card X) ↦ pmfProbVec R i ≠ 0
      have himg : (Fintype.equivFin X).symm '' (F : Set (Fin (Fintype.card X))) = R.support := by
        ext x; constructor
        · rintro ⟨i, hi, rfl⟩
          exact (R.mem_support_iff _).mpr fun h0 ↦
            (Finset.mem_filter.mp hi).2 (by simp [pmfProbVec_apply, h0])
        · intro hx
          refine ⟨Fintype.equivFin X x, Finset.mem_coe.mpr (Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, ?_⟩), (Fintype.equivFin X).symm_apply_apply x⟩
          simpa [pmfProbVec_apply] using (pmf_toReal_pos hx).ne'
      rw [← himg, (Fintype.equivFin X).symm.injective.encard_image,
        Set.encard_coe_eq_coe_finsetCard]
  have hcard_le : P.support.encard ≤ Q.support.encard := by
    rw [hencard P, hencard Q]
    exact Nat.cast_le.mpr (card_support_le_of_majorizedBy_nonneg (pmfProbVec_nonneg P) hmaj)
  rw [pmfHartleyEntropy_def, pmfHartleyEntropy_def]
  exact EReal.toENNReal_le_toENNReal (ENNReal.log_monotone (ENat.toENNReal_mono hcard_le))
/-- Schur-concavity of min-entropy ($\alpha = \infty$) on a finite type: if `P` majorizes `Q`,
then `pmfMinEntropy P ≤ pmfMinEntropy Q`. -/
theorem pmfMinEntropy_le_of_majorizedBy [Fintype X]
    (hmaj : TauCeti.MajorizedBy (pmfProbVec Q) (pmfProbVec P)) :
    pmfMinEntropy P ≤ pmfMinEntropy Q := by
  have hsup_ne_top : ⨆ y : X, P y ≠ ∞ := ((iSup_le P.coe_le_one).trans_lt ENNReal.one_lt_top).ne
  have hP_le : ∀ j : Fin (Fintype.card X), pmfProbVec P j ≤ (⨆ y : X, P y).toReal := fun j ↦
    ENNReal.toReal_mono hsup_ne_top (le_iSup (fun y : X ↦ P y) _)
  have hQ_le_sup : ⨆ x : X, Q x ≤ ⨆ y : X, P y := iSup_le fun x ↦ by
    have h := hmaj.weaklySubmajorizedBy.le_of_forall_le hP_le (Fintype.equivFin X x)
    simp only [pmfProbVec_apply, Equiv.symm_apply_apply] at h
    exact (ENNReal.toReal_le_toReal (Q.apply_ne_top x) hsup_ne_top).mp h
  rw [pmfMinEntropy_def, pmfMinEntropy_def]
  exact EReal.toENNReal_le_toENNReal (EReal.neg_le_neg_iff.mpr (ENNReal.log_monotone hQ_le_sup))
/-- Schur-concavity of Rényi entropy of every order $\alpha \in [0, \infty]$ on a finite type:
if `P` majorizes `Q`, then `pmfRenyiEntropy α P ≤ pmfRenyiEntropy α Q`. -/
theorem pmfRenyiEntropy_le_of_majorizedBy [Fintype X]
    (hmaj : TauCeti.MajorizedBy (pmfProbVec Q) (pmfProbVec P)) (α : ℝ≥0∞) :
    pmfRenyiEntropy α P ≤ pmfRenyiEntropy α Q := by
  by_cases h0 : α = 0
  · subst h0; simpa using pmfHartleyEntropy_le_of_majorizedBy hmaj
  · by_cases h1 : α = 1
    · subst h1; simpa using pmfShannonEntropy_le_of_majorizedBy hmaj
    · by_cases htop : α = ∞
      · subst htop; simpa using pmfMinEntropy_le_of_majorizedBy hmaj
      · rw [pmfRenyiEntropy_fintype h0 h1 htop, pmfRenyiEntropy_fintype h0 h1 htop]
        have hr0 : 0 < α.toReal := ENNReal.toReal_pos h0 htop
        have hr1 : α.toReal ≠ 1 := fun heq ↦
          h1 (by rw [← ENNReal.ofReal_toReal htop, heq, ENNReal.ofReal_one])
        have hsum_eq : ∀ R : PMF X,
            ∑ x : X, (R x).toReal ^ α.toReal = ∑ i, pmfProbVec R i ^ α.toReal := fun R ↦ by
          rw [← Equiv.sum_comp (Fintype.equivFin X).symm (fun x : X ↦ (R x).toReal ^ α.toReal)]; rfl
        rw [hsum_eq P, hsum_eq Q]
        exact ENNReal.ofReal_le_ofReal (TauCeti.isSchurConcaveOn_iff.mp
          (isSchurConcaveOn_renyiReal hr0 hr1)
          ⟨pmfProbVec_nonneg Q, by rw [sum_pmfProbVec]; exact zero_lt_one⟩
          ⟨pmfProbVec_nonneg P, by rw [sum_pmfProbVec]; exact zero_lt_one⟩ hmaj)
/-- On an arbitrary alphabet `X`, when $\gamma > 0$, $P_X$ has finite support, and
$p_{\min} > p_{\gamma,a}$, Rényi entropy increases for every order $\alpha \in [0, \infty]$:
$H_\alpha(P_X) \le H_\alpha(P_\gamma^\star)$. -/
theorem pmfRenyiEntropy_le_focalOptim_of_finite (α : ℝ≥0∞) (hγ : 0 < γ) (hS : P.support.Finite)
    (hmin : focalLowerRoot γ P < supportMinProb P hS) :
    pmfRenyiEntropy α P ≤ pmfRenyiEntropy α (focalOptim γ P) := by
  have hsubP : P.support ⊆ ↑hS.toFinset := fun x hx ↦ Finset.mem_coe.mpr (hS.mem_toFinset.mpr hx)
  have hsubQ : (focalOptim γ P).support ⊆ ↑hS.toFinset :=
    (focalOptim_support hγ.le P).subset.trans hsubP
  rw [← pmfRenyiEntropy_restrictPMF α P hS.toFinset hsubP,
    ← pmfRenyiEntropy_restrictPMF α (focalOptim γ P) hS.toFinset hsubQ]
  set u₀ : Fin hS.toFinset.card → ℝ := fun j ↦ (P (hS.toFinset.equivFin.symm j)).toReal
  set v₀ : Fin hS.toFinset.card → ℝ :=
    fun j ↦ (focalOptim γ P (hS.toFinset.equivFin.symm j)).toReal
  have hm_sorted := focalOptim_majorizedBy_support hγ hS hmin
  have hm_unsorted : TauCeti.MajorizedBy v₀ u₀ := by
    have h := (hm_sorted.comp_perm_left (Tuple.sortDesc v₀).symm).comp_perm_right
      (Tuple.sortDesc u₀).symm
    have hv : supportSortedOptimProb γ P hS ∘ (Tuple.sortDesc v₀).symm = v₀ := by
      ext j; simp [supportSortedOptimProb_def, TauCeti.decSort_eq_comp_sortDesc, v₀]
    have hu : supportSortedProb P hS ∘ (Tuple.sortDesc u₀).symm = u₀ := by
      ext j; simp [supportSortedProb_def, TauCeti.decSort_eq_comp_sortDesc, u₀]
    rwa [hv, hu] at h
  set e : Fin (Fintype.card hS.toFinset) ≃ Fin hS.toFinset.card :=
    (Fintype.equivFin hS.toFinset).symm.trans hS.toFinset.equivFin
  have hm_vec : TauCeti.MajorizedBy (pmfProbVec (restrictPMF (focalOptim γ P) hS.toFinset hsubQ))
      (pmfProbVec (restrictPMF P hS.toFinset hsubP)) := by
    convert majorizedBy_comp_equiv hm_unsorted e using 1 <;>
      (ext i; simp [pmfProbVec_apply, restrictPMF_apply, u₀, v₀, e])
  exact pmfRenyiEntropy_le_of_majorizedBy hm_vec α
/-- On an arbitrary alphabet `X`, when $\gamma > 0$, $P_X$ has finite support, and
$p_{\min} > p_{\gamma,a}$, Shannon entropy increases: $H(P_X) \le H(P_\gamma^\star)$. -/
theorem pmfShannonEntropy_le_focalOptim_of_finite (hγ : 0 < γ) (hS : P.support.Finite)
    (hmin : focalLowerRoot γ P < supportMinProb P hS) :
    pmfShannonEntropy P ≤ pmfShannonEntropy (focalOptim γ P) := by
  simpa using pmfRenyiEntropy_le_focalOptim_of_finite 1 hγ hS hmin
/-- On a finite type `X`, when $\gamma > 0$ and $p_{\min} > p_{\gamma,a}$, Rényi entropy increases
for every order $\alpha \in [0, \infty]$: $H_\alpha(P_X) \le H_\alpha(P_\gamma^\star)$. -/
theorem pmfRenyiEntropy_le_focalOptim [Finite X] (α : ℝ≥0∞) (hγ : 0 < γ)
    (hmin : focalLowerRoot γ P < supportMinProb P P.support.toFinite) :
    pmfRenyiEntropy α P ≤ pmfRenyiEntropy α (focalOptim γ P) :=
  pmfRenyiEntropy_le_focalOptim_of_finite α hγ P.support.toFinite hmin
/-- On a finite type `X`, when $\gamma > 0$ and $p_{\min} > p_{\gamma,a}$, extended-real Shannon
entropy increases: $H(P_X) \le H(P_\gamma^\star)$. -/
theorem pmfShannonEntropy_le_focalOptim [Finite X] (hγ : 0 < γ)
    (hmin : focalLowerRoot γ P < supportMinProb P P.support.toFinite) :
    pmfShannonEntropy P ≤ pmfShannonEntropy (focalOptim γ P) :=
  pmfShannonEntropy_le_focalOptim_of_finite hγ P.support.toFinite hmin
/-- On a finite type `X`, when $\gamma > 0$ and $p_{\min} > p_{\gamma,a}$, real-valued Shannon
entropy increases: $H(P_X) \le H(P_\gamma^\star)$. -/
theorem pmfShannonEntropyReal_le_focalOptim [Fintype X] (hγ : 0 < γ)
    (hmin : focalLowerRoot γ P < supportMinProb P P.support.toFinite) :
    pmfShannonEntropyReal P ≤ pmfShannonEntropyReal (focalOptim γ P) :=
  pmfShannonEntropyReal_le_of_majorizedBy (focalOptim_majorizedBy_fintype hγ hmin)
end SchurEntropy

section NonUniformity
variable {X : Type*} {γ : ℝ} {P Q : PMF X}
/-- The uniform-reference divergence functional $x \mapsto \log n - \sum_i -x_i \log x_i$ is
Schur-convex on the nonnegative orthant. -/
theorem isSchurConvexOn_klUniformSum (n : ℕ) :
    TauCeti.IsSchurConvexOn {x : Fin n → ℝ | ∀ i, 0 ≤ x i}
      (fun x ↦ Real.log n - ∑ i, Real.negMulLog (x i)) := by
  simpa [sub_eq_add_neg] using
    (TauCeti.isSchurConvexOn_const {x : Fin n → ℝ | ∀ i, 0 ≤ x i} (Real.log n)).add
      (isSchurConcaveOn_shannonSum n).neg
/-- Cross-entropy of `Q : PMF X` relative to the uniform distribution `PMF.uniformOfFinset S hS` on
any nonempty finite superset $S \supseteq \mathrm{supp}(Q)$ equals $\log |S|$. -/
theorem pmfCrossEntropy_uniformOfFinset {S : Finset X} (hS : S.Nonempty) (hsub : Q.support ⊆ ↑S) :
    pmfCrossEntropy Q (PMF.uniformOfFinset S hS) = ENNReal.ofReal (Real.log S.card) := by
  rw [pmfCrossEntropy_def]
  have hterm : ∀ x : X, Q x * (-ENNReal.log (PMF.uniformOfFinset S hS x)).toENNReal =
      Q x * ENNReal.ofReal (Real.log S.card) := fun x ↦ by
    by_cases hx : x ∈ S
    · have hu_ne0 : (S.card : ℝ≥0∞)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)
      have hu_netop : (S.card : ℝ≥0∞)⁻¹ ≠ ∞ :=
        ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr hS.card_ne_zero)
      rw [PaperLib.PMF.uniformOfFinset_def, PMF.ofFinset_apply,
        Set.indicator_of_mem (Finset.mem_coe.mpr hx),
        ENNReal.log_pos_real hu_ne0 hu_netop, ENNReal.toReal_inv, ENNReal.toReal_natCast,
        Real.log_inv, ← EReal.coe_neg, neg_neg, EReal.real_coe_toENNReal]
    · rw [(Q.apply_eq_zero_iff x).mpr fun hm ↦ hx (Finset.mem_coe.mp (hsub hm)), zero_mul,
        zero_mul]
  simp_rw [hterm, ENNReal.tsum_mul_right, Q.tsum_coe, one_mul]
/-- Exact entropy–divergence identity $H(Q) + D_{\mathsf{KL}}(Q \| U_S) = \log |S|$ for any PMF
supported in a nonempty finite set $S$. -/
theorem pmfShannonEntropy_add_klDiv_uniformOfFinset [MeasurableSpace X]
    [MeasurableSingletonClass X] {S : Finset X} (hS : S.Nonempty) (hsub : Q.support ⊆ ↑S) :
    pmfShannonEntropy Q + klDiv Q.toMeasure (PMF.uniformOfFinset S hS).toMeasure =
      ENNReal.ofReal (Real.log S.card) := by
  rw [← pmfCrossEntropy_eq_pmfShannonEntropy_add_klDiv, pmfCrossEntropy_uniformOfFinset hS hsub]
/-- Explicit formula $D_{\mathsf{KL}}(Q \| U_S) = \log |S| - H(Q)$ for any PMF supported in a
nonempty finite set $S$. -/
theorem klDiv_toMeasure_uniformOfFinset [MeasurableSpace X] [MeasurableSingletonClass X]
    {S : Finset X} (hS : S.Nonempty) (hsub : Q.support ⊆ ↑S) :
    klDiv Q.toMeasure (PMF.uniformOfFinset S hS).toMeasure =
      ENNReal.ofReal (Real.log S.card - (pmfShannonEntropy Q).toReal) := by
  have hsum := pmfShannonEntropy_add_klDiv_uniformOfFinset hS hsub
  have hH_le : pmfShannonEntropy Q ≤ ENNReal.ofReal (Real.log S.card) := hsum ▸ le_self_add
  have hH_fin : pmfShannonEntropy Q ≠ ∞ := (hH_le.trans_lt ENNReal.ofReal_lt_top).ne
  have hlog_nn : 0 ≤ Real.log S.card := Real.log_nonneg (Nat.one_le_cast.mpr hS.card_pos)
  have hH_real_le : (pmfShannonEntropy Q).toReal ≤ Real.log S.card :=
    ((ENNReal.toReal_le_toReal hH_fin ENNReal.ofReal_ne_top).mpr hH_le).trans_eq
      (ENNReal.toReal_ofReal hlog_nn)
  have hrhs : pmfShannonEntropy Q +
      ENNReal.ofReal (Real.log S.card - (pmfShannonEntropy Q).toReal) =
      ENNReal.ofReal (Real.log S.card) := by
    calc pmfShannonEntropy Q + ENNReal.ofReal (Real.log S.card - (pmfShannonEntropy Q).toReal)
        = ENNReal.ofReal (pmfShannonEntropy Q).toReal +
          ENNReal.ofReal (Real.log S.card - (pmfShannonEntropy Q).toReal) := by
            rw [ENNReal.ofReal_toReal hH_fin]
      _ = ENNReal.ofReal (Real.log S.card) := by
            rw [← ENNReal.ofReal_add ENNReal.toReal_nonneg (sub_nonneg.mpr hH_real_le),
              add_sub_cancel]
  exact (ENNReal.add_right_inj hH_fin).mp (hsum.trans hrhs.symm)
/-- On a finite nonempty measurable singleton space `X`,
$D_{\mathsf{KL}}(P_X \| U_X) = \log |X| - H(P_X)$. -/
theorem klDiv_toMeasure_uniformFintype [Fintype X] [Nonempty X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (P : PMF X) :
    klDiv P.toMeasure (PMF.uniformFintype X).toMeasure =
      ENNReal.ofReal (Real.log (Fintype.card X) - pmfShannonEntropyReal P) := by
  have hunif : PMF.uniformFintype X =
      PMF.uniformOfFinset (Finset.univ : Finset X) Finset.univ_nonempty := by
    rw [PMF.uniformFintype_def, PaperLib.PMF.uniformOfFinset_def]
    ext x; simp
  rw [hunif, klDiv_toMeasure_uniformOfFinset Finset.univ_nonempty (by simp), Finset.card_univ,
    toReal_pmfShannonEntropy]
/-- Combinatorial discrete KL divergence from `P : PMF X` to the uniform mass vector on a finite
alphabet `X` equals $\log |X| - H(P_X)$. -/
theorem discreteKLDiv_uniform_eq [Fintype X] (P : PMF X) :
    discreteKLDiv (fun x : X ↦ (P x).toReal) (fun _ : X ↦ (Fintype.card X : ℝ)⁻¹) =
      Real.log (Fintype.card X) - pmfShannonEntropyReal P := by
  have _ : Nonempty X := P.support_nonempty.nonempty
  have hcard_pos : 0 < (Fintype.card X : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [discreteKLDiv_def, pmfShannonEntropyReal_def]
  have hterm : ∀ x : X, (if (P x).toReal = 0 then 0 else
      (P x).toReal * Real.log ((P x).toReal / (Fintype.card X : ℝ)⁻¹)) =
      (P x).toReal * Real.log (Fintype.card X) - Real.negMulLog (P x).toReal := fun x ↦ by
    by_cases hp0 : (P x).toReal = 0
    · simp [hp0]
    · rw [ite_false_of _ _ hp0, div_inv_eq_mul, Real.log_mul hp0 hcard_pos.ne', Real.negMulLog]
      ring
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul, P.sum_toReal_eq_one, one_mul]
/-- On an arbitrary measurable singleton space `X`, when $\gamma > 0$, $P_X$ has finite support
$\mathcal{S}$, and $p_{\min} > p_{\gamma,a}$, KL divergence to the uniform distribution $P_U$ on
$\mathcal{S}$ decreases: $D_{\mathsf{KL}}(P_\gamma^\star \| P_U) \le D_{\mathsf{KL}}(P_X \| P_U)$.
-/
theorem klDiv_focalOptim_uniformOfFinset_support_le [MeasurableSpace X]
    [MeasurableSingletonClass X] (hγ : 0 < γ) (hS : P.support.Finite)
    (hmin : focalLowerRoot γ P < supportMinProb P hS) :
    klDiv (focalOptim γ P).toMeasure
        (PMF.uniformOfFinset hS.toFinset (hS.toFinset_nonempty.mpr P.support_nonempty)).toMeasure ≤
      klDiv P.toMeasure
        (PMF.uniformOfFinset hS.toFinset (hS.toFinset_nonempty.mpr P.support_nonempty)).toMeasure :=
  by
  set hne := hS.toFinset_nonempty.mpr P.support_nonempty
  have hsubP : P.support ⊆ ↑hS.toFinset := fun x hx ↦ Finset.mem_coe.mpr (hS.mem_toFinset.mpr hx)
  have hsubQ : (focalOptim γ P).support ⊆ ↑hS.toFinset :=
    (focalOptim_support hγ.le P).subset.trans hsubP
  have hHP_le := pmfShannonEntropy_le_focalOptim_of_finite hγ hS hmin
  have hHQ_fin : pmfShannonEntropy (focalOptim γ P) ≠ ∞ :=
    ((pmfShannonEntropy_add_klDiv_uniformOfFinset hne hsubQ ▸ le_self_add :
      pmfShannonEntropy (focalOptim γ P) ≤
        ENNReal.ofReal (Real.log hS.toFinset.card)).trans_lt ENNReal.ofReal_lt_top).ne
  have hHP_fin : pmfShannonEntropy P ≠ ∞ := (hHP_le.trans_lt hHQ_fin.lt_top).ne
  rw [klDiv_toMeasure_uniformOfFinset hne hsubQ, klDiv_toMeasure_uniformOfFinset hne hsubP]
  exact ENNReal.ofReal_le_ofReal
    (sub_le_sub_left ((ENNReal.toReal_le_toReal hHP_fin hHQ_fin).mpr hHP_le) _)
/-- On a finite nonempty measurable singleton space `X`, when $\gamma > 0$ and
$p_{\min} > p_{\gamma,a}$, KL divergence to `PMF.uniformFintype X` decreases:
$D_{\mathsf{KL}}(P_\gamma^\star \| P_U) \le D_{\mathsf{KL}}(P_X \| P_U)$. -/
theorem klDiv_focalOptim_uniformFintype_le [Fintype X] [Nonempty X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (hγ : 0 < γ)
    (hmin : focalLowerRoot γ P < supportMinProb P P.support.toFinite) :
    klDiv (focalOptim γ P).toMeasure (PMF.uniformFintype X).toMeasure ≤
      klDiv P.toMeasure (PMF.uniformFintype X).toMeasure := by
  rw [klDiv_toMeasure_uniformFintype, klDiv_toMeasure_uniformFintype]
  exact ENNReal.ofReal_le_ofReal (sub_le_sub_left (pmfShannonEntropyReal_le_focalOptim hγ hmin) _)
/-- On a finite alphabet `X`, when $\gamma > 0$ and $p_{\min} > p_{\gamma,a}$, combinatorial
discrete KL divergence to the uniform distribution decreases:
$D_{\mathsf{KL}}(P_\gamma^\star \| P_U) \le D_{\mathsf{KL}}(P_X \| P_U)$. -/
theorem discreteKLDiv_focalOptim_uniform_le [Fintype X] (hγ : 0 < γ)
    (hmin : focalLowerRoot γ P < supportMinProb P P.support.toFinite) :
    discreteKLDiv (fun x : X ↦ (focalOptim γ P x).toReal) (fun _ : X ↦ (Fintype.card X : ℝ)⁻¹) ≤
      discreteKLDiv (fun x : X ↦ (P x).toReal) (fun _ : X ↦ (Fintype.card X : ℝ)⁻¹) := by
  rw [discreteKLDiv_uniform_eq, discreteKLDiv_uniform_eq]
  exact sub_le_sub_left (pmfShannonEntropyReal_le_focalOptim hγ hmin) _
/-- Non-vacuity witness on a genuine non-uniform three-class distribution (`PMF (Fin 3)` with
masses $(0.43, 0.32, 0.25)$): for every $\gamma > 0$, $p_{\min} > p_{\gamma,a}$ holds together
with $P_\gamma^\star \ne P_X$, majorization $P_X \succ P_\gamma^\star$, Shannon and Rényi entropy
increase, and KL non-uniformity decrease. -/
theorem exists_fin_three_majorization_witness :
    ∃ P : PMF (Fin 3), P.support = Set.univ ∧
      ∀ γ : ℝ, 0 < γ →
        focalLowerRoot γ P < supportMinProb P P.support.toFinite ∧
        focalOptim γ P ≠ P ∧
        TauCeti.MajorizedBy (pmfProbVec (focalOptim γ P)) (pmfProbVec P) ∧
        pmfShannonEntropyReal P ≤ pmfShannonEntropyReal (focalOptim γ P) ∧
        (∀ α : ℝ≥0∞, pmfRenyiEntropy α P ≤ pmfRenyiEntropy α (focalOptim γ P)) ∧
        discreteKLDiv (fun x : Fin 3 ↦ (focalOptim γ P x).toReal)
            (fun _ : Fin 3 ↦ (Fintype.card (Fin 3) : ℝ)⁻¹) ≤
          discreteKLDiv (fun x : Fin 3 ↦ (P x).toReal)
            (fun _ : Fin 3 ↦ (Fintype.card (Fin 3) : ℝ)⁻¹) := by
  let w : Fin 3 → ℝ≥0∞ := ![ENNReal.ofReal (43 / 100), ENNReal.ofReal (32 / 100),
    ENNReal.ofReal (25 / 100)]
  have hw_sum : ∑ i : Fin 3, w i = 1 := by
    rw [Fin.sum_univ_three]
    dsimp only [w, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  let P : PMF (Fin 3) := PMF.ofFintype w hw_sum
  have hsupp : P.support = Set.univ := by ext i; fin_cases i <;> simp [P, w]
  have hN : P.support.Nontrivial := ⟨0, by simp [hsupp], 1, by simp [hsupp], by decide⟩
  have hmin_ge : (1 / 4 : ℝ) ≤ supportMinProb P P.support.toFinite := by
    rw [supportMinProb_def]; refine Finset.le_inf' _ _ fun i _ ↦ ?_
    fin_cases i <;> simp [P, w] <;> norm_num
  refine ⟨P, hsupp, fun γ hγ ↦ ?_⟩
  have hmin : focalLowerRoot γ P < supportMinProb P P.support.toFinite :=
    ((focalLowerRoot_le_phiFocalPeak hγ hN).trans (phiFocalPeak_le_wConst hγ)).trans_lt
      ((wConst_mem_Ioo_fifth_fourth).2.trans_le hmin_ge)
  have hne : focalOptim γ P ≠ P := fun heq ↦ by
    have hcard : P.support.encard ≤ 3 := by simp [hsupp]
    rcases (focalOptim_eq_self_iff_uniform_of_encard_le_three hγ.le hcard).mp heq with h0 | hunif
    · exact hγ.ne' h0
    · have h01 := congrArg ENNReal.toReal (hunif 0 (by simp [hsupp]) 1 (by simp [hsupp]))
      simp [P, w] at h01; norm_num at h01
  exact ⟨hmin, hne, focalOptim_majorizedBy_fintype hγ hmin,
    pmfShannonEntropyReal_le_focalOptim hγ hmin,
    fun α ↦ pmfRenyiEntropy_le_focalOptim α hγ hmin,
    discreteKLDiv_focalOptim_uniform_le hγ hmin⟩
end NonUniformity

end Papers.arxiv_2603_02533

end
end
