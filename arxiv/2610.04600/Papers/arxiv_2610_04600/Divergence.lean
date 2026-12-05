module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Keqin Chen, Jie Bian, Yulian Wu, Vincent Y.
   F. Tan, "Asymptotically Optimal Best Arm Identification with Fixed-Budget under Differential
   Privacy", arXiv:2610.04600 (v1), https://arxiv.org/abs/2610.04600v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2610_04600.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.InformationTheory.KullbackLeibler.Finite

/-!
# Privacy-Aware Divergence, Lipschitz Continuity, Sampling Log-Concavity, and Complexity Examples

This module establishes, under standard Lean axioms, the analytical theory of the privacy-aware
Bernoulli divergence and multi-arm transportation divergence in `arXiv:2610.04600v1`: arm-by-arm
separation, closed-form threshold formulas, non-private $\varepsilon \to \infty$ recovery,
convexity, second-argument and allocation-simplex Lipschitz continuity, error-exponent properties,
Gibbs sampling factorization and log-concavity, and the two numerical comparison examples against
gap-based hardness $H(\theta^*)$.

## Main declarations

- `Papers.arxiv_2610_04600.finTvDist_bernoulliArmProb`,
  `Papers.arxiv_2610_04600.klDiv_bernoulliMeasure_eq_ofReal_binaryKLDiv`,
  `Papers.arxiv_2610_04600.privDiv_eq_sum_bernoulliDiv`,
  `Papers.arxiv_2610_04600.empExponent_eq_sInf_privDiv`,
  `Papers.arxiv_2610_04600.optExponent_eq_sSup_empExponent`.
- `Papers.arxiv_2610_04600.gPlus_eq_one_sub_gMinus_one_sub`,
  `Papers.arxiv_2610_04600.bernoulliDiv_eq_piecewise`,
  `Papers.arxiv_2610_04600.tendsto_bernoulliDiv_atTop`,
  `Papers.arxiv_2610_04600.tendsto_privDiv_atTop`,
  `Papers.arxiv_2610_04600.continuous_bernoulliDiv_fst`,
  `Papers.arxiv_2610_04600.convexOn_bernoulliDiv_fst`.
- `Papers.arxiv_2610_04600.abs_bernoulliDiv_sub_le_of_mem_Icc`,
  `Papers.arxiv_2610_04600.abs_bernoulliDiv_sub_le_max_abs_log`,
  `Papers.arxiv_2610_04600.abs_bernoulliDiv_sub_le_lipschitzConst`,
  `Papers.arxiv_2610_04600.lipschitzOnWith_bernoulliDiv_snd`,
  `Papers.arxiv_2610_04600.abs_privDiv_sub_le`,
  `Papers.arxiv_2610_04600.abs_empExponent_sub_le`,
  `Papers.arxiv_2610_04600.empExponent_average_ge`,
  `Papers.arxiv_2610_04600.optExponent_pos`.
- `Papers.arxiv_2610_04600.gibbsArmWeight`,
  `Papers.arxiv_2610_04600.gibbsArmWeight_eq_piecewise`,
  `Papers.arxiv_2610_04600.concaveOn_log_gibbsArmWeight`,
  `Papers.arxiv_2610_04600.gibbsArmPartition_pos`,
  `Papers.arxiv_2610_04600.prod_gibbsArmWeight`.
- `Papers.arxiv_2610_04600.chenHardness`, `Papers.arxiv_2610_04600.optExponent_two_of_gt`,
  `Papers.arxiv_2610_04600.comparison_example1`,
  `Papers.arxiv_2610_04600.comparison_example2`.

## Source correspondence

From `arXiv:2610.04600v1`:
- `Appendix/proof_of_lipschitz.tex`, lines 5–73, and
  `Sections/lower_bound.tex`, line 60: arm-by-arm separation,
  closed-form expression of $d_\varepsilon^{\mathrm{Ber}}$, and $\varepsilon \to \infty$ KL limit.
- `Appendix/proof_of_lipschitz.tex`, lines 75–124: Lipschitz bounds in the second argument and
  allocation design.
- `Appendix/discussion_sampling.tex`, lines 66–162: Gibbs sampling weight factorization, piecewise
  density, partition-function decomposition, and log-concavity.
- `Sections/upper_bound.tex`, lines 20–28, and `Appendix/comparison.tex`,
  lines 1–50: gap-based complexity $H(\theta^*)$, two-arm tie reduction, and Examples 1–2.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_04600

open Filter Function InformationTheory MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Topology

/-! ### 1. Arm-by-Arm Separation, Thresholds, Closed Form, Limits, and Convexity -/

/-- Discrete total variation between Bernoulli arm laws $\mathrm{Ber}(p)$ and $\mathrm{Ber}(q)$
equals $|p - q|$. -/
@[simp, grind =]
theorem finTvDist_bernoulliArmProb (p q : ℝ) :
    finTvDist (bernoulliArmProb p) (bernoulliArmProb q) = |p - q| := by
  rw [finTvDist_apply, Fintype.sum_bool, bernoulliArmProb_true, bernoulliArmProb_true,
    bernoulliArmProb_false, bernoulliArmProb_false,
    show 1 - p - (1 - q) = -(p - q) by ring, abs_neg]
  ring

/-- Extended KL divergence between `bernoulliMeasure` laws of means $p \in [0, 1]$ and
$q \in (0, 1)$ equals `ENNReal.ofReal (binaryKLDiv p q)`. -/
theorem klDiv_bernoulliMeasure_eq_ofReal_binaryKLDiv {p q : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    klDiv (bernoulliMeasure true false ⟨p, hp⟩)
      (bernoulliMeasure true false ⟨q, Set.Ioo_subset_Icc_self hq⟩) =
        ENNReal.ofReal (binaryKLDiv p q) := by
  let hq' : q ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hq
  rw [← toMeasure_bernoulliArmProb_eq_bernoulliMeasure hp,
    ← toMeasure_bernoulliArmProb_eq_bernoulliMeasure hq', TauCeti.klDiv_eq_ofReal_sum_log_singleton]
  · simp only [(isProbDist_bernoulliArmProb hp).measureReal_toMeasure_toPMF_singleton,
      (isProbDist_bernoulliArmProb hq').measureReal_toMeasure_toPMF_singleton, Fintype.sum_bool,
      bernoulliArmProb_true, bernoulliArmProb_false, probReal_univ, binaryKLDiv_def]
    ring_nf
  · intro b
    rw [(isProbDist_bernoulliArmProb hq').toMeasure_toPMF_singleton]
    cases b <;> simp [hq.1, hq.2]

/-- Real-valued KL divergence between `bernoulliMeasure` laws of means $p \in [0, 1]$ and
$q \in (0, 1)$ equals `binaryKLDiv p q`. -/
theorem toReal_klDiv_bernoulliMeasure {p q : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    (klDiv (bernoulliMeasure true false ⟨p, hp⟩)
      (bernoulliMeasure true false ⟨q, Set.Ioo_subset_Icc_self hq⟩)).toReal = binaryKLDiv p q := by
  rw [klDiv_bernoulliMeasure_eq_ofReal_binaryKLDiv hp hq,
    ENNReal.toReal_ofReal (binaryKLDiv_nonneg hp hq)]

private lemma bddBelow_bernoulliDiv_set' {ε q : ℝ} (hε : 0 ≤ ε) (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    (p : ℝ) : BddBelow ((fun u : ℝ ↦ ε * |p - u| + binaryKLDiv u q) '' Set.Ioo 0 1) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  exact add_nonneg (mul_nonneg hε (abs_nonneg _))
    (binaryKLDiv_nonneg (Set.Ioo_subset_Icc_self hu) hq)

/-- Evaluating at $u = p \in (0, 1)$ bounds `bernoulliDiv ε p q` by `binaryKLDiv p q`. -/
theorem bernoulliDiv_le_binaryKLDiv {ε p q : ℝ} (hε : 0 ≤ ε) (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) : bernoulliDiv ε p q ≤ binaryKLDiv p q := by
  have h : bernoulliDiv ε p q ≤ ε * |p - p| + binaryKLDiv p q :=
    csInf_le (bddBelow_bernoulliDiv_set' hε hq p) ⟨p, hp, rfl⟩
  simpa using h

/-- Arm-by-arm separation of $d_\varepsilon(\theta_1, \theta_2, w)$ over $\Theta = (0, 1)^K$ for
$\varepsilon \ge 0$, $\theta_2 \in \Theta$, and nonnegative weights $w \ge 0$. -/
theorem privDiv_eq_sum_bernoulliDiv {K : ℕ} {ε : ℝ} (hε : 0 ≤ ε) (θ₁ : Fin K → ℝ)
    {θ₂ : Fin K → ℝ} (hθ₂ : θ₂ ∈ paramSpace K) {w : Fin K → ℝ} (hw : ∀ a, 0 ≤ w a) :
    privDiv ε θ₁ θ₂ w = ∑ a : Fin K, w a * bernoulliDiv ε (θ₁ a) (θ₂ a) := by
  have hparam_ne : (paramSpace K).Nonempty :=
    ⟨fun _ ↦ 1 / 2, mem_paramSpace_iff.mpr fun _ ↦ by norm_num⟩
  have hterm_le : ∀ θ' ∈ paramSpace K,
      ∑ a : Fin K, w a * bernoulliDiv ε (θ₁ a) (θ₂ a) ≤
        ∑ a : Fin K, w a * (ε * |θ₁ a - θ' a| + binaryKLDiv (θ' a) (θ₂ a)) := fun θ' hθ' ↦
    Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left
      (csInf_le (bddBelow_bernoulliDiv_set' hε (mem_paramSpace_iff.mp hθ₂ a) (θ₁ a))
        ⟨θ' a, mem_paramSpace_iff.mp hθ' a, rfl⟩) (hw a)
  refine le_antisymm (le_of_forall_pos_lt_add fun δ hδ ↦ ?_)
    (le_csInf (hparam_ne.image _) (by rintro _ ⟨θ', hθ', rfl⟩; exact hterm_le θ' hθ'))
  have hex : ∀ a : Fin K, ∃ u ∈ Set.Ioo (0 : ℝ) 1,
      ε * |θ₁ a - u| + binaryKLDiv u (θ₂ a) <
        bernoulliDiv ε (θ₁ a) (θ₂ a) + δ / (((K : ℝ) + 1) * (w a + 1)) := fun a ↦ by
    have hη : 0 < δ / (((K : ℝ) + 1) * (w a + 1)) :=
      div_pos hδ (mul_pos (by positivity) (by linarith [hw a]))
    have hne_Ioo : (Set.Ioo (0 : ℝ) 1).Nonempty := ⟨1 / 2, by norm_num⟩
    have hlt_inf : sInf ((fun u : ℝ ↦ ε * |θ₁ a - u| + binaryKLDiv u (θ₂ a)) '' Set.Ioo 0 1) <
        bernoulliDiv ε (θ₁ a) (θ₂ a) + δ / (((K : ℝ) + 1) * (w a + 1)) := by
      rw [← bernoulliDiv_def]; linarith
    obtain ⟨_, ⟨u, hu, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt
      (hne_Ioo.image (fun u : ℝ ↦ ε * |θ₁ a - u| + binaryKLDiv u (θ₂ a))) hlt_inf
    exact ⟨u, hu, hlt⟩
  choose θ' hθ'_mem hθ'_lt using hex
  have hbdd : BddBelow ((fun θ' : Fin K → ℝ ↦
      ∑ a : Fin K, w a * (ε * |θ₁ a - θ' a| + binaryKLDiv (θ' a) (θ₂ a))) '' paramSpace K) :=
    ⟨∑ a, w a * bernoulliDiv ε (θ₁ a) (θ₂ a), by rintro _ ⟨u, hu, rfl⟩; exact hterm_le u hu⟩
  refine (csInf_le hbdd ⟨θ', mem_paramSpace_iff.mpr hθ'_mem, rfl⟩).trans_lt ?_
  have hK1 : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  calc ∑ a : Fin K, w a * (ε * |θ₁ a - θ' a| + binaryKLDiv (θ' a) (θ₂ a))
      ≤ ∑ a : Fin K, (w a * bernoulliDiv ε (θ₁ a) (θ₂ a) + δ / ((K : ℝ) + 1)) := by
        refine Finset.sum_le_sum fun a _ ↦ ?_
        have hwa : 0 < w a + 1 := by linarith [hw a]
        have h1 : w a * (δ / (((K : ℝ) + 1) * (w a + 1))) ≤ δ / ((K : ℝ) + 1) := by
          rw [show w a * (δ / (((K : ℝ) + 1) * (w a + 1))) =
            (δ / ((K : ℝ) + 1)) * (w a / (w a + 1)) by field_simp [hwa.ne', hK1.ne']]
          exact mul_le_of_le_one_right (div_nonneg hδ.le hK1.le)
            ((div_le_one hwa).mpr (by linarith))
        nlinarith [hw a, hθ'_lt a]
    _ = (∑ a : Fin K, w a * bernoulliDiv ε (θ₁ a) (θ₂ a)) + (K : ℝ) * (δ / ((K : ℝ) + 1)) := by
        simp [Finset.sum_add_distrib]
    _ < (∑ a : Fin K, w a * bernoulliDiv ε (θ₁ a) (θ₂ a)) + δ := by
        have : (K : ℝ) * (δ / ((K : ℝ) + 1)) < δ := by
          rw [← mul_div_assoc, div_lt_iff₀ hK1]; linarith
        linarith

/-- Identification of `empExponent` with the infimum of `privDiv` over `altSet θ`. -/
theorem empExponent_eq_sInf_privDiv {K : ℕ} [NeZero K] {ε : ℝ} (hε : 0 ≤ ε)
    {θ : Fin K → ℝ} (hθ : θ ∈ paramSpace K) {w : Fin K → ℝ} (hw : ∀ a, 0 ≤ w a) :
    empExponent ε θ w = sInf ((fun θ' ↦ privDiv ε θ' θ w) '' altSet θ) := by
  rw [empExponent_def]; congr 1
  exact Set.image_congr fun θ' _ ↦ (privDiv_eq_sum_bernoulliDiv hε θ' hθ hw).symm

/-- Identification of `optExponent` with the supremum of `empExponent` over $\Delta_{[K]}$. -/
theorem optExponent_eq_sSup_empExponent {K : ℕ} [NeZero K] {ε : ℝ} (hε : 0 ≤ ε)
    {θ : Fin K → ℝ} (hθ : θ ∈ paramSpace K) :
    optExponent ε θ = sSup (empExponent ε θ '' {w | IsProbDist w}) := by
  rw [optExponent_def]; congr 1
  exact Set.image_congr fun w hw ↦ (empExponent_eq_sInf_privDiv hε hθ hw.nonneg).symm

/-- Reflection symmetry $g_\varepsilon^+(q) = 1 - g_\varepsilon^-(1 - q)$ for $q \in (0, 1)$. -/
theorem gPlus_eq_one_sub_gMinus_one_sub (ε : ℝ) {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    gPlus ε q = 1 - gMinus ε (1 - q) := by
  have hden : Real.exp ε * (1 - q) + q ≠ 0 :=
    (add_pos (mul_pos (Real.exp_pos ε) (sub_pos.mpr hq.2)) hq.1).ne'
  rw [gPlus_def, gMinus_def, show 1 + (1 - q) * (Real.exp ε - 1) = Real.exp ε * (1 - q) + q by ring,
    one_sub_div hden]
  ring

@[simp] theorem gPlus_zero (q : ℝ) : gPlus 0 q = q := by rw [gPlus_def, Real.exp_zero]; ring_nf
@[simp] theorem gMinus_zero (q : ℝ) : gMinus 0 q = q := by rw [gMinus_def, Real.exp_zero]; ring_nf

/-- Strict positivity $0 < g_\varepsilon^+(q)$ for $q \in (0, 1)$. -/
theorem gPlus_pos (ε : ℝ) {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) : 0 < gPlus ε q :=
  div_pos hq.1 (add_pos (mul_pos (Real.exp_pos ε) (sub_pos.mpr hq.2)) hq.1)

/-- Upper bound $g_\varepsilon^+(q) \le q$ for $\varepsilon \ge 0$ and $q \in (0, 1)$. -/
theorem gPlus_le_self {ε q : ℝ} (hε : 0 ≤ ε) (hq : q ∈ Set.Ioo (0 : ℝ) 1) : gPlus ε q ≤ q := by
  rw [gPlus_def, div_le_iff₀ (add_pos (mul_pos (Real.exp_pos ε) (sub_pos.mpr hq.2)) hq.1)]
  nlinarith [Real.one_le_exp hε, mul_nonneg hq.1.le (sub_pos.mpr hq.2).le]

private lemma gMinus_den_pos (ε : ℝ) {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    0 < 1 + q * (Real.exp ε - 1) := by
  rw [show 1 + q * (Real.exp ε - 1) = (1 - q) + q * Real.exp ε by ring]
  exact add_pos (sub_pos.mpr hq.2) (mul_pos hq.1 (Real.exp_pos ε))

/-- Lower bound $q \le g_\varepsilon^-(q)$ for $\varepsilon \ge 0$ and $q \in (0, 1)$. -/
theorem self_le_gMinus {ε q : ℝ} (hε : 0 ≤ ε) (hq : q ∈ Set.Ioo (0 : ℝ) 1) : q ≤ gMinus ε q := by
  rw [gMinus_def, le_div_iff₀ (gMinus_den_pos ε hq)]
  nlinarith [Real.one_le_exp hε, mul_nonneg hq.1.le (sub_pos.mpr hq.2).le]

/-- Upper bound $g_\varepsilon^-(q) < 1$ for $q \in (0, 1)$. -/
theorem gMinus_lt_one (ε : ℝ) {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) : gMinus ε q < 1 := by
  rw [gMinus_def, div_lt_one (gMinus_den_pos ε hq)]; linarith [hq.2]

lemma gPlus_mem_Ioo {ε q : ℝ} (hε : 0 ≤ ε) (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    gPlus ε q ∈ Set.Ioo (0 : ℝ) 1 := ⟨gPlus_pos ε hq, (gPlus_le_self hε hq).trans_lt hq.2⟩

lemma gMinus_mem_Ioo {ε q : ℝ} (hε : 0 ≤ ε) (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    gMinus ε q ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨hq.1.trans_le (self_le_gMinus hε hq), gMinus_lt_one ε hq⟩

private lemma binaryKLDiv_three_point {u p q : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1)
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    binaryKLDiv u q = binaryKLDiv p q + binaryKLDiv u p +
      (u - p) * (Real.log (p / q) - Real.log ((1 - p) / (1 - q))) := by
  simp only [binaryKLDiv_def, Real.log_div hu.1.ne' hq.1.ne',
    Real.log_div (sub_pos.mpr hu.2).ne' (sub_pos.mpr hq.2).ne', Real.log_div hp.1.ne' hq.1.ne',
    Real.log_div (sub_pos.mpr hp.2).ne' (sub_pos.mpr hq.2).ne', Real.log_div hu.1.ne' hp.1.ne',
    Real.log_div (sub_pos.mpr hu.2).ne' (sub_pos.mpr hp.2).ne']
  ring

private lemma gPlus_identities (ε : ℝ) {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    (Real.log (gPlus ε q / q) - Real.log ((1 - gPlus ε q) / (1 - q)) = -ε) ∧
    (binaryKLDiv (gPlus ε q) q =
      -Real.log (1 - q * (1 - Real.exp (-ε))) - ε * gPlus ε q) := by
  have hden : 0 < Real.exp ε * (1 - q) + q :=
    add_pos (mul_pos (Real.exp_pos ε) (sub_pos.mpr hq.2)) hq.1
  have h1 : gPlus ε q / q = 1 / (Real.exp ε * (1 - q) + q) := by
    rw [gPlus_def, div_div, mul_comm, ← div_div, div_self hq.1.ne']
  have h2 : (1 - gPlus ε q) / (1 - q) = Real.exp ε / (Real.exp ε * (1 - q) + q) := by
    rw [gPlus_def, one_sub_div hden.ne',
      show Real.exp ε * (1 - q) + q - q = Real.exp ε * (1 - q) by ring, div_div,
      mul_comm (Real.exp ε * (1 - q) + q), ← div_div, mul_div_assoc,
      div_self (sub_pos.mpr hq.2).ne', mul_one]
  have hZ : 1 - q * (1 - Real.exp (-ε)) = (Real.exp ε * (1 - q) + q) * Real.exp (-ε) := by
    rw [Real.exp_neg]; field_simp [(Real.exp_pos ε).ne']; ring
  refine ⟨?_, ?_⟩
  · rw [h1, h2, Real.log_div one_ne_zero hden.ne', Real.log_div (Real.exp_pos ε).ne' hden.ne',
      Real.log_one, Real.log_exp]; ring
  · rw [binaryKLDiv_def, h1, h2, hZ, Real.log_mul hden.ne' (Real.exp_pos (-ε)).ne',
      Real.log_div one_ne_zero hden.ne', Real.log_div (Real.exp_pos ε).ne' hden.ne',
      Real.log_one, Real.log_exp, Real.log_exp]; ring

private lemma gMinus_identities (ε : ℝ) {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    (Real.log (gMinus ε q / q) - Real.log ((1 - gMinus ε q) / (1 - q)) = ε) ∧
    (binaryKLDiv (gMinus ε q) q =
      -Real.log (1 + q * (Real.exp ε - 1)) + ε * gMinus ε q) := by
  have hden := gMinus_den_pos ε hq
  have h1 : gMinus ε q / q = Real.exp ε / (1 + q * (Real.exp ε - 1)) := by
    rw [gMinus_def, div_div, mul_comm _ q, ← div_div, mul_comm q, mul_div_assoc,
      div_self hq.1.ne', mul_one]
  have h2 : (1 - gMinus ε q) / (1 - q) = 1 / (1 + q * (Real.exp ε - 1)) := by
    rw [gMinus_def, one_sub_div hden.ne',
      show 1 + q * (Real.exp ε - 1) - q * Real.exp ε = 1 - q by ring,
      div_div, mul_comm, ← div_div, div_self (sub_pos.mpr hq.2).ne']
  refine ⟨?_, ?_⟩
  · rw [h1, h2, Real.log_div (Real.exp_pos ε).ne' hden.ne', Real.log_div one_ne_zero hden.ne',
      Real.log_exp, Real.log_one]; ring
  · rw [binaryKLDiv_def, h1, h2, Real.log_div (Real.exp_pos ε).ne' hden.ne',
      Real.log_div one_ne_zero hden.ne', Real.log_exp, Real.log_one]; ring

/-- Left linear branch of `bernoulliDiv` for $\varepsilon \ge 0$, $q \in (0, 1)$, and
$p \le g_\varepsilon^+(q)$. -/
theorem bernoulliDiv_of_le_gPlus {ε p q : ℝ} (hε : 0 ≤ ε) (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    (hp : p ≤ gPlus ε q) :
    bernoulliDiv ε p q = -Real.log (1 - q * (1 - Real.exp (-ε))) - ε * p := by
  have hg := gPlus_mem_Ioo hε hq
  obtain ⟨hodds, hkl_g⟩ := gPlus_identities ε hq
  refine le_antisymm ?_ ?_
  · refine (csInf_le (bddBelow_bernoulliDiv_set' hε hq p) ⟨gPlus ε q, hg, rfl⟩).trans_eq ?_
    dsimp only; rw [abs_of_nonpos (sub_nonpos.mpr hp), hkl_g]; ring
  · refine le_csInf (Set.Nonempty.image _ ⟨gPlus ε q, hg⟩) ?_
    rintro _ ⟨u, hu, rfl⟩; dsimp only
    rw [binaryKLDiv_three_point hu hg hq, hodds, hkl_g]
    have habs : u - p ≤ |p - u| := by rw [abs_sub_comm]; exact le_abs_self (u - p)
    nlinarith [mul_le_mul_of_nonneg_left habs hε,
      binaryKLDiv_nonneg (Set.Ioo_subset_Icc_self hu) hg]

/-- Middle KL branch of `bernoulliDiv` for $\varepsilon \ge 0$, $q \in (0, 1)$, and
$p \in [g_\varepsilon^+(q), g_\varepsilon^-(q)]$. -/
theorem bernoulliDiv_of_mem_Icc {ε p q : ℝ} (hε : 0 ≤ ε) (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    (hp : p ∈ Set.Icc (gPlus ε q) (gMinus ε q)) :
    bernoulliDiv ε p q = binaryKLDiv p q := by
  have hp_mem : p ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨(gPlus_pos ε hq).trans_le hp.1, hp.2.trans_lt (gMinus_lt_one ε hq)⟩
  refine le_antisymm (bernoulliDiv_le_binaryKLDiv hε hp_mem hq) ?_
  have hden_p : 0 < Real.exp ε * (1 - q) + q :=
    add_pos (mul_pos (Real.exp_pos ε) (sub_pos.mpr hq.2)) hq.1
  have hqp_pos : 0 < q * (1 - p) := mul_pos hq.1 (sub_pos.mpr hp_mem.2)
  have hge : -ε ≤ Real.log ((p * (1 - q)) / (q * (1 - p))) := by
    have h1 : q ≤ p * (Real.exp ε * (1 - q) + q) := (div_le_iff₀ hden_p).mp hp.1
    have h3 : Real.exp (-ε) ≤ (p * (1 - q)) / (q * (1 - p)) := by
      rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos ε) hqp_pos]; linarith
    simpa using Real.log_le_log (Real.exp_pos (-ε)) h3
  have hle : Real.log ((p * (1 - q)) / (q * (1 - p))) ≤ ε := by
    have h1 : p * (1 + q * (Real.exp ε - 1)) ≤ q * Real.exp ε :=
      (le_div_iff₀ (gMinus_den_pos ε hq)).mp hp.2
    have h2 : p * (1 - q) ≤ Real.exp ε * (q * (1 - p)) := by linarith
    simpa using Real.log_le_log (div_pos (mul_pos hp_mem.1 (sub_pos.mpr hq.2)) hqp_pos)
      ((div_le_iff₀ hqp_pos).mpr h2)
  have hodds : Real.log (p / q) - Real.log ((1 - p) / (1 - q)) =
      Real.log ((p * (1 - q)) / (q * (1 - p))) := by
    rw [← Real.log_div (div_pos hp_mem.1 hq.1).ne'
      (div_pos (sub_pos.mpr hp_mem.2) (sub_pos.mpr hq.2)).ne']
    congr 1; field_simp [hp_mem.1.ne', hq.1.ne', (sub_pos.mpr hp_mem.2).ne',
      (sub_pos.mpr hq.2).ne']
  refine le_csInf (Set.Nonempty.image _ ⟨p, hp_mem⟩) ?_
  rintro _ ⟨u, hu, rfl⟩; dsimp only
  rw [binaryKLDiv_three_point hu hp_mem hq, hodds]
  have hkl : 0 ≤ binaryKLDiv u p := binaryKLDiv_nonneg (Set.Ioo_subset_Icc_self hu) hp_mem
  rcases le_total p u with hpu | hup
  · rw [abs_of_nonpos (sub_nonpos.mpr hpu)]
    nlinarith [mul_le_mul_of_nonneg_left hge (sub_nonneg.mpr hpu)]
  · rw [abs_of_nonneg (sub_nonneg.mpr hup)]
    nlinarith [mul_le_mul_of_nonneg_left hle (sub_nonneg.mpr hup)]

/-- Right linear branch of `bernoulliDiv` for $\varepsilon \ge 0$, $q \in (0, 1)$, and
$g_\varepsilon^-(q) \le p$. -/
theorem bernoulliDiv_of_gMinus_le {ε p q : ℝ} (hε : 0 ≤ ε) (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    (hp : gMinus ε q ≤ p) :
    bernoulliDiv ε p q = -Real.log (1 + q * (Real.exp ε - 1)) + ε * p := by
  have hg := gMinus_mem_Ioo hε hq
  obtain ⟨hodds, hkl_g⟩ := gMinus_identities ε hq
  refine le_antisymm ?_ ?_
  · refine (csInf_le (bddBelow_bernoulliDiv_set' hε hq p) ⟨gMinus ε q, hg, rfl⟩).trans_eq ?_
    dsimp only; rw [abs_of_nonneg (sub_nonneg.mpr hp), hkl_g]; ring
  · refine le_csInf (Set.Nonempty.image _ ⟨gMinus ε q, hg⟩) ?_
    rintro _ ⟨u, hu, rfl⟩; dsimp only
    rw [binaryKLDiv_three_point hu hg hq, hodds, hkl_g]
    nlinarith [mul_le_mul_of_nonneg_left (le_abs_self (p - u)) hε,
      binaryKLDiv_nonneg (Set.Ioo_subset_Icc_self hu) hg]

/-- Unified three-branch closed-form expression for `bernoulliDiv ε p q` ($\varepsilon \ge 0$,
$q \in (0, 1)$, and arbitrary $p \in \mathbb{R}$, in particular $p \in [0, 1]$). -/
theorem bernoulliDiv_eq_piecewise {ε : ℝ} (hε : 0 ≤ ε) (p : ℝ) {q : ℝ}
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    bernoulliDiv ε p q =
      if p < gPlus ε q then -Real.log (1 - q * (1 - Real.exp (-ε))) - ε * p
      else if p ≤ gMinus ε q then binaryKLDiv p q
      else -Real.log (1 + q * (Real.exp ε - 1)) + ε * p := by
  split_ifs with h1 h2
  · exact bernoulliDiv_of_le_gPlus hε hq h1.le
  · exact bernoulliDiv_of_mem_Icc hε hq ⟨not_lt.mp h1, h2⟩
  · exact bernoulliDiv_of_gMinus_le hε hq (not_le.mp h2).le

private lemma exists_mem_Ioo_bernoulliDiv_eq {ε : ℝ} (hε : 0 ≤ ε) (p : ℝ) {q : ℝ}
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ u ∈ Set.Ioo (0 : ℝ) 1, bernoulliDiv ε p q = ε * |p - u| + binaryKLDiv u q := by
  by_cases h1 : p < gPlus ε q
  · refine ⟨gPlus ε q, gPlus_mem_Ioo hε hq, ?_⟩
    rw [bernoulliDiv_of_le_gPlus hε hq h1.le, abs_of_nonpos (sub_nonpos.mpr h1.le),
      (gPlus_identities ε hq).2]; ring
  · by_cases h2 : p ≤ gMinus ε q
    · exact ⟨p, ⟨(gPlus_pos ε hq).trans_le (not_lt.mp h1), h2.trans_lt (gMinus_lt_one ε hq)⟩,
        by simp [bernoulliDiv_of_mem_Icc hε hq ⟨not_lt.mp h1, h2⟩]⟩
    · have hle : gMinus ε q ≤ p := (not_le.mp h2).le
      refine ⟨gMinus ε q, gMinus_mem_Ioo hε hq, ?_⟩
      rw [bernoulliDiv_of_gMinus_le hε hq hle, abs_of_nonneg (sub_nonneg.mpr hle),
        (gMinus_identities ε hq).2]; ring

/-- For $\varepsilon > 0$ and $q \in (0, 1)$, `bernoulliDiv ε p q = 0` iff $p = q$. -/
theorem bernoulliDiv_eq_zero_iff {ε p q : ℝ} (hε : 0 < ε) (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    bernoulliDiv ε p q = 0 ↔ p = q := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ h.symm ▸ bernoulliDiv_self hε.le hq⟩
  obtain ⟨u, hu, heq⟩ := exists_mem_Ioo_bernoulliDiv_eq hε.le p hq
  have ht1 : 0 ≤ ε * |p - u| := mul_nonneg hε.le (abs_nonneg _)
  have ht2 : 0 ≤ binaryKLDiv u q := binaryKLDiv_nonneg (Set.Ioo_subset_Icc_self hu) hq
  have huq : u = q := (binaryKLDiv_eq_zero_iff (Set.Ioo_subset_Icc_self hu) hq).mp (by linarith)
  exact (sub_eq_zero.mp (abs_eq_zero.mp (by nlinarith : |p - u| = 0))).trans huq

/-- Non-private $\varepsilon \to \infty$ limit: for $p, q \in (0, 1)$, `bernoulliDiv ε p q`
converges to `binaryKLDiv p q`. -/
theorem tendsto_bernoulliDiv_atTop {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun ε ↦ bernoulliDiv ε p q) atTop (𝓝 (binaryKLDiv p q)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Filter.Ici_mem_atTop |Real.log ((p * (1 - q)) / (q * (1 - p)))|] with ε hεL
  have hε : 0 ≤ ε := (abs_nonneg _).trans hεL
  have hlog := abs_le.mp hεL
  have hnum : 0 < p * (1 - q) := mul_pos hp.1 (sub_pos.mpr hq.2)
  have hden : 0 < q * (1 - p) := mul_pos hq.1 (sub_pos.mpr hp.2)
  have hexp_lo : Real.exp (-ε) ≤ (p * (1 - q)) / (q * (1 - p)) := by
    rw [← Real.log_le_log_iff (Real.exp_pos (-ε)) (div_pos hnum hden), Real.log_exp]; exact hlog.1
  have hexp_hi : (p * (1 - q)) / (q * (1 - p)) ≤ Real.exp ε := by
    rw [← Real.log_le_log_iff (div_pos hnum hden) (Real.exp_pos ε), Real.log_exp]; exact hlog.2
  have hgP : gPlus ε q ≤ p := by
    rw [gPlus_def, div_le_iff₀ (add_pos (mul_pos (Real.exp_pos ε) (sub_pos.mpr hq.2)) hq.1)]
    rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos ε) hden] at hexp_lo; linarith
  have hgM : p ≤ gMinus ε q := by
    rw [gMinus_def, le_div_iff₀ (gMinus_den_pos ε hq)]
    rw [div_le_iff₀ hden] at hexp_hi; linarith
  exact (bernoulliDiv_of_mem_Icc hε hq ⟨hgP, hgM⟩).symm

/-- Non-private $\varepsilon \to \infty$ limit of the multi-arm divergence `privDiv`. -/
theorem tendsto_privDiv_atTop {K : ℕ} {θ₁ θ₂ : Fin K → ℝ} (hθ₁ : θ₁ ∈ paramSpace K)
    (hθ₂ : θ₂ ∈ paramSpace K) {w : Fin K → ℝ} (hw : ∀ a, 0 ≤ w a) :
    Tendsto (fun ε ↦ privDiv ε θ₁ θ₂ w) atTop
      (𝓝 (∑ a : Fin K, w a * binaryKLDiv (θ₁ a) (θ₂ a))) := by
  have hsum : ∀ s : Finset (Fin K),
      Tendsto (fun ε ↦ ∑ a ∈ s, w a * bernoulliDiv ε (θ₁ a) (θ₂ a)) atTop
        (𝓝 (∑ a ∈ s, w a * binaryKLDiv (θ₁ a) (θ₂ a))) := fun s ↦ by
    classical
    refine Finset.induction_on s (by simp) fun a s ha ih ↦ ?_
    simp_rw [Finset.sum_insert ha]
    exact ((tendsto_bernoulliDiv_atTop (mem_paramSpace_iff.mp hθ₁ a)
      (mem_paramSpace_iff.mp hθ₂ a)).const_mul (w a)).add ih
  refine (hsum Finset.univ).congr' ?_
  filter_upwards [Filter.Ici_mem_atTop (0 : ℝ)] with ε hε
  exact (privDiv_eq_sum_bernoulliDiv hε θ₁ hθ₂ hw).symm

/-- Continuity of $p \mapsto d_\varepsilon^{\mathrm{Ber}}(p, q)$ on $\mathbb{R}$. -/
theorem continuous_bernoulliDiv_fst {ε q : ℝ} (hε : 0 ≤ ε) (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    Continuous (fun p ↦ bernoulliDiv ε p q) := by
  refine (LipschitzWith.of_dist_le_mul (K := Real.toNNReal ε) fun p₁ p₂ ↦ ?_).continuous
  simpa [Real.dist_eq, Real.coe_toNNReal ε hε] using abs_bernoulliDiv_sub_le_fst hε hq p₁ p₂

private lemma convexOn_binaryKLDiv_left {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    ConvexOn ℝ (Set.Ioo 0 1) (fun u ↦ binaryKLDiv u q) := by
  refine ⟨convex_Ioo 0 1, fun u₁ hu₁ u₂ hu₂ a b ha hb hab ↦ ?_⟩
  have hcomb : a • u₁ + b • u₂ ∈ Set.Ioo (0 : ℝ) 1 := (convex_Ioo 0 1) hu₁ hu₂ ha hb hab
  simp only [smul_eq_mul] at hcomb ⊢
  rw [binaryKLDiv_eq_add_mul_klFun _ hq, binaryKLDiv_eq_add_mul_klFun u₁ hq,
    binaryKLDiv_eq_add_mul_klFun u₂ hq]
  have h1 : klFun ((a * u₁ + b * u₂) / q) ≤ a * klFun (u₁ / q) + b * klFun (u₂ / q) := by
    simpa [smul_eq_mul, add_div, mul_div_assoc] using
      convexOn_klFun.2 (div_nonneg hu₁.1.le hq.1.le) (div_nonneg hu₂.1.le hq.1.le) ha hb hab
  have hq1 : 0 < 1 - q := sub_pos.mpr hq.2
  have h2 : klFun ((1 - (a * u₁ + b * u₂)) / (1 - q)) ≤
      a * klFun ((1 - u₁) / (1 - q)) + b * klFun ((1 - u₂) / (1 - q)) := by
    have hlin : (1 - (a * u₁ + b * u₂)) / (1 - q) =
        a • ((1 - u₁) / (1 - q)) + b • ((1 - u₂) / (1 - q)) := by
      simp only [smul_eq_mul]
      rw [show 1 - (a * u₁ + b * u₂) = a * (1 - u₁) + b * (1 - u₂) by linear_combination -hab,
        add_div, mul_div_assoc, mul_div_assoc]
    rw [hlin]
    simpa [smul_eq_mul] using convexOn_klFun.2
      (div_nonneg (sub_pos.mpr hu₁.2).le hq1.le) (div_nonneg (sub_pos.mpr hu₂.2).le hq1.le)
      ha hb hab
  nlinarith [hq.1, hq1]

/-- Convexity of $p \mapsto d_\varepsilon^{\mathrm{Ber}}(p, q)$ on $\mathbb{R}$. -/
theorem convexOn_bernoulliDiv_fst_univ {ε q : ℝ} (hε : 0 ≤ ε) (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    ConvexOn ℝ Set.univ (fun p ↦ bernoulliDiv ε p q) := by
  refine ⟨convex_univ, fun p₁ _ p₂ _ a b ha hb hab ↦ ?_⟩
  obtain ⟨u₁, hu₁, heq₁⟩ := exists_mem_Ioo_bernoulliDiv_eq hε p₁ hq
  obtain ⟨u₂, hu₂, heq₂⟩ := exists_mem_Ioo_bernoulliDiv_eq hε p₂ hq
  have hu : a * u₁ + b * u₂ ∈ Set.Ioo (0 : ℝ) 1 := by
    simpa [smul_eq_mul] using (convex_Ioo 0 1) hu₁ hu₂ ha hb hab
  simp only [smul_eq_mul]
  refine (csInf_le (bddBelow_bernoulliDiv_set' hε hq _) ⟨a * u₁ + b * u₂, hu, rfl⟩).trans ?_
  dsimp only
  have habs : |a * p₁ + b * p₂ - (a * u₁ + b * u₂)| ≤ a * |p₁ - u₁| + b * |p₂ - u₂| := by
    rw [show a * p₁ + b * p₂ - (a * u₁ + b * u₂) = a * (p₁ - u₁) + b * (p₂ - u₂) by ring]
    exact (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
  have hkl : binaryKLDiv (a * u₁ + b * u₂) q ≤ a * binaryKLDiv u₁ q + b * binaryKLDiv u₂ q := by
    simpa [smul_eq_mul] using (convexOn_binaryKLDiv_left hq).2 hu₁ hu₂ ha hb hab
  nlinarith [mul_le_mul_of_nonneg_left habs hε, heq₁, heq₂]

/-- Convexity of $p \mapsto d_\varepsilon^{\mathrm{Ber}}(p, q)$ on $[0, 1]$. -/
theorem convexOn_bernoulliDiv_fst_Icc {ε q : ℝ} (hε : 0 ≤ ε) (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    ConvexOn ℝ (Set.Icc 0 1) (fun p ↦ bernoulliDiv ε p q) :=
  (convexOn_bernoulliDiv_fst_univ hε hq).subset (Set.subset_univ _) (convex_Icc 0 1)

/-- Convexity of $p \mapsto d_\varepsilon^{\mathrm{Ber}}(p, q)$ on $(0, 1)$. -/
theorem convexOn_bernoulliDiv_fst {ε q : ℝ} (hε : 0 ≤ ε) (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    ConvexOn ℝ (Set.Ioo 0 1) (fun p ↦ bernoulliDiv ε p q) :=
  (convexOn_bernoulliDiv_fst_univ hε hq).subset (Set.subset_univ _) (convex_Ioo 0 1)

/-- Antitonicity of $p \mapsto d_\varepsilon^{\mathrm{Ber}}(p, q)$ on $(-\infty, q]$. -/
theorem bernoulliDiv_antitoneOn_Iic {ε q : ℝ} (hε : 0 ≤ ε) (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    AntitoneOn (fun p ↦ bernoulliDiv ε p q) (Set.Iic q) := by
  intro p₁ hp₁ p₂ hp₂ hp₁₂
  rcases eq_or_lt_of_le hp₁ with rfl | hp₁q
  · rw [le_antisymm hp₂ hp₁₂]
  · let t : ℝ := (q - p₂) / (q - p₁)
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hp₂) (sub_pos.mpr hp₁q).le
    have ht1 : t ≤ 1 := (div_le_one (sub_pos.mpr hp₁q)).mpr (sub_le_sub_left hp₁₂ q)
    have hcomb : p₂ = t • p₁ + (1 - t) • q := by
      simp only [smul_eq_mul, t]; field_simp [(sub_pos.mpr hp₁q).ne']; ring
    have hcvx := (convexOn_bernoulliDiv_fst_univ hε hq).2 (Set.mem_univ p₁) (Set.mem_univ q) ht0
      (sub_nonneg.mpr ht1) (add_sub_cancel t 1)
    dsimp only at hcvx ⊢
    rw [← hcomb, bernoulliDiv_self hε hq] at hcvx
    simp only [smul_eq_mul, mul_zero, add_zero] at hcvx
    exact hcvx.trans (mul_le_of_le_one_left (bernoulliDiv_nonneg hε hq p₁) ht1)

/-- Monotonicity of $p \mapsto d_\varepsilon^{\mathrm{Ber}}(p, q)$ on $[q, \infty)$. -/
theorem bernoulliDiv_monotoneOn_Ici {ε q : ℝ} (hε : 0 ≤ ε) (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    MonotoneOn (fun p ↦ bernoulliDiv ε p q) (Set.Ici q) := by
  intro p₁ hp₁ p₂ hp₂ hp₁₂
  rcases eq_or_lt_of_le hp₂ with rfl | hqp₂
  · rw [le_antisymm hp₁₂ hp₁]
  · let t : ℝ := (p₁ - q) / (p₂ - q)
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hp₁) (sub_pos.mpr hqp₂).le
    have ht1 : t ≤ 1 := (div_le_one (sub_pos.mpr hqp₂)).mpr (sub_le_sub_right hp₁₂ q)
    have hcomb : p₁ = t • p₂ + (1 - t) • q := by
      simp only [smul_eq_mul, t]; field_simp [(sub_pos.mpr hqp₂).ne']; ring
    have hcvx := (convexOn_bernoulliDiv_fst_univ hε hq).2 (Set.mem_univ p₂) (Set.mem_univ q) ht0
      (sub_nonneg.mpr ht1) (add_sub_cancel t 1)
    dsimp only at hcvx ⊢
    rw [← hcomb, bernoulliDiv_self hε hq] at hcvx
    simp only [smul_eq_mul, mul_zero, add_zero] at hcvx
    exact hcvx.trans (mul_le_of_le_one_left (bernoulliDiv_nonneg hε hq p₂) ht1)

/-! ### 2. Second-Argument & Design Lipschitz Bounds, and Error Exponent Properties -/

/-- Derivative $\frac{\partial}{\partial q} \mathrm{kl}(u, q) = \frac{q - u}{q (1 - q)}$ for
$q \in (0, 1)$. -/
theorem hasDerivAt_binaryKLDiv_right (u : ℝ) {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (binaryKLDiv u) ((q - u) / (q * (1 - q))) q := by
  have hq0 : q ≠ 0 := hq.1.ne'
  have hq1 : 1 - q ≠ 0 := (sub_pos.mpr hq.2).ne'
  let c : ℝ := u * Real.log u + (1 - u) * Real.log (1 - u)
  let g : ℝ → ℝ := fun x ↦ c - u * Real.log x - (1 - u) * Real.log (1 - x)
  have hEq : binaryKLDiv u =ᶠ[𝓝 q] g := by
    filter_upwards [Ioo_mem_nhds hq.1 hq.2] with x hx
    rw [binaryKLDiv_def]
    by_cases hu0 : u = 0
    · subst hu0; simp [g, c]
    · by_cases hu1 : 1 - u = 0
      · have : u = 1 := by linarith
        subst this; simp [g, c]
      · simp only [g, c, Real.log_div hu0 hx.1.ne', Real.log_div hu1 (sub_pos.mpr hx.2).ne']; ring
  have hd1 : HasDerivAt (fun x ↦ c - u * Real.log x) (0 - u * q⁻¹) q :=
    (hasDerivAt_const q c).sub ((Real.hasDerivAt_log hq0).const_mul u)
  have hsub : HasDerivAt (fun x ↦ 1 - x) (0 - 1) q :=
    (hasDerivAt_const q (1 : ℝ)).sub (hasDerivAt_id q)
  exact ((hd1.sub ((hsub.log hq1).const_mul (1 - u))).congr_deriv
    (by field_simp [hq0, hq1]; ring)).congr_of_eventuallyEq hEq

/-- Mean-value theorem Lipschitz bound for `binaryKLDiv u` on $[c, 1 - c]$ ($c \in (0, 1 / 2)$,
$u \in [0, 1]$). -/
theorem abs_binaryKLDiv_sub_le_of_mem_Icc {c u q₁ q₂ : ℝ} (hc : c ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hu : u ∈ Set.Icc (0 : ℝ) 1) (hq₁ : q₁ ∈ Set.Icc c (1 - c)) (hq₂ : q₂ ∈ Set.Icc c (1 - c)) :
    |binaryKLDiv u q₁ - binaryKLDiv u q₂| ≤ (1 / (c * (1 - c))) * |q₁ - q₂| := by
  have hsub : Set.Icc c (1 - c) ⊆ Set.Ioo (0 : ℝ) 1 := fun x hx ↦
    ⟨hc.1.trans_le hx.1, hx.2.trans_lt (by linarith [hc.1])⟩
  have hbound : ∀ x ∈ Set.Icc c (1 - c),
      ‖(x - u) / (x * (1 - x))‖ ≤ 1 / (c * (1 - c)) := fun x hx ↦ by
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (mul_pos (hsub hx).1 (sub_pos.mpr (hsub hx).2))]
    have hc_pos : 0 < c * (1 - c) := mul_pos hc.1 (by linarith [hc.2])
    have hnum : |x - u| ≤ 1 :=
      abs_sub_le_iff.mpr ⟨by linarith [(hsub hx).2, hu.1], by linarith [(hsub hx).1, hu.2]⟩
    exact (div_le_div_of_nonneg_left (abs_nonneg _) hc_pos (by nlinarith [hx.1, hx.2])).trans
      (div_le_div_of_nonneg_right hnum hc_pos.le)
  simpa [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x hx ↦ (hasDerivAt_binaryKLDiv_right u (hsub hx)).hasDerivWithinAt) hbound
    (convex_Icc c (1 - c)) hq₂ hq₁

/-- Uniform margin Lipschitz bound for $q \mapsto d_\varepsilon^{\mathrm{Ber}}(p, q)$ on
$[c, 1 - c]$ for $c \in (0, 1 / 2)$. -/
theorem abs_bernoulliDiv_sub_le_of_mem_Icc {ε c q₁ q₂ : ℝ} (hε : 0 ≤ ε)
    (hc : c ∈ Set.Ioo (0 : ℝ) (1 / 2)) (p : ℝ)
    (hq₁ : q₁ ∈ Set.Icc c (1 - c)) (hq₂ : q₂ ∈ Set.Icc c (1 - c)) :
    |bernoulliDiv ε p q₁ - bernoulliDiv ε p q₂| ≤ (1 / (c * (1 - c))) * |q₁ - q₂| := by
  have hsub : Set.Icc c (1 - c) ⊆ Set.Ioo (0 : ℝ) 1 := fun x hx ↦
    ⟨hc.1.trans_le hx.1, hx.2.trans_lt (by linarith [hc.1])⟩
  have hone : ∀ a ∈ Set.Icc c (1 - c), ∀ b ∈ Set.Icc c (1 - c),
      bernoulliDiv ε p a - (1 / (c * (1 - c))) * |a - b| ≤ bernoulliDiv ε p b :=
    fun a ha b hb ↦ le_csInf (Set.Nonempty.image _ ⟨1 / 2, by norm_num⟩) <| by
      rintro _ ⟨u, hu, rfl⟩; dsimp only
      have h1 : bernoulliDiv ε p a ≤ ε * |p - u| + binaryKLDiv u a :=
        csInf_le (bddBelow_bernoulliDiv_set' hε (hsub ha) p) ⟨u, hu, rfl⟩
      linarith [abs_binaryKLDiv_sub_le_of_mem_Icc hc (Set.Ioo_subset_Icc_self hu) ha hb,
        le_abs_self (binaryKLDiv u a - binaryKLDiv u b)]
  exact abs_sub_le_iff.mpr ⟨by linarith [hone q₁ hq₁ q₂ hq₂],
    by rw [abs_sub_comm]; linarith [hone q₂ hq₂ q₁ hq₁]⟩

/-- Global logarithmic difference bound for $q \mapsto d_\varepsilon^{\mathrm{Ber}}(p, q)$ across
$q_1, q_2 \in (0, 1)$. -/
theorem abs_bernoulliDiv_sub_le_max_abs_log {ε q₁ q₂ : ℝ} (hε : 0 ≤ ε) (p : ℝ)
    (hq₁ : q₁ ∈ Set.Ioo (0 : ℝ) 1) (hq₂ : q₂ ∈ Set.Ioo (0 : ℝ) 1) :
    |bernoulliDiv ε p q₁ - bernoulliDiv ε p q₂| ≤
      max |Real.log (q₁ / q₂)| |Real.log ((1 - q₁) / (1 - q₂))| := by
  let M := max |Real.log (q₁ / q₂)| |Real.log ((1 - q₁) / (1 - q₂))|
  have hkl_diff : ∀ u ∈ Set.Ioo (0 : ℝ) 1, |binaryKLDiv u q₁ - binaryKLDiv u q₂| ≤ M :=
    fun u hu ↦ by
      have hid : binaryKLDiv u q₁ - binaryKLDiv u q₂ =
          -(u * Real.log (q₁ / q₂) + (1 - u) * Real.log ((1 - q₁) / (1 - q₂))) := by
        simp only [binaryKLDiv_def, Real.log_div hu.1.ne' hq₁.1.ne',
          Real.log_div hu.1.ne' hq₂.1.ne',
          Real.log_div (sub_pos.mpr hu.2).ne' (sub_pos.mpr hq₁.2).ne',
          Real.log_div (sub_pos.mpr hu.2).ne' (sub_pos.mpr hq₂.2).ne',
          Real.log_div hq₁.1.ne' hq₂.1.ne',
          Real.log_div (sub_pos.mpr hq₁.2).ne' (sub_pos.mpr hq₂.2).ne']
        ring
      rw [hid, abs_neg]
      calc |u * Real.log (q₁ / q₂) + (1 - u) * Real.log ((1 - q₁) / (1 - q₂))|
          ≤ u * |Real.log (q₁ / q₂)| + (1 - u) * |Real.log ((1 - q₁) / (1 - q₂))| :=
            (abs_add_le _ _).trans_eq
              (by rw [abs_mul, abs_mul, abs_of_pos hu.1, abs_of_pos (sub_pos.mpr hu.2)])
        _ ≤ u * M + (1 - u) * M := add_le_add
            (mul_le_mul_of_nonneg_left (le_max_left _ _) hu.1.le)
            (mul_le_mul_of_nonneg_left (le_max_right _ _) (sub_pos.mpr hu.2).le)
        _ = M := by ring
  refine abs_sub_le_iff.mpr ⟨?_, ?_⟩
  · have h : bernoulliDiv ε p q₁ - M ≤ bernoulliDiv ε p q₂ :=
      le_csInf (Set.Nonempty.image _ ⟨1 / 2, by norm_num⟩) <| by
        rintro _ ⟨u, hu, rfl⟩; dsimp only
        have h1 : bernoulliDiv ε p q₁ ≤ ε * |p - u| + binaryKLDiv u q₁ :=
          csInf_le (bddBelow_bernoulliDiv_set' hε hq₁ p) ⟨u, hu, rfl⟩
        linarith [le_abs_self (binaryKLDiv u q₁ - binaryKLDiv u q₂), hkl_diff u hu]
    linarith
  · have h : bernoulliDiv ε p q₂ - M ≤ bernoulliDiv ε p q₁ :=
      le_csInf (Set.Nonempty.image _ ⟨1 / 2, by norm_num⟩) <| by
        rintro _ ⟨u, hu, rfl⟩; dsimp only
        have h1 : bernoulliDiv ε p q₂ ≤ ε * |p - u| + binaryKLDiv u q₂ :=
          csInf_le (bddBelow_bernoulliDiv_set' hε hq₂ p) ⟨u, hu, rfl⟩
        linarith [neg_abs_le (binaryKLDiv u q₁ - binaryKLDiv u q₂), hkl_diff u hu]
    linarith

/-- Uniform $C_\theta$-Lipschitz bound for $q \mapsto d_\varepsilon^{\mathrm{Ber}}(p, q)$ on
$[3 \xi_\theta, 1 - 3 \xi_\theta]$ across all $p \in \mathbb{R}$ (in particular $p \in [0, 1]$). -/
theorem abs_bernoulliDiv_sub_le_lipschitzConst {K : ℕ} [NeZero K] {ε q₁ q₂ : ℝ}
    {θ : Fin K → ℝ} (hε : 0 ≤ ε) (hθ : θ ∈ paramSpace K) (p : ℝ)
    (hq₁ : q₁ ∈ Set.Icc (3 * marginXi θ) (1 - 3 * marginXi θ))
    (hq₂ : q₂ ∈ Set.Icc (3 * marginXi θ) (1 - 3 * marginXi θ)) :
    |bernoulliDiv ε p q₁ - bernoulliDiv ε p q₂| ≤ lipschitzConst θ * |q₁ - q₂| := by
  rw [lipschitzConst_def]
  exact abs_bernoulliDiv_sub_le_of_mem_Icc hε
    ⟨by linarith [marginXi_pos hθ], by linarith [marginXi_le_one_eighth θ]⟩ p hq₁ hq₂

/-- `LipschitzOnWith` formulation of the second-argument $C_\theta$-Lipschitz property of
`bernoulliDiv`. -/
theorem lipschitzOnWith_bernoulliDiv_snd {K : ℕ} [NeZero K] {ε : ℝ} {θ : Fin K → ℝ}
    (hε : 0 ≤ ε) (hθ : θ ∈ paramSpace K) (p : ℝ) :
    LipschitzOnWith (Real.toNNReal (lipschitzConst θ)) (bernoulliDiv ε p)
      (Set.Icc (3 * marginXi θ) (1 - 3 * marginXi θ)) := by
  refine LipschitzOnWith.of_dist_le_mul fun q₁ hq₁ q₂ hq₂ ↦ ?_
  simpa [Real.dist_eq, Real.coe_toNNReal _ (lipschitzConst_pos hθ).le] using
    abs_bernoulliDiv_sub_le_lipschitzConst hε hθ p hq₁ hq₂

/-- $\ell_1$-Lipschitz bound in the weight vector $w$ for `privDiv` on nonnegative weights. -/
theorem abs_privDiv_sub_le_of_nonneg {K : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    {θ₁ θ₂ w₁ w₂ : Fin K → ℝ} (hθ₁ : ∀ a, θ₁ a ∈ Set.Icc (0 : ℝ) 1) (hθ₂ : θ₂ ∈ paramSpace K)
    (hw₁ : ∀ a, 0 ≤ w₁ a) (hw₂ : ∀ a, 0 ≤ w₂ a) :
    |privDiv ε θ₁ θ₂ w₁ - privDiv ε θ₁ θ₂ w₂| ≤ ε * ∑ a : Fin K, |w₁ a - w₂ a| := by
  rw [privDiv_eq_sum_bernoulliDiv hε θ₁ hθ₂ hw₁, privDiv_eq_sum_bernoulliDiv hε θ₁ hθ₂ hw₂,
    ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ ↦ ?_)
  have hq := mem_paramSpace_iff.mp hθ₂ a
  rw [← sub_mul, abs_mul, abs_of_nonneg (bernoulliDiv_nonneg hε hq (θ₁ a)), mul_comm ε]
  exact mul_le_mul_of_nonneg_left (bernoulliDiv_le_eps hε (hθ₁ a) hq) (abs_nonneg _)

/-- $\ell_1$-Lipschitz bound in the allocation $\lambda \in \Delta_{[K]}$ for `privDiv`. -/
theorem abs_privDiv_sub_le {K : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    {θ₁ θ₂ w₁ w₂ : Fin K → ℝ} (hθ₁ : ∀ a, θ₁ a ∈ Set.Icc (0 : ℝ) 1) (hθ₂ : θ₂ ∈ paramSpace K)
    (hw₁ : IsProbDist w₁) (hw₂ : IsProbDist w₂) :
    |privDiv ε θ₁ θ₂ w₁ - privDiv ε θ₁ θ₂ w₂| ≤ ε * ∑ a : Fin K, |w₁ a - w₂ a| :=
  abs_privDiv_sub_le_of_nonneg hε hθ₁ hθ₂ hw₁.nonneg hw₂.nonneg

private lemma bddBelow_empExponent_set {K : ℕ} [NeZero K] {ε : ℝ} (hε : 0 ≤ ε) {θ : Fin K → ℝ}
    (hθ : θ ∈ paramSpace K) {w : Fin K → ℝ} (hw : ∀ a, 0 ≤ w a) :
    BddBelow
      ((fun θ' : Fin K → ℝ ↦ ∑ a : Fin K, w a * bernoulliDiv ε (θ' a) (θ a)) '' altSet θ) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨u, -, rfl⟩
  exact Finset.sum_nonneg fun a _ ↦
    mul_nonneg (hw a) (bernoulliDiv_nonneg hε (mem_paramSpace_iff.mp hθ a) (u a))

/-- Nonnegativity of `empExponent ε θ w` for $\varepsilon \ge 0$, $\theta \in \Theta$, $w \ge 0$. -/
theorem empExponent_nonneg {K : ℕ} [NeZero K] {ε : ℝ} (hε : 0 ≤ ε) {θ : Fin K → ℝ}
    (hθ : θ ∈ paramSpace K) {w : Fin K → ℝ} (hw : ∀ a, 0 ≤ w a) : 0 ≤ empExponent ε θ w := by
  rw [empExponent_def]; refine Real.sInf_nonneg ?_
  rintro _ ⟨θ', -, rfl⟩
  exact Finset.sum_nonneg fun a _ ↦
    mul_nonneg (hw a) (bernoulliDiv_nonneg hε (mem_paramSpace_iff.mp hθ a) (θ' a))

/-- Upper bound `empExponent ε θ w ≤ ε` for $\varepsilon \ge 0$, $\theta \in \Theta$, and
$w \in \Delta_{[K]}$. -/
theorem empExponent_le_eps {K : ℕ} [NeZero K] {ε : ℝ} (hε : 0 ≤ ε) {θ : Fin K → ℝ}
    (hθ : θ ∈ paramSpace K) {w : Fin K → ℝ} (hw : IsProbDist w) : empExponent ε θ w ≤ ε := by
  by_cases hne : (altSet θ).Nonempty
  · obtain ⟨θ', hθ'⟩ := hne
    refine (csInf_le (bddBelow_empExponent_set hε hθ hw.nonneg) ⟨θ', hθ', rfl⟩).trans ?_
    calc ∑ a : Fin K, w a * bernoulliDiv ε (θ' a) (θ a)
        ≤ ∑ a : Fin K, w a * ε := Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left
          (bernoulliDiv_le_eps hε (mem_Icc_of_mem_paramSpace (mem_altSet_iff.mp hθ').1 a)
            (mem_paramSpace_iff.mp hθ a)) (hw.nonneg a)
      _ = ε := by rw [← Finset.sum_mul, hw.sum_eq_one, one_mul]
  · rw [Set.not_nonempty_iff_eq_empty] at hne; simp [empExponent_def, hne, hε]

/-- $\ell_1$-Lipschitz continuity of `empExponent ε θ` on nonnegative allocations. -/
theorem abs_empExponent_sub_le {K : ℕ} [NeZero K] {ε : ℝ} (hε : 0 ≤ ε) {θ : Fin K → ℝ}
    (hθ : θ ∈ paramSpace K) {w₁ w₂ : Fin K → ℝ} (hw₁ : ∀ a, 0 ≤ w₁ a) (hw₂ : ∀ a, 0 ≤ w₂ a) :
    |empExponent ε θ w₁ - empExponent ε θ w₂| ≤ ε * ∑ a : Fin K, |w₁ a - w₂ a| := by
  by_cases hne : (altSet θ).Nonempty
  · have hone : ∀ u v : Fin K → ℝ, (∀ a, 0 ≤ u a) → (∀ a, 0 ≤ v a) →
        empExponent ε θ u - ε * ∑ a : Fin K, |u a - v a| ≤ empExponent ε θ v :=
      fun u v hu hv ↦ by
        rw [empExponent_def, empExponent_def]
        refine le_csInf (hne.image _) ?_
        rintro _ ⟨θ', hθ', rfl⟩; dsimp only
        have h1 : sInf ((fun θ' : Fin K → ℝ ↦ ∑ a, u a * bernoulliDiv ε (θ' a) (θ a)) '' altSet θ) ≤
            ∑ a, u a * bernoulliDiv ε (θ' a) (θ a) :=
          csInf_le (bddBelow_empExponent_set hε hθ hu) ⟨θ', hθ', rfl⟩
        have h2 := abs_privDiv_sub_le_of_nonneg hε
          (mem_Icc_of_mem_paramSpace (mem_altSet_iff.mp hθ').1) hθ hu hv
        rw [privDiv_eq_sum_bernoulliDiv hε θ' hθ hu, privDiv_eq_sum_bernoulliDiv hε θ' hθ hv] at h2
        linarith [le_abs_self (∑ a : Fin K, u a * bernoulliDiv ε (θ' a) (θ a) -
          ∑ a : Fin K, v a * bernoulliDiv ε (θ' a) (θ a))]
    exact abs_sub_le_iff.mpr ⟨by linarith [hone w₁ w₂ hw₁ hw₂],
      by simp_rw [abs_sub_comm (w₁ _)]; linarith [hone w₂ w₁ hw₂ hw₁]⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    simp only [empExponent_def, hne, Set.image_empty, Real.sInf_empty, sub_self, abs_zero]
    exact mul_nonneg hε (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)

/-- Jensen concavity of `empExponent ε θ` across empirical round averages. -/
theorem empExponent_average_ge {K T : ℕ} [NeZero K] {ε : ℝ} (hε : 0 ≤ ε) {θ : Fin K → ℝ}
    (hθ : θ ∈ paramSpace K) {w : Fin T → Fin K → ℝ} (hw : ∀ t, IsProbDist (w t)) :
    (1 / (T : ℝ)) * ∑ t : Fin T, empExponent ε θ (w t) ≤
      empExponent ε θ (fun a ↦ (1 / (T : ℝ)) * ∑ t : Fin T, w t a) := by
  by_cases hT : T = 0
  · subst hT
    have hzero : (fun a : Fin K ↦ (1 / ((0 : ℕ) : ℝ)) * ∑ t : Fin 0, w t a) = 0 := by ext; simp
    simpa [hzero] using empExponent_nonneg hε hθ fun _ ↦ le_rfl
  · by_cases hne : (altSet θ).Nonempty
    · rw [empExponent_def]
      refine le_csInf (hne.image _) ?_
      rintro _ ⟨θ', hθ', rfl⟩; dsimp only
      have hlin : ∑ a : Fin K, ((1 / (T : ℝ)) * ∑ t : Fin T, w t a) *
          bernoulliDiv ε (θ' a) (θ a) =
            (1 / (T : ℝ)) * ∑ t : Fin T, ∑ a : Fin K, w t a * bernoulliDiv ε (θ' a) (θ a) := by
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun a _ ↦ by ring
      rw [hlin]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ ↦
        csInf_le (bddBelow_empExponent_set hε hθ (hw t).nonneg) ⟨θ', hθ', rfl⟩) (by positivity)
    · rw [Set.not_nonempty_iff_eq_empty] at hne; simp [empExponent_def, hne]

/-- Every simplex allocation's empirical exponent is bounded above by `optExponent ε θ`. -/
theorem empExponent_le_optExponent {K : ℕ} [NeZero K] {ε : ℝ} (hε : 0 ≤ ε) {θ : Fin K → ℝ}
    (hθ : θ ∈ paramSpace K) {w : Fin K → ℝ} (hw : IsProbDist w) :
    empExponent ε θ w ≤ optExponent ε θ := by
  rw [optExponent_eq_sSup_empExponent hε hθ]
  exact le_csSup ⟨ε, by rintro _ ⟨u, hu, rfl⟩; exact empExponent_le_eps hε hθ hu⟩ ⟨w, hw, rfl⟩

/-- Nonnegativity of `optExponent ε θ` for $\varepsilon \ge 0$ and $\theta \in \Theta$. -/
theorem optExponent_nonneg {K : ℕ} [NeZero K] {ε : ℝ} (hε : 0 ≤ ε) {θ : Fin K → ℝ}
    (hθ : θ ∈ paramSpace K) : 0 ≤ optExponent ε θ :=
  (empExponent_nonneg hε hθ (isProbDist_ite_eq 0).nonneg).trans
    (empExponent_le_optExponent hε hθ (isProbDist_ite_eq 0))

/-- Upper bound `optExponent ε θ ≤ ε` for $\varepsilon \ge 0$ and $\theta \in \Theta$. -/
theorem optExponent_le_eps {K : ℕ} [NeZero K] {ε : ℝ} (hε : 0 ≤ ε) {θ : Fin K → ℝ}
    (hθ : θ ∈ paramSpace K) : optExponent ε θ ≤ ε := by
  rw [optExponent_eq_sSup_empExponent hε hθ]
  refine csSup_le (Set.Nonempty.image _ ⟨fun a ↦ if a = 0 then 1 else 0, isProbDist_ite_eq 0⟩) ?_
  rintro _ ⟨w, hw, rfl⟩; exact empExponent_le_eps hε hθ hw

/-- Strict positivity $0 < \tau^*(\theta)$ for $K \ge 2$, $\varepsilon > 0$, and $\theta \in \Theta$
with a unique best arm. -/
theorem optExponent_pos {K : ℕ} [NeZero K] (hK : 2 ≤ K) {ε : ℝ} (hε : 0 < ε)
    {θ : Fin K → ℝ} (hθ : θ ∈ paramSpace K) (huniq : HasUniqueBestArm θ) :
    0 < optExponent ε θ := by
  let w : Fin K → ℝ := fun _ ↦ 1 / (K : ℝ)
  have hKpos : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hw : IsProbDist w := isProbDist_iff.mpr
    ⟨fun _ ↦ (div_pos one_pos hKpos).le, by simp [w, hKpos.ne']⟩
  have hF_cont_s : ∀ s : Finset (Fin K),
      Continuous (fun θ' : Fin K → ℝ ↦ ∑ a ∈ s, w a * bernoulliDiv ε (θ' a) (θ a)) := fun s ↦ by
    classical
    refine Finset.induction_on s continuous_const fun a s ha ih ↦ ?_
    simp_rw [Finset.sum_insert ha]
    exact (continuous_const.mul
      ((continuous_bernoulliDiv_fst hε.le (mem_paramSpace_iff.mp hθ a)).comp
        (continuous_apply a))).add ih
  let F : (Fin K → ℝ) → ℝ := fun θ' ↦ ∑ a : Fin K, w a * bernoulliDiv ε (θ' a) (θ a)
  obtain ⟨θ₀, hθ₀_mem, hθ₀_min⟩ := (isCompact_closedAltForArm K (bestArm θ)).exists_isMinOn
    (closedAltForArm_nonempty hK (bestArm θ)) (hF_cont_s Finset.univ).continuousOn
  have hF_pos : 0 < F θ₀ := by
    by_contra! hle
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦ mul_nonneg (hw.nonneg a)
      (bernoulliDiv_nonneg hε.le (mem_paramSpace_iff.mp hθ a) (θ₀ a))).mp
      (le_antisymm hle (Finset.sum_nonneg fun a _ ↦ mul_nonneg (hw.nonneg a)
        (bernoulliDiv_nonneg hε.le (mem_paramSpace_iff.mp hθ a) (θ₀ a))))
    have hEq : θ₀ = θ := funext fun a ↦ (bernoulliDiv_eq_zero_iff hε
      (mem_paramSpace_iff.mp hθ a)).mp
        ((mul_eq_zero.mp (hzero a (Finset.mem_univ a))).resolve_left (div_pos one_pos hKpos).ne')
    obtain ⟨-, b, hb, hle_b⟩ := mem_closedAltForArm_iff.mp hθ₀_mem
    exact not_lt_of_ge (hEq ▸ hle_b) (huniq.lt_bestArm hb)
  have hle_emp : F θ₀ ≤ empExponent ε θ w := by
    rw [empExponent_def]; refine le_csInf ((altSet_nonempty hK θ).image F) ?_
    rintro _ ⟨θ', hθ', rfl⟩; exact hθ₀_min (altForArm_subset_closedAltForArm K (bestArm θ) hθ')
  exact hF_pos.trans_le (hle_emp.trans (empExponent_le_optExponent hε.le hθ hw))

/-! ### 3. Gibbs Sampling Density Factorization and Log-Concavity -/

/-- Unnormalized one-dimensional Gibbs arm weight
$w_a(p) = \exp(-C \, d_\varepsilon^{\mathrm{Ber}}(p, s))$. -/
noncomputable def gibbsArmWeight (ε C s p : ℝ) : ℝ := Real.exp (-C * bernoulliDiv ε p s)
lemma gibbsArmWeight_def (ε C s p : ℝ) :
    gibbsArmWeight ε C s p = Real.exp (-C * bernoulliDiv ε p s) := rfl

theorem gibbsArmWeight_pos (ε C s p : ℝ) : 0 < gibbsArmWeight ε C s p := Real.exp_pos _

@[simp, grind =]
theorem log_gibbsArmWeight (ε C s p : ℝ) :
    Real.log (gibbsArmWeight ε C s p) = -C * bernoulliDiv ε p s := Real.log_exp _

/-- Three-branch closed-form representation of `gibbsArmWeight ε C s p` for $\varepsilon \ge 0$
and $s \in (0, 1)$. -/
theorem gibbsArmWeight_eq_piecewise {ε : ℝ} (hε : 0 ≤ ε) (C : ℝ) {s : ℝ}
    (hs : s ∈ Set.Ioo (0 : ℝ) 1) (p : ℝ) :
    gibbsArmWeight ε C s p =
      if p < gPlus ε s then (1 - s + s * Real.exp (-ε)) ^ C * Real.exp (C * ε * p)
      else if p ≤ gMinus ε s then Real.exp (-C * binaryKLDiv p s)
      else (1 - s + s * Real.exp ε) ^ C * Real.exp (-C * ε * p) := by
  rw [gibbsArmWeight_def, bernoulliDiv_eq_piecewise hε p hs]
  split_ifs with h1 h2
  · rw [show 1 - s * (1 - Real.exp (-ε)) = 1 - s + s * Real.exp (-ε) by ring,
      Real.rpow_def_of_pos (add_pos (sub_pos.mpr hs.2) (mul_pos hs.1 (Real.exp_pos (-ε)))) C,
      ← Real.exp_add]; congr 1; ring
  · rfl
  · rw [show 1 + s * (Real.exp ε - 1) = 1 - s + s * Real.exp ε by ring,
      Real.rpow_def_of_pos (add_pos (sub_pos.mpr hs.2) (mul_pos hs.1 (Real.exp_pos ε))) C,
      ← Real.exp_add]; congr 1; ring

/-- Log-concavity of `gibbsArmWeight ε C s` on $(0, 1)$ for $\varepsilon \ge 0$, $C \ge 0$,
$s \in (0, 1)$. -/
theorem concaveOn_log_gibbsArmWeight {ε C s : ℝ} (hε : 0 ≤ ε) (hC : 0 ≤ C)
    (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    ConcaveOn ℝ (Set.Ioo 0 1) (fun p ↦ Real.log (gibbsArmWeight ε C s p)) := by
  simp_rw [log_gibbsArmWeight, neg_mul]; exact ((convexOn_bernoulliDiv_fst hε hs).smul hC).neg

/-- Continuity of $p \mapsto \mathrm{gibbsArmWeight}\,\varepsilon\,C\,s\,p$ on $\mathbb{R}$. -/
theorem continuous_gibbsArmWeight {ε s : ℝ} (hε : 0 ≤ ε) (C : ℝ) (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    Continuous (gibbsArmWeight ε C s) :=
  Real.continuous_exp.comp (continuous_const.mul (continuous_bernoulliDiv_fst hε hs))

/-- Integrability of `gibbsArmWeight ε C s` on $(0, 1)$ for $\varepsilon \ge 0$, $s \in (0, 1)$. -/
theorem integrableOn_gibbsArmWeight {ε s : ℝ} (hε : 0 ≤ ε) (C : ℝ) (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    IntegrableOn (gibbsArmWeight ε C s) (Set.Ioo 0 1) :=
  ((continuous_gibbsArmWeight hε C hs).continuousOn.integrableOn_compact isCompact_Icc).mono_set
    Set.Ioo_subset_Icc_self

/-- One-dimensional Gibbs normalizing constant $Z_a = \int_0^1 w_a(p)\,dp$. -/
noncomputable def gibbsArmPartition (ε C s : ℝ) : ℝ :=
  ∫ p in Set.Ioo (0 : ℝ) 1, gibbsArmWeight ε C s p
lemma gibbsArmPartition_def (ε C s : ℝ) :
    gibbsArmPartition ε C s = ∫ p in Set.Ioo (0 : ℝ) 1, gibbsArmWeight ε C s p := rfl

/-- Strict positivity $0 < Z_a$ of the one-dimensional Gibbs normalizing constant. -/
theorem gibbsArmPartition_pos {ε s : ℝ} (hε : 0 ≤ ε) (C : ℝ) (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    0 < gibbsArmPartition ε C s := by
  rw [gibbsArmPartition_def]
  have hlower : ∀ p ∈ Set.Ioo (0 : ℝ) 1, Real.exp (-|C| * ε) ≤ gibbsArmWeight ε C s p :=
    fun p hp ↦ Real.exp_le_exp.mpr (by
      have h1 := (mul_le_mul_of_nonneg_right (le_abs_self C) (bernoulliDiv_nonneg hε hs p)).trans
        (mul_le_mul_of_nonneg_left (bernoulliDiv_le_eps hε (Set.Ioo_subset_Icc_self hp) hs)
          (abs_nonneg C))
      linarith)
  have hle := setIntegral_mono_on
    ((continuousOn_const.integrableOn_compact isCompact_Icc).mono_set Set.Ioo_subset_Icc_self)
    (integrableOn_gibbsArmWeight hε C hs) measurableSet_Ioo hlower
  have hc_val : ∫ _ in Set.Ioo (0 : ℝ) 1, Real.exp (-|C| * ε) = Real.exp (-|C| * ε) := by
    simp [Real.volume_real_Ioo]
  exact (Real.exp_pos _).trans_le (hc_val ▸ hle)

/-- Three-interval decomposition of `gibbsArmPartition` across $(0, g_\varepsilon^+(s))$,
$[g_\varepsilon^+(s), g_\varepsilon^-(s)]$, and $(g_\varepsilon^-(s), 1)$. -/
theorem gibbsArmPartition_eq_add_intervalIntegral {ε s : ℝ} (hε : 0 ≤ ε) (C : ℝ)
    (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    gibbsArmPartition ε C s =
      (∫ p in (0 : ℝ)..gPlus ε s, (1 - s + s * Real.exp (-ε)) ^ C * Real.exp (C * ε * p)) +
      (∫ p in gPlus ε s..gMinus ε s, Real.exp (-C * binaryKLDiv p s)) +
      (∫ p in gMinus ε s..1, (1 - s + s * Real.exp ε) ^ C * Real.exp (-C * ε * p)) := by
  have hc := continuous_gibbsArmWeight hε C hs
  have hgP := gPlus_mem_Ioo hε hs
  have hgM := gMinus_mem_Ioo hε hs
  have hPM : gPlus ε s ≤ gMinus ε s := (gPlus_le_self hε hs).trans (self_le_gMinus hε hs)
  have hsplit : gibbsArmPartition ε C s =
      (∫ p in (0 : ℝ)..gPlus ε s, gibbsArmWeight ε C s p) +
      (∫ p in gPlus ε s..gMinus ε s, gibbsArmWeight ε C s p) +
      (∫ p in gMinus ε s..(1 : ℝ), gibbsArmWeight ε C s p) := by
    rw [gibbsArmPartition_def, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (zero_le_one' ℝ),
      ← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 (gPlus ε s))
        (hc.intervalIntegrable (gPlus ε s) 1),
      ← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (gPlus ε s)
        (gMinus ε s)) (hc.intervalIntegrable (gMinus ε s) 1), add_assoc]
  have hI1 : (∫ p in (0 : ℝ)..gPlus ε s, gibbsArmWeight ε C s p) =
      ∫ p in (0 : ℝ)..gPlus ε s, (1 - s + s * Real.exp (-ε)) ^ C * Real.exp (C * ε * p) := by
    rw [intervalIntegral.integral_of_le hgP.1.le, intervalIntegral.integral_of_le hgP.1.le,
      MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo fun p hp ↦ by
      rw [gibbsArmWeight_eq_piecewise hε C hs p]; split_ifs <;> linarith [hp.2]
  have hI2 : (∫ p in gPlus ε s..gMinus ε s, gibbsArmWeight ε C s p) =
      ∫ p in gPlus ε s..gMinus ε s, Real.exp (-C * binaryKLDiv p s) := by
    rw [intervalIntegral.integral_of_le hPM, intervalIntegral.integral_of_le hPM,
      MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo fun p hp ↦ by
      rw [gibbsArmWeight_eq_piecewise hε C hs p]; split_ifs <;> linarith [hp.1, hp.2]
  have hI3 : (∫ p in gMinus ε s..(1 : ℝ), gibbsArmWeight ε C s p) =
      ∫ p in gMinus ε s..(1 : ℝ), (1 - s + s * Real.exp ε) ^ C * Real.exp (-C * ε * p) := by
    rw [intervalIntegral.integral_of_le hgM.2.le, intervalIntegral.integral_of_le hgM.2.le,
      MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo fun p hp ↦ by
      rw [gibbsArmWeight_eq_piecewise hε C hs p]; split_ifs <;> linarith [hp.1, hPM]
  rw [hsplit, hI1, hI2, hI3]

/-- Normalized one-dimensional Gibbs density $p_a(p) = w_a(p) / Z_a$. -/
noncomputable def gibbsArmDensity (ε C s p : ℝ) : ℝ :=
  gibbsArmWeight ε C s p / gibbsArmPartition ε C s
lemma gibbsArmDensity_def (ε C s p : ℝ) :
    gibbsArmDensity ε C s p = gibbsArmWeight ε C s p / gibbsArmPartition ε C s := rfl

/-- Log-concavity of `gibbsArmDensity ε C s` on $(0, 1)$. -/
theorem concaveOn_log_gibbsArmDensity {ε C s : ℝ} (hε : 0 ≤ ε) (hC : 0 ≤ C)
    (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    ConcaveOn ℝ (Set.Ioo 0 1) (fun p ↦ Real.log (gibbsArmDensity ε C s p)) := by
  have heq : (fun p ↦ Real.log (gibbsArmDensity ε C s p)) =
      fun p ↦ Real.log (gibbsArmWeight ε C s p) + (-Real.log (gibbsArmPartition ε C s)) := by
    ext p; rw [gibbsArmDensity_def, Real.log_div (gibbsArmWeight_pos ε C s p).ne'
      (gibbsArmPartition_pos hε C hs).ne', sub_eq_add_neg]
  rw [heq]; exact (concaveOn_log_gibbsArmWeight hε hC hs).add_const _

/-- Product factorization $\prod_{a=1}^K w_a(\theta_a) = \exp(-\sum_{a=1}^K C_a
d_\varepsilon^{\mathrm{Ber}}(\theta_a, s_a))$. -/
theorem prod_gibbsArmWeight {K : ℕ} (ε : ℝ) (C s θ : Fin K → ℝ) :
    ∏ a : Fin K, gibbsArmWeight ε (C a) (s a) (θ a) =
      Real.exp (-∑ a : Fin K, C a * bernoulliDiv ε (θ a) (s a)) := by
  simp_rw [gibbsArmWeight_def, ← Real.exp_sum, neg_mul, Finset.sum_neg_distrib]

/-- Product factorization of the normalized Gibbs density across arms. -/
theorem prod_gibbsArmDensity {K : ℕ} (ε : ℝ) (C s θ : Fin K → ℝ) :
    ∏ a : Fin K, gibbsArmDensity ε (C a) (s a) (θ a) =
      Real.exp (-∑ a : Fin K, C a * bernoulliDiv ε (θ a) (s a)) /
        ∏ a : Fin K, gibbsArmPartition ε (C a) (s a) := by
  simp_rw [gibbsArmDensity_def, Finset.prod_div_distrib, prod_gibbsArmWeight]

/-! ### 4. Gap-Based Complexity Comparison and Two Numerical Examples -/

/-- Decreasingly sorted arm-mean tuple $\theta_{(1)} \ge \dots \ge \theta_{(K)}$. -/
noncomputable def sortedMean {K : ℕ} (θ : Fin K → ℝ) : Fin K → ℝ := θ ∘ Tuple.sortDesc θ

/-- Gap-based fixed-budget complexity $H(\theta^*)$ for arm-vector dimension $d$ and privacy
budget $\varepsilon$. -/
noncomputable def chenHardness {K : ℕ} (d : ℕ) (ε : ℝ) (θ : Fin K → ℝ) : ℝ :=
  let S : Finset (Fin K) := Finset.univ.filter fun idx : Fin K ↦
    1 ≤ idx.val ∧ idx.val + 1 ≤ d ^ 2
  if h : S.Nonempty then
    S.sup' h (fun idx ↦ ((idx.val + 1 : ℕ) : ℝ) /
      (sortedMean θ ⟨0, Nat.zero_lt_of_lt idx.isLt⟩ - sortedMean θ idx) ^ 2) +
    (1 / ε) * S.sup' h (fun idx ↦ ((idx.val + 1 : ℕ) : ℝ) /
      (sortedMean θ ⟨0, Nat.zero_lt_of_lt idx.isLt⟩ - sortedMean θ idx))
  else 0

lemma chenHardness_def {K : ℕ} (d : ℕ) (ε : ℝ) (θ : Fin K → ℝ) :
    chenHardness d ε θ =
      let S : Finset (Fin K) := Finset.univ.filter fun idx : Fin K ↦
        1 ≤ idx.val ∧ idx.val + 1 ≤ d ^ 2
      if h : S.Nonempty then
        S.sup' h (fun idx ↦ ((idx.val + 1 : ℕ) : ℝ) /
          (sortedMean θ ⟨0, Nat.zero_lt_of_lt idx.isLt⟩ - sortedMean θ idx) ^ 2) +
        (1 / ε) * S.sup' h (fun idx ↦ ((idx.val + 1 : ℕ) : ℝ) /
          (sortedMean θ ⟨0, Nat.zero_lt_of_lt idx.isLt⟩ - sortedMean θ idx))
      else 0 := rfl

/-- Explicit reduction of `chenHardness 2 ε θ` on a two-arm instance with $\theta_1 < \theta_0$. -/
@[simp]
theorem chenHardness_two_of_gt (ε : ℝ) {θ : Fin 2 → ℝ} (hθ : θ 1 < θ 0) :
    chenHardness 2 ε θ = 2 / (θ 0 - θ 1) ^ 2 + (1 / ε) * (2 / (θ 0 - θ 1)) := by
  have hanti : Antitone (θ ∘ Equiv.refl (Fin 2)) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [hθ.le]
  have hsort : sortedMean θ = θ :=
    Tuple.unique_antitone (τ := Equiv.refl (Fin 2)) (Tuple.antitone_sortDesc θ) hanti
  have hS : (Finset.univ.filter fun idx : Fin 2 ↦ 1 ≤ idx.val ∧ idx.val + 1 ≤ 2 ^ 2) = {1} := by
    ext idx; fin_cases idx <;> decide
  simp only [chenHardness_def, hS, Finset.singleton_nonempty, ↓reduceDIte, Finset.sup'_singleton,
    hsort]
  norm_num

private lemma bddBelow_two_tie_set {ε t : ℝ} (hε : 0 ≤ ε) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    {θ : Fin 2 → ℝ} (hθ : θ ∈ paramSpace 2) :
    BddBelow ((fun p : ℝ ↦ t * bernoulliDiv ε p (θ 0) + (1 - t) * bernoulliDiv ε p (θ 1)) ''
      Set.Ioo 0 1) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨p, -, rfl⟩
  exact add_nonneg (mul_nonneg ht.1 (bernoulliDiv_nonneg hε (mem_paramSpace_iff.mp hθ 0) p))
    (mul_nonneg (sub_nonneg.mpr ht.2) (bernoulliDiv_nonneg hε (mem_paramSpace_iff.mp hθ 1) p))

/-- Two-arm tie reduction of `empExponent` for $w = (t, 1 - t)$ when $\theta_1 < \theta_0$. -/
theorem empExponent_two_binaryPrior {ε t : ℝ} (hε : 0 ≤ ε) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    {θ : Fin 2 → ℝ} (hθ : θ ∈ paramSpace 2) (hgt : θ 1 < θ 0) :
    empExponent ε θ (binaryPrior t) =
      sInf ((fun p : ℝ ↦ t * bernoulliDiv ε p (θ 0) + (1 - t) * bernoulliDiv ε p (θ 1)) ''
        Set.Ioo 0 1) := by
  have hbest : bestArm θ = 0 := HasUniqueBestArm.bestArm_eq fun b hb ↦ by
    fin_cases b <;> [exact absurd rfl hb; exact hgt]
  have hθ0 := mem_paramSpace_iff.mp hθ 0; have hθ1 := mem_paramSpace_iff.mp hθ 1
  have hbdd_tie := bddBelow_two_tie_set hε ht hθ
  have hbdd_alt := bddBelow_empExponent_set hε hθ (isProbDist_binaryPrior ht.1 ht.2).nonneg
  rw [empExponent_def]
  refine le_antisymm ?_ ?_
  · refine le_csInf (Set.Nonempty.image _ ⟨1 / 2, by norm_num⟩) ?_
    rintro _ ⟨p, hp, rfl⟩
    refine le_of_forall_pos_lt_add fun δ hδ ↦ ?_
    let q : ℝ := p + min ((1 - p) / 2) (δ / (ε + 1))
    have hstep : 0 < min ((1 - p) / 2) (δ / (ε + 1)) :=
      lt_min (div_pos (sub_pos.mpr hp.2) (by norm_num)) (div_pos hδ (by linarith))
    have hq_mem : q ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨by linarith [hp.1], by linarith [min_le_left ((1 - p) / 2) (δ / (ε + 1)), hp.2]⟩
    have halt : ![p, q] ∈ altSet θ := by
      rw [mem_altSet_iff, hbest]
      exact ⟨mem_paramSpace_iff.mpr fun a ↦ by fin_cases a <;> simp [hp, hq_mem],
        1, by simp [q, hstep]⟩
    refine (csInf_le hbdd_alt ⟨![p, q], halt, rfl⟩).trans_lt ?_
    dsimp only; rw [Fin.sum_univ_two]
    simp only [binaryPrior_zero, binaryPrior_one, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hqp : |q - p| ≤ δ / (ε + 1) := by
      rw [show q - p = min ((1 - p) / 2) (δ / (ε + 1)) by ring, abs_of_pos hstep]
      exact min_le_right _ _
    have hεd : ε * |q - p| < δ :=
      (mul_le_mul_of_nonneg_left hqp hε).trans_lt
        (by rw [← mul_div_assoc, div_lt_iff₀ (by linarith)]; linarith)
    have hdiff_le : bernoulliDiv ε q (θ 1) - bernoulliDiv ε p (θ 1) ≤ ε * |q - p| :=
      (le_abs_self _).trans (abs_bernoulliDiv_sub_le_fst hε hθ1 q p)
    have hterm : (1 - t) * (bernoulliDiv ε q (θ 1) - bernoulliDiv ε p (θ 1)) ≤ ε * |q - p| :=
      (mul_le_mul_of_nonneg_left hdiff_le (sub_nonneg.mpr ht.2)).trans
        (mul_le_of_le_one_left (mul_nonneg hε (abs_nonneg _)) (by linarith [ht.1]))
    linarith
  · refine le_csInf ((altSet_nonempty (by norm_num) θ).image _) ?_
    rintro _ ⟨θ', hθ', rfl⟩; dsimp only
    rw [mem_altSet_iff, hbest] at hθ'
    obtain ⟨hθ'_p, b, hlt_b⟩ := hθ'
    have hpq : θ' 0 < θ' 1 := by fin_cases b <;> [exact absurd hlt_b (lt_irrefl _); exact hlt_b]
    have hp0 := mem_paramSpace_iff.mp hθ'_p 0; have hq1 := mem_paramSpace_iff.mp hθ'_p 1
    rw [Fin.sum_univ_two]; simp only [binaryPrior_zero, binaryPrior_one]
    by_cases hcase1 : θ' 1 ≤ θ 0
    · refine (csInf_le hbdd_tie ⟨θ' 1, hq1, rfl⟩).trans ?_; dsimp only
      nlinarith [ht.1, bernoulliDiv_antitoneOn_Iic hε hθ0 (hpq.le.trans hcase1) hcase1 hpq.le]
    · by_cases hcase2 : θ 1 ≤ θ' 0
      · refine (csInf_le hbdd_tie ⟨θ' 0, hp0, rfl⟩).trans ?_; dsimp only
        nlinarith [sub_nonneg.mpr ht.2,
          bernoulliDiv_monotoneOn_Ici hε hθ1 hcase2 (hcase2.trans hpq.le) hpq.le]
      · refine (csInf_le hbdd_tie ⟨θ 1, hθ1, rfl⟩).trans ?_; dsimp only
        push Not at hcase1 hcase2
        have hmono := bernoulliDiv_antitoneOn_Iic hε hθ0 (hcase2.le.trans hgt.le) hgt.le hcase2.le
        dsimp only at hmono; rw [bernoulliDiv_self hε hθ1, mul_zero, add_zero]
        nlinarith [ht.1, sub_nonneg.mpr ht.2, bernoulliDiv_nonneg hε hθ1 (θ' 1)]

/-- Two-arm tie reduction of `optExponent ε θ` when $\varepsilon \ge 0$, $\theta \in (0, 1)^2$,
and $\theta_1 < \theta_0$. -/
theorem optExponent_two_of_gt {ε : ℝ} (hε : 0 ≤ ε) {θ : Fin 2 → ℝ} (hθ : θ ∈ paramSpace 2)
    (hgt : θ 1 < θ 0) :
    optExponent ε θ =
      sSup ((fun w : ℝ ↦ sInf ((fun p : ℝ ↦
        w * bernoulliDiv ε p (θ 0) + (1 - w) * bernoulliDiv ε p (θ 1)) '' Set.Ioo 0 1)) ''
          Set.Icc 0 1) := by
  rw [optExponent_eq_sSup_empExponent hε hθ]; congr 1; ext y; simp only [Set.mem_image]
  refine ⟨?_, fun ⟨t, ht, hy⟩ ↦ ⟨binaryPrior t, isProbDist_binaryPrior ht.1 ht.2,
    (empExponent_two_binaryPrior hε ht hθ hgt).trans hy⟩⟩
  rintro ⟨w, hw, rfl⟩
  have hw_eq : w = binaryPrior (w 0) := by
    ext i; have hsum : w 0 + w 1 = 1 := by simpa [Fin.sum_univ_two] using hw.sum_eq_one
    fin_cases i <;> simp [← hsum]
  refine ⟨w 0, hw.mem_Icc 0, ?_⟩
  rw [hw_eq, empExponent_two_binaryPrior hε (hw.mem_Icc 0) hθ hgt]; simp only [binaryPrior_zero]

private lemma convex_const_on_Icc_min {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f) {a b c : ℝ}
    (hab : a < b) (hconst : ∀ y ∈ Set.Icc a b, f y = c) (x : ℝ) : c ≤ f x := by
  have ha : f a = c := hconst a ⟨le_rfl, hab.le⟩
  have hb : f b = c := hconst b ⟨hab.le, le_rfl⟩
  by_cases hxa : x < a
  · let t : ℝ := (b - a) / (b - x)
    have ht0 : 0 < t := div_pos (sub_pos.mpr hab) (sub_pos.mpr (hxa.trans hab))
    have ht1 : t ≤ 1 := (div_le_one (sub_pos.mpr (hxa.trans hab))).mpr (by linarith)
    have hcomb : a = t • x + (1 - t) • b := by
      simp only [smul_eq_mul, t]; field_simp [(sub_pos.mpr (hxa.trans hab)).ne']; ring
    have hcvx := hf.2 (Set.mem_univ x) (Set.mem_univ b) ht0.le (sub_nonneg.mpr ht1)
      (add_sub_cancel t 1)
    rw [← hcomb, ha, hb] at hcvx; simp only [smul_eq_mul] at hcvx; nlinarith
  · by_cases hbx : b < x
    · let t : ℝ := (b - a) / (x - a)
      have ht0 : 0 < t := div_pos (sub_pos.mpr hab) (sub_pos.mpr (hab.trans hbx))
      have ht1 : t ≤ 1 := (div_le_one (sub_pos.mpr (hab.trans hbx))).mpr (by linarith)
      have hcomb : b = t • x + (1 - t) • a := by
        simp only [smul_eq_mul, t]; field_simp [(sub_pos.mpr (hab.trans hbx)).ne']; ring
      have hcvx := hf.2 (Set.mem_univ x) (Set.mem_univ a) ht0.le (sub_nonneg.mpr ht1)
        (add_sub_cancel t 1)
      rw [← hcomb, ha, hb] at hcvx; simp only [smul_eq_mul] at hcvx; nlinarith
    · exact (hconst x ⟨not_lt.mp hxa, not_lt.mp hbx⟩).ge

private lemma half_sum_le_optExponent_of_gMinus_lt_gPlus {ε : ℝ} (hε : 0 ≤ ε)
    {θ : Fin 2 → ℝ} (hθ : θ ∈ paramSpace 2) (hgt : θ 1 < θ 0)
    (hover : gMinus ε (θ 1) < gPlus ε (θ 0)) :
    (1 / 2) * (-Real.log (1 - θ 0 * (1 - Real.exp (-ε))) -
      Real.log (1 + θ 1 * (Real.exp ε - 1))) ≤ optExponent ε θ := by
  have hθ0 := mem_paramSpace_iff.mp hθ 0; have hθ1 := mem_paramSpace_iff.mp hθ 1
  let f : ℝ → ℝ := fun p ↦ (1 / 2) * bernoulliDiv ε p (θ 0) + (1 / 2) * bernoulliDiv ε p (θ 1)
  have hf_cvx : ConvexOn ℝ Set.univ f :=
    ((convexOn_bernoulliDiv_fst_univ hε hθ0).smul (by norm_num : (0 : ℝ) ≤ 1 / 2)).add
      ((convexOn_bernoulliDiv_fst_univ hε hθ1).smul (by norm_num : (0 : ℝ) ≤ 1 / 2))
  let C : ℝ := (1 / 2) * (-Real.log (1 - θ 0 * (1 - Real.exp (-ε))) -
    Real.log (1 + θ 1 * (Real.exp ε - 1)))
  have hconst : ∀ y ∈ Set.Icc (gMinus ε (θ 1)) (gPlus ε (θ 0)), f y = C := fun y hy ↦ by
    dsimp only [f, C]
    rw [bernoulliDiv_of_le_gPlus hε hθ0 hy.2, bernoulliDiv_of_gMinus_le hε hθ1 hy.1]; ring
  have hle_emp : C ≤ empExponent ε θ (binaryPrior (1 / 2)) := by
    rw [empExponent_two_binaryPrior hε ⟨by norm_num, by norm_num⟩ hθ hgt]
    refine le_csInf (Set.Nonempty.image _ ⟨1 / 2, by norm_num⟩) ?_
    rintro _ ⟨p, -, rfl⟩; dsimp only
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
    exact convex_const_on_Icc_min hf_cvx hover hconst p
  exact hle_emp.trans (empExponent_le_optExponent hε hθ
    (isProbDist_binaryPrior (by norm_num) (by norm_num)))

private lemma optExponent_two_of_linear_overlap {ε : ℝ} (hε : 0 < ε)
    {θ : Fin 2 → ℝ} (hθ : θ ∈ paramSpace 2) (hgt : θ 1 < θ 0)
    (hover : gMinus ε (θ 1) < gPlus ε (θ 0))
    (hlo : gMinus ε (θ 1) ≤
      (-Real.log (1 - θ 0 * (1 - Real.exp (-ε))) -
        (-Real.log (1 + θ 1 * (Real.exp ε - 1)))) / (2 * ε))
    (hhi : (-Real.log (1 - θ 0 * (1 - Real.exp (-ε))) -
        (-Real.log (1 + θ 1 * (Real.exp ε - 1)))) / (2 * ε) ≤ gPlus ε (θ 0)) :
    optExponent ε θ =
      (1 / 2) * (-Real.log (1 - θ 0 * (1 - Real.exp (-ε))) -
        Real.log (1 + θ 1 * (Real.exp ε - 1))) := by
  refine le_antisymm ?_ (half_sum_le_optExponent_of_gMinus_lt_gPlus hε.le hθ hgt hover)
  have hθ0 := mem_paramSpace_iff.mp hθ 0; have hθ1 := mem_paramSpace_iff.mp hθ 1
  let C₀ := -Real.log (1 - θ 0 * (1 - Real.exp (-ε)))
  let C₁ := -Real.log (1 + θ 1 * (Real.exp ε - 1))
  let p_star := (C₀ - C₁) / (2 * ε)
  have hp_mem : p_star ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨(gMinus_mem_Ioo hε.le hθ1).1.trans_le hlo, hhi.trans_lt (gPlus_mem_Ioo hε.le hθ0).2⟩
  have hd0 : bernoulliDiv ε p_star (θ 0) = (1 / 2) * (C₀ + C₁) := by
    rw [bernoulliDiv_of_le_gPlus hε.le hθ0 hhi]; dsimp only [C₀, C₁, p_star]
    field_simp [hε.ne']; ring
  have hd1 : bernoulliDiv ε p_star (θ 1) = (1 / 2) * (C₀ + C₁) := by
    rw [bernoulliDiv_of_gMinus_le hε.le hθ1 hlo]; dsimp only [C₀, C₁, p_star]
    field_simp [hε.ne']; ring
  rw [optExponent_two_of_gt hε.le hθ hgt]
  refine csSup_le (Set.Nonempty.image _ ⟨1 / 2, by norm_num⟩) ?_
  rintro _ ⟨w, hw, rfl⟩
  refine (csInf_le (bddBelow_two_tie_set hε.le hw hθ) ⟨p_star, hp_mem, rfl⟩).trans_eq ?_
  dsimp only [C₀, C₁] at hd0 hd1 ⊢; rw [hd0, hd1]; ring

/-- First two-arm comparison instance $\theta_1 = (19 / 20, 17 / 20)$ for $\varepsilon = 1 / 2$. -/
noncomputable def example1Theta1 : Fin 2 → ℝ := ![19 / 20, 17 / 20]

/-- Second two-arm comparison instance $\theta_2 = (11 / 20, 9 / 20)$ for $\varepsilon = 1 / 2$. -/
noncomputable def example1Theta2 : Fin 2 → ℝ := ![11 / 20, 9 / 20]

/-- Gap-based complexity $H(\theta_1) = 240$ at $\varepsilon = 1 / 2$ for `example1Theta1`. -/
theorem chenHardness_example1Theta1 : chenHardness 2 (1 / 2) example1Theta1 = 240 := by
  rw [example1Theta1, chenHardness_two_of_gt _ (by norm_num)]; norm_num

/-- Gap-based complexity $H(\theta_2) = 240$ at $\varepsilon = 1 / 2$ for `example1Theta2`. -/
theorem chenHardness_example1Theta2 : chenHardness 2 (1 / 2) example1Theta2 = 240 := by
  rw [example1Theta2, chenHardness_two_of_gt _ (by norm_num)]; norm_num

/-- At $\varepsilon = 1 / 2$, `example1Theta2` and `example1Theta1` satisfy
$\tau^*(\theta_2) < \tau^*(\theta_1)$ despite $H(\theta_1) = H(\theta_2) = 240$. -/
theorem optExponent_example1_lt :
    optExponent (1 / 2) example1Theta2 < optExponent (1 / 2) example1Theta1 := by
  have hθ₁ : example1Theta1 ∈ paramSpace 2 :=
    mem_paramSpace_iff.mpr fun a ↦ by fin_cases a <;> simp [example1Theta1] <;> norm_num
  have hθ₂ : example1Theta2 ∈ paramSpace 2 :=
    mem_paramSpace_iff.mpr fun a ↦ by fin_cases a <;> simp [example1Theta2] <;> norm_num
  have hup : optExponent (1 / 2) example1Theta2 ≤ 1 / 198 := by
    rw [optExponent_two_of_gt (by norm_num) hθ₂ (by simp [example1Theta2]; norm_num)]
    refine csSup_le (Set.Nonempty.image _ ⟨1 / 2, by norm_num⟩) ?_
    rintro _ ⟨w, hw, rfl⟩
    refine (csInf_le (bddBelow_two_tie_set (by norm_num) hw hθ₂)
      ⟨1 / 2, by norm_num, rfl⟩).trans ?_; dsimp only
    have hkl_half : ∀ a : Fin 2, bernoulliDiv (1 / 2) (1 / 2) (example1Theta2 a) ≤ 1 / 198 :=
      fun a ↦ (bernoulliDiv_le_binaryKLDiv (by norm_num) (by norm_num)
        (mem_paramSpace_iff.mp hθ₂ a)).trans <| by
          fin_cases a
          · simp only [example1Theta2, binaryKLDiv_def]; norm_num
            have hmul : (1 / 2 : ℝ) * Real.log (10 / 11) + (1 / 2) * Real.log (10 / 9) =
                (1 / 2) * Real.log (100 / 99) := by
              rw [← mul_add, ← Real.log_mul (by norm_num) (by norm_num)]; norm_num
            linarith [hmul, Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 100 / 99)]
          · simp only [example1Theta2, binaryKLDiv_def]; norm_num
            have hmul : (1 / 2 : ℝ) * Real.log (10 / 9) + (1 / 2) * Real.log (10 / 11) =
                (1 / 2) * Real.log (100 / 99) := by
              rw [← mul_add, ← Real.log_mul (by norm_num) (by norm_num)]; norm_num
            linarith [hmul, Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 100 / 99)]
    nlinarith [hw.1, hw.2, hkl_half 0, hkl_half 1]
  have hexp_pos : (0 : ℝ) < Real.exp (1 / 2) := Real.exp_pos _
  have hexp_hi : Real.exp (1 / 2) ≤ (8 / 7) ^ 4 := by
    have h1 : 7 / 8 ≤ Real.exp (-(1 / 8)) := by linarith [Real.add_one_le_exp (-1 / 8 : ℝ)]
    rw [Real.exp_neg] at h1
    have h2 : Real.exp (1 / 8) ≤ 8 / 7 := by simpa using inv_anti₀ (by norm_num) h1
    exact (show (Real.exp (1 / 8)) ^ 4 = Real.exp (1 / 2) by rw [← Real.exp_nat_mul]; norm_num) ▸
      pow_le_pow_left₀ (Real.exp_pos _).le h2 4
  have hexp_neg_hi : Real.exp (-1 / 2) ≤ (8 / 9) ^ 4 := by
    have h1 : 9 / 8 ≤ Real.exp (1 / 8) := by linarith [Real.add_one_le_exp (1 / 8 : ℝ)]
    have h2 : Real.exp (-1 / 8) ≤ 8 / 9 := by
      rw [show (-1 / 8 : ℝ) = -(1 / 8) by ring, Real.exp_neg]
      simpa using inv_anti₀ (by norm_num) h1
    exact (show (Real.exp (-1 / 8)) ^ 4 = Real.exp (-1 / 2) by rw [← Real.exp_nat_mul]; norm_num) ▸
      pow_le_pow_left₀ (Real.exp_pos _).le h2 4
  have hover : gMinus (1 / 2) (example1Theta1 1) < gPlus (1 / 2) (example1Theta1 0) := by
    simp only [example1Theta1, Matrix.cons_val_zero, Matrix.cons_val_one, gMinus_def, gPlus_def]
    have hden1 : (0 : ℝ) < 1 + 17 / 20 * (Real.exp (1 / 2) - 1) := by linarith [hexp_pos]
    have hden2 : (0 : ℝ) < Real.exp (1 / 2) * (1 - 19 / 20) + 19 / 20 := by linarith [hexp_pos]
    rw [div_lt_div_iff₀ hden1 hden2]
    nlinarith [mul_le_mul hexp_hi hexp_hi hexp_pos.le (by positivity)]
  have hbase := half_sum_le_optExponent_of_gMinus_lt_gPlus (by norm_num : (0 : ℝ) ≤ 1 / 2) hθ₁
    (by simp [example1Theta1]; norm_num) hover
  have hlo : (1 / 100 : ℝ) ≤ optExponent (1 / 2) example1Theta1 := by
    refine le_trans ?_ hbase
    simp only [example1Theta1, Matrix.cons_val_zero, Matrix.cons_val_one,
      show -(1 / 2 : ℝ) = -1 / 2 by ring]
    have hpos1 : (0 : ℝ) < 1 - 19 / 20 * (1 - Real.exp (-1 / 2)) := by
      nlinarith [Real.exp_pos (-1 / 2)]
    have hpos2 : (0 : ℝ) < 1 + 17 / 20 * (Real.exp (1 / 2) - 1) := by nlinarith [hexp_pos]
    have hprod_le : (1 - 19 / 20 * (1 - Real.exp (-1 / 2))) *
        (1 + 17 / 20 * (Real.exp (1 / 2) - 1)) ≤ 49 / 50 := by
      have hid : (1 - 19 / 20 * (1 - Real.exp (-1 / 2))) *
          (1 + 17 / 20 * (Real.exp (1 / 2) - 1)) =
            (326 + 17 * Real.exp (1 / 2) + 57 * Real.exp (-1 / 2)) / 400 := by
        have hmul_one : Real.exp (-1 / 2) * Real.exp (1 / 2) = 1 := by
          rw [← Real.exp_add]; norm_num
        linear_combination (323 / 400 : ℝ) * hmul_one
      rw [hid]; linarith [hexp_hi, hexp_neg_hi]
    have hlog_prod : Real.log ((1 - 19 / 20 * (1 - Real.exp (-1 / 2))) *
        (1 + 17 / 20 * (Real.exp (1 / 2) - 1))) ≤ -1 / 50 :=
      (Real.log_le_log (mul_pos hpos1 hpos2) hprod_le).trans
        ((Real.log_le_sub_one_of_pos (by norm_num)).trans_eq (by norm_num))
    rw [Real.log_mul hpos1.ne' hpos2.ne'] at hlog_prod; linarith
  linarith

/-- Two-arm instances `example1Theta1` and `example1Theta2` share identical gap-based complexity
$H = 240$ at $\varepsilon = 1 / 2$ while having strictly distinct optimal fixed-budget exponents
$\tau^*(\theta_2) < \tau^*(\theta_1)$. -/
theorem comparison_example1 :
    chenHardness 2 (1 / 2) example1Theta1 = 240 ∧
    chenHardness 2 (1 / 2) example1Theta2 = 240 ∧
    optExponent (1 / 2) example1Theta2 < optExponent (1 / 2) example1Theta1 :=
  ⟨chenHardness_example1Theta1, chenHardness_example1Theta2, optExponent_example1_lt⟩

/-- First two-arm comparison instance $\theta_1 = (8 / 9, 1 / 5)$ for $\varepsilon = \log 2$. -/
noncomputable def example2Theta1 : Fin 2 → ℝ := ![8 / 9, 1 / 5]

/-- Second two-arm comparison instance $\theta_2 = (46 / 63, 1 / 20)$ for $\varepsilon = \log 2$. -/
noncomputable def example2Theta2 : Fin 2 → ℝ := ![46 / 63, 1 / 20]

/-- Optimal exponent $\tau^*(\theta_1) = \frac{1}{2}\log\frac{3}{2}$ at $\varepsilon = \log 2$ for
`example2Theta1`. -/
theorem optExponent_example2Theta1 :
    optExponent (Real.log 2) example2Theta1 = (1 / 2) * Real.log (3 / 2) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hexp2 : Real.exp (Real.log 2) = 2 := Real.exp_log (by norm_num)
  have hexp_neg2 : Real.exp (-Real.log 2) = 1 / 2 := by rw [Real.exp_neg, hexp2]; norm_num
  have hθ : example2Theta1 ∈ paramSpace 2 :=
    mem_paramSpace_iff.mpr fun a ↦ by fin_cases a <;> simp [example2Theta1] <;> norm_num
  have hgM : gMinus (Real.log 2) (example2Theta1 1) = 1 / 3 := by
    simp [example2Theta1, gMinus_def, hexp2]; norm_num
  have hgP : gPlus (Real.log 2) (example2Theta1 0) = 4 / 5 := by
    simp [example2Theta1, gPlus_def, hexp2]; norm_num
  have hdiff : -Real.log (1 - example2Theta1 0 * (1 - Real.exp (-Real.log 2))) -
      (-Real.log (1 + example2Theta1 1 * (Real.exp (Real.log 2) - 1))) =
        Real.log (54 / 25) := by
    simp only [example2Theta1, Matrix.cons_val_zero, Matrix.cons_val_one, hexp2, hexp_neg2]
    norm_num
    rw [show -Real.log (5 / 9) + Real.log (6 / 5) = Real.log (6 / 5) - Real.log (5 / 9) by ring,
      ← Real.log_div (by norm_num) (by norm_num)]; norm_num
  have hlo : gMinus (Real.log 2) (example2Theta1 1) ≤
      (-Real.log (1 - example2Theta1 0 * (1 - Real.exp (-Real.log 2))) -
        (-Real.log (1 + example2Theta1 1 * (Real.exp (Real.log 2) - 1)))) /
          (2 * Real.log 2) := by
    rw [hgM, hdiff, le_div_iff₀ (by positivity)]
    have hpow := Real.log_le_log (by norm_num) (by norm_num : ((2 : ℝ) ^ 2) ≤ (54 / 25 : ℝ) ^ 3)
    simp only [Real.log_pow] at hpow; linarith
  have hhi : (-Real.log (1 - example2Theta1 0 * (1 - Real.exp (-Real.log 2))) -
        (-Real.log (1 + example2Theta1 1 * (Real.exp (Real.log 2) - 1)))) /
          (2 * Real.log 2) ≤ gPlus (Real.log 2) (example2Theta1 0) := by
    rw [hgP, hdiff, div_le_iff₀ (by positivity)]
    have hpow := Real.log_le_log (by norm_num) (by norm_num : ((54 / 25 : ℝ) ^ 5) ≤ (2 : ℝ) ^ 8)
    simp only [Real.log_pow] at hpow; linarith
  rw [optExponent_two_of_linear_overlap hlog2 hθ (by simp [example2Theta1]; norm_num)
    (by rw [hgM, hgP]; norm_num) hlo hhi]
  simp only [example2Theta1, Matrix.cons_val_zero, Matrix.cons_val_one, hexp2, hexp_neg2]; norm_num
  have : -(Real.log (5 / 9) + Real.log (6 / 5)) = Real.log (3 / 2) := by
    rw [← Real.log_mul (by norm_num) (by norm_num), ← Real.log_inv]; norm_num
  linarith

/-- Optimal exponent $\tau^*(\theta_2) = \frac{1}{2}\log\frac{3}{2}$ at $\varepsilon = \log 2$ for
`example2Theta2`. -/
theorem optExponent_example2Theta2 :
    optExponent (Real.log 2) example2Theta2 = (1 / 2) * Real.log (3 / 2) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hexp2 : Real.exp (Real.log 2) = 2 := Real.exp_log (by norm_num)
  have hexp_neg2 : Real.exp (-Real.log 2) = 1 / 2 := by rw [Real.exp_neg, hexp2]; norm_num
  have hθ : example2Theta2 ∈ paramSpace 2 :=
    mem_paramSpace_iff.mpr fun a ↦ by fin_cases a <;> simp [example2Theta2] <;> norm_num
  have hgM : gMinus (Real.log 2) (example2Theta2 1) = 2 / 21 := by
    simp [example2Theta2, gMinus_def, hexp2]; norm_num
  have hgP : gPlus (Real.log 2) (example2Theta2 0) = 23 / 40 := by
    simp [example2Theta2, gPlus_def, hexp2]; norm_num
  have hdiff : -Real.log (1 - example2Theta2 0 * (1 - Real.exp (-Real.log 2))) -
      (-Real.log (1 + example2Theta2 1 * (Real.exp (Real.log 2) - 1))) =
        Real.log (1323 / 800) := by
    simp only [example2Theta2, Matrix.cons_val_zero, Matrix.cons_val_one, hexp2, hexp_neg2]
    norm_num
    rw [show -Real.log (40 / 63) + Real.log (21 / 20) =
      Real.log (21 / 20) - Real.log (40 / 63) by ring,
      ← Real.log_div (by norm_num) (by norm_num)]; norm_num
  have hlo : gMinus (Real.log 2) (example2Theta2 1) ≤
      (-Real.log (1 - example2Theta2 0 * (1 - Real.exp (-Real.log 2))) -
        (-Real.log (1 + example2Theta2 1 * (Real.exp (Real.log 2) - 1)))) /
          (2 * Real.log 2) := by
    rw [hgM, hdiff, le_div_iff₀ (by positivity)]
    have hpow := Real.log_le_log (by norm_num)
      (by norm_num : ((2 : ℝ) ^ 4) ≤ (1323 / 800 : ℝ) ^ 21)
    simp only [Real.log_pow] at hpow; linarith
  have hhi : (-Real.log (1 - example2Theta2 0 * (1 - Real.exp (-Real.log 2))) -
        (-Real.log (1 + example2Theta2 1 * (Real.exp (Real.log 2) - 1)))) /
          (2 * Real.log 2) ≤ gPlus (Real.log 2) (example2Theta2 0) := by
    rw [hgP, hdiff, div_le_iff₀ (by positivity)]
    have hpow := Real.log_le_log (by norm_num)
      (by norm_num : ((1323 / 800 : ℝ) ^ 20) ≤ (2 : ℝ) ^ 23)
    simp only [Real.log_pow] at hpow; linarith
  rw [optExponent_two_of_linear_overlap hlog2 hθ (by simp [example2Theta2]; norm_num)
    (by rw [hgM, hgP]; norm_num) hlo hhi]
  simp only [example2Theta2, Matrix.cons_val_zero, Matrix.cons_val_one, hexp2, hexp_neg2]; norm_num
  have : -(Real.log (40 / 63) + Real.log (21 / 20)) = Real.log (3 / 2) := by
    rw [← Real.log_mul (by norm_num) (by norm_num), ← Real.log_inv]; norm_num
  linarith

/-- Gap-based complexity $H(\theta_1) = \frac{4050}{961} + \frac{90}{31 \log 2}$ at
$\varepsilon = \log 2$ for `example2Theta1`. -/
theorem chenHardness_example2Theta1 :
    chenHardness 2 (Real.log 2) example2Theta1 = 4050 / 961 + 90 / (31 * Real.log 2) := by
  rw [example2Theta1, chenHardness_two_of_gt _ (by norm_num)]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring

/-- Gap-based complexity $H(\theta_2) = \frac{3175200}{734449} + \frac{2520}{857 \log 2}$ at
$\varepsilon = \log 2$ for `example2Theta2`. -/
theorem chenHardness_example2Theta2 :
    chenHardness 2 (Real.log 2) example2Theta2 =
      3175200 / 734449 + 2520 / (857 * Real.log 2) := by
  rw [example2Theta2, chenHardness_two_of_gt _ (by norm_num)]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring

/-- Strict inequality $H(\theta_1) < H(\theta_2)$ at $\varepsilon = \log 2$ between
`example2Theta1` and `example2Theta2`. -/
theorem chenHardness_example2_lt :
    chenHardness 2 (Real.log 2) example2Theta1 < chenHardness 2 (Real.log 2) example2Theta2 := by
  rw [chenHardness_example2Theta1, chenHardness_example2Theta2]
  have h1 : (4050 : ℝ) / 961 < 3175200 / 734449 := by norm_num
  have h2 : 90 / (31 * Real.log 2) < 2520 / (857 * Real.log 2) := by
    rw [div_mul_eq_div_div, div_mul_eq_div_div]
    exact div_lt_div_of_pos_right (by norm_num) (Real.log_pos (by norm_num))
  linarith

/-- Two-arm instances `example2Theta1` and `example2Theta2` share identical optimal error exponents
$\tau^*(\theta_1) = \tau^*(\theta_2) = \frac{1}{2}\log\frac{3}{2}$ at $\varepsilon = \log 2$ while
having strictly distinct gap-based complexities $H(\theta_1) < H(\theta_2)$. -/
theorem comparison_example2 :
    optExponent (Real.log 2) example2Theta1 = (1 / 2) * Real.log (3 / 2) ∧
    optExponent (Real.log 2) example2Theta2 = (1 / 2) * Real.log (3 / 2) ∧
    chenHardness 2 (Real.log 2) example2Theta1 = 4050 / 961 + 90 / (31 * Real.log 2) ∧
    chenHardness 2 (Real.log 2) example2Theta2 =
      3175200 / 734449 + 2520 / (857 * Real.log 2) ∧
    chenHardness 2 (Real.log 2) example2Theta1 < chenHardness 2 (Real.log 2) example2Theta2 :=
  ⟨optExponent_example2Theta1, optExponent_example2Theta2, chenHardness_example2Theta1,
    chenHardness_example2Theta2, chenHardness_example2_lt⟩

end Papers.arxiv_2610_04600
