module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Chen, Shun Watanabe, Lei Yu, "On The
   Most Discriminative Boolean Functions for Correlated Sources", arXiv:2607.28162 (v1),
   https://arxiv.org/abs/2607.28162v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.BooleanFunction.CorrelatedSources.Basic
public import PaperLib.Analysis.BooleanFunction.Junta

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.InformationTheory.KullbackLeibler.Finite

/-!
# One-Function Kullback–Leibler Divergence and Three-Bit Counterexamples

Formalization of Section 6 (`\section{Discussion}`) of Jun Chen, Shun Watanabe, and Lei Yu,
*On The Most Discriminative Boolean Functions for Correlated Sources* (`arXiv:2607.28162v1`),
analyzing the one-function output Kullback–Leibler divergence
$D(P_{f(X^n) Y^n, \rho_0} \| P_{f(X^n) Y^n, \rho_1})$ on canonical correlated Boolean source
carriers under standard Lean axioms:

1. **Exact one-function divergence formula**: for every Boolean-valued
   $f : (\mathrm{Fin}\,n \to \mathrm{Bool}) \to \{\pm 1\}$ and $\rho_0, \rho_1 \in [-1, 1]$,
   $D(P_{f(X^n) Y^n, \rho_0} \| P_{f(X^n) Y^n, \rho_1}) = 2^{-n} \sum_{y \in \{0, 1\}^n}
   d_{\mathrm{KL}}\!\bigl(\frac{1 + T_{\rho_0} f(y)}{2} \,\big\|\,
   \frac{1 + T_{\rho_1} f(y)}{2}\bigr)$.
2. **Exact level-$k$ evaluation**: when $f$ is Boolean-valued and homogeneous of Walsh–Fourier
   level $k \ge 1$, every fiber $y \in \{0, 1\}^n$ contributes
   $d_{\mathrm{KL}}\!\bigl(\frac{1 + \rho_0^k}{2} \,\big\|\, \frac{1 + \rho_1^k}{2}\bigr)$.
3. **Three-variable majority closed form and explicit regime separations**: exact evaluation of
   $D(P_{\mathrm{Maj}_3(X^3) Y^3, \rho_0} \| P_{\mathrm{Maj}_3(X^3) Y^3, \rho_1})$ and certified
   strict inequalities showing that $\mathrm{Maj}_3$ strictly outperforms all level-$k$ Boolean
   functions at $(\rho_0, \rho_1) = (3/10, 19/20)$ and $(19/20, -19/20)$, while level-$2$ parity
   strictly outperforms $\mathrm{Maj}_3$ and all level-$1$ and level-$3$ Boolean functions at
   $(\rho_0, \rho_1) = (2/5, 19/20)$.

## Main declarations

- `Papers.arxiv_2607_28162.half_one_add_noiseOp_mem_unitInterval`
- `Papers.arxiv_2607_28162.klDiv_oneFunJointMeasure_eq`
- `Papers.arxiv_2607_28162.toReal_klDiv_oneFunJointMeasure_eq`
- `Papers.arxiv_2607_28162.half_one_add_pow_mem_unitInterval_oneFun`
- `Papers.arxiv_2607_28162.klDiv_oneFunJointMeasure_of_isLevelK`
- `Papers.arxiv_2607_28162.toReal_klDiv_oneFunJointMeasure_of_isLevelK`
- `Papers.arxiv_2607_28162.fourierCoeff_majThree_empty`
- `Papers.arxiv_2607_28162.noiseOp_majThree`
- `Papers.arxiv_2607_28162.klDiv_oneFunJointMeasure_majThree`
- `Papers.arxiv_2607_28162.toReal_klDiv_oneFunJointMeasure_majThree`
- `Papers.arxiv_2607_28162.majThree_oneFun_gt_levelK_at_three_tenths`
- `Papers.arxiv_2607_28162.majThree_oneFun_gt_levelK_at_opposite_signs`
- `Papers.arxiv_2607_28162.levelTwo_oneFun_gt_majThree_and_levelOne_three_at_four_tenths`

## Source correspondence

- `Most-Discriminative-Function.tex`, Section 6
  (`\label{section:discussion}`, lines 1318–1339): one-function divergence formulation and
  $n = 3$ parameter regimes $(\rho_0, \rho_1) \in \{(0.3, 0.95), (0.95, -0.95), (0.4, 0.95)\}$.

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2607_28162

open MeasureTheory
open scoped BigOperators BooleanFunction ENNReal

open BooleanFunction
open CommunicationComplexity (boolSign_false boolSign_true boolSign_eq_one_or_neg_one)
open InformationTheory (klDiv binaryKL binaryKL_self binaryKL_symm binaryKL_eq_zero_iff
  binaryKL_zero_right binaryKL_one_right binaryKL_of_pos_of_lt_one
  binaryKL_ne_top_of_pos_of_lt_one klDiv_of_not_ac klDiv_of_ac_of_integrable)

local notation "σ" => CommunicationComplexity.boolSign
local notation "Ω[" n "]" => (Fin n → Bool)

private lemma sum_fintype_eq {α M : Type*} [AddCommMonoid M]
    {inst₁ inst₂ : Fintype α} (g : α → M) :
    (@Finset.univ α inst₁).sum g = (@Finset.univ α inst₂).sum g :=
  Finset.sum_bij (fun p _ ↦ p) (fun p _ ↦ @Finset.mem_univ _ inst₂ p)
    (fun _ _ _ _ h ↦ h) (fun b _ ↦ ⟨b, @Finset.mem_univ _ inst₁ b, rfl⟩) (fun _ _ ↦ rfl)

/-! ### Exact One-Function Kullback–Leibler Divergence Formula -/

section OneFunKL

/-- Pointwise membership of $(1 + T_\rho f(y)) / 2$ in $[0, 1]$ for a Boolean-valued function
$f : (\mathrm{Fin}\,n \to \mathrm{Bool}) \to \{\pm 1\}$ and $\rho \in [-1, 1]$. -/
lemma half_one_add_noiseOp_mem_unitInterval {n : ℕ} {f : Ω[n] → ℝ} (hf : IsBoolValued f)
    {ρ : ℝ} (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) (y : Ω[n]) :
    (1 + noiseOp ρ f y) / 2 ∈ unitInterval := by
  have habs_f : (fun x : Ω[n] ↦ |f x|) = fun _ ↦ 1 := funext fun x ↦ by
    rcases hf x with hx | hx <;> simp [hx]
  have hb : |noiseOp ρ f y| ≤ 1 :=
    (abs_noiseOp_le (abs_le.mpr hρ) f y).trans_eq (by rw [habs_f, noiseOp_const])
  obtain ⟨h1, h2⟩ := abs_le.mp hb
  exact ⟨by linarith, by linarith⟩

private lemma oneFunJointMeasure_ac_of_real_singleton {n : ℕ} {f : Ω[n] → ℝ} (hf : IsBoolValued f)
    {ρ₀ ρ₁ : ℝ} (hρ₀ : ρ₀ ∈ Set.Icc (-1 : ℝ) 1) (hρ₁ : ρ₁ ∈ Set.Icc (-1 : ℝ) 1)
    (h01 : ∀ (u : Bool) (y : Ω[n]),
      (oneFunJointMeasure f ρ₁ hρ₁).real {(σ u, y)} = 0 →
        (oneFunJointMeasure f ρ₀ hρ₀).real {(σ u, y)} = 0) :
    oneFunJointMeasure f ρ₀ hρ₀ ≪ oneFunJointMeasure f ρ₁ hρ₁ := by
  classical
  refine Measure.AbsolutelyContinuous.mk fun s hs h₁ ↦ ?_
  let T : Set (ℝ × Ω[n]) := ⋃ y : Ω[n], ⋃ u : Bool, if (σ u, y) ∈ s then {(σ u, y)} else ∅
  have hsub : s ⊆ T ∪ (s \ T) := fun q hq ↦ by
    by_cases hqT : q ∈ T <;> [exact Or.inl hqT; exact Or.inr ⟨hq, hqT⟩]
  have hdiff : oneFunJointMeasure f ρ₀ hρ₀ (s \ T) = 0 := by
    have hmsT : MeasurableSet T :=
      MeasurableSet.iUnion fun y ↦ MeasurableSet.iUnion fun u ↦ by
        split_ifs <;> [exact measurableSet_singleton _; exact MeasurableSet.empty]
    rw [oneFunJointMeasure_def, Measure.map_apply (measurable_of_finite _) (hs.diff hmsT)]
    have hemp : (fun p : Ω[n] × Ω[n] ↦ (f p.1, p.2)) ⁻¹' (s \ T) = ∅ := by
      ext ⟨x, y⟩
      simp only [Set.mem_preimage, Set.mem_sdiff, Set.mem_empty_iff_false, iff_false, not_and]
      intro hmem hnot
      apply hnot
      rcases hf x with hx | hx
      · refine Set.mem_iUnion₂.mpr ⟨y, false, ?_⟩
        rw [boolSign_false, ← hx, ite_eq_left hmem]
        exact Set.mem_singleton _
      · refine Set.mem_iUnion₂.mpr ⟨y, true, ?_⟩
        rw [boolSign_true, ← hx, ite_eq_left hmem]
        exact Set.mem_singleton _
    rw [hemp, measure_empty]
  have hT : oneFunJointMeasure f ρ₀ hρ₀ T = 0 := by
    refine measure_iUnion_null fun y ↦ measure_iUnion_null fun u ↦ ?_
    split_ifs with hus
    · have h1_zero : oneFunJointMeasure f ρ₁ hρ₁ {(σ u, y)} = 0 :=
        measure_mono_null (Set.singleton_subset_iff.mpr hus) h₁
      have hr0 := h01 u y (by simp [Measure.real, h1_zero])
      rw [Measure.real, ENNReal.toReal_eq_zero_iff] at hr0
      exact hr0.resolve_right (measure_ne_top _ _)
    · exact measure_empty
  exact measure_mono_null hsub (measure_union_null hT hdiff)

private lemma integral_oneFunJointMeasure_of_boolValued {n : ℕ} {f : Ω[n] → ℝ}
    (hf : IsBoolValued f) {ρ : ℝ} (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1)
    {F : ℝ × Ω[n] → ℝ} (hF : Measurable F) :
    ∫ q, F q ∂(oneFunJointMeasure f ρ hρ) =
      ∑ y : Ω[n], ∑ u : Bool, (oneFunJointMeasure f ρ hρ).real {(σ u, y)} * F (σ u, y) := by
  classical
  conv_lhs => rw [oneFunJointMeasure_def]
  rw [integral_map (measurable_of_finite _).aemeasurable hF.aestronglyMeasurable,
    integral_fintype Integrable.of_finite, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hsing : ∀ u : Bool, (oneFunJointMeasure f ρ hρ).real {(σ u, y)} =
      ∑ x : Ω[n], if f x = σ u then (correlatedSourceMeasure (Fin n) ρ hρ).real {(x, y)} else 0 :=
    fun u ↦ by
      rw [oneFunJointMeasure_def, map_measureReal_apply (measurable_of_finite _)
        (measurableSet_singleton _), correlatedSourceMeasure_real_eq_sum, Fintype.sum_prod_type]
      simp_rw [Set.indicator_apply, Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.sum_eq_single y (fun z _ hzy ↦ ite_eq_right fun h ↦ hzy h.2)
        (fun hy ↦ absurd (Finset.mem_univ y) hy)]
      by_cases hx : f x = σ u <;> simp [hx]
  rw [Fintype.sum_bool, hsing true, hsing false, Finset.sum_mul, Finset.sum_mul,
    ← Finset.sum_add_distrib]
  have h1m1 : (1 : ℝ) ≠ -1 := by norm_num
  have hm11 : (-1 : ℝ) ≠ 1 := by norm_num
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp only [smul_eq_mul]
  rcases hf x with hx | hx <;> rw [hx, boolSign_false, boolSign_true]
  · rw [ite_eq_right h1m1, ite_eq_left rfl]; ring
  · rw [ite_eq_left rfl, ite_eq_right hm11]; ring

private lemma binaryKL_real_formula_nonneg (p : unitInterval) {q : unitInterval}
    (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1) :
    0 ≤ (p : ℝ) * Real.log ((p : ℝ) / q) +
      (1 - (p : ℝ)) * Real.log ((1 - (p : ℝ)) / (1 - q)) := by
  by_contra hlt
  push Not at hlt
  have h0 : binaryKL p q = 0 := by
    rw [binaryKL_of_pos_of_lt_one p hq0 hq1]
    exact ENNReal.ofReal_of_nonpos hlt.le
  obtain rfl : p = q := binaryKL_eq_zero_iff.mp h0
  have hself : (p : ℝ) * Real.log ((p : ℝ) / p) +
      (1 - (p : ℝ)) * Real.log ((1 - (p : ℝ)) / (1 - p)) = 0 := by
    rw [div_self hq0.ne', div_self (by linarith : 1 - (p : ℝ) ≠ 0), Real.log_one]; ring
  linarith

private lemma oneFun_real_singleton_ite {n : ℕ} {f : Ω[n] → ℝ} (hf : IsBoolValued f)
    {ρ : ℝ} (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) (u : Bool) (y : Ω[n]) :
    (oneFunJointMeasure f ρ hρ).real {(σ u, y)} =
      ((2 : ℝ) ^ n)⁻¹ *
        (if u then 1 - (1 + noiseOp ρ f y) / 2 else (1 + noiseOp ρ f y) / 2) := by
  have hr := oneFunJointMeasure_real_singleton hf ρ hρ u y
  rw [Fintype.card_fin] at hr
  cases u <;> simp only [boolSign_false, boolSign_true, Bool.false_eq_true, ↓reduceIte] at hr ⊢ <;>
    (rw [hr]; ring)

/-- **Exact One-Function Kullback–Leibler Divergence Formula**: for any Boolean-valued
$f : (\mathrm{Fin}\,n \to \mathrm{Bool}) \to \{\pm 1\}$ and $\rho_0, \rho_1 \in [-1, 1]$,
$D(P_{f(X^n) Y^n, \rho_0} \| P_{f(X^n) Y^n, \rho_1}) = 2^{-n} \sum_{y \in \{0, 1\}^n}
d_{\mathrm{KL}}\!\bigl(\frac{1 + T_{\rho_0} f(y)}{2} \,\big\|\,
\frac{1 + T_{\rho_1} f(y)}{2}\bigr)$. -/
theorem klDiv_oneFunJointMeasure_eq {n : ℕ} {f : Ω[n] → ℝ} (hf : IsBoolValued f)
    {ρ₀ ρ₁ : ℝ} (hρ₀ : ρ₀ ∈ Set.Icc (-1 : ℝ) 1) (hρ₁ : ρ₁ ∈ Set.Icc (-1 : ℝ) 1) :
    klDiv (oneFunJointMeasure f ρ₀ hρ₀) (oneFunJointMeasure f ρ₁ hρ₁) =
      ∑ y : Ω[n], ENNReal.ofReal ((2 : ℝ) ^ n)⁻¹ *
        binaryKL ⟨(1 + noiseOp ρ₀ f y) / 2, half_one_add_noiseOp_mem_unitInterval hf hρ₀ y⟩
          ⟨(1 + noiseOp ρ₁ f y) / 2, half_one_add_noiseOp_mem_unitInterval hf hρ₁ y⟩ := by
  let μ₀ := oneFunJointMeasure f ρ₀ hρ₀
  let μ₁ := oneFunJointMeasure f ρ₁ hρ₁
  let p₀ : Ω[n] → unitInterval :=
    fun y ↦ ⟨(1 + noiseOp ρ₀ f y) / 2, half_one_add_noiseOp_mem_unitInterval hf hρ₀ y⟩
  let p₁ : Ω[n] → unitInterval :=
    fun y ↦ ⟨(1 + noiseOp ρ₁ f y) / 2, half_one_add_noiseOp_mem_unitInterval hf hρ₁ y⟩
  have hw_pos : 0 < ((2 : ℝ) ^ n)⁻¹ := by positivity
  by_cases hsing : ∃ (u : Bool) (y : Ω[n]), μ₁.real {(σ u, y)} = 0 ∧ μ₀.real {(σ u, y)} ≠ 0
  · obtain ⟨u, y, h1_0, h0_ne⟩ := hsing
    have hlhs : klDiv μ₀ μ₁ = ⊤ := klDiv_of_not_ac fun hac ↦ h0_ne (by
      rw [Measure.real, ENNReal.toReal_eq_zero_iff] at h1_0 ⊢
      exact Or.inl (hac (h1_0.resolve_right (measure_ne_top _ _))))
    have hbk_top : binaryKL (p₀ y) (p₁ y) = ⊤ := by
      have hr1 : ((2 : ℝ) ^ n)⁻¹ * (if u then 1 - (p₁ y : ℝ) else (p₁ y : ℝ)) = 0 :=
        (oneFun_real_singleton_ite hf hρ₁ u y).symm.trans h1_0
      have hr0 : ((2 : ℝ) ^ n)⁻¹ * (if u then 1 - (p₀ y : ℝ) else (p₀ y : ℝ)) ≠ 0 :=
        fun hz ↦ h0_ne ((oneFun_real_singleton_ite hf hρ₀ u y).trans hz)
      cases u
      · rw [ite_eq_right Bool.false_ne_true] at hr1 hr0
        have hp1_z : p₁ y = 0 := Subtype.ext (by change (p₁ y : ℝ) = 0; nlinarith)
        have hp0_nz : p₀ y ≠ 0 := fun h ↦ hr0 (by rw [congrArg Subtype.val h]; simp)
        rw [hp1_z, binaryKL_zero_right, ite_eq_right hp0_nz]
      · rw [ite_eq_left rfl] at hr1 hr0
        have hp1_o : p₁ y = 1 := Subtype.ext (by change (p₁ y : ℝ) = 1; nlinarith)
        have hp0_no : p₀ y ≠ 1 := fun h ↦ hr0 (by rw [congrArg Subtype.val h]; simp)
        rw [hp1_o, binaryKL_one_right, ite_eq_right hp0_no]
    have hterm_top : ENNReal.ofReal ((2 : ℝ) ^ n)⁻¹ * binaryKL (p₀ y) (p₁ y) = ⊤ := by
      rw [hbk_top, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hw_pos).ne']
    refine hlhs.trans (eq_top_iff.mpr ?_).symm
    have hle := Finset.single_le_sum
      (f := fun z : Ω[n] ↦ ENNReal.ofReal ((2 : ℝ) ^ n)⁻¹ * binaryKL (p₀ z) (p₁ z))
      (fun _ _ ↦ zero_le) (Finset.mem_univ y)
    rwa [hterm_top] at hle
  · push Not at hsing
    have hac : μ₀ ≪ μ₁ := oneFunJointMeasure_ac_of_real_singleton hf hρ₀ hρ₁ hsing
    have hint : Integrable (llr μ₀ μ₁) μ₀ := by
      dsimp only [μ₀]
      rw [oneFunJointMeasure_def, integrable_map_measure
        (measurable_llr _ _).aestronglyMeasurable (measurable_of_finite _).aemeasurable]
      exact Integrable.of_finite
    rw [klDiv_of_ac_of_integrable hac hint, probReal_univ, probReal_univ, add_sub_cancel_right,
      integral_oneFunJointMeasure_of_boolValued hf hρ₀ (measurable_llr _ _)]
    have hterm : ∀ y : Ω[n],
        0 ≤ (∑ u : Bool, μ₀.real {(σ u, y)} * llr μ₀ μ₁ (σ u, y)) ∧
        ENNReal.ofReal (∑ u : Bool, μ₀.real {(σ u, y)} * llr μ₀ μ₁ (σ u, y)) =
          ENNReal.ofReal ((2 : ℝ) ^ n)⁻¹ * binaryKL (p₀ y) (p₁ y) := fun y ↦ by
      have hm0 : ∀ u : Bool, μ₀.real {(σ u, y)} =
          ((2 : ℝ) ^ n)⁻¹ * (if u then 1 - (p₀ y : ℝ) else (p₀ y : ℝ)) :=
        fun u ↦ oneFun_real_singleton_ite hf hρ₀ u y
      have hm1 : ∀ u : Bool, μ₁.real {(σ u, y)} =
          ((2 : ℝ) ^ n)⁻¹ * (if u then 1 - (p₁ y : ℝ) else (p₁ y : ℝ)) :=
        fun u ↦ oneFun_real_singleton_ite hf hρ₁ u y
      rcases (unitInterval.nonneg (p₁ y)).eq_or_lt with hp1_0 | hp1_pos
      · have hp1_eq : p₁ y = 0 := Subtype.ext hp1_0.symm
        have hm0_f : μ₀.real {(σ false, y)} = 0 :=
          hsing false y (by rw [hm1 false, ← hp1_0]; simp)
        have hp0_eq : p₀ y = 0 := Subtype.ext (by
          change (p₀ y : ℝ) = 0
          rw [hm0 false, ite_eq_right Bool.false_ne_true] at hm0_f; nlinarith)
        have hm1_t : μ₁.real {(σ true, y)} = ((2 : ℝ) ^ n)⁻¹ := by rw [hm1 true, ← hp1_0]; simp
        have hm0_t : μ₀.real {(σ true, y)} = ((2 : ℝ) ^ n)⁻¹ := by
          rw [hm0 true, show (p₀ y : ℝ) = 0 from congrArg Subtype.val hp0_eq]; simp
        have hne_t : μ₁ {(σ true, y)} ≠ 0 := fun hz ↦ by
          rw [Measure.real, hz, ENNReal.toReal_zero] at hm1_t; linarith
        rw [Fintype.sum_bool, Measure.llr_eq_log_real_div_real_singleton μ₀ μ₁ _ hne_t
          (measure_ne_top _ _), hm0_f, hm0_t, hm1_t, div_self hw_pos.ne', Real.log_one,
          mul_zero, zero_mul, add_zero, hp0_eq, hp1_eq, binaryKL_self, mul_zero,
          ENNReal.ofReal_zero]
        exact ⟨le_rfl, rfl⟩
      · rcases (unitInterval.le_one (p₁ y)).eq_or_lt with hp1_1 | hp1_lt
        · have hp1_eq : p₁ y = 1 := Subtype.ext hp1_1
          have hm0_t : μ₀.real {(σ true, y)} = 0 :=
            hsing true y (by rw [hm1 true, hp1_1]; simp)
          have hp0_eq : p₀ y = 1 := Subtype.ext (by
            change (p₀ y : ℝ) = 1; rw [hm0 true, ite_eq_left rfl] at hm0_t; nlinarith)
          have hm1_f : μ₁.real {(σ false, y)} = ((2 : ℝ) ^ n)⁻¹ := by rw [hm1 false, hp1_1]; simp
          have hm0_f : μ₀.real {(σ false, y)} = ((2 : ℝ) ^ n)⁻¹ := by
            rw [hm0 false, show (p₀ y : ℝ) = 1 from congrArg Subtype.val hp0_eq]; simp
          have hne_f : μ₁ {(σ false, y)} ≠ 0 := fun hz ↦ by
            rw [Measure.real, hz, ENNReal.toReal_zero] at hm1_f; linarith
          rw [Fintype.sum_bool, Measure.llr_eq_log_real_div_real_singleton μ₀ μ₁ _ hne_f
            (measure_ne_top _ _), hm0_t, hm0_f, hm1_f, div_self hw_pos.ne', Real.log_one,
            mul_zero, zero_mul, zero_add, hp0_eq, hp1_eq, binaryKL_self, mul_zero,
            ENNReal.ofReal_zero]
          exact ⟨le_rfl, rfl⟩
        · have hne_f : μ₁ {(σ false, y)} ≠ 0 := fun hz ↦ by
            have h := hm1 false
            rw [Measure.real, hz, ENNReal.toReal_zero, ite_eq_right Bool.false_ne_true] at h
            nlinarith
          have hne_t : μ₁ {(σ true, y)} ≠ 0 := fun hz ↦ by
            have h := hm1 true
            rw [Measure.real, hz, ENNReal.toReal_zero, ite_eq_left rfl] at h
            nlinarith
          have hsum_eq : (∑ u : Bool, μ₀.real {(σ u, y)} * llr μ₀ μ₁ (σ u, y)) =
              ((2 : ℝ) ^ n)⁻¹ * ((p₀ y : ℝ) * Real.log ((p₀ y : ℝ) / p₁ y) +
                (1 - (p₀ y : ℝ)) * Real.log ((1 - (p₀ y : ℝ)) / (1 - p₁ y))) := by
            rw [Fintype.sum_bool,
              Measure.llr_eq_log_real_div_real_singleton μ₀ μ₁ _ hne_t (measure_ne_top _ _),
              Measure.llr_eq_log_real_div_real_singleton μ₀ μ₁ _ hne_f (measure_ne_top _ _),
              hm0 true, hm1 true, hm0 false, hm1 false]
            simp only [↓reduceIte, Bool.false_eq_true, mul_div_mul_left _ _ hw_pos.ne']
            ring
          have hnn_in := binaryKL_real_formula_nonneg (p₀ y) hp1_pos hp1_lt
          rw [hsum_eq, ENNReal.ofReal_mul hw_pos.le,
            ← binaryKL_of_pos_of_lt_one (p₀ y) hp1_pos hp1_lt]
          exact ⟨mul_nonneg hw_pos.le hnn_in, rfl⟩
    rw [ENNReal.ofReal_sum_of_nonneg fun y _ ↦ (hterm y).1]
    exact Finset.sum_congr rfl fun y _ ↦ (hterm y).2

private lemma toReal_sum_eq_of_zero_or_top {n : ℕ} (p₀ p₁ : Ω[n] → unitInterval)
    (hb : ∀ y : Ω[n], binaryKL (p₀ y) (p₁ y) = 0 ∨ binaryKL (p₀ y) (p₁ y) = ⊤) :
    (∑ y : Ω[n], ENNReal.ofReal ((2 : ℝ) ^ n)⁻¹ * binaryKL (p₀ y) (p₁ y)).toReal =
      ∑ y : Ω[n], ((2 : ℝ) ^ n)⁻¹ * (binaryKL (p₀ y) (p₁ y)).toReal := by
  have hrhs : (∑ y : Ω[n], ((2 : ℝ) ^ n)⁻¹ * (binaryKL (p₀ y) (p₁ y)).toReal) = 0 :=
    Finset.sum_eq_zero fun y _ ↦ by
      rcases hb y with hz | ht <;> [rw [hz]; rw [ht]] <;> simp
  rw [hrhs]
  by_cases hall : ∀ y : Ω[n], binaryKL (p₀ y) (p₁ y) = 0
  · rw [Finset.sum_eq_zero fun y _ ↦ by rw [hall y, mul_zero], ENNReal.toReal_zero]
  · push Not at hall
    obtain ⟨y, hne⟩ := hall
    have htop : ENNReal.ofReal ((2 : ℝ) ^ n)⁻¹ * binaryKL (p₀ y) (p₁ y) = ⊤ := by
      rw [(hb y).resolve_left hne, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne']
    have hsum_top : (∑ z : Ω[n], ENNReal.ofReal ((2 : ℝ) ^ n)⁻¹ * binaryKL (p₀ z) (p₁ z)) = ⊤ := by
      refine eq_top_iff.mpr ?_
      have hle := Finset.single_le_sum
        (f := fun z : Ω[n] ↦ ENNReal.ofReal ((2 : ℝ) ^ n)⁻¹ * binaryKL (p₀ z) (p₁ z))
        (fun _ _ ↦ zero_le) (Finset.mem_univ y)
      rwa [htop] at hle
    rw [hsum_top, ENNReal.toReal_top]

private lemma noiseOp_eq_one_or_neg_one_of_mem_Ioo {n : ℕ} {f : Ω[n] → ℝ} (hf : IsBoolValued f)
    {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) {y : Ω[n]} :
    (noiseOp ρ f y = 1 → ∀ x : Ω[n], f x = 1) ∧
      (noiseOp ρ f y = -1 → ∀ x : Ω[n], f x = -1) := by
  have hk_pos : ∀ x : Ω[n], 0 < noiseKernel ρ y x := fun x ↦ by
    rw [noiseKernel_def]
    refine Finset.prod_pos fun i _ ↦ ?_
    rcases boolSign_eq_one_or_neg_one (y i) with hy | hy <;>
      rcases boolSign_eq_one_or_neg_one (x i) with hx | hx <;>
      rw [hy, hx] <;> linarith [hρ.1, hρ.2]
  refine ⟨fun h1 x ↦ ?_, fun hm1 x ↦ ?_⟩
  · have hdiff : ∑ z : Ω[n], noiseKernel ρ y z * (1 - f z) = 0 := by
      simp_rw [mul_sub, mul_one]
      rw [Finset.sum_sub_distrib, sum_noiseKernel_right',
        sum_fintype_eq (inst₂ := instFintypeBoolCube), ← noiseOp_eq_sum_noiseKernel, h1, sub_self]
    have hnn : ∀ z ∈ (Finset.univ : Finset Ω[n]), 0 ≤ noiseKernel ρ y z * (1 - f z) :=
      fun z _ ↦ mul_nonneg (hk_pos z).le (by rcases hf z with hz | hz <;> linarith)
    have hz := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hdiff x (Finset.mem_univ x)
    linarith [(mul_eq_zero.mp hz).resolve_left (hk_pos x).ne']
  · have hsum : ∑ z : Ω[n], noiseKernel ρ y z * (1 + f z) = 0 := by
      simp_rw [mul_add, mul_one]
      rw [Finset.sum_add_distrib, sum_noiseKernel_right',
        sum_fintype_eq (inst₂ := instFintypeBoolCube), ← noiseOp_eq_sum_noiseKernel, hm1,
        add_neg_cancel]
    have hnn : ∀ z ∈ (Finset.univ : Finset Ω[n]), 0 ≤ noiseKernel ρ y z * (1 + f z) :=
      fun z _ ↦ mul_nonneg (hk_pos z).le (by rcases hf z with hz | hz <;> linarith)
    have hz := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum x (Finset.mem_univ x)
    linarith [(mul_eq_zero.mp hz).resolve_left (hk_pos x).ne']

/-- Real-valued one-function Kullback–Leibler divergence identity on $\mathrm{Fin}\,n \to
\mathrm{Bool}$ for $\rho_0, \rho_1 \in [-1, 1]$. -/
theorem toReal_klDiv_oneFunJointMeasure_eq {n : ℕ} {f : Ω[n] → ℝ} (hf : IsBoolValued f)
    {ρ₀ ρ₁ : ℝ} (hρ₀ : ρ₀ ∈ Set.Icc (-1 : ℝ) 1) (hρ₁ : ρ₁ ∈ Set.Icc (-1 : ℝ) 1) :
    (klDiv (oneFunJointMeasure f ρ₀ hρ₀) (oneFunJointMeasure f ρ₁ hρ₁)).toReal =
      ∑ y : Ω[n], ((2 : ℝ) ^ n)⁻¹ *
        (binaryKL ⟨(1 + noiseOp ρ₀ f y) / 2, half_one_add_noiseOp_mem_unitInterval hf hρ₀ y⟩
          ⟨(1 + noiseOp ρ₁ f y) / 2, half_one_add_noiseOp_mem_unitInterval hf hρ₁ y⟩).toReal := by
  rw [klDiv_oneFunJointMeasure_eq hf hρ₀ hρ₁]
  let p₀ : Ω[n] → unitInterval :=
    fun y ↦ ⟨(1 + noiseOp ρ₀ f y) / 2, half_one_add_noiseOp_mem_unitInterval hf hρ₀ y⟩
  let p₁ : Ω[n] → unitInterval :=
    fun y ↦ ⟨(1 + noiseOp ρ₁ f y) / 2, half_one_add_noiseOp_mem_unitInterval hf hρ₁ y⟩
  rcases hρ₁.1.eq_or_lt with hρ₁_neg | hρ₁_gt
  · refine toReal_sum_eq_of_zero_or_top p₀ p₁ fun y ↦ ?_
    have hn1 : noiseOp ρ₁ f y = f (antipodal y) := by rw [← hρ₁_neg, noiseOp_neg_one]
    rcases hf (antipodal y) with hfy | hfy
    · rw [show p₁ y = 1 from Subtype.ext (by change (1 + noiseOp ρ₁ f y) / 2 = 1; linarith),
        binaryKL_one_right]
      split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
    · rw [show p₁ y = 0 from Subtype.ext (by change (1 + noiseOp ρ₁ f y) / 2 = 0; linarith),
        binaryKL_zero_right]
      split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
  · rcases hρ₁.2.eq_or_lt with hρ₁_pos | hρ₁_lt
    · refine toReal_sum_eq_of_zero_or_top p₀ p₁ fun y ↦ ?_
      have hn1 : noiseOp ρ₁ f y = f y := by rw [hρ₁_pos, noiseOp_one]
      rcases hf y with hfy | hfy
      · rw [show p₁ y = 1 from Subtype.ext (by change (1 + noiseOp ρ₁ f y) / 2 = 1; linarith),
          binaryKL_one_right]
        split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
      · rw [show p₁ y = 0 from Subtype.ext (by change (1 + noiseOp ρ₁ f y) / 2 = 0; linarith),
          binaryKL_zero_right]
        split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
    · have hfin : ∀ y : Ω[n], binaryKL (p₀ y) (p₁ y) ≠ ⊤ := fun y ↦ by
        rcases (unitInterval.nonneg (p₁ y)).eq_or_lt with hp1_0 | hp1_pos
        · have hn1 : noiseOp ρ₁ f y = -1 := by
            change 0 = (1 + noiseOp ρ₁ f y) / 2 at hp1_0; linarith
          have hall : f = fun _ ↦ -1 :=
            funext ((noiseOp_eq_one_or_neg_one_of_mem_Ioo hf ⟨hρ₁_gt, hρ₁_lt⟩).2 hn1)
          have hp0_eq : p₀ y = 0 := Subtype.ext (by
            change (1 + noiseOp ρ₀ f y) / 2 = 0; rw [hall, noiseOp_const]; norm_num)
          rw [hp0_eq, show p₁ y = 0 from Subtype.ext hp1_0.symm, binaryKL_self]
          exact ENNReal.zero_ne_top
        · rcases (unitInterval.le_one (p₁ y)).eq_or_lt with hp1_1 | hp1_lt
          · have hn1 : noiseOp ρ₁ f y = 1 := by
              change (1 + noiseOp ρ₁ f y) / 2 = 1 at hp1_1; linarith
            have hall : f = fun _ ↦ 1 :=
              funext ((noiseOp_eq_one_or_neg_one_of_mem_Ioo hf ⟨hρ₁_gt, hρ₁_lt⟩).1 hn1)
            have hp0_eq : p₀ y = 1 := Subtype.ext (by
              change (1 + noiseOp ρ₀ f y) / 2 = 1; rw [hall, noiseOp_const]; norm_num)
            rw [hp0_eq, show p₁ y = 1 from Subtype.ext hp1_1, binaryKL_self]
            exact ENNReal.zero_ne_top
          · exact binaryKL_ne_top_of_pos_of_lt_one (p₀ y) hp1_pos hp1_lt
      rw [ENNReal.toReal_sum fun y _ ↦ ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin y)]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]

end OneFunKL

/-! ### Exact Level-$k$ Evaluation for One-Function Divergence -/

section LevelKOneFun

/-- Membership of $(1 + \rho^k) / 2$ in $[0, 1]$ for $\rho \in [-1, 1]$ and $k \in \mathbb{N}$. -/
lemma half_one_add_pow_mem_unitInterval_oneFun {ρ : ℝ} (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) (k : ℕ) :
    (1 + ρ ^ k) / 2 ∈ unitInterval := by
  have hb : |ρ ^ k| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg ρ) (abs_le.mpr hρ)
  obtain ⟨h1, h2⟩ := abs_le.mp hb
  exact ⟨by linarith, by linarith⟩

/-- **Exact Level-$k$ One-Function Divergence**: for any Boolean-valued function
$f : (\mathrm{Fin}\,n \to \mathrm{Bool}) \to \{\pm 1\}$ that is homogeneous of Walsh–Fourier
level $k > 0$ and any $\rho_0, \rho_1 \in [-1, 1]$,
$D(P_{f(X^n) Y^n, \rho_0} \| P_{f(X^n) Y^n, \rho_1}) =
d_{\mathrm{KL}}\!\bigl(\frac{1 + \rho_0^k}{2} \,\big\|\, \frac{1 + \rho_1^k}{2}\bigr)$. -/
theorem klDiv_oneFunJointMeasure_of_isLevelK {n k : ℕ} (hk : 0 < k) {f : Ω[n] → ℝ}
    (hf : IsBoolValued f) (hfk : IsLevelK k f)
    {ρ₀ ρ₁ : ℝ} (hρ₀ : ρ₀ ∈ Set.Icc (-1 : ℝ) 1) (hρ₁ : ρ₁ ∈ Set.Icc (-1 : ℝ) 1) :
    klDiv (oneFunJointMeasure f ρ₀ hρ₀) (oneFunJointMeasure f ρ₁ hρ₁) =
      binaryKL ⟨(1 + ρ₀ ^ k) / 2, half_one_add_pow_mem_unitInterval_oneFun hρ₀ k⟩
        ⟨(1 + ρ₁ ^ k) / 2, half_one_add_pow_mem_unitInterval_oneFun hρ₁ k⟩ := by
  rw [klDiv_oneFunJointMeasure_eq hf hρ₀ hρ₁]
  let q₀ : unitInterval := ⟨(1 + ρ₀ ^ k) / 2, half_one_add_pow_mem_unitInterval_oneFun hρ₀ k⟩
  let q₁ : unitInterval := ⟨(1 + ρ₁ ^ k) / 2, half_one_add_pow_mem_unitInterval_oneFun hρ₁ k⟩
  have hpt : ∀ y : Ω[n],
      binaryKL ⟨(1 + noiseOp ρ₀ f y) / 2, half_one_add_noiseOp_mem_unitInterval hf hρ₀ y⟩
        ⟨(1 + noiseOp ρ₁ f y) / 2, half_one_add_noiseOp_mem_unitInterval hf hρ₁ y⟩ =
        binaryKL q₀ q₁ := fun y ↦ by
    have hn0 : noiseOp ρ₀ f y = ρ₀ ^ k * f y := congrFun (hfk.noiseOp_eq_of_pos hk ρ₀) y
    have hn1 : noiseOp ρ₁ f y = ρ₁ ^ k * f y := congrFun (hfk.noiseOp_eq_of_pos hk ρ₁) y
    rcases hf y with hfy | hfy
    · congr 1 <;> exact Subtype.ext (by simp [hn0, hn1, hfy, q₀, q₁])
    · rw [show (⟨(1 + noiseOp ρ₀ f y) / 2, half_one_add_noiseOp_mem_unitInterval hf hρ₀ y⟩ :
          unitInterval) = unitInterval.symm q₀ from Subtype.ext (by
            change (1 + noiseOp ρ₀ f y) / 2 = 1 - (1 + ρ₀ ^ k) / 2; rw [hn0, hfy]; ring),
        show (⟨(1 + noiseOp ρ₁ f y) / 2, half_one_add_noiseOp_mem_unitInterval hf hρ₁ y⟩ :
          unitInterval) = unitInterval.symm q₁ from Subtype.ext (by
            change (1 + noiseOp ρ₁ f y) / 2 = 1 - (1 + ρ₁ ^ k) / 2; rw [hn1, hfy]; ring)]
      exact binaryKL_symm q₀ q₁
  simp_rw [hpt, ← Finset.sum_mul]
  have hsum : (∑ _ : Ω[n], ENNReal.ofReal ((2 : ℝ) ^ n)⁻¹) = 1 := by
    rw [sum_fintype_eq (inst₂ := instFintypeBoolCube)]
    simpa only [Fintype.card_fin] using sum_uniformCube_eq_one (Fin n)
  rw [hsum, one_mul]

/-- Real-valued level-$k$ one-function Kullback–Leibler divergence evaluation ($k > 0$). -/
theorem toReal_klDiv_oneFunJointMeasure_of_isLevelK {n k : ℕ} (hk : 0 < k) {f : Ω[n] → ℝ}
    (hf : IsBoolValued f) (hfk : IsLevelK k f)
    {ρ₀ ρ₁ : ℝ} (hρ₀ : ρ₀ ∈ Set.Icc (-1 : ℝ) 1) (hρ₁ : ρ₁ ∈ Set.Icc (-1 : ℝ) 1) :
    (klDiv (oneFunJointMeasure f ρ₀ hρ₀) (oneFunJointMeasure f ρ₁ hρ₁)).toReal =
      (binaryKL ⟨(1 + ρ₀ ^ k) / 2, half_one_add_pow_mem_unitInterval_oneFun hρ₀ k⟩
        ⟨(1 + ρ₁ ^ k) / 2, half_one_add_pow_mem_unitInterval_oneFun hρ₁ k⟩).toReal := by
  rw [klDiv_oneFunJointMeasure_of_isLevelK hk hf hfk hρ₀ hρ₁]

end LevelKOneFun

/-! ### Closed-Form One-Function Divergence of Three-Bit Majority -/

section MajorityThree

/-- Three-variable majority `majThree` is unbiased: $\widehat{\mathrm{Maj}_3}(\emptyset) = 0$. -/
theorem fourierCoeff_majThree_empty : fourierCoeff majThree ∅ = 0 := by
  change fourierCoeff (fun x ↦ (1 / 2 : ℝ) *
    (((walshChar {0} x + walshChar {1} x) + walshChar {2} x) - walshChar Finset.univ x)) ∅ = 0
  have h0 : ({0} : Finset (Fin 3)) ≠ ∅ := Finset.singleton_ne_empty 0
  have h1 : ({1} : Finset (Fin 3)) ≠ ∅ := Finset.singleton_ne_empty 1
  have h2 : ({2} : Finset (Fin 3)) ≠ ∅ := Finset.singleton_ne_empty 2
  have hu : (Finset.univ : Finset (Fin 3)) ≠ ∅ := Finset.univ_nonempty.ne_empty
  rw [fourierCoeff_smul, fourierCoeff_sub, fourierCoeff_add, fourierCoeff_add,
    fourierCoeff_walshChar, fourierCoeff_walshChar, fourierCoeff_walshChar, fourierCoeff_walshChar]
  simp [h0, h1, h2, hu]

/-- Pointwise action of `BooleanFunction.noiseOp` on three-variable majority `majThree`. -/
theorem noiseOp_majThree (ρ : ℝ) (y : Ω[3]) :
    noiseOp ρ majThree y =
      (1 / 2 : ℝ) *
        (ρ * (σ (y 0) + σ (y 1) + σ (y 2)) - ρ ^ 3 * (σ (y 0) * σ (y 1) * σ (y 2))) := by
  change noiseOp ρ (fun x ↦ (1 / 2 : ℝ) *
    (((walshChar {0} x + walshChar {1} x) + walshChar {2} x) - walshChar Finset.univ x)) y = _
  rw [noiseOp_smul, noiseOp_sub, noiseOp_add, noiseOp_add, noiseOp_walshChar, noiseOp_walshChar,
    noiseOp_walshChar, noiseOp_walshChar]
  dsimp only
  rw [walshChar_singleton, walshChar_singleton, walshChar_singleton, walshChar_def,
    Fin.prod_univ_three]
  simp only [Finset.card_singleton, Finset.card_univ, Fintype.card_fin, pow_one]
  ring

/-- Membership of $\bigl(1 + \frac{3\rho - \rho^3}{2}\bigr) / 2$ in $[0, 1]$ for
$\rho \in [-1, 1]$. -/
lemma half_one_add_majThree_const_mem_unitInterval {ρ : ℝ} (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) :
    (1 + (3 * ρ - ρ ^ 3) / 2) / 2 ∈ unitInterval := by
  have hlo : -2 ≤ 3 * ρ - ρ ^ 3 := by
    nlinarith [mul_nonneg (sq_nonneg (1 + ρ)) (by linarith [hρ.2] : 0 ≤ 2 - ρ)]
  have hhi : 3 * ρ - ρ ^ 3 ≤ 2 := by
    nlinarith [mul_nonneg (sq_nonneg (1 - ρ)) (by linarith [hρ.1] : 0 ≤ 2 + ρ)]
  exact ⟨by linarith, by linarith⟩

/-- Membership of $\bigl(1 + \frac{\rho + \rho^3}{2}\bigr) / 2$ in $[0, 1]$ for
$\rho \in [-1, 1]$. -/
lemma half_one_add_majThree_nonconst_mem_unitInterval {ρ : ℝ} (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) :
    (1 + (ρ + ρ ^ 3) / 2) / 2 ∈ unitInterval := by
  have hc3 : ρ ^ 3 ∈ Set.Icc (-1 : ℝ) 1 :=
    abs_le.mp (by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg ρ) (abs_le.mpr hρ))
  exact ⟨by linarith [hρ.1, hc3.1], by linarith [hρ.2, hc3.2]⟩

private def boolTripleEquiv : Ω[3] ≃ Bool × Bool × Bool where
  toFun y := (y 0, y 1, y 2)
  invFun t := ![t.1, t.2.1, t.2.2]
  left_inv y := by ext i; fin_cases i <;> rfl
  right_inv _ := rfl

@[simp]
private lemma boolTripleEquiv_symm_apply (a b c : Bool) :
    boolTripleEquiv.symm (a, b, c) = ![a, b, c] := rfl

private lemma sum_fin_three_bool {M : Type*} [AddCommMonoid M] (G : Ω[3] → M) :
    (∑ y : Ω[3], G y) =
      G ![false, false, false] + G ![false, false, true] +
      G ![false, true, false] + G ![false, true, true] +
      G ![true, false, false] + G ![true, false, true] +
      G ![true, true, false] + G ![true, true, true] := by
  rw [← Equiv.sum_comp boolTripleEquiv.symm G]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, boolTripleEquiv_symm_apply]
  abel

private lemma binaryKL_of_eq_or_neg {a₀ a₁ b₀ b₁ : ℝ}
    (ha₀ : (1 + a₀) / 2 ∈ unitInterval) (ha₁ : (1 + a₁) / 2 ∈ unitInterval)
    (hb₀ : (1 + b₀) / 2 ∈ unitInterval) (hb₁ : (1 + b₁) / 2 ∈ unitInterval)
    (h : (a₀ = b₀ ∧ a₁ = b₁) ∨ (a₀ = -b₀ ∧ a₁ = -b₁)) :
    binaryKL ⟨(1 + a₀) / 2, ha₀⟩ ⟨(1 + a₁) / 2, ha₁⟩ =
      binaryKL ⟨(1 + b₀) / 2, hb₀⟩ ⟨(1 + b₁) / 2, hb₁⟩ := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · rw [show (⟨(1 + -b₀) / 2, ha₀⟩ : unitInterval) = unitInterval.symm ⟨(1 + b₀) / 2, hb₀⟩ from
        Subtype.ext (by change (1 + -b₀) / 2 = 1 - (1 + b₀) / 2; ring),
      show (⟨(1 + -b₁) / 2, ha₁⟩ : unitInterval) = unitInterval.symm ⟨(1 + b₁) / 2, hb₁⟩ from
        Subtype.ext (by change (1 + -b₁) / 2 = 1 - (1 + b₁) / 2; ring)]
    exact binaryKL_symm _ _

private lemma sum_majThree_fibers {M : Type*} [CommSemiring M] {ρ₀ ρ₁ : ℝ}
    (hρ₀ : ρ₀ ∈ Set.Icc (-1 : ℝ) 1) (hρ₁ : ρ₁ ∈ Set.Icc (-1 : ℝ) 1)
    (w c2 c6 : M) (hw2 : w + w = c2) (hw6 : w + w + w + w + w + w = c6)
    (g : ℝ≥0∞ → M) :
    (∑ y : Ω[3], w * g (binaryKL
      ⟨(1 + noiseOp ρ₀ majThree y) / 2,
        half_one_add_noiseOp_mem_unitInterval isBoolValued_majThree hρ₀ y⟩
      ⟨(1 + noiseOp ρ₁ majThree y) / 2,
        half_one_add_noiseOp_mem_unitInterval isBoolValued_majThree hρ₁ y⟩)) =
      c2 * g (binaryKL
        ⟨(1 + (3 * ρ₀ - ρ₀ ^ 3) / 2) / 2, half_one_add_majThree_const_mem_unitInterval hρ₀⟩
        ⟨(1 + (3 * ρ₁ - ρ₁ ^ 3) / 2) / 2, half_one_add_majThree_const_mem_unitInterval hρ₁⟩) +
      c6 * g (binaryKL
        ⟨(1 + (ρ₀ + ρ₀ ^ 3) / 2) / 2, half_one_add_majThree_nonconst_mem_unitInterval hρ₀⟩
        ⟨(1 + (ρ₁ + ρ₁ ^ 3) / 2) / 2, half_one_add_majThree_nonconst_mem_unitInterval hρ₁⟩) := by
  have hc (y : Ω[3]) (hy : (y 0 = false ∧ y 1 = false ∧ y 2 = false) ∨
      (y 0 = true ∧ y 1 = true ∧ y 2 = true)) :
      binaryKL ⟨(1 + noiseOp ρ₀ majThree y) / 2,
          half_one_add_noiseOp_mem_unitInterval isBoolValued_majThree hρ₀ y⟩
        ⟨(1 + noiseOp ρ₁ majThree y) / 2,
          half_one_add_noiseOp_mem_unitInterval isBoolValued_majThree hρ₁ y⟩ =
      binaryKL ⟨(1 + (3 * ρ₀ - ρ₀ ^ 3) / 2) / 2, half_one_add_majThree_const_mem_unitInterval hρ₀⟩
        ⟨(1 + (3 * ρ₁ - ρ₁ ^ 3) / 2) / 2, half_one_add_majThree_const_mem_unitInterval hρ₁⟩ :=
    binaryKL_of_eq_or_neg _ _ _ _ (by
      rcases hy with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
      · exact Or.inl ⟨by simp [noiseOp_majThree, h0, h1, h2, boolSign_false]; ring,
          by simp [noiseOp_majThree, h0, h1, h2, boolSign_false]; ring⟩
      · exact Or.inr ⟨by simp [noiseOp_majThree, h0, h1, h2, boolSign_true]; ring,
          by simp [noiseOp_majThree, h0, h1, h2, boolSign_true]; ring⟩)
  have hm (y : Ω[3]) (hy : (σ (y 0) + σ (y 1) + σ (y 2) = 1 ∧ σ (y 0) * σ (y 1) * σ (y 2) = -1) ∨
      (σ (y 0) + σ (y 1) + σ (y 2) = -1 ∧ σ (y 0) * σ (y 1) * σ (y 2) = 1)) :
      binaryKL ⟨(1 + noiseOp ρ₀ majThree y) / 2,
          half_one_add_noiseOp_mem_unitInterval isBoolValued_majThree hρ₀ y⟩
        ⟨(1 + noiseOp ρ₁ majThree y) / 2,
          half_one_add_noiseOp_mem_unitInterval isBoolValued_majThree hρ₁ y⟩ =
      binaryKL ⟨(1 + (ρ₀ + ρ₀ ^ 3) / 2) / 2, half_one_add_majThree_nonconst_mem_unitInterval hρ₀⟩
        ⟨(1 + (ρ₁ + ρ₁ ^ 3) / 2) / 2, half_one_add_majThree_nonconst_mem_unitInterval hρ₁⟩ :=
    binaryKL_of_eq_or_neg _ _ _ _ (by
      rcases hy with ⟨hs, hp⟩ | ⟨hs, hp⟩
      · exact Or.inl ⟨by simp [noiseOp_majThree, hs, hp]; ring,
          by simp [noiseOp_majThree, hs, hp]; ring⟩
      · exact Or.inr ⟨by simp [noiseOp_majThree, hs, hp]; ring,
          by simp [noiseOp_majThree, hs, hp]; ring⟩)
  rw [sum_fin_three_bool, hc ![false, false, false] (Or.inl ⟨rfl, rfl, rfl⟩),
    hm ![false, false, true] (Or.inl (by simp [boolSign_false, boolSign_true])),
    hm ![false, true, false] (Or.inl (by simp [boolSign_false, boolSign_true])),
    hm ![false, true, true] (Or.inr (by simp [boolSign_false, boolSign_true])),
    hm ![true, false, false] (Or.inl (by simp [boolSign_false, boolSign_true])),
    hm ![true, false, true] (Or.inr (by simp [boolSign_false, boolSign_true])),
    hm ![true, true, false] (Or.inr (by simp [boolSign_false, boolSign_true])),
    hc ![true, true, true] (Or.inr ⟨rfl, rfl, rfl⟩), ← hw2, ← hw6]
  ring

/-- Exact `ℝ≥0∞`-valued closed form for the one-function Kullback–Leibler divergence of
three-variable majority `majThree` over $\rho_0, \rho_1 \in [-1, 1]$. -/
theorem klDiv_oneFunJointMeasure_majThree {ρ₀ ρ₁ : ℝ}
    (hρ₀ : ρ₀ ∈ Set.Icc (-1 : ℝ) 1) (hρ₁ : ρ₁ ∈ Set.Icc (-1 : ℝ) 1) :
    klDiv (oneFunJointMeasure majThree ρ₀ hρ₀) (oneFunJointMeasure majThree ρ₁ hρ₁) =
      ENNReal.ofReal (1 / 4 : ℝ) *
        binaryKL
          ⟨(1 + (3 * ρ₀ - ρ₀ ^ 3) / 2) / 2, half_one_add_majThree_const_mem_unitInterval hρ₀⟩
          ⟨(1 + (3 * ρ₁ - ρ₁ ^ 3) / 2) / 2, half_one_add_majThree_const_mem_unitInterval hρ₁⟩ +
      ENNReal.ofReal (3 / 4 : ℝ) *
        binaryKL
          ⟨(1 + (ρ₀ + ρ₀ ^ 3) / 2) / 2, half_one_add_majThree_nonconst_mem_unitInterval hρ₀⟩
          ⟨(1 + (ρ₁ + ρ₁ ^ 3) / 2) / 2, half_one_add_majThree_nonconst_mem_unitInterval hρ₁⟩ := by
  rw [klDiv_oneFunJointMeasure_eq isBoolValued_majThree hρ₀ hρ₁]
  refine sum_majThree_fibers hρ₀ hρ₁ _ _ _ ?_ ?_ id
  · rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
  · repeat rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    norm_num

/-- **Exact Real-Valued Closed-Form Divergence of Three-Bit Majority**: for
$\rho_0, \rho_1 \in [-1, 1]$, the one-function Kullback–Leibler divergence of `majThree` splits
into weight $1/4$ on the two constant fibers $\{000, 111\}$ and weight $3/4$ on the six
non-constant fibers. -/
theorem toReal_klDiv_oneFunJointMeasure_majThree {ρ₀ ρ₁ : ℝ}
    (hρ₀ : ρ₀ ∈ Set.Icc (-1 : ℝ) 1) (hρ₁ : ρ₁ ∈ Set.Icc (-1 : ℝ) 1) :
    (klDiv (oneFunJointMeasure majThree ρ₀ hρ₀) (oneFunJointMeasure majThree ρ₁ hρ₁)).toReal =
      (1 / 4 : ℝ) *
        (binaryKL
          ⟨(1 + (3 * ρ₀ - ρ₀ ^ 3) / 2) / 2, half_one_add_majThree_const_mem_unitInterval hρ₀⟩
          ⟨(1 + (3 * ρ₁ - ρ₁ ^ 3) / 2) / 2,
            half_one_add_majThree_const_mem_unitInterval hρ₁⟩).toReal +
      (3 / 4 : ℝ) *
        (binaryKL
          ⟨(1 + (ρ₀ + ρ₀ ^ 3) / 2) / 2, half_one_add_majThree_nonconst_mem_unitInterval hρ₀⟩
          ⟨(1 + (ρ₁ + ρ₁ ^ 3) / 2) / 2,
            half_one_add_majThree_nonconst_mem_unitInterval hρ₁⟩).toReal := by
  rw [toReal_klDiv_oneFunJointMeasure_eq isBoolValued_majThree hρ₀ hρ₁]
  exact sum_majThree_fibers hρ₀ hρ₁ _ _ _ (by norm_num) (by norm_num) ENNReal.toReal

end MajorityThree

/-! ### Rational Logarithm Enclosures and Explicit $n = 3$ Counterexample Regimes -/

section Counterexamples

private lemma exp_quartic_lower {z : ℝ} (hz : 0 ≤ z) :
    1 + z + z ^ 2 / 2 + z ^ 3 / 6 + z ^ 4 / 24 ≤ Real.exp z := by
  have h := Real.sum_le_exp_of_nonneg hz 5
  rw [show (5 : ℕ) = 1 + 1 + 1 + 1 + 1 from rfl] at h
  repeat rw [Finset.sum_range_succ] at h
  simp only [Finset.range_zero, Finset.sum_empty, Nat.factorial] at h
  linarith

private lemma exp_quartic_upper {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    Real.exp z ≤ 1 + z + z ^ 2 / 2 + z ^ 3 / 6 + 5 * z ^ 4 / 96 := by
  have h := Real.exp_bound' hz0 hz1 (by decide : 0 < 4)
  rw [show (4 : ℕ) = 1 + 1 + 1 + 1 from rfl] at h
  repeat rw [Finset.sum_range_succ] at h
  simp only [Finset.range_zero, Finset.sum_empty, Nat.factorial] at h
  linarith

private lemma log_ge_of_ge_one {r q : ℝ} (hr : 0 < r) (hq0 : 0 ≤ q) (hq8 : q ≤ 8)
    (h : (1 + (q / 8) + (q / 8) ^ 2 / 2 + (q / 8) ^ 3 / 6 + 5 * (q / 8) ^ 4 / 96) ^ 8 ≤ r) :
    q ≤ Real.log r := by
  rw [Real.le_log_iff_exp_le hr, show q = ((8 : ℕ) : ℝ) * (q / 8) by push_cast; ring,
    Real.exp_nat_mul]
  exact (pow_le_pow_left₀ (Real.exp_nonneg _)
    (exp_quartic_upper (by linarith) (by linarith)) 8).trans h

private lemma log_le_of_ge_one {r q : ℝ} (hr : 0 < r) (hq0 : 0 ≤ q)
    (h : r ≤ (1 + (q / 8) + (q / 8) ^ 2 / 2 + (q / 8) ^ 3 / 6 + (q / 8) ^ 4 / 24) ^ 8) :
    Real.log r ≤ q := by
  rw [Real.log_le_iff_le_exp hr, show q = ((8 : ℕ) : ℝ) * (q / 8) by push_cast; ring,
    Real.exp_nat_mul]
  exact h.trans (pow_le_pow_left₀ (by positivity) (exp_quartic_lower (by linarith)) 8)

private lemma log_ge_of_le_one {r q : ℝ} (hr : 0 < r) (hq0 : 0 ≤ q)
    (h : r⁻¹ ≤ (1 + (q / 8) + (q / 8) ^ 2 / 2 + (q / 8) ^ 3 / 6 + (q / 8) ^ 4 / 24) ^ 8) :
    -q ≤ Real.log r := by
  have hup := log_le_of_ge_one (inv_pos.mpr hr) hq0 h
  rw [Real.log_inv] at hup; linarith

private lemma log_le_of_le_one {r q : ℝ} (hr : 0 < r) (hq0 : 0 ≤ q) (hq8 : q ≤ 8)
    (h : (1 + (q / 8) + (q / 8) ^ 2 / 2 + (q / 8) ^ 3 / 6 + 5 * (q / 8) ^ 4 / 96) ^ 8 ≤ r⁻¹) :
    Real.log r ≤ -q := by
  have hlo := log_ge_of_ge_one (inv_pos.mpr hr) hq0 hq8 h
  rw [Real.log_inv] at hlo; linarith

private lemma toReal_binaryKL_ge_of_bounds {p q : ℝ} (hp : p ∈ unitInterval)
    (hq : q ∈ unitInterval) (hq0 : 0 < q) (hq1 : q < 1) {a b c : ℝ}
    (ha : a ≤ Real.log (p / q)) (hb : b ≤ Real.log ((1 - p) / (1 - q)))
    (hc : c ≤ p * a + (1 - p) * b) :
    c ≤ (binaryKL ⟨p, hp⟩ ⟨q, hq⟩).toReal := by
  rw [binaryKL_of_pos_of_lt_one ⟨p, hp⟩ hq0 hq1,
    ENNReal.toReal_ofReal (binaryKL_real_formula_nonneg ⟨p, hp⟩ hq0 hq1)]
  change c ≤ p * Real.log (p / q) + (1 - p) * Real.log ((1 - p) / (1 - q))
  linarith [mul_le_mul_of_nonneg_left ha hp.1,
    mul_le_mul_of_nonneg_left hb (by linarith [hp.2] : 0 ≤ 1 - p)]

private lemma toReal_binaryKL_le_of_bounds {p q : ℝ} (hp : p ∈ unitInterval)
    (hq : q ∈ unitInterval) (hq0 : 0 < q) (hq1 : q < 1) {a b c : ℝ}
    (ha : Real.log (p / q) ≤ a) (hb : Real.log ((1 - p) / (1 - q)) ≤ b)
    (hc : p * a + (1 - p) * b ≤ c) :
    (binaryKL ⟨p, hp⟩ ⟨q, hq⟩).toReal ≤ c := by
  rw [binaryKL_of_pos_of_lt_one ⟨p, hp⟩ hq0 hq1,
    ENNReal.toReal_ofReal (binaryKL_real_formula_nonneg ⟨p, hp⟩ hq0 hq1)]
  change p * Real.log (p / q) + (1 - p) * Real.log ((1 - p) / (1 - q)) ≤ c
  linarith [mul_le_mul_of_nonneg_left ha hp.1,
    mul_le_mul_of_nonneg_left hb (by linarith [hp.2] : 0 ≤ 1 - p)]

/-- **Majority Strictly Outperforms All Level-$k$ Functions at $(\rho_0, \rho_1) = (3/10, 19/20)$**:
on $\mathrm{Fin}\,3 \to \mathrm{Bool}$, `majThree` is Boolean-valued and unbiased, and for every
$k \in \{1, 2, 3\}$ and every level-$k$ Boolean-valued function $g$,
$D(P_{g(X^3) Y^3, 3/10} \| P_{g(X^3) Y^3, 19/20}) <
D(P_{\mathrm{Maj}_3(X^3) Y^3, 3/10} \| P_{\mathrm{Maj}_3(X^3) Y^3, 19/20})$. -/
theorem majThree_oneFun_gt_levelK_at_three_tenths :
    IsBoolValued majThree ∧ fourierCoeff majThree ∅ = 0 ∧
      ∀ k ∈ Set.Icc 1 3, ∀ g : Ω[3] → ℝ, IsBoolValued g → IsLevelK k g →
        (klDiv (oneFunJointMeasure g (3 / 10) (by norm_num))
          (oneFunJointMeasure g (19 / 20) (by norm_num))).toReal <
        (klDiv (oneFunJointMeasure majThree (3 / 10) (by norm_num))
          (oneFunJointMeasure majThree (19 / 20) (by norm_num))).toReal := by
  refine ⟨isBoolValued_majThree, fourierCoeff_majThree_empty, fun k hk g hg hgk ↦ ?_⟩
  have hmaj_lo : (757 / 1000 : ℝ) ≤
      (klDiv (oneFunJointMeasure majThree (3 / 10) (by norm_num))
        (oneFunJointMeasure majThree (19 / 20) (by norm_num))).toReal := by
    rw [toReal_klDiv_oneFunJointMeasure_majThree]
    have hA := toReal_binaryKL_ge_of_bounds
      (half_one_add_majThree_const_mem_unitInterval (ρ := 3 / 10) (by norm_num))
      (half_one_add_majThree_const_mem_unitInterval (ρ := 19 / 20) (by norm_num))
      (by norm_num) (by norm_num)
      (log_ge_of_le_one (by norm_num) (by norm_num : (0 : ℝ) ≤ 33 / 100) (by norm_num))
      (log_ge_of_ge_one (by norm_num) (by norm_num : (0 : ℝ) ≤ 2513 / 500) (by norm_num)
        (by norm_num))
      (c := 1179 / 1000) (by norm_num)
    have hB := toReal_binaryKL_ge_of_bounds
      (half_one_add_majThree_nonconst_mem_unitInterval (ρ := 3 / 10) (by norm_num))
      (half_one_add_majThree_nonconst_mem_unitInterval (ρ := 19 / 20) (by norm_num))
      (by norm_num) (by norm_num)
      (log_ge_of_le_one (by norm_num) (by norm_num : (0 : ℝ) ≤ 493 / 1000) (by norm_num))
      (log_ge_of_ge_one (by norm_num) (by norm_num : (0 : ℝ) ≤ 2161 / 1000) (by norm_num)
        (by norm_num))
      (c := 617 / 1000) (by norm_num)
    linarith
  have hk_cases : k = 1 ∨ k = 2 ∨ k = 3 := by rcases hk with ⟨_, _⟩; omega
  rcases hk_cases with rfl | rfl | rfl
  · rw [toReal_klDiv_oneFunJointMeasure_of_isLevelK (by decide) hg hgk]
    exact (toReal_binaryKL_le_of_bounds _ _ (by norm_num) (by norm_num)
      (log_le_of_le_one (by norm_num) (by norm_num : (0 : ℝ) ≤ 81 / 200) (by norm_num)
        (by norm_num))
      (log_le_of_ge_one (by norm_num) (by norm_num : (0 : ℝ) ≤ 66 / 25) (by norm_num))
      (c := 661 / 1000) (by norm_num)).trans_lt (by linarith)
  · rw [toReal_klDiv_oneFunJointMeasure_of_isLevelK (by decide) hg hgk]
    exact (toReal_binaryKL_le_of_bounds _ _ (by norm_num) (by norm_num)
      (log_le_of_le_one (by norm_num) (by norm_num : (0 : ℝ) ≤ 139 / 250) (by norm_num)
        (by norm_num))
      (log_le_of_ge_one (by norm_num) (by norm_num : (0 : ℝ) ≤ 1117 / 500) (by norm_num))
      (c := 714 / 1000) (by norm_num)).trans_lt (by linarith)
  · rw [toReal_klDiv_oneFunJointMeasure_of_isLevelK (by decide) hg hgk]
    exact (toReal_binaryKL_le_of_bounds _ _ (by norm_num) (by norm_num)
      (log_le_of_le_one (by norm_num) (by norm_num : (0 : ℝ) ≤ 74 / 125) (by norm_num)
        (by norm_num))
      (log_le_of_ge_one (by norm_num) (by norm_num : (0 : ℝ) ≤ 1921 / 1000) (by norm_num))
      (c := 631 / 1000) (by norm_num)).trans_lt (by linarith)

/-- **Majority Strictly Outperforms All Level-$k$ Functions at
$(\rho_0, \rho_1) = (19/20, -19/20)$**: on $\mathrm{Fin}\,3 \to \mathrm{Bool}$, for every
$k \in \{1, 2, 3\}$ and every level-$k$ Boolean-valued function $g$,
$D(P_{g(X^3) Y^3, 19/20} \| P_{g(X^3) Y^3, -19/20}) <
D(P_{\mathrm{Maj}_3(X^3) Y^3, 19/20} \| P_{\mathrm{Maj}_3(X^3) Y^3, -19/20})$. -/
theorem majThree_oneFun_gt_levelK_at_opposite_signs {k : ℕ} (hk : k ∈ Set.Icc 1 3)
    {g : Ω[3] → ℝ} (hg : IsBoolValued g) (hgk : IsLevelK k g) :
    (klDiv (oneFunJointMeasure g (19 / 20) (by norm_num))
      (oneFunJointMeasure g (-19 / 20) (by norm_num))).toReal <
    (klDiv (oneFunJointMeasure majThree (19 / 20) (by norm_num))
      (oneFunJointMeasure majThree (-19 / 20) (by norm_num))).toReal := by
  have hmaj_lo : (3588 / 1000 : ℝ) ≤
      (klDiv (oneFunJointMeasure majThree (19 / 20) (by norm_num))
        (oneFunJointMeasure majThree (-19 / 20) (by norm_num))).toReal := by
    rw [toReal_klDiv_oneFunJointMeasure_majThree]
    have hA := toReal_binaryKL_ge_of_bounds
      (half_one_add_majThree_const_mem_unitInterval (ρ := 19 / 20) (by norm_num))
      (half_one_add_majThree_const_mem_unitInterval (ρ := -19 / 20) (by norm_num))
      (by norm_num) (by norm_num)
      (log_ge_of_ge_one (by norm_num) (by norm_num : (0 : ℝ) ≤ 629 / 100) (by norm_num)
        (by norm_num))
      (log_ge_of_le_one (by norm_num) (by norm_num : (0 : ℝ) ≤ 1261 / 200) (by norm_num))
      (c := 6266 / 1000) (by norm_num)
    have hB := toReal_binaryKL_ge_of_bounds
      (half_one_add_majThree_nonconst_mem_unitInterval (ρ := 19 / 20) (by norm_num))
      (half_one_add_majThree_nonconst_mem_unitInterval (ρ := -19 / 20) (by norm_num))
      (by norm_num) (by norm_num)
      (log_ge_of_ge_one (by norm_num) (by norm_num : (0 : ℝ) ≤ 2983 / 1000) (by norm_num)
        (by norm_num))
      (log_ge_of_le_one (by norm_num) (by norm_num : (0 : ℝ) ≤ 597 / 200) (by norm_num))
      (c := 26956 / 10000) (by norm_num)
    linarith
  have hk_cases : k = 1 ∨ k = 2 ∨ k = 3 := by rcases hk with ⟨_, _⟩; omega
  rcases hk_cases with rfl | rfl | rfl
  · rw [toReal_klDiv_oneFunJointMeasure_of_isLevelK (by decide) hg hgk]
    exact (toReal_binaryKL_le_of_bounds _ _ (by norm_num) (by norm_num)
      (log_le_of_ge_one (by norm_num) (by norm_num : (0 : ℝ) ≤ 733 / 200) (by norm_num))
      (log_le_of_le_one (by norm_num) (by norm_num : (0 : ℝ) ≤ 1831 / 500) (by norm_num)
        (by norm_num))
      (c := 3482 / 1000) (by norm_num)).trans_lt (by linarith)
  · rw [toReal_klDiv_oneFunJointMeasure_of_isLevelK (by decide) hg hgk]
    have heq : (⟨(1 + (19 / 20 : ℝ) ^ 2) / 2,
          half_one_add_pow_mem_unitInterval_oneFun (by norm_num) 2⟩ : unitInterval) =
        ⟨(1 + (-19 / 20 : ℝ) ^ 2) / 2,
          half_one_add_pow_mem_unitInterval_oneFun (by norm_num) 2⟩ := Subtype.ext (by norm_num)
    rw [heq, binaryKL_self, ENNReal.toReal_zero]
    linarith
  · rw [toReal_klDiv_oneFunJointMeasure_of_isLevelK (by decide) hg hgk]
    exact (toReal_binaryKL_le_of_bounds _ _ (by norm_num) (by norm_num)
      (log_le_of_ge_one (by norm_num) (by norm_num : (0 : ℝ) ≤ 2567 / 1000) (by norm_num))
      (log_le_of_le_one (by norm_num) (by norm_num : (0 : ℝ) ≤ 1283 / 500) (by norm_num)
        (by norm_num))
      (c := 2201 / 1000) (by norm_num)).trans_lt (by linarith)

/-- **Level-$2$ Parity Strictly Outperforms Majority and Level-$1, 3$ Functions at
$(\rho_0, \rho_1) = (2/5, 19/20)$**: on $\mathrm{Fin}\,3 \to \mathrm{Bool}$, the level-$2$
character $\chi_{\{0, 1\}}$ is Boolean-valued, unbiased, and homogeneous of level $2$, and strictly
exceeds both `majThree` and every level-$1$ or level-$3$ Boolean-valued function in one-function
Kullback–Leibler divergence. -/
theorem levelTwo_oneFun_gt_majThree_and_levelOne_three_at_four_tenths :
    IsBoolValued (walshChar ({0, 1} : Finset (Fin 3))) ∧
      fourierCoeff (walshChar ({0, 1} : Finset (Fin 3))) ∅ = 0 ∧
      IsLevelK 2 (walshChar ({0, 1} : Finset (Fin 3))) ∧
      (klDiv (oneFunJointMeasure majThree (2 / 5) (by norm_num))
        (oneFunJointMeasure majThree (19 / 20) (by norm_num))).toReal <
      (klDiv (oneFunJointMeasure (walshChar ({0, 1} : Finset (Fin 3))) (2 / 5) (by norm_num))
        (oneFunJointMeasure (walshChar ({0, 1} : Finset (Fin 3))) (19 / 20) (by norm_num))).toReal ∧
      ∀ k : ℕ, (k = 1 ∨ k = 3) → ∀ g : Ω[3] → ℝ, IsBoolValued g → IsLevelK k g →
        (klDiv (oneFunJointMeasure g (2 / 5) (by norm_num))
          (oneFunJointMeasure g (19 / 20) (by norm_num))).toReal <
        (klDiv (oneFunJointMeasure (walshChar ({0, 1} : Finset (Fin 3))) (2 / 5) (by norm_num))
          (oneFunJointMeasure (walshChar ({0, 1} : Finset (Fin 3))) (19 / 20)
            (by norm_num))).toReal := by
  have hbool : IsBoolValued (walshChar ({0, 1} : Finset (Fin 3))) :=
    walshChar_eq_one_or_neg_one _
  have hlvl2 : IsLevelK 2 (walshChar ({0, 1} : Finset (Fin 3))) := by
    simpa using isLevelK_walshChar ({0, 1} : Finset (Fin 3))
  have hunb : fourierCoeff (walshChar ({0, 1} : Finset (Fin 3))) ∅ = 0 :=
    hlvl2.fourierCoeff_empty_of_pos (by decide)
  have hl2_lo : (6171 / 10000 : ℝ) ≤
      (klDiv (oneFunJointMeasure (walshChar ({0, 1} : Finset (Fin 3))) (2 / 5) (by norm_num))
        (oneFunJointMeasure (walshChar ({0, 1} : Finset (Fin 3))) (19 / 20)
          (by norm_num))).toReal := by
    rw [toReal_klDiv_oneFunJointMeasure_of_isLevelK (by decide) hbool hlvl2]
    exact toReal_binaryKL_ge_of_bounds _ _ (by norm_num) (by norm_num)
      (log_ge_of_le_one (by norm_num) (by norm_num : (0 : ℝ) ≤ 99 / 200) (by norm_num))
      (log_ge_of_ge_one (by norm_num) (by norm_num : (0 : ℝ) ≤ 2153 / 1000) (by norm_num)
        (by norm_num))
      (by norm_num)
  have hmaj_hi :
      (klDiv (oneFunJointMeasure majThree (2 / 5) (by norm_num))
        (oneFunJointMeasure majThree (19 / 20) (by norm_num))).toReal ≤ 6075 / 10000 := by
    rw [toReal_klDiv_oneFunJointMeasure_majThree]
    have hA := toReal_binaryKL_le_of_bounds
      (half_one_add_majThree_const_mem_unitInterval (ρ := 2 / 5) (by norm_num))
      (half_one_add_majThree_const_mem_unitInterval (ρ := 19 / 20) (by norm_num))
      (by norm_num) (by norm_num)
      (log_le_of_le_one (by norm_num) (by norm_num : (0 : ℝ) ≤ 241 / 1000) (by norm_num)
        (by norm_num))
      (log_le_of_ge_one (by norm_num) (by norm_num : (0 : ℝ) ≤ 4767 / 1000) (by norm_num))
      (c := 8408 / 10000) (by norm_num)
    have hB := toReal_binaryKL_le_of_bounds
      (half_one_add_majThree_nonconst_mem_unitInterval (ρ := 2 / 5) (by norm_num))
      (half_one_add_majThree_nonconst_mem_unitInterval (ρ := 19 / 20) (by norm_num))
      (by norm_num) (by norm_num)
      (log_le_of_le_one (by norm_num) (by norm_num : (0 : ℝ) ≤ 87 / 200) (by norm_num)
        (by norm_num))
      (log_le_of_ge_one (by norm_num) (by norm_num : (0 : ℝ) ≤ 2077 / 1000) (by norm_num))
      (c := 5297 / 10000) (by norm_num)
    linarith
  refine ⟨hbool, hunb, hlvl2, by linarith, fun k hk g hg hgk ↦ ?_⟩
  rcases hk with rfl | rfl
  · rw [toReal_klDiv_oneFunJointMeasure_of_isLevelK (by decide) hg hgk]
    exact (toReal_binaryKL_le_of_bounds _ _ (by norm_num) (by norm_num)
      (log_le_of_le_one (by norm_num) (by norm_num : (0 : ℝ) ≤ 331 / 1000) (by norm_num)
        (by norm_num))
      (log_le_of_ge_one (by norm_num) (by norm_num : (0 : ℝ) ≤ 1243 / 500) (by norm_num))
      (c := 5141 / 10000) (by norm_num)).trans_lt (by linarith)
  · rw [toReal_klDiv_oneFunJointMeasure_of_isLevelK (by decide) hg hgk]
    exact (toReal_binaryKL_le_of_bounds _ _ (by norm_num) (by norm_num)
      (log_le_of_le_one (by norm_num) (by norm_num : (0 : ℝ) ≤ 557 / 1000) (by norm_num)
        (by norm_num))
      (log_le_of_ge_one (by norm_num) (by norm_num : (0 : ℝ) ≤ 941 / 500) (by norm_num))
      (c := 5845 / 10000) (by norm_num)).trans_lt (by linarith)

end Counterexamples

end Papers.arxiv_2607_28162
