module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianan Yang, Yiran Wang, Shuai Li, Fujun
   Cao, Xuefei Yan, Junmin Liu, "From Simple to Complex: Curriculum-Guided Physics-Informed
   Neural Networks via Gaussian Mixture Models", arXiv:2605.19263 (v1),
   https://arxiv.org/abs/2605.19263. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_19263.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Loss Equivalence and Adaptive Weight Bounds for CGMPINN

Formalizes the uniform two-sided equivalence between the curriculum-guided Gaussian mixture
(CGM) weighted PDE loss and the standard unweighted empirical PDE loss, the approximate-minimizer
transfer and zero-loss consistency corollaries, the bounds and normalization identity for
ReLoBRaLo adaptive loss weights, and a nondegenerate concrete witness verifying joint
satisfiability.

## Main declarations

- `Papers.arxiv_2605_19263.underlineV`, `cMinus`, `cPlus`: explicit variance-ratio floor and
  uniform equivalence constants `c_-`, `c_+`.
- `Papers.arxiv_2605_19263.easyWeight_mem_Icc`, `hardWeight_mem_Icc`,
  `clComponentWeight_mem_Icc`, `precisionFactor_ge_underlineV`, `precisionFactor_mem_Icc`,
  `effectivePrecision_mem_Icc`, `combinedComponentWeight_mem_Icc`, `rawSampleWeight_mem_Icc`,
  `cgmSampleWeights_mem_Icc`: step-by-step weight bounds from components to normalized samples.
- `Papers.arxiv_2605_19263.weightedEmpiricalLoss_cgm_bounds`,
  `weightedEmpiricalLoss_cgm_pdeResidual_bounds`: explicit two-sided equivalence
  `c_- L_PDE ≤ L_PDE^w ≤ c_+ L_PDE` (Theorem A.7) and PDE-residual specialization.
- `Papers.arxiv_2605_19263.exists_uniform_loss_equivalence`: uniform equivalence independent of
  mixture count `K`, GMM parameters, curriculum progress `τ`, and residuals (Theorem 2.1).
- `Papers.arxiv_2605_19263.cgm_approx_minimizer_transfer`,
  `cgm_weighted_approx_minimizer_transfer`: symmetric approximate-minimizer transfer between
  CGM-weighted and standard unweighted PDE losses (Remark 2.2).
- `Papers.arxiv_2605_19263.tendsto_unweightedEmpiricalLoss_zero_of_weighted`,
  `tendsto_unweightedEmpiricalLoss_zero_of_weighted_seq`: consistency of vanishing weighted loss
  with vanishing unweighted PDE loss (Corollary A.8).
- `Papers.arxiv_2605_19263.relobraloWeight_pos`, `relobraloWeight_sum_eq`,
  `relobraloWeight_le`, `totalLoss_cgm_relobralo_nonneg`: positivity, total sum `C`, upper bound
  `C` for ReLoBRaLo weights, and nonnegativity of the composite CGMPINN loss (`rem:disc_smooth`).
- `Papers.arxiv_2605_19263.exists_nondegenerate_cgm_equivalence_witness`: nondegenerate
  `K = 2`, `NΩ = 3` witness proving `0 < c_- < c_+` and non-vacuity of the equivalence bounds.

## Source correspondence

Formalizes Theorem 2.1 (`thm:main_equiv`), Remark 2.2, Theorem A.7 (`thm:weight_equiv`),
Corollary A.8 (`cor:loss_consistency`), Remark A.2 (`rem:disc_smooth`), and Section 2.4
ReLoBRaLo properties (`eq:relobralo_weight`) of `main.tex`
(`arXiv:2605.19263v1`).

## Formalization Notes

None.
-/

public section

noncomputable section

open Convexity Filter Real Set
open scoped BigOperators NNReal Topology

namespace Papers.arxiv_2605_19263

/-! ### 1. Explicit Equivalence Constants -/

section EquivalenceConstants

/-- Lower variance-modulation bound
$\underline{v} = (\underline{\sigma}^2 + \epsilon) / (\overline{\sigma}^2 + \epsilon)$. -/
def underlineV (σLoSq σHiSq ε : ℝ) : ℝ :=
  (σLoSq + ε) / (σHiSq + ε)

/-- Definitional unfolding lemma for `underlineV`. -/
lemma underlineV_def (σLoSq σHiSq ε : ℝ) :
    underlineV σLoSq σHiSq ε = (σLoSq + ε) / (σHiSq + ε) := by rfl

/-- Under `0 < σLoSq ≤ σHiSq` and `0 < ε`, the floor `underlineV` is strictly positive. -/
theorem underlineV_pos {σLoSq σHiSq ε : ℝ} (hLo : 0 < σLoSq) (hLe : σLoSq ≤ σHiSq)
    (hε : 0 < ε) :
    0 < underlineV σLoSq σHiSq ε := by
  rw [underlineV_def]
  exact div_pos (by linarith) (by linarith)

/-- Under `0 < σLoSq ≤ σHiSq` and `0 < ε`, the floor `underlineV` is at most `1`. -/
theorem underlineV_le_one {σLoSq σHiSq ε : ℝ} (hLo : 0 < σLoSq) (hLe : σLoSq ≤ σHiSq)
    (hε : 0 < ε) :
    underlineV σLoSq σHiSq ε ≤ 1 := by
  rw [underlineV_def]
  have hden : 0 < σHiSq + ε := by linarith
  exact (div_le_one hden).mpr (by linarith)

/-- When `σLoSq < σHiSq`, the floor `underlineV` is strictly less than `1`. -/
theorem underlineV_lt_one {σLoSq σHiSq ε : ℝ} (hLo : 0 < σLoSq) (hLt : σLoSq < σHiSq)
    (hε : 0 < ε) :
    underlineV σLoSq σHiSq ε < 1 := by
  rw [underlineV_def]
  have hden : 0 < σHiSq + ε := by linarith
  exact (div_lt_one hden).mpr (by linarith)

/-- Uniform lower equivalence constant
$c_- = N_\Omega e^{-\beta} \underline{v} / (N_\Omega + \epsilon)$. -/
def cMinus (NΩ : ℕ) (β ε σLoSq σHiSq : ℝ) : ℝ :=
  (NΩ : ℝ) * Real.exp (-β) * underlineV σLoSq σHiSq ε / ((NΩ : ℝ) + ε)

/-- Definitional unfolding lemma for `cMinus`. -/
lemma cMinus_def (NΩ : ℕ) (β ε σLoSq σHiSq : ℝ) :
    cMinus NΩ β ε σLoSq σHiSq =
      (NΩ : ℝ) * Real.exp (-β) * underlineV σLoSq σHiSq ε / ((NΩ : ℝ) + ε) := by rfl

/-- Uniform upper equivalence constant
$c_+ = N_\Omega / (N_\Omega e^{-\beta} \underline{v} + \epsilon)$. -/
def cPlus (NΩ : ℕ) (β ε σLoSq σHiSq : ℝ) : ℝ :=
  (NΩ : ℝ) / ((NΩ : ℝ) * Real.exp (-β) * underlineV σLoSq σHiSq ε + ε)

/-- Definitional unfolding lemma for `cPlus`. -/
lemma cPlus_def (NΩ : ℕ) (β ε σLoSq σHiSq : ℝ) :
    cPlus NΩ β ε σLoSq σHiSq =
      (NΩ : ℝ) / ((NΩ : ℝ) * Real.exp (-β) * underlineV σLoSq σHiSq ε + ε) := by rfl

/-- Under `0 < NΩ`, `0 < ε`, and `0 < σLoSq ≤ σHiSq`, `cMinus` is strictly positive. -/
theorem cMinus_pos {NΩ : ℕ} {β ε σLoSq σHiSq : ℝ} (hN : 0 < NΩ) (hε : 0 < ε)
    (hLo : 0 < σLoSq) (hLe : σLoSq ≤ σHiSq) :
    0 < cMinus NΩ β ε σLoSq σHiSq := by
  rw [cMinus_def]
  have hN' : (0 : ℝ) < (NΩ : ℝ) := Nat.cast_pos.mpr hN
  have hv : 0 < underlineV σLoSq σHiSq ε := underlineV_pos hLo hLe hε
  exact div_pos (mul_pos (mul_pos hN' (Real.exp_pos (-β))) hv) (add_pos hN' hε)

/-- Under `0 < NΩ`, `0 < ε`, and `0 < σLoSq ≤ σHiSq`, `cPlus` is strictly positive. -/
theorem cPlus_pos {NΩ : ℕ} {β ε σLoSq σHiSq : ℝ} (hN : 0 < NΩ) (hε : 0 < ε)
    (hLo : 0 < σLoSq) (hLe : σLoSq ≤ σHiSq) :
    0 < cPlus NΩ β ε σLoSq σHiSq := by
  rw [cPlus_def]
  have hN' : (0 : ℝ) < (NΩ : ℝ) := Nat.cast_pos.mpr hN
  have hv : 0 < underlineV σLoSq σHiSq ε := underlineV_pos hLo hLe hε
  exact div_pos hN' (add_pos (mul_pos (mul_pos hN' (Real.exp_pos (-β))) hv) hε)

/-- Under `0 < NΩ`, `0 ≤ β`, `0 < ε`, and `0 < σLoSq ≤ σHiSq`, `cMinus ≤ cPlus`. -/
theorem cMinus_le_cPlus {NΩ : ℕ} {β ε σLoSq σHiSq : ℝ} (hN : 0 < NΩ) (hβ : 0 ≤ β)
    (hε : 0 < ε) (hLo : 0 < σLoSq) (hLe : σLoSq ≤ σHiSq) :
    cMinus NΩ β ε σLoSq σHiSq ≤ cPlus NΩ β ε σLoSq σHiSq := by
  rw [cMinus_def, cPlus_def]
  have hN' : (0 : ℝ) < (NΩ : ℝ) := Nat.cast_pos.mpr hN
  have hexp : Real.exp (-β) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hvPos : 0 < underlineV σLoSq σHiSq ε := underlineV_pos hLo hLe hε
  have hvLe : underlineV σLoSq σHiSq ε ≤ 1 := underlineV_le_one hLo hLe hε
  have haLe : Real.exp (-β) * underlineV σLoSq σHiSq ε ≤ 1 := by
    calc
      Real.exp (-β) * underlineV σLoSq σHiSq ε ≤ 1 * underlineV σLoSq σHiSq ε :=
        mul_le_mul_of_nonneg_right hexp hvPos.le
      _ = underlineV σLoSq σHiSq ε := one_mul _
      _ ≤ 1 := hvLe
  have hnum : (NΩ : ℝ) * (Real.exp (-β) * underlineV σLoSq σHiSq ε) ≤ (NΩ : ℝ) := by
    simpa [mul_one] using mul_le_mul_of_nonneg_left haLe hN'.le
  have hden : 0 < (NΩ : ℝ) * Real.exp (-β) * underlineV σLoSq σHiSq ε + ε := by positivity
  have hdenLe : (NΩ : ℝ) * Real.exp (-β) * underlineV σLoSq σHiSq ε + ε ≤ (NΩ : ℝ) + ε := by
    linarith [show (NΩ : ℝ) * Real.exp (-β) * underlineV σLoSq σHiSq ε =
      (NΩ : ℝ) * (Real.exp (-β) * underlineV σLoSq σHiSq ε) by ring]
  have h1 : (NΩ : ℝ) * Real.exp (-β) * underlineV σLoSq σHiSq ε / ((NΩ : ℝ) + ε) ≤
      (NΩ : ℝ) / ((NΩ : ℝ) + ε) := by
    rw [mul_assoc]
    exact div_le_div_of_nonneg_right hnum (add_pos hN' hε).le
  have h2 : (NΩ : ℝ) / ((NΩ : ℝ) + ε) ≤
      (NΩ : ℝ) / ((NΩ : ℝ) * Real.exp (-β) * underlineV σLoSq σHiSq ε + ε) :=
    div_le_div_of_nonneg_left hN'.le hden hdenLe
  exact h1.trans h2

/-- When additionally `0 < β`, the strict inequality `cMinus < cPlus` holds. -/
theorem cMinus_lt_cPlus {NΩ : ℕ} {β ε σLoSq σHiSq : ℝ} (hN : 0 < NΩ) (hβ : 0 < β)
    (hε : 0 < ε) (hLo : 0 < σLoSq) (hLe : σLoSq ≤ σHiSq) :
    cMinus NΩ β ε σLoSq σHiSq < cPlus NΩ β ε σLoSq σHiSq := by
  rw [cMinus_def, cPlus_def]
  have hN' : (0 : ℝ) < (NΩ : ℝ) := Nat.cast_pos.mpr hN
  have hexpLt : Real.exp (-β) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hvPos : 0 < underlineV σLoSq σHiSq ε := underlineV_pos hLo hLe hε
  have hvLe : underlineV σLoSq σHiSq ε ≤ 1 := underlineV_le_one hLo hLe hε
  have haLt : Real.exp (-β) * underlineV σLoSq σHiSq ε < 1 := by
    calc
      Real.exp (-β) * underlineV σLoSq σHiSq ε ≤ Real.exp (-β) * 1 :=
        mul_le_mul_of_nonneg_left hvLe (Real.exp_pos (-β)).le
      _ = Real.exp (-β) := mul_one _
      _ < 1 := hexpLt
  have hnum : (NΩ : ℝ) * (Real.exp (-β) * underlineV σLoSq σHiSq ε) < (NΩ : ℝ) := by
    simpa [mul_one] using mul_lt_mul_of_pos_left haLt hN'
  have hdenPos : 0 < (NΩ : ℝ) * Real.exp (-β) * underlineV σLoSq σHiSq ε + ε := by
    have hpos : 0 < Real.exp (-β) * underlineV σLoSq σHiSq ε :=
      mul_pos (Real.exp_pos (-β)) hvPos
    linarith [mul_pos hN' hpos]
  have hdenLt : (NΩ : ℝ) * Real.exp (-β) * underlineV σLoSq σHiSq ε + ε < (NΩ : ℝ) + ε := by
    linarith [show (NΩ : ℝ) * Real.exp (-β) * underlineV σLoSq σHiSq ε =
      (NΩ : ℝ) * (Real.exp (-β) * underlineV σLoSq σHiSq ε) by ring]
  have h1 : (NΩ : ℝ) * Real.exp (-β) * underlineV σLoSq σHiSq ε / ((NΩ : ℝ) + ε) <
      (NΩ : ℝ) / ((NΩ : ℝ) + ε) := by
    rw [mul_assoc]
    exact div_lt_div_of_pos_right hnum (add_pos hN' hε)
  have h2 : (NΩ : ℝ) / ((NΩ : ℝ) + ε) <
      (NΩ : ℝ) / ((NΩ : ℝ) * Real.exp (-β) * underlineV σLoSq σHiSq ε + ε) :=
    div_lt_div_of_pos_left hN' hdenPos hdenLt
  exact h1.trans h2

end EquivalenceConstants

/-! ### 2. Weight Bounds Chain -/

section WeightBounds

private lemma convex_comb_mem_Icc {a b τ x y : ℝ} (hτ : τ ∈ Set.Icc 0 1)
    (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b) :
    (1 - τ) * x + τ * y ∈ Set.Icc a b := by
  have h1 : 0 ≤ 1 - τ := sub_nonneg.mpr hτ.2
  have h2 : 0 ≤ τ := hτ.1
  constructor
  · calc
      a = (1 - τ) * a + τ * a := by ring
      _ ≤ (1 - τ) * x + τ * y :=
        add_le_add (mul_le_mul_of_nonneg_left hx.1 h1) (mul_le_mul_of_nonneg_left hy.1 h2)
  · calc
      (1 - τ) * x + τ * y ≤ (1 - τ) * b + τ * b :=
        add_le_add (mul_le_mul_of_nonneg_left hx.2 h1) (mul_le_mul_of_nonneg_left hy.2 h2)
      _ = b := by ring

/-- Easy-favoring component weight lies in `[exp (-β), 1]` for `0 ≤ β` and `dTilde ∈ [0, 1]`. -/
theorem easyWeight_mem_Icc {β dTilde : ℝ} (hβ : 0 ≤ β) (hd : dTilde ∈ Set.Icc 0 1) :
    easyWeight β dTilde ∈ Set.Icc (Real.exp (-β)) 1 := by
  rw [easyWeight_def]
  constructor
  · exact Real.exp_le_exp.mpr (by nlinarith [hd.2])
  · exact Real.exp_le_one_iff.mpr (by nlinarith [hd.1])

/-- Hard-favoring component weight lies in `[exp (-β), 1]` for `0 ≤ β` and `dTilde ∈ [0, 1]`. -/
theorem hardWeight_mem_Icc {β dTilde : ℝ} (hβ : 0 ≤ β) (hd : dTilde ∈ Set.Icc 0 1) :
    hardWeight β dTilde ∈ Set.Icc (Real.exp (-β)) 1 := by
  rw [hardWeight_def]
  have hd' : 1 - dTilde ∈ Set.Icc 0 1 := ⟨sub_nonneg.mpr hd.2, by linarith [hd.1]⟩
  constructor
  · exact Real.exp_le_exp.mpr (by nlinarith [hd'.2])
  · exact Real.exp_le_one_iff.mpr (by nlinarith [hd'.1])

/-- Curriculum component weight lies in `[exp (-β), 1]` for `0 ≤ β`, `τ ∈ [0, 1]`, and
`dTilde ∈ [0, 1]`. -/
theorem clComponentWeight_mem_Icc {β τ dTilde : ℝ} (hβ : 0 ≤ β) (hτ : τ ∈ Set.Icc 0 1)
    (hd : dTilde ∈ Set.Icc 0 1) :
    clComponentWeight β τ dTilde ∈ Set.Icc (Real.exp (-β)) 1 := by
  rw [clComponentWeight_def]
  exact convex_comb_mem_Icc hτ (easyWeight_mem_Icc hβ hd) (hardWeight_mem_Icc hβ hd)

/-- Under `IsBoundedGMMVariances`, `precisionFactor` is bounded below by `underlineV`. -/
theorem precisionFactor_ge_underlineV {K : ℕ} [NeZero K] {σLoSq σHiSq ε : ℝ}
    {var : Fin K → ℝ≥0} (hε : 0 < ε) (hvar : IsBoundedGMMVariances σLoSq σHiSq var)
    (m : Fin K) :
    underlineV σLoSq σHiSq ε ≤ precisionFactor var ε m := by
  rw [underlineV_def, precisionFactor_def]
  rcases hvar with ⟨hLo, _, hbd⟩
  have hloPos : 0 < σLoSq + ε := add_pos hLo hε
  have hhiPos : 0 < σHiSq + ε := add_pos (lt_of_lt_of_le hLo (hbd m).1 |>.trans_le (hbd m).2) hε
  have hmPos : 0 < (var m : ℝ) + ε := add_pos (lt_of_lt_of_le hLo (hbd m).1) hε
  have hnum : (σHiSq + ε)⁻¹ ≤ ((var m : ℝ) + ε)⁻¹ :=
    inv_anti₀ hmPos (add_le_add (hbd m).2 le_rfl)
  have hsupLe :
      Finset.univ.sup' Finset.univ_nonempty (fun l : Fin K ↦ ((var l : ℝ) + ε)⁻¹) ≤
        (σLoSq + ε)⁻¹ := by
    refine Finset.sup'_le _ _ fun l _ ↦ ?_
    exact inv_anti₀ hloPos (add_le_add (hbd l).1 le_rfl)
  have hsupPos :
      0 < Finset.univ.sup' Finset.univ_nonempty (fun l : Fin K ↦ ((var l : ℝ) + ε)⁻¹) :=
    lt_of_lt_of_le (inv_pos.mpr hmPos)
      (Finset.le_sup' (fun l : Fin K ↦ ((var l : ℝ) + ε)⁻¹) (Finset.mem_univ m))
  have hdiv :
      (σHiSq + ε)⁻¹ / (σLoSq + ε)⁻¹ ≤
        ((var m : ℝ) + ε)⁻¹ /
          Finset.univ.sup' Finset.univ_nonempty (fun l : Fin K ↦ ((var l : ℝ) + ε)⁻¹) :=
    div_le_div₀ (inv_pos.mpr hmPos).le hnum hsupPos hsupLe
  have hid : (σLoSq + ε) / (σHiSq + ε) = (σHiSq + ε)⁻¹ / (σLoSq + ε)⁻¹ := by
    field_simp [hloPos.ne', hhiPos.ne']
  exact hid.symm ▸ hdiv

/-- Under `IsBoundedGMMVariances`, `precisionFactor` lies in `[underlineV, 1]`. -/
theorem precisionFactor_mem_Icc {K : ℕ} [NeZero K] {σLoSq σHiSq ε : ℝ} {var : Fin K → ℝ≥0}
    (hε : 0 < ε) (hvar : IsBoundedGMMVariances σLoSq σHiSq var) (m : Fin K) :
    precisionFactor var ε m ∈ Set.Icc (underlineV σLoSq σHiSq ε) 1 :=
  ⟨precisionFactor_ge_underlineV hε hvar m, precisionFactor_le_one var hε m⟩

/-- Effective modulated precision lies in `[vLo, 1]` whenever `v ∈ [vLo, 1]` and `τ ∈ [0, 1]`. -/
theorem effectivePrecision_mem_Icc {v vLo τ : ℝ} (hv : v ∈ Set.Icc vLo 1)
    (hτ : τ ∈ Set.Icc 0 1) :
    effectivePrecision v τ ∈ Set.Icc vLo 1 := by
  rw [effectivePrecision_def]
  have h1 : (1 : ℝ) ∈ Set.Icc vLo 1 := ⟨hv.1.trans hv.2, le_rfl⟩
  simpa [mul_one] using convex_comb_mem_Icc hτ hv h1

/-- Product bound for `combinedComponentWeight` from interval bounds on both factors. -/
theorem combinedComponentWeight_mem_Icc_of_mem {wCL vTilde wLo vLo : ℝ} (hwLo : 0 ≤ wLo)
    (hvLo : 0 ≤ vLo) (hw : wCL ∈ Set.Icc wLo 1) (hv : vTilde ∈ Set.Icc vLo 1) :
    combinedComponentWeight wCL vTilde ∈ Set.Icc (wLo * vLo) 1 := by
  rw [combinedComponentWeight_def]
  constructor
  · exact mul_le_mul hw.1 hv.1 hvLo (hwLo.trans hw.1)
  · calc
      wCL * vTilde ≤ 1 * vTilde := mul_le_mul_of_nonneg_right hw.2 (hvLo.trans hv.1)
      _ = vTilde := one_mul _
      _ ≤ 1 := hv.2

/-- Combined component weight lies in `[exp (-β) * underlineV, 1]`. -/
theorem combinedComponentWeight_mem_Icc {K : ℕ} [NeZero K] {σLoSq σHiSq β ε τ dTilde : ℝ}
    {var : Fin K → ℝ≥0} (hβ : 0 ≤ β) (hε : 0 < ε) (hτ : τ ∈ Set.Icc 0 1)
    (hd : dTilde ∈ Set.Icc 0 1) (hvar : IsBoundedGMMVariances σLoSq σHiSq var) (m : Fin K) :
    combinedComponentWeight (clComponentWeight β τ dTilde)
        (effectivePrecision (precisionFactor var ε m) τ) ∈
      Set.Icc (Real.exp (-β) * underlineV σLoSq σHiSq ε) 1 := by
  have hvLo : 0 ≤ underlineV σLoSq σHiSq ε :=
    (underlineV_pos (isBoundedGMMVariances_iff.mp hvar).1
      (isBoundedGMMVariances_iff.mp hvar).2.1 hε).le
  exact combinedComponentWeight_mem_Icc_of_mem (Real.exp_pos (-β)).le hvLo
    (clComponentWeight_mem_Icc hβ hτ hd)
    (effectivePrecision_mem_Icc (precisionFactor_mem_Icc hε hvar m) hτ)

/-- Any convex combination of component weights via nonnegative weights summing to `1` preserves
interval membership. -/
theorem rawSampleWeight_mem_Icc_of_mem {K N : ℕ} {γ : Fin N → Fin K → ℝ} {wComp : Fin K → ℝ}
    {a b : ℝ} {i : Fin N} (hγNonneg : ∀ m, 0 ≤ γ i m) (hγSum : ∑ m : Fin K, γ i m = 1)
    (hw : ∀ m, wComp m ∈ Set.Icc a b) :
    rawSampleWeight γ wComp i ∈ Set.Icc a b := by
  rw [rawSampleWeight_def]
  constructor
  · calc
      a = (∑ m : Fin K, γ i m) * a := by rw [hγSum, one_mul]
      _ = ∑ m : Fin K, γ i m * a := Finset.sum_mul ..
      _ ≤ ∑ m : Fin K, γ i m * wComp m :=
        Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_left (hw m).1 (hγNonneg m)
  · calc
      ∑ m : Fin K, γ i m * wComp m ≤ ∑ m : Fin K, γ i m * b :=
        Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_left (hw m).2 (hγNonneg m)
      _ = (∑ m : Fin K, γ i m) * b := (Finset.sum_mul ..).symm
      _ = b := by rw [hγSum, one_mul]

/-- Pre-normalized CGM sample weight lies in `[exp (-β) * underlineV, 1]`. -/
theorem rawSampleWeight_mem_Icc {K N : ℕ} [NeZero K] {σLoSq σHiSq β ε τ : ℝ}
    (mix : StdSimplex ℝ≥0 (Fin K)) (μ : Fin K → ℝ) {var : Fin K → ℝ≥0}
    (rSnap : Fin N → ℝ) (hβ : 0 ≤ β) (hε : 0 < ε) (hτ : τ ∈ Set.Icc 0 1)
    (hvar : IsBoundedGMMVariances σLoSq σHiSq var) (i : Fin N) :
    rawSampleWeight (gmmResponsibility mix μ var rSnap)
        (fun m ↦ combinedComponentWeight
          (clComponentWeight β τ (normalizedDifficulty
            (componentDifficulty (gmmResponsibility mix μ var rSnap) rSnap ε) ε m))
          (effectivePrecision (precisionFactor var ε m) τ)) i ∈
      Set.Icc (Real.exp (-β) * underlineV σLoSq σHiSq ε) 1 := by
  refine rawSampleWeight_mem_Icc_of_mem
    (fun m ↦ gmmResponsibility_nonneg mix μ var rSnap i m)
    (gmmResponsibility_sum_eq_one mix μ hvar.ne_zero rSnap i) ?_
  intro m
  exact combinedComponentWeight_mem_Icc hβ hε hτ
    (normalizedDifficulty_mem_Icc _ hε m) hvar m

/-- Normalization maps raw weights in `[a, 1]` (`0 ≤ a`, `0 < ε`) to
`[N * a / (N + ε), N / (N * a + ε)]`. -/
theorem normalizedSampleWeight_mem_Icc {N : ℕ} {wRaw : Fin N → ℝ} {a ε : ℝ} (ha : 0 ≤ a)
    (hε : 0 < ε) (hw : ∀ j : Fin N, wRaw j ∈ Set.Icc a 1) (i : Fin N) :
    normalizedSampleWeight wRaw ε i ∈
      Set.Icc ((N : ℝ) * a / ((N : ℝ) + ε)) ((N : ℝ) / ((N : ℝ) * a + ε)) := by
  rw [normalizedSampleWeight_def]
  have hN : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hsumLo : (N : ℝ) * a ≤ ∑ j : Fin N, wRaw j := by
    calc
      (N : ℝ) * a = ∑ _j : Fin N, a := by simp
      _ ≤ ∑ j : Fin N, wRaw j := Finset.sum_le_sum fun j _ ↦ (hw j).1
  have hsumHi : ∑ j : Fin N, wRaw j ≤ (N : ℝ) := by
    calc
      ∑ j : Fin N, wRaw j ≤ ∑ _j : Fin N, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ (hw j).2
      _ = (N : ℝ) := by simp
  have hsumNonneg : 0 ≤ ∑ j : Fin N, wRaw j :=
    Finset.sum_nonneg fun j _ ↦ ha.trans (hw j).1
  have hdenPos : 0 < (∑ j : Fin N, wRaw j) + ε := add_pos_of_nonneg_of_pos hsumNonneg hε
  have hloDenPos : 0 < (N : ℝ) * a + ε := add_pos_of_nonneg_of_pos (mul_nonneg hN ha) hε
  constructor
  · exact div_le_div₀ (mul_nonneg hN (ha.trans (hw i).1))
      (mul_le_mul_of_nonneg_left (hw i).1 hN) hdenPos (add_le_add hsumHi le_rfl)
  · have hnum : (N : ℝ) * wRaw i ≤ (N : ℝ) := by
      simpa [mul_one] using mul_le_mul_of_nonneg_left (hw i).2 hN
    exact div_le_div₀ hN hnum hloDenPos (add_le_add hsumLo le_rfl)

/-- Every final normalized CGM sample weight lies in `[cMinus, cPlus]`. -/
theorem cgmSampleWeights_mem_Icc {K NΩ : ℕ} [NeZero K] {σLoSq σHiSq β ε τ : ℝ}
    (mix : StdSimplex ℝ≥0 (Fin K)) (μ : Fin K → ℝ) {var : Fin K → ℝ≥0}
    (rSnap : Fin NΩ → ℝ) (hβ : 0 ≤ β) (hε : 0 < ε) (hτ : τ ∈ Set.Icc 0 1)
    (hvar : IsBoundedGMMVariances σLoSq σHiSq var) (i : Fin NΩ) :
    cgmSampleWeights mix μ var rSnap β ε τ i ∈
      Set.Icc (cMinus NΩ β ε σLoSq σHiSq) (cPlus NΩ β ε σLoSq σHiSq) := by
  rw [cgmSampleWeights_def, cMinus_def, cPlus_def]
  have ha : 0 ≤ Real.exp (-β) * underlineV σLoSq σHiSq ε :=
    mul_nonneg (Real.exp_pos (-β)).le
      (underlineV_pos (isBoundedGMMVariances_iff.mp hvar).1
        (isBoundedGMMVariances_iff.mp hvar).2.1 hε).le
  have hmem := normalizedSampleWeight_mem_Icc ha hε
    (fun j ↦ rawSampleWeight_mem_Icc mix μ rSnap hβ hε hτ hvar j) i
  simpa [mul_assoc] using hmem

end WeightBounds

/-! ### 3. Loss Equivalence, Minimizer Transfer, and Zero-Loss Consistency -/

section LossEquivalenceTheorems

/-- Pointwise sample-weight bounds `a ≤ w i ≤ b` imply `a * L(r) ≤ L^w(r) ≤ b * L(r)`. -/
theorem weightedEmpiricalLoss_bounds_of_mem_Icc {N : ℕ} {w r : Fin N → ℝ} {a b : ℝ}
    (hw : ∀ i : Fin N, w i ∈ Set.Icc a b) :
    a * unweightedEmpiricalLoss r ≤ weightedEmpiricalLoss w r ∧
      weightedEmpiricalLoss w r ≤ b * unweightedEmpiricalLoss r := by
  rw [unweightedEmpiricalLoss_def, weightedEmpiricalLoss_def]
  have hinv : (0 : ℝ) ≤ ((N : ℕ) : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg N)
  constructor
  · have hsum : a * ∑ i : Fin N, r i ^ 2 ≤ ∑ i : Fin N, w i * r i ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_right (hw i).1 (sq_nonneg (r i))
    calc
      a * (((N : ℕ) : ℝ)⁻¹ * ∑ i : Fin N, r i ^ 2) =
          ((N : ℕ) : ℝ)⁻¹ * (a * ∑ i : Fin N, r i ^ 2) := by ring
      _ ≤ ((N : ℕ) : ℝ)⁻¹ * ∑ i : Fin N, w i * r i ^ 2 := mul_le_mul_of_nonneg_left hsum hinv
  · have hsum : ∑ i : Fin N, w i * r i ^ 2 ≤ b * ∑ i : Fin N, r i ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_right (hw i).2 (sq_nonneg (r i))
    calc
      ((N : ℕ) : ℝ)⁻¹ * ∑ i : Fin N, w i * r i ^ 2 ≤
          ((N : ℕ) : ℝ)⁻¹ * (b * ∑ i : Fin N, r i ^ 2) := mul_le_mul_of_nonneg_left hsum hinv
      _ = b * (((N : ℕ) : ℝ)⁻¹ * ∑ i : Fin N, r i ^ 2) := by ring

/-- Explicit two-sided equivalence between the CGM-weighted empirical PDE loss and the standard
unweighted empirical PDE loss via constants `cMinus` and `cPlus`. -/
theorem weightedEmpiricalLoss_cgm_bounds {K NΩ : ℕ} [NeZero K] {σLoSq σHiSq β ε τ : ℝ}
    (hN : 0 < NΩ) (hβ : 0 ≤ β) (hε : 0 < ε) (hτ : τ ∈ Set.Icc 0 1)
    (mix : StdSimplex ℝ≥0 (Fin K)) (μ : Fin K → ℝ) {var : Fin K → ℝ≥0}
    (hvar : IsBoundedGMMVariances σLoSq σHiSq var) (rSnap rCur : Fin NΩ → ℝ) :
    cMinus NΩ β ε σLoSq σHiSq * unweightedEmpiricalLoss rCur ≤
        weightedEmpiricalLoss (cgmSampleWeights mix μ var rSnap β ε τ) rCur ∧
      weightedEmpiricalLoss (cgmSampleWeights mix μ var rSnap β ε τ) rCur ≤
        cPlus NΩ β ε σLoSq σHiSq * unweightedEmpiricalLoss rCur := by
  have hw := cgmSampleWeights_mem_Icc mix μ rSnap hβ hε hτ hvar
  rw [unweightedEmpiricalLoss_def, weightedEmpiricalLoss_def]
  have hinv : (0 : ℝ) < ((NΩ : ℕ) : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hN)
  constructor
  · have hsum :
        cMinus NΩ β ε σLoSq σHiSq * ∑ i : Fin NΩ, rCur i ^ 2 ≤
          ∑ i : Fin NΩ, cgmSampleWeights mix μ var rSnap β ε τ i * rCur i ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_right (hw i).1 (sq_nonneg (rCur i))
    calc
      cMinus NΩ β ε σLoSq σHiSq * (((NΩ : ℕ) : ℝ)⁻¹ * ∑ i : Fin NΩ, rCur i ^ 2) =
          ((NΩ : ℕ) : ℝ)⁻¹ * (cMinus NΩ β ε σLoSq σHiSq * ∑ i : Fin NΩ, rCur i ^ 2) := by ring
      _ ≤ ((NΩ : ℕ) : ℝ)⁻¹ *
          ∑ i : Fin NΩ, cgmSampleWeights mix μ var rSnap β ε τ i * rCur i ^ 2 :=
        mul_le_mul_of_nonneg_left hsum hinv.le
  · have hsum :
        ∑ i : Fin NΩ, cgmSampleWeights mix μ var rSnap β ε τ i * rCur i ^ 2 ≤
          cPlus NΩ β ε σLoSq σHiSq * ∑ i : Fin NΩ, rCur i ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_right (hw i).2 (sq_nonneg (rCur i))
    calc
      ((NΩ : ℕ) : ℝ)⁻¹ *
            ∑ i : Fin NΩ, cgmSampleWeights mix μ var rSnap β ε τ i * rCur i ^ 2 ≤
          ((NΩ : ℕ) : ℝ)⁻¹ * (cPlus NΩ β ε σLoSq σHiSq * ∑ i : Fin NΩ, rCur i ^ 2) :=
        mul_le_mul_of_nonneg_left hsum hinv.le
      _ = cPlus NΩ β ε σLoSq σHiSq * (((NΩ : ℕ) : ℝ)⁻¹ * ∑ i : Fin NΩ, rCur i ^ 2) := by ring

/-- Existence of uniform equivalence constants `0 < cLo ≤ cHi` depending only on
`(NΩ, β, ε, σLoSq, σHiSq)` across all mixture counts, GMM parameters, curriculum schedules, and
residuals. -/
theorem exists_uniform_loss_equivalence {NΩ : ℕ} {β ε σLoSq σHiSq : ℝ} (hN : 0 < NΩ)
    (hβ : 0 < β) (hε : 0 < ε) (hLo : 0 < σLoSq) (hLe : σLoSq ≤ σHiSq) :
    ∃ cLo cHi, 0 < cLo ∧ cLo ≤ cHi ∧
      ∀ (K : ℕ) [NeZero K] (mix : StdSimplex ℝ≥0 (Fin K)) (μ : Fin K → ℝ)
        (var : Fin K → ℝ≥0), IsBoundedGMMVariances σLoSq σHiSq var →
          ∀ τ ∈ Set.Icc 0 1, ∀ (rSnap rCur : Fin NΩ → ℝ),
            cLo * unweightedEmpiricalLoss rCur ≤
                weightedEmpiricalLoss (cgmSampleWeights mix μ var rSnap β ε τ) rCur ∧
              weightedEmpiricalLoss (cgmSampleWeights mix μ var rSnap β ε τ) rCur ≤
                cHi * unweightedEmpiricalLoss rCur := by
  refine ⟨cMinus NΩ β ε σLoSq σHiSq, cPlus NΩ β ε σLoSq σHiSq,
    cMinus_pos hN hε hLo hLe, cMinus_le_cPlus hN hβ.le hε hLo hLe, ?_⟩
  intro K _ mix μ var hvar τ hτ rSnap rCur
  exact weightedEmpiricalLoss_cgm_bounds hN hβ.le hε hτ mix μ hvar rSnap rCur

/-- Two-sided CGM loss equivalence specialized directly to PDE collocation residuals
`pdeResidual D uHat f θ (z i)` and curriculum schedule `curriculumParam k kMax cSat`. -/
theorem weightedEmpiricalLoss_cgm_pdeResidual_bounds {d p K NΩ : ℕ} [NeZero K]
    {σLoSq σHiSq β ε cSat : ℝ} (hN : 0 < NΩ) (hβ : 0 ≤ β) (hε : 0 < ε) (hc : 0 ≤ cSat)
    (k kMax : ℕ) (mix : StdSimplex ℝ≥0 (Fin K)) (μ : Fin K → ℝ) {var : Fin K → ℝ≥0}
    (hvar : IsBoundedGMMVariances σLoSq σHiSq var)
    (D : (EuclideanSpace ℝ (Fin d) × ℝ → ℝ) → EuclideanSpace ℝ (Fin d) × ℝ → ℝ)
    (uHat : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d) × ℝ → ℝ)
    (f : EuclideanSpace ℝ (Fin d) × ℝ → ℝ)
    (z : Fin NΩ → EuclideanSpace ℝ (Fin d) × ℝ)
    (θPrev θ : EuclideanSpace ℝ (Fin p)) :
    let rSnap : Fin NΩ → ℝ := fun i ↦ pdeResidual D uHat f θPrev (z i)
    let rCur : Fin NΩ → ℝ := fun i ↦ pdeResidual D uHat f θ (z i)
    let τ : ℝ := curriculumParam k kMax cSat
    cMinus NΩ β ε σLoSq σHiSq * unweightedEmpiricalLoss rCur ≤
        weightedEmpiricalLoss (cgmSampleWeights mix μ var rSnap β ε τ) rCur ∧
      weightedEmpiricalLoss (cgmSampleWeights mix μ var rSnap β ε τ) rCur ≤
        cPlus NΩ β ε σLoSq σHiSq * unweightedEmpiricalLoss rCur :=
  weightedEmpiricalLoss_cgm_bounds hN hβ hε (curriculumParam_mem_Icc k kMax hc) mix μ hvar _ _

private lemma approx_minimizer_transfer {N : ℕ} {w r₁ r₂ : Fin N → ℝ} {cLo cHi δ : ℝ}
    (hcLo : 0 < cLo) (h1 : cLo * unweightedEmpiricalLoss r₁ ≤ weightedEmpiricalLoss w r₁)
    (h2 : weightedEmpiricalLoss w r₂ ≤ cHi * unweightedEmpiricalLoss r₂)
    (hopt : weightedEmpiricalLoss w r₁ ≤ weightedEmpiricalLoss w r₂ + δ) :
    unweightedEmpiricalLoss r₁ ≤
      (cHi / cLo) * unweightedEmpiricalLoss r₂ + δ / cLo := by
  have hle : cLo * unweightedEmpiricalLoss r₁ ≤ cHi * unweightedEmpiricalLoss r₂ + δ :=
    h1.trans (hopt.trans (add_le_add h2 le_rfl))
  have hdiv :
      unweightedEmpiricalLoss r₁ ≤ (cHi * unweightedEmpiricalLoss r₂ + δ) / cLo :=
    (le_div_iff₀ hcLo).mpr (by linarith)
  calc
    unweightedEmpiricalLoss r₁ ≤ (cHi * unweightedEmpiricalLoss r₂ + δ) / cLo := hdiv
    _ = (cHi / cLo) * unweightedEmpiricalLoss r₂ + δ / cLo := by ring

private lemma weighted_approx_minimizer_transfer {N : ℕ} {w r₁ r₂ : Fin N → ℝ} {cLo cHi δ : ℝ}
    (hcLo : 0 < cLo) (hcHi : 0 ≤ cHi)
    (h1 : weightedEmpiricalLoss w r₁ ≤ cHi * unweightedEmpiricalLoss r₁)
    (h2 : cLo * unweightedEmpiricalLoss r₂ ≤ weightedEmpiricalLoss w r₂)
    (hopt : unweightedEmpiricalLoss r₁ ≤ unweightedEmpiricalLoss r₂ + δ) :
    weightedEmpiricalLoss w r₁ ≤
      (cHi / cLo) * weightedEmpiricalLoss w r₂ + cHi * δ := by
  have h2' : unweightedEmpiricalLoss r₂ ≤ weightedEmpiricalLoss w r₂ / cLo :=
    (le_div_iff₀ hcLo).mpr (by linarith)
  have hle : weightedEmpiricalLoss w r₁ ≤ cHi * (unweightedEmpiricalLoss r₂ + δ) :=
    h1.trans (mul_le_mul_of_nonneg_left hopt hcHi)
  calc
    weightedEmpiricalLoss w r₁ ≤ cHi * (unweightedEmpiricalLoss r₂ + δ) := hle
    _ ≤ cHi * (weightedEmpiricalLoss w r₂ / cLo + δ) :=
      mul_le_mul_of_nonneg_left (add_le_add h2' le_rfl) hcHi
    _ = (cHi / cLo) * weightedEmpiricalLoss w r₂ + cHi * δ := by ring

/-- Weighted-to-unweighted approximate-minimizer transfer for CGM: any `δ`-approximate minimizer
of the CGM-weighted PDE loss is a `(c_+ / c_-)`, `(δ / c_-)` approximate minimizer of the
standard unweighted PDE loss. -/
theorem cgm_approx_minimizer_transfer {K NΩ : ℕ} [NeZero K] {σLoSq σHiSq β ε τ δ : ℝ}
    (hN : 0 < NΩ) (hβ : 0 ≤ β) (hε : 0 < ε) (hτ : τ ∈ Set.Icc 0 1)
    (mix : StdSimplex ℝ≥0 (Fin K)) (μ : Fin K → ℝ) {var : Fin K → ℝ≥0}
    (hvar : IsBoundedGMMVariances σLoSq σHiSq var) (rSnap r₁ r₂ : Fin NΩ → ℝ)
    (hopt :
      weightedEmpiricalLoss (cgmSampleWeights mix μ var rSnap β ε τ) r₁ ≤
        weightedEmpiricalLoss (cgmSampleWeights mix μ var rSnap β ε τ) r₂ + δ) :
    unweightedEmpiricalLoss r₁ ≤
      (cPlus NΩ β ε σLoSq σHiSq / cMinus NΩ β ε σLoSq σHiSq) *
          unweightedEmpiricalLoss r₂ +
        δ / cMinus NΩ β ε σLoSq σHiSq := by
  have hb1 := weightedEmpiricalLoss_cgm_bounds hN hβ hε hτ mix μ hvar rSnap r₁
  have hb2 := weightedEmpiricalLoss_cgm_bounds hN hβ hε hτ mix μ hvar rSnap r₂
  have hlo := (isBoundedGMMVariances_iff.mp hvar).1
  have hle := (isBoundedGMMVariances_iff.mp hvar).2.1
  exact approx_minimizer_transfer (cMinus_pos hN hε hlo hle) hb1.1 hb2.2 hopt

/-- Unweighted-to-weighted approximate-minimizer transfer for CGM: any `δ`-approximate minimizer
of the standard unweighted PDE loss is a `(c_+ / c_-)`, `(c_+ * δ)` approximate minimizer of the
CGM-weighted PDE loss. -/
theorem cgm_weighted_approx_minimizer_transfer {K NΩ : ℕ} [NeZero K] {σLoSq σHiSq β ε τ δ : ℝ}
    (hN : 0 < NΩ) (hβ : 0 ≤ β) (hε : 0 < ε) (hτ : τ ∈ Set.Icc 0 1)
    (mix : StdSimplex ℝ≥0 (Fin K)) (μ : Fin K → ℝ) {var : Fin K → ℝ≥0}
    (hvar : IsBoundedGMMVariances σLoSq σHiSq var) (rSnap r₁ r₂ : Fin NΩ → ℝ)
    (hopt : unweightedEmpiricalLoss r₁ ≤ unweightedEmpiricalLoss r₂ + δ) :
    weightedEmpiricalLoss (cgmSampleWeights mix μ var rSnap β ε τ) r₁ ≤
      (cPlus NΩ β ε σLoSq σHiSq / cMinus NΩ β ε σLoSq σHiSq) *
          weightedEmpiricalLoss (cgmSampleWeights mix μ var rSnap β ε τ) r₂ +
        cPlus NΩ β ε σLoSq σHiSq * δ := by
  have hb1 := weightedEmpiricalLoss_cgm_bounds hN hβ hε hτ mix μ hvar rSnap r₁
  have hb2 := weightedEmpiricalLoss_cgm_bounds hN hβ hε hτ mix μ hvar rSnap r₂
  have hlo := (isBoundedGMMVariances_iff.mp hvar).1
  have hle := (isBoundedGMMVariances_iff.mp hvar).2.1
  exact weighted_approx_minimizer_transfer (cMinus_pos hN hε hlo hle)
    (cPlus_pos hN hε hlo hle).le hb1.2 hb2.1 hopt

/-- General squeeze consistency for any weight sequence uniformly bounded below by `cLo > 0`. -/
theorem tendsto_unweightedEmpiricalLoss_zero_of_lower_bound {N : ℕ} {w : ℕ → Fin N → ℝ}
    {r : ℕ → Fin N → ℝ} {cLo : ℝ} (hcLo : 0 < cLo)
    (hbnd : ∀ n : ℕ, cLo * unweightedEmpiricalLoss (r n) ≤ weightedEmpiricalLoss (w n) (r n))
    (hlim : Tendsto (fun n ↦ weightedEmpiricalLoss (w n) (r n)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ unweightedEmpiricalLoss (r n)) atTop (𝓝 0) := by
  have hupper : Tendsto (fun n ↦ cLo⁻¹ * weightedEmpiricalLoss (w n) (r n)) atTop (𝓝 0) := by
    simpa [mul_zero] using hlim.const_mul cLo⁻¹
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper ?_ ?_
  · intro n
    exact unweightedEmpiricalLoss_nonneg (r n)
  · intro n
    have hmul :
        cLo⁻¹ * (cLo * unweightedEmpiricalLoss (r n)) ≤
          cLo⁻¹ * weightedEmpiricalLoss (w n) (r n) :=
      mul_le_mul_of_nonneg_left (hbnd n) (inv_pos.mpr hcLo).le
    simpa [inv_mul_cancel_left₀ hcLo.ne'] using hmul

/-- Zero-loss consistency for fixed CGM weights: if the CGM-weighted empirical PDE loss converges
to `0`, then the standard unweighted empirical PDE loss converges to `0`. -/
theorem tendsto_unweightedEmpiricalLoss_zero_of_weighted {K NΩ : ℕ} [NeZero K]
    {σLoSq σHiSq β ε τ : ℝ} (hN : 0 < NΩ) (hβ : 0 ≤ β) (hε : 0 < ε) (hτ : τ ∈ Set.Icc 0 1)
    (mix : StdSimplex ℝ≥0 (Fin K)) (μ : Fin K → ℝ) {var : Fin K → ℝ≥0}
    (hvar : IsBoundedGMMVariances σLoSq σHiSq var) (rSnap : Fin NΩ → ℝ)
    {rCur : ℕ → Fin NΩ → ℝ}
    (hlim : Tendsto
      (fun n ↦ weightedEmpiricalLoss (cgmSampleWeights mix μ var rSnap β ε τ) (rCur n))
      atTop (𝓝 0)) :
    Tendsto (fun n ↦ unweightedEmpiricalLoss (rCur n)) atTop (𝓝 0) := by
  have hcPos : 0 < cMinus NΩ β ε σLoSq σHiSq :=
    cMinus_pos hN hε (isBoundedGMMVariances_iff.mp hvar).1 (isBoundedGMMVariances_iff.mp hvar).2.1
  refine tendsto_unweightedEmpiricalLoss_zero_of_lower_bound hcPos ?_ hlim
  intro n
  exact (weightedEmpiricalLoss_cgm_bounds hN hβ hε hτ mix μ hvar rSnap (rCur n)).1

/-- Zero-loss consistency for sequence-varying GMM parameters: if the weighted loss under varying
`(K n, mix n, μ n, var n, rSnap n, τ n)` sharing `(β, ε, σLoSq, σHiSq)` converges to `0`, then
the standard unweighted empirical PDE loss converges to `0`. -/
theorem tendsto_unweightedEmpiricalLoss_zero_of_weighted_seq {NΩ : ℕ} {σLoSq σHiSq β ε : ℝ}
    (hN : 0 < NΩ) (hβ : 0 ≤ β) (hε : 0 < ε) (K : ℕ → ℕ) [∀ n, NeZero (K n)]
    (mix : ∀ n, StdSimplex ℝ≥0 (Fin (K n))) (μ : ∀ n, Fin (K n) → ℝ)
    (var : ∀ n, Fin (K n) → ℝ≥0) (hvar : ∀ n, IsBoundedGMMVariances σLoSq σHiSq (var n))
    (τ : ℕ → ℝ) (hτ : ∀ n, τ n ∈ Set.Icc 0 1) (rSnap rCur : ℕ → Fin NΩ → ℝ)
    (hlim : Tendsto
      (fun n ↦ weightedEmpiricalLoss
        (cgmSampleWeights (mix n) (μ n) (var n) (rSnap n) β ε (τ n)) (rCur n))
      atTop (𝓝 0)) :
    Tendsto (fun n ↦ unweightedEmpiricalLoss (rCur n)) atTop (𝓝 0) := by
  have hvar0 := hvar 0
  have hcPos : 0 < cMinus NΩ β ε σLoSq σHiSq :=
    cMinus_pos hN hε (isBoundedGMMVariances_iff.mp hvar0).1
      (isBoundedGMMVariances_iff.mp hvar0).2.1
  refine tendsto_unweightedEmpiricalLoss_zero_of_lower_bound hcPos ?_ hlim
  intro n
  exact (weightedEmpiricalLoss_cgm_bounds hN hβ hε (hτ n) (mix n) (μ n) (hvar n)
    (rSnap n) (rCur n)).1

end LossEquivalenceTheorems

/-! ### 4. ReLoBRaLo Adaptive Loss Balancing Properties -/

section ReLoBRaLoProperties

/-- ReLoBRaLo EMA preserves nonnegativity when `α ∈ [0, 1]`. -/
theorem relobraloEMA_nonneg {α LPrev LCurr : ℝ} (hα : α ∈ Set.Icc 0 1) (hPrev : 0 ≤ LPrev)
    (hCurr : 0 ≤ LCurr) :
    0 ≤ relobraloEMA α LPrev LCurr := by
  rw [relobraloEMA_def]
  exact add_nonneg (mul_nonneg hα.1 hPrev) (mul_nonneg (sub_nonneg.mpr hα.2) hCurr)

/-- ReLoBRaLo relative ratio is nonnegative for nonnegative losses and `0 < ε`. -/
theorem relobraloRatio_nonneg {L LRef ε : ℝ} (hL : 0 ≤ L) (hRef : 0 ≤ LRef) (hε : 0 < ε) :
    0 ≤ relobraloRatio L LRef ε := by
  rw [relobraloRatio_def]
  exact div_nonneg hL (add_pos_of_nonneg_of_pos hRef hε).le

/-- Every ReLoBRaLo softmax loss weight is strictly positive. -/
theorem relobraloWeight_pos {C : ℕ} (L LRef : Fin C → ℝ) (ε κ : ℝ) (c : Fin C) :
    0 < relobraloWeight L LRef ε κ c := by
  rw [relobraloWeight_def]
  have hC : (0 : ℝ) < (C : ℝ) := Nat.cast_pos.mpr (Fin.pos c)
  have hnum : 0 < (C : ℝ) * Real.exp (relobraloRatio (L c) (LRef c) ε / κ) :=
    mul_pos hC (Real.exp_pos _)
  have hden : 0 < ∑ c' : Fin C, Real.exp (relobraloRatio (L c') (LRef c') ε / κ) :=
    Finset.sum_pos (fun c' _ ↦ Real.exp_pos _) ⟨c, Finset.mem_univ c⟩
  exact div_pos hnum hden

/-- The ReLoBRaLo adaptive weights across `C` loss components sum to `C`. -/
theorem relobraloWeight_sum_eq {C : ℕ} (L LRef : Fin C → ℝ) (ε κ : ℝ) :
    ∑ c : Fin C, relobraloWeight L LRef ε κ c = (C : ℝ) := by
  by_cases hC : C = 0
  · subst hC
    simp
  · simp only [relobraloWeight_def, ← Finset.sum_div, ← Finset.mul_sum]
    have hne : (Finset.univ : Finset (Fin C)).Nonempty :=
      ⟨⟨0, Nat.pos_of_ne_zero hC⟩, Finset.mem_univ _⟩
    have hden : ∑ c' : Fin C, Real.exp (relobraloRatio (L c') (LRef c') ε / κ) ≠ 0 :=
      (Finset.sum_pos (fun c' _ ↦ Real.exp_pos _) hne).ne'
    rw [mul_div_assoc, div_self hden, mul_one]

/-- Every ReLoBRaLo softmax loss weight is bounded above by `C`. -/
theorem relobraloWeight_le {C : ℕ} (L LRef : Fin C → ℝ) (ε κ : ℝ) (c : Fin C) :
    relobraloWeight L LRef ε κ c ≤ (C : ℝ) := by
  rw [relobraloWeight_def]
  have hle : Real.exp (relobraloRatio (L c) (LRef c) ε / κ) ≤
      ∑ c' : Fin C, Real.exp (relobraloRatio (L c') (LRef c') ε / κ) :=
    Finset.single_le_sum
      (fun c' _ ↦ (Real.exp_pos (relobraloRatio (L c') (LRef c') ε / κ)).le)
      (Finset.mem_univ c)
  have hden : 0 < ∑ c' : Fin C, Real.exp (relobraloRatio (L c') (LRef c') ε / κ) :=
    Finset.sum_pos (fun c' _ ↦ Real.exp_pos _) ⟨c, Finset.mem_univ c⟩
  calc
    (C : ℝ) * Real.exp (relobraloRatio (L c) (LRef c) ε / κ) /
        ∑ c' : Fin C, Real.exp (relobraloRatio (L c') (LRef c') ε / κ) =
        (C : ℝ) * (Real.exp (relobraloRatio (L c) (LRef c) ε / κ) /
          ∑ c' : Fin C, Real.exp (relobraloRatio (L c') (LRef c') ε / κ)) := mul_div_assoc ..
    _ ≤ (C : ℝ) * 1 :=
      mul_le_mul_of_nonneg_left ((div_le_one hden).mpr hle) (Nat.cast_nonneg C)
    _ = (C : ℝ) := mul_one _

/-- The composite CGMPINN total loss assembled from CGM sample weights and ReLoBRaLo balancing
weights is always nonnegative, so `LInf = 0` is automatic. -/
theorem totalLoss_cgm_relobralo_nonneg {d p K NΩ NBC NIC : ℕ} [NeZero K]
    {σLoSq σHiSq β ε cSat εR κ : ℝ} (hN : 0 < NΩ) (hβ : 0 ≤ β) (hε : 0 < ε) (hc : 0 ≤ cSat)
    (k kMax : ℕ) (mix : StdSimplex ℝ≥0 (Fin K)) (μ : Fin K → ℝ) {var : Fin K → ℝ≥0}
    (hvar : IsBoundedGMMVariances σLoSq σHiSq var)
    (D : (EuclideanSpace ℝ (Fin d) × ℝ → ℝ) → EuclideanSpace ℝ (Fin d) × ℝ → ℝ)
    (B : (EuclideanSpace ℝ (Fin d) × ℝ → ℝ) → EuclideanSpace ℝ (Fin d) × ℝ → ℝ)
    (uHat : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d) × ℝ → ℝ)
    (f g : EuclideanSpace ℝ (Fin d) × ℝ → ℝ) (u₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (zPDE : Fin NΩ → EuclideanSpace ℝ (Fin d) × ℝ)
    (zBC : Fin NBC → EuclideanSpace ℝ (Fin d) × ℝ) (xIC : Fin NIC → EuclideanSpace ℝ (Fin d))
    (θPrev θ : EuclideanSpace ℝ (Fin p)) (L LRef : Fin 3 → ℝ) :
    let rSnap : Fin NΩ → ℝ := fun i ↦ pdeResidual D uHat f θPrev (zPDE i)
    let rPDE : Fin NΩ → ℝ := fun i ↦ pdeResidual D uHat f θ (zPDE i)
    let rBC : Fin NBC → ℝ := fun j ↦ bcResidual B uHat g θ (zBC j)
    let rIC : Fin NIC → ℝ := fun l ↦ icResidual uHat u₀ θ (xIC l)
    let w := cgmSampleWeights mix μ var rSnap β ε (curriculumParam k kMax cSat)
    0 ≤ totalLoss (relobraloWeight L LRef εR κ 0) (relobraloWeight L LRef εR κ 1)
      (relobraloWeight L LRef εR κ 2) (weightedEmpiricalLoss w rPDE) (bcLoss rBC) (icLoss rIC) := by
  refine totalLoss_nonneg
    (relobraloWeight_pos L LRef εR κ 0).le
    (relobraloWeight_pos L LRef εR κ 1).le
    (relobraloWeight_pos L LRef εR κ 2).le
    (weightedEmpiricalLoss_nonneg fun i ↦ ?_)
    (by rw [bcLoss_def]; exact unweightedEmpiricalLoss_nonneg _)
    (by rw [icLoss_def]; exact unweightedEmpiricalLoss_nonneg _)
  have hlo := (isBoundedGMMVariances_iff.mp hvar).1
  have hle := (isBoundedGMMVariances_iff.mp hvar).2.1
  have hcPos := cMinus_pos (β := β) hN hε hlo hle
  have hmem := cgmSampleWeights_mem_Icc mix μ (fun i ↦ pdeResidual D uHat f θPrev (zPDE i))
    hβ hε (curriculumParam_mem_Icc k kMax hc) hvar i
  exact hcPos.le.trans hmem.1

end ReLoBRaLoProperties

/-! ### 5. Nondegenerate Concrete Witness -/

section NonVacuity

/-- Concrete nondegenerate CGM equivalence witness with `K = 2`, `NΩ = 3`, unequal simplex
weights `![1/3, 2/3]`, distinct means `![-1, 2]`, distinct variances `![1/4, 4]`, `β = 1`,
`ε = 1/10`, `τ = 1/2`, and nonzero residuals, proving `0 < c_- < c_+` and strict non-vacuity of
the loss equivalence bounds. -/
theorem exists_nondegenerate_cgm_equivalence_witness :
    ∃ (mix : StdSimplex ℝ≥0 (Fin 2)) (μ : Fin 2 → ℝ) (var : Fin 2 → ℝ≥0)
      (rSnap rCur : Fin 3 → ℝ),
      mix.weights 0 = (1 / 3 : ℝ≥0) ∧
      mix.weights 1 = (2 / 3 : ℝ≥0) ∧
      mix.weights 0 ≠ mix.weights 1 ∧
      μ 0 ≠ μ 1 ∧
      var 0 ≠ var 1 ∧
      IsBoundedGMMVariances (1 / 4 : ℝ) 4 var ∧
      0 < unweightedEmpiricalLoss rCur ∧
      0 < cMinus 3 1 (1 / 10) (1 / 4) 4 ∧
      cMinus 3 1 (1 / 10) (1 / 4) 4 < cPlus 3 1 (1 / 10) (1 / 4) 4 ∧
      cMinus 3 1 (1 / 10) (1 / 4) 4 * unweightedEmpiricalLoss rCur ≤
        weightedEmpiricalLoss (cgmSampleWeights mix μ var rSnap 1 (1 / 10) (1 / 2)) rCur ∧
      weightedEmpiricalLoss (cgmSampleWeights mix μ var rSnap 1 (1 / 10) (1 / 2)) rCur ≤
        cPlus 3 1 (1 / 10) (1 / 4) 4 * unweightedEmpiricalLoss rCur ∧
      0 < weightedEmpiricalLoss (cgmSampleWeights mix μ var rSnap 1 (1 / 10) (1 / 2)) rCur := by
  let wts : Fin 2 →₀ ℝ≥0 := Finsupp.equivFunOnFinite.symm ![(1 / 3 : ℝ≥0), (2 / 3 : ℝ≥0)]
  have htot : (wts.sum fun _ r ↦ r) = 1 := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
    simp [wts, Fin.sum_univ_two]
    norm_num
  let mix : StdSimplex ℝ≥0 (Fin 2) := ⟨wts, fun _ ↦ by positivity, htot⟩
  let μ : Fin 2 → ℝ := ![-1, 2]
  let var : Fin 2 → ℝ≥0 := ![(1 / 4 : ℝ≥0), 4]
  let rSnap : Fin 3 → ℝ := ![1, -2, 3]
  let rCur : Fin 3 → ℝ := ![1, 2, -1]
  have hvar : IsBoundedGMMVariances (1 / 4 : ℝ) 4 var := by
    rw [isBoundedGMMVariances_iff]
    refine ⟨by norm_num, by norm_num, fun m ↦ ?_⟩
    fin_cases m <;> norm_num [var]
  have hLossPos : 0 < unweightedEmpiricalLoss rCur := by
    rw [unweightedEmpiricalLoss_def]
    norm_num [Fin.sum_univ_three, rCur]
  have hcPos : 0 < cMinus 3 1 (1 / 10) (1 / 4) 4 :=
    cMinus_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hcLt : cMinus 3 1 (1 / 10) (1 / 4) 4 < cPlus 3 1 (1 / 10) (1 / 4) 4 :=
    cMinus_lt_cPlus (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hBnds := weightedEmpiricalLoss_cgm_bounds (β := (1 : ℝ)) (ε := (1 / 10 : ℝ))
    (τ := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
    (show (1 / 2 : ℝ) ∈ Set.Icc 0 1 by norm_num) mix μ hvar rSnap rCur
  have hWLossPos :
      0 < weightedEmpiricalLoss (cgmSampleWeights mix μ var rSnap 1 (1 / 10) (1 / 2)) rCur :=
    lt_of_lt_of_le (mul_pos hcPos hLossPos) hBnds.1
  refine ⟨mix, μ, var, rSnap, rCur, ?_, ?_, ?_, ?_, ?_, hvar, hLossPos, hcPos, hcLt,
    hBnds.1, hBnds.2, hWLossPos⟩
  · simp [mix, wts]
  · simp [mix, wts]
  · simp [mix, wts]
    norm_num
  · norm_num [μ]
  · norm_num [var]

end NonVacuity

end Papers.arxiv_2605_19263
