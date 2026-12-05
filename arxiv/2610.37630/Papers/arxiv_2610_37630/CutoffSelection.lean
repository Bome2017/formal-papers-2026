module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qiang Wu, "Approximate Counting for Mixed
   $p$-Spin Glasses in Weak External Fields via Cluster Expansion", arXiv:2610.37630,
   https://arxiv.org/abs/2610.37630v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_37630.HigherSupport
public import Papers.arxiv_2610_37630.SKTruncation
public import Papers.arxiv_2610_37630.RealComp

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unified Cutoff Constants, Vertex Cutoff Selection, and Parameter Subroutines

Formalization under standard Lean axioms of Section 5.1 Part 1 (`subsec:cutoff-selection`,
L1323–1392) of Qiang Wu, *"Approximate Counting for Mixed $p$-Spin Glasses in Weak External Fields
via Cluster Expansion"* (`arXiv:2610.37630v1`): unified constants (`cutoffKappaMin`,
`cutoffScaleConst`, `cutoffKappa`, `cutoffSupportScale`, `cutoffLambdaConst`, `cutoffGamma`,
`cutoffMinSize`, `cutoffDecayRate`, `cutoffRemainderScale`, `cutoffEnumExp`), **Lemma 5.1**
(`selectVertexCutoff`, `selectVertexCutoff_spec`, `exists_vertex_cutoff`), and step-counted
`RealAlg` subroutines (`ModelParamReg`, `modelParamEnv`, `selectVertexCutoffAlg`).

## Main declarations
- `Papers.arxiv_2610_37630.cutoffSupportScale`, `Papers.arxiv_2610_37630.cutoffLambdaConst`,
  `Papers.arxiv_2610_37630.cutoffGamma`, `Papers.arxiv_2610_37630.cutoffRemainderScale`,
  `Papers.arxiv_2610_37630.selectVertexCutoff`, `Papers.arxiv_2610_37630.exists_vertex_cutoff`,
  `Papers.arxiv_2610_37630.selectVertexCutoff_spec`,
  `Papers.arxiv_2610_37630.selectVertexCutoffAlg`.

## Source correspondence
- `main.tex` (`arXiv:2610.37630v1`), Section 5.1 (L1323–1392):
  `\eqref{eq:algorithm-support-scale}`, `\eqref{eq:algorithm-cutoff-constants}`,
  `\eqref{eq:algorithm-remainder-scale}`, `\label{lem:cutoff-selection}` (`\eqref{eq:cutoff-cost}`,
  `\eqref{eq:cutoff-error}`), and Algorithm 4 lines 5–6 (L1404–1405).

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2610_37630
open Finset
open scoped BigOperators

/-! ### 1. Unified Model-Regime Constants and Parameter Bounds -/
section CutoffConstants
open Real (exp log)

private lemma mem2_isSK {M : MixedSpinOrders} (hM : M.IsSK) : 2 ∈ M.orders := by
  rw [((MixedSpinOrders.isSK_iff M).mp hM).1]; exact mem_singleton_self 2
private lemma notMem2_isHO {M : MixedSpinOrders} (hM : M.IsHigherOrder) : 2 ∉ M.orders :=
  fun h2 ↦ by have := (MixedSpinOrders.isHigherOrder_iff M).mp hM 2 h2; omega

/-- Unified minimum support-decay exponent $\kappa_{\min}$ (Section 5.1, L1332). -/
noncomputable def cutoffKappaMin (M : MixedSpinOrders) : ℝ :=
  if 2 ∈ M.orders then 1 else higherKappaMin M
lemma cutoffKappaMin_def (M : MixedSpinOrders) :
    cutoffKappaMin M = if 2 ∈ M.orders then 1 else higherKappaMin M := by rfl
lemma cutoffKappaMin_of_isSK {M : MixedSpinOrders} (hM : M.IsSK) :
    cutoffKappaMin M = 1 := by simp [cutoffKappaMin_def, mem2_isSK hM]
lemma cutoffKappaMin_of_isHigherOrder {M : MixedSpinOrders} (hM : M.IsHigherOrder) :
    cutoffKappaMin M = higherKappaMin M := by simp [cutoffKappaMin_def, notMem2_isHO hM]
/-- Unified support scale constant $C_\star$ (Section 5.1, L1331–1332). -/
noncomputable def cutoffScaleConst (M : MixedSpinOrders) (β₀ ρ₀ : ℝ) : ℝ :=
  if 2 ∈ M.orders then skScaleConst β₀ ρ₀ else higherScaleConst M β₀ ρ₀
lemma cutoffScaleConst_def (M : MixedSpinOrders) (β₀ ρ₀ : ℝ) : cutoffScaleConst M β₀ ρ₀ =
    if 2 ∈ M.orders then skScaleConst β₀ ρ₀ else higherScaleConst M β₀ ρ₀ := by rfl
lemma cutoffScaleConst_of_isSK {M : MixedSpinOrders} (hM : M.IsSK) (β₀ ρ₀ : ℝ) :
    cutoffScaleConst M β₀ ρ₀ = skScaleConst β₀ ρ₀ := by simp [cutoffScaleConst_def, mem2_isSK hM]
lemma cutoffScaleConst_of_isHigherOrder {M : MixedSpinOrders} (hM : M.IsHigherOrder)
    (β₀ ρ₀ : ℝ) : cutoffScaleConst M β₀ ρ₀ = higherScaleConst M β₀ ρ₀ := by
  simp [cutoffScaleConst_def, notMem2_isHO hM]
/-- Unified support-decay exponent $\kappa$ (Section 5.1, L1332). -/
noncomputable def cutoffKappa (M : MixedSpinOrders) (ρ₀ : ℝ) (N : ℕ) (h : ℝ) : ℝ :=
  if 2 ∈ M.orders then 1 else higherKappa M ρ₀ N h
lemma cutoffKappa_def (M : MixedSpinOrders) (ρ₀ : ℝ) (N : ℕ) (h : ℝ) :
    cutoffKappa M ρ₀ N h = if 2 ∈ M.orders then 1 else higherKappa M ρ₀ N h := by rfl
lemma cutoffKappa_of_isSK {M : MixedSpinOrders} (hM : M.IsSK) (ρ₀ : ℝ) (N : ℕ) (h : ℝ) :
    cutoffKappa M ρ₀ N h = 1 := by simp [cutoffKappa_def, mem2_isSK hM]
lemma cutoffKappa_of_isHigherOrder {M : MixedSpinOrders} (hM : M.IsHigherOrder)
    (ρ₀ : ℝ) (N : ℕ) (h : ℝ) : cutoffKappa M ρ₀ N h = higherKappa M ρ₀ N h := by
  simp [cutoffKappa_def, notMem2_isHO hM]
/-- Unified support scale $\Phi_N(t)$ (`\eqref{eq:algorithm-support-scale}`). -/
noncomputable def cutoffSupportScale (M : MixedSpinOrders) (β₀ ρ₀ : ℝ) (N : ℕ) (h t : ℝ) : ℝ :=
  supportScale (cutoffKappa M ρ₀ N h) (cutoffScaleConst M β₀ ρ₀) N t
lemma cutoffSupportScale_def (M : MixedSpinOrders) (β₀ ρ₀ : ℝ) (N : ℕ) (h t : ℝ) :
    cutoffSupportScale M β₀ ρ₀ N h t =
      supportScale (cutoffKappa M ρ₀ N h) (cutoffScaleConst M β₀ ρ₀) N t := by rfl
@[simp] lemma cutoffSupportScale_zero (M : MixedSpinOrders) (β₀ ρ₀ : ℝ) (N : ℕ) (h : ℝ) :
    cutoffSupportScale M β₀ ρ₀ N h 0 = 0 := by rw [cutoffSupportScale_def, supportScale_zero]
lemma cutoffSupportScale_of_pos (M : MixedSpinOrders) (β₀ ρ₀ : ℝ) (N : ℕ) (h : ℝ)
    {t : ℝ} (ht : 0 < t) : cutoffSupportScale M β₀ ρ₀ N h t =
      cutoffKappa M ρ₀ N h * t * log ((N : ℝ) / (cutoffScaleConst M β₀ ρ₀ * t)) := by
  rw [cutoffSupportScale_def, supportScale_of_pos _ _ N ht]
lemma cutoffSupportScale_of_isSK {M : MixedSpinOrders} (hM : M.IsSK) (β₀ ρ₀ : ℝ) (N : ℕ)
    (h t : ℝ) : cutoffSupportScale M β₀ ρ₀ N h t = skSupportScale β₀ ρ₀ N t := by
  rw [cutoffSupportScale_def, cutoffKappa_of_isSK hM, cutoffScaleConst_of_isSK hM,
    supportScale_def, skSupportScale_def, one_mul]
lemma cutoffSupportScale_of_isHigherOrder {M : MixedSpinOrders} (hM : M.IsHigherOrder)
    (β₀ ρ₀ : ℝ) (N : ℕ) (h t : ℝ) : cutoffSupportScale M β₀ ρ₀ N h t =
      supportScale (higherKappa M ρ₀ N h) (higherScaleConst M β₀ ρ₀) N t := by
  rw [cutoffSupportScale_def, cutoffKappa_of_isHigherOrder hM, cutoffScaleConst_of_isHigherOrder hM]
/-- Error normalization constant $C_\Lambda$ (`\eqref{eq:algorithm-cutoff-constants}`). -/
noncomputable def cutoffLambdaConst (M : MixedSpinOrders) (β₀ ρ₀ : ℝ) : ℝ :=
  if 2 ∈ M.orders then 8 * (2 * skMassConst β₀ ρ₀ + 3 * massBoundConst M β₀ ρ₀)
  else 8 * (2 + massBoundConst M β₀ ρ₀)
lemma cutoffLambdaConst_def (M : MixedSpinOrders) (β₀ ρ₀ : ℝ) : cutoffLambdaConst M β₀ ρ₀ =
    if 2 ∈ M.orders then 8 * (2 * skMassConst β₀ ρ₀ + 3 * massBoundConst M β₀ ρ₀)
    else 8 * (2 + massBoundConst M β₀ ρ₀) := by rfl
lemma cutoffLambdaConst_of_isSK {M : MixedSpinOrders} (hM : M.IsSK) (β₀ ρ₀ : ℝ) :
    cutoffLambdaConst M β₀ ρ₀ = 8 * (2 * skMassConst β₀ ρ₀ + 3 * massBoundConst M β₀ ρ₀) := by
  simp [cutoffLambdaConst_def, mem2_isSK hM]
lemma cutoffLambdaConst_of_isHigherOrder {M : MixedSpinOrders} (hM : M.IsHigherOrder)
    (β₀ ρ₀ : ℝ) : cutoffLambdaConst M β₀ ρ₀ = 8 * (2 + massBoundConst M β₀ ρ₀) := by
  simp [cutoffLambdaConst_def, notMem2_isHO hM]
/-- Support-fraction cutoff parameter $\gamma$ (Lemma 5.1 proof, L1355). -/
noncomputable def cutoffGamma (M : MixedSpinOrders) (β₀ ρ₀ : ℝ) : ℝ :=
  min (1 / 8) (exp (-(1 + 2 / cutoffKappaMin M)) / cutoffScaleConst M β₀ ρ₀)
lemma cutoffGamma_def (M : MixedSpinOrders) (β₀ ρ₀ : ℝ) : cutoffGamma M β₀ ρ₀ =
    min (1 / 8) (exp (-(1 + 2 / cutoffKappaMin M)) / cutoffScaleConst M β₀ ρ₀) := by rfl
/-- Minimum system size $N_0 = \max\{P, 4, \lceil 2 / \gamma \rceil\}$ (Lemma 5.1 proof, L1357). -/
noncomputable def cutoffMinSize (M : MixedSpinOrders) (β₀ ρ₀ : ℝ) : ℕ :=
  max M.maxOrder (max 4 ⌈2 / cutoffGamma M β₀ ρ₀⌉₊)
lemma cutoffMinSize_def (M : MixedSpinOrders) (β₀ ρ₀ : ℝ) :
    cutoffMinSize M β₀ ρ₀ = max M.maxOrder (max 4 ⌈2 / cutoffGamma M β₀ ρ₀⌉₊) := by rfl
lemma cutoffMinSize_eq_ceil (M : MixedSpinOrders) (β₀ ρ₀ : ℝ) :
    cutoffMinSize M β₀ ρ₀ = ⌈max (M.maxOrder : ℝ) (max 4 (2 / cutoffGamma M β₀ ρ₀))⌉₊ := by
  rw [cutoffMinSize_def]; refine le_antisymm (max_le ?_ (max_le ?_ ?_)) (Nat.ceil_le.mpr ?_)
  · simpa using Nat.ceil_mono (le_max_left (M.maxOrder : ℝ) _)
  · simpa using Nat.ceil_mono ((le_max_left (4 : ℝ) _).trans (le_max_right (M.maxOrder : ℝ) _))
  · exact Nat.ceil_mono ((le_max_right (4 : ℝ) _).trans (le_max_right _ _))
  · push_cast; exact max_le_max le_rfl (max_le_max le_rfl (Nat.le_ceil _))
/-- Tail exponential decay rate $c_1$ (Lemma 5.1 proof, L1365–1369). -/
noncomputable def cutoffDecayRate (M : MixedSpinOrders) (β₀ ρ₀ : ℝ) : ℝ :=
  if 2 ∈ M.orders then (3 * cutoffGamma M β₀ ρ₀ / 2) * log (1 / (tempRatio M β₀) ^ 2)
  else (cutoffGamma M β₀ ρ₀ / (M.maxOrder : ℝ)) * log (1 / (tempRatio M β₀) ^ 2)
lemma cutoffDecayRate_def (M : MixedSpinOrders) (β₀ ρ₀ : ℝ) : cutoffDecayRate M β₀ ρ₀ =
    if 2 ∈ M.orders then (3 * cutoffGamma M β₀ ρ₀ / 2) * log (1 / (tempRatio M β₀) ^ 2)
    else (cutoffGamma M β₀ ρ₀ / (M.maxOrder : ℝ)) * log (1 / (tempRatio M β₀) ^ 2) := by rfl
lemma cutoffDecayRate_of_isSK {M : MixedSpinOrders} (hM : M.IsSK) (β₀ ρ₀ : ℝ) :
    cutoffDecayRate M β₀ ρ₀ = (3 * cutoffGamma M β₀ ρ₀ / 2) * log (1 / (tempRatio M β₀) ^ 2) := by
  simp [cutoffDecayRate_def, mem2_isSK hM]
lemma cutoffDecayRate_of_isHigherOrder {M : MixedSpinOrders} (hM : M.IsHigherOrder)
    (β₀ ρ₀ : ℝ) : cutoffDecayRate M β₀ ρ₀ =
      (cutoffGamma M β₀ ρ₀ / (M.maxOrder : ℝ)) * log (1 / (tempRatio M β₀) ^ 2) := by
  simp [cutoffDecayRate_def, notMem2_isHO hM]
/-- Truncation regime exponent $\nu$ (`\eqref{eq:algorithm-remainder-scale}`). -/
noncomputable def cutoffRemainderScale (M : MixedSpinOrders) (β₀ ρ₀ : ℝ) : ℝ :=
  (1 / 4) * min 1 (min (cutoffDecayRate M β₀ ρ₀) ((cutoffKappaMin M * cutoffGamma M β₀ ρ₀ / 2) *
    log (2 / (cutoffScaleConst M β₀ ρ₀ * cutoffGamma M β₀ ρ₀))))
lemma cutoffRemainderScale_def (M : MixedSpinOrders) (β₀ ρ₀ : ℝ) : cutoffRemainderScale M β₀ ρ₀ =
    (1 / 4) * min 1 (min (cutoffDecayRate M β₀ ρ₀) ((cutoffKappaMin M * cutoffGamma M β₀ ρ₀ / 2) *
      log (2 / (cutoffScaleConst M β₀ ρ₀ * cutoffGamma M β₀ ρ₀)))) := by rfl
/-- Enumeration cost exponent $C_t$ (Lemma 5.1 proof, L1384). -/
noncomputable def cutoffEnumExp (M : MixedSpinOrders) (β₀ ρ₀ t : ℝ) : ℝ :=
  (cutoffKappaMin M)⁻¹ * (1 + log (exp 1 * t * cutoffScaleConst M β₀ ρ₀) /
    log (1 / (cutoffScaleConst M β₀ ρ₀ * cutoffGamma M β₀ ρ₀)))
lemma cutoffEnumExp_def (M : MixedSpinOrders) (β₀ ρ₀ t : ℝ) : cutoffEnumExp M β₀ ρ₀ t =
    (cutoffKappaMin M)⁻¹ * (1 + log (exp 1 * t * cutoffScaleConst M β₀ ρ₀) /
      log (1 / (cutoffScaleConst M β₀ ρ₀ * cutoffGamma M β₀ ρ₀))) := by rfl

lemma cutoffKappaMin_pos {M : MixedSpinOrders} (hM : M.IsSKOrHigherOrder) :
    0 < cutoffKappaMin M := ((MixedSpinOrders.isSKOrHigherOrder_iff M).mp hM).elim
  (fun h ↦ by simp [cutoffKappaMin_of_isSK h])
  (fun h ↦ by simp [cutoffKappaMin_of_isHigherOrder h, higherKappaMin_pos h])
lemma one_le_cutoffScaleConst {M : MixedSpinOrders} (hM : M.IsSKOrHigherOrder) (β₀ ρ₀ : ℝ) :
    1 ≤ cutoffScaleConst M β₀ ρ₀ := ((MixedSpinOrders.isSKOrHigherOrder_iff M).mp hM).elim
  (fun h ↦ by rw [cutoffScaleConst_of_isSK h]; exact one_le_skScaleConst β₀ ρ₀)
  (fun h ↦ by rw [cutoffScaleConst_of_isHigherOrder h]; exact one_le_higherScaleConst h β₀ ρ₀)
lemma cutoffScaleConst_pos {M : MixedSpinOrders} (hM : M.IsSKOrHigherOrder) (β₀ ρ₀ : ℝ) :
    0 < cutoffScaleConst M β₀ ρ₀ := zero_lt_one.trans_le (one_le_cutoffScaleConst hM β₀ ρ₀)
lemma cutoffKappaMin_le_cutoffKappa {M : MixedSpinOrders} (hM : M.IsSKOrHigherOrder)
    {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) {N : ℕ} (hN : M.maxOrder ≤ N)
    {h : ℝ} (hh : |h| ≤ ρ₀ * (N : ℝ) ^ (-(1 / 4 : ℝ))) :
    cutoffKappaMin M ≤ cutoffKappa M ρ₀ N h := by
  rcases (MixedSpinOrders.isSKOrHigherOrder_iff M).mp hM with h1 | h2
  · simp [cutoffKappaMin_of_isSK h1, cutoffKappa_of_isSK h1]
  · simp [cutoffKappaMin_of_isHigherOrder h2, cutoffKappa_of_isHigherOrder h2,
      (higherKappa_bounds h2 hρ₀ hN hh).1]
lemma one_lt_cutoffLambdaConst {M : MixedSpinOrders} (hM : M.IsSKOrHigherOrder)
    {β₀ : ℝ} (hβ₀ : 0 < β₀) (hsq : β₀ ^ 2 < secondMomentThresholdSq M) (ρ₀ : ℝ) :
    1 < cutoffLambdaConst M β₀ ρ₀ := by
  have hCplus : 3 < massBoundConst M β₀ ρ₀ := three_lt_massBoundConst hβ₀ hsq
  rcases (MixedSpinOrders.isSKOrHigherOrder_iff M).mp hM with hSK | hHO
  · have hβ1 : β₀ ^ 2 < 1 := by simpa [secondMomentThresholdSq_eq_one_of_isSK hSK] using hsq
    have := skMassConst_pos (ρ₀ := ρ₀) hβ1; rw [cutoffLambdaConst_of_isSK hSK]; linarith
  · rw [cutoffLambdaConst_of_isHigherOrder hHO]; linarith
lemma higher_error_budget_eq {M : MixedSpinOrders} (hM : M.IsHigherOrder)
    {β₀ : ℝ} (hβ₀ : 0 < β₀) (hsq : β₀ ^ 2 < secondMomentThresholdSq M) (ρ₀ u : ℝ) :
    (2 + massBoundConst M β₀ ρ₀) * (u / cutoffLambdaConst M β₀ ρ₀) = u / 8 := by
  have := three_lt_massBoundConst (ρ₀ := ρ₀) hβ₀ hsq; rw [cutoffLambdaConst_of_isHigherOrder hM]
  field_simp [show 2 + massBoundConst M β₀ ρ₀ ≠ 0 by linarith]
lemma sk_error_budget_eq {M : MixedSpinOrders} (hM : M.IsSK)
    {β₀ : ℝ} (hβ₀ : 0 < β₀) (hsq : β₀ ^ 2 < secondMomentThresholdSq M) (ρ₀ u : ℝ) :
    (2 * skMassConst β₀ ρ₀ + 3 * massBoundConst M β₀ ρ₀) * (u / cutoffLambdaConst M β₀ ρ₀) =
      u / 8 := by
  have := three_lt_massBoundConst (ρ₀ := ρ₀) hβ₀ hsq
  have hβ1 : β₀ ^ 2 < 1 := by simpa [secondMomentThresholdSq_eq_one_of_isSK hM] using hsq
  have := skMassConst_pos (ρ₀ := ρ₀) hβ1; rw [cutoffLambdaConst_of_isSK hM]
  field_simp [show 2 * skMassConst β₀ ρ₀ + 3 * massBoundConst M β₀ ρ₀ ≠ 0 by linarith]
lemma cutoffGamma_le_one_eighth (M : MixedSpinOrders) (β₀ ρ₀ : ℝ) :
    cutoffGamma M β₀ ρ₀ ≤ 1 / 8 := by rw [cutoffGamma_def]; exact min_le_left _ _
lemma cutoffGamma_mem_Ioo {M : MixedSpinOrders} (hM : M.IsSKOrHigherOrder) (β₀ ρ₀ : ℝ) :
    0 < cutoffGamma M β₀ ρ₀ ∧ cutoffGamma M β₀ ρ₀ < 1 / 4 := ⟨by
  rw [cutoffGamma_def]
  exact lt_min (by norm_num) (div_pos (Real.exp_pos _) (cutoffScaleConst_pos hM β₀ ρ₀)),
    (cutoffGamma_le_one_eighth M β₀ ρ₀).trans_lt (by norm_num)⟩
lemma one_add_two_div_le_log_inv_scale_mul_gamma {M : MixedSpinOrders} (hM : M.IsSKOrHigherOrder)
    (β₀ ρ₀ : ℝ) :
    1 + 2 / cutoffKappaMin M ≤ log (1 / (cutoffScaleConst M β₀ ρ₀ * cutoffGamma M β₀ ρ₀)) := by
  have hC := cutoffScaleConst_pos hM β₀ ρ₀; have hγ := (cutoffGamma_mem_Ioo hM β₀ ρ₀).1
  have hγ_le : cutoffGamma M β₀ ρ₀ ≤ exp (-(1 + 2 / cutoffKappaMin M)) / cutoffScaleConst M β₀ ρ₀ :=
    by rw [cutoffGamma_def]; exact min_le_right _ _
  have hprod : cutoffScaleConst M β₀ ρ₀ * cutoffGamma M β₀ ρ₀ ≤ exp (-(1 + 2 / cutoffKappaMin M)) :=
    by simpa [mul_div_cancel₀ _ hC.ne'] using mul_le_mul_of_nonneg_left hγ_le hC.le
  have hinv : exp (1 + 2 / cutoffKappaMin M) ≤
      1 / (cutoffScaleConst M β₀ ρ₀ * cutoffGamma M β₀ ρ₀) := by
    rw [le_div_iff₀ (mul_pos hC hγ)]; simpa [← Real.exp_add] using
      mul_le_mul_of_nonneg_left hprod (Real.exp_pos (1 + 2 / cutoffKappaMin M)).le
  simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hinv
lemma two_le_cutoffKappaMin_mul_log_sub_one {M : MixedSpinOrders} (hM : M.IsSKOrHigherOrder)
    (β₀ ρ₀ : ℝ) : 2 ≤ cutoffKappaMin M *
      (log (1 / (cutoffScaleConst M β₀ ρ₀ * cutoffGamma M β₀ ρ₀)) - 1) := by
  have hκ := cutoffKappaMin_pos hM
  simpa [mul_div_cancel₀ 2 hκ.ne'] using mul_le_mul_of_nonneg_left
    (le_sub_iff_add_le'.mpr (one_add_two_div_le_log_inv_scale_mul_gamma hM β₀ ρ₀)) hκ.le
lemma cutoffMinSize_bounds (M : MixedSpinOrders) (β₀ ρ₀ : ℝ) :
    M.maxOrder ≤ cutoffMinSize M β₀ ρ₀ ∧ 4 ≤ cutoffMinSize M β₀ ρ₀ ∧
      2 / cutoffGamma M β₀ ρ₀ ≤ (cutoffMinSize M β₀ ρ₀ : ℝ) := by
  rw [cutoffMinSize_def]; exact ⟨le_max_left _ _, (le_max_left 4 _).trans (le_max_right _ _),
    (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right 4 _).trans (le_max_right _ _)))⟩
lemma cutoffDecayRate_pos {M : MixedSpinOrders} (hM : M.IsSKOrHigherOrder)
    {β₀ : ℝ} (hβ₀ : 0 < β₀) (hsq : β₀ ^ 2 < secondMomentThresholdSq M) (ρ₀ : ℝ) :
    0 < cutoffDecayRate M β₀ ρ₀ := by
  obtain ⟨hθ0, hθ1⟩ := tempRatio_mem_Ioo hβ₀ hsq; have hγ := (cutoffGamma_mem_Ioo hM β₀ ρ₀).1
  have hlog : 0 < log (1 / (tempRatio M β₀) ^ 2) :=
    Real.log_pos ((one_lt_div (sq_pos_of_pos hθ0)).mpr (by nlinarith))
  rcases (MixedSpinOrders.isSKOrHigherOrder_iff M).mp hM with hSK | hHO
  · rw [cutoffDecayRate_of_isSK hSK]; positivity
  · have : (0 : ℝ) < M.maxOrder := by exact_mod_cast (by have := M.two_le_maxOrder; omega)
    rw [cutoffDecayRate_of_isHigherOrder hHO]; positivity
lemma cutoffRemainderScale_pos {M : MixedSpinOrders} (hM : M.IsSKOrHigherOrder)
    {β₀ : ℝ} (hβ₀ : 0 < β₀) (hsq : β₀ ^ 2 < secondMomentThresholdSq M) (ρ₀ : ℝ) :
    0 < cutoffRemainderScale M β₀ ρ₀ := by
  have hκ := cutoffKappaMin_pos hM; have hC := cutoffScaleConst_pos hM β₀ ρ₀
  have hγ := (cutoffGamma_mem_Ioo hM β₀ ρ₀).1
  have hle := Real.log_le_log (by positivity)
    (div_le_div_of_nonneg_right (by norm_num : (1 : ℝ) ≤ 2) (mul_pos hC hγ).le)
  have hlog2 : 0 < log (2 / (cutoffScaleConst M β₀ ρ₀ * cutoffGamma M β₀ ρ₀)) := by
    linarith [one_add_two_div_le_log_inv_scale_mul_gamma hM β₀ ρ₀,
      show 0 < 2 / cutoffKappaMin M by positivity]
  rw [cutoffRemainderScale_def]; exact mul_pos (by norm_num)
    (lt_min zero_lt_one (lt_min (cutoffDecayRate_pos hM hβ₀ hsq ρ₀) (by positivity)))
lemma cutoffEnumExp_pos {M : MixedSpinOrders} (hM : M.IsSKOrHigherOrder)
    (β₀ ρ₀ : ℝ) {t : ℝ} (ht : 1 ≤ t) : 0 < cutoffEnumExp M β₀ ρ₀ t := by
  have hκ := cutoffKappaMin_pos hM
  have hden : 0 < log (1 / (cutoffScaleConst M β₀ ρ₀ * cutoffGamma M β₀ ρ₀)) := by
    linarith [one_add_two_div_le_log_inv_scale_mul_gamma hM β₀ ρ₀,
      show 0 < 2 / cutoffKappaMin M by positivity]
  have hnum := Real.log_nonneg (one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (Real.one_le_exp zero_le_one) ht)
    (one_le_cutoffScaleConst hM β₀ ρ₀))
  rw [cutoffEnumExp_def]; exact mul_pos (inv_pos.mpr hκ) (by linarith [div_nonneg hnum hden.le])
lemma exp_neg_cutoffDecayRate_of_isHigherOrder {M : MixedSpinOrders} (hM : M.IsHigherOrder)
    {β₀ : ℝ} (hβ₀ : 0 < β₀) (hsq : β₀ ^ 2 < secondMomentThresholdSq M) (ρ₀ : ℝ) (N : ℕ) :
    exp (-cutoffDecayRate M β₀ ρ₀ * (N : ℝ)) =
      (tempRatio M β₀) ^ (2 * cutoffGamma M β₀ ρ₀ * (N : ℝ) / (M.maxOrder : ℝ)) := by
  rw [cutoffDecayRate_of_isHigherOrder hM, one_div, Real.log_inv, Real.log_pow,
    Real.rpow_def_of_pos (tempRatio_mem_Ioo hβ₀ hsq).1]; congr 1; push_cast; ring
lemma exp_neg_cutoffDecayRate_of_isSK {M : MixedSpinOrders} (hM : M.IsSK)
    {β₀ : ℝ} (hβ₀ : 0 < β₀) (hsq : β₀ ^ 2 < secondMomentThresholdSq M) (ρ₀ : ℝ) (N : ℕ) :
    exp (-cutoffDecayRate M β₀ ρ₀ * (N : ℝ)) =
      (tempRatio M β₀) ^ (3 * cutoffGamma M β₀ ρ₀ * (N : ℝ)) := by
  rw [cutoffDecayRate_of_isSK hM, one_div, Real.log_inv, Real.log_pow,
    Real.rpow_def_of_pos (tempRatio_mem_Ioo hβ₀ hsq).1]; congr 1; push_cast; ring
end CutoffConstants

/-! ### 2. Lemma 5.1: Vertex Cutoff Selection and Enumeration Bound -/
section CutoffSelectionLemma
open Real (exp log)

/-- Least integer $0 \le k < \lfloor \gamma N \rfloor$ satisfying $\Phi_N(k + 1) \ge \Lambda$,
defaulting to $0$ when no such integer exists (Lemma 5.1, L1375; Algorithm 4, line 6). -/
noncomputable def selectVertexCutoff (M : MixedSpinOrders) (β₀ ρ₀ : ℝ) (N : ℕ) (h Λ : ℝ) : ℕ :=
  let _ := Classical.propDecidable
  let S := (range ⌊cutoffGamma M β₀ ρ₀ * (N : ℝ)⌋₊).filter
    (fun k : ℕ ↦ Λ ≤ cutoffSupportScale M β₀ ρ₀ N h ((k : ℝ) + 1))
  if hS : S.Nonempty then S.min' hS else 0
lemma selectVertexCutoff_def (M : MixedSpinOrders) (β₀ ρ₀ : ℝ) (N : ℕ) (h Λ : ℝ) :
    selectVertexCutoff M β₀ ρ₀ N h Λ =
      (let _ := Classical.propDecidable
      let S := (range ⌊cutoffGamma M β₀ ρ₀ * (N : ℝ)⌋₊).filter
        (fun k : ℕ ↦ Λ ≤ cutoffSupportScale M β₀ ρ₀ N h ((k : ℝ) + 1))
      if hS : S.Nonempty then S.min' hS else 0) := by rfl
private lemma choose_le_exp_div_pow (N j : ℕ) (hj : 1 ≤ j) :
    (Nat.choose N j : ℝ) ≤ (exp 1 * (N : ℝ) / (j : ℝ)) ^ j := by
  have hj_pos : (0 : ℝ) < j := by exact_mod_cast (by omega : 0 < j)
  have hfac_pos : (0 : ℝ) < j.factorial := by exact_mod_cast Nat.factorial_pos j
  have hdesc : (Nat.choose N j : ℝ) * (j.factorial : ℝ) ≤ (N : ℝ) ^ j := by
    exact_mod_cast (mul_comm (Nat.choose N j) j.factorial ▸
      Nat.descFactorial_eq_factorial_mul_choose N j ▸ Nat.descFactorial_le_pow N j)
  have hexp : (j : ℝ) ^ j / (j.factorial : ℝ) ≤ exp (j : ℝ) :=
    (single_le_sum (f := fun i ↦ (j : ℝ) ^ i / (i.factorial : ℝ)) (fun _ _ ↦ by positivity)
      (mem_range.mpr (Nat.lt_succ_self j))).trans (Real.sum_le_exp_of_nonneg hj_pos.le (j + 1))
  have hjj : (j : ℝ) ^ j ≤ (j.factorial : ℝ) * (exp 1) ^ j := by
    rw [← Real.exp_nat_mul, mul_one]; exact ((div_le_iff₀ hfac_pos).mp hexp).trans_eq (mul_comm _ _)
  rw [div_pow, mul_pow, le_div_iff₀ (pow_pos hj_pos j)]
  calc (Nat.choose N j : ℝ) * (j : ℝ) ^ j
      ≤ ((Nat.choose N j : ℝ) * (j.factorial : ℝ)) * (exp 1) ^ j := by
        simpa [mul_assoc] using mul_le_mul_of_nonneg_left hjj (Nat.cast_nonneg _)
    _ ≤ (exp 1) ^ j * (N : ℝ) ^ j := (mul_le_mul_of_nonneg_right hdesc
        (pow_nonneg (Real.exp_pos 1).le j)).trans_eq (mul_comm _ _)

private lemma mul_log_exp_div_mono {N : ℕ} {t x y : ℝ} (ht : 1 ≤ t)
    (hx : 0 < x) (hxy : x ≤ y) (hyN : y ≤ (N : ℝ)) :
    x * log (exp 1 * t * (N : ℝ) / x) ≤ y * log (exp 1 * t * (N : ℝ) / y) := by
  have hy : 0 < y := hx.trans_le hxy; have hN : 0 < (N : ℝ) := hy.trans_le hyN
  set A : ℝ := exp 1 * t * (N : ℝ)
  have hlog_ge_one : 1 ≤ log (A / y) :=
    (Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1) ((le_div_iff₀ hy).mpr (by
      have := hyN.trans (le_mul_of_one_le_left hN.le ht); dsimp [A]; nlinarith [Real.exp_pos 1])))
  have hsplit : log (A / x) = log (A / y) + log (y / x) := by
    rw [show A / x = (A / y) * (y / x) by field_simp [hx.ne', hy.ne'],
      Real.log_mul (div_pos (by dsimp [A]; positivity) hy).ne' (div_pos hy hx).ne']
  have hlog_yx : x * log (y / x) ≤ y - x := by
    have := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hy hx)) hx.le
    linarith [show x * (y / x - 1) = y - x by field_simp [hx.ne']]
  have hstep : y - x ≤ (y - x) * log (A / y) := by
    simpa using mul_le_mul_of_nonneg_left hlog_ge_one (sub_nonneg.mpr hxy)
  linarith [show x * log (A / x) = x * log (A / y) + x * log (y / x) by rw [hsplit]; ring,
    show x * log (A / y) + (y - x) * log (A / y) = y * log (A / y) by ring]

private lemma supportScale_floor_ge_four_mul_remainder {M : MixedSpinOrders}
    (hM : M.IsSKOrHigherOrder) {β₀ ρ₀ : ℝ} {N : ℕ} (hρ₀ : 0 < ρ₀)
    (hN : cutoffMinSize M β₀ ρ₀ ≤ N) {h : ℝ} (hh : |h| ≤ ρ₀ * (N : ℝ) ^ (-(1 / 4 : ℝ))) :
    2 ≤ ⌊cutoffGamma M β₀ ρ₀ * (N : ℝ)⌋₊ ∧ 4 * cutoffRemainderScale M β₀ ρ₀ * (N : ℝ) ≤
      cutoffSupportScale M β₀ ρ₀ N h (⌊cutoffGamma M β₀ ρ₀ * (N : ℝ)⌋₊ : ℝ) := by
  obtain ⟨hP_le, h4_le, h2γ_le⟩ := cutoffMinSize_bounds M β₀ ρ₀
  have hγ0 : 0 < cutoffGamma M β₀ ρ₀ := (cutoffGamma_mem_Ioo hM β₀ ρ₀).1
  have hN_pos : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hγN_ge_two : 2 ≤ cutoffGamma M β₀ ρ₀ * (N : ℝ) := by
    simpa [mul_div_cancel₀ (2 : ℝ) hγ0.ne'] using
      mul_le_mul_of_nonneg_left (h2γ_le.trans (Nat.cast_le.mpr hN)) hγ0.le
  set B : ℕ := ⌊cutoffGamma M β₀ ρ₀ * (N : ℝ)⌋₊
  have hB_ge_two : 2 ≤ B := Nat.le_floor (by exact_mod_cast hγN_ge_two)
  have hB_le : (B : ℝ) ≤ cutoffGamma M β₀ ρ₀ * (N : ℝ) := Nat.floor_le (by positivity)
  have hhalf_le_B : cutoffGamma M β₀ ρ₀ * (N : ℝ) / 2 ≤ (B : ℝ) := by
    linarith [Nat.lt_floor_add_one (cutoffGamma M β₀ ρ₀ * (N : ℝ))]
  have hκ_min := cutoffKappaMin_pos hM; have hC_pos := cutoffScaleConst_pos hM β₀ ρ₀
  have hκ_ge := cutoffKappaMin_le_cutoffKappa hM hρ₀ (hP_le.trans hN) hh
  have h1 := one_add_two_div_le_log_inv_scale_mul_gamma hM β₀ ρ₀
  have h2div : 0 < 2 / cutoffKappaMin M := by positivity
  have hinc := supportScale_increment_ge (hκ_min.trans_le hκ_ge) hC_pos hN_pos hγ0
    ((two_le_cutoffKappaMin_mul_log_sub_one hM β₀ ρ₀).trans
      (mul_le_mul_of_nonneg_right hκ_ge (by linarith)))
    (by positivity : 0 < cutoffGamma M β₀ ρ₀ * (N : ℝ) / 2) hhalf_le_B hB_le
  set L₂ : ℝ := log (2 / (cutoffScaleConst M β₀ ρ₀ * cutoffGamma M β₀ ρ₀))
  set R : ℝ := (cutoffKappaMin M * cutoffGamma M β₀ ρ₀ / 2) * L₂
  have hmid_eq : cutoffSupportScale M β₀ ρ₀ N h (cutoffGamma M β₀ ρ₀ * (N : ℝ) / 2) =
      cutoffKappa M ρ₀ N h * (cutoffGamma M β₀ ρ₀ * (N : ℝ) / 2) * L₂ := by
    rw [cutoffSupportScale_of_pos M β₀ ρ₀ N h (by positivity)]
    congr 2; field_simp [hN_pos.ne', hC_pos.ne', hγ0.ne']
  have hL₂_nn : 0 ≤ L₂ := by
    have := Real.log_le_log (by positivity)
      (div_le_div_of_nonneg_right (by norm_num : (1 : ℝ) ≤ 2) (mul_pos hC_pos hγ0).le); linarith
  have hmid_ge : R * (N : ℝ) ≤
      cutoffSupportScale M β₀ ρ₀ N h (cutoffGamma M β₀ ρ₀ * (N : ℝ) / 2) := by
    rw [hmid_eq]; dsimp [R]; linarith [mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hκ_ge (by positivity : 0 ≤ cutoffGamma M β₀ ρ₀ * (N : ℝ) / 2))
      hL₂_nn]
  have h4ν : 4 * cutoffRemainderScale M β₀ ρ₀ ≤ R := by
    rw [cutoffRemainderScale_def]
    linarith [min_le_right (1 : ℝ) (min (cutoffDecayRate M β₀ ρ₀) R),
      min_le_right (cutoffDecayRate M β₀ ρ₀) R]
  refine ⟨hB_ge_two, ?_⟩; have := mul_le_mul_of_nonneg_right h4ν hN_pos.le
  rw [cutoffSupportScale_def] at hmid_ge ⊢; linarith
lemma log_div_lt_remainder_iff {M : MixedSpinOrders} (hM : M.IsSKOrHigherOrder)
    {β₀ ρ₀ : ℝ} (hβ₀ : 0 < β₀) (hsq : β₀ ^ 2 < secondMomentThresholdSq M)
    (N : ℕ) {u : ℝ} (hu : 0 < u) :
    log (cutoffLambdaConst M β₀ ρ₀ / u) < cutoffRemainderScale M β₀ ρ₀ * (N : ℝ) ↔
      cutoffLambdaConst M β₀ ρ₀ * exp (-cutoffRemainderScale M β₀ ρ₀ * (N : ℝ)) < u := by
  have hC := zero_lt_one.trans (one_lt_cutoffLambdaConst hM hβ₀ hsq ρ₀)
  rw [Real.log_lt_iff_lt_exp (div_pos hC hu), div_lt_iff₀ hu, neg_mul, Real.exp_neg]
  exact ⟨fun h ↦ (mul_inv_lt_iff₀ (Real.exp_pos _)).mpr (by linarith),
    fun h ↦ by linarith [(mul_inv_lt_iff₀ (Real.exp_pos _)).mp h]⟩
/-- **Lemma 5.1 — Explicit Selector Specification**:
for $N \ge N_0$, $|h| \le \rho_0 N^{-1/4}$, and $C_\Lambda e^{-\nu N} < u < 1$, setting
$\Lambda = \log(C_\Lambda / u)$ and $k = \mathrm{selectVertexCutoff}(M, \beta_0, \rho_0, N, h,
\Lambda)$ yields $0 < \Lambda < \nu N$, $k < \lfloor \gamma N \rfloor$, $k \le N$,
$\Phi_N(k) < \Lambda$, $e^{-\Phi_N(k + 1)} \le u / C_\Lambda$, `\eqref{eq:cutoff-error}`, and
`\eqref{eq:cutoff-cost}`. -/
theorem selectVertexCutoff_spec {M : MixedSpinOrders} (hM : M.IsSKOrHigherOrder)
    {β₀ ρ₀ : ℝ} (hβ₀ : 0 < β₀) (hsq : β₀ ^ 2 < secondMomentThresholdSq M) (hρ₀ : 0 < ρ₀)
    {N : ℕ} (hN : cutoffMinSize M β₀ ρ₀ ≤ N) {h : ℝ} (hh : |h| ≤ ρ₀ * (N : ℝ) ^ (-(1 / 4 : ℝ)))
    {u : ℝ} (hu_lo : cutoffLambdaConst M β₀ ρ₀ *
      exp (-cutoffRemainderScale M β₀ ρ₀ * (N : ℝ)) < u) (hu_hi : u < 1) :
    let Λ := log (cutoffLambdaConst M β₀ ρ₀ / u); let k := selectVertexCutoff M β₀ ρ₀ N h Λ
    (0 < Λ ∧ Λ < cutoffRemainderScale M β₀ ρ₀ * (N : ℝ)) ∧
    k < ⌊cutoffGamma M β₀ ρ₀ * (N : ℝ)⌋₊ ∧ k ≤ N ∧ cutoffSupportScale M β₀ ρ₀ N h (k : ℝ) < Λ ∧
    exp (-cutoffSupportScale M β₀ ρ₀ N h ((k : ℝ) + 1)) ≤ u / cutoffLambdaConst M β₀ ρ₀ ∧
    exp (-cutoffDecayRate M β₀ ρ₀ * (N : ℝ)) ≤ (u / cutoffLambdaConst M β₀ ρ₀) ^ 4 ∧
    exp (-cutoffDecayRate M β₀ ρ₀ * (N : ℝ)) ≤ u / cutoffLambdaConst M β₀ ρ₀ ∧
    ∀ t : ℝ, 1 ≤ t → ∑ j ∈ range (k + 1), (Nat.choose N j : ℝ) * t ^ j ≤
      ((N : ℝ) + 1) * (cutoffLambdaConst M β₀ ρ₀ / u) ^ cutoffEnumExp M β₀ ρ₀ t := by
  intro Λ k; have hC1 := one_lt_cutoffLambdaConst hM hβ₀ hsq ρ₀
  have hC_pos := zero_lt_one.trans hC1
  have hu_pos : 0 < u := lt_trans (mul_pos hC_pos (Real.exp_pos _)) hu_lo
  have hratio : 1 < cutoffLambdaConst M β₀ ρ₀ / u := (one_lt_div hu_pos).mpr (hu_hi.trans hC1)
  have hΛ_pos : 0 < Λ := Real.log_pos hratio
  have hΛ_lt := (log_div_lt_remainder_iff hM hβ₀ hsq N hu_pos).mpr hu_lo
  obtain ⟨hB_ge_two, hΦB_ge⟩ := supportScale_floor_ge_four_mul_remainder hM hρ₀ hN hh
  set B : ℕ := ⌊cutoffGamma M β₀ ρ₀ * (N : ℝ)⌋₊; have hN_pos : 0 < (N : ℝ) := by
    have := (cutoffMinSize_bounds M β₀ ρ₀).2.1; exact_mod_cast (by omega : 0 < N)
  have hk_props : k < B ∧ Λ ≤ cutoffSupportScale M β₀ ρ₀ N h ((k : ℝ) + 1) ∧
      ∀ j < k, cutoffSupportScale M β₀ ρ₀ N h ((j : ℝ) + 1) < Λ := by
    dsimp [k]; rw [selectVertexCutoff_def]; dsimp only
    split_ifs with hS
    · have hkmem := min'_mem _ hS
      rw [mem_filter] at hkmem
      obtain ⟨hkB, hkge⟩ := hkmem
      refine ⟨mem_range.mp hkB, hkge, fun j hj ↦ ?_⟩
      by_contra hnot
      have hj_le : Λ ≤ cutoffSupportScale M β₀ ρ₀ N h ((j : ℝ) + 1) := not_lt.mp hnot
      have hjmem : j ∈ (range ⌊cutoffGamma M β₀ ρ₀ * (N : ℝ)⌋₊).filter
          (fun m : ℕ ↦ Λ ≤ cutoffSupportScale M β₀ ρ₀ N h ((m : ℝ) + 1)) :=
        mem_filter.mpr ⟨mem_range.mpr (hj.trans (mem_range.mp hkB)), hj_le⟩
      have := min'_le _ j hjmem
      omega
    · exfalso; apply hS; refine ⟨B - 1, mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩⟩
      rw [Nat.cast_sub (by omega : 1 ≤ B), Nat.cast_one, sub_add_cancel]; linarith
  obtain ⟨hk_lt_B, hΛ_le_succ, hk_min⟩ := hk_props
  obtain ⟨hγ0, hγ_lt_q⟩ := cutoffGamma_mem_Ioo hM β₀ ρ₀
  have hk_le_N : k ≤ N := hk_lt_B.le.trans (Nat.floor_le_of_le (by nlinarith))
  have hΦk_lt : cutoffSupportScale M β₀ ρ₀ N h (k : ℝ) < Λ := by
    rcases Nat.eq_zero_or_pos k with hk0 | hk_pos
    · simpa [hk0] using hΛ_pos
    · simpa [Nat.cast_sub hk_pos] using hk_min (k - 1) (by omega)
  have hexp_neg_Λ : exp (-Λ) = u / cutoffLambdaConst M β₀ ρ₀ := by
    dsimp [Λ]; rw [Real.exp_neg, Real.exp_log (div_pos hC_pos hu_pos), inv_div]
  have htrunc : exp (-cutoffSupportScale M β₀ ρ₀ N h ((k : ℝ) + 1)) ≤
      u / cutoffLambdaConst M β₀ ρ₀ := hexp_neg_Λ ▸ Real.exp_le_exp.mpr (by linarith)
  have hc1_ge_4ν : 4 * cutoffRemainderScale M β₀ ρ₀ ≤ cutoffDecayRate M β₀ ρ₀ := by
    rw [cutoffRemainderScale_def]
    linarith [min_le_right (1 : ℝ) (min (cutoffDecayRate M β₀ ρ₀)
      ((cutoffKappaMin M * cutoffGamma M β₀ ρ₀ / 2) *
        log (2 / (cutoffScaleConst M β₀ ρ₀ * cutoffGamma M β₀ ρ₀)))),
      min_le_left (cutoffDecayRate M β₀ ρ₀)
        ((cutoffKappaMin M * cutoffGamma M β₀ ρ₀ / 2) *
          log (2 / (cutoffScaleConst M β₀ ρ₀ * cutoffGamma M β₀ ρ₀)))]
  have herr4 : exp (-cutoffDecayRate M β₀ ρ₀ * (N : ℝ)) ≤ (u / cutoffLambdaConst M β₀ ρ₀) ^ 4 := by
    have h4Λ := (by linarith : 4 * Λ ≤ 4 * cutoffRemainderScale M β₀ ρ₀ * (N : ℝ)).trans
      (mul_le_mul_of_nonneg_right hc1_ge_4ν hN_pos.le)
    rw [← hexp_neg_Λ, ← Real.exp_nat_mul]; exact Real.exp_le_exp.mpr (by push_cast; linarith)
  have huC_le : u / cutoffLambdaConst M β₀ ρ₀ ≤ 1 := ((div_lt_one hC_pos).mpr (hu_hi.trans hC1)).le
  have herr1 : exp (-cutoffDecayRate M β₀ ρ₀ * (N : ℝ)) ≤ u / cutoffLambdaConst M β₀ ρ₀ :=
    herr4.trans (by
      simpa using pow_le_pow_of_le_one (div_pos hu_pos hC_pos).le huC_le (by omega : 1 ≤ 4))
  refine ⟨⟨hΛ_pos, hΛ_lt⟩, hk_lt_B, hk_le_N, hΦk_lt, htrunc, herr4, herr1, fun t ht ↦ ?_⟩
  have hCt_pos := cutoffEnumExp_pos hM β₀ ρ₀ ht; rcases Nat.eq_zero_or_pos k with hk0 | hk_pos
  · rw [hk0]; simp only [zero_add, range_one, sum_singleton, Nat.choose_zero_right,
      Nat.cast_one, pow_zero, mul_one]
    exact one_le_mul_of_one_le_of_one_le (by linarith [Nat.cast_nonneg (α := ℝ) N])
      (Real.one_le_rpow hratio.le hCt_pos.le)
  · have hk_r_pos : 0 < (k : ℝ) := Nat.cast_pos.mpr hk_pos
    have hk_le_Nr : (k : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hk_le_N
    have hk_lt_γN : (k : ℝ) < cutoffGamma M β₀ ρ₀ * (N : ℝ) :=
      (Nat.cast_lt.mpr hk_lt_B).trans_le (Nat.floor_le (by positivity))
    set E : ℝ := (k : ℝ) * log (exp 1 * t * (N : ℝ) / (k : ℝ))
    have hE_nn : 0 ≤ E := mul_nonneg hk_r_pos.le (Real.log_nonneg ((le_div_iff₀ hk_r_pos).mpr
      (by nlinarith [hk_le_Nr.trans (le_mul_of_one_le_left hN_pos.le ht),
        Real.one_le_exp zero_le_one])))
    have hterm_le : ∀ j ∈ range (k + 1), (Nat.choose N j : ℝ) * t ^ j ≤ exp E := fun j hj ↦ by
      have hjk : j ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hj)
      rcases Nat.eq_zero_or_pos j with rfl | hj_pos
      · simpa using Real.one_le_exp hE_nn
      · have hj_r_pos : 0 < (j : ℝ) := Nat.cast_pos.mpr hj_pos
        have hch := mul_le_mul_of_nonneg_right (choose_le_exp_div_pow N j hj_pos)
          (pow_nonneg (zero_lt_one.trans_le ht).le j)
        rw [← mul_pow, show exp 1 * (N : ℝ) / (j : ℝ) * t = exp 1 * t * (N : ℝ) / (j : ℝ) by ring,
          ← Real.exp_log (show 0 < exp 1 * t * (N : ℝ) / (j : ℝ) by positivity),
          ← Real.exp_nat_mul] at hch
        exact hch.trans (Real.exp_le_exp.mpr
          (mul_log_exp_div_mono ht hj_r_pos (Nat.cast_le.mpr hjk) hk_le_Nr))
    have hsum_le : ∑ j ∈ range (k + 1), (Nat.choose N j : ℝ) * t ^ j ≤ ((k : ℝ) + 1) * exp E :=
      (sum_le_sum hterm_le).trans_eq (by rw [sum_const, card_range, nsmul_eq_mul]; push_cast; rfl)
    have hκ_min_pos := cutoffKappaMin_pos hM
    have hκ_ge :=
      cutoffKappaMin_le_cutoffKappa hM hρ₀ ((cutoffMinSize_bounds M β₀ ρ₀).1.trans hN) hh
    have hκ_pos := hκ_min_pos.trans_le hκ_ge; have hCstar_ge := one_le_cutoffScaleConst hM β₀ ρ₀
    have hCstar_pos : 0 < cutoffScaleConst M β₀ ρ₀ := zero_lt_one.trans_le hCstar_ge
    set L : ℝ := log (1 / (cutoffScaleConst M β₀ ρ₀ * cutoffGamma M β₀ ρ₀))
    have hL_pos : 0 < L := by linarith [one_add_two_div_le_log_inv_scale_mul_gamma hM β₀ ρ₀,
      show 0 < 2 / cutoffKappaMin M by positivity]
    have hlog_k_ge : L ≤ log ((N : ℝ) / (cutoffScaleConst M β₀ ρ₀ * (k : ℝ))) := Real.log_le_log
      (by positivity) (by rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith)
    have hΦk_eq := cutoffSupportScale_of_pos M β₀ ρ₀ N h hk_r_pos
    have hΦk_pos : 0 < cutoffSupportScale M β₀ ρ₀ N h (k : ℝ) := by
      rw [hΦk_eq]; exact mul_pos (mul_pos hκ_pos hk_r_pos) (hL_pos.trans_le hlog_k_ge)
    have hk_le_Φ : (k : ℝ) ≤ cutoffSupportScale M β₀ ρ₀ N h (k : ℝ) / (cutoffKappaMin M * L) := by
      rw [le_div_iff₀ (mul_pos hκ_min_pos hL_pos), hΦk_eq, ← mul_assoc, mul_comm (k : ℝ)]
      exact mul_le_mul (mul_le_mul_of_nonneg_right hκ_ge hk_r_pos.le) hlog_k_ge hL_pos.le
        (by positivity)
    have hE_decomp : E = cutoffSupportScale M β₀ ρ₀ N h (k : ℝ) / cutoffKappa M ρ₀ N h +
        (k : ℝ) * log (exp 1 * t * cutoffScaleConst M β₀ ρ₀) := by
      dsimp [E]; rw [show exp 1 * t * (N : ℝ) / (k : ℝ) =
          ((N : ℝ) / (cutoffScaleConst M β₀ ρ₀ * (k : ℝ))) *
            (exp 1 * t * cutoffScaleConst M β₀ ρ₀) by field_simp [hk_r_pos.ne', hCstar_pos.ne'],
        Real.log_mul (by positivity) (by positivity), hΦk_eq]; field_simp [hκ_pos.ne']
    have hE_le_Ct : E ≤ cutoffEnumExp M β₀ ρ₀ t * cutoffSupportScale M β₀ ρ₀ N h (k : ℝ) := by
      have h1 := div_le_div_of_nonneg_left hΦk_pos.le hκ_min_pos hκ_ge
      have h2 := mul_le_mul_of_nonneg_right hk_le_Φ (Real.log_nonneg (one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (Real.one_le_exp zero_le_one) ht) hCstar_ge))
      rw [hE_decomp, cutoffEnumExp_def]; exact (add_le_add h1 h2).trans_eq (by
        change _ = ((cutoffKappaMin M)⁻¹ * (1 + _ / L)) * _
        field_simp [hκ_min_pos.ne', hL_pos.ne'])
    have hexp_E_le : exp E ≤ (cutoffLambdaConst M β₀ ρ₀ / u) ^ cutoffEnumExp M β₀ ρ₀ t := by
      rw [Real.rpow_def_of_pos (div_pos hC_pos hu_pos), mul_comm]
      exact Real.exp_le_exp.mpr (hE_le_Ct.trans (mul_le_mul_of_nonneg_left hΦk_lt.le hCt_pos.le))
    exact hsum_le.trans (mul_le_mul (by linarith) hexp_E_le (Real.exp_pos E).le (by positivity))

/-- **Lemma 5.1** stated verbatim: there exist model-only
constants $\gamma \in (0, 1/4)$, $\nu > 0$, $N_0 \ge P$, and $C_t > 0$ ($t \ge 1$) such that for
every $N \ge N_0$, $|h| \le \rho_0 N^{-1/4}$, and $C_\Lambda e^{-\nu N} < u < 1$, some integer
$0 \le k < \lfloor \gamma N \rfloor$ satisfies $e^{-\Phi_N(k + 1)} \le u / C_\Lambda$ and
`\eqref{eq:cutoff-cost}`. -/
theorem exists_vertex_cutoff {M : MixedSpinOrders} (hM : M.IsSKOrHigherOrder)
    {β₀ ρ₀ : ℝ} (hβ₀ : 0 < β₀) (hsq : β₀ ^ 2 < secondMomentThresholdSq M) (hρ₀ : 0 < ρ₀) :
    ∃ (γ ν : ℝ) (N₀ : ℕ) (C : ℝ → ℝ),
      0 < γ ∧ γ < 1 / 4 ∧ 0 < ν ∧ M.maxOrder ≤ N₀ ∧ (∀ t : ℝ, 1 ≤ t → 0 < C t) ∧
      ∀ (N : ℕ), N₀ ≤ N → ∀ h : ℝ, |h| ≤ ρ₀ * (N : ℝ) ^ (-(1 / 4 : ℝ)) →
        ∀ u : ℝ, cutoffLambdaConst M β₀ ρ₀ * exp (-ν * (N : ℝ)) < u → u < 1 →
          ∃ k < ⌊γ * (N : ℝ)⌋₊,
            exp (-cutoffSupportScale M β₀ ρ₀ N h ((k : ℝ) + 1)) ≤ u / cutoffLambdaConst M β₀ ρ₀ ∧
            ∀ t : ℝ, 1 ≤ t → ∑ j ∈ range (k + 1), (Nat.choose N j : ℝ) * t ^ j ≤
              ((N : ℝ) + 1) * (cutoffLambdaConst M β₀ ρ₀ / u) ^ C t := by
  refine ⟨cutoffGamma M β₀ ρ₀, cutoffRemainderScale M β₀ ρ₀, cutoffMinSize M β₀ ρ₀,
    cutoffEnumExp M β₀ ρ₀, (cutoffGamma_mem_Ioo hM β₀ ρ₀).1, (cutoffGamma_mem_Ioo hM β₀ ρ₀).2,
    cutoffRemainderScale_pos hM hβ₀ hsq ρ₀, (cutoffMinSize_bounds M β₀ ρ₀).1,
    fun t ht ↦ cutoffEnumExp_pos hM β₀ ρ₀ ht, fun N hN h hh u hu_lo hu_hi ↦ ?_⟩
  have hspec := selectVertexCutoff_spec hM hβ₀ hsq hρ₀ hN hh hu_lo hu_hi
  exact ⟨selectVertexCutoff M β₀ ρ₀ N h (log (cutoffLambdaConst M β₀ ρ₀ / u)),
    hspec.2.1, hspec.2.2.2.2.1, hspec.2.2.2.2.2.2.2⟩

/-- Concrete intended-domain non-vacuity check on `skOrders` and `threeSpinOrders`. -/
theorem exists_cutoff_selection_witness : (∃ (β₀ ρ₀ : ℝ) (N : ℕ) (h u : ℝ),
      0 < β₀ ∧ β₀ ^ 2 < secondMomentThresholdSq skOrders ∧ 0 < ρ₀ ∧
      cutoffMinSize skOrders β₀ ρ₀ ≤ N ∧ |h| ≤ ρ₀ * (N : ℝ) ^ (-(1 / 4 : ℝ)) ∧
      cutoffLambdaConst skOrders β₀ ρ₀ *
        exp (-cutoffRemainderScale skOrders β₀ ρ₀ * (N : ℝ)) < u ∧ u < 1) ∧
    (∃ (β₀ ρ₀ : ℝ) (N : ℕ) (h u : ℝ),
      0 < β₀ ∧ β₀ ^ 2 < secondMomentThresholdSq threeSpinOrders ∧ 0 < ρ₀ ∧
      cutoffMinSize threeSpinOrders β₀ ρ₀ ≤ N ∧ |h| ≤ ρ₀ * (N : ℝ) ^ (-(1 / 4 : ℝ)) ∧
      cutoffLambdaConst threeSpinOrders β₀ ρ₀ *
        exp (-cutoffRemainderScale threeSpinOrders β₀ ρ₀ * (N : ℝ)) < u ∧ u < 1) := by
  have build {M : MixedSpinOrders} (hM : M.IsSKOrHigherOrder) {β₀ : ℝ}
      (hβ₀ : 0 < β₀) (hsq : β₀ ^ 2 < secondMomentThresholdSq M) :
      ∃ N : ℕ, cutoffMinSize M β₀ 1 ≤ N ∧
        cutoffLambdaConst M β₀ 1 * exp (-cutoffRemainderScale M β₀ 1 * (N : ℝ)) < 3 / 4 := by
    have hC1 := one_lt_cutoffLambdaConst hM hβ₀ hsq 1
    have hν := cutoffRemainderScale_pos hM hβ₀ hsq 1
    let K : ℕ := ⌈log (2 * cutoffLambdaConst M β₀ 1) / cutoffRemainderScale M β₀ 1⌉₊
    let N : ℕ := max (cutoffMinSize M β₀ 1) (K + 1)
    have hK_lt : (K : ℝ) < (N : ℝ) := by
      have : (K : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast le_max_right (cutoffMinSize M β₀ 1) _
      linarith
    have hlog_lt : log (2 * cutoffLambdaConst M β₀ 1) < cutoffRemainderScale M β₀ 1 * (N : ℝ) := by
      simpa [mul_div_cancel₀ _ hν.ne'] using
        mul_lt_mul_of_pos_left ((Nat.le_ceil _).trans_lt hK_lt) hν
    have := (Real.log_lt_iff_lt_exp (by linarith)).mp hlog_lt; exact ⟨N, le_max_left _ _, by
      rw [neg_mul, Real.exp_neg, mul_inv_lt_iff₀ (Real.exp_pos _)]; linarith⟩
  obtain ⟨N₁, hN₁, hu₁⟩ := build skOrders_isSKOrHigherOrder (by norm_num : (0 : ℝ) < 1 / 2)
    (by rw [skOrders_secondMomentThresholdSq]; norm_num)
  obtain ⟨N₂, hN₂, hu₂⟩ := build threeSpinOrders_isSKOrHigherOrder zero_lt_one
    (by linarith [threeSpinOrders_threshold_bounds.1])
  exact ⟨⟨1 / 2, 1, N₁, 0, 3 / 4, by norm_num, by rw [skOrders_secondMomentThresholdSq]; norm_num,
      zero_lt_one, hN₁, by simp only [abs_zero]; positivity, hu₁, by norm_num⟩,
    ⟨1, 1, N₂, 0, 3 / 4, zero_lt_one, by linarith [threeSpinOrders_threshold_bounds.1],
      zero_lt_one, hN₂, by simp only [abs_zero]; positivity, hu₂, by norm_num⟩⟩
end CutoffSelectionLemma

/-! ### 3. Step-Counted `RealAlg` Model-Parameter and Cutoff-Search Subroutines -/
section CutoffAlgorithms
open RealAlg (readInput ofNat one zero ret seqBind mapSafe readInput_ops ofNat_ops one_ops zero_ops
  ret_ops seqBind_ops mapSafe_ops readInput_eval ofNat_eval one_eval ret_eval seqBind_eval
  mapSafe_eval)
private noncomputable def sqAlg {ι : Type*} (x : RealAlg ι ℝ) : RealAlg ι ℝ :=
  (memoVal x).seqBind fun v ↦ mulAlg (readVal v) (readVal v)
@[simp] private lemma sqAlg_eval {ι : Type*} (x : RealAlg ι ℝ) (env : ι → ℝ) :
    (sqAlg x).eval env = (x.eval env) ^ 2 := by simp [sqAlg, sq]
@[simp] private lemma sqAlg_ops {ι : Type*} (x : RealAlg ι ℝ) (env : ι → ℝ) :
    (sqAlg x).ops env = x.ops env + 4 := by simp [sqAlg]
private noncomputable def cubeAlg {ι : Type*} (x : RealAlg ι ℝ) : RealAlg ι ℝ :=
  (memoVal x).seqBind fun v ↦ mulAlg (mulAlg (readVal v) (readVal v)) (readVal v)
@[simp] private lemma cubeAlg_eval {ι : Type*} (x : RealAlg ι ℝ) (env : ι → ℝ) :
    (cubeAlg x).eval env = (x.eval env) ^ 3 := by simp [cubeAlg]; ring
@[simp] private lemma cubeAlg_ops {ι : Type*} (x : RealAlg ι ℝ) (env : ι → ℝ) :
    (cubeAlg x).ops env = x.ops env + 6 := by simp [cubeAlg]
private noncomputable def pow4Alg {ι : Type*} (x : RealAlg ι ℝ) : RealAlg ι ℝ := sqAlg (sqAlg x)
@[simp] private lemma pow4Alg_eval {ι : Type*} (x : RealAlg ι ℝ) (env : ι → ℝ) :
    (pow4Alg x).eval env = (x.eval env) ^ 4 := by simp [pow4Alg]; ring
@[simp] private lemma pow4Alg_ops {ι : Type*} (x : RealAlg ι ℝ) (env : ι → ℝ) :
    (pow4Alg x).ops env = x.ops env + 8 := by simp [pow4Alg]

/-- Step-counted minimum $\min(x, y)$ computed via memoization and a single `branchLt`. -/
noncomputable def minAlg {ι : Type*} (x y : RealAlg ι ℝ) : RealAlg ι ℝ := (memoVal x).seqBind
  fun vx ↦ (memoVal y).seqBind fun vy ↦ branchLt (readVal vx) (readVal vy) (readVal vx) (readVal vy)
@[simp] lemma minAlg_eval {ι : Type*} (x y : RealAlg ι ℝ) (env : ι → ℝ) :
    (minAlg x y).eval env = min (x.eval env) (y.eval env) := by
  simp only [minAlg, seqBind_eval, branchLt_eval, readVal_eval, val_memoVal_eval]
  split_ifs with h <;> [exact (min_eq_left h.le).symm; exact (min_eq_right (not_lt.mp h)).symm]
@[simp] lemma minAlg_ops {ι : Type*} (x y : RealAlg ι ℝ) (env : ι → ℝ) :
    (minAlg x y).ops env = x.ops env + y.ops env + 6 := by simp [minAlg]; omega
/-- Step-counted maximum $\max(x, y)$ computed via memoization and a single `branchLt`. -/
noncomputable def maxAlg {ι : Type*} (x y : RealAlg ι ℝ) : RealAlg ι ℝ := (memoVal x).seqBind
  fun vx ↦ (memoVal y).seqBind fun vy ↦ branchLt (readVal vx) (readVal vy) (readVal vy) (readVal vx)
@[simp] lemma maxAlg_eval {ι : Type*} (x y : RealAlg ι ℝ) (env : ι → ℝ) :
    (maxAlg x y).eval env = max (x.eval env) (y.eval env) := by
  simp only [maxAlg, seqBind_eval, branchLt_eval, readVal_eval, val_memoVal_eval]
  split_ifs with h <;> [exact (max_eq_right h.le).symm; exact (max_eq_left (not_lt.mp h)).symm]
@[simp] lemma maxAlg_ops {ι : Type*} (x y : RealAlg ι ℝ) (env : ι → ℝ) :
    (maxAlg x y).ops env = x.ops env + y.ops env + 6 := by simp [maxAlg]; omega
/-- Compute the natural floor `⌊x.eval env⌋₊` from `ceilNatAlg` and one strict comparison. -/
noncomputable def floorNatAlg {ι : Type*} (x : RealAlg ι ℝ) : RealAlg ι ℕ :=
  (memoVal x).seqBind fun vx ↦ (ceilNatAlg (readVal vx)).seqBind fun c ↦
    branchLt (readVal vx) (ofNat c) (ret (c - 1)) (ret c)
@[simp] lemma floorNatAlg_eval {ι : Type*} (x : RealAlg ι ℝ) (env : ι → ℝ) :
    (floorNatAlg x).eval env = ⌊x.eval env⌋₊ := by
  simp only [floorNatAlg, seqBind_eval, ceilNatAlg_eval, readVal_eval, val_memoVal_eval,
    branchLt_eval, ofNat_eval, ret_eval]; set v := x.eval env; split_ifs with hlt
  · rcases eq_or_lt_of_le (Nat.zero_le ⌈v⌉₊) with h0 | hpos
    · rw [← h0]; exact (Nat.floor_of_nonpos (by simpa [← h0] using hlt.le)).symm
    · have hlo : ((⌈v⌉₊ - 1 : ℕ) : ℝ) < v := Nat.lt_ceil.mp (by omega)
      exact (Nat.floor_eq_iff ((Nat.cast_nonneg _).trans hlo.le)).mpr
        ⟨hlo.le, by simpa [Nat.cast_sub hpos] using hlt⟩ |>.symm
  · simpa using (congr_arg Nat.floor (le_antisymm (Nat.le_ceil v) (not_lt.mp hlt))).symm
lemma floorNatAlg_ops_le {ι : Type*} (x : RealAlg ι ℝ) (env : ι → ℝ) :
    (floorNatAlg x).ops env ≤ x.ops env + 3 * ⌈x.eval env⌉₊ + 8 := by
  simp only [floorNatAlg, seqBind_ops, memoVal_ops, ceilNatAlg_eval, readVal_eval,
    val_memoVal_eval, branchLt_ops, readVal_ops, ofNat_ops, ret_ops, ite_self]
  have hc := ceilNatAlg_ops_le (ι := ι) (readVal ((memoVal x).eval env)) env
  simp only [readVal_ops, readVal_eval, val_memoVal_eval] at hc; omega

/-- Fixed-model real input register type storing $\beta_0$, $\rho_0$, $\beta_{\mathrm f}^2$, and
$(a_p)_{p \in \mathcal P}$. -/
abbrev ModelParamReg (M : MixedSpinOrders) : Type := Fin 3 ⊕ M.orders
/-- Canonical model-parameter register environment (`0 ↦ β₀`, `1 ↦ ρ₀`, `2 ↦ β_f^2`, `p ↦ a_p`). -/
noncomputable def modelParamEnv (M : MixedSpinOrders) (β₀ ρ₀ : ℝ) : ModelParamReg M → ℝ
  | Sum.inl 0 => β₀ | Sum.inl 1 => ρ₀ | Sum.inl 2 => secondMomentThresholdSq M
  | Sum.inr p => M.coeff p.1
@[simp] lemma modelParamEnv_beta0 (M : MixedSpinOrders) (β₀ ρ₀ : ℝ) :
    modelParamEnv M β₀ ρ₀ (Sum.inl 0) = β₀ := by rfl
@[simp] lemma modelParamEnv_rho0 (M : MixedSpinOrders) (β₀ ρ₀ : ℝ) :
    modelParamEnv M β₀ ρ₀ (Sum.inl 1) = ρ₀ := by rfl
@[simp] lemma modelParamEnv_thresholdSq (M : MixedSpinOrders) (β₀ ρ₀ : ℝ) :
    modelParamEnv M β₀ ρ₀ (Sum.inl 2) = secondMomentThresholdSq M := by rfl
@[simp] lemma modelParamEnv_coeff (M : MixedSpinOrders) (β₀ ρ₀ : ℝ) (p : M.orders) :
    modelParamEnv M β₀ ρ₀ (Sum.inr p) = M.coeff p.1 := by rfl

/-- Step-counted computation of $\beta_+ = \mathrm{compBeta}(M, \beta_0)$. -/
noncomputable def compBetaAlg (M : MixedSpinOrders) : RealAlg (ModelParamReg M) ℝ :=
  divAlg (addAlg (readInput (Sum.inl 0)) (sqrtAlg (readInput (Sum.inl 2)))) (ofNat 2)
@[simp] lemma compBetaAlg_eval (M : MixedSpinOrders) (β₀ ρ₀ : ℝ) :
    (compBetaAlg M).eval (modelParamEnv M β₀ ρ₀) = compBeta M β₀ := by
  simp [compBetaAlg, compBeta_def]
lemma compBetaAlg_ops_le (M : MixedSpinOrders) (env : ModelParamReg M → ℝ) :
    (compBetaAlg M).ops env ≤ 6 := by simp [compBetaAlg]
/-- Step-counted computation of $\theta = \mathrm{tempRatio}(M, \beta_0)$. -/
noncomputable def tempRatioAlg (M : MixedSpinOrders) : RealAlg (ModelParamReg M) ℝ :=
  divAlg (readInput (Sum.inl 0)) (compBetaAlg M)
@[simp] lemma tempRatioAlg_eval (M : MixedSpinOrders) (β₀ ρ₀ : ℝ) :
    (tempRatioAlg M).eval (modelParamEnv M β₀ ρ₀) = tempRatio M β₀ := by
  simp [tempRatioAlg, tempRatio_def]
lemma tempRatioAlg_ops_le (M : MixedSpinOrders) (env : ModelParamReg M → ℝ) :
    (tempRatioAlg M).ops env ≤ 8 := by simp [tempRatioAlg, compBetaAlg]
private noncomputable def diagRemainderAlg (M : MixedSpinOrders) : RealAlg (ModelParamReg M) ℝ :=
  sumFinsetAlg M.orders.attach fun q ↦
    divAlg (sqAlg (readInput (Sum.inr q))) (mulAlg (ofNat 2) (ofNat (q.1 - 2).factorial))
private lemma diagRemainderAlg_spec (M : MixedSpinOrders) (β₀ ρ₀ : ℝ) (env : ModelParamReg M → ℝ) :
    (diagRemainderAlg M).eval (modelParamEnv M β₀ ρ₀) = diagRemainder M ∧
      (diagRemainderAlg M).ops env ≤ 11 * M.orders.card + 1 := ⟨by
  simp only [diagRemainderAlg, sumFinsetAlg_eval, divAlg_eval, sqAlg_eval, readInput_eval,
    modelParamEnv_coeff, mulAlg_eval, ofNat_eval, diagRemainder_def]
  exact M.orders.sum_attach fun p ↦ (M.coeff p) ^ 2 / (2 * ((p - 2).factorial : ℝ)), by
  have h := sumFinsetAlg_ops_le M.orders.attach (fun q ↦ divAlg (sqAlg (readInput (Sum.inr q)))
    (mulAlg (ofNat 2) (ofNat (q.1 - 2).factorial))) env
  simp only [card_attach, divAlg_ops, sqAlg_ops, readInput_ops, mulAlg_ops, ofNat_ops, sum_const,
    smul_eq_mul] at h; dsimp [diagRemainderAlg]; omega⟩
/-- Step-counted computation of $C_+ = \mathrm{massBoundConst}(M, \beta_0, \rho_0)$. -/
noncomputable def massBoundConstAlg (M : MixedSpinOrders) : RealAlg (ModelParamReg M) ℝ :=
  (memoVal (compBetaAlg M)).seqBind fun vbp ↦
    (memoVal (divAlg (sqAlg (readVal vbp)) (readInput (Sum.inl 2)))).seqBind fun vlam ↦
      mulAlg (expAlg (addAlg (mulAlg (sqAlg (readVal vbp)) (diagRemainderAlg M))
          (mulAlg (divAlg (addAlg one (readVal vlam))
              (mulAlg (ofNat 2) (subAlg one (readVal vlam)))) (pow4Alg (readInput (Sum.inl 1))))))
        (divAlg (addAlg (ofNat 3) (readVal vlam)) (subAlg one (readVal vlam)))
@[simp] lemma massBoundConstAlg_eval (M : MixedSpinOrders) (β₀ ρ₀ : ℝ) :
    (massBoundConstAlg M).eval (modelParamEnv M β₀ ρ₀) = massBoundConst M β₀ ρ₀ := by
  simp [massBoundConstAlg, (diagRemainderAlg_spec M β₀ ρ₀ (modelParamEnv M β₀ ρ₀)).1,
    massBoundConst_def, thresholdRatio_def]
lemma massBoundConstAlg_ops_le (M : MixedSpinOrders) (env : ModelParamReg M → ℝ) :
    (massBoundConstAlg M).ops env ≤ 11 * M.orders.card + 65 := by
  simp only [massBoundConstAlg, compBetaAlg, seqBind_ops, memoVal_ops, mulAlg_ops, expAlg_ops,
    addAlg_ops, sqAlg_ops, readVal_ops, divAlg_ops, one_ops, ofNat_ops, subAlg_ops, pow4Alg_ops,
    readInput_ops, sqrtAlg_ops]; have := (diagRemainderAlg_spec M 0 0 env).2; omega
/-- Step-counted computation of $s = \mathrm{lowerTailExp}(M, \beta_0)$. -/
noncomputable def lowerTailExpAlg (M : MixedSpinOrders) : RealAlg (ModelParamReg M) ℝ :=
  subAlg (rpowAlg (tempRatioAlg M) (negAlg (divAlg one (ofNat 2)))) one
@[simp] lemma lowerTailExpAlg_eval (M : MixedSpinOrders) (β₀ ρ₀ : ℝ) :
    (lowerTailExpAlg M).eval (modelParamEnv M β₀ ρ₀) = lowerTailExp M β₀ := by
  simp [lowerTailExpAlg, lowerTailExp_def]
lemma lowerTailExpAlg_ops_le (M : MixedSpinOrders) (env : ModelParamReg M → ℝ) :
    (lowerTailExpAlg M).ops env ≤ 15 := by simp [lowerTailExpAlg, tempRatioAlg, compBetaAlg]
/-- Step-counted computation of $c = \mathrm{lowerTailCutoff}(M, \beta_0)$. -/
noncomputable def lowerTailCutoffAlg (M : MixedSpinOrders) : RealAlg (ModelParamReg M) ℝ :=
  (memoVal (divAlg (tempRatioAlg M) (ofNat 2))).seqBind fun vy ↦
    divAlg (divAlg (logAlg (divAlg (addAlg one (readVal vy)) (subAlg one (readVal vy)))) (ofNat 2))
      (readInput (Sum.inl 0))
@[simp] lemma lowerTailCutoffAlg_eval (M : MixedSpinOrders) (β₀ ρ₀ : ℝ) :
    (lowerTailCutoffAlg M).eval (modelParamEnv M β₀ ρ₀) = lowerTailCutoff M β₀ := by
  simp [lowerTailCutoffAlg, lowerTailCutoff_def, realArctanh_def]
lemma lowerTailCutoffAlg_ops_le (M : MixedSpinOrders) (env : ModelParamReg M → ℝ) :
    (lowerTailCutoffAlg M).ops env ≤ 24 := by simp [lowerTailCutoffAlg, tempRatioAlg, compBetaAlg]
private noncomputable def structureFunOneAlg (M : MixedSpinOrders) : RealAlg (ModelParamReg M) ℝ :=
  sumFinsetAlg M.orders.attach fun q ↦ divAlg (sqAlg (readInput (Sum.inr q))) (ofNat q.1.factorial)
private lemma structureFunOneAlg_spec (M : MixedSpinOrders) (β₀ ρ₀ : ℝ)
    (env : ModelParamReg M → ℝ) :
    (structureFunOneAlg M).eval (modelParamEnv M β₀ ρ₀) = structureFun M 1 ∧
      (structureFunOneAlg M).ops env ≤ 9 * M.orders.card + 1 := ⟨by
  simp only [structureFunOneAlg, sumFinsetAlg_eval, divAlg_eval, sqAlg_eval, readInput_eval,
    modelParamEnv_coeff, ofNat_eval, structureFun_def, one_pow, mul_one]
  exact M.orders.sum_attach fun p ↦ (M.coeff p) ^ 2 / (p.factorial : ℝ), by
  have h := sumFinsetAlg_ops_le M.orders.attach
    (fun q ↦ divAlg (sqAlg (readInput (Sum.inr q))) (ofNat q.1.factorial)) env
  simp only [card_attach, divAlg_ops, sqAlg_ops, readInput_ops, ofNat_ops, sum_const,
    smul_eq_mul] at h; dsimp [structureFunOneAlg]; omega⟩
/-- Step-counted computation of $\kappa_{\min} = \mathrm{cutoffKappaMin}(M)$. -/
noncomputable def cutoffKappaMinAlg (M : MixedSpinOrders) : RealAlg (ModelParamReg M) ℝ :=
  if 2 ∈ M.orders then one
  else divAlg (subAlg (ofNat M.minOrder) (ofNat 2)) (mulAlg (ofNat 2) (ofNat M.minOrder))
@[simp] lemma cutoffKappaMinAlg_eval (M : MixedSpinOrders) (env : ModelParamReg M → ℝ) :
    (cutoffKappaMinAlg M).eval env = cutoffKappaMin M := by
  unfold cutoffKappaMinAlg; split_ifs with h2 <;> simp [cutoffKappaMin_def, higherKappaMin_def, h2]
lemma cutoffKappaMinAlg_ops_le (M : MixedSpinOrders) (env : ModelParamReg M → ℝ) :
    (cutoffKappaMinAlg M).ops env ≤ 7 := by unfold cutoffKappaMinAlg; split_ifs <;> simp
/-- Step-counted computation of $C_\star = \mathrm{cutoffScaleConst}(M, \beta_0, \rho_0)$. -/
noncomputable def cutoffScaleConstAlg (M : MixedSpinOrders) : RealAlg (ModelParamReg M) ℝ :=
  if 2 ∈ M.orders then (memoVal (readInput (Sum.inl 0))).seqBind fun vb ↦
    maxAlg one (mulAlg (divAlg (mulAlg (ofNat 128) (expAlg one))
          (sqAlg (subAlg one (sqAlg (readVal vb)))))
        (addAlg (divAlg (mulAlg (sqAlg (readInput (Sum.inl 1))) (cubeAlg (readVal vb))) (ofNat 6))
          (divAlg (pow4Alg (readVal vb)) (ofNat 24))))
  else rpowAlg (mulAlg (expAlg (addAlg one (mulAlg (sqAlg (readInput (Sum.inl 0)))
      (structureFunOneAlg M)))) (sqAlg (maxAlg one (readInput (Sum.inl 1)))))
    (divAlg one (divAlg (subAlg (ofNat M.minOrder) (ofNat 2))
      (mulAlg (ofNat 2) (ofNat M.minOrder))))
@[simp] lemma cutoffScaleConstAlg_eval (M : MixedSpinOrders) (β₀ ρ₀ : ℝ) :
    (cutoffScaleConstAlg M).eval (modelParamEnv M β₀ ρ₀) = cutoffScaleConst M β₀ ρ₀ := by
  unfold cutoffScaleConstAlg; have hs := (structureFunOneAlg_spec M β₀ ρ₀ (modelParamEnv M β₀ ρ₀)).1
  split_ifs with h2 <;> simp [cutoffScaleConst_def, skScaleConst_def, skBaseConst_def, hs,
    higherScaleConst_def, higherBaseConst_def, higherFieldCap_def, higherKappaMin_def, h2]
lemma cutoffScaleConstAlg_ops_le (M : MixedSpinOrders) (env : ModelParamReg M → ℝ) :
    (cutoffScaleConstAlg M).ops env ≤ 9 * M.orders.card + 65 := by
  unfold cutoffScaleConstAlg; have hs := (structureFunOneAlg_spec M 0 0 env).2
  split_ifs <;> simp only [seqBind_ops, memoVal_ops, readInput_ops, maxAlg_ops, one_ops, mulAlg_ops,
    divAlg_ops, ofNat_ops, expAlg_ops, sqAlg_ops, subAlg_ops, readVal_ops, addAlg_ops, cubeAlg_ops,
    pow4Alg_ops, rpowAlg_ops] <;> omega
/-- Step-counted computation of $C_\Lambda = \mathrm{cutoffLambdaConst}(M, \beta_0, \rho_0)$. -/
noncomputable def cutoffLambdaConstAlg (M : MixedSpinOrders) : RealAlg (ModelParamReg M) ℝ :=
  if 2 ∈ M.orders then
    let skM := (memoVal (subAlg one (sqAlg (readInput (Sum.inl 0))))).seqBind fun vd ↦
      mulAlg (sqrtAlg (divAlg (ofNat 2) (readVal vd))) (expAlg (divAlg
        (mulAlg (pow4Alg (readInput (Sum.inl 1))) (sqAlg (readInput (Sum.inl 0)))) (readVal vd)))
    mulAlg (ofNat 8) (addAlg (mulAlg (ofNat 2) skM) (mulAlg (ofNat 3) (massBoundConstAlg M)))
  else mulAlg (ofNat 8) (addAlg (ofNat 2) (massBoundConstAlg M))
@[simp] lemma cutoffLambdaConstAlg_eval (M : MixedSpinOrders) (β₀ ρ₀ : ℝ) :
    (cutoffLambdaConstAlg M).eval (modelParamEnv M β₀ ρ₀) = cutoffLambdaConst M β₀ ρ₀ := by
  unfold cutoffLambdaConstAlg
  split_ifs with h2 <;> simp [cutoffLambdaConst_def, skMassConst_def, h2]
lemma cutoffLambdaConstAlg_ops_le (M : MixedSpinOrders) (env : ModelParamReg M → ℝ) :
    (cutoffLambdaConstAlg M).ops env ≤ 11 * M.orders.card + 105 := by
  unfold cutoffLambdaConstAlg; have hm := massBoundConstAlg_ops_le M env
  split_ifs <;> simp only [seqBind_ops, memoVal_ops, subAlg_ops, one_ops, sqAlg_ops, readInput_ops,
    mulAlg_ops, addAlg_ops, sqrtAlg_ops, divAlg_ops, ofNat_ops, readVal_ops, expAlg_ops,
    pow4Alg_ops] <;> omega
/-- Step-counted computation of $\gamma = \mathrm{cutoffGamma}(M, \beta_0, \rho_0)$. -/
noncomputable def cutoffGammaAlg (M : MixedSpinOrders) : RealAlg (ModelParamReg M) ℝ :=
  minAlg (divAlg one (ofNat 8)) (divAlg
    (expAlg (negAlg (addAlg one (divAlg (ofNat 2) (cutoffKappaMinAlg M))))) (cutoffScaleConstAlg M))
@[simp] lemma cutoffGammaAlg_eval (M : MixedSpinOrders) (β₀ ρ₀ : ℝ) :
    (cutoffGammaAlg M).eval (modelParamEnv M β₀ ρ₀) = cutoffGamma M β₀ ρ₀ := by
  simp [cutoffGammaAlg, cutoffGamma_def]
lemma cutoffGammaAlg_ops_le (M : MixedSpinOrders) (env : ModelParamReg M → ℝ) :
    (cutoffGammaAlg M).ops env ≤ 9 * M.orders.card + 90 := by
  simp only [cutoffGammaAlg, minAlg_ops, divAlg_ops, one_ops, ofNat_ops, expAlg_ops, negAlg_ops,
    addAlg_ops]; have := cutoffKappaMinAlg_ops_le M env; have := cutoffScaleConstAlg_ops_le M env
  omega
/-- Step-counted computation of $N_0 = \mathrm{cutoffMinSize}(M, \beta_0, \rho_0)$. -/
noncomputable def cutoffMinSizeAlg (M : MixedSpinOrders) : RealAlg (ModelParamReg M) ℕ :=
  (ceilNatAlg (divAlg (ofNat 2) (cutoffGammaAlg M))).mapSafe fun c ↦ max M.maxOrder (max 4 c)
@[simp] lemma cutoffMinSizeAlg_eval (M : MixedSpinOrders) (β₀ ρ₀ : ℝ) :
    (cutoffMinSizeAlg M).eval (modelParamEnv M β₀ ρ₀) = cutoffMinSize M β₀ ρ₀ := by
  simp [cutoffMinSizeAlg, cutoffMinSize_def]
lemma cutoffMinSizeAlg_ops_le (M : MixedSpinOrders) (β₀ ρ₀ : ℝ) :
    (cutoffMinSizeAlg M).ops (modelParamEnv M β₀ ρ₀) ≤
      9 * M.orders.card + 3 * cutoffMinSize M β₀ ρ₀ + 100 := by
  simp only [cutoffMinSizeAlg, mapSafe_ops]
  have hc := ceilNatAlg_ops_le (divAlg (ofNat 2) (cutoffGammaAlg M)) (modelParamEnv M β₀ ρ₀)
  simp only [divAlg_eval, ofNat_eval, Nat.cast_ofNat, cutoffGammaAlg_eval, divAlg_ops,
    ofNat_ops] at hc; have := cutoffGammaAlg_ops_le M (modelParamEnv M β₀ ρ₀)
  have : ⌈2 / cutoffGamma M β₀ ρ₀⌉₊ ≤ cutoffMinSize M β₀ ρ₀ := by
    rw [cutoffMinSize_def]; exact (le_max_right 4 _).trans (le_max_right _ _)
  omega
/-- Step-counted computation of $c_1 = \mathrm{cutoffDecayRate}(M, \beta_0, \rho_0)$. -/
noncomputable def cutoffDecayRateAlg (M : MixedSpinOrders) : RealAlg (ModelParamReg M) ℝ :=
  if 2 ∈ M.orders then mulAlg (divAlg (mulAlg (ofNat 3) (cutoffGammaAlg M)) (ofNat 2))
    (logAlg (divAlg one (sqAlg (tempRatioAlg M))))
  else mulAlg (divAlg (cutoffGammaAlg M) (ofNat M.maxOrder))
    (logAlg (divAlg one (sqAlg (tempRatioAlg M))))
@[simp] lemma cutoffDecayRateAlg_eval (M : MixedSpinOrders) (β₀ ρ₀ : ℝ) :
    (cutoffDecayRateAlg M).eval (modelParamEnv M β₀ ρ₀) = cutoffDecayRate M β₀ ρ₀ := by
  unfold cutoffDecayRateAlg; split_ifs with h2 <;> simp [cutoffDecayRate_def, h2]
lemma cutoffDecayRateAlg_ops_le (M : MixedSpinOrders) (env : ModelParamReg M → ℝ) :
    (cutoffDecayRateAlg M).ops env ≤ 9 * M.orders.card + 115 := by
  unfold cutoffDecayRateAlg; have := cutoffGammaAlg_ops_le M env; have := tempRatioAlg_ops_le M env
  split_ifs <;> simp only [mulAlg_ops, divAlg_ops, logAlg_ops, one_ops, sqAlg_ops, ofNat_ops] <;>
    omega
/-- Step-counted computation of $\nu = \mathrm{cutoffRemainderScale}(M, \beta_0, \rho_0)$. -/
noncomputable def cutoffRemainderScaleAlg (M : MixedSpinOrders) : RealAlg (ModelParamReg M) ℝ :=
  (memoVal (cutoffGammaAlg M)).seqBind fun vγ ↦
    mulAlg (divAlg one (ofNat 4)) (minAlg one (minAlg (cutoffDecayRateAlg M)
      (mulAlg (divAlg (mulAlg (cutoffKappaMinAlg M) (readVal vγ)) (ofNat 2))
        (logAlg (divAlg (ofNat 2) (mulAlg (cutoffScaleConstAlg M) (readVal vγ)))))))
@[simp] lemma cutoffRemainderScaleAlg_eval (M : MixedSpinOrders) (β₀ ρ₀ : ℝ) :
    (cutoffRemainderScaleAlg M).eval (modelParamEnv M β₀ ρ₀) = cutoffRemainderScale M β₀ ρ₀ := by
  simp [cutoffRemainderScaleAlg, cutoffRemainderScale_def]
lemma cutoffRemainderScaleAlg_ops_le (M : MixedSpinOrders) (env : ModelParamReg M → ℝ) :
    (cutoffRemainderScaleAlg M).ops env ≤ 27 * M.orders.card + 305 := by
  simp only [cutoffRemainderScaleAlg, seqBind_ops, memoVal_ops, mulAlg_ops, divAlg_ops, one_ops,
    ofNat_ops, minAlg_ops, logAlg_ops, readVal_ops]
  have := cutoffGammaAlg_ops_le M env; have := cutoffDecayRateAlg_ops_le M env
  have := cutoffKappaMinAlg_ops_le M env; have := cutoffScaleConstAlg_ops_le M env; omega
/-- Step-counted computation of $\Phi_N(t) = \mathrm{supportScale}(\kappa, C_\star, N, t)$. -/
noncomputable def supportScaleAlg {ι : Type*} (N : ℕ)
    (kappaAlg scaleAlg tAlg : RealAlg ι ℝ) : RealAlg ι ℝ :=
  (memoVal tAlg).seqBind fun vt ↦ branchPos (readVal vt) (mulAlg (mulAlg kappaAlg (readVal vt))
    (logAlg (divAlg (ofNat N) (mulAlg scaleAlg (readVal vt))))) zero
@[simp] lemma supportScaleAlg_eval {ι : Type*} (N : ℕ) (kappaAlg scaleAlg tAlg : RealAlg ι ℝ)
    (env : ι → ℝ) : (supportScaleAlg N kappaAlg scaleAlg tAlg).eval env =
      supportScale (kappaAlg.eval env) (scaleAlg.eval env) N (tAlg.eval env) := by
  simp [supportScaleAlg, supportScale_def]
lemma supportScaleAlg_ops_le {ι : Type*} (N : ℕ) (kappaAlg scaleAlg tAlg : RealAlg ι ℝ)
    (env : ι → ℝ) : (supportScaleAlg N kappaAlg scaleAlg tAlg).ops env ≤
      kappaAlg.ops env + scaleAlg.ops env + tAlg.ops env + 13 := by
  simp only [supportScaleAlg, seqBind_ops, memoVal_ops, branchPos_ops, readVal_ops, mulAlg_ops,
    logAlg_ops, divAlg_ops, ofNat_ops, zero_ops]; split_ifs <;> omega
/-- Step-counted computation of $\kappa = \mathrm{cutoffKappa}(M, \rho_0, N, h)$ (Algorithm 4). -/
noncomputable def cutoffKappaAlg {ι : Type*} (M : MixedSpinOrders) (N : ℕ)
    (rho0Alg hAlg : RealAlg ι ℝ) : RealAlg ι ℝ := if 2 ∈ M.orders then one else
  let baseExp : RealAlg ι ℝ := divAlg (subAlg (ofNat M.minOrder) (ofNat 2)) (ofNat M.minOrder)
  (memoVal hAlg).seqBind fun vh ↦ branchPos (absAlg (readVal vh))
    (minAlg baseExp (subAlg (divAlg (mulAlg (ofNat 2)
        (logAlg (divAlg (maxAlg one rho0Alg) (absAlg (tanhAlg (readVal vh))))))
      (logAlg (ofNat N))) (divAlg one (ofNat M.minOrder)))) baseExp
@[simp] lemma cutoffKappaAlg_eval {ι : Type*} (M : MixedSpinOrders) (N : ℕ)
    (rho0Alg hAlg : RealAlg ι ℝ) (env : ι → ℝ) : (cutoffKappaAlg M N rho0Alg hAlg).eval env =
      cutoffKappa M (rho0Alg.eval env) N (hAlg.eval env) := by
  unfold cutoffKappaAlg; split_ifs with h2
  · simp [cutoffKappa_def, h2]
  · simp only [seqBind_eval, branchPos_eval, absAlg_eval, readVal_eval, val_memoVal_eval, abs_pos,
      minAlg_eval, subAlg_eval, divAlg_eval, mulAlg_eval, ofNat_eval, logAlg_eval, maxAlg_eval,
      one_eval, tanhAlg_eval, cutoffKappa_def, h2, ↓reduceIte, higherKappa_def, higherFieldCap_def]
    by_cases hh0 : hAlg.eval env = 0 <;> simp [hh0]
lemma cutoffKappaAlg_ops_le {ι : Type*} (M : MixedSpinOrders) (N : ℕ)
    (rho0Alg hAlg : RealAlg ι ℝ) (env : ι → ℝ) :
    (cutoffKappaAlg M N rho0Alg hAlg).ops env ≤ rho0Alg.ops env + hAlg.ops env + 40 := by
  unfold cutoffKappaAlg; split_ifs
  · simp
  · simp only [seqBind_ops, memoVal_ops, branchPos_ops, absAlg_ops, readVal_ops, minAlg_ops,
      divAlg_ops, subAlg_ops, ofNat_ops, mulAlg_ops, logAlg_ops, maxAlg_ops, one_ops,
      tanhAlg_ops]; split_ifs <;> omega
private noncomputable def cutoffSearchStep {ι : Type*} (N : ℕ)
    (vKappa vScale vLambda : MemoVal) (j : ℕ) (acc : Option ℕ) : RealAlg ι (Option ℕ) :=
  match acc with
  | some k => ret (some k)
  | none => branchLt (supportScaleAlg N (readVal vKappa) (readVal vScale) (ofNat (j + 1)))
      (readVal vLambda) (ret none) (ret (some j))
/-- Step-counted linear scan finding the smallest $0 \le k < \lfloor \gamma N \rfloor$ with
$\Phi_N(k + 1) \ge \Lambda$ from memoized registers $(\gamma, \kappa, C_\star, \Lambda)$. -/
noncomputable def selectVertexCutoffFromMemoAlg {ι : Type*} (N : ℕ)
    (vGamma vKappa vScale vLambda : MemoVal) : RealAlg ι ℕ :=
  (floorNatAlg (mulAlg (readVal vGamma) (ofNat N))).seqBind fun B ↦
    (foldRangeAlg B (none : Option ℕ) (cutoffSearchStep N vKappa vScale vLambda)).mapSafe
      fun o ↦ o.getD 0
lemma selectVertexCutoffFromMemoAlg_eval {ι : Type*} (M : MixedSpinOrders) (β₀ ρ₀ : ℝ) (N : ℕ)
    (h Λ : ℝ) (vGamma vKappa vScale vLambda : MemoVal) (env : ι → ℝ)
    (hγ : vGamma.val = cutoffGamma M β₀ ρ₀) (hκ : vKappa.val = cutoffKappa M ρ₀ N h)
    (hC : vScale.val = cutoffScaleConst M β₀ ρ₀) (hΛ : vLambda.val = Λ) :
    (selectVertexCutoffFromMemoAlg N vGamma vKappa vScale vLambda : RealAlg ι ℕ).eval env =
      selectVertexCutoff M β₀ ρ₀ N h Λ := by
  simp only [selectVertexCutoffFromMemoAlg, seqBind_eval, floorNatAlg_eval, mulAlg_eval,
    readVal_eval, ofNat_eval, mapSafe_eval, hγ]; set B := ⌊cutoffGamma M β₀ ρ₀ * (N : ℝ)⌋₊
  let P : ℕ → Option ℕ → Prop := fun m o ↦ match o with
    | none => ∀ j < m, cutoffSupportScale M β₀ ρ₀ N h ((j : ℝ) + 1) < Λ
    | some k => k < m ∧ Λ ≤ cutoffSupportScale M β₀ ρ₀ N h ((k : ℝ) + 1) ∧
        ∀ j < k, cutoffSupportScale M β₀ ρ₀ N h ((j : ℝ) + 1) < Λ
  have hinv : P B ((foldRangeAlg B (none : Option ℕ)
      (cutoffSearchStep N vKappa vScale vLambda) : RealAlg ι _).eval env) := by
    refine foldRangeAlg_invariant P B none _ env (fun _ hj ↦ absurd hj (Nat.not_lt_zero _)) ?_
    intro j _ acc; cases acc with
    | some k =>
      simp only [P, cutoffSearchStep, ret_eval]; exact fun h ↦ ⟨Nat.lt_succ_of_lt h.1, h.2⟩
    | none =>
      intro hacc; simp only [cutoffSearchStep, branchLt_eval, supportScaleAlg_eval, readVal_eval,
        ofNat_eval, hκ, hC, hΛ, Nat.cast_add, Nat.cast_one, ret_eval, ← cutoffSupportScale_def]
      split_ifs with hlt
      · exact fun i hi ↦ (eq_or_lt_of_le (Nat.lt_succ_iff.mp hi)).elim (· ▸ hlt) (hacc i)
      · exact ⟨Nat.lt_succ_self j, not_lt.mp hlt, hacc⟩
  rw [selectVertexCutoff_def]; dsimp only
  cases hout : ((foldRangeAlg B (none : Option ℕ)
      (cutoffSearchStep N vKappa vScale vLambda) : RealAlg ι _).eval env) with
  | none =>
    rw [hout] at hinv; simp only [Option.getD_none]; split_ifs with hS
    · obtain ⟨j, hj⟩ := hS; rw [mem_filter, mem_range] at hj
      exact absurd hj.2 (not_le_of_gt (hinv j hj.1))
    · rfl
  | some k =>
    rw [hout] at hinv; obtain ⟨hkB, hkge, hkmin⟩ := hinv; simp only [Option.getD_some]
    split_ifs with hS
    · have hkS : k ∈ (range B).filter
          (fun m : ℕ ↦ Λ ≤ cutoffSupportScale M β₀ ρ₀ N h ((m : ℝ) + 1)) :=
        mem_filter.mpr ⟨mem_range.mpr hkB, hkge⟩
      refine le_antisymm ?_ (min'_le _ k hkS)
      by_contra hlt
      have hm := min'_mem _ hS
      rw [mem_filter] at hm
      exact absurd hm.2 (not_le_of_gt (hkmin _ (not_le.mp hlt)))
    · exact absurd ⟨k, mem_filter.mpr ⟨mem_range.mpr hkB, hkge⟩⟩ hS
lemma selectVertexCutoffFromMemoAlg_ops_le {ι : Type*} (N : ℕ)
    (vGamma vKappa vScale vLambda : MemoVal) (env : ι → ℝ) (hγ : vGamma.val ≤ 1) :
    (selectVertexCutoffFromMemoAlg N vGamma vKappa vScale vLambda : RealAlg ι ℕ).ops env ≤
      24 * N + 15 := by
  simp only [selectVertexCutoffFromMemoAlg, seqBind_ops, floorNatAlg_eval, mulAlg_eval,
    readVal_eval, ofNat_eval, mapSafe_ops]
  have hf := floorNatAlg_ops_le (ι := ι) (mulAlg (readVal vGamma) (ofNat N)) env
  simp only [mulAlg_ops, readVal_ops, ofNat_ops, mulAlg_eval, readVal_eval, ofNat_eval] at hf
  have hprod_le : vGamma.val * (N : ℝ) ≤ (N : ℝ) := mul_le_of_le_one_left (Nat.cast_nonneg N) hγ
  have hceil_le := Nat.ceil_le.mpr hprod_le; have hfloor_le := Nat.floor_le_of_le hprod_le
  have hloop := foldRangeAlg_ops_le (⌊vGamma.val * (N : ℝ)⌋₊) 20 (none : Option ℕ)
    (cutoffSearchStep N vKappa vScale vLambda) env fun j _ acc ↦ by
      cases acc with
      | some k => simp [cutoffSearchStep]
      | none =>
        simp only [cutoffSearchStep, branchLt_ops, readVal_ops, ret_ops, ite_self]
        have hs := supportScaleAlg_ops_le (ι := ι) N (readVal vKappa) (readVal vScale)
          (ofNat (j + 1)) env
        simp only [readVal_ops, ofNat_ops] at hs; omega
  nlinarith
/-- End-to-end step-counted computation of `selectVertexCutoff M β₀ ρ₀ N h Λ` in
$O(|\mathcal P| + N + 1)$ operations. -/
noncomputable def selectVertexCutoffAlg {ι : Type*} (M : MixedSpinOrders) (N : ℕ)
    (paramMap : ModelParamReg M → ι) (hAlg lambdaAlg : RealAlg ι ℝ) : RealAlg ι ℕ :=
  (memoVal (reindexAlg paramMap (cutoffGammaAlg M))).seqBind fun vGamma ↦
    (memoVal (reindexAlg paramMap (cutoffScaleConstAlg M))).seqBind fun vScale ↦
      (memoVal (cutoffKappaAlg M N (readInput (paramMap (Sum.inl 1))) hAlg)).seqBind fun vKappa ↦
        (memoVal lambdaAlg).seqBind fun vLambda ↦
          selectVertexCutoffFromMemoAlg N vGamma vKappa vScale vLambda
lemma selectVertexCutoffAlg_eval {ι : Type*} (M : MixedSpinOrders) (β₀ ρ₀ : ℝ) (N : ℕ)
    (paramMap : ModelParamReg M → ι) (hAlg lambdaAlg : RealAlg ι ℝ) (env : ι → ℝ)
    (henv : env ∘ paramMap = modelParamEnv M β₀ ρ₀) :
    (selectVertexCutoffAlg M N paramMap hAlg lambdaAlg).eval env =
      selectVertexCutoff M β₀ ρ₀ N (hAlg.eval env) (lambdaAlg.eval env) := by
  have hrho : env (paramMap (Sum.inl 1)) = ρ₀ := by simpa using congr_fun henv (Sum.inl 1)
  simp only [selectVertexCutoffAlg, seqBind_eval]
  refine selectVertexCutoffFromMemoAlg_eval M β₀ ρ₀ N (hAlg.eval env) (lambdaAlg.eval env)
    _ _ _ _ env ?_ ?_ ?_ (by simp) <;> simp [henv, hrho]
lemma selectVertexCutoffAlg_ops_le {ι : Type*} (M : MixedSpinOrders) (β₀ ρ₀ : ℝ) (N : ℕ)
    (paramMap : ModelParamReg M → ι) (hAlg lambdaAlg : RealAlg ι ℝ) (env : ι → ℝ)
    (henv : env ∘ paramMap = modelParamEnv M β₀ ρ₀) :
    (selectVertexCutoffAlg M N paramMap hAlg lambdaAlg).ops env ≤
      18 * M.orders.card + 24 * N + 220 + hAlg.ops env + lambdaAlg.ops env := by
  simp only [selectVertexCutoffAlg, seqBind_ops, memoVal_ops, reindexAlg_ops]
  have := cutoffGammaAlg_ops_le M (env ∘ paramMap)
  have := cutoffScaleConstAlg_ops_le M (env ∘ paramMap)
  have hk := cutoffKappaAlg_ops_le M N (readInput (paramMap (Sum.inl 1))) hAlg env
  simp only [readInput_ops] at hk
  set vGamma := (memoVal (reindexAlg paramMap (cutoffGammaAlg M))).eval env
  have hvγ : vGamma.val ≤ 1 := by
    have hval : vGamma.val = cutoffGamma M β₀ ρ₀ := by simp [vGamma, henv]
    rw [hval]; exact (cutoffGamma_le_one_eighth M β₀ ρ₀).trans (by norm_num)
  have := selectVertexCutoffFromMemoAlg_ops_le N vGamma
    ((memoVal (cutoffKappaAlg M N (readInput (paramMap (Sum.inl 1))) hAlg)).eval env)
    ((memoVal (reindexAlg paramMap (cutoffScaleConstAlg M))).eval env)
    ((memoVal lambdaAlg).eval env) env hvγ
  omega

end CutoffAlgorithms

end Papers.arxiv_2610_37630
