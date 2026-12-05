module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu-Shin Huang, Chao Tian, Krishna
   Narayanan, "Optimal Multi-bit Generative Watermarking Schemes Under Worst-Case False-Alarm
   Constraints", arXiv:2604.08759 (v1), https://arxiv.org/abs/2604.08759. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_08759.Defs
public import PaperLib.Optimization.LinearProgramming.StandardForm

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Comparison with He et al.'s Bijective Key Set, LP Dual Certificate, and Discrepancies

Formalization of Section 7.1 and Appendix G of Yu-Shin Huang, Chao Tian, and Krishna Narayanan,
"Optimal Multi-bit Generative Watermarking Schemes Under Worst-Case False-Alarm Constraints"
(`arXiv:2604.08759v1`), together with the counterexample for Section 7.1 at $\alpha = 0.9$, the
repaired suboptimality theorem for $\alpha \in (0.96, 1)$, and the Appendix E counting sanity check,
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `heKeyVec`, `heDecoder`, `heTargetPX`, `isProbDist_heTargetPX`, `heDecoder_bijective_of_ne_zero`,
  `heDecoder_bijective_x`, `isReducedKey_heKeyVec`: He et al.'s bijective key set $\mathcal{Z}_{bi}$
  and target token distribution $(0.01, 0.04, 0.95)$.
- `heLPMatrix`, `heLPRHS`, `heLPCost`, `hePrimalVec`, `isPrimalFeasible_heLP`, `heDualVec`,
  `isDualFeasible_heLP`, `heLPRHS_dotProduct_heDualVec`, `heDecoder_missDetection_ge`: standard-form
  linear program and dual certificate proving $\beta_{\max} \ge 0.47$ for any valid scheme on
  `heTargetPX` using `heDecoder`.
- `optimal_formula_heTargetPX_of_gt`, `heDecoder_lt_missDetection_of_gt`,
  `heDecoder_not_optimal_of_gt`, `heDecoder_not_optimal_99_div_100`: suboptimality of `heDecoder` on
  `heTargetPX` for every $\alpha \in (0.96, 1)$ (in particular at $\alpha = 0.99$, where the optimal
  miss-detection bound is $0.455 < 0.47$).
- `heWitnessPZ`, `heWitnessPm`, `exists_optimal_heDecoder_alpha_0_9`,
  `optimalMissDetection_heTargetPX_0_9`: explicit valid scheme on $\mathcal{Z}_{bi}$ achieving the
  optimal worst-case miss-detection probability $0.5$ at $\alpha = 0.9$.
- `anchored_count_counterexample_4_3_2`: direct verification on `ReducedKey 4 3` of the Appendix E
  anchored preimage cardinality discrepancy ($2 \ne 4$ for $N = 4, T = 3, K = 2, x = 0$).

## Source correspondence (`opt_multibit_WM.tex`, `v1`)

- Section 7.1 (Table 5): `heKeyVec`, `heDecoder`, `heTargetPX`, `heDecoder_bijective_of_ne_zero`,
  `heDecoder_bijective_x`, `isReducedKey_heKeyVec`.
- Appendix G: `heLPMatrix`, `heLPRHS`, `heLPCost`, `isPrimalFeasible_heLP`, `heDualVec`,
  `isDualFeasible_heLP`, `heLPRHS_dotProduct_heDualVec`, `heDecoder_missDetection_ge`,
  `heDecoder_not_optimal_99_div_100`.
- Section 7.1 & Appendix G (repaired suboptimality for $\alpha \in (0.96, 1)$, $\alpha = 0.9$
  witness, and $14$-entry dual vector; see `README.md#formalization-notes`):
  `optimal_formula_heTargetPX_of_gt`, `heDecoder_not_optimal_of_gt`, `heDualVec`, `heWitnessPZ`,
  `heWitnessPm`, `exists_optimal_heDecoder_alpha_0_9`.
- Appendix E (counting discrepancy at $N = 4, T = 3, K = 2$; see
  `README.md#formalization-notes`): `anchored_count_counterexample_4_3_2`.
-/

@[expose] public section

open scoped BigOperators Matrix
open ProbabilityTheory

namespace Papers.arxiv_2604_08759

section HeBijectiveKeySet

/-- Explicit bijective-pattern key set $\mathcal{Z}_{bi}$ on $N = 3$ tokens and $T = 2$ messages,
ordering $(1,2,0), (0,1,2), (2,0,1), (0,0,0)$. -/
def heKeyVec (ζ : Fin 4) : Fin 3 → Fin 3 :=
  match ζ.val with
  | 0 => ![1, 2, 0]
  | 1 => ![0, 1, 2]
  | 2 => ![2, 0, 1]
  | _ => ![0, 0, 0]

/-- Unfolding formula for `heKeyVec`. -/
lemma heKeyVec_def (ζ : Fin 4) :
    heKeyVec ζ = match ζ.val with
      | 0 => ![1, 2, 0]
      | 1 => ![0, 1, 2]
      | 2 => ![2, 0, 1]
      | _ => ![0, 0, 0] := rfl

/-- Evaluation of `heKeyVec` at index `0`. -/
@[simp] lemma heKeyVec_zero : heKeyVec 0 = ![1, 2, 0] := rfl
/-- Evaluation of `heKeyVec` at index `1`. -/
@[simp] lemma heKeyVec_one : heKeyVec 1 = ![0, 1, 2] := rfl
/-- Evaluation of `heKeyVec` at index `2`. -/
@[simp] lemma heKeyVec_two : heKeyVec 2 = ![2, 0, 1] := rfl
/-- Evaluation of `heKeyVec` at index `3` (the all-zero vector). -/
@[simp] lemma heKeyVec_three : heKeyVec 3 = ![0, 0, 0] := rfl

/-- The deterministic decoder induced by `heKeyVec`. -/
def heDecoder : WatermarkingDecoder (Fin 3) (Fin 4) 2 := fun x ζ ↦ heKeyVec ζ x

/-- Unfolding formula for `heDecoder`. -/
lemma heDecoder_def : heDecoder = fun x ζ ↦ heKeyVec ζ x := rfl

/-- Pointwise evaluation of `heDecoder`. -/
@[simp, grind =]
lemma heDecoder_apply (x : Fin 3) (ζ : Fin 4) : heDecoder x ζ = heKeyVec ζ x := rfl

/-- Target token probability distribution $P_X = (0.01, 0.04, 0.95)$. -/
noncomputable def heTargetPX : Fin 3 → ℝ := ![1 / 100, 4 / 100, 95 / 100]

/-- Unfolding formula for `heTargetPX`. -/
lemma heTargetPX_def : heTargetPX = ![1 / 100, 4 / 100, 95 / 100] := rfl

/-- Evaluation of `heTargetPX` at index `0`. -/
@[simp] lemma heTargetPX_zero : heTargetPX 0 = 1 / 100 := rfl
/-- Evaluation of `heTargetPX` at index `1`. -/
@[simp] lemma heTargetPX_one : heTargetPX 1 = 4 / 100 := rfl
/-- Evaluation of `heTargetPX` at index `2`. -/
@[simp] lemma heTargetPX_two : heTargetPX 2 = 95 / 100 := rfl

/-- `heTargetPX` is a valid probability distribution on `Fin 3`. -/
lemma isProbDist_heTargetPX : IsProbDist heTargetPX := by
  refine isProbDist_iff.mpr ⟨fun x ↦ ?_, ?_⟩
  · fin_cases x <;> norm_num
  · rw [Fin.sum_univ_three]; norm_num

/-- Every nonzero key $\zeta \in \mathcal{Z}_{bi} \setminus \{0\}$ defines a bijection
`Fin 3 → Fin 3` under `heDecoder · ζ`. -/
theorem heDecoder_bijective_of_ne_zero :
    ∀ ζ : Fin 3, Function.Bijective (fun x : Fin 3 ↦ heDecoder x ζ.castSucc) := by
  intro ζ
  refine Finite.injective_iff_bijective.mp fun a b h ↦ ?_
  fin_cases ζ <;> fin_cases a <;> fin_cases b <;> revert h <;> decide

/-- Every token $x \in \mathrm{Fin}\,3$ defines a bijection $\zeta \mapsto \gamma(x, \zeta)$
on the three nonzero keys of $\mathcal{Z}_{bi}$. -/
theorem heDecoder_bijective_x :
    ∀ x : Fin 3, Function.Bijective (fun ζ : Fin 3 ↦ heDecoder x ζ.castSucc) := by
  intro x
  refine Finite.injective_iff_bijective.mp fun a b h ↦ ?_
  fin_cases x <;> fin_cases a <;> fin_cases b <;> revert h <;> decide

/-- Every key in `heKeyVec` belongs to the $(3, 2)$ reduced key set $\mathcal{Z}_2^3$. -/
theorem isReducedKey_heKeyVec : ∀ ζ : Fin 4, IsReducedKey 3 2 (heKeyVec ζ) := by
  intro ζ
  rw [isReducedKey_iff_unique_pos (by omega : 2 ≤ 3)]
  fin_cases ζ
  · refine Or.inr fun m ↦ ?_
    fin_cases m
    · exact ⟨0, rfl, fun i hi ↦ by fin_cases i <;> revert hi <;> decide⟩
    · exact ⟨1, rfl, fun i hi ↦ by fin_cases i <;> revert hi <;> decide⟩
  · refine Or.inr fun m ↦ ?_
    fin_cases m
    · exact ⟨1, rfl, fun i hi ↦ by fin_cases i <;> revert hi <;> decide⟩
    · exact ⟨2, rfl, fun i hi ↦ by fin_cases i <;> revert hi <;> decide⟩
  · refine Or.inr fun m ↦ ?_
    fin_cases m
    · exact ⟨2, rfl, fun i hi ↦ by fin_cases i <;> revert hi <;> decide⟩
    · exact ⟨0, rfl, fun i hi ↦ by fin_cases i <;> revert hi <;> decide⟩
  · exact Or.inl (by ext x; fin_cases x <;> rfl)

end HeBijectiveKeySet

section StandardFormLP

private def colP1 (x : Fin 3) (ζ : Fin 4) : Fin 34 := ⟨4 * x.val + ζ.val, by omega⟩
private def colP2 (x : Fin 3) (ζ : Fin 4) : Fin 34 := ⟨12 + 4 * x.val + ζ.val, by omega⟩
private def colPZ (ζ : Fin 4) : Fin 34 := ⟨24 + ζ.val, by omega⟩
private def colT : Fin 34 := ⟨28, by omega⟩
private def colSlack (k : Fin 5) : Fin 34 := ⟨29 + k.val, by omega⟩

private def rowFA (x : Fin 3) : Fin 19 := ⟨x.val, by omega⟩
private def rowMD (m : Fin 2) : Fin 19 := ⟨3 + m.val, by omega⟩
private def rowX1 (x : Fin 3) : Fin 19 := ⟨5 + x.val, by omega⟩
private def rowX2 (x : Fin 3) : Fin 19 := ⟨8 + x.val, by omega⟩
private def rowZ1 (ζ : Fin 4) : Fin 19 := ⟨11 + ζ.val, by omega⟩
private def rowZ2 (ζ : Fin 4) : Fin 19 := ⟨15 + ζ.val, by omega⟩

private def heLPInt (i : Fin 19) (j : Fin 34) : ℤ :=
  if hi0 : i.val < 3 then
    if hjZ : 24 ≤ j.val ∧ j.val < 28 then
      if heDecoder ⟨i.val, hi0⟩ ⟨j.val - 24, by omega⟩ ≠ 0 then 1 else 0
    else if j.val = 29 + i.val then 1 else 0
  else if i.val < 5 then
    if i.val = 3 then
      if hj1 : j.val < 12 then
        if heDecoder ⟨j.val / 4, by omega⟩ ⟨j.val % 4, by omega⟩ ≠ 1 then 1 else 0
      else if j.val = 28 then -1
      else if j.val = 32 then 1 else 0
    else
      if hj2 : 12 ≤ j.val ∧ j.val < 24 then
        if heDecoder ⟨(j.val - 12) / 4, by omega⟩ ⟨(j.val - 12) % 4, by omega⟩ ≠ 2 then 1 else 0
      else if j.val = 28 then -1
      else if j.val = 33 then 1 else 0
  else if i.val < 8 then
    if j.val < 12 ∧ j.val / 4 = i.val - 5 then 1 else 0
  else if i.val < 11 then
    if (12 ≤ j.val ∧ j.val < 24) ∧ (j.val - 12) / 4 = i.val - 8 then 1 else 0
  else if i.val < 15 then
    if j.val < 12 ∧ j.val % 4 = i.val - 11 then 1
    else if (24 ≤ j.val ∧ j.val < 28) ∧ j.val - 24 = i.val - 11 then -1 else 0
  else
    if (12 ≤ j.val ∧ j.val < 24) ∧ (j.val - 12) % 4 = i.val - 15 then 1
    else if (24 ≤ j.val ∧ j.val < 28) ∧ j.val - 24 = i.val - 15 then -1 else 0

/-- Constraint matrix $A_{\mathrm{LP}} \in \mathbb{R}^{19 \times 34}$ for the standard-form LP
over $(P_1, P_2, P_Z, t, s) \in \mathbb{R}_{\ge 0}^{34}$: rows $0..2$ encode false-alarm
constraints with slacks $s_0..s_2$, rows $3..4$ encode miss-detection constraints with slacks
$s_3..s_4$, rows $5..10$ encode $\mathcal{X}$-marginals, and rows $11..18$ encode
$\mathcal{Z}$-marginals. -/
def heLPMatrix : Matrix (Fin 19) (Fin 34) ℝ :=
  Matrix.of fun i j ↦
    if hi0 : i.val < 3 then
      if hjZ : 24 ≤ j.val ∧ j.val < 28 then
        if heDecoder ⟨i.val, hi0⟩ ⟨j.val - 24, by omega⟩ ≠ 0 then 1 else 0
      else if j.val = 29 + i.val then 1 else 0
    else if i.val < 5 then
      if i.val = 3 then
        if hj1 : j.val < 12 then
          if heDecoder ⟨j.val / 4, by omega⟩ ⟨j.val % 4, by omega⟩ ≠ 1 then 1 else 0
        else if j.val = 28 then -1
        else if j.val = 32 then 1 else 0
      else
        if hj2 : 12 ≤ j.val ∧ j.val < 24 then
          if heDecoder ⟨(j.val - 12) / 4, by omega⟩ ⟨(j.val - 12) % 4, by omega⟩ ≠ 2 then 1 else 0
        else if j.val = 28 then -1
        else if j.val = 33 then 1 else 0
    else if i.val < 8 then
      if j.val < 12 ∧ j.val / 4 = i.val - 5 then 1 else 0
    else if i.val < 11 then
      if (12 ≤ j.val ∧ j.val < 24) ∧ (j.val - 12) / 4 = i.val - 8 then 1 else 0
    else if i.val < 15 then
      if j.val < 12 ∧ j.val % 4 = i.val - 11 then 1
      else if (24 ≤ j.val ∧ j.val < 28) ∧ j.val - 24 = i.val - 11 then -1 else 0
    else
      if (12 ≤ j.val ∧ j.val < 24) ∧ (j.val - 12) % 4 = i.val - 15 then 1
      else if (24 ≤ j.val ∧ j.val < 28) ∧ j.val - 24 = i.val - 15 then -1 else 0

/-- Unfolding formula for `heLPMatrix`. -/
lemma heLPMatrix_def :
    heLPMatrix = Matrix.of fun i j ↦
      if hi0 : i.val < 3 then
        if hjZ : 24 ≤ j.val ∧ j.val < 28 then
          if heDecoder ⟨i.val, hi0⟩ ⟨j.val - 24, by omega⟩ ≠ 0 then 1 else 0
        else if j.val = 29 + i.val then 1 else 0
      else if i.val < 5 then
        if i.val = 3 then
          if hj1 : j.val < 12 then
            if heDecoder ⟨j.val / 4, by omega⟩ ⟨j.val % 4, by omega⟩ ≠ 1 then 1 else 0
          else if j.val = 28 then -1
          else if j.val = 32 then 1 else 0
        else
          if hj2 : 12 ≤ j.val ∧ j.val < 24 then
            if heDecoder ⟨(j.val - 12) / 4, by omega⟩ ⟨(j.val - 12) % 4, by omega⟩ ≠ 2
            then 1 else 0
          else if j.val = 28 then -1
          else if j.val = 33 then 1 else 0
      else if i.val < 8 then
        if j.val < 12 ∧ j.val / 4 = i.val - 5 then 1 else 0
      else if i.val < 11 then
        if (12 ≤ j.val ∧ j.val < 24) ∧ (j.val - 12) / 4 = i.val - 8 then 1 else 0
      else if i.val < 15 then
        if j.val < 12 ∧ j.val % 4 = i.val - 11 then 1
        else if (24 ≤ j.val ∧ j.val < 28) ∧ j.val - 24 = i.val - 11 then -1 else 0
      else
        if (12 ≤ j.val ∧ j.val < 24) ∧ (j.val - 12) % 4 = i.val - 15 then 1
        else if (24 ≤ j.val ∧ j.val < 28) ∧ j.val - 24 = i.val - 15 then -1 else 0 := rfl

private lemma heLPMatrix_eq_int (i : Fin 19) (j : Fin 34) :
    heLPMatrix i j = (heLPInt i j : ℝ) := by
  dsimp [heLPMatrix, heLPInt]
  split_ifs <;> simp_all

/-- Right-hand side vector $b_{\mathrm{LP}}(\alpha) \in \mathbb{R}^{19}$ of the standard-form LP. -/
noncomputable def heLPRHS (α : ℝ) : Fin 19 → ℝ := fun i ↦
  if i.val < 3 then α
  else if i.val < 5 then 0
  else if hi2 : i.val < 8 then heTargetPX ⟨i.val - 5, by omega⟩
  else if hi3 : i.val < 11 then heTargetPX ⟨i.val - 8, by omega⟩
  else 0

/-- Unfolding formula for `heLPRHS`. -/
lemma heLPRHS_def (α : ℝ) :
    heLPRHS α = fun i ↦
      if i.val < 3 then α
      else if i.val < 5 then 0
      else if hi2 : i.val < 8 then heTargetPX ⟨i.val - 5, by omega⟩
      else if hi3 : i.val < 11 then heTargetPX ⟨i.val - 8, by omega⟩
      else 0 := rfl

private lemma heLPRHS_rowFA (α : ℝ) (x : Fin 3) : heLPRHS α (rowFA x) = α := by
  fin_cases x <;> dsimp [heLPRHS, rowFA]

private lemma heLPRHS_rowMD (α : ℝ) (m : Fin 2) : heLPRHS α (rowMD m) = 0 := by
  fin_cases m <;> dsimp [heLPRHS, rowMD]

private lemma heLPRHS_rowX1 (α : ℝ) (x : Fin 3) : heLPRHS α (rowX1 x) = heTargetPX x := by
  fin_cases x <;> dsimp [heLPRHS, rowX1]

private lemma heLPRHS_rowX2 (α : ℝ) (x : Fin 3) : heLPRHS α (rowX2 x) = heTargetPX x := by
  fin_cases x <;> dsimp [heLPRHS, rowX2]

private lemma heLPRHS_rowZ1 (α : ℝ) (ζ : Fin 4) : heLPRHS α (rowZ1 ζ) = 0 := by
  fin_cases ζ <;> dsimp [heLPRHS, rowZ1]

private lemma heLPRHS_rowZ2 (α : ℝ) (ζ : Fin 4) : heLPRHS α (rowZ2 ζ) = 0 := by
  fin_cases ζ <;> dsimp [heLPRHS, rowZ2]

/-- Objective cost vector $c_{\mathrm{LP}} \in \mathbb{R}^{34}$ selecting the epigraph variable
$t$ at coordinate $28$. -/
def heLPCost : Fin 34 → ℝ := fun j ↦ if j.val = 28 then 1 else 0

/-- Unfolding formula for `heLPCost`. -/
lemma heLPCost_def : heLPCost = fun j ↦ if j.val = 28 then 1 else 0 := rfl

/-- Pointwise evaluation of `heLPCost`. -/
@[simp, grind =]
lemma heLPCost_apply (j : Fin 34) : heLPCost j = if j.val = 28 then 1 else 0 := rfl

/-- Standard-form primal vector in $\mathbb{R}^{34}$ assembled from $(P_Z, P_m)$ and false-alarm
budget $\alpha$. -/
noncomputable def hePrimalVec (α : ℝ) (P_Z : Fin 4 → ℝ)
    (P_m : Fin 2 → Fin 3 × Fin 4 → ℝ) : Fin 34 → ℝ := fun j ↦
  if hj1 : j.val < 12 then P_m 0 (⟨j.val / 4, by omega⟩, ⟨j.val % 4, by omega⟩)
  else if hj2 : j.val < 24 then
    P_m 1 (⟨(j.val - 12) / 4, by omega⟩, ⟨(j.val - 12) % 4, by omega⟩)
  else if hjZ : j.val < 28 then P_Z ⟨j.val - 24, by omega⟩
  else if hjT : j.val = 28 then worstCaseMissDetection P_m heDecoder
  else if hjFA : j.val < 32 then
    α - ∑ ζ : Fin 4, if heDecoder ⟨j.val - 29, by omega⟩ ζ ≠ 0 then P_Z ζ else 0
  else
    worstCaseMissDetection P_m heDecoder -
      missDetectionError (P_m ⟨j.val - 32, by omega⟩) heDecoder ⟨j.val - 31, by omega⟩

private lemma hePrimalVec_colP1 (α : ℝ) (P_Z : Fin 4 → ℝ) (P_m : Fin 2 → Fin 3 × Fin 4 → ℝ)
    (x : Fin 3) (ζ : Fin 4) :
    hePrimalVec α P_Z P_m (colP1 x ζ) = P_m 0 (x, ζ) := by
  have hx := x.isLt; have hζ := ζ.isLt
  have h12 : (colP1 x ζ).val < 12 := by dsimp [colP1]; omega
  dsimp [hePrimalVec]
  simp only [h12, ↓reduceDIte]
  congr 1; ext <;> dsimp [colP1] <;> omega

private lemma hePrimalVec_colP2 (α : ℝ) (P_Z : Fin 4 → ℝ) (P_m : Fin 2 → Fin 3 × Fin 4 → ℝ)
    (x : Fin 3) (ζ : Fin 4) :
    hePrimalVec α P_Z P_m (colP2 x ζ) = P_m 1 (x, ζ) := by
  have hx := x.isLt; have hζ := ζ.isLt
  have h12 : ¬ (colP2 x ζ).val < 12 := by dsimp [colP2]; omega
  have h24 : (colP2 x ζ).val < 24 := by dsimp [colP2]; omega
  dsimp [hePrimalVec]
  simp only [h12, h24, ↓reduceDIte]
  congr 1; ext <;> dsimp [colP2] <;> omega

private lemma hePrimalVec_colPZ (α : ℝ) (P_Z : Fin 4 → ℝ) (P_m : Fin 2 → Fin 3 × Fin 4 → ℝ)
    (ζ : Fin 4) :
    hePrimalVec α P_Z P_m (colPZ ζ) = P_Z ζ := by
  have hζ := ζ.isLt
  have h12 : ¬ (colPZ ζ).val < 12 := by dsimp [colPZ]; omega
  have h24 : ¬ (colPZ ζ).val < 24 := by dsimp [colPZ]; omega
  have h28 : (colPZ ζ).val < 28 := by dsimp [colPZ]; omega
  dsimp [hePrimalVec]
  simp only [h12, h24, h28, ↓reduceDIte]
  congr 1; ext; dsimp [colPZ]; omega

private lemma hePrimalVec_colT (α : ℝ) (P_Z : Fin 4 → ℝ) (P_m : Fin 2 → Fin 3 × Fin 4 → ℝ) :
    hePrimalVec α P_Z P_m colT = worstCaseMissDetection P_m heDecoder := rfl

private lemma hePrimalVec_colSlack_lt (α : ℝ) (P_Z : Fin 4 → ℝ) (P_m : Fin 2 → Fin 3 × Fin 4 → ℝ)
    (x : Fin 3) :
    hePrimalVec α P_Z P_m (colSlack ⟨x.val, by omega⟩) =
      α - ∑ ζ : Fin 4, if heDecoder x ζ ≠ 0 then P_Z ζ else 0 := by
  have hx := x.isLt
  have h12 : ¬ (colSlack ⟨x.val, by omega⟩).val < 12 := by dsimp [colSlack]; omega
  have h24 : ¬ (colSlack ⟨x.val, by omega⟩).val < 24 := by dsimp [colSlack]; omega
  have h28 : ¬ (colSlack ⟨x.val, by omega⟩).val < 28 := by dsimp [colSlack]; omega
  have hT : (colSlack ⟨x.val, by omega⟩).val ≠ 28 := by dsimp [colSlack]; omega
  have h32 : (colSlack ⟨x.val, by omega⟩).val < 32 := by dsimp [colSlack]; omega
  dsimp [hePrimalVec]
  simp only [h12, h24, h28, hT, h32, ↓reduceDIte, ↓reduceIte]
  have hx' : (⟨(colSlack ⟨x.val, by omega⟩).val - 29, by omega⟩ : Fin 3) = x := by
    ext; dsimp [colSlack]; omega
  rw [hx']

private lemma hePrimalVec_colSlack_ge (α : ℝ) (P_Z : Fin 4 → ℝ) (P_m : Fin 2 → Fin 3 × Fin 4 → ℝ)
    (m : Fin 2) :
    hePrimalVec α P_Z P_m (colSlack ⟨3 + m.val, by omega⟩) =
      worstCaseMissDetection P_m heDecoder - missDetectionError (P_m m) heDecoder m.succ := by
  have hm := m.isLt
  have h12 : ¬ (colSlack ⟨3 + m.val, by omega⟩).val < 12 := by dsimp [colSlack]; omega
  have h24 : ¬ (colSlack ⟨3 + m.val, by omega⟩).val < 24 := by dsimp [colSlack]; omega
  have h28 : ¬ (colSlack ⟨3 + m.val, by omega⟩).val < 28 := by dsimp [colSlack]; omega
  have hT : (colSlack ⟨3 + m.val, by omega⟩).val ≠ 28 := by dsimp [colSlack]; omega
  have h32 : ¬ (colSlack ⟨3 + m.val, by omega⟩).val < 32 := by dsimp [colSlack]; omega
  dsimp [hePrimalVec]
  simp only [h12, h24, h28, hT, h32, ↓reduceDIte, ↓reduceIte]
  have hm0 : (⟨(colSlack ⟨3 + m.val, by omega⟩).val - 32, by omega⟩ : Fin 2) = m := by
    ext; dsimp [colSlack]; omega
  have hm1 : (⟨(colSlack ⟨3 + m.val, by omega⟩).val - 31, by omega⟩ : Fin 3) = m.succ := by
    ext; dsimp [colSlack, Fin.succ]; omega
  rw [hm0, hm1]

private lemma sum_fin34 (f : Fin 34 → ℝ) :
    ∑ j : Fin 34, f j =
      (∑ x : Fin 3, ∑ ζ : Fin 4, f (colP1 x ζ)) +
      (∑ x : Fin 3, ∑ ζ : Fin 4, f (colP2 x ζ)) +
      (∑ ζ : Fin 4, f (colPZ ζ)) +
      f colT +
      ∑ k : Fin 5, f (colSlack k) := by
  have h34 : (0 : Fin 34) = ⟨0, by decide⟩ := rfl
  have h3 : (0 : Fin 3) = ⟨0, by decide⟩ := rfl
  have h4 : (0 : Fin 4) = ⟨0, by decide⟩ := rfl
  have h5 : (0 : Fin 5) = ⟨0, by decide⟩ := rfl
  conv_lhs =>
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, h34, Fin.succ_mk]
    norm_num
  conv_rhs =>
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, h3, h4, h5, Fin.succ_mk,
      colP1, colP2, colPZ, colT, colSlack, Fin.val_mk]
    norm_num
  ring

private lemma heLPInt_rowFA :
    (∀ x₀ x ζ, heLPInt (rowFA x₀) (colP1 x ζ) = 0) ∧
    (∀ x₀ x ζ, heLPInt (rowFA x₀) (colP2 x ζ) = 0) ∧
    (∀ x₀ ζ, heLPInt (rowFA x₀) (colPZ ζ) = if heDecoder x₀ ζ ≠ 0 then 1 else 0) ∧
    (∀ x₀, heLPInt (rowFA x₀) colT = 0) ∧
    (∀ x₀ (k : Fin 5), heLPInt (rowFA x₀) (colSlack k) = if k.val = x₀.val then 1 else 0) := by
  decide

private lemma heLPInt_rowMD :
    (∀ x ζ, heLPInt (rowMD 0) (colP1 x ζ) = if heDecoder x ζ ≠ 1 then 1 else 0) ∧
    (∀ x ζ, heLPInt (rowMD 0) (colP2 x ζ) = 0) ∧
    (∀ ζ, heLPInt (rowMD 0) (colPZ ζ) = 0) ∧
    heLPInt (rowMD 0) colT = -1 ∧
    (∀ k : Fin 5, heLPInt (rowMD 0) (colSlack k) = if k.val = 3 then 1 else 0) ∧
    (∀ x ζ, heLPInt (rowMD 1) (colP1 x ζ) = 0) ∧
    (∀ x ζ, heLPInt (rowMD 1) (colP2 x ζ) = if heDecoder x ζ ≠ 2 then 1 else 0) ∧
    (∀ ζ, heLPInt (rowMD 1) (colPZ ζ) = 0) ∧
    heLPInt (rowMD 1) colT = -1 ∧
    (∀ k : Fin 5, heLPInt (rowMD 1) (colSlack k) = if k.val = 4 then 1 else 0) := by
  decide

private lemma heLPInt_rowX :
    (∀ x₀ x ζ, heLPInt (rowX1 x₀) (colP1 x ζ) = if x = x₀ then 1 else 0) ∧
    (∀ x₀ x ζ, heLPInt (rowX1 x₀) (colP2 x ζ) = 0) ∧
    (∀ x₀ ζ, heLPInt (rowX1 x₀) (colPZ ζ) = 0) ∧
    (∀ x₀, heLPInt (rowX1 x₀) colT = 0) ∧
    (∀ x₀ (k : Fin 5), heLPInt (rowX1 x₀) (colSlack k) = 0) ∧
    (∀ x₀ x ζ, heLPInt (rowX2 x₀) (colP1 x ζ) = 0) ∧
    (∀ x₀ x ζ, heLPInt (rowX2 x₀) (colP2 x ζ) = if x = x₀ then 1 else 0) ∧
    (∀ x₀ ζ, heLPInt (rowX2 x₀) (colPZ ζ) = 0) ∧
    (∀ x₀, heLPInt (rowX2 x₀) colT = 0) ∧
    (∀ x₀ (k : Fin 5), heLPInt (rowX2 x₀) (colSlack k) = 0) := by
  decide

private lemma heLPInt_rowZ :
    (∀ ζ₀ x ζ, heLPInt (rowZ1 ζ₀) (colP1 x ζ) = if ζ = ζ₀ then 1 else 0) ∧
    (∀ ζ₀ x ζ, heLPInt (rowZ1 ζ₀) (colP2 x ζ) = 0) ∧
    (∀ ζ₀ ζ, heLPInt (rowZ1 ζ₀) (colPZ ζ) = if ζ = ζ₀ then -1 else 0) ∧
    (∀ ζ₀, heLPInt (rowZ1 ζ₀) colT = 0) ∧
    (∀ ζ₀ (k : Fin 5), heLPInt (rowZ1 ζ₀) (colSlack k) = 0) ∧
    (∀ ζ₀ x ζ, heLPInt (rowZ2 ζ₀) (colP1 x ζ) = 0) ∧
    (∀ ζ₀ x ζ, heLPInt (rowZ2 ζ₀) (colP2 x ζ) = if ζ = ζ₀ then 1 else 0) ∧
    (∀ ζ₀ ζ, heLPInt (rowZ2 ζ₀) (colPZ ζ) = if ζ = ζ₀ then -1 else 0) ∧
    (∀ ζ₀, heLPInt (rowZ2 ζ₀) colT = 0) ∧
    (∀ ζ₀ (k : Fin 5), heLPInt (rowZ2 ζ₀) (colSlack k) = 0) := by
  decide

private lemma heLPMatrix_rowFA (x₀ : Fin 3) :
    (∀ x ζ, heLPMatrix (rowFA x₀) (colP1 x ζ) = 0) ∧
    (∀ x ζ, heLPMatrix (rowFA x₀) (colP2 x ζ) = 0) ∧
    (∀ ζ, heLPMatrix (rowFA x₀) (colPZ ζ) = if heDecoder x₀ ζ ≠ 0 then 1 else 0) ∧
    heLPMatrix (rowFA x₀) colT = 0 ∧
    (∀ k : Fin 5, heLPMatrix (rowFA x₀) (colSlack k) = if k.val = x₀.val then 1 else 0) := by
  obtain ⟨h1, h2, hz, ht, hs⟩ := heLPInt_rowFA
  refine ⟨fun x ζ ↦ by simp [heLPMatrix_eq_int, h1 x₀ x ζ],
    fun x ζ ↦ by simp [heLPMatrix_eq_int, h2 x₀ x ζ],
    fun ζ ↦ by rw [heLPMatrix_eq_int, hz x₀ ζ]; split_ifs <;> norm_num,
    by simp [heLPMatrix_eq_int, ht x₀],
    fun k ↦ by rw [heLPMatrix_eq_int, hs x₀ k]; split_ifs <;> norm_num⟩

private lemma heLPMatrix_rowMD_zero :
    (∀ x ζ, heLPMatrix (rowMD 0) (colP1 x ζ) = if heDecoder x ζ ≠ 1 then 1 else 0) ∧
    (∀ x ζ, heLPMatrix (rowMD 0) (colP2 x ζ) = 0) ∧
    (∀ ζ, heLPMatrix (rowMD 0) (colPZ ζ) = 0) ∧
    heLPMatrix (rowMD 0) colT = -1 ∧
    (∀ k : Fin 5, heLPMatrix (rowMD 0) (colSlack k) = if k.val = 3 then 1 else 0) := by
  obtain ⟨h1, h2, hz, ht, hs, _⟩ := heLPInt_rowMD
  refine ⟨fun x ζ ↦ by rw [heLPMatrix_eq_int, h1 x ζ]; split_ifs <;> norm_num,
    fun x ζ ↦ by simp [heLPMatrix_eq_int, h2 x ζ],
    fun ζ ↦ by simp [heLPMatrix_eq_int, hz ζ],
    by simp [heLPMatrix_eq_int, ht],
    fun k ↦ by rw [heLPMatrix_eq_int, hs k]; split_ifs <;> norm_num⟩

private lemma heLPMatrix_rowMD_one :
    (∀ x ζ, heLPMatrix (rowMD 1) (colP1 x ζ) = 0) ∧
    (∀ x ζ, heLPMatrix (rowMD 1) (colP2 x ζ) = if heDecoder x ζ ≠ 2 then 1 else 0) ∧
    (∀ ζ, heLPMatrix (rowMD 1) (colPZ ζ) = 0) ∧
    heLPMatrix (rowMD 1) colT = -1 ∧
    (∀ k : Fin 5, heLPMatrix (rowMD 1) (colSlack k) = if k.val = 4 then 1 else 0) := by
  obtain ⟨_, _, _, _, _, h1, h2, hz, ht, hs⟩ := heLPInt_rowMD
  refine ⟨fun x ζ ↦ by simp [heLPMatrix_eq_int, h1 x ζ],
    fun x ζ ↦ by rw [heLPMatrix_eq_int, h2 x ζ]; split_ifs <;> norm_num,
    fun ζ ↦ by simp [heLPMatrix_eq_int, hz ζ],
    by simp [heLPMatrix_eq_int, ht],
    fun k ↦ by rw [heLPMatrix_eq_int, hs k]; split_ifs <;> norm_num⟩

private lemma heLPMatrix_rowX1 (x₀ : Fin 3) :
    (∀ x ζ, heLPMatrix (rowX1 x₀) (colP1 x ζ) = if x = x₀ then 1 else 0) ∧
    (∀ x ζ, heLPMatrix (rowX1 x₀) (colP2 x ζ) = 0) ∧
    (∀ ζ, heLPMatrix (rowX1 x₀) (colPZ ζ) = 0) ∧
    heLPMatrix (rowX1 x₀) colT = 0 ∧
    (∀ k : Fin 5, heLPMatrix (rowX1 x₀) (colSlack k) = 0) := by
  obtain ⟨h1, h2, hz, ht, hs, _⟩ := heLPInt_rowX
  refine ⟨fun x ζ ↦ by rw [heLPMatrix_eq_int, h1 x₀ x ζ]; split_ifs <;> norm_num,
    fun x ζ ↦ by simp [heLPMatrix_eq_int, h2 x₀ x ζ],
    fun ζ ↦ by simp [heLPMatrix_eq_int, hz x₀ ζ],
    by simp [heLPMatrix_eq_int, ht x₀],
    fun k ↦ by simp [heLPMatrix_eq_int, hs x₀ k]⟩

private lemma heLPMatrix_rowX2 (x₀ : Fin 3) :
    (∀ x ζ, heLPMatrix (rowX2 x₀) (colP1 x ζ) = 0) ∧
    (∀ x ζ, heLPMatrix (rowX2 x₀) (colP2 x ζ) = if x = x₀ then 1 else 0) ∧
    (∀ ζ, heLPMatrix (rowX2 x₀) (colPZ ζ) = 0) ∧
    heLPMatrix (rowX2 x₀) colT = 0 ∧
    (∀ k : Fin 5, heLPMatrix (rowX2 x₀) (colSlack k) = 0) := by
  obtain ⟨_, _, _, _, _, h1, h2, hz, ht, hs⟩ := heLPInt_rowX
  refine ⟨fun x ζ ↦ by simp [heLPMatrix_eq_int, h1 x₀ x ζ],
    fun x ζ ↦ by rw [heLPMatrix_eq_int, h2 x₀ x ζ]; split_ifs <;> norm_num,
    fun ζ ↦ by simp [heLPMatrix_eq_int, hz x₀ ζ],
    by simp [heLPMatrix_eq_int, ht x₀],
    fun k ↦ by simp [heLPMatrix_eq_int, hs x₀ k]⟩

private lemma heLPMatrix_rowZ1 (ζ₀ : Fin 4) :
    (∀ x ζ, heLPMatrix (rowZ1 ζ₀) (colP1 x ζ) = if ζ = ζ₀ then 1 else 0) ∧
    (∀ x ζ, heLPMatrix (rowZ1 ζ₀) (colP2 x ζ) = 0) ∧
    (∀ ζ, heLPMatrix (rowZ1 ζ₀) (colPZ ζ) = if ζ = ζ₀ then -1 else 0) ∧
    heLPMatrix (rowZ1 ζ₀) colT = 0 ∧
    (∀ k : Fin 5, heLPMatrix (rowZ1 ζ₀) (colSlack k) = 0) := by
  obtain ⟨h1, h2, hz, ht, hs, _⟩ := heLPInt_rowZ
  refine ⟨fun x ζ ↦ by rw [heLPMatrix_eq_int, h1 ζ₀ x ζ]; split_ifs <;> norm_num,
    fun x ζ ↦ by simp [heLPMatrix_eq_int, h2 ζ₀ x ζ],
    fun ζ ↦ by rw [heLPMatrix_eq_int, hz ζ₀ ζ]; split_ifs <;> norm_num,
    by simp [heLPMatrix_eq_int, ht ζ₀],
    fun k ↦ by simp [heLPMatrix_eq_int, hs ζ₀ k]⟩

private lemma heLPMatrix_rowZ2 (ζ₀ : Fin 4) :
    (∀ x ζ, heLPMatrix (rowZ2 ζ₀) (colP1 x ζ) = 0) ∧
    (∀ x ζ, heLPMatrix (rowZ2 ζ₀) (colP2 x ζ) = if ζ = ζ₀ then 1 else 0) ∧
    (∀ ζ, heLPMatrix (rowZ2 ζ₀) (colPZ ζ) = if ζ = ζ₀ then -1 else 0) ∧
    heLPMatrix (rowZ2 ζ₀) colT = 0 ∧
    (∀ k : Fin 5, heLPMatrix (rowZ2 ζ₀) (colSlack k) = 0) := by
  obtain ⟨_, _, _, _, _, h1, h2, hz, ht, hs⟩ := heLPInt_rowZ
  refine ⟨fun x ζ ↦ by simp [heLPMatrix_eq_int, h1 ζ₀ x ζ],
    fun x ζ ↦ by rw [heLPMatrix_eq_int, h2 ζ₀ x ζ]; split_ifs <;> norm_num,
    fun ζ ↦ by rw [heLPMatrix_eq_int, hz ζ₀ ζ]; split_ifs <;> norm_num,
    by simp [heLPMatrix_eq_int, ht ζ₀],
    fun k ↦ by simp [heLPMatrix_eq_int, hs ζ₀ k]⟩

/-- Any valid scheme `(P_Z, P_m)` for `heTargetPX` using `heDecoder` with worst-case false-alarm
probability at most $\alpha$ maps to a standard-form primal feasible vector with objective
`worstCaseMissDetection P_m heDecoder`. -/
theorem isPrimalFeasible_heLP (α : ℝ) {P_Z : Fin 4 → ℝ} {P_m : Fin 2 → Fin 3 × Fin 4 → ℝ}
    (hScheme : IsValidScheme heTargetPX P_Z P_m)
    (hFA : worstCaseFalseAlarm P_Z heDecoder ≤ α) :
    ∃ x : Fin 34 → ℝ,
      LinearProgramming.IsPrimalFeasible heLPMatrix (heLPRHS α) x ∧
      heLPCost ⬝ᵥ x = worstCaseMissDetection P_m heDecoder := by
  let x := hePrimalVec α P_Z P_m
  refine ⟨x, LinearProgramming.isPrimalFeasible_iff.mpr ⟨?_, ?_⟩, ?_⟩
  · ext i
    change (∑ j : Fin 34, heLPMatrix i j * x j) = heLPRHS α i
    rw [sum_fin34]
    by_cases hi0 : i.val < 3
    · let x₀ : Fin 3 := ⟨i.val, hi0⟩
      have hi_eq : i = rowFA x₀ := Fin.ext rfl
      rw [hi_eq]
      obtain ⟨h1, h2, hz, ht, hs⟩ := heLPMatrix_rowFA x₀
      simp only [x, h1, h2, hz, ht, hs, zero_mul, Finset.sum_const_zero, add_zero, zero_add]
      have hZsum :
          (∑ ζ : Fin 4, (if heDecoder x₀ ζ ≠ 0 then 1 else 0) * hePrimalVec α P_Z P_m (colPZ ζ)) =
            ∑ ζ : Fin 4, if heDecoder x₀ ζ ≠ 0 then P_Z ζ else 0 := by
        refine Finset.sum_congr rfl fun ζ _ ↦ ?_
        rw [hePrimalVec_colPZ]; split_ifs <;> ring
      have hSsum :
          (∑ k : Fin 5, (if k.val = x₀.val then 1 else 0) * hePrimalVec α P_Z P_m (colSlack k)) =
            α - ∑ ζ : Fin 4, if heDecoder x₀ ζ ≠ 0 then P_Z ζ else 0 := by
        rw [Finset.sum_eq_single (⟨x₀.val, by omega⟩ : Fin 5)]
        · simp [hePrimalVec_colSlack_lt]
        · intro k _ hk
          have hkv : k.val ≠ x₀.val := fun hv ↦ hk (Fin.ext hv)
          simp [hkv]
        · intro hk; exact False.elim (hk (Finset.mem_univ _))
      rw [hZsum, hSsum, heLPRHS_rowFA]; ring
    · by_cases hi1 : i.val < 5
      · have h34 : i.val = 3 ∨ i.val = 4 := by omega
        rcases h34 with h3 | h4
        · have hi_eq : i = rowMD 0 := Fin.ext h3
          rw [hi_eq]
          obtain ⟨h1, h2, hz, ht, hs⟩ := heLPMatrix_rowMD_zero
          simp only [x, h1, h2, hz, ht, hs, zero_mul, Finset.sum_const_zero, add_zero]
          have hP1 :
              (∑ a : Fin 3, ∑ ζ : Fin 4,
                (if heDecoder a ζ ≠ 1 then 1 else 0) * hePrimalVec α P_Z P_m (colP1 a ζ)) =
                missDetectionError (P_m 0) heDecoder 1 := by
            rw [missDetectionError_def]
            refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun ζ _ ↦ ?_
            rw [hePrimalVec_colP1]; split_ifs <;> ring
          have hSsum :
              (∑ k : Fin 5, (if k.val = 3 then 1 else 0) * hePrimalVec α P_Z P_m (colSlack k)) =
                worstCaseMissDetection P_m heDecoder - missDetectionError (P_m 0) heDecoder 1 := by
            rw [Finset.sum_eq_single (3 : Fin 5)]
            · simpa using hePrimalVec_colSlack_ge α P_Z P_m 0
            · intro k _ hk
              have hkv : k.val ≠ 3 := fun hv ↦ hk (Fin.ext hv)
              simp [hkv]
            · intro hk; exact False.elim (hk (Finset.mem_univ _))
          rw [hP1, hePrimalVec_colT, hSsum, heLPRHS_rowMD]; ring
        · have hi_eq : i = rowMD 1 := Fin.ext h4
          rw [hi_eq]
          obtain ⟨h1, h2, hz, ht, hs⟩ := heLPMatrix_rowMD_one
          simp only [x, h1, h2, hz, ht, hs, zero_mul, Finset.sum_const_zero, add_zero, zero_add]
          have hP2 :
              (∑ a : Fin 3, ∑ ζ : Fin 4,
                (if heDecoder a ζ ≠ 2 then 1 else 0) * hePrimalVec α P_Z P_m (colP2 a ζ)) =
                missDetectionError (P_m 1) heDecoder 2 := by
            rw [missDetectionError_def]
            refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun ζ _ ↦ ?_
            rw [hePrimalVec_colP2]; split_ifs <;> ring
          have hSsum :
              (∑ k : Fin 5, (if k.val = 4 then 1 else 0) * hePrimalVec α P_Z P_m (colSlack k)) =
                worstCaseMissDetection P_m heDecoder - missDetectionError (P_m 1) heDecoder 2 := by
            rw [Finset.sum_eq_single (4 : Fin 5)]
            · simpa using hePrimalVec_colSlack_ge α P_Z P_m 1
            · intro k _ hk
              have hkv : k.val ≠ 4 := fun hv ↦ hk (Fin.ext hv)
              simp [hkv]
            · intro hk; exact False.elim (hk (Finset.mem_univ _))
          rw [hP2, hePrimalVec_colT, hSsum, heLPRHS_rowMD]; ring
      · by_cases hi2 : i.val < 8
        · let x₀ : Fin 3 := ⟨i.val - 5, by omega⟩
          have hi_eq : i = rowX1 x₀ := Fin.ext (by dsimp [rowX1, x₀]; omega)
          rw [hi_eq]
          obtain ⟨h1, h2, hz, ht, hs⟩ := heLPMatrix_rowX1 x₀
          simp only [x, h1, h2, hz, ht, hs, zero_mul, Finset.sum_const_zero, add_zero]
          have hP1 :
              (∑ a : Fin 3, ∑ ζ : Fin 4,
                (if a = x₀ then 1 else 0) * hePrimalVec α P_Z P_m (colP1 a ζ)) =
                xMarginal (P_m 0) x₀ := by
            rw [Finset.sum_eq_single x₀]
            · simp [hePrimalVec_colP1, xMarginal_apply]
            · intro a _ ha; simp [ha]
            · intro ha; exact False.elim (ha (Finset.mem_univ _))
          rw [hP1, heLPRHS_rowX1, hScheme.xMarginal_eq 0]
        · by_cases hi3 : i.val < 11
          · let x₀ : Fin 3 := ⟨i.val - 8, by omega⟩
            have hi_eq : i = rowX2 x₀ := Fin.ext (by dsimp [rowX2, x₀]; omega)
            rw [hi_eq]
            obtain ⟨h1, h2, hz, ht, hs⟩ := heLPMatrix_rowX2 x₀
            simp only [x, h1, h2, hz, ht, hs, zero_mul, Finset.sum_const_zero, add_zero, zero_add]
            have hP2 :
                (∑ a : Fin 3, ∑ ζ : Fin 4,
                  (if a = x₀ then 1 else 0) * hePrimalVec α P_Z P_m (colP2 a ζ)) =
                  xMarginal (P_m 1) x₀ := by
              rw [Finset.sum_eq_single x₀]
              · simp [hePrimalVec_colP2, xMarginal_apply]
              · intro a _ ha; simp [ha]
              · intro ha; exact False.elim (ha (Finset.mem_univ _))
            rw [hP2, heLPRHS_rowX2, hScheme.xMarginal_eq 1]
          · by_cases hi4 : i.val < 15
            · let ζ₀ : Fin 4 := ⟨i.val - 11, by omega⟩
              have hi_eq : i = rowZ1 ζ₀ := Fin.ext (by dsimp [rowZ1, ζ₀]; omega)
              rw [hi_eq]
              obtain ⟨h1, h2, hz, ht, hs⟩ := heLPMatrix_rowZ1 ζ₀
              simp only [x, h1, h2, hz, ht, hs, zero_mul, Finset.sum_const_zero, add_zero]
              have hP1 :
                  (∑ a : Fin 3, ∑ ζ : Fin 4,
                    (if ζ = ζ₀ then 1 else 0) * hePrimalVec α P_Z P_m (colP1 a ζ)) =
                    zMarginal (P_m 0) ζ₀ := by
                rw [zMarginal_apply]
                refine Finset.sum_congr rfl fun a _ ↦ ?_
                rw [Finset.sum_eq_single ζ₀]
                · simp [hePrimalVec_colP1]
                · intro ζ _ hζ; simp [hζ]
                · intro hζ; exact False.elim (hζ (Finset.mem_univ _))
              have hPZ :
                  (∑ ζ : Fin 4,
                    (if ζ = ζ₀ then -1 else 0) * hePrimalVec α P_Z P_m (colPZ ζ)) =
                    -P_Z ζ₀ := by
                rw [Finset.sum_eq_single ζ₀]
                · simp [hePrimalVec_colPZ]
                · intro ζ _ hζ; simp [hζ]
                · intro hζ; exact False.elim (hζ (Finset.mem_univ _))
              rw [hP1, hPZ, heLPRHS_rowZ1, congr_fun (hScheme.zMarginal_eq 0) ζ₀, add_neg_cancel]
            · let ζ₀ : Fin 4 := ⟨i.val - 15, by omega⟩
              have hi_eq : i = rowZ2 ζ₀ := Fin.ext (by dsimp [rowZ2, ζ₀]; omega)
              rw [hi_eq]
              obtain ⟨h1, h2, hz, ht, hs⟩ := heLPMatrix_rowZ2 ζ₀
              simp only [x, h1, h2, hz, ht, hs, zero_mul, Finset.sum_const_zero, add_zero, zero_add]
              have hP2 :
                  (∑ a : Fin 3, ∑ ζ : Fin 4,
                    (if ζ = ζ₀ then 1 else 0) * hePrimalVec α P_Z P_m (colP2 a ζ)) =
                    zMarginal (P_m 1) ζ₀ := by
                rw [zMarginal_apply]
                refine Finset.sum_congr rfl fun a _ ↦ ?_
                rw [Finset.sum_eq_single ζ₀]
                · simp [hePrimalVec_colP2]
                · intro ζ _ hζ; simp [hζ]
                · intro hζ; exact False.elim (hζ (Finset.mem_univ _))
              have hPZ :
                  (∑ ζ : Fin 4,
                    (if ζ = ζ₀ then -1 else 0) * hePrimalVec α P_Z P_m (colPZ ζ)) =
                    -P_Z ζ₀ := by
                rw [Finset.sum_eq_single ζ₀]
                · simp [hePrimalVec_colPZ]
                · intro ζ _ hζ; simp [hζ]
                · intro hζ; exact False.elim (hζ (Finset.mem_univ _))
              rw [hP2, hPZ, heLPRHS_rowZ2, congr_fun (hScheme.zMarginal_eq 1) ζ₀, add_neg_cancel]
  · intro j
    dsimp [x, hePrimalVec]
    split_ifs with hj1 hj2 hjZ hjT hjFA
    · exact (hScheme.isProbDist_P_m 0).nonneg _
    · exact (hScheme.isProbDist_P_m 1).nonneg _
    · exact hScheme.isProbDist_P_Z.nonneg _
    · exact worstCaseMissDetection_nonneg (fun m q ↦ (hScheme.isProbDist_P_m m).nonneg q) heDecoder
    · have hAlpha := (worstCaseFalseAlarm_le_iff_alphaBoundedTotalSum P_Z heDecoder α).mp hFA
      have hx0 := hAlpha ⟨j.val - 29, by omega⟩
      have hsplit :
          (∑ ζ : Fin 4, if heDecoder ⟨j.val - 29, by omega⟩ ζ ≠ 0 then P_Z ζ else 0) =
            ∑ m : Fin 2, ∑ ζ : Fin 4,
              if heDecoder ⟨j.val - 29, by omega⟩ ζ = m.succ then P_Z ζ else 0 := by
        generalize (⟨j.val - 29, by omega⟩ : Fin 3) = x₀
        fin_cases x₀ <;>
          simp [Fin.sum_univ_two, Fin.sum_univ_four, heDecoder_apply, heKeyVec] <;> ring
      dsimp only [heDecoder_apply] at hx0 hsplit
      linarith
    · have hm : (⟨j.val - 32, by omega⟩ : Fin 2).succ = ⟨j.val - 31, by omega⟩ := by
        ext; simp [Fin.succ]; omega
      rw [← hm]
      exact sub_nonneg.mpr
        (missDetectionError_le_worstCaseMissDetection P_m heDecoder ⟨j.val - 32, by omega⟩)
  · change (∑ j : Fin 34, heLPCost j * x j) = worstCaseMissDetection P_m heDecoder
    rw [Finset.sum_eq_single colT]
    · have hcost : heLPCost colT = 1 := by simp [heLPCost, colT]
      rw [hcost, one_mul]
      exact hePrimalVec_colT α P_Z P_m
    · intro j _ hj
      have hjv : j.val ≠ 28 := fun hv ↦ hj (Fin.ext hv)
      simp [heLPCost, hjv]
    · intro hj; exact False.elim (hj (Finset.mem_univ _))

/-- Dual certificate vector $w = (-y, -z) \in \mathbb{R}^{19}$ corresponding to
$y = (0, 0, 0, \tfrac{1}{2}, \tfrac{1}{2})$ and the $14$-entry vector
$z = (0, 0, -\tfrac{1}{2}, \tfrac{1}{2}, 0, 0, 0, 0, \tfrac{1}{2}, 0, 0, 0, -\tfrac{1}{2}, 0)$. -/
noncomputable def heDualVec : Fin 19 → ℝ := fun i ↦
  if i.val = 3 ∨ i.val = 4 ∨ i.val = 8 ∨ i.val = 13 then -(1 / 2)
  else if i.val = 7 ∨ i.val = 17 then 1 / 2
  else 0

/-- Unfolding formula for `heDualVec`. -/
lemma heDualVec_def :
    heDualVec = fun i ↦
      if i.val = 3 ∨ i.val = 4 ∨ i.val = 8 ∨ i.val = 13 then -(1 / 2)
      else if i.val = 7 ∨ i.val = 17 then 1 / 2
      else 0 := rfl

/-- Pointwise evaluation of `heDualVec`. -/
@[simp, grind =]
lemma heDualVec_apply (i : Fin 19) :
    heDualVec i =
      if i.val = 3 ∨ i.val = 4 ∨ i.val = 8 ∨ i.val = 13 then -(1 / 2)
      else if i.val = 7 ∨ i.val = 17 then 1 / 2
      else 0 := rfl

private def heDualTwoInt (i : Fin 19) : ℤ :=
  if i.val = 3 ∨ i.val = 4 ∨ i.val = 8 ∨ i.val = 13 then -1
  else if i.val = 7 ∨ i.val = 17 then 1
  else 0

private def heLPCostTwoInt (j : Fin 34) : ℤ := if j.val = 28 then 2 else 0

private lemma heDualVec_mul_two (i : Fin 19) : 2 * heDualVec i = (heDualTwoInt i : ℝ) := by
  simp only [heDualVec, heDualTwoInt]
  split_ifs <;> norm_num

private lemma heLPCost_mul_two (j : Fin 34) : 2 * heLPCost j = (heLPCostTwoInt j : ℝ) := by
  simp only [heLPCost, heLPCostTwoInt]
  split_ifs <;> norm_num

private lemma dual_ineq_int :
    ∀ j : Fin 34, (∑ i : Fin 19, heLPInt i j * heDualTwoInt i) ≤ heLPCostTwoInt j := by
  decide

/-- Dual feasibility of `heDualVec` for the standard-form LP `(heLPMatrix, heLPCost)`. -/
theorem isDualFeasible_heLP : LinearProgramming.IsDualFeasible heLPMatrix heLPCost heDualVec := by
  intro j
  refine le_of_mul_le_mul_left ?_ (by norm_num : (0 : ℝ) < 2)
  change 2 * (∑ i : Fin 19, heLPMatrix i j * heDualVec i) ≤ 2 * heLPCost j
  rw [Finset.mul_sum, heLPCost_mul_two j]
  have hsum : (∑ i : Fin 19, 2 * (heLPMatrix i j * heDualVec i)) =
      ((∑ i : Fin 19, heLPInt i j * heDualTwoInt i : ℤ) : ℝ) := by
    push_cast
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [heLPMatrix_eq_int, ← heDualVec_mul_two]
    ring
  rw [hsum]
  exact Int.cast_le.mpr (dual_ineq_int j)

/-- Exact dual objective value: `heLPRHS α ⬝ᵥ heDualVec = 47 / 100` for every $\alpha \in
\mathbb{R}$. -/
theorem heLPRHS_dotProduct_heDualVec (α : ℝ) : heLPRHS α ⬝ᵥ heDualVec = 47 / 100 := by
  change (∑ i : Fin 19, heLPRHS α i * heDualVec i) = 47 / 100
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  norm_num [heLPRHS, heDualVec, heTargetPX]

/-- Dual-certificate lower bound: any valid scheme `(P_Z, P_m)` on `Fin 3, Fin 4, T = 2` for
`heTargetPX` using `heDecoder` with worst-case false-alarm probability at most $\alpha$ has
worst-case miss-detection probability at least $0.47$. -/
theorem heDecoder_missDetection_ge (α : ℝ) {P_Z : Fin 4 → ℝ}
    {P_m : Fin 2 → Fin 3 × Fin 4 → ℝ}
    (hScheme : IsValidScheme heTargetPX P_Z P_m)
    (hFA : worstCaseFalseAlarm P_Z heDecoder ≤ α) :
    (47 / 100 : ℝ) ≤ worstCaseMissDetection P_m heDecoder := by
  obtain ⟨x, hx, hobj⟩ := isPrimalFeasible_heLP α hScheme hFA
  rw [← heLPRHS_dotProduct_heDualVec α, ← hobj]
  exact LinearProgramming.weak_duality hx isDualFeasible_heLP

end StandardFormLP

section SuboptimalityAndCounterexamples

/-- Exact closed form and strict upper bound `< 47 / 100` for the minimax miss-detection target
on `heTargetPX` whenever $\alpha \in (0.96, 1)$. -/
theorem optimal_formula_heTargetPX_of_gt {α : ℝ} (hα : α ∈ Set.Ioo (96 / 100 : ℝ) 1) :
    1 - ∑ x : Fin 3, min (α / 2) (heTargetPX x) = 95 / 100 - α / 2 ∧
      (95 / 100 : ℝ) - α / 2 < 47 / 100 := by
  rcases hα with ⟨hlo, hhi⟩
  rw [Fin.sum_univ_three]
  simp only [heTargetPX_zero, heTargetPX_one, heTargetPX_two]
  have h0 : min (α / 2) (1 / 100 : ℝ) = 1 / 100 := min_eq_right (by linarith)
  have h1 : min (α / 2) (4 / 100 : ℝ) = 4 / 100 := min_eq_right (by linarith)
  have h2 : min (α / 2) (95 / 100 : ℝ) = α / 2 := min_eq_left (by linarith)
  rw [h0, h1, h2]
  exact ⟨by ring, by linarith⟩

/-- Any valid scheme for `heTargetPX` using `heDecoder` with false-alarm budget
$\alpha \in (0.96, 1)$ has worst-case miss-detection strictly exceeding the optimal converse
bound. -/
theorem heDecoder_lt_missDetection_of_gt {α : ℝ} (hα : α ∈ Set.Ioo (96 / 100 : ℝ) 1)
    {P_Z : Fin 4 → ℝ} {P_m : Fin 2 → Fin 3 × Fin 4 → ℝ}
    (hScheme : IsValidScheme heTargetPX P_Z P_m)
    (hFA : worstCaseFalseAlarm P_Z heDecoder ≤ α) :
    1 - ∑ x : Fin 3, min (α / 2) (heTargetPX x) < worstCaseMissDetection P_m heDecoder := by
  obtain ⟨heq, hlt⟩ := optimal_formula_heTargetPX_of_gt hα
  rw [heq]
  exact hlt.trans_le (heDecoder_missDetection_ge α hScheme hFA)

/-- Repaired suboptimality theorem: for every $\alpha \in (0.96, 1)$, no valid scheme
`(P_Z, P_m)` on `Fin 3, Fin 4, T = 2` for `heTargetPX` with `heDecoder` and worst-case
false-alarm at most $\alpha$ can achieve the optimal miss-detection target. -/
theorem heDecoder_not_optimal_of_gt {α : ℝ} (hα : α ∈ Set.Ioo (96 / 100 : ℝ) 1) :
    ¬ ∃ (P_Z : Fin 4 → ℝ) (P_m : Fin 2 → Fin 3 × Fin 4 → ℝ),
      IsValidScheme heTargetPX P_Z P_m ∧
      worstCaseFalseAlarm P_Z heDecoder ≤ α ∧
      worstCaseMissDetection P_m heDecoder ≤
        1 - ∑ x : Fin 3, min (α / 2) (heTargetPX x) := by
  rintro ⟨P_Z, P_m, hScheme, hFA, hle⟩
  exact (heDecoder_lt_missDetection_of_gt hα hScheme hFA).not_ge hle

/-- Specialization of `optimal_formula_heTargetPX_of_gt` at $\alpha = 0.99$, yielding the
optimal miss-detection bound $0.455 < 0.47$. -/
theorem optimal_formula_heTargetPX_99_div_100 :
    1 - ∑ x : Fin 3, min ((99 / 100 : ℝ) / 2) (heTargetPX x) = 455 / 1000 ∧
      (455 / 1000 : ℝ) < 47 / 100 := by
  obtain ⟨heq, _⟩ := optimal_formula_heTargetPX_of_gt (α := 99 / 100) ⟨by norm_num, by norm_num⟩
  rw [heq]
  constructor <;> norm_num

/-- Explicit suboptimality of `heDecoder` at $\alpha = 0.99$ (optimal bound $0.455 < 0.47$). -/
theorem heDecoder_not_optimal_99_div_100 :
    ¬ ∃ (P_Z : Fin 4 → ℝ) (P_m : Fin 2 → Fin 3 × Fin 4 → ℝ),
      IsValidScheme heTargetPX P_Z P_m ∧
      worstCaseFalseAlarm P_Z heDecoder ≤ 99 / 100 ∧
      worstCaseMissDetection P_m heDecoder ≤
        1 - ∑ x : Fin 3, min ((99 / 100 : ℝ) / 2) (heTargetPX x) :=
  heDecoder_not_optimal_of_gt ⟨by norm_num, by norm_num⟩

/-- Explicit key distribution witnessing optimality of `heDecoder` for `heTargetPX` at
$\alpha = 0.9$. -/
noncomputable def heWitnessPZ : Fin 4 → ℝ := ![4 / 100, 45 / 100, 45 / 100, 6 / 100]

/-- Unfolding formula for `heWitnessPZ`. -/
lemma heWitnessPZ_def : heWitnessPZ = ![4 / 100, 45 / 100, 45 / 100, 6 / 100] := rfl

/-- Explicit message-conditional joint distributions witnessing optimality of `heDecoder` for
`heTargetPX` at $\alpha = 0.9$. -/
noncomputable def heWitnessPm (m : Fin 2) (p : Fin 3 × Fin 4) : ℝ :=
  match m.val, p.1.val with
  | 0, 0 => (![1 / 100, 0, 0, 0] : Fin 4 → ℝ) p.2
  | 0, 1 => (![0, 4 / 100, 0, 0] : Fin 4 → ℝ) p.2
  | 0, _ => (![3 / 100, 41 / 100, 45 / 100, 6 / 100] : Fin 4 → ℝ) p.2
  | _, 0 => (![0, 0, 1 / 100, 0] : Fin 4 → ℝ) p.2
  | _, 1 => (![4 / 100, 0, 0, 0] : Fin 4 → ℝ) p.2
  | _, _ => (![0, 45 / 100, 44 / 100, 6 / 100] : Fin 4 → ℝ) p.2

/-- Unfolding formula for `heWitnessPm`. -/
lemma heWitnessPm_def (m : Fin 2) (p : Fin 3 × Fin 4) :
    heWitnessPm m p =
      match m.val, p.1.val with
      | 0, 0 => (![1 / 100, 0, 0, 0] : Fin 4 → ℝ) p.2
      | 0, 1 => (![0, 4 / 100, 0, 0] : Fin 4 → ℝ) p.2
      | 0, _ => (![3 / 100, 41 / 100, 45 / 100, 6 / 100] : Fin 4 → ℝ) p.2
      | _, 0 => (![0, 0, 1 / 100, 0] : Fin 4 → ℝ) p.2
      | _, 1 => (![4 / 100, 0, 0, 0] : Fin 4 → ℝ) p.2
      | _, _ => (![0, 45 / 100, 44 / 100, 6 / 100] : Fin 4 → ℝ) p.2 := rfl

/-- Optimal target miss-detection value at $\alpha = 0.9$ on `heTargetPX`: $1/2$. -/
lemma optimal_formula_heTargetPX_0_9 :
    1 - ∑ x : Fin 3, min ((9 / 10 : ℝ) / 2) (heTargetPX x) = 1 / 2 := by
  rw [Fin.sum_univ_three]
  simp only [heTargetPX_zero, heTargetPX_one, heTargetPX_two]
  norm_num

/-- At $\alpha = 0.9$, He et al.'s bijective key set $\mathcal{Z}_{bi}$ actually attains the
optimal worst-case miss-detection probability $0.5$. -/
theorem exists_optimal_heDecoder_alpha_0_9 :
    IsValidScheme heTargetPX heWitnessPZ heWitnessPm ∧
      worstCaseFalseAlarm heWitnessPZ heDecoder ≤ 9 / 10 ∧
      worstCaseMissDetection heWitnessPm heDecoder =
        1 - ∑ x : Fin 3, min ((9 / 10 : ℝ) / 2) (heTargetPX x) ∧
      worstCaseMissDetection heWitnessPm heDecoder = 1 / 2 := by
  have hPZ : IsProbDist heWitnessPZ := by
    refine isProbDist_iff.mpr ⟨fun ζ ↦ ?_, ?_⟩
    · fin_cases ζ <;> norm_num [heWitnessPZ]
    · rw [Fin.sum_univ_four]; norm_num [heWitnessPZ]
  have hScheme : IsValidScheme heTargetPX heWitnessPZ heWitnessPm := by
    refine ⟨hPZ, fun m ↦ ⟨isProbDist_iff.mpr ⟨fun p ↦ ?_, ?_⟩, ?_, ?_⟩⟩
    · rcases p with ⟨x, ζ⟩
      fin_cases m <;> fin_cases x <;> fin_cases ζ <;> norm_num [heWitnessPm]
    · rw [Fintype.sum_prod_type]
      fin_cases m <;>
        simp [Fin.sum_univ_three, Fin.sum_univ_four, heWitnessPm] <;> norm_num
    · ext x
      fin_cases m <;> fin_cases x <;>
        simp [xMarginal_apply, Fin.sum_univ_four, heWitnessPm, heTargetPX] <;> norm_num
    · ext ζ
      fin_cases m <;> fin_cases ζ <;>
        simp [zMarginal_apply, Fin.sum_univ_three, heWitnessPm, heWitnessPZ] <;> norm_num
  have hFA : worstCaseFalseAlarm heWitnessPZ heDecoder ≤ 9 / 10 := by
    rw [worstCaseFalseAlarm_le_iff_alphaBoundedTotalSum, alphaBoundedTotalSum_def]
    intro x
    fin_cases x <;>
      simp [Fin.sum_univ_two, Fin.sum_univ_four, heWitnessPZ, heDecoder_apply, heKeyVec] <;>
      norm_num
  have hMD0 : missDetectionError (heWitnessPm 0) heDecoder 1 = 1 / 2 := by
    rw [missDetectionError_def]
    simp [Fin.sum_univ_three, Fin.sum_univ_four, heWitnessPm, heDecoder_apply, heKeyVec]
    norm_num
  have hMD1 : missDetectionError (heWitnessPm 1) heDecoder 2 = 1 / 2 := by
    rw [missDetectionError_def]
    simp [Fin.sum_univ_three, Fin.sum_univ_four, heWitnessPm, heDecoder_apply, heKeyVec]
    norm_num
  have hMD : worstCaseMissDetection heWitnessPm heDecoder = 1 / 2 := by
    rw [worstCaseMissDetection_def]
    have hconst : (fun m : Fin 2 ↦ missDetectionError (heWitnessPm m) heDecoder m.succ) =
        fun _ ↦ 1 / 2 := by
      ext m; fin_cases m
      · exact hMD0
      · exact hMD1
    rw [hconst, ciSup_const]
  exact ⟨hScheme, hFA, hMD.trans optimal_formula_heTargetPX_0_9.symm, hMD⟩

/-- Exact minimax optimal miss-detection probability at $\alpha = 0.9$ on `heTargetPX`:
`optimalMissDetection (Fin 3) 2 (9 / 10) heTargetPX = 1 / 2`. -/
theorem optimalMissDetection_heTargetPX_0_9 :
    optimalMissDetection (Fin 3) 2 (9 / 10) heTargetPX = 1 / 2 := by
  obtain ⟨hScheme, hFA, _, hMD⟩ := exists_optimal_heDecoder_alpha_0_9
  refine le_antisymm ?_ ?_
  · have hmem := mem_achievableMissDetection_of_scheme hScheme heDecoder hFA
    exact (optimalMissDetection_le_of_mem hmem).trans_eq hMD
  · rw [← optimal_formula_heTargetPX_0_9]
    exact converse_bound_optimalMissDetection (Fin 3) (T := 2) (by decide) (by norm_num)
      isProbDist_heTargetPX

private def counterKey1 : ReducedKey 4 3 :=
  ⟨![1, 0, 2, 3], (isReducedKey_iff_unique_pos (by omega : 3 ≤ 4) _).mpr <|
    Or.inr fun m ↦ by
      fin_cases m
      · exact ⟨0, rfl, fun i hi ↦ by fin_cases i <;> revert hi <;> decide⟩
      · exact ⟨2, rfl, fun i hi ↦ by fin_cases i <;> revert hi <;> decide⟩
      · exact ⟨3, rfl, fun i hi ↦ by fin_cases i <;> revert hi <;> decide⟩⟩

private def counterKey2 : ReducedKey 4 3 :=
  ⟨![1, 0, 3, 2], (isReducedKey_iff_unique_pos (by omega : 3 ≤ 4) _).mpr <|
    Or.inr fun m ↦ by
      fin_cases m
      · exact ⟨0, rfl, fun i hi ↦ by fin_cases i <;> revert hi <;> decide⟩
      · exact ⟨3, rfl, fun i hi ↦ by fin_cases i <;> revert hi <;> decide⟩
      · exact ⟨2, rfl, fun i hi ↦ by fin_cases i <;> revert hi <;> decide⟩⟩

/-- Non-vacuity sanity check on `ReducedKey 4 3` for $N = 4, T = 3, K = 2, x = 0, m = 1$:
the anchored preimage slice has cardinality $2$, contradicting the unadjusted count $4$. -/
theorem anchored_count_counterexample_4_3_2 :
    (Finset.univ.filter fun ζ : ReducedKey 4 3 ↦
      (ζ.1 2 ≠ 0 ∧ ζ.1 3 ≠ 0) ∧ ζ.1 0 = 1).card = 2 ∧
    (Finset.univ.filter fun ζ : ReducedKey 4 3 ↦
      (ζ.1 2 ≠ 0 ∧ ζ.1 3 ≠ 0) ∧ ζ.1 0 = 1).card ≠
        Nat.choose 2 1 * (4 - 2).factorial / (4 - 3).factorial * 1 := by
  have hset : (Finset.univ.filter fun ζ : ReducedKey 4 3 ↦
      (ζ.1 2 ≠ 0 ∧ ζ.1 3 ≠ 0) ∧ ζ.1 0 = 1) = {counterKey1, counterKey2} := by
    ext ζ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨⟨h2, h3⟩, h0⟩
      rcases (isReducedKey_iff_unique_pos (by omega : 3 ≤ 4) ζ.1).mp ζ.2 with hz | huniq
      · exfalso; rw [hz, Pi.zero_apply] at h0; exact absurd h0 (by decide)
      · have hne1_1 : ζ.1 1 ≠ 1 := fun h ↦ absurd ((huniq 0).unique h h0) (by decide)
        have hne1_2 : ζ.1 2 ≠ 1 := fun h ↦ absurd ((huniq 0).unique h h0) (by decide)
        have hne1_3 : ζ.1 3 ≠ 1 := fun h ↦ absurd ((huniq 0).unique h h0) (by decide)
        obtain ⟨v2, hv2⟩ : ∃ v : Fin 4, ζ.1 2 = v := ⟨ζ.1 2, rfl⟩
        fin_cases v2
        · exact absurd hv2 h2
        · exact absurd hv2 hne1_2
        · have hne2_3 : ζ.1 3 ≠ 2 := fun h ↦
            absurd ((huniq 1).unique h (by simpa using hv2)) (by decide)
          obtain ⟨v3, hv3⟩ : ∃ v : Fin 4, ζ.1 3 = v := ⟨ζ.1 3, rfl⟩
          fin_cases v3
          · exact absurd hv3 h3
          · exact absurd hv3 hne1_3
          · exact absurd hv3 hne2_3
          · have hne2_1 : ζ.1 1 ≠ 2 := fun h ↦
              absurd ((huniq 1).unique h (by simpa using hv2)) (by decide)
            have hne3_1 : ζ.1 1 ≠ 3 := fun h ↦
              absurd ((huniq 2).unique h (by simpa using hv3)) (by decide)
            obtain ⟨v1, hv1⟩ : ∃ v : Fin 4, ζ.1 1 = v := ⟨ζ.1 1, rfl⟩
            fin_cases v1
            · left; ext i; fin_cases i <;> simp [counterKey1, h0, hv1, hv2, hv3]
            · exact absurd hv1 hne1_1
            · exact absurd hv1 hne2_1
            · exact absurd hv1 hne3_1
        · have hne3_3 : ζ.1 3 ≠ 3 := fun h ↦
            absurd ((huniq 2).unique h (by simpa using hv2)) (by decide)
          obtain ⟨v3, hv3⟩ : ∃ v : Fin 4, ζ.1 3 = v := ⟨ζ.1 3, rfl⟩
          fin_cases v3
          · exact absurd hv3 h3
          · exact absurd hv3 hne1_3
          · have hne2_1 : ζ.1 1 ≠ 2 := fun h ↦
              absurd ((huniq 1).unique h (by simpa using hv3)) (by decide)
            have hne3_1 : ζ.1 1 ≠ 3 := fun h ↦
              absurd ((huniq 2).unique h (by simpa using hv2)) (by decide)
            obtain ⟨v1, hv1⟩ : ∃ v : Fin 4, ζ.1 1 = v := ⟨ζ.1 1, rfl⟩
            fin_cases v1
            · right; ext i; fin_cases i <;> simp [counterKey2, h0, hv1, hv2, hv3]
            · exact absurd hv1 hne1_1
            · exact absurd hv1 hne2_1
            · exact absurd hv1 hne3_1
          · exact absurd hv3 hne3_3
    · rintro (rfl | rfl)
      · exact ⟨⟨by decide, by decide⟩, by decide⟩
      · exact ⟨⟨by decide, by decide⟩, by decide⟩
  have hne : counterKey1 ≠ counterKey2 := by
    intro h
    have h2 : counterKey1.1 2 = counterKey2.1 2 := congrArg (fun z : ReducedKey 4 3 ↦ z.1 2) h
    exact absurd h2 (by decide)
  have hcard : (Finset.univ.filter fun ζ : ReducedKey 4 3 ↦
      (ζ.1 2 ≠ 0 ∧ ζ.1 3 ≠ 0) ∧ ζ.1 0 = 1).card = 2 := by
    rw [hset, Finset.card_pair hne]
  exact ⟨hcard, by rw [hcard]; decide⟩

end SuboptimalityAndCounterexamples

end Papers.arxiv_2604_08759
