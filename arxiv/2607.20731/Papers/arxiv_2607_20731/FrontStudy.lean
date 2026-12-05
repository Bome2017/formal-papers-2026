module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olaf Frommann, "Rule-Induced Behavior of
   Fuzzy Scalar Objective Functions for Reliable Multi-Criteria Decision Making",
   arXiv:2607.20731, https://arxiv.org/abs/2607.20731v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Order.Interval.Finset.Nat
public import Papers.arxiv_2607_20731.Defs
public import Papers.arxiv_2607_20731.TestProblems

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pareto-Front-Only Diagnostic Metrics, Selection Entropy, and Rule-Induced Mechanisms

This module formalizes the Pareto-front-only diagnostic setup, evaluation metrics, selection
entropy properties, ordered behavior-classification rules, representative metric table
verifications, and front-selection mechanism theorems from Olaf Frommann, *"Rule-Induced Behavior
of Fuzzy Scalar Objective Functions for Reliable Multi-Criteria Decision Making"*
(`arXiv:2607.20731`), under standard Lean axioms:
1. **Front-only metrics**: `frontRefError`, `rmsOver` (`meanOver_le_rmsOver`), `balancedError`,
   `endpointTol`, and `frontEndpointIndicator`.
2. **Selection entropy & concentration**: `numBins`, `frontBin`, `empiricalBinDist`,
   `dominantBinFraction`, `selectionEntropy`, `normalizedSelectionEntropy`, arbitrary-base
   invariance (`normalizedSelectionEntropyBase_eq`), `[0, 1]` bounds, single-bin collapse
   characterization, and uniform-distribution maximum characterization.
3. **Classification cascade & representative cases**: `classifyFrontBehavior`, cascade `↔`
   characterizations, `.arp`/`.grf` disjointness, and the five representative metric rows.
4. **Canonical grids & mechanism theorems**: `sampledRefGrid`, `frontCandidateGrid`, exact `10 / 99`
   endpoint/dominant-bin fractions, symbolic entropy bound `> 17 / 20`, and `.arp`, `.grf`, and
   `.bpc` mechanism theorems instantiated on `convexFront` and `concaveFront`.

## Main declarations

- `Papers.arxiv_2607_20731.frontRefError`, `Papers.arxiv_2607_20731.rmsOver`,
  `Papers.arxiv_2607_20731.meanOver_le_rmsOver`, `Papers.arxiv_2607_20731.balancedError`,
  `Papers.arxiv_2607_20731.endpointTol`, `Papers.arxiv_2607_20731.frontEndpointIndicator`.
- `Papers.arxiv_2607_20731.numBins`, `Papers.arxiv_2607_20731.frontBin`,
  `Papers.arxiv_2607_20731.empiricalBinDist`, `Papers.arxiv_2607_20731.dominantBinFraction`,
  `Papers.arxiv_2607_20731.normalizedSelectionEntropy`,
  `Papers.arxiv_2607_20731.normalizedSelectionEntropyBase_eq`,
  `Papers.arxiv_2607_20731.normalizedSelectionEntropy_mem_Icc`,
  `Papers.arxiv_2607_20731.normalizedSelectionEntropy_eq_zero_iff`,
  `Papers.arxiv_2607_20731.normalizedSelectionEntropy_eq_one_iff`.
- `Papers.arxiv_2607_20731.classifyFrontBehavior`,
  `Papers.arxiv_2607_20731.sampledRefGrid`, `Papers.arxiv_2607_20731.frontCandidateGrid`,
  `Papers.arxiv_2607_20731.classifyFrontBehavior_arp_of_singleConsequent`,
  `Papers.arxiv_2607_20731.grf_convexFront_refThreeClassRulesF6`,
  `Papers.arxiv_2607_20731.grf_concaveFront_refThreeClassRulesF6`,
  `Papers.arxiv_2607_20731.classifyFrontBehavior_bpc_of_const_sel`,
  `Papers.arxiv_2607_20731.bpc_convexFront_globalCompromiseRules`,
  `Papers.arxiv_2607_20731.bpc_concaveFront_globalCompromiseRules`.

## Source correspondence

All anchors refer to `manuscript.tex`:
- `\label{sec:front_only_study}` (lines 519–536) and `\label{sec:metrics}` (lines 615–628):
  `sampledRefGrid`, `frontCandidateGrid`, `sampledRefGrid_subset_frontCandidateGrid`.
- `\label{sec:front_only_metrics}` (lines 711–870), and `\label{tab:front_only_class_rules}`:
  `frontRefError`, `rmsOver`, `balancedError`, `endpointTol`, `frontEndpointIndicator`, `numBins`,
  `frontBin`, `empiricalBinDist`, `dominantBinFraction`, `selectionEntropy`,
  `normalizedSelectionEntropy`, `classifyFrontBehavior`.
- `\label{sec:front_only_results}` (lines 1161–1265) and
  `\label{tab:front_only_representative_metrics}` (lines 1245–1249):
  `repMetricsConvexC1F1`–`repMetricsConcaveC1F2`, `refPlateauRules`, `refThreeClassRulesF6`,
  `globalCompromiseRules`, and the `.arp`, `.grf`, and `.bpc` mechanism theorems.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_20731

/-! ### 1. Front-only pointwise and aggregated metrics -/

/-- Absolute first-criterion reference tracking error `|c_{1,opt} - λ|`. -/
def frontRefError (c₁Opt lam : ℝ) : ℝ := |c₁Opt - lam|
/-- Definitional unfolding of `frontRefError`. -/
lemma frontRefError_def (c₁Opt lam : ℝ) : frontRefError c₁Opt lam = |c₁Opt - lam| := rfl
/-- Evaluation formula for `frontRefError`. -/
@[simp, grind =] lemma frontRefError_apply (c₁Opt lam : ℝ) :
    frontRefError c₁Opt lam = |c₁Opt - lam| := rfl
/-- Nonnegativity of `frontRefError`. -/
theorem frontRefError_nonneg (c₁Opt lam : ℝ) : 0 ≤ frontRefError c₁Opt lam := abs_nonneg _
/-- `frontRefError c₁Opt lam = 0` holds iff `c₁Opt = lam`. -/
theorem frontRefError_eq_zero_iff {c₁Opt lam : ℝ} :
    frontRefError c₁Opt lam = 0 ↔ c₁Opt = lam := by
  rw [frontRefError_def, abs_eq_zero, sub_eq_zero]
/-- Zero reference error when the selected front coordinate coincides with `lam`. -/
theorem frontRefError_self (lam : ℝ) : frontRefError lam lam = 0 := by
  rw [frontRefError_def, sub_self, abs_zero]

/-- Root-mean-square value of `f` over a finite set `S`. -/
noncomputable def rmsOver {α : Type*} (S : Finset α) (f : α → ℝ) : ℝ :=
  Real.sqrt (meanOver S (fun x ↦ (f x) ^ 2))
/-- Definitional unfolding of `rmsOver`. -/
lemma rmsOver_def {α : Type*} (S : Finset α) (f : α → ℝ) :
    rmsOver S f = Real.sqrt (meanOver S (fun x ↦ (f x) ^ 2)) := rfl
/-- Nonnegativity of `rmsOver`. -/
theorem rmsOver_nonneg {α : Type*} (S : Finset α) (f : α → ℝ) : 0 ≤ rmsOver S f :=
  Real.sqrt_nonneg _
/-- Root-mean-square of a constant `a` over a nonempty finite set `S` equals `|a|`. -/
theorem rmsOver_const {α : Type*} {S : Finset α} (hS : S.Nonempty) (a : ℝ) :
    rmsOver S (fun _ ↦ a) = |a| := by
  rw [rmsOver_def, meanOver_const hS, Real.sqrt_sq_eq_abs]

/-- Quadratic mean dominates squared arithmetic mean over any nonempty finite set `S`. -/
theorem sq_meanOver_le_meanOver_sq {α : Type*} {S : Finset α} (hS : S.Nonempty) (f : α → ℝ) :
    (meanOver S f) ^ 2 ≤ meanOver S (fun x ↦ (f x) ^ 2) := by
  have hn_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  have hsum : ∑ x ∈ S, f x = (S.card : ℝ) * meanOver S f := by
    rw [meanOver_def, mul_div_cancel₀ _ hn_pos.ne']
  set μ := meanOver S f
  have hvar : 0 ≤ ∑ x ∈ S, (f x - μ) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hexp : ∑ x ∈ S, (f x - μ) ^ 2 = (∑ x ∈ S, (f x) ^ 2) - (S.card : ℝ) * μ ^ 2 := by
    rw [Finset.sum_congr rfl (fun x _ ↦ by ring : ∀ x ∈ S, (f x - μ) ^ 2 =
      (f x) ^ 2 - 2 * μ * f x + μ ^ 2), Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, hsum]; ring
  rw [meanOver_def, le_div_iff₀ hn_pos]; linarith

/-- Cauchy–Schwarz domination of the arithmetic mean by the root-mean-square over any nonempty
finite set `S`. -/
theorem meanOver_le_rmsOver {α : Type*} {S : Finset α} (hS : S.Nonempty) (f : α → ℝ) :
    meanOver S f ≤ rmsOver S f :=
  (le_abs_self _).trans <| (Real.sqrt_sq_eq_abs _).symm.trans_le <|
    (Real.sqrt_le_sqrt (sq_meanOver_le_meanOver_sq hS f)).trans_eq (rmsOver_def S f).symm

/-- Absolute balanced-point distance `|c_{1,opt} - c_{1,bal}|`. -/
def balancedError (c₁Opt c₁Bal : ℝ) : ℝ := |c₁Opt - c₁Bal|
/-- Definitional unfolding of `balancedError`. -/
lemma balancedError_def (c₁Opt c₁Bal : ℝ) : balancedError c₁Opt c₁Bal = |c₁Opt - c₁Bal| := rfl
/-- Evaluation formula for `balancedError`. -/
@[simp, grind =] lemma balancedError_apply (c₁Opt c₁Bal : ℝ) :
    balancedError c₁Opt c₁Bal = |c₁Opt - c₁Bal| := rfl
/-- Nonnegativity of `balancedError`. -/
theorem balancedError_nonneg (c₁Opt c₁Bal : ℝ) : 0 ≤ balancedError c₁Opt c₁Bal := abs_nonneg _
/-- `balancedError c₁Opt c₁Bal = 0` holds iff `c₁Opt = c₁Bal`. -/
theorem balancedError_eq_zero_iff {c₁Opt c₁Bal : ℝ} :
    balancedError c₁Opt c₁Bal = 0 ↔ c₁Opt = c₁Bal := by
  rw [balancedError_def, abs_eq_zero, sub_eq_zero]

/-- Front endpoint-proximity tolerance `ε_end = 1 / 20` (`0.05`). -/
noncomputable def endpointTol : ℝ := 1 / 20
/-- Definitional unfolding of `endpointTol`. -/
lemma endpointTol_def : endpointTol = 1 / 20 := rfl

/-- Pointwise endpoint-selection indicator returning `1` when `c₁Opt ≤ ε_end` or
`1 - ε_end ≤ c₁Opt`, and `0` otherwise. -/
noncomputable def frontEndpointIndicator (ε_end c₁Opt : ℝ) : ℝ :=
  if c₁Opt ≤ ε_end ∨ 1 - ε_end ≤ c₁Opt then 1 else 0
/-- Definitional unfolding of `frontEndpointIndicator`. -/
lemma frontEndpointIndicator_def (ε_end c₁Opt : ℝ) :
    frontEndpointIndicator ε_end c₁Opt =
      if c₁Opt ≤ ε_end ∨ 1 - ε_end ≤ c₁Opt then 1 else 0 := rfl
/-- `frontEndpointIndicator` takes values strictly in `{0, 1}`. -/
theorem frontEndpointIndicator_eq_zero_or_one (ε_end c₁Opt : ℝ) :
    frontEndpointIndicator ε_end c₁Opt = 0 ∨ frontEndpointIndicator ε_end c₁Opt = 1 := by
  rw [frontEndpointIndicator_def]; split_ifs <;> simp
/-- `frontEndpointIndicator` always lies in `[0, 1]`. -/
theorem frontEndpointIndicator_mem_Icc (ε_end c₁Opt : ℝ) :
    frontEndpointIndicator ε_end c₁Opt ∈ Set.Icc 0 1 := by
  rcases frontEndpointIndicator_eq_zero_or_one ε_end c₁Opt with h | h <;> rw [h] <;> norm_num
/-- `frontEndpointIndicator` vanishes on the strict non-endpoint interior `(ε_end, 1 - ε_end)`. -/
theorem frontEndpointIndicator_eq_zero_of_mem_Ioo {ε_end c₁Opt : ℝ}
    (h : c₁Opt ∈ Set.Ioo ε_end (1 - ε_end)) :
    frontEndpointIndicator ε_end c₁Opt = 0 := by
  rw [frontEndpointIndicator_def, ite_eq_right_iff]; rintro (hle | hge) <;> linarith [h.1, h.2]
/-- `frontEndpointIndicator` at `endpointTol` vanishes on `(1 / 20, 19 / 20)`. -/
theorem frontEndpointIndicator_endpointTol_eq_zero {c₁Opt : ℝ}
    (h : c₁Opt ∈ Set.Ioo (1 / 20) (19 / 20)) :
    frontEndpointIndicator endpointTol c₁Opt = 0 :=
  frontEndpointIndicator_eq_zero_of_mem_Ioo
    (by rw [endpointTol_def]; exact ⟨h.1, by linarith [h.2]⟩)

/-! ### 2. Selection entropy, logarithm-base invariance, and histogram concentration -/

/-- Default histogram bin count `B = 10` on `[0, 1]`. -/
def numBins : ℕ := 10
/-- Definitional unfolding of `numBins`. -/
lemma numBins_def : numBins = 10 := rfl
/-- `numBins` is at least `2`. -/
@[simp] theorem two_le_numBins : 2 ≤ numBins := by decide
/-- `NeZero` instance for `numBins`. -/
instance instNeZeroNumBins : NeZero numBins := ⟨by decide⟩

/-- Uniform clamped bin index mapping `[0, 1]` into `Fin B` (`[b / B, (b + 1) / B)` for
`b < B - 1`, with `x ≥ (B - 1) / B` including `x = 1` assigned to the final bin `B - 1`). -/
noncomputable def frontBin (B : ℕ) [NeZero B] (x : ℝ) : Fin B :=
  ⟨min (B - 1) ⌊max 0 x * (B : ℝ)⌋₊,
    Nat.lt_of_le_of_lt (Nat.min_le_left _ _) (Nat.sub_lt (NeZero.pos B) Nat.zero_lt_one)⟩

/-- Underlying natural-number value of `frontBin B x`. -/
@[simp, grind =] lemma val_frontBin (B : ℕ) [NeZero B] (x : ℝ) :
    (frontBin B x).val = min (B - 1) ⌊max 0 x * (B : ℝ)⌋₊ := rfl

/-- Any point `x ∈ [b / B, (b + 1) / B)` is assigned to bin `b`. -/
theorem frontBin_eq_of_mem_Ico (B : ℕ) [NeZero B] (b : Fin B) {x : ℝ}
    (hx : x ∈ Set.Ico ((b : ℝ) / (B : ℝ)) (((b : ℕ) + 1 : ℝ) / (B : ℝ))) :
    frontBin B x = b := by
  have hB_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr (NeZero.pos B)
  have hx0 : 0 ≤ x := (div_nonneg (Nat.cast_nonneg b.val) hB_pos.le).trans hx.1
  have hlo : (b.val : ℝ) ≤ max 0 x * (B : ℝ) := by
    rw [max_eq_right hx0]; exact (div_le_iff₀ hB_pos).mp hx.1
  have hhi : max 0 x * (B : ℝ) < (b.val : ℝ) + 1 := by
    rw [max_eq_right hx0]; exact (lt_div_iff₀ hB_pos).mp hx.2
  ext
  rw [val_frontBin, (Nat.floor_eq_iff (mul_nonneg (le_max_left 0 x) hB_pos.le)).mpr ⟨hlo, hhi⟩,
    min_eq_right (Nat.le_sub_one_of_lt b.isLt)]
/-- Any point `x ≥ (B - 1) / B` (including `x = 1`) is clamped into the final bin `B - 1`. -/
theorem val_frontBin_eq_sub_one_of_ge (B : ℕ) [NeZero B] {x : ℝ}
    (hx : ((B - 1 : ℕ) : ℝ) / (B : ℝ) ≤ x) :
    (frontBin B x).val = B - 1 := by
  have hB_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr (NeZero.pos B)
  have hx0 : 0 ≤ x := (div_nonneg (Nat.cast_nonneg _) hB_pos.le).trans hx
  rw [val_frontBin]
  exact min_eq_left (Nat.le_floor (by rw [max_eq_right hx0]; exact (div_le_iff₀ hB_pos).mp hx))

/-- Empirical histogram distribution of `sel` over a finite reference sample `S` across `B` uniform
front bins. -/
noncomputable def empiricalBinDist {α : Type*} (B : ℕ) [NeZero B] (S : Finset α)
    (sel : α → ℝ) (b : Fin B) : ℝ :=
  ((S.filter fun x ↦ frontBin B (sel x) = b).card : ℝ) / (S.card : ℝ)
/-- Definitional unfolding of `empiricalBinDist`. -/
lemma empiricalBinDist_def {α : Type*} (B : ℕ) [NeZero B] (S : Finset α)
    (sel : α → ℝ) (b : Fin B) :
    empiricalBinDist B S sel b =
      ((S.filter fun x ↦ frontBin B (sel x) = b).card : ℝ) / (S.card : ℝ) := rfl
/-- Pointwise congruence of `empiricalBinDist` under equality of `sel` on `S`. -/
theorem empiricalBinDist_congr {α : Type*} (B : ℕ) [NeZero B] {S : Finset α}
    {sel₁ sel₂ : α → ℝ} (h : ∀ x ∈ S, sel₁ x = sel₂ x) (b : Fin B) :
    empiricalBinDist B S sel₁ b = empiricalBinDist B S sel₂ b := by
  rw [empiricalBinDist_def, empiricalBinDist_def, Finset.filter_congr fun x hx ↦ by rw [h x hx]]
/-- Every empirical bin probability is nonnegative. -/
theorem empiricalBinDist_nonneg {α : Type*} (B : ℕ) [NeZero B] (S : Finset α)
    (sel : α → ℝ) (b : Fin B) : 0 ≤ empiricalBinDist B S sel b :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
/-- Over any nonempty sample `S`, the empirical bin probabilities sum to `1`. -/
theorem sum_empiricalBinDist {α : Type*} (B : ℕ) [NeZero B] {S : Finset α}
    (hS : S.Nonempty) (sel : α → ℝ) : ∑ b : Fin B, empiricalBinDist B S sel b = 1 := by
  have hcard_ne : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS.card_pos.ne'
  have hterm : ∀ b : Fin B, empiricalBinDist B S sel b =
      (∑ x ∈ S, if frontBin B (sel x) = b then (1 : ℝ) else 0) / (S.card : ℝ) := fun b ↦ by
    rw [empiricalBinDist_def, Finset.card_filter, Nat.cast_sum]; congr 1
    exact Finset.sum_congr rfl fun x _ ↦ by split_ifs <;> simp
  have h1 : ∀ x ∈ S, (∑ b : Fin B, if frontBin B (sel x) = b then (1 : ℝ) else 0) = 1 :=
    fun _ _ ↦ by simp
  simp_rw [hterm, ← Finset.sum_div]
  rw [Finset.sum_comm, Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one,
    div_self hcard_ne]
/-- Under a constant selection `sel = c` on `S.Nonempty`, bin `frontBin B c` receives mass `1`. -/
theorem empiricalBinDist_const_self {α : Type*} (B : ℕ) [NeZero B] {S : Finset α}
    (hS : S.Nonempty) (c : ℝ) : empiricalBinDist B S (fun _ ↦ c) (frontBin B c) = 1 := by
  rw [empiricalBinDist_def, Finset.filter_true_of_mem fun _ _ ↦ rfl,
    div_self (Nat.cast_ne_zero.mpr hS.card_pos.ne')]
/-- Under a constant selection `sel = c`, every bin `b ≠ frontBin B c` receives mass `0`. -/
theorem empiricalBinDist_const_ne {α : Type*} (B : ℕ) [NeZero B] (S : Finset α) (c : ℝ)
    {b : Fin B} (hb : b ≠ frontBin B c) :
    empiricalBinDist B S (fun _ ↦ c) b = 0 := by
  rw [empiricalBinDist_def]; simp [hb.symm]

/-- Dominant-bin fraction `p_max = max_b p_b` across `Fin B`. -/
noncomputable def dominantBinFraction (B : ℕ) [NeZero B] (p : Fin B → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty p
/-- Definitional unfolding of `dominantBinFraction`. -/
lemma dominantBinFraction_def (B : ℕ) [NeZero B] (p : Fin B → ℝ) :
    dominantBinFraction B p = Finset.univ.sup' Finset.univ_nonempty p := rfl
/-- Each bin probability is bounded above by `dominantBinFraction B p`. -/
theorem le_dominantBinFraction (B : ℕ) [NeZero B] (p : Fin B → ℝ) (b : Fin B) :
    p b ≤ dominantBinFraction B p := Finset.le_sup' p (Finset.mem_univ b)
/-- Upper-bound characterization for `dominantBinFraction`. -/
theorem dominantBinFraction_le_iff (B : ℕ) [NeZero B] {p : Fin B → ℝ} {c : ℝ} :
    dominantBinFraction B p ≤ c ↔ ∀ b : Fin B, p b ≤ c := by
  rw [dominantBinFraction_def, Finset.sup'_le_iff]
  exact ⟨fun h b ↦ h b (Finset.mem_univ b), fun h b _ ↦ h b⟩
/-- Attainment of `dominantBinFraction B p` at some bin `b₀ : Fin B`. -/
theorem exists_eq_dominantBinFraction (B : ℕ) [NeZero B] (p : Fin B → ℝ) :
    ∃ b₀ : Fin B, p b₀ = dominantBinFraction B p := by
  obtain ⟨b₀, _, hb₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty p; exact ⟨b₀, hb₀.symm⟩
/-- Pigeonhole lower bound `1 / B ≤ dominantBinFraction B p` for any probability vector `p`. -/
theorem inv_le_dominantBinFraction (B : ℕ) [NeZero B] {p : Fin B → ℝ}
    (hp_sum : ∑ b : Fin B, p b = 1) : 1 / (B : ℝ) ≤ dominantBinFraction B p := by
  rw [div_le_iff₀ (Nat.cast_pos.mpr (NeZero.pos B))]
  calc (1 : ℝ) = ∑ b : Fin B, p b := hp_sum.symm
    _ ≤ ∑ _ : Fin B, dominantBinFraction B p :=
      Finset.sum_le_sum fun b _ ↦ le_dominantBinFraction B p b
    _ = dominantBinFraction B p * (B : ℝ) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
/-- Upper bound `dominantBinFraction B p ≤ 1` for any probability vector `p`. -/
theorem dominantBinFraction_le_one (B : ℕ) [NeZero B] {p : Fin B → ℝ}
    (hp_nonneg : ∀ b, 0 ≤ p b) (hp_sum : ∑ b : Fin B, p b = 1) :
    dominantBinFraction B p ≤ 1 :=
  (dominantBinFraction_le_iff B).mpr fun b ↦
    (Finset.single_le_sum (fun b' _ ↦ hp_nonneg b') (Finset.mem_univ b)).trans_eq hp_sum
/-- Single-bin concentration characterization: for a probability vector `p`,
`dominantBinFraction B p = 1` iff all probability mass concentrates on a single bin `b₀`. -/
theorem dominantBinFraction_eq_one_iff (B : ℕ) [NeZero B] {p : Fin B → ℝ}
    (hp_nonneg : ∀ b, 0 ≤ p b) (hp_sum : ∑ b : Fin B, p b = 1) :
    dominantBinFraction B p = 1 ↔ ∃ b₀ : Fin B, p b₀ = 1 ∧ ∀ b, b ≠ b₀ → p b = 0 := by
  refine ⟨fun hmax ↦ ?_, fun ⟨b₀, hb₀, _⟩ ↦ le_antisymm
    (dominantBinFraction_le_one B hp_nonneg hp_sum) (hb₀ ▸ le_dominantBinFraction B p b₀)⟩
  obtain ⟨b₀, hb₀⟩ := exists_eq_dominantBinFraction B p; rw [hmax] at hb₀
  refine ⟨b₀, hb₀, fun b hne ↦ ?_⟩
  have herase : p b₀ + ∑ b' ∈ Finset.univ.erase b₀, p b' = 1 := by
    rw [Finset.add_sum_erase _ _ (Finset.mem_univ b₀), hp_sum]
  exact (Finset.sum_eq_zero_iff_of_nonneg fun b' _ ↦ hp_nonneg b').mp (by linarith) b
    (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ b⟩)

/-- Shannon selection entropy `- ∑_b p_b log p_b` omitting empty bins (`p_b ≤ 0`). -/
noncomputable def selectionEntropy (B : ℕ) (p : Fin B → ℝ) : ℝ :=
  - ∑ b : Fin B, if 0 < p b then p b * Real.log (p b) else 0
/-- Normalized selection entropy `H / log B`. -/
noncomputable def normalizedSelectionEntropy (B : ℕ) (p : Fin B → ℝ) : ℝ :=
  selectionEntropy B p / Real.log (B : ℝ)
/-- Arbitrary-base Shannon selection entropy `- ∑_b p_b log_base(p_b)` omitting empty bins. -/
noncomputable def selectionEntropyBase (base : ℝ) (B : ℕ) (p : Fin B → ℝ) : ℝ :=
  - ∑ b : Fin B, if 0 < p b then p b * Real.logb base (p b) else 0
/-- Arbitrary-base normalized selection entropy `H_base / log_base(B)`. -/
noncomputable def normalizedSelectionEntropyBase (base : ℝ) (B : ℕ) (p : Fin B → ℝ) : ℝ :=
  selectionEntropyBase base B p / Real.logb base (B : ℝ)

/-- **Logarithm-base invariance of normalized selection entropy**: for any valid logarithm base
`0 < base` with `base ≠ 1`, `normalizedSelectionEntropyBase base B p` is independent of `base` and
equals `normalizedSelectionEntropy B p`. -/
theorem normalizedSelectionEntropyBase_eq {base : ℝ} (hbase : 0 < base) (hne : base ≠ 1)
    (B : ℕ) (p : Fin B → ℝ) :
    normalizedSelectionEntropyBase base B p = normalizedSelectionEntropy B p := by
  have hlog_ne : Real.log base ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hbase hne
  change (- ∑ b : Fin B, if 0 < p b then p b * (Real.log (p b) / Real.log base) else 0) /
      (Real.log (B : ℝ) / Real.log base) = selectionEntropy B p / Real.log (B : ℝ)
  have hsum : (∑ b : Fin B, if 0 < p b then p b * (Real.log (p b) / Real.log base) else 0) =
      (∑ b : Fin B, if 0 < p b then p b * Real.log (p b) else 0) / Real.log base := by
    rw [Finset.sum_div]; refine Finset.sum_congr rfl fun b _ ↦ ?_; split_ifs <;> ring
  rw [hsum, ← neg_div]; exact div_div_div_cancel_right₀ hlog_ne _ _

/-- `selectionEntropy B p` is nonnegative whenever every bin probability lies in `[0, 1]`. -/
theorem selectionEntropy_nonneg {B : ℕ} {p : Fin B → ℝ}
    (hp_nonneg : ∀ b, 0 ≤ p b) (hp_le_one : ∀ b, p b ≤ 1) : 0 ≤ selectionEntropy B p := by
  change 0 ≤ - ∑ b : Fin B, if 0 < p b then p b * Real.log (p b) else 0
  rw [neg_nonneg]; refine Finset.sum_nonpos fun b _ ↦ ?_; split_ifs with hpos
  · exact mul_nonpos_of_nonneg_of_nonpos (hp_nonneg b) (Real.log_nonpos (hp_nonneg b) (hp_le_one b))
  · exact le_rfl

private lemma kl_summand_le {B : ℕ} (hB_pos : (0 : ℝ) < (B : ℝ)) {pb : ℝ} (hpb0 : 0 ≤ pb) :
    (if 0 < pb then -(pb * Real.log pb) else 0) - pb * Real.log (B : ℝ) ≤ 1 / (B : ℝ) - pb := by
  split_ifs with hpos
  · have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr (mul_pos hB_pos hpos))
    rw [Real.log_inv, Real.log_mul hB_pos.ne' hpos.ne'] at hlog
    have hsimp : pb * (((B : ℝ) * pb)⁻¹ - 1) = 1 / (B : ℝ) - pb := by
      field_simp [hB_pos.ne', hpos.ne']
    linarith [mul_le_mul_of_nonneg_left hlog hpos.le]
  · simp only [le_antisymm (not_lt.mp hpos) hpb0, zero_mul, sub_zero]
    exact (div_pos one_pos hB_pos).le

private lemma kl_summand_lt_of_ne {B : ℕ} (hB_pos : (0 : ℝ) < (B : ℝ)) {pb : ℝ} (hpb0 : 0 ≤ pb)
    (hne : pb ≠ 1 / (B : ℝ)) :
    (if 0 < pb then -(pb * Real.log pb) else 0) - pb * Real.log (B : ℝ) < 1 / (B : ℝ) - pb := by
  split_ifs with hpos
  · have hinv_ne : ((B : ℝ) * pb)⁻¹ ≠ 1 := fun heq ↦ hne <|
      (eq_div_iff hB_pos.ne').mpr (by linarith [inv_eq_one.mp heq])
    have hlog := Real.log_lt_sub_one_of_pos (inv_pos.mpr (mul_pos hB_pos hpos)) hinv_ne
    rw [Real.log_inv, Real.log_mul hB_pos.ne' hpos.ne'] at hlog
    have hsimp : pb * (((B : ℝ) * pb)⁻¹ - 1) = 1 / (B : ℝ) - pb := by
      field_simp [hB_pos.ne', hpos.ne']
    linarith [mul_lt_mul_of_pos_left hlog hpos]
  · simp only [le_antisymm (not_lt.mp hpos) hpb0, zero_mul, sub_zero]
    exact div_pos one_pos hB_pos

private lemma sum_kl_summand_eq {B : ℕ} (hB_pos : (0 : ℝ) < (B : ℝ)) {p : Fin B → ℝ}
    (hp_sum : ∑ b : Fin B, p b = 1) :
    (∑ b : Fin B, ((if 0 < p b then -(p b * Real.log (p b)) else 0) - p b * Real.log (B : ℝ))) =
      selectionEntropy B p - Real.log (B : ℝ) ∧
    (∑ b : Fin B, (1 / (B : ℝ) - p b)) = 0 :=
  ⟨by rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hp_sum, one_mul]; congr 1
      change ∑ b : Fin B, (if 0 < p b then -(p b * Real.log (p b)) else 0) =
        - ∑ b : Fin B, if 0 < p b then p b * Real.log (p b) else 0
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring,
   by rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one_div_cancel hB_pos.ne', hp_sum, sub_self]⟩

/-- **Unit-interval bounds for `normalizedSelectionEntropy`**: for `2 ≤ B` and any probability
vector `p` on `Fin B`, `normalizedSelectionEntropy B p ∈ [0, 1]`. -/
theorem normalizedSelectionEntropy_mem_Icc {B : ℕ} (hB : 2 ≤ B) {p : Fin B → ℝ}
    (hp_nonneg : ∀ b, 0 ≤ p b) (hp_sum : ∑ b : Fin B, p b = 1) :
    normalizedSelectionEntropy B p ∈ Set.Icc 0 1 := by
  have hB1 : (1 : ℝ) < (B : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le (by decide : 1 < 2) hB)
  have hB_pos : (0 : ℝ) < (B : ℝ) := zero_lt_one.trans hB1
  have hlogB : 0 < Real.log (B : ℝ) := Real.log_pos hB1
  have hp1 : ∀ b, p b ≤ 1 := fun b ↦
    (Finset.single_le_sum (fun b' _ ↦ hp_nonneg b') (Finset.mem_univ b)).trans_eq hp_sum
  change selectionEntropy B p / Real.log (B : ℝ) ∈ Set.Icc 0 1
  rw [Set.mem_Icc, le_div_iff₀ hlogB, div_le_iff₀ hlogB, zero_mul, one_mul]
  obtain ⟨hL, hR⟩ := sum_kl_summand_eq hB_pos hp_sum
  refine ⟨selectionEntropy_nonneg hp_nonneg hp1, ?_⟩
  linarith [Finset.sum_le_sum fun b (_ : b ∈ Finset.univ) ↦ kl_summand_le hB_pos (hp_nonneg b)]
/-- **Single-bin collapse characterization**: for `2 ≤ B` and a probability vector `p`,
`normalizedSelectionEntropy B p = 0` holds iff `dominantBinFraction B p = 1`. -/
theorem normalizedSelectionEntropy_eq_zero_iff {B : ℕ} [NeZero B] (hB : 2 ≤ B) {p : Fin B → ℝ}
    (hp_nonneg : ∀ b, 0 ≤ p b) (hp_sum : ∑ b : Fin B, p b = 1) :
    normalizedSelectionEntropy B p = 0 ↔ dominantBinFraction B p = 1 := by
  have hlogB : 0 < Real.log (B : ℝ) :=
    Real.log_pos (by exact_mod_cast (Nat.lt_of_lt_of_le (by decide : 1 < 2) hB))
  have hp1 : ∀ b, p b ≤ 1 := fun b ↦
    (Finset.single_le_sum (fun b' _ ↦ hp_nonneg b') (Finset.mem_univ b)).trans_eq hp_sum
  change selectionEntropy B p / Real.log (B : ℝ) = 0 ↔ dominantBinFraction B p = 1
  rw [div_eq_zero_iff, or_iff_left hlogB.ne', dominantBinFraction_eq_one_iff B hp_nonneg hp_sum]
  change - (∑ b : Fin B, if 0 < p b then p b * Real.log (p b) else 0) = 0 ↔ _
  have hrew : - (∑ b : Fin B, if 0 < p b then p b * Real.log (p b) else 0) =
      ∑ b : Fin B, (if 0 < p b then -(p b * Real.log (p b)) else 0) := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
  rw [hrew, Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦ by
    split_ifs with hpos
    · exact neg_nonneg.mpr
        (mul_nonpos_of_nonneg_of_nonpos hpos.le (Real.log_nonpos hpos.le (hp1 b)))
    · exact le_rfl]
  refine ⟨fun hall ↦ ?_, fun ⟨b₀, hb₀, hother⟩ b _ ↦ ?_⟩
  · have h01 : ∀ b : Fin B, p b = 0 ∨ p b = 1 := fun b ↦ by
      have hb := hall b (Finset.mem_univ b); split_ifs at hb with hpos
      · exact (mul_eq_zero.mp (neg_eq_zero.mp hb)).imp id (Real.eq_one_of_pos_of_log_eq_zero hpos)
      · exact Or.inl (le_antisymm (not_lt.mp hpos) (hp_nonneg b))
    have hex : ∃ b₀ : Fin B, p b₀ ≠ 0 := by
      by_contra hall0; push Not at hall0
      linarith [Finset.sum_eq_zero (s := Finset.univ) fun b _ ↦ hall0 b]
    obtain ⟨b₀, hb₀_ne⟩ := hex
    exact ((dominantBinFraction_eq_one_iff B hp_nonneg hp_sum).mp
      (le_antisymm (dominantBinFraction_le_one B hp_nonneg hp_sum)
        ((h01 b₀).resolve_left hb₀_ne ▸ le_dominantBinFraction B p b₀)))
  · by_cases hne : b = b₀
    · rw [hne, hb₀]; simp
    · rw [hother b hne]; simp
/-- **Uniform-distribution maximum characterization**: for `2 ≤ B` and a probability vector `p`,
`normalizedSelectionEntropy B p = 1` holds iff `p` is the uniform distribution `p b = 1 / B`. -/
theorem normalizedSelectionEntropy_eq_one_iff {B : ℕ} (hB : 2 ≤ B) {p : Fin B → ℝ}
    (hp_nonneg : ∀ b, 0 ≤ p b) (hp_sum : ∑ b : Fin B, p b = 1) :
    normalizedSelectionEntropy B p = 1 ↔ ∀ b : Fin B, p b = 1 / (B : ℝ) := by
  have hB1 : (1 : ℝ) < (B : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le (by decide : 1 < 2) hB)
  have hB_pos : (0 : ℝ) < (B : ℝ) := zero_lt_one.trans hB1
  change selectionEntropy B p / Real.log (B : ℝ) = 1 ↔ _
  rw [div_eq_one_iff_eq (Real.log_pos hB1).ne']
  obtain ⟨hL, hR⟩ := sum_kl_summand_eq hB_pos hp_sum
  refine ⟨fun heq b ↦ ?_, fun hunif ↦ ?_⟩
  · by_contra hne
    have hlt := Finset.sum_lt_sum
      (fun b' (_ : b' ∈ Finset.univ) ↦ kl_summand_le hB_pos (hp_nonneg b'))
      ⟨b, Finset.mem_univ b, kl_summand_lt_of_ne hB_pos (hp_nonneg b) hne⟩
    linarith
  · have hsum0 : (∑ b : Fin B,
        ((if 0 < p b then -(p b * Real.log (p b)) else 0) - p b * Real.log (B : ℝ))) = 0 :=
      Finset.sum_eq_zero fun b _ ↦ by
        rw [hunif b]; split_ifs with hpos
        · rw [one_div, Real.log_inv]; ring
        · exfalso; exact hpos (by positivity)
    linarith

/-- Concentration-to-entropy lower bound: if every bin probability satisfies `p b ≤ M` (`0 < M`)
and `(B : ℝ) ^ r * M ^ q < 1` (`0 < q`), then `r / q < normalizedSelectionEntropy B p`. -/
theorem lt_normalizedSelectionEntropy_of_pow_mul_pow_lt_one {B : ℕ} (hB : 2 ≤ B)
    {p : Fin B → ℝ} (hp_nonneg : ∀ b, 0 ≤ p b) (hp_sum : ∑ b : Fin B, p b = 1)
    {M : ℝ} (hM_pos : 0 < M) (hM : ∀ b, p b ≤ M) {r q : ℕ} (hq : 0 < q)
    (hpow : (B : ℝ) ^ r * M ^ q < 1) : (r : ℝ) / (q : ℝ) < normalizedSelectionEntropy B p := by
  have hlogB : 0 < Real.log (B : ℝ) :=
    Real.log_pos (by exact_mod_cast (Nat.lt_of_lt_of_le (by decide : 1 < 2) hB))
  have hsel_ge : -Real.log M ≤ selectionEntropy B p := by
    have hsum_le : (∑ b : Fin B, if 0 < p b then p b * Real.log (p b) else 0) ≤
        ∑ b : Fin B, p b * Real.log M := Finset.sum_le_sum fun b _ ↦ by
      split_ifs with hpos
      · exact mul_le_mul_of_nonneg_left (Real.log_le_log hpos (hM b)) hpos.le
      · rw [le_antisymm (not_lt.mp hpos) (hp_nonneg b), zero_mul]
    rw [← Finset.sum_mul, hp_sum, one_mul] at hsum_le
    change -Real.log M ≤ - ∑ b : Fin B, if 0 < p b then p b * Real.log (p b) else 0; linarith
  have hpow_lt : (B : ℝ) ^ r < M⁻¹ ^ q := by
    rw [inv_pow, ← one_div]; exact (lt_div_iff₀ (pow_pos hM_pos q)).mpr hpow
  have hlog_lt := Real.log_lt_log (by positivity) hpow_lt
  rw [Real.log_pow, Real.log_pow, Real.log_inv] at hlog_lt
  change (r : ℝ) / (q : ℝ) < selectionEntropy B p / Real.log (B : ℝ)
  rw [div_lt_div_iff₀ (Nat.cast_pos.mpr hq) hlogB]; nlinarith

/-! ### 3. Ordered front-only classification cascade and representative metrics -/

/-- Ordered front-only behavior classification mapping `FrontMetrics` to `FrontBehaviorClass`. -/
noncomputable def classifyFrontBehavior (m : FrontMetrics) : FrontBehaviorClass :=
  if m.endpointFrac > 9 / 10 then .epc
  else if m.hNorm < 1 / 20 ∧ m.pMax > 19 / 20 ∧ m.meanBalErr < 1 / 50 then .bpc
  else if m.hNorm < 1 / 20 ∧ m.pMax > 19 / 20 then .pc
  else if m.meanRefErr < 1 / 50 ∧ m.meanTie > 1 / 2 then .arp
  else if m.meanRefErr < 1 / 50 ∧ m.meanTie < 1 / 100 ∧ m.hNorm > 17 / 20 then .grf
  else if m.hNorm > 4 / 5 then .bd
  else .mix
/-- Definitional unfolding of `classifyFrontBehavior`. -/
lemma classifyFrontBehavior_def (m : FrontMetrics) :
    classifyFrontBehavior m =
      if m.endpointFrac > 9 / 10 then .epc
      else if m.hNorm < 1 / 20 ∧ m.pMax > 19 / 20 ∧ m.meanBalErr < 1 / 50 then .bpc
      else if m.hNorm < 1 / 20 ∧ m.pMax > 19 / 20 then .pc
      else if m.meanRefErr < 1 / 50 ∧ m.meanTie > 1 / 2 then .arp
      else if m.meanRefErr < 1 / 50 ∧ m.meanTie < 1 / 100 ∧ m.hNorm > 17 / 20 then .grf
      else if m.hNorm > 4 / 5 then .bd
      else .mix := rfl

/-- Intrinsic disjointness of plateau-driven reference following (`meanTie > 1 / 2`) and genuine
reference following (`meanTie < 1 / 100`). -/
theorem arp_grf_criteria_disjoint (m : FrontMetrics) :
    ¬ ((m.meanRefErr < 1 / 50 ∧ m.meanTie > 1 / 2) ∧
        (m.meanRefErr < 1 / 50 ∧ m.meanTie < 1 / 100 ∧ m.hNorm > 17 / 20)) := by
  rintro ⟨⟨_, htie1⟩, ⟨_, htie2, _⟩⟩; linarith
/-- Characterization of endpoint-collapse classification (`.epc`). -/
theorem classifyFrontBehavior_eq_epc_iff (m : FrontMetrics) :
    classifyFrontBehavior m = .epc ↔ m.endpointFrac > 9 / 10 := by
  rw [classifyFrontBehavior_def]; split_ifs <;> simp_all
/-- Characterization of balanced-point-collapse classification (`.bpc`). -/
theorem classifyFrontBehavior_eq_bpc_iff (m : FrontMetrics) :
    classifyFrontBehavior m = .bpc ↔
      m.endpointFrac ≤ 9 / 10 ∧ m.hNorm < 1 / 20 ∧ m.pMax > 19 / 20 ∧ m.meanBalErr < 1 / 50 := by
  rw [classifyFrontBehavior_def]; split_ifs with h1 h2
  · exact ⟨fun h ↦ (by cases h), fun ⟨hle, _⟩ ↦ absurd h1 (not_lt.mpr hle)⟩
  · exact ⟨fun _ ↦ ⟨not_lt.mp h1, h2⟩, fun _ ↦ rfl⟩
  all_goals exact ⟨fun h ↦ (by cases h), fun ⟨_, hh, hp, hb⟩ ↦ h2 ⟨hh, hp, hb⟩⟩
/-- Characterization of general point-collapse classification (`.pc`). -/
theorem classifyFrontBehavior_eq_pc_iff (m : FrontMetrics) :
    classifyFrontBehavior m = .pc ↔
      m.endpointFrac ≤ 9 / 10 ∧ m.hNorm < 1 / 20 ∧ m.pMax > 19 / 20 ∧ 1 / 50 ≤ m.meanBalErr := by
  rw [classifyFrontBehavior_def]; split_ifs with h1 h2 h3
  · exact ⟨fun h ↦ (by cases h), fun ⟨hle, _⟩ ↦ absurd h1 (not_lt.mpr hle)⟩
  · exact ⟨fun h ↦ (by cases h), fun ⟨_, _, _, hge⟩ ↦ absurd h2.2.2 (not_lt.mpr hge)⟩
  · exact ⟨fun _ ↦ ⟨not_lt.mp h1, h3.1, h3.2, not_lt.mp fun hb ↦ h2 ⟨h3.1, h3.2, hb⟩⟩,
      fun _ ↦ rfl⟩
  all_goals exact ⟨fun h ↦ (by cases h), fun ⟨_, hh, hp, _⟩ ↦ h3 ⟨hh, hp⟩⟩
/-- Characterization of apparent reference-following plateau classification (`.arp`). -/
theorem classifyFrontBehavior_eq_arp_iff (m : FrontMetrics) :
    classifyFrontBehavior m = .arp ↔
      m.endpointFrac ≤ 9 / 10 ∧ ¬ (m.hNorm < 1 / 20 ∧ m.pMax > 19 / 20) ∧
        m.meanRefErr < 1 / 50 ∧ m.meanTie > 1 / 2 := by
  rw [classifyFrontBehavior_def]; split_ifs with h1 h2 h3 h4
  · exact ⟨fun h ↦ (by cases h), fun ⟨hle, _⟩ ↦ absurd h1 (not_lt.mpr hle)⟩
  · exact ⟨fun h ↦ (by cases h), fun ⟨_, hnpc, _⟩ ↦ hnpc ⟨h2.1, h2.2.1⟩⟩
  · exact ⟨fun h ↦ (by cases h), fun ⟨_, hnpc, _⟩ ↦ hnpc h3⟩
  · exact ⟨fun _ ↦ ⟨not_lt.mp h1, h3, h4⟩, fun _ ↦ rfl⟩
  all_goals exact ⟨fun h ↦ (by cases h), fun ⟨_, _, hr, ht⟩ ↦ h4 ⟨hr, ht⟩⟩
/-- Characterization of genuine reference-following classification (`.grf`), simplified using
disjointness from both point collapse and `.arp`. -/
theorem classifyFrontBehavior_eq_grf_iff (m : FrontMetrics) :
    classifyFrontBehavior m = .grf ↔
      m.endpointFrac ≤ 9 / 10 ∧ m.meanRefErr < 1 / 50 ∧
        m.meanTie < 1 / 100 ∧ m.hNorm > 17 / 20 := by
  rw [classifyFrontBehavior_def]; split_ifs with h1 h2 h3 h4 h5
  · exact ⟨fun h ↦ (by cases h), fun ⟨hle, _⟩ ↦ absurd h1 (not_lt.mpr hle)⟩
  · exact ⟨fun h ↦ (by cases h), fun ⟨_, _, _, hh⟩ ↦ by linarith [h2.1]⟩
  · exact ⟨fun h ↦ (by cases h), fun ⟨_, _, _, hh⟩ ↦ by linarith [h3.1]⟩
  · exact ⟨fun h ↦ (by cases h), fun ⟨_, _, ht, _⟩ ↦ by linarith [h4.2]⟩
  · exact ⟨fun _ ↦ ⟨not_lt.mp h1, h5⟩, fun _ ↦ rfl⟩
  all_goals exact ⟨fun h ↦ (by cases h), fun ⟨_, hr, ht, hh⟩ ↦ h5 ⟨hr, ht, hh⟩⟩
/-- Characterization of broad front distribution classification (`.bd`). -/
theorem classifyFrontBehavior_eq_bd_iff (m : FrontMetrics) :
    classifyFrontBehavior m = .bd ↔
      m.endpointFrac ≤ 9 / 10 ∧ ¬ (m.meanRefErr < 1 / 50 ∧ m.meanTie > 1 / 2) ∧
        ¬ (m.meanRefErr < 1 / 50 ∧ m.meanTie < 1 / 100 ∧ m.hNorm > 17 / 20) ∧
        m.hNorm > 4 / 5 := by
  rw [classifyFrontBehavior_def]; split_ifs with h1 h2 h3 h4 h5 h6
  · exact ⟨fun h ↦ (by cases h), fun ⟨hle, _⟩ ↦ absurd h1 (not_lt.mpr hle)⟩
  · exact ⟨fun h ↦ (by cases h), fun ⟨_, _, _, hh⟩ ↦ by linarith [h2.1]⟩
  · exact ⟨fun h ↦ (by cases h), fun ⟨_, _, _, hh⟩ ↦ by linarith [h3.1]⟩
  · exact ⟨fun h ↦ (by cases h), fun ⟨_, hnarp, _⟩ ↦ hnarp h4⟩
  · exact ⟨fun h ↦ (by cases h), fun ⟨_, _, hngrf, _⟩ ↦ hngrf h5⟩
  · exact ⟨fun _ ↦ ⟨not_lt.mp h1, h4, h5, h6⟩, fun _ ↦ rfl⟩
  · exact ⟨fun h ↦ (by cases h), fun ⟨_, _, _, hh⟩ ↦ h6 hh⟩

/-- Representative front-only metrics for convex `C1-F1` (balanced-point collapse). -/
noncomputable def repMetricsConvexC1F1 : FrontMetrics :=
  { endpointFrac := 0, hNorm := 0, pMax := 1,
    meanBalErr := 286 / 10000000, meanRefErr := 2637 / 10000, meanTie := 1 / 10000 }
/-- Convex `C1-F1` representative metrics classify as `.bpc`. -/
theorem classifyFrontBehavior_repMetricsConvexC1F1 :
    classifyFrontBehavior repMetricsConvexC1F1 = .bpc := by
  rw [classifyFrontBehavior_eq_bpc_iff]; norm_num [repMetricsConvexC1F1]
/-- Representative front-only metrics for convex `C2-F1` (apparent reference-following plateau). -/
noncomputable def repMetricsConvexC2F1 : FrontMetrics :=
  { endpointFrac := 101 / 1000, hNorm := 9998 / 10000, pMax := 101 / 1000,
    meanBalErr := 2637 / 10000, meanRefErr := 0, meanTie := 1 }
/-- Convex `C2-F1` representative metrics classify as `.arp`. -/
theorem classifyFrontBehavior_repMetricsConvexC2F1 :
    classifyFrontBehavior repMetricsConvexC2F1 = .arp := by
  rw [classifyFrontBehavior_eq_arp_iff]; norm_num [repMetricsConvexC2F1]
/-- Representative front-only metrics for convex `C4-F6` (genuine reference following). -/
noncomputable def repMetricsConvexC4F6 : FrontMetrics :=
  { endpointFrac := 101 / 1000, hNorm := 9998 / 10000, pMax := 101 / 1000,
    meanBalErr := 2637 / 10000, meanRefErr := 0, meanTie := 1 / 10000 }
/-- Convex `C4-F6` representative metrics classify as `.grf`. -/
theorem classifyFrontBehavior_repMetricsConvexC4F6 :
    classifyFrontBehavior repMetricsConvexC4F6 = .grf := by
  rw [classifyFrontBehavior_eq_grf_iff]; norm_num [repMetricsConvexC4F6]
/-- Representative front-only metrics for convex `C3-F3` (localized or mixed behavior). -/
noncomputable def repMetricsConvexC3F3 : FrontMetrics :=
  { endpointFrac := 0, hNorm := 5920 / 10000, pMax := 313 / 1000,
    meanBalErr := 1018 / 10000, meanRefErr := 1619 / 10000, meanTie := 102 / 1000000 }
/-- Convex `C3-F3` representative metrics classify as `.mix`. -/
theorem classifyFrontBehavior_repMetricsConvexC3F3 :
    classifyFrontBehavior repMetricsConvexC3F3 = .mix := by
  rw [classifyFrontBehavior_def]; norm_num [repMetricsConvexC3F3]
/-- Representative front-only metrics for concave `C1-F2` (endpoint collapse). -/
noncomputable def repMetricsConcaveC1F2 : FrontMetrics :=
  { endpointFrac := 1, hNorm := 2973 / 10000, pMax := 566 / 1000,
    meanBalErr := 5081 / 10000, meanRefErr := 2568 / 10000, meanTie := 2 / 10000 }
/-- Concave `C1-F2` representative metrics classify as `.epc`. -/
theorem classifyFrontBehavior_repMetricsConcaveC1F2 :
    classifyFrontBehavior repMetricsConcaveC1F2 = .epc := by
  rw [classifyFrontBehavior_eq_epc_iff]; norm_num [repMetricsConcaveC1F2]

/-! ### 4. Canonical reference and front grids with identity-selection statistics -/

/-- Sampled 99-point reference grid `{0.01, 0.02, ..., 0.99}`. -/
noncomputable def sampledRefGrid : Finset ℝ :=
  (Finset.Icc (1 : ℕ) 99).image (fun k : ℕ ↦ (k : ℝ) / 100)
/-- Definitional unfolding of `sampledRefGrid`. -/
lemma sampledRefGrid_def :
    sampledRefGrid = (Finset.Icc (1 : ℕ) 99).image (fun k : ℕ ↦ (k : ℝ) / 100) := rfl
private lemma injective_div_hundred : Function.Injective (fun k : ℕ ↦ (k : ℝ) / 100) :=
  fun _ _ h ↦ Nat.cast_injective (R := ℝ) (by linarith)
/-- `sampledRefGrid` has cardinality `99`. -/
@[simp, grind =] theorem card_sampledRefGrid : sampledRefGrid.card = 99 := by
  rw [sampledRefGrid_def, Finset.card_image_of_injective _ injective_div_hundred, Nat.card_Icc]
/-- `sampledRefGrid` is nonempty. -/
theorem sampledRefGrid_nonempty : sampledRefGrid.Nonempty :=
  Finset.card_pos.mp (by rw [card_sampledRefGrid]; decide)
/-- Every sampled reference value lies strictly inside `(0, 1)`. -/
theorem sampledRefGrid_subset_Ioo : (sampledRefGrid : Set ℝ) ⊆ Set.Ioo (0 : ℝ) 1 := by
  intro lam hlam
  rcases Finset.mem_image.mp hlam with ⟨k, hk, rfl⟩
  rcases Finset.mem_Icc.mp hk with ⟨hk1, hk99⟩
  exact ⟨by linarith [show (1 : ℝ) ≤ (k : ℝ) by exact_mod_cast hk1],
    by linarith [show (k : ℝ) ≤ 99 by exact_mod_cast hk99]⟩
/-- Every sampled reference value lies in `[0, 1]`. -/
theorem sampledRefGrid_subset_Icc : (sampledRefGrid : Set ℝ) ⊆ Set.Icc (0 : ℝ) 1 := fun _ h ↦
  ⟨(sampledRefGrid_subset_Ioo h).1.le, (sampledRefGrid_subset_Ioo h).2.le⟩

/-- Sampled 10001-point uniform Pareto-front candidate grid `{0 / 10000, ..., 10000 / 10000}`. -/
noncomputable def frontCandidateGrid : Finset ℝ :=
  (Finset.range 10001).image (fun k : ℕ ↦ (k : ℝ) / 10000)
/-- Definitional unfolding of `frontCandidateGrid`. -/
lemma frontCandidateGrid_def :
    frontCandidateGrid = (Finset.range 10001).image (fun k : ℕ ↦ (k : ℝ) / 10000) := rfl
private lemma injective_div_tenThousand : Function.Injective (fun k : ℕ ↦ (k : ℝ) / 10000) :=
  fun _ _ h ↦ Nat.cast_injective (R := ℝ) (by linarith)
/-- `frontCandidateGrid` has cardinality `10001`. -/
@[simp, grind =] theorem card_frontCandidateGrid : frontCandidateGrid.card = 10001 := by
  rw [frontCandidateGrid_def, Finset.card_image_of_injective _ injective_div_tenThousand,
    Finset.card_range]
/-- `frontCandidateGrid` is nonempty. -/
theorem frontCandidateGrid_nonempty : frontCandidateGrid.Nonempty :=
  Finset.card_pos.mp (by rw [card_frontCandidateGrid]; decide)
/-- Every candidate in `frontCandidateGrid` lies in `[0, 1]`. -/
theorem frontCandidateGrid_subset_Icc : (frontCandidateGrid : Set ℝ) ⊆ Set.Icc (0 : ℝ) 1 := by
  intro x hx
  rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
  have hk_le : (k : ℝ) ≤ 10000 := by exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  exact ⟨by positivity, by linarith⟩
/-- Every sampled reference parameter `lam ∈ sampledRefGrid` belongs directly to
`frontCandidateGrid` (`k / 100 = (100 * k) / 10000`). -/
theorem sampledRefGrid_subset_frontCandidateGrid : sampledRefGrid ⊆ frontCandidateGrid := by
  intro lam hlam
  rcases Finset.mem_image.mp hlam with ⟨k, hk, rfl⟩
  rcases Finset.mem_Icc.mp hk with ⟨_, hk99⟩
  exact Finset.mem_image.mpr ⟨100 * k, Finset.mem_range.mpr (by omega), by push_cast; ring⟩
/-- Distinct grid points in `frontCandidateGrid` are separated by at least `1 / 10000`. -/
theorem one_div_tenThousand_le_abs_sub_of_mem_frontCandidateGrid {x y : ℝ}
    (hx : x ∈ frontCandidateGrid) (hy : y ∈ frontCandidateGrid) (hne : x ≠ y) :
    1 / 10000 ≤ |x - y| := by
  rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
  rcases Finset.mem_image.mp hy with ⟨k, _, rfl⟩
  rcases lt_or_gt_of_ne (fun h : j = k ↦ hne (by rw [h])) with hlt | hgt
  · have hle : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hlt
    rw [abs_of_nonpos (by linarith)]; linarith
  · have hle : (k : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hgt
    rw [abs_of_nonneg (by linarith)]; linarith

/-- Exact endpoint-selection fraction `10 / 99` (`≈ 0.101`) of identity reference selection on
`sampledRefGrid`. -/
theorem meanOver_sampledRefGrid_endpointIndicator :
    meanOver sampledRefGrid (frontEndpointIndicator endpointTol) = 10 / 99 := by
  rw [meanOver_def, card_sampledRefGrid, sampledRefGrid_def,
    Finset.sum_image (fun _ _ _ _ h ↦ injective_div_hundred h)]
  have hterm : ∀ k ∈ Finset.Icc (1 : ℕ) 99,
      frontEndpointIndicator endpointTol ((k : ℝ) / 100) =
        if k ≤ 5 ∨ 95 ≤ k then (1 : ℝ) else 0 := fun k _ ↦ by
    rw [frontEndpointIndicator_def, endpointTol_def]
    have hiff : ((k : ℝ) / 100 ≤ 1 / 20 ∨ 1 - 1 / 20 ≤ (k : ℝ) / 100) ↔ (k ≤ 5 ∨ 95 ≤ k) := by
      refine ⟨fun h ↦ h.imp (fun hL ↦ Nat.cast_le (α := ℝ).mp (by push_cast; linarith))
        (fun hR ↦ Nat.cast_le (α := ℝ).mp (by push_cast; linarith)), fun h ↦ ?_⟩
      rcases h with hL | hR
      · exact Or.inl (by linarith [show (k : ℝ) ≤ 5 by exact_mod_cast hL])
      · exact Or.inr (by linarith [show (95 : ℝ) ≤ (k : ℝ) by exact_mod_cast hR])
    by_cases h2 : k ≤ 5 ∨ 95 ≤ k
    · simp only [hiff.mpr h2, h2, ↓reduceIte]
    · simp only [mt hiff.mp h2, h2, ↓reduceIte]
  rw [Finset.sum_congr rfl hterm]
  have hsum : (∑ k ∈ Finset.Icc (1 : ℕ) 99, if k ≤ 5 ∨ 95 ≤ k then (1 : ℝ) else 0) =
      (((Finset.Icc (1 : ℕ) 99).filter fun k ↦ k ≤ 5 ∨ 95 ≤ k).card : ℝ) := by
    rw [Finset.card_filter, Nat.cast_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> simp
  have hcard10 : ((Finset.Icc (1 : ℕ) 99).filter fun k ↦ k ≤ 5 ∨ 95 ≤ k).card = 10 := by decide
  rw [hsum, hcard10]; norm_num

private lemma val_frontBin_numBins_div_hundred {k : ℕ} (hk : k ∈ Finset.Icc (1 : ℕ) 99) :
    (frontBin numBins ((k : ℝ) / 100)).val = k / 10 := by
  rcases Finset.mem_Icc.mp hk with ⟨_, hk99⟩
  rw [val_frontBin, numBins_def, max_eq_right (by positivity)]; push_cast
  have hmul : (k : ℝ) / 100 * 10 = (k : ℝ) / 10 := by ring
  have hk_eq : (k : ℝ) = 10 * ((k / 10 : ℕ) : ℝ) + ((k % 10 : ℕ) : ℝ) := by
    exact_mod_cast (Nat.div_add_mod k 10).symm
  have hmod' : ((k % 10 : ℕ) : ℝ) < 10 := by exact_mod_cast Nat.mod_lt k (by decide)
  have hmod0 : (0 : ℝ) ≤ ((k % 10 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hfl : ⌊(k : ℝ) / 10⌋₊ = k / 10 :=
    (Nat.floor_eq_iff (by positivity)).mpr ⟨by linarith, by linarith⟩
  rw [hmul, hfl]; exact min_eq_right (by omega)

/-- Exact empirical histogram distribution of `id` on `sampledRefGrid` across `numBins = 10`: bin
`0` has mass `9 / 99` and bins `1..9` each have mass `10 / 99`. -/
theorem empiricalBinDist_sampledRefGrid_id (b : Fin numBins) :
    empiricalBinDist numBins sampledRefGrid id b =
      if b.val = 0 then 9 / 99 else 10 / 99 := by
  rw [empiricalBinDist_def, card_sampledRefGrid]; dsimp only [id]
  have hcard : (sampledRefGrid.filter fun x ↦ frontBin numBins x = b).card =
      ((Finset.Icc (1 : ℕ) 99).filter fun k ↦ k / 10 = b.val).card := by
    rw [sampledRefGrid_def, Finset.filter_image,
      Finset.card_image_of_injective _ injective_div_hundred]
    exact congrArg Finset.card (Finset.filter_congr fun k hk ↦ by
      rw [Fin.ext_iff, val_frontBin_numBins_div_hundred hk])
  rw [hcard]; split_ifs with hb
  · have hset : ((Finset.Icc (1 : ℕ) 99).filter fun k ↦ k / 10 = b.val) = Finset.Icc 1 9 := by
      ext k; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
    rw [hset, Nat.card_Icc]; norm_num
  · have hlt : b.val < 10 := b.isLt
    have hset : ((Finset.Icc (1 : ℕ) 99).filter fun k ↦ k / 10 = b.val) =
        Finset.Icc (10 * b.val) (10 * b.val + 9) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
    have hc10 : (Finset.Icc (10 * b.val) (10 * b.val + 9)).card = 10 := by rw [Nat.card_Icc]; omega
    rw [hset, hc10]; norm_num
/-- Every bin of `empiricalBinDist numBins sampledRefGrid id` is bounded above by `10 / 99`. -/
theorem empiricalBinDist_sampledRefGrid_id_le (b : Fin numBins) :
    empiricalBinDist numBins sampledRefGrid id b ≤ 10 / 99 := by
  rw [empiricalBinDist_sampledRefGrid_id]; split_ifs <;> norm_num
/-- Exact dominant-bin fraction `10 / 99` (`≈ 0.101`) of `id` on `sampledRefGrid`. -/
theorem dominantBinFraction_sampledRefGrid_id :
    dominantBinFraction numBins (empiricalBinDist numBins sampledRefGrid id) = 10 / 99 := by
  refine le_antisymm
    ((dominantBinFraction_le_iff numBins).mpr empiricalBinDist_sampledRefGrid_id_le) ?_
  have hb1 : empiricalBinDist numBins sampledRefGrid id ⟨1, by decide⟩ = 10 / 99 := by
    rw [empiricalBinDist_sampledRefGrid_id]; norm_num
  exact hb1 ▸ le_dominantBinFraction numBins _ ⟨1, by decide⟩
private lemma bernoulli_ninetyNine_div_hundred : (4 / 5 : ℝ) ≤ (99 / 100 : ℝ) ^ 20 := by
  have hind : ∀ n : ℕ, 1 - (n : ℝ) * (1 / 100) ≤ (99 / 100 : ℝ) ^ n := fun n ↦ by
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [pow_succ, Nat.cast_add, Nat.cast_one]
      nlinarith [mul_le_mul_of_nonneg_right ih (by norm_num : (0 : ℝ) ≤ 99 / 100)]
  linarith [hind 20]
/-- Symbolic normalized selection entropy bound `17 / 20 < H_norm` (`0.85 < H_norm`) for identity
reference selection on `sampledRefGrid`, proved algebraically via Bernoulli's inequality. -/
theorem normalizedSelectionEntropy_sampledRefGrid_id_gt :
    17 / 20 < normalizedSelectionEntropy numBins (empiricalBinDist numBins sampledRefGrid id) := by
  have hpow : (numBins : ℝ) ^ 17 * (10 / 99 : ℝ) ^ 20 < 1 := by
    rw [numBins_def]
    have h17 : (10 : ℝ) ^ 17 < (10 : ℝ) ^ 20 * (99 / 100 : ℝ) ^ 20 := by
      linarith [bernoulli_ninetyNine_div_hundred]
    have hmul := mul_lt_mul_of_pos_right h17 (by positivity : (0 : ℝ) < (10 / 99 : ℝ) ^ 20)
    have hcancel : (10 : ℝ) ^ 20 * (99 / 100 : ℝ) ^ 20 * (10 / 99 : ℝ) ^ 20 = 1 := by
      rw [← mul_pow, ← mul_pow]; norm_num
    linarith
  simpa using lt_normalizedSelectionEntropy_of_pow_mul_pow_lt_one two_le_numBins
    (empiricalBinDist_nonneg numBins sampledRefGrid id)
    (sum_empiricalBinDist numBins sampledRefGrid_nonempty id)
    (by norm_num : (0 : ℝ) < 10 / 99) empiricalBinDist_sampledRefGrid_id_le (by decide) hpow

/-! ### 5. Aggregated front metrics and front-selection mechanism theorems -/

/-- `frontCriteria g` is globally injective since its first coordinate is the identity. -/
theorem frontCriteria_injective (g : ℝ → ℝ) : Function.Injective (frontCriteria g) :=
  fun _ _ h ↦ by simpa only [frontCriteria_zero] using congr_fun h 0

/-- Aggregated `FrontMetrics` record computed over a finite reference grid `Λ` from selected front
coordinates `sel`, tie fractions `tie`, and front balanced point `c₁Bal`. -/
noncomputable def aggregateFrontMetrics (Λ : Finset ℝ) (c₁Bal : ℝ) (sel tie : ℝ → ℝ) :
    FrontMetrics :=
  { endpointFrac := meanOver Λ (fun lam ↦ frontEndpointIndicator endpointTol (sel lam))
    hNorm := normalizedSelectionEntropy numBins (empiricalBinDist numBins Λ sel)
    pMax := dominantBinFraction numBins (empiricalBinDist numBins Λ sel)
    meanBalErr := meanOver Λ (fun lam ↦ balancedError (sel lam) c₁Bal)
    meanRefErr := meanOver Λ (fun lam ↦ frontRefError (sel lam) lam)
    meanTie := meanOver Λ tie }

/-- Predicate recording that `sel` and `tie` evaluate tie-broken optima and tie fractions on
`frontCandidateGrid` across `sampledRefGrid` for rule-strength family `R` at tolerance `ε_f`. -/
def IsFrontSelectionRun (g : ℝ → ℝ) (R : ℝ → ℝ → OutputClass → ℝ) (ε_f : ℝ)
    (sel tie : ℝ → ℝ) : Prop :=
  ∀ lam ∈ sampledRefGrid, ∃ hval : (validCandidates frontCandidateGrid (R lam)).Nonempty,
    IsTieBrokenOptimum frontCandidateGrid (R lam) hval ε_f
      (frontCriteria g) (frontCriteria g lam) (sel lam) ∧
    tie lam = tieFraction frontCandidateGrid (R lam) hval ε_f
/-- Definitional unfolding of `IsFrontSelectionRun`. -/
lemma isFrontSelectionRun_def (g : ℝ → ℝ) (R : ℝ → ℝ → OutputClass → ℝ) (ε_f : ℝ)
    (sel tie : ℝ → ℝ) :
    IsFrontSelectionRun g R ε_f sel tie =
      (∀ lam ∈ sampledRefGrid, ∃ hval : (validCandidates frontCandidateGrid (R lam)).Nonempty,
        IsTieBrokenOptimum frontCandidateGrid (R lam) hval ε_f
          (frontCriteria g) (frontCriteria g lam) (sel lam) ∧
        tie lam = tieFraction frontCandidateGrid (R lam) hval ε_f) := rfl
/-- Characterization of `IsFrontSelectionRun`. -/
@[simp, grind =] lemma isFrontSelectionRun_iff {g : ℝ → ℝ} {R : ℝ → ℝ → OutputClass → ℝ} {ε_f : ℝ}
    {sel tie : ℝ → ℝ} :
    IsFrontSelectionRun g R ε_f sel tie ↔
      ∀ lam ∈ sampledRefGrid, ∃ hval : (validCandidates frontCandidateGrid (R lam)).Nonempty,
        IsTieBrokenOptimum frontCandidateGrid (R lam) hval ε_f
          (frontCriteria g) (frontCriteria g lam) (sel lam) ∧
        tie lam = tieFraction frontCandidateGrid (R lam) hval ε_f := Iff.rfl

private lemma aggregateFrontMetrics_of_eq_id {c₁Bal : ℝ} {sel tie : ℝ → ℝ}
    (hsel : ∀ lam ∈ sampledRefGrid, sel lam = lam) :
    (aggregateFrontMetrics sampledRefGrid c₁Bal sel tie).endpointFrac = 10 / 99 ∧
      (aggregateFrontMetrics sampledRefGrid c₁Bal sel tie).pMax = 10 / 99 ∧
      17 / 20 < (aggregateFrontMetrics sampledRefGrid c₁Bal sel tie).hNorm ∧
      (aggregateFrontMetrics sampledRefGrid c₁Bal sel tie).meanRefErr = 0 := by
  have hp_eq : empiricalBinDist numBins sampledRefGrid sel =
      empiricalBinDist numBins sampledRefGrid id := funext (empiricalBinDist_congr numBins hsel)
  have hsum : (∑ lam ∈ sampledRefGrid, frontEndpointIndicator endpointTol (sel lam)) =
      ∑ lam ∈ sampledRefGrid, frontEndpointIndicator endpointTol lam :=
    Finset.sum_congr rfl fun lam hlam ↦ by rw [hsel lam hlam]
  refine ⟨by change meanOver sampledRefGrid _ = _
             rw [meanOver_def, hsum, ← meanOver_def, meanOver_sampledRefGrid_endpointIndicator],
    by dsimp only [aggregateFrontMetrics]; rw [hp_eq]; exact dominantBinFraction_sampledRefGrid_id,
    by dsimp only [aggregateFrontMetrics]; rw [hp_eq]
       exact normalizedSelectionEntropy_sampledRefGrid_id_gt,
    by change meanOver sampledRefGrid (fun lam ↦ frontRefError (sel lam) lam) = 0
       rw [meanOver_def, Finset.sum_eq_zero fun lam hlam ↦ by
         rw [hsel lam hlam, frontRefError_self], zero_div]⟩

/-! #### Mechanism 1: Apparent reference-following plateau (`.arp`) -/

/-- Under explicit-rules-only inference (`useImplicit = false`) where all rules have nonnegative
activations and at least one positive activation at every candidate in `A`, all of `A` is valid. -/
theorem validCandidates_eq_of_singleConsequent_explicit {Z : Type*} {A : Finset Z}
    {m : (Fin 2 → ℝ) → Fin 2 → OutputClass → ℝ} {rules : List (FuzzyRule 2)} {c : Z → Fin 2 → ℝ}
    (hnonneg : ∀ z ∈ A, ∀ r ∈ rules, 0 ≤ r.activation (c z))
    (hpos : ∀ z ∈ A, ∃ r ∈ rules, 0 < r.activation (c z)) :
    validCandidates A (fun z ↦ accumulatedStrength false m rules (c z)) = A := by
  ext z; rw [mem_validCandidates_iff, and_iff_left_iff_imp]
  exact fun hz ↦ (totalStrength_accumulatedStrength_false_pos_iff m (hnonneg z hz)).mpr (hpos z hz)

/-- Pointwise single-consequent plateau theorem on `frontCandidateGrid`: for any front `g`,
explicit-rules-only single-consequent rule base (`useImplicit = false`), `0 ≤ ε_f`, and
`lam ∈ sampledRefGrid`, `tieFraction = 1` and `lam` is the unique tie-broken optimum. -/
theorem singleConsequent_front_tieFraction_and_unique_opt (g : ℝ → ℝ)
    (m : (Fin 2 → ℝ) → Fin 2 → OutputClass → ℝ) {rules : List (FuzzyRule 2)} {k : OutputClass}
    (hcons : ∀ r ∈ rules, r.consequent = k)
    (hnonneg : ∀ c₁ ∈ frontCandidateGrid, ∀ r ∈ rules, 0 ≤ r.activation (frontCriteria g c₁))
    (hpos : ∀ c₁ ∈ frontCandidateGrid, ∃ r ∈ rules, 0 < r.activation (frontCriteria g c₁))
    {lam : ℝ} (hlam : lam ∈ sampledRefGrid) {ε_f : ℝ} (hε : 0 ≤ ε_f) :
    let R := fun c₁ ↦ accumulatedStrength false m rules (frontCriteria g c₁)
    have hval : (validCandidates frontCandidateGrid R).Nonempty := by
      dsimp only [R]; rw [validCandidates_eq_of_singleConsequent_explicit (m := m) hnonneg hpos]
      exact frontCandidateGrid_nonempty
    tieFraction frontCandidateGrid R hval ε_f = 1 ∧
      ∀ c₁Opt, IsTieBrokenOptimum frontCandidateGrid R hval ε_f
        (frontCriteria g) (frontCriteria g lam) c₁Opt ↔ c₁Opt = lam := by
  intro R hval
  have hval_eq := validCandidates_eq_of_singleConsequent_explicit (m := m) hnonneg hpos
  have hsingle : ∀ c₁ ∈ validCandidates frontCandidateGrid R,
      IsSingleConsequentActive k (R c₁) := fun c₁ hc₁ ↦ by
    rw [hval_eq] at hc₁
    exact isSingleConsequentActive_of_exists_pos_activation m hcons (hnonneg c₁ hc₁) (hpos c₁ hc₁)
  have hlam_mem : lam ∈ tiedMinimizers frontCandidateGrid R hval ε_f := by
    rw [tiedMinimizers_eq_validCandidates_of_singleConsequent hval hsingle hε, hval_eq]
    exact sampledRefGrid_subset_frontCandidateGrid hlam
  refine ⟨tieFraction_eq_one_of_singleConsequent hval hsingle hε, fun c₁Opt ↦
    ⟨fun hOpt ↦ hOpt.eq_of_injOn hlam_mem rfl (frontCriteria_injective g).injOn, fun hEq ↦ ?_⟩⟩
  rw [hEq, isTieBrokenOptimum_iff]
  exact ⟨hlam_mem, fun z _ ↦ (refDistSq_eq_zero_iff.mpr rfl).trans_le (refDistSq_nonneg _ _ z)⟩

/-- **Mechanism Theorem 1 (`ARP` — Apparent Reference-Following Plateau)**: on any front `g`,
any explicit-rules-only single-consequent rule family with nonnegative activations positive on
`frontCandidateGrid` yields `meanRefErr = 0`, `meanTie = 1`, `endpointFrac = 10 / 99`,
`pMax = 10 / 99`, and behavior class `.arp`. -/
theorem classifyFrontBehavior_arp_of_singleConsequent (g : ℝ → ℝ) (c₁Bal : ℝ)
    (m : ℝ → (Fin 2 → ℝ) → Fin 2 → OutputClass → ℝ) (rules : ℝ → List (FuzzyRule 2))
    (k : OutputClass) (hcons : ∀ lam ∈ sampledRefGrid, ∀ r ∈ rules lam, r.consequent = k)
    (hnonneg : ∀ lam ∈ sampledRefGrid, ∀ c₁ ∈ frontCandidateGrid,
      ∀ r ∈ rules lam, 0 ≤ r.activation (frontCriteria g c₁))
    (hpos : ∀ lam ∈ sampledRefGrid, ∀ c₁ ∈ frontCandidateGrid,
      ∃ r ∈ rules lam, 0 < r.activation (frontCriteria g c₁))
    {ε_f : ℝ} (hε : 0 ≤ ε_f) {sel tie : ℝ → ℝ}
    (hrun : IsFrontSelectionRun g (fun lam c₁ ↦ accumulatedStrength false (m lam) (rules lam)
      (frontCriteria g c₁)) ε_f sel tie) :
    let M := aggregateFrontMetrics sampledRefGrid c₁Bal sel tie
    M.meanRefErr = 0 ∧ M.meanTie = 1 ∧ M.endpointFrac = 10 / 99 ∧ M.pMax = 10 / 99 ∧
      classifyFrontBehavior M = .arp := by
  intro M
  have hsel_eq : ∀ lam ∈ sampledRefGrid, sel lam = lam := fun lam hlam ↦
    ((singleConsequent_front_tieFraction_and_unique_opt g (m lam) (hcons lam hlam)
      (hnonneg lam hlam) (hpos lam hlam) hlam hε).2 (sel lam)).mp (hrun lam hlam).choose_spec.1
  have htie_eq : ∀ lam ∈ sampledRefGrid, tie lam = 1 := fun lam hlam ↦
    (hrun lam hlam).choose_spec.2.trans (singleConsequent_front_tieFraction_and_unique_opt g
      (m lam) (hcons lam hlam) (hnonneg lam hlam) (hpos lam hlam) hlam hε).1
  obtain ⟨hend, hpmax, hhnorm, href⟩ := aggregateFrontMetrics_of_eq_id (c₁Bal := c₁Bal)
    (tie := tie) hsel_eq
  have hmtie : M.meanTie = 1 := by
    change meanOver sampledRefGrid tie = 1
    rw [meanOver_def, Finset.sum_congr rfl fun lam hlam ↦ htie_eq lam hlam, Finset.sum_const,
      nsmul_eq_mul, mul_one, div_self (Nat.cast_ne_zero.mpr sampledRefGrid_nonempty.card_pos.ne')]
  exact ⟨href, hmtie, hend, hpmax, (classifyFrontBehavior_eq_arp_iff M).mpr
    ⟨by linarith, fun ⟨hh, _⟩ ↦ by linarith, by linarith, by linarith⟩⟩
/-- Concrete single-consequent parabolic reference-neighborhood rule base (`tolerable ∧ tolerable`
mapped to a single output class `k`, modeling single-consequent rule sets under `configC2` /
`configC4`). -/
noncomputable def refPlateauRules (cStar : Fin 2 → ℝ) (k : OutputClass) : List (FuzzyRule 2) :=
  [{ consequent := k, activation := fun c ↦
       parabolicRefTolerable (cStar 0) (c 0) * parabolicRefTolerable (cStar 1) (c 1) }]
private lemma arp_refPlateauRules_of_front_mem_Icc {g : ℝ → ℝ}
    (hg : ∀ t ∈ Set.Icc (0 : ℝ) 1, g t ∈ Set.Icc (0 : ℝ) 1) (c₁Bal : ℝ)
    (m : ℝ → (Fin 2 → ℝ) → Fin 2 → OutputClass → ℝ) (k : OutputClass) {ε_f : ℝ} (hε : 0 ≤ ε_f) :
    ∃ sel tie : ℝ → ℝ, let M := aggregateFrontMetrics sampledRefGrid c₁Bal sel tie
      IsFrontSelectionRun g (fun lam c₁ ↦ accumulatedStrength configC4.useImplicit (m lam)
        (refPlateauRules (frontCriteria g lam) k) (frontCriteria g c₁)) ε_f sel tie ∧
      M.meanRefErr = 0 ∧ M.meanTie = 1 ∧ M.endpointFrac = 10 / 99 ∧ M.pMax = 10 / 99 ∧
      classifyFrontBehavior M = .arp := by
  have hact : ∀ lam ∈ sampledRefGrid, ∀ c₁ ∈ frontCandidateGrid,
      (∀ r ∈ refPlateauRules (frontCriteria g lam) k, 0 ≤ r.activation (frontCriteria g c₁)) ∧
        ∃ r ∈ refPlateauRules (frontCriteria g lam) k, 0 < r.activation (frontCriteria g c₁) := by
    intro lam hlam c₁ hc₁
    have hlam01 := sampledRefGrid_subset_Icc hlam
    have hc₁01 := frontCandidateGrid_subset_Icc hc₁
    have ht0 := parabolicRefTolerable_mem_Icc_three_fourths hlam01 hc₁01
    have ht1 := parabolicRefTolerable_mem_Icc_three_fourths (hg lam hlam01) (hg c₁ hc₁01)
    have hprod : 0 < parabolicRefTolerable lam c₁ * parabolicRefTolerable (g lam) (g c₁) := by
      nlinarith [ht0.1, ht1.1]
    refine ⟨fun r hr ↦ ?_, ⟨_, List.mem_singleton_self _, by simpa [refPlateauRules] using hprod⟩⟩
    rw [refPlateauRules, List.mem_singleton] at hr; rw [hr]; simpa using hprod.le
  have hcons : ∀ lam ∈ sampledRefGrid, ∀ r ∈ refPlateauRules (frontCriteria g lam) k,
      r.consequent = k := fun _ _ r hr ↦ by rw [refPlateauRules, List.mem_singleton] at hr; rw [hr]
  have hrun : IsFrontSelectionRun g (fun lam c₁ ↦ accumulatedStrength false (m lam)
      (refPlateauRules (frontCriteria g lam) k) (frontCriteria g c₁)) ε_f id (fun _ ↦ 1) := by
    intro lam hlam
    have hnn := fun c₁ hc₁ ↦ (hact lam hlam c₁ hc₁).1
    have hps := fun c₁ hc₁ ↦ (hact lam hlam c₁ hc₁).2
    have hval : (validCandidates frontCandidateGrid (fun c₁ ↦ accumulatedStrength false (m lam)
        (refPlateauRules (frontCriteria g lam) k) (frontCriteria g c₁))).Nonempty := by
      rw [validCandidates_eq_of_singleConsequent_explicit hnn hps]
      exact frontCandidateGrid_nonempty
    have hm := singleConsequent_front_tieFraction_and_unique_opt g (m lam) (hcons lam hlam)
      hnn hps hlam hε
    exact ⟨hval, (hm.2 lam).mpr rfl, hm.1.symm⟩
  exact ⟨id, fun _ ↦ 1, by simpa only [configC4_useImplicit] using hrun,
    classifyFrontBehavior_arp_of_singleConsequent g c₁Bal m
      (fun lam ↦ refPlateauRules (frontCriteria g lam) k) k hcons
      (fun l hl c hc ↦ (hact l hl c hc).1) (fun l hl c hc ↦ (hact l hl c hc).2) hε hrun⟩

/-- Concrete instantiation of apparent reference following (`.arp`) on `convexFront` for
`refPlateauRules` under `configC4`. -/
theorem arp_convexFront_refPlateauRules (m : ℝ → (Fin 2 → ℝ) → Fin 2 → OutputClass → ℝ)
    (k : OutputClass) {ε_f : ℝ} (hε : 0 ≤ ε_f) :
    ∃ sel tie : ℝ → ℝ, let M := aggregateFrontMetrics sampledRefGrid convexBalancedPoint sel tie
      IsFrontSelectionRun convexFront (fun lam c₁ ↦ accumulatedStrength configC4.useImplicit (m lam)
        (refPlateauRules (frontCriteria convexFront lam) k) (frontCriteria convexFront c₁))
        ε_f sel tie ∧
      M.meanRefErr = 0 ∧ M.meanTie = 1 ∧ M.endpointFrac = 10 / 99 ∧ M.pMax = 10 / 99 ∧
      classifyFrontBehavior M = .arp :=
  arp_refPlateauRules_of_front_mem_Icc (fun _ ht ↦ convexFront_mem_Icc ht)
    convexBalancedPoint m k hε
/-- Concrete instantiation of apparent reference following (`.arp`) on `concaveFront` for
`refPlateauRules` under `configC4`. -/
theorem arp_concaveFront_refPlateauRules (m : ℝ → (Fin 2 → ℝ) → Fin 2 → OutputClass → ℝ)
    (k : OutputClass) {ε_f : ℝ} (hε : 0 ≤ ε_f) :
    ∃ sel tie : ℝ → ℝ, let M := aggregateFrontMetrics sampledRefGrid concaveBalancedPoint sel tie
      IsFrontSelectionRun concaveFront (fun lam c₁ ↦ accumulatedStrength configC4.useImplicit
        (m lam) (refPlateauRules (frontCriteria concaveFront lam) k)
        (frontCriteria concaveFront c₁)) ε_f sel tie ∧
      M.meanRefErr = 0 ∧ M.meanTie = 1 ∧ M.endpointFrac = 10 / 99 ∧ M.pMax = 10 / 99 ∧
      classifyFrontBehavior M = .arp :=
  arp_refPlateauRules_of_front_mem_Icc (fun _ ht ↦ concaveFront_mem_Icc ht)
    concaveBalancedPoint m k hε

/-! #### Mechanism 2: Genuine reference following (`.grf`) -/

private lemma strict_min_grid_eq_and_tie {R : ℝ → OutputClass → ℝ} {z₀ : ℝ}
    (hz₀ : z₀ ∈ frontCandidateGrid)
    (hvalid : ∀ c₁ ∈ frontCandidateGrid, 0 < totalStrength (R c₁)) {ε_f : ℝ} (hε0 : 0 ≤ ε_f)
    (hstrict : ∀ c₁ ∈ frontCandidateGrid, c₁ ≠ z₀ →
      fuzzyObjective (R z₀) + ε_f < fuzzyObjective (R c₁)) :
    validCandidates frontCandidateGrid R = frontCandidateGrid ∧
      ∀ hval : (validCandidates frontCandidateGrid R).Nonempty,
        tiedMinimizers frontCandidateGrid R hval ε_f = {z₀} ∧
        tieFraction frontCandidateGrid R hval ε_f = 1 / 10001 := by
  have hval_eq : validCandidates frontCandidateGrid R = frontCandidateGrid := by
    ext c₁; rw [mem_validCandidates_iff, and_iff_left_iff_imp]; exact hvalid c₁
  refine ⟨hval_eq, fun hval ↦ ?_⟩
  have hz_val : z₀ ∈ validCandidates frontCandidateGrid R := hval_eq.symm ▸ hz₀
  have hsing := tiedMinimizers_eq_singleton_of_strict_min hval hz_val hε0
    fun c₁ hc₁ hne ↦ hstrict c₁ (validCandidates_subset _ _ hc₁) hne
  have htie := tieFraction_eq_inv_card_of_strict_min hval hz_val hε0
    fun c₁ hc₁ hne ↦ hstrict c₁ (validCandidates_subset _ _ hc₁) hne
  rw [hval_eq, card_frontCandidateGrid] at htie
  exact ⟨hsing, by norm_num [htie]⟩

private lemma isFrontSelectionRun_of_strict_min (g : ℝ → ℝ) (R : ℝ → ℝ → OutputClass → ℝ)
    (zStar : ℝ → ℝ) (hzStar : ∀ lam ∈ sampledRefGrid, zStar lam ∈ frontCandidateGrid)
    (hvalid : ∀ lam ∈ sampledRefGrid, ∀ c₁ ∈ frontCandidateGrid, 0 < totalStrength (R lam c₁))
    {ε_f : ℝ} (hε0 : 0 ≤ ε_f)
    (hstrict : ∀ lam ∈ sampledRefGrid, ∀ c₁ ∈ frontCandidateGrid, c₁ ≠ zStar lam →
      fuzzyObjective (R lam (zStar lam)) + ε_f < fuzzyObjective (R lam c₁)) :
    IsFrontSelectionRun g R ε_f zStar (fun _ ↦ 1 / 10001) := fun lam hlam ↦ by
  obtain ⟨hval_eq, hst⟩ := strict_min_grid_eq_and_tie (hzStar lam hlam) (hvalid lam hlam) hε0
    (hstrict lam hlam)
  have hval : (validCandidates frontCandidateGrid (R lam)).Nonempty :=
    hval_eq.symm ▸ frontCandidateGrid_nonempty
  obtain ⟨hsing, htie⟩ := hst hval
  refine ⟨hval, ?_, htie.symm⟩
  rw [isTieBrokenOptimum_iff, hsing]
  exact ⟨Finset.mem_singleton_self _, fun z hz ↦ by rw [Finset.mem_singleton.mp hz]⟩

/-- **Mechanism Theorem 2 (`GRF` — Genuine Reference Following)**: whenever a rule-strength family
`R` is valid across `frontCandidateGrid` and achieves a strict `ε_f`-separated minimum at `lam` for
each `lam ∈ sampledRefGrid` (`0 ≤ ε_f`), the unique tie-broken optimum is `lam`, `tieFraction =
1 / 10001 < 1 / 100`, `meanRefErr = 0`, `hNorm > 17 / 20`, `endpointFrac = 10 / 99`, and
`classifyFrontBehavior = .grf`. -/
theorem classifyFrontBehavior_grf_of_strict_min (g : ℝ → ℝ) (c₁Bal : ℝ)
    (R : ℝ → ℝ → OutputClass → ℝ)
    (hvalid : ∀ lam ∈ sampledRefGrid, ∀ c₁ ∈ frontCandidateGrid, 0 < totalStrength (R lam c₁))
    {ε_f : ℝ} (hε : 0 ≤ ε_f)
    (hstrict : ∀ lam ∈ sampledRefGrid, ∀ c₁ ∈ frontCandidateGrid, c₁ ≠ lam →
      fuzzyObjective (R lam lam) + ε_f < fuzzyObjective (R lam c₁))
    {sel tie : ℝ → ℝ} (hrun : IsFrontSelectionRun g R ε_f sel tie) :
    let M := aggregateFrontMetrics sampledRefGrid c₁Bal sel tie
    M.meanRefErr = 0 ∧ M.meanTie = 1 / 10001 ∧ 17 / 20 < M.hNorm ∧
      M.endpointFrac = 10 / 99 ∧ M.pMax = 10 / 99 ∧ classifyFrontBehavior M = .grf := by
  intro M
  have hsel_eq : ∀ lam ∈ sampledRefGrid, sel lam = lam := fun lam hlam ↦
    Finset.mem_singleton.mp <|
      ((strict_min_grid_eq_and_tie (sampledRefGrid_subset_frontCandidateGrid hlam)
        (hvalid lam hlam) hε (hstrict lam hlam)).2 (hrun lam hlam).choose).1 ▸
        (hrun lam hlam).choose_spec.1.1
  have htie_eq : ∀ lam ∈ sampledRefGrid, tie lam = 1 / 10001 := fun lam hlam ↦
    (hrun lam hlam).choose_spec.2.trans
      ((strict_min_grid_eq_and_tie (sampledRefGrid_subset_frontCandidateGrid hlam)
        (hvalid lam hlam) hε (hstrict lam hlam)).2 (hrun lam hlam).choose).2
  obtain ⟨hend, hpmax, hhnorm, href⟩ := aggregateFrontMetrics_of_eq_id (c₁Bal := c₁Bal)
    (tie := tie) hsel_eq
  have hmtie : M.meanTie = 1 / 10001 := by
    change meanOver sampledRefGrid tie = 1 / 10001
    rw [meanOver_def, Finset.sum_congr rfl fun lam hlam ↦ htie_eq lam hlam,
      Finset.sum_const, card_sampledRefGrid, nsmul_eq_mul]; norm_num
  exact ⟨href, hmtie, hhnorm, hend, hpmax,
    (classifyFrontBehavior_eq_grf_iff M).mpr ⟨by linarith, by linarith, by linarith, hhnorm⟩⟩
/-- Concrete three-class reference-based parabolic rule base (`desirable ∧ desirable → .desirable`,
`tolerable ∧ tolerable → .tolerable`, and individual criterion undesirable deviations `→
.undesirable`), corresponding to rule set F6 under `configC4`. -/
noncomputable def refThreeClassRulesF6 (cStar : Fin 2 → ℝ) : List (FuzzyRule 2) :=
  [{ consequent := .desirable, activation := fun c ↦
       parabolicRefDesirable (cStar 0) (c 0) * parabolicRefDesirable (cStar 1) (c 1) },
   { consequent := .tolerable, activation := fun c ↦
       parabolicRefTolerable (cStar 0) (c 0) * parabolicRefTolerable (cStar 1) (c 1) },
   { consequent := .undesirable, activation := fun c ↦ parabolicRefUndesirable (cStar 0) (c 0) },
   { consequent := .undesirable, activation := fun c ↦ parabolicRefUndesirable (cStar 1) (c 1) }]
private lemma front_mem_Icc_of_strictAnti {g : ℝ → ℝ} (hanti : StrictAntiOn g (Set.Icc 0 1))
    (h0 : g 0 = 1) (h1 : g 1 = 0) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    g t ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨by rcases eq_or_lt_of_le ht.2 with rfl | hlt
      · exact h1.ge
      · exact h1 ▸ (hanti ht ⟨zero_le_one, le_rfl⟩ hlt).le,
   by rcases eq_or_lt_of_le ht.1 with rfl | hlt
      · exact h0.le
      · exact h0 ▸ (hanti ⟨le_rfl, zero_le_one⟩ ht hlt).le⟩
private lemma refThreeClassRulesF6_strengths_on_front {g : ℝ → ℝ}
    (hanti : StrictAntiOn g (Set.Icc 0 1)) (h0 : g 0 = 1) (h1 : g 1 = 0)
    (m : (Fin 2 → ℝ) → Fin 2 → OutputClass → ℝ) {lam c₁ : ℝ}
    (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) (hc₁ : c₁ ∈ Set.Icc (0 : ℝ) 1) :
    let R := accumulatedStrength false m (refThreeClassRulesF6 (frontCriteria g lam))
      (frontCriteria g c₁)
    R .desirable = 0 ∧
      R .tolerable = parabolicRefTolerable lam c₁ * parabolicRefTolerable (g lam) (g c₁) ∧
      R .undesirable = parabolicRefUndesirable lam c₁ + parabolicRefUndesirable (g lam) (g c₁) ∧
      R .tolerable ∈ Set.Icc (9 / 16) 1 ∧ R .undesirable ∈ Set.Icc 0 1 := by
  intro R; have hlam01 : lam ∈ Set.Icc (0 : ℝ) 1 := ⟨hlam.1.le, hlam.2.le⟩
  have hglam_Ioo : g lam ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨h1 ▸ hanti hlam01 ⟨zero_le_one, le_rfl⟩ hlam.2,
     h0 ▸ hanti ⟨le_rfl, zero_le_one⟩ hlam01 hlam.1⟩
  have hgc₁_Icc := front_mem_Icc_of_strictAnti hanti h0 h1 hc₁
  have hd : R .desirable = 0 := by
    simp only [R, accumulatedStrength_false, refThreeClassRulesF6, explicitStrength_cons,
      explicitStrength_nil, frontCriteria_zero, frontCriteria_one, reduceCtorEq, ↓reduceIte,
      add_zero]
    by_cases hlt : c₁ < lam
    · rw [parabolicRefDesirable_def (g lam) (g c₁), ite_eq_right_iff.mpr fun h ↦ absurd h
        (not_lt_of_gt (hanti hc₁ hlam01 hlt)), mul_zero]
    · rw [parabolicRefDesirable_def lam c₁, ite_eq_right_iff.mpr fun h ↦ absurd h hlt, zero_mul]
  have ht : R .tolerable = parabolicRefTolerable lam c₁ * parabolicRefTolerable (g lam) (g c₁) := by
    simp [R, refThreeClassRulesF6]
  have hu : R .undesirable =
      parabolicRefUndesirable lam c₁ + parabolicRefUndesirable (g lam) (g c₁) := by
    simp [R, refThreeClassRulesF6]
  have ht0 := parabolicRefTolerable_mem_Icc_three_fourths hlam01 hc₁
  have ht1 := parabolicRefTolerable_mem_Icc_three_fourths ⟨hglam_Ioo.1.le, hglam_Ioo.2.le⟩ hgc₁_Icc
  have hu_Icc : R .undesirable ∈ Set.Icc 0 1 := by
    rw [hu]; rcases lt_trichotomy c₁ lam with hlt | rfl | hgt
    · rw [parabolicRefUndesirable_def lam c₁,
        ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt_of_gt hlt), zero_add]
      exact parabolicRefUndesirable_mem_Icc hglam_Ioo hgc₁_Icc
    · simp [parabolicRefUndesirable_def]
    · rw [parabolicRefUndesirable_def (g lam) (g c₁),
        ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt_of_gt (hanti hlam01 hc₁ hgt)), add_zero]
      exact parabolicRefUndesirable_mem_Icc hlam hc₁
  exact ⟨hd, ht, hu, ⟨by rw [ht]; nlinarith [ht0.1, ht1.1],
    by rw [ht]; nlinarith [ht0.1, ht0.2, ht1.2]⟩, hu_Icc⟩
private lemma grf_refThreeClassRulesF6_of_lipschitz_lower {g : ℝ → ℝ}
    (hanti : StrictAntiOn g (Set.Icc 0 1)) (h0 : g 0 = 1) (h1 : g 1 = 0)
    {L : ℝ} (hL_pos : 0 < L) (hL_le : L ≤ 1)
    (hlip : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, x < y → L * (y - x) ≤ g x - g y)
    (c₁Bal : ℝ) (m : ℝ → (Fin 2 → ℝ) → Fin 2 → OutputClass → ℝ)
    {ε_f : ℝ} (hε0 : 0 ≤ ε_f) (hε_lt : ε_f < (L / 10000) ^ 2 / 4) :
    ∃ sel tie : ℝ → ℝ, let M := aggregateFrontMetrics sampledRefGrid c₁Bal sel tie
      IsFrontSelectionRun g (fun lam c₁ ↦ accumulatedStrength configC4.useImplicit (m lam)
        (refThreeClassRulesF6 (frontCriteria g lam)) (frontCriteria g c₁)) ε_f sel tie ∧
      M.meanRefErr = 0 ∧ M.meanTie = 1 / 10001 ∧ 17 / 20 < M.hNorm ∧
      M.endpointFrac = 10 / 99 ∧ M.pMax = 10 / 99 ∧ classifyFrontBehavior M = .grf := by
  let R : ℝ → ℝ → OutputClass → ℝ := fun lam c₁ ↦
    accumulatedStrength false (m lam) (refThreeClassRulesF6 (frontCriteria g lam))
      (frontCriteria g c₁)
  have hvalid : ∀ lam ∈ sampledRefGrid, ∀ c₁ ∈ frontCandidateGrid,
      0 < totalStrength (R lam c₁) := fun lam hlam c₁ hc₁ ↦ by
    obtain ⟨_, _, _, ht_Icc, hu_Icc⟩ := refThreeClassRulesF6_strengths_on_front hanti h0 h1
      (m lam) (sampledRefGrid_subset_Ioo hlam) (frontCandidateGrid_subset_Icc hc₁)
    dsimp only [R]; rw [totalStrength_def]; linarith [ht_Icc.1, hu_Icc.1]
  have hstrict : ∀ lam ∈ sampledRefGrid, ∀ c₁ ∈ frontCandidateGrid, c₁ ≠ lam →
      fuzzyObjective (R lam lam) + ε_f < fuzzyObjective (R lam c₁) := by
    intro lam hlam c₁ hc₁ hne
    have hlam_Ioo := sampledRefGrid_subset_Ioo hlam
    have hlam01 := sampledRefGrid_subset_Icc hlam
    have hc₁01 := frontCandidateGrid_subset_Icc hc₁
    obtain ⟨hd0, ht0, hu0, _, _⟩ := refThreeClassRulesF6_strengths_on_front hanti h0 h1
      (m lam) hlam_Ioo hlam01
    have htot0 := hvalid lam hlam lam (sampledRefGrid_subset_frontCandidateGrid hlam)
    have hobj0 : fuzzyObjective (R lam lam) = 1 / 2 := by
      rw [fuzzyObjective_eq_half_tolerable_add_undesirable htot0.ne', totalStrength_def]
      dsimp only [R]; rw [hd0, ht0, hu0, parabolicRefTolerable_self, parabolicRefTolerable_self]
      simp [parabolicRefUndesirable_def]
    obtain ⟨hdc, _, huc, htc_Icc, huc_Icc⟩ := refThreeClassRulesF6_strengths_on_front hanti h0 h1
      (m lam) hlam_Ioo hc₁01
    have htotc := hvalid lam hlam c₁ hc₁
    have hsep := one_div_tenThousand_le_abs_sub_of_mem_frontCandidateGrid hc₁
      (sampledRefGrid_subset_frontCandidateGrid hlam) hne
    have hu_ge : (L / 10000) ^ 2 ≤ R lam c₁ .undesirable := by
      dsimp only [R]; rw [huc]; rcases lt_or_gt_of_ne hne with hlt | hgt
      · rw [abs_of_nonpos (by linarith)] at hsep
        have hgap : L / 10000 ≤ g c₁ - g lam := by nlinarith [hlip c₁ hc₁01 lam hlam01 hlt]
        have hglam_Ioo : g lam ∈ Set.Ioo (0 : ℝ) 1 :=
          ⟨h1 ▸ hanti hlam01 ⟨zero_le_one, le_rfl⟩ hlam_Ioo.2,
           h0 ▸ hanti ⟨le_rfl, zero_le_one⟩ hlam01 hlam_Ioo.1⟩
        have hquot : L / 10000 ≤ (g c₁ - g lam) / (1 - g lam) := by
          rw [le_div_iff₀ (by linarith [hglam_Ioo.2])]; nlinarith [hglam_Ioo.1]
        have hsq := pow_le_pow_left₀ (by positivity) hquot 2
        have hgt_g : g lam < g c₁ := by linarith [div_pos hL_pos (by norm_num : (0 : ℝ) < 10000)]
        rw [parabolicRefUndesirable_def (g lam) (g c₁),
          ite_eq_left_iff.mpr fun h ↦ absurd hgt_g h]
        linarith [parabolicRefUndesirable_nonneg lam c₁]
      · rw [abs_of_nonneg (by linarith)] at hsep
        have hquot : L / 10000 ≤ (c₁ - lam) / (1 - lam) := by
          rw [le_div_iff₀ (by linarith [hlam_Ioo.2])]; nlinarith [hlam_Ioo.1]
        have hsq := pow_le_pow_left₀ (by positivity) hquot 2
        rw [parabolicRefUndesirable_def lam c₁, ite_eq_left_iff.mpr fun h ↦ absurd hgt h]
        linarith [parabolicRefUndesirable_nonneg (g lam) (g c₁)]
    have hobj_ge : 1 / 2 + (L / 10000) ^ 2 / 4 ≤ fuzzyObjective (R lam c₁) := by
      rw [fuzzyObjective_eq_half_tolerable_add_undesirable htotc.ne', totalStrength_def]
      dsimp only [R] at hu_ge ⊢
      rw [hdc, zero_add, le_div_iff₀ (by linarith [htc_Icc.1, huc_Icc.1])]
      nlinarith [htc_Icc.2, huc_Icc.2, hu_ge]
    linarith
  have hrun := isFrontSelectionRun_of_strict_min g R id
    (fun _ hlam ↦ sampledRefGrid_subset_frontCandidateGrid hlam) hvalid hε0 hstrict
  exact ⟨id, fun _ ↦ 1 / 10001, by simpa only [configC4_useImplicit] using hrun,
    classifyFrontBehavior_grf_of_strict_min g c₁Bal R hvalid hε0 hstrict hrun⟩

/-- Concrete genuine reference following (`.grf`) on `convexFront` for `configC4` with
`refThreeClassRulesF6` across all tolerances `ε_f ∈ [0, tieTol]`. -/
theorem grf_convexFront_refThreeClassRulesF6
    (m : ℝ → (Fin 2 → ℝ) → Fin 2 → OutputClass → ℝ) {ε_f : ℝ} (hε : ε_f ∈ Set.Icc 0 tieTol) :
    ∃ sel tie : ℝ → ℝ, let M := aggregateFrontMetrics sampledRefGrid convexBalancedPoint sel tie
      IsFrontSelectionRun convexFront (fun lam c₁ ↦ accumulatedStrength configC4.useImplicit (m lam)
        (refThreeClassRulesF6 (frontCriteria convexFront lam)) (frontCriteria convexFront c₁))
        ε_f sel tie ∧
      M.meanRefErr = 0 ∧ M.meanTie = 1 / 10001 ∧ 17 / 20 < M.hNorm ∧
      M.endpointFrac = 10 / 99 ∧ M.pMax = 10 / 99 ∧ classifyFrontBehavior M = .grf := by
  refine grf_refThreeClassRulesF6_of_lipschitz_lower strictAntiOn_convexFront convexFront_zero
    convexFront_one (L := 1 / 6) (by norm_num) (by norm_num) ?_ convexBalancedPoint m hε.1 ?_
  · intro x hx y hy hxy
    have hx1 : 0 < 1 + x := by linarith [hx.1]
    have hy1 : 0 < 1 + y := by linarith [hy.1]
    rw [convexFront_sub_convexFront hx1.ne' hy1.ne', le_div_iff₀ (by positivity)]
    nlinarith [hx.1, hx.2, hy.1, hy.2, sq_nonneg (1 + x), sq_nonneg (1 + y),
      show (1 + x) ^ 2 ≤ 4 by nlinarith [hx.1, hx.2],
      show (1 + y) ^ 2 ≤ 4 by nlinarith [hy.1, hy.2],
      show 3 * (1 + x) ^ 2 * (1 + y) ^ 2 ≤ 48 by
        nlinarith [sq_nonneg (1 + x), sq_nonneg (1 + y),
          show (1 + x) ^ 2 ≤ 4 by nlinarith [hx.1, hx.2],
          show (1 + y) ^ 2 ≤ 4 by nlinarith [hy.1, hy.2]]]
  · have htol := hε.2; rw [tieTol_def] at htol
    linarith [show (10 : ℝ)⁻¹ ^ 12 < ((1 / 6 : ℝ) / 10000) ^ 2 / 4 by norm_num]
/-- Concrete genuine reference following (`.grf`) on `concaveFront` for `configC4` with
`refThreeClassRulesF6` across all tolerances `ε_f ∈ [0, tieTol]`. -/
theorem grf_concaveFront_refThreeClassRulesF6
    (m : ℝ → (Fin 2 → ℝ) → Fin 2 → OutputClass → ℝ) {ε_f : ℝ} (hε : ε_f ∈ Set.Icc 0 tieTol) :
    ∃ sel tie : ℝ → ℝ, let M := aggregateFrontMetrics sampledRefGrid concaveBalancedPoint sel tie
      IsFrontSelectionRun concaveFront (fun lam c₁ ↦ accumulatedStrength configC4.useImplicit
        (m lam) (refThreeClassRulesF6 (frontCriteria concaveFront lam))
        (frontCriteria concaveFront c₁)) ε_f sel tie ∧
      M.meanRefErr = 0 ∧ M.meanTie = 1 / 10001 ∧ 17 / 20 < M.hNorm ∧
      M.endpointFrac = 10 / 99 ∧ M.pMax = 10 / 99 ∧ classifyFrontBehavior M = .grf := by
  refine grf_refThreeClassRulesF6_of_lipschitz_lower strictAntiOn_concaveFront concaveFront_zero
    concaveFront_one (L := 1 / 2) (by norm_num) (by norm_num) ?_ concaveBalancedPoint m hε.1 ?_
  · intro x hx y hy hxy; rw [concaveFront_eq, concaveFront_eq]; nlinarith [hx.1, hy.1]
  · have htol := hε.2; rw [tieTol_def] at htol
    linarith [show (10 : ℝ)⁻¹ ^ 12 < ((1 / 2 : ℝ) / 10000) ^ 2 / 4 by norm_num]

/-! #### Mechanism 3: Balanced-point collapse (`.bpc`) -/

/-- **Mechanism Theorem 3 (`BPC` — Balanced-Point Collapse)**: whenever a selection rule returns a
reference-independent non-endpoint point `cGrid ∈ (1 / 20, 19 / 20)` within `< 1 / 50` of `c₁Bal`
across `sampledRefGrid`, the aggregated metrics satisfy `endpointFrac = 0`, `pMax = 1`, `hNorm = 0`,
`meanBalErr = |cGrid - c₁Bal| < 1 / 50`, and `classifyFrontBehavior = .bpc`. -/
theorem classifyFrontBehavior_bpc_of_const_sel {cGrid c₁Bal : ℝ}
    (hcGrid : cGrid ∈ Set.Ioo (1 / 20) (19 / 20)) (hbal : |cGrid - c₁Bal| < 1 / 50)
    {sel : ℝ → ℝ} (hsel : ∀ lam ∈ sampledRefGrid, sel lam = cGrid) (tie : ℝ → ℝ) :
    let M := aggregateFrontMetrics sampledRefGrid c₁Bal sel tie
    M.endpointFrac = 0 ∧ M.pMax = 1 ∧ M.hNorm = 0 ∧ M.meanBalErr = |cGrid - c₁Bal| ∧
      M.meanBalErr < 1 / 50 ∧ classifyFrontBehavior M = .bpc := by
  intro M
  have hp_eq : empiricalBinDist numBins sampledRefGrid sel =
      empiricalBinDist numBins sampledRefGrid (fun _ ↦ cGrid) :=
    funext fun b ↦ empiricalBinDist_congr numBins hsel b
  have hend : M.endpointFrac = 0 := by
    change meanOver sampledRefGrid (fun lam ↦ frontEndpointIndicator endpointTol (sel lam)) = 0
    rw [meanOver_def, Finset.sum_eq_zero fun lam hlam ↦ by
      rw [hsel lam hlam, frontEndpointIndicator_endpointTol_eq_zero hcGrid], zero_div]
  have hpmax : M.pMax = 1 := by
    change dominantBinFraction numBins (empiricalBinDist numBins sampledRefGrid sel) = 1
    rw [hp_eq]; exact (dominantBinFraction_eq_one_iff numBins
      (empiricalBinDist_nonneg numBins sampledRefGrid (fun _ ↦ cGrid))
      (sum_empiricalBinDist numBins sampledRefGrid_nonempty (fun _ ↦ cGrid))).mpr
      ⟨frontBin numBins cGrid, empiricalBinDist_const_self numBins sampledRefGrid_nonempty cGrid,
        fun b hb ↦ empiricalBinDist_const_ne numBins sampledRefGrid cGrid hb⟩
  have hhnorm : M.hNorm = 0 := (normalizedSelectionEntropy_eq_zero_iff two_le_numBins
    (empiricalBinDist_nonneg numBins sampledRefGrid sel)
    (sum_empiricalBinDist numBins sampledRefGrid_nonempty sel)).mpr hpmax
  have hmbal : M.meanBalErr = |cGrid - c₁Bal| := by
    change meanOver sampledRefGrid (fun lam ↦ balancedError (sel lam) c₁Bal) = |cGrid - c₁Bal|
    have hsum : (∑ lam ∈ sampledRefGrid, balancedError (sel lam) c₁Bal) =
        ∑ _ ∈ sampledRefGrid, |cGrid - c₁Bal| :=
      Finset.sum_congr rfl fun lam hlam ↦ by rw [hsel lam hlam, balancedError_apply]
    rw [meanOver_def, hsum, ← meanOver_def, meanOver_const sampledRefGrid_nonempty]
  exact ⟨hend, hpmax, hhnorm, hmbal, hmbal ▸ hbal,
    (classifyFrontBehavior_eq_bpc_iff M).mpr ⟨by linarith, by linarith, by linarith, hmbal ▸ hbal⟩⟩

/-- Unconditional balanced-point collapse for exact `convexBalancedPoint` selection. -/
theorem classifyFrontBehavior_bpc_convexBalancedPoint (tie : ℝ → ℝ) :
    classifyFrontBehavior (aggregateFrontMetrics sampledRefGrid convexBalancedPoint
      (fun _ ↦ convexBalancedPoint) tie) = .bpc :=
  (classifyFrontBehavior_bpc_of_const_sel convexBalancedPoint_mem_nonEndpoint
    (by simp) (fun _ _ ↦ rfl) tie).2.2.2.2.2
/-- Unconditional balanced-point collapse for exact `concaveBalancedPoint` selection. -/
theorem classifyFrontBehavior_bpc_concaveBalancedPoint (tie : ℝ → ℝ) :
    classifyFrontBehavior (aggregateFrontMetrics sampledRefGrid concaveBalancedPoint
      (fun _ ↦ concaveBalancedPoint) tie) = .bpc :=
  (classifyFrontBehavior_bpc_of_const_sel concaveBalancedPoint_mem_nonEndpoint
    (by simp) (fun _ _ ↦ rfl) tie).2.2.2.2.2

/-- Nearest-grid-point approximation on `frontCandidateGrid`: every `x ∈ [0, 1]` admits a grid
point `cGrid ∈ frontCandidateGrid` with `|cGrid - x| ≤ 1 / 10000`. -/
theorem exists_mem_frontCandidateGrid_abs_sub_le {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ∃ cGrid ∈ frontCandidateGrid, |cGrid - x| ≤ 1 / 10000 := by
  let k := min 10000 ⌊x * 10000⌋₊
  refine ⟨(k : ℝ) / 10000, Finset.mem_image.mpr
    ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.min_le_left _ _)), rfl⟩, ?_⟩
  by_cases hle : ⌊x * 10000⌋₊ ≤ 10000
  · have hk_eq : k = ⌊x * 10000⌋₊ := Nat.min_eq_right hle
    have hlo : (k : ℝ) ≤ x * 10000 := hk_eq ▸ Nat.floor_le (by linarith [hx.1])
    have hhi : x * 10000 < (k : ℝ) + 1 := hk_eq ▸ Nat.lt_floor_add_one (x * 10000)
    rw [abs_le]; exact ⟨by linarith, by linarith⟩
  · have hk_eq : k = 10000 := Nat.min_eq_left (Nat.le_of_not_le hle)
    have hge : (10000 : ℝ) ≤ x * 10000 :=
      (Nat.le_floor_iff (by linarith [hx.1])).mp (Nat.le_of_not_le hle)
    rw [hk_eq, show x = 1 by linarith [hx.2]]; norm_num

/-- Concrete reference-independent global parabolic rule base (`min` of global desirable
memberships `→ .desirable` and `max` of global undesirable memberships `→ .undesirable`, modeling
competing-consequent global rule bases under `configC2`). -/
def globalCompromiseRules : List (FuzzyRule 2) :=
  [{ consequent := .desirable
     activation := fun c ↦ min (parabolicGlobalDesirable (c 0)) (parabolicGlobalDesirable (c 1)) },
   { consequent := .undesirable
     activation := fun c ↦
       max (parabolicGlobalUndesirable (c 0)) (parabolicGlobalUndesirable (c 1)) }]

private lemma globalCompromiseRules_objective_eq {g : ℝ → ℝ}
    (hg : ∀ t ∈ Set.Icc (0 : ℝ) 1, g t ∈ Set.Icc (0 : ℝ) 1)
    (m : (Fin 2 → ℝ) → Fin 2 → OutputClass → ℝ) {c₁ : ℝ} (hc₁ : c₁ ∈ Set.Icc (0 : ℝ) 1) :
    let R := accumulatedStrength false m globalCompromiseRules (frontCriteria g c₁)
    let u := max c₁ (g c₁)
    0 < totalStrength R ∧ fuzzyObjective R = u ^ 2 / ((1 - u) ^ 2 + u ^ 2) := by
  intro R u; have hgc₁ := hg c₁ hc₁
  have hd : R .desirable = (1 - u) ^ 2 := by
    dsimp only [R, u]; simp only [accumulatedStrength_false, globalCompromiseRules,
      explicitStrength_cons, explicitStrength_nil, frontCriteria_zero, frontCriteria_one,
      parabolicGlobalDesirable_apply, reduceCtorEq, ↓reduceIte, add_zero]
    rcases le_total c₁ (g c₁) with hle | hge
    · rw [max_eq_right hle]; exact min_eq_right (by nlinarith [hc₁.1, hgc₁.2])
    · rw [max_eq_left hge]; exact min_eq_left (by nlinarith [hgc₁.1, hc₁.2])
  have ht : R .tolerable = 0 := by simp [R, globalCompromiseRules]
  have hu : R .undesirable = u ^ 2 := by
    dsimp only [R, u]; simp only [accumulatedStrength_false, globalCompromiseRules,
      explicitStrength_cons, explicitStrength_nil, frontCriteria_zero, frontCriteria_one,
      parabolicGlobalUndesirable_apply, reduceCtorEq, ↓reduceIte, zero_add, add_zero]
    rcases le_total c₁ (g c₁) with hle | hge
    · rw [max_eq_right hle]; exact max_eq_right (by nlinarith [hc₁.1])
    · rw [max_eq_left hge]; exact max_eq_left (by nlinarith [hgc₁.1])
  have htot_eq : totalStrength R = (1 - u) ^ 2 + u ^ 2 := by
    rw [totalStrength_def, hd, ht, hu]; ring
  have htot_pos : 0 < totalStrength R := by rw [htot_eq]; nlinarith [sq_nonneg (u - 1 / 2)]
  refine ⟨htot_pos, ?_⟩
  rw [fuzzyObjective_eq_half_tolerable_add_undesirable htot_pos.ne', htot_eq, ht, hu]; ring

private lemma sq_one_sub_add_sq_mem_Ioc {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 - t) ^ 2 + t ^ 2 ∈ Set.Ioc 0 1 :=
  ⟨by have : (1 - t) ^ 2 + t ^ 2 = 2 * (t - 1 / 2) ^ 2 + 1 / 2 := by ring
      linarith [sq_nonneg (t - 1 / 2)],
   by have : 1 - ((1 - t) ^ 2 + t ^ 2) = 2 * (t * (1 - t)) := by ring
      linarith [mul_nonneg ht0 (sub_nonneg.mpr ht1)]⟩

private lemma compromise_quotient_gap {u v δ : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hδ : 0 ≤ δ)
    (huv : u + δ ≤ v) (hv1 : v ≤ 1) :
    δ * u * (1 - u) ≤ v ^ 2 / ((1 - v) ^ 2 + v ^ 2) - u ^ 2 / ((1 - u) ^ 2 + u ^ 2) := by
  obtain ⟨hu_pos, hu_le1⟩ := sq_one_sub_add_sq_mem_Ioc hu0 hu1
  obtain ⟨hv_pos, hv_le1⟩ := sq_one_sub_add_sq_mem_Ioc (by linarith) hv1
  have h1u : 0 ≤ 1 - u := sub_nonneg.mpr hu1
  have hprod_pos : 0 < ((1 - v) ^ 2 + v ^ 2) * ((1 - u) ^ 2 + u ^ 2) := mul_pos hv_pos hu_pos
  have hprod_le : ((1 - v) ^ 2 + v ^ 2) * ((1 - u) ^ 2 + u ^ 2) ≤ 1 :=
    (mul_le_mul hv_le1 hu_le1 hu_pos.le zero_le_one).trans_eq (one_mul 1)
  have hident : v ^ 2 / ((1 - v) ^ 2 + v ^ 2) - u ^ 2 / ((1 - u) ^ 2 + u ^ 2) =
      ((v - u) * (v * (1 - u) + u * (1 - v))) /
        (((1 - v) ^ 2 + v ^ 2) * ((1 - u) ^ 2 + u ^ 2)) := by
    field_simp [hv_pos.ne', hu_pos.ne']; ring
  rw [hident, le_div_iff₀ hprod_pos]
  have hterm : u * (1 - u) ≤ v * (1 - u) + u * (1 - v) := by
    have : v * (1 - u) + u * (1 - v) - u * (1 - u) = (v - u) * (1 - u) + u * (1 - v) := by ring
    linarith [mul_nonneg (show 0 ≤ v - u by linarith) h1u, mul_nonneg hu0 (sub_nonneg.mpr hv1)]
  have hnum := mul_le_mul (show δ ≤ v - u by linarith) hterm (mul_nonneg hu0 h1u) (by linarith)
  have hlhs := mul_le_mul_of_nonneg_left hprod_le (mul_nonneg (mul_nonneg hδ hu0) h1u)
  linarith [show δ * u * (1 - u) = δ * (u * (1 - u)) by ring]

private lemma bpc_globalCompromiseRules_of_grid_bracket {g : ℝ → ℝ}
    (hcont : ContinuousOn g (Set.Icc 0 1)) (hanti : StrictAntiOn g (Set.Icc 0 1))
    (h0 : g 0 = 1) (h1 : g 1 = 0) (k₀ : ℕ) (hk₀_lo : 501 ≤ k₀) (hk₀_hi : k₀ ≤ 9499)
    {δ : ℝ} (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1 / 10000)
    (hhi : g ((k₀ : ℝ) / 10000) < (k₀ : ℝ) / 10000)
    (hlo : (k₀ : ℝ) / 10000 + δ ≤ g (((k₀ - 1 : ℕ) : ℝ) / 10000))
    (m : ℝ → (Fin 2 → ℝ) → Fin 2 → OutputClass → ℝ) {ε_f : ℝ} (hε0 : 0 ≤ ε_f)
    (hε_lt : ε_f < δ * ((k₀ : ℝ) / 10000) * (1 - (k₀ : ℝ) / 10000)) :
    let cGrid := (k₀ : ℝ) / 10000
    let cBal := balancedPoint g hcont hanti h0 h1
    |cGrid - cBal| < 1 / 10000 ∧ ∃ sel tie : ℝ → ℝ,
      let M := aggregateFrontMetrics sampledRefGrid cBal sel tie
      IsFrontSelectionRun g (fun lam c₁ ↦ accumulatedStrength configC2.useImplicit (m lam)
        globalCompromiseRules (frontCriteria g c₁)) ε_f sel tie ∧
      M.endpointFrac = 0 ∧ M.pMax = 1 ∧ M.hNorm = 0 ∧ M.meanBalErr = |cGrid - cBal| ∧
      M.meanBalErr < 1 / 50 ∧ M.meanTie = 1 / 10001 ∧ classifyFrontBehavior M = .bpc := by
  intro cGrid cBal
  have hg_Icc : ∀ t ∈ Set.Icc (0 : ℝ) 1, g t ∈ Set.Icc (0 : ℝ) 1 :=
    fun _ ht ↦ front_mem_Icc_of_strictAnti hanti h0 h1 ht
  have hcGrid_mem : cGrid ∈ frontCandidateGrid :=
    Finset.mem_image.mpr ⟨k₀, Finset.mem_range.mpr (by omega), rfl⟩
  have hk0_cast_lo : (501 : ℝ) ≤ (k₀ : ℝ) := by exact_mod_cast hk₀_lo
  have hk0_cast_hi : (k₀ : ℝ) ≤ 9499 := by exact_mod_cast hk₀_hi
  have hcGrid_nonEnd : cGrid ∈ Set.Ioo (1 / 20) (19 / 20) :=
    ⟨by change (1 / 20 : ℝ) < (k₀ : ℝ) / 10000; linarith,
     by change (k₀ : ℝ) / 10000 < 19 / 20; linarith⟩
  have hcGrid01 : cGrid ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by linarith [hcGrid_nonEnd.1], by linarith [hcGrid_nonEnd.2]⟩
  have hkm1_eq : ((k₀ - 1 : ℕ) : ℝ) = (k₀ : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ k₀), Nat.cast_one]
  have hkm1_01 : ((k₀ - 1 : ℕ) : ℝ) / 10000 ∈ Set.Icc (0 : ℝ) 1 := by
    rw [hkm1_eq]; exact ⟨by linarith, by linarith⟩
  have hcBal_gt : ((k₀ - 1 : ℕ) : ℝ) / 10000 < cBal :=
    lt_balancedPoint_of_lt hcont hanti h0 h1 hkm1_01 (by rw [hkm1_eq] at hlo ⊢; linarith)
  have hcBal_lt : cBal < cGrid := balancedPoint_lt_of_lt hcont hanti h0 h1 hcGrid01 hhi
  have habs_lt : |cGrid - cBal| < 1 / 10000 := by
    rw [hkm1_eq] at hcBal_gt; rw [abs_of_pos (sub_pos.mpr hcBal_lt)]
    change (k₀ : ℝ) / 10000 - cBal < 1 / 10000; linarith
  let R : ℝ → ℝ → OutputClass → ℝ := fun lam c₁ ↦
    accumulatedStrength false (m lam) globalCompromiseRules (frontCriteria g c₁)
  have hvalid : ∀ lam, ∀ c₁ ∈ frontCandidateGrid, 0 < totalStrength (R lam c₁) := fun lam c₁ hc₁ ↦
    (globalCompromiseRules_objective_eq hg_Icc (m lam) (frontCandidateGrid_subset_Icc hc₁)).1
  have hstrict : ∀ lam, ∀ c₁ ∈ frontCandidateGrid, c₁ ≠ cGrid →
      fuzzyObjective (R lam cGrid) + ε_f < fuzzyObjective (R lam c₁) := by
    intro lam c₁ hc₁ hne
    have hc₁01 := frontCandidateGrid_subset_Icc hc₁
    have hobj0 := (globalCompromiseRules_objective_eq hg_Icc (m lam) hcGrid01).2
    have hobjc := (globalCompromiseRules_objective_eq hg_Icc (m lam) hc₁01).2
    set v := max c₁ (g c₁)
    have hv_le1 : v ≤ 1 := max_le hc₁01.2 (hg_Icc c₁ hc₁01).2
    have hv_ge : cGrid + δ ≤ v := by
      rcases Finset.mem_image.mp hc₁ with ⟨k, _, rfl⟩
      rcases lt_or_gt_of_ne (fun h : k = k₀ ↦
          hne (by change (k : ℝ) / 10000 = (k₀ : ℝ) / 10000; rw [h])) with hlt | hgt
      · have hle_r : (k : ℝ) / 10000 ≤ ((k₀ - 1 : ℕ) : ℝ) / 10000 := by
          linarith [show (k : ℝ) ≤ ((k₀ - 1 : ℕ) : ℝ) by exact_mod_cast (by omega : k ≤ k₀ - 1)]
        have hg_ge : g (((k₀ - 1 : ℕ) : ℝ) / 10000) ≤ g ((k : ℝ) / 10000) := by
          rcases eq_or_lt_of_le hle_r with heq | hlt_r
          · rw [heq]
          · exact (hanti hc₁01 hkm1_01 hlt_r).le
        exact (hlo.trans hg_ge).trans (le_max_right _ _)
      · have hkge : (k₀ : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hgt
        have hstep : cGrid + δ ≤ (k : ℝ) / 10000 := by
          change (k₀ : ℝ) / 10000 + δ ≤ (k : ℝ) / 10000; linarith
        exact hstep.trans (le_max_left _ _)
    dsimp only [R]; rw [hobj0, max_eq_left hhi.le, hobjc]
    have hgap := compromise_quotient_gap hcGrid01.1 hcGrid01.2 hδ_pos.le hv_ge hv_le1
    dsimp only [cGrid] at hgap ⊢; linarith
  have hrun := isFrontSelectionRun_of_strict_min g R (fun _ ↦ cGrid) (fun _ _ ↦ hcGrid_mem)
    (fun lam _ ↦ hvalid lam) hε0 (fun lam _ ↦ hstrict lam)
  have hbpc := classifyFrontBehavior_bpc_of_const_sel (c₁Bal := cBal) hcGrid_nonEnd
    (habs_lt.trans (by norm_num)) (sel := fun _ ↦ cGrid) (fun _ _ ↦ rfl) (fun _ ↦ 1 / 10001)
  exact ⟨habs_lt, fun _ ↦ cGrid, fun _ ↦ 1 / 10001,
    by simpa only [configC2_useImplicit] using hrun, hbpc.1, hbpc.2.1, hbpc.2.2.1, hbpc.2.2.2.1,
    hbpc.2.2.2.2.1, meanOver_const sampledRefGrid_nonempty (1 / 10001), hbpc.2.2.2.2.2⟩
/-- Concrete balanced-point collapse (`.bpc`) on `convexFront` for `configC2` with
`globalCompromiseRules` across all tolerances `ε_f ∈ [0, tieTol]`, selecting the unique grid
minimizer `3735 / 10000` within `< 1 / 10000` of `convexBalancedPoint`. -/
theorem bpc_convexFront_globalCompromiseRules
    (m : ℝ → (Fin 2 → ℝ) → Fin 2 → OutputClass → ℝ) {ε_f : ℝ} (hε : ε_f ∈ Set.Icc 0 tieTol) :
    |(3735 : ℝ) / 10000 - convexBalancedPoint| < 1 / 10000 ∧ ∃ sel tie : ℝ → ℝ,
      let M := aggregateFrontMetrics sampledRefGrid convexBalancedPoint sel tie
      IsFrontSelectionRun convexFront (fun lam c₁ ↦ accumulatedStrength configC2.useImplicit (m lam)
        globalCompromiseRules (frontCriteria convexFront c₁)) ε_f sel tie ∧
      M.endpointFrac = 0 ∧ M.pMax = 1 ∧ M.hNorm = 0 ∧
      M.meanBalErr = |(3735 : ℝ) / 10000 - convexBalancedPoint| ∧ M.meanBalErr < 1 / 50 ∧
      M.meanTie = 1 / 10001 ∧ classifyFrontBehavior M = .bpc := by
  have hmain := bpc_globalCompromiseRules_of_grid_bracket continuousOn_convexFront
    strictAntiOn_convexFront convexFront_zero convexFront_one 3735 (by decide) (by decide)
    (δ := 4 / 100000) (by norm_num) (by norm_num)
    (by simp only [convexFront_apply]; norm_num) (by simp only [convexFront_apply]; norm_num)
    m hε.1 (by
      have htol := hε.2; rw [tieTol_def] at htol
      linarith [show (10 : ℝ)⁻¹ ^ 12 < (4 / 100000 : ℝ) * (3735 / 10000) * (1 - 3735 / 10000) by
        norm_num])
  rwa [← convexBalancedPoint_def] at hmain
/-- Concrete balanced-point collapse (`.bpc`) on `concaveFront` for `configC2` with
`globalCompromiseRules` across all tolerances `ε_f ∈ [0, tieTol]`, selecting the unique grid
minimizer `5616 / 10000` within `< 1 / 10000` of `concaveBalancedPoint`. -/
theorem bpc_concaveFront_globalCompromiseRules
    (m : ℝ → (Fin 2 → ℝ) → Fin 2 → OutputClass → ℝ) {ε_f : ℝ} (hε : ε_f ∈ Set.Icc 0 tieTol) :
    |(5616 : ℝ) / 10000 - concaveBalancedPoint| < 1 / 10000 ∧ ∃ sel tie : ℝ → ℝ,
      let M := aggregateFrontMetrics sampledRefGrid concaveBalancedPoint sel tie
      IsFrontSelectionRun concaveFront (fun lam c₁ ↦ accumulatedStrength configC2.useImplicit
        (m lam) globalCompromiseRules (frontCriteria concaveFront c₁)) ε_f sel tie ∧
      M.endpointFrac = 0 ∧ M.pMax = 1 ∧ M.hNorm = 0 ∧
      M.meanBalErr = |(5616 : ℝ) / 10000 - concaveBalancedPoint| ∧ M.meanBalErr < 1 / 50 ∧
      M.meanTie = 1 / 10001 ∧ classifyFrontBehavior M = .bpc := by
  have hmain := bpc_globalCompromiseRules_of_grid_bracket continuousOn_concaveFront
    strictAntiOn_concaveFront concaveFront_zero concaveFront_one 5616 (by decide) (by decide)
    (δ := 8 / 1000000) (by norm_num) (by norm_num)
    (by rw [concaveFront_eq]; norm_num) (by rw [concaveFront_eq]; norm_num)
    m hε.1 (by
      have htol := hε.2; rw [tieTol_def] at htol
      linarith [show (10 : ℝ)⁻¹ ^ 12 < (8 / 1000000 : ℝ) * (5616 / 10000) * (1 - 5616 / 10000) by
        norm_num])
  rwa [← concaveBalancedPoint_def] at hmain

end Papers.arxiv_2607_20731
