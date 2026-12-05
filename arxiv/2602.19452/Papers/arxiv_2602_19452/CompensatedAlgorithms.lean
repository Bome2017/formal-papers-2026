module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Longfei Gao, Frimpong Baidoo, "Dekker's
   floating point number system and compensated summation algorithms", arXiv:2602.19452 (v1),
   https://arxiv.org/abs/2602.19452v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FloatingPoint.CompensatedSum
public import Papers.arxiv_2602_19452.SixOpEFT
public import Papers.arxiv_2602_19452.SummationBounds

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# End-to-End Dekker Compensated Summation Error Bounds and IEEE Non-Vacuity

This module connects concrete floating-point summation (`recSum`, `compSum3op`, `compSum6op`,
`compSumDouble6op`, and `compSumTriple6op`) on `F.dekkerSet` to the perturbation recurrences and
forward error bounds in `SummationBounds` and `FloatingPoint.CompensatedSum`, formalizing the
end-to-end error theorems, reference-sum validation inequality, input-perturbation corollary,
precision-scaling identities, `compSum3op` primary-sum sharpness counterexample, and IEEE
non-vacuity results from Longfei Gao and Frimpong Baidoo, *"Dekker's floating point number system
and compensated summation algorithms"* (`arXiv:2602.19452v1`), under standard Lean axioms.

## Main declarations

- Stepwise no-overflow predicates (`NoOverflowRecSum`, `NoOverflowCompSum3op`,
  `NoOverflowCompSum6op`, `NoOverflowCompSumDouble6op`, `NoOverflowCompSumTriple6op`) with
  `_zero` and `_succ` lemmas.
- Perturbation realizations (`recSum_one`, `exists_perturbations_recSum`,
  `exists_perturbations_recSum_zero_first`, `exists_perturbations_compSum3op`,
  `exists_perturbations_compSum6op`, `exists_perturbations_compSumDouble6op`,
  `exists_perturbations_compSumTriple6op`).
- End-to-end Dekker forward error bounds (`abs_recSum_sub_sum_le_gammaConst`,
  `abs_recSum_sub_sum_le`, `abs_compSum3op_*`, `abs_compSum6op_*`, `abs_compSumDouble6op_*`,
  `abs_compSumTriple6op_*`, and `F.rn` specializations).
- Precision scaling, format hierarchy, Remark 10 validation, Section 5.3 input perturbation
  corollary, `compSum3op` first-order optimality witness, and IEEE non-vacuity
  (`DekkerFormat.unitRoundoff_eq_two_zpow_neg_prec`, `unitRoundoff_double_prec_eq_sq`,
  `DekkerFormat.dekkerSet_mono`, `binary32Format_dekkerSet_subset_binary64Format`,
  `binary64Format_dekkerSet_subset_extended80Format`, `abs_calcSum_sub_trueSum_le_refSum`,
  `extended80Format_unitRoundoff_sq_eq`, `abs_sub_sum_le_add_compSumDouble6op_extended80`,
  `abs_compSumDouble6op_perturbed_inputs_sub_sum_le`,
  `binary32Format_two_pow_twenty_preconditions`, `binary64Format_two_pow_twenty_preconditions`,
  `extended80Format_two_pow_twenty_preconditions`,
  `exists_compSum3op_fst_sub_sum_gt_two_unitRoundoff`,
  `exists_nondegenerate_binary32_joint_hypotheses`).

## Source correspondence

- `arXiv:2602.19452v1`, Section 4:
  - Section 4.1.
  - Section 4.2: `abs_compSum3op_add_sub_sum_le`,
    `abs_compSum3op_fst_sub_sum_le`, `exists_compSum3op_fst_sub_sum_gt_two_unitRoundoff`.
  - Section 4.3.
  - Section 4.4.
  - Section 4.5.
- `arXiv:2602.19452v1`, Section 5.2 (`\label{rmk:reference_sum_in_place_for_true_sum}`, Remark 10,
  Tables 1–4).
- `arXiv:2602.19452v1`, Section 5.3 (`\subsection{Dynamical system}`, lines 2864–2876, input
  perturbation error bound corollary for rounded increments).

## Formalization notes

- In `arXiv:2602.19452v1`, Section 4.2 (`\label{sec:sumSequence3op}`, Eq. 46), the
  $(2\epsilon + 96 n \epsilon^2)\sum_i |x_i|$ forward error bound holds for the compensated total
  $s_n + e_n$ (`abs_compSum3op_add_sub_sum_le`). For the primary accumulator $s_n$ alone, the
  sharp first-order coefficient under optimal rounding is $3\epsilon$
  (`abs_compSum3op_fst_sub_sum_le`), and cannot in general be lowered to $2\epsilon$
  (`exists_compSum3op_fst_sub_sum_gt_two_unitRoundoff`).
-/

public section

namespace Papers.arxiv_2602_19452

/-! ### Stepwise no-overflow predicates on concrete floating-point traces -/

/-- Stepwise no-overflow condition for uncompensated recursive summation `recSum`. -/
def NoOverflowRecSum (F : DekkerFormat) (fl : ℝ → ℝ) : {n : ℕ} → (Fin n → ℝ) → Prop
  | 0, _ => True
  | n + 1, x =>
    NoOverflowRecSum F fl (Fin.init x) ∧ |recSum fl (Fin.init x) + x (Fin.last n)| ≤ F.maxVal

@[simp, grind .] theorem noOverflowRecSum_zero (F : DekkerFormat) (fl : ℝ → ℝ) (x : Fin 0 → ℝ) :
    NoOverflowRecSum F fl x := trivial

@[simp, grind =] theorem noOverflowRecSum_succ (F : DekkerFormat) (fl : ℝ → ℝ) {n : ℕ}
    (x : Fin (n + 1) → ℝ) : NoOverflowRecSum F fl x ↔
      NoOverflowRecSum F fl (Fin.init x) ∧
        |recSum fl (Fin.init x) + x (Fin.last n)| ≤ F.maxVal := Iff.rfl

/-- Stepwise no-overflow condition for three-operation compensated summation `compSum3op`. -/
def NoOverflowCompSum3op (F : DekkerFormat) (fl : ℝ → ℝ) : {n : ℕ} → (Fin n → ℝ) → Prop
  | 0, _ => True
  | n + 1, x =>
    let se := compSum3op fl (Fin.init x)
    let y := fl (se.2 + x (Fin.last n))
    let z := fl (se.1 + y)
    let w := fl (z - se.1)
    NoOverflowCompSum3op F fl (Fin.init x) ∧
      |se.2 + x (Fin.last n)| ≤ F.maxVal ∧
      |se.1 + y| ≤ F.maxVal ∧
      |z - se.1| ≤ F.maxVal ∧
      |y - w| ≤ F.maxVal

@[simp, grind .] theorem noOverflowCompSum3op_zero (F : DekkerFormat) (fl : ℝ → ℝ)
    (x : Fin 0 → ℝ) : NoOverflowCompSum3op F fl x := trivial

@[simp, grind =] theorem noOverflowCompSum3op_succ (F : DekkerFormat) (fl : ℝ → ℝ) {n : ℕ}
    (x : Fin (n + 1) → ℝ) : NoOverflowCompSum3op F fl x ↔
      let se := compSum3op fl (Fin.init x)
      let y := fl (se.2 + x (Fin.last n))
      let z := fl (se.1 + y)
      let w := fl (z - se.1)
      NoOverflowCompSum3op F fl (Fin.init x) ∧
        |se.2 + x (Fin.last n)| ≤ F.maxVal ∧
        |se.1 + y| ≤ F.maxVal ∧
        |z - se.1| ≤ F.maxVal ∧
        |y - w| ≤ F.maxVal := Iff.rfl

/-- Stepwise no-overflow condition for single-6op compensated summation `compSum6op`. -/
def NoOverflowCompSum6op (F : DekkerFormat) (fl : ℝ → ℝ) : {n : ℕ} → (Fin n → ℝ) → Prop
  | 0, _ => True
  | n + 1, x =>
    let se := compSum6op fl (Fin.init x); let y := fl (se.2 + x (Fin.last n))
    NoOverflowCompSum6op F fl (Fin.init x) ∧
      |se.2 + x (Fin.last n)| ≤ F.maxVal ∧ |se.1 + y| ≤ F.maxVal

@[simp, grind .] theorem noOverflowCompSum6op_zero (F : DekkerFormat) (fl : ℝ → ℝ)
    (x : Fin 0 → ℝ) : NoOverflowCompSum6op F fl x := trivial

@[simp, grind =] theorem noOverflowCompSum6op_succ (F : DekkerFormat) (fl : ℝ → ℝ) {n : ℕ}
    (x : Fin (n + 1) → ℝ) : NoOverflowCompSum6op F fl x ↔
      let se := compSum6op fl (Fin.init x); let y := fl (se.2 + x (Fin.last n))
      NoOverflowCompSum6op F fl (Fin.init x) ∧
        |se.2 + x (Fin.last n)| ≤ F.maxVal ∧ |se.1 + y| ≤ F.maxVal := Iff.rfl

/-- Stepwise no-overflow condition for double-6op compensated summation `compSumDouble6op`. -/
def NoOverflowCompSumDouble6op (F : DekkerFormat) (fl : ℝ → ℝ) : {n : ℕ} → (Fin n → ℝ) → Prop
  | 0, _ => True
  | n + 1, x =>
    let se := compSumDouble6op fl (Fin.init x); let tv := add6op fl se.1 (x (Fin.last n))
    let w := fl (se.2 + tv.2)
    NoOverflowCompSumDouble6op F fl (Fin.init x) ∧ |se.1 + x (Fin.last n)| ≤ F.maxVal ∧
      |se.2 + tv.2| ≤ F.maxVal ∧ |tv.1 + w| ≤ F.maxVal

@[simp, grind .] theorem noOverflowCompSumDouble6op_zero (F : DekkerFormat) (fl : ℝ → ℝ)
    (x : Fin 0 → ℝ) : NoOverflowCompSumDouble6op F fl x := trivial

@[simp, grind =] theorem noOverflowCompSumDouble6op_succ (F : DekkerFormat) (fl : ℝ → ℝ) {n : ℕ}
    (x : Fin (n + 1) → ℝ) : NoOverflowCompSumDouble6op F fl x ↔
      let se := compSumDouble6op fl (Fin.init x); let tv := add6op fl se.1 (x (Fin.last n))
      let w := fl (se.2 + tv.2)
      NoOverflowCompSumDouble6op F fl (Fin.init x) ∧ |se.1 + x (Fin.last n)| ≤ F.maxVal ∧
        |se.2 + tv.2| ≤ F.maxVal ∧ |tv.1 + w| ≤ F.maxVal := Iff.rfl

/-- Stepwise no-overflow condition for triple-6op compensated summation `compSumTriple6op`. -/
def NoOverflowCompSumTriple6op (F : DekkerFormat) (fl : ℝ → ℝ) : {n : ℕ} → (Fin n → ℝ) → Prop
  | 0, _ => True
  | n + 1, x =>
    let se := compSumTriple6op fl (Fin.init x); let yu := add6op fl se.2 (x (Fin.last n))
    let tv := add6op fl se.1 yu.1; let w := fl (yu.2 + tv.2)
    NoOverflowCompSumTriple6op F fl (Fin.init x) ∧ |se.2 + x (Fin.last n)| ≤ F.maxVal ∧
      |se.1 + yu.1| ≤ F.maxVal ∧ |yu.2 + tv.2| ≤ F.maxVal ∧ |tv.1 + w| ≤ F.maxVal

@[simp, grind .] theorem noOverflowCompSumTriple6op_zero (F : DekkerFormat) (fl : ℝ → ℝ)
    (x : Fin 0 → ℝ) : NoOverflowCompSumTriple6op F fl x := trivial

@[simp, grind =] theorem noOverflowCompSumTriple6op_succ (F : DekkerFormat) (fl : ℝ → ℝ) {n : ℕ}
    (x : Fin (n + 1) → ℝ) : NoOverflowCompSumTriple6op F fl x ↔
      let se := compSumTriple6op fl (Fin.init x); let yu := add6op fl se.2 (x (Fin.last n))
      let tv := add6op fl se.1 yu.1; let w := fl (yu.2 + tv.2)
      NoOverflowCompSumTriple6op F fl (Fin.init x) ∧ |se.2 + x (Fin.last n)| ≤ F.maxVal ∧
        |se.1 + yu.1| ≤ F.maxVal ∧ |yu.2 + tv.2| ≤ F.maxVal ∧ |tv.1 + w| ≤ F.maxVal := Iff.rfl

/-! ### Perturbation realization theorems on concrete Dekker traces -/

private lemma forall_abs_snoc_le {n : ℕ} {δ : Fin n → ℝ} {d ε : ℝ}
    (hδ : ∀ i : Fin n, |δ i| ≤ ε) (hd : |d| ≤ ε) (i : Fin (n + 1)) :
    |Fin.snoc (α := fun _ ↦ ℝ) δ d i| ≤ ε := by
  cases i using Fin.lastCases with | last => simpa using hd | cast j => simpa using hδ j

/-- Single-element uncompensated recursive sum `recSum fl x = x 0` when `x 0 ∈ F.dekkerSet`. -/
theorem recSum_one {F : DekkerFormat} {fl : ℝ → ℝ} (hfl : IsFaithfulRound F.dekkerSet fl)
    {x : Fin 1 → ℝ} (hx0 : x 0 ∈ F.dekkerSet) : recSum fl x = x 0 := by
  rw [recSum_succ, recSum_zero, zero_add, show Fin.last 0 = (0 : Fin 1) from rfl]
  exact hfl.eq_self hx0

/-- Perturbation realization for `recSum` under optimal rounding without stepwise overflow. -/
theorem exists_perturbations_recSum {F : DekkerFormat} {fl : ℝ → ℝ}
    (hfl : IsOptimalRound F.dekkerSet fl) {n : ℕ} {x : Fin n → ℝ}
    (hx : ∀ i : Fin n, x i ∈ F.dekkerSet) (hovf : NoOverflowRecSum F fl x) :
    ∃ δ : Fin n → ℝ, (∀ i : Fin n, |δ i| ≤ F.unitRoundoff) ∧
      recSum fl x = recSumPerturbed x δ := by
  induction n with
  | zero => exact ⟨0, fun i ↦ i.elim0, by rw [recSum_zero, recSumPerturbed_zero]⟩
  | succ m ih =>
    rw [noOverflowRecSum_succ] at hovf
    obtain ⟨δ₀, hδ₀, heq₀⟩ := ih (x := Fin.init x) (fun i ↦ hx i.castSucc) hovf.1
    obtain ⟨d, hd, hstep⟩ := exists_rel_error_flAdd_dekker hfl
      (recSum_mem_dekkerSet hfl (Fin.init x)) (hx (Fin.last m)) hovf.2
    refine ⟨Fin.snoc δ₀ d, forall_abs_snoc_le hδ₀ hd, ?_⟩
    rw [recSum_succ, recSumPerturbed_succ, Fin.init_snoc, Fin.snoc_last, hstep, heq₀]; ring

/-- Nonempty perturbation realization for `recSum` choosing `δ 0 = 0` at the exact initial step. -/
theorem exists_perturbations_recSum_zero_first {F : DekkerFormat} {fl : ℝ → ℝ}
    (hfl : IsOptimalRound F.dekkerSet fl) {n : ℕ} {x : Fin (n + 1) → ℝ}
    (hx : ∀ i : Fin (n + 1), x i ∈ F.dekkerSet) (hovf : NoOverflowRecSum F fl x) :
    ∃ δ : Fin (n + 1) → ℝ, δ 0 = 0 ∧ (∀ i : Fin (n + 1), |δ i| ≤ F.unitRoundoff) ∧
      recSum fl x = recSumPerturbed x δ ∧ recSum fl x = FloatingPoint.flSum x δ := by
  induction n with
  | zero =>
    refine ⟨0, rfl, fun _ ↦ by simpa using F.unitRoundoff_pos.le, ?_, ?_⟩
    · rw [recSum_one hfl.isFaithfulRound (hx 0), recSumPerturbed_one]; simp
    · rw [recSum_one hfl.isFaithfulRound (hx 0), ← recSumPerturbed_eq_flSum_of_zero_first x 0 rfl,
        recSumPerturbed_one]; simp
  | succ m ih =>
    rw [noOverflowRecSum_succ] at hovf
    obtain ⟨δ₀, hδ₀_zero, hδ₀, heq₀, _⟩ := ih (x := Fin.init x) (fun i ↦ hx i.castSucc) hovf.1
    obtain ⟨d, hd, hstep⟩ := exists_rel_error_flAdd_dekker hfl
      (recSum_mem_dekkerSet hfl (Fin.init x)) (hx (Fin.last (m + 1))) hovf.2
    let δ : Fin (m + 2) → ℝ := Fin.snoc (α := fun _ ↦ ℝ) δ₀ d
    have hδ_zero : δ 0 = 0 := by
      change Fin.snoc (α := fun _ ↦ ℝ) δ₀ d (0 : Fin (m + 1)).castSucc = 0
      rw [Fin.snoc_castSucc]; exact hδ₀_zero
    have heq : recSum fl x = recSumPerturbed x δ := by
      rw [recSum_succ, recSumPerturbed_succ]; simp only [δ, Fin.init_snoc, Fin.snoc_last]
      rw [hstep, heq₀]; ring
    exact ⟨δ, hδ_zero, forall_abs_snoc_le hδ₀ hd, heq,
      heq.trans (recSumPerturbed_eq_flSum_of_zero_first x δ hδ_zero)⟩

/-- Perturbation realization connecting three-operation compensated summation `compSum3op` on
`F.dekkerSet` to `FloatingPoint.kahanSum`. -/
theorem exists_perturbations_compSum3op {F : DekkerFormat} {fl : ℝ → ℝ}
    (hfl : IsOptimalRound F.dekkerSet fl) {n : ℕ} {x : Fin n → ℝ}
    (hx : ∀ i : Fin n, x i ∈ F.dekkerSet) (hovf : NoOverflowCompSum3op F fl x) :
    ∃ η δ₁ δ₂ δ₃ : Fin n → ℝ,
      (∀ i : Fin n, |η i| ≤ F.unitRoundoff) ∧
      (∀ i : Fin n, |δ₁ i| ≤ F.unitRoundoff) ∧
      (∀ i : Fin n, |δ₂ i| ≤ F.unitRoundoff) ∧
      (∀ i : Fin n, |δ₃ i| ≤ F.unitRoundoff) ∧
      compSum3op fl x = FloatingPoint.kahanSum x η δ₁ δ₂ δ₃ := by
  induction n with
  | zero =>
    exact ⟨0, 0, 0, 0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0,
      by rw [compSum3op_zero, FloatingPoint.kahanSum_zero]⟩
  | succ m ih =>
    rw [noOverflowCompSum3op_succ] at hovf
    obtain ⟨hovf_init, hovf_y, hovf_z, hovf_w, hovf_zz⟩ := hovf
    obtain ⟨η₀, δ₁₀, δ₂₀, δ₃₀, hη₀, h1₀, h2₀, h3₀, heq₀⟩ :=
      ih (x := Fin.init x) (fun i ↦ hx i.castSucc) hovf_init
    obtain ⟨hs_mem, he_mem⟩ := compSum3op_mem_dekkerSet hfl (Fin.init x)
    set se := compSum3op fl (Fin.init x)
    set xn := x (Fin.last m)
    obtain ⟨e_step, he_step, hy⟩ :=
      exists_rel_error_flAdd_dekker hfl he_mem (hx (Fin.last m)) hovf_y
    have hy_mem : fl (se.2 + xn) ∈ F.dekkerSet := hfl.mem _
    obtain ⟨d1, hd1, hz⟩ := exists_rel_error_flAdd_dekker hfl hs_mem hy_mem hovf_z
    have hz_mem : fl (se.1 + fl (se.2 + xn)) ∈ F.dekkerSet := hfl.mem _
    obtain ⟨d2, hd2, hw⟩ := exists_rel_error_flAdd_dekker hfl hz_mem (F.neg_mem_dekkerSet hs_mem)
      (by simpa [sub_eq_add_neg] using hovf_w)
    have hw_mem : fl (fl (se.1 + fl (se.2 + xn)) - se.1) ∈ F.dekkerSet := hfl.mem _
    obtain ⟨d3, hd3, hzz⟩ := exists_rel_error_flAdd_dekker hfl hy_mem (F.neg_mem_dekkerSet hw_mem)
      (by simpa [sub_eq_add_neg] using hovf_zz)
    refine ⟨Fin.snoc η₀ e_step, Fin.snoc δ₁₀ d1, Fin.snoc δ₂₀ d2, Fin.snoc δ₃₀ d3,
      forall_abs_snoc_le hη₀ he_step, forall_abs_snoc_le h1₀ hd1,
      forall_abs_snoc_le h2₀ hd2, forall_abs_snoc_le h3₀ hd3, ?_⟩
    rw [compSum3op_succ, FloatingPoint.kahanSum_succ]
    simp only [Fin.init_snoc, Fin.snoc_last]
    rw [← heq₀, FloatingPoint.kahanSumStep_def, FloatingPoint.fast2SumRound_def, add3op_def]
    ext <;> dsimp only [se, xn]
    · rw [FloatingPoint.flAdd_def, FloatingPoint.flAdd_def, hz, hy]; ring
    · rw [FloatingPoint.flSub_def, FloatingPoint.flSub_def,
        FloatingPoint.flAdd_def, FloatingPoint.flAdd_def, sub_eq_add_neg, hzz,
        sub_eq_add_neg, hw, hz, hy]; ring

/-- Perturbation realization for single-6op compensated summation `compSum6op`. -/
theorem exists_perturbations_compSum6op {F : DekkerFormat} {fl : ℝ → ℝ}
    (hb : F.base = 2) (hfl : IsOptimalRound F.dekkerSet fl) {n : ℕ} {x : Fin n → ℝ}
    (hx : ∀ i : Fin n, x i ∈ F.dekkerSet) (hovf : NoOverflowCompSum6op F fl x) :
    ∃ α β : Fin n → ℝ, (∀ i : Fin n, |α i| ≤ F.unitRoundoff) ∧
      (∀ i : Fin n, |β i| ≤ F.unitRoundoff) ∧ compSum6op fl x = compSum6opPerturbed x α β := by
  induction n with
  | zero => exact ⟨0, 0, fun i ↦ i.elim0, fun i ↦ i.elim0,
      by rw [compSum6op_zero, compSum6opPerturbed_zero]⟩
  | succ m ih =>
    rw [noOverflowCompSum6op_succ] at hovf; obtain ⟨hovf_init, hovf_y, hovf_se⟩ := hovf
    obtain ⟨α₀, β₀, hα₀, hβ₀, heq₀⟩ := ih (x := Fin.init x) (fun i ↦ hx i.castSucc) hovf_init
    obtain ⟨hs_mem, he_mem⟩ := compSum6op_mem_dekkerSet hfl (Fin.init x)
    obtain ⟨a, ha, hy⟩ := exists_rel_error_flAdd_dekker hfl
      he_mem (hx (Fin.last m)) hovf_y
    obtain ⟨b, hb_le, hs_out, he_out⟩ := exists_rel_error_add6op hb hfl
      hs_mem (hfl.mem _) hovf_se
    refine ⟨Fin.snoc α₀ a, Fin.snoc β₀ b, forall_abs_snoc_le hα₀ ha,
      forall_abs_snoc_le hβ₀ hb_le, ?_⟩
    rw [compSum6op_succ, compSum6opPerturbed_succ]; simp only [Fin.init_snoc, Fin.snoc_last]
    ext <;> dsimp only <;> [rw [hs_out]; rw [he_out]] <;> rw [hy, heq₀]

/-- Perturbation realization for double-6op compensated summation `compSumDouble6op`. -/
theorem exists_perturbations_compSumDouble6op {F : DekkerFormat} {fl : ℝ → ℝ}
    (hb : F.base = 2) (hfl : IsOptimalRound F.dekkerSet fl) {n : ℕ} {x : Fin n → ℝ}
    (hx : ∀ i : Fin n, x i ∈ F.dekkerSet) (hovf : NoOverflowCompSumDouble6op F fl x) :
    ∃ α β γ : Fin n → ℝ, (∀ i : Fin n, |α i| ≤ F.unitRoundoff) ∧
      (∀ i : Fin n, |β i| ≤ F.unitRoundoff) ∧ (∀ i : Fin n, |γ i| ≤ F.unitRoundoff) ∧
      compSumDouble6op fl x = compSumDouble6opPerturbed x α β γ := by
  induction n with
  | zero => exact ⟨0, 0, 0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0,
      by rw [compSumDouble6op_zero, compSumDouble6opPerturbed_zero]⟩
  | succ m ih =>
    rw [noOverflowCompSumDouble6op_succ] at hovf
    obtain ⟨hovf_init, hovf_tv, hovf_w, hovf_out⟩ := hovf
    obtain ⟨α₀, β₀, γ₀, hα₀, hβ₀, hγ₀, heq₀⟩ :=
      ih (x := Fin.init x) (fun i ↦ hx i.castSucc) hovf_init
    obtain ⟨hs_mem, he_mem⟩ := compSumDouble6op_mem_dekkerSet hfl (Fin.init x)
    obtain ⟨a, ha, ht, hv⟩ := exists_rel_error_add6op hb hfl hs_mem (hx (Fin.last m)) hovf_tv
    obtain ⟨ht_mem, hv_mem⟩ := add6op_mem_dekkerSet hfl
      (compSumDouble6op fl (Fin.init x)).1 (x (Fin.last m))
    obtain ⟨b, hb_le, hw⟩ := exists_rel_error_flAdd_dekker hfl he_mem hv_mem hovf_w
    obtain ⟨c, hc, hs_out, he_out⟩ := exists_rel_error_add6op hb hfl
      ht_mem (hfl.mem _) hovf_out
    refine ⟨Fin.snoc α₀ a, Fin.snoc β₀ b, Fin.snoc γ₀ c, forall_abs_snoc_le hα₀ ha,
      forall_abs_snoc_le hβ₀ hb_le, forall_abs_snoc_le hγ₀ hc, ?_⟩
    rw [compSumDouble6op_succ, compSumDouble6opPerturbed_succ]
    simp only [Fin.init_snoc, Fin.snoc_last]
    ext <;> dsimp only <;> [rw [hs_out]; rw [he_out]] <;> rw [hw, ht, hv, heq₀]

/-- Perturbation realization for triple-6op compensated summation `compSumTriple6op`. -/
theorem exists_perturbations_compSumTriple6op {F : DekkerFormat} {fl : ℝ → ℝ}
    (hb : F.base = 2) (hfl : IsOptimalRound F.dekkerSet fl) {n : ℕ} {x : Fin n → ℝ}
    (hx : ∀ i : Fin n, x i ∈ F.dekkerSet) (hovf : NoOverflowCompSumTriple6op F fl x) :
    ∃ α β γ η : Fin n → ℝ, (∀ i : Fin n, |α i| ≤ F.unitRoundoff) ∧
      (∀ i : Fin n, |β i| ≤ F.unitRoundoff) ∧ (∀ i : Fin n, |γ i| ≤ F.unitRoundoff) ∧
      (∀ i : Fin n, |η i| ≤ F.unitRoundoff) ∧
      compSumTriple6op fl x = compSumTriple6opPerturbed x α β γ η := by
  induction n with
  | zero => exact ⟨0, 0, 0, 0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0,
      by rw [compSumTriple6op_zero, compSumTriple6opPerturbed_zero]⟩
  | succ m ih =>
    rw [noOverflowCompSumTriple6op_succ] at hovf
    obtain ⟨hovf_init, hovf_yu, hovf_tv, hovf_w, hovf_out⟩ := hovf
    obtain ⟨α₀, β₀, γ₀, η₀, hα₀, hβ₀, hγ₀, hη₀, heq₀⟩ :=
      ih (x := Fin.init x) (fun i ↦ hx i.castSucc) hovf_init
    obtain ⟨hs_mem, he_mem⟩ := compSumTriple6op_mem_dekkerSet hfl (Fin.init x)
    obtain ⟨a, ha, hy, hu⟩ := exists_rel_error_add6op hb hfl he_mem (hx (Fin.last m)) hovf_yu
    obtain ⟨hy_mem, hu_mem⟩ := add6op_mem_dekkerSet hfl
      (compSumTriple6op fl (Fin.init x)).2 (x (Fin.last m))
    obtain ⟨b, hb_le, ht, hv⟩ := exists_rel_error_add6op hb hfl hs_mem hy_mem hovf_tv
    obtain ⟨ht_mem, hv_mem⟩ := add6op_mem_dekkerSet hfl
      (compSumTriple6op fl (Fin.init x)).1
      (add6op fl (compSumTriple6op fl (Fin.init x)).2 (x (Fin.last m))).1
    obtain ⟨c, hc, hw⟩ := exists_rel_error_flAdd_dekker hfl hu_mem hv_mem hovf_w
    obtain ⟨d, hd, hs_out, he_out⟩ := exists_rel_error_add6op hb hfl
      ht_mem (hfl.mem _) hovf_out
    refine ⟨Fin.snoc α₀ a, Fin.snoc β₀ b, Fin.snoc γ₀ c, Fin.snoc η₀ d,
      forall_abs_snoc_le hα₀ ha, forall_abs_snoc_le hβ₀ hb_le, forall_abs_snoc_le hγ₀ hc,
      forall_abs_snoc_le hη₀ hd, ?_⟩
    rw [compSumTriple6op_succ, compSumTriple6opPerturbed_succ]
    simp only [Fin.init_snoc, Fin.snoc_last]
    ext <;> dsimp only <;> [rw [hs_out]; rw [he_out]] <;> rw [hw, ht, hv, hy, hu, heq₀]

/-! ### End-to-end forward error bounds on `F.dekkerSet` -/

/-- End-to-end forward error bound for `recSum` in terms of `FloatingPoint.gammaConst`. -/
theorem abs_recSum_sub_sum_le_gammaConst {F : DekkerFormat} {fl : ℝ → ℝ}
    (hfl : IsOptimalRound F.dekkerSet fl) {n : ℕ} {x : Fin n → ℝ}
    (hx : ∀ i : Fin n, x i ∈ F.dekkerSet) (hovf : NoOverflowRecSum F fl x)
    (hnε : (n : ℝ) * F.unitRoundoff < 1) :
    |recSum fl x - ∑ i : Fin n, x i| ≤
      FloatingPoint.gammaConst n F.unitRoundoff * ∑ i : Fin n, |x i| := by
  obtain ⟨δ, hδ, heq⟩ := exists_perturbations_recSum hfl hx hovf
  rw [heq]; exact abs_recSumPerturbed_sub_sum_le_gammaConst x δ F.unitRoundoff_pos.le hnε hδ

/-- End-to-end forward error bound for `recSum` on `F.dekkerSet` under `(n : ℝ) * ε < 1`. -/
theorem abs_recSum_sub_sum_le {F : DekkerFormat} {fl : ℝ → ℝ}
    (hfl : IsOptimalRound F.dekkerSet fl) {n : ℕ} {x : Fin n → ℝ}
    (hx : ∀ i : Fin n, x i ∈ F.dekkerSet) (hovf : NoOverflowRecSum F fl x)
    (hnε : (n : ℝ) * F.unitRoundoff < 1) :
    |recSum fl x - ∑ i : Fin n, x i| ≤
      ((n : ℝ) * F.unitRoundoff / (1 - (n : ℝ) * F.unitRoundoff)) * ∑ i : Fin n, |x i| := by
  rw [← FloatingPoint.gammaConst_def]; exact abs_recSum_sub_sum_le_gammaConst hfl hx hovf hnε

/-- Specialization of `abs_recSum_sub_sum_le` to default ties-to-even rounding `F.rn`. -/
theorem abs_recSum_rn_sub_sum_le {F : DekkerFormat} {n : ℕ} {x : Fin n → ℝ}
    (hx : ∀ i : Fin n, x i ∈ F.dekkerSet) (hovf : NoOverflowRecSum F F.rn x)
    (hnε : (n : ℝ) * F.unitRoundoff < 1) :
    |recSum F.rn x - ∑ i : Fin n, x i| ≤
      ((n : ℝ) * F.unitRoundoff / (1 - (n : ℝ) * F.unitRoundoff)) * ∑ i : Fin n, |x i| :=
  abs_recSum_sub_sum_le F.isOptimalRound_rn hx hovf hnε

/-- End-to-end forward error bound on `|(s_n + e_n) - ∑ i, x_i|` for `compSum3op` (Eq. 46). -/
theorem abs_compSum3op_add_sub_sum_le {F : DekkerFormat} {fl : ℝ → ℝ}
    (hfl : IsOptimalRound F.dekkerSet fl) {n : ℕ} {x : Fin n → ℝ}
    (hx : ∀ i : Fin n, x i ∈ F.dekkerSet) (hovf : NoOverflowCompSum3op F fl x)
    (hnε : (n : ℝ) * F.unitRoundoff ≤ 1 / 2) :
    |(compSum3op fl x).1 + (compSum3op fl x).2 - ∑ i : Fin n, x i| ≤
      (2 * F.unitRoundoff + 96 * (n : ℝ) * F.unitRoundoff ^ 2) * ∑ i : Fin n, |x i| := by
  obtain ⟨η, δ₁, δ₂, δ₃, hη, h1, h2, h3, heq⟩ := exists_perturbations_compSum3op hfl hx hovf
  rw [heq]; exact FloatingPoint.abs_kahanSum_fst_add_snd_sub_sum_le x η δ₁ δ₂ δ₃
    F.unitRoundoff_pos.le hnε hη h1 h2 h3

/-- End-to-end forward error bound on `|s_n - ∑ i, x_i|` for `compSum3op` when keeping `s_n`. -/
theorem abs_compSum3op_fst_sub_sum_le {F : DekkerFormat} {fl : ℝ → ℝ}
    (hfl : IsOptimalRound F.dekkerSet fl) {n : ℕ} {x : Fin n → ℝ}
    (hx : ∀ i : Fin n, x i ∈ F.dekkerSet) (hovf : NoOverflowCompSum3op F fl x)
    (hnε : (n : ℝ) * F.unitRoundoff ≤ 1 / 2) :
    |(compSum3op fl x).1 - ∑ i : Fin n, x i| ≤
      (3 * F.unitRoundoff + 96 * (n : ℝ) * F.unitRoundoff ^ 2) * ∑ i : Fin n, |x i| := by
  cases n with
  | zero => simp
  | succ m =>
    rw [noOverflowCompSum3op_succ] at hovf
    obtain ⟨hovf_init, hovf_y, hovf_z, _, _⟩ := hovf
    set se := compSum3op fl (Fin.init x)
    set xn := x (Fin.last m)
    set y := fl (se.2 + xn)
    set s := fl (se.1 + y)
    set ε := F.unitRoundoff
    have hε_nn : 0 ≤ ε := F.unitRoundoff_pos.le
    have hm_le : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ m
    have hmε : (m : ℝ) * ε ≤ 1 / 2 := le_trans (mul_le_mul_of_nonneg_right hm_le hε_nn) hnε
    have h1_le : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
    have hε_half : ε ≤ 1 / 2 :=
      le_trans (by simpa using mul_le_mul_of_nonneg_right h1_le hε_nn) hnε
    have hx_init : ∀ i : Fin m, Fin.init x i ∈ F.dekkerSet := fun i ↦ hx i.castSucc
    have hxn : xn ∈ F.dekkerSet := hx (Fin.last m)
    obtain ⟨hs_mem, he_mem⟩ := compSum3op_mem_dekkerSet hfl (Fin.init x)
    have hy_mem : y ∈ F.dekkerSet := hfl.mem _
    obtain ⟨η, δ₁, δ₂, δ₃, hη, h1, h2, h3, heq⟩ :=
      exists_perturbations_compSum3op hfl hx_init hovf_init
    set S₀ : ℝ := ∑ i : Fin m, Fin.init x i
    set A₀ : ℝ := ∑ i : Fin m, |Fin.init x i|
    have hA₀_nn : 0 ≤ A₀ := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hT1 : |se.1 + se.2 - S₀| ≤ 2 * ε * A₀ + 96 * (m : ℝ) * ε ^ 2 * A₀ := by
      have h := FloatingPoint.abs_kahanSum_fst_add_snd_sub_sum_le
        (Fin.init x) η δ₁ δ₂ δ₃ hε_nn hmε hη h1 h2 h3
      rw [← heq] at h
      have hdist : (2 * ε + 96 * (m : ℝ) * ε ^ 2) * A₀ =
          2 * ε * A₀ + 96 * (m : ℝ) * ε ^ 2 * A₀ := by ring
      linarith
    have hse2 : |se.2| ≤ 28 * ε * A₀ := by
      have h := FloatingPoint.abs_kahanSum_snd_le
        (Fin.init x) η δ₁ δ₂ δ₃ hε_nn hmε hη h1 h2 h3
      rwa [← heq] at h
    have hse12 : |se.1 + se.2| ≤ (1 + 2 * ε + 96 * (m : ℝ) * ε ^ 2) * A₀ := by
      have hS₀ : |S₀| ≤ A₀ := Finset.abs_sum_le_sum_abs _ _
      have htri : |se.1 + se.2| ≤ |se.1 + se.2 - S₀| + |S₀| := by
        simpa only [sub_add_cancel] using abs_add_le (se.1 + se.2 - S₀) S₀
      have hdist : (1 + 2 * ε + 96 * (m : ℝ) * ε ^ 2) * A₀ =
          A₀ + 2 * ε * A₀ + 96 * (m : ℝ) * ε ^ 2 * A₀ := by ring
      linarith
    have hT2 : |y - (se.2 + xn)| ≤ 28 * ε ^ 2 * A₀ + ε * |xn| := by
      have hy_err := abs_flAdd_sub_le_unitRoundoff_mul_input hfl he_mem hxn hovf_y
      have hse_xn : |se.2 + xn| ≤ 28 * ε * A₀ + |xn| := by linarith [abs_add_le se.2 xn]
      have hmul := mul_le_mul_of_nonneg_left hse_xn hε_nn
      have hdist : ε * (28 * ε * A₀ + |xn|) = 28 * ε ^ 2 * A₀ + ε * |xn| := by ring
      linarith
    have hT3 : |s - (se.1 + y)| ≤
        ε * A₀ + 2 * ε ^ 2 * A₀ + 96 * (m : ℝ) * ε ^ 3 * A₀ + 28 * ε ^ 3 * A₀ +
          ε * |xn| + ε ^ 2 * |xn| := by
      have hs_err := abs_flAdd_sub_le_unitRoundoff_mul_input hfl hs_mem hy_mem hovf_z
      have hsy_eq : se.1 + y = (se.1 + se.2) + (y - (se.2 + xn)) + xn := by ring
      have hsy_abs : |se.1 + y| ≤ |se.1 + se.2| + |y - (se.2 + xn)| + |xn| := by
        rw [hsy_eq]
        linarith [abs_add_le ((se.1 + se.2) + (y - (se.2 + xn))) xn,
          abs_add_le (se.1 + se.2) (y - (se.2 + xn))]
      have hmul := mul_le_mul_of_nonneg_left hsy_abs hε_nn
      have hdist : ε * (|se.1 + se.2| + |y - (se.2 + xn)| + |xn|) =
          ε * |se.1 + se.2| + ε * |y - (se.2 + xn)| + ε * |xn| := by ring
      have h1' : ε * |se.1 + se.2| ≤
          ε * A₀ + 2 * ε ^ 2 * A₀ + 96 * (m : ℝ) * ε ^ 3 * A₀ := by
        have := mul_le_mul_of_nonneg_left hse12 hε_nn
        have hr : ε * ((1 + 2 * ε + 96 * (m : ℝ) * ε ^ 2) * A₀) =
            ε * A₀ + 2 * ε ^ 2 * A₀ + 96 * (m : ℝ) * ε ^ 3 * A₀ := by ring
        linarith
      have h2' : ε * |y - (se.2 + xn)| ≤ 28 * ε ^ 3 * A₀ + ε ^ 2 * |xn| := by
        have := mul_le_mul_of_nonneg_left hT2 hε_nn
        have hr : ε * (28 * ε ^ 2 * A₀ + ε * |xn|) = 28 * ε ^ 3 * A₀ + ε ^ 2 * |xn| := by ring
        linarith
      linarith
    have hs_eq : (compSum3op fl x).1 = s := by rw [compSum3op_succ, add3op_fst]
    have hsum_x : ∑ i : Fin (m + 1), x i = S₀ + xn := Fin.sum_univ_castSucc x
    have hsum_abs : ∑ i : Fin (m + 1), |x i| = A₀ + |xn| :=
      Fin.sum_univ_castSucc (fun i ↦ |x i|)
    have hsplit :
        s - (S₀ + xn) = (se.1 + se.2 - S₀) + (y - (se.2 + xn)) + (s - (se.1 + y)) := by
      ring
    have htri :
        |s - (S₀ + xn)| ≤ |se.1 + se.2 - S₀| + |y - (se.2 + xn)| + |s - (se.1 + y)| := by
      rw [hsplit]
      linarith [abs_add_le ((se.1 + se.2 - S₀) + (y - (se.2 + xn))) (s - (se.1 + y)),
        abs_add_le (se.1 + se.2 - S₀) (y - (se.2 + xn))]
    have h96mε3 : 96 * (m : ℝ) * ε ^ 3 ≤ 48 * ε ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_right hmε (sq_nonneg ε)
      have h96 : 96 * (m : ℝ) * ε ^ 3 = 96 * (((m : ℝ) * ε) * ε ^ 2) := by ring
      linarith
    have h28ε3 : 28 * ε ^ 3 ≤ 14 * ε ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_right hε_half (sq_nonneg ε)
      have h28 : 28 * ε ^ 3 = 28 * (ε * ε ^ 2) := by ring
      linarith
    have hcoeff_A0 : 3 * ε + 96 * (m : ℝ) * ε ^ 2 + 30 * ε ^ 2 + 96 * (m : ℝ) * ε ^ 3 +
        28 * ε ^ 3 ≤ 3 * ε + 96 * ((m + 1 : ℕ) : ℝ) * ε ^ 2 := by
      have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
      have hdist96 : 96 * ((m : ℝ) + 1) * ε ^ 2 = 96 * (m : ℝ) * ε ^ 2 + 96 * ε ^ 2 := by ring
      rw [hcast, hdist96]; linarith [sq_nonneg ε]
    have hcoeff_xn : 2 * ε + ε ^ 2 ≤ 3 * ε + 96 * ((m + 1 : ℕ) : ℝ) * ε ^ 2 := by
      have hε2 : ε ^ 2 ≤ ε := by nlinarith
      have hnonneg : 0 ≤ 96 * ((m + 1 : ℕ) : ℝ) * ε ^ 2 := by positivity
      linarith
    have hA_bound := mul_le_mul_of_nonneg_right hcoeff_A0 hA₀_nn
    have hxn_bound := mul_le_mul_of_nonneg_right hcoeff_xn (abs_nonneg xn)
    have hdist_A1 : (3 * ε + 96 * (m : ℝ) * ε ^ 2 + 30 * ε ^ 2 + 96 * (m : ℝ) * ε ^ 3 +
        28 * ε ^ 3) * A₀ = 3 * ε * A₀ + 96 * (m : ℝ) * ε ^ 2 * A₀ + 30 * ε ^ 2 * A₀ +
          96 * (m : ℝ) * ε ^ 3 * A₀ + 28 * ε ^ 3 * A₀ := by ring
    have hdist_xn1 : (2 * ε + ε ^ 2) * |xn| = 2 * ε * |xn| + ε ^ 2 * |xn| := by ring
    have hdist_rhs : (3 * ε + 96 * ((m + 1 : ℕ) : ℝ) * ε ^ 2) * (A₀ + |xn|) =
        (3 * ε + 96 * ((m + 1 : ℕ) : ℝ) * ε ^ 2) * A₀ +
          (3 * ε + 96 * ((m + 1 : ℕ) : ℝ) * ε ^ 2) * |xn| := by ring
    rw [hs_eq, hsum_x, hsum_abs, hdist_rhs]
    linarith

/-- Specialization of `abs_compSum3op_add_sub_sum_le` to default ties-to-even rounding `F.rn`. -/
theorem abs_compSum3op_rn_add_sub_sum_le {F : DekkerFormat} {n : ℕ} {x : Fin n → ℝ}
    (hx : ∀ i : Fin n, x i ∈ F.dekkerSet) (hovf : NoOverflowCompSum3op F F.rn x)
    (hnε : (n : ℝ) * F.unitRoundoff ≤ 1 / 2) :
    |(compSum3op F.rn x).1 + (compSum3op F.rn x).2 - ∑ i : Fin n, x i| ≤
      (2 * F.unitRoundoff + 96 * (n : ℝ) * F.unitRoundoff ^ 2) * ∑ i : Fin n, |x i| :=
  abs_compSum3op_add_sub_sum_le F.isOptimalRound_rn hx hovf hnε

/-- Specialization of `abs_compSum3op_fst_sub_sum_le` to default ties-to-even rounding `F.rn`. -/
theorem abs_compSum3op_rn_fst_sub_sum_le {F : DekkerFormat} {n : ℕ} {x : Fin n → ℝ}
    (hx : ∀ i : Fin n, x i ∈ F.dekkerSet) (hovf : NoOverflowCompSum3op F F.rn x)
    (hnε : (n : ℝ) * F.unitRoundoff ≤ 1 / 2) :
    |(compSum3op F.rn x).1 - ∑ i : Fin n, x i| ≤
      (3 * F.unitRoundoff + 96 * (n : ℝ) * F.unitRoundoff ^ 2) * ∑ i : Fin n, |x i| :=
  abs_compSum3op_fst_sub_sum_le F.isOptimalRound_rn hx hovf hnε

/-- Sharp index-dependent forward error bound on `|(s_n + e_n) - ∑ k, x_k|` for `compSum6op`. -/
theorem abs_compSum6op_add_sub_sum_le_sharp {F : DekkerFormat} {fl : ℝ → ℝ}
    (hb : F.base = 2) (hfl : IsOptimalRound F.dekkerSet fl) {n : ℕ} {x : Fin n → ℝ}
    (hx : ∀ i : Fin n, x i ∈ F.dekkerSet) (hovf : NoOverflowCompSum6op F fl x)
    (hnε : (n : ℝ) * F.unitRoundoff ^ 2 < 1) :
    |(compSum6op fl x).1 + (compSum6op fl x).2 - ∑ k : Fin n, x k| ≤
      F.unitRoundoff * (∑ k : Fin n, |x k|) +
        (∑ k : Fin n, (((n : ℝ) - 1 - (k.val : ℝ)) * F.unitRoundoff ^ 2 /
          (1 - ((n : ℝ) - 1 - (k.val : ℝ)) * F.unitRoundoff ^ 2)) * |x k|) +
        (∑ k : Fin n, (((n : ℝ) - 1 - (k.val : ℝ)) * F.unitRoundoff ^ 3 /
          (1 - ((n : ℝ) - 1 - (k.val : ℝ)) * F.unitRoundoff ^ 2)) * |x k|) := by
  obtain ⟨α, β, hα, hβ, heq⟩ := exists_perturbations_compSum6op hb hfl hx hovf
  rw [heq]; exact abs_compSum6opPerturbed_add_sub_sum_le_sharp x α β F.unitRoundoff_pos.le hnε hα hβ

/-- Concise end-to-end forward error bound on `|(s_n + e_n) - ∑ k, x_k|` for `compSum6op`. -/
theorem abs_compSum6op_add_sub_sum_le {F : DekkerFormat} {fl : ℝ → ℝ}
    (hb : F.base = 2) (hfl : IsOptimalRound F.dekkerSet fl) {n : ℕ} {x : Fin n → ℝ}
    (hx : ∀ i : Fin n, x i ∈ F.dekkerSet) (hovf : NoOverflowCompSum6op F fl x)
    (hnε : (n : ℝ) * F.unitRoundoff ^ 2 < 1) :
    |(compSum6op fl x).1 + (compSum6op fl x).2 - ∑ k : Fin n, x k| ≤
      F.unitRoundoff * (∑ k : Fin n, |x k|) +
        (((n : ℝ) - 1) * F.unitRoundoff ^ 2 / (1 - ((n : ℝ) - 1) * F.unitRoundoff ^ 2)) *
          (∑ k : Fin n, |x k|) +
        (((n : ℝ) - 1) * F.unitRoundoff ^ 3 / (1 - ((n : ℝ) - 1) * F.unitRoundoff ^ 2)) *
          (∑ k : Fin n, |x k|) := by
  obtain ⟨α, β, hα, hβ, heq⟩ := exists_perturbations_compSum6op hb hfl hx hovf
  rw [heq]; exact abs_compSum6opPerturbed_add_sub_sum_le x α β F.unitRoundoff_pos.le hnε hα hβ

/-- End-to-end forward error bound on `|s_n - ∑ k, x_k|` for `compSum6op` when only `s_n` is kept.
-/
theorem abs_compSum6op_fst_sub_sum_le {F : DekkerFormat} {fl : ℝ → ℝ}
    (hb : F.base = 2) (hfl : IsOptimalRound F.dekkerSet fl) {n : ℕ} {x : Fin n → ℝ}
    (hx : ∀ i : Fin n, x i ∈ F.dekkerSet) (hovf : NoOverflowCompSum6op F fl x)
    (hnε : (n : ℝ) * F.unitRoundoff ^ 2 < 1) :
    |(compSum6op fl x).1 - ∑ k : Fin n, x k| ≤
      (1 + F.unitRoundoff) * (F.unitRoundoff * (∑ k : Fin n, |x k|) +
        (((n : ℝ) - 1) * F.unitRoundoff ^ 2 / (1 - ((n : ℝ) - 1) * F.unitRoundoff ^ 2)) *
          (∑ k : Fin n, |x k|) +
        (((n : ℝ) - 1) * F.unitRoundoff ^ 3 / (1 - ((n : ℝ) - 1) * F.unitRoundoff ^ 2)) *
          (∑ k : Fin n, |x k|)) + F.unitRoundoff * |∑ k : Fin n, x k| := by
  obtain ⟨α, β, hα, hβ, heq⟩ := exists_perturbations_compSum6op hb hfl hx hovf
  rw [heq]; exact abs_compSum6opPerturbed_fst_sub_sum_le x α β F.unitRoundoff_pos.le hnε hα hβ

/-- Specialization of `abs_compSum6op_add_sub_sum_le_sharp` to `F.rn`. -/
theorem abs_compSum6op_rn_add_sub_sum_le_sharp {F : DekkerFormat} (hb : F.base = 2) {n : ℕ}
    {x : Fin n → ℝ} (hx : ∀ i : Fin n, x i ∈ F.dekkerSet) (hovf : NoOverflowCompSum6op F F.rn x)
    (hnε : (n : ℝ) * F.unitRoundoff ^ 2 < 1) :
    |(compSum6op F.rn x).1 + (compSum6op F.rn x).2 - ∑ k : Fin n, x k| ≤
      F.unitRoundoff * (∑ k : Fin n, |x k|) +
        (∑ k : Fin n, (((n : ℝ) - 1 - (k.val : ℝ)) * F.unitRoundoff ^ 2 /
          (1 - ((n : ℝ) - 1 - (k.val : ℝ)) * F.unitRoundoff ^ 2)) * |x k|) +
        (∑ k : Fin n, (((n : ℝ) - 1 - (k.val : ℝ)) * F.unitRoundoff ^ 3 /
          (1 - ((n : ℝ) - 1 - (k.val : ℝ)) * F.unitRoundoff ^ 2)) * |x k|) :=
  abs_compSum6op_add_sub_sum_le_sharp hb F.isOptimalRound_rn hx hovf hnε

/-- Specialization of `abs_compSum6op_add_sub_sum_le` to `F.rn`. -/
theorem abs_compSum6op_rn_add_sub_sum_le {F : DekkerFormat} (hb : F.base = 2) {n : ℕ}
    {x : Fin n → ℝ} (hx : ∀ i : Fin n, x i ∈ F.dekkerSet) (hovf : NoOverflowCompSum6op F F.rn x)
    (hnε : (n : ℝ) * F.unitRoundoff ^ 2 < 1) :
    |(compSum6op F.rn x).1 + (compSum6op F.rn x).2 - ∑ k : Fin n, x k| ≤
      F.unitRoundoff * (∑ k : Fin n, |x k|) +
        (((n : ℝ) - 1) * F.unitRoundoff ^ 2 / (1 - ((n : ℝ) - 1) * F.unitRoundoff ^ 2)) *
          (∑ k : Fin n, |x k|) +
        (((n : ℝ) - 1) * F.unitRoundoff ^ 3 / (1 - ((n : ℝ) - 1) * F.unitRoundoff ^ 2)) *
          (∑ k : Fin n, |x k|) :=
  abs_compSum6op_add_sub_sum_le hb F.isOptimalRound_rn hx hovf hnε

/-- Specialization of `abs_compSum6op_fst_sub_sum_le` to `F.rn`. -/
theorem abs_compSum6op_rn_fst_sub_sum_le {F : DekkerFormat} (hb : F.base = 2) {n : ℕ}
    {x : Fin n → ℝ} (hx : ∀ i : Fin n, x i ∈ F.dekkerSet) (hovf : NoOverflowCompSum6op F F.rn x)
    (hnε : (n : ℝ) * F.unitRoundoff ^ 2 < 1) :
    |(compSum6op F.rn x).1 - ∑ k : Fin n, x k| ≤
      (1 + F.unitRoundoff) * (F.unitRoundoff * (∑ k : Fin n, |x k|) +
        (((n : ℝ) - 1) * F.unitRoundoff ^ 2 / (1 - ((n : ℝ) - 1) * F.unitRoundoff ^ 2)) *
          (∑ k : Fin n, |x k|) +
        (((n : ℝ) - 1) * F.unitRoundoff ^ 3 / (1 - ((n : ℝ) - 1) * F.unitRoundoff ^ 2)) *
          (∑ k : Fin n, |x k|)) + F.unitRoundoff * |∑ k : Fin n, x k| :=
  abs_compSum6op_fst_sub_sum_le hb F.isOptimalRound_rn hx hovf hnε

/-- Sharp index-dependent forward error bound on `|(s_n + e_n) - ∑ k, x_k|` for `compSumDouble6op`.
-/
theorem abs_compSumDouble6op_add_sub_sum_le_sharp {F : DekkerFormat}
    {fl : ℝ → ℝ} (hb : F.base = 2) (hfl : IsOptimalRound F.dekkerSet fl) {n : ℕ}
    {x : Fin n → ℝ} (hx : ∀ i : Fin n, x i ∈ F.dekkerSet)
    (hovf : NoOverflowCompSumDouble6op F fl x)
    (hnσ : (n : ℝ) * double6opSigma F.unitRoundoff < 1) :
    |(compSumDouble6op fl x).1 + (compSumDouble6op fl x).2 - ∑ k : Fin n, x k| ≤
      double6opTau F.unitRoundoff * (∑ k : Fin n, |x k|) +
        (∑ k : Fin n, (((n : ℝ) - 1 - (k.val : ℝ)) * double6opSigma F.unitRoundoff /
          (1 - ((n : ℝ) - 1 - (k.val : ℝ)) * double6opSigma F.unitRoundoff)) * |x k|) +
        (∑ k : Fin n, (((n : ℝ) - 1 - (k.val : ℝ)) * double6opSigma F.unitRoundoff *
          double6opTau F.unitRoundoff /
          (1 - ((n : ℝ) - 1 - (k.val : ℝ)) * double6opSigma F.unitRoundoff)) * |x k|) := by
  obtain ⟨α, β, γ, hα, hβ, hγ, heq⟩ := exists_perturbations_compSumDouble6op hb hfl hx hovf
  rw [heq]; exact abs_compSumDouble6opPerturbed_add_sub_sum_le_sharp x α β γ
    F.unitRoundoff_pos.le hnσ hα hβ hγ

/-- Concise end-to-end forward error bound on `|(s_n + e_n) - ∑ k, x_k|` for `compSumDouble6op`. -/
theorem abs_compSumDouble6op_add_sub_sum_le {F : DekkerFormat} {fl : ℝ → ℝ}
    (hb : F.base = 2) (hfl : IsOptimalRound F.dekkerSet fl) {n : ℕ} {x : Fin n → ℝ}
    (hx : ∀ i : Fin n, x i ∈ F.dekkerSet) (hovf : NoOverflowCompSumDouble6op F fl x)
    (hnσ : (n : ℝ) * double6opSigma F.unitRoundoff < 1) :
    |(compSumDouble6op fl x).1 + (compSumDouble6op fl x).2 - ∑ k : Fin n, x k| ≤
      double6opTau F.unitRoundoff * (∑ k : Fin n, |x k|) +
        (((n : ℝ) - 1) * double6opSigma F.unitRoundoff /
          (1 - ((n : ℝ) - 1) * double6opSigma F.unitRoundoff)) * (∑ k : Fin n, |x k|) +
        (((n : ℝ) - 1) * double6opSigma F.unitRoundoff * double6opTau F.unitRoundoff /
          (1 - ((n : ℝ) - 1) * double6opSigma F.unitRoundoff)) * (∑ k : Fin n, |x k|) := by
  obtain ⟨α, β, γ, hα, hβ, hγ, heq⟩ := exists_perturbations_compSumDouble6op hb hfl hx hovf
  rw [heq]; exact abs_compSumDouble6opPerturbed_add_sub_sum_le x α β γ
    F.unitRoundoff_pos.le hnσ hα hβ hγ

/-- End-to-end forward error bound on `|s_n - ∑ k, x_k|` for `compSumDouble6op` when keeping `s_n`.
-/
theorem abs_compSumDouble6op_fst_sub_sum_le {F : DekkerFormat} {fl : ℝ → ℝ}
    (hb : F.base = 2) (hfl : IsOptimalRound F.dekkerSet fl) {n : ℕ} {x : Fin n → ℝ}
    (hx : ∀ i : Fin n, x i ∈ F.dekkerSet) (hovf : NoOverflowCompSumDouble6op F fl x)
    (hnσ : (n : ℝ) * double6opSigma F.unitRoundoff < 1) :
    |(compSumDouble6op fl x).1 - ∑ k : Fin n, x k| ≤
      (1 + F.unitRoundoff) * (double6opTau F.unitRoundoff * (∑ k : Fin n, |x k|) +
        (((n : ℝ) - 1) * double6opSigma F.unitRoundoff /
          (1 - ((n : ℝ) - 1) * double6opSigma F.unitRoundoff)) * (∑ k : Fin n, |x k|) +
        (((n : ℝ) - 1) * double6opSigma F.unitRoundoff * double6opTau F.unitRoundoff /
          (1 - ((n : ℝ) - 1) * double6opSigma F.unitRoundoff)) * (∑ k : Fin n, |x k|)) +
      F.unitRoundoff * |∑ k : Fin n, x k| := by
  obtain ⟨α, β, γ, hα, hβ, hγ, heq⟩ := exists_perturbations_compSumDouble6op hb hfl hx hovf
  rw [heq]; exact abs_compSumDouble6opPerturbed_fst_sub_sum_le x α β γ
    F.unitRoundoff_pos.le hnσ hα hβ hγ

/-- Specialization of `abs_compSumDouble6op_add_sub_sum_le_sharp` to `F.rn`. -/
theorem abs_compSumDouble6op_rn_add_sub_sum_le_sharp {F : DekkerFormat} (hb : F.base = 2) {n : ℕ}
    {x : Fin n → ℝ} (hx : ∀ i : Fin n, x i ∈ F.dekkerSet)
    (hovf : NoOverflowCompSumDouble6op F F.rn x)
    (hnσ : (n : ℝ) * double6opSigma F.unitRoundoff < 1) :
    |(compSumDouble6op F.rn x).1 + (compSumDouble6op F.rn x).2 - ∑ k : Fin n, x k| ≤
      double6opTau F.unitRoundoff * (∑ k : Fin n, |x k|) +
        (∑ k : Fin n, (((n : ℝ) - 1 - (k.val : ℝ)) * double6opSigma F.unitRoundoff /
          (1 - ((n : ℝ) - 1 - (k.val : ℝ)) * double6opSigma F.unitRoundoff)) * |x k|) +
        (∑ k : Fin n, (((n : ℝ) - 1 - (k.val : ℝ)) * double6opSigma F.unitRoundoff *
          double6opTau F.unitRoundoff /
          (1 - ((n : ℝ) - 1 - (k.val : ℝ)) * double6opSigma F.unitRoundoff)) * |x k|) :=
  abs_compSumDouble6op_add_sub_sum_le_sharp hb F.isOptimalRound_rn hx hovf hnσ

/-- Specialization of `abs_compSumDouble6op_add_sub_sum_le` to `F.rn`. -/
theorem abs_compSumDouble6op_rn_add_sub_sum_le {F : DekkerFormat} (hb : F.base = 2) {n : ℕ}
    {x : Fin n → ℝ} (hx : ∀ i : Fin n, x i ∈ F.dekkerSet)
    (hovf : NoOverflowCompSumDouble6op F F.rn x)
    (hnσ : (n : ℝ) * double6opSigma F.unitRoundoff < 1) :
    |(compSumDouble6op F.rn x).1 + (compSumDouble6op F.rn x).2 - ∑ k : Fin n, x k| ≤
      double6opTau F.unitRoundoff * (∑ k : Fin n, |x k|) +
        (((n : ℝ) - 1) * double6opSigma F.unitRoundoff /
          (1 - ((n : ℝ) - 1) * double6opSigma F.unitRoundoff)) * (∑ k : Fin n, |x k|) +
        (((n : ℝ) - 1) * double6opSigma F.unitRoundoff * double6opTau F.unitRoundoff /
          (1 - ((n : ℝ) - 1) * double6opSigma F.unitRoundoff)) * (∑ k : Fin n, |x k|) :=
  abs_compSumDouble6op_add_sub_sum_le hb F.isOptimalRound_rn hx hovf hnσ

/-- Specialization of `abs_compSumDouble6op_fst_sub_sum_le` to `F.rn`. -/
theorem abs_compSumDouble6op_rn_fst_sub_sum_le {F : DekkerFormat} (hb : F.base = 2) {n : ℕ}
    {x : Fin n → ℝ} (hx : ∀ i : Fin n, x i ∈ F.dekkerSet)
    (hovf : NoOverflowCompSumDouble6op F F.rn x)
    (hnσ : (n : ℝ) * double6opSigma F.unitRoundoff < 1) :
    |(compSumDouble6op F.rn x).1 - ∑ k : Fin n, x k| ≤
      (1 + F.unitRoundoff) * (double6opTau F.unitRoundoff * (∑ k : Fin n, |x k|) +
        (((n : ℝ) - 1) * double6opSigma F.unitRoundoff /
          (1 - ((n : ℝ) - 1) * double6opSigma F.unitRoundoff)) * (∑ k : Fin n, |x k|) +
        (((n : ℝ) - 1) * double6opSigma F.unitRoundoff * double6opTau F.unitRoundoff /
          (1 - ((n : ℝ) - 1) * double6opSigma F.unitRoundoff)) * (∑ k : Fin n, |x k|)) +
      F.unitRoundoff * |∑ k : Fin n, x k| :=
  abs_compSumDouble6op_fst_sub_sum_le hb F.isOptimalRound_rn hx hovf hnσ

/-- Sharp index-dependent forward error bound on `|(s_n + e_n) - ∑ k, x_k|` for `compSumTriple6op`.
-/
theorem abs_compSumTriple6op_add_sub_sum_le_sharp {F : DekkerFormat}
    {fl : ℝ → ℝ} (hb : F.base = 2) (hfl : IsOptimalRound F.dekkerSet fl) {n : ℕ}
    {x : Fin n → ℝ} (hx : ∀ i : Fin n, x i ∈ F.dekkerSet)
    (hovf : NoOverflowCompSumTriple6op F fl x)
    (hnσ : (n : ℝ) * triple6opSigma F.unitRoundoff < 1) :
    |(compSumTriple6op fl x).1 + (compSumTriple6op fl x).2 - ∑ k : Fin n, x k| ≤
      triple6opTau F.unitRoundoff * (∑ k : Fin n, |x k|) +
        (∑ k : Fin n, (((n : ℝ) - 1 - (k.val : ℝ)) * triple6opSigma F.unitRoundoff /
          (1 - ((n : ℝ) - 1 - (k.val : ℝ)) * triple6opSigma F.unitRoundoff)) * |x k|) +
        (∑ k : Fin n, (((n : ℝ) - 1 - (k.val : ℝ)) * triple6opSigma F.unitRoundoff *
          triple6opTau F.unitRoundoff /
          (1 - ((n : ℝ) - 1 - (k.val : ℝ)) * triple6opSigma F.unitRoundoff)) * |x k|) := by
  obtain ⟨α, β, γ, η, hα, hβ, hγ, hη, heq⟩ := exists_perturbations_compSumTriple6op hb hfl hx hovf
  rw [heq]; exact abs_compSumTriple6opPerturbed_add_sub_sum_le_sharp x α β γ η
    F.unitRoundoff_pos.le hnσ hα hβ hγ hη

/-- Concise end-to-end forward error bound on `|(s_n + e_n) - ∑ k, x_k|` for `compSumTriple6op`. -/
theorem abs_compSumTriple6op_add_sub_sum_le {F : DekkerFormat} {fl : ℝ → ℝ}
    (hb : F.base = 2) (hfl : IsOptimalRound F.dekkerSet fl) {n : ℕ} {x : Fin n → ℝ}
    (hx : ∀ i : Fin n, x i ∈ F.dekkerSet) (hovf : NoOverflowCompSumTriple6op F fl x)
    (hnσ : (n : ℝ) * triple6opSigma F.unitRoundoff < 1) :
    |(compSumTriple6op fl x).1 + (compSumTriple6op fl x).2 - ∑ k : Fin n, x k| ≤
      triple6opTau F.unitRoundoff * (∑ k : Fin n, |x k|) +
        (((n : ℝ) - 1) * triple6opSigma F.unitRoundoff /
          (1 - ((n : ℝ) - 1) * triple6opSigma F.unitRoundoff)) * (∑ k : Fin n, |x k|) +
        (((n : ℝ) - 1) * triple6opSigma F.unitRoundoff * triple6opTau F.unitRoundoff /
          (1 - ((n : ℝ) - 1) * triple6opSigma F.unitRoundoff)) * (∑ k : Fin n, |x k|) := by
  obtain ⟨α, β, γ, η, hα, hβ, hγ, hη, heq⟩ := exists_perturbations_compSumTriple6op hb hfl hx hovf
  rw [heq]; exact abs_compSumTriple6opPerturbed_add_sub_sum_le x α β γ η
    F.unitRoundoff_pos.le hnσ hα hβ hγ hη

/-- End-to-end forward error bound on `|s_n - ∑ k, x_k|` for `compSumTriple6op` when keeping `s_n`.
-/
theorem abs_compSumTriple6op_fst_sub_sum_le {F : DekkerFormat} {fl : ℝ → ℝ}
    (hb : F.base = 2) (hfl : IsOptimalRound F.dekkerSet fl) {n : ℕ} {x : Fin n → ℝ}
    (hx : ∀ i : Fin n, x i ∈ F.dekkerSet) (hovf : NoOverflowCompSumTriple6op F fl x)
    (hnσ : (n : ℝ) * triple6opSigma F.unitRoundoff < 1) :
    |(compSumTriple6op fl x).1 - ∑ k : Fin n, x k| ≤
      (1 + F.unitRoundoff) * (triple6opTau F.unitRoundoff * (∑ k : Fin n, |x k|) +
        (((n : ℝ) - 1) * triple6opSigma F.unitRoundoff /
          (1 - ((n : ℝ) - 1) * triple6opSigma F.unitRoundoff)) * (∑ k : Fin n, |x k|) +
        (((n : ℝ) - 1) * triple6opSigma F.unitRoundoff * triple6opTau F.unitRoundoff /
          (1 - ((n : ℝ) - 1) * triple6opSigma F.unitRoundoff)) * (∑ k : Fin n, |x k|)) +
      F.unitRoundoff * |∑ k : Fin n, x k| := by
  obtain ⟨α, β, γ, η, hα, hβ, hγ, hη, heq⟩ := exists_perturbations_compSumTriple6op hb hfl hx hovf
  rw [heq]; exact abs_compSumTriple6opPerturbed_fst_sub_sum_le x α β γ η
    F.unitRoundoff_pos.le hnσ hα hβ hγ hη

/-- Specialization of `abs_compSumTriple6op_add_sub_sum_le_sharp` to `F.rn`. -/
theorem abs_compSumTriple6op_rn_add_sub_sum_le_sharp {F : DekkerFormat} (hb : F.base = 2) {n : ℕ}
    {x : Fin n → ℝ} (hx : ∀ i : Fin n, x i ∈ F.dekkerSet)
    (hovf : NoOverflowCompSumTriple6op F F.rn x)
    (hnσ : (n : ℝ) * triple6opSigma F.unitRoundoff < 1) :
    |(compSumTriple6op F.rn x).1 + (compSumTriple6op F.rn x).2 - ∑ k : Fin n, x k| ≤
      triple6opTau F.unitRoundoff * (∑ k : Fin n, |x k|) +
        (∑ k : Fin n, (((n : ℝ) - 1 - (k.val : ℝ)) * triple6opSigma F.unitRoundoff /
          (1 - ((n : ℝ) - 1 - (k.val : ℝ)) * triple6opSigma F.unitRoundoff)) * |x k|) +
        (∑ k : Fin n, (((n : ℝ) - 1 - (k.val : ℝ)) * triple6opSigma F.unitRoundoff *
          triple6opTau F.unitRoundoff /
          (1 - ((n : ℝ) - 1 - (k.val : ℝ)) * triple6opSigma F.unitRoundoff)) * |x k|) :=
  abs_compSumTriple6op_add_sub_sum_le_sharp hb F.isOptimalRound_rn hx hovf hnσ

/-- Specialization of `abs_compSumTriple6op_add_sub_sum_le` to `F.rn`. -/
theorem abs_compSumTriple6op_rn_add_sub_sum_le {F : DekkerFormat} (hb : F.base = 2) {n : ℕ}
    {x : Fin n → ℝ} (hx : ∀ i : Fin n, x i ∈ F.dekkerSet)
    (hovf : NoOverflowCompSumTriple6op F F.rn x)
    (hnσ : (n : ℝ) * triple6opSigma F.unitRoundoff < 1) :
    |(compSumTriple6op F.rn x).1 + (compSumTriple6op F.rn x).2 - ∑ k : Fin n, x k| ≤
      triple6opTau F.unitRoundoff * (∑ k : Fin n, |x k|) +
        (((n : ℝ) - 1) * triple6opSigma F.unitRoundoff /
          (1 - ((n : ℝ) - 1) * triple6opSigma F.unitRoundoff)) * (∑ k : Fin n, |x k|) +
        (((n : ℝ) - 1) * triple6opSigma F.unitRoundoff * triple6opTau F.unitRoundoff /
          (1 - ((n : ℝ) - 1) * triple6opSigma F.unitRoundoff)) * (∑ k : Fin n, |x k|) :=
  abs_compSumTriple6op_add_sub_sum_le hb F.isOptimalRound_rn hx hovf hnσ

/-- Specialization of `abs_compSumTriple6op_fst_sub_sum_le` to `F.rn`. -/
theorem abs_compSumTriple6op_rn_fst_sub_sum_le {F : DekkerFormat} (hb : F.base = 2) {n : ℕ}
    {x : Fin n → ℝ} (hx : ∀ i : Fin n, x i ∈ F.dekkerSet)
    (hovf : NoOverflowCompSumTriple6op F F.rn x)
    (hnσ : (n : ℝ) * triple6opSigma F.unitRoundoff < 1) :
    |(compSumTriple6op F.rn x).1 - ∑ k : Fin n, x k| ≤
      (1 + F.unitRoundoff) * (triple6opTau F.unitRoundoff * (∑ k : Fin n, |x k|) +
        (((n : ℝ) - 1) * triple6opSigma F.unitRoundoff /
          (1 - ((n : ℝ) - 1) * triple6opSigma F.unitRoundoff)) * (∑ k : Fin n, |x k|) +
        (((n : ℝ) - 1) * triple6opSigma F.unitRoundoff * triple6opTau F.unitRoundoff /
          (1 - ((n : ℝ) - 1) * triple6opSigma F.unitRoundoff)) * (∑ k : Fin n, |x k|)) +
      F.unitRoundoff * |∑ k : Fin n, x k| :=
  abs_compSumTriple6op_fst_sub_sum_le hb F.isOptimalRound_rn hx hovf hnσ

/-! ### Precision scaling, format hierarchy, and reference-sum validation bounds -/

/-- In any binary Dekker format (`F.base = 2`), the unit roundoff equals `2 ^ (-F.prec)`. -/
theorem DekkerFormat.unitRoundoff_eq_two_zpow_neg_prec {F : DekkerFormat} (hb : F.base = 2) :
    F.unitRoundoff = (2 : ℝ) ^ (-(F.prec : ℤ)) := by
  rw [F.unitRoundoff_def, hb, Nat.cast_ofNat, show (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℤ) by norm_num,
    ← zpow_add₀ (by norm_num)]; congr 1; ring

/-- Doubling mantissa precision (`F₂.prec = 2 * F₁.prec`) in binary formats squares unit roundoff.
-/
theorem unitRoundoff_double_prec_eq_sq {F₁ F₂ : DekkerFormat} (hb₁ : F₁.base = 2)
    (hb₂ : F₂.base = 2) (hprec : F₂.prec = 2 * F₁.prec) :
    F₂.unitRoundoff = F₁.unitRoundoff ^ 2 := by
  rw [F₁.unitRoundoff_eq_two_zpow_neg_prec hb₁, F₂.unitRoundoff_eq_two_zpow_neg_prec hb₂, hprec,
    sq, ← zpow_add₀ (by norm_num)]; congr 1; push_cast; ring

/-- Monotonicity of `dekkerSet` under format widening. -/
theorem DekkerFormat.dekkerSet_mono {F₁ F₂ : DekkerFormat} (hb : F₁.base = F₂.base)
    (hprec : F₁.prec ≤ F₂.prec) (hemin : F₂.emin ≤ F₁.emin) (hemax : F₁.emax ≤ F₂.emax) :
    F₁.dekkerSet ⊆ F₂.dekkerSet := by
  intro x hx
  rcases (F₁.mem_dekkerSet_iff_exists_mant_exp x).mp hx with ⟨m, e, hm, hlo, hhi, rfl⟩
  have hmb : F₁.mantBound ≤ F₂.mantBound := by
    rw [F₁.mantBound_def, F₂.mantBound_def, hb]; exact pow_le_pow_right₀ F₂.one_lt_base_int.le hprec
  exact (F₂.mem_dekkerSet_iff_exists_mant_exp _).mpr
    ⟨m, e, lt_of_lt_of_le hm hmb, le_trans hemin hlo, le_trans hhi hemax, by rw [hb]⟩

/-- Every single-precision (`binary32Format`) representable number is in `binary64Format.dekkerSet`.
-/
theorem binary32Format_dekkerSet_subset_binary64Format :
    binary32Format.dekkerSet ⊆ binary64Format.dekkerSet :=
  DekkerFormat.dekkerSet_mono (by simp) (by simp) (by simp) (by simp)

/-- Every double-precision (`binary64Format`) representable number is in
`extended80Format.dekkerSet`. -/
theorem binary64Format_dekkerSet_subset_extended80Format :
    binary64Format.dekkerSet ⊆ extended80Format.dekkerSet :=
  DekkerFormat.dekkerSet_mono (by simp) (by simp) (by simp) (by simp)

/-- Triangle-inequality bound bounding `|S - s_tilde|` via a reference sum `S_ref`. -/
theorem abs_calcSum_sub_trueSum_le_refSum (S S_ref s_tilde : ℝ) :
    |S - s_tilde| ≤ |S - S_ref| + |S_ref - s_tilde| := by
  simpa only [sub_add_sub_cancel] using abs_add_le (S - S_ref) (S_ref - s_tilde)

/-- Exact squared unit-roundoff scaling factor `2 ^ (-22)` between `extended80Format` and
`binary64Format`. -/
theorem extended80Format_unitRoundoff_sq_eq :
    extended80Format.unitRoundoff ^ 2 = (2 : ℝ) ^ (-22 : ℤ) * binary64Format.unitRoundoff ^ 2 := by
  rw [extended80Format_unitRoundoff, binary64Format_unitRoundoff, sq, sq,
    ← zpow_add₀ (by norm_num), ← zpow_add₀ (by norm_num), ← zpow_add₀ (by norm_num)]; norm_num

/-- True-sum error bound via an `extended80Format` double-6op reference sum on `binary64Format`
inputs. -/
theorem abs_sub_sum_le_add_compSumDouble6op_extended80 (S : ℝ) {n : ℕ} {x : Fin n → ℝ}
    (hx : ∀ i : Fin n, x i ∈ binary64Format.dekkerSet)
    (hovf : NoOverflowCompSumDouble6op extended80Format extended80Format.rn x)
    (hnσ : (n : ℝ) * double6opSigma extended80Format.unitRoundoff < 1) :
    |S - ∑ k : Fin n, x k| ≤
      |S - ((compSumDouble6op extended80Format.rn x).1 +
          (compSumDouble6op extended80Format.rn x).2)| +
        (double6opTau extended80Format.unitRoundoff * (∑ k : Fin n, |x k|) +
          (((n : ℝ) - 1) * double6opSigma extended80Format.unitRoundoff /
            (1 - ((n : ℝ) - 1) * double6opSigma extended80Format.unitRoundoff)) *
            (∑ k : Fin n, |x k|) +
          (((n : ℝ) - 1) * double6opSigma extended80Format.unitRoundoff *
            double6opTau extended80Format.unitRoundoff /
            (1 - ((n : ℝ) - 1) * double6opSigma extended80Format.unitRoundoff)) *
            (∑ k : Fin n, |x k|)) := by
  have htri := abs_calcSum_sub_trueSum_le_refSum S
    ((compSumDouble6op extended80Format.rn x).1 + (compSumDouble6op extended80Format.rn x).2)
    (∑ k : Fin n, x k)
  have href := abs_compSumDouble6op_rn_add_sub_sum_le extended80Format_base
    (fun i ↦ binary64Format_dekkerSet_subset_extended80Format (hx i)) hovf hnσ
  linarith

/-! ### Perturbed-input compensated summation bound for dynamical system integration -/

/-- Forward error bound for `compSumDouble6op` applied to perturbed addends `xHat` satisfying
`|xHat i - x i| ≤ F.unitRoundoff * |x i|` (such as rounded time-step increments `fl (h * V_i)` or
`fl (h * A_i)` in Section 5.3, lines 2864–2876). -/
theorem abs_compSumDouble6op_perturbed_inputs_sub_sum_le {F : DekkerFormat}
    {fl : ℝ → ℝ} (hb : F.base = 2) (hfl : IsOptimalRound F.dekkerSet fl) {n : ℕ}
    {x xHat : Fin n → ℝ} (hxHat : ∀ i : Fin n, xHat i ∈ F.dekkerSet)
    (hpert : ∀ i : Fin n, |xHat i - x i| ≤ F.unitRoundoff * |x i|)
    (hovf : NoOverflowCompSumDouble6op F fl xHat)
    (hnσ : (n : ℝ) * double6opSigma F.unitRoundoff < 1) :
    |(compSumDouble6op fl xHat).1 + (compSumDouble6op fl xHat).2 - ∑ k : Fin n, x k| ≤
      (double6opTau F.unitRoundoff +
        ((n : ℝ) - 1) * double6opSigma F.unitRoundoff /
          (1 - ((n : ℝ) - 1) * double6opSigma F.unitRoundoff) +
        ((n : ℝ) - 1) * double6opSigma F.unitRoundoff * double6opTau F.unitRoundoff /
          (1 - ((n : ℝ) - 1) * double6opSigma F.unitRoundoff)) *
        ((1 + F.unitRoundoff) * ∑ k : Fin n, |x k|) +
      F.unitRoundoff * ∑ k : Fin n, |x k| := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have htri := abs_calcSum_sub_trueSum_le_refSum
      ((compSumDouble6op fl xHat).1 + (compSumDouble6op fl xHat).2)
      (∑ k : Fin n, xHat k) (∑ k : Fin n, x k)
    have hcomp := abs_compSumDouble6op_add_sub_sum_le hb hfl hxHat hovf hnσ
    have hn1_nn : (0 : ℝ) ≤ (n : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have hσ_nn : 0 ≤ double6opSigma F.unitRoundoff := double6opSigma_nonneg F.unitRoundoff_pos.le
    have hτ_nn : 0 ≤ double6opTau F.unitRoundoff := double6opTau_nonneg _
    have hden_pos : 0 < 1 - ((n : ℝ) - 1) * double6opSigma F.unitRoundoff := by
      have : ((n : ℝ) - 1) * double6opSigma F.unitRoundoff ≤
          (n : ℝ) * double6opSigma F.unitRoundoff :=
        mul_le_mul_of_nonneg_right (by linarith) hσ_nn
      linarith
    set C : ℝ := double6opTau F.unitRoundoff +
      ((n : ℝ) - 1) * double6opSigma F.unitRoundoff /
        (1 - ((n : ℝ) - 1) * double6opSigma F.unitRoundoff) +
      ((n : ℝ) - 1) * double6opSigma F.unitRoundoff * double6opTau F.unitRoundoff /
        (1 - ((n : ℝ) - 1) * double6opSigma F.unitRoundoff)
    have hC_nn : 0 ≤ C := by
      dsimp only [C]
      have h1 : 0 ≤ ((n : ℝ) - 1) * double6opSigma F.unitRoundoff /
          (1 - ((n : ℝ) - 1) * double6opSigma F.unitRoundoff) :=
        div_nonneg (mul_nonneg hn1_nn hσ_nn) hden_pos.le
      have h2 : 0 ≤ ((n : ℝ) - 1) * double6opSigma F.unitRoundoff * double6opTau F.unitRoundoff /
          (1 - ((n : ℝ) - 1) * double6opSigma F.unitRoundoff) :=
        div_nonneg (mul_nonneg (mul_nonneg hn1_nn hσ_nn) hτ_nn) hden_pos.le
      linarith
    have hdist : C * ∑ k : Fin n, |xHat k| =
        double6opTau F.unitRoundoff * (∑ k : Fin n, |xHat k|) +
          (((n : ℝ) - 1) * double6opSigma F.unitRoundoff /
            (1 - ((n : ℝ) - 1) * double6opSigma F.unitRoundoff)) * (∑ k : Fin n, |xHat k|) +
          (((n : ℝ) - 1) * double6opSigma F.unitRoundoff * double6opTau F.unitRoundoff /
            (1 - ((n : ℝ) - 1) * double6opSigma F.unitRoundoff)) * (∑ k : Fin n, |xHat k|) := by
      dsimp only [C]; ring
    have habs_sum : ∑ k : Fin n, |xHat k| ≤ (1 + F.unitRoundoff) * ∑ k : Fin n, |x k| := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have hk := abs_add_le (xHat k - x k) (x k)
      rw [sub_add_cancel] at hk
      linarith [hpert k]
    have hdiff_sum : |∑ k : Fin n, xHat k - ∑ k : Fin n, x k| ≤
        F.unitRoundoff * ∑ k : Fin n, |x k| := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ hpert k)
    have hmul := mul_le_mul_of_nonneg_left habs_sum hC_nn
    dsimp only [C] at hmul hdist
    linarith

/-! ### Joint intended-domain IEEE non-vacuity and cancellation separation -/

private lemma two_pow_twenty_preconditions_of_le {ε : ℝ} (hε₀ : 0 ≤ ε)
    (hε_hi : ε ≤ (2 : ℝ) ^ (-24 : ℤ)) :
    (2 ^ 20 : ℝ) * ε < 1 ∧ (2 ^ 20 : ℝ) * ε ^ 2 < 1 ∧
      (2 ^ 20 : ℝ) * double6opSigma ε < 1 ∧ (2 ^ 20 : ℝ) * triple6opSigma ε < 1 := by
  have h20_mul : (2 ^ 20 : ℝ) * (2 : ℝ) ^ (-24 : ℤ) = 1 / 16 := by
    rw [show (2 ^ 20 : ℝ) = (2 : ℝ) ^ (20 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]; norm_num
  have hε_16 : ε ≤ 1 / 16 := le_trans hε_hi
    (le_trans (zpow_le_zpow_right₀ (by norm_num) (by omega : (-24 : ℤ) ≤ -4)) (by norm_num))
  have h1 : (2 ^ 20 : ℝ) * ε ≤ 1 / 16 :=
    (mul_le_mul_of_nonneg_left hε_hi (by positivity)).trans_eq h20_mul
  have hsq : ε ^ 2 ≤ ε := by nlinarith
  have hcu : ε ^ 3 ≤ (1 / 16) * ε := by rw [show ε ^ 3 = ε ^ 2 * ε by ring]; nlinarith [sq_nonneg ε]
  have hqu : ε ^ 4 ≤ (1 / 16) * ε := by
    rw [show ε ^ 4 = ε ^ 3 * ε by ring]; nlinarith [pow_nonneg hε₀ 3]
  have hd : double6opSigma ε ≤ ε := by rw [double6opSigma_def]; nlinarith
  have ht : triple6opSigma ε ≤ ε := by rw [triple6opSigma_def]; nlinarith
  exact ⟨by linarith,
    by linarith [mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ 2 ^ 20)],
    by linarith [mul_le_mul_of_nonneg_left hd (by positivity : (0 : ℝ) ≤ 2 ^ 20)],
    by linarith [mul_le_mul_of_nonneg_left ht (by positivity : (0 : ℝ) ≤ 2 ^ 20)]⟩

/-- At `n = 2 ^ 20`, `binary32Format` satisfies all four summation step-count preconditions. -/
theorem binary32Format_two_pow_twenty_preconditions :
    (2 ^ 20 : ℝ) * binary32Format.unitRoundoff < 1 ∧
      (2 ^ 20 : ℝ) * binary32Format.unitRoundoff ^ 2 < 1 ∧
      (2 ^ 20 : ℝ) * double6opSigma binary32Format.unitRoundoff < 1 ∧
      (2 ^ 20 : ℝ) * triple6opSigma binary32Format.unitRoundoff < 1 :=
  two_pow_twenty_preconditions_of_le binary32Format.unitRoundoff_pos.le
    (le_of_eq binary32Format_unitRoundoff)

/-- At `n = 2 ^ 20`, `binary64Format` satisfies all four summation step-count preconditions. -/
theorem binary64Format_two_pow_twenty_preconditions :
    (2 ^ 20 : ℝ) * binary64Format.unitRoundoff < 1 ∧
      (2 ^ 20 : ℝ) * binary64Format.unitRoundoff ^ 2 < 1 ∧
      (2 ^ 20 : ℝ) * double6opSigma binary64Format.unitRoundoff < 1 ∧
      (2 ^ 20 : ℝ) * triple6opSigma binary64Format.unitRoundoff < 1 :=
  two_pow_twenty_preconditions_of_le binary64Format.unitRoundoff_pos.le <| by
    rw [binary64Format_unitRoundoff]; exact zpow_le_zpow_right₀ (by norm_num) (by omega)

/-- At `n = 2 ^ 20`, `extended80Format` satisfies all four summation step-count preconditions. -/
theorem extended80Format_two_pow_twenty_preconditions :
    (2 ^ 20 : ℝ) * extended80Format.unitRoundoff < 1 ∧
      (2 ^ 20 : ℝ) * extended80Format.unitRoundoff ^ 2 < 1 ∧
      (2 ^ 20 : ℝ) * double6opSigma extended80Format.unitRoundoff < 1 ∧
      (2 ^ 20 : ℝ) * triple6opSigma extended80Format.unitRoundoff < 1 :=
  two_pow_twenty_preconditions_of_le extended80Format.unitRoundoff_pos.le <| by
    rw [extended80Format_unitRoundoff]; exact zpow_le_zpow_right₀ (by norm_num) (by omega)

private lemma binary32Format_two_pow_thirty_le_maxVal :
    (2 : ℝ) ^ (30 : ℤ) ≤ binary32Format.maxVal := by
  rw [DekkerFormat.maxVal_def, DekkerFormat.mantBound_def, binary32Format_base,
    binary32Format_prec, binary32Format_emax]
  have hzpow : (2 : ℝ) ^ (30 : ℤ) ≤ ((2 : ℕ) : ℝ) ^ (104 : ℤ) := by
    simpa using zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : (30 : ℤ) ≤ 104)
  exact (one_mul ((2 : ℝ) ^ (30 : ℤ))).symm.trans_le
    (mul_le_mul (by norm_num) hzpow (by positivity) (by norm_num))

private lemma binary32Format_minBinExp_eq_of_bin {z : ℝ} {e : ℤ}
    (he_lo : (-149 : ℤ) ≤ e) (he_hi : e ≤ 104) (hz_max : |z| ≤ (2 : ℝ) ^ (30 : ℤ))
    (hz_hi : |z| < (2 : ℝ) ^ (24 : ℤ) * (2 : ℝ) ^ e)
    (hz_lo : (2 : ℝ) ^ (24 : ℤ) * (2 : ℝ) ^ (e - 1) ≤ |z|) :
    binary32Format.minBinExp z = e := by
  have hz_mv := le_trans hz_max binary32Format_two_pow_thirty_le_maxVal
  have hmb : (binary32Format.mantBound : ℝ) = (2 : ℝ) ^ (24 : ℤ) := by
    rw [DekkerFormat.mantBound_def, binary32Format_base, binary32Format_prec]; norm_num
  refine le_antisymm
    (binary32Format.minBinExp_le_of_abs_lt hz_mv (by simpa using he_lo) (by simpa using he_hi)
      (by simpa [hmb] using hz_hi)) ?_
  by_contra hlt; push Not at hlt
  have hpow : (2 : ℝ) ^ binary32Format.minBinExp z ≤ (2 : ℝ) ^ (e - 1) :=
    zpow_le_zpow_right₀ (by norm_num) (by omega)
  have hbin := binary32Format.abs_lt_mantBound_mul_zpow_minBinExp hz_mv
  rw [hmb, binary32Format_base, Nat.cast_ofNat] at hbin
  linarith [mul_le_mul_of_nonneg_left hpow (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (24 : ℤ))]

private lemma binary32Format_rn_eq_of_bin {z : ℝ} {e m : ℤ}
    (he_lo : (-149 : ℤ) ≤ e) (he_hi : e ≤ 104) (hz_max : |z| ≤ (2 : ℝ) ^ (30 : ℤ))
    (hz_hi : |z| < (2 : ℝ) ^ (24 : ℤ) * (2 : ℝ) ^ e)
    (hz_lo : (2 : ℝ) ^ (24 : ℤ) * (2 : ℝ) ^ (e - 1) ≤ |z|)
    (hm : |(m : ℝ) - z / (2 : ℝ) ^ e| < 1 / 2) :
    binary32Format.rn z = (m : ℝ) * (2 : ℝ) ^ e := by
  have hz_mv := le_trans hz_max binary32Format_two_pow_thirty_le_maxVal
  have hmin := binary32Format_minBinExp_eq_of_bin he_lo he_hi hz_max hz_hi hz_lo
  rw [DekkerFormat.rn_apply, binary32Format.roundWith_of_abs_le_maxVal _ hz_mv, hmin,
    binary32Format_base, Nat.cast_ofNat, isNearestIntRound_roundEven.eq_of_abs_sub_lt_half hm]

private lemma mem_binary32_dekkerSet {m e : ℤ} {v : ℝ}
    (hm : |m| < 2 ^ 24) (he1 : -149 ≤ e) (he2 : e ≤ 104)
    (hv : (m : ℝ) * (2 : ℝ) ^ e = v) : v ∈ binary32Format.dekkerSet :=
  (binary32Format.mem_dekkerSet_iff_exists_mant_exp v).mpr
    ⟨m, e, by simpa [DekkerFormat.mantBound_def] using hm,
      by simpa using he1, by simpa using he2, by simpa using hv.symm⟩

private lemma binary32_midpoint_optimal {z : ℝ} {m : ℤ} {ez : ℤ}
    (hz : z = ((m : ℝ) + 1 / 2) * (2 : ℝ) ^ ez)
    (hm_lo : (2 ^ 23 : ℤ) ≤ m) (hm_hi : m < 2 ^ 24)
    (hez_lo : -149 ≤ ez) (hez_hi : ez < 104) :
    ((m : ℝ) * (2 : ℝ) ^ ez ∈ binary32Format.dekkerSet ∧
      ∀ a ∈ binary32Format.dekkerSet, |(m : ℝ) * (2 : ℝ) ^ ez - z| ≤ |a - z|) ∧
    (((m + 1 : ℤ) : ℝ) * (2 : ℝ) ^ ez ∈ binary32Format.dekkerSet ∧
      ∀ a ∈ binary32Format.dekkerSet,
        |((m + 1 : ℤ) : ℝ) * (2 : ℝ) ^ ez - z| ≤ |a - z|) := by
  have hfl_ζ : ⌊(m : ℝ) + 1 / 2⌋ = m := Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
  have hcl_ζ : ⌈(m : ℝ) + 1 / 2⌉ = m + 1 :=
    Int.ceil_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
  have hnorm_le : (binary32Format.normalLower : ℝ) ≤ (m : ℝ) + 1 / 2 := by
    rw [DekkerFormat.normalLower_def, binary32Format_base, binary32Format_prec]
    have : ((2 ^ 23 : ℤ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_lo
    norm_num at this ⊢; linarith
  have hmant_le : (m : ℝ) + 1 / 2 ≤ (binary32Format.mantBound : ℝ) := by
    rw [DekkerFormat.mantBound_def, binary32Format_base, binary32Format_prec]
    have : (m : ℝ) + 1 ≤ ((2 ^ 24 : ℤ) : ℝ) := by exact_mod_cast hm_hi
    norm_num at this ⊢; linarith
  obtain ⟨⟨hmem_fl, hmem_cl⟩, c, hc_mem, hc_opt⟩ :=
    closest_floor_or_ceil_pos (F := binary32Format) (z_tilde := z) (ζ := (m : ℝ) + 1 / 2) (ez := ez)
      (by rw [hz, binary32Format_base, Nat.cast_ofNat]) hnorm_le hmant_le
      (by simpa using hez_lo) (by simpa using hez_hi)
  rw [binary32Format_base, Nat.cast_ofNat] at hmem_fl hmem_cl hc_mem
  rw [hfl_ζ] at hmem_fl hc_mem
  rw [hcl_ζ] at hmem_cl hc_mem
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ ez := by positivity
  have hdist_eq : |(m : ℝ) * (2 : ℝ) ^ ez - z| = |((m + 1 : ℤ) : ℝ) * (2 : ℝ) ^ ez - z| := by
    have h1 : (m : ℝ) * (2 : ℝ) ^ ez - z = -(1 / 2 : ℝ) * (2 : ℝ) ^ ez := by rw [hz]; ring
    have h2 : ((m + 1 : ℤ) : ℝ) * (2 : ℝ) ^ ez - z = (1 / 2 : ℝ) * (2 : ℝ) ^ ez := by
      rw [hz]; push_cast; ring
    rw [h1, h2, abs_mul, abs_mul, abs_of_pos hpow_pos]; norm_num
  refine ⟨⟨hmem_fl, fun a ha ↦ ?_⟩, ⟨hmem_cl, fun a ha ↦ ?_⟩⟩
  · rcases hc_mem with rfl | rfl
    · exact hc_opt a ha
    · rw [hdist_eq]; exact hc_opt a ha
  · rcases hc_mem with rfl | rfl
    · rw [← hdist_eq]; exact hc_opt a ha
    · exact hc_opt a ha

private lemma binary32_eq_of_lt_half_ulp {fl : ℝ → ℝ}
    (hfl : IsOptimalRound binary32Format.dekkerSet fl) {m ez : ℤ} {u : ℝ}
    (hm_lo : (2 ^ 23 : ℤ) ≤ m) (hc_mem : (m : ℝ) * (2 : ℝ) ^ ez ∈ binary32Format.dekkerSet)
    (hlo : (m : ℝ) * (2 : ℝ) ^ ez < u)
    (hhi : u < (m : ℝ) * (2 : ℝ) ^ ez + (1 / 2 : ℝ) * (2 : ℝ) ^ ez) :
    fl u = (m : ℝ) * (2 : ℝ) ^ ez := by
  set c : ℝ := (m : ℝ) * (2 : ℝ) ^ ez
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ ez := by positivity
  let ζ : ℝ := u / (2 : ℝ) ^ ez
  have hm_lt : (m : ℝ) < ζ := by dsimp [ζ]; rw [lt_div_iff₀ hpow_pos]; exact hlo
  have hζ_lt : ζ < (m : ℝ) + 1 / 2 := by dsimp [ζ]; rw [div_lt_iff₀ hpow_pos]; linarith
  have hfl_ζ : ⌊ζ⌋ = m := Int.floor_eq_iff.mpr ⟨hm_lt.le, by linarith⟩
  have hcl_ζ : ⌈ζ⌉ = m + 1 := Int.ceil_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
  have hnorm_le : (binary32Format.normalLower : ℝ) ≤ ζ := by
    rw [DekkerFormat.normalLower_def, binary32Format_base, binary32Format_prec]
    have : ((2 ^ 23 : ℤ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_lo
    norm_num at this ⊢; linarith
  refine hfl.eq_of_strict_closest hc_mem fun a ha hne ↦ ?_
  rcases binary32Format.dekkerSet_le_floor_or_ceil_le ez hnorm_le ha with hle | hge
  · rw [binary32Format_base, Nat.cast_ofNat, hfl_ζ] at hle
    have halt : a < c := lt_of_le_of_ne hle hne
    rw [abs_of_neg (by linarith), abs_of_neg (by linarith)]; linarith
  · rw [binary32Format_base, Nat.cast_ofNat, hcl_ζ] at hge
    have hge' : c + (2 : ℝ) ^ ez ≤ a := by push_cast at hge; linarith
    rw [abs_of_neg (by linarith), abs_of_pos (by linarith)]; linarith

private noncomputable def compSum3opAdversarialFl (z : ℝ) : ℝ :=
  let ε : ℝ := (2 : ℝ) ^ (-24 : ℤ)
  if z = 8 + 8 * ε then 8 + 16 * ε
  else if z = 16 + 48 * ε then 16 + 32 * ε
  else if z = 24 + 48 * ε then 24 + 32 * ε
  else if z = 16 + 16 * ε then 16 + 32 * ε
  else binary32Format.rn z

private lemma isOptimalRound_compSum3opAdversarialFl :
    IsOptimalRound binary32Format.dekkerSet compSum3opAdversarialFl := by
  rw [isOptimalRound_iff]; intro z
  dsimp only [compSum3opAdversarialFl]
  split_ifs with h1 h2 h3 h4
  · have h := (binary32_midpoint_optimal (z := 8 + 8 * (2 : ℝ) ^ (-24 : ℤ))
      (m := 2 ^ 23) (ez := -20) (by norm_num) (by decide) (by decide) (by omega) (by omega)).2
    have hv : ((2 ^ 23 + 1 : ℤ) : ℝ) * (2 : ℝ) ^ (-20 : ℤ) = 8 + 16 * (2 : ℝ) ^ (-24 : ℤ) := by
      norm_num
    rw [hv] at h; rw [h1]; exact h
  · have h := (binary32_midpoint_optimal (z := 16 + 48 * (2 : ℝ) ^ (-24 : ℤ))
      (m := 2 ^ 23 + 1) (ez := -19) (by norm_num) (by decide) (by decide) (by omega) (by omega)).1
    have hv : ((2 ^ 23 + 1 : ℤ) : ℝ) * (2 : ℝ) ^ (-19 : ℤ) = 16 + 32 * (2 : ℝ) ^ (-24 : ℤ) := by
      norm_num
    rw [hv] at h; rw [h2]; exact h
  · have h := (binary32_midpoint_optimal (z := 24 + 48 * (2 : ℝ) ^ (-24 : ℤ))
      (m := 2 ^ 23 + 2 ^ 22 + 1) (ez := -19)
      (by norm_num) (by decide) (by decide) (by omega) (by omega)).1
    have hv : ((2 ^ 23 + 2 ^ 22 + 1 : ℤ) : ℝ) * (2 : ℝ) ^ (-19 : ℤ) =
        24 + 32 * (2 : ℝ) ^ (-24 : ℤ) := by
      norm_num
    rw [hv] at h; rw [h3]; exact h
  · have h := (binary32_midpoint_optimal (z := 16 + 16 * (2 : ℝ) ^ (-24 : ℤ))
      (m := 2 ^ 23) (ez := -19) (by norm_num) (by decide) (by decide) (by omega) (by omega)).2
    have hv : ((2 ^ 23 + 1 : ℤ) : ℝ) * (2 : ℝ) ^ (-19 : ℤ) = 16 + 32 * (2 : ℝ) ^ (-24 : ℤ) := by
      norm_num
    rw [hv] at h; rw [h4]; exact h
  · exact ⟨binary32Format.rn_mem_dekkerSet z,
      fun a ha ↦ binary32Format.isOptimalRound_rn.abs_sub_le z ha⟩

private lemma compSum3op_step_with_ovf {fl : ℝ → ℝ} {n : ℕ} (x : Fin (n + 1) → ℝ)
    {s e : ℝ} (xv y z w ee : ℝ)
    (hprev : compSum3op fl (Fin.init x) = (s, e) ∧
      NoOverflowCompSum3op binary32Format fl (Fin.init x))
    (hlast : x (Fin.last n) = xv)
    (hy : fl (e + xv) = y) (hz : fl (s + y) = z) (hw : fl (z - s) = w) (hee : fl (y - w) = ee)
    (h1 : |e + xv| ≤ (2 : ℝ) ^ (30 : ℤ)) (h2 : |s + y| ≤ (2 : ℝ) ^ (30 : ℤ))
    (h3 : |z - s| ≤ (2 : ℝ) ^ (30 : ℤ)) (h4 : |y - w| ≤ (2 : ℝ) ^ (30 : ℤ)) :
    compSum3op fl x = (z, ee) ∧ NoOverflowCompSum3op binary32Format fl x := by
  have hbnd : ∀ u : ℝ, |u| ≤ (2 : ℝ) ^ (30 : ℤ) → |u| ≤ binary32Format.maxVal :=
    fun _ hu ↦ le_trans hu binary32Format_two_pow_thirty_le_maxVal
  refine ⟨?_, ?_⟩
  · rw [compSum3op_succ]; dsimp only; rw [hprev.1, hlast, hy, add3op_def]; dsimp only
    rw [hz, hw, hee]
  · rw [noOverflowCompSum3op_succ]; dsimp only; rw [hprev.1, hlast, hy, hz, hw]
    exact ⟨hprev.2, hbnd _ h1, hbnd _ h2, hbnd _ h3, hbnd _ h4⟩

/-- Counterexample showing that under general optimal rounding `IsOptimalRound` on `F.dekkerSet`
(without stronger tie-breaking assumptions), the first-order coefficient on
`|(compSum3op fl x).1 - ∑ i, x i|` cannot be reduced to `2 * F.unitRoundoff`. -/
theorem exists_compSum3op_fst_sub_sum_gt_two_unitRoundoff :
    ∃ (fl : ℝ → ℝ) (x : Fin 5 → ℝ),
      IsOptimalRound binary32Format.dekkerSet fl ∧
      (∀ i : Fin 5, x i ∈ binary32Format.dekkerSet) ∧
      NoOverflowCompSum3op binary32Format fl x ∧
      (2 * binary32Format.unitRoundoff +
        1000 * (5 : ℝ) * binary32Format.unitRoundoff ^ 2) * (∑ i : Fin 5, |x i|) <
        |(compSum3op fl x).1 - ∑ i : Fin 5, x i| := by
  let ε : ℝ := (2 : ℝ) ^ (-24 : ℤ)
  let fl : ℝ → ℝ := compSum3opAdversarialFl
  let x : Fin 5 → ℝ := ![8 * ε, 8, 16 + 64 * ε, 16 * ε - 32 * ε ^ 2, 8 - 8 * ε]
  have hfl : IsOptimalRound binary32Format.dekkerSet fl := isOptimalRound_compSum3opAdversarialFl
  have h0_mem : (0 : ℝ) ∈ binary32Format.dekkerSet := binary32Format.zero_mem_dekkerSet
  have hx0_mem : 8 * ε ∈ binary32Format.dekkerSet :=
    mem_binary32_dekkerSet (m := 1) (e := -21) (by decide) (by decide) (by decide) (by norm_num [ε])
  have hx1_mem : (8 : ℝ) ∈ binary32Format.dekkerSet :=
    mem_binary32_dekkerSet (m := 1) (e := 3) (by decide) (by decide) (by decide) (by norm_num)
  have hx2_mem : 16 + 64 * ε ∈ binary32Format.dekkerSet :=
    mem_binary32_dekkerSet (m := 2 ^ 23 + 2) (e := -19)
      (by decide) (by decide) (by decide) (by norm_num [ε])
  have hx3_mem : 16 * ε - 32 * ε ^ 2 ∈ binary32Format.dekkerSet :=
    mem_binary32_dekkerSet (m := 2 ^ 23 - 1) (e := -43)
      (by decide) (by decide) (by decide) (by norm_num [ε])
  have hx4_mem : 8 - 8 * ε ∈ binary32Format.dekkerSet :=
    mem_binary32_dekkerSet (m := 2 ^ 24 - 1) (e := -21)
      (by decide) (by decide) (by decide) (by norm_num [ε])
  have hm16ε_mem : -16 * ε ∈ binary32Format.dekkerSet :=
    mem_binary32_dekkerSet (m := -1) (e := -20) (by decide) (by decide) (by decide)
      (by norm_num [ε])
  have h24_32ε_mem : 24 + 32 * ε ∈ binary32Format.dekkerSet :=
    mem_binary32_dekkerSet (m := 2 ^ 23 + 2 ^ 22 + 1) (e := -19)
      (by decide) (by decide) (by decide) (by norm_num [ε])
  have h8_m32ε_mem : 8 - 32 * ε ∈ binary32Format.dekkerSet :=
    mem_binary32_dekkerSet (m := 2 ^ 23 - 2) (e := -20)
      (by decide) (by decide) (by decide) (by norm_num [ε])
  have h32ε_mem : 32 * ε ∈ binary32Format.dekkerSet :=
    mem_binary32_dekkerSet (m := 1) (e := -19) (by decide) (by decide) (by decide) (by norm_num [ε])
  have hfl_ov1 : fl (8 + 8 * ε) = 8 + 16 * ε := by
    dsimp only [fl, compSum3opAdversarialFl]; rw [ite_eq_left rfl]
  have hfl_ov2 : fl (16 + 48 * ε) = 16 + 32 * ε := by
    dsimp only [fl, compSum3opAdversarialFl]; rw [ite_eq_right (by norm_num [ε]), ite_eq_left rfl]
  have hfl_ov3 : fl (24 + 48 * ε) = 24 + 32 * ε := by
    dsimp only [fl, compSum3opAdversarialFl]
    rw [ite_eq_right (by norm_num [ε]), ite_eq_right (by norm_num [ε]), ite_eq_left rfl]
  have hfl_ov4 : fl (16 + 16 * ε) = 16 + 32 * ε := by
    dsimp only [fl, compSum3opAdversarialFl]
    rw [ite_eq_right (by norm_num [ε]), ite_eq_right (by norm_num [ε]),
      ite_eq_right (by norm_num [ε]), ite_eq_left rfl]
  have hfl_32 : fl (32 + 32 * ε) = 32 := by
    have hrn : binary32Format.rn (32 + 32 * ε) = 32 := by
      have hz_mv := le_trans (by norm_num [ε] : |32 + 32 * ε| ≤ (2 : ℝ) ^ (30 : ℤ))
        binary32Format_two_pow_thirty_le_maxVal
      have hmin := binary32Format_minBinExp_eq_of_bin (z := 32 + 32 * ε) (e := -18)
        (by omega) (by omega) (by norm_num [ε]) (by norm_num [ε]) (by norm_num [ε])
      rw [DekkerFormat.rn_apply, binary32Format.roundWith_of_abs_le_maxVal _ hz_mv, hmin,
        binary32Format_base, Nat.cast_ofNat]
      have hdiv : (32 + 32 * ε) / (2 : ℝ) ^ (-18 : ℤ) = (2 ^ 23 : ℝ) + 1 / 2 := by norm_num [ε]
      have hfl_even : ⌊(2 ^ 23 : ℝ) + 1 / 2⌋ = (2 ^ 23 : ℤ) :=
        Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
      have hfr_even : Int.fract ((2 ^ 23 : ℝ) + 1 / 2) = 1 / 2 := by
        rw [Int.fract, hfl_even]; norm_num
      have hre : FloatingPoint.roundEven ((2 ^ 23 : ℝ) + 1 / 2) = 2 ^ 23 := by
        rw [FloatingPoint.roundEven_def, hfr_even, hfl_even]; simp
      rw [hdiv, hre]; norm_num
    dsimp only [fl, compSum3opAdversarialFl]
    rw [ite_eq_right (by norm_num [ε]), ite_eq_right (by norm_num [ε]),
      ite_eq_right (by norm_num [ε]), ite_eq_right (by norm_num [ε])]
    exact hrn
  let x₄ := Fin.init x; let x₃ := Fin.init x₄; let x₂ := Fin.init x₃; let x₁ := Fin.init x₂
  have hstep1 := compSum3op_step_with_ovf x₁ (8 * ε) (8 * ε) (8 * ε) (8 * ε) 0
    ⟨compSum3op_zero fl _, noOverflowCompSum3op_zero _ _ _⟩ (rfl : x₁ (Fin.last 0) = 8 * ε)
    (by rw [zero_add]; exact hfl.eq_self hx0_mem)
    (by rw [zero_add]; exact hfl.eq_self hx0_mem)
    (by rw [sub_zero]; exact hfl.eq_self hx0_mem)
    (by rw [sub_self]; exact hfl.eq_self h0_mem)
    (by norm_num [ε]) (by norm_num [ε]) (by norm_num [ε]) (by norm_num)
  have hstep2 := compSum3op_step_with_ovf x₂ 8 8 (8 + 16 * ε) (8 + 16 * ε) (-16 * ε)
    hstep1 (rfl : x₂ (Fin.last 1) = 8)
    (by rw [zero_add]; exact hfl.eq_self hx1_mem)
    (by rw [show 8 * ε + 8 = 8 + 8 * ε by ring]; exact hfl_ov1)
    (by rw [show (8 + 16 * ε) - 8 * ε = 8 + 8 * ε by ring]; exact hfl_ov1)
    (by rw [show 8 - (8 + 16 * ε) = -16 * ε by ring]; exact hfl.eq_self hm16ε_mem)
    (by norm_num) (by norm_num [ε]) (by norm_num [ε]) (by norm_num [ε])
  have hstep3 := compSum3op_step_with_ovf x₃
    (16 + 64 * ε) (16 + 32 * ε) (24 + 32 * ε) (16 + 32 * ε) 0
    hstep2 (rfl : x₃ (Fin.last 2) = 16 + 64 * ε)
    (by rw [show -16 * ε + (16 + 64 * ε) = 16 + 48 * ε by ring]; exact hfl_ov2)
    (by rw [show (8 + 16 * ε) + (16 + 32 * ε) = 24 + 48 * ε by ring]; exact hfl_ov3)
    (by rw [show (24 + 32 * ε) - (8 + 16 * ε) = 16 + 16 * ε by ring]; exact hfl_ov4)
    (by rw [sub_self]; exact hfl.eq_self h0_mem)
    (by norm_num [ε]) (by norm_num [ε]) (by norm_num [ε]) (by norm_num)
  have hc4_eq : ((2 ^ 23 + 2 ^ 22 + 1 : ℤ) : ℝ) * (2 : ℝ) ^ (-19 : ℤ) = 24 + 32 * ε := by
    norm_num [ε]
  have hz4 : fl ((24 + 32 * ε) + (16 * ε - 32 * ε ^ 2)) = 24 + 32 * ε :=
    (binary32_eq_of_lt_half_ulp hfl (m := 2 ^ 23 + 2 ^ 22 + 1) (ez := -19)
      (u := (24 + 32 * ε) + (16 * ε - 32 * ε ^ 2)) (by decide) (hc4_eq ▸ h24_32ε_mem)
      (by norm_num [ε]) (by norm_num [ε])).trans hc4_eq
  have hstep4 := compSum3op_step_with_ovf x₄
    (16 * ε - 32 * ε ^ 2) (16 * ε - 32 * ε ^ 2) (24 + 32 * ε) 0 (16 * ε - 32 * ε ^ 2)
    hstep3 (rfl : x₄ (Fin.last 3) = 16 * ε - 32 * ε ^ 2)
    (by rw [zero_add]; exact hfl.eq_self hx3_mem) hz4
    (by rw [sub_self]; exact hfl.eq_self h0_mem)
    (by rw [sub_zero]; exact hfl.eq_self hx3_mem)
    (by norm_num [ε]) (by norm_num [ε]) (by norm_num) (by norm_num [ε])
  have hc5_eq : ((2 ^ 23 : ℤ) : ℝ) * (2 : ℝ) ^ (-20 : ℤ) = 8 := by norm_num
  have hy5 : fl ((16 * ε - 32 * ε ^ 2) + (8 - 8 * ε)) = 8 :=
    (binary32_eq_of_lt_half_ulp hfl (m := 2 ^ 23) (ez := -20)
      (u := (16 * ε - 32 * ε ^ 2) + (8 - 8 * ε)) (by decide) (hc5_eq ▸ hx1_mem)
      (by norm_num [ε]) (by norm_num [ε])).trans hc5_eq
  have hstep5 := compSum3op_step_with_ovf x (8 - 8 * ε) 8 32 (8 - 32 * ε) (32 * ε)
    hstep4 (rfl : x (Fin.last 4) = 8 - 8 * ε)
    hy5 (by rw [show (24 + 32 * ε) + 8 = 32 + 32 * ε by ring]; exact hfl_32)
    (by rw [show 32 - (24 + 32 * ε) = 8 - 32 * ε by ring]; exact hfl.eq_self h8_m32ε_mem)
    (by rw [show 8 - (8 - 32 * ε) = 32 * ε by ring]; exact hfl.eq_self h32ε_mem)
    (by norm_num [ε]) (by norm_num [ε]) (by norm_num [ε]) (by norm_num [ε])
  refine ⟨fl, x, hfl, fun i ↦ ?_, hstep5.2, ?_⟩
  · fin_cases i <;> simp [x, hx0_mem, hx1_mem, hx2_mem, hx3_mem, hx4_mem]
  · rw [hstep5.1, binary32Format_unitRoundoff]
    norm_num [Fin.sum_univ_succ, x, ε]

/-- Joint intended-domain non-vacuity and cancellation separation on `binary32Format`: a 4-element
sequence of distinct nonzero numbers in `binary32Format.dekkerSet` with exact sum `0` satisfying all
five no-overflow predicates and step-count preconditions while separating
`recSum`/`compSum3op`/`compSum6op` (`-1`) from `compSumDouble6op`/`compSumTriple6op` (`0`). -/
theorem exists_nondegenerate_binary32_joint_hypotheses :
    ∃ x : Fin 4 → ℝ,
      Function.Injective x ∧ (∀ i : Fin 4, x i ≠ 0) ∧
      (∀ i : Fin 4, x i ∈ binary32Format.dekkerSet) ∧
      NoOverflowRecSum binary32Format binary32Format.rn x ∧
      NoOverflowCompSum3op binary32Format binary32Format.rn x ∧
      NoOverflowCompSum6op binary32Format binary32Format.rn x ∧
      NoOverflowCompSumDouble6op binary32Format binary32Format.rn x ∧
      NoOverflowCompSumTriple6op binary32Format binary32Format.rn x ∧
      (4 : ℝ) * binary32Format.unitRoundoff < 1 ∧
      (4 : ℝ) * binary32Format.unitRoundoff ≤ 1 / 2 ∧
      (4 : ℝ) * binary32Format.unitRoundoff ^ 2 < 1 ∧
      (4 : ℝ) * double6opSigma binary32Format.unitRoundoff < 1 ∧
      (4 : ℝ) * triple6opSigma binary32Format.unitRoundoff < 1 ∧
      ∑ i : Fin 4, x i = 0 ∧
      recSum binary32Format.rn x = -1 ∧
      compSum6op binary32Format.rn x = (-1, 0) ∧
      compSumDouble6op binary32Format.rn x = (0, 0) ∧
      compSumTriple6op binary32Format.rn x = (0, 0) := by
  let B : ℝ := (2 : ℝ) ^ (26 : ℤ); let x : Fin 4 → ℝ := ![1, B, -B, -1]
  have h1 : (1 : ℝ) ∈ binary32Format.dekkerSet :=
    (binary32Format.mem_dekkerSet_iff_exists_mant_exp 1).mpr
      ⟨1, 0, by simp [DekkerFormat.mantBound_def], by simp, by simp, by norm_num⟩
  have hB : B ∈ binary32Format.dekkerSet :=
    (binary32Format.mem_dekkerSet_iff_exists_mant_exp B).mpr
      ⟨1, 26, by simp [DekkerFormat.mantBound_def], by simp, by simp, by norm_num [B]⟩
  have hm1 := binary32Format.neg_mem_dekkerSet h1; have hmB := binary32Format.neg_mem_dekkerSet hB
  have hfth := binary32Format.isFaithfulRound_rn
  have hrn_1B : binary32Format.rn (1 + B) = B :=
    (binary32Format_rn_eq_of_bin (e := 3) (m := 2 ^ 23) (by omega) (by omega) (by norm_num [B])
      (by norm_num [B]) (by norm_num [B]) (by norm_num [B])).trans (by norm_num [B])
  have hrn_B1 : binary32Format.rn (B + 1) = B := by rw [add_comm]; exact hrn_1B
  have hrn_Bm1 : binary32Format.rn (B - 1) = B :=
    (binary32Format_rn_eq_of_bin (e := 2) (m := 2 ^ 24) (by omega) (by omega) (by norm_num [B])
      (by norm_num [B]) (by norm_num [B]) (by norm_num [B])).trans (by norm_num [B])
  have hrn_1mB : binary32Format.rn (1 + -B) = -B := by
    rw [show 1 + -B = -(B - 1) by ring, binary32Format.rn_neg, hrn_Bm1]
  have h3_01 := add3op_zero_left hfth h1; have h3_0m1 := add3op_zero_left hfth hm1
  have h3_1B : add3op binary32Format.rn 1 B = (B, 0) := by
    rw [add3op_def]; dsimp only; rw [hrn_1B, hrn_Bm1, sub_self, binary32Format.rn_zero]
  have hrn0_sub_B : binary32Format.rn (0 - B) = -B := by
    rw [zero_sub]; exact binary32Format.rn_eq_self hmB
  have h6_1B : add6op binary32Format.rn 1 B = (B, 1) := by
    rw [add6op_rn_eq_pair binary32Format_base h1 hB, hrn_1B]; ext <;> [rfl; ring]
  have h6_B1 : add6op binary32Format.rn B 1 = (B, 1) := by
    rw [add6op_rn_eq_pair binary32Format_base hB h1, hrn_B1]; ext <;> [rfl; ring]
  have h6_1mB : add6op binary32Format.rn 1 (-B) = (-B, 1) := by
    rw [add6op_rn_eq_pair binary32Format_base h1 hmB, hrn_1mB]; ext <;> [rfl; ring]
  have h6_01 := add6op_zero_left hfth h1; have h6_0m1 := add6op_zero_left hfth hm1
  have h6_0B := add6op_zero_left hfth hB; have h6_10 := add6op_zero_right hfth h1
  have h6_00 := add6op_zero_left hfth binary32Format.zero_mem_dekkerSet
  have h6_BmB := add6op_add_neg_self hfth hB; have h6_1m1 := add6op_add_neg_self hfth h1
  have hrn01 : binary32Format.rn (0 + 1) = 1 := by rw [zero_add]; exact binary32Format.rn_eq_self h1
  have hrn10 : binary32Format.rn (1 + 0) = 1 := by rw [add_zero]; exact binary32Format.rn_eq_self h1
  have hrn0m1 : binary32Format.rn (0 + -1) = -1 := by
    rw [zero_add]; exact binary32Format.rn_eq_self hm1
  have hrn0B : binary32Format.rn (0 + B) = B := by rw [zero_add]; exact binary32Format.rn_eq_self hB
  have hrn0mB : binary32Format.rn (0 + -B) = -B := by
    rw [zero_add]; exact binary32Format.rn_eq_self hmB
  have hrn00 : binary32Format.rn (0 + 0) = 0 := by rw [add_zero, binary32Format.rn_zero]
  have hrnBmB : binary32Format.rn (B + -B) = 0 := by rw [add_neg_cancel, binary32Format.rn_zero]
  have h3_BmB : add3op binary32Format.rn B (-B) = (0, 0) := by
    rw [add3op_def]; dsimp only; rw [hrnBmB, hrn0_sub_B, sub_self, binary32Format.rn_zero]
  have hbnd : ∀ u : ℝ, |u| ≤ (2 : ℝ) ^ (30 : ℤ) → |u| ≤ binary32Format.maxVal :=
    fun _ hu ↦ le_trans hu binary32Format_two_pow_thirty_le_maxVal
  let x₃ := Fin.init x; let x₂ := Fin.init x₃; let x₁ := Fin.init x₂
  have hx3 : x (Fin.last 3) = -1 := rfl; have hx2 : x₃ (Fin.last 2) = -B := rfl
  have hx1 : x₂ (Fin.last 1) = B := rfl; have hx0_v : x₁ (Fin.last 0) = 1 := rfl
  have hrec1 : recSum binary32Format.rn x₁ = 1 := by rw [recSum_succ, recSum_zero, hx0_v, hrn01]
  have hrec2 : recSum binary32Format.rn x₂ = B := by rw [recSum_succ, hrec1, hx1, hrn_1B]
  have hrec3 : recSum binary32Format.rn x₃ = 0 := by rw [recSum_succ, hrec2, hx2, hrnBmB]
  have hrec4 : recSum binary32Format.rn x = -1 := by rw [recSum_succ, hrec3, hx3, hrn0m1]
  have hk1 : compSum3op binary32Format.rn x₁ = (1, 0) := by
    rw [compSum3op_succ, compSum3op_zero, hx0_v]; dsimp only; rw [hrn01, h3_01]
  have hk2 : compSum3op binary32Format.rn x₂ = (B, 0) := by
    rw [compSum3op_succ, hk1, hx1]; dsimp only; rw [hrn0B, h3_1B]
  have hk3 : compSum3op binary32Format.rn x₃ = (0, 0) := by
    rw [compSum3op_succ, hk2, hx2]; dsimp only; rw [hrn0mB, h3_BmB]
  have hc1_1 : compSum6op binary32Format.rn x₁ = (1, 0) := by
    rw [compSum6op_succ, compSum6op_zero, hx0_v]; dsimp only; rw [hrn01, h6_01]
  have hc1_2 : compSum6op binary32Format.rn x₂ = (B, 1) := by
    rw [compSum6op_succ, hc1_1, hx1]; dsimp only; rw [hrn0B, h6_1B]
  have hc1_3 : compSum6op binary32Format.rn x₃ = (0, 0) := by
    rw [compSum6op_succ, hc1_2, hx2]; dsimp only; rw [hrn_1mB, h6_BmB]
  have hc1_4 : compSum6op binary32Format.rn x = (-1, 0) := by
    rw [compSum6op_succ, hc1_3, hx3]; dsimp only; rw [hrn0m1, h6_0m1]
  have hc2_1 : compSumDouble6op binary32Format.rn x₁ = (1, 0) := by
    rw [compSumDouble6op_succ, compSumDouble6op_zero, hx0_v]; dsimp only; rw [h6_01, hrn00, h6_10]
  have hc2_2 : compSumDouble6op binary32Format.rn x₂ = (B, 1) := by
    rw [compSumDouble6op_succ, hc2_1, hx1]; dsimp only; rw [h6_1B, hrn01, h6_B1]
  have hc2_3 : compSumDouble6op binary32Format.rn x₃ = (1, 0) := by
    rw [compSumDouble6op_succ, hc2_2, hx2]; dsimp only; rw [h6_BmB, hrn10, h6_01]
  have hc2_4 : compSumDouble6op binary32Format.rn x = (0, 0) := by
    rw [compSumDouble6op_succ, hc2_3, hx3]; dsimp only; rw [h6_1m1, hrn00, h6_00]
  have hc3_1 : compSumTriple6op binary32Format.rn x₁ = (1, 0) := by
    rw [compSumTriple6op_succ, compSumTriple6op_zero, hx0_v]
    dsimp only; rw [h6_01, h6_01, hrn00, h6_10]
  have hc3_2 : compSumTriple6op binary32Format.rn x₂ = (B, 1) := by
    rw [compSumTriple6op_succ, hc3_1, hx1]; dsimp only; rw [h6_0B, h6_1B, hrn01, h6_B1]
  have hc3_3 : compSumTriple6op binary32Format.rn x₃ = (1, 0) := by
    rw [compSumTriple6op_succ, hc3_2, hx2]; dsimp only; rw [h6_1mB, h6_BmB, hrn10, h6_01]
  have hc3_4 : compSumTriple6op binary32Format.rn x = (0, 0) := by
    rw [compSumTriple6op_succ, hc3_3, hx3]; dsimp only; rw [h6_0m1, h6_1m1, hrn00, h6_00]
  obtain ⟨hp1, hp2, hp3, hp4⟩ := binary32Format_two_pow_twenty_preconditions
  have h4_le : (4 : ℝ) ≤ 2 ^ 20 := by norm_num
  refine ⟨x, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    hrec4, hc1_4, hc2_4, hc3_4⟩
  · intro i j hij; fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; norm_num [x, B] at hij)
  · intro i; fin_cases i <;> norm_num [x, B]
  · intro i; fin_cases i <;> simp [x, h1, hB, hmB, hm1]
  · have ho1 : NoOverflowRecSum binary32Format binary32Format.rn x₁ := by
      rw [noOverflowRecSum_succ, recSum_zero, hx0_v]; exact ⟨trivial, hbnd _ (by norm_num)⟩
    have ho2 : NoOverflowRecSum binary32Format binary32Format.rn x₂ := by
      rw [noOverflowRecSum_succ, hrec1, hx1]; exact ⟨ho1, hbnd _ (by norm_num [B])⟩
    have ho3 : NoOverflowRecSum binary32Format binary32Format.rn x₃ := by
      rw [noOverflowRecSum_succ, hrec2, hx2]; exact ⟨ho2, hbnd _ (by norm_num [B])⟩
    rw [noOverflowRecSum_succ, hrec3, hx3]; exact ⟨ho3, hbnd _ (by norm_num)⟩
  · have ho1 : NoOverflowCompSum3op binary32Format binary32Format.rn x₁ := by
      rw [noOverflowCompSum3op_succ]; dsimp only; rw [compSum3op_zero, hx0_v]
      dsimp only; rw [hrn01, hrn01, sub_zero, binary32Format.rn_eq_self h1]
      exact ⟨trivial, hbnd _ (by norm_num), hbnd _ (by norm_num),
        hbnd _ (by norm_num), hbnd _ (by norm_num)⟩
    have ho2 : NoOverflowCompSum3op binary32Format binary32Format.rn x₂ := by
      rw [noOverflowCompSum3op_succ]; dsimp only; rw [hk1, hx1, hrn0B, hrn_1B, hrn_Bm1]
      exact ⟨ho1, hbnd _ (by norm_num [B]), hbnd _ (by norm_num [B]),
        hbnd _ (by norm_num [B]), hbnd _ (by norm_num [B])⟩
    have ho3 : NoOverflowCompSum3op binary32Format binary32Format.rn x₃ := by
      rw [noOverflowCompSum3op_succ]; dsimp only; rw [hk2, hx2, hrn0mB, hrnBmB, hrn0_sub_B]
      exact ⟨ho2, hbnd _ (by norm_num [B]), hbnd _ (by norm_num [B]),
        hbnd _ (by norm_num [B]), hbnd _ (by norm_num [B])⟩
    rw [noOverflowCompSum3op_succ]; dsimp only; rw [hk3, hx3]
    dsimp only; rw [hrn0m1, hrn0m1, sub_zero, binary32Format.rn_eq_self hm1]
    exact ⟨ho3, hbnd _ (by norm_num), hbnd _ (by norm_num),
      hbnd _ (by norm_num), hbnd _ (by norm_num)⟩
  · have ho1 : NoOverflowCompSum6op binary32Format binary32Format.rn x₁ := by
      rw [noOverflowCompSum6op_succ]; dsimp only; rw [compSum6op_zero, hx0_v, hrn01]
      exact ⟨trivial, hbnd _ (by norm_num), hbnd _ (by norm_num)⟩
    have ho2 : NoOverflowCompSum6op binary32Format binary32Format.rn x₂ := by
      rw [noOverflowCompSum6op_succ]; dsimp only; rw [hc1_1, hx1, hrn0B]
      exact ⟨ho1, hbnd _ (by norm_num [B]), hbnd _ (by norm_num [B])⟩
    have ho3 : NoOverflowCompSum6op binary32Format binary32Format.rn x₃ := by
      rw [noOverflowCompSum6op_succ]; dsimp only; rw [hc1_2, hx2, hrn_1mB]
      exact ⟨ho2, hbnd _ (by norm_num [B]), hbnd _ (by norm_num [B])⟩
    rw [noOverflowCompSum6op_succ]; dsimp only; rw [hc1_3, hx3, hrn0m1]
    exact ⟨ho3, hbnd _ (by norm_num), hbnd _ (by norm_num)⟩
  · have ho1 : NoOverflowCompSumDouble6op binary32Format binary32Format.rn x₁ := by
      rw [noOverflowCompSumDouble6op_succ]; dsimp only
      rw [compSumDouble6op_zero, hx0_v, h6_01, hrn00]
      exact ⟨trivial, hbnd _ (by norm_num), hbnd _ (by norm_num), hbnd _ (by norm_num)⟩
    have ho2 : NoOverflowCompSumDouble6op binary32Format binary32Format.rn x₂ := by
      rw [noOverflowCompSumDouble6op_succ]; dsimp only; rw [hc2_1, hx1, h6_1B, hrn01]
      exact ⟨ho1, hbnd _ (by norm_num [B]), hbnd _ (by norm_num), hbnd _ (by norm_num [B])⟩
    have ho3 : NoOverflowCompSumDouble6op binary32Format binary32Format.rn x₃ := by
      rw [noOverflowCompSumDouble6op_succ]; dsimp only; rw [hc2_2, hx2, h6_BmB, hrn10]
      exact ⟨ho2, hbnd _ (by norm_num [B]), hbnd _ (by norm_num), hbnd _ (by norm_num)⟩
    rw [noOverflowCompSumDouble6op_succ]; dsimp only; rw [hc2_3, hx3, h6_1m1, hrn00]
    exact ⟨ho3, hbnd _ (by norm_num), hbnd _ (by norm_num), hbnd _ (by norm_num)⟩
  · have ho1 : NoOverflowCompSumTriple6op binary32Format binary32Format.rn x₁ := by
      rw [noOverflowCompSumTriple6op_succ]; dsimp only
      rw [compSumTriple6op_zero, hx0_v, h6_01, h6_01, hrn00]
      exact ⟨trivial, hbnd _ (by norm_num), hbnd _ (by norm_num),
        hbnd _ (by norm_num), hbnd _ (by norm_num)⟩
    have ho2 : NoOverflowCompSumTriple6op binary32Format binary32Format.rn x₂ := by
      rw [noOverflowCompSumTriple6op_succ]; dsimp only; rw [hc3_1, hx1, h6_0B, h6_1B, hrn01]
      exact ⟨ho1, hbnd _ (by norm_num [B]), hbnd _ (by norm_num [B]),
        hbnd _ (by norm_num), hbnd _ (by norm_num [B])⟩
    have ho3 : NoOverflowCompSumTriple6op binary32Format binary32Format.rn x₃ := by
      rw [noOverflowCompSumTriple6op_succ]; dsimp only; rw [hc3_2, hx2, h6_1mB, h6_BmB, hrn10]
      exact ⟨ho2, hbnd _ (by norm_num [B]), hbnd _ (by norm_num [B]),
        hbnd _ (by norm_num), hbnd _ (by norm_num)⟩
    rw [noOverflowCompSumTriple6op_succ]; dsimp only; rw [hc3_3, hx3, h6_0m1, h6_1m1, hrn00]
    exact ⟨ho3, hbnd _ (by norm_num), hbnd _ (by norm_num),
      hbnd _ (by norm_num), hbnd _ (by norm_num)⟩
  · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right h4_le binary32Format.unitRoundoff_pos.le) hp1
  · rw [binary32Format_unitRoundoff]; norm_num
  · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right h4_le (sq_nonneg _)) hp2
  · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right h4_le
      (double6opSigma_nonneg binary32Format.unitRoundoff_pos.le)) hp3
  · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right h4_le
      (triple6opSigma_nonneg binary32Format.unitRoundoff_pos.le)) hp4
  · simp [Fin.sum_univ_four, x, B]

end Papers.arxiv_2602_19452
