module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Phu-Hoa Pham, Chi-Nguyen Tran, Nguyen Lam
   Phu Quy, Dao Sy Duy Minh, Huynh Trung Kiet, Long Tran-Thanh, "MIST: Reliable Streaming
   Decision Trees for Online Class-Incremental Learning via McDiarmid Bound", arXiv:2605.11617
   (v3), https://arxiv.org/abs/2605.11617. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Papers.arxiv_2605_11617.GiniDefs

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tight Bounded-Difference Sensitivity for Gini Split Gain

Establishes the tight, class-cardinality-independent bounded-difference constant $4/n$ for the
empirical Gini split gain under single-sample replacement, verified under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2605_11617.abs_countGiniImpurity_sub_le_of_swap`,
  `Papers.arxiv_2605_11617.abs_giniImpurity_sub_update_le`,
  `Papers.arxiv_2605_11617.lem_impurity_tight`: $2/m$ node-impurity sensitivity and tightness.
- `Papers.arxiv_2605_11617.abs_giniSplitGain_sub_update_le_of_same_left`,
  `Papers.arxiv_2605_11617.abs_giniSplitGain_sub_update_le_of_same_right`: Case A ($4/n$ bound
  when the replacement stays in the same child).
- `Papers.arxiv_2605_11617.caseB_binary_exact`,
  `Papers.arxiv_2605_11617.caseB_abs_mul_sub_lt_two`,
  `Papers.arxiv_2605_11617.abs_giniSplitGain_sub_update_le_of_cross`: Case B ($< 2/n$ bound
  under cross-child rerouting for arbitrary finite label sets).
- `Papers.arxiv_2605_11617.giniTightnessWitness`,
  `Papers.arxiv_2605_11617.abs_giniSplitGain_tightness`,
  `Papers.arxiv_2605_11617.thm_tight`,
  `Papers.arxiv_2605_11617.thm_tight_of_card_ge_two`: tightness witness, main sensitivity
  theorem, and $K$-independence tightness.

## Source correspondence

`arXiv:2605.11617v3`:
- `sections/appendix.tex:1105-1120`: Step 1.
- `sections/appendix.tex:1122-1129`: Case A (same-child routing).
- `sections/appendix.tex:1307-1399`: Case B exact binary formula and general-$K$ bound.
- `sections/theory.tex:12-42`,
  `sections/appendix.tex:1131-1140`: Step 3, main theorem, and $K$-independence tightness.

## Formalization notes

None for the declarations in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_11617

/-! ### Step 1: Node-impurity sensitivity and tightness -/

section NodeImpurity

private lemma sum_two_le_sum_of_ne {C : Type*} [Fintype C] {f : C → ℝ}
    (hf : ∀ c, 0 ≤ f c) {c₀ c₁ : C} (hne : c₀ ≠ c₁) :
    f c₀ + f c₁ ≤ ∑ c, f c := by
  classical
  have h1 : f c₀ + f c₁ = ∑ c ∈ ({c₀, c₁} : Finset C), f c := by
    rw [Finset.sum_pair hne]
  rw [h1]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun c _ _ ↦ hf c

private lemma sum_sq_swap_sub {C : Type*} [Fintype C] [DecidableEq C]
    (cnt : C → ℝ) {c₀ c₁ : C} (hne : c₀ ≠ c₁) :
    (∑ c, (cnt c + (if c = c₁ then 1 else 0) - (if c = c₀ then 1 else 0)) ^ 2) -
        ∑ c, cnt c ^ 2 =
      2 * (cnt c₁ - cnt c₀ + 1) := by
  let cnt' : C → ℝ := fun c ↦ cnt c + (if c = c₁ then 1 else 0) - (if c = c₀ then 1 else 0)
  change (∑ c, cnt' c ^ 2) - ∑ c, cnt c ^ 2 = 2 * (cnt c₁ - cnt c₀ + 1)
  rw [← Finset.sum_sub_distrib]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ c₀)]
  have hc₁_mem : c₁ ∈ Finset.univ.erase c₀ := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ c₁⟩
  rw [← Finset.add_sum_erase (Finset.univ.erase c₀) _ hc₁_mem]
  have hrest : ∑ c ∈ (Finset.univ.erase c₀).erase c₁, (cnt' c ^ 2 - cnt c ^ 2) = 0 := by
    refine Finset.sum_eq_zero fun c hc ↦ ?_
    have hc1 : c ≠ c₁ := (Finset.mem_erase.mp hc).1
    have hc0 : c ≠ c₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1
    simp [cnt', hc1, hc0]
  have h0 : cnt' c₀ ^ 2 - cnt c₀ ^ 2 = -2 * cnt c₀ + 1 := by
    simp only [cnt', hne, ↓reduceIte, add_zero]
    ring
  have h1 : cnt' c₁ ^ 2 - cnt c₁ ^ 2 = 2 * cnt c₁ + 1 := by
    simp only [cnt', ↓reduceIte, hne.symm, sub_zero]
    ring
  rw [hrest, h0, h1]
  ring

/-- Moving one unit of mass from class `c₀` to class `c₁` changes `countGiniImpurity` by at most
`2 / m`, where `m = ∑ c, cnt c`. -/
theorem abs_countGiniImpurity_sub_le_of_swap {C : Type*} [Fintype C] [DecidableEq C]
    (cnt : C → ℝ) (hcnt : ∀ c, 0 ≤ cnt c) (c₀ c₁ : C) (hc₀ : 1 ≤ cnt c₀) :
    |countGiniImpurity (fun c ↦ cnt c + (if c = c₁ then 1 else 0) - (if c = c₀ then 1 else 0)) -
        countGiniImpurity cnt| ≤ 2 / ∑ c, cnt c := by
  set m := ∑ c, cnt c
  have hm_ge : 1 ≤ m := hc₀.trans (Finset.single_le_sum (fun c _ ↦ hcnt c) (Finset.mem_univ c₀))
  have hm_pos : 0 < m := by linarith
  by_cases hne : c₀ = c₁
  · subst hne
    simp only [add_sub_cancel_right, sub_self, abs_zero]
    positivity
  · let cnt' : C → ℝ := fun c ↦ cnt c + (if c = c₁ then 1 else 0) - (if c = c₀ then 1 else 0)
    have hsum' : ∑ c, cnt' c = m := by
      simp only [cnt', Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte, add_sub_cancel_right]
      rfl
    have hm_ne : m ≠ 0 := hm_pos.ne'
    have hsum'_ne : ∑ c, cnt' c ≠ 0 := hsum' ▸ hm_ne
    change |countGiniImpurity cnt' - countGiniImpurity cnt| ≤ 2 / m
    rw [countGiniImpurity_eq_one_sub_purityTerm_div hsum'_ne,
      countGiniImpurity_eq_one_sub_purityTerm_div hm_ne,
      purityTerm_of_sum_ne_zero hsum'_ne, purityTerm_of_sum_ne_zero hm_ne,
      hsum']
    have hdiff : 1 - (∑ c, cnt' c ^ 2) / m / m - (1 - (∑ c, cnt c ^ 2) / m / m) =
        -((∑ c, cnt' c ^ 2 - ∑ c, cnt c ^ 2) / m ^ 2) := by
      field_simp [hm_ne]
      ring
    rw [hdiff, abs_neg, abs_div, abs_of_pos (sq_pos_of_pos hm_pos), sum_sq_swap_sub cnt hne]
    have htwo : cnt c₀ + cnt c₁ ≤ m := sum_two_le_sum_of_ne hcnt hne
    have hc₁_nn : 0 ≤ cnt c₁ := hcnt c₁
    have habs : |2 * (cnt c₁ - cnt c₀ + 1)| ≤ 2 * m := by
      rw [abs_le]
      constructor <;> linarith
    calc
      |2 * (cnt c₁ - cnt c₀ + 1)| / m ^ 2 ≤ (2 * m) / m ^ 2 :=
        div_le_div_of_nonneg_right habs (sq_nonneg m)
      _ = 2 / m := by
        field_simp [hm_ne]

/-- Replacing one sample in a sequence of length `n` changes empirical Gini impurity by at most
`2 / n`. -/
theorem abs_giniImpurity_sub_update_le {n : ℕ} {X C : Type*} [Fintype C] [DecidableEq C]
    (S : Fin n → X × C) (i : Fin n) (z' : X × C) :
    |giniImpurity S - giniImpurity (Function.update S i z')| ≤ 2 / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Fin.pos i)
  rw [abs_sub_comm, giniImpurity_def, giniImpurity_def]
  by_cases hlab : z'.2 = (S i).2
  · have hcnt : (fun c ↦ (classCount (Function.update S i z') c : ℝ)) =
        fun c ↦ (classCount S c : ℝ) := by
      ext c
      exact_mod_cast classCount_update_eq_of_eq S i z' hlab c
    rw [hcnt, sub_self, abs_zero]
    positivity
  · have hupd := classCount_update_of_ne S i z' hlab
    have hc₀_nat : 1 ≤ classCount S (S i).2 := classCount_pos_of_mem S i
    have hc₀ : (1 : ℝ) ≤ (classCount S (S i).2 : ℝ) := by exact_mod_cast hc₀_nat
    have hfun : (fun c ↦ (classCount (Function.update S i z') c : ℝ)) =
        fun c ↦ (classCount S c : ℝ) + (if c = z'.2 then 1 else 0) -
          (if c = (S i).2 then 1 else 0) := by
      ext c
      by_cases hc1 : c = (S i).2
      · subst hc1
        simp only [hupd.1, Ne.symm hlab, ↓reduceIte, add_zero]
        rw [Nat.cast_sub hc₀_nat, Nat.cast_one]
      · by_cases hc2 : c = z'.2
        · subst hc2
          simp only [hupd.2.1, ↓reduceIte, hc1, sub_zero, Nat.cast_add, Nat.cast_one]
        · simp only [hupd.2.2 c hc1 hc2, hc2, ↓reduceIte, hc1, add_zero, sub_zero]
    have hsum : (∑ c : C, (classCount S c : ℝ)) = (n : ℝ) := by
      exact_mod_cast sum_classCount_eq S
    rw [hfun]
    simpa [hsum] using abs_countGiniImpurity_sub_le_of_swap
      (fun c ↦ (classCount S c : ℝ)) (fun _ ↦ Nat.cast_nonneg _) (S i).2 z'.2 hc₀

/-- Binary sample sequence of length `m` with one `false` label at index `0` and `m - 1`
`true` labels at the remaining indices. -/
def impurityTightnessWitness (m : ℕ) : Fin m → Unit × Bool :=
  fun i ↦ ((), decide ((i : ℕ) ≠ 0))

theorem impurityTightnessWitness_def (m : ℕ) :
    impurityTightnessWitness m = fun i : Fin m ↦ ((), decide ((i : ℕ) ≠ 0)) := by
  rfl

@[simp]
theorem impurityTightnessWitness_apply (m : ℕ) (i : Fin m) :
    impurityTightnessWitness m i = ((), decide ((i : ℕ) ≠ 0)) := by
  rfl

private lemma classCount_impurityTightnessWitness {m : ℕ} (hm : 1 ≤ m) :
    classCount (impurityTightnessWitness m) false = 1 ∧
      classCount (impurityTightnessWitness m) true = m - 1 := by
  have hfalse : classCount (impurityTightnessWitness m) false = 1 := by
    rw [classCount_def]
    have hfilt : (Finset.univ.filter fun i : Fin m ↦
        (impurityTightnessWitness m i).2 = false) = {⟨0, hm⟩} := by
      ext i
      simp [impurityTightnessWitness_apply, Fin.ext_iff]
    rw [hfilt, Finset.card_singleton]
  have hsum := sum_classCount_eq (impurityTightnessWitness m)
  rw [Fintype.sum_bool, hfalse] at hsum
  exact ⟨hfalse, by omega⟩

/-- Exact node-impurity change on the tightness witness of size `m ≥ 1`. -/
theorem abs_giniImpurity_impurityTightnessWitness {m : ℕ} (hm : 1 ≤ m) :
    |giniImpurity (impurityTightnessWitness m) -
        giniImpurity (Function.update (impurityTightnessWitness m) ⟨0, hm⟩ ((), true))| =
      2 * ((m : ℝ) - 1) / (m : ℝ) ^ 2 := by
  set S := impurityTightnessWitness m
  set i₀ : Fin m := ⟨0, hm⟩
  set S' := Function.update S i₀ ((), true)
  have hc := classCount_impurityTightnessWitness hm
  have hm_pos : 0 < m := hm
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
  have hG : giniImpurity S = 1 - ((1 / (m : ℝ)) ^ 2 + (((m : ℝ) - 1) / (m : ℝ)) ^ 2) := by
    rw [giniImpurity_eq_one_sub hm_pos S, Fintype.sum_bool, hc.1, hc.2]
    push_cast [hm]
    ring
  have hS'_true : classCount S' true = m := by
    have hfilt : (Finset.univ.filter fun j : Fin m ↦ (S' j).2 = true) = Finset.univ := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, S']
      by_cases hj : j = i₀
      · subst hj; simp
      · have hj0 : (j : ℕ) ≠ 0 := fun h0 ↦ hj (Fin.ext h0)
        simp [Function.update_of_ne hj, S, hj0]
    rw [classCount_def, hfilt, Finset.card_fin]
  have hS'_false : classCount S' false = 0 := by
    have hsum := sum_classCount_eq S'
    rw [Fintype.sum_bool, hS'_true] at hsum
    omega
  have hG' : giniImpurity S' = 0 := by
    rw [giniImpurity_eq_one_sub hm_pos S', Fintype.sum_bool, hS'_true, hS'_false]
    simp only [Nat.cast_zero, zero_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      add_zero]
    rw [div_self hm_ne]
    ring
  rw [hG, hG', sub_zero]
  have hval : 1 - ((1 / (m : ℝ)) ^ 2 + (((m : ℝ) - 1) / (m : ℝ)) ^ 2) =
      2 * ((m : ℝ) - 1) / (m : ℝ) ^ 2 := by
    field_simp [hm_ne]
    ring
  rw [hval, abs_of_nonneg]
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  positivity

/-- Exact `2 / m - 2 / m^2` form of the node-impurity change on the tightness witness. -/
theorem abs_giniImpurity_impurityTightnessWitness_eq_sub {m : ℕ} (hm : 1 ≤ m) :
    |giniImpurity (impurityTightnessWitness m) -
        giniImpurity (Function.update (impurityTightnessWitness m) ⟨0, hm⟩ ((), true))| =
      2 / (m : ℝ) - 2 / (m : ℝ) ^ 2 := by
  rw [abs_giniImpurity_impurityTightnessWitness hm]
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_ne_zero (by omega)).ne'
  field_simp [hm_ne]

/-- Scaled tightness of node-impurity sensitivity: `(m : ℝ) * |G(U) - G(U')|` can be made
arbitrarily close to `2`. -/
theorem lem_impurity_tight_scaled {γ : ℝ} (hγ : 0 < γ) :
    ∃ (m : ℕ) (_ : 2 ≤ m) (S : Fin m → Unit × Bool) (i : Fin m) (z' : Unit × Bool),
      (m : ℝ) * |giniImpurity S - giniImpurity (Function.update S i z')| > 2 - γ := by
  obtain ⟨k, hk⟩ := exists_nat_gt (2 / γ)
  let m := max 2 k
  have hm2 : 2 ≤ m := le_max_left 2 k
  have hm1 : 1 ≤ m := by omega
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm1
  have hm_gt : (2 : ℝ) / γ < m := lt_of_lt_of_le hk (by exact_mod_cast le_max_right 2 k)
  have h2m : 2 / (m : ℝ) < γ := by
    rw [div_lt_iff₀ hm_pos, mul_comm, ← div_lt_iff₀ hγ]
    exact hm_gt
  refine ⟨m, hm2, impurityTightnessWitness m, ⟨0, hm1⟩, ((), true), ?_⟩
  rw [abs_giniImpurity_impurityTightnessWitness hm1]
  have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
  have heq : (m : ℝ) * (2 * ((m : ℝ) - 1) / (m : ℝ) ^ 2) = 2 - 2 / (m : ℝ) := by
    field_simp [hm_ne]
  linarith

/-- Node-impurity sensitivity `2 / m` is tight: for any `γ > 0`, there exist a sample sequence
`S` of size `m ≥ 2` and a single-sample replacement whose impurity change exceeds `2 / m - γ`. -/
theorem lem_impurity_tight {γ : ℝ} (hγ : 0 < γ) :
    ∃ (m : ℕ) (_ : 2 ≤ m) (S : Fin m → Unit × Bool) (i : Fin m) (z' : Unit × Bool),
      |giniImpurity S - giniImpurity (Function.update S i z')| > 2 / (m : ℝ) - γ := by
  obtain ⟨m, hm2, S, i, z', hscaled⟩ := lem_impurity_tight_scaled hγ
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_two hm2
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast le_trans (by decide : 1 ≤ 2) hm2
  refine ⟨m, hm2, S, i, z', ?_⟩
  have h1 : (2 - γ) / (m : ℝ) <
      |giniImpurity S - giniImpurity (Function.update S i z')| := by
    rw [div_lt_iff₀ hm_pos]
    calc
      2 - γ < (m : ℝ) * |giniImpurity S - giniImpurity (Function.update S i z')| := hscaled
      _ = |giniImpurity S - giniImpurity (Function.update S i z')| * (m : ℝ) := mul_comm _ _
  have h2 : γ / (m : ℝ) ≤ γ := div_le_self hγ.le hm1
  have h3 : (2 - γ) / (m : ℝ) = 2 / (m : ℝ) - γ / (m : ℝ) := by ring
  linarith

end NodeImpurity

/-! ### Step 2, Case A: Same-child routing -/

section CaseA

private lemma card_filter_update_pred {n : ℕ} {α : Type*} (S : Fin n → α) (i : Fin n) (z' : α)
    (P : α → Prop) [DecidablePred P] :
    (Finset.univ.filter fun j ↦ P (Function.update S i z' j)).card =
      (Finset.univ.filter fun j ↦ P (S j)).card +
        (if P z' then 1 else 0) - (if P (S i) then 1 else 0) := by
  rw [Finset.card_filter, Finset.card_filter,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase Finset.univ (fun j ↦ if P (S j) then 1 else 0) (Finset.mem_univ i)]
  have hrest : (∑ j ∈ Finset.univ.erase i, if P (Function.update S i z' j) then 1 else 0) =
      ∑ j ∈ Finset.univ.erase i, if P (S j) then 1 else 0 := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  rw [hrest, Function.update_self]
  omega

private lemma leftTotal_update_of_eq {n : ℕ} {X C : Type*} (isLeft : X → Bool)
    (S : Fin n → X × C) (i : Fin n) (z' : X × C) (h : isLeft z'.1 = isLeft (S i).1) :
    leftTotal isLeft (Function.update S i z') = leftTotal isLeft S := by
  rw [leftTotal_def, leftTotal_def, card_filter_update_pred S i z' (fun x ↦ isLeft x.1 = true), h]
  omega

private lemma rightTotal_update_of_eq {n : ℕ} {X C : Type*} (isLeft : X → Bool)
    (S : Fin n → X × C) (i : Fin n) (z' : X × C) (h : isLeft z'.1 = isLeft (S i).1) :
    rightTotal isLeft (Function.update S i z') = rightTotal isLeft S := by
  rw [rightTotal_def, rightTotal_def,
    card_filter_update_pred S i z' (fun x ↦ isLeft x.1 = false), h]
  omega

private lemma leftClassCount_update_of_both_left {n : ℕ} {X C : Type*} [DecidableEq C]
    (isLeft : X → Bool) (S : Fin n → X × C) (i : Fin n) (z' : X × C)
    (h1 : isLeft (S i).1 = true) (h2 : isLeft z'.1 = true) (c : C) :
    (leftClassCount isLeft (Function.update S i z') c : ℝ) =
      (leftClassCount isLeft S c : ℝ) + (if c = z'.2 then 1 else 0) -
        (if c = (S i).2 then 1 else 0) := by
  have hnat : leftClassCount isLeft (Function.update S i z') c =
      leftClassCount isLeft S c + (if z'.2 = c then 1 else 0) -
        (if (S i).2 = c then 1 else 0) := by
    rw [leftClassCount_def, leftClassCount_def,
      card_filter_update_pred S i z' (fun x ↦ isLeft x.1 = true ∧ x.2 = c)]
    simp [h1, h2]
  have hle : (if (S i).2 = c then 1 else 0) ≤ leftClassCount isLeft S c := by
    split_ifs with hc
    · subst hc; exact leftClassCount_pos_of_label h1
    · exact Nat.zero_le _
  have hle' : (if (S i).2 = c then 1 else 0) ≤
      leftClassCount isLeft S c + (if z'.2 = c then 1 else 0) :=
    hle.trans (Nat.le_add_right _ _)
  rw [hnat, Nat.cast_sub hle', Nat.cast_add]
  have heq1 : (if z'.2 = c then (1 : ℕ) else 0) = if c = z'.2 then 1 else 0 := by
    simp only [eq_comm]
  have heq2 : (if (S i).2 = c then (1 : ℕ) else 0) = if c = (S i).2 then 1 else 0 := by
    simp only [eq_comm]
  rw [heq1, heq2]
  push_cast
  rfl

private lemma rightClassCount_update_of_both_left {n : ℕ} {X C : Type*} [DecidableEq C]
    (isLeft : X → Bool) (S : Fin n → X × C) (i : Fin n) (z' : X × C)
    (h1 : isLeft (S i).1 = true) (h2 : isLeft z'.1 = true) (c : C) :
    rightClassCount isLeft (Function.update S i z') c = rightClassCount isLeft S c := by
  rw [rightClassCount_def, rightClassCount_def,
    card_filter_update_pred S i z' (fun x ↦ isLeft x.1 = false ∧ x.2 = c)]
  simp [h1, h2]

private lemma countGiniGain_comm {C : Type*} [Fintype C] (cntL cntR : C → ℝ) :
    countGiniGain cntL cntR = countGiniGain cntR cntL := by
  rw [countGiniGain_def, countGiniGain_def]
  dsimp only
  have hadd : cntL + cntR = cntR + cntL := add_comm _ _
  have hsum : ∑ c, cntL c + ∑ c, cntR c = ∑ c, cntR c + ∑ c, cntL c := add_comm _ _
  rw [hadd, hsum]
  split_ifs with h
  · rfl
  · ring

private lemma giniSplitGain_not {n : ℕ} {X C : Type*} [Fintype C] [DecidableEq C]
    (isLeft : X → Bool) (S : Fin n → X × C) :
    giniSplitGain (fun x ↦ !(isLeft x)) S = giniSplitGain isLeft S := by
  have hL : (fun c ↦ (leftClassCount (fun x ↦ !(isLeft x)) S c : ℝ)) =
      fun c ↦ (rightClassCount isLeft S c : ℝ) := by
    ext c
    congr 1
    simp only [leftClassCount_def, rightClassCount_def, Bool.not_eq_true']
  have hR : (fun c ↦ (rightClassCount (fun x ↦ !(isLeft x)) S c : ℝ)) =
      fun c ↦ (leftClassCount isLeft S c : ℝ) := by
    ext c
    congr 1
    simp only [leftClassCount_def, rightClassCount_def, Bool.not_eq_false']
  rw [giniSplitGain_def, giniSplitGain_def, hL, hR, countGiniGain_comm]

/-- Case A (left child): when both `S i` and `z'` route left, replacing `S i` by `z'` changes
`giniSplitGain` by at most `4 / n`. -/
theorem abs_giniSplitGain_sub_update_le_of_same_left {n : ℕ} {X C : Type*}
    [Fintype C] [DecidableEq C] (isLeft : X → Bool) (S : Fin n → X × C) (i : Fin n)
    (z' : X × C) (h1 : isLeft (S i).1 = true) (h2 : isLeft z'.1 = true) :
    |giniSplitGain isLeft S - giniSplitGain isLeft (Function.update S i z')| ≤ 4 / (n : ℝ) := by
  set S' := Function.update S i z'
  have hn_pos : 0 < n := Fin.pos i
  have hn_real : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  have hnL_pos : 1 ≤ leftTotal isLeft S := by
    have h1' := leftClassCount_pos_of_label h1
    exact h1'.trans (leftClassCount_le_leftTotal isLeft S (S i).2)
  have hnL_real : (0 : ℝ) < (leftTotal isLeft S : ℝ) := by exact_mod_cast hnL_pos
  rw [giniSplitGain_eq_formula hn_pos isLeft S, giniSplitGain_eq_formula hn_pos isLeft S']
  have hLtot : leftTotal isLeft S' = leftTotal isLeft S :=
    leftTotal_update_of_eq isLeft S i z' (h2.trans h1.symm)
  have hRtot : rightTotal isLeft S' = rightTotal isLeft S :=
    rightTotal_update_of_eq isLeft S i z' (h2.trans h1.symm)
  have hRcnt : (fun c ↦ (rightClassCount isLeft S' c : ℝ)) =
      fun c ↦ (rightClassCount isLeft S c : ℝ) := by
    ext c
    exact_mod_cast rightClassCount_update_of_both_left isLeft S i z' h1 h2 c
  rw [hLtot, hRtot, hRcnt]
  have hsplit : giniImpurity S - ((leftTotal isLeft S : ℝ) / n) *
        countGiniImpurity (fun c ↦ (leftClassCount isLeft S c : ℝ)) -
      ((rightTotal isLeft S : ℝ) / n) *
        countGiniImpurity (fun c ↦ (rightClassCount isLeft S c : ℝ)) -
      (giniImpurity S' - ((leftTotal isLeft S : ℝ) / n) *
        countGiniImpurity (fun c ↦ (leftClassCount isLeft S' c : ℝ)) -
      ((rightTotal isLeft S : ℝ) / n) *
        countGiniImpurity (fun c ↦ (rightClassCount isLeft S c : ℝ))) =
      (giniImpurity S - giniImpurity S') + ((leftTotal isLeft S : ℝ) / n) *
        (countGiniImpurity (fun c ↦ (leftClassCount isLeft S' c : ℝ)) -
          countGiniImpurity (fun c ↦ (leftClassCount isLeft S c : ℝ))) := by ring
  rw [hsplit]
  have hP := abs_giniImpurity_sub_update_le S i z'
  have hLfun : (fun c ↦ (leftClassCount isLeft S' c : ℝ)) =
      fun c ↦ (leftClassCount isLeft S c : ℝ) + (if c = z'.2 then 1 else 0) -
        (if c = (S i).2 then 1 else 0) := by
    ext c
    exact leftClassCount_update_of_both_left isLeft S i z' h1 h2 c
  have hLsum : (∑ c : C, (leftClassCount isLeft S c : ℝ)) = (leftTotal isLeft S : ℝ) := by
    exact_mod_cast sum_leftClassCount isLeft S
  have hc₀ : (1 : ℝ) ≤ (leftClassCount isLeft S (S i).2 : ℝ) := by
    exact_mod_cast leftClassCount_pos_of_label h1
  have hL := abs_countGiniImpurity_sub_le_of_swap
    (fun c ↦ (leftClassCount isLeft S c : ℝ)) (fun _ ↦ Nat.cast_nonneg _) (S i).2 z'.2 hc₀
  rw [← hLfun, hLsum] at hL
  have hmul : |(leftTotal isLeft S : ℝ) / (n : ℝ) *
      (countGiniImpurity (fun c ↦ (leftClassCount isLeft S' c : ℝ)) -
        countGiniImpurity (fun c ↦ (leftClassCount isLeft S c : ℝ)))| ≤ 2 / (n : ℝ) := by
    rw [abs_mul, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hn_real.le)]
    calc
      (leftTotal isLeft S : ℝ) / (n : ℝ) *
          |countGiniImpurity (fun c ↦ (leftClassCount isLeft S' c : ℝ)) -
            countGiniImpurity (fun c ↦ (leftClassCount isLeft S c : ℝ))|
        ≤ (leftTotal isLeft S : ℝ) / (n : ℝ) * (2 / (leftTotal isLeft S : ℝ)) :=
          mul_le_mul_of_nonneg_left hL (div_nonneg (Nat.cast_nonneg _) hn_real.le)
      _ = 2 / (n : ℝ) := by field_simp [hnL_real.ne']
  calc
    |(giniImpurity S - giniImpurity S') + ((leftTotal isLeft S : ℝ) / n) *
        (countGiniImpurity (fun c ↦ (leftClassCount isLeft S' c : ℝ)) -
          countGiniImpurity (fun c ↦ (leftClassCount isLeft S c : ℝ)))|
      ≤ |giniImpurity S - giniImpurity S'| + |(leftTotal isLeft S : ℝ) / (n : ℝ) *
          (countGiniImpurity (fun c ↦ (leftClassCount isLeft S' c : ℝ)) -
            countGiniImpurity (fun c ↦ (leftClassCount isLeft S c : ℝ)))| := abs_add_le _ _
    _ ≤ 2 / (n : ℝ) + 2 / (n : ℝ) := add_le_add hP hmul
    _ = 4 / (n : ℝ) := by ring

/-- Case A (right child): when both `S i` and `z'` route right, replacing `S i` by `z'` changes
`giniSplitGain` by at most `4 / n`. -/
theorem abs_giniSplitGain_sub_update_le_of_same_right {n : ℕ} {X C : Type*}
    [Fintype C] [DecidableEq C] (isLeft : X → Bool) (S : Fin n → X × C) (i : Fin n)
    (z' : X × C) (h1 : isLeft (S i).1 = false) (h2 : isLeft z'.1 = false) :
    |giniSplitGain isLeft S - giniSplitGain isLeft (Function.update S i z')| ≤ 4 / (n : ℝ) := by
  rw [← giniSplitGain_not isLeft S, ← giniSplitGain_not isLeft (Function.update S i z')]
  exact abs_giniSplitGain_sub_update_le_of_same_left (fun x ↦ !(isLeft x)) S i z'
    (by simp [h1]) (by simp [h2])

end CaseA

/-! ### Step 2, Case B: Cross-child routing -/

section CaseB

private lemma sum_sq_le_sq_sum {C : Type*} (s : Finset C) (f : C → ℝ)
    (hf : ∀ c ∈ s, 0 ≤ f c) :
    ∑ c ∈ s, f c ^ 2 ≤ (∑ c ∈ s, f c) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ c ∈ s, 0 ≤ f c := fun c hc ↦ hf c (Finset.mem_insert_of_mem hc)
    have hsum_nn : 0 ≤ ∑ c ∈ s, f c := Finset.sum_nonneg hfs
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_sq]
    nlinarith [ih hfs]

private lemma sum_sq_le_one_split {C : Type*} [Fintype C] (f : C → ℝ)
    (hf : ∀ c, 0 ≤ f c) (c₁ : C) :
    ∑ c, f c ^ 2 ≤ f c₁ ^ 2 + (∑ c, f c - f c₁) ^ 2 := by
  classical
  rw [← Finset.add_sum_erase Finset.univ (fun c ↦ f c ^ 2) (Finset.mem_univ c₁)]
  have hsum : ∑ c, f c - f c₁ = ∑ c ∈ Finset.univ.erase c₁, f c := by
    rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ c₁)]
    ring
  rw [hsum]
  exact add_le_add le_rfl (sum_sq_le_sq_sum _ f fun c _ ↦ hf c)

private lemma sum_sq_le_two_split {C : Type*} [Fintype C] (f : C → ℝ)
    (hf : ∀ c, 0 ≤ f c) {c₁ c₂ : C} (hne : c₁ ≠ c₂) :
    ∑ c, f c ^ 2 ≤ f c₁ ^ 2 + f c₂ ^ 2 + (∑ c, f c - f c₁ - f c₂) ^ 2 := by
  classical
  have hc₂ : c₂ ∈ Finset.univ.erase c₁ := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ c₂⟩
  rw [← Finset.add_sum_erase Finset.univ (fun c ↦ f c ^ 2) (Finset.mem_univ c₁),
    ← Finset.add_sum_erase (Finset.univ.erase c₁) (fun c ↦ f c ^ 2) hc₂]
  have hsum : ∑ c, f c - f c₁ - f c₂ = ∑ c ∈ (Finset.univ.erase c₁).erase c₂, f c := by
    rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ c₁),
      ← Finset.add_sum_erase (Finset.univ.erase c₁) f hc₂]
    ring
  rw [hsum, ← add_assoc]
  exact add_le_add le_rfl (sum_sq_le_sq_sum _ f fun c _ ↦ hf c)

private lemma sum_sq_sub_one_at {C : Type*} [Fintype C] [DecidableEq C] (f : C → ℝ) (c₁ : C) :
    (∑ c, (f c - if c = c₁ then 1 else 0) ^ 2) = (∑ c, f c ^ 2) - 2 * f c₁ + 1 := by
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ c₁),
    ← Finset.add_sum_erase Finset.univ (fun c ↦ f c ^ 2) (Finset.mem_univ c₁)]
  have hrest : ∑ c ∈ Finset.univ.erase c₁, (f c - if c = c₁ then (1 : ℝ) else 0) ^ 2 =
      ∑ c ∈ Finset.univ.erase c₁, f c ^ 2 := by
    refine Finset.sum_congr rfl fun c hc ↦ ?_
    simp [(Finset.mem_erase.mp hc).1]
  rw [hrest]
  simp only [↓reduceIte]
  ring

private lemma sum_sq_add_one_at {C : Type*} [Fintype C] [DecidableEq C] (f : C → ℝ) (c₂ : C) :
    (∑ c, (f c + if c = c₂ then 1 else 0) ^ 2) = (∑ c, f c ^ 2) + 2 * f c₂ + 1 := by
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ c₂),
    ← Finset.add_sum_erase Finset.univ (fun c ↦ f c ^ 2) (Finset.mem_univ c₂)]
  have hrest : ∑ c ∈ Finset.univ.erase c₂, (f c + if c = c₂ then (1 : ℝ) else 0) ^ 2 =
      ∑ c ∈ Finset.univ.erase c₂, f c ^ 2 := by
    refine Finset.sum_congr rfl fun c hc ↦ ?_
    simp [(Finset.mem_erase.mp hc).1]
  rw [hrest]
  simp only [↓reduceIte]
  ring

/-- Exact binary cross-routing identity for moving one class-`true` sample from the left child
to the right child as a class-`false` sample. -/
theorem caseB_binary_exact {n : ℕ} {X : Type*} (isLeft : X → Bool) (S : Fin n → X × Bool)
    (i : Fin n) (z' : X × Bool) (hiL : isLeft (S i).1 = true) (hilab : (S i).2 = true)
    (hzR : isLeft z'.1 = false) (hzlab : z'.2 = false)
    (hnL : 2 ≤ leftTotal isLeft S) (hnR : 1 ≤ rightTotal isLeft S) :
    (n : ℝ) * (giniSplitGain isLeft (Function.update S i z') - giniSplitGain isLeft S) =
      2 * (2 * (((leftClassCount isLeft S true : ℝ) +
          (rightClassCount isLeft S true : ℝ)) / n) - 1) - 2 / n +
        2 * ((leftTotal isLeft S : ℝ) - (leftClassCount isLeft S true : ℝ)) ^ 2 /
          ((leftTotal isLeft S : ℝ) * ((leftTotal isLeft S : ℝ) - 1)) -
        2 * (rightClassCount isLeft S true : ℝ) ^ 2 /
          ((rightTotal isLeft S : ℝ) * ((rightTotal isLeft S : ℝ) + 1)) := by
  set S' := Function.update S i z'
  set nL := leftTotal isLeft S
  set nR := rightTotal isLeft S
  set m := leftClassCount isLeft S true
  set k := rightClassCount isLeft S true
  have hm1 : 1 ≤ m := by simpa [m, hilab] using leftClassCount_pos_of_label hiL
  have hmnL : m ≤ nL := leftClassCount_le_leftTotal isLeft S true
  have hknR : k ≤ nR := rightClassCount_le_rightTotal isLeft S true
  have htot : nL + nR = n := leftTotal_add_rightTotal isLeft S
  have hm_false : leftClassCount isLeft S false = nL - m := by
    have h := sum_leftClassCount isLeft S
    rw [Fintype.sum_bool] at h
    omega
  have hk_false : rightClassCount isLeft S false = nR - k := by
    have h := sum_rightClassCount isLeft S
    rw [Fintype.sum_bool] at h
    omega
  have hP_true : classCount S true = m + k :=
    (leftClassCount_add_rightClassCount isLeft S true).symm
  have hP_false : classCount S false = n - (m + k) := by
    have h := sum_classCount_eq S
    rw [Fintype.sum_bool, hP_true] at h
    omega
  have hL'_true : leftClassCount isLeft S' true = m - 1 := by
    rw [leftClassCount_def, card_filter_update_pred S i z' (fun x ↦ isLeft x.1 = true ∧ x.2 = true),
      ← leftClassCount_def]
    simp [m, hiL, hilab, hzR]
  have hL'_false : leftClassCount isLeft S' false = nL - m := by
    rw [leftClassCount_def,
      card_filter_update_pred S i z' (fun x ↦ isLeft x.1 = true ∧ x.2 = false),
      ← leftClassCount_def]
    simp [hiL, hilab, hzR, hm_false]
  have hR'_true : rightClassCount isLeft S' true = k := by
    rw [rightClassCount_def,
      card_filter_update_pred S i z' (fun x ↦ isLeft x.1 = false ∧ x.2 = true),
      ← rightClassCount_def]
    simp [k, hiL, hzlab]
  have hR'_false : rightClassCount isLeft S' false = nR - k + 1 := by
    rw [rightClassCount_def,
      card_filter_update_pred S i z' (fun x ↦ isLeft x.1 = false ∧ x.2 = false),
      ← rightClassCount_def]
    simp [hiL, hzR, hzlab, hk_false]
  have hP'_true : classCount S' true = m + k - 1 := by
    rw [← leftClassCount_add_rightClassCount isLeft S' true, hL'_true, hR'_true]
    omega
  have hP'_false : classCount S' false = n - (m + k) + 1 := by
    rw [← leftClassCount_add_rightClassCount isLeft S' false, hL'_false, hR'_false]
    omega
  rw [mul_sub, nat_mul_giniSplitGain, nat_mul_giniSplitGain]
  have hsumL : (∑ c : Bool, (leftClassCount isLeft S c : ℝ)) = nL := by
    rw [Fintype.sum_bool, hm_false]; push_cast [hmnL]; ring
  have hsumR : (∑ c : Bool, (rightClassCount isLeft S c : ℝ)) = nR := by
    rw [Fintype.sum_bool, hk_false]; push_cast [hknR]; ring
  have hsumP : (∑ c : Bool, (classCount S c : ℝ)) = n := by
    exact_mod_cast sum_classCount_eq S
  have hsumL' : (∑ c : Bool, (leftClassCount isLeft S' c : ℝ)) = (nL : ℝ) - 1 := by
    rw [Fintype.sum_bool, hL'_true, hL'_false]
    push_cast [hm1, hmnL]
    ring
  have hsumR' : (∑ c : Bool, (rightClassCount isLeft S' c : ℝ)) = (nR : ℝ) + 1 := by
    rw [Fintype.sum_bool, hR'_true, hR'_false]
    push_cast [hknR]
    ring
  have hsumP' : (∑ c : Bool, (classCount S' c : ℝ)) = n := by
    exact_mod_cast sum_classCount_eq S'
  have hnL_ne : (nL : ℝ) ≠ 0 := by positivity
  have hnL1_ne : (nL : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ nL := by exact_mod_cast hnL
    linarith
  have hnR_ne : (nR : ℝ) ≠ 0 := by positivity
  have hnR1_ne : (nR : ℝ) + 1 ≠ 0 := by positivity
  have hn_ne : (n : ℝ) ≠ 0 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast (by omega : 2 ≤ n)
    linarith
  rw [purityTerm_of_sum_ne_zero (hsumL'.symm ▸ hnL1_ne),
    purityTerm_of_sum_ne_zero (hsumR'.symm ▸ hnR1_ne),
    purityTerm_of_sum_ne_zero (hsumP'.symm ▸ hn_ne),
    purityTerm_of_sum_ne_zero (hsumL.symm ▸ hnL_ne),
    purityTerm_of_sum_ne_zero (hsumR.symm ▸ hnR_ne),
    purityTerm_of_sum_ne_zero (hsumP.symm ▸ hn_ne),
    hsumL', hsumR', hsumP', hsumL, hsumR, hsumP]
  simp only [Fintype.sum_bool, hL'_true, hL'_false, hR'_true, hR'_false, hP'_true, hP'_false,
    hm_false, hk_false, hP_true, hP_false]
  have hmk_le : m + k ≤ n := by omega
  have hmk_pos : 1 ≤ m + k := by omega
  push_cast [hm1, hmnL, hknR, hmk_le, hmk_pos]
  have hntot : (n : ℝ) = (nL : ℝ) + (nR : ℝ) := by exact_mod_cast htot.symm
  rw [hntot]
  field_simp [hnL_ne, hnL1_ne, hnR_ne, hnR1_ne]
  ring

private lemma purityTerm_add_one_sub_le {C : Type*} [Fintype C] [DecidableEq C]
    (cnt : C → ℝ) (hcnt : ∀ c, 0 ≤ cnt c) (c₂ : C) :
    purityTerm (fun c ↦ cnt c + (if c = c₂ then 1 else 0)) - purityTerm cnt ≤ 1 := by
  set nR := ∑ c, cnt c
  set cnt' : C → ℝ := fun c ↦ cnt c + (if c = c₂ then 1 else 0)
  have hsum' : ∑ c, cnt' c = nR + 1 := by
    simp only [cnt', Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rfl
  have hnR_nn : 0 ≤ nR := Finset.sum_nonneg fun c _ ↦ hcnt c
  by_cases hnR0 : nR = 0
  · have hzero : ∀ c, cnt c = 0 := fun c ↦
      le_antisymm ((Finset.single_le_sum (fun d _ ↦ hcnt d) (Finset.mem_univ c)).trans hnR0.le)
        (hcnt c)
    have hsq' : ∑ c, cnt' c ^ 2 = 1 := by
      have hsub : cnt' = fun c ↦ if c = c₂ then (1 : ℝ) else 0 := by
        ext c; simp [cnt', hzero c]
      rw [hsub]
      simp [apply_ite (fun x : ℝ ↦ x ^ 2)]
    rw [purityTerm_of_sum_eq_zero hnR0, purityTerm_of_sum_ne_zero (by rw [hsum', hnR0]; norm_num),
      hsum', hnR0, zero_add, hsq']
    norm_num
  · have hnR_pos : 0 < nR := lt_of_le_of_ne hnR_nn (Ne.symm hnR0)
    have hnR1_pos : 0 < nR + 1 := by linarith
    rw [purityTerm_of_sum_ne_zero (hsum'.symm ▸ hnR1_pos.ne'),
      purityTerm_of_sum_ne_zero hnR0, hsum', sum_sq_add_one_at cnt c₂]
    have hle_sq : cnt c₂ ^ 2 ≤ ∑ c, cnt c ^ 2 :=
      Finset.single_le_sum (fun c _ ↦ sq_nonneg (cnt c)) (Finset.mem_univ c₂)
    have hle_sum : cnt c₂ ≤ nR :=
      Finset.single_le_sum (fun c _ ↦ hcnt c) (Finset.mem_univ c₂)
    rw [div_sub_div _ _ hnR1_pos.ne' hnR0, div_le_one (mul_pos hnR1_pos hnR_pos)]
    nlinarith [sq_nonneg (nR - cnt c₂)]

private lemma purityTerm_sub_one_at_sum_one {C : Type*} [Fintype C] [DecidableEq C]
    (cnt : C → ℝ) (hcnt : ∀ c, 0 ≤ cnt c) {c₁ : C} (hc₁ : 1 ≤ cnt c₁)
    (hsum : ∑ c, cnt c = 1) :
    cnt c₁ = 1 ∧ (∀ c ≠ c₁, cnt c = 0) ∧
      purityTerm (fun c ↦ cnt c - (if c = c₁ then 1 else 0)) - purityTerm cnt = -1 := by
  have hc₁_eq : cnt c₁ = 1 :=
    le_antisymm ((Finset.single_le_sum (fun c _ ↦ hcnt c) (Finset.mem_univ c₁)).trans hsum.le) hc₁
  have hzero : ∀ c ≠ c₁, cnt c = 0 := by
    intro c hne
    have hsum_erase : ∑ d ∈ Finset.univ.erase c₁, cnt d = 0 := by
      have hsp := Finset.add_sum_erase Finset.univ cnt (Finset.mem_univ c₁)
      linarith
    exact (Finset.sum_eq_zero_iff_of_nonneg fun d _ ↦ hcnt d).mp hsum_erase c
      (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ c⟩)
  have hL'_zero : (fun c ↦ cnt c - (if c = c₁ then (1 : ℝ) else 0)) = 0 := by
    ext c
    by_cases hc : c = c₁
    · subst hc; simp [hc₁_eq]
    · simp [hc, hzero c hc]
  have hsqL : ∑ c, cnt c ^ 2 = 1 := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ c₁)]
    have hrest : ∑ c ∈ Finset.univ.erase c₁, cnt c ^ 2 = 0 :=
      Finset.sum_eq_zero fun c hc ↦ by simp [hzero c (Finset.mem_erase.mp hc).1]
    rw [hrest, add_zero, hc₁_eq, one_pow]
  refine ⟨hc₁_eq, hzero, ?_⟩
  rw [hL'_zero, purityTerm_of_sum_eq_zero (by simp),
    purityTerm_of_sum_ne_zero (hsum ▸ one_ne_zero), hsum, hsqL]
  norm_num

private lemma caseB_mul_sub_lt_two {C : Type*} [Fintype C] [DecidableEq C]
    (cntL cntR : C → ℝ) (hL : ∀ c, 0 ≤ cntL c) (hR : ∀ c, 0 ≤ cntR c)
    (c₁ c₂ : C) (hc₁ : 1 ≤ cntL c₁) :
    (∑ c, cntL c + ∑ c, cntR c) *
        (countGiniGain (fun c ↦ cntL c - (if c = c₁ then 1 else 0))
            (fun c ↦ cntR c + (if c = c₂ then 1 else 0)) -
          countGiniGain cntL cntR) < 2 := by
  set nL := ∑ c, cntL c
  set nR := ∑ c, cntR c
  set n := nL + nR
  set cntL' : C → ℝ := fun c ↦ cntL c - (if c = c₁ then 1 else 0)
  set cntR' : C → ℝ := fun c ↦ cntR c + (if c = c₂ then 1 else 0)
  have hL' : ∀ c, 0 ≤ cntL' c := fun c ↦ by
    by_cases hc : c = c₁
    · subst hc; simp [cntL']; linarith
    · simp [cntL', hc, hL c]
  have hR' : ∀ c, 0 ≤ cntR' c := fun c ↦ by
    have := hR c
    by_cases hc : c = c₂
    · subst hc; simp [cntR']; linarith
    · simp [cntR', hc, this]
  have hsumL' : ∑ c, cntL' c = nL - 1 := by
    simp only [cntL', Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rfl
  have hsumR' : ∑ c, cntR' c = nR + 1 := by
    simp only [cntR', Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rfl
  have hnL_ge : 1 ≤ nL := hc₁.trans (Finset.single_le_sum (fun c _ ↦ hL c) (Finset.mem_univ c₁))
  have hnR_nn : 0 ≤ nR := Finset.sum_nonneg fun c _ ↦ hR c
  have hn_pos : 0 < n := by linarith
  have hmul : n * (countGiniGain cntL' cntR' - countGiniGain cntL cntR) =
      (purityTerm cntL' - purityTerm cntL) + (purityTerm cntR' - purityTerm cntR) -
        (purityTerm (cntL' + cntR') - purityTerm (cntL + cntR)) := by
    have h1 := sum_mul_countGiniGain hL' hR'
    rw [hsumL', hsumR', show (nL - 1) + (nR + 1) = n by ring] at h1
    have h2 := sum_mul_countGiniGain hL hR
    linarith
  rw [hmul]
  have hR_le : purityTerm cntR' - purityTerm cntR ≤ 1 := purityTerm_add_one_sub_le cntR hR c₂
  by_cases hceq : c₁ = c₂
  · subst hceq
    have hadd_eq : cntL' + cntR' = cntL + cntR := by
      ext c; simp [cntL', cntR']
    rw [hadd_eq, sub_self, sub_zero]
    have hL_lt : purityTerm cntL' - purityTerm cntL < 1 := by
      by_cases hnL1 : nL = 1
      · have h1 := (purityTerm_sub_one_at_sum_one cntL hL hc₁ hnL1).2.2
        linarith
      · have hnL_gt : 1 < nL := lt_of_le_of_ne hnL_ge (Ne.symm hnL1)
        have hnL1_pos : 0 < nL - 1 := by linarith
        rw [purityTerm_of_sum_ne_zero (hsumL'.symm ▸ hnL1_pos.ne'),
          purityTerm_of_sum_ne_zero (by linarith), hsumL', sum_sq_sub_one_at cntL c₁]
        have hsq_le := sum_sq_le_one_split cntL hL c₁
        have hc₁_le : cntL c₁ ≤ nL :=
          Finset.single_le_sum (fun c _ ↦ hL c) (Finset.mem_univ c₁)
        rw [div_sub_div _ _ hnL1_pos.ne' (by linarith), div_lt_one (mul_pos hnL1_pos (by linarith))]
        nlinarith [sq_nonneg (cntL c₁ - 1), mul_nonneg (show 0 ≤ cntL c₁ - 1 by linarith)
          (show 0 ≤ 2 * nL - cntL c₁ - 1 by linarith)]
    linarith
  · have hsum_LR : ∑ c, (cntL + cntR) c = n := by
      simp only [Pi.add_apply, Finset.sum_add_distrib]; rfl
    have hadd_eq : cntL' + cntR' =
        fun c ↦ (cntL + cntR) c + (if c = c₂ then 1 else 0) - (if c = c₁ then 1 else 0) := by
      ext c; simp only [Pi.add_apply, cntL', cntR']; ring
    have hsum_LR' : ∑ c, (cntL' + cntR') c = n := by
      simp only [Pi.add_apply, Finset.sum_add_distrib, hsumL', hsumR']; ring
    have hP_eq : purityTerm (cntL' + cntR') - purityTerm (cntL + cntR) =
        2 * (cntL c₂ + cntR c₂ - (cntL c₁ + cntR c₁) + 1) / n := by
      rw [purityTerm_of_sum_ne_zero (hsum_LR' ▸ hn_pos.ne'),
        purityTerm_of_sum_ne_zero (hsum_LR ▸ hn_pos.ne'), hsum_LR', hsum_LR, ← sub_div, hadd_eq,
        sum_sq_swap_sub (cntL + cntR) hceq]
      simp only [Pi.add_apply]
    have hfL : 1 + (purityTerm cntL' - purityTerm cntL) + 2 * (cntL c₁ - cntL c₂ - 1) / n < 2 := by
      by_cases hnL1 : nL = 1
      · have h1 := purityTerm_sub_one_at_sum_one cntL hL hc₁ hnL1
        have hc₂_eq : cntL c₂ = 0 := h1.2.1 c₂ (Ne.symm hceq)
        rw [h1.2.2, h1.1, hc₂_eq]
        norm_num
      · have hnL_gt : 1 < nL := lt_of_le_of_ne hnL_ge (Ne.symm hnL1)
        have hnL1_pos : 0 < nL - 1 := by linarith
        have hL_eq : purityTerm cntL' - purityTerm cntL =
            ((∑ c, cntL c ^ 2) - (2 * cntL c₁ - 1) * nL) / (nL * (nL - 1)) := by
          rw [purityTerm_of_sum_ne_zero (hsumL'.symm ▸ hnL1_pos.ne'),
            purityTerm_of_sum_ne_zero (by linarith), hsumL', sum_sq_sub_one_at cntL c₁,
            div_sub_div _ _ hnL1_pos.ne' (by linarith)]
          congr 1 <;> ring
        rw [hL_eq]
        have hsq_le := sum_sq_le_two_split cntL hL hceq
        have ha_sum : cntL c₁ + cntL c₂ ≤ nL := sum_two_le_sum_of_ne hL hceq
        set Ssq := ∑ c, cntL c ^ 2
        set u := cntL c₁ - 1
        set v := cntL c₂
        set w := nL - cntL c₁ - cntL c₂
        have hu : 0 ≤ u := by linarith
        have hv : 0 ≤ v := hL c₂
        have hw : 0 ≤ w := by linarith
        have hden_pos : 0 < nL * (nL - 1) * n := mul_pos (mul_pos (by linarith) hnL1_pos) hn_pos
        have hpoly : 0 < 2 * nL * (2 * u * v + u * w + v ^ 2 + 2 * v * w + u + v + w) +
            2 * nR * (u ^ 2 + 2 * u * v + 2 * u * w + v * w + u + v + w) := by
          have hs : 0 < u + v + w := by dsimp [u, v, w]; linarith
          have h1 : 0 < 2 * u * v + u * w + v ^ 2 + 2 * v * w + u + v + w := by nlinarith
          have h2 : 0 ≤ u ^ 2 + 2 * u * v + 2 * u * w + v * w + u + v + w := by nlinarith
          nlinarith
        have halg : 2 * nL * (2 * u * v + u * w + v ^ 2 + 2 * v * w + u + v + w) +
            2 * nR * (u ^ 2 + 2 * u * v + 2 * u * w + v * w + u + v + w) =
            n * (nL * (nL - 1) - ((cntL c₁ ^ 2 + cntL c₂ ^ 2 + (nL - cntL c₁ - cntL c₂) ^ 2) -
              (2 * cntL c₁ - 1) * nL)) - 2 * nL * (nL - 1) * (cntL c₁ - cntL c₂ - 1) := by
          dsimp only [n, u, v, w]; ring
        have hnum_le : Ssq ≤ cntL c₁ ^ 2 + cntL c₂ ^ 2 + (nL - cntL c₁ - cntL c₂) ^ 2 := hsq_le
        have hmul_le := mul_le_mul_of_nonneg_left hnum_le hn_pos.le
        have hprod_pos : 0 < n * (nL * (nL - 1) - (Ssq - (2 * cntL c₁ - 1) * nL)) -
            2 * nL * (nL - 1) * (cntL c₁ - cntL c₂ - 1) := by
          linarith only [hpoly, halg, hmul_le]
        have hdiff_pos : 0 < 2 - (1 + (Ssq - (2 * cntL c₁ - 1) * nL) / (nL * (nL - 1)) +
            2 * (cntL c₁ - cntL c₂ - 1) / n) := by
          rw [← mul_pos_iff_of_pos_left hden_pos]
          have hid : nL * (nL - 1) * n * (2 - (1 + (Ssq - (2 * cntL c₁ - 1) * nL) /
              (nL * (nL - 1)) + 2 * (cntL c₁ - cntL c₂ - 1) / n)) =
              n * (nL * (nL - 1) - (Ssq - (2 * cntL c₁ - 1) * nL)) -
                2 * nL * (nL - 1) * (cntL c₁ - cntL c₂ - 1) := by
            field_simp [show nL ≠ 0 by linarith, hnL1_pos.ne', hn_pos.ne']
            ring
          linarith only [hid, hprod_pos]
        linarith only [hdiff_pos]
    have hgR : -1 + (purityTerm cntR' - purityTerm cntR) + 2 * (cntR c₁ - cntR c₂) / n ≤ 0 := by
      by_cases hnR0 : nR = 0
      · have hzero : ∀ c, cntR c = 0 := fun c ↦
          le_antisymm ((Finset.single_le_sum (fun d _ ↦ hR d) (Finset.mem_univ c)).trans hnR0.le)
            (hR c)
        have hsq' : ∑ c, cntR' c ^ 2 = 1 := by
          have hsub : cntR' = fun c ↦ if c = c₂ then (1 : ℝ) else 0 := by
            ext c; simp [cntR', hzero c]
          rw [hsub]
          simp [apply_ite (fun x : ℝ ↦ x ^ 2)]
        have hR1 : purityTerm cntR' - purityTerm cntR = 1 := by
          rw [purityTerm_of_sum_eq_zero hnR0,
            purityTerm_of_sum_ne_zero (by rw [hsumR', hnR0]; norm_num), hsumR', hnR0, zero_add,
            hsq']
          norm_num
        rw [hR1, hzero c₁, hzero c₂]
        norm_num
      · have hnR_pos : 0 < nR := lt_of_le_of_ne hnR_nn (Ne.symm hnR0)
        have hnR1_pos : 0 < nR + 1 := by linarith
        have hR_eq : purityTerm cntR' - purityTerm cntR =
            ((2 * cntR c₂ + 1) * nR - ∑ c, cntR c ^ 2) / (nR * (nR + 1)) := by
          rw [purityTerm_of_sum_ne_zero (hsumR'.symm ▸ hnR1_pos.ne'),
            purityTerm_of_sum_ne_zero hnR0, hsumR', sum_sq_add_one_at cntR c₂,
            div_sub_div _ _ hnR1_pos.ne' hnR0]
          congr 1 <;> ring
        rw [hR_eq]
        have hsq_ge : cntR c₁ ^ 2 + cntR c₂ ^ 2 ≤ ∑ c, cntR c ^ 2 :=
          sum_two_le_sum_of_ne (fun c ↦ sq_nonneg (cntR c)) hceq
        set Ssq := ∑ c, cntR c ^ 2
        have hden_pos : 0 < nR * (nR + 1) * n := mul_pos (mul_pos hnR_pos hnR1_pos) hn_pos
        have hpoly : 0 ≤ (nR + 1) * ((nR - cntR c₁) ^ 2 + cntR c₂ ^ 2) +
            (nL - 1) * ((nR - cntR c₂) ^ 2 + cntR c₁ ^ 2) := by
          have h1 : 0 ≤ nR + 1 := by linarith
          have h2 : 0 ≤ nL - 1 := by linarith
          positivity
        have halg : (nR + 1) * ((nR - cntR c₁) ^ 2 + cntR c₂ ^ 2) +
            (nL - 1) * ((nR - cntR c₂) ^ 2 + cntR c₁ ^ 2) =
            n * (nR * (nR + 1) - ((2 * cntR c₂ + 1) * nR - (cntR c₁ ^ 2 + cntR c₂ ^ 2))) -
              2 * nR * (nR + 1) * (cntR c₁ - cntR c₂) := by
          dsimp only [n]; ring
        have hmul_le := mul_le_mul_of_nonneg_left hsq_ge hn_pos.le
        have hprod_nn : 0 ≤ n * (nR * (nR + 1) - ((2 * cntR c₂ + 1) * nR - Ssq)) -
            2 * nR * (nR + 1) * (cntR c₁ - cntR c₂) := by
          linarith only [hpoly, halg, hmul_le]
        have hneg_nn : 0 ≤ -(-1 + ((2 * cntR c₂ + 1) * nR - Ssq) / (nR * (nR + 1)) +
            2 * (cntR c₁ - cntR c₂) / n) := by
          rw [← mul_nonneg_iff_of_pos_left hden_pos]
          have hid : nR * (nR + 1) * n * (-(-1 + ((2 * cntR c₂ + 1) * nR - Ssq) / (nR * (nR + 1)) +
              2 * (cntR c₁ - cntR c₂) / n)) =
              n * (nR * (nR + 1) - ((2 * cntR c₂ + 1) * nR - Ssq)) -
                2 * nR * (nR + 1) * (cntR c₁ - cntR c₂) := by
            field_simp [hnR_pos.ne', hnR1_pos.ne', hn_pos.ne']
            ring
          linarith only [hid, hprod_nn]
        linarith only [hneg_nn]
    have hdecomp : (purityTerm cntL' - purityTerm cntL) + (purityTerm cntR' - purityTerm cntR) -
        (purityTerm (cntL' + cntR') - purityTerm (cntL + cntR)) =
        (1 + (purityTerm cntL' - purityTerm cntL) + 2 * (cntL c₁ - cntL c₂ - 1) / n) +
          (-1 + (purityTerm cntR' - purityTerm cntR) + 2 * (cntR c₁ - cntR c₂) / n) := by
      rw [hP_eq]; ring
    linarith only [hdecomp, hfL, hgR]

/-- General-`K` cross-routing bound: moving one unit of mass from class `c₁` in `cntL` to
class `c₂` in `cntR` changes `(nL + nR) * countGiniGain cntL cntR` by strictly less than `2`. -/
theorem caseB_abs_mul_sub_lt_two {C : Type*} [Fintype C] [DecidableEq C]
    (cntL cntR : C → ℝ) (hL : ∀ c, 0 ≤ cntL c) (hR : ∀ c, 0 ≤ cntR c)
    (c₁ c₂ : C) (hc₁ : 1 ≤ cntL c₁) :
    |(∑ c, cntL c + ∑ c, cntR c) *
        (countGiniGain (fun c ↦ cntL c - (if c = c₁ then 1 else 0))
            (fun c ↦ cntR c + (if c = c₂ then 1 else 0)) -
          countGiniGain cntL cntR)| < 2 := by
  set nL := ∑ c, cntL c
  set nR := ∑ c, cntR c
  set cntL' : C → ℝ := fun c ↦ cntL c - (if c = c₁ then 1 else 0)
  set cntR' : C → ℝ := fun c ↦ cntR c + (if c = c₂ then 1 else 0)
  have hupper : (nL + nR) * (countGiniGain cntL' cntR' - countGiniGain cntL cntR) < 2 :=
    caseB_mul_sub_lt_two cntL cntR hL hR c₁ c₂ hc₁
  have hL' : ∀ c, 0 ≤ cntL' c := fun c ↦ by
    by_cases hc : c = c₁
    · subst hc; simp [cntL']; linarith
    · simp [cntL', hc, hL c]
  have hR' : ∀ c, 0 ≤ cntR' c := fun c ↦ by
    have := hR c
    by_cases hc : c = c₂
    · subst hc; simp [cntR']; linarith
    · simp [cntR', hc, this]
  have hc₂ : 1 ≤ cntR' c₂ := by
    have := hR c₂
    simp [cntR']; linarith
  have hrev := caseB_mul_sub_lt_two cntR' cntL' hR' hL' c₂ c₁ hc₂
  have hswap1 : (fun c ↦ cntR' c - (if c = c₂ then 1 else 0)) = cntR := by
    ext c; simp [cntR']
  have hswap2 : (fun c ↦ cntL' c + (if c = c₁ then 1 else 0)) = cntL := by
    ext c; simp [cntL']
  have hsum_eq : ∑ c, cntR' c + ∑ c, cntL' c = nL + nR := by
    have hs1 : ∑ c, cntL' c = nL - 1 := by
      simp only [cntL', Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rfl
    have hs2 : ∑ c, cntR' c = nR + 1 := by
      simp only [cntR', Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rfl
    linarith
  rw [hswap1, hswap2, hsum_eq, countGiniGain_comm cntR cntL, countGiniGain_comm cntR' cntL'] at hrev
  rw [abs_lt]
  constructor <;> linarith

private lemma leftClassCount_update_of_true_false {n : ℕ} {X C : Type*} [DecidableEq C]
    (isLeft : X → Bool) (S : Fin n → X × C) (i : Fin n) (z' : X × C)
    (h1 : isLeft (S i).1 = true) (h2 : isLeft z'.1 = false) (c : C) :
    (leftClassCount isLeft (Function.update S i z') c : ℝ) =
      (leftClassCount isLeft S c : ℝ) - (if c = (S i).2 then 1 else 0) := by
  have hnat : leftClassCount isLeft (Function.update S i z') c =
      leftClassCount isLeft S c - (if (S i).2 = c then 1 else 0) := by
    rw [leftClassCount_def, leftClassCount_def,
      card_filter_update_pred S i z' (fun x ↦ isLeft x.1 = true ∧ x.2 = c)]
    simp [h1, h2]
  have hle : (if (S i).2 = c then 1 else 0) ≤ leftClassCount isLeft S c := by
    split_ifs with hc
    · subst hc; exact leftClassCount_pos_of_label h1
    · exact Nat.zero_le _
  rw [hnat, Nat.cast_sub hle]
  have heq : (if (S i).2 = c then (1 : ℕ) else 0) = if c = (S i).2 then 1 else 0 := by
    simp only [eq_comm]
  rw [heq]
  push_cast
  rfl

private lemma rightClassCount_update_of_true_false {n : ℕ} {X C : Type*} [DecidableEq C]
    (isLeft : X → Bool) (S : Fin n → X × C) (i : Fin n) (z' : X × C)
    (h1 : isLeft (S i).1 = true) (h2 : isLeft z'.1 = false) (c : C) :
    (rightClassCount isLeft (Function.update S i z') c : ℝ) =
      (rightClassCount isLeft S c : ℝ) + (if c = z'.2 then 1 else 0) := by
  have hnat : rightClassCount isLeft (Function.update S i z') c =
      rightClassCount isLeft S c + (if z'.2 = c then 1 else 0) := by
    rw [rightClassCount_def, rightClassCount_def,
      card_filter_update_pred S i z' (fun x ↦ isLeft x.1 = false ∧ x.2 = c)]
    simp [h1, h2]
  rw [hnat, Nat.cast_add]
  have heq : (if z'.2 = c then (1 : ℕ) else 0) = if c = z'.2 then 1 else 0 := by
    simp only [eq_comm]
  rw [heq]
  push_cast
  rfl

private lemma abs_giniSplitGain_sub_update_lt_of_true_false {n : ℕ} {X C : Type*}
    [Fintype C] [DecidableEq C] (isLeft : X → Bool) (S : Fin n → X × C) (i : Fin n)
    (z' : X × C) (h1 : isLeft (S i).1 = true) (h2 : isLeft z'.1 = false) :
    |giniSplitGain isLeft S - giniSplitGain isLeft (Function.update S i z')| < 2 / (n : ℝ) := by
  set S' := Function.update S i z'
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Fin.pos i)
  have hLsum : (∑ c : C, (leftClassCount isLeft S c : ℝ)) = leftTotal isLeft S := by
    exact_mod_cast sum_leftClassCount isLeft S
  have hRsum : (∑ c : C, (rightClassCount isLeft S c : ℝ)) = rightTotal isLeft S := by
    exact_mod_cast sum_rightClassCount isLeft S
  have htot : (leftTotal isLeft S : ℝ) + rightTotal isLeft S = n := by
    exact_mod_cast leftTotal_add_rightTotal isLeft S
  have hLfun : (fun c ↦ (leftClassCount isLeft S' c : ℝ)) =
      fun c ↦ (leftClassCount isLeft S c : ℝ) - (if c = (S i).2 then 1 else 0) := by
    ext c; exact leftClassCount_update_of_true_false isLeft S i z' h1 h2 c
  have hRfun : (fun c ↦ (rightClassCount isLeft S' c : ℝ)) =
      fun c ↦ (rightClassCount isLeft S c : ℝ) + (if c = z'.2 then 1 else 0) := by
    ext c; exact rightClassCount_update_of_true_false isLeft S i z' h1 h2 c
  have hc₁ : (1 : ℝ) ≤ (leftClassCount isLeft S (S i).2 : ℝ) := by
    exact_mod_cast leftClassCount_pos_of_label h1
  have hbound := caseB_abs_mul_sub_lt_two
    (fun c ↦ (leftClassCount isLeft S c : ℝ)) (fun c ↦ (rightClassCount isLeft S c : ℝ))
    (fun _ ↦ Nat.cast_nonneg _) (fun _ ↦ Nat.cast_nonneg _) (S i).2 z'.2 hc₁
  rw [hLsum, hRsum, htot, ← hLfun, ← hRfun] at hbound
  rw [abs_sub_comm, giniSplitGain_def, giniSplitGain_def, lt_div_iff₀ hn_pos]
  rwa [abs_mul, abs_of_pos hn_pos, mul_comm] at hbound

/-- Case B (cross-child rerouting): when `S i` and `z'` route to opposite children, replacing
`S i` by `z'` changes `giniSplitGain` by strictly less than `2 / n` (hence at most `4 / n`). -/
theorem abs_giniSplitGain_sub_update_le_of_cross {n : ℕ} {X C : Type*}
    [Fintype C] [DecidableEq C] (isLeft : X → Bool) (S : Fin n → X × C) (i : Fin n)
    (z' : X × C) (hcross : isLeft (S i).1 ≠ isLeft z'.1) :
    |giniSplitGain isLeft S - giniSplitGain isLeft (Function.update S i z')| < 2 / (n : ℝ) := by
  cases h1 : isLeft (S i).1 <;> cases h2 : isLeft z'.1
  · exact absurd (h1.trans h2.symm) hcross
  · set S' := Function.update S i z'
    have hinv : Function.update S' i (S i) = S := by
      funext j
      by_cases hj : j = i
      · subst hj; exact Function.update_self j (S j) S'
      · dsimp only [S']
        rw [Function.update_of_ne hj, Function.update_of_ne hj]
    rw [abs_sub_comm]
    conv_lhs => rw [← hinv]
    exact abs_giniSplitGain_sub_update_lt_of_true_false isLeft S' i (S i)
      (by simp [S', h2]) h1
  · exact abs_giniSplitGain_sub_update_lt_of_true_false isLeft S i z' h1 h2
  · exact absurd (h1.trans h2.symm) hcross

end CaseB

/-! ### Step 3: Tightness witness and main sensitivity theorem -/

section TightnessAndMain

/-- Binary tightness configuration of length `2 * k^2` with `k` left-child samples of class
`true` and `2 * k^2 - k` right-child samples of class `false`. -/
def giniTightnessWitness (k : ℕ) : Fin (2 * k ^ 2) → Bool × Bool :=
  fun i ↦ if (i : ℕ) < k then (true, true) else (false, false)

theorem giniTightnessWitness_def (k : ℕ) :
    giniTightnessWitness k =
      fun i : Fin (2 * k ^ 2) ↦ if (i : ℕ) < k then (true, true) else (false, false) := by
  rfl

@[simp]
theorem giniTightnessWitness_apply (k : ℕ) (i : Fin (2 * k ^ 2)) :
    giniTightnessWitness k i = if (i : ℕ) < k then (true, true) else (false, false) := by
  rfl

private lemma giniTightnessWitness_counts {k : ℕ} (hk : 1 ≤ k) :
    leftClassCount (fun b ↦ b) (giniTightnessWitness k) true = k ∧
      leftClassCount (fun b ↦ b) (giniTightnessWitness k) false = 0 ∧
      rightClassCount (fun b ↦ b) (giniTightnessWitness k) true = 0 ∧
      rightClassCount (fun b ↦ b) (giniTightnessWitness k) false = 2 * k ^ 2 - k ∧
      leftTotal (fun b ↦ b) (giniTightnessWitness k) = k ∧
      rightTotal (fun b ↦ b) (giniTightnessWitness k) = 2 * k ^ 2 - k := by
  have hk_le : k ≤ 2 * k ^ 2 := by nlinarith
  have hLt : leftClassCount (fun b ↦ b) (giniTightnessWitness k) true = k := by
    rw [leftClassCount_def]
    have hfilt : (Finset.univ.filter fun i : Fin (2 * k ^ 2) ↦
        (giniTightnessWitness k i).1 = true ∧ (giniTightnessWitness k i).2 = true) =
        Finset.univ.map (Fin.castLEEmb hk_le) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, giniTightnessWitness_apply,
        Finset.mem_map, Fin.castLEEmb_apply, Fin.ext_iff]
      constructor
      · intro h
        split_ifs at h with hi
        · exact ⟨⟨i, hi⟩, rfl⟩
        · simp at h
      · rintro ⟨j, hj⟩
        rw [← hj]
        simp [j.isLt]
    rw [hfilt, Finset.card_map, Finset.card_fin]
  have hLf : leftClassCount (fun b ↦ b) (giniTightnessWitness k) false = 0 := by
    rw [leftClassCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _ h
    rw [giniTightnessWitness_apply] at h
    split_ifs at h <;> simp at h
  have hRt : rightClassCount (fun b ↦ b) (giniTightnessWitness k) true = 0 := by
    rw [rightClassCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _ h
    rw [giniTightnessWitness_apply] at h
    split_ifs at h <;> simp at h
  have hLtot : leftTotal (fun b ↦ b) (giniTightnessWitness k) = k := by
    have h := sum_leftClassCount (fun b ↦ b) (giniTightnessWitness k)
    rw [Fintype.sum_bool, hLt, hLf, add_zero] at h
    exact h.symm
  have hRtot : rightTotal (fun b ↦ b) (giniTightnessWitness k) = 2 * k ^ 2 - k := by
    have h := leftTotal_add_rightTotal (fun b ↦ b) (giniTightnessWitness k)
    omega
  have hRf : rightClassCount (fun b ↦ b) (giniTightnessWitness k) false = 2 * k ^ 2 - k := by
    have h := sum_rightClassCount (fun b ↦ b) (giniTightnessWitness k)
    rw [Fintype.sum_bool, hRt, hRtot] at h
    omega
  exact ⟨hLt, hLf, hRt, hRf, hLtot, hRtot⟩

/-- Exact deviation on the tightness witness of size `n = 2 * k^2`: flipping index `0` from
`(true, true)` to `(true, false)` yields `H(k, n) / n = 2(n - k)(2k - 1) / (n^2 k)`. -/
theorem abs_giniSplitGain_giniTightnessWitness {k : ℕ} (hk : 1 ≤ k) :
    let n := 2 * k ^ 2
    let i₀ : Fin n := ⟨0, Nat.mul_pos (by decide) (pow_pos hk 2)⟩
    |giniSplitGain (fun b ↦ b) (giniTightnessWitness k) -
        giniSplitGain (fun b ↦ b)
          (Function.update (giniTightnessWitness k) i₀ (true, false))| =
      2 * ((n : ℝ) - k) * (2 * (k : ℝ) - 1) / ((n : ℝ) ^ 2 * k) := by
  dsimp only
  set n := 2 * k ^ 2
  have hn_pos : 0 < n := by dsimp [n]; nlinarith
  have hk_le : k ≤ n := by dsimp [n]; nlinarith
  set i₀ : Fin n := ⟨0, hn_pos⟩
  set S := giniTightnessWitness k
  set S' := Function.update S i₀ (true, false)
  have hc := giniTightnessWitness_counts hk
  change leftClassCount (fun b ↦ b) S true = k ∧
    leftClassCount (fun b ↦ b) S false = 0 ∧
    rightClassCount (fun b ↦ b) S true = 0 ∧
    rightClassCount (fun b ↦ b) S false = n - k ∧
    leftTotal (fun b ↦ b) S = k ∧
    rightTotal (fun b ↦ b) S = n - k at hc
  have hi₀ : S i₀ = (true, true) := by
    have hk0 : 0 < k := hk
    simp [S, i₀, hk0]
  have hLt' : leftClassCount (fun b ↦ b) S' true = k - 1 := by
    have h := hc.1
    rw [leftClassCount_def] at h ⊢
    rw [card_filter_update_pred S i₀ (true, false) (fun x ↦ x.1 = true ∧ x.2 = true)]
    change (Finset.univ.filter fun i ↦ (fun b : Bool ↦ b) (S i).1 = true ∧ (S i).2 = true).card +
        _ - _ = k - 1
    rw [h, hi₀]
    simp
  have hLf' : leftClassCount (fun b ↦ b) S' false = 1 := by
    have h := hc.2.1
    rw [leftClassCount_def] at h ⊢
    rw [card_filter_update_pred S i₀ (true, false) (fun x ↦ x.1 = true ∧ x.2 = false)]
    change (Finset.univ.filter fun i ↦ (fun b : Bool ↦ b) (S i).1 = true ∧ (S i).2 = false).card +
        _ - _ = 1
    rw [h, hi₀]
    simp
  have hRt' : rightClassCount (fun b ↦ b) S' true = 0 := by
    have h := hc.2.2.1
    rw [rightClassCount_def] at h ⊢
    rw [card_filter_update_pred S i₀ (true, false) (fun x ↦ x.1 = false ∧ x.2 = true)]
    change (Finset.univ.filter fun i ↦
        (fun b : Bool ↦ b) (S i).1 = false ∧ (S i).2 = true).card + _ - _ = 0
    rw [h, hi₀]
    simp
  have hRf' : rightClassCount (fun b ↦ b) S' false = n - k := by
    have h := hc.2.2.2.1
    rw [rightClassCount_def] at h ⊢
    rw [card_filter_update_pred S i₀ (true, false) (fun x ↦ x.1 = false ∧ x.2 = false)]
    change (Finset.univ.filter fun i ↦
        (fun b : Bool ↦ b) (S i).1 = false ∧ (S i).2 = false).card + _ - _ = n - k
    rw [h, hi₀]
    simp
  have hPt : classCount S true = k := by
    rw [← leftClassCount_add_rightClassCount (fun b ↦ b) S true, hc.1, hc.2.2.1, add_zero]
  have hPf : classCount S false = n - k := by
    rw [← leftClassCount_add_rightClassCount (fun b ↦ b) S false, hc.2.1, hc.2.2.2.1, zero_add]
  have hPt' : classCount S' true = k - 1 := by
    rw [← leftClassCount_add_rightClassCount (fun b ↦ b) S' true, hLt', hRt', add_zero]
  have hPf' : classCount S' false = n - k + 1 := by
    rw [← leftClassCount_add_rightClassCount (fun b ↦ b) S' false, hLf', hRf']
    omega
  have hk_real : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hn_real : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  have hsub : (n : ℝ) * (giniSplitGain (fun b ↦ b) S - giniSplitGain (fun b ↦ b) S') =
      2 * ((n : ℝ) - k) * (2 * (k : ℝ) - 1) / ((n : ℝ) * k) := by
    rw [mul_sub, nat_mul_giniSplitGain, nat_mul_giniSplitGain]
    have hsumL : (∑ c : Bool, (leftClassCount (fun b ↦ b) S c : ℝ)) = k := by
      rw [Fintype.sum_bool, hc.1, hc.2.1]; ring
    have hsumR : (∑ c : Bool, (rightClassCount (fun b ↦ b) S c : ℝ)) = (n : ℝ) - k := by
      rw [Fintype.sum_bool, hc.2.2.1, hc.2.2.2.1]; push_cast [hk_le]; ring
    have hsumP : (∑ c : Bool, (classCount S c : ℝ)) = n := by
      exact_mod_cast sum_classCount_eq S
    have hsumL' : (∑ c : Bool, (leftClassCount (fun b ↦ b) S' c : ℝ)) = k := by
      rw [Fintype.sum_bool, hLt', hLf']; push_cast [hk]; ring
    have hsumR' : (∑ c : Bool, (rightClassCount (fun b ↦ b) S' c : ℝ)) = (n : ℝ) - k := by
      rw [Fintype.sum_bool, hRt', hRf']; push_cast [hk_le]; ring
    have hsumP' : (∑ c : Bool, (classCount S' c : ℝ)) = n := by
      exact_mod_cast sum_classCount_eq S'
    have hnk_ne : (n : ℝ) - k ≠ 0 := by
      have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
      have hn_eq : (n : ℝ) = 2 * (k : ℝ) ^ 2 := by dsimp [n]; push_cast; ring
      nlinarith only [hk1, hn_eq]
    rw [purityTerm_of_sum_ne_zero (hsumL.symm ▸ hk_real.ne'),
      purityTerm_of_sum_ne_zero (hsumR.symm ▸ hnk_ne),
      purityTerm_of_sum_ne_zero (hsumP.symm ▸ hn_real.ne'),
      purityTerm_of_sum_ne_zero (hsumL'.symm ▸ hk_real.ne'),
      purityTerm_of_sum_ne_zero (hsumR'.symm ▸ hnk_ne),
      purityTerm_of_sum_ne_zero (hsumP'.symm ▸ hn_real.ne'),
      hsumL, hsumR, hsumP, hsumL', hsumR', hsumP']
    simp only [Fintype.sum_bool, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hPt, hPf,
      hLt', hLf', hRt', hRf', hPt', hPf']
    push_cast [hk, hk_le]
    field_simp [hk_real.ne', hn_real.ne', hnk_ne]
    ring
  have hval : giniSplitGain (fun b ↦ b) S - giniSplitGain (fun b ↦ b) S' =
      2 * ((n : ℝ) - k) * (2 * (k : ℝ) - 1) / ((n : ℝ) ^ 2 * k) := by
    rw [eq_div_iff (mul_ne_zero (pow_ne_zero 2 hn_real.ne') hk_real.ne')]
    have heq := congrArg (· * ((n : ℝ) * k)) hsub
    have hden1 : (n : ℝ) * k ≠ 0 := mul_ne_zero hn_real.ne' hk_real.ne'
    have hden2 : (n : ℝ) ^ 2 * k = n * ((n : ℝ) * k) := by ring
    rw [div_mul_cancel₀ _ hden1] at heq
    rw [hden2, ← mul_assoc]
    linarith only [heq]
  rw [hval, abs_of_nonneg]
  have h1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h2 : (k : ℝ) ≤ n := by exact_mod_cast hk_le
  exact div_nonneg (mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr h2))
    (by linarith)) (by positivity)

/-- Scaled tightness on the `n = 2 * k^2` witness: `(n : ℝ) * |F(S) - F(S^{(i)})| > 4 - γ`. -/
theorem abs_giniSplitGain_tightness_scaled {γ : ℝ} (hγ : 0 < γ) :
    ∃ (k : ℕ) (_ : 1 ≤ k),
      let n := 2 * k ^ 2
      ∃ (S : Fin n → Bool × Bool) (i : Fin n) (z' : Bool × Bool),
        (n : ℝ) * |giniSplitGain (fun b ↦ b) S - giniSplitGain (fun b ↦ b)
          (Function.update S i z')| > 4 - γ := by
  obtain ⟨m, hm⟩ := exists_nat_gt (4 / γ)
  let k := max 1 m
  have hk1 : 1 ≤ k := le_max_left 1 m
  have hn_pos : 0 < 2 * k ^ 2 := by nlinarith
  have hk_real : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
  have hk_gt : 4 / γ < k := lt_of_lt_of_le hm (by exact_mod_cast le_max_right 1 m)
  have h4k : 4 / (k : ℝ) < γ := by
    rw [div_lt_iff₀ hk_real, mul_comm, ← div_lt_iff₀ hγ]
    exact hk_gt
  refine ⟨k, hk1, giniTightnessWitness k, ⟨0, hn_pos⟩, (true, false), ?_⟩
  rw [abs_giniSplitGain_giniTightnessWitness hk1]
  have hn_cast : ((2 * k ^ 2 : ℕ) : ℝ) = 2 * (k : ℝ) ^ 2 := by push_cast; ring
  have heq : ((2 * k ^ 2 : ℕ) : ℝ) *
      (2 * (((2 * k ^ 2 : ℕ) : ℝ) - k) * (2 * (k : ℝ) - 1) /
        (((2 * k ^ 2 : ℕ) : ℝ) ^ 2 * k)) =
      4 - 4 / (k : ℝ) + 1 / (k : ℝ) ^ 2 := by
    rw [hn_cast]
    field_simp [hk_real.ne']
    ring
  have hsq : 0 < 1 / (k : ℝ) ^ 2 := by positivity
  linarith

/-- Unscaled tightness on the `n = 2 * k^2` witness: `|F(S) - F(S^{(i)})| > 4 / n - γ`. -/
theorem abs_giniSplitGain_tightness {γ : ℝ} (hγ : 0 < γ) :
    ∃ (k : ℕ) (_ : 1 ≤ k),
      let n := 2 * k ^ 2
      ∃ (S : Fin n → Bool × Bool) (i : Fin n) (z' : Bool × Bool),
        |giniSplitGain (fun b ↦ b) S - giniSplitGain (fun b ↦ b)
          (Function.update S i z')| > 4 / (n : ℝ) - γ := by
  obtain ⟨k, hk1, S, i, z', hscaled⟩ := abs_giniSplitGain_tightness_scaled hγ
  have hn2 : 2 ≤ 2 * k ^ 2 := by nlinarith
  have hn_pos : (0 : ℝ) < (2 * k ^ 2 : ℕ) := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_two hn2
  have hn1 : (1 : ℝ) ≤ (2 * k ^ 2 : ℕ) := by
    exact_mod_cast le_trans (by decide : 1 ≤ 2) hn2
  refine ⟨k, hk1, S, i, z', ?_⟩
  have h1 : (4 - γ) / ((2 * k ^ 2 : ℕ) : ℝ) <
      |giniSplitGain (fun b ↦ b) S - giniSplitGain (fun b ↦ b) (Function.update S i z')| := by
    rw [div_lt_iff₀ hn_pos]
    linarith [mul_comm ((2 * k ^ 2 : ℕ) : ℝ)
      |giniSplitGain (fun b ↦ b) S - giniSplitGain (fun b ↦ b) (Function.update S i z')|]
  have h2 : γ / ((2 * k ^ 2 : ℕ) : ℝ) ≤ γ := div_le_self hγ.le hn1
  have h3 : (4 - γ) / ((2 * k ^ 2 : ℕ) : ℝ) =
      4 / ((2 * k ^ 2 : ℕ) : ℝ) - γ / ((2 * k ^ 2 : ℕ) : ℝ) := by ring
  linarith

/-- Bounded-difference sensitivity `4 / n` for empirical Gini split gain under any single-sample
replacement (combining Case A and Case B). -/
theorem abs_giniSplitGain_sub_update_le {n : ℕ} {X C : Type*} [Fintype C] [DecidableEq C]
    (isLeft : X → Bool) (S : Fin n → X × C) (i : Fin n) (z' : X × C) :
    |giniSplitGain isLeft S - giniSplitGain isLeft (Function.update S i z')| ≤ 4 / (n : ℝ) := by
  by_cases hsame : isLeft (S i).1 = isLeft z'.1
  · cases h1 : isLeft (S i).1
    · exact abs_giniSplitGain_sub_update_le_of_same_right isLeft S i z' h1 (hsame.symm.trans h1)
    · exact abs_giniSplitGain_sub_update_le_of_same_left isLeft S i z' h1 (hsame.symm.trans h1)
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Fin.pos i)
    have hlt := abs_giniSplitGain_sub_update_le_of_cross isLeft S i z' hsame
    have hle : 2 / (n : ℝ) ≤ 4 / (n : ℝ) :=
      div_le_div_of_nonneg_right (by norm_num) hn_pos.le
    exact hlt.le.trans hle

/-- Scaled tightness of Gini split gain sensitivity: for any `γ > 0`, there exist `n ≥ 2`, a
binary sequence `S`, and a replacement such that `n * |F(S) - F(S')| > 4 - γ`. -/
theorem thm_tight_scaled {γ : ℝ} (hγ : 0 < γ) :
    ∃ (n : ℕ) (_ : 2 ≤ n) (S : Fin n → Bool × Bool) (i : Fin n) (z' : Bool × Bool),
      (n : ℝ) * |giniSplitGain (fun b ↦ b) S - giniSplitGain (fun b ↦ b)
        (Function.update S i z')| > 4 - γ := by
  obtain ⟨k, hk1, S, i, z', hscaled⟩ := abs_giniSplitGain_tightness_scaled hγ
  exact ⟨2 * k ^ 2, by nlinarith, S, i, z', hscaled⟩

/-- Tightness of the Gini sensitivity: for all `n ≥ 2` and arbitrary finite class sets,
single-sample replacement changes `giniSplitGain` by at most `4 / n`, and for any `γ > 0` there
exist `n ≥ 2`, a configuration `S`, and a replacement achieving `|F(S) - F(S')| > 4 / n - γ`. -/
theorem thm_tight :
    (∀ {n : ℕ} (_ : 2 ≤ n) {X C : Type*} [Fintype C] [DecidableEq C]
      (isLeft : X → Bool) (S : Fin n → X × C) (i : Fin n) (z' : X × C),
      |giniSplitGain isLeft S - giniSplitGain isLeft (Function.update S i z')| ≤ 4 / (n : ℝ)) ∧
    (∀ {γ : ℝ}, 0 < γ → ∃ (n : ℕ) (_ : 2 ≤ n) (S : Fin n → Bool × Bool) (i : Fin n)
      (z' : Bool × Bool), |giniSplitGain (fun b ↦ b) S - giniSplitGain (fun b ↦ b)
        (Function.update S i z')| > 4 / (n : ℝ) - γ) := by
  refine ⟨fun {n} _ {X C} _ _ isLeft S i z' ↦ abs_giniSplitGain_sub_update_le isLeft S i z', ?_⟩
  intro γ hγ
  obtain ⟨k, hk1, S, i, z', hlt⟩ := abs_giniSplitGain_tightness hγ
  exact ⟨2 * k ^ 2, by nlinarith, S, i, z', hlt⟩

private lemma sum_eq_pair_of_zero {C : Type*} [Fintype C]
    {c₀ c₁ : C} (hne : c₀ ≠ c₁) (φ : C → ℝ)
    (hzero : ∀ c, c ≠ c₀ → c ≠ c₁ → φ c = 0) :
    ∑ c : C, φ c = φ c₀ + φ c₁ := by
  classical
  rw [← Finset.add_sum_erase Finset.univ φ (Finset.mem_univ c₀)]
  have hc₁ : c₁ ∈ Finset.univ.erase c₀ := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ c₁⟩
  rw [← Finset.add_sum_erase (Finset.univ.erase c₀) φ hc₁]
  have hrest : ∑ c ∈ (Finset.univ.erase c₀).erase c₁, φ c = 0 := by
    refine Finset.sum_eq_zero fun c hc ↦ ?_
    exact hzero c (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1 (Finset.mem_erase.mp hc).1
  rw [hrest, add_zero]

private lemma purityTerm_comp_of_injective_bool {C : Type*} [Fintype C]
    {e : Bool → C} (he : Function.Injective e) (f : Bool → ℝ) (g : C → ℝ)
    (hmap : ∀ b, g (e b) = f b) (hzero : ∀ c, c ≠ e false → c ≠ e true → g c = 0) :
    purityTerm g = purityTerm f := by
  have hne : e false ≠ e true := fun h ↦ Bool.false_ne_true (he h)
  have hsum : ∑ c : C, g c = ∑ b : Bool, f b := by
    rw [sum_eq_pair_of_zero hne g hzero, hmap false, hmap true, Fintype.sum_bool, add_comm]
  have hsum_sq : ∑ c : C, g c ^ 2 = ∑ b : Bool, f b ^ 2 := by
    have hzero_sq : ∀ c, c ≠ e false → c ≠ e true → g c ^ 2 = 0 := fun c h0 h1 ↦ by
      rw [hzero c h0 h1, zero_pow two_ne_zero]
    rw [sum_eq_pair_of_zero hne (fun c ↦ g c ^ 2) hzero_sq, hmap false, hmap true,
      Fintype.sum_bool, add_comm]
  simp only [purityTerm_def, hsum, hsum_sq]

private lemma giniSplitGain_map_snd {n : ℕ} (hn : 0 < n) {X C : Type*} [Fintype C]
    [DecidableEq C] (isLeft : X → Bool) (e : Bool → C) (he : Function.Injective e)
    (S : Fin n → X × Bool) :
    giniSplitGain isLeft (fun j ↦ ((S j).1, e (S j).2)) = giniSplitGain isLeft S := by
  set S' : Fin n → X × C := fun j ↦ ((S j).1, e (S j).2)
  have hL : purityTerm (fun c ↦ (leftClassCount isLeft S' c : ℝ)) =
      purityTerm (fun b ↦ (leftClassCount isLeft S b : ℝ)) := by
    refine purityTerm_comp_of_injective_bool he _ _ (fun b ↦ ?_) (fun c h0 h1 ↦ ?_)
    · rw [Nat.cast_inj, leftClassCount_def, leftClassCount_def]
      congr 1; ext j; simp [S', he.eq_iff]
    · rw [Nat.cast_eq_zero, leftClassCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro j _ hj
      have h2 : e (S j).2 = c := hj.2
      cases hjb : (S j).2
      · rw [hjb] at h2; exact h0 h2.symm
      · rw [hjb] at h2; exact h1 h2.symm
  have hR : purityTerm (fun c ↦ (rightClassCount isLeft S' c : ℝ)) =
      purityTerm (fun b ↦ (rightClassCount isLeft S b : ℝ)) := by
    refine purityTerm_comp_of_injective_bool he _ _ (fun b ↦ ?_) (fun c h0 h1 ↦ ?_)
    · rw [Nat.cast_inj, rightClassCount_def, rightClassCount_def]
      congr 1; ext j; simp [S', he.eq_iff]
    · rw [Nat.cast_eq_zero, rightClassCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro j _ hj
      have h2 : e (S j).2 = c := hj.2
      cases hjb : (S j).2
      · rw [hjb] at h2; exact h0 h2.symm
      · rw [hjb] at h2; exact h1 h2.symm
  have hP : purityTerm (fun c ↦ (classCount S' c : ℝ)) =
      purityTerm (fun b ↦ (classCount S b : ℝ)) := by
    refine purityTerm_comp_of_injective_bool he _ _ (fun b ↦ ?_) (fun c h0 h1 ↦ ?_)
    · rw [Nat.cast_inj, classCount_def, classCount_def]
      congr 1; ext j; simp [S', he.eq_iff]
    · rw [Nat.cast_eq_zero, classCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro j _ hj
      have h2 : e (S j).2 = c := hj
      cases hjb : (S j).2
      · rw [hjb] at h2; exact h0 h2.symm
      · rw [hjb] at h2; exact h1 h2.symm
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  apply mul_left_cancel₀ hn_ne
  rw [nat_mul_giniSplitGain, nat_mul_giniSplitGain]
  change purityTerm (fun c ↦ (leftClassCount isLeft S' c : ℝ)) +
      purityTerm (fun c ↦ (rightClassCount isLeft S' c : ℝ)) -
      purityTerm (fun c ↦ (classCount S' c : ℝ)) =
    purityTerm (fun b ↦ (leftClassCount isLeft S b : ℝ)) +
      purityTerm (fun b ↦ (rightClassCount isLeft S b : ℝ)) -
      purityTerm (fun b ↦ (classCount S b : ℝ))
  rw [hL, hR, hP]

/-- `K`-independence of the `4 / n` tightness rate: for every finite label type `C` with
`2 ≤ Fintype.card C` and every `γ > 0`, there exist `n ≥ 2`, a sample configuration `S`, and a
single-sample replacement achieving `|F(S) - F(S')| > 4 / n - γ`. -/
theorem thm_tight_of_card_ge_two {C : Type*} [Fintype C] [DecidableEq C]
    (hC : 2 ≤ Fintype.card C) {γ : ℝ} (hγ : 0 < γ) :
    ∃ (n : ℕ) (_ : 2 ≤ n) (S : Fin n → Bool × C) (i : Fin n) (z' : Bool × C),
      |giniSplitGain (fun b ↦ b) S - giniSplitGain (fun b ↦ b) (Function.update S i z')| >
        4 / (n : ℝ) - γ := by
  have h1C : 1 < Fintype.card C := by omega
  obtain ⟨c₀, c₁, hne⟩ := Fintype.one_lt_card_iff.mp h1C
  let e : Bool → C := fun b ↦ if b then c₁ else c₀
  have he : Function.Injective e := by
    intro a b hab
    cases a <;> cases b
    · rfl
    · exact absurd (by simpa [e] using hab) hne
    · exact absurd (by simpa [e] using hab.symm) hne
    · rfl
  obtain ⟨k, hk1, S₀, i, z₀', hlt⟩ := abs_giniSplitGain_tightness hγ
  have hn2 : 2 ≤ 2 * k ^ 2 := by nlinarith
  have hn_pos : 0 < 2 * k ^ 2 := by omega
  let S : Fin (2 * k ^ 2) → Bool × C := fun j ↦ ((S₀ j).1, e (S₀ j).2)
  let z' : Bool × C := (z₀'.1, e z₀'.2)
  have hS : giniSplitGain (fun b ↦ b) S = giniSplitGain (fun b ↦ b) S₀ :=
    giniSplitGain_map_snd hn_pos (fun b ↦ b) e he S₀
  have hupd_eq : Function.update S i z' =
      fun j ↦ ((Function.update S₀ i z₀' j).1, e (Function.update S₀ i z₀' j).2) := by
    funext j
    by_cases hj : j = i <;> simp [S, z', hj]
  have hS' : giniSplitGain (fun b ↦ b) (Function.update S i z') =
      giniSplitGain (fun b ↦ b) (Function.update S₀ i z₀') := by
    rw [hupd_eq]
    exact giniSplitGain_map_snd hn_pos (fun b ↦ b) e he (Function.update S₀ i z₀')
  refine ⟨2 * k ^ 2, hn2, S, i, z', ?_⟩
  rw [hS, hS']
  exact hlt

end TightnessAndMain

end Papers.arxiv_2605_11617
