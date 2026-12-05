module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Min Tang and Wenjing He,
   "On a problem of minimal additive complements for not eventually periodic S-difference sets",
   arXiv:2607.27059 (v1), https://arxiv.org/abs/2607.27059v1. Original paper copyright (c) 2026
   Min Tang and Wenjing He, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Data.Int.Interval
public import Papers.arxiv_2607_27059.ChainBlocks

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 3.2 Parameters, Inductive Stage Construction, and Sequence Bounds (`s₁ ≥ 2`)

This module defines the arithmetic parameters, inductive stage state (`dᵢ`, `cᵢ^{(1)}`, `Wᵢ`,
`Cᵢ`), and step blocks (`Vᵢ^{(1)}`, `Vᵢ^{(2)}`, `Vᵢ^{(3)}`) used in Section 3.2 (Case 2: `s₁ ≥ 2`)
of `arXiv:2607.27059v1`, together with their definitional API lemmas and sequence bounds.

## Main declarations

- `Papers.arxiv_2607_27059.CaseTwo.IsCaseTwo`, `Papers.arxiv_2607_27059.CaseTwo.sMin`,
  `Papers.arxiv_2607_27059.CaseTwo.sPick`, `Papers.arxiv_2607_27059.CaseTwo.kParam`,
  `Papers.arxiv_2607_27059.CaseTwo.rParam`, `Papers.arxiv_2607_27059.CaseTwo.hParam`:
  canonical parameters extracted from a coprime set `S : Finset ℕ` with `∀ s ∈ S, 2 ≤ s`.
- `Papers.arxiv_2607_27059.CaseTwo.hVal`, `Papers.arxiv_2607_27059.CaseTwo.deltaR`,
  `Papers.arxiv_2607_27059.CaseTwo.lamVal`, `Papers.arxiv_2607_27059.CaseTwo.remShift`:
  residue-reduction parameters governing Step 2 blocks and minimal-complement witness targets.
- `Papers.arxiv_2607_27059.CaseTwo.maxNegNotMem`,
  `Papers.arxiv_2607_27059.CaseTwo.brauerPick`, `Papers.arxiv_2607_27059.CaseTwo.cBlock`,
  `Papers.arxiv_2607_27059.CaseTwo.sOrder`:
  largest negative uncovered integer, Brauer linear-combination selector, complement block, and
  ordered step list.
- `Papers.arxiv_2607_27059.CaseTwo.StageState`, `Papers.arxiv_2607_27059.CaseTwo.stage`,
  `Papers.arxiv_2607_27059.CaseTwo.dSeq`, `Papers.arxiv_2607_27059.CaseTwo.c1Seq`,
  `Papers.arxiv_2607_27059.CaseTwo.cVal`, `Papers.arxiv_2607_27059.CaseTwo.WSeq`,
  `Papers.arxiv_2607_27059.CaseTwo.CSeq`, `Papers.arxiv_2607_27059.CaseTwo.V1`,
  `Papers.arxiv_2607_27059.CaseTwo.V2`, `Papers.arxiv_2607_27059.CaseTwo.V3`,
  `Papers.arxiv_2607_27059.CaseTwo.wBase`, `Papers.arxiv_2607_27059.CaseTwo.xLenSeq`:
  inductive stage construction and Step 1 / Step 2 / Step 3 finite subsets.

## Source correspondence

Corresponds to the parameter definitions and inductive construction in Section 3.2 (Case 2:
`s₁ ≥ 2` of `\label{thm1}`, Equations `\label{eq4.3}`–`\label{eq4.5}`, and
`\label{eeq2.4}`–`\label{eeq2.6}`) of `arXiv:2607.27059v1`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Pointwise

namespace Papers.arxiv_2607_27059.CaseTwo

/-! ### 1. Arithmetic and combinatorial helpers -/

/-- Step-2 multiplicity parameter `h` determined by `s₁` and `r = sⱼ mod s₁`. -/
def hVal (s₁ r : ℕ) : ℕ :=
  if r = 1 then s₁ - 1 else if s₁ % r = 1 then s₁ / r else (s₁ + r - 1) / r

/-- Definitional unfolding of `hVal`. -/
theorem hVal_def (s₁ r : ℕ) :
    hVal s₁ r =
      if r = 1 then s₁ - 1 else if s₁ % r = 1 then s₁ / r else (s₁ + r - 1) / r := rfl

/-- Upper bound `hVal s₁ r ≤ s₁ - 1` whenever `2 ≤ s₁` and `1 ≤ r < s₁`. -/
theorem hVal_le {s₁ r : ℕ} (hs₁ : 2 ≤ s₁) (hr₁ : 1 ≤ r) (hr₂ : r < s₁) :
    hVal s₁ r ≤ s₁ - 1 := by
  rw [hVal_def]
  split_ifs with h1 h2
  · omega
  · by_contra! hgt
    have hs_le : s₁ ≤ s₁ / r := by omega
    have hmul : r * (s₁ / r) ≤ s₁ := Nat.mul_div_le s₁ r
    have hr2 : 2 ≤ r := by omega
    nlinarith
  · by_contra! hgt
    have hs_le : s₁ ≤ (s₁ + r - 1) / r := by omega
    have hmul : r * ((s₁ + r - 1) / r) ≤ s₁ + r - 1 := Nat.mul_div_le (s₁ + r - 1) r
    have hr2 : 2 ≤ r := by omega
    have hsum_lt : s₁ + r - 1 < 2 * s₁ := by omega
    nlinarith

/-- Auxiliary remainder parameter `δ'` equal to `1` if `r = 1` and `δ % r` otherwise. -/
def deltaR (r δ : ℕ) : ℕ := if r = 1 then 1 else δ % r

/-- Definitional unfolding of `deltaR`. -/
theorem deltaR_def (r δ : ℕ) : deltaR r δ = if r = 1 then 1 else δ % r := rfl

/-- Quotient multiplicity `λ` in the witness target `gᵢ^{(δ)} = dᵢ - λ sⱼ + r'`. -/
def lamVal (r δ : ℕ) : ℕ :=
  if deltaR r δ ≤ 1 then (δ - deltaR r δ) / r else (δ + r - deltaR r δ) / r

/-- Definitional unfolding of `lamVal`. -/
theorem lamVal_def (r δ : ℕ) :
    lamVal r δ =
      if deltaR r δ ≤ 1 then (δ - deltaR r δ) / r else (δ + r - deltaR r δ) / r := rfl

/-- Signed residue shift `r'` in the witness target `gᵢ^{(δ)} = dᵢ - λ sⱼ + r'`. -/
def remShift (r δ : ℕ) : ℤ :=
  if deltaR r δ ≤ 1 then 1 - (deltaR r δ : ℤ) else (r : ℤ) + 1 - (deltaR r δ : ℤ)

/-- Definitional unfolding of `remShift`. -/
theorem remShift_def (r δ : ℕ) :
    remShift r δ =
      if deltaR r δ ≤ 1 then 1 - (deltaR r δ : ℤ) else (r : ℤ) + 1 - (deltaR r δ : ℤ) := rfl

/-- Upper bound `lamVal r δ ≤ hVal s₁ r` for `1 ≤ r` and `1 ≤ δ ≤ s₁`. -/
theorem lamVal_le_hVal {s₁ r δ : ℕ} (hr₁ : 1 ≤ r) (hδ₁ : 1 ≤ δ) (hδ₂ : δ ≤ s₁) :
    lamVal r δ ≤ hVal s₁ r := by
  rw [lamVal_def, hVal_def, deltaR_def]
  by_cases hr_eq : r = 1
  · subst hr_eq; simp only [↓reduceIte, le_refl]; omega
  · simp only [hr_eq, ↓reduceIte]
    by_cases hd : δ % r ≤ 1
    · simp only [hd, ↓reduceIte]
      have h1 : r * (δ / r) + δ % r = δ := Nat.div_add_mod δ r
      have h2 : δ - δ % r = (δ / r) * r := by rw [Nat.mul_comm]; omega
      rw [h2, Nat.mul_div_cancel _ (by omega)]
      split_ifs
      · exact Nat.div_le_div_right hδ₂
      · exact Nat.div_le_div_right (by omega)
    · simp only [hd, ↓reduceIte]
      have hmod_lt : δ % r < r := Nat.mod_lt δ (by omega)
      have h1 : r * (δ / r) + δ % r = δ := Nat.div_add_mod δ r
      have h2 : δ + r - δ % r = (δ / r + 1) * r := by
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (δ / r) r]; omega
      have hmul_lam : r * ((δ + r - δ % r) / r) = δ + r - δ % r := by
        rw [h2, Nat.mul_div_cancel _ (by omega), Nat.mul_comm]
      split_ifs with hs₁_mod
      · have hs₁_div : r * (s₁ / r) + 1 = s₁ := by have := Nat.div_add_mod s₁ r; omega
        by_contra! hgt
        have hle_mul := Nat.mul_le_mul_left r (show s₁ / r + 1 ≤ (δ + r - δ % r) / r by omega)
        rw [hmul_lam, Nat.mul_add, Nat.mul_one] at hle_mul; omega
      · have hdiv := Nat.div_le_div_right (c := r) (show δ + r - δ % r ≤ s₁ + r - 1 by omega)
        have hdiv_lhs : (r * ((δ + r - δ % r) / r)) / r = (δ + r - δ % r) / r := by
          rw [Nat.mul_comm]; exact Nat.mul_div_cancel _ (by omega)
        rwa [← hmul_lam, hdiv_lhs] at hdiv

/-- Identity `sⱼ * lamVal r δ - remShift r δ = k * s₁ * lamVal r δ + (δ - 1)`. -/
theorem sj_mul_lamVal_sub_remShift {s₁ sⱼ k r δ : ℕ} (hr₁ : 1 ≤ r)
    (hsj : sⱼ = k * s₁ + r) (hδ₁ : 1 ≤ δ) :
    (sⱼ : ℤ) * (lamVal r δ : ℤ) - remShift r δ =
      (k : ℤ) * (s₁ : ℤ) * (lamVal r δ : ℤ) + ((δ : ℤ) - 1) := by
  rw [lamVal_def, remShift_def, deltaR_def]
  by_cases hr_eq : r = 1
  · subst hr_eq; simp only [↓reduceIte, le_refl, Nat.div_one, Nat.cast_one, sub_self]
    rw [hsj, Nat.cast_sub hδ₁]; push_cast; ring
  · simp only [hr_eq, ↓reduceIte]
    have hdiv_mod : r * (δ / r) + δ % r = δ := Nat.div_add_mod δ r
    by_cases hd : δ % r ≤ 1
    · simp only [hd, ↓reduceIte]
      have hrlam : r * ((δ - δ % r) / r) + δ % r = δ := by
        have hsub : δ - δ % r = (δ / r) * r := by rw [Nat.mul_comm]; omega
        rw [hsub, Nat.mul_div_cancel _ (by omega)]; exact hdiv_mod
      have hz : (r : ℤ) * (((δ - δ % r) / r : ℕ) : ℤ) + ((δ % r : ℕ) : ℤ) = (δ : ℤ) := by
        exact_mod_cast hrlam
      rw [hsj, Nat.cast_add, Nat.cast_mul, add_mul]; linarith [hz]
    · simp only [hd, ↓reduceIte]
      have hrlam : r * ((δ + r - δ % r) / r) + δ % r = δ + r := by
        have hsub : δ + r - δ % r = (δ / r + 1) * r := by
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (δ / r) r]; omega
        rw [hsub, Nat.mul_div_cancel _ (by omega), Nat.mul_add, Nat.mul_one]; omega
      have hz : (r : ℤ) * (((δ + r - δ % r) / r : ℕ) : ℤ) + ((δ % r : ℕ) : ℤ) =
          (δ : ℤ) + (r : ℤ) := by exact_mod_cast hrlam
      rw [hsj, Nat.cast_add, Nat.cast_mul, add_mul]; linarith [hz]

/-- Bounds `1 ≤ ν + remShift r δ < sⱼ` for `1 ≤ ν ≤ s₁` and `sⱼ = k * s₁ + r`. -/
theorem add_remShift_bounds {s₁ sⱼ k r δ ν : ℕ} (hr₁ : 1 ≤ r) (hk : 1 ≤ k)
    (hsj : sⱼ = k * s₁ + r) (hν₁ : 1 ≤ ν) (hν₂ : ν ≤ s₁) :
    1 ≤ (ν : ℤ) + remShift r δ ∧ (ν : ℤ) + remShift r δ < (sⱼ : ℤ) := by
  rw [remShift_def, deltaR_def]
  have := Nat.le_mul_of_pos_left s₁ hk
  by_cases hr_eq : r = 1
  · subst hr_eq; simp only [↓reduceIte, le_refl, Nat.cast_one, sub_self, add_zero]; omega
  · simp only [hr_eq, ↓reduceIte]; have := Nat.mod_lt δ (by omega : 0 < r); split_ifs <;> omega

/-- Bounds `1 ≤ r - remShift r δ ≤ r` for `1 ≤ r`. -/
theorem sub_remShift_bounds {r δ : ℕ} (hr₁ : 1 ≤ r) :
    1 ≤ (r : ℤ) - remShift r δ ∧ (r : ℤ) - remShift r δ ≤ (r : ℤ) := by
  rw [remShift_def, deltaR_def]
  by_cases hr_eq : r = 1
  · subst hr_eq; simp
  · simp only [hr_eq, ↓reduceIte]; have := Nat.mod_lt δ (by omega : 0 < r); split_ifs <;> omega

/-- Strict negative lower bound strictly below `-1` and all elements of `SC : Finset ℤ`. -/
def lowNeg (SC : Finset ℤ) : ℤ :=
  if h : SC.Nonempty then min (-1) (SC.min' h - 1) else -1

/-- Definitional unfolding of `lowNeg`. -/
theorem lowNeg_def (SC : Finset ℤ) :
    lowNeg SC = if h : SC.Nonempty then min (-1) (SC.min' h - 1) else -1 := rfl

/-- Specification of `lowNeg SC`: `lowNeg SC < 0` and `lowNeg SC ∉ SC`. -/
theorem lowNeg_spec (SC : Finset ℤ) : lowNeg SC < 0 ∧ lowNeg SC ∉ SC := by
  rw [lowNeg_def]; split_ifs with h
  · exact ⟨by omega, fun hm ↦ by have := SC.min'_le _ hm; omega⟩
  · exact ⟨by omega, by simp [Finset.not_nonempty_iff_eq_empty.mp h]⟩

/-- Nonemptiness of negative integers in `[lowNeg SC, 0)` outside `SC`. -/
theorem filter_neg_notMem_nonempty (SC : Finset ℤ) :
    ((Finset.Ico (lowNeg SC) (0 : ℤ)).filter (fun x : ℤ ↦ x ∉ SC)).Nonempty :=
  ⟨lowNeg SC, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨le_rfl, (lowNeg_spec SC).1⟩,
    (lowNeg_spec SC).2⟩⟩

/-- Largest negative integer not belonging to `SC : Finset ℤ`. -/
def maxNegNotMem (SC : Finset ℤ) : ℤ :=
  ((Finset.Ico (lowNeg SC) (0 : ℤ)).filter (fun x : ℤ ↦ x ∉ SC)).max'
    (filter_neg_notMem_nonempty SC)

/-- Definitional unfolding of `maxNegNotMem`. -/
theorem maxNegNotMem_def (SC : Finset ℤ) :
    maxNegNotMem SC =
      ((Finset.Ico (lowNeg SC) (0 : ℤ)).filter (fun x : ℤ ↦ x ∉ SC)).max'
        (filter_neg_notMem_nonempty SC) := rfl

/-- `maxNegNotMem SC` is strictly negative. -/
theorem maxNegNotMem_lt_zero (SC : Finset ℤ) : maxNegNotMem SC < 0 :=
  (Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.max'_mem _
    (filter_neg_notMem_nonempty SC))).1).2

/-- `maxNegNotMem SC` does not belong to `SC`. -/
theorem maxNegNotMem_notMem (SC : Finset ℤ) : maxNegNotMem SC ∉ SC :=
  (Finset.mem_filter.mp (Finset.max'_mem _ (filter_neg_notMem_nonempty SC))).2

private lemma lowNeg_le_maxNegNotMem (SC : Finset ℤ) : lowNeg SC ≤ maxNegNotMem SC :=
  Finset.le_max' ((Finset.Ico (lowNeg SC) (0 : ℤ)).filter (fun x : ℤ ↦ x ∉ SC)) (lowNeg SC)
    (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨le_rfl, (lowNeg_spec SC).1⟩, (lowNeg_spec SC).2⟩)

/-- Every negative integer strictly larger than `maxNegNotMem SC` belongs to `SC`. -/
theorem mem_of_maxNegNotMem_lt {SC : Finset ℤ} {z : ℤ}
    (hgt : maxNegNotMem SC < z) (hz : z < 0) : z ∈ SC := by
  by_contra hnot; have hlow := lowNeg_le_maxNegNotMem SC
  have hle := Finset.le_max' ((Finset.Ico (lowNeg SC) (0 : ℤ)).filter (fun x : ℤ ↦ x ∉ SC)) z
    (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, hz⟩, hnot⟩)
  change z ≤ maxNegNotMem SC at hle; omega

/-- Every negative integer outside `SC` is at most `maxNegNotMem SC`. -/
theorem le_maxNegNotMem_of_notMem {SC : Finset ℤ} {z : ℤ}
    (hz : z < 0) (hnot : z ∉ SC) : z ≤ maxNegNotMem SC := by
  have hlow := lowNeg_le_maxNegNotMem SC
  by_cases hge : lowNeg SC ≤ z
  · exact Finset.le_max' _ z (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hge, hz⟩, hnot⟩)
  · omega

/-- Choice of positive natural coefficients solving `∑ s ∈ S, s * x s = m` when available. -/
noncomputable def brauerPick (S : Finset ℕ) (m : ℤ) : ℕ → ℕ := by
  classical
  exact if h : ∃ x : ℕ → ℕ, (∀ s ∈ S, 1 ≤ x s) ∧ ∑ s ∈ S, (s : ℤ) * (x s : ℤ) = m then
    h.choose else fun _ ↦ 1

/-- Definitional unfolding of `brauerPick`. -/
theorem brauerPick_def (S : Finset ℕ) (m : ℤ) :
    brauerPick S m =
      @dite _ (∃ x : ℕ → ℕ, (∀ s ∈ S, 1 ≤ x s) ∧ ∑ s ∈ S, (s : ℤ) * (x s : ℤ) = m)
        (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ fun _ ↦ 1) := rfl

/-- Specification of `brauerPick S m` whenever `m > S.brauerPosBound` and `S` is coprime. -/
theorem brauerPick_spec {S : Finset ℕ} (hcard : 2 ≤ S.card)
    (hpos : ∀ s ∈ S, 0 < s) (hgcd : S.gcd id = 1) {m : ℤ} (hm : (S.brauerPosBound : ℤ) < m) :
    (∀ s ∈ S, 1 ≤ brauerPick S m s) ∧ ∑ s ∈ S, (s : ℤ) * (brauerPick S m s : ℤ) = m := by
  classical
  have hex := exists_pos_linear_combination_int_of_gt_brauerPosBound hcard hpos hgcd hm
  rw [brauerPick_def]; simp only [hex, ↓reduceDIte]; exact hex.choose_spec

/-- Complement block `{c1 - s₁ + 1, …, c1}` of length `s₁` ending at `c1`. -/
def cBlock (s₁ : ℕ) (c1 : ℤ) : Finset ℤ := Finset.Icc (c1 - (s₁ : ℤ) + 1) c1

/-- Definitional unfolding of `cBlock`. -/
theorem cBlock_def (s₁ : ℕ) (c1 : ℤ) : cBlock s₁ c1 = Finset.Icc (c1 - (s₁ : ℤ) + 1) c1 := rfl

/-- Membership characterization for `cBlock s₁ c1`. -/
theorem mem_cBlock_iff {s₁ : ℕ} {c1 x : ℤ} :
    x ∈ cBlock s₁ c1 ↔ ∃ δ : ℕ, 1 ≤ δ ∧ δ ≤ s₁ ∧ x = c1 - (δ : ℤ) + 1 := by
  rw [cBlock_def, Finset.mem_Icc]
  refine ⟨fun ⟨hlo, hhi⟩ ↦ ⟨(c1 - x + 1).toNat, by omega, by omega, by omega⟩, ?_⟩
  rintro ⟨δ, hδ₁, hδ₂, rfl⟩; omega

/-- Sumset tiling
`Icc (w0 + c1 - s₁ + 1) (w0 + c1 + s₁ * K) ⊆ apFinset w0 s₁ 0 K + cBlock s₁ c1`. -/
theorem Icc_subset_apFinset_add_cBlock {s₁ K : ℕ} (hs₁ : 1 ≤ s₁) (w0 c1 : ℤ) :
    Finset.Icc (w0 + c1 - (s₁ : ℤ) + 1) (w0 + c1 + (s₁ : ℤ) * (K : ℤ)) ⊆
      apFinset w0 (s₁ : ℤ) 0 K + cBlock s₁ c1 := by
  intro z hz
  rw [Finset.mem_Icc] at hz
  let base : ℤ := w0 + c1 - (s₁ : ℤ) + 1
  let u : ℤ := z - base
  have hs₁_pos : (0 : ℤ) < (s₁ : ℤ) := by omega
  have hu_lt : u < (s₁ : ℤ) * ((K : ℤ) + 1) := by
    have htop : base + (s₁ : ℤ) * ((K : ℤ) + 1) - 1 = w0 + c1 + (s₁ : ℤ) * (K : ℤ) := by
      dsimp only [base]; ring
    linarith [hz.2]
  let q : ℤ := u / (s₁ : ℤ)
  let rem : ℤ := u % (s₁ : ℤ)
  have hdiv_mod : (s₁ : ℤ) * q + rem = u := Int.mul_ediv_add_emod u (s₁ : ℤ)
  have hrem_nn : 0 ≤ rem := Int.emod_nonneg u (by omega)
  have hrem_lt : rem < (s₁ : ℤ) := Int.emod_lt_of_pos u hs₁_pos
  have hq_nn : 0 ≤ q := Int.ediv_nonneg (by omega) hs₁_pos.le
  have hq_le : q ≤ (K : ℤ) := by
    by_contra! hgt; have : (K : ℤ) + 1 ≤ q := by omega
    nlinarith
  refine Finset.mem_add.mpr ⟨w0 + (s₁ : ℤ) * (q.toNat : ℤ),
    mem_apFinset_iff.mpr ⟨q.toNat, Nat.zero_le _, by omega, rfl⟩,
    (c1 - (s₁ : ℤ) + 1) + rem, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
  rw [Int.toNat_of_nonneg hq_nn]; dsimp only [u, base] at hdiv_mod; linarith

/-- Ordering of `S : Finset ℕ` placing `s₀` at the head followed by `S.erase s₀` sorted. -/
def sOrder (S : Finset ℕ) (s₀ : ℕ) : List ℕ := s₀ :: (S.erase s₀).sort (· ≤ ·)

/-- Definitional unfolding of `sOrder`. -/
theorem sOrder_def (S : Finset ℕ) (s₀ : ℕ) :
    sOrder S s₀ = s₀ :: (S.erase s₀).sort (· ≤ ·) := rfl

/-- Membership characterization for `sOrder S s₀` when `s₀ ∈ S`. -/
theorem mem_sOrder_iff {S : Finset ℕ} {s₀ : ℕ} (hs₀ : s₀ ∈ S) {x : ℕ} :
    x ∈ sOrder S s₀ ↔ x ∈ S := by
  simp only [sOrder_def, List.mem_cons, Finset.mem_sort, Finset.mem_erase]
  exact ⟨fun h ↦ h.elim (fun e ↦ e ▸ hs₀) And.right,
    fun hx ↦ if h : x = s₀ then Or.inl h else Or.inr ⟨h, hx⟩⟩

/-- Total chain span of `sOrder S s₀` equals the `Finset` sum `∑ s ∈ S, s * coeff s`. -/
theorem apChainSpan_sOrder {S : Finset ℕ} {s₀ : ℕ} (hs₀ : s₀ ∈ S) (coeff : ℕ → ℕ) :
    apChainSpan coeff (sOrder S s₀) = ∑ s ∈ S, (s : ℤ) * (coeff s : ℤ) := by
  rw [apChainSpan_def]
  have hnodup : (sOrder S s₀).Nodup := by
    rw [sOrder_def, List.nodup_cons]
    exact ⟨by simp [Finset.mem_sort], (S.erase s₀).sort_nodup (· ≤ ·)⟩
  have hto : (sOrder S s₀).toFinset = S := by ext x; simp [mem_sOrder_iff hs₀]
  exact (List.sum_toFinset (fun s : ℕ ↦ (s : ℤ) * (coeff s : ℤ)) hnodup).symm.trans (by rw [hto])

/-! ### 2. Set-level parameters (`s₁`, `sⱼ`, `k`, `r`, `h`) -/

/-- Hypotheses of Section 3.2 (Case 2): `2 ≤ S.card`, `∀ s ∈ S, 2 ≤ s`, and `S.gcd id = 1`. -/
def IsCaseTwo (S : Finset ℕ) : Prop :=
  2 ≤ S.card ∧ (∀ s ∈ S, 2 ≤ s) ∧ S.gcd id = 1

/-- Definitional unfolding of `IsCaseTwo`. -/
theorem isCaseTwo_def (S : Finset ℕ) :
    IsCaseTwo S = (2 ≤ S.card ∧ (∀ s ∈ S, 2 ≤ s) ∧ S.gcd id = 1) := rfl

/-- Characterization of `IsCaseTwo`. -/
@[simp, grind =]
theorem isCaseTwo_iff {S : Finset ℕ} :
    IsCaseTwo S ↔ 2 ≤ S.card ∧ (∀ s ∈ S, 2 ≤ s) ∧ S.gcd id = 1 := Iff.rfl

/-- Minimum element `s₁` of `S : Finset ℕ` (defaulting to `0` if `S` is empty). -/
def sMin (S : Finset ℕ) : ℕ := if h : S.Nonempty then S.min' h else 0

/-- Definitional unfolding of `sMin`. -/
theorem sMin_def (S : Finset ℕ) : sMin S = if h : S.Nonempty then S.min' h else 0 := rfl

/-- Smallest element `sⱼ ∈ S` not divisible by `s₁ = sMin S` (defaulting to `0` if none exists). -/
def sPick (S : Finset ℕ) : ℕ :=
  if h : (S.filter (fun x ↦ ¬ sMin S ∣ x)).Nonempty then
    (S.filter (fun x ↦ ¬ sMin S ∣ x)).min' h else 0

/-- Definitional unfolding of `sPick`. -/
theorem sPick_def (S : Finset ℕ) :
    sPick S =
      if h : (S.filter (fun x ↦ ¬ sMin S ∣ x)).Nonempty then
        (S.filter (fun x ↦ ¬ sMin S ∣ x)).min' h else 0 := rfl

/-- Quotient parameter `k = sⱼ / s₁`. -/
def kParam (S : Finset ℕ) : ℕ := sPick S / sMin S

/-- Definitional unfolding of `kParam`. -/
theorem kParam_def (S : Finset ℕ) : kParam S = sPick S / sMin S := rfl

/-- Remainder parameter `r = sⱼ % s₁`. -/
def rParam (S : Finset ℕ) : ℕ := sPick S % sMin S

/-- Definitional unfolding of `rParam`. -/
theorem rParam_def (S : Finset ℕ) : rParam S = sPick S % sMin S := rfl

/-- Step-2 multiplicity parameter `h = hVal s₁ r`. -/
def hParam (S : Finset ℕ) : ℕ := hVal (sMin S) (rParam S)

/-- Definitional unfolding of `hParam`. -/
theorem hParam_def (S : Finset ℕ) : hParam S = hVal (sMin S) (rParam S) := rfl

/-- Nonemptiness of `S` under `IsCaseTwo S`. -/
theorem hneS {S : Finset ℕ} (hS : IsCaseTwo S) : S.Nonempty :=
  Finset.card_pos.mp (by linarith [hS.1])

/-- Positivity of every element of `S` under `IsCaseTwo S`. -/
theorem posS {S : Finset ℕ} (hS : IsCaseTwo S) : ∀ s ∈ S, 0 < s :=
  fun s hs ↦ by linarith [hS.2.1 s hs]

/-- Equality `sMin S = S.min' (hneS hS)` under `IsCaseTwo S`. -/
theorem sMin_eq {S : Finset ℕ} (hS : IsCaseTwo S) : sMin S = S.min' (hneS hS) := by
  rw [sMin_def]; simp [hneS hS]

/-- Membership `sMin S ∈ S` under `IsCaseTwo S`. -/
theorem sMin_mem {S : Finset ℕ} (hS : IsCaseTwo S) : sMin S ∈ S :=
  sMin_eq hS ▸ S.min'_mem (hneS hS)

/-- Lower bound `2 ≤ sMin S` under `IsCaseTwo S`. -/
theorem sMin_ge_two {S : Finset ℕ} (hS : IsCaseTwo S) : 2 ≤ sMin S :=
  hS.2.1 _ (sMin_mem hS)

/-- Integer lower bound `(2 : ℤ) ≤ (sMin S : ℤ)` under `IsCaseTwo S`. -/
theorem sMin_ge_two_z {S : Finset ℕ} (hS : IsCaseTwo S) : (2 : ℤ) ≤ (sMin S : ℤ) := by
  exact_mod_cast sMin_ge_two hS

/-- Under `IsCaseTwo S`, `sPick S ∈ S` and `¬ (sMin S ∣ sPick S)`. -/
theorem sPick_mem_and_ndvd {S : Finset ℕ} (hS : IsCaseTwo S) :
    sPick S ∈ S ∧ ¬ (sMin S ∣ sPick S) := by
  have hf : (S.filter (fun x ↦ ¬ sMin S ∣ x)).Nonempty := by
    have hs₁ := sMin_ge_two hS; by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hall : ∀ x ∈ S, sMin S ∣ x := fun x hx ↦ by
      by_contra hndvd
      have hm : x ∈ S.filter (fun y ↦ ¬ sMin S ∣ y) := Finset.mem_filter.mpr ⟨hx, hndvd⟩
      rw [hemp] at hm; simp at hm
    have hdvd : sMin S ∣ S.gcd id := Finset.dvd_gcd hall
    rw [hS.2.2] at hdvd; have := Nat.le_of_dvd Nat.one_pos hdvd; omega
  have hmem : sPick S ∈ S.filter (fun x ↦ ¬ sMin S ∣ x) := by
    rw [sPick_def]; simp [hf, Finset.min'_mem]
  exact Finset.mem_filter.mp hmem

/-- Membership `sPick S ∈ S` under `IsCaseTwo S`. -/
theorem sPick_mem {S : Finset ℕ} (hS : IsCaseTwo S) : sPick S ∈ S :=
  (sPick_mem_and_ndvd hS).1

/-- Strict inequality `sMin S < sPick S` under `IsCaseTwo S`. -/
theorem sMin_lt_sPick {S : Finset ℕ} (hS : IsCaseTwo S) : sMin S < sPick S := by
  have hle : sMin S ≤ sPick S := sMin_eq hS ▸ S.min'_le _ (sPick_mem hS)
  have hne : sMin S ≠ sPick S := fun e ↦ (sPick_mem_and_ndvd hS).2 (e ▸ dvd_rfl)
  omega

/-- Positivity `(0 : ℤ) < (sPick S : ℤ)` under `IsCaseTwo S`. -/
theorem sPick_pos_z {S : Finset ℕ} (hS : IsCaseTwo S) : (0 : ℤ) < (sPick S : ℤ) := by
  exact_mod_cast posS hS _ (sPick_mem hS)

/-- Product bound `sMin S * S.max' (hneS hS) ≤ S.brauerPosBound`. -/
theorem sMin_mul_max_le_brauer {S : Finset ℕ} (hS : IsCaseTwo S) :
    sMin S * S.max' (hneS hS) ≤ S.brauerPosBound := by
  rw [Finset.brauerPosBound_def]; simp only [hneS hS, ↓reduceDIte, ← sMin_eq hS]
  exact Nat.le_add_left _ _

/-- Strict inequality `sPick S < S.brauerPosBound` under `IsCaseTwo S`. -/
theorem sPick_lt_brauer {S : Finset ℕ} (hS : IsCaseTwo S) : sPick S < S.brauerPosBound := by
  have := sMin_ge_two hS; have := sMin_lt_sPick hS
  have : sPick S ≤ S.max' (hneS hS) := S.le_max' _ (sPick_mem hS)
  have := sMin_mul_max_le_brauer hS; nlinarith

/-- Positivity `1 ≤ kParam S` under `IsCaseTwo S`. -/
theorem kParam_pos {S : Finset ℕ} (hS : IsCaseTwo S) : 1 ≤ kParam S :=
  Nat.div_pos (sMin_lt_sPick hS).le (by linarith [sMin_ge_two hS])

/-- Remainder bound `rParam S < sMin S` under `IsCaseTwo S`. -/
theorem rParam_lt_sMin {S : Finset ℕ} (hS : IsCaseTwo S) : rParam S < sMin S :=
  Nat.mod_lt _ (by linarith [sMin_ge_two hS])

/-- Positivity `1 ≤ rParam S` under `IsCaseTwo S`. -/
theorem rParam_pos {S : Finset ℕ} (hS : IsCaseTwo S) : 1 ≤ rParam S := by
  have : rParam S ≠ 0 := fun h0 ↦ (sPick_mem_and_ndvd hS).2 (Nat.dvd_of_mod_eq_zero h0); omega

/-- Euclidean division identity `sPick S = kParam S * sMin S + rParam S`. -/
theorem sPick_eq_div {S : Finset ℕ} : sPick S = kParam S * sMin S + rParam S :=
  (Nat.div_add_mod' (sPick S) (sMin S)).symm

/-- Upper bound `hParam S ≤ sMin S - 1` under `IsCaseTwo S`. -/
theorem hParam_le {S : Finset ℕ} (hS : IsCaseTwo S) : hParam S ≤ sMin S - 1 :=
  hVal_le (sMin_ge_two hS) (rParam_pos hS) (rParam_lt_sMin hS)

/-! ### 3. Inductive stage construction -/

/-- Next upper block endpoint `c_{n+1}^{(1)}` satisfying the growth and congruence constraints. -/
def nextC1 (S : Finset ℕ) (n : ℕ) (dNext c1Prev : ℤ) : ℤ :=
  let s₁ : ℤ := (sMin S : ℤ)
  let cPrevLast : ℤ := c1Prev - s₁ + 1
  let B : ℤ := min (dNext + 2 * cPrevLast - 2 * s₁ * (S.brauerPosBound : ℤ) - (n : ℤ) * s₁)
    (3 * c1Prev - 2 * (s₁ - 1) - s₁ * (sPick S : ℤ))
  B - (B - (dNext + 2 * cPrevLast)) % s₁

/-- Definitional unfolding of `nextC1`. -/
theorem nextC1_def (S : Finset ℕ) (n : ℕ) (dNext c1Prev : ℤ) :
    nextC1 S n dNext c1Prev =
      let s₁ : ℤ := (sMin S : ℤ)
      let cPrevLast : ℤ := c1Prev - s₁ + 1
      let B : ℤ := min (dNext + 2 * cPrevLast - 2 * s₁ * (S.brauerPosBound : ℤ) - (n : ℤ) * s₁)
        (3 * c1Prev - 2 * (s₁ - 1) - s₁ * (sPick S : ℤ))
      B - (B - (dNext + 2 * cPrevLast)) % s₁ := rfl

/-- Step 1 block `V_m^{(1)}` built from `c_m^{(1)}`, `d_{m+1}`, and `c_{m+1}^{(1)}`. -/
def buildV1 (S : Finset ℕ) (c1Prev dNext c1Next : ℤ) : Finset ℤ :=
  let s₁ : ℕ := sMin S
  let sⱼ : ℕ := sPick S
  let cPrevLast : ℤ := c1Prev - (s₁ : ℤ) + 1
  let wBase : ℤ := -2 * cPrevLast + (s₁ : ℤ) * (sⱼ : ℤ)
  let xLen : ℕ := ((dNext - c1Next - wBase) / (s₁ : ℤ)).toNat
  apFinset (-2 * cPrevLast) (sⱼ : ℤ) 1 s₁ ∪ apFinset wBase (s₁ : ℤ) 1 (xLen + 1)

/-- Definitional unfolding of `buildV1`. -/
theorem buildV1_def (S : Finset ℕ) (c1Prev dNext c1Next : ℤ) :
    buildV1 S c1Prev dNext c1Next =
      let s₁ : ℕ := sMin S
      let sⱼ : ℕ := sPick S
      let cPrevLast : ℤ := c1Prev - (s₁ : ℤ) + 1
      let wBase : ℤ := -2 * cPrevLast + (s₁ : ℤ) * (sⱼ : ℤ)
      let xLen : ℕ := ((dNext - c1Next - wBase) / (s₁ : ℤ)).toNat
      apFinset (-2 * cPrevLast) (sⱼ : ℤ) 1 s₁ ∪ apFinset wBase (s₁ : ℤ) 1 (xLen + 1) := rfl

/-- Initial Step 2 sub-block `V_m^{(2,0)}` bridging `d_{m+1} - c_{m+1}^{(1)}` to
`d_m - c_{m+1}^{(1)} - 1`. -/
noncomputable def buildV2Zero (S : Finset ℕ) (dPrev dNext c1Next : ℤ) : Finset ℤ :=
  let sⱼ : ℕ := sPick S
  let h : ℕ := hParam S
  let mid : ℤ := (dPrev - c1Next - 1) - (sⱼ : ℤ) * (h : ℤ)
  apChain (dNext - c1Next) (brauerPick S (mid - (dNext - c1Next))) (sOrder S (sMin S)) ∪
    apFinset mid (sⱼ : ℤ) 0 h

/-- Definitional unfolding of `buildV2Zero`. -/
theorem buildV2Zero_def (S : Finset ℕ) (dPrev dNext c1Next : ℤ) :
    buildV2Zero S dPrev dNext c1Next =
      let sⱼ : ℕ := sPick S
      let h : ℕ := hParam S
      let mid : ℤ := (dPrev - c1Next - 1) - (sⱼ : ℤ) * (h : ℤ)
      apChain (dNext - c1Next) (brauerPick S (mid - (dNext - c1Next))) (sOrder S (sMin S)) ∪
        apFinset mid (sⱼ : ℤ) 0 h := rfl

/-- Intermediate Step 2 sub-block bridging `d_{k+1} - c_{m+1}^{(1)} - 1` to
`d_k - c_{m+1}^{(1)} - 1`. -/
noncomputable def buildStepBlock (S : Finset ℕ) (dHi dLo c1Next : ℤ) : Finset ℤ :=
  let sⱼ : ℕ := sPick S
  let h : ℕ := hParam S
  let startA : ℤ := dLo - c1Next - 1
  let mid : ℤ := (dHi - c1Next - 1) - (sⱼ : ℤ) * (h : ℤ)
  apChain startA (brauerPick S (mid - startA)) (sOrder S sⱼ) ∪ apFinset mid (sⱼ : ℤ) 0 h

/-- Definitional unfolding of `buildStepBlock`. -/
theorem buildStepBlock_def (S : Finset ℕ) (dHi dLo c1Next : ℤ) :
    buildStepBlock S dHi dLo c1Next =
      let sⱼ : ℕ := sPick S
      let h : ℕ := hParam S
      let startA : ℤ := dLo - c1Next - 1
      let mid : ℤ := (dHi - c1Next - 1) - (sⱼ : ℤ) * (h : ℤ)
      apChain startA (brauerPick S (mid - startA)) (sOrder S sⱼ) ∪ apFinset mid (sⱼ : ℤ) 0 h := rfl

/-- Recursive union of Step 2 sub-blocks up to depth `t`. -/
noncomputable def buildV2UpTo (S : Finset ℕ) (dArr : ℕ → ℤ) (n : ℕ) (c1Next : ℤ) :
    ℕ → Finset ℤ
  | 0 => buildV2Zero S (dArr n) (dArr (n + 1)) c1Next
  | t + 1 =>
    let k := n - (t + 1)
    buildV2UpTo S dArr n c1Next t ∪ buildStepBlock S (dArr k) (dArr (k + 1)) c1Next

/-- Definitional unfolding of `buildV2UpTo`. -/
theorem buildV2UpTo_def (S : Finset ℕ) (dArr : ℕ → ℤ) (n : ℕ) (c1Next : ℤ) (t : ℕ) :
    buildV2UpTo S dArr n c1Next t =
      match t with
      | 0 => buildV2Zero S (dArr n) (dArr (n + 1)) c1Next
      | t + 1 =>
        let k := n - (t + 1)
        buildV2UpTo S dArr n c1Next t ∪ buildStepBlock S (dArr k) (dArr (k + 1)) c1Next := by
  cases t <;> rfl

/-- Base case `t = 0` of `buildV2UpTo`. -/
@[simp, grind =]
theorem buildV2UpTo_zero (S : Finset ℕ) (dArr : ℕ → ℤ) (n : ℕ) (c1Next : ℤ) :
    buildV2UpTo S dArr n c1Next 0 = buildV2Zero S (dArr n) (dArr (n + 1)) c1Next := rfl

/-- Inductive step `t + 1` of `buildV2UpTo`. -/
@[simp, grind =]
theorem buildV2UpTo_succ (S : Finset ℕ) (dArr : ℕ → ℤ) (n : ℕ) (c1Next : ℤ) (t : ℕ) :
    buildV2UpTo S dArr n c1Next (t + 1) =
      buildV2UpTo S dArr n c1Next t ∪
        buildStepBlock S (dArr (n - (t + 1))) (dArr (n - (t + 1) + 1)) c1Next := rfl

/-- Step 3 block `V_m^{(3)}` realizing all steps of `S` and covering positive residues. -/
noncomputable def buildV3 (S : Finset ℕ) (c1Prev c1Next : ℤ) : Finset ℤ :=
  let s₁ : ℕ := sMin S
  let cPrevLast : ℤ := c1Prev - (s₁ : ℤ) + 1
  let cNextLast : ℤ := c1Next - (s₁ : ℤ) + 1
  let uVal : ℤ := -2 * cNextLast + cPrevLast + c1Next
  let mid : ℤ := -cPrevLast - c1Next - ((s₁ : ℤ) - uVal % (s₁ : ℤ))
  let anchor0 : ℤ := -1 - c1Next - 1
  let q3 : ℕ := ((-2 * cNextLast - mid) / (s₁ : ℤ)).toNat
  apChain anchor0 (brauerPick S (mid - anchor0)) (sOrder S (sPick S)) ∪
    apFinset mid (s₁ : ℤ) 0 q3

/-- Definitional unfolding of `buildV3`. -/
theorem buildV3_def (S : Finset ℕ) (c1Prev c1Next : ℤ) :
    buildV3 S c1Prev c1Next =
      let s₁ : ℕ := sMin S
      let cPrevLast : ℤ := c1Prev - (s₁ : ℤ) + 1
      let cNextLast : ℤ := c1Next - (s₁ : ℤ) + 1
      let uVal : ℤ := -2 * cNextLast + cPrevLast + c1Next
      let mid : ℤ := -cPrevLast - c1Next - ((s₁ : ℤ) - uVal % (s₁ : ℤ))
      let anchor0 : ℤ := -1 - c1Next - 1
      let q3 : ℕ := ((-2 * cNextLast - mid) / (s₁ : ℤ)).toNat
      apChain anchor0 (brauerPick S (mid - anchor0)) (sOrder S (sPick S)) ∪
        apFinset mid (s₁ : ℤ) 0 q3 := rfl

/-- Inductive state at stage `n` storing `d₀, …, d_n`, `c_n^{(1)}`, `W_n`, and `C_n`. -/
structure StageState where
  /-- Table recording `d₀, …, d_n`. -/
  dArr : ℕ → ℤ
  /-- Largest element `c_n^{(1)}` of the `n`-th complement block. -/
  c1 : ℤ
  /-- Finite `S`-difference approximation `W_n`. -/
  W : Finset ℤ
  /-- Finite complement approximation `C_n`. -/
  C : Finset ℤ

/-- Inductive stage construction `stage S : ℕ → StageState`. -/
noncomputable def stage (S : Finset ℕ) : ℕ → StageState
  | 0 =>
    let s₁ := sMin S
    let sB := S.brauerPosBound
    let c1₀ : ℤ := -(s₁ : ℤ) * (sB : ℤ) - 1
    { dArr := fun _ ↦ -1
      c1 := c1₀
      W := apFinset 0 (s₁ : ℤ) 0 (2 * sB + 2)
      C := cBlock s₁ c1₀ }
  | n + 1 =>
    let st := stage S n
    let dNext : ℤ := maxNegNotMem (st.W + st.C) - ((rParam S : ℤ) - 1)
    let dArr' : ℕ → ℤ := Function.update st.dArr (n + 1) dNext
    let c1Next : ℤ := nextC1 S n dNext st.c1
    { dArr := dArr'
      c1 := c1Next
      W := st.W ∪ buildV1 S st.c1 dNext c1Next ∪ buildV2UpTo S dArr' n c1Next n ∪
        buildV3 S st.c1 c1Next
      C := st.C ∪ cBlock (sMin S) c1Next }

/-- Definitional unfolding of `stage`. -/
theorem stage_def (S : Finset ℕ) (n : ℕ) :
    stage S n =
      match n with
      | 0 =>
        let s₁ := sMin S
        let sB := S.brauerPosBound
        let c1₀ : ℤ := -(s₁ : ℤ) * (sB : ℤ) - 1
        { dArr := fun _ ↦ -1
          c1 := c1₀
          W := apFinset 0 (s₁ : ℤ) 0 (2 * sB + 2)
          C := cBlock s₁ c1₀ }
      | n + 1 =>
        let st := stage S n
        let dNext : ℤ := maxNegNotMem (st.W + st.C) - ((rParam S : ℤ) - 1)
        let dArr' : ℕ → ℤ := Function.update st.dArr (n + 1) dNext
        let c1Next : ℤ := nextC1 S n dNext st.c1
        { dArr := dArr'
          c1 := c1Next
          W := st.W ∪ buildV1 S st.c1 dNext c1Next ∪ buildV2UpTo S dArr' n c1Next n ∪
            buildV3 S st.c1 c1Next
          C := st.C ∪ cBlock (sMin S) c1Next } := by
  cases n <;> rfl

/-- Base stage `stage S 0`. -/
theorem stage_zero (S : Finset ℕ) :
    stage S 0 =
      { dArr := fun _ ↦ -1
        c1 := -(sMin S : ℤ) * (S.brauerPosBound : ℤ) - 1
        W := apFinset 0 (sMin S : ℤ) 0 (2 * S.brauerPosBound + 2)
        C := cBlock (sMin S) (-(sMin S : ℤ) * (S.brauerPosBound : ℤ) - 1) } := rfl

/-- Inductive step `stage S (n + 1)`. -/
theorem stage_succ (S : Finset ℕ) (n : ℕ) :
    stage S (n + 1) =
      let st := stage S n
      let dNext : ℤ := maxNegNotMem (st.W + st.C) - ((rParam S : ℤ) - 1)
      let dArr' : ℕ → ℤ := Function.update st.dArr (n + 1) dNext
      let c1Next : ℤ := nextC1 S n dNext st.c1
      { dArr := dArr'
        c1 := c1Next
        W := st.W ∪ buildV1 S st.c1 dNext c1Next ∪ buildV2UpTo S dArr' n c1Next n ∪
          buildV3 S st.c1 c1Next
        C := st.C ∪ cBlock (sMin S) c1Next } := rfl

/-- Negative threshold sequence `d_n`. -/
noncomputable def dSeq (S : Finset ℕ) (n : ℕ) : ℤ := (stage S n).dArr n

/-- Definitional unfolding of `dSeq`. -/
theorem dSeq_def (S : Finset ℕ) (n : ℕ) : dSeq S n = (stage S n).dArr n := rfl

/-- Sequence of upper block endpoints `c_n^{(1)}`. -/
noncomputable def c1Seq (S : Finset ℕ) (n : ℕ) : ℤ := (stage S n).c1

/-- Definitional unfolding of `c1Seq`. -/
theorem c1Seq_def (S : Finset ℕ) (n : ℕ) : c1Seq S n = (stage S n).c1 := rfl

/-- Complement element `c_n^{(δ)} = c_n^{(1)} - δ + 1`. -/
noncomputable def cVal (S : Finset ℕ) (n δ : ℕ) : ℤ := c1Seq S n - (δ : ℤ) + 1

/-- Definitional unfolding of `cVal`. -/
theorem cVal_def (S : Finset ℕ) (n δ : ℕ) : cVal S n δ = c1Seq S n - (δ : ℤ) + 1 := rfl

/-- Finite approximation `W_n` at stage `n`. -/
noncomputable def WSeq (S : Finset ℕ) (n : ℕ) : Finset ℤ := (stage S n).W

/-- Definitional unfolding of `WSeq`. -/
theorem WSeq_def (S : Finset ℕ) (n : ℕ) : WSeq S n = (stage S n).W := rfl

/-- Finite complement approximation `C_n` at stage `n`. -/
noncomputable def CSeq (S : Finset ℕ) (n : ℕ) : Finset ℤ := (stage S n).C

/-- Definitional unfolding of `CSeq`. -/
theorem CSeq_def (S : Finset ℕ) (n : ℕ) : CSeq S n = (stage S n).C := rfl

/-- Step 1 block `V_m^{(1)}` at stage `m`. -/
noncomputable def V1 (S : Finset ℕ) (m : ℕ) : Finset ℤ :=
  buildV1 S (c1Seq S m) (dSeq S (m + 1)) (c1Seq S (m + 1))

/-- Definitional unfolding of `V1`. -/
theorem V1_def (S : Finset ℕ) (m : ℕ) :
    V1 S m = buildV1 S (c1Seq S m) (dSeq S (m + 1)) (c1Seq S (m + 1)) := rfl

/-- Step 2 block `V_m^{(2)}` at stage `m`. -/
noncomputable def V2 (S : Finset ℕ) (m : ℕ) : Finset ℤ :=
  buildV2UpTo S (stage S (m + 1)).dArr m (c1Seq S (m + 1)) m

/-- Definitional unfolding of `V2`. -/
theorem V2_def (S : Finset ℕ) (m : ℕ) :
    V2 S m = buildV2UpTo S (stage S (m + 1)).dArr m (c1Seq S (m + 1)) m := rfl

/-- Step 3 block `V_m^{(3)}` at stage `m`. -/
noncomputable def V3 (S : Finset ℕ) (m : ℕ) : Finset ℤ :=
  buildV3 S (c1Seq S m) (c1Seq S (m + 1))

/-- Definitional unfolding of `V3`. -/
theorem V3_def (S : Finset ℕ) (m : ℕ) :
    V3 S m = buildV3 S (c1Seq S m) (c1Seq S (m + 1)) := rfl

/-- Agreement `(stage S m).dArr k = dSeq S k` for all `k ≤ m`. -/
theorem stage_dArr_eq (S : Finset ℕ) :
    ∀ {m k : ℕ}, k ≤ m → (stage S m).dArr k = dSeq S k
  | 0, k, hk => by obtain rfl : k = 0 := Nat.le_zero.mp hk; rfl
  | m + 1, k, hk => by
    rcases Nat.eq_or_lt_of_le hk with rfl | hlt
    · rfl
    · change Function.update (stage S m).dArr (m + 1) _ k = dSeq S k
      rw [Function.update_of_ne (by omega)]
      exact stage_dArr_eq S (Nat.lt_succ_iff.mp hlt)

/-- Initial value `d_0 = -1`. -/
theorem dSeq_zero (S : Finset ℕ) : dSeq S 0 = -1 := rfl

/-- Initial value `c_0^{(1)} = -s₁ * s - 1`. -/
theorem c1Seq_zero (S : Finset ℕ) :
    c1Seq S 0 = -(sMin S : ℤ) * (S.brauerPosBound : ℤ) - 1 := rfl

/-- Initial finite set `W_0`. -/
theorem WSeq_zero (S : Finset ℕ) :
    WSeq S 0 = apFinset 0 (sMin S : ℤ) 0 (2 * S.brauerPosBound + 2) := rfl

/-- Initial finite complement block `C_0`. -/
theorem CSeq_zero (S : Finset ℕ) : CSeq S 0 = cBlock (sMin S) (c1Seq S 0) := rfl

/-- Recurrence `d_{n+1} = maxNegNotMem (W_n + C_n) - (r - 1)`. -/
theorem dSeq_succ (S : Finset ℕ) (n : ℕ) :
    dSeq S (n + 1) = maxNegNotMem (WSeq S n + CSeq S n) - ((rParam S : ℤ) - 1) := by
  simp [dSeq_def, stage_succ, WSeq_def, CSeq_def]

/-- Recurrence `c_{n+1}^{(1)} = nextC1 S n d_{n+1} c_n^{(1)}`. -/
theorem c1Seq_succ (S : Finset ℕ) (n : ℕ) :
    c1Seq S (n + 1) = nextC1 S n (dSeq S (n + 1)) (c1Seq S n) := by
  rw [dSeq_succ, WSeq_def, CSeq_def]; simp [c1Seq_def, stage_succ]

/-- Recurrence `W_{m+1} = W_m ∪ V_m^{(1)} ∪ V_m^{(2)} ∪ V_m^{(3)}`. -/
theorem WSeq_succ (S : Finset ℕ) (m : ℕ) :
    WSeq S (m + 1) = WSeq S m ∪ V1 S m ∪ V2 S m ∪ V3 S m := by
  simp [WSeq_def, V1_def, V2_def, V3_def, c1Seq_def, dSeq_def, stage_succ]

/-- Recurrence `C_{m+1} = C_m ∪ cBlock s₁ c_{m+1}^{(1)}`. -/
theorem CSeq_succ (S : Finset ℕ) (m : ℕ) :
    CSeq S (m + 1) = CSeq S m ∪ cBlock (sMin S) (c1Seq S (m + 1)) := rfl

/-- Subset inclusions `W_m ⊆ W_{m+1}`, `V_m^{(1)} ⊆ W_{m+1}`, and `V_m^{(3)} ⊆ W_{m+1}`. -/
theorem WSeq_succ_subsets (S : Finset ℕ) (m : ℕ) :
    WSeq S m ⊆ WSeq S (m + 1) ∧ V1 S m ⊆ WSeq S (m + 1) ∧ V3 S m ⊆ WSeq S (m + 1) := by
  rw [WSeq_succ]; exact ⟨fun _ hx ↦ by simp [hx], fun _ hx ↦ by simp [hx], fun _ hx ↦ by simp [hx]⟩

/-- Subset inclusions `C_m ⊆ C_{m+1}` and `cBlock s₁ c_{m+1}^{(1)} ⊆ C_{m+1}`. -/
theorem CSeq_succ_subsets (S : Finset ℕ) (m : ℕ) :
    CSeq S m ⊆ CSeq S (m + 1) ∧ cBlock (sMin S) (c1Seq S (m + 1)) ⊆ CSeq S (m + 1) := by
  rw [CSeq_succ]; exact ⟨fun _ hx ↦ by simp [hx], fun _ hx ↦ by simp [hx]⟩

/-- Membership characterization for `CSeq S n`. -/
theorem mem_CSeq_iff (S : Finset ℕ) :
    ∀ {n : ℕ} {c : ℤ}, c ∈ CSeq S n ↔ ∃ t ≤ n, ∃ δ : ℕ, 1 ≤ δ ∧ δ ≤ sMin S ∧ c = cVal S t δ
  | 0, c => by simp only [CSeq_zero, mem_cBlock_iff, Nat.le_zero, exists_eq_left, cVal_def]
  | n + 1, c => by
    rw [CSeq_succ, Finset.mem_union, mem_CSeq_iff, mem_cBlock_iff]
    exact ⟨fun h ↦ h.elim (fun ⟨t, htn, δ, h1, h2, hc⟩ ↦ ⟨t, by omega, δ, h1, h2, hc⟩)
        fun ⟨δ, h1, h2, hc⟩ ↦ ⟨n + 1, le_rfl, δ, h1, h2, hc⟩,
      fun ⟨t, htn1, δ, h1, h2, hc⟩ ↦ (Nat.eq_or_lt_of_le htn1).elim
        (fun e ↦ Or.inr ⟨δ, h1, h2, e ▸ hc⟩)
        fun hlt ↦ Or.inl ⟨t, Nat.lt_succ_iff.mp hlt, δ, h1, h2, hc⟩⟩

/-! ### 4. Sequence bounds and Step 1 (`V1`) parameters -/

/-- Strict negativity `dSeq S n < 0` for all `n`. -/
theorem dSeq_lt_zero {S : Finset ℕ} (hS : IsCaseTwo S) : ∀ n : ℕ, dSeq S n < 0
  | 0 => by simp [dSeq_zero]
  | n + 1 => by
    have := maxNegNotMem_lt_zero (WSeq S n + CSeq S n); have := rParam_pos hS; rw [dSeq_succ]; omega

/-- Growth inequalities and divisibility satisfied by `c1Seq S (m + 1)`. -/
theorem c1Seq_succ_props {S : Finset ℕ} (hS : IsCaseTwo S) (m : ℕ) :
    let s₁ : ℤ := (sMin S : ℤ)
    c1Seq S (m + 1) ≤ dSeq S (m + 1) + 2 * cVal S m (sMin S) -
        2 * s₁ * (S.brauerPosBound : ℤ) - (m : ℤ) * s₁ ∧
      c1Seq S (m + 1) ≤ 3 * c1Seq S m - 2 * (s₁ - 1) - s₁ * (sPick S : ℤ) ∧
      s₁ ∣ (dSeq S (m + 1) - c1Seq S (m + 1) + 2 * cVal S m (sMin S)) := by
  have hs₁ := sMin_ge_two hS; rw [c1Seq_succ, nextC1_def, cVal_def]; dsimp only
  let target : ℤ := dSeq S (m + 1) + 2 * (c1Seq S m - (sMin S : ℤ) + 1)
  let B : ℤ := min (target - 2 * (sMin S : ℤ) * (S.brauerPosBound : ℤ) - (m : ℤ) * (sMin S : ℤ))
    (3 * c1Seq S m - 2 * ((sMin S : ℤ) - 1) - (sMin S : ℤ) * (sPick S : ℤ))
  have hrem_nn : 0 ≤ (B - target) % (sMin S : ℤ) := Int.emod_nonneg _ (by omega)
  have hB1 := min_le_left
    (target - 2 * (sMin S : ℤ) * (S.brauerPosBound : ℤ) - (m : ℤ) * (sMin S : ℤ))
    (3 * c1Seq S m - 2 * ((sMin S : ℤ) - 1) - (sMin S : ℤ) * (sPick S : ℤ))
  have hB2 := min_le_right
    (target - 2 * (sMin S : ℤ) * (S.brauerPosBound : ℤ) - (m : ℤ) * (sMin S : ℤ))
    (3 * c1Seq S m - 2 * ((sMin S : ℤ) - 1) - (sMin S : ℤ) * (sPick S : ℤ))
  refine ⟨by dsimp only [B, target] at hB1; linarith, by dsimp only [B, target] at hB2; linarith,
    ⟨-((B - target) / (sMin S : ℤ)), ?_⟩⟩
  have hdiv := Int.mul_ediv_add_emod (B - target) (sMin S : ℤ)
  dsimp only [B, target] at hdiv ⊢; linarith

/-- Strict ordering `c_{m+1}^{(1)} < c_m^{(s₁)}` and negativity `c_m^{(1)} < 0`. -/
theorem c1Seq_lt_cVal_last {S : Finset ℕ} (hS : IsCaseTwo S) (m : ℕ) :
    c1Seq S (m + 1) < cVal S m (sMin S) ∧ c1Seq S m < 0 := by
  have hs₁ := sMin_ge_two hS
  induction m with
  | zero =>
    have hc0 : c1Seq S 0 < 0 := by
      rw [c1Seq_zero]; nlinarith [sMin_lt_sPick hS, sPick_lt_brauer hS]
    refine ⟨?_, hc0⟩; have := (c1Seq_succ_props hS 0).2.1; rw [cVal_def]; nlinarith
  | succ m ih =>
    have hc_m1 : c1Seq S (m + 1) < 0 := by
      have : cVal S m (sMin S) ≤ c1Seq S m := by rw [cVal_def]; omega
      linarith [ih.1, ih.2]
    refine ⟨?_, hc_m1⟩; have := (c1Seq_succ_props hS (m + 1)).2.1; rw [cVal_def]; nlinarith

/-- Strict anti-monotonicity `c_{m₂}^{(s₁)} < c_{m₁}^{(s₁)}` for `m₁ < m₂`. -/
theorem cVal_last_strictAnti {S : Finset ℕ} (hS : IsCaseTwo S) {m₁ m₂ : ℕ} (hlt : m₁ < m₂) :
    cVal S m₂ (sMin S) < cVal S m₁ (sMin S) := by
  have hs₁ := sMin_ge_two hS
  induction m₂ with
  | zero => omega
  | succ m₂ ih =>
    have hstep : cVal S (m₂ + 1) (sMin S) < cVal S m₂ (sMin S) := by
      have h1 := (c1Seq_lt_cVal_last hS m₂).1; rw [cVal_def] at h1; rw [cVal_def, cVal_def]; omega
    rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hlt) with rfl | hlt'
    · exact hstep
    · exact hstep.trans (ih hlt')

/-- Monotonicity comparison `c_{m₂}^{(s₁)} ≤ c_{m₁}^{(δ)}` for `m₁ ≤ m₂` and `δ ≤ s₁`. -/
theorem cVal_last_le_of_le {S : Finset ℕ} (hS : IsCaseTwo S) {m₁ m₂ : ℕ} (hle : m₁ ≤ m₂)
    {δ : ℕ} (hδ₂ : δ ≤ sMin S) : cVal S m₂ (sMin S) ≤ cVal S m₁ δ := by
  have h1 : cVal S m₁ (sMin S) ≤ cVal S m₁ δ := by rw [cVal_def, cVal_def]; omega
  rcases Nat.eq_or_lt_of_le hle with rfl | hlt
  · exact h1
  · exact (cVal_last_strictAnti hS hlt).le.trans h1

/-- Linear upper bound `c_m^{(s₁)} ≤ -s₁ * s - s₁ - m`. -/
theorem cVal_last_le_zero_sub {S : Finset ℕ} (hS : IsCaseTwo S) (m : ℕ) :
    cVal S m (sMin S) ≤ -(sMin S : ℤ) * (S.brauerPosBound : ℤ) - (sMin S : ℤ) - (m : ℤ) := by
  induction m with
  | zero => rw [cVal_def, c1Seq_zero]; omega
  | succ m ih =>
    have hlt : cVal S (m + 1) (sMin S) < cVal S m (sMin S) :=
      cVal_last_strictAnti hS (Nat.lt_succ_self m)
    push_cast; omega

/-- Base endpoint `w_{m, s₁} = -2 c_m^{(s₁)} + s₁ sⱼ` of the Step 1 progression. -/
noncomputable def wBase (S : Finset ℕ) (m : ℕ) : ℤ :=
  -2 * cVal S m (sMin S) + (sMin S : ℤ) * (sPick S : ℤ)

/-- Definitional unfolding of `wBase`. -/
theorem wBase_def (S : Finset ℕ) (m : ℕ) :
    wBase S m = -2 * cVal S m (sMin S) + (sMin S : ℤ) * (sPick S : ℤ) := rfl

/-- Step-1 progression length `x_m = (d_{m+1} - c_{m+1}^{(1)} - wBase S m) / s₁`. -/
noncomputable def xLenSeq (S : Finset ℕ) (m : ℕ) : ℕ :=
  ((dSeq S (m + 1) - c1Seq S (m + 1) - wBase S m) / (sMin S : ℤ)).toNat

/-- Definitional unfolding of `xLenSeq`. -/
theorem xLenSeq_def (S : Finset ℕ) (m : ℕ) :
    xLenSeq S m = ((dSeq S (m + 1) - c1Seq S (m + 1) - wBase S m) / (sMin S : ℤ)).toNat := rfl

/-- Unbounded growth `S.brauerPosBound + m < xLenSeq S m` and exact endpoint equation for
`xLenSeq S m`. -/
theorem xLenSeq_spec {S : Finset ℕ} (hS : IsCaseTwo S) (m : ℕ) :
    S.brauerPosBound + m < xLenSeq S m ∧
    wBase S m + (sMin S : ℤ) * (xLenSeq S m : ℤ) = dSeq S (m + 1) - c1Seq S (m + 1) := by
  have hs₁ := sMin_ge_two hS
  have hsj_lt := sPick_lt_brauer hS
  obtain ⟨hc_le1, _, hdvd⟩ := c1Seq_succ_props hS m
  obtain ⟨q, hq⟩ : (sMin S : ℤ) ∣ (dSeq S (m + 1) - c1Seq S (m + 1) - wBase S m) := by
    obtain ⟨q₀, hq₀⟩ := hdvd
    exact ⟨q₀ - (sPick S : ℤ), by rw [wBase_def]; linarith⟩
  have hgt : (sMin S : ℤ) * ((S.brauerPosBound : ℤ) + (m : ℤ)) <
      dSeq S (m + 1) - c1Seq S (m + 1) - wBase S m := by rw [wBase_def]; nlinarith
  have hq_gt : (S.brauerPosBound : ℤ) + (m : ℤ) < q := by rw [hq] at hgt; nlinarith
  rw [xLenSeq_def, hq, Int.mul_ediv_cancel_left q (by omega)]
  refine ⟨by omega, ?_⟩
  rw [Int.toNat_of_nonneg (by omega), ← hq]; ring

/-- Decomposition of `V1 S m` as a union of two arithmetic progressions. -/
theorem V1_eq_union (S : Finset ℕ) (m : ℕ) :
    V1 S m = apFinset (-2 * cVal S m (sMin S)) (sPick S : ℤ) 1 (sMin S) ∪
      apFinset (wBase S m) (sMin S : ℤ) 1 (xLenSeq S m + 1) := rfl

end Papers.arxiv_2607_27059.CaseTwo
