module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Debanjan Dutta, Anish Chakrabarty, Swagatam
   Das, "Chain-of-Thought Shows the Path to a Tree: Realizing Branching Complexity",
   arXiv:2608.11716, https://arxiv.org/abs/2608.11716. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_11716.Prelims
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Standalone ReLU FFN Lemmas (Appendices F–G)

This module formalizes the five single-hidden-layer ReLU feed-forward network (FFN) lemmas from
Appendices F and G of `arXiv:2608.11716`, including a counterexample to the unguarded real-valued
literal statement of Lemma `lem:addwidplus1` (`main.tex:1425-1437`) together with its sharp
repaired version used in `thm:cotwidofpath`.

## Main results

* `exists_ffn_shiftOneHot`: Lemma `lem:shiftonehot` (`main.tex:1062-1109`).
* `exists_ffn_gateMc`: Lemma `lem:mMc` (`main.tex:1111-1175`).
* `exists_ffn_widthUpdate`: Lemma `lem:widsupffn` (`main.tex:1271-1337`).
* `exists_ffn_addOneToSpecificHeight`: Lemma `lem:addonetospecificheight` (`main.tex:1356-1423`).
* `not_exists_continuous_addWidPlusOne`, `not_exists_ffn_addWidPlusOne`: disproof of the unguarded
  real-valued statement of Lemma `lem:addwidplus1` (`main.tex:1425-1437`).
* `exists_ffn_addWidPlusOne`, `exists_ffn_addWidPlusOne_nat`: sharp repaired FFN realization for
  Lemma `lem:addwidplus1` (`main.tex:1425-1476`).
-/

public section

namespace Papers.arxiv_2608_11716

/-! ### Lemma `lem:shiftonehot` (`main.tex:1062-1109`) -/

/-- Right-shift matrix `S_R ∈ ℝ^{d × d}` with `(S_R)_{i, j} = 1` iff `i = j + 1`. -/
def rightShiftMatrix (d : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ if i.val = j.val + 1 then 1 else 0

/-- Left-shift matrix `S_L = S_Rᵀ ∈ ℝ^{d × d}` with `(S_L)_{i, j} = 1` iff `j = i + 1`. -/
def leftShiftMatrix (d : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  (rightShiftMatrix d).transpose

theorem rightShiftMatrix_mulVec_single {d : ℕ} (k : Fin d) (i : Fin d) :
    (rightShiftMatrix d).mulVec (Pi.single k (1 : ℝ)) i =
      if i.val = k.val + 1 then 1 else 0 := by
  simp [rightShiftMatrix, Matrix.mulVec, dotProduct, Pi.single_apply]

theorem leftShiftMatrix_mulVec_single {d : ℕ} (k : Fin d) (i : Fin d) :
    (leftShiftMatrix d).mulVec (Pi.single k (1 : ℝ)) i =
      if k.val = i.val + 1 then 1 else 0 := by
  simp [leftShiftMatrix, rightShiftMatrix, Matrix.mulVec, dotProduct, Pi.single_apply]

theorem rightShiftMatrix_mulVec_nonneg {d : ℕ} {h : Fin d → ℝ} (hh : ∀ i, 0 ≤ h i) (i : Fin d) :
    0 ≤ (rightShiftMatrix d).mulVec h i := by
  simp only [rightShiftMatrix, Matrix.mulVec, dotProduct, Matrix.of_apply]
  apply Finset.sum_nonneg
  intro j _
  split_ifs
  · simpa using hh j
  · simp

theorem rightShiftMatrix_mulVec_le_one {d : ℕ} {h : Fin d → ℝ} (hh1 : ∀ i, h i ≤ 1)
    (i : Fin d) : (rightShiftMatrix d).mulVec h i ≤ 1 := by
  simp only [rightShiftMatrix, Matrix.mulVec, dotProduct, Matrix.of_apply]
  by_cases hi : 0 < i.val
  · let j₀ : Fin d := ⟨i.val - 1, by omega⟩
    have hsum :
        (∑ j : Fin d, (if i.val = j.val + 1 then (1 : ℝ) else 0) * h j) = h j₀ := by
      rw [Finset.sum_eq_single j₀]
      · have hj₀ : i.val = j₀.val + 1 := by dsimp [j₀]; omega
        simp [hj₀]
      · intro j _ hjne
        have hne : i.val ≠ j.val + 1 := by
          intro hEq; apply hjne; ext; dsimp [j₀]; omega
        simp [hne]
      · intro hmem; exact absurd (Finset.mem_univ j₀) hmem
    rw [hsum]
    exact hh1 j₀
  · have hi0 : i.val = 0 := Nat.eq_zero_of_not_pos hi
    have hsum :
        (∑ j : Fin d, (if i.val = j.val + 1 then (1 : ℝ) else 0) * h j) = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      simp [hi0]
    rw [hsum]
    norm_num

theorem leftShiftMatrix_mulVec_nonneg {d : ℕ} {h : Fin d → ℝ} (hh : ∀ i, 0 ≤ h i) (i : Fin d) :
    0 ≤ (leftShiftMatrix d).mulVec h i := by
  simp only [leftShiftMatrix, rightShiftMatrix, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    Matrix.of_apply]
  apply Finset.sum_nonneg
  intro j _
  split_ifs
  · simpa using hh j
  · simp

theorem leftShiftMatrix_mulVec_le_one {d : ℕ} {h : Fin d → ℝ} (hh1 : ∀ i, h i ≤ 1)
    (i : Fin d) : (leftShiftMatrix d).mulVec h i ≤ 1 := by
  simp only [leftShiftMatrix, rightShiftMatrix, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    Matrix.of_apply]
  by_cases hi : i.val + 1 < d
  · let j₀ : Fin d := ⟨i.val + 1, hi⟩
    have hsum :
        (∑ j : Fin d, (if j.val = i.val + 1 then (1 : ℝ) else 0) * h j) = h j₀ := by
      rw [Finset.sum_eq_single j₀]
      · simp [j₀]
      · intro j _ hjne
        have hne : j.val ≠ i.val + 1 := by
          intro hEq; apply hjne; ext; simpa [j₀] using hEq
        simp [hne]
      · intro hmem; exact absurd (Finset.mem_univ j₀) hmem
    rw [hsum]
    exact hh1 j₀
  · have hsum :
        (∑ j : Fin d, (if j.val = i.val + 1 then (1 : ℝ) else 0) * h j) = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      have hne : j.val ≠ i.val + 1 := by omega
      simp [hne]
    rw [hsum]
    norm_num

/-- Explicit ReLU FFN realizing Lemma `lem:shiftonehot` (`main.tex:1062-1109`) with hidden
dimension `3d + 2` on `[m ‖ h ‖ 0_d] ∈ ℝ^{2d + 1}`. -/
noncomputable def shiftOneHotFFN (d : ℕ) : ReLUFFN (1 + d + d) (2 + d + d + d) (1 + d + d) where
  W1 := Matrix.of fun row col ↦
    if row.val = 0 then
      if col.val = 0 then 1 else 0
    else if row.val = 1 then
      if col.val = 0 then -1 else 0
    else if row.val < 2 + d then
      if col.val = 1 + (row.val - 2) then 1 else 0
    else if row.val < 2 + d + d then
      let idx := row.val - (2 + d)
      if col.val = 0 then (1 / 2 : ℝ)
      else if 1 ≤ col.val ∧ col.val < 1 + d then
        if idx = (col.val - 1) + 1 then 1 else 0
      else 0
    else
      let idx := row.val - (2 + d + d)
      if col.val = 0 then -(1 / 2 : ℝ)
      else if 1 ≤ col.val ∧ col.val < 1 + d then
        if (col.val - 1) = idx + 1 then 1 else 0
      else 0
  b1 := fun row ↦
    if row.val < 2 + d then 0 else -(1 / 2 : ℝ)
  W2 := Matrix.of fun out hid ↦
    if out.val = 0 then
      if hid.val = 0 then 1 else if hid.val = 1 then -1 else 0
    else if out.val < 1 + d then
      if hid.val = 2 + (out.val - 1) then 1 else 0
    else
      let idx := out.val - (1 + d)
      if hid.val = 2 + d + idx then 1
      else if hid.val = 2 + d + d + idx then 1
      else 0
  b2 := 0

/-- Pack `[m ‖ h ‖ r]` into `Fin (1 + d + d) → ℝ`. -/
def packShiftVec {d : ℕ} (m : ℝ) (h r : Fin d → ℝ) : Fin (1 + d + d) → ℝ :=
  fun i ↦
    if h0 : i.val = 0 then m
    else if h1 : i.val < 1 + d then h ⟨i.val - 1, by omega⟩
    else r ⟨i.val - (1 + d), by omega⟩

/-- Lemma `lem:shiftonehot` (`main.tex:1062-1109`): for any `d` (in particular `d ≥ 2`), a single
hidden-layer ReLU FFN of hidden dimension `3d + 2` maps `[m ‖ h ‖ 0_d]` to `[m ‖ h ‖ h']`, where
`h'` is the zero-padded right-shift `S_R h` if `m = +1` and left-shift `S_L h` if `m = -1`. -/
theorem exists_ffn_shiftOneHot (d : ℕ) :
    ∃ net : ReLUFFN (1 + d + d) (2 + d + d + d) (1 + d + d),
      ∀ (m : ℝ) (h : Fin d → ℝ),
        (m = 1 ∨ m = -1) → (∀ i, 0 ≤ h i ∧ h i ≤ 1) →
        net.eval (packShiftVec m h 0) =
          packShiftVec m h (if m = 1 then (rightShiftMatrix d).mulVec h
            else (leftShiftMatrix d).mulVec h) := by
  refine ⟨shiftOneHotFFN d, fun m h hm hh ↦ ?_⟩
  set v := packShiftVec m h 0
  set z := (shiftOneHotFFN d).W1.mulVec v + (shiftOneHotFFN d).b1
  have hv0 : ∀ (i : Fin (1 + d + d)), i.val = 0 → v i = m := fun i hi ↦ by
    simp [v, packShiftVec, hi]
  have hvh : ∀ j : Fin d, v ⟨1 + j.val, by omega⟩ = h j := fun j ↦ by
    have h2 : 1 + j.val < 1 + d := by omega
    simp [v, packShiftVec, h2]
  have hhid0 : z ⟨0, by omega⟩ = m := by
    simp only [z, Pi.add_apply, Matrix.mulVec, dotProduct, shiftOneHotFFN, Matrix.of_apply,
      show (0 : ℕ) < 2 + d by omega, ↓reduceIte, add_zero]
    rw [Finset.sum_eq_single ⟨0, by omega⟩]
    · simp only [↓reduceIte, one_mul]
      exact hv0 ⟨0, by omega⟩ rfl
    · intro j _ hj; have hj0 : j.val ≠ 0 := fun h0 ↦ hj (Fin.ext h0); simp [hj0]
    · intro hc; exact absurd (Finset.mem_univ _) hc
  have hhid1 : z ⟨1, by omega⟩ = -m := by
    simp only [z, Pi.add_apply, Matrix.mulVec, dotProduct, shiftOneHotFFN, Matrix.of_apply,
      show (1 : ℕ) ≠ 0 by omega, show (1 : ℕ) < 2 + d by omega, ↓reduceIte, add_zero]
    rw [Finset.sum_eq_single ⟨0, by omega⟩]
    · simp only [↓reduceIte, neg_mul, one_mul]
      rw [hv0 ⟨0, by omega⟩ rfl]
    · intro j _ hj; have hj0 : j.val ≠ 0 := fun h0 ↦ hj (Fin.ext h0); simp [hj0]
    · intro hc; exact absurd (Finset.mem_univ _) hc
  have hhid_h : ∀ j : Fin d, z ⟨2 + j.val, by omega⟩ = h j := by
    intro j
    simp only [z, Pi.add_apply, Matrix.mulVec, dotProduct, shiftOneHotFFN, Matrix.of_apply]
    have h0 : 2 + j.val ≠ 0 := by omega
    have h1 : 2 + j.val ≠ 1 := by omega
    have hlt : 2 + j.val < 2 + d := by omega
    simp only [h0, h1, hlt, ↓reduceIte, add_zero, Nat.add_sub_cancel_left]
    rw [Finset.sum_eq_single ⟨1 + j.val, by omega⟩]
    · simp [hvh j]
    · intro col _ hne
      have hc : col.val ≠ 1 + j.val := fun hEq ↦ hne (Fin.ext hEq)
      simp [hc]
    · intro hc; exact absurd (Finset.mem_univ _) hc
  have hhid_r : ∀ j : Fin d,
      z ⟨2 + d + j.val, by omega⟩ =
        (1 / 2 : ℝ) * m + (rightShiftMatrix d).mulVec h j - (1 / 2 : ℝ) := by
    intro j
    simp only [z, Pi.add_apply, Matrix.mulVec, dotProduct, shiftOneHotFFN, Matrix.of_apply,
      rightShiftMatrix]
    have hge1 : ¬ (2 + d + j.val = 0) := by omega
    have hge2 : ¬ (2 + d + j.val = 1) := by omega
    have hge3 : ¬ (2 + d + j.val < 2 + d) := by omega
    have hlt4 : 2 + d + j.val < 2 + d + d := by omega
    simp only [hge1, hge2, hge3, hlt4, ↓reduceIte, Nat.add_sub_cancel_left]
    rw [Fin.sum_univ_add (a := 1 + d) (b := d)]
    have htail : (∑ col : Fin d,
        (if (Fin.natAdd (1 + d) col).val = 0 then (1 / 2 : ℝ)
         else if 1 ≤ (Fin.natAdd (1 + d) col).val ∧ (Fin.natAdd (1 + d) col).val < 1 + d then
           if j.val = (Fin.natAdd (1 + d) col).val - 1 + 1 then 1 else 0
         else 0) * v (Fin.natAdd (1 + d) col)) = 0 := by
      apply Finset.sum_eq_zero
      intro col _
      have h1 : (Fin.natAdd (1 + d) col).val ≠ 0 := by simp
      have h2 : ¬ (1 ≤ (Fin.natAdd (1 + d) col).val ∧ (Fin.natAdd (1 + d) col).val < 1 + d) := by
        simp
      simp only [h1, h2, ↓reduceIte, zero_mul]
    rw [htail, add_zero, Fin.sum_univ_add (a := 1) (b := d)]
    have hhead : (∑ col : Fin 1,
        (if (Fin.castAdd d (Fin.castAdd d col)).val = 0 then (1 / 2 : ℝ)
         else if 1 ≤ (Fin.castAdd d (Fin.castAdd d col)).val ∧
             (Fin.castAdd d (Fin.castAdd d col)).val < 1 + d then
           if j.val = (Fin.castAdd d (Fin.castAdd d col)).val - 1 + 1 then 1 else 0
         else 0) * v (Fin.castAdd d (Fin.castAdd d col))) = (1 / 2 : ℝ) * m := by
      rw [Fin.sum_univ_one]
      have h0val : (Fin.castAdd d (Fin.castAdd d (0 : Fin 1))).val = 0 := rfl
      rw [hv0 _ h0val]
      simp only [h0val, ↓reduceIte]
    rw [hhead]
    have hmid : (∑ col : Fin d,
        (if (Fin.castAdd d (Fin.natAdd 1 col)).val = 0 then (1 / 2 : ℝ)
         else if 1 ≤ (Fin.castAdd d (Fin.natAdd 1 col)).val ∧
             (Fin.castAdd d (Fin.natAdd 1 col)).val < 1 + d then
           if j.val = (Fin.castAdd d (Fin.natAdd 1 col)).val - 1 + 1 then 1 else 0
         else 0) * v (Fin.castAdd d (Fin.natAdd 1 col))) =
        ∑ col : Fin d, (if j.val = col.val + 1 then (1 : ℝ) else 0) * h col := by
      apply Finset.sum_congr rfl
      intro col _
      have h1 : (Fin.castAdd d (Fin.natAdd 1 col)).val ≠ 0 := by simp
      have h2 : 1 ≤ (Fin.castAdd d (Fin.natAdd 1 col)).val ∧
          (Fin.castAdd d (Fin.natAdd 1 col)).val < 1 + d := by simp
      have h3 : (Fin.castAdd d (Fin.natAdd 1 col)).val - 1 = col.val := by simp
      have h4 : v (Fin.castAdd d (Fin.natAdd 1 col)) = h col := by
        have hEq : Fin.castAdd d (Fin.natAdd 1 col) = ⟨1 + col.val, by omega⟩ := by
          ext; simp
        rw [hEq, hvh col]
      simp only [h1, h2, h3, h4, and_self, ↓reduceIte]
    rw [hmid]
    ring
  have hhid_l : ∀ j : Fin d,
      z ⟨2 + d + d + j.val, by omega⟩ =
        -(1 / 2 : ℝ) * m + (leftShiftMatrix d).mulVec h j - (1 / 2 : ℝ) := by
    intro j
    simp only [z, Pi.add_apply, Matrix.mulVec, dotProduct, shiftOneHotFFN, Matrix.of_apply,
      leftShiftMatrix, rightShiftMatrix, Matrix.transpose_apply]
    have hge1 : ¬ (2 + d + d + j.val = 0) := by omega
    have hge2 : ¬ (2 + d + d + j.val = 1) := by omega
    have hge3 : ¬ (2 + d + d + j.val < 2 + d) := by omega
    have hge4 : ¬ (2 + d + d + j.val < 2 + d + d) := by omega
    simp only [hge1, hge2, hge3, hge4, ↓reduceIte, Nat.add_sub_cancel_left]
    rw [Fin.sum_univ_add (a := 1 + d) (b := d)]
    have htail : (∑ col : Fin d,
        (if (Fin.natAdd (1 + d) col).val = 0 then -(1 / 2 : ℝ)
         else if 1 ≤ (Fin.natAdd (1 + d) col).val ∧ (Fin.natAdd (1 + d) col).val < 1 + d then
           if (Fin.natAdd (1 + d) col).val - 1 = j.val + 1 then 1 else 0
         else 0) * v (Fin.natAdd (1 + d) col)) = 0 := by
      apply Finset.sum_eq_zero
      intro col _
      have h1 : (Fin.natAdd (1 + d) col).val ≠ 0 := by simp
      have h2 : ¬ (1 ≤ (Fin.natAdd (1 + d) col).val ∧ (Fin.natAdd (1 + d) col).val < 1 + d) := by
        simp
      simp only [h1, h2, ↓reduceIte, zero_mul]
    rw [htail, add_zero, Fin.sum_univ_add (a := 1) (b := d)]
    have hhead : (∑ col : Fin 1,
        (if (Fin.castAdd d (Fin.castAdd d col)).val = 0 then -(1 / 2 : ℝ)
         else if 1 ≤ (Fin.castAdd d (Fin.castAdd d col)).val ∧
             (Fin.castAdd d (Fin.castAdd d col)).val < 1 + d then
           if (Fin.castAdd d (Fin.castAdd d col)).val - 1 = j.val + 1 then 1 else 0
         else 0) * v (Fin.castAdd d (Fin.castAdd d col))) = -(1 / 2 : ℝ) * m := by
      rw [Fin.sum_univ_one]
      have h0val : (Fin.castAdd d (Fin.castAdd d (0 : Fin 1))).val = 0 := rfl
      rw [hv0 _ h0val]
      simp only [h0val, ↓reduceIte]
    rw [hhead]
    have hmid : (∑ col : Fin d,
        (if (Fin.castAdd d (Fin.natAdd 1 col)).val = 0 then -(1 / 2 : ℝ)
         else if 1 ≤ (Fin.castAdd d (Fin.natAdd 1 col)).val ∧
             (Fin.castAdd d (Fin.natAdd 1 col)).val < 1 + d then
           if (Fin.castAdd d (Fin.natAdd 1 col)).val - 1 = j.val + 1 then 1 else 0
         else 0) * v (Fin.castAdd d (Fin.natAdd 1 col))) =
        ∑ col : Fin d, (if col.val = j.val + 1 then (1 : ℝ) else 0) * h col := by
      apply Finset.sum_congr rfl
      intro col _
      have h1 : (Fin.castAdd d (Fin.natAdd 1 col)).val ≠ 0 := by simp
      have h2 : 1 ≤ (Fin.castAdd d (Fin.natAdd 1 col)).val ∧
          (Fin.castAdd d (Fin.natAdd 1 col)).val < 1 + d := by simp
      have h3 : (Fin.castAdd d (Fin.natAdd 1 col)).val - 1 = col.val := by simp
      have h4 : v (Fin.castAdd d (Fin.natAdd 1 col)) = h col := by
        have hEq : Fin.castAdd d (Fin.natAdd 1 col) = ⟨1 + col.val, by omega⟩ := by
          ext; simp
        rw [hEq, hvh col]
      simp only [h1, h2, h3, h4, and_self, ↓reduceIte]
    rw [hmid]
    ring
  ext out
  rw [ReLUFFN.eval_eq]
  change ((shiftOneHotFFN d).W2.mulVec (reluVec z) + (shiftOneHotFFN d).b2) out = _
  have hb2 : (shiftOneHotFFN d).b2 out = 0 := rfl
  rw [Pi.add_apply, hb2, add_zero, Matrix.mulVec]
  simp only [dotProduct, reluVec_apply]
  by_cases ho0 : out.val = 0
  · simp only [packShiftVec, ho0, ↓reduceDIte]
    have hW2 : ∀ hid : Fin (2 + d + d + d), (shiftOneHotFFN d).W2 out hid =
        if hid.val = 0 then 1 else if hid.val = 1 then -1 else 0 := fun hid ↦ by
      simp only [shiftOneHotFFN, Matrix.of_apply, ho0, ↓reduceIte]
    simp_rw [hW2]
    have hne01 : (⟨0, by omega⟩ : Fin (2 + d + d + d)) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
    rw [Finset.sum_eq_add ⟨0, by omega⟩ ⟨1, by omega⟩ hne01]
    · simp only [↓reduceIte, one_mul, neg_mul, show (1 : ℕ) ≠ 0 by omega]
      rw [hhid0, hhid1, show relu m + -relu (-m) = relu m - relu (-m) by ring, relu_sub_relu_neg]
    · intro hid _ ⟨h0, h1⟩
      have h0' : hid.val ≠ 0 := fun e ↦ h0 (Fin.ext e)
      have h1' : hid.val ≠ 1 := fun e ↦ h1 (Fin.ext e)
      simp [h0', h1']
    · intro hc; exact absurd (Finset.mem_univ _) hc
    · intro hc; exact absurd (Finset.mem_univ _) hc
  · by_cases ho1 : out.val < 1 + d
    · simp only [packShiftVec, ho0, ho1, ↓reduceDIte]
      have hW2 : ∀ hid : Fin (2 + d + d + d), (shiftOneHotFFN d).W2 out hid =
          if hid.val = 2 + (out.val - 1) then 1 else 0 := fun hid ↦ by
        simp only [shiftOneHotFFN, Matrix.of_apply, ho0, ho1, ↓reduceIte]
      simp_rw [hW2]
      let j : Fin d := ⟨out.val - 1, by omega⟩
      rw [Finset.sum_eq_single ⟨2 + j.val, by omega⟩]
      · simp only [j, ↓reduceIte, one_mul]
        rw [hhid_h ⟨out.val - 1, by omega⟩, relu_of_nonneg (hh ⟨out.val - 1, by omega⟩).1]
      · intro hid _ hne
        have hc : hid.val ≠ 2 + (out.val - 1) := fun e ↦ hne (Fin.ext e)
        simp [hc]
      · intro hc; exact absurd (Finset.mem_univ _) hc
    · simp only [packShiftVec, ho0, ho1, ↓reduceDIte]
      have hW2 : ∀ hid : Fin (2 + d + d + d), (shiftOneHotFFN d).W2 out hid =
          if hid.val = 2 + d + (out.val - (1 + d)) then 1
          else if hid.val = 2 + d + d + (out.val - (1 + d)) then 1 else 0 := fun hid ↦ by
        simp only [shiftOneHotFFN, Matrix.of_apply, ho0, ho1, ↓reduceIte]
      simp_rw [hW2]
      let j : Fin d := ⟨out.val - (1 + d), by omega⟩
      have hne_idx : (⟨2 + d + j.val, by omega⟩ : Fin (2 + d + d + d)) ≠
          ⟨2 + d + d + j.val, by omega⟩ := by
        simp only [ne_eq, Fin.ext_iff]; omega
      rw [Finset.sum_eq_add ⟨2 + d + j.val, by omega⟩ ⟨2 + d + d + j.val, by omega⟩ hne_idx]
      · have hne1 : 2 + d + d + j.val ≠ 2 + d + j.val := by omega
        simp only [j, ↓reduceIte, hne1, one_mul]
        rw [hhid_r ⟨out.val - (1 + d), by omega⟩, hhid_l ⟨out.val - (1 + d), by omega⟩]
        have hr0 := rightShiftMatrix_mulVec_nonneg (fun i ↦ (hh i).1)
          ⟨out.val - (1 + d), by omega⟩
        have hr1 := rightShiftMatrix_mulVec_le_one (fun i ↦ (hh i).2)
          ⟨out.val - (1 + d), by omega⟩
        have hl0 := leftShiftMatrix_mulVec_nonneg (fun i ↦ (hh i).1)
          ⟨out.val - (1 + d), by omega⟩
        have hl1 := leftShiftMatrix_mulVec_le_one (fun i ↦ (hh i).2)
          ⟨out.val - (1 + d), by omega⟩
        rcases hm with rfl | rfl
        · simp only [↓reduceIte]
          have h1 : (1 / 2 : ℝ) * 1 +
              (rightShiftMatrix d).mulVec h ⟨out.val - (1 + d), by omega⟩ - 1 / 2 =
              (rightShiftMatrix d).mulVec h ⟨out.val - (1 + d), by omega⟩ := by ring
          have h2 : -(1 / 2 : ℝ) * 1 +
              (leftShiftMatrix d).mulVec h ⟨out.val - (1 + d), by omega⟩ - 1 / 2 ≤ 0 := by
            linarith
          rw [h1, relu_of_nonneg hr0, relu_of_nonpos h2, add_zero]
        · simp only [show (-1 : ℝ) ≠ 1 by norm_num, ↓reduceIte]
          have h1 : (1 / 2 : ℝ) * (-1) +
              (rightShiftMatrix d).mulVec h ⟨out.val - (1 + d), by omega⟩ - 1 / 2 ≤ 0 := by
            linarith
          have h2 : -(1 / 2 : ℝ) * (-1) +
              (leftShiftMatrix d).mulVec h ⟨out.val - (1 + d), by omega⟩ - 1 / 2 =
              (leftShiftMatrix d).mulVec h ⟨out.val - (1 + d), by omega⟩ := by ring
          rw [relu_of_nonpos h1, h2, relu_of_nonneg hl0, zero_add]
      · intro hid _ ⟨h1, h2⟩
        have h1' : hid.val ≠ 2 + d + (out.val - (1 + d)) := fun e ↦ h1 (Fin.ext e)
        have h2' : hid.val ≠ 2 + d + d + (out.val - (1 + d)) := fun e ↦ h2 (Fin.ext e)
        simp [h1', h2']
      · intro hc; exact absurd (Finset.mem_univ _) hc
      · intro hc; exact absurd (Finset.mem_univ _) hc

/-! ### Lemma `lem:mMc` (`main.tex:1111-1175`) -/

/-- Scalar gating function of Lemma `lem:mMc` (`main.tex:1125`):
`g(m, x) = ReLU(x) - ReLU(x + (λ/2) m - λ/2)`. -/
noncomputable def gateMcScalar (lam m x : ℝ) : ℝ :=
  relu x - relu (x + (lam / 2) * m - lam / 2)

theorem gateMcScalar_eq {lam m x : ℝ} (hm : m = 1 ∨ m = -1) (hx0 : 0 ≤ x) (hxlam : x ≤ lam) :
    gateMcScalar lam m x = if m = 1 then 0 else x := by
  unfold gateMcScalar
  rcases hm with rfl | rfl
  · simp
  · have hne : (-1 : ℝ) ≠ 1 := by norm_num
    have hle : x + lam / 2 * (-1) - lam / 2 ≤ 0 := by linarith
    rw [ite_eq_right hne, relu_of_nonneg hx0, relu_of_nonpos hle, sub_zero]

/-- Explicit ReLU FFN realizing Lemma `lem:mMc` (`main.tex:1111-1175`) with hidden dimension 6. -/
noncomputable def gateMcFFN (lam : ℝ) : ReLUFFN 3 6 3 where
  W1 := Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 0 => 1
    | 1, 0 => -1
    | 2, 1 => 1
    | 3, 0 => lam / 2
    | 3, 1 => 1
    | 4, 2 => 1
    | 5, 0 => lam / 2
    | 5, 2 => 1
    | _, _ => 0
  b1 := fun i ↦
    match i.val with
    | 3 => -(lam / 2)
    | 5 => -(lam / 2)
    | _ => 0
  W2 := Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 0 => 1
    | 0, 1 => -1
    | 1, 2 => 1
    | 1, 3 => -1
    | 2, 4 => 1
    | 2, 5 => -1
    | _, _ => 0
  b2 := 0

/-- Lemma `lem:mMc` (`main.tex:1111-1175`): for any `λ` (automatically `λ ≥ 0` on nonempty
`[0, λ]`), there is a single hidden-layer ReLU FFN mapping `[m, M, c] ∈ {-1, 1} × [0, λ] × [0, λ]`
to `[1, 0, 0]` when `m = 1` and `[-1, M, c]` when `m = -1`. -/
theorem exists_ffn_gateMc (lam : ℝ) :
    ∃ net : ReLUFFN 3 6 3,
      ∀ (m M c : ℝ), (m = 1 ∨ m = -1) → 0 ≤ M → M ≤ lam → 0 ≤ c → c ≤ lam →
        net.eval ![m, M, c] =
          if m = 1 then ![1, 0, 0] else ![-1, M, c] := by
  refine ⟨gateMcFFN lam, fun m M c hm hM0 hMl hc0 hcl ↦ ?_⟩
  ext i
  fin_cases i
  · simp only [ReLUFFN.eval_eq, gateMcFFN, Matrix.mulVec, dotProduct, Fin.sum_univ_six,
      Fin.sum_univ_three, Matrix.of_apply, Pi.add_apply, Pi.zero_apply, reluVec_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    norm_num
    rw [show relu m + -relu (-m) = relu m - relu (-m) by ring, relu_sub_relu_neg]
    rcases hm with rfl | rfl
    · simp
    · simp [show (-1 : ℝ) ≠ 1 by norm_num]
  · simp only [ReLUFFN.eval_eq, gateMcFFN, Matrix.mulVec, dotProduct, Fin.sum_univ_six,
      Fin.sum_univ_three, Matrix.of_apply, Pi.add_apply, Pi.zero_apply, reluVec_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    norm_num
    have hEq : relu M + -relu (lam / 2 * m + M + -(lam / 2)) = gateMcScalar lam m M := by
      unfold gateMcScalar; ring_nf
    rw [hEq, gateMcScalar_eq hm hM0 hMl]
    rcases hm with rfl | rfl
    · simp
    · simp [show (-1 : ℝ) ≠ 1 by norm_num]
  · simp only [ReLUFFN.eval_eq, gateMcFFN, Matrix.mulVec, dotProduct, Fin.sum_univ_six,
      Fin.sum_univ_three, Matrix.of_apply, Pi.add_apply, Pi.zero_apply, reluVec_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    norm_num
    have hEq : relu c + -relu (lam / 2 * m + c + -(lam / 2)) = gateMcScalar lam m c := by
      unfold gateMcScalar; ring_nf
    rw [hEq, gateMcScalar_eq hm hc0 hcl]
    rcases hm with rfl | rfl
    · simp
    · simp [show (-1 : ℝ) ≠ 1 by norm_num]

/-! ### Lemma `lem:widsupffn` (`main.tex:1271-1337`) -/

/-- Explicit hidden-dim-4 ReLU FFN realizing Lemma `lem:widsupffn` (`main.tex:1271-1337`). -/
def widthUpdateFFN (lam : ℝ) : ReLUFFN 3 4 3 where
  W1 := Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 0 => 1
    | 1, 0 => -lam
    | 1, 1 => 1
    | 2, 2 => 1
    | 3, 0 => -lam
    | 3, 1 => 1
    | 3, 2 => -1
    | _, _ => 0
  b1 := ![0, 0, 0, 1]
  W2 := Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 0 => 1
    | 1, 1 => 1
    | 2, 2 => 1
    | 2, 3 => 1
    | _, _ => 0
  b2 := ![0, 1, 0]

/-- Lemma `lem:widsupffn` (`main.tex:1271-1337`): a single hidden-layer ReLU FFN of hidden
dimension 4 computes the width update `[v₁, v₂, v₃] ↦ [0, v₂ + 1, max(v₃, v₂ + 1)]` when
`v₁ = 0` and `[1, 1, max(v₃, 1)]` when `v₁ = 1`, for `v₂, v₃ ≥ 1` with `v₂ ≤ λ`. -/
theorem exists_ffn_widthUpdate (lam : ℝ) :
    ∃ net : ReLUFFN 3 4 3,
      ∀ (v₁ v₂ v₃ : ℝ), (v₁ = 0 ∨ v₁ = 1) → 1 ≤ v₂ → v₂ ≤ lam → 1 ≤ v₃ →
        net.eval ![v₁, v₂, v₃] =
          if v₁ = 0 then ![0, v₂ + 1, max v₃ (v₂ + 1)] else ![1, 1, max v₃ 1] := by
  refine ⟨widthUpdateFFN lam, fun v₁ v₂ v₃ hv1 hv2 hv2l hv3 ↦ ?_⟩
  ext i
  fin_cases i
  · simp only [ReLUFFN.eval_eq, widthUpdateFFN, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
      Fin.sum_univ_three, Matrix.of_apply, Pi.add_apply, reluVec_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    norm_num
    rcases hv1 with rfl | rfl <;> simp [relu_of_nonneg]
  · simp only [ReLUFFN.eval_eq, widthUpdateFFN, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
      Fin.sum_univ_three, Matrix.of_apply, Pi.add_apply, reluVec_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    norm_num
    rcases hv1 with rfl | rfl
    · simp [relu_of_nonneg (show 0 ≤ v₂ by linarith)]
    · simp [relu_of_nonpos (show -lam + v₂ ≤ 0 by linarith)]
  · simp only [ReLUFFN.eval_eq, widthUpdateFFN, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
      Fin.sum_univ_three, Matrix.of_apply, Pi.add_apply, reluVec_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    norm_num
    rcases hv1 with rfl | rfl
    · simp only [↓reduceIte, mul_zero, neg_zero, zero_add]
      change relu v₃ + relu (v₂ + -v₃ + 1) = max v₃ (v₂ + 1)
      rw [relu_of_nonneg (show 0 ≤ v₃ by linarith)]
      rcases le_total v₃ (v₂ + 1) with h | h
      · rw [relu_of_nonneg (by linarith), max_eq_right h]; ring
      · rw [relu_of_nonpos (by linarith), max_eq_left h]; ring
    · simp only [one_ne_zero, ↓reduceIte, mul_one]
      change relu v₃ + relu (-lam + v₂ + -v₃ + 1) = max v₃ 1
      rw [relu_of_nonneg (show 0 ≤ v₃ by linarith),
        relu_of_nonpos (show -lam + v₂ + -v₃ + 1 ≤ 0 by linarith), add_zero, max_eq_left hv3]

/-! ### Lemma `lem:addonetospecificheight` (`main.tex:1356-1423`) -/

/-- Pack `[m ‖ h ‖ p₁ ‖ ... ‖ p_H]` into `Fin (2 + H) → ℝ`. -/
def packHeightCounts {H : ℕ} (m h : ℝ) (p : Fin H → ℝ) : Fin (2 + H) → ℝ :=
  fun i ↦
    if h0 : i.val = 0 then m
    else if h1 : i.val = 1 then h
    else p ⟨i.val - 2, by omega⟩

/-- Explicit ReLU FFN realizing Lemma `lem:addonetospecificheight` (`main.tex:1356-1423`) with
hidden dimension `4 * H` (and zero biases). -/
def addOneToHeightFFN (H : ℕ) : ReLUFFN (2 + H) (3 + H + 3 * (H - 1)) (2 + H) where
  W1 := Matrix.of fun row col ↦
    if row.val = 0 then
      if col.val = 0 then 1 else 0
    else if row.val = 1 then
      if col.val = 0 then -1 else 0
    else if row.val = 2 then
      if col.val = 1 then 1 else 0
    else if row.val < 3 + H then
      if col.val = 2 + (row.val - 3) then 1 else 0
    else
      let rem := row.val - (3 + H)
      let k : ℕ := rem / 3 + 1
      let r : ℕ := rem % 3
      if col.val = 0 then
        if r = 0 then -((k - 1 : ℕ) : ℝ)
        else if r = 1 then -(k : ℝ)
        else -((k + 1 : ℕ) : ℝ)
      else if col.val = 1 then 1
      else 0
  b1 := 0
  W2 := Matrix.of fun out hid ↦
    if out.val = 0 then
      if hid.val = 0 then 1 else if hid.val = 1 then -1 else 0
    else if out.val = 1 then
      if hid.val = 0 then 1 else if hid.val = 1 then -1 else if hid.val = 2 then 1 else 0
    else if out.val = 2 then
      if hid.val = 3 then 1 else 0
    else
      let idx := out.val - 2
      if hid.val = 3 + idx then 1
      else if hid.val = 3 + H + 3 * (idx - 1) then 1
      else if hid.val = 3 + H + 3 * (idx - 1) + 1 then -2
      else if hid.val = 3 + H + 3 * (idx - 1) + 2 then 1
      else 0
  b2 := 0

/-- Lemma `lem:addonetospecificheight` (`main.tex:1356-1423`): for `1 ≤ h < H` (integer),
`p_i ≥ 0`, and `m ∈ {-1, 1}`, a bias-free single-hidden-layer ReLU FFN maps `[m ‖ h ‖ p]` to
`[m ‖ h + 1 ‖ p + e_h]` when `m = 1` (incrementing 0-based coordinate `h`, i.e., 1-based `p_{h+1}`)
and `[m ‖ h - 1 ‖ p]` when `m = -1`. -/
theorem exists_ffn_addOneToSpecificHeight (H : ℕ) :
    ∃ net : ReLUFFN (2 + H) (3 + H + 3 * (H - 1)) (2 + H),
      ∀ (m : ℝ) (h : ℕ), 1 ≤ h → h < H → ∀ (p : Fin H → ℝ),
        (m = 1 ∨ m = -1) → (∀ i, 0 ≤ p i) →
        net.eval (packHeightCounts m (h : ℝ) p) =
          if m = 1 then
            packHeightCounts m ((h : ℝ) + 1)
              (fun i ↦ p i + if i.val = h then 1 else 0)
          else
            packHeightCounts m ((h : ℝ) - 1) p := by
  refine ⟨addOneToHeightFFN H, fun m h hh1 hhH p hm hp ↦ ?_⟩
  set v := packHeightCounts m (h : ℝ) p
  set z := (addOneToHeightFFN H).W1.mulVec v
  have hv0 : ∀ i : Fin (2 + H), i.val = 0 → v i = m := fun i hi ↦ by
    simp [v, packHeightCounts, hi]
  have hv1 : ∀ i : Fin (2 + H), i.val = 1 → v i = (h : ℝ) := fun i hi ↦ by
    simp [v, packHeightCounts, hi]
  have hvp : ∀ i : Fin H, v ⟨2 + i.val, by omega⟩ = p i := fun i ↦ by
    have h1 : 2 + i.val ≠ 1 := by omega
    simp [v, packHeightCounts, h1]
  have hhid0 : z ⟨0, by omega⟩ = m := by
    simp only [z, Matrix.mulVec, dotProduct, addOneToHeightFFN, Matrix.of_apply, ↓reduceIte]
    rw [Finset.sum_eq_single ⟨0, by omega⟩]
    · simp only [↓reduceIte, one_mul]; exact hv0 ⟨0, by omega⟩ rfl
    · intro col _ hne; have hc : col.val ≠ 0 := fun e ↦ hne (Fin.ext e); simp [hc]
    · intro hc; exact absurd (Finset.mem_univ _) hc
  have hhid1 : z ⟨1, by omega⟩ = -m := by
    simp only [z, Matrix.mulVec, dotProduct, addOneToHeightFFN, Matrix.of_apply,
      show (1 : ℕ) ≠ 0 by omega, ↓reduceIte]
    rw [Finset.sum_eq_single ⟨0, by omega⟩]
    · simp only [↓reduceIte, neg_mul, one_mul]; rw [hv0 ⟨0, by omega⟩ rfl]
    · intro col _ hne; have hc : col.val ≠ 0 := fun e ↦ hne (Fin.ext e); simp [hc]
    · intro hc; exact absurd (Finset.mem_univ _) hc
  have hhid2 : z ⟨2, by omega⟩ = (h : ℝ) := by
    simp only [z, Matrix.mulVec, dotProduct, addOneToHeightFFN, Matrix.of_apply,
      show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, ↓reduceIte]
    rw [Finset.sum_eq_single ⟨1, by omega⟩]
    · simp only [↓reduceIte, one_mul]; exact hv1 ⟨1, by omega⟩ rfl
    · intro col _ hne; have hc : col.val ≠ 1 := fun e ↦ hne (Fin.ext e); simp [hc]
    · intro hc; exact absurd (Finset.mem_univ _) hc
  have hhid_p : ∀ i : Fin H, z ⟨3 + i.val, by omega⟩ = p i := by
    intro i
    simp only [z, Matrix.mulVec, dotProduct, addOneToHeightFFN, Matrix.of_apply]
    have h0 : 3 + i.val ≠ 0 := by omega
    have h1 : 3 + i.val ≠ 1 := by omega
    have h2 : 3 + i.val ≠ 2 := by omega
    have hlt : 3 + i.val < 3 + H := by omega
    simp only [h0, h1, h2, hlt, ↓reduceIte, Nat.add_sub_cancel_left]
    rw [Finset.sum_eq_single ⟨2 + i.val, by omega⟩]
    · simp [hvp i]
    · intro col _ hne
      have hc : col.val ≠ 2 + i.val := fun e ↦ hne (Fin.ext e)
      simp [hc]
    · intro hc; exact absurd (Finset.mem_univ _) hc
  have hhid_pls : ∀ (k : ℕ) (hk1 : 1 ≤ k) (hkH : k < H) (r : ℕ) (hr : r < 3),
      z ⟨3 + H + 3 * (k - 1) + r, by omega⟩ =
        (if r = 0 then -((k - 1 : ℕ) : ℝ) else if r = 1 then -(k : ℝ) else -((k + 1 : ℕ) : ℝ)) *
          m + (h : ℝ) := by
    intro k hk1 hkH r hr
    simp only [z, Matrix.mulVec, dotProduct, addOneToHeightFFN, Matrix.of_apply]
    have hrow_ge : ¬ (3 + H + 3 * (k - 1) + r < 3 + H) := by omega
    have hrow0 : ¬ (3 + H + 3 * (k - 1) + r = 0) := by omega
    have hrow1 : ¬ (3 + H + 3 * (k - 1) + r = 1) := by omega
    have hrow2 : ¬ (3 + H + 3 * (k - 1) + r = 2) := by omega
    have hdiv : (3 + H + 3 * (k - 1) + r - (3 + H)) / 3 + 1 = k := by omega
    have hmod : (3 + H + 3 * (k - 1) + r - (3 + H)) % 3 = r := by omega
    simp only [hrow0, hrow1, hrow2, hrow_ge, ↓reduceIte, hdiv, hmod]
    have hne01 : (⟨0, by omega⟩ : Fin (2 + H)) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
    rw [Finset.sum_eq_add ⟨0, by omega⟩ ⟨1, by omega⟩ hne01]
    · simp only [↓reduceIte, show (1 : ℕ) ≠ 0 by omega, one_mul]
      rw [hv0 ⟨0, by omega⟩ rfl, hv1 ⟨1, by omega⟩ rfl]
    · intro col _ ⟨h0, h1⟩
      have h0' : col.val ≠ 0 := fun e ↦ h0 (Fin.ext e)
      have h1' : col.val ≠ 1 := fun e ↦ h1 (Fin.ext e)
      simp [h0', h1']
    · intro hc; exact absurd (Finset.mem_univ _) hc
    · intro hc; exact absurd (Finset.mem_univ _) hc
  ext out
  rw [ReLUFFN.eval_eq]
  change ((addOneToHeightFFN H).W2.mulVec (reluVec (z + (addOneToHeightFFN H).b1)) +
    (addOneToHeightFFN H).b2) out = _
  have hb1 : (addOneToHeightFFN H).b1 = 0 := rfl
  have hb2 : (addOneToHeightFFN H).b2 = 0 := rfl
  rw [hb1, hb2, add_zero, add_zero, Matrix.mulVec]
  simp only [dotProduct, reluVec_apply]
  by_cases ho0 : out.val = 0
  · have hW2 : ∀ hid : Fin (3 + H + 3 * (H - 1)), (addOneToHeightFFN H).W2 out hid =
        if hid.val = 0 then 1 else if hid.val = 1 then -1 else 0 := fun hid ↦ by
      simp only [addOneToHeightFFN, Matrix.of_apply, ho0, ↓reduceIte]
    simp_rw [hW2]
    have hne01 : (⟨0, by omega⟩ : Fin (3 + H + 3 * (H - 1))) ≠ ⟨1, by omega⟩ := by
      simp [Fin.ext_iff]
    rw [Finset.sum_eq_add ⟨0, by omega⟩ ⟨1, by omega⟩ hne01]
    · simp only [↓reduceIte, one_mul, neg_mul, show (1 : ℕ) ≠ 0 by omega]
      rw [hhid0, hhid1, show relu m + -relu (-m) = relu m - relu (-m) by ring, relu_sub_relu_neg]
      rcases hm with rfl | rfl
      · simp [packHeightCounts, ho0]
      · simp [show (-1 : ℝ) ≠ 1 by norm_num, packHeightCounts, ho0]
    · intro hid _ ⟨h0, h1⟩
      have h0' : hid.val ≠ 0 := fun e ↦ h0 (Fin.ext e)
      have h1' : hid.val ≠ 1 := fun e ↦ h1 (Fin.ext e)
      simp [h0', h1']
    · intro hc; exact absurd (Finset.mem_univ _) hc
    · intro hc; exact absurd (Finset.mem_univ _) hc
  · by_cases ho1 : out.val = 1
    · have hW2 : ∀ hid : Fin (3 + H + 3 * (H - 1)), (addOneToHeightFFN H).W2 out hid =
          if hid.val = 0 then 1 else if hid.val = 1 then -1
          else if hid.val = 2 then 1 else 0 := fun hid ↦ by
        simp only [addOneToHeightFFN, Matrix.of_apply, ho1, show (1 : ℕ) ≠ 0 by omega, ↓reduceIte]
      simp_rw [hW2]
      let s : Finset (Fin (3 + H + 3 * (H - 1))) :=
        {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩}
      rw [← Finset.sum_subset (Finset.subset_univ s)]
      · have h01 : (⟨0, by omega⟩ : Fin (3 + H + 3 * (H - 1))) ∉
            ({⟨1, by omega⟩, ⟨2, by omega⟩} : Finset _) := by simp [Fin.ext_iff]
        have h12 : (⟨1, by omega⟩ : Fin (3 + H + 3 * (H - 1))) ≠ ⟨2, by omega⟩ := by
          simp [Fin.ext_iff]
        rw [Finset.sum_insert h01, Finset.sum_pair h12]
        simp only [↓reduceIte, one_mul, neg_mul, show (1 : ℕ) ≠ 0 by omega,
          show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega]
        rw [hhid0, hhid1, hhid2,
          show relu m + (-relu (-m) + relu (h : ℝ)) = (relu m - relu (-m)) + relu (h : ℝ) by ring,
          relu_sub_relu_neg, relu_of_nonneg (Nat.cast_nonneg h)]
        rcases hm with rfl | rfl
        · simp [packHeightCounts, ho1]; ring
        · simp [show (-1 : ℝ) ≠ 1 by norm_num, packHeightCounts, ho1]; ring
      · intro hid _ hnot
        have h0' : hid.val ≠ 0 := fun e ↦ hnot (by simp [s, Fin.ext_iff, e])
        have h1' : hid.val ≠ 1 := fun e ↦ hnot (by simp [s, Fin.ext_iff, e])
        have h2' : hid.val ≠ 2 := fun e ↦ hnot (by simp [s, Fin.ext_iff, e])
        simp [h0', h1', h2']
    · by_cases ho2 : out.val = 2
      · have hW2 : ∀ hid : Fin (3 + H + 3 * (H - 1)), (addOneToHeightFFN H).W2 out hid =
            if hid.val = 3 then 1 else 0 := fun hid ↦ by
          simp only [addOneToHeightFFN, Matrix.of_apply, ho2, show (2 : ℕ) ≠ 0 by omega,
            show (2 : ℕ) ≠ 1 by omega, ↓reduceIte]
        simp_rw [hW2]
        rw [Finset.sum_eq_single ⟨3, by omega⟩]
        · simp only [↓reduceIte, one_mul]
          have h3 : z ⟨3, by omega⟩ = p ⟨0, by omega⟩ := hhid_p ⟨0, by omega⟩
          rw [h3, relu_of_nonneg (hp ⟨0, by omega⟩)]
          rcases hm with rfl | rfl
          · simp [packHeightCounts, ho2, Nat.ne_of_lt hh1]
          · simp [show (-1 : ℝ) ≠ 1 by norm_num, packHeightCounts, ho2]
        · intro hid _ hne
          have hc : hid.val ≠ 3 := fun e ↦ hne (Fin.ext e)
          simp [hc]
        · intro hc; exact absurd (Finset.mem_univ _) hc
      · let idx := out.val - 2
        have hidx1 : 1 ≤ idx := by omega
        have hidxH : idx < H := by omega
        have hW2 : ∀ hid : Fin (3 + H + 3 * (H - 1)), (addOneToHeightFFN H).W2 out hid =
            if hid.val = 3 + idx then 1
            else if hid.val = 3 + H + 3 * (idx - 1) then 1
            else if hid.val = 3 + H + 3 * (idx - 1) + 1 then -2
            else if hid.val = 3 + H + 3 * (idx - 1) + 2 then 1
            else 0 := fun hid ↦ by
          simp only [addOneToHeightFFN, Matrix.of_apply, ho0, ho1, ho2, ↓reduceIte, idx]
        simp_rw [hW2]
        let a0 : Fin (3 + H + 3 * (H - 1)) := ⟨3 + idx, by omega⟩
        let a1 : Fin (3 + H + 3 * (H - 1)) := ⟨3 + H + 3 * (idx - 1), by omega⟩
        let a2 : Fin (3 + H + 3 * (H - 1)) := ⟨3 + H + 3 * (idx - 1) + 1, by omega⟩
        let a3 : Fin (3 + H + 3 * (H - 1)) := ⟨3 + H + 3 * (idx - 1) + 2, by omega⟩
        let s : Finset (Fin (3 + H + 3 * (H - 1))) := {a0, a1, a2, a3}
        have hsum :
            (∑ hid : Fin (3 + H + 3 * (H - 1)),
              (if hid.val = 3 + idx then (1 : ℝ)
               else if hid.val = 3 + H + 3 * (idx - 1) then 1
               else if hid.val = 3 + H + 3 * (idx - 1) + 1 then -2
               else if hid.val = 3 + H + 3 * (idx - 1) + 2 then 1
               else 0) * relu (z hid)) =
            relu (z a0) + relu (z a1) - 2 * relu (z a2) + relu (z a3) := by
          rw [← Finset.sum_subset (Finset.subset_univ s)]
          · have ha0 : a0 ∉ ({a1, a2, a3} : Finset _) := by
              simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, a0, a1, a2, a3]
              omega
            have ha1 : a1 ∉ ({a2, a3} : Finset _) := by
              simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, a1, a2, a3]
              omega
            have ha2 : a2 ≠ a3 := by
              simp only [ne_eq, Fin.ext_iff, a2, a3]; omega
            rw [Finset.sum_insert ha0, Finset.sum_insert ha1, Finset.sum_pair ha2]
            have h10 : a1.val ≠ 3 + idx := by dsimp [a1]; omega
            have h20 : a2.val ≠ 3 + idx := by dsimp [a2]; omega
            have h21 : a2.val ≠ 3 + H + 3 * (idx - 1) := by dsimp [a2]; omega
            have h30 : a3.val ≠ 3 + idx := by dsimp [a3]; omega
            have h31 : a3.val ≠ 3 + H + 3 * (idx - 1) := by dsimp [a3]; omega
            have h32 : a3.val ≠ 3 + H + 3 * (idx - 1) + 1 := by dsimp [a3]; omega
            simp only [a0, a1, a2, a3, ↓reduceIte, h10, h20, h21, h30, h31, h32, one_mul]
            ring
          · intro hid _ hnot
            have c0 : hid.val ≠ 3 + idx := fun e ↦ hnot (by simp [s, a0, Fin.ext_iff, e])
            have c1 : hid.val ≠ 3 + H + 3 * (idx - 1) := fun e ↦
              hnot (by simp [s, a1, Fin.ext_iff, e])
            have c2 : hid.val ≠ 3 + H + 3 * (idx - 1) + 1 := fun e ↦
              hnot (by simp [s, a2, Fin.ext_iff, e])
            have c3 : hid.val ≠ 3 + H + 3 * (idx - 1) + 2 := fun e ↦
              hnot (by simp [s, a3, Fin.ext_iff, e])
            simp [c0, c1, c2, c3]
        rw [hsum]
        have ha0_eq : z a0 = p ⟨idx, hidxH⟩ := hhid_p ⟨idx, hidxH⟩
        have ha1_eq : z a1 = -((idx - 1 : ℕ) : ℝ) * m + (h : ℝ) := by
          simpa [a1] using hhid_pls idx hidx1 hidxH 0 (by omega)
        have ha2_eq : z a2 = -(idx : ℝ) * m + (h : ℝ) := by
          simpa [a2] using hhid_pls idx hidx1 hidxH 1 (by omega)
        have ha3_eq : z a3 = -((idx + 1 : ℕ) : ℝ) * m + (h : ℝ) := by
          simpa [a3] using hhid_pls idx hidx1 hidxH 2 (by omega)
        rw [ha0_eq, ha1_eq, ha2_eq, ha3_eq, relu_of_nonneg (hp ⟨idx, hidxH⟩)]
        have hsub : ((idx - 1 : ℕ) : ℝ) = (idx : ℝ) - 1 := by
          rw [Nat.cast_sub hidx1, Nat.cast_one]
        have hadd : ((idx + 1 : ℕ) : ℝ) = (idx : ℝ) + 1 := by push_cast; rfl
        rcases hm with rfl | rfl
        · simp only [↓reduceIte, mul_one, packHeightCounts, ho0, ho1, ↓reduceDIte]
          rw [hsub, hadd]
          let w : ℤ := (h : ℤ) - (idx : ℤ)
          have hw1 : -((idx : ℝ) - 1) + (h : ℝ) = (w : ℝ) + 1 := by simp [w]; ring
          have hw0 : -(idx : ℝ) + (h : ℝ) = (w : ℝ) := by simp [w]; ring
          have hwm : -((idx : ℝ) + 1) + (h : ℝ) = (w : ℝ) - 1 := by simp [w]; ring
          rw [hw1, hw0, hwm,
            show p ⟨idx, hidxH⟩ + relu ((w : ℝ) + 1) - 2 * relu (w : ℝ) + relu ((w : ℝ) - 1) =
              p ⟨idx, hidxH⟩ + (relu ((w : ℝ) + 1) - 2 * relu (w : ℝ) + relu ((w : ℝ) - 1)) by
              ring,
            relu_int_eq_zero w]
          have hwiff : w = 0 ↔ idx = h := by simp only [w]; omega
          by_cases heq : idx = h
          · simp [hwiff.mpr heq, heq, idx]
          · simp [show w ≠ 0 by intro h0; exact heq (hwiff.mp h0), heq, idx]
        · simp only [show (-1 : ℝ) ≠ 1 by norm_num, ↓reduceIte, packHeightCounts, ho0, ho1,
            ↓reduceDIte]
          have h1 : 0 ≤ -((idx - 1 : ℕ) : ℝ) * -1 + (h : ℝ) := by
            have := Nat.cast_nonneg (α := ℝ) (idx - 1)
            have := Nat.cast_nonneg (α := ℝ) h
            linarith
          have h2 : 0 ≤ -(idx : ℝ) * -1 + (h : ℝ) := by
            have := Nat.cast_nonneg (α := ℝ) idx
            have := Nat.cast_nonneg (α := ℝ) h
            linarith
          have h3 : 0 ≤ -((idx + 1 : ℕ) : ℝ) * -1 + (h : ℝ) := by
            have := Nat.cast_nonneg (α := ℝ) (idx + 1)
            have := Nat.cast_nonneg (α := ℝ) h
            linarith
          rw [relu_of_nonneg h1, relu_of_nonneg h2, relu_of_nonneg h3, hsub, hadd]
          ring

/-! ### Lemma `lem:addwidplus1` (`main.tex:1425-1476`): Disproof over Reals & Sharp Repair -/

/-- The literal real-valued input domain of Lemma `lem:addwidplus1` (`main.tex:1427`):
`wd ≥ 0`, `0 ≤ p_i ≤ wd + 1` for all `i`, and at most one `i` satisfies `p_i = wd + 1`. -/
def AddWidPlusOneRealDomain {H : ℕ} (v : Fin (H + 1) → ℝ) : Prop :=
  0 ≤ v (Fin.last H) ∧
  (∀ i : Fin H, 0 ≤ v i.castSucc ∧ v i.castSucc ≤ v (Fin.last H) + 1) ∧
  (∀ i j : Fin H, v i.castSucc = v (Fin.last H) + 1 →
    v j.castSucc = v (Fin.last H) + 1 → i = j)

/-- The literal target output of Lemma `lem:addwidplus1` (`eq:addwidplus1`,
`main.tex:1429-1436`). -/
noncomputable def addWidPlusOneTarget {H : ℕ} (v : Fin (H + 1) → ℝ) : Fin (H + 1) → ℝ :=
  fun k ↦
    if k = Fin.last H then
      if ∃ i : Fin H, v i.castSucc = v (Fin.last H) + 1 then v (Fin.last H) + 1
      else v (Fin.last H)
    else v k

theorem addWidPlusOneTarget_castSucc {H : ℕ} (v : Fin (H + 1) → ℝ) (i : Fin H) :
    addWidPlusOneTarget v i.castSucc = v i.castSucc := by
  simp [addWidPlusOneTarget, Fin.castSucc_ne_last]

theorem addWidPlusOneTarget_last {H : ℕ} (v : Fin (H + 1) → ℝ) :
    addWidPlusOneTarget v (Fin.last H) =
      if ∃ i : Fin H, v i.castSucc = v (Fin.last H) + 1 then v (Fin.last H) + 1
      else v (Fin.last H) := by
  simp [addWidPlusOneTarget]

/-- Standing-hypothesis non-vacuity witness for `AddWidPlusOneRealDomain` for every `H ≥ 1`. -/
theorem addWidPlusOneRealDomain_nonempty {H : ℕ} (hH : 1 ≤ H) :
    ∃ v : Fin (H + 1) → ℝ, AddWidPlusOneRealDomain v ∧
      (∃ i : Fin H, v i.castSucc = v (Fin.last H) + 1) := by
  let v : Fin (H + 1) → ℝ := fun k ↦ if k.val = 0 then 1 else 0
  have hH0 : H ≠ 0 := by omega
  have hv_last : v (Fin.last H) = 0 := by simp [v, hH0]
  have hv_cast : ∀ i : Fin H, v i.castSucc = if i.val = 0 then 1 else 0 := fun i ↦ by
    simp only [v, Fin.val_castSucc]
  refine ⟨v, ⟨by rw [hv_last], fun i ↦ ?_, fun i j hi hj ↦ ?_⟩, ⟨⟨0, hH⟩, ?_⟩⟩
  · rw [hv_cast i, hv_last]
    by_cases hi : i.val = 0 <;> simp [hi]
  · rw [hv_cast i, hv_last] at hi
    rw [hv_cast j, hv_last] at hj
    by_cases hi0 : i.val = 0 <;> by_cases hj0 : j.val = 0
    · exact Fin.ext (hi0.trans hj0.symm)
    · simp [hj0] at hj
    · simp [hi0] at hi
    · simp [hi0] at hi
  · rw [hv_cast ⟨0, hH⟩, hv_last]
    simp

/-- Disproof of the unguarded real-valued literal statement of Lemma `lem:addwidplus1`
(`main.tex:1425-1437`): for any `H ≥ 1`, no continuous map `f : ℝ^{H+1} → ℝ^{H+1}` agrees with
`addWidPlusOneTarget` on `AddWidPlusOneRealDomain`. -/
theorem not_exists_continuous_addWidPlusOne {H : ℕ} (hH : 1 ≤ H) :
    ¬ ∃ f : (Fin (H + 1) → ℝ) → (Fin (H + 1) → ℝ),
      Continuous f ∧
      ∀ v, AddWidPlusOneRealDomain v → f v = addWidPlusOneTarget v := by
  rintro ⟨f, hfcont, hfspec⟩
  have hH0 : H ≠ 0 := by omega
  let v₀ : Fin (H + 1) → ℝ := fun k ↦ if k.val = 0 then 1 else 0
  have hv0_last : v₀ (Fin.last H) = 0 := by simp [v₀, hH0]
  have hv0_cast : ∀ i : Fin H, v₀ i.castSucc = if i.val = 0 then 1 else 0 := fun i ↦ by
    simp only [v₀, Fin.val_castSucc]
  have hv0_dom : AddWidPlusOneRealDomain v₀ := by
    refine ⟨by rw [hv0_last], fun i ↦ ?_, fun i j hi hj ↦ ?_⟩
    · rw [hv0_cast i, hv0_last]
      by_cases hi : i.val = 0 <;> simp [hi]
    · rw [hv0_cast i, hv0_last] at hi
      rw [hv0_cast j, hv0_last] at hj
      by_cases hi0 : i.val = 0 <;> by_cases hj0 : j.val = 0
      · exact Fin.ext (hi0.trans hj0.symm)
      · simp [hj0] at hj
      · simp [hi0] at hi
      · simp [hi0] at hi
  have hf_v0 : f v₀ (Fin.last H) = 1 := by
    rw [hfspec v₀ hv0_dom]
    have hex : ∃ i : Fin H, v₀ i.castSucc = v₀ (Fin.last H) + 1 :=
      ⟨⟨0, hH⟩, by rw [hv0_cast ⟨0, hH⟩, hv0_last]; simp⟩
    simp only [addWidPlusOneTarget, ↓reduceIte]
    rw [ite_eq_left hex, hv0_last, zero_add]
  have hcont_last : Continuous (fun v : Fin (H + 1) → ℝ ↦ f v (Fin.last H)) :=
    (continuous_apply (Fin.last H)).comp hfcont
  rw [Metric.continuous_iff] at hcont_last
  obtain ⟨δ, hδpos, hδ⟩ := hcont_last v₀ (1 / 2) (by norm_num)
  let ε : ℝ := min (1 / 2) (δ / 2)
  have hεpos : 0 < ε := lt_min (by norm_num) (by linarith)
  have hεlt1 : ε < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hεltδ : ε < δ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  let v₁ : Fin (H + 1) → ℝ := fun k ↦ if k.val = 0 then 1 - ε else 0
  have hv1_last : v₁ (Fin.last H) = 0 := by simp [v₁, hH0]
  have hv1_cast : ∀ i : Fin H, v₁ i.castSucc = if i.val = 0 then 1 - ε else 0 := fun i ↦ by
    simp only [v₁, Fin.val_castSucc]
  have hv1_dom : AddWidPlusOneRealDomain v₁ := by
    refine ⟨by rw [hv1_last], fun i ↦ ?_, fun i j hi _ ↦ ?_⟩
    · rw [hv1_cast i, hv1_last]
      by_cases hi : i.val = 0
      · simp only [hi, ↓reduceIte]; constructor <;> linarith
      · simp [hi]
    · rw [hv1_cast i, hv1_last] at hi
      by_cases hi0 : i.val = 0
      · simp only [hi0, ↓reduceIte] at hi; linarith
      · simp [hi0] at hi
  have hf_v1 : f v₁ (Fin.last H) = 0 := by
    rw [hfspec v₁ hv1_dom]
    have hnex : ¬ ∃ i : Fin H, v₁ i.castSucc = v₁ (Fin.last H) + 1 := by
      rintro ⟨i, hi⟩
      rw [hv1_cast i, hv1_last] at hi
      by_cases hi0 : i.val = 0
      · simp only [hi0, ↓reduceIte] at hi; linarith
      · simp [hi0] at hi
    simp only [addWidPlusOneTarget, ↓reduceIte]
    rw [ite_eq_right hnex, hv1_last]
  have hdist : dist v₁ v₀ < δ := by
    rw [dist_pi_lt_iff hδpos]
    intro k
    by_cases hk : k.val = 0
    · simp only [v₁, v₀, hk, ↓reduceIte, Real.dist_eq]
      rw [show (1 - ε) - 1 = -ε by ring, abs_neg, abs_of_pos hεpos]
      exact hεltδ
    · simp only [v₁, v₀, hk, ↓reduceIte, dist_self]
      exact hδpos
  have hbad := hδ v₁ hdist
  rw [hf_v1, hf_v0, Real.dist_eq] at hbad
  norm_num at hbad

/-- Disproof of the unguarded real-valued literal statement of Lemma `lem:addwidplus1`
(`main.tex:1425-1437`): no ReLU FFN of any hidden dimension satisfies `eq:addwidplus1` over all
real vectors in `AddWidPlusOneRealDomain`. -/
theorem not_exists_ffn_addWidPlusOne {H : ℕ} (hH : 1 ≤ H) :
    ¬ ∃ (dHid : ℕ) (net : ReLUFFN (H + 1) dHid (H + 1)),
      ∀ v, AddWidPlusOneRealDomain v → net.eval v = addWidPlusOneTarget v := by
  rintro ⟨_, net, hspec⟩
  exact not_exists_continuous_addWidPlusOne hH ⟨net.eval, net.continuous_eval, hspec⟩

/-- Explicit bias-free ReLU FFN of hidden dimension `2H + 1` from the proof of Lemma
`lem:addwidplus1` (`main.tex:1440-1476`). -/
def addWidPlusOneFFN (H : ℕ) : ReLUFFN (H + 1) (H + 1 + H) (H + 1) where
  W1 := Matrix.of fun row col ↦
    if row.val < H + 1 then
      if row.val = col.val then 1 else 0
    else
      let idx := row.val - (H + 1)
      if col.val = idx then 1
      else if col.val = H then -1
      else 0
  b1 := 0
  W2 := Matrix.of fun out hid ↦
    if out.val < H then
      if hid.val = out.val then 1 else 0
    else
      if hid.val = H then 1
      else if H + 1 ≤ hid.val then 1
      else 0
  b2 := 0

/-- Sharp repaired Lemma `lem:addwidplus1` (`main.tex:1425-1476`): assuming the discrete gap
condition `∀ i, p_i ≤ wd ∨ p_i = wd + 1` (automatically satisfied by integer counts in
`thm:cotwidofpath`), the bias-free ReLU FFN of hidden dimension `2H + 1` computes
`addWidPlusOneTarget` exactly. -/
theorem exists_ffn_addWidPlusOne (H : ℕ) :
    ∃ net : ReLUFFN (H + 1) (H + 1 + H) (H + 1),
      ∀ v : Fin (H + 1) → ℝ,
        0 ≤ v (Fin.last H) →
        (∀ i : Fin H, 0 ≤ v i.castSucc) →
        (∀ i : Fin H, v i.castSucc ≤ v (Fin.last H) ∨ v i.castSucc = v (Fin.last H) + 1) →
        (∀ i j : Fin H, v i.castSucc = v (Fin.last H) + 1 →
          v j.castSucc = v (Fin.last H) + 1 → i = j) →
        net.eval v = addWidPlusOneTarget v := by
  refine ⟨addWidPlusOneFFN H, fun v hwd hp hgap huniq ↦ ?_⟩
  set z := (addWidPlusOneFFN H).W1.mulVec v
  have hv_nonneg : ∀ k : Fin (H + 1), 0 ≤ v k := fun k ↦
    Fin.lastCases hwd (fun i ↦ hp i) k
  have hhid_id : ∀ k : Fin (H + 1), z ⟨k.val, by omega⟩ = v k := by
    intro k
    simp only [z, Matrix.mulVec, dotProduct, addWidPlusOneFFN, Matrix.of_apply]
    have hk : k.val < H + 1 := k.isLt
    rw [Finset.sum_eq_single k]
    · simp [hk]
    · intro col _ hne
      have hc : k.val ≠ col.val := fun e ↦ hne (Fin.ext e.symm)
      simp [hk, hc]
    · intro hc; exact absurd (Finset.mem_univ _) hc
  have hhid_diff : ∀ i : Fin H, z ⟨H + 1 + i.val, by omega⟩ = v i.castSucc - v (Fin.last H) := by
    intro i
    simp only [z, Matrix.mulVec, dotProduct, addWidPlusOneFFN, Matrix.of_apply]
    have hge : ¬ (H + 1 + i.val < H + 1) := by omega
    simp only [hge, ↓reduceIte, Nat.add_sub_cancel_left]
    have hne : i.castSucc ≠ Fin.last H := Fin.castSucc_ne_last i
    rw [Finset.sum_eq_add i.castSucc (Fin.last H) hne]
    · have hiH : H ≠ i.val := Nat.ne_of_gt i.isLt
      simp [hiH]
      ring
    · intro col _ ⟨h1, h2⟩
      have c1 : col.val ≠ i.val := fun e ↦ h1 (Fin.ext e)
      have c2 : col.val ≠ H := fun e ↦ h2 (Fin.ext e)
      simp [c1, c2]
    · intro hc; exact absurd (Finset.mem_univ _) hc
    · intro hc; exact absurd (Finset.mem_univ _) hc
  ext out
  rw [ReLUFFN.eval_eq]
  change ((addWidPlusOneFFN H).W2.mulVec (reluVec (z + (addWidPlusOneFFN H).b1)) +
    (addWidPlusOneFFN H).b2) out = _
  have hb1 : (addWidPlusOneFFN H).b1 = 0 := rfl
  have hb2 : (addWidPlusOneFFN H).b2 = 0 := rfl
  rw [hb1, hb2, add_zero, add_zero, Matrix.mulVec]
  simp only [dotProduct, reluVec_apply]
  by_cases hout : out.val < H
  · have hnotlast : out ≠ Fin.last H := fun e ↦ by rw [e] at hout; simp at hout
    have hW2 : ∀ hid : Fin (H + 1 + H), (addWidPlusOneFFN H).W2 out hid =
        if hid.val = out.val then 1 else 0 := fun hid ↦ by
      simp only [addWidPlusOneFFN, Matrix.of_apply, hout, ↓reduceIte]
    simp_rw [hW2]
    simp only [addWidPlusOneTarget, hnotlast, ↓reduceIte]
    rw [Finset.sum_eq_single ⟨out.val, by omega⟩]
    · simp only [↓reduceIte, one_mul]
      rw [hhid_id out, relu_of_nonneg (hv_nonneg out)]
    · intro hid _ hne
      have hc : hid.val ≠ out.val := fun e ↦ hne (Fin.ext e)
      simp [hc]
    · intro hc; exact absurd (Finset.mem_univ _) hc
  · have hlast : out = Fin.last H := Fin.ext (by rw [Fin.val_last]; have := out.isLt; omega)
    have hW2 : ∀ hid : Fin (H + 1 + H), (addWidPlusOneFFN H).W2 out hid =
        if hid.val = H then 1 else if H + 1 ≤ hid.val then 1 else 0 := fun hid ↦ by
      simp only [addWidPlusOneFFN, Matrix.of_apply, hout, ↓reduceIte]
    simp_rw [hW2]
    simp only [addWidPlusOneTarget, hlast, ↓reduceIte]
    rw [Fin.sum_univ_add (a := H + 1) (b := H)]
    have hfirst : (∑ hid : Fin (H + 1),
        (if (Fin.castAdd H hid).val = H then (1 : ℝ)
         else if H + 1 ≤ (Fin.castAdd H hid).val then 1 else 0) *
          relu (z (Fin.castAdd H hid))) = v (Fin.last H) := by
      rw [Finset.sum_eq_single (Fin.last H)]
      · simp only [Fin.val_castAdd, Fin.val_last, ↓reduceIte, one_mul]
        have hEq := hhid_id (Fin.last H)
        have hCast : Fin.castAdd H (Fin.last H) = ⟨(Fin.last H).val, by rw [Fin.val_last]; omega⟩ :=
          rfl
        rw [hCast, hEq, relu_of_nonneg hwd]
      · intro hid _ hne
        have c1 : (Fin.castAdd H hid).val ≠ H := fun e ↦ hne (Fin.ext e)
        have c2 : ¬ (H + 1 ≤ (Fin.castAdd H hid).val) := by simp; omega
        simp only [c1, c2, ↓reduceIte, zero_mul]
      · intro hc; exact absurd (Finset.mem_univ _) hc
    have hsecond : (∑ i : Fin H,
        (if (Fin.natAdd (H + 1) i).val = H then (1 : ℝ)
         else if H + 1 ≤ (Fin.natAdd (H + 1) i).val then 1 else 0) *
          relu (z (Fin.natAdd (H + 1) i))) =
        ∑ i : Fin H, relu (v i.castSucc - v (Fin.last H)) := by
      apply Finset.sum_congr rfl
      intro i _
      have c1 : (Fin.natAdd (H + 1) i).val ≠ H := by simp; omega
      have c2 : H + 1 ≤ (Fin.natAdd (H + 1) i).val := by simp
      simp only [c1, c2, ↓reduceIte, one_mul]
      exact congrArg relu (hhid_diff i)
    rw [hfirst, hsecond]
    by_cases hex : ∃ i : Fin H, v i.castSucc = v (Fin.last H) + 1
    · obtain ⟨i₀, hi₀⟩ := hex
      have hex' : ∃ i : Fin H, v i.castSucc = v (Fin.last H) + 1 := ⟨i₀, hi₀⟩
      simp only [hex', ↓reduceIte]
      rw [Finset.sum_eq_single i₀]
      · rw [hi₀, show v (Fin.last H) + 1 - v (Fin.last H) = 1 by ring,
          relu_of_nonneg (by norm_num)]
      · intro i _ hne
        rcases hgap i with hle | heq
        · exact relu_of_nonpos (by linarith)
        · exact absurd (huniq i i₀ heq hi₀) hne
      · intro hc; exact absurd (Finset.mem_univ _) hc
    · simp only [hex, ↓reduceIte]
      have hzero : (∑ i : Fin H, relu (v i.castSucc - v (Fin.last H))) = 0 := by
        apply Finset.sum_eq_zero
        intro i _
        rcases hgap i with hle | heq
        · exact relu_of_nonpos (by linarith)
        · exact absurd ⟨i, heq⟩ hex
      rw [hzero, add_zero]

/-- Integer specialization of Lemma `lem:addwidplus1` (`main.tex:1425-1476`): for `ℕ`-valued
counts `p_i` and `wd` satisfying `p_i ≤ wd + 1` with equality for at most one `i`, the FFN
from `exists_ffn_addWidPlusOne` computes the exact update. -/
theorem exists_ffn_addWidPlusOne_nat (H : ℕ) :
    ∃ net : ReLUFFN (H + 1) (H + 1 + H) (H + 1),
      ∀ (p : Fin H → ℕ) (wd : ℕ),
        (∀ i : Fin H, p i ≤ wd + 1) →
        (∀ i j : Fin H, p i = wd + 1 → p j = wd + 1 → i = j) →
        net.eval (Fin.snoc (fun i ↦ (p i : ℝ)) (wd : ℝ)) =
          addWidPlusOneTarget (Fin.snoc (fun i ↦ (p i : ℝ)) (wd : ℝ)) := by
  obtain ⟨net, hnet⟩ := exists_ffn_addWidPlusOne H
  refine ⟨net, fun p wd hle huniq ↦ hnet _ ?_ ?_ ?_ ?_⟩
  · simp
  · intro i; simp
  · intro i
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    rcases Nat.lt_or_eq_of_le (hle i) with hlt | heq
    · left; exact_mod_cast Nat.lt_succ_iff.mp hlt
    · right; exact_mod_cast heq
  · intro i j hi hj
    simp only [Fin.snoc_castSucc, Fin.snoc_last] at hi hj
    have hi' : p i = wd + 1 := by exact_mod_cast hi
    have hj' : p j = wd + 1 := by exact_mod_cast hj
    exact huniq i j hi' hj'

end Papers.arxiv_2608_11716
