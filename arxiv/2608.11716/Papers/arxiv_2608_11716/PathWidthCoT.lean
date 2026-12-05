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
public import Papers.arxiv_2608_11716.TreesAndPaths
public import Papers.arxiv_2608_11716.PathToTreeCoT
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# CoT Realization of Width on Dyck Paths (`thm:cotwidofpath`)

This module constructs the explicit uniform two-layer, single-head unique hard-attention
Transformer decoder of embedding dimension `d = n + n / 2 + 4 = 3k + 4` (for Dyck words of
length `n = 2k`) that computes `wd(ψ(w)) = (dyckToTree w).width` in exactly `n = 2k`
chain-of-thought steps (`main.tex:613-615, 1478-1496`).

## Main definitions

* `pwidDim`: embedding dimension `2 * k + k + 4 = n + n / 2 + 4` for length `n = 2k`.
* `pwidLevelCount`, `pwidRunningMax`: prefix level-count and running-width dynamics.
* `pwidPrompt`, `pwidInitToken`, `pwidExpectedToken`: input and CoT token encodings.
* `pwidDecoder`: the uniform 2-layer, 1-head Transformer decoder.

## Main results

* `pwidDecoder_cotOutput_eq`: exact step-by-step simulation for `0 ≤ t ≤ 2k`.
* `thm_cotwidofpath`: Theorem `thm:cotwidofpath` (`main.tex:613-615, 1478-1496`).
-/

public section

namespace Papers.arxiv_2608_11716

/-! ### Section 1: Prefix Level-Count and Width Dynamics -/

/-- Prefix level count `p_l^{(t)}`: equals `1` at `l = 0` (the root) and for `l ≥ 1` counts the
up-steps `i < t` with `s_{i+1} = l` and `w[i] = U` (`main.tex:1483`). -/
def pwidLevelCount (w : DyckWord) (t l : ℕ) : ℕ :=
  if l = 0 then 1
  else ((List.range t).filter
    fun i ↦ decide (dyckOrdinate w (i + 1) = l ∧ w.toList[i]? = some .U)).length

theorem pwidLevelCount_zero_step (w : DyckWord) (l : ℕ) :
    pwidLevelCount w 0 l = if l = 0 then 1 else 0 := by
  simp [pwidLevelCount]

theorem pwidLevelCount_full (w : DyckWord) (l : ℕ) :
    pwidLevelCount w w.toList.length l = if l = 0 then 1 else dyckUpStepCount w l := by
  unfold pwidLevelCount
  split_ifs with hl
  · rfl
  · exact (dyckUpStepCount_eq w l).symm

theorem pwidLevelCount_succ_U {w : DyckWord} {t : ℕ} (ht : t < w.toList.length)
    (hU : w.toList[t] = .U) (l : ℕ) :
    pwidLevelCount w (t + 1) l =
      pwidLevelCount w t l + if l = dyckOrdinate w t + 1 then 1 else 0 := by
  unfold pwidLevelCount
  have hord : dyckOrdinate w (t + 1) = dyckOrdinate w t + 1 := dyckOrdinate_succ_U ht hU
  have hget : w.toList[t]? = some .U := by rw [List.getElem?_eq_getElem ht, hU]
  by_cases hl : l = 0
  · subst hl
    simp
  · simp only [hl, ↓reduceIte, List.range_succ, List.filter_append, List.length_append,
      List.filter_cons, List.filter_nil, hord, hget, and_true]
    by_cases heq : dyckOrdinate w t + 1 = l
    · simp [heq]
    · have hne' : l ≠ dyckOrdinate w t + 1 := Ne.symm heq
      simp [heq, hne']

theorem pwidLevelCount_succ_D {w : DyckWord} {t : ℕ} (ht : t < w.toList.length)
    (hD : w.toList[t] = .D) (l : ℕ) :
    pwidLevelCount w (t + 1) l = pwidLevelCount w t l := by
  unfold pwidLevelCount
  have hget : w.toList[t]? = some .D := by rw [List.getElem?_eq_getElem ht, hD]
  by_cases hl : l = 0
  · simp [hl]
  · simp [hl, List.range_succ, List.filter_append, hget]

/-- Running width `wd^{(t)} = max_{0 ≤ l ≤ k} p_l^{(t)}`. -/
def pwidRunningMax (w : DyckWord) (t : ℕ) : ℕ :=
  ((List.range (w.semilength + 1)).map (pwidLevelCount w t)).foldr max 0

private theorem pwid_foldr_max_le_iff {l : List ℕ} {m : ℕ} :
    l.foldr max 0 ≤ m ↔ ∀ x ∈ l, x ≤ m := by
  induction l with
  | nil => simp
  | cons a t ih => simp [max_le_iff, ih]

private theorem pwid_le_foldr_max_of_mem {l : List ℕ} {x : ℕ} (hx : x ∈ l) :
    x ≤ l.foldr max 0 := by
  induction l with
  | nil => cases hx
  | cons a t ih =>
      simp only [List.mem_cons] at hx
      rcases hx with rfl | h
      · exact le_max_left _ _
      · exact (ih h).trans (le_max_right _ _)

theorem pwidRunningMax_zero (w : DyckWord) : pwidRunningMax w 0 = 1 := by
  unfold pwidRunningMax
  apply le_antisymm
  · rw [pwid_foldr_max_le_iff]
    intro x hx
    obtain ⟨l, _, rfl⟩ := List.mem_map.mp hx
    rw [pwidLevelCount_zero_step]; split_ifs <;> omega
  · have hmem : pwidLevelCount w 0 0 ∈
        (List.range (w.semilength + 1)).map (pwidLevelCount w 0) :=
      List.mem_map.mpr ⟨0, List.mem_range.mpr (Nat.succ_pos _), rfl⟩
    simpa [pwidLevelCount_zero_step] using pwid_le_foldr_max_of_mem hmem

theorem pwidRunningMax_full (w : DyckWord) :
    pwidRunningMax w w.toList.length = (dyckToTree w).width := by
  rw [width_dyckToTree_eq_max_all_levels]
  unfold pwidRunningMax
  congr 1
  apply List.map_congr_left
  intro l _
  exact pwidLevelCount_full w l

theorem pwidLevelCount_le_runningMax (w : DyckWord) (t : ℕ) {l : ℕ} (hl : l ≤ w.semilength) :
    pwidLevelCount w t l ≤ pwidRunningMax w t :=
  pwid_le_foldr_max_of_mem (List.mem_map.mpr ⟨l, List.mem_range.mpr (by omega), rfl⟩)

theorem pwidRunningMax_pos (w : DyckWord) (t : ℕ) : 1 ≤ pwidRunningMax w t := by
  have h := pwidLevelCount_le_runningMax w t (l := 0) (Nat.zero_le _)
  simpa [pwidLevelCount] using h

/-! ### Section 2: Embedding Layout (`d = 2k + k + 4 = n + n/2 + 4`) -/

/-- Embedding dimension `d = 2k + k + 4 = n + n / 2 + 4` for length `n = 2k`
(`main.tex:1483`). -/
abbrev pwidDim (k : ℕ) : ℕ := 2 * k + k + 4

/-- Layer 1 FFN hidden dimension: `2k` (`pos`) + `2` (`q, -q`) + `1` (`ht`) + `(k + 1)` (`p`)
+ `1` (`wd`) + `3k` (`k` discrete pulses of 3 units each) = `6k + 5`. -/
abbrev pwidFF1Dim (k : ℕ) : ℕ := 2 * k + 3 + (k + 1) + 1 + 3 * k

/-- Layer 2 FFN hidden dimension: `2k` (`pos`) + `1` (`ht`) + `(k + 1)` (`p`) + `1` (`wd`)
+ `(k + 1)` (`p_j - wd`) = `4k + 4`. -/
abbrev pwidFF2Dim (k : ℕ) : ℕ := 2 * k + 1 + (k + 1) + 1 + (k + 1)

/-- Block selector `π_pos`. -/
def pwidPos {k : ℕ} (x : Fin (pwidDim k) → ℝ) : Fin (2 * k) → ℝ :=
  fun i ↦ x ⟨i.val, by have := i.isLt; dsimp only [pwidDim]; omega⟩

/-- Scalar selector `π_q`. -/
def pwidQ {k : ℕ} (x : Fin (pwidDim k) → ℝ) : ℝ :=
  x ⟨2 * k, by dsimp only [pwidDim]; omega⟩

/-- Scalar selector `π_ht`. -/
def pwidHt {k : ℕ} (x : Fin (pwidDim k) → ℝ) : ℝ :=
  x ⟨2 * k + 1, by dsimp only [pwidDim]; omega⟩

/-- Level-count block selector `π_p`. -/
def pwidP {k : ℕ} (x : Fin (pwidDim k) → ℝ) : Fin (k + 1) → ℝ :=
  fun i ↦ x ⟨2 * k + 2 + i.val, by have := i.isLt; dsimp only [pwidDim]; omega⟩

/-- Running-width scalar selector `π_wd`. -/
def pwidWd {k : ℕ} (x : Fin (pwidDim k) → ℝ) : ℝ :=
  x ⟨3 * k + 3, by dsimp only [pwidDim]; omega⟩

@[simp] theorem pwidPos_add {k : ℕ} (x y : Fin (pwidDim k) → ℝ) :
    pwidPos (x + y) = pwidPos x + pwidPos y := by rfl
@[simp] theorem pwidPos_smul {k : ℕ} (a : ℝ) (x : Fin (pwidDim k) → ℝ) :
    pwidPos (a • x) = a • pwidPos x := by rfl
@[simp] theorem pwidQ_add {k : ℕ} (x y : Fin (pwidDim k) → ℝ) :
    pwidQ (x + y) = pwidQ x + pwidQ y := by rfl
@[simp] theorem pwidQ_smul {k : ℕ} (a : ℝ) (x : Fin (pwidDim k) → ℝ) :
    pwidQ (a • x) = a * pwidQ x := by rfl
@[simp] theorem pwidHt_add {k : ℕ} (x y : Fin (pwidDim k) → ℝ) :
    pwidHt (x + y) = pwidHt x + pwidHt y := by rfl
@[simp] theorem pwidHt_smul {k : ℕ} (a : ℝ) (x : Fin (pwidDim k) → ℝ) :
    pwidHt (a • x) = a * pwidHt x := by rfl
@[simp] theorem pwidP_add {k : ℕ} (x y : Fin (pwidDim k) → ℝ) :
    pwidP (x + y) = pwidP x + pwidP y := by rfl
@[simp] theorem pwidP_smul {k : ℕ} (a : ℝ) (x : Fin (pwidDim k) → ℝ) :
    pwidP (a • x) = a • pwidP x := by rfl
@[simp] theorem pwidWd_add {k : ℕ} (x y : Fin (pwidDim k) → ℝ) :
    pwidWd (x + y) = pwidWd x + pwidWd y := by rfl
@[simp] theorem pwidWd_smul {k : ℕ} (a : ℝ) (x : Fin (pwidDim k) → ℝ) :
    pwidWd (a • x) = a * pwidWd x := by rfl

/-- Pack `[pos ‖ q ‖ ht ‖ p ‖ wd]` into `ℝ^{3k + 4}`. -/
def packPwidVec {k : ℕ} (pos : Fin (2 * k) → ℝ) (q ht : ℝ) (p : Fin (k + 1) → ℝ) (wd : ℝ) :
    Fin (pwidDim k) → ℝ := fun j ↦
  if h0 : j.val < 2 * k then pos ⟨j.val, h0⟩
  else if h1 : j.val = 2 * k then q
  else if h2 : j.val = 2 * k + 1 then ht
  else if h3 : j.val < 3 * k + 3 then p ⟨j.val - (2 * k + 2), by omega⟩
  else wd

@[simp] theorem pwidPos_pack {k : ℕ} (pos : Fin (2 * k) → ℝ) (q ht : ℝ)
    (p : Fin (k + 1) → ℝ) (wd : ℝ) :
    pwidPos (packPwidVec pos q ht p wd) = pos := by
  ext i; simp [pwidPos, packPwidVec, i.isLt]

@[simp] theorem pwidQ_pack {k : ℕ} (pos : Fin (2 * k) → ℝ) (q ht : ℝ)
    (p : Fin (k + 1) → ℝ) (wd : ℝ) :
    pwidQ (packPwidVec pos q ht p wd) = q := by
  unfold pwidQ packPwidVec; simp

@[simp] theorem pwidHt_pack {k : ℕ} (pos : Fin (2 * k) → ℝ) (q ht : ℝ)
    (p : Fin (k + 1) → ℝ) (wd : ℝ) :
    pwidHt (packPwidVec pos q ht p wd) = ht := by
  unfold pwidHt packPwidVec
  have h0 : ¬ (2 * k + 1 < 2 * k) := by omega
  simp [h0]

@[simp] theorem pwidP_pack {k : ℕ} (pos : Fin (2 * k) → ℝ) (q ht : ℝ)
    (p : Fin (k + 1) → ℝ) (wd : ℝ) :
    pwidP (packPwidVec pos q ht p wd) = p := by
  ext i; unfold pwidP packPwidVec
  have h0 : ¬ (2 * k + 2 + i.val < 2 * k) := by omega
  have h1 : 2 * k + 2 + i.val ≠ 2 * k := by omega
  have h2 : 2 * k + 2 + i.val ≠ 2 * k + 1 := by omega
  have h3 : 2 * k + 2 + i.val < 3 * k + 3 := by omega
  simp [h0, h1, h2, h3]

@[simp] theorem pwidWd_pack {k : ℕ} (pos : Fin (2 * k) → ℝ) (q ht : ℝ)
    (p : Fin (k + 1) → ℝ) (wd : ℝ) :
    pwidWd (packPwidVec pos q ht p wd) = wd := by
  unfold pwidWd packPwidVec
  have h0 : ¬ (3 * k + 3 < 2 * k) := by omega
  have h1 : 3 * k + 3 ≠ 2 * k := by omega
  have h2 : 3 * k + 3 ≠ 2 * k + 1 := by omega
  simp [h0, h1, h2]

theorem packPwidVec_add {k : ℕ} (pos₁ : Fin (2 * k) → ℝ) (q₁ h₁ : ℝ) (p₁ : Fin (k + 1) → ℝ)
    (w₁ : ℝ) (pos₂ : Fin (2 * k) → ℝ) (q₂ h₂ : ℝ) (p₂ : Fin (k + 1) → ℝ) (w₂ : ℝ) :
    packPwidVec pos₁ q₁ h₁ p₁ w₁ + packPwidVec pos₂ q₂ h₂ p₂ w₂ =
      packPwidVec (pos₁ + pos₂) (q₁ + q₂) (h₁ + h₂) (p₁ + p₂) (w₁ + w₂) := by
  ext j; unfold packPwidVec; simp only [Pi.add_apply]; split_ifs <;> rfl

theorem packPwidVec_smul {k : ℕ} (a : ℝ) (pos : Fin (2 * k) → ℝ) (q h : ℝ)
    (p : Fin (k + 1) → ℝ) (w : ℝ) :
    a • packPwidVec pos q h p w =
      packPwidVec (a • pos) (a * q) (a * h) (a • p) (a * w) := by
  ext j; unfold packPwidVec; simp only [Pi.smul_apply, smul_eq_mul]; split_ifs <;> rfl

/-- Hidden-layer packer for Layer 1 FFN (`lem:addonetospecificheight`, `main.tex:1376-1418`). -/
private def packPwidFF1 {k : ℕ} (pos : Fin (2 * k) → ℝ) (qp qn ht : ℝ) (p : Fin (k + 1) → ℝ)
    (wd : ℝ) (pls0 pls1 pls2 : Fin k → ℝ) : Fin (pwidFF1Dim k) → ℝ := fun j ↦
  if h0 : j.val < 2 * k then pos ⟨j.val, h0⟩
  else if h1 : j.val = 2 * k then qp
  else if h2 : j.val = 2 * k + 1 then qn
  else if h3 : j.val = 2 * k + 2 then ht
  else if h4 : j.val < 3 * k + 4 then p ⟨j.val - (2 * k + 3), by omega⟩
  else if h5 : j.val = 3 * k + 4 then wd
  else if h6 : j.val < 4 * k + 5 then pls0 ⟨j.val - (3 * k + 5), by omega⟩
  else if h7 : j.val < 5 * k + 5 then pls1 ⟨j.val - (4 * k + 5), by omega⟩
  else pls2 ⟨j.val - (5 * k + 5), by
    have hlt : j.val < pwidFF1Dim k := j.isLt; dsimp [pwidFF1Dim] at hlt; omega⟩

private theorem packPwidFF1_add {k : ℕ} (pos₁ : Fin (2 * k) → ℝ) (qp₁ qn₁ h₁ : ℝ)
    (p₁ : Fin (k + 1) → ℝ) (w₁ : ℝ) (a₁ b₁ c₁ : Fin k → ℝ)
    (pos₂ : Fin (2 * k) → ℝ) (qp₂ qn₂ h₂ : ℝ) (p₂ : Fin (k + 1) → ℝ) (w₂ : ℝ)
    (a₂ b₂ c₂ : Fin k → ℝ) :
    packPwidFF1 pos₁ qp₁ qn₁ h₁ p₁ w₁ a₁ b₁ c₁ + packPwidFF1 pos₂ qp₂ qn₂ h₂ p₂ w₂ a₂ b₂ c₂ =
      packPwidFF1 (pos₁ + pos₂) (qp₁ + qp₂) (qn₁ + qn₂) (h₁ + h₂) (p₁ + p₂) (w₁ + w₂)
        (a₁ + a₂) (b₁ + b₂) (c₁ + c₂) := by
  ext j; unfold packPwidFF1; simp only [Pi.add_apply]
  by_cases h0 : j.val < 2 * k
  · rw [dite_eq_left h0, dite_eq_left h0, dite_eq_left h0]
  rw [dite_eq_right h0, dite_eq_right h0, dite_eq_right h0]
  by_cases h1 : j.val = 2 * k
  · rw [dite_eq_left h1, dite_eq_left h1, dite_eq_left h1]
  rw [dite_eq_right h1, dite_eq_right h1, dite_eq_right h1]
  by_cases h2 : j.val = 2 * k + 1
  · rw [dite_eq_left h2, dite_eq_left h2, dite_eq_left h2]
  rw [dite_eq_right h2, dite_eq_right h2, dite_eq_right h2]
  by_cases h3 : j.val = 2 * k + 2
  · rw [dite_eq_left h3, dite_eq_left h3, dite_eq_left h3]
  rw [dite_eq_right h3, dite_eq_right h3, dite_eq_right h3]
  by_cases h4 : j.val < 3 * k + 4
  · rw [dite_eq_left h4, dite_eq_left h4, dite_eq_left h4]
  rw [dite_eq_right h4, dite_eq_right h4, dite_eq_right h4]
  by_cases h5 : j.val = 3 * k + 4
  · rw [dite_eq_left h5, dite_eq_left h5, dite_eq_left h5]
  rw [dite_eq_right h5, dite_eq_right h5, dite_eq_right h5]
  by_cases h6 : j.val < 4 * k + 5
  · rw [dite_eq_left h6, dite_eq_left h6, dite_eq_left h6]
  rw [dite_eq_right h6, dite_eq_right h6, dite_eq_right h6]
  by_cases h7 : j.val < 5 * k + 5
  · rw [dite_eq_left h7, dite_eq_left h7, dite_eq_left h7]
  · rw [dite_eq_right h7, dite_eq_right h7, dite_eq_right h7]

private theorem packPwidFF1_smul {k : ℕ} (s : ℝ) (pos : Fin (2 * k) → ℝ) (qp qn h : ℝ)
    (p : Fin (k + 1) → ℝ) (w : ℝ) (a b c : Fin k → ℝ) :
    s • packPwidFF1 pos qp qn h p w a b c =
      packPwidFF1 (s • pos) (s * qp) (s * qn) (s * h) (s • p) (s * w)
        (s • a) (s • b) (s • c) := by
  ext j; unfold packPwidFF1; simp only [Pi.smul_apply, smul_eq_mul]; split_ifs <;> rfl

private theorem reluVec_packPwidFF1 {k : ℕ} (pos : Fin (2 * k) → ℝ) (qp qn h : ℝ)
    (p : Fin (k + 1) → ℝ) (w : ℝ) (a b c : Fin k → ℝ) :
    reluVec (packPwidFF1 pos qp qn h p w a b c) =
      packPwidFF1 (reluVec pos) (relu qp) (relu qn) (relu h) (reluVec p) (relu w)
        (reluVec a) (reluVec b) (reluVec c) := by
  ext j; unfold packPwidFF1; simp only [reluVec_apply]; split_ifs <;> rfl

/-- Hidden-layer packer for Layer 2 FFN (`lem:addwidplus1`, `main.tex:1442-1475`). -/
private def packPwidFF2 {k : ℕ} (pos : Fin (2 * k) → ℝ) (ht : ℝ) (p : Fin (k + 1) → ℝ)
    (wd : ℝ) (diff : Fin (k + 1) → ℝ) : Fin (pwidFF2Dim k) → ℝ := fun j ↦
  if h0 : j.val < 2 * k then pos ⟨j.val, h0⟩
  else if h1 : j.val = 2 * k then ht
  else if h2 : j.val < 3 * k + 2 then p ⟨j.val - (2 * k + 1), by omega⟩
  else if h3 : j.val = 3 * k + 2 then wd
  else diff ⟨j.val - (3 * k + 3), by
    have hlt : j.val < pwidFF2Dim k := j.isLt; dsimp [pwidFF2Dim] at hlt; omega⟩

private theorem packPwidFF2_add {k : ℕ} (pos₁ : Fin (2 * k) → ℝ) (h₁ : ℝ)
    (p₁ : Fin (k + 1) → ℝ) (w₁ : ℝ) (d₁ : Fin (k + 1) → ℝ)
    (pos₂ : Fin (2 * k) → ℝ) (h₂ : ℝ) (p₂ : Fin (k + 1) → ℝ) (w₂ : ℝ)
    (d₂ : Fin (k + 1) → ℝ) :
    packPwidFF2 pos₁ h₁ p₁ w₁ d₁ + packPwidFF2 pos₂ h₂ p₂ w₂ d₂ =
      packPwidFF2 (pos₁ + pos₂) (h₁ + h₂) (p₁ + p₂) (w₁ + w₂) (d₁ + d₂) := by
  ext j; unfold packPwidFF2; simp only [Pi.add_apply]; split_ifs <;> rfl

private theorem packPwidFF2_smul {k : ℕ} (s : ℝ) (pos : Fin (2 * k) → ℝ) (h : ℝ)
    (p : Fin (k + 1) → ℝ) (w : ℝ) (d : Fin (k + 1) → ℝ) :
    s • packPwidFF2 pos h p w d =
      packPwidFF2 (s • pos) (s * h) (s • p) (s * w) (s • d) := by
  ext j; unfold packPwidFF2; simp only [Pi.smul_apply, smul_eq_mul]; split_ifs <;> rfl

private theorem reluVec_packPwidFF2 {k : ℕ} (pos : Fin (2 * k) → ℝ) (h : ℝ)
    (p : Fin (k + 1) → ℝ) (w : ℝ) (d : Fin (k + 1) → ℝ) :
    reluVec (packPwidFF2 pos h p w d) =
      packPwidFF2 (reluVec pos) (relu h) (reluVec p) (relu w) (reluVec d) := by
  ext j; unfold packPwidFF2; simp only [reluVec_apply]; split_ifs <;> rfl

/-! ### Section 3: Prompt, Expected Tokens, and Two-Layer Single-Head Decoder -/

/-- Input token `x_τ = [e_τ ‖ q_τ ‖ 0 ‖ 0^{k+1} ‖ 0]` (`main.tex:1487`). -/
def pwidInputToken {k : ℕ} (w : DyckWord) (hw : w.semilength = k) (τ : Fin (2 * k)) :
    Fin (pwidDim k) → ℝ :=
  let step := w.toList[τ.val]'(by rw [← w.two_mul_semilength_eq_length, hw]; exact τ.isLt)
  packPwidVec (oneHot τ) (dyckStepSign step) 0 0 0

/-- Prompt `[x_0, ..., x_{2k-1}]` for Dyck word `w` of semilength `k`. -/
def pwidPrompt {k : ℕ} (w : DyckWord) (hw : w.semilength = k) : List (Fin (pwidDim k) → ℝ) :=
  (List.finRange (2 * k)).map (pwidInputToken w hw)

theorem pwidPrompt_length {k : ℕ} (w : DyckWord) (hw : w.semilength = k) :
    (pwidPrompt w hw).length = 2 * k := by
  simp [pwidPrompt]

theorem pwidPrompt_getElem {k : ℕ} (w : DyckWord) (hw : w.semilength = k) (τ : Fin (2 * k)) :
    (pwidPrompt w hw)[τ.val]'(by rw [pwidPrompt_length]; exact τ.isLt) = pwidInputToken w hw τ := by
  simp [pwidPrompt]

/-- Initial CoT token `y_0`: `pos = optPos 0`, `q = 0`, shifted height `ht = 1` (`s_0 + 1`),
`p_0 = 1` (root at depth 0), `p_j = 0` (`j ≥ 1`), and `wd = 1`. -/
def pwidInitToken (k : ℕ) : Fin (pwidDim k) → ℝ :=
  packPwidVec (optPos 0) 0 1 (fun j ↦ if j.val = 0 then 1 else 0) 1

/-- Expected `t`-th CoT token `y_t` (`0 ≤ t ≤ 2k`). -/
def pwidExpectedToken {k : ℕ} (w : DyckWord) (t : ℕ) : Fin (pwidDim k) → ℝ :=
  packPwidVec (optPos t) 0 ((dyckOrdinate w t + 1 : ℕ) : ℝ)
    (fun j ↦ (pwidLevelCount w t j.val : ℝ)) (pwidRunningMax w t : ℝ)

/-- Layer 1 Head 0 (`main.tex:1493`): matches `pos` against `pos` and copies `q_t`. -/
def pwidHead1 (k : ℕ) : AttentionHead (pwidDim k) (2 * k) (pwidDim k) where
  Q := BilinProj.ofLinear
    { toFun := pwidPos
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  K := linToMatrix
    { toFun := pwidPos
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  V := linToMatrix
    { toFun := fun v ↦ packPwidVec 0 (pwidQ v) 0 0 0
      map_add' := fun x y ↦ by simp [packPwidVec_add]
      map_smul' := fun a x ↦ by simp [packPwidVec_smul] }

/-- Layer 1 FFN implementing Lemma `lem:addonetospecificheight` (`main.tex:1376-1423, 1493`) and
advancing `pos ← S pos`. -/
def pwidW1_1 (k : ℕ) : BilinProj (pwidDim k) (pwidFF1Dim k) :=
  BilinProj.ofLinear
    { toFun := fun v ↦
        packPwidFF1 (pwidPos v) (pwidQ v) (-pwidQ v) (pwidHt v) (pwidP v) (pwidWd v)
          (fun r ↦ pwidHt v - (r.val : ℝ) * pwidQ v)
          (fun r ↦ pwidHt v - ((r.val + 1 : ℕ) : ℝ) * pwidQ v)
          (fun r ↦ pwidHt v - ((r.val + 2 : ℕ) : ℝ) * pwidQ v)
      map_add' := fun x y ↦ by
        simp only [pwidPos_add, pwidQ_add, pwidHt_add, pwidP_add, pwidWd_add, packPwidFF1_add]
        congr 1
        · ring
        · ext r; simp only [Pi.add_apply]; ring
        · ext r; simp only [Pi.add_apply]; ring
        · ext r; simp only [Pi.add_apply]; ring
      map_smul' := fun a x ↦ by
        simp only [pwidPos_smul, pwidQ_smul, pwidHt_smul, pwidP_smul, pwidWd_smul,
          packPwidFF1_smul, RingHom.id_apply]
        congr 1
        · ring
        · ext r; simp only [Pi.smul_apply, smul_eq_mul]; ring
        · ext r; simp only [Pi.smul_apply, smul_eq_mul]; ring
        · ext r; simp only [Pi.smul_apply, smul_eq_mul]; ring }

/-- Layer 1 FFN second projection `W₂^{(1)}` for `pwidDecoder`. -/
def pwidW2_1 (k : ℕ) : BilinProj (pwidFF1Dim k) (pwidDim k) :=
  BilinProj.ofLinear
    { toFun := fun h ↦
        let pos : Fin (2 * k) → ℝ := fun i ↦
          h ⟨i.val, by have := i.isLt; dsimp only [pwidFF1Dim]; omega⟩
        let qp := h ⟨2 * k, by dsimp only [pwidFF1Dim]; omega⟩
        let qn := h ⟨2 * k + 1, by dsimp only [pwidFF1Dim]; omega⟩
        let ht := h ⟨2 * k + 2, by dsimp only [pwidFF1Dim]; omega⟩
        let p : Fin (k + 1) → ℝ := fun i ↦
          h ⟨2 * k + 3 + i.val, by have := i.isLt; dsimp only [pwidFF1Dim]; omega⟩
        let wd := h ⟨3 * k + 4, by dsimp only [pwidFF1Dim]; omega⟩
        let pOut : Fin (k + 1) → ℝ := fun i ↦
          if hi : i.val = 0 then p i
          else
            let r := i.val - 1
            p i +
              h ⟨3 * k + 5 + r, by have := i.isLt; dsimp only [pwidFF1Dim]; omega⟩ -
              2 * h ⟨4 * k + 5 + r, by have := i.isLt; dsimp only [pwidFF1Dim]; omega⟩ +
              h ⟨5 * k + 5 + r, by have := i.isLt; dsimp only [pwidFF1Dim]; omega⟩
        packPwidVec (shiftVec pos) (qp - qn) (ht + qp - qn) pOut wd
      map_add' := fun x y ↦ by
        simp only [Pi.add_apply, packPwidVec_add]
        have hsh : shiftVec (fun i : Fin (2 * k) ↦
            x ⟨i.val, by have := i.isLt; dsimp only [pwidFF1Dim]; omega⟩ +
            y ⟨i.val, by have := i.isLt; dsimp only [pwidFF1Dim]; omega⟩) =
            shiftVec (fun i : Fin (2 * k) ↦
              x ⟨i.val, by have := i.isLt; dsimp only [pwidFF1Dim]; omega⟩) +
            shiftVec (fun i : Fin (2 * k) ↦
              y ⟨i.val, by have := i.isLt; dsimp only [pwidFF1Dim]; omega⟩) :=
          shiftVec_add _ _
        rw [hsh]
        congr 1
        · ring
        · ring
        · ext i; simp only [Pi.add_apply]; split_ifs <;> ring
      map_smul' := fun a x ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, packPwidVec_smul, RingHom.id_apply]
        have hsh : shiftVec (fun i : Fin (2 * k) ↦
            a * x ⟨i.val, by have := i.isLt; dsimp only [pwidFF1Dim]; omega⟩) =
            a • shiftVec (fun i : Fin (2 * k) ↦
              x ⟨i.val, by have := i.isLt; dsimp only [pwidFF1Dim]; omega⟩) :=
          shiftVec_smul a _
        rw [hsh]
        congr 1
        · ring
        · ring
        · ext i; simp only [Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring }

/-- Layer 1 of `pwidDecoder`. -/
def pwidLayer1 (k : ℕ) : DecoderLayer (pwidDim k) 1 where
  dK := 2 * k
  dV := pwidDim k
  dFF := pwidFF1Dim k
  heads := ![pwidHead1 k]
  W_O := Matrix.of fun i p ↦ if p.2 = i then 1 else 0
  W1 := pwidW1_1 k
  W2 := pwidW2_1 k

/-- Layer 2 FFN implementing repaired Lemma `lem:addwidplus1` (`main.tex:1442-1476, 1495`) and
clearing `q ← 0`. -/
def pwidW1_2 (k : ℕ) : BilinProj (pwidDim k) (pwidFF2Dim k) :=
  BilinProj.ofLinear
    { toFun := fun v ↦
        packPwidFF2 (pwidPos v) (pwidHt v) (pwidP v) (pwidWd v)
          (fun j ↦ pwidP v j - pwidWd v)
      map_add' := fun x y ↦ by
        simp only [pwidPos_add, pwidHt_add, pwidP_add, pwidWd_add, packPwidFF2_add]
        congr 1; ext j; simp only [Pi.add_apply]; ring
      map_smul' := fun a x ↦ by
        simp only [pwidPos_smul, pwidHt_smul, pwidP_smul, pwidWd_smul, packPwidFF2_smul,
          RingHom.id_apply]
        congr 1; ext j; simp only [Pi.smul_apply, smul_eq_mul]; ring }

/-- Layer 2 FFN second projection `W₂^{(2)}` for `pwidDecoder`. -/
def pwidW2_2 (k : ℕ) : BilinProj (pwidFF2Dim k) (pwidDim k) :=
  BilinProj.ofLinear
    { toFun := fun h ↦
        packPwidVec
          (fun i ↦ h ⟨i.val, by have := i.isLt; dsimp only [pwidFF2Dim]; omega⟩)
          0
          (h ⟨2 * k, by dsimp only [pwidFF2Dim]; omega⟩)
          (fun j ↦ h ⟨2 * k + 1 + j.val, by have := j.isLt; dsimp only [pwidFF2Dim]; omega⟩)
          (h ⟨3 * k + 2, by dsimp only [pwidFF2Dim]; omega⟩ +
            ∑ j : Fin (k + 1),
              h ⟨3 * k + 3 + j.val, by have := j.isLt; dsimp only [pwidFF2Dim]; omega⟩)
      map_add' := fun x y ↦ by
        simp only [Pi.add_apply, packPwidVec_add, add_zero, Finset.sum_add_distrib]
        congr 1; ring
      map_smul' := fun a x ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, packPwidVec_smul, mul_zero, ← Finset.mul_sum,
          RingHom.id_apply]
        congr 1; ring }

/-- Layer 2 of `pwidDecoder`. -/
def pwidLayer2 (k : ℕ) : DecoderLayer (pwidDim k) 1 :=
  DecoderLayer.trivialAttn (pwidDim k) 1 (pwidFF2Dim k) (pwidW1_2 k) (pwidW2_2 k)

/-- Uniform two-layer, single-head Transformer decoder for Dyck path width (`thm:cotwidofpath`,
`main.tex:1478-1496`) on all Dyck words of semilength `k` (length `n = 2k`). -/
def pwidDecoder (k : ℕ) : TransformerDecoder (pwidDim k) 2 1 where
  layers := ![pwidLayer1 k, pwidLayer2 k]

/-! ### Section 4: Step-by-Step Verification (`thm:cotwidofpath`) -/

private theorem pwidLayer1_attnOut_eq {k m : ℕ} (hm : 0 < m)
    (seq : Fin m → Fin (pwidDim k) → ℝ) :
    (pwidLayer1 k).attnOut hm seq = (pwidHead1 k).eval hm seq := by
  rw [DecoderLayer.attnOut_oneHead]
  ext i
  change (∑ x : Fin (pwidDim k), (if x = i then (1 : ℝ) else 0) * (pwidHead1 k).eval hm seq x) =
    (pwidHead1 k).eval hm seq i
  simp

private theorem pwidHead1_score {k : ℕ} (α q : Fin (pwidDim k) → ℝ) :
    dotProduct ((pwidHead1 k).K.mulVec α) ((pwidHead1 k).Q.eval q) =
      dotProduct (pwidPos α) (pwidPos q) := by
  simp only [pwidHead1, linToMatrix_mulVec, BilinProj.eval_ofLinear]; rfl

private theorem pwidLayer1_ffn_pack {k : ℕ} (pos : Fin (2 * k) → ℝ) (q ht : ℝ)
    (p : Fin (k + 1) → ℝ) (wd : ℝ) :
    (pwidLayer1 k).W2.eval (reluVec ((pwidLayer1 k).W1.eval (packPwidVec pos q ht p wd))) =
      packPwidVec
        (shiftVec (reluVec pos))
        (relu q - relu (-q))
        (relu ht + relu q - relu (-q))
        (fun i ↦
          if i.val = 0 then relu (p i)
          else
            relu (p i) +
              relu (ht - ((i.val - 1 : ℕ) : ℝ) * q) -
              2 * relu (ht - (i.val : ℝ) * q) +
              relu (ht - ((i.val + 1 : ℕ) : ℝ) * q))
        (relu wd) := by
  change (pwidW2_1 k).eval (reluVec ((pwidW1_1 k).eval (packPwidVec pos q ht p wd))) = _
  simp only [pwidW1_1, pwidW2_1, BilinProj.eval_ofLinear, LinearMap.coe_mk, AddHom.coe_mk,
    pwidPos_pack, pwidQ_pack, pwidHt_pack, pwidP_pack, pwidWd_pack, reluVec_packPwidFF1]
  congr 1
  · congr 1; ext i; simp [packPwidFF1, i.isLt]
  · unfold packPwidFF1
    have h0 : ¬ (2 * k + 1 < 2 * k) := by omega
    simp [h0]
  · unfold packPwidFF1
    have h0a : ¬ (2 * k + 2 < 2 * k) := by omega
    have h0b : ¬ (2 * k + 1 < 2 * k) := by omega
    simp [h0a, h0b]
  · ext i
    by_cases hi : i.val = 0
    · simp only [hi, ↓reduceIte, ↓reduceDIte]
      unfold packPwidFF1
      dsimp only
      have h0 : ¬ (2 * k + 3 + 0 < 2 * k) := by omega
      have h1 : 2 * k + 3 + 0 ≠ 2 * k := by omega
      have h2 : 2 * k + 3 + 0 ≠ 2 * k + 1 := by omega
      have h3 : 2 * k + 3 + 0 ≠ 2 * k + 2 := by omega
      have h4 : 2 * k + 3 + 0 < 3 * k + 4 := by omega
      rw [dite_eq_right h0, dite_eq_right h1, dite_eq_right h2, dite_eq_right h3, dite_eq_left h4]
      simp only [reluVec_apply]
      congr 2; exact Fin.ext (by dsimp only; omega)
    · simp only [hi, ↓reduceIte, ↓reduceDIte]
      have hi1 : 1 ≤ i.val := by omega
      have hp_eq : packPwidFF1 (reluVec pos) (relu q) (relu (-q)) (relu ht) (reluVec p) (relu wd)
          (reluVec fun r : Fin k ↦ ht - (r.val : ℝ) * q)
          (reluVec fun r : Fin k ↦ ht - ((r.val + 1 : ℕ) : ℝ) * q)
          (reluVec fun r : Fin k ↦ ht - ((r.val + 2 : ℕ) : ℝ) * q)
          ⟨2 * k + 3 + i.val, by have := i.isLt; dsimp only [pwidFF1Dim]; omega⟩ = relu (p i) := by
        unfold packPwidFF1
        have h0 : ¬ (2 * k + 3 + i.val < 2 * k) := by omega
        have h1 : 2 * k + 3 + i.val ≠ 2 * k := by omega
        have h2 : 2 * k + 3 + i.val ≠ 2 * k + 1 := by omega
        have h3 : 2 * k + 3 + i.val ≠ 2 * k + 2 := by omega
        have h4 : 2 * k + 3 + i.val < 3 * k + 4 := by omega
        simp [h0, h1, h2, h3, h4]
      have hpls0_eq : packPwidFF1 (reluVec pos) (relu q) (relu (-q)) (relu ht) (reluVec p) (relu wd)
          (reluVec fun r : Fin k ↦ ht - (r.val : ℝ) * q)
          (reluVec fun r : Fin k ↦ ht - ((r.val + 1 : ℕ) : ℝ) * q)
          (reluVec fun r : Fin k ↦ ht - ((r.val + 2 : ℕ) : ℝ) * q)
          ⟨3 * k + 5 + (i.val - 1), by have := i.isLt; dsimp only [pwidFF1Dim]; omega⟩ =
          relu (ht - ((i.val - 1 : ℕ) : ℝ) * q) := by
        unfold packPwidFF1
        have h0 : ¬ (3 * k + 5 + (i.val - 1) < 2 * k) := by omega
        have h1 : 3 * k + 5 + (i.val - 1) ≠ 2 * k := by omega
        have h2 : 3 * k + 5 + (i.val - 1) ≠ 2 * k + 1 := by omega
        have h3 : 3 * k + 5 + (i.val - 1) ≠ 2 * k + 2 := by omega
        have h4 : ¬ (3 * k + 5 + (i.val - 1) < 3 * k + 4) := by omega
        have h5 : 3 * k + 5 + (i.val - 1) ≠ 3 * k + 4 := by omega
        have h6 : 3 * k + 5 + (i.val - 1) < 4 * k + 5 := by have := i.isLt; omega
        simp [h0, h1, h2, h3, h4, h5, h6]
      have hpls1_eq : packPwidFF1 (reluVec pos) (relu q) (relu (-q)) (relu ht) (reluVec p) (relu wd)
          (reluVec fun r : Fin k ↦ ht - (r.val : ℝ) * q)
          (reluVec fun r : Fin k ↦ ht - ((r.val + 1 : ℕ) : ℝ) * q)
          (reluVec fun r : Fin k ↦ ht - ((r.val + 2 : ℕ) : ℝ) * q)
          ⟨4 * k + 5 + (i.val - 1), by have := i.isLt; dsimp only [pwidFF1Dim]; omega⟩ =
          relu (ht - (i.val : ℝ) * q) := by
        unfold packPwidFF1
        dsimp only
        have h0 : ¬ (4 * k + 5 + (i.val - 1) < 2 * k) := by omega
        have h1 : 4 * k + 5 + (i.val - 1) ≠ 2 * k := by omega
        have h2 : 4 * k + 5 + (i.val - 1) ≠ 2 * k + 1 := by omega
        have h3 : 4 * k + 5 + (i.val - 1) ≠ 2 * k + 2 := by omega
        have h4 : ¬ (4 * k + 5 + (i.val - 1) < 3 * k + 4) := by omega
        have h5 : 4 * k + 5 + (i.val - 1) ≠ 3 * k + 4 := by omega
        have h6 : ¬ (4 * k + 5 + (i.val - 1) < 4 * k + 5) := by omega
        have h7 : 4 * k + 5 + (i.val - 1) < 5 * k + 5 := by have := i.isLt; omega
        rw [dite_eq_right h0, dite_eq_right h1, dite_eq_right h2, dite_eq_right h3,
          dite_eq_right h4, dite_eq_right h5, dite_eq_right h6, dite_eq_left h7]
        simp only [reluVec_apply]
        congr 2; rw [show 4 * k + 5 + (i.val - 1) - (4 * k + 5) + 1 = i.val by omega]
      have hpls2_eq : packPwidFF1 (reluVec pos) (relu q) (relu (-q)) (relu ht) (reluVec p) (relu wd)
          (reluVec fun r : Fin k ↦ ht - (r.val : ℝ) * q)
          (reluVec fun r : Fin k ↦ ht - ((r.val + 1 : ℕ) : ℝ) * q)
          (reluVec fun r : Fin k ↦ ht - ((r.val + 2 : ℕ) : ℝ) * q)
          ⟨5 * k + 5 + (i.val - 1), by have := i.isLt; dsimp only [pwidFF1Dim]; omega⟩ =
          relu (ht - ((i.val + 1 : ℕ) : ℝ) * q) := by
        unfold packPwidFF1
        dsimp only
        have h0 : ¬ (5 * k + 5 + (i.val - 1) < 2 * k) := by omega
        have h1 : 5 * k + 5 + (i.val - 1) ≠ 2 * k := by omega
        have h2 : 5 * k + 5 + (i.val - 1) ≠ 2 * k + 1 := by omega
        have h3 : 5 * k + 5 + (i.val - 1) ≠ 2 * k + 2 := by omega
        have h4 : ¬ (5 * k + 5 + (i.val - 1) < 3 * k + 4) := by omega
        have h5 : 5 * k + 5 + (i.val - 1) ≠ 3 * k + 4 := by omega
        have h6 : ¬ (5 * k + 5 + (i.val - 1) < 4 * k + 5) := by omega
        have h7 : ¬ (5 * k + 5 + (i.val - 1) < 5 * k + 5) := by omega
        rw [dite_eq_right h0, dite_eq_right h1, dite_eq_right h2, dite_eq_right h3,
          dite_eq_right h4, dite_eq_right h5, dite_eq_right h6, dite_eq_right h7]
        simp only [reluVec_apply]
        congr 2; rw [show 5 * k + 5 + (i.val - 1) - (5 * k + 5) + 2 = i.val + 1 by omega]
      rw [hp_eq, hpls0_eq, hpls1_eq, hpls2_eq]
  · unfold packPwidFF1
    have h0 : ¬ (3 * k + 4 < 2 * k) := by omega
    have h1 : 3 * k + 4 ≠ 2 * k := by omega
    have h2 : 3 * k + 4 ≠ 2 * k + 1 := by omega
    have h3 : 3 * k + 4 ≠ 2 * k + 2 := by omega
    simp [h0, h1, h2, h3]

private theorem pwidLayer2_ffn_pack {k : ℕ} (pos : Fin (2 * k) → ℝ) (q ht : ℝ)
    (p : Fin (k + 1) → ℝ) (wd : ℝ) :
    (pwidW2_2 k).eval (reluVec ((pwidW1_2 k).eval (packPwidVec pos q ht p wd))) =
      packPwidVec (reluVec pos) 0 (relu ht) (reluVec p)
        (relu wd + ∑ j : Fin (k + 1), relu (p j - wd)) := by
  simp only [pwidW1_2, pwidW2_2, BilinProj.eval_ofLinear, LinearMap.coe_mk, AddHom.coe_mk,
    pwidPos_pack, pwidHt_pack, pwidP_pack, pwidWd_pack, reluVec_packPwidFF2]
  congr 1
  · ext i; simp [packPwidFF2, i.isLt]
  · unfold packPwidFF2; simp
  · ext j; unfold packPwidFF2
    have h0 : ¬ (2 * k + 1 + j.val < 2 * k) := by omega
    have h1 : 2 * k + 1 + j.val ≠ 2 * k := by omega
    have h2 : 2 * k + 1 + j.val < 3 * k + 2 := by omega
    simp [h0, h1, h2]
  · congr 1
    · unfold packPwidFF2
      have h0 : ¬ (3 * k + 2 < 2 * k) := by omega
      have h1 : 3 * k + 2 ≠ 2 * k := by omega
      simp [h0, h1]
    · apply Finset.sum_congr rfl; intro j _
      unfold packPwidFF2
      have h0 : ¬ (3 * k + 3 + j.val < 2 * k) := by omega
      have h1 : 3 * k + 3 + j.val ≠ 2 * k := by omega
      have h2 : ¬ (3 * k + 3 + j.val < 3 * k + 2) := by omega
      have h3 : 3 * k + 3 + j.val ≠ 3 * k + 2 := by omega
      simp [h0, h1, h2, h3]

private theorem pulse_nat_eq_one_iff (h m : ℕ) (hm : 1 ≤ m) :
    relu ((h : ℝ) - ((m - 1 : ℕ) : ℝ)) - 2 * relu ((h : ℝ) - (m : ℝ)) +
      relu ((h : ℝ) - ((m + 1 : ℕ) : ℝ)) =
    if m = h then 1 else 0 := by
  have hm1 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub hm, Nat.cast_one]
  rw [hm1]
  by_cases hlt : h < m
  · have h1 : (h : ℝ) ≤ (m : ℝ) - 1 := by exact_mod_cast (by omega : h ≤ m - 1)
    have hne : m ≠ h := by omega
    rw [ite_eq_right hne, relu_of_nonpos (by linarith), relu_of_nonpos (by linarith),
      relu_of_nonpos (by push_cast; linarith)]
    ring
  · by_cases heq : m = h
    · subst heq
      rw [ite_eq_left rfl, show (m : ℝ) - ((m : ℝ) - 1) = 1 by ring, sub_self,
        show (m : ℝ) - ((m + 1 : ℕ) : ℝ) = -1 by push_cast; ring,
        relu_of_nonneg (by norm_num), relu_of_nonneg le_rfl, relu_of_nonpos (by norm_num)]
      ring
    · have hgt : m + 1 ≤ h := by omega
      have h2 : ((m + 1 : ℕ) : ℝ) ≤ (h : ℝ) := by exact_mod_cast hgt
      rw [ite_eq_right heq, relu_of_nonneg (by push_cast at h2; linarith),
        relu_of_nonneg (by push_cast at h2; linarith), relu_of_nonneg (by linarith)]
      push_cast; ring

/-- Main step-by-step induction for Theorem `thm:cotwidofpath`: for every Dyck word `w` of
semilength `k` and `0 ≤ t ≤ 2k`, the `t`-th CoT token generated by `pwidDecoder k` equals
`pwidExpectedToken w t`. -/
theorem pwidDecoder_cotOutput_eq {k : ℕ} (w : DyckWord) (hw : w.semilength = k) :
    ∀ t : ℕ, t ≤ 2 * k →
      (pwidDecoder k).cotOutput (pwidPrompt w hw) (pwidInitToken k) t =
        pwidExpectedToken w t := by
  intro t
  induction t using Nat.strong_induction_on with
  | ind t ih =>
      intro ht
      cases t with
      | zero =>
          rw [TransformerDecoder.cotOutput_zero]
          unfold pwidInitToken pwidExpectedToken
          simp only [dyckOrdinate_zero, zero_add, Nat.cast_one, pwidRunningMax_zero]
          congr 1; ext j; rw [pwidLevelCount_zero_step]; split_ifs <;> simp
      | succ t =>
          have htlt : t < 2 * k := by omega
          have htlt_w : t < w.toList.length := by
            rw [← w.two_mul_semilength_eq_length, hw]; exact htlt
          rw [TransformerDecoder.cotOutput_succ, TransformerDecoder.nextToken_eq,
            TransformerDecoder.evalSeq_two]
          set ctx := (pwidDecoder k).cotTokens (pwidPrompt w hw) (pwidInitToken k) t
          have hlen : ctx.length = 2 * k + t + 1 := by simp [ctx, pwidPrompt_length]
          have hpos : 0 < ctx.length := by omega
          set seq0 : Fin ctx.length → Fin (pwidDim k) → ℝ := fun idx ↦ ctx[idx.val]
          have hseq0_in : ∀ τ : Fin (2 * k),
              seq0 ⟨τ.val, by omega⟩ = pwidInputToken w hw τ := by
            intro τ
            simp only [seq0, ctx]
            have hget := TransformerDecoder.cotTokens_getElem_prompt (pwidDecoder k)
              (pwidPrompt w hw) (pwidInitToken k) t τ.val (by rw [pwidPrompt_length]; exact τ.isLt)
            rw [hget, pwidPrompt_getElem]
          have hseq0_cot : ∀ s : ℕ, (hs : s ≤ t) →
              seq0 ⟨2 * k + s, by omega⟩ = pwidExpectedToken w s := by
            intro s hs
            simp only [seq0, ctx]
            have hidx : (pwidPrompt w hw).length + s = 2 * k + s := by rw [pwidPrompt_length]
            have hget := TransformerDecoder.cotTokens_getElem_cot (pwidDecoder k)
              (pwidPrompt w hw) (pwidInitToken k) t s hs
            rw [← ih s (Nat.lt_succ_of_le hs) (by omega)]
            simpa [hidx] using hget
          have hlast_idx : (⟨ctx.length - 1, Nat.sub_lt hpos Nat.one_pos⟩ : Fin ctx.length) =
              ⟨2 * k + t, by omega⟩ := Fin.ext (by dsimp only; omega)
          have hseq0_last : seq0 ⟨ctx.length - 1, Nat.sub_lt hpos Nat.one_pos⟩ =
              pwidExpectedToken w t := by
            rw [hlast_idx, hseq0_cot t le_rfl]
          -- Evaluate Layer 2 via trivialAttn on `seq1 last`
          change (pwidLayer2 k).evalSeq ((pwidLayer1 k).evalSeq seq0)
              ⟨ctx.length - 1, Nat.sub_lt hpos Nat.one_pos⟩ = pwidExpectedToken w (t + 1)
          rw [pwidLayer2, DecoderLayer.evalSeq_trivialAttn]
          have hL1_eq : (pwidLayer1 k).evalSeq seq0
              ⟨ctx.length - 1, Nat.sub_lt hpos Nat.one_pos⟩ =
              (pwidLayer1 k).eval hpos seq0 := by
            rw [DecoderLayer.evalSeq_eq]
            have hcast : ∀ (m₁ m₂ : ℕ) (hm : m₁ = m₂) (h1 : 0 < m₁) (h2 : 0 < m₂)
                (s₁ : Fin m₁ → Fin (pwidDim k) → ℝ) (s₂ : Fin m₂ → Fin (pwidDim k) → ℝ),
                (∀ i : Fin m₁, s₁ i = s₂ ⟨i.val, by omega⟩) →
                (pwidLayer1 k).eval h1 s₁ = (pwidLayer1 k).eval h2 s₂ := by
              rintro m₁ _ rfl h1 h2 s₁ s₂ hs
              have : s₁ = s₂ := funext hs; rw [this]
            exact hcast _ _ (by dsimp only; omega) _ _ _ _ fun i ↦ rfl
          rw [hL1_eq, DecoderLayer.eval_eq, pwidLayer1_attnOut_eq]
          set tF : Fin (2 * k) := ⟨t, htlt⟩
          have hH1_arg : uhaArgmax hpos (fun i ↦
              dotProduct ((pwidHead1 k).K.mulVec (seq0 i))
                ((pwidHead1 k).Q.eval (seq0 ⟨ctx.length - 1, Nat.sub_lt hpos Nat.one_pos⟩))) =
              ⟨t, by omega⟩ := by
            rw [uhaArgmax_eq_iff]
            have hsc : ∀ idx : Fin ctx.length,
                dotProduct ((pwidHead1 k).K.mulVec (seq0 idx))
                  ((pwidHead1 k).Q.eval (seq0 ⟨ctx.length - 1, Nat.sub_lt hpos Nat.one_pos⟩)) =
                pwidPos (seq0 idx) tF := by
              intro idx
              rw [pwidHead1_score, hseq0_last]
              simp only [pwidExpectedToken, pwidPos_pack, optPos_of_lt htlt,
                dotProduct_oneHot_right]
              rfl
            have hsc_t : pwidPos (seq0 ⟨t, by omega⟩) tF = 1 := by
              rw [hseq0_in tF]; simp [pwidInputToken]
            refine ⟨fun idx ↦ ?_, fun idx hlt ↦ ?_⟩
            · rw [hsc idx, hsc ⟨t, by omega⟩, hsc_t]
              by_cases hin : idx.val < 2 * k
              · set τ : Fin (2 * k) := ⟨idx.val, hin⟩
                have heq : idx = ⟨τ.val, by omega⟩ := Fin.ext rfl
                rw [heq, hseq0_in τ]
                simp only [pwidInputToken, pwidPos_pack, oneHot_apply]; split_ifs <;> norm_num
              · set s := idx.val - 2 * k
                have hs : s ≤ t := by omega
                have heq : idx = ⟨2 * k + s, by omega⟩ := Fin.ext (by dsimp [s]; omega)
                rw [heq, hseq0_cot s hs]
                simp only [pwidExpectedToken, pwidPos_pack, optPos_of_lt (by omega : s < 2 * k),
                  oneHot_apply]
                split_ifs <;> norm_num
            · rw [hsc idx, hsc ⟨t, by omega⟩, hsc_t]
              have hlt' : idx.val < t := hlt
              have hin : idx.val < 2 * k := by omega
              set τ : Fin (2 * k) := ⟨idx.val, hin⟩
              have heq : idx = ⟨τ.val, by omega⟩ := Fin.ext rfl
              rw [heq, hseq0_in τ]
              have hne : tF ≠ τ := fun h ↦ by
                have hv := congrArg Fin.val h; dsimp [tF, τ] at hv; omega
              simp [pwidInputToken, oneHot_apply_ne hne]
          have hH1_eval : (pwidHead1 k).eval hpos seq0 =
              packPwidVec 0 (dyckStepSign w.toList[t]) 0 0 0 := by
            rw [AttentionHead.eval_eq, hH1_arg, hseq0_in tF]
            simp [pwidHead1, linToMatrix_mulVec, pwidInputToken, tF]
          rw [hH1_eval, hseq0_last, pwidExpectedToken, packPwidVec_add]
          simp only [zero_add, add_zero]
          rw [pwidLayer1_ffn_pack]
          have hpos_next : shiftVec (reluVec (optPos (n := 2 * k) t)) = optPos (t + 1) := by
            rw [reluVec_of_nonneg (optPos_nonneg t), shiftVec_optPos htlt]
          rw [hpos_next, relu_of_nonneg (Nat.cast_nonneg _), relu_of_nonneg (Nat.cast_nonneg _)]
          cases hstep : w.toList[t] with
          | U =>
              have hord_next : dyckOrdinate w (t + 1) = dyckOrdinate w t + 1 :=
                dyckOrdinate_succ_U htlt_w hstep
              have hord_le : dyckOrdinate w t + 1 ≤ k := by
                rw [← hw, ← hord_next]; exact dyckOrdinate_le_semilength w (t + 1)
              have hp_eq : (fun i : Fin (k + 1) ↦
                  if i.val = 0 then relu (pwidLevelCount w t i.val : ℝ)
                  else relu (pwidLevelCount w t i.val : ℝ) +
                    relu (((dyckOrdinate w t + 1 : ℕ) : ℝ) -
                      ((i.val - 1 : ℕ) : ℝ) * dyckStepSign .U) -
                    2 * relu (((dyckOrdinate w t + 1 : ℕ) : ℝ) - (i.val : ℝ) * dyckStepSign .U) +
                    relu (((dyckOrdinate w t + 1 : ℕ) : ℝ) -
                      ((i.val + 1 : ℕ) : ℝ) * dyckStepSign .U)) =
                  fun i : Fin (k + 1) ↦ (pwidLevelCount w (t + 1) i.val : ℝ) := by
                ext i
                rw [dyckStepSign_U, mul_one, mul_one, mul_one, relu_of_nonneg (Nat.cast_nonneg _),
                  pwidLevelCount_succ_U htlt_w hstep i.val]
                by_cases hi : i.val = 0
                · simp [hi]
                · simp only [hi, ↓reduceIte]
                  have hpulse := pulse_nat_eq_one_iff (dyckOrdinate w t + 1) i.val (by omega)
                  have hrearr :
                      (pwidLevelCount w t i.val : ℝ) +
                        relu (((dyckOrdinate w t + 1 : ℕ) : ℝ) - ((i.val - 1 : ℕ) : ℝ)) -
                        2 * relu (((dyckOrdinate w t + 1 : ℕ) : ℝ) - (i.val : ℝ)) +
                        relu (((dyckOrdinate w t + 1 : ℕ) : ℝ) - ((i.val + 1 : ℕ) : ℝ)) =
                      (pwidLevelCount w t i.val : ℝ) +
                        (relu (((dyckOrdinate w t + 1 : ℕ) : ℝ) - ((i.val - 1 : ℕ) : ℝ)) -
                          2 * relu (((dyckOrdinate w t + 1 : ℕ) : ℝ) - (i.val : ℝ)) +
                          relu (((dyckOrdinate w t + 1 : ℕ) : ℝ) - ((i.val + 1 : ℕ) : ℝ))) := by
                    ring
                  rw [hrearr, hpulse]
                  split_ifs <;> simp
              rw [hp_eq, dyckStepSign_U, relu_of_nonneg (by norm_num),
                relu_of_nonpos (by norm_num), sub_zero, pwidLayer2_ffn_pack]
              rw [reluVec_of_nonneg (optPos_nonneg (t + 1)),
                relu_of_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (dyckOrdinate w t + 1)]),
                reluVec_of_nonneg (fun j ↦ Nat.cast_nonneg _),
                relu_of_nonneg (Nat.cast_nonneg _)]
              set lstar : Fin (k + 1) := ⟨dyckOrdinate w t + 1, by omega⟩
              have hsum_eq : (pwidRunningMax w t : ℝ) +
                  ∑ j : Fin (k + 1),
                    relu ((pwidLevelCount w (t + 1) j.val : ℝ) - (pwidRunningMax w t : ℝ)) =
                  (pwidRunningMax w (t + 1) : ℝ) := by
                have hother : ∀ j : Fin (k + 1), j ≠ lstar →
                    relu ((pwidLevelCount w (t + 1) j.val : ℝ) - (pwidRunningMax w t : ℝ)) = 0 := by
                  intro j hjne
                  have hne_val : j.val ≠ dyckOrdinate w t + 1 := fun hv ↦ hjne (Fin.ext hv)
                  rw [pwidLevelCount_succ_U htlt_w hstep j.val, ite_eq_right hne_val, add_zero]
                  have hle : pwidLevelCount w t j.val ≤ pwidRunningMax w t :=
                    pwidLevelCount_le_runningMax w t (by have := j.isLt; omega)
                  have hleR : (pwidLevelCount w t j.val : ℝ) ≤ (pwidRunningMax w t : ℝ) :=
                    Nat.cast_le.mpr hle
                  exact relu_of_nonpos (by linarith)
                rw [Finset.sum_eq_single lstar (fun j _ hj ↦ hother j hj)
                  (fun h ↦ (h (Finset.mem_univ _)).elim)]
                have hle_star : pwidLevelCount w t lstar.val ≤ pwidRunningMax w t :=
                  pwidLevelCount_le_runningMax w t (by dsimp [lstar]; omega)
                have hstar_val : pwidLevelCount w (t + 1) lstar.val =
                    pwidLevelCount w t lstar.val + 1 := by
                  rw [pwidLevelCount_succ_U htlt_w hstep lstar.val]
                  simp [lstar]
                have hmax_next : pwidRunningMax w (t + 1) =
                    max (pwidRunningMax w t) (pwidLevelCount w (t + 1) lstar.val) := by
                  unfold pwidRunningMax
                  apply le_antisymm
                  · rw [pwid_foldr_max_le_iff]
                    intro x hx
                    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hx
                    rw [List.mem_range] at hl
                    by_cases hll : l = dyckOrdinate w t + 1
                    · subst hll; exact le_max_right _ _
                    · rw [pwidLevelCount_succ_U htlt_w hstep l, ite_eq_right hll, add_zero]
                      exact (pwidLevelCount_le_runningMax w t (by omega)).trans (le_max_left _ _)
                  · refine max_le ?_ ?_
                    · rw [pwid_foldr_max_le_iff]
                      intro x hx
                      obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hx
                      have hle' : pwidLevelCount w t l ≤ pwidLevelCount w (t + 1) l := by
                        rw [pwidLevelCount_succ_U htlt_w hstep l]; omega
                      exact hle'.trans (pwid_le_foldr_max_of_mem (List.mem_map.mpr ⟨l, hl, rfl⟩))
                    · exact pwid_le_foldr_max_of_mem
                        (List.mem_map.mpr ⟨lstar.val, List.mem_range.mpr (by dsimp [lstar]; omega),
                          rfl⟩)
                rw [hmax_next, hstar_val, Nat.cast_max, Nat.cast_add, Nat.cast_one]
                rcases Nat.lt_or_eq_of_le hle_star with hlt | heq
                · have hleR :
                      (pwidLevelCount w t lstar.val : ℝ) + 1 ≤ (pwidRunningMax w t : ℝ) := by
                    exact_mod_cast hlt
                  rw [relu_of_nonpos (by linarith), max_eq_left hleR, add_zero]
                · rw [heq, add_sub_cancel_left, relu_of_nonneg (by norm_num),
                    max_eq_right (by linarith)]
              rw [hsum_eq]
              unfold pwidExpectedToken
              congr 1
              rw [hord_next]; push_cast; ring
          | D =>
              obtain ⟨hord_pos, hord_next⟩ := dyckOrdinate_succ_D htlt_w hstep
              have hp_eq : (fun i : Fin (k + 1) ↦
                  if i.val = 0 then relu (pwidLevelCount w t i.val : ℝ)
                  else relu (pwidLevelCount w t i.val : ℝ) +
                    relu (((dyckOrdinate w t + 1 : ℕ) : ℝ) -
                      ((i.val - 1 : ℕ) : ℝ) * dyckStepSign .D) -
                    2 * relu (((dyckOrdinate w t + 1 : ℕ) : ℝ) - (i.val : ℝ) * dyckStepSign .D) +
                    relu (((dyckOrdinate w t + 1 : ℕ) : ℝ) -
                      ((i.val + 1 : ℕ) : ℝ) * dyckStepSign .D)) =
                  fun i : Fin (k + 1) ↦ (pwidLevelCount w (t + 1) i.val : ℝ) := by
                ext i
                rw [dyckStepSign_D, relu_of_nonneg (Nat.cast_nonneg _),
                  pwidLevelCount_succ_D htlt_w hstep i.val]
                by_cases hi : i.val = 0
                · simp [hi]
                · simp only [hi, ↓reduceIte]
                  have hi1 : ((i.val - 1 : ℕ) : ℝ) = (i.val : ℝ) - 1 := by
                    rw [Nat.cast_sub (by omega), Nat.cast_one]
                  have hnn0 : 0 ≤ ((dyckOrdinate w t + 1 : ℕ) : ℝ) -
                      ((i.val - 1 : ℕ) : ℝ) * (-1) := by
                    nlinarith [Nat.cast_nonneg (α := ℝ) (dyckOrdinate w t + 1),
                      Nat.cast_nonneg (α := ℝ) (i.val - 1)]
                  have hnn1 : 0 ≤ ((dyckOrdinate w t + 1 : ℕ) : ℝ) -
                      (i.val : ℝ) * (-1) := by
                    nlinarith [Nat.cast_nonneg (α := ℝ) (dyckOrdinate w t + 1),
                      Nat.cast_nonneg (α := ℝ) i.val]
                  have hnn2 : 0 ≤ ((dyckOrdinate w t + 1 : ℕ) : ℝ) -
                      ((i.val + 1 : ℕ) : ℝ) * (-1) := by
                    nlinarith [Nat.cast_nonneg (α := ℝ) (dyckOrdinate w t + 1),
                      Nat.cast_nonneg (α := ℝ) (i.val + 1)]
                  rw [relu_of_nonneg hnn0, relu_of_nonneg hnn1, relu_of_nonneg hnn2, hi1]
                  push_cast; ring
              rw [hp_eq, dyckStepSign_D, neg_neg, relu_of_nonpos (by norm_num),
                relu_of_nonneg (by norm_num), zero_sub, add_zero, pwidLayer2_ffn_pack]
              have hht_eq : ((dyckOrdinate w t + 1 : ℕ) : ℝ) - 1 =
                  ((dyckOrdinate w (t + 1) + 1 : ℕ) : ℝ) := by
                have : dyckOrdinate w (t + 1) + 1 = dyckOrdinate w t := hord_next
                have : (dyckOrdinate w (t + 1) + 1 : ℕ) + 1 = dyckOrdinate w t + 1 := by omega
                have hR : ((dyckOrdinate w (t + 1) + 1 : ℕ) : ℝ) + 1 =
                    ((dyckOrdinate w t + 1 : ℕ) : ℝ) := by exact_mod_cast this
                linarith
              rw [hht_eq, reluVec_of_nonneg (optPos_nonneg (t + 1)),
                relu_of_nonneg (Nat.cast_nonneg _),
                reluVec_of_nonneg (fun j ↦ Nat.cast_nonneg _),
                relu_of_nonneg (Nat.cast_nonneg _)]
              have hmax_eq : pwidRunningMax w (t + 1) = pwidRunningMax w t := by
                unfold pwidRunningMax
                congr 1; apply List.map_congr_left; intro l _
                exact pwidLevelCount_succ_D htlt_w hstep l
              have hsum0 : (∑ j : Fin (k + 1),
                  relu ((pwidLevelCount w (t + 1) j.val : ℝ) - (pwidRunningMax w t : ℝ))) = 0 := by
                apply Finset.sum_eq_zero; intro j _
                rw [pwidLevelCount_succ_D htlt_w hstep j.val]
                have hle := pwidLevelCount_le_runningMax w t (l := j.val)
                  (by have := j.isLt; omega)
                have hleR : (pwidLevelCount w t j.val : ℝ) ≤ (pwidRunningMax w t : ℝ) :=
                  Nat.cast_le.mpr hle
                exact relu_of_nonpos (by linarith)
              rw [hsum0, add_zero, ← hmax_eq]
              rfl

/-- Linear projection extracting the scalar width `π_wd` as a 1-vector. -/
def pwidWdLin (k : ℕ) : (Fin (pwidDim k) → ℝ) →ₗ[ℝ] (Fin 1 → ℝ) where
  toFun v _ := pwidWd v
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem pwidWdLin_apply (k : ℕ) (v : Fin (pwidDim k) → ℝ) (i : Fin 1) :
    pwidWdLin k v i = pwidWd v := by rfl

/-- Theorem `thm:cotwidofpath` (`main.tex:613-615, 1478-1496`): for every `k : ℕ` (Dyck words of
length `n = 2k`), a single uniform two-layer, single-head unique hard-attention Transformer decoder
of dimension `2k + k + 4 = n + n / 2 + 4` computes the tree width `wd(ψ(w)) = (dyckToTree w).width`
in exactly `n = 2k` chain-of-thought steps, writing `(pwidRunningMax w t : ℝ)` into `π_wd(y_t)` at
every step `1 ≤ t ≤ 2k` and `((dyckToTree w).width : ℝ)` into `π_wd(y_{2k})`. -/
theorem thm_cotwidofpath (k : ℕ) :
    ∃ dec : TransformerDecoder (pwidDim k) 2 1,
      RealizesViaCoT dec
        (fun _ : { w : DyckWord // w.semilength = k } ↦ True)
        (fun w ↦ pwidPrompt w.1 w.2)
        (fun _ ↦ pwidInitToken k)
        (fun _ ↦ 2 * k)
        (fun w t ↦ pwidRunningMax w.1 t)
        (pwidWdLin k)
        (fun m _ ↦ (m : ℝ)) ∧
      ∀ (w : DyckWord) (hw : w.semilength = k),
        pwidWd (dec.cotOutput (pwidPrompt w hw) (pwidInitToken k) (2 * k)) =
          ((dyckToTree w).width : ℝ) := by
  refine ⟨pwidDecoder k, ?_, ?_⟩
  · rw [realizesViaCoT_iff]
    intro w _ t _ ht
    rw [pwidDecoder_cotOutput_eq w.1 w.2 t ht]
    ext _; simp [pwidWdLin_apply, pwidExpectedToken]
  · intro w hw
    rw [pwidDecoder_cotOutput_eq w hw (2 * k) le_rfl]
    simp only [pwidExpectedToken, pwidWd_pack]
    have hlen : 2 * k = w.toList.length := by rw [← hw, w.two_mul_semilength_eq_length]
    rw [hlen, pwidRunningMax_full]

end Papers.arxiv_2608_11716
