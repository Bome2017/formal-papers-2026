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
public import Papers.arxiv_2608_11716.PathAlgorithms
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# CoT Realization of Algorithm 1 (`pathToTree`, Theorem `thm:cotpathtotree`)

This module constructs the explicit uniform single-layer, two-head unique hard-attention
Transformer decoder of embedding dimension `d = m^2 + 6m` (where `m = k + 1` is the number of
tree nodes and `2k = 2(m - 1)` is the Dyck word length) that simulates Algorithm 1
(`algo:pathtotree`) in `2(m - 1)` chain-of-thought steps (`main.tex:591-593, 857-933`).

## Main definitions

* `p2tDim`: embedding dimension `m * m + 6 * m`.
* `p2tPrompt`, `p2tInitToken`, `p2tExpectedToken`: input and CoT token encodings.
* `p2tDecoder`: the uniform 1-layer, 2-head Transformer decoder.

## Main results

* `p2tDecoder_cotOutput_eq`: exact step-by-step simulation of `pathToTreeRun` for `0 ≤ t ≤ 2k`.
* `thm_cotpathtotree`: Theorem `thm:cotpathtotree` (`main.tex:591-593, 857-933`).
-/

public section

namespace Papers.arxiv_2608_11716

/-! ### Section 1: Embedding Layout and Shift Helpers -/

/-- Embedding dimension `d = m^2 + 6m` for Theorem `thm:cotpathtotree` (`main.tex:862`). -/
abbrev p2tDim (m : ℕ) : ℕ := m * m + 6 * m

/-- FFN hidden dimension `d' = 2m^2 + 6m - 2` for `m = k + 1` (`main.tex:901`). -/
abbrev p2tFFDim (k : ℕ) : ℕ := 4 * (k + 1) + (k + 1) * (k + 1) + (k + 1) * (k + 1) + 2 * k

theorem p2tFFDim_eq (k : ℕ) :
    p2tFFDim k = 2 * (k + 1) * (k + 1) + 6 * (k + 1) - 2 := by
  have h : 2 * (k + 1) * (k + 1) = (k + 1) * (k + 1) + (k + 1) * (k + 1) := by ring
  dsimp only [p2tFFDim]
  omega

/-- Downward/right coordinate shift `(S v)_b = v_{b-1}` for `b > 0`, `0` for `b = 0`
(`main.tex:905`). -/
def shiftVec {n : ℕ} (v : Fin n → ℝ) : Fin n → ℝ := fun b ↦
  if h : 0 < b.val then v ⟨b.val - 1, by omega⟩ else 0

@[simp] theorem shiftVec_zero {n : ℕ} : shiftVec (0 : Fin n → ℝ) = 0 := by
  ext b; unfold shiftVec; split_ifs <;> rfl

theorem shiftVec_add {n : ℕ} (u v : Fin n → ℝ) :
    shiftVec (u + v) = shiftVec u + shiftVec v := by
  ext b; unfold shiftVec; simp only [Pi.add_apply]; split_ifs <;> simp

theorem shiftVec_smul {n : ℕ} (a : ℝ) (v : Fin n → ℝ) :
    shiftVec (a • v) = a • shiftVec v := by
  ext b; unfold shiftVec; simp only [Pi.smul_apply, smul_eq_mul]; split_ifs <;> simp

theorem shiftVec_oneHot_lt {n : ℕ} {j : Fin n} (hj : j.val + 1 < n) :
    shiftVec (oneHot j) = oneHot ⟨j.val + 1, hj⟩ := by
  ext b
  unfold shiftVec
  by_cases hb : 0 < b.val
  · simp only [hb, ↓reduceDIte, oneHot_apply]
    by_cases h : b.val - 1 = j.val
    · have h2 : b = ⟨j.val + 1, hj⟩ := Fin.ext (by dsimp only; omega)
      simp [h2]
    · have h1 : (⟨b.val - 1, by omega⟩ : Fin n) ≠ j := fun heq ↦
        h (congrArg Fin.val heq)
      have h2 : b ≠ ⟨j.val + 1, hj⟩ := fun heq ↦ by
        have := congrArg Fin.val heq; dsimp only at this; omega
      simp [h1, h2]
  · simp only [hb, ↓reduceDIte, oneHot_apply]
    have h2 : b ≠ ⟨j.val + 1, hj⟩ := fun heq ↦ by
      have := congrArg Fin.val heq; dsimp only at this; omega
    simp [h2]

/-- Position indicator `optPos t = e_t` if `t < n` and `0` otherwise. -/
def optPos {n : ℕ} (t : ℕ) : Fin n → ℝ :=
  if h : t < n then oneHot ⟨t, h⟩ else 0

theorem optPos_of_lt {n t : ℕ} (ht : t < n) : optPos (n := n) t = oneHot ⟨t, ht⟩ := by
  unfold optPos; exact dite_eq_left ht

theorem optPos_of_ge {n t : ℕ} (ht : n ≤ t) : optPos (n := n) t = 0 := by
  unfold optPos; exact dite_eq_right (Nat.not_lt.mpr ht)

theorem optPos_nonneg {n : ℕ} (t : ℕ) (i : Fin n) : 0 ≤ optPos t i := by
  unfold optPos
  split_ifs with h
  · exact oneHot_nonneg _ i
  · exact le_rfl

theorem shiftVec_optPos {n t : ℕ} (ht : t < n) :
    shiftVec (optPos (n := n) t) = optPos (n := n) (t + 1) := by
  rw [optPos_of_lt ht]
  by_cases hnext : t + 1 < n
  · rw [optPos_of_lt hnext, shiftVec_oneHot_lt hnext]
  · rw [optPos_of_ge (by omega)]
    ext b; unfold shiftVec
    split_ifs with hb
    · rw [oneHot_apply]
      have hne : (⟨b.val - 1, by omega⟩ : Fin n) ≠ ⟨t, ht⟩ := fun heq ↦ by
        have := congrArg Fin.val heq; dsimp only at this; omega
      simp [hne]
    · rfl

/-- Selector `π_cur : ℝ^{m^2 + 6m} → ℝ^m` (`m = k + 1`). -/
def p2tCur {k : ℕ} (x : Fin (p2tDim (k + 1)) → ℝ) : Fin (k + 1) → ℝ :=
  fun i ↦ x ⟨i.val, by have := i.isLt; dsimp only [p2tDim]; nlinarith⟩

/-- Selector `π_nl : ℝ^{m^2 + 6m} → ℝ^m`. -/
def p2tNl {k : ℕ} (x : Fin (p2tDim (k + 1)) → ℝ) : Fin (k + 1) → ℝ :=
  fun i ↦ x ⟨(k + 1) + i.val, by have := i.isLt; dsimp only [p2tDim]; nlinarith⟩

/-- Selector `π_par : ℝ^{m^2 + 6m} → ℝ^m`. -/
def p2tPar {k : ℕ} (x : Fin (p2tDim (k + 1)) → ℝ) : Fin (k + 1) → ℝ :=
  fun i ↦ x ⟨2 * (k + 1) + i.val, by have := i.isLt; dsimp only [p2tDim]; nlinarith⟩

/-- Selector `π_A : ℝ^{m^2 + 6m} → ℝ^{m × m}` (row-major `a * m + b`). -/
def p2tA {k : ℕ} (x : Fin (p2tDim (k + 1)) → ℝ) : Fin (k + 1) → Fin (k + 1) → ℝ :=
  fun a b ↦ x ⟨3 * (k + 1) + a.val * (k + 1) + b.val, by
    have ha := a.isLt; have hb := b.isLt; dsimp only [p2tDim]; nlinarith⟩

/-- Selector `π_pos : ℝ^{m^2 + 6m} → ℝ^{2k}`. -/
def p2tPos {k : ℕ} (x : Fin (p2tDim (k + 1)) → ℝ) : Fin (2 * k) → ℝ :=
  fun i ↦ x ⟨3 * (k + 1) + (k + 1) * (k + 1) + i.val, by
    have := i.isLt; dsimp only [p2tDim]; nlinarith⟩

/-- Selector `π_stp : ℝ^{m^2 + 6m} → ℝ`. -/
def p2tStp {k : ℕ} (x : Fin (p2tDim (k + 1)) → ℝ) : ℝ :=
  x ⟨3 * (k + 1) + (k + 1) * (k + 1) + 2 * k, by dsimp only [p2tDim]; nlinarith⟩

/-- Selector `π_buf : ℝ^{m^2 + 6m} → ℝ^m`. -/
def p2tBuf {k : ℕ} (x : Fin (p2tDim (k + 1)) → ℝ) : Fin (k + 1) → ℝ :=
  fun i ↦ x ⟨3 * (k + 1) + (k + 1) * (k + 1) + 2 * k + 1 + i.val, by
    have := i.isLt; dsimp only [p2tDim]; nlinarith⟩

/-- Selector `π_flg : ℝ^{m^2 + 6m} → ℝ`. -/
def p2tFlg {k : ℕ} (x : Fin (p2tDim (k + 1)) → ℝ) : ℝ :=
  x ⟨4 * (k + 1) + (k + 1) * (k + 1) + 2 * k + 1, by dsimp only [p2tDim]; nlinarith⟩

@[simp] theorem p2tCur_add {k : ℕ} (x y : Fin (p2tDim (k + 1)) → ℝ) :
    p2tCur (x + y) = p2tCur x + p2tCur y := by rfl
@[simp] theorem p2tCur_smul {k : ℕ} (a : ℝ) (x : Fin (p2tDim (k + 1)) → ℝ) :
    p2tCur (a • x) = a • p2tCur x := by rfl
@[simp] theorem p2tNl_add {k : ℕ} (x y : Fin (p2tDim (k + 1)) → ℝ) :
    p2tNl (x + y) = p2tNl x + p2tNl y := by rfl
@[simp] theorem p2tNl_smul {k : ℕ} (a : ℝ) (x : Fin (p2tDim (k + 1)) → ℝ) :
    p2tNl (a • x) = a • p2tNl x := by rfl
@[simp] theorem p2tPar_add {k : ℕ} (x y : Fin (p2tDim (k + 1)) → ℝ) :
    p2tPar (x + y) = p2tPar x + p2tPar y := by rfl
@[simp] theorem p2tPar_smul {k : ℕ} (a : ℝ) (x : Fin (p2tDim (k + 1)) → ℝ) :
    p2tPar (a • x) = a • p2tPar x := by rfl
@[simp] theorem p2tA_add {k : ℕ} (x y : Fin (p2tDim (k + 1)) → ℝ) (a b : Fin (k + 1)) :
    p2tA (x + y) a b = p2tA x a b + p2tA y a b := by rfl
@[simp] theorem p2tA_smul {k : ℕ} (c : ℝ) (x : Fin (p2tDim (k + 1)) → ℝ) (a b : Fin (k + 1)) :
    p2tA (c • x) a b = c * p2tA x a b := by rfl
@[simp] theorem p2tPos_add {k : ℕ} (x y : Fin (p2tDim (k + 1)) → ℝ) :
    p2tPos (x + y) = p2tPos x + p2tPos y := by rfl
@[simp] theorem p2tPos_smul {k : ℕ} (a : ℝ) (x : Fin (p2tDim (k + 1)) → ℝ) :
    p2tPos (a • x) = a • p2tPos x := by rfl
@[simp] theorem p2tStp_add {k : ℕ} (x y : Fin (p2tDim (k + 1)) → ℝ) :
    p2tStp (x + y) = p2tStp x + p2tStp y := by rfl
@[simp] theorem p2tStp_smul {k : ℕ} (a : ℝ) (x : Fin (p2tDim (k + 1)) → ℝ) :
    p2tStp (a • x) = a * p2tStp x := by rfl
@[simp] theorem p2tBuf_add {k : ℕ} (x y : Fin (p2tDim (k + 1)) → ℝ) :
    p2tBuf (x + y) = p2tBuf x + p2tBuf y := by rfl
@[simp] theorem p2tBuf_smul {k : ℕ} (a : ℝ) (x : Fin (p2tDim (k + 1)) → ℝ) :
    p2tBuf (a • x) = a • p2tBuf x := by rfl
@[simp] theorem p2tFlg_add {k : ℕ} (x y : Fin (p2tDim (k + 1)) → ℝ) :
    p2tFlg (x + y) = p2tFlg x + p2tFlg y := by rfl
@[simp] theorem p2tFlg_smul {k : ℕ} (a : ℝ) (x : Fin (p2tDim (k + 1)) → ℝ) :
    p2tFlg (a • x) = a * p2tFlg x := by rfl

/-- Pack the eight blocks `[cur ‖ nl ‖ par ‖ A ‖ pos ‖ stp ‖ buf ‖ flg]` into `ℝ^{m^2 + 6m}`. -/
def packP2tVec {k : ℕ} (cur nl par : Fin (k + 1) → ℝ)
    (A : Fin (k + 1) → Fin (k + 1) → ℝ) (pos : Fin (2 * k) → ℝ)
    (stp : ℝ) (buf : Fin (k + 1) → ℝ) (flg : ℝ) : Fin (p2tDim (k + 1)) → ℝ := fun j ↦
  let m := k + 1
  if h0 : j.val < m then cur ⟨j.val, h0⟩
  else if h1 : j.val < 2 * m then nl ⟨j.val - m, by omega⟩
  else if h2 : j.val < 3 * m then par ⟨j.val - 2 * m, by omega⟩
  else if h3 : j.val < 3 * m + m * m then
    let idx := j.val - 3 * m
    have hidx : idx < m * m := by omega
    have ha : idx / m < m := Nat.div_lt_of_lt_mul hidx
    have hb : idx % m < m := Nat.mod_lt idx (Nat.succ_pos k)
    A ⟨idx / m, ha⟩ ⟨idx % m, hb⟩
  else if h4 : j.val < 3 * m + m * m + 2 * k then
    pos ⟨j.val - (3 * m + m * m), by omega⟩
  else if h5 : j.val = 3 * m + m * m + 2 * k then stp
  else if h6 : j.val < 4 * m + m * m + 2 * k + 1 then
    buf ⟨j.val - (3 * m + m * m + 2 * k + 1), by omega⟩
  else flg

@[simp] theorem p2tCur_pack {k : ℕ} (cur nl par : Fin (k + 1) → ℝ)
    (A : Fin (k + 1) → Fin (k + 1) → ℝ) (pos : Fin (2 * k) → ℝ)
    (stp : ℝ) (buf : Fin (k + 1) → ℝ) (flg : ℝ) :
    p2tCur (packP2tVec cur nl par A pos stp buf flg) = cur := by
  ext i; simp [p2tCur, packP2tVec, i.isLt]

@[simp] theorem p2tNl_pack {k : ℕ} (cur nl par : Fin (k + 1) → ℝ)
    (A : Fin (k + 1) → Fin (k + 1) → ℝ) (pos : Fin (2 * k) → ℝ)
    (stp : ℝ) (buf : Fin (k + 1) → ℝ) (flg : ℝ) :
    p2tNl (packP2tVec cur nl par A pos stp buf flg) = nl := by
  ext i; unfold p2tNl packP2tVec
  have h0 : ¬ (k + 1 + i.val < k + 1) := by omega
  have h1 : k + 1 + i.val < 2 * (k + 1) := by omega
  simp [h0, h1]

@[simp] theorem p2tPar_pack {k : ℕ} (cur nl par : Fin (k + 1) → ℝ)
    (A : Fin (k + 1) → Fin (k + 1) → ℝ) (pos : Fin (2 * k) → ℝ)
    (stp : ℝ) (buf : Fin (k + 1) → ℝ) (flg : ℝ) :
    p2tPar (packP2tVec cur nl par A pos stp buf flg) = par := by
  ext i; unfold p2tPar packP2tVec
  have h0 : ¬ (2 * (k + 1) + i.val < k + 1) := by omega
  have h1 : ¬ (2 * (k + 1) + i.val < 2 * (k + 1)) := by omega
  have h2 : 2 * (k + 1) + i.val < 3 * (k + 1) := by omega
  simp [h0, h1, h2]

@[simp] theorem p2tA_pack {k : ℕ} (cur nl par : Fin (k + 1) → ℝ)
    (A : Fin (k + 1) → Fin (k + 1) → ℝ) (pos : Fin (2 * k) → ℝ)
    (stp : ℝ) (buf : Fin (k + 1) → ℝ) (flg : ℝ) (a b : Fin (k + 1)) :
    p2tA (packP2tVec cur nl par A pos stp buf flg) a b = A a b := by
  unfold p2tA packP2tVec
  have ha := a.isLt; have hb := b.isLt
  have h0 : ¬ (3 * (k + 1) + a.val * (k + 1) + b.val < k + 1) := by nlinarith
  have h1 : ¬ (3 * (k + 1) + a.val * (k + 1) + b.val < 2 * (k + 1)) := by nlinarith
  have h2 : ¬ (3 * (k + 1) + a.val * (k + 1) + b.val < 3 * (k + 1)) := by nlinarith
  have h3 : 3 * (k + 1) + a.val * (k + 1) + b.val < 3 * (k + 1) + (k + 1) * (k + 1) := by nlinarith
  simp only [h0, h1, h2, h3, ↓reduceDIte]
  have hsub : 3 * (k + 1) + a.val * (k + 1) + b.val - 3 * (k + 1) =
      b.val + (k + 1) * a.val := by ring_nf; omega
  have hdiv : (3 * (k + 1) + a.val * (k + 1) + b.val - 3 * (k + 1)) / (k + 1) = a.val := by
    rw [hsub, Nat.add_mul_div_left _ _ (Nat.succ_pos k), Nat.div_eq_of_lt hb, zero_add]
  have hmod : (3 * (k + 1) + a.val * (k + 1) + b.val - 3 * (k + 1)) % (k + 1) = b.val := by
    rw [hsub, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb]
  congr 1 <;> exact Fin.ext (by assumption)

@[simp] theorem p2tPos_pack {k : ℕ} (cur nl par : Fin (k + 1) → ℝ)
    (A : Fin (k + 1) → Fin (k + 1) → ℝ) (pos : Fin (2 * k) → ℝ)
    (stp : ℝ) (buf : Fin (k + 1) → ℝ) (flg : ℝ) :
    p2tPos (packP2tVec cur nl par A pos stp buf flg) = pos := by
  ext i; unfold p2tPos packP2tVec
  have hi := i.isLt
  have h0 : ¬ (3 * (k + 1) + (k + 1) * (k + 1) + i.val < k + 1) := by nlinarith
  have h1 : ¬ (3 * (k + 1) + (k + 1) * (k + 1) + i.val < 2 * (k + 1)) := by nlinarith
  have h2 : ¬ (3 * (k + 1) + (k + 1) * (k + 1) + i.val < 3 * (k + 1)) := by nlinarith
  have h3 : ¬ (3 * (k + 1) + (k + 1) * (k + 1) + i.val < 3 * (k + 1) + (k + 1) * (k + 1)) := by
    nlinarith
  have h4 : 3 * (k + 1) + (k + 1) * (k + 1) + i.val <
      3 * (k + 1) + (k + 1) * (k + 1) + 2 * k := by omega
  simp [h0, h1, h2, h3, h4]

@[simp] theorem p2tStp_pack {k : ℕ} (cur nl par : Fin (k + 1) → ℝ)
    (A : Fin (k + 1) → Fin (k + 1) → ℝ) (pos : Fin (2 * k) → ℝ)
    (stp : ℝ) (buf : Fin (k + 1) → ℝ) (flg : ℝ) :
    p2tStp (packP2tVec cur nl par A pos stp buf flg) = stp := by
  unfold p2tStp packP2tVec
  have h0 : ¬ (3 * (k + 1) + (k + 1) * (k + 1) + 2 * k < k + 1) := by nlinarith
  have h1 : ¬ (3 * (k + 1) + (k + 1) * (k + 1) + 2 * k < 2 * (k + 1)) := by nlinarith
  have h2 : ¬ (3 * (k + 1) + (k + 1) * (k + 1) + 2 * k < 3 * (k + 1)) := by nlinarith
  have h3 : ¬ (3 * (k + 1) + (k + 1) * (k + 1) + 2 * k < 3 * (k + 1) + (k + 1) * (k + 1)) := by
    omega
  simp [h0, h1, h2, h3]

@[simp] theorem p2tBuf_pack {k : ℕ} (cur nl par : Fin (k + 1) → ℝ)
    (A : Fin (k + 1) → Fin (k + 1) → ℝ) (pos : Fin (2 * k) → ℝ)
    (stp : ℝ) (buf : Fin (k + 1) → ℝ) (flg : ℝ) :
    p2tBuf (packP2tVec cur nl par A pos stp buf flg) = buf := by
  ext i; unfold p2tBuf packP2tVec
  have hi := i.isLt
  have h0 : ¬ (3 * (k + 1) + (k + 1) * (k + 1) + 2 * k + 1 + i.val < k + 1) := by nlinarith
  have h1 : ¬ (3 * (k + 1) + (k + 1) * (k + 1) + 2 * k + 1 + i.val < 2 * (k + 1)) := by nlinarith
  have h2 : ¬ (3 * (k + 1) + (k + 1) * (k + 1) + 2 * k + 1 + i.val < 3 * (k + 1)) := by nlinarith
  have h3 : ¬ (3 * (k + 1) + (k + 1) * (k + 1) + 2 * k + 1 + i.val <
      3 * (k + 1) + (k + 1) * (k + 1)) := by omega
  have h4 : ¬ (3 * (k + 1) + (k + 1) * (k + 1) + 2 * k + 1 + i.val <
      3 * (k + 1) + (k + 1) * (k + 1) + 2 * k) := by omega
  have h5 : 3 * (k + 1) + (k + 1) * (k + 1) + 2 * k + 1 + i.val ≠
      3 * (k + 1) + (k + 1) * (k + 1) + 2 * k := by omega
  have h6 : 3 * (k + 1) + (k + 1) * (k + 1) + 2 * k + 1 + i.val <
      4 * (k + 1) + (k + 1) * (k + 1) + 2 * k + 1 := by omega
  simp [h0, h1, h2, h3, h4, h5, h6]

@[simp] theorem p2tFlg_pack {k : ℕ} (cur nl par : Fin (k + 1) → ℝ)
    (A : Fin (k + 1) → Fin (k + 1) → ℝ) (pos : Fin (2 * k) → ℝ)
    (stp : ℝ) (buf : Fin (k + 1) → ℝ) (flg : ℝ) :
    p2tFlg (packP2tVec cur nl par A pos stp buf flg) = flg := by
  unfold p2tFlg packP2tVec
  have h0 : ¬ (4 * (k + 1) + (k + 1) * (k + 1) + 2 * k + 1 < k + 1) := by nlinarith
  have h1 : ¬ (4 * (k + 1) + (k + 1) * (k + 1) + 2 * k + 1 < 2 * (k + 1)) := by nlinarith
  have h2 : ¬ (4 * (k + 1) + (k + 1) * (k + 1) + 2 * k + 1 < 3 * (k + 1)) := by nlinarith
  have h3 : ¬ (4 * (k + 1) + (k + 1) * (k + 1) + 2 * k + 1 <
      3 * (k + 1) + (k + 1) * (k + 1)) := by omega
  have h4 : ¬ (4 * (k + 1) + (k + 1) * (k + 1) + 2 * k + 1 <
      3 * (k + 1) + (k + 1) * (k + 1) + 2 * k) := by omega
  have h5 : 4 * (k + 1) + (k + 1) * (k + 1) + 2 * k + 1 ≠
      3 * (k + 1) + (k + 1) * (k + 1) + 2 * k := by omega
  simp [h0, h1, h2, h3, h4, h5]

theorem packP2tVec_add {k : ℕ} (c₁ n₁ p₁ : Fin (k + 1) → ℝ)
    (A₁ : Fin (k + 1) → Fin (k + 1) → ℝ) (pos₁ : Fin (2 * k) → ℝ) (s₁ : ℝ)
    (b₁ : Fin (k + 1) → ℝ) (f₁ : ℝ)
    (c₂ n₂ p₂ : Fin (k + 1) → ℝ) (A₂ : Fin (k + 1) → Fin (k + 1) → ℝ)
    (pos₂ : Fin (2 * k) → ℝ) (s₂ : ℝ) (b₂ : Fin (k + 1) → ℝ) (f₂ : ℝ) :
    packP2tVec c₁ n₁ p₁ A₁ pos₁ s₁ b₁ f₁ + packP2tVec c₂ n₂ p₂ A₂ pos₂ s₂ b₂ f₂ =
      packP2tVec (c₁ + c₂) (n₁ + n₂) (p₁ + p₂) (fun a b ↦ A₁ a b + A₂ a b)
        (pos₁ + pos₂) (s₁ + s₂) (b₁ + b₂) (f₁ + f₂) := by
  ext j; unfold packP2tVec; simp only [Pi.add_apply]; split_ifs <;> rfl

theorem packP2tVec_smul {k : ℕ} (r : ℝ) (c n p : Fin (k + 1) → ℝ)
    (A : Fin (k + 1) → Fin (k + 1) → ℝ) (pos : Fin (2 * k) → ℝ) (s : ℝ)
    (b : Fin (k + 1) → ℝ) (f : ℝ) :
    r • packP2tVec c n p A pos s b f =
      packP2tVec (r • c) (r • n) (r • p) (fun i j ↦ r * A i j)
        (r • pos) (r * s) (r • b) (r * f) := by
  ext j; unfold packP2tVec; simp only [Pi.smul_apply, smul_eq_mul]; split_ifs <;> rfl

/-- Hidden-layer block selectors and packer for `ℝ^{p2tFFDim k}` (`main.tex:903`). -/
private def p2tFFCur {k : ℕ} (h : Fin (p2tFFDim k) → ℝ) : Fin (k + 1) → ℝ :=
  fun i ↦ h ⟨i.val, by have := i.isLt; dsimp only [p2tFFDim]; nlinarith⟩

private def p2tFFNl {k : ℕ} (h : Fin (p2tFFDim k) → ℝ) : Fin (k + 1) → ℝ :=
  fun i ↦ h ⟨(k + 1) + i.val, by have := i.isLt; dsimp only [p2tFFDim]; nlinarith⟩

private def p2tFFPar {k : ℕ} (h : Fin (p2tFFDim k) → ℝ) : Fin (k + 1) → ℝ :=
  fun i ↦ h ⟨2 * (k + 1) + i.val, by have := i.isLt; dsimp only [p2tFFDim]; nlinarith⟩

private def p2tFFBuf {k : ℕ} (h : Fin (p2tFFDim k) → ℝ) : Fin (k + 1) → ℝ :=
  fun i ↦ h ⟨3 * (k + 1) + i.val, by have := i.isLt; dsimp only [p2tFFDim]; nlinarith⟩

private def p2tFFA {k : ℕ} (h : Fin (p2tFFDim k) → ℝ) : Fin (k + 1) → Fin (k + 1) → ℝ :=
  fun a b ↦ h ⟨4 * (k + 1) + a.val * (k + 1) + b.val, by
    have ha := a.isLt; have hb := b.isLt; dsimp only [p2tFFDim]; nlinarith⟩

private def p2tFFAnew {k : ℕ} (h : Fin (p2tFFDim k) → ℝ) : Fin (k + 1) → Fin (k + 1) → ℝ :=
  fun a b ↦ h ⟨4 * (k + 1) + (k + 1) * (k + 1) + a.val * (k + 1) + b.val, by
    have ha := a.isLt; have hb := b.isLt; dsimp only [p2tFFDim]; nlinarith⟩

private def p2tFFPos {k : ℕ} (h : Fin (p2tFFDim k) → ℝ) : Fin (2 * k) → ℝ :=
  fun i ↦ h ⟨4 * (k + 1) + (k + 1) * (k + 1) + (k + 1) * (k + 1) + i.val, by
    have := i.isLt; dsimp only [p2tFFDim]; omega⟩

private def packP2tFF {k : ℕ} (cur nl par buf : Fin (k + 1) → ℝ)
    (A Anew : Fin (k + 1) → Fin (k + 1) → ℝ) (pos : Fin (2 * k) → ℝ) :
    Fin (p2tFFDim k) → ℝ := fun j ↦
  let m := k + 1
  if h0 : j.val < m then cur ⟨j.val, h0⟩
  else if h1 : j.val < 2 * m then nl ⟨j.val - m, by omega⟩
  else if h2 : j.val < 3 * m then par ⟨j.val - 2 * m, by omega⟩
  else if h3 : j.val < 4 * m then buf ⟨j.val - 3 * m, by omega⟩
  else if h4 : j.val < 4 * m + m * m then
    let idx := j.val - 4 * m
    have hidx : idx < m * m := by omega
    A ⟨idx / m, Nat.div_lt_of_lt_mul hidx⟩ ⟨idx % m, Nat.mod_lt idx (Nat.succ_pos k)⟩
  else if h5 : j.val < 4 * m + m * m + m * m then
    let idx := j.val - (4 * m + m * m)
    have hidx : idx < m * m := by omega
    Anew ⟨idx / m, Nat.div_lt_of_lt_mul hidx⟩ ⟨idx % m, Nat.mod_lt idx (Nat.succ_pos k)⟩
  else
    pos ⟨j.val - (4 * m + m * m + m * m), by
      have hlt : j.val < 4 * m + m * m + m * m + 2 * k := j.isLt; omega⟩

private theorem p2tFFCur_pack {k : ℕ} (c n p b : Fin (k + 1) → ℝ)
    (A An : Fin (k + 1) → Fin (k + 1) → ℝ) (pos : Fin (2 * k) → ℝ) :
    p2tFFCur (packP2tFF c n p b A An pos) = c := by
  ext i; simp [p2tFFCur, packP2tFF, i.isLt]

private theorem p2tFFNl_pack {k : ℕ} (c n p b : Fin (k + 1) → ℝ)
    (A An : Fin (k + 1) → Fin (k + 1) → ℝ) (pos : Fin (2 * k) → ℝ) :
    p2tFFNl (packP2tFF c n p b A An pos) = n := by
  ext i; unfold p2tFFNl packP2tFF
  have h0 : ¬ (k + 1 + i.val < k + 1) := by omega
  have h1 : k + 1 + i.val < 2 * (k + 1) := by omega
  simp [h0, h1]

private theorem p2tFFPar_pack {k : ℕ} (c n p b : Fin (k + 1) → ℝ)
    (A An : Fin (k + 1) → Fin (k + 1) → ℝ) (pos : Fin (2 * k) → ℝ) :
    p2tFFPar (packP2tFF c n p b A An pos) = p := by
  ext i; unfold p2tFFPar packP2tFF
  have h0 : ¬ (2 * (k + 1) + i.val < k + 1) := by omega
  have h1 : ¬ (2 * (k + 1) + i.val < 2 * (k + 1)) := by omega
  have h2 : 2 * (k + 1) + i.val < 3 * (k + 1) := by omega
  simp [h0, h1, h2]

private theorem p2tFFBuf_pack {k : ℕ} (c n p b : Fin (k + 1) → ℝ)
    (A An : Fin (k + 1) → Fin (k + 1) → ℝ) (pos : Fin (2 * k) → ℝ) :
    p2tFFBuf (packP2tFF c n p b A An pos) = b := by
  ext i; unfold p2tFFBuf packP2tFF
  have h0 : ¬ (3 * (k + 1) + i.val < k + 1) := by omega
  have h1 : ¬ (3 * (k + 1) + i.val < 2 * (k + 1)) := by omega
  have h2 : ¬ (3 * (k + 1) + i.val < 3 * (k + 1)) := by omega
  have h3 : 3 * (k + 1) + i.val < 4 * (k + 1) := by omega
  simp [h0, h1, h2, h3]

private theorem p2tFFA_pack {k : ℕ} (c n p bf : Fin (k + 1) → ℝ)
    (A An : Fin (k + 1) → Fin (k + 1) → ℝ) (pos : Fin (2 * k) → ℝ) (a b : Fin (k + 1)) :
    p2tFFA (packP2tFF c n p bf A An pos) a b = A a b := by
  unfold p2tFFA packP2tFF
  have ha := a.isLt; have hb := b.isLt
  have h0 : ¬ (4 * (k + 1) + a.val * (k + 1) + b.val < k + 1) := by nlinarith
  have h1 : ¬ (4 * (k + 1) + a.val * (k + 1) + b.val < 2 * (k + 1)) := by nlinarith
  have h2 : ¬ (4 * (k + 1) + a.val * (k + 1) + b.val < 3 * (k + 1)) := by nlinarith
  have h3 : ¬ (4 * (k + 1) + a.val * (k + 1) + b.val < 4 * (k + 1)) := by nlinarith
  have h4 : 4 * (k + 1) + a.val * (k + 1) + b.val < 4 * (k + 1) + (k + 1) * (k + 1) := by nlinarith
  simp only [h0, h1, h2, h3, h4, ↓reduceDIte]
  have hsub : 4 * (k + 1) + a.val * (k + 1) + b.val - 4 * (k + 1) =
      b.val + (k + 1) * a.val := by ring_nf; omega
  have hdiv : (4 * (k + 1) + a.val * (k + 1) + b.val - 4 * (k + 1)) / (k + 1) = a.val := by
    rw [hsub, Nat.add_mul_div_left _ _ (Nat.succ_pos k), Nat.div_eq_of_lt hb, zero_add]
  have hmod : (4 * (k + 1) + a.val * (k + 1) + b.val - 4 * (k + 1)) % (k + 1) = b.val := by
    rw [hsub, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb]
  congr 1 <;> exact Fin.ext (by assumption)

private theorem p2tFFAnew_pack {k : ℕ} (c n p bf : Fin (k + 1) → ℝ)
    (A An : Fin (k + 1) → Fin (k + 1) → ℝ) (pos : Fin (2 * k) → ℝ) (a b : Fin (k + 1)) :
    p2tFFAnew (packP2tFF c n p bf A An pos) a b = An a b := by
  unfold p2tFFAnew packP2tFF
  have ha := a.isLt; have hb := b.isLt
  have h0 : ¬ (4 * (k + 1) + (k + 1) * (k + 1) + a.val * (k + 1) + b.val < k + 1) := by nlinarith
  have h1 : ¬ (4 * (k + 1) + (k + 1) * (k + 1) + a.val * (k + 1) + b.val < 2 * (k + 1)) := by
    nlinarith
  have h2 : ¬ (4 * (k + 1) + (k + 1) * (k + 1) + a.val * (k + 1) + b.val < 3 * (k + 1)) := by
    nlinarith
  have h3 : ¬ (4 * (k + 1) + (k + 1) * (k + 1) + a.val * (k + 1) + b.val < 4 * (k + 1)) := by
    nlinarith
  have h4 : ¬ (4 * (k + 1) + (k + 1) * (k + 1) + a.val * (k + 1) + b.val <
      4 * (k + 1) + (k + 1) * (k + 1)) := by nlinarith
  have h5 : 4 * (k + 1) + (k + 1) * (k + 1) + a.val * (k + 1) + b.val <
      4 * (k + 1) + (k + 1) * (k + 1) + (k + 1) * (k + 1) := by nlinarith
  simp only [h0, h1, h2, h3, h4, h5, ↓reduceDIte]
  have hsub : 4 * (k + 1) + (k + 1) * (k + 1) + a.val * (k + 1) + b.val -
      (4 * (k + 1) + (k + 1) * (k + 1)) = b.val + (k + 1) * a.val := by ring_nf; omega
  have hdiv : (4 * (k + 1) + (k + 1) * (k + 1) + a.val * (k + 1) + b.val -
      (4 * (k + 1) + (k + 1) * (k + 1))) / (k + 1) = a.val := by
    rw [hsub, Nat.add_mul_div_left _ _ (Nat.succ_pos k), Nat.div_eq_of_lt hb, zero_add]
  have hmod : (4 * (k + 1) + (k + 1) * (k + 1) + a.val * (k + 1) + b.val -
      (4 * (k + 1) + (k + 1) * (k + 1))) % (k + 1) = b.val := by
    rw [hsub, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb]
  congr 1 <;> exact Fin.ext (by assumption)

private theorem p2tFFPos_pack {k : ℕ} (c n p bf : Fin (k + 1) → ℝ)
    (A An : Fin (k + 1) → Fin (k + 1) → ℝ) (pos : Fin (2 * k) → ℝ) :
    p2tFFPos (packP2tFF c n p bf A An pos) = pos := by
  ext i; unfold p2tFFPos packP2tFF
  have hi := i.isLt
  have h0 : ¬ (4 * (k + 1) + (k + 1) * (k + 1) + (k + 1) * (k + 1) + i.val < k + 1) := by nlinarith
  have h1 : ¬ (4 * (k + 1) + (k + 1) * (k + 1) + (k + 1) * (k + 1) + i.val < 2 * (k + 1)) := by
    nlinarith
  have h2 : ¬ (4 * (k + 1) + (k + 1) * (k + 1) + (k + 1) * (k + 1) + i.val < 3 * (k + 1)) := by
    nlinarith
  have h3 : ¬ (4 * (k + 1) + (k + 1) * (k + 1) + (k + 1) * (k + 1) + i.val < 4 * (k + 1)) := by
    nlinarith
  have h4 : ¬ (4 * (k + 1) + (k + 1) * (k + 1) + (k + 1) * (k + 1) + i.val <
      4 * (k + 1) + (k + 1) * (k + 1)) := by nlinarith
  have h5 : ¬ (4 * (k + 1) + (k + 1) * (k + 1) + (k + 1) * (k + 1) + i.val <
      4 * (k + 1) + (k + 1) * (k + 1) + (k + 1) * (k + 1)) := by omega
  simp [h0, h1, h2, h3, h4, h5]

private theorem packP2tFF_add {k : ℕ} (c₁ n₁ p₁ b₁ : Fin (k + 1) → ℝ)
    (A₁ An₁ : Fin (k + 1) → Fin (k + 1) → ℝ) (pos₁ : Fin (2 * k) → ℝ)
    (c₂ n₂ p₂ b₂ : Fin (k + 1) → ℝ) (A₂ An₂ : Fin (k + 1) → Fin (k + 1) → ℝ)
    (pos₂ : Fin (2 * k) → ℝ) :
    packP2tFF c₁ n₁ p₁ b₁ A₁ An₁ pos₁ + packP2tFF c₂ n₂ p₂ b₂ A₂ An₂ pos₂ =
      packP2tFF (c₁ + c₂) (n₁ + n₂) (p₁ + p₂) (b₁ + b₂)
        (fun a b ↦ A₁ a b + A₂ a b) (fun a b ↦ An₁ a b + An₂ a b) (pos₁ + pos₂) := by
  ext j; unfold packP2tFF; simp only [Pi.add_apply]; split_ifs <;> rfl

private theorem packP2tFF_smul {k : ℕ} (r : ℝ) (c n p b : Fin (k + 1) → ℝ)
    (A An : Fin (k + 1) → Fin (k + 1) → ℝ) (pos : Fin (2 * k) → ℝ) :
    r • packP2tFF c n p b A An pos =
      packP2tFF (r • c) (r • n) (r • p) (r • b)
        (fun i j ↦ r * A i j) (fun i j ↦ r * An i j) (r • pos) := by
  ext j; unfold packP2tFF; simp only [Pi.smul_apply, smul_eq_mul]; split_ifs <;> rfl

private theorem reluVec_packP2tFF {k : ℕ} (c n p b : Fin (k + 1) → ℝ)
    (A An : Fin (k + 1) → Fin (k + 1) → ℝ) (pos : Fin (2 * k) → ℝ) :
    reluVec (packP2tFF c n p b A An pos) =
      packP2tFF (reluVec c) (reluVec n) (reluVec p) (reluVec b)
        (fun i j ↦ relu (A i j)) (fun i j ↦ relu (An i j)) (reluVec pos) := by
  ext j; unfold packP2tFF; simp only [reluVec_apply]; split_ifs <;> rfl

/-! ### Section 2: Input Prompt, Expected CoT Tokens, and Single-Layer Two-Head Decoder -/

/-- Input token `x_τ` for Dyck word `w` of semilength `k` (`main.tex:866`). -/
def p2tInputToken {k : ℕ} (w : DyckWord) (hw : w.semilength = k) (τ : Fin (2 * k)) :
    Fin (p2tDim (k + 1)) → ℝ :=
  let step := w.toList[τ.val]'(by rw [← w.two_mul_semilength_eq_length, hw]; exact τ.isLt)
  packP2tVec 0 0 0 (fun _ _ ↦ 0) (oneHot τ) (dyckStepSign step) 0 0

/-- Input prompt `[x_0, ..., x_{2k-1}]` of length `2k`. -/
def p2tPrompt {k : ℕ} (w : DyckWord) (hw : w.semilength = k) :
    List (Fin (p2tDim (k + 1)) → ℝ) :=
  (List.finRange (2 * k)).map (p2tInputToken w hw)

theorem p2tPrompt_length {k : ℕ} (w : DyckWord) (hw : w.semilength = k) :
    (p2tPrompt w hw).length = 2 * k := by
  simp [p2tPrompt]

theorem p2tPrompt_getElem {k : ℕ} (w : DyckWord) (hw : w.semilength = k) (τ : Fin (2 * k)) :
    (p2tPrompt w hw)[τ.val]'(by rw [p2tPrompt_length]; exact τ.isLt) =
      p2tInputToken w hw τ := by
  simp [p2tPrompt]

/-- Initial CoT token `y_0` (`main.tex:871`). -/
def p2tInitToken (k : ℕ) : Fin (p2tDim (k + 1)) → ℝ :=
  packP2tVec (oneHot ⟨0, Nat.succ_pos k⟩) (oneHot ⟨0, Nat.succ_pos k⟩) 0
    (fun _ _ ↦ 0) (optPos 0) 0 0 1

/-- Recorded parent slot `π_par(y_t)`: equals `some (cur_{t-1})` when step `t - 1` is `U`,
and `none` otherwise. -/
def p2tParAt (w : DyckWord) : ℕ → Option (Fin (w.semilength + 1))
  | 0 => none
  | t + 1 =>
      if h : t < w.toList.length then
        if w.toList[t] = .U then
          some ⟨(pathToTreeRun w t).cur, pathToTreeRun_cur_lt w (Nat.le_of_lt h)⟩
        else none
      else none

/-- Expected `t`-th CoT token `y_t` (`0 ≤ t ≤ 2k`) for `w` with `w.semilength = k`. -/
def p2tExpectedToken {k : ℕ} (w : DyckWord) (hw : w.semilength = k) (t : ℕ)
    (ht : t ≤ 2 * k) : Fin (p2tDim (k + 1)) → ℝ :=
  let st := pathToTreeRun w t
  have ht' : t ≤ w.toList.length := by rw [← w.two_mul_semilength_eq_length, hw]; exact ht
  have hcur : st.cur < k + 1 := hw ▸ pathToTreeRun_cur_lt w ht'
  have hnl : st.nl < k + 1 := hw ▸ pathToTreeRun_nl_lt w ht'
  let parOpt : Option (Fin (k + 1)) :=
    (p2tParAt w t).map (fun j ↦ ⟨j.val, hw ▸ j.isLt⟩)
  packP2tVec (oneHot ⟨st.cur, hcur⟩) (oneHot ⟨st.nl, hnl⟩) (optOneHot parOpt)
    (fun a b ↦ (st.adj ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ : ℝ))
    (optPos t) 0 0 1

/-- `U` attention head (`main.tex:895`): matches `pos` against `pos` and copies `stp` (`q_t`). -/
def p2tHeadU (k : ℕ) : AttentionHead (p2tDim (k + 1)) (max (2 * k) (k + 2)) (p2tDim (k + 1)) where
  Q := BilinProj.ofLinear
    { toFun := fun v j ↦ if h : j.val < 2 * k then p2tPos v ⟨j.val, h⟩ else 0
      map_add' := fun x y ↦ by
        ext j; simp only [Pi.add_apply, p2tPos_add]; split_ifs <;> simp
      map_smul' := fun a x ↦ by
        ext j; simp only [Pi.smul_apply, smul_eq_mul, p2tPos_smul, RingHom.id_apply]
        split_ifs <;> simp }
  K := linToMatrix
    { toFun := fun v j ↦ if h : j.val < 2 * k then p2tPos v ⟨j.val, h⟩ else 0
      map_add' := fun x y ↦ by
        ext j; simp only [Pi.add_apply, p2tPos_add]; split_ifs <;> simp
      map_smul' := fun a x ↦ by
        ext j; simp only [Pi.smul_apply, smul_eq_mul, p2tPos_smul, RingHom.id_apply]
        split_ifs <;> simp }
  V := linToMatrix
    { toFun := fun v ↦ packP2tVec 0 0 0 (fun _ _ ↦ 0) 0 (p2tStp v) 0 0
      map_add' := fun x y ↦ by simp [packP2tVec_add]
      map_smul' := fun a x ↦ by simp [packP2tVec_smul] }

/-- `D` attention head (`main.tex:897`): matches `[cur ‖ flg]` against `[cur ‖ flg]` and copies
`par` into `buf`. -/
def p2tHeadD (k : ℕ) : AttentionHead (p2tDim (k + 1)) (max (2 * k) (k + 2)) (p2tDim (k + 1)) where
  Q := BilinProj.ofLinear
    { toFun := fun v j ↦
        if h : j.val < k + 1 then p2tCur v ⟨j.val, h⟩
        else if j.val = k + 1 then p2tFlg v
        else 0
      map_add' := fun x y ↦ by
        ext j; simp only [Pi.add_apply, p2tCur_add, p2tFlg_add]; split_ifs <;> simp
      map_smul' := fun a x ↦ by
        ext j; simp only [Pi.smul_apply, smul_eq_mul, p2tCur_smul, p2tFlg_smul, RingHom.id_apply]
        split_ifs <;> simp }
  K := linToMatrix
    { toFun := fun v j ↦
        if h : j.val < k + 1 then p2tCur v ⟨j.val, h⟩
        else if j.val = k + 1 then p2tFlg v
        else 0
      map_add' := fun x y ↦ by
        ext j; simp only [Pi.add_apply, p2tCur_add, p2tFlg_add]; split_ifs <;> simp
      map_smul' := fun a x ↦ by
        ext j; simp only [Pi.smul_apply, smul_eq_mul, p2tCur_smul, p2tFlg_smul, RingHom.id_apply]
        split_ifs <;> simp }
  V := linToMatrix
    { toFun := fun v ↦ packP2tVec 0 0 0 (fun _ _ ↦ 0) 0 0 (p2tPar v) 0
      map_add' := fun x y ↦ by simp [packP2tVec_add]
      map_smul' := fun a x ↦ by simp [packP2tVec_smul] }

/-- FFN first projection `W₁` (`main.tex:908-918`) with bilinear edge indicator `A'`. -/
def p2tW1 (k : ℕ) : BilinProj (p2tDim (k + 1)) (p2tFFDim k) where
  bilin := LinearMap.mk₂ ℝ
    (fun x y ↦ packP2tFF 0 0 0 0 (fun _ _ ↦ 0)
      (fun a b ↦ p2tCur x a * shiftVec (p2tNl y) b) 0)
    (fun x₁ x₂ y ↦ by
      simp only [p2tCur_add, Pi.add_apply, packP2tFF_add, add_zero]
      congr 1; funext a b; ring)
    (fun r x y ↦ by
      simp only [p2tCur_smul, Pi.smul_apply, smul_eq_mul, packP2tFF_smul, smul_zero, mul_zero]
      congr 1; funext a b; ring)
    (fun x y₁ y₂ ↦ by
      simp only [p2tNl_add, shiftVec_add, Pi.add_apply, packP2tFF_add, add_zero]
      congr 1; funext a b; ring)
    (fun r x y ↦ by
      simp only [p2tNl_smul, shiftVec_smul, Pi.smul_apply, smul_eq_mul, packP2tFF_smul,
        smul_zero, mul_zero]
      congr 1; funext a b; ring)
  linear :=
    { toFun := fun v ↦
        packP2tFF
          (fun b ↦ shiftVec (p2tNl v) b + p2tStp v)
          (fun b ↦ p2tNl v b - p2tStp v)
          (fun b ↦ p2tCur v b + p2tStp v)
          (fun b ↦ p2tBuf v b - p2tStp v)
          (p2tA v)
          (fun _ _ ↦ p2tStp v)
          (p2tPos v)
      map_add' := fun x y ↦ by
        simp only [p2tCur_add, p2tNl_add, p2tBuf_add, p2tPos_add, p2tStp_add,
          shiftVec_add, packP2tFF_add]
        congr 1 <;> [ext b; ext b; ext b; ext b] <;> simp only [Pi.add_apply] <;> ring
      map_smul' := fun r x ↦ by
        simp only [p2tCur_smul, p2tNl_smul, p2tBuf_smul, p2tPos_smul, p2tStp_smul,
          shiftVec_smul, packP2tFF_smul, RingHom.id_apply]
        congr 1 <;> [ext b; ext b; ext b; ext b] <;>
          simp only [Pi.smul_apply, smul_eq_mul] <;> ring }
  bias :=
    packP2tFF (fun _ ↦ -1) (fun _ ↦ -1) (fun _ ↦ -1) (fun _ ↦ -1)
      (fun _ _ ↦ 0) (fun _ _ ↦ -1) 0

/-- FFN second projection `W₂` (`main.tex:921-931`): sums gated branches and sets `flg = 1`. -/
def p2tW2 (k : ℕ) : BilinProj (p2tFFDim k) (p2tDim (k + 1)) where
  bilin := 0
  linear :=
    { toFun := fun h ↦
        packP2tVec
          (p2tFFCur h + p2tFFBuf h)
          (p2tFFCur h + p2tFFNl h)
          (p2tFFPar h)
          (fun a b ↦ p2tFFA h a b + p2tFFAnew h a b + p2tFFAnew h b a)
          (shiftVec (p2tFFPos h))
          0 0 0
      map_add' := fun x y ↦ by
        simp only [packP2tVec_add, add_zero]
        have hc : p2tFFCur (x + y) = p2tFFCur x + p2tFFCur y := rfl
        have hn : p2tFFNl (x + y) = p2tFFNl x + p2tFFNl y := rfl
        have hp : p2tFFPar (x + y) = p2tFFPar x + p2tFFPar y := rfl
        have hb : p2tFFBuf (x + y) = p2tFFBuf x + p2tFFBuf y := rfl
        have hpos : p2tFFPos (x + y) = p2tFFPos x + p2tFFPos y := rfl
        rw [hc, hn, hp, hb, hpos, shiftVec_add]
        congr 1
        · ext i; simp only [Pi.add_apply]; ring
        · ext i; simp only [Pi.add_apply]; ring
        · funext a b; change (p2tFFA x a b + p2tFFA y a b) +
            (p2tFFAnew x a b + p2tFFAnew y a b) + (p2tFFAnew x b a + p2tFFAnew y b a) = _; ring
      map_smul' := fun r x ↦ by
        simp only [packP2tVec_smul, smul_zero, mul_zero, RingHom.id_apply]
        have hc : p2tFFCur (r • x) = r • p2tFFCur x := rfl
        have hn : p2tFFNl (r • x) = r • p2tFFNl x := rfl
        have hp : p2tFFPar (r • x) = r • p2tFFPar x := rfl
        have hb : p2tFFBuf (r • x) = r • p2tFFBuf x := rfl
        have hpos : p2tFFPos (r • x) = r • p2tFFPos x := rfl
        rw [hc, hn, hp, hb, hpos, shiftVec_smul]
        congr 1
        · ext i; simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]; ring
        · ext i; simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]; ring
        · funext a b; change r * p2tFFA x a b + r * p2tFFAnew x a b + r * p2tFFAnew x b a = _
          ring }
  bias := packP2tVec 0 0 0 (fun _ _ ↦ 0) 0 0 0 1

/-- Single decoder layer of `p2tDecoder`. -/
def p2tLayer (k : ℕ) : DecoderLayer (p2tDim (k + 1)) 2 where
  dK := max (2 * k) (k + 2)
  dV := p2tDim (k + 1)
  dFF := p2tFFDim k
  heads := ![p2tHeadU k, p2tHeadD k]
  W_O := Matrix.of fun i p ↦ if p.2 = i then 1 else 0
  W1 := p2tW1 k
  W2 := p2tW2 k

/-- Uniform single-layer, two-head Transformer decoder for Algorithm 1 (`thm:cotpathtotree`,
`main.tex:857-933`) on Dyck words of semilength `k` (trees of `m = k + 1` nodes). -/
def p2tDecoder (k : ℕ) : TransformerDecoder (p2tDim (k + 1)) 1 2 where
  layers := ![p2tLayer k]

/-! ### Section 3: Step-by-Step Verification (`thm:cotpathtotree`) -/

private theorem p2tLayer_attnOut_eq {k m : ℕ} (hm : 0 < m)
    (seq : Fin m → Fin (p2tDim (k + 1)) → ℝ) :
    (p2tLayer k).attnOut hm seq = (p2tHeadU k).eval hm seq + (p2tHeadD k).eval hm seq := by
  rw [DecoderLayer.attnOut_twoHead]
  ext i
  change (∑ x : Fin (p2tDim (k + 1)),
        (if x = i then (1 : ℝ) else 0) * (p2tHeadU k).eval hm seq x) +
      (∑ x : Fin (p2tDim (k + 1)),
        (if x = i then (1 : ℝ) else 0) * (p2tHeadD k).eval hm seq x) =
    (p2tHeadU k).eval hm seq i + (p2tHeadD k).eval hm seq i
  simp

private theorem p2tHeadU_score_eq {k : ℕ} (α q : Fin (p2tDim (k + 1)) → ℝ) :
    dotProduct ((p2tHeadU k).K.mulVec α) ((p2tHeadU k).Q.eval q) =
      dotProduct (p2tPos α) (p2tPos q) := by
  simp only [p2tHeadU, linToMatrix_mulVec, BilinProj.eval_ofLinear, dotProduct,
    LinearMap.coe_mk, AddHom.coe_mk]
  have hsplit : ∀ (N M : ℕ) (hMN : M ≤ N) (f : Fin M → ℝ),
      (∑ j : Fin N, if h : j.val < M then f ⟨j.val, h⟩ else 0) = ∑ i : Fin M, f i := by
    intro N M hMN f
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin N ↦ j.val < M)]
    have hzero : (∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ ¬ j.val < M),
        if h : j.val < M then f ⟨j.val, h⟩ else 0) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        simp [hj]
    rw [hzero, add_zero]
    symm
    refine Finset.sum_bij (fun i _ ↦ ⟨i.val, lt_of_lt_of_le i.isLt hMN⟩) ?_ ?_ ?_ ?_
    · intro i _; simp [i.isLt]
    · intro i₁ _ i₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact ⟨⟨j.val, hj⟩, Finset.mem_univ _, Fin.ext rfl⟩
    · intro i _; simp [i.isLt]
  have hterm : ∀ j : Fin (max (2 * k) (k + 2)),
      (if h : j.val < 2 * k then p2tPos α ⟨j.val, h⟩ else 0) *
        (if h : j.val < 2 * k then p2tPos q ⟨j.val, h⟩ else 0) =
      if h : j.val < 2 * k then p2tPos α ⟨j.val, h⟩ * p2tPos q ⟨j.val, h⟩ else 0 := by
    intro j; split_ifs <;> ring
  simp_rw [hterm]
  exact hsplit (max (2 * k) (k + 2)) (2 * k) (le_max_left _ _)
    (fun i ↦ p2tPos α i * p2tPos q i)

private theorem p2tHeadD_score_eq {k : ℕ} (α q : Fin (p2tDim (k + 1)) → ℝ) :
    dotProduct ((p2tHeadD k).K.mulVec α) ((p2tHeadD k).Q.eval q) =
      dotProduct (p2tCur α) (p2tCur q) + p2tFlg α * p2tFlg q := by
  simp only [p2tHeadD, linToMatrix_mulVec, BilinProj.eval_ofLinear, dotProduct,
    LinearMap.coe_mk, AddHom.coe_mk]
  have hsplit : ∀ (N M : ℕ) (hMN : M + 1 ≤ N) (f : Fin M → ℝ) (c : ℝ),
      (∑ j : Fin N, if h : j.val < M then f ⟨j.val, h⟩ else if j.val = M then c else 0) =
        (∑ i : Fin M, f i) + c := by
    intro N M hMN f c
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin N ↦ j.val < M)]
    have hlt : (∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.val < M),
        if h : j.val < M then f ⟨j.val, h⟩ else if j.val = M then c else 0) =
        ∑ i : Fin M, f i := by
      symm
      refine Finset.sum_bij (fun i _ ↦ ⟨i.val, by omega⟩) ?_ ?_ ?_ ?_
      · intro i _; simp [i.isLt]
      · intro i₁ _ i₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact ⟨⟨j.val, hj⟩, Finset.mem_univ _, Fin.ext rfl⟩
      · intro i _; simp [i.isLt]
    have hge : (∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ ¬ j.val < M),
        if h : j.val < M then f ⟨j.val, h⟩ else if j.val = M then c else 0) = c := by
      rw [Finset.sum_eq_single ⟨M, by omega⟩]
      · simp
      · intro j hj hne
        have hj' : ¬ j.val < M := (Finset.mem_filter.mp hj).2
        have hval : j.val ≠ M := fun hv ↦ hne (Fin.ext hv)
        simp [hj', hval]
      · intro hnot
        exfalso; apply hnot
        simp
    rw [hlt, hge]
  have hterm : ∀ j : Fin (max (2 * k) (k + 2)),
      (if h : j.val < k + 1 then p2tCur α ⟨j.val, h⟩ else if j.val = k + 1 then p2tFlg α else 0) *
      (if h : j.val < k + 1 then p2tCur q ⟨j.val, h⟩ else if j.val = k + 1 then p2tFlg q else 0) =
      if h : j.val < k + 1 then p2tCur α ⟨j.val, h⟩ * p2tCur q ⟨j.val, h⟩
      else if j.val = k + 1 then p2tFlg α * p2tFlg q else 0 := by
    intro j; split_ifs <;> ring
  simp_rw [hterm]
  exact hsplit (max (2 * k) (k + 2)) (k + 1) (le_max_right _ _)
    (fun i ↦ p2tCur α i * p2tCur q i) (p2tFlg α * p2tFlg q)

private theorem p2tLayer_ffn_pack {k : ℕ} (cur nl par : Fin (k + 1) → ℝ)
    (A : Fin (k + 1) → Fin (k + 1) → ℝ) (pos : Fin (2 * k) → ℝ)
    (stp : ℝ) (buf : Fin (k + 1) → ℝ) (flg : ℝ) :
    (p2tLayer k).W2.eval (reluVec ((p2tLayer k).W1.eval
      (packP2tVec cur nl par A pos stp buf flg))) =
      packP2tVec
        (reluVec (fun b ↦ shiftVec nl b + stp - 1) + reluVec (fun b ↦ buf b - stp - 1))
        (reluVec (fun b ↦ shiftVec nl b + stp - 1) + reluVec (fun b ↦ nl b - stp - 1))
        (reluVec (fun b ↦ cur b + stp - 1))
        (fun a b ↦ relu (A a b) + relu (cur a * shiftVec nl b + stp - 1) +
          relu (cur b * shiftVec nl a + stp - 1))
        (shiftVec (reluVec pos)) 0 0 1 := by
  change (p2tW2 k).eval (reluVec ((p2tW1 k).eval
    (packP2tVec cur nl par A pos stp buf flg))) = _
  have hw1 : (p2tW1 k).eval (packP2tVec cur nl par A pos stp buf flg) =
      packP2tFF
        (fun b ↦ shiftVec nl b + stp - 1)
        (fun b ↦ nl b - stp - 1)
        (fun b ↦ cur b + stp - 1)
        (fun b ↦ buf b - stp - 1)
        A
        (fun a b ↦ cur a * shiftVec nl b + stp - 1)
        pos := by
    simp only [p2tW1, BilinProj.eval_eq, LinearMap.mk₂_apply, LinearMap.coe_mk, AddHom.coe_mk,
      p2tCur_pack, p2tNl_pack, p2tBuf_pack, p2tA_pack, p2tPos_pack, p2tStp_pack, packP2tFF_add]
    congr 1
    · ext b; simp only [Pi.add_apply, Pi.zero_apply]; ring
    · ext b; simp only [Pi.add_apply, Pi.zero_apply]; ring
    · ext b; simp only [Pi.add_apply, Pi.zero_apply]; ring
    · ext b; simp only [Pi.add_apply, Pi.zero_apply]; ring
    · funext a b; ring
    · ext i; simp
  rw [hw1, reluVec_packP2tFF]
  simp only [p2tW2, BilinProj.eval_eq, LinearMap.zero_apply, LinearMap.coe_mk, AddHom.coe_mk,
    zero_add, p2tFFCur_pack, p2tFFNl_pack, p2tFFPar_pack, p2tFFBuf_pack, p2tFFA_pack,
    p2tFFAnew_pack, p2tFFPos_pack, packP2tVec_add, add_zero, zero_add]

/-- Main step-by-step induction for Theorem `thm:cotpathtotree`: for every Dyck word `w` of
semilength `k` and `0 ≤ t ≤ 2k`, the `t`-th CoT token generated by `p2tDecoder k` matches
`p2tExpectedToken w hw t ht`. -/
theorem p2tDecoder_cotOutput_eq {k : ℕ} (w : DyckWord) (hw : w.semilength = k) :
    ∀ t : ℕ, (ht : t ≤ 2 * k) →
      (p2tDecoder k).cotOutput (p2tPrompt w hw) (p2tInitToken k) t =
        p2tExpectedToken w hw t ht := by
  intro t
  induction t using Nat.strong_induction_on with
  | ind t ih =>
      intro ht
      cases t with
      | zero =>
          rw [TransformerDecoder.cotOutput_zero]
          unfold p2tInitToken p2tExpectedToken p2tParAt
          simp only [Option.map_none, optOneHot_none, pathToTreeRun_zero, pathToTreeInit_cur,
            pathToTreeInit_nl, pathToTreeInit_adj, Matrix.zero_apply, Nat.cast_zero]
      | succ t =>
          have htlt : t < 2 * k := by omega
          have htlt_w : t < w.toList.length := by
            rw [← w.two_mul_semilength_eq_length, hw]; exact htlt
          have ht_le_w : t ≤ w.toList.length := Nat.le_of_lt htlt_w
          rw [TransformerDecoder.cotOutput_succ]
          set ctx := (p2tDecoder k).cotTokens (p2tPrompt w hw) (p2tInitToken k) t
          have hlen : ctx.length = 2 * k + t + 1 := by
            simp [ctx, p2tPrompt_length]
          have hpos : 0 < ctx.length := by omega
          set seq0 : Fin ctx.length → Fin (p2tDim (k + 1)) → ℝ := fun idx ↦ ctx[idx.val]
          have hnext_eq :
              (p2tDecoder k).nextToken ctx ((p2tDecoder k).cotTokens_pos _ _ t) =
                (p2tLayer k).eval hpos seq0 := by
            rw [TransformerDecoder.nextToken_eq, TransformerDecoder.evalSeq_one]
            simp only [p2tDecoder, Matrix.cons_val_zero, DecoderLayer.evalSeq_eq]
            have hcast : ∀ (m₁ m₂ : ℕ) (hm : m₁ = m₂) (h1 : 0 < m₁) (h2 : 0 < m₂)
                (s₁ : Fin m₁ → Fin (p2tDim (k + 1)) → ℝ)
                (s₂ : Fin m₂ → Fin (p2tDim (k + 1)) → ℝ),
                (∀ i : Fin m₁, s₁ i = s₂ ⟨i.val, by omega⟩) →
                (p2tLayer k).eval h1 s₁ = (p2tLayer k).eval h2 s₂ := by
              rintro m₁ _ rfl h1 h2 s₁ s₂ hs
              have : s₁ = s₂ := funext hs; rw [this]
            exact hcast _ _ (by omega) _ _ _ _ fun i ↦ rfl
          rw [hnext_eq, DecoderLayer.eval_eq, p2tLayer_attnOut_eq]
          have hseq0_in : ∀ τ : Fin (2 * k),
              seq0 ⟨τ.val, by omega⟩ = p2tInputToken w hw τ := by
            intro τ
            simp only [seq0, ctx]
            have hget := TransformerDecoder.cotTokens_getElem_prompt (p2tDecoder k)
              (p2tPrompt w hw) (p2tInitToken k) t τ.val (by rw [p2tPrompt_length]; exact τ.isLt)
            rw [hget, p2tPrompt_getElem]
          have hseq0_cot : ∀ s : ℕ, (hs : s ≤ t) →
              seq0 ⟨2 * k + s, by omega⟩ = p2tExpectedToken w hw s (by omega) := by
            intro s hs
            simp only [seq0, ctx]
            have hidx : (p2tPrompt w hw).length + s = 2 * k + s := by rw [p2tPrompt_length]
            have hget := TransformerDecoder.cotTokens_getElem_cot (p2tDecoder k)
              (p2tPrompt w hw) (p2tInitToken k) t s hs
            rw [← ih s (Nat.lt_succ_of_le hs) (by omega)]
            simpa [hidx] using hget
          have hlast_idx : (⟨ctx.length - 1, Nat.sub_lt hpos Nat.one_pos⟩ : Fin ctx.length) =
              ⟨2 * k + t, by omega⟩ := Fin.ext (by dsimp only; omega)
          have hseq0_last : seq0 ⟨ctx.length - 1, Nat.sub_lt hpos Nat.one_pos⟩ =
              p2tExpectedToken w hw t (by omega) := by
            rw [hlast_idx, hseq0_cot t le_rfl]
          set st := pathToTreeRun w t
          have hcur_lt : st.cur < k + 1 := hw ▸ pathToTreeRun_cur_lt w ht_le_w
          have hnl_lt : st.nl < k + 1 := hw ▸ pathToTreeRun_nl_lt w ht_le_w
          set curF : Fin (k + 1) := ⟨st.cur, hcur_lt⟩
          set nlF : Fin (k + 1) := ⟨st.nl, hnl_lt⟩
          set tF : Fin (2 * k) := ⟨t, htlt⟩
          -- Head U selects input token `x_t`
          have hHU_arg : uhaArgmax hpos (fun i ↦
              dotProduct ((p2tHeadU k).K.mulVec (seq0 i))
                ((p2tHeadU k).Q.eval (seq0 ⟨ctx.length - 1, Nat.sub_lt hpos Nat.one_pos⟩))) =
              ⟨t, by omega⟩ := by
            rw [uhaArgmax_eq_iff]
            have hsc : ∀ idx : Fin ctx.length,
                dotProduct ((p2tHeadU k).K.mulVec (seq0 idx))
                  ((p2tHeadU k).Q.eval (seq0 ⟨ctx.length - 1, Nat.sub_lt hpos Nat.one_pos⟩)) =
                p2tPos (seq0 idx) tF := by
              intro idx
              rw [p2tHeadU_score_eq, hseq0_last]
              simp only [p2tExpectedToken, p2tPos_pack, optPos_of_lt htlt, dotProduct_oneHot_right]
              rfl
            have hsc_t : p2tPos (seq0 ⟨t, by omega⟩) tF = 1 := by
              rw [hseq0_in tF]; simp [p2tInputToken]
            refine ⟨fun idx ↦ ?_, fun idx hlt ↦ ?_⟩
            · rw [hsc idx, hsc ⟨t, by omega⟩, hsc_t]
              by_cases hin : idx.val < 2 * k
              · set τ : Fin (2 * k) := ⟨idx.val, hin⟩
                have heq : idx = ⟨τ.val, by omega⟩ := Fin.ext rfl
                rw [heq, hseq0_in τ]
                simp only [p2tInputToken, p2tPos_pack, oneHot_apply]; split_ifs <;> norm_num
              · set s := idx.val - 2 * k
                have hs : s ≤ t := by omega
                have heq : idx = ⟨2 * k + s, by omega⟩ := Fin.ext (by dsimp [s]; omega)
                rw [heq, hseq0_cot s hs]
                simp only [p2tExpectedToken, p2tPos_pack, optPos_of_lt (by omega : s < 2 * k),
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
              simp [p2tInputToken, oneHot_apply_ne hne]
          have hHU_eval : (p2tHeadU k).eval hpos seq0 =
              packP2tVec 0 0 0 (fun _ _ ↦ 0) 0 (dyckStepSign w.toList[t]) 0 0 := by
            rw [AttentionHead.eval_eq, hHU_arg, hseq0_in tF]
            simp [p2tHeadU, linToMatrix_mulVec, p2tInputToken, tF]
          -- Head D score formula
          have hHD_score : ∀ idx : Fin ctx.length,
              dotProduct ((p2tHeadD k).K.mulVec (seq0 idx))
                ((p2tHeadD k).Q.eval (seq0 ⟨ctx.length - 1, Nat.sub_lt hpos Nat.one_pos⟩)) =
              p2tCur (seq0 idx) curF + p2tFlg (seq0 idx) := by
            intro idx
            rw [p2tHeadD_score_eq, hseq0_last]
            simp only [p2tExpectedToken, p2tCur_pack, p2tFlg_pack, dotProduct_oneHot_right,
              mul_one]
            rfl
          -- Head D always returns some binary vector `bufV : Fin (k + 1) → ℝ`
          set idxD := uhaArgmax hpos (fun i ↦
            dotProduct ((p2tHeadD k).K.mulVec (seq0 i))
              ((p2tHeadD k).Q.eval (seq0 ⟨ctx.length - 1, Nat.sub_lt hpos Nat.one_pos⟩)))
          have hHD_eval_eq : (p2tHeadD k).eval hpos seq0 =
              packP2tVec 0 0 0 (fun _ _ ↦ 0) 0 0 (p2tPar (seq0 idxD)) 0 := by
            rw [AttentionHead.eval_eq]
            simp [p2tHeadD, linToMatrix_mulVec, idxD]
          have hHD_par_01 : ∀ b : Fin (k + 1),
              p2tPar (seq0 idxD) b = 0 ∨ p2tPar (seq0 idxD) b = 1 := by
            intro b
            by_cases hin : idxD.val < 2 * k
            · set τ : Fin (2 * k) := ⟨idxD.val, hin⟩
              have heq : idxD = ⟨τ.val, by omega⟩ := Fin.ext rfl
              rw [heq, hseq0_in τ]; simp [p2tInputToken]
            · set s := idxD.val - 2 * k
              have hs : s ≤ t := by omega
              have heq : idxD = ⟨2 * k + s, by omega⟩ := Fin.ext (by dsimp [s]; omega)
              rw [heq, hseq0_cot s hs]
              simp only [p2tExpectedToken, p2tPar_pack]
              cases Option.map _ (p2tParAt w s) with
              | none => simp
              | some p => simp only [optOneHot_some, oneHot_apply]; split_ifs <;> simp
          -- Nonnegativity of `A` entries and binary property
          obtain ⟨stk, hinv, _, _⟩ := pathToTreeRun_stackInv w ht_le_w
          have hA_nn : ∀ a b : Fin (k + 1),
              0 ≤ (st.adj ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ : ℝ) := fun a b ↦ Nat.cast_nonneg _
          rw [hHU_eval, hHD_eval_eq, hseq0_last, p2tExpectedToken, packP2tVec_add,
            packP2tVec_add]
          simp only [zero_add, add_zero]
          rw [p2tLayer_ffn_pack]
          cases hstep : w.toList[t] with
          | U =>
              have hnl_succ_lt : st.nl + 1 < k + 1 := by
                have hlt := pathToTreeRun_nl_lt w (t := t + 1)
                  (by rw [← w.two_mul_semilength_eq_length, hw]; exact ht)
                rw [pathToTreeRun_succ w htlt_w, hstep, pathToTreeStep_U] at hlt
                have hlt' : st.nl + 1 < w.semilength + 1 := hlt
                omega
              have hshift_nl : shiftVec (oneHot nlF) = oneHot ⟨st.nl + 1, hnl_succ_lt⟩ :=
                shiftVec_oneHot_lt hnl_succ_lt
              have hc' : reluVec (fun b ↦ shiftVec (oneHot nlF) b + dyckStepSign .U - 1) =
                  oneHot ⟨st.nl + 1, hnl_succ_lt⟩ := by
                rw [hshift_nl]
                ext b; simp only [reluVec_apply, dyckStepSign_U, oneHot_apply]
                split_ifs <;> norm_num [relu_of_nonneg, relu_of_nonpos]
              have hn' : reluVec (fun b ↦ oneHot nlF b - dyckStepSign .U - 1) = 0 := by
                ext b; simp only [reluVec_apply, Pi.zero_apply, dyckStepSign_U, oneHot_apply]
                split_ifs <;> norm_num [relu_of_nonpos]
              have hp' : reluVec (fun b ↦ oneHot curF b + dyckStepSign .U - 1) = oneHot curF := by
                ext b; simp only [reluVec_apply, dyckStepSign_U, oneHot_apply]
                split_ifs <;> norm_num [relu_of_nonneg, relu_of_nonpos]
              have hbf' : reluVec (fun b ↦ p2tPar (seq0 idxD) b - dyckStepSign .U - 1) = 0 := by
                ext b; simp only [reluVec_apply, Pi.zero_apply, dyckStepSign_U]
                rcases hHD_par_01 b with h0 | h1 <;> [rw [h0]; rw [h1]] <;>
                  norm_num [relu_of_nonpos]
              have hA'_eq : ∀ a b : Fin (k + 1),
                  relu (st.adj ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ : ℝ) +
                  relu (oneHot curF a * shiftVec (oneHot nlF) b + dyckStepSign .U - 1) +
                  relu (oneHot curF b * shiftVec (oneHot nlF) a + dyckStepSign .U - 1) =
                  ((pathToTreeRun w (t + 1)).adj ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ : ℝ) := by
                intro a b
                rw [relu_of_nonneg (hA_nn a b), hshift_nl, pathToTreeRun_succ w htlt_w, hstep,
                  pathToTreeStep_U]
                dsimp only
                rw [addSymmEdge_apply, dyckStepSign_U]
                have hrel : ∀ x y : Fin (k + 1),
                    relu (oneHot curF x * oneHot ⟨st.nl + 1, hnl_succ_lt⟩ y + 1 - 1) =
                      oneHot curF x * oneHot ⟨st.nl + 1, hnl_succ_lt⟩ y := fun x y ↦ by
                  rw [add_sub_cancel_right]
                  exact relu_of_nonneg (mul_nonneg (oneHot_nonneg _ _) (oneHot_nonneg _ _))
                rw [hrel a b, hrel b a]
                have hcur_le : st.cur ≤ st.nl := pathToTreeRun_cur_le_nl w ht_le_w
                by_cases h1 : a.val = st.cur ∧ b.val = st.nl + 1
                · have ha : a = curF := Fin.ext h1.1
                  have hb : b = ⟨st.nl + 1, hnl_succ_lt⟩ := Fin.ext h1.2
                  have hba : b ≠ curF := fun h ↦ by
                    have := congrArg Fin.val h; dsimp [curF] at this; omega
                  have hold0 : st.adj ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ = 0 := by
                    rcases hinv.adj_01 ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ with h0 | h1'
                    · exact h0
                    · have hbnd := hinv.adj_bound ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ h1'
                      have hnl_eq : (pathToTreeRun w t).nl = st.nl := rfl
                      dsimp only at hbnd; omega
                  have hcond : (a.val = (pathToTreeRun w t).cur ∧
                      b.val = (pathToTreeRun w t).nl + 1) ∨
                      (a.val = (pathToTreeRun w t).nl + 1 ∧
                      b.val = (pathToTreeRun w t).cur) := Or.inl h1
                  rw [ite_eq_left hcond, hold0, ha, hb, oneHot_apply_self, oneHot_apply_self,
                    oneHot_apply_ne (show (⟨st.nl + 1, hnl_succ_lt⟩ : Fin (k + 1)) ≠ curF from
                      hb ▸ hba)]
                  simp
                · by_cases h2 : a.val = st.nl + 1 ∧ b.val = st.cur
                  · have ha : a = ⟨st.nl + 1, hnl_succ_lt⟩ := Fin.ext h2.1
                    have hb : b = curF := Fin.ext h2.2
                    have hab : a ≠ curF := fun h ↦ by
                      have := congrArg Fin.val h; dsimp [curF] at this; omega
                    have hold0 : st.adj ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ = 0 := by
                      rcases hinv.adj_01 ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ with h0 | h1'
                      · exact h0
                      · have hbnd := hinv.adj_bound ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ h1'
                        have hnl_eq : (pathToTreeRun w t).nl = st.nl := rfl
                        dsimp only at hbnd; omega
                    have hcond : (a.val = (pathToTreeRun w t).cur ∧
                        b.val = (pathToTreeRun w t).nl + 1) ∨
                        (a.val = (pathToTreeRun w t).nl + 1 ∧
                        b.val = (pathToTreeRun w t).cur) := Or.inr h2
                    rw [ite_eq_left hcond, hold0, ha, hb, oneHot_apply_self, oneHot_apply_self,
                      oneHot_apply_ne (show (⟨st.nl + 1, hnl_succ_lt⟩ : Fin (k + 1)) ≠ curF from
                        ha ▸ hab)]
                    simp
                  · have hcond : ¬ ((a.val = (pathToTreeRun w t).cur ∧
                        b.val = (pathToTreeRun w t).nl + 1) ∨
                        (a.val = (pathToTreeRun w t).nl + 1 ∧
                        b.val = (pathToTreeRun w t).cur)) := by tauto
                    have hp1 : oneHot curF a * oneHot ⟨st.nl + 1, hnl_succ_lt⟩ b = 0 := by
                      simp only [oneHot_apply]
                      split_ifs with ha hb
                      · exfalso; apply h1
                        exact ⟨congrArg Fin.val ha, congrArg Fin.val hb⟩
                      · ring
                      · ring
                      · ring
                    have hp2 : oneHot curF b * oneHot ⟨st.nl + 1, hnl_succ_lt⟩ a = 0 := by
                      simp only [oneHot_apply]
                      split_ifs with hb ha
                      · exfalso; apply h2
                        exact ⟨congrArg Fin.val ha, congrArg Fin.val hb⟩
                      · ring
                      · ring
                      · ring
                    rw [ite_eq_right hcond, hp1, hp2]
                    simp [st]
              have hpos' : shiftVec (reluVec (optPos (n := 2 * k) t)) = optPos (t + 1) := by
                rw [reluVec_of_nonneg (optPos_nonneg t), shiftVec_optPos htlt]
              have hA_fun : (fun a b : Fin (k + 1) ↦
                  relu (st.adj ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ : ℝ) +
                  relu (oneHot curF a * shiftVec (oneHot nlF) b + dyckStepSign .U - 1) +
                  relu (oneHot curF b * shiftVec (oneHot nlF) a + dyckStepSign .U - 1)) =
                  fun a b ↦ ((pathToTreeRun w (t + 1)).adj ⟨a.val, by omega⟩
                    ⟨b.val, by omega⟩ : ℝ) := funext fun a ↦ funext fun b ↦ hA'_eq a b
              rw [hc', hn', hp', hbf', hA_fun, hpos', add_zero]
              unfold p2tExpectedToken
              have hpar_eq : Option.map (fun j : Fin (w.semilength + 1) ↦
                  (⟨j.val, hw ▸ j.isLt⟩ : Fin (k + 1))) (p2tParAt w (t + 1)) = some curF := by
                simp only [p2tParAt, htlt_w, ↓reduceDIte, hstep, ↓reduceIte, Option.map_some]
                rfl
              have hcur_next : (pathToTreeRun w (t + 1)).cur = st.nl + 1 := by
                rw [pathToTreeRun_succ w htlt_w, hstep, pathToTreeStep_U]
              have hnl_next : (pathToTreeRun w (t + 1)).nl = st.nl + 1 := by
                rw [pathToTreeRun_succ w htlt_w, hstep, pathToTreeStep_U]
              simp only [hpar_eq, optOneHot_some]
              congr 1
              · exact congrArg oneHot (Fin.ext hcur_next.symm)
              · exact congrArg oneHot (Fin.ext hnl_next.symm)
          | D =>
              obtain ⟨hcur_pos, huniq_par⟩ := pathToTreeRun_D_unique_parent w htlt_w hstep
              have hcur_le_nl : st.cur ≤ st.nl := pathToTreeRun_cur_le_nl w ht_le_w
              obtain ⟨k0, hk0_lt, hk0_U, hk0_cur, hk0_lt_cur, hk0_adj⟩ :=
                pathToTreeRun_creation_unique w ht_le_w ⟨st.cur, pathToTreeRun_cur_lt w ht_le_w⟩
                  hcur_pos hcur_le_nl
              have hk0_lt_w : k0 < w.toList.length := lt_trans hk0_lt htlt_w
              have hk0_step : w.toList[k0] = .U := by
                rw [List.getElem?_eq_getElem hk0_lt_w] at hk0_U
                exact Option.some.inj hk0_U
              have hidxD_eq : idxD = ⟨2 * k + (k0 + 1), by omega⟩ := by
                rw [uhaArgmax_eq_iff]
                have hsc_k0 : dotProduct ((p2tHeadD k).K.mulVec (seq0 ⟨2 * k + (k0 + 1), by omega⟩))
                    ((p2tHeadD k).Q.eval (seq0 ⟨ctx.length - 1, Nat.sub_lt hpos Nat.one_pos⟩)) =
                    2 := by
                  rw [hHD_score, hseq0_cot (k0 + 1) (by omega)]
                  simp only [p2tExpectedToken, p2tCur_pack, p2tFlg_pack]
                  have heq : curF = ⟨(pathToTreeRun w (k0 + 1)).cur,
                      hw ▸ pathToTreeRun_cur_lt w (by omega)⟩ := Fin.ext hk0_cur.symm
                  rw [heq, oneHot_apply_self]; norm_num
                rw [hsc_k0]
                refine ⟨fun idx ↦ ?_, fun idx hlt ↦ ?_⟩
                · rw [hHD_score]
                  by_cases hin : idx.val < 2 * k
                  · set τ : Fin (2 * k) := ⟨idx.val, hin⟩
                    have heq : idx = ⟨τ.val, by omega⟩ := Fin.ext rfl
                    rw [heq, hseq0_in τ]; simp [p2tInputToken]
                  · set s := idx.val - 2 * k
                    have hs : s ≤ t := by omega
                    have heq : idx = ⟨2 * k + s, by omega⟩ := Fin.ext (by dsimp [s]; omega)
                    rw [heq, hseq0_cot s hs]
                    simp only [p2tExpectedToken, p2tCur_pack, p2tFlg_pack, oneHot_apply]
                    split_ifs <;> norm_num
                · rw [hHD_score]
                  by_cases hin : idx.val < 2 * k
                  · set τ : Fin (2 * k) := ⟨idx.val, hin⟩
                    have heq : idx = ⟨τ.val, by omega⟩ := Fin.ext rfl
                    rw [heq, hseq0_in τ]; simp [p2tInputToken]
                  · set s := idx.val - 2 * k
                    have hlt' : idx.val < 2 * k + (k0 + 1) := hlt
                    have hs_lt : s ≤ k0 := by omega
                    have heq : idx = ⟨2 * k + s, by omega⟩ := Fin.ext (by dsimp [s]; omega)
                    rw [heq, hseq0_cot s (by omega)]
                    simp only [p2tExpectedToken, p2tCur_pack, p2tFlg_pack, oneHot_apply]
                    have hne : curF ≠ ⟨(pathToTreeRun w s).cur,
                        hw ▸ pathToTreeRun_cur_lt w (by omega)⟩ := fun h ↦ by
                      have hv : st.cur = (pathToTreeRun w s).cur := congrArg Fin.val h
                      have hlt'' : (pathToTreeRun w s).cur < st.cur := hk0_lt_cur s hs_lt
                      omega
                    simp [hne]
              have hpar_idxD : p2tPar (seq0 idxD) =
                  oneHot ⟨(pathToTreeRun w k0).cur, hw ▸ pathToTreeRun_cur_lt w
                    (Nat.le_of_lt hk0_lt_w)⟩ := by
                rw [hidxD_eq, hseq0_cot (k0 + 1) (by omega)]
                simp only [p2tExpectedToken, p2tPar_pack, p2tParAt, hk0_lt_w, ↓reduceDIte,
                  hk0_step, ↓reduceIte, Option.map_some, optOneHot_some]
              have hfind_eq : findParentInAdj st.adj st.cur = (pathToTreeRun w k0).cur :=
                findParentInAdj_eq_of_unique (pathToTreeRun_cur_lt w ht_le_w)
                  (hk0_lt_cur k0 le_rfl) hk0_adj
              have hc' : reluVec (fun b ↦ shiftVec (oneHot nlF) b + dyckStepSign .D - 1) = 0 := by
                ext b; simp only [reluVec_apply, Pi.zero_apply, dyckStepSign_D]
                have h01 : shiftVec (oneHot nlF) b = 0 ∨ shiftVec (oneHot nlF) b = 1 := by
                  unfold shiftVec
                  split_ifs
                  · rw [oneHot_apply]; split_ifs <;> simp
                  · exact Or.inl rfl
                rcases h01 with h0 | h1 <;> [rw [h0]; rw [h1]] <;> norm_num [relu_of_nonpos]
              have hn' : reluVec (fun b ↦ oneHot nlF b - dyckStepSign .D - 1) = oneHot nlF := by
                ext b; simp only [reluVec_apply, dyckStepSign_D]
                have h01 : oneHot nlF b = 0 ∨ oneHot nlF b = 1 := by
                  rw [oneHot_apply]; split_ifs <;> simp
                rcases h01 with h0 | h1 <;> [rw [h0]; rw [h1]] <;>
                  norm_num [relu_of_nonneg, relu_of_nonpos]
              have hp' : reluVec (fun b ↦ oneHot curF b + dyckStepSign .D - 1) = 0 := by
                ext b; simp only [reluVec_apply, Pi.zero_apply, dyckStepSign_D]
                have h01 : oneHot curF b = 0 ∨ oneHot curF b = 1 := by
                  rw [oneHot_apply]; split_ifs <;> simp
                rcases h01 with h0 | h1 <;> [rw [h0]; rw [h1]] <;> norm_num [relu_of_nonpos]
              have hbf' : reluVec (fun b ↦ p2tPar (seq0 idxD) b - dyckStepSign .D - 1) =
                  oneHot ⟨(pathToTreeRun w k0).cur, hw ▸ pathToTreeRun_cur_lt w
                    (Nat.le_of_lt hk0_lt_w)⟩ := by
                rw [hpar_idxD]
                set pk0 : Fin (k + 1) :=
                  ⟨(pathToTreeRun w k0).cur, hw ▸ pathToTreeRun_cur_lt w (Nat.le_of_lt hk0_lt_w)⟩
                ext b; simp only [reluVec_apply, dyckStepSign_D]
                have h01 : oneHot pk0 b = 0 ∨ oneHot pk0 b = 1 := by
                  rw [oneHot_apply]; split_ifs <;> simp
                rcases h01 with h0 | h1 <;> [rw [h0]; rw [h1]] <;>
                  norm_num [relu_of_nonneg, relu_of_nonpos]
              have hA'_eq : ∀ a b : Fin (k + 1),
                  relu (st.adj ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ : ℝ) +
                  relu (oneHot curF a * shiftVec (oneHot nlF) b + dyckStepSign .D - 1) +
                  relu (oneHot curF b * shiftVec (oneHot nlF) a + dyckStepSign .D - 1) =
                  ((pathToTreeRun w (t + 1)).adj ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ : ℝ) := by
                intro a b
                rw [relu_of_nonneg (hA_nn a b), pathToTreeRun_succ w htlt_w, hstep,
                  pathToTreeStep_D]
                have hle1 : ∀ x y : Fin (k + 1),
                    oneHot curF x * shiftVec (oneHot nlF) y ≤ 1 := fun x y ↦ by
                  have hx : oneHot curF x ≤ 1 := by
                    rw [oneHot_apply]; split_ifs <;> norm_num
                  have hy : shiftVec (oneHot nlF) y ≤ 1 := by
                    unfold shiftVec; split_ifs
                    · rw [oneHot_apply]; split_ifs <;> norm_num
                    · norm_num
                  have hx0 : 0 ≤ oneHot curF x := oneHot_nonneg _ _
                  nlinarith
                rw [dyckStepSign_D,
                  relu_of_nonpos (by linarith [hle1 a b]),
                  relu_of_nonpos (by linarith [hle1 b a])]
                simp [st]
              have hA_fun : (fun a b : Fin (k + 1) ↦
                  relu (st.adj ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ : ℝ) +
                  relu (oneHot curF a * shiftVec (oneHot nlF) b + dyckStepSign .D - 1) +
                  relu (oneHot curF b * shiftVec (oneHot nlF) a + dyckStepSign .D - 1)) =
                  fun a b ↦ ((pathToTreeRun w (t + 1)).adj ⟨a.val, by omega⟩
                    ⟨b.val, by omega⟩ : ℝ) := funext fun a ↦ funext fun b ↦ hA'_eq a b
              have hpos' : shiftVec (reluVec (optPos (n := 2 * k) t)) = optPos (t + 1) := by
                rw [reluVec_of_nonneg (optPos_nonneg t), shiftVec_optPos htlt]
              rw [hc', hn', hp', hbf', hA_fun, hpos', zero_add]
              unfold p2tExpectedToken
              have hpar_none : Option.map (fun j : Fin (w.semilength + 1) ↦
                  (⟨j.val, hw ▸ j.isLt⟩ : Fin (k + 1))) (p2tParAt w (t + 1)) = none := by
                simp [p2tParAt, htlt_w, hstep]
              have hcur_next : (pathToTreeRun w (t + 1)).cur = (pathToTreeRun w k0).cur := by
                rw [pathToTreeRun_succ w htlt_w, hstep, pathToTreeStep_D]
                exact hfind_eq
              have hnl_next : (pathToTreeRun w (t + 1)).nl = st.nl := by
                rw [pathToTreeRun_succ w htlt_w, hstep, pathToTreeStep_D]
              simp only [hpar_none, optOneHot_none]
              congr 1
              · congr 1; exact Fin.ext hcur_next.symm
              · rw [zero_add]; congr 1; apply Fin.ext; exact hnl_next.symm

/-- Linear projection `π_A` extracting the flattened `(k+1)²`-entry adjacency block. -/
def p2tALin (k : ℕ) : (Fin (p2tDim (k + 1)) → ℝ) →ₗ[ℝ] (Fin ((k + 1) * (k + 1)) → ℝ) where
  toFun v j := v ⟨3 * (k + 1) + j.val, by have := j.isLt; dsimp only [p2tDim]; nlinarith⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Encode the adjacency matrix of a `PathToTreeState (k + 1)` as a flat vector in `ℝ^{(k+1)²}`. -/
def p2tEncodeAdj {k : ℕ} (st : PathToTreeState (k + 1)) : Fin ((k + 1) * (k + 1)) → ℝ := fun j ↦
  let m := k + 1
  (st.adj ⟨j.val / m, Nat.div_lt_of_lt_mul j.isLt⟩ ⟨j.val % m, Nat.mod_lt j.val (Nat.succ_pos k)⟩ :
    ℝ)

/-- Theorem `thm:cotpathtotree` (`main.tex:591-593, 857-933`): for every `m ≥ 1` (writing
`m = k + 1`), a single uniform one-layer, two-head unique hard-attention Transformer decoder of
dimension `m^2 + 6m` simulates Algorithm 1 (`algo:pathtotree`) on every Dyck word `w` of
semilength `k` (length `2(m - 1)`) in exactly `2(m - 1)` chain-of-thought steps, writing the
exact partial adjacency matrix into `π_A(y_t)` at every step `1 ≤ t ≤ 2(m - 1)` and producing
`pathToTreeAdj w` (reconstructing `ψ(w) = dyckToTree w`) at step `2(m - 1)`. -/
theorem thm_cotpathtotree (k : ℕ) :
    ∃ dec : TransformerDecoder (p2tDim (k + 1)) 1 2,
      RealizesViaCoT dec
        (fun _ : { w : DyckWord // w.semilength = k } ↦ True)
        (fun w ↦ p2tPrompt w.1 w.2)
        (fun _ ↦ p2tInitToken k)
        (fun _ ↦ 2 * k)
        (fun w t ↦
          { adj := fun a b ↦ (pathToTreeRun w.1 t).adj ⟨a.val, by have := w.2; omega⟩
              ⟨b.val, by have := w.2; omega⟩
            nl := (pathToTreeRun w.1 t).nl
            cur := (pathToTreeRun w.1 t).cur })
        (p2tALin k)
        p2tEncodeAdj ∧
      ∀ (w : DyckWord) (hw : w.semilength = k),
        (∀ a b : Fin (k + 1),
          p2tA (dec.cotOutput (p2tPrompt w hw) (p2tInitToken k) (2 * k)) a b =
            (pathToTreeAdj w ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ : ℝ)) ∧
        adjToOrderedTree (pathToTreeAdj w) 0 (w.semilength + 1) = dyckToTree w := by
  refine ⟨p2tDecoder k, ?_, ?_⟩
  · rw [realizesViaCoT_iff]
    intro w _ t _ ht
    rw [p2tDecoder_cotOutput_eq w.1 w.2 t ht]
    ext j
    have hj := j.isLt
    unfold p2tALin p2tEncodeAdj p2tExpectedToken packP2tVec
    simp only [LinearMap.coe_mk, AddHom.coe_mk]
    have h0 : ¬ (3 * (k + 1) + j.val < k + 1) := by omega
    have h1 : ¬ (3 * (k + 1) + j.val < 2 * (k + 1)) := by omega
    have h2 : ¬ (3 * (k + 1) + j.val < 3 * (k + 1)) := by omega
    have h3 : 3 * (k + 1) + j.val < 3 * (k + 1) + (k + 1) * (k + 1) := by omega
    simp only [h0, h1, h2, h3, ↓reduceDIte, Nat.add_sub_cancel_left]
  · intro w hw
    refine ⟨fun a b ↦ ?_, adjToOrderedTree_pathToTreeAdj w⟩
    rw [p2tDecoder_cotOutput_eq w hw (2 * k) le_rfl]
    simp only [p2tExpectedToken, p2tA_pack, pathToTreeAdj_eq]
    have hlen : w.toList.length = 2 * k := by rw [← w.two_mul_semilength_eq_length, hw]
    rw [hlen]

end Papers.arxiv_2608_11716
