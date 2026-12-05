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

public import Papers.arxiv_2608_11716.PathStrahlerDyn
public import Papers.arxiv_2608_11716.PathToTreeCoT

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# CoT Computation of Strahler Number from Dyck Path Encoding (`thm:cotpathstrahler`)

This module formalizes Theorem `thm:cotpathstrahler` (`main.tex:1177-1221`) from *Chain-of-Thought
Shows the Path to a Tree: Realizing Branching Complexity* (`arXiv:2608.11716`): for every
semilength `k` (Dyck words of length `n = 2k`), a uniform four-layer, single-head unique
hard-attention Transformer decoder of embedding dimension `d = 3n + 15` computes the Strahler number
`st(ψ(w))` of the ordered tree `ψ(w)` in exactly `n = 2k` chain-of-thought steps.

## Main definitions

* `Papers.arxiv_2608_11716.pstrDim`: embedding dimension `3n + 15` (`main.tex:1189`).
* `Papers.arxiv_2608_11716.pstrPrompt`, `Papers.arxiv_2608_11716.pstrInitToken`: Dyck-path
  prompt tokens `x_0, ..., x_{2k-1}` (`main.tex:1191`) and initial CoT token `y_0`
  (`main.tex:1195`).
* `Papers.arxiv_2608_11716.pstrDecoder`: the four-layer, single-head Transformer decoder
  combining `lem:shiftonehot` (Layer 1), Observation 3 rightmost same-height lookup (Layer 2),
  integer indicator extraction (Layer 3), and bilinear `(M, c)` fold gated via `lem:mMc` (Layer 4).

## Main results

* `Papers.arxiv_2608_11716.pstrDecoder_cotOutput_eq`: exact step-by-step CoT invariant for
  `0 ≤ t ≤ 2k`.
* `Papers.arxiv_2608_11716.thm_cotpathstrahler`: formalization of Theorem `thm:cotpathstrahler`
  via `RealizesViaCoT` in `n = 2k` CoT steps.
-/

public section

namespace Papers.arxiv_2608_11716

/-! ### Section 1: Embedding Layout (`d = 3n + 15`), Shifts, and Packing Helpers -/

/-- Embedding dimension `d = 3n + 15` for `thm:cotpathstrahler` (`main.tex:1189`). -/
def pstrDim (n : ℕ) : ℕ := 3 * n + 15

/-- Layer-1 FFN hidden dimension `4n + 15` implementing `lem:shiftonehot` inside Layer 1. -/
def pstrFF1Dim (n : ℕ) : ℕ := 4 * n + 15

/-- Block selector `π_pos`. -/
def pstrPos {n : ℕ} (v : Fin (pstrDim n) → ℝ) (i : Fin n) : ℝ :=
  v ⟨i.val, by unfold pstrDim; omega⟩
/-- Block selector `π_ht`. -/
def pstrHt {n : ℕ} (v : Fin (pstrDim n) → ℝ) (i : Fin n) : ℝ :=
  v ⟨n + i.val, by unfold pstrDim; omega⟩
/-- Block selector `π_{tmp_ht}`. -/
def pstrTmpHt {n : ℕ} (v : Fin (pstrDim n) → ℝ) (i : Fin n) : ℝ :=
  v ⟨2 * n + i.val, by unfold pstrDim; omega⟩

/-- Scalar block selector `j ∈ Fin 15` at coordinate `3n + j`. -/
def pstrScAt {n : ℕ} (j : Fin 15) (v : Fin (pstrDim n) → ℝ) : ℝ :=
  v ⟨3 * n + j.val, by unfold pstrDim; omega⟩

/-- Scalar selector `π_{pos_sc}`. -/
abbrev pstrPosSc {n : ℕ} (v : Fin (pstrDim n) → ℝ) : ℝ := pstrScAt 0 v
/-- Scalar selector `π_{tmp_{pos_sc}}`. -/
abbrev pstrTmpPosSc {n : ℕ} (v : Fin (pstrDim n) → ℝ) : ℝ := pstrScAt 1 v
/-- Scalar selector `π_q`. -/
abbrev pstrQ {n : ℕ} (v : Fin (pstrDim n) → ℝ) : ℝ := pstrScAt 2 v
/-- Scalar selector `π_{tmp_q}`. -/
abbrev pstrTmpQ {n : ℕ} (v : Fin (pstrDim n) → ℝ) : ℝ := pstrScAt 3 v
/-- Scalar selector `π_M`. -/
abbrev pstrM {n : ℕ} (v : Fin (pstrDim n) → ℝ) : ℝ := pstrScAt 4 v
/-- Scalar selector `π_c`. -/
abbrev pstrC {n : ℕ} (v : Fin (pstrDim n) → ℝ) : ℝ := pstrScAt 5 v
/-- Scalar selector `π_{M_buf}`. -/
abbrev pstrMbuf {n : ℕ} (v : Fin (pstrDim n) → ℝ) : ℝ := pstrScAt 6 v
/-- Scalar selector `π_{c_buf}`. -/
abbrev pstrCbuf {n : ℕ} (v : Fin (pstrDim n) → ℝ) : ℝ := pstrScAt 7 v
/-- Scalar selector `π_flg`. -/
abbrev pstrFlg {n : ℕ} (v : Fin (pstrDim n) → ℝ) : ℝ := pstrScAt 8 v
/-- Scratch selector `π_{tmp_0}`. -/
abbrev pstrTmp0 {n : ℕ} (v : Fin (pstrDim n) → ℝ) : ℝ := pstrScAt 9 v
/-- Scratch selector `π_{tmp_1}`. -/
abbrev pstrTmp1 {n : ℕ} (v : Fin (pstrDim n) → ℝ) : ℝ := pstrScAt 10 v
/-- Scratch selector `π_{tmp_2}`. -/
abbrev pstrTmp2 {n : ℕ} (v : Fin (pstrDim n) → ℝ) : ℝ := pstrScAt 11 v
/-- Scratch selector `π_{tmp_3}`. -/
abbrev pstrTmp3 {n : ℕ} (v : Fin (pstrDim n) → ℝ) : ℝ := pstrScAt 12 v
/-- Scratch selector `π_{tmp_4}`. -/
abbrev pstrTmp4 {n : ℕ} (v : Fin (pstrDim n) → ℝ) : ℝ := pstrScAt 13 v
/-- Scratch selector `π_{tmp_5}`. -/
abbrev pstrTmp5 {n : ℕ} (v : Fin (pstrDim n) → ℝ) : ℝ := pstrScAt 14 v

@[simp] theorem pstrPos_add {n : ℕ} (x y : Fin (pstrDim n) → ℝ) :
    pstrPos (x + y) = pstrPos x + pstrPos y := by rfl
@[simp] theorem pstrPos_smul {n : ℕ} (a : ℝ) (x : Fin (pstrDim n) → ℝ) :
    pstrPos (a • x) = a • pstrPos x := by rfl
@[simp] theorem pstrHt_add {n : ℕ} (x y : Fin (pstrDim n) → ℝ) :
    pstrHt (x + y) = pstrHt x + pstrHt y := by rfl
@[simp] theorem pstrHt_smul {n : ℕ} (a : ℝ) (x : Fin (pstrDim n) → ℝ) :
    pstrHt (a • x) = a • pstrHt x := by rfl
@[simp] theorem pstrTmpHt_add {n : ℕ} (x y : Fin (pstrDim n) → ℝ) :
    pstrTmpHt (x + y) = pstrTmpHt x + pstrTmpHt y := by rfl
@[simp] theorem pstrTmpHt_smul {n : ℕ} (a : ℝ) (x : Fin (pstrDim n) → ℝ) :
    pstrTmpHt (a • x) = a • pstrTmpHt x := by rfl
@[simp] theorem pstrScAt_add {n : ℕ} (j : Fin 15) (x y : Fin (pstrDim n) → ℝ) :
    pstrScAt j (x + y) = pstrScAt j x + pstrScAt j y := by rfl
@[simp] theorem pstrScAt_smul {n : ℕ} (j : Fin 15) (a : ℝ) (x : Fin (pstrDim n) → ℝ) :
    pstrScAt j (a • x) = a * pstrScAt j x := by rfl

/-- Pack three `Fin n → ℝ` blocks and fifteen scalars into `ℝ^{3n + 15}`. -/
def packPstrVec {n : ℕ} (pos ht tmpHt : Fin n → ℝ) (sc : Fin 15 → ℝ) :
    Fin (pstrDim n) → ℝ := fun k ↦
  if h0 : k.val < n then pos ⟨k.val, h0⟩
  else if h1 : k.val < 2 * n then ht ⟨k.val - n, by omega⟩
  else if h2 : k.val < 3 * n then tmpHt ⟨k.val - 2 * n, by omega⟩
  else sc ⟨k.val - 3 * n, by have := k.isLt; unfold pstrDim at this; omega⟩

/-- Convenience constructor for the 15-scalar tail. -/
abbrev pstrSc (ps tps q tq M c Mb cb flg t0 t1 t2 t3 t4 t5 : ℝ) : Fin 15 → ℝ :=
  ![ps, tps, q, tq, M, c, Mb, cb, flg, t0, t1, t2, t3, t4, t5]

@[simp] theorem pstrPos_pack {n : ℕ} (pos ht tmpHt : Fin n → ℝ) (sc : Fin 15 → ℝ) :
    pstrPos (packPstrVec pos ht tmpHt sc) = pos := by
  ext i; simp [pstrPos, packPstrVec, i.isLt]

@[simp] theorem pstrHt_pack {n : ℕ} (pos ht tmpHt : Fin n → ℝ) (sc : Fin 15 → ℝ) :
    pstrHt (packPstrVec pos ht tmpHt sc) = ht := by
  ext i; unfold pstrHt packPstrVec; dsimp only; split_ifs <;> (try omega); congr 1
  exact Fin.ext (by simp)

@[simp] theorem pstrTmpHt_pack {n : ℕ} (pos ht tmpHt : Fin n → ℝ) (sc : Fin 15 → ℝ) :
    pstrTmpHt (packPstrVec pos ht tmpHt sc) = tmpHt := by
  ext i; unfold pstrTmpHt packPstrVec; dsimp only; split_ifs <;> (try omega); congr 1
  exact Fin.ext (by simp)

@[simp] theorem pstrScAt_pack {n : ℕ} (j : Fin 15) (pos ht tmpHt : Fin n → ℝ) (sc : Fin 15 → ℝ) :
    pstrScAt j (packPstrVec pos ht tmpHt sc) = sc j := by
  unfold pstrScAt packPstrVec; dsimp only; split_ifs <;> (try omega); congr 1
  exact Fin.ext (by simp)

theorem packPstrVec_add {n : ℕ} (p₁ h₁ th₁ p₂ h₂ th₂ : Fin n → ℝ) (sc₁ sc₂ : Fin 15 → ℝ) :
    packPstrVec p₁ h₁ th₁ sc₁ + packPstrVec p₂ h₂ th₂ sc₂ =
      packPstrVec (p₁ + p₂) (h₁ + h₂) (th₁ + th₂) (sc₁ + sc₂) := by
  ext k; unfold packPstrVec; simp only [Pi.add_apply]; split_ifs <;> rfl

theorem packPstrVec_smul {n : ℕ} (a : ℝ) (p h th : Fin n → ℝ) (sc : Fin 15 → ℝ) :
    a • packPstrVec p h th sc = packPstrVec (a • p) (a • h) (a • th) (a • sc) := by
  ext k; unfold packPstrVec; simp only [Pi.smul_apply, smul_eq_mul]; split_ifs <;> rfl

theorem packPstrVec_zero {n : ℕ} : packPstrVec (n := n) 0 0 0 0 = 0 := by
  ext k; unfold packPstrVec; split_ifs <;> rfl

theorem reluVec_packPstrVec {n : ℕ} (p h th : Fin n → ℝ) (sc : Fin 15 → ℝ) :
    reluVec (packPstrVec p h th sc) =
      packPstrVec (reluVec p) (reluVec h) (reluVec th) (reluVec sc) := by
  ext k; unfold packPstrVec; simp only [reluVec_apply]; split_ifs <;> rfl

private theorem pstrSc_add (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14
    b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 : ℝ) :
    pstrSc a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 +
      pstrSc b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 =
    pstrSc (a0 + b0) (a1 + b1) (a2 + b2) (a3 + b3) (a4 + b4) (a5 + b5) (a6 + b6) (a7 + b7)
      (a8 + b8) (a9 + b9) (a10 + b10) (a11 + b11) (a12 + b12) (a13 + b13) (a14 + b14) := by
  ext i; fin_cases i <;> rfl

private theorem pstrSc_smul (s a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 : ℝ) :
    s • pstrSc a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 =
    pstrSc (s * a0) (s * a1) (s * a2) (s * a3) (s * a4) (s * a5) (s * a6) (s * a7)
      (s * a8) (s * a9) (s * a10) (s * a11) (s * a12) (s * a13) (s * a14) := by
  ext i; fin_cases i <;> rfl

private theorem reluVec_pstrSc (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 : ℝ) :
    reluVec (pstrSc a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14) =
    pstrSc (relu a0) (relu a1) (relu a2) (relu a3) (relu a4) (relu a5) (relu a6) (relu a7)
      (relu a8) (relu a9) (relu a10) (relu a11) (relu a12) (relu a13) (relu a14) := by
  ext i; fin_cases i <;> simp [reluVec_apply]

private theorem reluVec_zero_eq' {m : ℕ} : reluVec (0 : Fin m → ℝ) = 0 :=
  reluVec_of_nonneg (fun _ ↦ le_rfl)

/-- Layer-1 FFN hidden-space packer `[pos ‖ ht ‖ shR ‖ shL ‖ sc] ∈ ℝ^{4n + 15}`. -/
def packPstrFF1 {n : ℕ} (pos ht shR shL : Fin n → ℝ) (sc : Fin 15 → ℝ) :
    Fin (pstrFF1Dim n) → ℝ := fun k ↦
  if h0 : k.val < n then pos ⟨k.val, h0⟩
  else if h1 : k.val < 2 * n then ht ⟨k.val - n, by omega⟩
  else if h2 : k.val < 3 * n then shR ⟨k.val - 2 * n, by omega⟩
  else if h3 : k.val < 4 * n then shL ⟨k.val - 3 * n, by omega⟩
  else sc ⟨k.val - 4 * n, by have := k.isLt; unfold pstrFF1Dim at this; omega⟩

/-- Layer-1 hidden `pos` selector. -/
def ff1Pos {n : ℕ} (u : Fin (pstrFF1Dim n) → ℝ) (i : Fin n) : ℝ :=
  u ⟨i.val, by unfold pstrFF1Dim; omega⟩
/-- Layer-1 hidden `ht` selector. -/
def ff1Ht {n : ℕ} (u : Fin (pstrFF1Dim n) → ℝ) (i : Fin n) : ℝ :=
  u ⟨n + i.val, by unfold pstrFF1Dim; omega⟩
/-- Layer-1 hidden right-shift selector. -/
def ff1ShR {n : ℕ} (u : Fin (pstrFF1Dim n) → ℝ) (i : Fin n) : ℝ :=
  u ⟨2 * n + i.val, by unfold pstrFF1Dim; omega⟩
/-- Layer-1 hidden left-shift selector. -/
def ff1ShL {n : ℕ} (u : Fin (pstrFF1Dim n) → ℝ) (i : Fin n) : ℝ :=
  u ⟨3 * n + i.val, by unfold pstrFF1Dim; omega⟩
/-- Layer-1 hidden scalar selector `j ∈ Fin 15`. -/
def ff1ScAt {n : ℕ} (j : Fin 15) (u : Fin (pstrFF1Dim n) → ℝ) : ℝ :=
  u ⟨4 * n + j.val, by unfold pstrFF1Dim; omega⟩

@[simp] theorem ff1Pos_add {n : ℕ} (x y : Fin (pstrFF1Dim n) → ℝ) :
    ff1Pos (x + y) = ff1Pos x + ff1Pos y := by rfl
@[simp] theorem ff1Pos_smul {n : ℕ} (a : ℝ) (x : Fin (pstrFF1Dim n) → ℝ) :
    ff1Pos (a • x) = a • ff1Pos x := by rfl
@[simp] theorem ff1Ht_add {n : ℕ} (x y : Fin (pstrFF1Dim n) → ℝ) :
    ff1Ht (x + y) = ff1Ht x + ff1Ht y := by rfl
@[simp] theorem ff1Ht_smul {n : ℕ} (a : ℝ) (x : Fin (pstrFF1Dim n) → ℝ) :
    ff1Ht (a • x) = a • ff1Ht x := by rfl
@[simp] theorem ff1ShR_add {n : ℕ} (x y : Fin (pstrFF1Dim n) → ℝ) :
    ff1ShR (x + y) = ff1ShR x + ff1ShR y := by rfl
@[simp] theorem ff1ShR_smul {n : ℕ} (a : ℝ) (x : Fin (pstrFF1Dim n) → ℝ) :
    ff1ShR (a • x) = a • ff1ShR x := by rfl
@[simp] theorem ff1ShL_add {n : ℕ} (x y : Fin (pstrFF1Dim n) → ℝ) :
    ff1ShL (x + y) = ff1ShL x + ff1ShL y := by rfl
@[simp] theorem ff1ShL_smul {n : ℕ} (a : ℝ) (x : Fin (pstrFF1Dim n) → ℝ) :
    ff1ShL (a • x) = a • ff1ShL x := by rfl
@[simp] theorem ff1ScAt_add {n : ℕ} (j : Fin 15) (x y : Fin (pstrFF1Dim n) → ℝ) :
    ff1ScAt j (x + y) = ff1ScAt j x + ff1ScAt j y := by rfl
@[simp] theorem ff1ScAt_smul {n : ℕ} (j : Fin 15) (a : ℝ) (x : Fin (pstrFF1Dim n) → ℝ) :
    ff1ScAt j (a • x) = a * ff1ScAt j x := by rfl

@[simp] theorem ff1Pos_pack {n : ℕ} (pos ht shR shL : Fin n → ℝ) (sc : Fin 15 → ℝ) :
    ff1Pos (packPstrFF1 pos ht shR shL sc) = pos := by
  ext i; simp [ff1Pos, packPstrFF1, i.isLt]

@[simp] theorem ff1Ht_pack {n : ℕ} (pos ht shR shL : Fin n → ℝ) (sc : Fin 15 → ℝ) :
    ff1Ht (packPstrFF1 pos ht shR shL sc) = ht := by
  ext i; unfold ff1Ht packPstrFF1; dsimp only; split_ifs <;> (try omega); congr 1
  exact Fin.ext (by simp)

@[simp] theorem ff1ShR_pack {n : ℕ} (pos ht shR shL : Fin n → ℝ) (sc : Fin 15 → ℝ) :
    ff1ShR (packPstrFF1 pos ht shR shL sc) = shR := by
  ext i; unfold ff1ShR packPstrFF1; dsimp only; split_ifs <;> (try omega); congr 1
  exact Fin.ext (by simp)

@[simp] theorem ff1ShL_pack {n : ℕ} (pos ht shR shL : Fin n → ℝ) (sc : Fin 15 → ℝ) :
    ff1ShL (packPstrFF1 pos ht shR shL sc) = shL := by
  ext i; unfold ff1ShL packPstrFF1; dsimp only; split_ifs <;> (try omega); congr 1
  exact Fin.ext (by simp)

@[simp] theorem ff1ScAt_pack {n : ℕ} (j : Fin 15) (pos ht shR shL : Fin n → ℝ) (sc : Fin 15 → ℝ) :
    ff1ScAt j (packPstrFF1 pos ht shR shL sc) = sc j := by
  unfold ff1ScAt packPstrFF1; dsimp only; split_ifs <;> (try omega); congr 1
  exact Fin.ext (by simp)

theorem packPstrFF1_add {n : ℕ} (p₁ h₁ r₁ l₁ p₂ h₂ r₂ l₂ : Fin n → ℝ) (sc₁ sc₂ : Fin 15 → ℝ) :
    packPstrFF1 p₁ h₁ r₁ l₁ sc₁ + packPstrFF1 p₂ h₂ r₂ l₂ sc₂ =
      packPstrFF1 (p₁ + p₂) (h₁ + h₂) (r₁ + r₂) (l₁ + l₂) (sc₁ + sc₂) := by
  ext k; unfold packPstrFF1; simp only [Pi.add_apply]; split_ifs <;> rfl

theorem packPstrFF1_smul {n : ℕ} (a : ℝ) (p h r l : Fin n → ℝ) (sc : Fin 15 → ℝ) :
    a • packPstrFF1 p h r l sc = packPstrFF1 (a • p) (a • h) (a • r) (a • l) (a • sc) := by
  ext k; unfold packPstrFF1; simp only [Pi.smul_apply, smul_eq_mul]; split_ifs <;> rfl

theorem reluVec_packPstrFF1 {n : ℕ} (p h r l : Fin n → ℝ) (sc : Fin 15 → ℝ) :
    reluVec (packPstrFF1 p h r l sc) =
      packPstrFF1 (reluVec p) (reluVec h) (reluVec r) (reluVec l) (reluVec sc) := by
  ext k; unfold packPstrFF1; simp only [reluVec_apply]; split_ifs <;> rfl

/-- Left coordinate shift `(S_L v)_b = v_{b+1}` for `b + 1 < n`, `0` otherwise
(`lem:shiftonehot`, `main.tex:1066`). -/
def shiftLeftVec {n : ℕ} (v : Fin n → ℝ) : Fin n → ℝ := fun b ↦
  if h : b.val + 1 < n then v ⟨b.val + 1, h⟩ else 0

@[simp] theorem shiftLeftVec_zero {n : ℕ} : shiftLeftVec (0 : Fin n → ℝ) = 0 := by
  ext b; unfold shiftLeftVec; split_ifs <;> rfl

theorem shiftLeftVec_add {n : ℕ} (u v : Fin n → ℝ) :
    shiftLeftVec (u + v) = shiftLeftVec u + shiftLeftVec v := by
  ext b; unfold shiftLeftVec; simp only [Pi.add_apply]; split_ifs <;> simp

theorem shiftLeftVec_smul {n : ℕ} (a : ℝ) (v : Fin n → ℝ) :
    shiftLeftVec (a • v) = a • shiftLeftVec v := by
  ext b; unfold shiftLeftVec; simp only [Pi.smul_apply, smul_eq_mul]; split_ifs <;> simp

theorem shiftLeftVec_nonneg {n : ℕ} {v : Fin n → ℝ} (hv : ∀ i, 0 ≤ v i) (b : Fin n) :
    0 ≤ shiftLeftVec v b := by
  unfold shiftLeftVec; split_ifs with h
  · exact hv _
  · exact le_rfl

theorem shiftLeftVec_le_one {n : ℕ} {v : Fin n → ℝ} (hv : ∀ i, v i ≤ 1) (b : Fin n) :
    shiftLeftVec v b ≤ 1 := by
  unfold shiftLeftVec; split_ifs with h
  · exact hv _
  · norm_num

theorem optPos_le_one {n : ℕ} (t : ℕ) (i : Fin n) : optPos t i ≤ 1 := by
  by_cases h : t < n
  · rw [optPos_of_lt h, oneHot_apply]; split_ifs <;> norm_num
  · rw [optPos_of_ge (by omega)]; norm_num

theorem shiftLeftVec_optPos_succ {n j : ℕ} (hj : j + 1 < n) :
    shiftLeftVec (optPos (n := n) (j + 1)) = optPos (n := n) j := by
  rw [optPos_of_lt hj, optPos_of_lt (by omega)]
  ext b; unfold shiftLeftVec
  split_ifs with hb
  · simp only [oneHot_apply]
    by_cases hbj : b.val = j
    · have h2 : b = ⟨j, by omega⟩ := Fin.ext hbj
      simp [h2]
    · have h1 : (⟨b.val + 1, hb⟩ : Fin n) ≠ ⟨j + 1, hj⟩ := fun h ↦ by
        have := congrArg Fin.val h; dsimp only at this; omega
      have h2 : b ≠ ⟨j, by omega⟩ := fun h ↦ hbj (congrArg Fin.val h)
      simp [h1, h2]
  · rw [oneHot_apply]
    have h2 : b ≠ ⟨j, by omega⟩ := fun h ↦ by
      have := congrArg Fin.val h; dsimp only at this; omega
    simp [h2]

/-! ### Section 2: Prompt Tokens, Expected CoT Tokens, and Initial Token -/

/-- Step-sign recorded in `π_q(y_t)`: `+1` at `t = 0`, and `dyckStepSign w[t - 1]` for `t ≥ 1`. -/
def pstrQAt (w : DyckWord) : ℕ → ℝ
  | 0 => 1
  | t + 1 => match w.toList[t]? with | some s => dyckStepSign s | none => 1

/-- Dyck-path input token `x_τ` (`main.tex:1191`) for `τ : Fin (2k)`. -/
def pstrInputToken {k : ℕ} (w : DyckWord) (hw : w.semilength = k) (τ : Fin (2 * k)) :
    Fin (pstrDim (2 * k)) → ℝ :=
  let hlen : w.toList.length = 2 * k := by rw [← w.two_mul_semilength_eq_length, hw]
  packPstrVec (oneHot τ) (optPos (dyckOrdinate w τ.val)) 0
    (pstrSc ((τ.val + 1 : ℕ) : ℝ) 0 (dyckStepSign (w.toList[τ.val]'(by omega)))
      0 0 0 0 0 0 0 0 0 0 0 0)

/-- Input prompt `[x_0, ..., x_{2k - 1}]` of length `2k`. -/
def pstrPrompt {k : ℕ} (w : DyckWord) (hw : w.semilength = k) :
    List (Fin (pstrDim (2 * k)) → ℝ) :=
  (List.finRange (2 * k)).map (pstrInputToken w hw)

theorem pstrPrompt_length {k : ℕ} (w : DyckWord) (hw : w.semilength = k) :
    (pstrPrompt w hw).length = 2 * k := by
  simp [pstrPrompt]

theorem pstrPrompt_getElem {k : ℕ} (w : DyckWord) (hw : w.semilength = k) (τ : Fin (2 * k)) :
    (pstrPrompt w hw)[τ.val]'(by rw [pstrPrompt_length]; exact τ.isLt) =
      pstrInputToken w hw τ := by
  simp [pstrPrompt]

/-- Expected CoT token `y_t` at time `0 ≤ t ≤ 2k` (`main.tex:1193-1207`). -/
def pstrExpectedToken (w : DyckWord) (k t : ℕ) : Fin (pstrDim (2 * k)) → ℝ :=
  let acc := pathStrahlerAt w t
  packPstrVec (optPos t) (optPos (dyckOrdinate w t)) 0
    (pstrSc ((t + 1 : ℕ) : ℝ) 0 (pstrQAt w t) 0 (acc.1 : ℝ) (acc.2 : ℝ) 0 0 1 0 0 0 0 0 0)

/-- Initial CoT token `y_0` depending only on `k` (`main.tex:1195`). -/
def pstrInitToken (k : ℕ) : Fin (pstrDim (2 * k)) → ℝ :=
  packPstrVec (optPos 0) (optPos 0) 0 (pstrSc 1 0 1 0 0 0 0 0 1 0 0 0 0 0 0)

theorem pstrInitToken_eq_expected (w : DyckWord) (k : ℕ) :
    pstrInitToken k = pstrExpectedToken w k 0 := by
  simp [pstrInitToken, pstrExpectedToken, pathStrahlerAt_zero, pstrQAt]

/-! ### Section 3: Four-Layer Single-Head Decoder (`pstrDecoder`) -/

/-- Layer 1 single head (`main.tex:1209`): matches `pos` against `pos` so UHA selects the
lowest-indexed match `x_t` and copies `q(x_t)` into `tmp_q`. -/
def pstrHead1 (n : ℕ) : AttentionHead (pstrDim n) n (pstrDim n) where
  Q := BilinProj.ofLinear
    { toFun := pstrPos
      map_add' := pstrPos_add
      map_smul' := pstrPos_smul }
  K := linToMatrix
    { toFun := pstrPos
      map_add' := pstrPos_add
      map_smul' := pstrPos_smul }
  V := linToMatrix
    { toFun := fun v ↦
        packPstrVec 0 0 0 (pstrSc 0 0 0 (pstrQ v) 0 0 0 0 0 0 0 0 0 0 0)
      map_add' := fun x y ↦ by
        simp only [pstrScAt_add, packPstrVec_add, pstrSc_add, add_zero]
      map_smul' := fun a x ↦ by
        simp only [pstrScAt_smul, packPstrVec_smul, pstrSc_smul, smul_zero, mul_zero,
          RingHom.id_apply] }

/-- Layer 1 FFN first projection `W₁^{(1)}` implementing `lem:shiftonehot` (`main.tex:1209`):
prepares `(1/2) * tmp_q + S_R(ht) - 1/2` and `-(1/2) * tmp_q + S_L(ht) - 1/2` while preserving
`pos, ht, pos_sc, tmp_q, M, c, flg`. -/
noncomputable def pstrW1_1 (n : ℕ) : BilinProj (pstrDim n) (pstrFF1Dim n) where
  bilin := 0
  linear :=
    { toFun := fun v ↦
        packPstrFF1 (pstrPos v) (pstrHt v)
          (fun i ↦ (1 / 2 : ℝ) * pstrTmpQ v + shiftVec (pstrHt v) i)
          (fun i ↦ -(1 / 2 : ℝ) * pstrTmpQ v + shiftLeftVec (pstrHt v) i)
          (pstrSc (pstrPosSc v) (-pstrTmpQ v) 0 (pstrTmpQ v) (pstrM v) (pstrC v)
            0 0 (pstrFlg v) 0 0 0 0 0 0)
      map_add' := fun x y ↦ by
        simp only [pstrPos_add, pstrHt_add, pstrScAt_add, shiftVec_add, shiftLeftVec_add,
          packPstrFF1_add, pstrSc_add, add_zero, neg_add]
        congr 1 <;> (ext i; simp only [Pi.add_apply]; ring)
      map_smul' := fun a x ↦ by
        simp only [pstrPos_smul, pstrHt_smul, pstrScAt_smul, shiftVec_smul, shiftLeftVec_smul,
          packPstrFF1_smul, pstrSc_smul, mul_zero, RingHom.id_apply, mul_neg]
        congr 1 <;> (ext i; simp only [Pi.smul_apply, smul_eq_mul]; ring) }
  bias := packPstrFF1 0 0 (fun _ ↦ -(1 / 2 : ℝ)) (fun _ ↦ -(1 / 2 : ℝ)) 0

/-- Layer 1 FFN second projection `W₂^{(1)}` (`main.tex:1209`): sums the two gated shifts into
`tmp_ht` and reconstructs signed `tmp_q = relu(tmp_q) - relu(-tmp_q)`. -/
def pstrW2_1 (n : ℕ) : BilinProj (pstrFF1Dim n) (pstrDim n) :=
  BilinProj.ofLinear
    { toFun := fun u ↦
        packPstrVec (ff1Pos u) (ff1Ht u) (ff1ShR u + ff1ShL u)
          (pstrSc (ff1ScAt 0 u) 0 0 (ff1ScAt 3 u - ff1ScAt 1 u) (ff1ScAt 4 u) (ff1ScAt 5 u)
            0 0 (ff1ScAt 8 u) 0 0 0 0 0 0)
      map_add' := fun x y ↦ by
        simp only [ff1Pos_add, ff1Ht_add, ff1ShR_add, ff1ShL_add, ff1ScAt_add,
          packPstrVec_add, pstrSc_add, add_zero]
        congr 1
        · ext i; simp only [Pi.add_apply]; ring
        · ext i; fin_cases i <;> simp; ring
      map_smul' := fun a x ↦ by
        simp only [ff1Pos_smul, ff1Ht_smul, ff1ShR_smul, ff1ShL_smul, ff1ScAt_smul,
          packPstrVec_smul, pstrSc_smul, mul_zero, RingHom.id_apply]
        congr 1
        · ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
        · ext i; fin_cases i <;> simp; ring }

/-- Layer 1 of `pstrDecoder`. -/
noncomputable def pstrLayer1 (n : ℕ) : DecoderLayer (pstrDim n) 1 where
  dK := n
  dV := pstrDim n
  dFF := pstrFF1Dim n
  heads := ![pstrHead1 n]
  W_O := Matrix.of fun i p ↦ if p.2 = i then 1 else 0
  W1 := pstrW1_1 n
  W2 := pstrW2_1 n

/-- Key scaling `λ = n + 2 > n + 1` for Layer 2's rightmost same-height lookup
(`main.tex:1211`). -/
def pstrLam (n : ℕ) : ℝ := (n + 2 : ℝ)

/-- Layer 2 single head (`main.tex:1211-1218`): queries `[tmp_ht ‖ flg ‖ flg]` against
`[λ · ht ‖ pos_sc ‖ 2λ · flg]` so UHA strictly selects the rightmost CoT token `y_{t'}` (`flg = 1`)
with `ht(y_{t'}) = tmp_ht(y_t^{(1)})`, and copies `(M, c)` into `(M_buf, c_buf)`. -/
def pstrHead2 (n : ℕ) : AttentionHead (pstrDim n) (n + 2) (pstrDim n) where
  Q := BilinProj.ofLinear
    { toFun := fun v j ↦ if h : j.val < n then pstrTmpHt v ⟨j.val, h⟩ else pstrFlg v
      map_add' := fun x y ↦ by
        ext j; simp only [Pi.add_apply]; split_ifs <;> rfl
      map_smul' := fun a x ↦ by
        ext j; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> rfl }
  K := linToMatrix
    { toFun := fun v j ↦
        if h : j.val < n then pstrLam n * pstrHt v ⟨j.val, h⟩
        else if j.val = n then pstrPosSc v
        else 2 * pstrLam n * pstrFlg v
      map_add' := fun x y ↦ by
        ext j; simp only [Pi.add_apply, pstrHt_add, pstrScAt_add]
        split_ifs <;> ring
      map_smul' := fun a x ↦ by
        ext j; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, pstrHt_smul, pstrScAt_smul]
        split_ifs <;> ring }
  V := linToMatrix
    { toFun := fun v ↦
        packPstrVec 0 0 0 (pstrSc 0 0 0 0 0 0 (pstrM v) (pstrC v) 0 0 0 0 0 0 0)
      map_add' := fun x y ↦ by
        simp only [pstrScAt_add, packPstrVec_add, pstrSc_add, add_zero]
      map_smul' := fun a x ↦ by
        simp only [pstrScAt_smul, packPstrVec_smul, pstrSc_smul, smul_zero, mul_zero,
          RingHom.id_apply] }

/-- Layer 2 FFN first projection `W₁^{(2)}`: shifts `c ↦ c - 1` (`relu(c - 1) = 1[c ≥ 2]`) and
splits signed `tmp_q` into `(relu(tmp_q), relu(-tmp_q))`. -/
def pstrW1_2 (n : ℕ) : BilinProj (pstrDim n) (pstrDim n) where
  bilin := 0
  linear :=
    { toFun := fun v ↦
        packPstrVec (pstrPos v) (pstrHt v) (pstrTmpHt v)
          (pstrSc (pstrPosSc v) (-pstrTmpQ v) 0 (pstrTmpQ v) (pstrM v) (pstrC v)
            (pstrMbuf v) (pstrCbuf v) (pstrFlg v) 0 0 0 0 0 0)
      map_add' := fun x y ↦ by
        simp only [pstrPos_add, pstrHt_add, pstrTmpHt_add, pstrScAt_add,
          packPstrVec_add, pstrSc_add, add_zero, neg_add]
      map_smul' := fun a x ↦ by
        simp only [pstrPos_smul, pstrHt_smul, pstrTmpHt_smul, pstrScAt_smul,
          packPstrVec_smul, pstrSc_smul, mul_zero, RingHom.id_apply, mul_neg] }
  bias := packPstrVec 0 0 0 (pstrSc 0 0 0 0 0 (-1) 0 0 0 0 0 0 0 0 0)

/-- Layer 2 FFN second projection `W₂^{(2)}`: forms `s = M + relu(c - 1)` and populates
`(D - 1, D, D + 1)` with `D = s - M_buf` into `tmp₀..tmp₂`. -/
def pstrW2_2 (n : ℕ) : BilinProj (pstrDim n) (pstrDim n) where
  bilin := 0
  linear :=
    { toFun := fun v ↦
        let s := pstrM v + pstrC v
        let d := s - pstrMbuf v
        packPstrVec (pstrPos v) (pstrHt v) (pstrTmpHt v)
          (pstrSc (pstrPosSc v) 0 0 (pstrTmpQ v - pstrTmpPosSc v) s 0
            (pstrMbuf v) (pstrCbuf v) (pstrFlg v) d d d 0 0 0)
      map_add' := fun x y ↦ by
        simp only [pstrPos_add, pstrHt_add, pstrTmpHt_add, pstrScAt_add,
          packPstrVec_add, pstrSc_add, add_zero]
        congr 1; ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun a x ↦ by
        simp only [pstrPos_smul, pstrHt_smul, pstrTmpHt_smul, pstrScAt_smul,
          packPstrVec_smul, pstrSc_smul, mul_zero, RingHom.id_apply]
        congr 1; ext i; fin_cases i <;> simp <;> ring }
  bias := packPstrVec 0 0 0 (pstrSc 0 0 0 0 0 0 0 0 0 (-1) 0 1 0 0 0)

/-- Layer 2 of `pstrDecoder`. -/
def pstrLayer2 (n : ℕ) : DecoderLayer (pstrDim n) 1 where
  dK := n + 2
  dV := pstrDim n
  dFF := pstrDim n
  heads := ![pstrHead2 n]
  W_O := Matrix.of fun i p ↦ if p.2 = i then 1 else 0
  W1 := pstrW1_2 n
  W2 := pstrW2_2 n

/-- Layer 3 FFN first projection `W₁^{(3)}` (`main.tex:1220`): moves `tmp_ht → ht` and prepares
shifted `D` and `c_buf` units for integer indicator extraction inside `ℝ^{3n + 15}`. -/
def pstrW1_3 (n : ℕ) : BilinProj (pstrDim n) (pstrDim n) where
  bilin := 0
  linear :=
    { toFun := fun v ↦
        packPstrVec (pstrPos v) (pstrTmpHt v) 0
          (pstrSc (pstrPosSc v) (-pstrTmpQ v) (pstrTmpQ v) (pstrM v)
            (pstrTmp2 v) (pstrTmp1 v) (pstrTmp0 v) (-pstrTmp1 v) (pstrFlg v)
            (-pstrTmp2 v) (pstrCbuf v) (pstrCbuf v) (pstrCbuf v) 0 0)
      map_add' := fun x y ↦ by
        simp only [pstrPos_add, pstrTmpHt_add, pstrScAt_add,
          packPstrVec_add, pstrSc_add, add_zero, neg_add]
      map_smul' := fun a x ↦ by
        simp only [pstrPos_smul, pstrTmpHt_smul, pstrScAt_smul,
          packPstrVec_smul, pstrSc_smul, smul_zero, mul_zero, RingHom.id_apply, mul_neg] }
  bias := packPstrVec 0 0 0 (pstrSc 0 0 0 0 0 0 0 0 0 0 1 0 (-1) 0 0)

/-- Layer 3 FFN second projection `W₂^{(3)}` (`main.tex:1220`): outputs `M ← max(s, M_u)` and
places `(1[D>0], 1[D=0], 1[D<0], 1[c_u=0], 1[c_u>0])` into `tmp₀..tmp₄`. -/
def pstrW2_3 (n : ℕ) : BilinProj (pstrDim n) (pstrDim n) :=
  BilinProj.ofLinear
    { toFun := fun v ↦
        let rDp1 := pstrM v
        let rD := pstrC v
        let rDm1 := pstrMbuf v
        let rND := pstrCbuf v
        let rNDm1 := pstrTmp0 v
        let rCbp1 := pstrTmp1 v
        let rCb := pstrTmp2 v
        let rCbm1 := pstrTmp3 v
        packPstrVec (pstrPos v) (pstrHt v) 0
          (pstrSc (pstrPosSc v) 0 0 (pstrQ v - pstrTmpPosSc v) (pstrTmpQ v + rND) 0 0 rCb
            (pstrFlg v) (rD - rDm1) (rDp1 - 2 * rD + rDm1) (rND - rNDm1)
            (rCbp1 - 2 * rCb + rCbm1) (rCb - rCbm1) 0)
      map_add' := fun x y ↦ by
        simp only [pstrPos_add, pstrHt_add, pstrScAt_add, packPstrVec_add, pstrSc_add, add_zero]
        congr 1; ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun a x ↦ by
        simp only [pstrPos_smul, pstrHt_smul, pstrScAt_smul, packPstrVec_smul, pstrSc_smul,
          smul_zero, mul_zero, RingHom.id_apply]
        congr 1; ext i; fin_cases i <;> simp <;> ring }

/-- Layer 3 of `pstrDecoder`: trivial attention + `(pstrW1_3, pstrW2_3)`. -/
def pstrLayer3 (n : ℕ) : DecoderLayer (pstrDim n) 1 :=
  DecoderLayer.trivialAttn (pstrDim n) 1 (pstrDim n) (pstrW1_3 n) (pstrW2_3 n)

/-- Upper bound `λ_M = n + 4` for the `lem:mMc` gating inside Layer 4 (`main.tex:1211, 1220`). -/
def pstrGateLam (n : ℕ) : ℝ := (n + 4 : ℝ)

/-- Layer 4 FFN first projection `W₁^{(4)}` (`main.tex:1220`): shifts `pos ↦ S_R pos`, increments
`pos_sc`, computes candidate `(M_cand, c_cand)` bilinearly, and prepares the two `lem:mMc` gating
branches `x` and `x + (λ_M / 2) * tmp_q - λ_M / 2` for both `M_cand` and `c_cand`. -/
noncomputable def pstrW1_4 (n : ℕ) : BilinProj (pstrDim n) (pstrDim n) where
  bilin := LinearMap.mk₂ ℝ
    (fun x y ↦
      let bM := pstrTmp1 x * pstrTmp4 y
      let bC := pstrTmp1 x * pstrTmp3 y + pstrTmp2 x * pstrCbuf y
      packPstrVec 0 0 0 (pstrSc 0 0 0 0 bM bM bC bC 0 0 0 0 0 0 0))
    (fun x₁ x₂ y ↦ by
      simp only [pstrScAt_add, packPstrVec_add, pstrSc_add, add_zero]
      congr 1; ext i; fin_cases i <;> simp <;> ring)
    (fun a x y ↦ by
      simp only [pstrScAt_smul, packPstrVec_smul, pstrSc_smul, smul_zero, mul_zero]
      congr 1; ext i; fin_cases i <;> simp <;> ring)
    (fun x y₁ y₂ ↦ by
      simp only [pstrScAt_add, packPstrVec_add, pstrSc_add, add_zero]
      congr 1; ext i; fin_cases i <;> simp <;> ring)
    (fun a x y ↦ by
      simp only [pstrScAt_smul, packPstrVec_smul, pstrSc_smul, smul_zero, mul_zero]
      congr 1; ext i; fin_cases i <;> simp <;> ring)
  linear :=
    { toFun := fun v ↦
        let hlam := pstrGateLam n / 2
        packPstrVec (shiftVec (pstrPos v)) (pstrHt v) 0
          (pstrSc (pstrPosSc v) (-pstrTmpQ v) (pstrTmpQ v) 0
            (pstrM v) (pstrM v + hlam * pstrTmpQ v)
            (pstrTmp0 v) (pstrTmp0 v + hlam * pstrTmpQ v)
            (pstrFlg v) 0 0 0 0 0 0)
      map_add' := fun x y ↦ by
        simp only [pstrPos_add, pstrHt_add, pstrScAt_add, shiftVec_add,
          packPstrVec_add, pstrSc_add, add_zero, neg_add]
        congr 1; ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun a x ↦ by
        simp only [pstrPos_smul, pstrHt_smul, pstrScAt_smul, shiftVec_smul,
          packPstrVec_smul, pstrSc_smul, smul_zero, mul_zero, RingHom.id_apply, mul_neg]
        congr 1; ext i; fin_cases i <;> simp <;> ring }
  bias :=
    let hlam := pstrGateLam n / 2
    packPstrVec 0 0 0 (pstrSc 1 0 0 0 0 (-hlam) 0 (-hlam) 0 0 0 0 0 0 0)

/-- Layer 4 FFN second projection `W₂^{(4)}` (`main.tex:1220`): finishes `lem:mMc` gating
`M ← relu(M_cand) - relu(M_cand + (λ_M/2)*q - λ_M/2)` and
`c ← relu(c_cand) - relu(c_cand + (λ_M/2)*q - λ_M/2)`, commits `q`, and zeroes all scratch
slots and buffers. -/
def pstrW2_4 (n : ℕ) : BilinProj (pstrDim n) (pstrDim n) :=
  BilinProj.ofLinear
    { toFun := fun v ↦
        packPstrVec (pstrPos v) (pstrHt v) 0
          (pstrSc (pstrPosSc v) 0 (pstrQ v - pstrTmpPosSc v) 0
            (pstrM v - pstrC v) (pstrMbuf v - pstrCbuf v)
            0 0 (pstrFlg v) 0 0 0 0 0 0)
      map_add' := fun x y ↦ by
        simp only [pstrPos_add, pstrHt_add, pstrScAt_add, packPstrVec_add, pstrSc_add, add_zero]
        congr 1; ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun a x ↦ by
        simp only [pstrPos_smul, pstrHt_smul, pstrScAt_smul, packPstrVec_smul, pstrSc_smul,
          smul_zero, mul_zero, RingHom.id_apply]
        congr 1; ext i; fin_cases i <;> simp <;> ring }

/-- Layer 4 of `pstrDecoder`: trivial attention + `(pstrW1_4, pstrW2_4)`. -/
noncomputable def pstrLayer4 (n : ℕ) : DecoderLayer (pstrDim n) 1 :=
  DecoderLayer.trivialAttn (pstrDim n) 1 (pstrDim n) (pstrW1_4 n) (pstrW2_4 n)

/-- Uniform four-layer, single-head Transformer decoder for `thm:cotpathstrahler`
(`main.tex:1177-1221`). -/
noncomputable def pstrDecoder (k : ℕ) : TransformerDecoder (pstrDim (2 * k)) 4 1 where
  layers := ![pstrLayer1 (2 * k), pstrLayer2 (2 * k), pstrLayer3 (2 * k), pstrLayer4 (2 * k)]

/-! ### Section 4: Layer Evaluation Lemmas -/

private theorem pstrLayer1_attnOut_eq {n m : ℕ} (hm : 0 < m)
    (seq : Fin m → Fin (pstrDim n) → ℝ) :
    (pstrLayer1 n).attnOut hm seq = (pstrHead1 n).eval hm seq := by
  rw [DecoderLayer.attnOut_oneHead]
  ext i
  change (∑ x : Fin (pstrDim n), (if x = i then (1 : ℝ) else 0) * (pstrHead1 n).eval hm seq x) =
    (pstrHead1 n).eval hm seq i
  simp

private theorem pstrLayer2_attnOut_eq {n m : ℕ} (hm : 0 < m)
    (seq : Fin m → Fin (pstrDim n) → ℝ) :
    (pstrLayer2 n).attnOut hm seq = (pstrHead2 n).eval hm seq := by
  rw [DecoderLayer.attnOut_oneHead]
  ext i
  change (∑ x : Fin (pstrDim n), (if x = i then (1 : ℝ) else 0) * (pstrHead2 n).eval hm seq x) =
    (pstrHead2 n).eval hm seq i
  simp

private theorem pstrLayer_evalSeq_last {n m : ℕ} (layer : DecoderLayer (pstrDim n) 1)
    (hm : 0 < m) (seq : Fin m → Fin (pstrDim n) → ℝ) :
    layer.evalSeq seq ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ = layer.eval hm seq := by
  rw [DecoderLayer.evalSeq_eq]
  have hcast : ∀ (m₁ m₂ : ℕ) (hEq : m₁ = m₂) (h1 : 0 < m₁) (h2 : 0 < m₂)
      (s₁ : Fin m₁ → Fin (pstrDim n) → ℝ) (s₂ : Fin m₂ → Fin (pstrDim n) → ℝ),
      (∀ i : Fin m₁, s₁ i = s₂ ⟨i.val, by omega⟩) →
      layer.eval h1 s₁ = layer.eval h2 s₂ := by
    rintro m₁ _ rfl h1 h2 s₁ s₂ hs
    have hfun : s₁ = s₂ := funext hs; rw [hfun]
  exact hcast _ _ (by dsimp only; omega) _ _ _ _ fun _ ↦ rfl

private theorem pstrSc_congr_MC {a0 a1 a2 a3 m1 c1 m2 c2 a6 a7 a8 a9 a10 a11 a12 a13 a14 : ℝ}
    (hM : m1 = m2) (hC : c1 = c2) :
    pstrSc a0 a1 a2 a3 m1 c1 a6 a7 a8 a9 a10 a11 a12 a13 a14 =
    pstrSc a0 a1 a2 a3 m2 c2 a6 a7 a8 a9 a10 a11 a12 a13 a14 := by
  rw [hM, hC]

private theorem pstrHead1_score {n : ℕ} (u v : Fin (pstrDim n) → ℝ) :
    dotProduct ((pstrHead1 n).K.mulVec u) ((pstrHead1 n).Q.eval v) =
      ∑ i : Fin n, pstrPos u i * pstrPos v i := by
  simp [pstrHead1, linToMatrix_mulVec, dotProduct]

private theorem pstrHead2_score {n : ℕ} (u v : Fin (pstrDim n) → ℝ) :
    dotProduct ((pstrHead2 n).K.mulVec u) ((pstrHead2 n).Q.eval v) =
      pstrLam n * (∑ i : Fin n, pstrHt u i * pstrTmpHt v i) +
        pstrPosSc u * pstrFlg v + 2 * pstrLam n * pstrFlg u * pstrFlg v := by
  simp only [pstrHead2, BilinProj.eval_ofLinear, linToMatrix_mulVec, LinearMap.coe_mk,
    AddHom.coe_mk, dotProduct]
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  have h0 : (∑ i : Fin n,
      (if h : (Fin.castSucc (Fin.castSucc i)).val < n then
        pstrLam n * pstrHt u ⟨(Fin.castSucc (Fin.castSucc i)).val, h⟩
       else if (Fin.castSucc (Fin.castSucc i)).val = n then pstrPosSc u
       else 2 * pstrLam n * pstrFlg u) *
      (if h : (Fin.castSucc (Fin.castSucc i)).val < n then
        pstrTmpHt v ⟨(Fin.castSucc (Fin.castSucc i)).val, h⟩
       else pstrFlg v)) =
      pstrLam n * (∑ i : Fin n, pstrHt u i * pstrTmpHt v i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _
    simp only [Fin.val_castSucc, i.isLt, ↓reduceDIte, Fin.eta]
    ring
  have h1eq : (Fin.castSucc (Fin.last n)).val = n := by simp
  have h2 : ¬ ((Fin.last (n + 1)).val < n) := by simp
  have h2ne : (Fin.last (n + 1)).val ≠ n := by simp
  rw [h0]
  simp only [h1eq, h2, h2ne, lt_self_iff_false, ↓reduceDIte, ↓reduceIte]

private theorem pstrLayer1_ffn_pack {n : ℕ} (pos ht tmpHt : Fin n → ℝ)
    (ps tps q tq M c Mb cb flg t0 t1 t2 t3 t4 t5 : ℝ) :
    (pstrW2_1 n).eval (reluVec ((pstrW1_1 n).eval
      (packPstrVec pos ht tmpHt (pstrSc ps tps q tq M c Mb cb flg t0 t1 t2 t3 t4 t5)))) =
      packPstrVec (reluVec pos) (reluVec ht)
        (reluVec (fun i ↦ (1 / 2 : ℝ) * tq + shiftVec ht i - 1 / 2) +
          reluVec (fun i ↦ -(1 / 2 : ℝ) * tq + shiftLeftVec ht i - 1 / 2))
        (pstrSc (relu ps) 0 0 (relu tq - relu (-tq)) (relu M) (relu c)
          0 0 (relu flg) 0 0 0 0 0 0) := by
  have hw1 : (pstrW1_1 n).eval
      (packPstrVec pos ht tmpHt (pstrSc ps tps q tq M c Mb cb flg t0 t1 t2 t3 t4 t5)) =
      packPstrFF1 pos ht
        (fun i ↦ (1 / 2 : ℝ) * tq + shiftVec ht i - 1 / 2)
        (fun i ↦ -(1 / 2 : ℝ) * tq + shiftLeftVec ht i - 1 / 2)
        (pstrSc ps (-tq) 0 tq M c 0 0 flg 0 0 0 0 0 0) := by
    rw [BilinProj.eval_eq]
    simp only [pstrW1_1, LinearMap.zero_apply, LinearMap.coe_mk, AddHom.coe_mk,
      pstrPos_pack, pstrHt_pack, pstrScAt_pack, Matrix.cons_val_zero, Matrix.cons_val,
      packPstrFF1_add, zero_add, add_zero]
    congr 1
  rw [hw1, reluVec_packPstrFF1, reluVec_pstrSc]
  simp only [pstrW2_1, BilinProj.eval_ofLinear, LinearMap.coe_mk, AddHom.coe_mk,
    ff1Pos_pack, ff1Ht_pack, ff1ShR_pack, ff1ShL_pack, ff1ScAt_pack,
    Matrix.cons_val_zero, Matrix.cons_val]

/-- Layer 1 preserves `(ht, pos_sc, M, c, flg)` on every token in `seq0` whose coordinates are
non-negative (`main.tex:1209`). -/
private theorem pstrLayer1_preserves {n : ℕ} {m : ℕ} (seq0 : Fin m → Fin (pstrDim n) → ℝ)
    (i : Fin m)
    (hht : ∀ j, 0 ≤ pstrHt (seq0 i) j) (hps : 0 ≤ pstrPosSc (seq0 i))
    (hM : 0 ≤ pstrM (seq0 i)) (hc : 0 ≤ pstrC (seq0 i)) (hflg : 0 ≤ pstrFlg (seq0 i)) :
    let out := (pstrLayer1 n).evalSeq seq0 i
    pstrHt out = pstrHt (seq0 i) ∧
    pstrPosSc out = pstrPosSc (seq0 i) ∧
    pstrM out = pstrM (seq0 i) ∧
    pstrC out = pstrC (seq0 i) ∧
    pstrFlg out = pstrFlg (seq0 i) := by
  have h1 : (pstrLayer1 n).evalSeq seq0 i =
      (pstrW2_1 n).eval (reluVec ((pstrW1_1 n).eval
        ((pstrHead1 n).eval (Nat.succ_pos i.val)
            (fun j : Fin (i.val + 1) ↦ seq0 ⟨j.val, Nat.lt_of_lt_of_le j.isLt i.isLt⟩) +
          seq0 i))) := by
    rw [DecoderLayer.evalSeq_eq, DecoderLayer.eval_eq, pstrLayer1_attnOut_eq]
    rfl
  dsimp only
  rw [h1, AttentionHead.eval_eq]
  set idx := uhaArgmax (Nat.succ_pos i.val) _
  set qAtt := pstrQ (seq0 ⟨idx.val, by omega⟩)
  set v := seq0 i
  have hsc_sel : pstrSc (pstrPosSc v) (pstrTmpPosSc v) (pstrQ v) (pstrTmpQ v) (pstrM v) (pstrC v)
      (pstrMbuf v) (pstrCbuf v) (pstrFlg v) (pstrTmp0 v) (pstrTmp1 v) (pstrTmp2 v)
      (pstrTmp3 v) (pstrTmp4 v) (pstrTmp5 v) = fun j ↦ pstrScAt j v := by
    ext j; fin_cases j <;> rfl
  have hv_pack : v = packPstrVec (pstrPos v) (pstrHt v) (pstrTmpHt v)
      (pstrSc (pstrPosSc v) (pstrTmpPosSc v) (pstrQ v) (pstrTmpQ v) (pstrM v) (pstrC v)
        (pstrMbuf v) (pstrCbuf v) (pstrFlg v) (pstrTmp0 v) (pstrTmp1 v) (pstrTmp2 v)
        (pstrTmp3 v) (pstrTmp4 v) (pstrTmp5 v)) := by
    rw [hsc_sel]
    ext k; unfold packPstrVec pstrPos pstrHt pstrTmpHt pstrScAt
    split_ifs
    · rfl
    · congr 1; exact Fin.ext (by dsimp only; omega)
    · congr 1; exact Fin.ext (by dsimp only; omega)
    · congr 1; exact Fin.ext (by dsimp only; omega)
  have hV : (pstrHead1 n).V.mulVec (seq0 ⟨idx.val, by omega⟩) =
      packPstrVec 0 0 0 (pstrSc 0 0 0 qAtt 0 0 0 0 0 0 0 0 0 0 0) := by
    simp [pstrHead1, linToMatrix_mulVec, qAtt]
  have hv_add : (pstrHead1 n).V.mulVec (seq0 ⟨idx.val, by omega⟩) + v =
      packPstrVec (pstrPos v) (pstrHt v) (pstrTmpHt v)
        (pstrSc (pstrPosSc v) (pstrTmpPosSc v) (pstrQ v) (qAtt + pstrTmpQ v) (pstrM v) (pstrC v)
          (pstrMbuf v) (pstrCbuf v) (pstrFlg v) (pstrTmp0 v) (pstrTmp1 v) (pstrTmp2 v)
          (pstrTmp3 v) (pstrTmp4 v) (pstrTmp5 v)) := by
    rw [hV]; conv_lhs => rw [hv_pack]
    rw [packPstrVec_add, pstrSc_add]; simp only [zero_add]
  rw [hv_add, pstrLayer1_ffn_pack]
  simp only [pstrHt_pack, pstrScAt_pack, Matrix.cons_val_zero, Matrix.cons_val]
  exact ⟨reluVec_of_nonneg hht, relu_of_nonneg hps, relu_of_nonneg hM, relu_of_nonneg hc,
    relu_of_nonneg hflg⟩

private theorem pstrLayer2_ffn_pack {n : ℕ} (pos ht tmpHt : Fin n → ℝ)
    (ps tps q tq M c Mb cb flg t0 t1 t2 t3 t4 t5 : ℝ) :
    (pstrW2_2 n).eval (reluVec ((pstrW1_2 n).eval
      (packPstrVec pos ht tmpHt (pstrSc ps tps q tq M c Mb cb flg t0 t1 t2 t3 t4 t5)))) =
      packPstrVec (reluVec pos) (reluVec ht) (reluVec tmpHt)
        (pstrSc (relu ps) 0 0 (relu tq - relu (-tq)) (relu M + relu (c - 1)) 0 (relu Mb) (relu cb)
          (relu flg) (relu M + relu (c - 1) - relu Mb - 1) (relu M + relu (c - 1) - relu Mb)
          (relu M + relu (c - 1) - relu Mb + 1) 0 0 0) := by
  have hw1 : (pstrW1_2 n).eval
      (packPstrVec pos ht tmpHt (pstrSc ps tps q tq M c Mb cb flg t0 t1 t2 t3 t4 t5)) =
      packPstrVec pos ht tmpHt
        (pstrSc ps (-tq) 0 tq M (c - 1) Mb cb flg 0 0 0 0 0 0) := by
    rw [BilinProj.eval_eq]
    simp only [pstrW1_2, LinearMap.zero_apply, LinearMap.coe_mk, AddHom.coe_mk,
      pstrPos_pack, pstrHt_pack, pstrTmpHt_pack, pstrScAt_pack,
      Matrix.cons_val_zero, Matrix.cons_val, packPstrVec_add, pstrSc_add, zero_add, add_zero,
      sub_eq_add_neg]
  rw [hw1, reluVec_packPstrVec, reluVec_pstrSc, BilinProj.eval_eq]
  simp only [pstrW2_2, LinearMap.zero_apply, LinearMap.coe_mk, AddHom.coe_mk,
    pstrPos_pack, pstrHt_pack, pstrTmpHt_pack, pstrScAt_pack,
    Matrix.cons_val_zero, Matrix.cons_val, packPstrVec_add, pstrSc_add, zero_add, add_zero,
    sub_eq_add_neg]

/-- Combined Layer 3 + Layer 4 action on an **upward** (`q_t = +1`) step: `pos` shifts by `S_R`,
`ht` becomes `tmp_ht`, `pos_sc` increments by `1`, `q ← 1`, and `lem:mMc` gates `(M, c)` to
`(0, 0)` identically for arbitrary `M, Mb, cb : ℝ`. -/
private theorem pstrLayers34_U {n : ℕ} (pos ht tmpHt : Fin n → ℝ)
    (hpos : ∀ i, 0 ≤ pos i) (hshift : ∀ i, 0 ≤ shiftVec pos i) (htmpHt : ∀ i, 0 ≤ tmpHt i)
    (ps M Mb cb d : ℝ) (hps : 0 ≤ ps) :
    (pstrW2_4 n).eval (reluVec ((pstrW1_4 n).eval ((pstrW2_3 n).eval (reluVec ((pstrW1_3 n).eval
      (packPstrVec pos ht tmpHt
        (pstrSc ps 0 0 1 M 0 Mb cb 1 (d - 1) d (d + 1) 0 0 0))))))) =
      packPstrVec (shiftVec pos) tmpHt 0
        (pstrSc (ps + 1) 0 1 0 0 0 0 0 1 0 0 0 0 0 0) := by
  have h1nn : (0 : ℝ) ≤ 1 := by norm_num
  have hm1np : (-1 : ℝ) ≤ 0 := by norm_num
  have hps1 : 0 ≤ ps + 1 := by linarith
  have h3a : (pstrW1_3 n).eval (packPstrVec pos ht tmpHt
      (pstrSc ps 0 0 1 M 0 Mb cb 1 (d - 1) d (d + 1) 0 0 0)) =
      packPstrVec pos tmpHt 0
        (pstrSc ps (-1) 1 M (d + 1) d (d - 1) (-d) 1 (-(d + 1)) (cb + 1) cb (cb - 1) 0 0) := by
    rw [BilinProj.eval_eq]
    simp only [pstrW1_3, LinearMap.zero_apply, LinearMap.coe_mk, AddHom.coe_mk,
      pstrPos_pack, pstrTmpHt_pack, pstrScAt_pack, Matrix.cons_val_zero, Matrix.cons_val,
      packPstrVec_add, pstrSc_add, zero_add, add_zero, sub_eq_add_neg]
  rw [h3a, reluVec_packPstrVec, reluVec_pstrSc, reluVec_of_nonneg hpos, reluVec_of_nonneg htmpHt,
    reluVec_zero_eq', relu_of_nonneg hps, relu_of_nonpos hm1np, relu_of_nonneg h1nn,
    relu_of_nonneg le_rfl]
  simp only [pstrW2_3, BilinProj.eval_ofLinear, LinearMap.coe_mk, AddHom.coe_mk,
    pstrPos_pack, pstrHt_pack, pstrScAt_pack, Matrix.cons_val_zero, Matrix.cons_val, sub_zero]
  rw [BilinProj.eval_eq (f := pstrW1_4 n)]
  simp only [pstrW1_4, LinearMap.mk₂_apply, LinearMap.coe_mk, AddHom.coe_mk,
    pstrPos_pack, pstrHt_pack, pstrScAt_pack, Matrix.cons_val_zero, Matrix.cons_val,
    packPstrVec_add, pstrSc_add, zero_add, add_zero, mul_one]
  rw [reluVec_packPstrVec, reluVec_pstrSc, reluVec_of_nonneg hshift,
    reluVec_of_nonneg htmpHt, reluVec_zero_eq', relu_of_nonneg hps1, relu_of_nonpos hm1np,
    relu_of_nonneg h1nn, relu_of_nonneg le_rfl]
  simp only [pstrW2_4, BilinProj.eval_ofLinear, LinearMap.coe_mk, AddHom.coe_mk,
    pstrPos_pack, pstrHt_pack, pstrScAt_pack, Matrix.cons_val_zero, Matrix.cons_val, sub_zero]
  refine congrArg (packPstrVec (shiftVec pos) tmpHt 0) (pstrSc_congr_MC ?_ ?_)
  · simp only [add_assoc, add_neg_cancel, add_zero, sub_self]
  · simp only [add_assoc, add_neg_cancel, add_zero, sub_self]

/-- Combined Layer 3 + Layer 4 action on a **downward** (`q_t = -1`) step: for integer Strahler
inputs `s, Mu, cu : ℕ` with `s ≤ n`, `Mu ≤ n`, `cu ≤ 1`, computes `strahlerStep (Mu, cu) s` in
`(M, c)` via `lem:mMc` with `λ_M = n + 4`. -/
private theorem pstrLayers34_D {n : ℕ} (pos ht tmpHt : Fin n → ℝ)
    (hpos : ∀ i, 0 ≤ pos i) (hshift : ∀ i, 0 ≤ shiftVec pos i) (htmpHt : ∀ i, 0 ≤ tmpHt i)
    (ps : ℝ) (hps : 0 ≤ ps) (s Mu cu : ℕ) (hs : s ≤ n) (hMu : Mu ≤ n) (hcu : cu ≤ 1) :
    let d : ℝ := (s : ℝ) - (Mu : ℝ)
    (pstrW2_4 n).eval (reluVec ((pstrW1_4 n).eval ((pstrW2_3 n).eval (reluVec ((pstrW1_3 n).eval
      (packPstrVec pos ht tmpHt
        (pstrSc ps 0 0 (-1) (s : ℝ) 0 (Mu : ℝ) (cu : ℝ) 1 (d - 1) d (d + 1) 0 0 0))))))) =
      packPstrVec (shiftVec pos) tmpHt 0
        (pstrSc (ps + 1) 0 (-1) 0
          ((strahlerStep (Mu, cu) s).1 : ℝ) ((strahlerStep (Mu, cu) s).2 : ℝ)
          0 0 1 0 0 0 0 0 0) := by
  dsimp only
  set z : ℤ := (s : ℤ) - (Mu : ℤ)
  have hz_cast : (z : ℝ) = (s : ℝ) - (Mu : ℝ) := by simp [z]
  have h1nn : (0 : ℝ) ≤ 1 := by norm_num
  have hm1np : (-1 : ℝ) ≤ 0 := by norm_num
  have hps1 : 0 ≤ ps + 1 := by linarith
  have h3a : (pstrW1_3 n).eval (packPstrVec pos ht tmpHt
      (pstrSc ps 0 0 (-1) (s : ℝ) 0 (Mu : ℝ) (cu : ℝ) 1
        ((s : ℝ) - (Mu : ℝ) - 1) ((s : ℝ) - (Mu : ℝ)) ((s : ℝ) - (Mu : ℝ) + 1) 0 0 0)) =
      packPstrVec pos tmpHt 0
        (pstrSc ps 1 (-1) (s : ℝ) ((z : ℝ) + 1) (z : ℝ) ((z : ℝ) - 1) (-(z : ℝ)) 1
          (-(z : ℝ) - 1) ((cu : ℝ) + 1) (cu : ℝ) ((cu : ℝ) - 1) 0 0) := by
    rw [BilinProj.eval_eq]
    simp only [pstrW1_3, LinearMap.zero_apply, LinearMap.coe_mk, AddHom.coe_mk,
      pstrPos_pack, pstrTmpHt_pack, pstrScAt_pack, Matrix.cons_val_zero, Matrix.cons_val,
      packPstrVec_add, pstrSc_add, zero_add, add_zero]
    congr 1; ext i; fin_cases i <;> simp [hz_cast] <;> ring
  rw [h3a, reluVec_packPstrVec, reluVec_pstrSc, reluVec_of_nonneg hpos, reluVec_of_nonneg htmpHt,
    reluVec_zero_eq', relu_of_nonneg hps, relu_of_nonneg h1nn, relu_of_nonpos hm1np,
    relu_of_nonneg le_rfl, relu_of_nonneg (Nat.cast_nonneg s), relu_of_nonneg (Nat.cast_nonneg cu)]
  simp only [pstrW2_3, BilinProj.eval_ofLinear, LinearMap.coe_mk, AddHom.coe_mk,
    pstrPos_pack, pstrHt_pack, pstrScAt_pack, Matrix.cons_val_zero, Matrix.cons_val, zero_sub]
  have hgt_z := relu_int_gt_zero z
  have heq_z := relu_int_eq_zero z
  have hlt_z := relu_int_lt_zero z
  have hgt_c : (cu : ℝ) - relu ((cu : ℝ) - 1) = if 0 < (cu : ℤ) then 1 else 0 := by
    simpa [relu_of_nonneg (Nat.cast_nonneg cu)] using relu_int_gt_zero (cu : ℤ)
  have heq_c : relu ((cu : ℝ) + 1) - 2 * (cu : ℝ) + relu ((cu : ℝ) - 1) =
      if (cu : ℤ) = 0 then 1 else 0 := by
    simpa [relu_of_nonneg (Nat.cast_nonneg cu)] using relu_int_eq_zero (cu : ℤ)
  rw [hgt_z, heq_z, hlt_z, hgt_c, heq_c, BilinProj.eval_eq (f := pstrW1_4 n)]
  simp only [pstrW1_4, LinearMap.mk₂_apply, LinearMap.coe_mk, AddHom.coe_mk,
    pstrPos_pack, pstrHt_pack, pstrScAt_pack, Matrix.cons_val_zero, Matrix.cons_val,
    packPstrVec_add, pstrSc_add, zero_add, add_zero, neg_neg]
  rw [reluVec_packPstrVec, reluVec_pstrSc, reluVec_of_nonneg hshift,
    reluVec_of_nonneg htmpHt, reluVec_zero_eq', relu_of_nonneg hps1, relu_of_nonneg h1nn,
    relu_of_nonpos hm1np, relu_of_nonneg le_rfl]
  simp only [pstrW2_4, BilinProj.eval_ofLinear, LinearMap.coe_mk, AddHom.coe_mk,
    pstrPos_pack, pstrHt_pack, pstrScAt_pack, Matrix.cons_val_zero, Matrix.cons_val, zero_sub]
  have hlam : pstrGateLam n = (n : ℝ) + 4 := by unfold pstrGateLam; ring
  have hsR : (s : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hs
  have hMuR : (Mu : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hMu
  have hcuR : (cu : ℝ) ≤ 1 := by exact_mod_cast hcu
  refine congrArg (packPstrVec (shiftVec pos) tmpHt 0) (pstrSc_congr_MC ?_ ?_)
  · -- M coordinate
    rw [strahlerStep_eq]
    rcases lt_trichotomy s Mu with hlt | rfl | hgt
    · have hnot_eq : z ≠ 0 := by omega
      have hneg_nn : 0 ≤ -(z : ℝ) := by rw [hz_cast]; linarith [Nat.cast_lt (α := ℝ).mpr hlt]
      simp only [hlt, ↓reduceIte, hnot_eq, zero_mul, zero_add]
      rw [relu_of_nonneg hneg_nn, hz_cast]
      have hval : (s : ℝ) + -((s : ℝ) - (Mu : ℝ)) = (Mu : ℝ) := by ring
      rw [hval, relu_of_nonneg (Nat.cast_nonneg Mu), relu_of_nonpos (by linarith), sub_zero]
    · have hz0 : z = 0 := by simp [z]
      have hnot_lt : ¬ (s < s) := lt_irrefl _
      simp only [hnot_lt, ↓reduceIte, hz0, Int.cast_zero, neg_zero, relu_of_nonneg le_rfl,
        add_zero, one_mul]
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcu with rfl | rfl
      · simp only [Nat.cast_zero, lt_self_iff_false, ↓reduceIte, zero_add,
          show ¬ (1 ≤ (0 : ℕ)) by omega, add_zero]
        rw [relu_of_nonneg (Nat.cast_nonneg s), relu_of_nonpos (by linarith), sub_zero]
      · simp only [Nat.cast_one, Int.zero_lt_one, ↓reduceIte, le_rfl]
        have hsum : (1 : ℝ) + (s : ℝ) = (s : ℝ) + 1 := by ring
        rw [hsum, relu_of_nonneg (by positivity), relu_of_nonpos (by linarith), sub_zero]
        push_cast; ring
    · have hnot_lt : ¬ (s < Mu) := by omega
      have hnot_eq : s ≠ Mu := by omega
      have hnot_zeq : z ≠ 0 := by omega
      have hneg_np : -(z : ℝ) ≤ 0 := by rw [hz_cast]; linarith [Nat.cast_lt (α := ℝ).mpr hgt]
      simp only [hnot_lt, hnot_eq, ↓reduceIte, hnot_zeq, zero_mul, add_zero, zero_add,
        relu_of_nonpos hneg_np]
      rw [relu_of_nonneg (Nat.cast_nonneg s), relu_of_nonpos (by linarith), sub_zero]
  · -- c coordinate
    rw [strahlerStep_eq]
    rcases lt_trichotomy s Mu with hlt | rfl | hgt
    · have hz_lt : z < 0 := by omega
      have hnot_gt : ¬ (0 < z) := by omega
      have hnot_eq : z ≠ 0 := by omega
      simp only [hlt, ↓reduceIte, hnot_gt, hnot_eq, hz_lt, zero_mul, one_mul, zero_add, add_zero]
      rw [relu_of_nonneg (Nat.cast_nonneg cu), relu_of_nonpos (by linarith), sub_zero]
    · have hz0 : z = 0 := by simp [z]
      have hnot_lt : ¬ (s < s) := lt_irrefl _
      simp only [hnot_lt, ↓reduceIte, hz0, lt_self_iff_false, zero_mul, one_mul, add_zero]
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcu with rfl | rfl
      · simp only [Nat.cast_zero, ↓reduceIte, Nat.cast_one]
        rw [relu_of_nonneg h1nn, relu_of_nonpos (by linarith), sub_zero]
      · simp only [Nat.cast_one, one_ne_zero, ↓reduceIte, Nat.cast_zero]
        rw [relu_of_nonneg le_rfl, relu_of_nonpos (by linarith), sub_zero]
    · have hz_gt : 0 < z := by omega
      have hnot_lt : ¬ (s < Mu) := by omega
      have hnot_eq : s ≠ Mu := by omega
      have hnot_zeq : z ≠ 0 := by omega
      have hnot_zlt : ¬ (z < 0) := by omega
      simp only [hnot_lt, hnot_eq, ↓reduceIte, hz_gt, hnot_zeq, hnot_zlt,
        zero_mul, add_zero, zero_add, Nat.cast_one]
      rw [relu_of_nonneg h1nn, relu_of_nonpos (by linarith), sub_zero]

/-! ### Section 5: Main Inductive Step and Theorem `thm:cotpathstrahler` -/

/-- Exact CoT invariant for `pstrDecoder k`: at every step `0 ≤ t ≤ 2k`, the decoder outputs
`pstrExpectedToken w k t`. -/
theorem pstrDecoder_cotOutput_eq {k : ℕ} (w : DyckWord) (hw : w.semilength = k) :
    ∀ t ≤ 2 * k,
      (pstrDecoder k).cotOutput (pstrPrompt w hw) (pstrInitToken k) t =
        pstrExpectedToken w k t := by
  have hlen : w.toList.length = 2 * k := by rw [← w.two_mul_semilength_eq_length, hw]
  intro t
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    intro ht_le
    cases t with
    | zero =>
      rw [TransformerDecoder.cotOutput_zero, pstrInitToken_eq_expected]
    | succ t =>
      have ht_lt : t < 2 * k := by omega
      have hk_pos : 0 < k := by omega
      have htlt_w : t < w.toList.length := by omega
      have hord_lt : ∀ j : ℕ, dyckOrdinate w j < 2 * k := fun j ↦ by
        have := dyckOrdinate_le_semilength w j; omega
      rw [TransformerDecoder.cotOutput_succ, TransformerDecoder.nextToken_eq,
        TransformerDecoder.evalSeq_four]
      change (pstrLayer4 (2 * k)).evalSeq ((pstrLayer3 (2 * k)).evalSeq
        ((pstrLayer2 (2 * k)).evalSeq ((pstrLayer1 (2 * k)).evalSeq _))) _ =
          pstrExpectedToken w k (t + 1)
      set ctx := (pstrDecoder k).cotTokens (pstrPrompt w hw) (pstrInitToken k) t
      have hctx_len : ctx.length = 2 * k + t + 1 := by
        simp [ctx, TransformerDecoder.cotTokens_length, pstrPrompt_length]
      have hpos : 0 < ctx.length := by omega
      set seq0 : Fin ctx.length → Fin (pstrDim (2 * k)) → ℝ := fun i ↦ ctx[i.val]
      have hseq0_in : ∀ τ : Fin (2 * k),
          seq0 ⟨τ.val, by omega⟩ = pstrInputToken w hw τ := fun τ ↦ by
        simp only [seq0, ctx]
        rw [TransformerDecoder.cotTokens_getElem_prompt _ _ _ _ _
          (by rw [pstrPrompt_length]; exact τ.isLt)]
        exact pstrPrompt_getElem w hw τ
      have hseq0_cot : ∀ s (hs : s ≤ t),
          seq0 ⟨2 * k + s, by omega⟩ = pstrExpectedToken w k s := fun s hs ↦ by
        simp only [seq0, ctx]
        have hidx : (pstrPrompt w hw).length + s = 2 * k + s := by rw [pstrPrompt_length]
        have hget := TransformerDecoder.cotTokens_getElem_cot
          (pstrDecoder k) (pstrPrompt w hw) (pstrInitToken k) t s hs
        rw [← ih s (Nat.lt_succ_of_le hs) (by omega)]
        simpa [hidx] using hget
      set seq1 := (pstrLayer1 (2 * k)).evalSeq seq0
      have hseq1_pres : ∀ i : Fin ctx.length,
          pstrHt (seq1 i) = pstrHt (seq0 i) ∧
          pstrPosSc (seq1 i) = pstrPosSc (seq0 i) ∧
          pstrM (seq1 i) = pstrM (seq0 i) ∧
          pstrC (seq1 i) = pstrC (seq0 i) ∧
          pstrFlg (seq1 i) = pstrFlg (seq0 i) := by
        intro i
        apply pstrLayer1_preserves seq0 i
        all_goals
          by_cases hin : i.val < 2 * k
          · set τ : Fin (2 * k) := ⟨i.val, hin⟩
            have hi : i = ⟨τ.val, by omega⟩ := Fin.ext rfl
            rw [hi, hseq0_in τ]
            simp only [pstrInputToken, pstrHt_pack, pstrScAt_pack, Matrix.cons_val_zero,
              Matrix.cons_val]
            first | exact optPos_nonneg _ | exact le_rfl | exact Nat.cast_nonneg _
          · set s := i.val - 2 * k
            have hs : s ≤ t := by omega
            have hi : i = ⟨2 * k + s, by omega⟩ := Fin.ext (by dsimp [s]; omega)
            rw [hi, hseq0_cot s hs]
            simp only [pstrExpectedToken, pstrHt_pack, pstrScAt_pack, Matrix.cons_val_zero,
              Matrix.cons_val]
            first | exact optPos_nonneg _ | exact Nat.cast_nonneg _ | norm_num
      -- Compute `seq1` at the last index `2k + t`
      have hlast_idx : (⟨ctx.length - 1, Nat.sub_lt hpos Nat.one_pos⟩ : Fin ctx.length) =
          ⟨2 * k + t, by omega⟩ := Fin.ext (by dsimp only; omega)
      have hseq0_last : seq0 ⟨ctx.length - 1, Nat.sub_lt hpos Nat.one_pos⟩ =
          pstrExpectedToken w k t := by
        rw [hlast_idx]; exact hseq0_cot t le_rfl
      -- Head 1 at last token selects `x_t` (index `t < 2k`)
      have h1_arg : uhaArgmax hpos (fun idx ↦
          dotProduct ((pstrHead1 (2 * k)).K.mulVec (seq0 idx))
            ((pstrHead1 (2 * k)).Q.eval
              (seq0 ⟨ctx.length - 1, Nat.sub_lt hpos Nat.one_pos⟩))) =
          ⟨t, by omega⟩ := by
        rw [uhaArgmax_eq_iff]
        have hsc : ∀ idx : Fin ctx.length,
            dotProduct ((pstrHead1 (2 * k)).K.mulVec (seq0 idx))
              ((pstrHead1 (2 * k)).Q.eval
                (seq0 ⟨ctx.length - 1, Nat.sub_lt hpos Nat.one_pos⟩)) =
            pstrPos (seq0 idx) ⟨t, ht_lt⟩ := fun idx ↦ by
          rw [pstrHead1_score, hseq0_last]
          simp only [pstrExpectedToken, pstrPos_pack, optPos_of_lt ht_lt]
          rw [Finset.sum_eq_single ⟨t, ht_lt⟩
            (fun j _ hj ↦ by rw [oneHot_apply_ne hj, mul_zero])
            (fun h ↦ (h (Finset.mem_univ _)).elim)]
          simp
        have hsc_t : pstrPos (seq0 ⟨t, by omega⟩) ⟨t, ht_lt⟩ = 1 := by
          rw [hseq0_in ⟨t, ht_lt⟩]; simp [pstrInputToken]
        refine ⟨fun idx ↦ ?_, fun idx hlt ↦ ?_⟩
        · rw [hsc idx, hsc ⟨t, by omega⟩, hsc_t]
          by_cases hin : idx.val < 2 * k
          · rw [show idx = ⟨idx.val, by omega⟩ from rfl, hseq0_in ⟨idx.val, hin⟩]
            simp only [pstrInputToken, pstrPos_pack, oneHot_apply]
            split_ifs <;> norm_num
          · set s := idx.val - 2 * k
            have hs : s ≤ t := by omega
            have heq : idx = ⟨2 * k + s, by omega⟩ := Fin.ext (by dsimp [s]; omega)
            rw [heq, hseq0_cot s hs]
            simp only [pstrExpectedToken, pstrPos_pack]
            exact optPos_le_one s _
        · rw [hsc idx, hsc ⟨t, by omega⟩, hsc_t]
          have hlt' : idx.val < t := hlt
          have hin : idx.val < 2 * k := by omega
          rw [show idx = ⟨idx.val, by omega⟩ from rfl, hseq0_in ⟨idx.val, hin⟩]
          simp only [pstrInputToken, pstrPos_pack]
          have hne : (⟨t, ht_lt⟩ : Fin (2 * k)) ≠ ⟨idx.val, hin⟩ := fun h ↦ by
            have := congrArg Fin.val h; dsimp only at this; omega
          rw [oneHot_apply_ne hne]; norm_num
      set qStep : ℝ := dyckStepSign (w.toList[t]'htlt_w)
      set acc := pathStrahlerAt w t
      have hseq1_last : seq1 ⟨ctx.length - 1, Nat.sub_lt hpos Nat.one_pos⟩ =
          packPstrVec (optPos t) (optPos (dyckOrdinate w t)) (optPos (dyckOrdinate w (t + 1)))
            (pstrSc ((t + 1 : ℕ) : ℝ) 0 0 qStep (acc.1 : ℝ) (acc.2 : ℝ) 0 0 1 0 0 0 0 0 0) := by
        have hl1_eq : seq1 ⟨ctx.length - 1, Nat.sub_lt hpos Nat.one_pos⟩ =
            (pstrW2_1 (2 * k)).eval (reluVec ((pstrW1_1 (2 * k)).eval
              ((pstrHead1 (2 * k)).eval hpos seq0 +
                seq0 ⟨ctx.length - 1, Nat.sub_lt hpos Nat.one_pos⟩))) := by
          dsimp only [seq1]
          rw [pstrLayer_evalSeq_last, DecoderLayer.eval_eq, pstrLayer1_attnOut_eq]
          rfl
        rw [hl1_eq, AttentionHead.eval_eq, h1_arg]
        have hV : (pstrHead1 (2 * k)).V.mulVec (seq0 ⟨t, by omega⟩) =
            packPstrVec 0 0 0 (pstrSc 0 0 0 qStep 0 0 0 0 0 0 0 0 0 0 0) := by
          rw [hseq0_in ⟨t, ht_lt⟩]
          simp [pstrHead1, linToMatrix_mulVec, pstrInputToken, qStep]
        rw [hV, hseq0_last]
        simp only [pstrExpectedToken, packPstrVec_add, pstrSc_add, zero_add, add_zero]
        rw [pstrLayer1_ffn_pack, reluVec_of_nonneg (optPos_nonneg t),
          reluVec_of_nonneg (optPos_nonneg (dyckOrdinate w t)),
          relu_of_nonneg (Nat.cast_nonneg _), relu_of_nonneg (Nat.cast_nonneg _),
          relu_of_nonneg (Nat.cast_nonneg _), relu_of_nonneg (show (0 : ℝ) ≤ 1 by norm_num),
          relu_sub_relu_neg]
        have hht_shift :
            reluVec (fun i ↦ (1 / 2 : ℝ) * qStep +
              shiftVec (optPos (n := 2 * k) (dyckOrdinate w t)) i - 1 / 2) +
            reluVec (fun i ↦ -(1 / 2 : ℝ) * qStep +
              shiftLeftVec (optPos (n := 2 * k) (dyckOrdinate w t)) i - 1 / 2) =
            optPos (n := 2 * k) (dyckOrdinate w (t + 1)) := by
          rw [shiftVec_optPos (hord_lt t)]
          cases hstep : w.toList[t]'htlt_w with
          | U =>
              have hq1 : qStep = 1 := by simp [qStep, hstep]
              have hord1 : dyckOrdinate w (t + 1) = dyckOrdinate w t + 1 :=
                dyckOrdinate_succ_U htlt_w hstep
              rw [hq1, hord1]
              ext i; simp only [Pi.add_apply, reluVec_apply]
              have hr : (1 / 2 : ℝ) * 1 + optPos (dyckOrdinate w t + 1) i - 1 / 2 =
                  optPos (dyckOrdinate w t + 1) i := by ring
              have hl : -(1 / 2 : ℝ) * 1 + shiftLeftVec (optPos (dyckOrdinate w t)) i - 1 / 2 ≤
                  0 := by
                linarith [shiftLeftVec_le_one (optPos_le_one (dyckOrdinate w t)) i]
              rw [hr, relu_of_nonneg (optPos_nonneg _ i), relu_of_nonpos hl, add_zero]
          | D =>
              have hqm1 : qStep = -1 := by simp [qStep, hstep]
              have hord1 := (dyckOrdinate_succ_D htlt_w hstep).2
              rw [hqm1, ← shiftLeftVec_optPos_succ (n := 2 * k) (j := dyckOrdinate w (t + 1))
                (by have := hord_lt t; omega), hord1]
              ext i; simp only [Pi.add_apply, reluVec_apply]
              have hr : (1 / 2 : ℝ) * (-1) + optPos (dyckOrdinate w t + 1) i - 1 / 2 ≤ 0 := by
                linarith [optPos_le_one (dyckOrdinate w t + 1) i]
              have hl : -(1 / 2 : ℝ) * (-1) + shiftLeftVec (optPos (dyckOrdinate w t)) i - 1 / 2 =
                  shiftLeftVec (optPos (dyckOrdinate w t)) i := by ring
              rw [hl, relu_of_nonpos hr, zero_add,
                relu_of_nonneg (shiftLeftVec_nonneg (optPos_nonneg _) i)]
        rw [hht_shift]
      -- Layers 3 and 4 have trivial attention
      rw [pstrLayer4, DecoderLayer.evalSeq_trivialAttn, pstrLayer3,
        DecoderLayer.evalSeq_trivialAttn]
      -- Evaluate Layer 2 at the last token
      have hL2_last : (pstrLayer2 (2 * k)).evalSeq seq1
            ⟨ctx.length - 1, Nat.sub_lt hpos Nat.one_pos⟩ =
          (pstrW2_2 (2 * k)).eval (reluVec ((pstrW1_2 (2 * k)).eval
            ((pstrHead2 (2 * k)).eval hpos seq1 +
              seq1 ⟨ctx.length - 1, Nat.sub_lt hpos Nat.one_pos⟩))) := by
        rw [pstrLayer_evalSeq_last, DecoderLayer.eval_eq, pstrLayer2_attnOut_eq]
        rfl
      rw [hL2_last]
      have hacc_bds := pathStrahlerAt_bounds w (t := t) (by omega)
      have hacc_c_relu : relu ((acc.2 : ℝ) - 1) = 0 := by
        apply relu_of_nonpos
        have : (acc.2 : ℝ) ≤ 1 := by exact_mod_cast hacc_bds.2
        linarith
      have hshift_nn : ∀ i : Fin (2 * k), 0 ≤ shiftVec (optPos t) i := by
        rw [shiftVec_optPos ht_lt]; exact optPos_nonneg _
      have hq_next : pstrQAt w (t + 1) = qStep := by
        simp [pstrQAt, List.getElem?_eq_getElem htlt_w, qStep]
      -- Split on whether `w[t]` is `U` or `D`
      cases hstep : w.toList[t]'htlt_w with
      | U =>
          have hq1 : qStep = 1 := by simp [qStep, hstep]
          rw [AttentionHead.eval_eq]
          set idx2 := uhaArgmax hpos _
          set Mb := pstrM (seq1 idx2)
          set cb := pstrC (seq1 idx2)
          have hV2 : (pstrHead2 (2 * k)).V.mulVec (seq1 idx2) =
              packPstrVec 0 0 0 (pstrSc 0 0 0 0 0 0 Mb cb 0 0 0 0 0 0 0) := by
            simp [pstrHead2, linToMatrix_mulVec, Mb, cb]
          rw [hV2, hseq1_last, packPstrVec_add, pstrSc_add]
          simp only [zero_add, add_zero]
          rw [pstrLayer2_ffn_pack, hq1,
            reluVec_of_nonneg (optPos_nonneg t),
            reluVec_of_nonneg (optPos_nonneg (dyckOrdinate w t)),
            reluVec_of_nonneg (optPos_nonneg (dyckOrdinate w (t + 1))),
            relu_of_nonneg (Nat.cast_nonneg _),
            relu_of_nonneg (show (0 : ℝ) ≤ 1 by norm_num),
            relu_of_nonpos (show (-1 : ℝ) ≤ 0 by norm_num), sub_zero,
            relu_of_nonneg (Nat.cast_nonneg acc.1), hacc_c_relu, add_zero]
          rw [pstrLayers34_U (optPos t) (optPos (dyckOrdinate w t))
            (optPos (dyckOrdinate w (t + 1))) (optPos_nonneg t) hshift_nn
            (optPos_nonneg (dyckOrdinate w (t + 1))) ((t + 1 : ℕ) : ℝ)
            (acc.1 : ℝ) (relu Mb) (relu cb) ((acc.1 : ℝ) - relu Mb) (Nat.cast_nonneg _)]
          rw [shiftVec_optPos ht_lt]
          unfold pstrExpectedToken
          rw [pathStrahlerAt_succ_U w htlt_w hstep, hq_next, hq1]
          simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero]
      | D =>
          have hqm1 : qStep = -1 := by simp [qStep, hstep]
          set t' := prevSameHeight w t (dyckOrdinate w (t + 1))
          obtain ⟨ht'_lt, ht'_ord, ht'_strict⟩ := prevSameHeight_spec w htlt_w hstep
          -- Head 2 strictly selects `y_{t'}` (index `2k + t'`)
          have h2_arg : uhaArgmax hpos (fun idx ↦
              dotProduct ((pstrHead2 (2 * k)).K.mulVec (seq1 idx))
                ((pstrHead2 (2 * k)).Q.eval
                  (seq1 ⟨ctx.length - 1, Nat.sub_lt hpos Nat.one_pos⟩))) =
              ⟨2 * k + t', by omega⟩ := by
            rw [uhaArgmax_eq_iff]
            have hsc : ∀ idx : Fin ctx.length,
                dotProduct ((pstrHead2 (2 * k)).K.mulVec (seq1 idx))
                  ((pstrHead2 (2 * k)).Q.eval
                    (seq1 ⟨ctx.length - 1, Nat.sub_lt hpos Nat.one_pos⟩)) =
                pstrLam (2 * k) * pstrHt (seq0 idx)
                    ⟨dyckOrdinate w (t + 1), hord_lt (t + 1)⟩ +
                  pstrPosSc (seq0 idx) +
                  2 * pstrLam (2 * k) * pstrFlg (seq0 idx) := fun idx ↦ by
              have hp := hseq1_pres idx
              rw [pstrHead2_score, hseq1_last, hp.1, hp.2.1, hp.2.2.2.2]
              simp only [pstrTmpHt_pack, pstrScAt_pack, Matrix.cons_val, mul_one,
                optPos_of_lt (hord_lt (t + 1))]
              rw [Finset.sum_eq_single ⟨dyckOrdinate w (t + 1), hord_lt (t + 1)⟩
                (fun j _ hj ↦ by rw [oneHot_apply_ne hj, mul_zero])
                (fun h ↦ (h (Finset.mem_univ _)).elim)]
              simp
            have hsc_t' :
                dotProduct ((pstrHead2 (2 * k)).K.mulVec (seq1 ⟨2 * k + t', by omega⟩))
                  ((pstrHead2 (2 * k)).Q.eval
                    (seq1 ⟨ctx.length - 1, Nat.sub_lt hpos Nat.one_pos⟩)) =
                3 * pstrLam (2 * k) + ((t' + 1 : ℕ) : ℝ) := by
              rw [hsc ⟨2 * k + t', by omega⟩, hseq0_cot t' (by omega)]
              simp only [pstrExpectedToken, pstrHt_pack, pstrScAt_pack, Matrix.cons_val_zero,
                Matrix.cons_val]
              have ht'_ord' : dyckOrdinate w t' = dyckOrdinate w (t + 1) := ht'_ord
              rw [ht'_ord', optPos_of_lt (hord_lt (t + 1)), oneHot_apply_self]
              ring
            have hlam_eq : pstrLam (2 * k) = (2 * k : ℝ) + 2 := by
              unfold pstrLam; push_cast; ring
            have hlam_pos : 0 ≤ pstrLam (2 * k) := by rw [hlam_eq]; positivity
            refine ⟨fun idx ↦ ?_, fun idx hlt ↦ ?_⟩
            · rw [hsc idx, hsc_t']
              by_cases hin : idx.val < 2 * k
              · rw [show idx = ⟨idx.val, by omega⟩ from rfl, hseq0_in ⟨idx.val, hin⟩]
                simp only [pstrInputToken, pstrHt_pack, pstrScAt_pack, Matrix.cons_val_zero,
                  Matrix.cons_val, mul_zero, add_zero]
                have hht1 : optPos (dyckOrdinate w idx.val)
                    ⟨dyckOrdinate w (t + 1), hord_lt (t + 1)⟩ ≤ 1 := optPos_le_one _ _
                have hidxR : ((idx.val + 1 : ℕ) : ℝ) ≤ (2 * k : ℝ) := by exact_mod_cast hin
                have ht'R : (0 : ℝ) ≤ ((t' + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
                nlinarith
              · set s := idx.val - 2 * k
                have hs : s ≤ t := by omega
                have heq : idx = ⟨2 * k + s, by omega⟩ := Fin.ext (by dsimp [s]; omega)
                rw [heq, hseq0_cot s hs]
                simp only [pstrExpectedToken, pstrHt_pack, pstrScAt_pack, Matrix.cons_val_zero,
                  Matrix.cons_val, mul_one]
                by_cases hs_le : s ≤ t'
                · have hht1 : optPos (dyckOrdinate w s)
                      ⟨dyckOrdinate w (t + 1), hord_lt (t + 1)⟩ ≤ 1 := optPos_le_one _ _
                  have hsR : ((s + 1 : ℕ) : ℝ) ≤ ((t' + 1 : ℕ) : ℝ) := by
                    exact_mod_cast Nat.succ_le_succ hs_le
                  nlinarith
                · have hgt : dyckOrdinate w (t + 1) < dyckOrdinate w s :=
                    ht'_strict s (by omega) hs
                  have hne : (⟨dyckOrdinate w (t + 1), hord_lt (t + 1)⟩ : Fin (2 * k)) ≠
                      ⟨dyckOrdinate w s, hord_lt s⟩ := fun h ↦ by
                    have := congrArg Fin.val h; dsimp only at this; omega
                  rw [optPos_of_lt (hord_lt s), oneHot_apply_ne hne, mul_zero, zero_add]
                  have hsR : ((s + 1 : ℕ) : ℝ) ≤ (2 * k : ℝ) := by
                    exact_mod_cast (show s + 1 ≤ 2 * k by omega)
                  have ht'R : (0 : ℝ) ≤ ((t' + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
                  nlinarith
            · rw [hsc idx, hsc_t']
              have hlt' : idx.val < 2 * k + t' := hlt
              by_cases hin : idx.val < 2 * k
              · rw [show idx = ⟨idx.val, by omega⟩ from rfl, hseq0_in ⟨idx.val, hin⟩]
                simp only [pstrInputToken, pstrHt_pack, pstrScAt_pack, Matrix.cons_val_zero,
                  Matrix.cons_val, mul_zero, add_zero]
                have hht1 : optPos (dyckOrdinate w idx.val)
                    ⟨dyckOrdinate w (t + 1), hord_lt (t + 1)⟩ ≤ 1 := optPos_le_one _ _
                have hidxR : ((idx.val + 1 : ℕ) : ℝ) ≤ (2 * k : ℝ) := by exact_mod_cast hin
                have ht'R : (0 : ℝ) ≤ ((t' + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
                nlinarith
              · set s := idx.val - 2 * k
                have hs_lt : s < t' := by omega
                have heq : idx = ⟨2 * k + s, by omega⟩ := Fin.ext (by dsimp [s]; omega)
                rw [heq, hseq0_cot s (by omega)]
                simp only [pstrExpectedToken, pstrHt_pack, pstrScAt_pack, Matrix.cons_val_zero,
                  Matrix.cons_val, mul_one]
                have hht1 : optPos (dyckOrdinate w s)
                    ⟨dyckOrdinate w (t + 1), hord_lt (t + 1)⟩ ≤ 1 := optPos_le_one _ _
                have hsR : ((s + 1 : ℕ) : ℝ) < ((t' + 1 : ℕ) : ℝ) := by
                  exact_mod_cast Nat.succ_lt_succ hs_lt
                nlinarith
          set acc' := pathStrahlerAt w t'
          have hacc'_bds := pathStrahlerAt_bounds w (t := t') (by omega)
          have hV2 : (pstrHead2 (2 * k)).eval hpos seq1 =
              packPstrVec 0 0 0 (pstrSc 0 0 0 0 0 0 (acc'.1 : ℝ) (acc'.2 : ℝ) 0 0 0 0 0 0 0) := by
            rw [AttentionHead.eval_eq, h2_arg]
            have hp := hseq1_pres ⟨2 * k + t', by omega⟩
            rw [hseq0_cot t' (by omega)] at hp
            simp [pstrHead2, linToMatrix_mulVec, hp.2.2.1, hp.2.2.2.1, pstrExpectedToken, acc']
          rw [hV2, hseq1_last, packPstrVec_add, pstrSc_add]
          simp only [zero_add, add_zero]
          rw [pstrLayer2_ffn_pack, hqm1,
            reluVec_of_nonneg (optPos_nonneg t),
            reluVec_of_nonneg (optPos_nonneg (dyckOrdinate w t)),
            reluVec_of_nonneg (optPos_nonneg (dyckOrdinate w (t + 1))),
            relu_of_nonneg (Nat.cast_nonneg _),
            relu_of_nonpos (show (-1 : ℝ) ≤ 0 by norm_num),
            neg_neg, relu_of_nonneg (show (0 : ℝ) ≤ 1 by norm_num), zero_sub,
            relu_of_nonneg (Nat.cast_nonneg acc.1), hacc_c_relu, add_zero,
            relu_of_nonneg (Nat.cast_nonneg acc'.1), relu_of_nonneg (Nat.cast_nonneg acc'.2)]
          rw [pstrLayers34_D (optPos t) (optPos (dyckOrdinate w t))
            (optPos (dyckOrdinate w (t + 1))) (optPos_nonneg t) hshift_nn
            (optPos_nonneg (dyckOrdinate w (t + 1))) ((t + 1 : ℕ) : ℝ) (Nat.cast_nonneg _)
            acc.1 acc'.1 acc'.2 (by have := hacc_bds.1; dsimp [acc]; omega)
            (by have := hacc'_bds.1; dsimp [acc']; omega) hacc'_bds.2]
          rw [shiftVec_optPos ht_lt]
          unfold pstrExpectedToken
          rw [pathStrahlerAt_succ_D w htlt_w hstep, hq_next, hqm1]
          simp only [Nat.cast_add, Nat.cast_one]
          rfl

/-- Linear projection extracting `(π_M, π_c)` as a 2-vector (with `π_M` in coordinate `0`). -/
def pstrMcLin (k : ℕ) : (Fin (pstrDim (2 * k)) → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) where
  toFun v i := if i.val = 0 then pstrM v else pstrC v
  map_add' _ _ := by ext i; simp only [Pi.add_apply]; split_ifs <;> rfl
  map_smul' _ _ := by
    ext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> rfl

@[simp]
theorem pstrMcLin_apply (k : ℕ) (v : Fin (pstrDim (2 * k)) → ℝ) (i : Fin 2) :
    pstrMcLin k v i = if i.val = 0 then pstrM v else pstrC v := by rfl

/-- Theorem `thm:cotpathstrahler` (`main.tex:1177-1221`): for every `k : ℕ` (Dyck words of length
`n = 2k`), a single uniform four-layer, single-head unique hard-attention Transformer decoder of
embedding dimension `3n + 15 = 3(2k) + 15` computes the Strahler number `st(ψ(w))` of the tree
`dyckToTree w` in exactly `n = 2k` chain-of-thought steps, writing `pathStrahlerAt w t` into
`(π_M(y_t), π_c(y_t))` at every step `1 ≤ t ≤ 2k` and satisfying both
`π_M(y_{2k}) = (dyckToTree w).strahler` and
`π_M(y_{2k}) + 1[π_c(y_{2k}) ≥ 2] = (dyckToTree w).strahler`. -/
theorem thm_cotpathstrahler (k : ℕ) :
    ∃ dec : TransformerDecoder (pstrDim (2 * k)) 4 1,
      RealizesViaCoT dec
        (fun _ : { w : DyckWord // w.semilength = k } ↦ True)
        (fun w ↦ pstrPrompt w.1 w.2)
        (fun _ ↦ pstrInitToken k)
        (fun _ ↦ 2 * k)
        (fun w t ↦ pathStrahlerAt w.1 t)
        (pstrMcLin k)
        (fun acc i ↦ if i.val = 0 then (acc.1 : ℝ) else (acc.2 : ℝ)) ∧
      ∀ (w : DyckWord) (hw : w.semilength = k),
        let y := dec.cotOutput (pstrPrompt w hw) (pstrInitToken k) (2 * k)
        pstrM y = ((dyckToTree w).strahler : ℝ) ∧
        pstrM y + (if 2 ≤ pstrC y then 1 else 0) = ((dyckToTree w).strahler : ℝ) := by
  refine ⟨pstrDecoder k, ?_, ?_⟩
  · rw [realizesViaCoT_iff]
    intro w _ t _ ht
    rw [pstrDecoder_cotOutput_eq w.1 w.2 t ht]
    ext i
    simp [pstrMcLin_apply, pstrExpectedToken]
  · intro w hw
    dsimp only
    rw [pstrDecoder_cotOutput_eq w hw (2 * k) le_rfl]
    simp only [pstrExpectedToken, pstrScAt_pack, Matrix.cons_val]
    have hlen : 2 * k = w.toList.length := by rw [← hw, w.two_mul_semilength_eq_length]
    rw [hlen]
    obtain ⟨hM, hc, _⟩ := pathStrahlerAt_final w
    have hcR : ¬ ((2 : ℝ) ≤ ((pathStrahlerAt w w.toList.length).2 : ℝ)) := by
      have : ((pathStrahlerAt w w.toList.length).2 : ℝ) ≤ 1 := by exact_mod_cast hc
      linarith
    exact ⟨by exact_mod_cast hM, by simp [hcR, hM]⟩

end Papers.arxiv_2608_11716
