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

public import Papers.arxiv_2608_11716.TreeStrahlerDyn

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# CoT Realization of Tree Strahler Number (`thm:cottreestrahler`)

This module formalizes Theorem `thm:cottreestrahler` (`main.tex:938-1060`) from
*Chain-of-Thought Shows the Path to a Tree: Realizing Branching Complexity* (`arXiv:2608.11716`):
a uniform four-layer, two-head unique hard-attention Transformer decoder of embedding dimension
`6n + 14` computes the Strahler number `treeStrahler T r` of any `n`-vertex rooted tree `(T, r)`
during DFS traversal in exactly `2n - 1` chain-of-thought steps.

## Main definitions

* `Papers.arxiv_2608_11716.tstrDim`, `tstrPrompt`, `tstrInitToken`, `tstrEncodeState`:
  the `6n + 14`-dimensional embedding extending `DfsCoT` with the eleven Strahler/timestamp/scratch
  scalars `(M, c, M_buf, c_buf, flg_4, tmp_0, ..., tmp_5)`.
* `Papers.arxiv_2608_11716.tstrDecoder`: explicit uniform four-layer, two-head Transformer
  decoder in `ℝ^{6n + 14}`.

## Main results

* `Papers.arxiv_2608_11716.tstrDecoder_cotOutput_eq`: exact step-by-step agreement between the
  generated CoT tokens `y_t` and `tstrEncodeState T r t` for every `0 ≤ t ≤ 2n - 1`.
* `Papers.arxiv_2608_11716.thm_cottreestrahler`: Theorem `thm:cottreestrahler` (`RealizesViaCoT`
  witness and exact recovery `π_M(y_{2n - 1}) = treeStrahler T r`).
-/

public section

namespace Papers.arxiv_2608_11716

/-! ### Section 1: Embedding Layout (`d = 6n + 14`) and Block Helpers -/

/-- Embedding dimension `d = 6n + 14` for `thm:cottreestrahler` (`main.tex:946`). -/
def tstrDim (n : ℕ) : ℕ := 6 * n + 14

/-- Block selector `π_cur`. -/
def tstrCur {n : ℕ} (v : Fin (tstrDim n) → ℝ) (i : Fin n) : ℝ := v ⟨i.val, by unfold tstrDim; omega⟩
/-- Selector `π_par`. -/ def tstrPar {n : ℕ} (v : Fin (tstrDim n) → ℝ) (i : Fin n) : ℝ :=
  v ⟨n + i.val, by unfold tstrDim; omega⟩
/-- Selector `π_vis`. -/ def tstrVis {n : ℕ} (v : Fin (tstrDim n) → ℝ) (i : Fin n) : ℝ :=
  v ⟨2 * n + i.val, by unfold tstrDim; omega⟩
/-- Selector `π_nbr`. -/ def tstrNbr {n : ℕ} (v : Fin (tstrDim n) → ℝ) (i : Fin n) : ℝ :=
  v ⟨3 * n + i.val, by unfold tstrDim; omega⟩
/-- Selector `π_tmp`. -/ def tstrTmp {n : ℕ} (v : Fin (tstrDim n) → ℝ) (i : Fin n) : ℝ :=
  v ⟨4 * n + i.val, by unfold tstrDim; omega⟩
/-- Selector `π_buf`. -/ def tstrBuf {n : ℕ} (v : Fin (tstrDim n) → ℝ) (i : Fin n) : ℝ :=
  v ⟨5 * n + i.val, by unfold tstrDim; omega⟩

/-- Scalar block selector `j ∈ Fin 14` at coordinate `6n + j`. -/
def tstrScAt {n : ℕ} (j : Fin 14) (v : Fin (tstrDim n) → ℝ) : ℝ :=
  v ⟨6 * n + j.val, by unfold tstrDim; omega⟩

/-- Flag `π_{flg_1}`. -/ abbrev tstrFlg1 {n : ℕ} (v : Fin (tstrDim n) → ℝ) : ℝ := tstrScAt 0 v
/-- Flag `π_{flg_2}`. -/ abbrev tstrFlg2 {n : ℕ} (v : Fin (tstrDim n) → ℝ) : ℝ := tstrScAt 1 v
/-- Flag `π_{flg_3}`. -/ abbrev tstrFlg3 {n : ℕ} (v : Fin (tstrDim n) → ℝ) : ℝ := tstrScAt 2 v
/-- Strahler `π_M`. -/ abbrev tstrM {n : ℕ} (v : Fin (tstrDim n) → ℝ) : ℝ := tstrScAt 3 v
/-- Multiplicity `π_c`. -/ abbrev tstrC {n : ℕ} (v : Fin (tstrDim n) → ℝ) : ℝ := tstrScAt 4 v
/-- Buffer `π_{M_buf}`. -/ abbrev tstrMbuf {n : ℕ} (v : Fin (tstrDim n) → ℝ) : ℝ := tstrScAt 5 v
/-- Buffer `π_{c_buf}`. -/ abbrev tstrCbuf {n : ℕ} (v : Fin (tstrDim n) → ℝ) : ℝ := tstrScAt 6 v
/-- Timestamp `π_{flg_4}`. -/ abbrev tstrFlg4 {n : ℕ} (v : Fin (tstrDim n) → ℝ) : ℝ := tstrScAt 7 v
/-- Scratch `π_{tmp_0}`. -/ abbrev tstrTmp0 {n : ℕ} (v : Fin (tstrDim n) → ℝ) : ℝ := tstrScAt 8 v
/-- Scratch `π_{tmp_1}`. -/ abbrev tstrTmp1 {n : ℕ} (v : Fin (tstrDim n) → ℝ) : ℝ := tstrScAt 9 v
/-- Scratch `π_{tmp_2}`. -/ abbrev tstrTmp2 {n : ℕ} (v : Fin (tstrDim n) → ℝ) : ℝ := tstrScAt 10 v
/-- Scratch `π_{tmp_3}`. -/ abbrev tstrTmp3 {n : ℕ} (v : Fin (tstrDim n) → ℝ) : ℝ := tstrScAt 11 v
/-- Scratch `π_{tmp_4}`. -/ abbrev tstrTmp4 {n : ℕ} (v : Fin (tstrDim n) → ℝ) : ℝ := tstrScAt 12 v
/-- Scratch `π_{tmp_5}`. -/ abbrev tstrTmp5 {n : ℕ} (v : Fin (tstrDim n) → ℝ) : ℝ := tstrScAt 13 v

@[simp] theorem tstrCur_add {n : ℕ} (x y : Fin (tstrDim n) → ℝ) :
    tstrCur (x + y) = tstrCur x + tstrCur y := by rfl
@[simp] theorem tstrCur_smul {n : ℕ} (a : ℝ) (x : Fin (tstrDim n) → ℝ) :
    tstrCur (a • x) = a • tstrCur x := by rfl
@[simp] theorem tstrPar_add {n : ℕ} (x y : Fin (tstrDim n) → ℝ) :
    tstrPar (x + y) = tstrPar x + tstrPar y := by rfl
@[simp] theorem tstrPar_smul {n : ℕ} (a : ℝ) (x : Fin (tstrDim n) → ℝ) :
    tstrPar (a • x) = a • tstrPar x := by rfl
@[simp] theorem tstrVis_add {n : ℕ} (x y : Fin (tstrDim n) → ℝ) :
    tstrVis (x + y) = tstrVis x + tstrVis y := by rfl
@[simp] theorem tstrVis_smul {n : ℕ} (a : ℝ) (x : Fin (tstrDim n) → ℝ) :
    tstrVis (a • x) = a • tstrVis x := by rfl
@[simp] theorem tstrNbr_add {n : ℕ} (x y : Fin (tstrDim n) → ℝ) :
    tstrNbr (x + y) = tstrNbr x + tstrNbr y := by rfl
@[simp] theorem tstrNbr_smul {n : ℕ} (a : ℝ) (x : Fin (tstrDim n) → ℝ) :
    tstrNbr (a • x) = a • tstrNbr x := by rfl
@[simp] theorem tstrTmp_add {n : ℕ} (x y : Fin (tstrDim n) → ℝ) :
    tstrTmp (x + y) = tstrTmp x + tstrTmp y := by rfl
@[simp] theorem tstrTmp_smul {n : ℕ} (a : ℝ) (x : Fin (tstrDim n) → ℝ) :
    tstrTmp (a • x) = a • tstrTmp x := by rfl
@[simp] theorem tstrBuf_add {n : ℕ} (x y : Fin (tstrDim n) → ℝ) :
    tstrBuf (x + y) = tstrBuf x + tstrBuf y := by rfl
@[simp] theorem tstrBuf_smul {n : ℕ} (a : ℝ) (x : Fin (tstrDim n) → ℝ) :
    tstrBuf (a • x) = a • tstrBuf x := by rfl
@[simp] theorem tstrScAt_add {n : ℕ} (j : Fin 14) (x y : Fin (tstrDim n) → ℝ) :
    tstrScAt j (x + y) = tstrScAt j x + tstrScAt j y := by rfl
@[simp] theorem tstrScAt_smul {n : ℕ} (j : Fin 14) (a : ℝ) (x : Fin (tstrDim n) → ℝ) :
    tstrScAt j (a • x) = a * tstrScAt j x := by rfl

/-- Pack six `Fin n → ℝ` blocks and fourteen scalars into `ℝ^{6n + 14}`. -/
def packTstrVec {n : ℕ} (cur par vis nbr tmp buf : Fin n → ℝ) (sc : Fin 14 → ℝ) :
    Fin (tstrDim n) → ℝ := fun k ↦
  if h0 : k.val < n then cur ⟨k.val, h0⟩
  else if h1 : k.val < 2 * n then par ⟨k.val - n, by omega⟩
  else if h2 : k.val < 3 * n then vis ⟨k.val - 2 * n, by omega⟩
  else if h3 : k.val < 4 * n then nbr ⟨k.val - 3 * n, by omega⟩
  else if h4 : k.val < 5 * n then tmp ⟨k.val - 4 * n, by omega⟩
  else if h5 : k.val < 6 * n then buf ⟨k.val - 5 * n, by omega⟩
  else sc ⟨k.val - 6 * n, by have := k.isLt; unfold tstrDim at this; omega⟩

/-- Convenience constructor for the 14-scalar tail
`[flg₁, flg₂, flg₃, M, c, M_buf, c_buf, flg₄, tmp₀, tmp₁, tmp₂, tmp₃, tmp₄, tmp₅]`. -/
abbrev tstrSc (f1 f2 f3 M c Mb cb f4 t0 t1 t2 t3 t4 t5 : ℝ) : Fin 14 → ℝ :=
  ![f1, f2, f3, M, c, Mb, cb, f4, t0, t1, t2, t3, t4, t5]

@[simp] theorem tstrCur_pack {n : ℕ} (cur par vis nbr tmp buf : Fin n → ℝ) (sc : Fin 14 → ℝ) :
    tstrCur (packTstrVec cur par vis nbr tmp buf sc) = cur := by
  ext i; simp [tstrCur, packTstrVec, i.isLt]

@[simp] theorem tstrPar_pack {n : ℕ} (cur par vis nbr tmp buf : Fin n → ℝ) (sc : Fin 14 → ℝ) :
    tstrPar (packTstrVec cur par vis nbr tmp buf sc) = par := by
  ext i; unfold tstrPar packTstrVec; dsimp only; split_ifs <;> (try omega); congr 1
  exact Fin.ext (by simp)

@[simp] theorem tstrVis_pack {n : ℕ} (cur par vis nbr tmp buf : Fin n → ℝ) (sc : Fin 14 → ℝ) :
    tstrVis (packTstrVec cur par vis nbr tmp buf sc) = vis := by
  ext i; unfold tstrVis packTstrVec; dsimp only; split_ifs <;> (try omega); congr 1
  exact Fin.ext (by simp)

@[simp] theorem tstrNbr_pack {n : ℕ} (cur par vis nbr tmp buf : Fin n → ℝ) (sc : Fin 14 → ℝ) :
    tstrNbr (packTstrVec cur par vis nbr tmp buf sc) = nbr := by
  ext i; unfold tstrNbr packTstrVec; dsimp only; split_ifs <;> (try omega); congr 1
  exact Fin.ext (by simp)

@[simp] theorem tstrTmp_pack {n : ℕ} (cur par vis nbr tmp buf : Fin n → ℝ) (sc : Fin 14 → ℝ) :
    tstrTmp (packTstrVec cur par vis nbr tmp buf sc) = tmp := by
  ext i; unfold tstrTmp packTstrVec; dsimp only; split_ifs <;> (try omega); congr 1
  exact Fin.ext (by simp)

@[simp] theorem tstrBuf_pack {n : ℕ} (cur par vis nbr tmp buf : Fin n → ℝ) (sc : Fin 14 → ℝ) :
    tstrBuf (packTstrVec cur par vis nbr tmp buf sc) = buf := by
  ext i; unfold tstrBuf packTstrVec; dsimp only; split_ifs <;> (try omega); congr 1
  exact Fin.ext (by simp)

@[simp] theorem tstrScAt_pack {n : ℕ} (j : Fin 14) (cur par vis nbr tmp buf : Fin n → ℝ)
    (sc : Fin 14 → ℝ) :
    tstrScAt j (packTstrVec cur par vis nbr tmp buf sc) = sc j := by
  unfold tstrScAt packTstrVec; dsimp only; split_ifs <;> (try omega); congr 1
  exact Fin.ext (by simp)

theorem packTstrVec_add {n : ℕ} (c₁ p₁ v₁ nb₁ t₁ b₁ c₂ p₂ v₂ nb₂ t₂ b₂ : Fin n → ℝ)
    (sc₁ sc₂ : Fin 14 → ℝ) :
    packTstrVec c₁ p₁ v₁ nb₁ t₁ b₁ sc₁ + packTstrVec c₂ p₂ v₂ nb₂ t₂ b₂ sc₂ =
      packTstrVec (c₁ + c₂) (p₁ + p₂) (v₁ + v₂) (nb₁ + nb₂) (t₁ + t₂) (b₁ + b₂) (sc₁ + sc₂) := by
  ext k; unfold packTstrVec; simp only [Pi.add_apply]; split_ifs <;> rfl

theorem packTstrVec_smul {n : ℕ} (a : ℝ) (c p v nb t b : Fin n → ℝ) (sc : Fin 14 → ℝ) :
    a • packTstrVec c p v nb t b sc =
      packTstrVec (a • c) (a • p) (a • v) (a • nb) (a • t) (a • b) (a • sc) := by
  ext k; unfold packTstrVec; simp only [Pi.smul_apply, smul_eq_mul]; split_ifs <;> rfl

theorem packTstrVec_zero {n : ℕ} :
    packTstrVec (n := n) 0 0 0 0 0 0 0 = 0 := by
  ext k; unfold packTstrVec; split_ifs <;> rfl

theorem reluVec_packTstrVec {n : ℕ} (c p v nb t b : Fin n → ℝ) (sc : Fin 14 → ℝ) :
    reluVec (packTstrVec c p v nb t b sc) =
      packTstrVec (reluVec c) (reluVec p) (reluVec v) (reluVec nb) (reluVec t) (reluVec b)
        (reluVec sc) := by
  ext k; unfold packTstrVec; simp only [reluVec_apply]; split_ifs <;> rfl

private theorem reluVec_zero_eq {m : ℕ} : reluVec (0 : Fin m → ℝ) = 0 :=
  reluVec_of_nonneg (fun _ ↦ le_rfl)

private theorem reluVec_neg_add_oneHot {n : ℕ} {a b : Fin n} (hab : a ≠ b) :
    reluVec (-(-oneHot a + oneHot b)) = oneHot a := by
  ext i; simp only [reluVec_apply, Pi.neg_apply, Pi.add_apply]
  by_cases hia : i = a
  · subst hia; rw [oneHot_apply_self, oneHot_apply_ne hab, show -(-1 + (0 : ℝ)) = 1 by ring]
    exact relu_of_nonneg (by norm_num)
  · rw [oneHot_apply_ne hia]
    by_cases hib : i = b
    · subst hib; rw [oneHot_apply_self, show -(-(0 : ℝ) + 1) = -1 by ring]
      exact relu_of_nonpos (by norm_num)
    · rw [oneHot_apply_ne hib, show -(-(0 : ℝ) + 0) = 0 by ring]
      exact relu_of_nonneg le_rfl

private theorem tstrSc_add (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13
    b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 : ℝ) :
    tstrSc a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 +
      tstrSc b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 =
    tstrSc (a0 + b0) (a1 + b1) (a2 + b2) (a3 + b3) (a4 + b4) (a5 + b5) (a6 + b6)
      (a7 + b7) (a8 + b8) (a9 + b9) (a10 + b10) (a11 + b11) (a12 + b12) (a13 + b13) := by
  ext i; fin_cases i <;> rfl

private theorem tstrSc_smul (s a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 : ℝ) :
    s • tstrSc a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 =
    tstrSc (s * a0) (s * a1) (s * a2) (s * a3) (s * a4) (s * a5) (s * a6)
      (s * a7) (s * a8) (s * a9) (s * a10) (s * a11) (s * a12) (s * a13) := by
  ext i; fin_cases i <;> rfl

private theorem reluVec_tstrSc (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 : ℝ) :
    reluVec (tstrSc a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13) =
    tstrSc (relu a0) (relu a1) (relu a2) (relu a3) (relu a4) (relu a5) (relu a6)
      (relu a7) (relu a8) (relu a9) (relu a10) (relu a11) (relu a12) (relu a13) := by
  ext i; fin_cases i <;> simp [reluVec_apply]

private theorem tstrSc_zero :
    tstrSc 0 0 0 0 0 0 0 0 0 0 0 0 0 0 = (0 : Fin 14 → ℝ) := by
  ext i; fin_cases i <;> rfl

/-- Sentinel token `x_⊥ = 0^{6n + 14}`. -/
def tstrSentinel (n : ℕ) : Fin (tstrDim n) → ℝ := 0

/-- Graph node prompt token `x_i` (`main.tex:950`). -/
def tstrNodeToken {n : ℕ} (G : SimpleDigraph n) (i : Fin n) : Fin (tstrDim n) → ℝ :=
  packTstrVec (oneHot i) 0 0 (G.adjRow i) 0 0 (tstrSc (-1) (-1) 0 0 0 0 0 0 0 0 0 0 0 0)

/-- Prompt `[x_⊥, x_0, ..., x_{n-1}]` of length `n + 1`. -/
def tstrPrompt {n : ℕ} (G : SimpleDigraph n) : List (Fin (tstrDim n) → ℝ) :=
  tstrSentinel n :: (List.finRange n).map (tstrNodeToken G)

theorem tstrPrompt_length {n : ℕ} (G : SimpleDigraph n) :
    (tstrPrompt G).length = n + 1 := by
  simp [tstrPrompt]

theorem tstrPrompt_getElem_succ {n : ℕ} (G : SimpleDigraph n) (i : Fin n) :
    (tstrPrompt G)[i.val + 1]'(by rw [tstrPrompt_length]; omega) = tstrNodeToken G i := by
  simp [tstrPrompt]

/-- Canonical state encoding `y_t` at step `t` of DFS-Strahler on `(T, r)` (`main.tex:946-956`),
carrying 1-based timestamp `flg₄(y_t) = t + 1 ≥ 1` so every CoT token strictly dominates `x_i`
(`flg₄ = 0`) in Head B's rightmost lookup. -/
def tstrEncodeState {n : ℕ} (T : SimpleGraph (Fin n)) [DecidableRel T.Adj] (r : Fin n) (t : ℕ) :
    Fin (tstrDim n) → ℝ :=
  let G := SimpleDigraph.ofSimpleGraph T
  let st := dfsRun G r t
  let acc := dfsStrahlerAt T r t
  packTstrVec
    (optOneHot st.cur)
    (match st.cur with | some u => optOneHot (st.par u) | none => 0)
    (fun j ↦ if st.vis j then 1 else 0)
    (match st.cur with | some u => G.adjRow u | none => 0)
    0 0
    (tstrSc (st.lastMove : ℝ) (if st.lastMove = -1 then -1 else 0) 1
      (acc.1 : ℝ) (acc.2 : ℝ) 0 0 ((t + 1 : ℕ) : ℝ) 0 0 0 0 0 0)

/-- Initial CoT token `y_0` for `(T, r)` (`main.tex:954`, with `flg₄(y_0) = 1`). -/
def tstrInitToken {n : ℕ} (T : SimpleGraph (Fin n)) [DecidableRel T.Adj] (r : Fin n) :
    Fin (tstrDim n) → ℝ :=
  tstrEncodeState T r 0

/-! ### Section 2: Explicit Four-Layer, Two-Head Tree-Strahler Decoder -/

/-- Layer 1 FFN first projection `W₁^{(1)}` (`main.tex:960`). -/
def tstrW1_1 (n : ℕ) : BilinProj (tstrDim n) (tstrDim n) where
  bilin := LinearMap.mk₂ ℝ
    (fun x y ↦
      let s := -∑ j : Fin n, tstrVis x j * tstrNbr y j
      packTstrVec 0 0 0 0 0 0 (tstrSc s s 0 0 0 0 0 0 0 0 0 0 0 0))
    (fun x₁ x₂ y ↦ by
      simp only [tstrVis_add, Pi.add_apply, add_mul, Finset.sum_add_distrib, neg_add,
        packTstrVec_add, tstrSc_add, add_zero])
    (fun a x y ↦ by
      simp only [tstrVis_smul, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum,
        packTstrVec_smul, tstrSc_smul, smul_zero, mul_zero, mul_neg])
    (fun x y₁ y₂ ↦ by
      simp only [tstrNbr_add, Pi.add_apply, mul_add, Finset.sum_add_distrib, neg_add,
        packTstrVec_add, tstrSc_add, add_zero])
    (fun a x y ↦ by
      simp only [tstrNbr_smul, Pi.smul_apply, smul_eq_mul, mul_left_comm, ← Finset.mul_sum,
        packTstrVec_smul, tstrSc_smul, smul_zero, mul_zero, mul_neg])
  linear :=
    { toFun := fun v ↦
        let s := ∑ j : Fin n, tstrNbr v j
        packTstrVec (tstrCur v) (tstrPar v) (tstrVis v) (tstrNbr v) 0 (tstrCur v)
          (tstrSc s s (tstrFlg3 v) (tstrM v) (tstrC v) (tstrMbuf v) (tstrCbuf v)
            (tstrFlg4 v) 0 0 0 0 0 0)
      map_add' := fun x y ↦ by
        simp [Finset.sum_add_distrib, packTstrVec_add, tstrSc_add]
      map_smul' := fun a x ↦ by
        simp [← Finset.mul_sum, packTstrVec_smul, tstrSc_smul] }
  bias := packTstrVec 0 0 0 0 0 0 (tstrSc 0 (-1) 0 0 0 0 0 0 0 0 0 0 0 0)

/-- Layer 1 FFN second projection `W₂^{(1)}` (`main.tex:960`). -/
def tstrW2_1 (n : ℕ) : BilinProj (tstrDim n) (tstrDim n) :=
  BilinProj.ofLinear
    { toFun := fun v ↦
        packTstrVec (tstrCur v) (tstrPar v) (tstrVis v) (tstrNbr v) (tstrTmp v) (tstrBuf v)
          (tstrSc (tstrFlg1 v - tstrFlg2 v) 0 (tstrFlg3 v) (tstrM v) (tstrC v)
            (tstrMbuf v) (tstrCbuf v) (tstrFlg4 v) 0 0 0 0 0 0)
      map_add' := fun x y ↦ by
        simp only [tstrCur_add, tstrPar_add, tstrVis_add, tstrNbr_add, tstrTmp_add, tstrBuf_add,
          tstrScAt_add, packTstrVec_add, tstrSc_add, add_zero]
        congr 1; ext i; fin_cases i <;> simp; ring
      map_smul' := fun a x ↦ by
        simp only [tstrCur_smul, tstrPar_smul, tstrVis_smul, tstrNbr_smul, tstrTmp_smul,
          tstrBuf_smul, tstrScAt_smul, packTstrVec_smul, tstrSc_smul, mul_zero, RingHom.id_apply]
        congr 1; ext i; fin_cases i <;> simp; ring }

/-- Layer 1 of `tstrDecoder`: trivial attention + `(tstrW1_1, tstrW2_1)`. -/
def tstrLayer1 (n : ℕ) : DecoderLayer (tstrDim n) 2 :=
  DecoderLayer.trivialAttn (tstrDim n) 2 (tstrDim n) (tstrW1_1 n) (tstrW2_1 n)

/-- Layer 2 Head 0 (traverse, `main.tex:962`): identical to `dfsHeadT`, zero on all 14 scalars. -/
def tstrHeadT (n : ℕ) : AttentionHead (tstrDim n) (n + 1) (tstrDim n) where
  Q :=
    { bilin := LinearMap.mk₂ ℝ
        (fun x y k ↦
          if hk : k.val < n then -(tstrVis x ⟨k.val, hk⟩ * tstrNbr y ⟨k.val, hk⟩) else 0)
        (fun x₁ x₂ y ↦ by ext k; simp only [tstrVis_add, Pi.add_apply]; split_ifs <;> ring)
        (fun a x y ↦ by
          ext k; simp only [tstrVis_smul, Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring)
        (fun x y₁ y₂ ↦ by ext k; simp only [tstrNbr_add, Pi.add_apply]; split_ifs <;> ring)
        (fun a x y ↦ by
          ext k; simp only [tstrNbr_smul, Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring)
      linear :=
        { toFun := fun v k ↦ if hk : k.val < n then tstrNbr v ⟨k.val, hk⟩ else 0
          map_add' := fun x y ↦ by ext k; simp only [tstrNbr_add, Pi.add_apply]; split_ifs <;> simp
          map_smul' := fun a x ↦ by
            ext k; simp only [tstrNbr_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
            split_ifs <;> simp }
      bias := 0 }
  K := linToMatrix
    { toFun := fun v k ↦ if hk : k.val < n then tstrCur v ⟨k.val, hk⟩ else 0
      map_add' := fun x y ↦ by ext k; simp only [tstrCur_add, Pi.add_apply]; split_ifs <;> simp
      map_smul' := fun a x ↦ by
        ext k; simp only [tstrCur_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs <;> simp }
  V := linToMatrix
    { toFun := fun v ↦
        packTstrVec (-tstrCur v) (-tstrPar v) (tstrCur v) 0 (tstrNbr v) 0 0
      map_add' := fun x y ↦ by
        simp only [tstrCur_add, tstrPar_add, tstrNbr_add, packTstrVec_add, add_zero, neg_add]
      map_smul' := fun a x ↦ by
        simp only [tstrCur_smul, tstrPar_smul, tstrNbr_smul, packTstrVec_smul, smul_zero,
          RingHom.id_apply, smul_neg] }

/-- Lexicographic key scale `λ_n = 2n + 2 > 2n` for Head B (`main.tex:970`). -/
def tstrLam (n : ℕ) : ℝ := (2 * n + 2 : ℝ)

/-- Layer 2 Head 1 (rightmost-timestamp backtrack, `main.tex:962-982`):
query `(1 - flg₁) · [par ‖ ∑_j par_j]` (zero on traverse and on root backtrack where `par = 0`),
key `[λ_n · cur ‖ flg₄]`, value copies `(M, c)` into `(M_buf, c_buf)` alongside the DFS backtrack
blocks. -/
def tstrHeadB (n : ℕ) : AttentionHead (tstrDim n) (n + 1) (tstrDim n) where
  Q :=
    { bilin := LinearMap.mk₂ ℝ
        (fun x y k ↦
          if hk : k.val < n then -(tstrFlg1 x * tstrPar y ⟨k.val, hk⟩)
          else -(tstrFlg1 x * ∑ j : Fin n, tstrPar y j))
        (fun x₁ x₂ y ↦ by ext k; simp only [tstrScAt_add, Pi.add_apply]; split_ifs <;> ring)
        (fun a x y ↦ by
          ext k; simp only [tstrScAt_smul, Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring)
        (fun x y₁ y₂ ↦ by
          ext k; simp only [tstrPar_add, Pi.add_apply, Finset.sum_add_distrib]; split_ifs <;> ring)
        (fun a x y ↦ by
          ext k; simp only [tstrPar_smul, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
          split_ifs <;> ring)
      linear :=
        { toFun := fun v k ↦
            if hk : k.val < n then tstrPar v ⟨k.val, hk⟩ else ∑ j : Fin n, tstrPar v j
          map_add' := fun x y ↦ by
            ext k; simp only [tstrPar_add, Pi.add_apply, Finset.sum_add_distrib]; split_ifs <;> rfl
          map_smul' := fun a x ↦ by
            ext k
            simp only [tstrPar_smul, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, RingHom.id_apply]
            split_ifs <;> rfl }
      bias := 0 }
  K := linToMatrix
    { toFun := fun v k ↦
        if hk : k.val < n then tstrLam n * tstrCur v ⟨k.val, hk⟩ else tstrFlg4 v
      map_add' := fun x y ↦ by
        ext k; simp only [tstrCur_add, tstrScAt_add, Pi.add_apply]; split_ifs <;> ring
      map_smul' := fun a x ↦ by
        ext k
        simp only [tstrCur_smul, tstrScAt_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs <;> ring }
  V := linToMatrix
    { toFun := fun v ↦
        packTstrVec (-tstrCur v) (-tstrPar v) 0 0 (tstrNbr v) 0
          (tstrSc 0 0 0 0 0 (tstrM v) (tstrC v) 0 0 0 0 0 0 0)
      map_add' := fun x y ↦ by
        simp only [tstrCur_add, tstrPar_add, tstrNbr_add, tstrScAt_add, packTstrVec_add,
          tstrSc_add, add_zero, neg_add]
      map_smul' := fun a x ↦ by
        simp only [tstrCur_smul, tstrPar_smul, tstrNbr_smul, tstrScAt_smul,
          packTstrVec_smul, tstrSc_smul, smul_zero, mul_zero, RingHom.id_apply, smul_neg] }

/-- Layer 2 FFN first projection `W₁^{(2)}` (`main.tex:1011-1017`). -/
def tstrW1_2 (n : ℕ) : BilinProj (tstrDim n) (tstrDim n) where
  bilin := 0
  linear :=
    { toFun := fun v ↦
        packTstrVec (-tstrCur v) (-tstrPar v) (tstrVis v) (tstrTmp v) 0 (tstrBuf v)
          (tstrSc (tstrFlg1 v) 0 (tstrFlg3 v) (tstrM v) (tstrC v) (tstrMbuf v) (tstrCbuf v)
            (tstrFlg4 v) 0 0 0 0 0 0)
      map_add' := fun x y ↦ by
        simp only [tstrCur_add, tstrPar_add, tstrVis_add, tstrTmp_add, tstrBuf_add, tstrScAt_add,
          packTstrVec_add, tstrSc_add, add_zero, neg_add]
      map_smul' := fun a x ↦ by
        simp only [tstrCur_smul, tstrPar_smul, tstrVis_smul, tstrTmp_smul, tstrBuf_smul,
          tstrScAt_smul, packTstrVec_smul, tstrSc_smul, smul_zero, mul_zero, RingHom.id_apply,
          smul_neg] }
  bias := packTstrVec 0 0 0 0 0 0 (tstrSc 0 0 0 0 (-1) 0 0 1 0 0 0 0 0 0)

/-- Layer 2 FFN second projection `W₂^{(2)}` (`main.tex:1018-1027`): updates the DFS blocks, sets
`M ← M + c (= str(v))`, and populates `tmp₀ = D - 1`, `tmp₁ = D`, `tmp₂ = D + 1` where
`D = M + c - M_buf`. -/
def tstrW2_2 (n : ℕ) : BilinProj (tstrDim n) (tstrDim n) where
  bilin := LinearMap.mk₂ ℝ
    (fun x y ↦ packTstrVec 0 (tstrFlg1 x • (tstrBuf y - tstrPar y)) 0 0 0 0 0)
    (fun x₁ x₂ y ↦ by
      simp only [tstrScAt_add, add_smul, packTstrVec_add, add_zero])
    (fun a x y ↦ by
      simp only [tstrScAt_smul, mul_smul, packTstrVec_smul, smul_zero])
    (fun x y₁ y₂ ↦ by
      simp only [tstrBuf_add, tstrPar_add, packTstrVec_add, add_zero]
      congr 1; ext i; simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul]; ring)
    (fun a x y ↦ by
      simp only [tstrBuf_smul, tstrPar_smul, packTstrVec_smul, smul_zero]
      congr 1; ext i; simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring)
  linear :=
    { toFun := fun v ↦
        let s := tstrM v + tstrC v
        let d := s - tstrMbuf v
        packTstrVec (tstrCur v) (tstrPar v) (tstrVis v) (tstrNbr v) 0 0
          (tstrSc (tstrFlg1 v) 0 (tstrFlg3 v) s 0 (tstrMbuf v) (tstrCbuf v)
            (tstrFlg4 v) d d d 0 0 0)
      map_add' := fun x y ↦ by
        simp only [tstrCur_add, tstrPar_add, tstrVis_add, tstrNbr_add, tstrScAt_add,
          packTstrVec_add, tstrSc_add, add_zero]
        congr 1; ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun a x ↦ by
        simp only [tstrCur_smul, tstrPar_smul, tstrVis_smul, tstrNbr_smul, tstrScAt_smul,
          packTstrVec_smul, tstrSc_smul, smul_zero, mul_zero, RingHom.id_apply]
        congr 1; ext i; fin_cases i <;> simp <;> ring }
  bias := packTstrVec 0 0 0 0 0 0 (tstrSc 0 0 0 0 0 0 0 0 (-1) 0 1 0 0 0)

/-- Layer 2 of `tstrDecoder`. -/
def tstrLayer2 (n : ℕ) : DecoderLayer (tstrDim n) 2 where
  dK := n + 1
  dV := tstrDim n
  dFF := tstrDim n
  heads := ![tstrHeadT n, tstrHeadB n]
  W_O := Matrix.of fun i p ↦ if p.2 = i then 1 else 0
  W1 := tstrW1_2 n
  W2 := tstrW2_2 n

/-- Layer 3 FFN first projection `W₁^{(3)}` (`main.tex:1029-1033`): prepares the shifted `D` and
`c_buf` units for integer indicator extraction inside `ℝ^{6n + 14}`. -/
def tstrW1_3 (n : ℕ) : BilinProj (tstrDim n) (tstrDim n) where
  bilin := 0
  linear :=
    { toFun := fun v ↦
        packTstrVec (tstrCur v) (tstrPar v) (tstrVis v) (tstrNbr v) 0 0
          (tstrSc (tstrFlg1 v) 0 (tstrFlg3 v) (tstrM v) (tstrTmp2 v) (tstrTmp1 v) (tstrTmp0 v)
            (tstrFlg4 v) (-tstrTmp1 v) (-tstrTmp2 v) (tstrCbuf v) (tstrCbuf v) (tstrCbuf v) 0)
      map_add' := fun x y ↦ by
        simp only [tstrCur_add, tstrPar_add, tstrVis_add, tstrNbr_add, tstrScAt_add,
          packTstrVec_add, tstrSc_add, add_zero, neg_add]
      map_smul' := fun a x ↦ by
        simp only [tstrCur_smul, tstrPar_smul, tstrVis_smul, tstrNbr_smul, tstrScAt_smul,
          packTstrVec_smul, tstrSc_smul, smul_zero, mul_zero, RingHom.id_apply, mul_neg] }
  bias := packTstrVec 0 0 0 0 0 0 (tstrSc 0 0 0 0 0 0 0 0 0 0 1 0 (-1) 0)

/-- Layer 3 FFN second projection `W₂^{(3)}` (`main.tex:1034-1043`): outputs `M ← max(str(v), M_u)`
and places `(1[D>0], 1[D=0], 1[D<0], 1[c_u=0], 1[c_u>0])` into `tmp₀..tmp₄`. -/
def tstrW2_3 (n : ℕ) : BilinProj (tstrDim n) (tstrDim n) :=
  BilinProj.ofLinear
    { toFun := fun v ↦
        let rDp1 := tstrC v
        let rD := tstrMbuf v
        let rDm1 := tstrCbuf v
        let rND := tstrTmp0 v
        let rNDm1 := tstrTmp1 v
        let rCbp1 := tstrTmp2 v
        let rCb := tstrTmp3 v
        let rCbm1 := tstrTmp4 v
        packTstrVec (tstrCur v) (tstrPar v) (tstrVis v) (tstrNbr v) 0 0
          (tstrSc (tstrFlg1 v) 0 (tstrFlg3 v) (tstrM v + rND) 0 0 rCb (tstrFlg4 v)
            (rD - rDm1) (rDp1 - 2 * rD + rDm1) (rND - rNDm1)
            (rCbp1 - 2 * rCb + rCbm1) (rCb - rCbm1) 0)
      map_add' := fun x y ↦ by
        simp only [tstrCur_add, tstrPar_add, tstrVis_add, tstrNbr_add, tstrScAt_add,
          packTstrVec_add, tstrSc_add, add_zero]
        congr 1; ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun a x ↦ by
        simp only [tstrCur_smul, tstrPar_smul, tstrVis_smul, tstrNbr_smul, tstrScAt_smul,
          packTstrVec_smul, tstrSc_smul, smul_zero, mul_zero, RingHom.id_apply]
        congr 1; ext i; fin_cases i <;> simp <;> ring }

/-- Layer 3 of `tstrDecoder`: trivial attention + `(tstrW1_3, tstrW2_3)`. -/
def tstrLayer3 (n : ℕ) : DecoderLayer (tstrDim n) 2 :=
  DecoderLayer.trivialAttn (tstrDim n) 2 (tstrDim n) (tstrW1_3 n) (tstrW2_3 n)

/-- Layer 4 FFN first projection `W₁^{(4)}` (`main.tex:1045-1049`): bilinearly accumulates
`M ← max(str(v), M_u) + 1[D=0]·1[c_u>0]` and
`c ← 1[D>0] + 1[D=0]·1[c_u=0] + 1[D<0]·c_u`, clearing buffers and scratch slots. -/
def tstrW1_4 (n : ℕ) : BilinProj (tstrDim n) (tstrDim n) where
  bilin := LinearMap.mk₂ ℝ
    (fun x y ↦
      packTstrVec 0 0 0 0 0 0
        (tstrSc 0 0 0
          (tstrTmp1 x * tstrTmp4 y)
          (tstrTmp1 x * tstrTmp3 y + tstrTmp2 x * tstrCbuf y)
          0 0 0 0 0 0 0 0 0))
    (fun x₁ x₂ y ↦ by
      simp only [tstrScAt_add, packTstrVec_add, tstrSc_add, add_zero]
      congr 1; ext i; fin_cases i <;> simp <;> ring)
    (fun a x y ↦ by
      simp only [tstrScAt_smul, packTstrVec_smul, tstrSc_smul, smul_zero, mul_zero]
      congr 1; ext i; fin_cases i <;> simp <;> ring)
    (fun x y₁ y₂ ↦ by
      simp only [tstrScAt_add, packTstrVec_add, tstrSc_add, add_zero]
      congr 1; ext i; fin_cases i <;> simp <;> ring)
    (fun a x y ↦ by
      simp only [tstrScAt_smul, packTstrVec_smul, tstrSc_smul, smul_zero, mul_zero]
      congr 1; ext i; fin_cases i <;> simp <;> ring)
  linear :=
    { toFun := fun v ↦
        packTstrVec (tstrCur v) (tstrPar v) (tstrVis v) (tstrNbr v) 0 0
          (tstrSc (tstrFlg1 v) 0 (tstrFlg3 v) (tstrM v) (tstrTmp0 v) 0 0 (tstrFlg4 v)
            0 0 0 0 0 0)
      map_add' := fun x y ↦ by
        simp only [tstrCur_add, tstrPar_add, tstrVis_add, tstrNbr_add, tstrScAt_add,
          packTstrVec_add, tstrSc_add, add_zero]
      map_smul' := fun a x ↦ by
        simp only [tstrCur_smul, tstrPar_smul, tstrVis_smul, tstrNbr_smul, tstrScAt_smul,
          packTstrVec_smul, tstrSc_smul, smul_zero, mul_zero, RingHom.id_apply] }
  bias := 0

/-- Layer 4 FFN second projection `W₂^{(4)}` (`main.tex:1051-1057`): gates `(M, c)` by
`1 - flg₁`, resetting the accumulator to `(0, 0)` on traverse steps and committing it on
backtrack steps. -/
def tstrW2_4 (n : ℕ) : BilinProj (tstrDim n) (tstrDim n) where
  bilin := LinearMap.mk₂ ℝ
    (fun x y ↦
      packTstrVec 0 0 0 0 0 0
        (tstrSc 0 0 0 (-(tstrFlg1 x * tstrM y)) (-(tstrFlg1 x * tstrC y))
          0 0 0 0 0 0 0 0 0))
    (fun x₁ x₂ y ↦ by
      simp only [tstrScAt_add, packTstrVec_add, tstrSc_add, add_zero]
      congr 1; ext i; fin_cases i <;> simp <;> ring)
    (fun a x y ↦ by
      simp only [tstrScAt_smul, packTstrVec_smul, tstrSc_smul, smul_zero, mul_zero]
      congr 1; ext i; fin_cases i <;> simp <;> ring)
    (fun x y₁ y₂ ↦ by
      simp only [tstrScAt_add, packTstrVec_add, tstrSc_add, add_zero]
      congr 1; ext i; fin_cases i <;> simp <;> ring)
    (fun a x y ↦ by
      simp only [tstrScAt_smul, packTstrVec_smul, tstrSc_smul, smul_zero, mul_zero]
      congr 1; ext i; fin_cases i <;> simp <;> ring)
  linear :=
    { toFun := fun v ↦
        packTstrVec (tstrCur v) (tstrPar v) (tstrVis v) (tstrNbr v) 0 0
          (tstrSc (tstrFlg1 v) 0 (tstrFlg3 v) (tstrM v) (tstrC v) 0 0 (tstrFlg4 v) 0 0 0 0 0 0)
      map_add' := fun x y ↦ by
        simp only [tstrCur_add, tstrPar_add, tstrVis_add, tstrNbr_add, tstrScAt_add,
          packTstrVec_add, tstrSc_add, add_zero]
      map_smul' := fun a x ↦ by
        simp only [tstrCur_smul, tstrPar_smul, tstrVis_smul, tstrNbr_smul, tstrScAt_smul,
          packTstrVec_smul, tstrSc_smul, smul_zero, mul_zero, RingHom.id_apply] }
  bias := 0

/-- Layer 4 of `tstrDecoder`: trivial attention + `(tstrW1_4, tstrW2_4)`. -/
def tstrLayer4 (n : ℕ) : DecoderLayer (tstrDim n) 2 :=
  DecoderLayer.trivialAttn (tstrDim n) 2 (tstrDim n) (tstrW1_4 n) (tstrW2_4 n)

/-- Uniform four-layer, two-head Transformer decoder for computing `str(G_T)` during DFS
(`thm:cottreestrahler`, `main.tex:938-1060`). -/
def tstrDecoder (n : ℕ) : TransformerDecoder (tstrDim n) 4 2 where
  layers := ![tstrLayer1 n, tstrLayer2 n, tstrLayer3 n, tstrLayer4 n]

/-! ### Section 3: Layer Algebra and Step-by-Step Verification (`thm:cottreestrahler`) -/

private theorem tstrLayer1_evalSeq_pack {n m : ℕ} (seq : Fin m → Fin (tstrDim n) → ℝ) (idx : Fin m)
    (cur par vis nbr tmp buf : Fin n → ℝ)
    (f1 f2 f3 M c Mb cb f4 t0 t1 t2 t3 t4 t5 : ℝ)
    (htok : seq idx = packTstrVec cur par vis nbr tmp buf
      (tstrSc f1 f2 f3 M c Mb cb f4 t0 t1 t2 t3 t4 t5))
    (hcur : ∀ i, 0 ≤ cur i) (hpar : ∀ i, 0 ≤ par i) (hvis : ∀ i, 0 ≤ vis i)
    (hnbr : ∀ i, 0 ≤ nbr i) (hf3 : 0 ≤ f3) (hM : 0 ≤ M) (hc : 0 ≤ c) (hMb : 0 ≤ Mb)
    (hcb : 0 ≤ cb) (hf4 : 0 ≤ f4) :
    (tstrLayer1 n).evalSeq seq idx =
      let γ := ∑ j : Fin n, (1 - vis j) * nbr j
      packTstrVec cur par vis nbr 0 cur
        (tstrSc (relu γ - relu (γ - 1)) 0 f3 M c Mb cb f4 0 0 0 0 0 0) := by
  rw [tstrLayer1, DecoderLayer.evalSeq_trivialAttn, htok]
  have hw1 : (tstrW1_1 n).eval (packTstrVec cur par vis nbr tmp buf
      (tstrSc f1 f2 f3 M c Mb cb f4 t0 t1 t2 t3 t4 t5)) =
      let γ := ∑ j : Fin n, (1 - vis j) * nbr j
      packTstrVec cur par vis nbr 0 cur (tstrSc γ (γ - 1) f3 M c Mb cb f4 0 0 0 0 0 0) := by
    rw [BilinProj.eval_eq]
    simp only [tstrW1_1, LinearMap.mk₂_apply, LinearMap.coe_mk, AddHom.coe_mk,
      tstrCur_pack, tstrPar_pack, tstrVis_pack, tstrNbr_pack, tstrScAt_pack,
      Matrix.cons_val, packTstrVec_add, tstrSc_add, zero_add, add_zero]
    have hsum : (-∑ j : Fin n, vis j * nbr j) + ∑ j : Fin n, nbr j =
        ∑ j : Fin n, (1 - vis j) * nbr j := by
      rw [neg_add_eq_sub, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    congr 1; ext i; fin_cases i <;> simp [hsum, sub_eq_add_neg]
  rw [hw1, reluVec_packTstrVec, reluVec_tstrSc]
  rw [reluVec_of_nonneg hcur, reluVec_of_nonneg hpar, reluVec_of_nonneg hvis,
    reluVec_of_nonneg hnbr, reluVec_zero_eq, relu_of_nonneg hf3, relu_of_nonneg hM,
    relu_of_nonneg hc, relu_of_nonneg hMb, relu_of_nonneg hcb, relu_of_nonneg hf4,
    relu_of_nonneg le_rfl]
  simp [tstrW2_1, BilinProj.eval_ofLinear]

private theorem tstrHeadT_score {n : ℕ} (α q : Fin (tstrDim n) → ℝ) :
    dotProduct ((tstrHeadT n).K.mulVec α) ((tstrHeadT n).Q.eval q) =
      ∑ j : Fin n, tstrCur α j * ((1 - tstrVis q j) * tstrNbr q j) := by
  simp only [tstrHeadT, linToMatrix_mulVec, BilinProj.eval_eq, LinearMap.mk₂_apply,
    LinearMap.coe_mk, AddHom.coe_mk, add_zero]
  rw [dotProduct, Fin.sum_univ_castSucc]
  have hlast : ¬ ((Fin.last n).val < n) := by simp
  simp only [Pi.add_apply, hlast, ↓reduceDIte, mul_zero, add_zero]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Fin.val_castSucc, j.isLt, ↓reduceDIte, Fin.eta]
  ring

private theorem tstrHeadB_score {n : ℕ} (α q : Fin (tstrDim n) → ℝ) :
    dotProduct ((tstrHeadB n).K.mulVec α) ((tstrHeadB n).Q.eval q) =
      (1 - tstrFlg1 q) *
        (tstrLam n * (∑ j : Fin n, tstrCur α j * tstrPar q j) +
          tstrFlg4 α * (∑ j : Fin n, tstrPar q j)) := by
  simp only [tstrHeadB, linToMatrix_mulVec, BilinProj.eval_eq, LinearMap.mk₂_apply,
    LinearMap.coe_mk, AddHom.coe_mk, add_zero]
  rw [dotProduct, Fin.sum_univ_castSucc]
  have hlast : ¬ ((Fin.last n).val < n) := by simp
  simp only [Pi.add_apply, hlast, ↓reduceDIte]
  have hsum :
      (∑ x : Fin n,
        (if hk : (x.castSucc : Fin (n + 1)).val < n then
            tstrLam n * tstrCur α ⟨(x.castSucc : Fin (n + 1)).val, hk⟩ else tstrFlg4 α) *
        ((if hk : (x.castSucc : Fin (n + 1)).val < n then
            -(tstrFlg1 q * tstrPar q ⟨(x.castSucc : Fin (n + 1)).val, hk⟩)
            else -(tstrFlg1 q * ∑ j : Fin n, tstrPar q j)) +
          if hk : (x.castSucc : Fin (n + 1)).val < n then
            tstrPar q ⟨(x.castSucc : Fin (n + 1)).val, hk⟩
            else ∑ j : Fin n, tstrPar q j)) =
      (1 - tstrFlg1 q) * (tstrLam n * ∑ j : Fin n, tstrCur α j * tstrPar q j) := by
    simp only [Fin.val_castSucc, Fin.is_lt, ↓reduceDIte, Fin.eta]
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum]; ring

private theorem tstrLayer2_attnOut_eq {n m : ℕ} (hm : 0 < m) (seq : Fin m → Fin (tstrDim n) → ℝ) :
    (tstrLayer2 n).attnOut hm seq =
      (tstrHeadT n).eval hm seq + (tstrHeadB n).eval hm seq := by
  rw [DecoderLayer.attnOut_twoHead]
  ext i
  change (∑ x : Fin (tstrDim n), (if x = i then (1 : ℝ) else 0) * (tstrHeadT n).eval hm seq x) +
      (∑ x : Fin (tstrDim n), (if x = i then (1 : ℝ) else 0) * (tstrHeadB n).eval hm seq x) =
    (tstrHeadT n).eval hm seq i + (tstrHeadB n).eval hm seq i
  simp

private theorem tstrLayer2_ffn_pack {n : ℕ} (cur par vis nbr tmp buf : Fin n → ℝ)
    (f1 f2 f3 M c Mb cb f4 t0 t1 t2 t3 t4 t5 : ℝ) :
    (tstrLayer2 n).W2.eval (reluVec ((tstrLayer2 n).W1.eval
      (packTstrVec cur par vis nbr tmp buf
        (tstrSc f1 f2 f3 M c Mb cb f4 t0 t1 t2 t3 t4 t5)))) =
      let s := relu M + relu (c - 1)
      let d := s - relu Mb
      packTstrVec (reluVec (-cur))
        (relu f1 • (reluVec buf - reluVec (-par)) + reluVec (-par))
        (reluVec vis) (reluVec tmp) 0 0
        (tstrSc (relu f1) 0 (relu f3) s 0 (relu Mb) (relu cb) (relu (f4 + 1))
          (d - 1) d (d + 1) 0 0 0) := by
  change (tstrW2_2 n).eval (reluVec ((tstrW1_2 n).eval _)) = _
  have hw1 : (tstrW1_2 n).eval (packTstrVec cur par vis nbr tmp buf
      (tstrSc f1 f2 f3 M c Mb cb f4 t0 t1 t2 t3 t4 t5)) =
      packTstrVec (-cur) (-par) vis tmp 0 buf
        (tstrSc f1 0 f3 M (c - 1) Mb cb (f4 + 1) 0 0 0 0 0 0) := by
    rw [BilinProj.eval_eq]
    simp only [tstrW1_2, LinearMap.zero_apply, LinearMap.coe_mk, AddHom.coe_mk,
      tstrCur_pack, tstrPar_pack, tstrVis_pack, tstrTmp_pack, tstrBuf_pack, tstrScAt_pack,
      Matrix.cons_val_zero, Matrix.cons_val, packTstrVec_add, tstrSc_add, zero_add, add_zero,
      sub_eq_add_neg]
  rw [hw1, reluVec_packTstrVec, reluVec_tstrSc, BilinProj.eval_eq]
  simp only [tstrW2_2, LinearMap.mk₂_apply, LinearMap.coe_mk, AddHom.coe_mk,
    tstrCur_pack, tstrPar_pack, tstrVis_pack, tstrNbr_pack, tstrBuf_pack, tstrScAt_pack,
    Matrix.cons_val_zero, Matrix.cons_val, packTstrVec_add, tstrSc_add, zero_add, add_zero,
    relu_of_nonneg le_rfl, sub_eq_add_neg]

/-- Combined Layer 3 + Layer 4 action on a Layer-2 output vector on a **traverse** (`f1 = 1`):
vector blocks and `f1, f3, f4` are preserved and `(M, c)` is gated to `(0, 0)`. -/
private theorem tstrLayers34_traverse {n : ℕ} (cur par vis nbr : Fin n → ℝ)
    (hcur : ∀ i, 0 ≤ cur i) (hpar : ∀ i, 0 ≤ par i) (hvis : ∀ i, 0 ≤ vis i)
    (hnbr : ∀ i, 0 ≤ nbr i) (M Mb cb f4 d : ℝ) (hf4 : 0 ≤ f4) :
    (tstrW2_4 n).eval (reluVec ((tstrW1_4 n).eval ((tstrW2_3 n).eval (reluVec ((tstrW1_3 n).eval
      (packTstrVec cur par vis nbr 0 0
        (tstrSc 1 0 1 M 0 Mb cb f4 (d - 1) d (d + 1) 0 0 0))))))) =
      packTstrVec cur par vis nbr 0 0 (tstrSc 1 0 1 0 0 0 0 f4 0 0 0 0 0 0) := by
  have h1nn : (0 : ℝ) ≤ 1 := by norm_num
  have h3a : (tstrW1_3 n).eval (packTstrVec cur par vis nbr 0 0
      (tstrSc 1 0 1 M 0 Mb cb f4 (d - 1) d (d + 1) 0 0 0)) =
      packTstrVec cur par vis nbr 0 0
        (tstrSc 1 0 1 M (d + 1) d (d - 1) f4 (-d) (-(d + 1)) (cb + 1) cb (cb - 1) 0) := by
    rw [BilinProj.eval_eq]
    simp only [tstrW1_3, LinearMap.zero_apply, LinearMap.coe_mk, AddHom.coe_mk,
      tstrCur_pack, tstrPar_pack, tstrVis_pack, tstrNbr_pack, tstrScAt_pack,
      Matrix.cons_val_zero, Matrix.cons_val, packTstrVec_add, tstrSc_add, zero_add, add_zero,
      sub_eq_add_neg]
  rw [h3a, reluVec_packTstrVec, reluVec_tstrSc, reluVec_of_nonneg hcur, reluVec_of_nonneg hpar,
    reluVec_of_nonneg hvis, reluVec_of_nonneg hnbr, reluVec_zero_eq,
    relu_of_nonneg h1nn, relu_of_nonneg le_rfl, relu_of_nonneg hf4]
  simp only [tstrW2_3, BilinProj.eval_ofLinear, LinearMap.coe_mk, AddHom.coe_mk,
    tstrCur_pack, tstrPar_pack, tstrVis_pack, tstrNbr_pack, tstrScAt_pack,
    Matrix.cons_val_zero, Matrix.cons_val]
  rw [BilinProj.eval_eq (f := tstrW1_4 n)]
  simp only [tstrW1_4, LinearMap.mk₂_apply, LinearMap.coe_mk, AddHom.coe_mk,
    tstrCur_pack, tstrPar_pack, tstrVis_pack, tstrNbr_pack, tstrScAt_pack,
    Matrix.cons_val_zero, Matrix.cons_val, packTstrVec_add, tstrSc_add, zero_add, add_zero]
  rw [reluVec_packTstrVec, reluVec_tstrSc, reluVec_of_nonneg hcur, reluVec_of_nonneg hpar,
    reluVec_of_nonneg hvis, reluVec_of_nonneg hnbr, reluVec_zero_eq,
    relu_of_nonneg h1nn, relu_of_nonneg le_rfl, relu_of_nonneg hf4,
    BilinProj.eval_eq (f := tstrW2_4 n)]
  simp only [tstrW2_4, LinearMap.mk₂_apply, LinearMap.coe_mk, AddHom.coe_mk,
    tstrCur_pack, tstrPar_pack, tstrVis_pack, tstrNbr_pack, tstrScAt_pack,
    Matrix.cons_val_zero, Matrix.cons_val, packTstrVec_add, tstrSc_add, zero_add, add_zero,
    one_mul, neg_add_cancel]

/-- Combined Layer 3 + Layer 4 action on a **backtrack** (`f1 = 0`): for integer Strahler inputs
`s, M_u, c_u : ℕ` with `c_u ≤ 1`, computes `strahlerStep (M_u, c_u) s` in `(M, c)`. -/
private theorem tstrLayers34_backtrack {n : ℕ} (cur par vis nbr : Fin n → ℝ)
    (hcur : ∀ i, 0 ≤ cur i) (hpar : ∀ i, 0 ≤ par i) (hvis : ∀ i, 0 ≤ vis i)
    (hnbr : ∀ i, 0 ≤ nbr i) (s Mu cu : ℕ) (hcu : cu ≤ 1) (f4 : ℝ) (hf4 : 0 ≤ f4) :
    let d : ℝ := (s : ℝ) - (Mu : ℝ)
    (tstrW2_4 n).eval (reluVec ((tstrW1_4 n).eval ((tstrW2_3 n).eval (reluVec ((tstrW1_3 n).eval
      (packTstrVec cur par vis nbr 0 0
        (tstrSc 0 0 1 (s : ℝ) 0 (Mu : ℝ) (cu : ℝ) f4 (d - 1) d (d + 1) 0 0 0))))))) =
      packTstrVec cur par vis nbr 0 0
        (tstrSc 0 0 1 ((strahlerStep (Mu, cu) s).1 : ℝ) ((strahlerStep (Mu, cu) s).2 : ℝ)
          0 0 f4 0 0 0 0 0 0) := by
  dsimp only
  set z : ℤ := (s : ℤ) - (Mu : ℤ)
  have hz_cast : (z : ℝ) = (s : ℝ) - (Mu : ℝ) := by simp [z]
  have h1nn : (0 : ℝ) ≤ 1 := by norm_num
  have h3a : (tstrW1_3 n).eval (packTstrVec cur par vis nbr 0 0
      (tstrSc 0 0 1 (s : ℝ) 0 (Mu : ℝ) (cu : ℝ) f4
        ((s : ℝ) - (Mu : ℝ) - 1) ((s : ℝ) - (Mu : ℝ)) ((s : ℝ) - (Mu : ℝ) + 1) 0 0 0)) =
      packTstrVec cur par vis nbr 0 0
        (tstrSc 0 0 1 (s : ℝ) ((z : ℝ) + 1) (z : ℝ) ((z : ℝ) - 1) f4
          (-(z : ℝ)) (-(z : ℝ) - 1) ((cu : ℝ) + 1) (cu : ℝ) ((cu : ℝ) - 1) 0) := by
    rw [BilinProj.eval_eq]
    simp only [tstrW1_3, LinearMap.zero_apply, LinearMap.coe_mk, AddHom.coe_mk,
      tstrCur_pack, tstrPar_pack, tstrVis_pack, tstrNbr_pack, tstrScAt_pack,
      Matrix.cons_val_zero, Matrix.cons_val, packTstrVec_add, tstrSc_add, zero_add, add_zero]
    congr 1; ext i; fin_cases i <;> simp [hz_cast] <;> ring
  rw [h3a, reluVec_packTstrVec, reluVec_tstrSc, reluVec_of_nonneg hcur, reluVec_of_nonneg hpar,
    reluVec_of_nonneg hvis, reluVec_of_nonneg hnbr, reluVec_zero_eq,
    relu_of_nonneg h1nn, relu_of_nonneg le_rfl, relu_of_nonneg hf4,
    relu_of_nonneg (Nat.cast_nonneg s), relu_of_nonneg (Nat.cast_nonneg cu)]
  simp only [tstrW2_3, BilinProj.eval_ofLinear, LinearMap.coe_mk, AddHom.coe_mk,
    tstrCur_pack, tstrPar_pack, tstrVis_pack, tstrNbr_pack, tstrScAt_pack,
    Matrix.cons_val_zero, Matrix.cons_val]
  have hgt_z := relu_int_gt_zero z
  have heq_z := relu_int_eq_zero z
  have hlt_z := relu_int_lt_zero z
  have hgt_c : (cu : ℝ) - relu ((cu : ℝ) - 1) = if 0 < (cu : ℤ) then 1 else 0 := by
    simpa [relu_of_nonneg (Nat.cast_nonneg cu)] using relu_int_gt_zero (cu : ℤ)
  have heq_c : relu ((cu : ℝ) + 1) - 2 * (cu : ℝ) + relu ((cu : ℝ) - 1) =
      if (cu : ℤ) = 0 then 1 else 0 := by
    simpa [relu_of_nonneg (Nat.cast_nonneg cu)] using relu_int_eq_zero (cu : ℤ)
  rw [hgt_z, heq_z, hlt_z, heq_c, hgt_c, BilinProj.eval_eq (f := tstrW1_4 n)]
  simp only [tstrW1_4, LinearMap.mk₂_apply, LinearMap.coe_mk, AddHom.coe_mk,
    tstrCur_pack, tstrPar_pack, tstrVis_pack, tstrNbr_pack, tstrScAt_pack,
    Matrix.cons_val_zero, Matrix.cons_val, packTstrVec_add, tstrSc_add, zero_add, add_zero]
  rw [reluVec_packTstrVec, reluVec_tstrSc, reluVec_of_nonneg hcur, reluVec_of_nonneg hpar,
    reluVec_of_nonneg hvis, reluVec_of_nonneg hnbr, reluVec_zero_eq,
    relu_of_nonneg h1nn, relu_of_nonneg le_rfl, relu_of_nonneg hf4,
    BilinProj.eval_eq (f := tstrW2_4 n)]
  simp only [tstrW2_4, LinearMap.mk₂_apply, LinearMap.coe_mk, AddHom.coe_mk,
    tstrCur_pack, tstrPar_pack, tstrVis_pack, tstrNbr_pack, tstrScAt_pack,
    Matrix.cons_val_zero, Matrix.cons_val, packTstrVec_add, tstrSc_add, zero_add, add_zero,
    zero_mul, neg_zero]
  have hM_eq : relu ((if z = 0 then (1 : ℝ) else 0) * (if 0 < (cu : ℤ) then 1 else 0) +
      ((s : ℝ) + relu (-(z : ℝ)))) = ((strahlerStep (Mu, cu) s).1 : ℝ) := by
    rw [strahlerStep_eq]; dsimp only
    rcases lt_trichotomy s Mu with hlt | rfl | hgt
    · have hne : z ≠ 0 := by dsimp [z]; omega
      have hnn : 0 ≤ -(z : ℝ) := by
        rw [hz_cast]; have hR : (s : ℝ) < (Mu : ℝ) := Nat.cast_lt.mpr hlt; linarith
      rw [ite_eq_right hne, zero_mul, zero_add, relu_of_nonneg hnn, hz_cast, ite_eq_left hlt]
      have hsimp : (s : ℝ) + -((s : ℝ) - (Mu : ℝ)) = (Mu : ℝ) := by ring
      rw [hsimp, relu_of_nonneg (Nat.cast_nonneg Mu)]
    · have hz0 : z = 0 := by simp [z]
      simp only [hz0, lt_irrefl, ↓reduceIte, one_mul, Int.cast_zero, neg_zero,
        relu_of_nonneg le_rfl, add_zero]
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcu with rfl | rfl
      · simp [relu_of_nonneg (Nat.cast_nonneg s)]
      · simp only [Nat.cast_one, zero_lt_one, ↓reduceIte, le_rfl, Nat.cast_add]
        rw [add_comm, relu_of_nonneg (by positivity)]
    · have hne : z ≠ 0 := by dsimp [z]; omega
      have hnp : -(z : ℝ) ≤ 0 := by
        rw [hz_cast]; have hR : (Mu : ℝ) < (s : ℝ) := Nat.cast_lt.mpr hgt; linarith
      rw [ite_eq_right hne, zero_mul, zero_add, relu_of_nonpos hnp, add_zero,
        ite_eq_right (not_lt.mpr hgt.le), ite_eq_right (ne_of_gt hgt),
        relu_of_nonneg (Nat.cast_nonneg s)]
  have hC_eq : relu (((if z = 0 then (1 : ℝ) else 0) * (if (cu : ℤ) = 0 then 1 else 0) +
      (if z < 0 then 1 else 0) * (cu : ℝ)) + if 0 < z then 1 else 0) =
      ((strahlerStep (Mu, cu) s).2 : ℝ) := by
    rw [strahlerStep_eq]; dsimp only
    rcases lt_trichotomy s Mu with hlt | rfl | hgt
    · have hz_neg : z < 0 := by dsimp [z]; omega
      have hne : z ≠ 0 := by omega
      have hng : ¬ (0 < z) := by omega
      simp [hlt, hz_neg, hne, hng, relu_of_nonneg (Nat.cast_nonneg cu)]
    · have hz0 : z = 0 := by simp [z]
      simp only [hz0, lt_irrefl, ↓reduceIte, one_mul, zero_mul, add_zero]
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcu with rfl | rfl <;>
        simp [relu_of_nonneg h1nn, relu_of_nonneg le_rfl]
    · have hz_pos : 0 < z := by dsimp [z]; omega
      have hne : z ≠ 0 := by omega
      have hnl : ¬ (z < 0) := by omega
      simp [hz_pos, hne, hnl, not_lt.mpr hgt.le, ne_of_gt hgt, relu_of_nonneg h1nn]
  rw [hM_eq, hC_eq]

private theorem tstrEncodeState_nonneg {n : ℕ} (T : SimpleGraph (Fin n)) [DecidableRel T.Adj]
    (r : Fin n) (t : ℕ) :
    let v := tstrEncodeState T r t
    (∀ i, 0 ≤ tstrCur v i) ∧ (∀ i, 0 ≤ tstrPar v i) ∧ (∀ i, 0 ≤ tstrVis v i) ∧
    (∀ i, 0 ≤ tstrNbr v i) ∧ 0 ≤ tstrFlg3 v ∧ 0 ≤ tstrM v ∧ 0 ≤ tstrC v ∧
    0 ≤ tstrMbuf v ∧ 0 ≤ tstrCbuf v ∧ 0 ≤ tstrFlg4 v := by
  unfold tstrEncodeState
  simp only [tstrCur_pack, tstrPar_pack, tstrVis_pack, tstrNbr_pack, tstrScAt_pack,
    Matrix.cons_val]
  refine ⟨optOneHot_nonneg _, ?_, ?_, ?_, by norm_num, Nat.cast_nonneg _, Nat.cast_nonneg _,
    le_rfl, le_rfl, Nat.cast_nonneg _⟩
  · cases (dfsRun (SimpleDigraph.ofSimpleGraph T) r t).cur with
    | none => intro _; exact le_rfl
    | some u => exact optOneHot_nonneg _
  · intro j; split_ifs <;> norm_num
  · cases (dfsRun (SimpleDigraph.ofSimpleGraph T) r t).cur with
    | none => intro _; exact le_rfl
    | some u => exact (SimpleDigraph.ofSimpleGraph T).adjRow_nonneg u

/-- Main step-by-step induction for Theorem `thm:cottreestrahler`: on any `n`-vertex rooted tree
`(T, hT, r)`, for every `0 ≤ t ≤ 2n - 1`, the `t`-th CoT token generated by `tstrDecoder n` equals
`tstrEncodeState T r t`. -/
theorem tstrDecoder_cotOutput_eq {n : ℕ} (T : SimpleGraph (Fin n)) [DecidableRel T.Adj]
    (hT : T.IsTree) (r : Fin n) :
    ∀ t ≤ 2 * n - 1,
      (tstrDecoder n).cotOutput (tstrPrompt (SimpleDigraph.ofSimpleGraph T))
        (tstrInitToken T r) t = tstrEncodeState T r t := by
  set G := SimpleDigraph.ofSimpleGraph T
  have hn : 0 < n := Fin.pos r
  have hcorr := dfsStrahlerAt_correct hn T hT r
  intro t
  induction t using Nat.strong_induction_on with
  | ind t ih =>
      intro ht
      cases t with
      | zero => simp [tstrInitToken]
      | succ t =>
          rw [TransformerDecoder.cotOutput_succ, TransformerDecoder.nextToken_eq,
            TransformerDecoder.evalSeq_four]
          change (tstrLayer4 n).evalSeq ((tstrLayer3 n).evalSeq ((tstrLayer2 n).evalSeq
            ((tstrLayer1 n).evalSeq _))) _ = tstrEncodeState T r (t + 1)
          set ctx := (tstrDecoder n).cotTokens (tstrPrompt G) (tstrInitToken T r) t
          have hlen : ctx.length = n + 1 + t + 1 := by
            simp [ctx, TransformerDecoder.cotTokens_length, tstrPrompt_length]
          have hpos : 0 < ctx.length := by omega
          set seq0 : Fin ctx.length → Fin (tstrDim n) → ℝ := fun idx ↦ ctx[idx.val]
          have hseq0_0 : seq0 ⟨0, hpos⟩ = tstrSentinel n := by
            simp only [seq0, ctx]
            rw [TransformerDecoder.cotTokens_getElem_prompt _ _ _ _ _
              (by rw [tstrPrompt_length]; omega)]
            rfl
          have hseq0_node : ∀ i : Fin n, seq0 ⟨i.val + 1, by omega⟩ = tstrNodeToken G i := by
            intro i
            simp only [seq0, ctx]
            rw [TransformerDecoder.cotTokens_getElem_prompt _ _ _ _ _
              (by rw [tstrPrompt_length]; omega)]
            exact tstrPrompt_getElem_succ G i
          have hseq0_cot : ∀ k : ℕ, (hk : k ≤ t) →
              seq0 ⟨n + 1 + k, by omega⟩ = tstrEncodeState T r k := by
            intro k hk
            simp only [seq0, ctx]
            have hidx : (tstrPrompt G).length + k = n + 1 + k := by rw [tstrPrompt_length]
            have hget := TransformerDecoder.cotTokens_getElem_cot
              (tstrDecoder n) (tstrPrompt G) (tstrInitToken T r) t k hk
            rw [← ih k (Nat.lt_succ_of_le hk) (by omega)]
            simpa [hidx] using hget
          set seq1 := (tstrLayer1 n).evalSeq seq0
          have hseq1_pres : ∀ idx : Fin ctx.length,
              tstrCur (seq1 idx) = tstrCur (seq0 idx) ∧
              tstrPar (seq1 idx) = tstrPar (seq0 idx) ∧
              tstrVis (seq1 idx) = tstrVis (seq0 idx) ∧
              tstrNbr (seq1 idx) = tstrNbr (seq0 idx) ∧
              tstrM (seq1 idx) = tstrM (seq0 idx) ∧
              tstrC (seq1 idx) = tstrC (seq0 idx) ∧
              tstrFlg4 (seq1 idx) = tstrFlg4 (seq0 idx) := by
            intro idx
            by_cases h0 : idx.val = 0
            · have hidx0 : idx = ⟨0, hpos⟩ := Fin.ext h0
              subst hidx0
              have htok : seq0 ⟨0, hpos⟩ =
                  packTstrVec 0 0 0 0 0 0 (tstrSc 0 0 0 0 0 0 0 0 0 0 0 0 0 0) := by
                rw [tstrSc_zero, packTstrVec_zero]; exact hseq0_0
              have hev := tstrLayer1_evalSeq_pack seq0 ⟨0, hpos⟩ 0 0 0 0 0 0
                0 0 0 0 0 0 0 0 0 0 0 0 0 0 htok
                (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)
                le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl
              dsimp only [seq1]; rw [hev, htok]; simp
            · by_cases hnode : idx.val < n + 1
              · set j : Fin n := ⟨idx.val - 1, by omega⟩
                have hj_eq : idx = ⟨j.val + 1, by omega⟩ := Fin.ext (by dsimp [j]; omega)
                have htok : seq0 idx = packTstrVec (oneHot j) 0 0 (G.adjRow j) 0 0
                    (tstrSc (-1) (-1) 0 0 0 0 0 0 0 0 0 0 0 0) := by
                  rw [hj_eq, hseq0_node j]; rfl
                have hev := tstrLayer1_evalSeq_pack seq0 idx
                  (oneHot j) 0 0 (G.adjRow j) 0 0 (-1) (-1) 0 0 0 0 0 0 0 0 0 0 0 0 htok
                  (oneHot_nonneg j) (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) (G.adjRow_nonneg j)
                  le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl
                dsimp only [seq1]; rw [hev, htok]; simp
              · set k : ℕ := idx.val - (n + 1)
                have hk : k ≤ t := by omega
                have hk_eq : idx = ⟨n + 1 + k, by omega⟩ := Fin.ext (by dsimp [k]; omega)
                have htok : seq0 idx = tstrEncodeState T r k := by rw [hk_eq, hseq0_cot k hk]
                obtain ⟨h1, h2, h3, h4, _, _, _, _, _, _⟩ := tstrEncodeState_nonneg T r k
                have hev := tstrLayer1_evalSeq_pack seq0 idx
                  (optOneHot (dfsRun G r k).cur)
                  (match (dfsRun G r k).cur with
                    | some u => optOneHot ((dfsRun G r k).par u) | none => 0)
                  (fun j ↦ if (dfsRun G r k).vis j then 1 else 0)
                  (match (dfsRun G r k).cur with | some u => G.adjRow u | none => 0)
                  0 0 ((dfsRun G r k).lastMove : ℝ)
                  (if (dfsRun G r k).lastMove = -1 then -1 else 0) 1
                  ((dfsStrahlerAt T r k).1 : ℝ) ((dfsStrahlerAt T r k).2 : ℝ) 0 0
                  ((k + 1 : ℕ) : ℝ) 0 0 0 0 0 0
                  htok
                  (by simpa [tstrEncodeState, G] using h1)
                  (by simpa [tstrEncodeState, G] using h2)
                  (by simpa [tstrEncodeState, G] using h3)
                  (by simpa [tstrEncodeState, G] using h4)
                  (by norm_num) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
                  le_rfl le_rfl (Nat.cast_nonneg _)
                dsimp only [seq1]; rw [hev, htok]
                unfold tstrEncodeState; simp [G]
          set st := dfsRun G r t
          set acc := dfsStrahlerAt T r t
          have hlast_idx : (⟨ctx.length - 1, Nat.sub_lt hpos Nat.one_pos⟩ : Fin ctx.length) =
              ⟨n + 1 + t, by omega⟩ := Fin.ext (by dsimp only; omega)
          have hseq0_last : seq0 ⟨ctx.length - 1, Nat.sub_lt hpos Nat.one_pos⟩ =
              tstrEncodeState T r t := by rw [hlast_idx, hseq0_cot t le_rfl]
          set curV := optOneHot st.cur
          set parV : Fin n → ℝ := match st.cur with | some u => optOneHot (st.par u) | none => 0
          set visV : Fin n → ℝ := fun j ↦ if st.vis j then 1 else 0
          set nbrV : Fin n → ℝ := match st.cur with | some u => G.adjRow u | none => 0
          set γ : ℝ := ∑ j : Fin n, (1 - visV j) * nbrV j
          have hseq1_last : seq1 ⟨ctx.length - 1, Nat.sub_lt hpos Nat.one_pos⟩ =
              packTstrVec curV parV visV nbrV 0 curV
                (tstrSc (relu γ - relu (γ - 1)) 0 1 (acc.1 : ℝ) (acc.2 : ℝ) 0 0
                  ((t + 1 : ℕ) : ℝ) 0 0 0 0 0 0) := by
            obtain ⟨h1, h2, h3, h4, _, _, _, _, _, _⟩ := tstrEncodeState_nonneg T r t
            exact tstrLayer1_evalSeq_pack seq0 ⟨ctx.length - 1, Nat.sub_lt hpos Nat.one_pos⟩
              curV parV visV nbrV 0 0 (st.lastMove : ℝ) (if st.lastMove = -1 then -1 else 0) 1
              (acc.1 : ℝ) (acc.2 : ℝ) 0 0 ((t + 1 : ℕ) : ℝ) 0 0 0 0 0 0 hseq0_last
              (by simpa [tstrEncodeState, G] using h1)
              (by simpa [tstrEncodeState, G] using h2)
              (by simpa [tstrEncodeState, G] using h3)
              (by simpa [tstrEncodeState, G] using h4)
              (by norm_num) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
              le_rfl le_rfl (Nat.cast_nonneg _)
          rw [tstrLayer4, DecoderLayer.evalSeq_trivialAttn, tstrLayer3,
            DecoderLayer.evalSeq_trivialAttn]
          have hL2_eq :
              (tstrLayer2 n).evalSeq seq1 ⟨ctx.length - 1, Nat.sub_lt hpos Nat.one_pos⟩ =
                (tstrLayer2 n).eval hpos seq1 := by
            rw [DecoderLayer.evalSeq_eq]
            have hcast : ∀ (m₁ m₂ : ℕ) (hm : m₁ = m₂) (h1 : 0 < m₁) (h2 : 0 < m₂)
                (s₁ : Fin m₁ → Fin (tstrDim n) → ℝ) (s₂ : Fin m₂ → Fin (tstrDim n) → ℝ),
                (∀ i : Fin m₁, s₁ i = s₂ ⟨i.val, by omega⟩) →
                (tstrLayer2 n).eval h1 s₁ = (tstrLayer2 n).eval h2 s₂ := by
              rintro m₁ _ rfl h1 h2 s₁ s₂ hs
              have hfun : s₁ = s₂ := funext hs; rw [hfun]
            exact hcast _ _ (by dsimp only; omega) _ _ _ _ fun i ↦ rfl
          rw [hL2_eq, DecoderLayer.eval_eq, tstrLayer2_attnOut_eq]
          obtain ⟨stk, closed, hinv, _, _⟩ := dfsRun_stackInv G r t
          have hcur_ne : st.cur ≠ none := hcorr.1 t (by omega)
          cases hcur : st.cur with
          | none => exact (hcur_ne hcur).elim
          | some u =>
              have hcurV : curV = oneHot u := by simp [curV, hcur]
              have hparV : parV = optOneHot (st.par u) := by simp [parV, hcur]
              have hnbrV : nbrV = G.adjRow u := by simp [nbrV, hcur]
              have hvisV_nn : ∀ i, 0 ≤ visV i := fun i ↦ by dsimp [visV]; split_ifs <;> norm_num
              have hγ_int : γ = (((Finset.univ.filter fun j : Fin n ↦
                  G.adj u j = true ∧ st.vis j = false).card : ℕ) : ℝ) := by
                simp only [γ, visV, nbrV, hcur, SimpleDigraph.adjRow_apply]
                rw [Finset.card_filter, Nat.cast_sum]
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                cases G.adj u j <;> cases st.vis j <;> norm_num
              have hf4_succ : ((t + 1 : ℕ) : ℝ) + 1 = ((t + 1 + 1 : ℕ) : ℝ) := by push_cast; ring
              have hacc_c_le : acc.2 ≤ 1 := (hcorr.2.2.2 t (by omega)).1
              have hacc_c_not2 : ¬ (2 ≤ (dfsStrahlerAt T r t).2) := by
                dsimp only [acc] at hacc_c_le; omega
              have hacc_c_relu : relu ((acc.2 : ℝ) - 1) = 0 := by
                have hle : (acc.2 : ℝ) ≤ 1 := by exact_mod_cast hacc_c_le
                exact relu_of_nonpos (by linarith)
              have hB_of_sc0 :
                  (∀ idx : Fin ctx.length, dotProduct ((tstrHeadB n).K.mulVec (seq1 idx))
                    ((tstrHeadB n).Q.eval (seq1 ⟨ctx.length - 1, Nat.sub_lt hpos Nat.one_pos⟩)) =
                    0) → (tstrHeadB n).eval hpos seq1 = 0 := fun hsc0 ↦ by
                rw [AttentionHead.eval_eq]
                have harg : uhaArgmax hpos (fun idx ↦
                    dotProduct ((tstrHeadB n).K.mulVec (seq1 idx))
                      ((tstrHeadB n).Q.eval (seq1 ⟨ctx.length - 1, Nat.sub_lt hpos Nat.one_pos⟩))) =
                    ⟨0, hpos⟩ := by
                  rw [uhaArgmax_eq_iff]
                  exact ⟨fun idx ↦ by rw [hsc0 idx, hsc0 ⟨0, hpos⟩],
                    fun idx hi ↦ absurd hi (by simp [Fin.lt_def])⟩
                rw [harg]
                have hp := hseq1_pres ⟨0, hpos⟩
                rw [hseq0_0, tstrSentinel, ← packTstrVec_zero] at hp
                simp only [tstrHeadB, linToMatrix_mulVec, LinearMap.coe_mk, AddHom.coe_mk,
                  hp.1, hp.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.1, tstrCur_pack,
                  tstrPar_pack, tstrNbr_pack, tstrScAt_pack, Pi.zero_apply, neg_zero]
                rw [tstrSc_zero, packTstrVec_zero]
              cases hnext : nextUnvisitedNeighbor G st.vis u with
              | some j =>
                  -- TRAVERSE step
                  obtain ⟨hadj_uj, hj_unvis, hj_min⟩ :=
                    (nextUnvisitedNeighbor_eq_some_iff G st.vis u j).mp hnext
                  have hγ_pos : 1 ≤ γ := by
                    rw [hγ_int]
                    have hj_mem : j ∈ Finset.univ.filter (fun x : Fin n ↦
                        G.adj u x = true ∧ st.vis x = false) := by
                      simp [hadj_uj, hj_unvis]
                    exact_mod_cast Finset.one_le_card.mpr ⟨j, hj_mem⟩
                  have hflg1 : relu γ - relu (γ - 1) = 1 := by
                    rw [relu_of_nonneg (by linarith), relu_of_nonneg (by linarith)]; ring
                  have hlast1 : seq1 ⟨ctx.length - 1, Nat.sub_lt hpos Nat.one_pos⟩ =
                      packTstrVec (oneHot u) parV visV (G.adjRow u) 0 (oneHot u)
                        (tstrSc 1 0 1 (acc.1 : ℝ) (acc.2 : ℝ) 0 0
                          ((t + 1 : ℕ) : ℝ) 0 0 0 0 0 0) := by
                    rw [hseq1_last, hcurV, hnbrV, hflg1]
                  -- Head T picks x_j (index j + 1)
                  have hT_arg : uhaArgmax hpos (fun idx ↦
                      dotProduct ((tstrHeadT n).K.mulVec (seq1 idx))
                        ((tstrHeadT n).Q.eval
                          (seq1 ⟨ctx.length - 1, Nat.sub_lt hpos Nat.one_pos⟩))) =
                      ⟨j.val + 1, by omega⟩ := by
                    rw [uhaArgmax_eq_iff]
                    have hsc : ∀ idx : Fin ctx.length,
                        dotProduct ((tstrHeadT n).K.mulVec (seq1 idx))
                          ((tstrHeadT n).Q.eval
                            (seq1 ⟨ctx.length - 1, Nat.sub_lt hpos Nat.one_pos⟩)) =
                        ∑ x : Fin n, tstrCur (seq0 idx) x *
                          ((1 - visV x) * G.adjRow u x) := fun idx ↦ by
                      rw [tstrHeadT_score, hlast1, (hseq1_pres idx).1]
                      simp
                    have hterm_j : (1 - visV j) * G.adjRow u j = 1 := by
                      simp [visV, hj_unvis, SimpleDigraph.adjRow_apply, hadj_uj]
                    have hsc_j : dotProduct ((tstrHeadT n).K.mulVec (seq1 ⟨j.val + 1, by omega⟩))
                        ((tstrHeadT n).Q.eval
                          (seq1 ⟨ctx.length - 1, Nat.sub_lt hpos Nat.one_pos⟩)) = 1 := by
                      rw [hsc, hseq0_node j]
                      simp only [tstrNodeToken, tstrCur_pack]
                      rw [Finset.sum_eq_single j
                        (fun x _ hxj ↦ by rw [oneHot_apply_ne hxj, zero_mul])
                        (fun h ↦ (h (Finset.mem_univ _)).elim)]
                      simp [hterm_j]
                    have hterm_le1 : ∀ x : Fin n, (1 - visV x) * G.adjRow u x ≤ 1 := fun x ↦ by
                      simp only [visV, SimpleDigraph.adjRow_apply]
                      cases st.vis x <;> cases G.adj u x <;> norm_num
                    have hterm_0 : ∀ x : Fin n, x < j → (1 - visV x) * G.adjRow u x = 0 :=
                      fun x hxj ↦ by
                        have hnot := hj_min x hxj
                        simp only [visV, SimpleDigraph.adjRow_apply]
                        cases ha : G.adj u x <;> cases hv : st.vis x <;>
                          first | exact (hnot ⟨ha, hv⟩).elim | norm_num
                    refine ⟨fun idx ↦ ?_, fun idx hlt ↦ ?_⟩
                    · rw [hsc idx, hsc_j]
                      by_cases h0 : idx.val = 0
                      · rw [show idx = ⟨0, hpos⟩ from Fin.ext h0, hseq0_0]
                        simp [tstrSentinel, tstrCur]
                      · by_cases hnode : idx.val < n + 1
                        · set a : Fin n := ⟨idx.val - 1, by omega⟩
                          rw [show idx = ⟨a.val + 1, by omega⟩ from Fin.ext (by dsimp [a]; omega),
                            hseq0_node a]
                          simp only [tstrNodeToken, tstrCur_pack]
                          rw [Finset.sum_eq_single a
                            (fun x _ hxa ↦ by rw [oneHot_apply_ne hxa, zero_mul])
                            (fun h ↦ (h (Finset.mem_univ _)).elim)]
                          simp [hterm_le1 a]
                        · set k : ℕ := idx.val - (n + 1)
                          rw [show idx = ⟨n + 1 + k, by omega⟩ from Fin.ext (by dsimp [k]; omega),
                            hseq0_cot k (by omega)]
                          simp only [tstrEncodeState, tstrCur_pack]
                          cases hkc : (dfsRun G r k).cur with
                          | none => simp
                          | some w =>
                              simp only [optOneHot_some]
                              rw [Finset.sum_eq_single w
                                (fun x _ hxw ↦ by rw [oneHot_apply_ne hxw, zero_mul])
                                (fun h ↦ (h (Finset.mem_univ _)).elim)]
                              simp [hterm_le1 w]
                    · rw [hsc idx, hsc_j]
                      have hlt' : idx.val < j.val + 1 := hlt
                      by_cases h0 : idx.val = 0
                      · rw [show idx = ⟨0, hpos⟩ from Fin.ext h0, hseq0_0]
                        simp [tstrSentinel, tstrCur]
                      · set a : Fin n := ⟨idx.val - 1, by omega⟩
                        have haj : a < j := Fin.lt_def.mpr (by dsimp [a]; omega)
                        rw [show idx = ⟨a.val + 1, by omega⟩ from Fin.ext (by dsimp [a]; omega),
                          hseq0_node a]
                        simp only [tstrNodeToken, tstrCur_pack]
                        rw [Finset.sum_eq_single a
                          (fun x _ hxa ↦ by rw [oneHot_apply_ne hxa, zero_mul])
                          (fun h ↦ (h (Finset.mem_univ _)).elim)]
                        simp [hterm_0 a haj]
                  have hT_eval : (tstrHeadT n).eval hpos seq1 =
                      packTstrVec (-oneHot j) 0 (oneHot j) 0 (G.adjRow j) 0 0 := by
                    rw [AttentionHead.eval_eq, hT_arg]
                    have hp := hseq1_pres ⟨j.val + 1, by omega⟩
                    rw [hseq0_node j] at hp
                    simp [tstrHeadT, linToMatrix_mulVec, hp.1, hp.2.1, hp.2.2.2.1, tstrNodeToken]
                  have hB_eval : (tstrHeadB n).eval hpos seq1 = 0 :=
                    hB_of_sc0 fun idx ↦ by rw [tstrHeadB_score, hlast1]; simp
                  rw [hT_eval, hB_eval, add_zero, hlast1, packTstrVec_add]
                  simp only [zero_add, add_zero]
                  rw [tstrLayer2_ffn_pack]
                  have hju : j ≠ u := fun h ↦ by
                    subst h; exact Bool.false_ne_true (G.loopless j ▸ hadj_uj)
                  have hcur_eq : reluVec (-(-oneHot j + oneHot u)) = oneHot j :=
                    reluVec_neg_add_oneHot hju
                  have hvis_eq : reluVec (oneHot j + visV) =
                      fun i ↦ if Function.update st.vis j true i then 1 else 0 := by
                    ext i
                    simp only [reluVec_apply, Pi.add_apply, visV]
                    by_cases hij : i = j
                    · subst hij
                      simp only [oneHot_apply_self, hj_unvis, Bool.false_eq_true, ↓reduceIte,
                        add_zero, Function.update_self]
                      exact relu_of_nonneg (by norm_num)
                    · rw [oneHot_apply_ne hij, zero_add, Function.update_of_ne hij]
                      cases st.vis i
                      · simp only [Bool.false_eq_true, ↓reduceIte]; exact relu_of_nonneg le_rfl
                      · simp only [↓reduceIte]; exact relu_of_nonneg (by norm_num)
                  have hnbr_eq : reluVec (G.adjRow j) = G.adjRow j :=
                    reluVec_of_nonneg (G.adjRow_nonneg j)
                  have hpar_eq : relu 1 • (reluVec (oneHot u) - reluVec (-parV)) + reluVec (-parV) =
                      oneHot u := by
                    rw [relu_of_nonneg (by norm_num), one_smul, reluVec_of_nonneg (oneHot_nonneg u),
                      sub_add_cancel]
                  rw [hcur_eq, hpar_eq, hvis_eq, hnbr_eq,
                    relu_of_nonneg (show (0 : ℝ) ≤ 1 by norm_num),
                    relu_of_nonneg (Nat.cast_nonneg (α := ℝ) acc.1),
                    relu_of_nonneg le_rfl, hacc_c_relu, add_zero]
                  dsimp only
                  rw [sub_zero, hf4_succ, relu_of_nonneg (Nat.cast_nonneg (α := ℝ) (t + 1 + 1))]
                  rw [tstrLayers34_traverse (oneHot j) (oneHot u)
                    (fun i ↦ if Function.update st.vis j true i then 1 else 0) (G.adjRow j)
                    (oneHot_nonneg j) (oneHot_nonneg u) (fun i ↦ by split_ifs <;> norm_num)
                    (G.adjRow_nonneg j) (acc.1 : ℝ) 0 0 ((t + 1 + 1 : ℕ) : ℝ) (acc.1 : ℝ)
                    (Nat.cast_nonneg _)]
                  unfold tstrEncodeState
                  have hstep := dfsStep_of_traverse G hcur hnext
                  have hrun : dfsRun G r (t + 1) =
                      ⟨some j, Function.update st.par j (some u),
                        Function.update st.vis j true, 1⟩ := by
                    rw [dfsRun_succ, hstep]
                  have hstr_tr := dfsStrahlerAt_succ_traverse T r hcur hnext
                  simp only [G, hrun, hstr_tr, Function.update_self, optOneHot_some]
                  norm_num
              | none =>
                  -- BACKTRACK step
                  have hno_unvis := (nextUnvisitedNeighbor_eq_none_iff G st.vis u).mp hnext
                  have hγ0 : γ = 0 := by
                    rw [hγ_int]
                    have hemp : Finset.univ.filter (fun x : Fin n ↦
                        G.adj u x = true ∧ st.vis x = false) = ∅ := by
                      rw [Finset.filter_eq_empty_iff]
                      intro x _ ⟨ha, hv⟩
                      have := hno_unvis x ha; rw [hv] at this; simp at this
                    simp [hemp]
                  have hflg1 : relu γ - relu (γ - 1) = 0 := by
                    rw [hγ0, relu_of_nonneg le_rfl, relu_of_nonpos (by norm_num), sub_zero]
                  have hlast1 : seq1 ⟨ctx.length - 1, Nat.sub_lt hpos Nat.one_pos⟩ =
                      packTstrVec (oneHot u) parV visV (G.adjRow u) 0 (oneHot u)
                        (tstrSc 0 0 1 (acc.1 : ℝ) (acc.2 : ℝ) 0 0
                          ((t + 1 : ℕ) : ℝ) 0 0 0 0 0 0) := by
                    rw [hseq1_last, hcurV, hnbrV, hflg1]
                  -- Head T has Q = 0 (all neighbors visited), so picks x_⊥ and outputs 0
                  have hT_eval : (tstrHeadT n).eval hpos seq1 = 0 := by
                    rw [AttentionHead.eval_eq]
                    have harg : uhaArgmax hpos (fun idx ↦
                        dotProduct ((tstrHeadT n).K.mulVec (seq1 idx))
                          ((tstrHeadT n).Q.eval
                            (seq1 ⟨ctx.length - 1, Nat.sub_lt hpos Nat.one_pos⟩))) =
                        ⟨0, hpos⟩ := by
                      rw [uhaArgmax_eq_iff]
                      have hsc0 : ∀ idx : Fin ctx.length,
                          dotProduct ((tstrHeadT n).K.mulVec (seq1 idx))
                            ((tstrHeadT n).Q.eval
                              (seq1 ⟨ctx.length - 1, Nat.sub_lt hpos Nat.one_pos⟩)) = 0 :=
                        fun idx ↦ by
                          rw [tstrHeadT_score, hlast1]
                          simp only [tstrVis_pack, tstrNbr_pack]
                          apply Finset.sum_eq_zero; intro x _
                          by_cases ha : G.adj u x = true
                          · simp [visV, hno_unvis x ha]
                          · have haf : G.adj u x = false := Bool.eq_false_iff.mpr ha
                            simp [SimpleDigraph.adjRow_apply, haf]
                      refine ⟨fun idx ↦ by rw [hsc0 idx, hsc0 ⟨0, hpos⟩],
                        fun idx hi ↦ absurd hi (by simp [Fin.lt_def])⟩
                    rw [harg]
                    have hp := hseq1_pres ⟨0, hpos⟩
                    rw [hseq0_0, tstrSentinel, ← packTstrVec_zero] at hp
                    simp only [tstrHeadT, linToMatrix_mulVec, LinearMap.coe_mk, AddHom.coe_mk,
                      hp.1, hp.2.1, hp.2.2.2.1, tstrCur_pack, tstrPar_pack, tstrNbr_pack,
                      neg_zero]
                    exact packTstrVec_zero
                  cases hpar_u : st.par u with
                  | none =>
                      -- Root backtrack: parV = 0, so Head B picks x_⊥ and outputs 0
                      have hparV0 : parV = 0 := by simp [hparV, hpar_u]
                      have hB_eval : (tstrHeadB n).eval hpos seq1 = 0 :=
                        hB_of_sc0 fun idx ↦ by rw [tstrHeadB_score, hlast1, hparV0]; simp
                      rw [hT_eval, hB_eval, add_zero, zero_add, hlast1, hparV0,
                        tstrLayer2_ffn_pack]
                      have hcur0 : reluVec (-oneHot u) = 0 := by
                        ext i; simp only [reluVec_apply, Pi.neg_apply, Pi.zero_apply]
                        exact relu_of_nonpos (neg_nonpos.mpr (oneHot_nonneg u i))
                      have h0nn : ∀ i : Fin n, (0 : ℝ) ≤ (0 : Fin n → ℝ) i := fun _ ↦ le_rfl
                      rw [hcur0, neg_zero, reluVec_zero_eq, reluVec_of_nonneg hvisV_nn,
                        relu_of_nonneg le_rfl, zero_smul, zero_add,
                        relu_of_nonneg (show (0 : ℝ) ≤ 1 by norm_num),
                        relu_of_nonneg (Nat.cast_nonneg (α := ℝ) acc.1), hacc_c_relu, add_zero,
                        hf4_succ, relu_of_nonneg (Nat.cast_nonneg (α := ℝ) (t + 1 + 1))]
                      have hL34 := tstrLayers34_backtrack (0 : Fin n → ℝ) 0 visV 0
                        h0nn h0nn hvisV_nn h0nn acc.1 0 0 (Nat.zero_le 1)
                        ((t + 1 + 1 : ℕ) : ℝ) (Nat.cast_nonneg _)
                      simp only [Nat.cast_zero] at hL34
                      rw [hL34]
                      unfold tstrEncodeState
                      have hrun : dfsRun G r (t + 1) = ⟨none, st.par, st.vis, 0⟩ := by
                        rw [dfsRun_succ, dfsStep_of_backtrack G hcur hnext, hpar_u]
                      have hstr_bk : dfsStrahlerAt T r (t + 1) = strahlerStep (0, 0) acc.1 := by
                        rw [dfsStrahlerAt_succ_backtrack T r hcur hnext, hpar_u,
                          dfsStrahlerFold_eq, ite_eq_right hacc_c_not2, add_zero]
                      simp only [G, hrun, hstr_bk, optOneHot_none, Int.cast_zero, visV]
                      norm_num
                  | some p =>
                      -- Non-root backtrack to parent `p`
                      have hparV_p : parV = oneHot p := by simp [hparV, hpar_u]
                      have hp_vis : st.vis p = true := (hinv.par_edge u p hpar_u).2
                      have hex_p := dfsRun_visited_appeared G r t p hp_vis
                      set kstar := dfsLastVisit G r t p
                      obtain ⟨hk_le, hk_cur, hk_max⟩ := dfsLastVisit_spec G r t p hex_p
                      have hB_arg : uhaArgmax hpos (fun idx ↦
                          dotProduct ((tstrHeadB n).K.mulVec (seq1 idx))
                            ((tstrHeadB n).Q.eval
                              (seq1 ⟨ctx.length - 1, Nat.sub_lt hpos Nat.one_pos⟩))) =
                          ⟨n + 1 + kstar, by omega⟩ := by
                        rw [uhaArgmax_eq_iff]
                        have hsum_par : ∑ x : Fin n, oneHot p x = 1 := by
                          rw [Finset.sum_eq_single p
                            (fun x _ hxp ↦ oneHot_apply_ne hxp)
                            (fun h ↦ (h (Finset.mem_univ _)).elim)]
                          exact oneHot_apply_self p
                        have hsc : ∀ idx : Fin ctx.length,
                            dotProduct ((tstrHeadB n).K.mulVec (seq1 idx))
                              ((tstrHeadB n).Q.eval
                                (seq1 ⟨ctx.length - 1, Nat.sub_lt hpos Nat.one_pos⟩)) =
                            tstrLam n * tstrCur (seq0 idx) p + tstrFlg4 (seq0 idx) := fun idx ↦ by
                          rw [tstrHeadB_score, hlast1, hparV_p, (hseq1_pres idx).1,
                            (hseq1_pres idx).2.2.2.2.2.2]
                          simp only [tstrScAt_pack, tstrPar_pack, Matrix.cons_val_zero, sub_zero,
                            one_mul, hsum_par, mul_one]
                          rw [Finset.sum_eq_single p
                            (fun x _ hxp ↦ by rw [oneHot_apply_ne hxp, mul_zero])
                            (fun h ↦ (h (Finset.mem_univ _)).elim), oneHot_apply_self, mul_one]
                        have hsc_star :
                            dotProduct ((tstrHeadB n).K.mulVec (seq1 ⟨n + 1 + kstar, by omega⟩))
                              ((tstrHeadB n).Q.eval
                                (seq1 ⟨ctx.length - 1, Nat.sub_lt hpos Nat.one_pos⟩)) =
                            tstrLam n + ((kstar + 1 : ℕ) : ℝ) := by
                          rw [hsc, hseq0_cot kstar hk_le]
                          simp only [tstrEncodeState, tstrCur_pack, tstrScAt_pack, Matrix.cons_val]
                          rw [show (dfsRun (SimpleDigraph.ofSimpleGraph T) r kstar).cur =
                              (dfsRun G r kstar).cur from rfl, hk_cur, optOneHot_some,
                            oneHot_apply_self, mul_one]
                        refine ⟨fun idx ↦ ?_, fun idx hlt ↦ ?_⟩
                        · rw [hsc idx, hsc_star]
                          by_cases h0 : idx.val = 0
                          · have : idx = ⟨0, hpos⟩ := Fin.ext h0
                            rw [this, hseq0_0]
                            simp only [tstrSentinel, tstrCur, tstrScAt, Pi.zero_apply,
                              mul_zero, add_zero, tstrLam]
                            positivity
                          · by_cases hnode : idx.val < n + 1
                            · set a : Fin n := ⟨idx.val - 1, by omega⟩
                              have : idx = ⟨a.val + 1, by omega⟩ := Fin.ext (by dsimp [a]; omega)
                              rw [this, hseq0_node a]
                              simp only [tstrNodeToken, tstrCur_pack, tstrScAt_pack,
                                Matrix.cons_val, add_zero]
                              have hle1 : oneHot a p ≤ 1 := by
                                rw [oneHot_apply]; split_ifs <;> norm_num
                              have hlam_pos : (0 : ℝ) ≤ tstrLam n := by unfold tstrLam; positivity
                              have hk_pos : (0 : ℝ) ≤ ((kstar + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
                              nlinarith
                            · set k : ℕ := idx.val - (n + 1)
                              have hk : k ≤ t := by omega
                              have : idx = ⟨n + 1 + k, by omega⟩ := Fin.ext (by dsimp [k]; omega)
                              rw [this, hseq0_cot k hk]
                              simp only [tstrEncodeState, tstrCur_pack, tstrScAt_pack,
                                Matrix.cons_val]
                              rw [show (dfsRun (SimpleDigraph.ofSimpleGraph T) r k).cur =
                                  (dfsRun G r k).cur from rfl]
                              by_cases hk_eq : (dfsRun G r k).cur = some p
                              · have hkle : k ≤ kstar := hk_max k hk hk_eq
                                have hR : ((k + 1 : ℕ) : ℝ) ≤ ((kstar + 1 : ℕ) : ℝ) := by
                                  exact_mod_cast Nat.succ_le_succ hkle
                                rw [hk_eq, optOneHot_some, oneHot_apply_self, mul_one]; linarith
                              · have hcur0 : optOneHot (dfsRun G r k).cur p = 0 := by
                                  cases hc : (dfsRun G r k).cur with
                                  | none => simp [optOneHot_none]
                                  | some w =>
                                      have hwp : p ≠ w := fun h ↦ hk_eq (by rw [hc, h])
                                      simp [optOneHot_some, oneHot_apply_ne hwp]
                                rw [hcur0, mul_zero, zero_add]
                                have hkR : ((k + 1 : ℕ) : ℝ) ≤ (2 * n + 2 : ℝ) := by
                                  have : k + 1 ≤ 2 * n + 2 := by omega
                                  exact_mod_cast this
                                unfold tstrLam
                                linarith [Nat.cast_nonneg (α := ℝ) (kstar + 1)]
                        · rw [hsc idx, hsc_star]
                          have hlam_pos : (0 : ℝ) ≤ tstrLam n := by unfold tstrLam; positivity
                          by_cases h0 : idx.val = 0
                          · rw [show idx = ⟨0, hpos⟩ from Fin.ext h0, hseq0_0]
                            simp only [tstrSentinel, tstrCur, tstrScAt, Pi.zero_apply,
                              mul_zero, add_zero, tstrLam]
                            positivity
                          · by_cases hnode : idx.val < n + 1
                            · set a : Fin n := ⟨idx.val - 1, by omega⟩
                              have ha_idx : idx = ⟨a.val + 1, by omega⟩ :=
                                Fin.ext (by dsimp [a]; omega)
                              rw [ha_idx, hseq0_node a]
                              simp only [tstrNodeToken, tstrCur_pack, tstrScAt_pack,
                                Matrix.cons_val, add_zero]
                              have hle1 : oneHot a p ≤ 1 := by
                                rw [oneHot_apply]; split_ifs <;> norm_num
                              have hk_pos : (0 : ℝ) < ((kstar + 1 : ℕ) : ℝ) := by positivity
                              nlinarith
                            · set k : ℕ := idx.val - (n + 1)
                              have hk_idx : idx = ⟨n + 1 + k, by omega⟩ :=
                                Fin.ext (by dsimp [k]; omega)
                              rw [hk_idx, hseq0_cot k (by omega)]
                              simp only [tstrEncodeState, tstrCur_pack, tstrScAt_pack,
                                Matrix.cons_val]
                              have hcur_le1 : optOneHot (dfsRun G r k).cur p ≤ 1 := by
                                cases (dfsRun G r k).cur with
                                | none => norm_num
                                | some w =>
                                    rw [optOneHot_some, oneHot_apply]; split_ifs <;> norm_num
                              have hk_ltR : ((k + 1 : ℕ) : ℝ) < ((kstar + 1 : ℕ) : ℝ) := by
                                exact_mod_cast Nat.succ_lt_succ
                                  (show k < kstar by have : idx.val < n + 1 + kstar := hlt; omega)
                              rw [show (dfsRun (SimpleDigraph.ofSimpleGraph T) r k).cur =
                                  (dfsRun G r k).cur from rfl]
                              nlinarith
                      set acc_p := dfsStrahlerAt T r kstar
                      have hp_vis_k : (dfsRun G r kstar).vis p = true := by
                        obtain ⟨stkk, _, hinvk, _, _⟩ := dfsRun_stackInv G r kstar
                        cases stkk with
                        | nil => have := hinvk.head_eq.trans hk_cur; simp at this
                        | cons a _ =>
                            have ha : a = p := Option.some.inj (hinvk.head_eq.trans hk_cur)
                            subst a; exact (hinvk.vis_iff p).mpr (Or.inl (by simp))
                      have hpar_p_eq : (dfsRun G r kstar).par p = st.par p :=
                        (dfsRun_par_stable G r hk_le p hp_vis_k).symm
                      have hB_eval : (tstrHeadB n).eval hpos seq1 =
                          packTstrVec (-oneHot p) (-optOneHot (st.par p)) 0 0 (G.adjRow p) 0
                            (tstrSc 0 0 0 0 0 (acc_p.1 : ℝ) (acc_p.2 : ℝ) 0 0 0 0 0 0 0) := by
                        rw [AttentionHead.eval_eq, hB_arg]
                        have hp := hseq1_pres ⟨n + 1 + kstar, by omega⟩
                        rw [hseq0_cot kstar hk_le] at hp
                        simp only [tstrHeadB, linToMatrix_mulVec, LinearMap.coe_mk, AddHom.coe_mk,
                          hp.1, hp.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.1]
                        simp only [tstrEncodeState, tstrCur_pack, tstrPar_pack, tstrNbr_pack,
                          tstrScAt_pack, Matrix.cons_val]
                        rw [show SimpleDigraph.ofSimpleGraph T = G from rfl, hk_cur, optOneHot_some]
                        dsimp only
                        rw [hpar_p_eq]
                      rw [hT_eval, zero_add, hB_eval, hlast1, hparV_p, packTstrVec_add, tstrSc_add]
                      simp only [zero_add, add_zero]
                      rw [tstrLayer2_ffn_pack]
                      have hup : u ≠ p := fun h ↦ by
                        subst h
                        exact Bool.false_ne_true (G.loopless u ▸ (hinv.par_edge u u hpar_u).1)
                      have hcur_eq : reluVec (-(-oneHot p + oneHot u)) = oneHot p :=
                        reluVec_neg_add_oneHot hup.symm
                      have hpar_eq : relu 0 • (reluVec (oneHot u) -
                            reluVec (-(-optOneHot (st.par p) + oneHot p))) +
                          reluVec (-(-optOneHot (st.par p) + oneHot p)) =
                          optOneHot (st.par p) := by
                        rw [relu_of_nonneg le_rfl, zero_smul, zero_add]
                        cases hpp : st.par p with
                        | none =>
                            ext i
                            simp only [optOneHot_none, Pi.zero_apply, neg_zero, zero_add,
                              reluVec_apply, Pi.neg_apply]
                            exact relu_of_nonpos (neg_nonpos.mpr (oneHot_nonneg p i))
                        | some q =>
                            have hqp : q ≠ p := fun h ↦ by
                              subst h
                              exact Bool.false_ne_true (G.loopless q ▸ (hinv.par_edge q q hpp).1)
                            rw [optOneHot_some]
                            exact reluVec_neg_add_oneHot hqp
                      have hnbr_eq : reluVec (G.adjRow p) = G.adjRow p :=
                        reluVec_of_nonneg (G.adjRow_nonneg p)
                      have haccp_c_le : acc_p.2 ≤ 1 := (hcorr.2.2.2 kstar (by omega)).1
                      rw [hcur_eq, hpar_eq, reluVec_of_nonneg hvisV_nn, hnbr_eq,
                        relu_of_nonneg le_rfl, relu_of_nonneg (show (0 : ℝ) ≤ 1 by norm_num),
                        relu_of_nonneg (Nat.cast_nonneg (α := ℝ) acc.1),
                        relu_of_nonneg (Nat.cast_nonneg (α := ℝ) acc_p.1),
                        relu_of_nonneg (Nat.cast_nonneg (α := ℝ) acc_p.2), hacc_c_relu, add_zero,
                        hf4_succ, relu_of_nonneg (Nat.cast_nonneg (α := ℝ) (t + 1 + 1))]
                      rw [tstrLayers34_backtrack (oneHot p) (optOneHot (st.par p)) visV
                        (G.adjRow p) (oneHot_nonneg p) (optOneHot_nonneg _) hvisV_nn
                        (G.adjRow_nonneg p) acc.1 acc_p.1 acc_p.2 haccp_c_le
                        ((t + 1 + 1 : ℕ) : ℝ) (Nat.cast_nonneg _)]
                      unfold tstrEncodeState
                      have hrun : dfsRun G r (t + 1) = ⟨some p, st.par, st.vis, 0⟩ := by
                        rw [dfsRun_succ, dfsStep_of_backtrack G hcur hnext, hpar_u]
                      have hstr_bk :
                          dfsStrahlerAt T r (t + 1) = strahlerStep (acc_p.1, acc_p.2) acc.1 := by
                        rw [dfsStrahlerAt_succ_backtrack T r hcur hnext, hpar_u,
                          dfsStrahlerFold_eq, ite_eq_right hacc_c_not2, add_zero]
                      simp only [G, hrun, hstr_bk, optOneHot_some, Int.cast_zero, visV]
                      norm_num

/-- Linear projection extracting `(π_M, π_c)` as a 2-vector (with `π_M` in coordinate `0`). -/
def tstrMcLin (n : ℕ) : (Fin (tstrDim n) → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) where
  toFun v i := if i.val = 0 then tstrM v else tstrC v
  map_add' _ _ := by ext i; simp only [Pi.add_apply]; split_ifs <;> rfl
  map_smul' _ _ := by
    ext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> rfl

@[simp]
theorem tstrMcLin_apply (n : ℕ) (v : Fin (tstrDim n) → ℝ) (i : Fin 2) :
    tstrMcLin n v i = if i.val = 0 then tstrM v else tstrC v := by rfl

/-- Theorem `thm:cottreestrahler` (`main.tex:938-1060`): for every `n : ℕ`, a single uniform
four-layer, two-head unique hard-attention Transformer decoder of embedding dimension `6n + 14`
computes the Strahler number `treeStrahler T r` of every finite rooted `n`-vertex tree `(T, hT, r)`
during DFS in exactly `2n - 1` chain-of-thought steps, writing `(dfsStrahlerAt T r t)` into
`(π_M(y_t), π_c(y_t))` at every step `1 ≤ t ≤ 2n - 1` and `(treeStrahler T r : ℝ)` into
`π_M(y_{2n - 1})`. -/
theorem thm_cottreestrahler (n : ℕ) :
    ∃ dec : TransformerDecoder (tstrDim n) 4 2,
      RealizesViaCoT dec
        (fun inp : Σ T : SimpleGraph (Fin n), DecidableRel T.Adj × Fin n ↦ inp.1.IsTree)
        (fun inp ↦ let _ := inp.2.1; tstrPrompt (SimpleDigraph.ofSimpleGraph inp.1))
        (fun inp ↦ let _ := inp.2.1; tstrInitToken inp.1 inp.2.2)
        (fun _ ↦ 2 * n - 1)
        (fun inp t ↦ let _ := inp.2.1; dfsStrahlerAt inp.1 inp.2.2 t)
        (tstrMcLin n)
        (fun acc i ↦ if i.val = 0 then (acc.1 : ℝ) else (acc.2 : ℝ)) ∧
      ∀ (T : SimpleGraph (Fin n)) [DecidableRel T.Adj], T.IsTree → ∀ (r : Fin n),
        tstrM (dec.cotOutput (tstrPrompt (SimpleDigraph.ofSimpleGraph T))
          (tstrInitToken T r) (2 * n - 1)) = (treeStrahler T r : ℝ) := by
  refine ⟨tstrDecoder n, ?_, ?_⟩
  · rw [realizesViaCoT_iff]
    intro inp hT t _ ht
    rw [@tstrDecoder_cotOutput_eq n inp.1 inp.2.1 hT inp.2.2 t ht]
    ext i
    simp [tstrMcLin_apply, tstrEncodeState]
  · intro T _ hT r
    rw [tstrDecoder_cotOutput_eq T hT r (2 * n - 1) le_rfl]
    simp only [tstrEncodeState, tstrScAt_pack, Matrix.cons_val]
    have hcorr := dfsStrahlerAt_correct (Fin.pos r) T hT r
    exact_mod_cast hcorr.2.2.1

end Papers.arxiv_2608_11716
