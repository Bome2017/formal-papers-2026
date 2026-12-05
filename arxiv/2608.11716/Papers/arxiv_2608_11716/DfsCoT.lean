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

public import Papers.arxiv_2608_11716.DfsDyn

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# CoT Realization of Depth-First Traversal (`thm:cotdfs`)

This module formalizes Theorem `thm:cotdfs` (`main.tex:568-570`, `778-812`) from
*Chain-of-Thought Shows the Path to a Tree: Realizing Branching Complexity* (`arXiv:2608.11716`):
a uniform two-layer, two-head unique hard-attention Transformer decoder of embedding dimension
`6n + 3` simulates DFS on any `n`-vertex simple directed graph in `2 |R(G, s)| - 1 ≤ 2n - 1`
(`O(|V| + |E|)`) chain-of-thought steps.

## Main definitions

* `Papers.arxiv_2608_11716.dfsPrompt`, `dfsInitToken`, `dfsEncodeState`: input/state encoding
  in `ℝ^{6n + 3}`.
* `Papers.arxiv_2608_11716.dfsDecoder`: explicit uniform two-layer, two-head Transformer decoder
  in `ℝ^{6n + 3}`.

## Main results

* `Papers.arxiv_2608_11716.dfsDecoder_cotOutput_eq`: exact step-by-step agreement between the
  generated CoT tokens `y_t` and `dfsEncodeState G (dfsRun G s t)` for all `t`.
* `Papers.arxiv_2608_11716.thm_cotdfs`: Theorem `thm:cotdfs` (`RealizesViaCoT` witness).
-/

public section

namespace Papers.arxiv_2608_11716

/-! ### Section 1: Embedding Layout (`d = 6n + 3`) and Block Helpers -/

/-- Embedding dimension `d = 6n + 3` for the DFS decoder (`main.tex:785`). -/
def dfsDim (n : ℕ) : ℕ := 6 * n + 3

/-- Block selector `π_cur`. -/
def dfsCur {n : ℕ} (v : Fin (dfsDim n) → ℝ) : Fin n → ℝ :=
  fun i ↦ v ⟨i.val, by unfold dfsDim; omega⟩
/-- Block selector `π_par`. -/
def dfsPar {n : ℕ} (v : Fin (dfsDim n) → ℝ) : Fin n → ℝ :=
  fun i ↦ v ⟨n + i.val, by unfold dfsDim; omega⟩
/-- Block selector `π_vis`. -/
def dfsVis {n : ℕ} (v : Fin (dfsDim n) → ℝ) : Fin n → ℝ :=
  fun i ↦ v ⟨2 * n + i.val, by unfold dfsDim; omega⟩
/-- Block selector `π_nbr`. -/
def dfsNbr {n : ℕ} (v : Fin (dfsDim n) → ℝ) : Fin n → ℝ :=
  fun i ↦ v ⟨3 * n + i.val, by unfold dfsDim; omega⟩
/-- Block selector `π_tmp`. -/
def dfsTmp {n : ℕ} (v : Fin (dfsDim n) → ℝ) : Fin n → ℝ :=
  fun i ↦ v ⟨4 * n + i.val, by unfold dfsDim; omega⟩
/-- Block selector `π_buf`. -/
def dfsBuf {n : ℕ} (v : Fin (dfsDim n) → ℝ) : Fin n → ℝ :=
  fun i ↦ v ⟨5 * n + i.val, by unfold dfsDim; omega⟩
/-- Scalar selector `π_{flg_1}`. -/
def dfsFlg1 {n : ℕ} (v : Fin (dfsDim n) → ℝ) : ℝ := v ⟨6 * n, by unfold dfsDim; omega⟩
/-- Scalar selector `π_{flg_2}`. -/
def dfsFlg2 {n : ℕ} (v : Fin (dfsDim n) → ℝ) : ℝ := v ⟨6 * n + 1, by unfold dfsDim; omega⟩
/-- Scalar selector `π_{flg_3}`. -/
def dfsFlg3 {n : ℕ} (v : Fin (dfsDim n) → ℝ) : ℝ := v ⟨6 * n + 2, by unfold dfsDim; omega⟩

@[simp] theorem dfsCur_zero {n : ℕ} : dfsCur (0 : Fin (dfsDim n) → ℝ) = 0 := by rfl
@[simp] theorem dfsPar_zero {n : ℕ} : dfsPar (0 : Fin (dfsDim n) → ℝ) = 0 := by rfl
@[simp] theorem dfsVis_zero {n : ℕ} : dfsVis (0 : Fin (dfsDim n) → ℝ) = 0 := by rfl
@[simp] theorem dfsNbr_zero {n : ℕ} : dfsNbr (0 : Fin (dfsDim n) → ℝ) = 0 := by rfl
@[simp] theorem dfsTmp_zero {n : ℕ} : dfsTmp (0 : Fin (dfsDim n) → ℝ) = 0 := by rfl
@[simp] theorem dfsBuf_zero {n : ℕ} : dfsBuf (0 : Fin (dfsDim n) → ℝ) = 0 := by rfl
@[simp] theorem dfsFlg1_zero {n : ℕ} : dfsFlg1 (0 : Fin (dfsDim n) → ℝ) = 0 := by rfl
@[simp] theorem dfsFlg2_zero {n : ℕ} : dfsFlg2 (0 : Fin (dfsDim n) → ℝ) = 0 := by rfl
@[simp] theorem dfsFlg3_zero {n : ℕ} : dfsFlg3 (0 : Fin (dfsDim n) → ℝ) = 0 := by rfl

@[simp] theorem dfsCur_add {n : ℕ} (x y : Fin (dfsDim n) → ℝ) :
    dfsCur (x + y) = dfsCur x + dfsCur y := by rfl
@[simp] theorem dfsCur_smul {n : ℕ} (a : ℝ) (x : Fin (dfsDim n) → ℝ) :
    dfsCur (a • x) = a • dfsCur x := by rfl
@[simp] theorem dfsPar_add {n : ℕ} (x y : Fin (dfsDim n) → ℝ) :
    dfsPar (x + y) = dfsPar x + dfsPar y := by rfl
@[simp] theorem dfsPar_smul {n : ℕ} (a : ℝ) (x : Fin (dfsDim n) → ℝ) :
    dfsPar (a • x) = a • dfsPar x := by rfl
@[simp] theorem dfsVis_add {n : ℕ} (x y : Fin (dfsDim n) → ℝ) :
    dfsVis (x + y) = dfsVis x + dfsVis y := by rfl
@[simp] theorem dfsVis_smul {n : ℕ} (a : ℝ) (x : Fin (dfsDim n) → ℝ) :
    dfsVis (a • x) = a • dfsVis x := by rfl
@[simp] theorem dfsNbr_add {n : ℕ} (x y : Fin (dfsDim n) → ℝ) :
    dfsNbr (x + y) = dfsNbr x + dfsNbr y := by rfl
@[simp] theorem dfsNbr_smul {n : ℕ} (a : ℝ) (x : Fin (dfsDim n) → ℝ) :
    dfsNbr (a • x) = a • dfsNbr x := by rfl
@[simp] theorem dfsTmp_add {n : ℕ} (x y : Fin (dfsDim n) → ℝ) :
    dfsTmp (x + y) = dfsTmp x + dfsTmp y := by rfl
@[simp] theorem dfsTmp_smul {n : ℕ} (a : ℝ) (x : Fin (dfsDim n) → ℝ) :
    dfsTmp (a • x) = a • dfsTmp x := by rfl
@[simp] theorem dfsBuf_add {n : ℕ} (x y : Fin (dfsDim n) → ℝ) :
    dfsBuf (x + y) = dfsBuf x + dfsBuf y := by rfl
@[simp] theorem dfsBuf_smul {n : ℕ} (a : ℝ) (x : Fin (dfsDim n) → ℝ) :
    dfsBuf (a • x) = a • dfsBuf x := by rfl
@[simp] theorem dfsFlg1_add {n : ℕ} (x y : Fin (dfsDim n) → ℝ) :
    dfsFlg1 (x + y) = dfsFlg1 x + dfsFlg1 y := by rfl
@[simp] theorem dfsFlg1_smul {n : ℕ} (a : ℝ) (x : Fin (dfsDim n) → ℝ) :
    dfsFlg1 (a • x) = a * dfsFlg1 x := by rfl
@[simp] theorem dfsFlg2_add {n : ℕ} (x y : Fin (dfsDim n) → ℝ) :
    dfsFlg2 (x + y) = dfsFlg2 x + dfsFlg2 y := by rfl
@[simp] theorem dfsFlg2_smul {n : ℕ} (a : ℝ) (x : Fin (dfsDim n) → ℝ) :
    dfsFlg2 (a • x) = a * dfsFlg2 x := by rfl
@[simp] theorem dfsFlg3_add {n : ℕ} (x y : Fin (dfsDim n) → ℝ) :
    dfsFlg3 (x + y) = dfsFlg3 x + dfsFlg3 y := by rfl
@[simp] theorem dfsFlg3_smul {n : ℕ} (a : ℝ) (x : Fin (dfsDim n) → ℝ) :
    dfsFlg3 (a • x) = a * dfsFlg3 x := by rfl

/-- Pack the nine blocks into `ℝ^{6n + 3}`. -/
def packDfsVec {n : ℕ} (cur par vis nbr tmp buf : Fin n → ℝ) (f1 f2 f3 : ℝ) :
    Fin (dfsDim n) → ℝ := fun k ↦
  if h0 : k.val < n then cur ⟨k.val, h0⟩
  else if h1 : k.val < 2 * n then par ⟨k.val - n, by omega⟩
  else if h2 : k.val < 3 * n then vis ⟨k.val - 2 * n, by omega⟩
  else if h3 : k.val < 4 * n then nbr ⟨k.val - 3 * n, by omega⟩
  else if h4 : k.val < 5 * n then tmp ⟨k.val - 4 * n, by omega⟩
  else if h5 : k.val < 6 * n then buf ⟨k.val - 5 * n, by omega⟩
  else if k.val = 6 * n then f1
  else if k.val = 6 * n + 1 then f2
  else f3

@[simp] theorem dfsCur_pack {n : ℕ} (cur par vis nbr tmp buf : Fin n → ℝ) (f1 f2 f3 : ℝ) :
    dfsCur (packDfsVec cur par vis nbr tmp buf f1 f2 f3) = cur := by
  ext i; simp [dfsCur, packDfsVec, i.isLt]

@[simp] theorem dfsPar_pack {n : ℕ} (cur par vis nbr tmp buf : Fin n → ℝ) (f1 f2 f3 : ℝ) :
    dfsPar (packDfsVec cur par vis nbr tmp buf f1 f2 f3) = par := by
  ext i; unfold dfsPar packDfsVec
  have h0 : ¬ (n + i.val < n) := by omega
  have h1 : n + i.val < 2 * n := by omega
  simp [h0, h1]

@[simp] theorem dfsVis_pack {n : ℕ} (cur par vis nbr tmp buf : Fin n → ℝ) (f1 f2 f3 : ℝ) :
    dfsVis (packDfsVec cur par vis nbr tmp buf f1 f2 f3) = vis := by
  ext i; unfold dfsVis packDfsVec
  have h0 : ¬ (2 * n + i.val < n) := by omega
  have h1 : ¬ (2 * n + i.val < 2 * n) := by omega
  have h2 : 2 * n + i.val < 3 * n := by omega
  simp [h0, h1, h2]

@[simp] theorem dfsNbr_pack {n : ℕ} (cur par vis nbr tmp buf : Fin n → ℝ) (f1 f2 f3 : ℝ) :
    dfsNbr (packDfsVec cur par vis nbr tmp buf f1 f2 f3) = nbr := by
  ext i; unfold dfsNbr packDfsVec
  have h0 : ¬ (3 * n + i.val < n) := by omega
  have h1 : ¬ (3 * n + i.val < 2 * n) := by omega
  have h2 : ¬ (3 * n + i.val < 3 * n) := by omega
  have h3 : 3 * n + i.val < 4 * n := by omega
  simp [h0, h1, h2, h3]

@[simp] theorem dfsTmp_pack {n : ℕ} (cur par vis nbr tmp buf : Fin n → ℝ) (f1 f2 f3 : ℝ) :
    dfsTmp (packDfsVec cur par vis nbr tmp buf f1 f2 f3) = tmp := by
  ext i; unfold dfsTmp packDfsVec
  have h0 : ¬ (4 * n + i.val < n) := by omega
  have h1 : ¬ (4 * n + i.val < 2 * n) := by omega
  have h2 : ¬ (4 * n + i.val < 3 * n) := by omega
  have h3 : ¬ (4 * n + i.val < 4 * n) := by omega
  have h4 : 4 * n + i.val < 5 * n := by omega
  simp [h0, h1, h2, h3, h4]

@[simp] theorem dfsBuf_pack {n : ℕ} (cur par vis nbr tmp buf : Fin n → ℝ) (f1 f2 f3 : ℝ) :
    dfsBuf (packDfsVec cur par vis nbr tmp buf f1 f2 f3) = buf := by
  ext i; unfold dfsBuf packDfsVec
  have h0 : ¬ (5 * n + i.val < n) := by omega
  have h1 : ¬ (5 * n + i.val < 2 * n) := by omega
  have h2 : ¬ (5 * n + i.val < 3 * n) := by omega
  have h3 : ¬ (5 * n + i.val < 4 * n) := by omega
  have h4 : ¬ (5 * n + i.val < 5 * n) := by omega
  have h5 : 5 * n + i.val < 6 * n := by omega
  simp [h0, h1, h2, h3, h4, h5]

@[simp] theorem dfsFlg1_pack {n : ℕ} (cur par vis nbr tmp buf : Fin n → ℝ) (f1 f2 f3 : ℝ) :
    dfsFlg1 (packDfsVec cur par vis nbr tmp buf f1 f2 f3) = f1 := by
  unfold dfsFlg1 packDfsVec
  have h0 : ¬ (6 * n < n) := by omega
  have h1 : ¬ (6 * n < 2 * n) := by omega
  have h2 : ¬ (6 * n < 3 * n) := by omega
  have h3 : ¬ (6 * n < 4 * n) := by omega
  have h4 : ¬ (6 * n < 5 * n) := by omega
  simp [h0, h1, h2, h3, h4]

@[simp] theorem dfsFlg2_pack {n : ℕ} (cur par vis nbr tmp buf : Fin n → ℝ) (f1 f2 f3 : ℝ) :
    dfsFlg2 (packDfsVec cur par vis nbr tmp buf f1 f2 f3) = f2 := by
  unfold dfsFlg2 packDfsVec
  have h0 : ¬ (6 * n + 1 < n) := by omega
  have h1 : ¬ (6 * n + 1 < 2 * n) := by omega
  have h2 : ¬ (6 * n + 1 < 3 * n) := by omega
  have h3 : ¬ (6 * n + 1 < 4 * n) := by omega
  have h4 : ¬ (6 * n + 1 < 5 * n) := by omega
  have h5 : ¬ (6 * n + 1 < 6 * n) := by omega
  simp [h0, h1, h2, h3, h4, h5]

@[simp] theorem dfsFlg3_pack {n : ℕ} (cur par vis nbr tmp buf : Fin n → ℝ) (f1 f2 f3 : ℝ) :
    dfsFlg3 (packDfsVec cur par vis nbr tmp buf f1 f2 f3) = f3 := by
  unfold dfsFlg3 packDfsVec
  have h0 : ¬ (6 * n + 2 < n) := by omega
  have h1 : ¬ (6 * n + 2 < 2 * n) := by omega
  have h2 : ¬ (6 * n + 2 < 3 * n) := by omega
  have h3 : ¬ (6 * n + 2 < 4 * n) := by omega
  have h4 : ¬ (6 * n + 2 < 5 * n) := by omega
  have h5 : ¬ (6 * n + 2 < 6 * n) := by omega
  simp [h0, h1, h2, h3, h4, h5]

theorem packDfsVec_add {n : ℕ} (c₁ p₁ v₁ nb₁ t₁ b₁ f1₁ f2₁ f3₁ c₂ p₂ v₂ nb₂ t₂ b₂ f1₂ f2₂ f3₂) :
    packDfsVec (n := n) c₁ p₁ v₁ nb₁ t₁ b₁ f1₁ f2₁ f3₁ +
      packDfsVec c₂ p₂ v₂ nb₂ t₂ b₂ f1₂ f2₂ f3₂ =
      packDfsVec (c₁ + c₂) (p₁ + p₂) (v₁ + v₂) (nb₁ + nb₂) (t₁ + t₂) (b₁ + b₂)
        (f1₁ + f1₂) (f2₁ + f2₂) (f3₁ + f3₂) := by
  ext k
  unfold packDfsVec
  simp only [Pi.add_apply]
  split_ifs <;> rfl

theorem packDfsVec_smul {n : ℕ} (a : ℝ) (c p v nb t b : Fin n → ℝ) (f1 f2 f3 : ℝ) :
    a • packDfsVec c p v nb t b f1 f2 f3 =
      packDfsVec (a • c) (a • p) (a • v) (a • nb) (a • t) (a • b)
        (a * f1) (a * f2) (a * f3) := by
  ext k
  unfold packDfsVec
  simp only [Pi.smul_apply, smul_eq_mul]
  split_ifs <;> rfl

theorem packDfsVec_zero {n : ℕ} :
    packDfsVec (n := n) 0 0 0 0 0 0 0 0 0 = 0 := by
  ext k
  unfold packDfsVec
  split_ifs <;> rfl

theorem reluVec_packDfsVec {n : ℕ} (c p v nb t b : Fin n → ℝ) (f1 f2 f3 : ℝ) :
    reluVec (packDfsVec c p v nb t b f1 f2 f3) =
      packDfsVec (reluVec c) (reluVec p) (reluVec v) (reluVec nb) (reluVec t) (reluVec b)
        (relu f1) (relu f2) (relu f3) := by
  ext k
  unfold packDfsVec
  simp only [reluVec_apply]
  split_ifs <;> rfl

/-- Sentinel token `x_⊥ = 0^{6n + 3}`. -/
def dfsSentinel (n : ℕ) : Fin (dfsDim n) → ℝ := 0

/-- Graph node prompt token `x_i` (`main.tex:787`). -/
def dfsNodeToken {n : ℕ} (G : SimpleDigraph n) (i : Fin n) : Fin (dfsDim n) → ℝ :=
  packDfsVec (oneHot i) 0 0 (G.adjRow i) 0 0 (-1) (-1) 0

/-- Prompt `[x_⊥, x_0, ..., x_{n-1}]` of length `n + 1`. -/
def dfsPrompt {n : ℕ} (G : SimpleDigraph n) : List (Fin (dfsDim n) → ℝ) :=
  dfsSentinel n :: (List.finRange n).map (dfsNodeToken G)

theorem dfsPrompt_length {n : ℕ} (G : SimpleDigraph n) :
    (dfsPrompt G).length = n + 1 := by
  simp [dfsPrompt]

theorem dfsPrompt_getElem_succ {n : ℕ} (G : SimpleDigraph n) (i : Fin n) :
    (dfsPrompt G)[i.val + 1]'(by rw [dfsPrompt_length]; omega) = dfsNodeToken G i := by
  simp [dfsPrompt]

/-- Canonical state encoding `y_t` of `st : DfsState n` (`main.tex:791-811`). -/
def dfsEncodeState {n : ℕ} (G : SimpleDigraph n) (st : DfsState n) : Fin (dfsDim n) → ℝ :=
  packDfsVec
    (optOneHot st.cur)
    (match st.cur with | some u => optOneHot (st.par u) | none => 0)
    (fun j ↦ if st.vis j then 1 else 0)
    (match st.cur with | some u => G.adjRow u | none => 0)
    0 0
    (st.lastMove : ℝ)
    (if st.lastMove = -1 then -1 else 0)
    1

/-- Initial CoT token `y_0` for source `s` (`main.tex:791`). -/
def dfsInitToken {n : ℕ} (G : SimpleDigraph n) (s : Fin n) : Fin (dfsDim n) → ℝ :=
  dfsEncodeState G (dfsInit n s)

/-! ### Section 2: Explicit Two-Layer, Two-Head DFS Transformer Decoder -/

/-- Layer 1 FFN first projection `W₁^{(1)}` (`main.tex:797`). -/
def dfsW1_1 (n : ℕ) : BilinProj (dfsDim n) (dfsDim n) where
  bilin := LinearMap.mk₂ ℝ
    (fun x y ↦
      let s := -∑ j : Fin n, dfsVis x j * dfsNbr y j
      packDfsVec 0 0 0 0 0 0 s s 0)
    (fun x₁ x₂ y ↦ by
      simp only [dfsVis_add, Pi.add_apply, add_mul, Finset.sum_add_distrib, neg_add,
        packDfsVec_add, add_zero])
    (fun a x y ↦ by
      simp only [dfsVis_smul, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum,
        packDfsVec_smul, smul_zero, mul_zero, mul_neg])
    (fun x y₁ y₂ ↦ by
      simp only [dfsNbr_add, Pi.add_apply, mul_add, Finset.sum_add_distrib, neg_add,
        packDfsVec_add, add_zero])
    (fun a x y ↦ by
      simp only [dfsNbr_smul, Pi.smul_apply, smul_eq_mul, mul_left_comm, ← Finset.mul_sum,
        packDfsVec_smul, smul_zero, mul_zero, mul_neg])
  linear :=
    { toFun := fun v ↦
        let s := ∑ j : Fin n, dfsNbr v j
        packDfsVec (dfsCur v) (dfsPar v) (dfsVis v) (dfsNbr v) 0 (dfsCur v) s s (dfsFlg3 v)
      map_add' := fun x y ↦ by
        simp [Finset.sum_add_distrib, packDfsVec_add]
      map_smul' := fun a x ↦ by
        simp [← Finset.mul_sum, packDfsVec_smul] }
  bias := packDfsVec 0 0 0 0 0 0 0 (-1) 0

/-- Layer 1 FFN second projection `W₂^{(1)}` (`main.tex:797`). -/
def dfsW2_1 (n : ℕ) : BilinProj (dfsDim n) (dfsDim n) :=
  BilinProj.ofLinear
    { toFun := fun v ↦
        packDfsVec (dfsCur v) (dfsPar v) (dfsVis v) (dfsNbr v) (dfsTmp v) (dfsBuf v)
          (dfsFlg1 v - dfsFlg2 v) 0 (dfsFlg3 v)
      map_add' := fun x y ↦ by
        simp only [dfsCur_add, dfsPar_add, dfsVis_add, dfsNbr_add, dfsTmp_add, dfsBuf_add,
          dfsFlg1_add, dfsFlg2_add, dfsFlg3_add, packDfsVec_add, add_zero]
        congr 1; ring
      map_smul' := fun a x ↦ by
        simp only [dfsCur_smul, dfsPar_smul, dfsVis_smul, dfsNbr_smul, dfsTmp_smul, dfsBuf_smul,
          dfsFlg1_smul, dfsFlg2_smul, dfsFlg3_smul, packDfsVec_smul, mul_zero, RingHom.id_apply]
        congr 1; ring }

/-- Layer 1 of the DFS decoder: trivial attention + `(dfsW1_1, dfsW2_1)`. -/
def dfsLayer1 (n : ℕ) : DecoderLayer (dfsDim n) 2 :=
  DecoderLayer.trivialAttn (dfsDim n) 2 (dfsDim n) (dfsW1_1 n) (dfsW2_1 n)

theorem dfsLayer1_evalSeq_pack {n m : ℕ} (seq : Fin m → Fin (dfsDim n) → ℝ) (idx : Fin m)
    (cur par vis nbr tmp buf : Fin n → ℝ) (f1 f2 f3 : ℝ)
    (htok : seq idx = packDfsVec cur par vis nbr tmp buf f1 f2 f3)
    (hcur : ∀ i, 0 ≤ cur i) (hpar : ∀ i, 0 ≤ par i) (hvis : ∀ i, 0 ≤ vis i)
    (hnbr : ∀ i, 0 ≤ nbr i) (hf3 : 0 ≤ f3) :
    (dfsLayer1 n).evalSeq seq idx =
      let γ := ∑ j : Fin n, (1 - vis j) * nbr j
      packDfsVec cur par vis nbr 0 cur (relu γ - relu (γ - 1)) 0 f3 := by
  rw [dfsLayer1, DecoderLayer.evalSeq_trivialAttn, htok]
  have hw1 : (dfsW1_1 n).eval (packDfsVec cur par vis nbr tmp buf f1 f2 f3) =
      let γ := ∑ j : Fin n, (1 - vis j) * nbr j
      packDfsVec cur par vis nbr 0 cur γ (γ - 1) f3 := by
    rw [BilinProj.eval_eq]
    simp only [dfsW1_1, LinearMap.mk₂_apply, LinearMap.coe_mk, AddHom.coe_mk,
      dfsCur_pack, dfsPar_pack, dfsVis_pack, dfsNbr_pack, dfsFlg3_pack,
      packDfsVec_add, zero_add, add_zero]
    have hsum : (-∑ j : Fin n, vis j * nbr j) + ∑ j : Fin n, nbr j =
        ∑ j : Fin n, (1 - vis j) * nbr j := by
      rw [neg_add_eq_sub, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hsum]
    rfl
  rw [hw1, reluVec_packDfsVec]
  have h0nn : ∀ i : Fin n, (0 : ℝ) ≤ (0 : Fin n → ℝ) i := fun _ ↦ le_rfl
  rw [reluVec_of_nonneg hcur, reluVec_of_nonneg hpar, reluVec_of_nonneg hvis,
    reluVec_of_nonneg hnbr, reluVec_of_nonneg h0nn, relu_of_nonneg hf3]
  simp [dfsW2_1, BilinProj.eval_ofLinear]

/-- Layer 2 Head 0 (traverse, `main.tex:799`). -/
def dfsHeadT (n : ℕ) : AttentionHead (dfsDim n) (n + 1) (dfsDim n) where
  Q :=
    { bilin := LinearMap.mk₂ ℝ
        (fun x y k ↦
          if hk : k.val < n then -(dfsVis x ⟨k.val, hk⟩ * dfsNbr y ⟨k.val, hk⟩) else 0)
        (fun x₁ x₂ y ↦ by ext k; simp only [dfsVis_add, Pi.add_apply]; split_ifs <;> ring)
        (fun a x y ↦ by
          ext k; simp only [dfsVis_smul, Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring)
        (fun x y₁ y₂ ↦ by ext k; simp only [dfsNbr_add, Pi.add_apply]; split_ifs <;> ring)
        (fun a x y ↦ by
          ext k; simp only [dfsNbr_smul, Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring)
      linear :=
        { toFun := fun v k ↦ if hk : k.val < n then dfsNbr v ⟨k.val, hk⟩ else 0
          map_add' := fun x y ↦ by ext k; simp only [dfsNbr_add, Pi.add_apply]; split_ifs <;> simp
          map_smul' := fun a x ↦ by
            ext k; simp only [dfsNbr_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
            split_ifs <;> simp }
      bias := 0 }
  K := linToMatrix
    { toFun := fun v k ↦ if hk : k.val < n then dfsCur v ⟨k.val, hk⟩ else 0
      map_add' := fun x y ↦ by ext k; simp only [dfsCur_add, Pi.add_apply]; split_ifs <;> simp
      map_smul' := fun a x ↦ by
        ext k; simp only [dfsCur_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs <;> simp }
  V := linToMatrix
    { toFun := fun v ↦
        packDfsVec (-dfsCur v) (-dfsPar v) (dfsCur v) 0 (dfsNbr v) 0 0 0 0
      map_add' := fun x y ↦ by
        simp only [dfsCur_add, dfsPar_add, dfsNbr_add, packDfsVec_add, add_zero, neg_add]
      map_smul' := fun a x ↦ by
        simp only [dfsCur_smul, dfsPar_smul, dfsNbr_smul, packDfsVec_smul, smul_zero, mul_zero,
          RingHom.id_apply, smul_neg] }

/-- Layer 2 Head 1 (backtrack, `main.tex:801`): query
`(1 - flg₁) · [par ‖ ∑_j par_j]` (zero at the root where `par = 0`), key `[cur ‖ flg₃]`. -/
def dfsHeadB (n : ℕ) : AttentionHead (dfsDim n) (n + 1) (dfsDim n) where
  Q :=
    { bilin := LinearMap.mk₂ ℝ
        (fun x y k ↦
          if hk : k.val < n then -(dfsFlg1 x * dfsPar y ⟨k.val, hk⟩)
          else -(dfsFlg1 x * ∑ j : Fin n, dfsPar y j))
        (fun x₁ x₂ y ↦ by ext k; simp only [dfsFlg1_add, Pi.add_apply]; split_ifs <;> ring)
        (fun a x y ↦ by
          ext k; simp only [dfsFlg1_smul, Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring)
        (fun x y₁ y₂ ↦ by
          ext k; simp only [dfsPar_add, Pi.add_apply, Finset.sum_add_distrib]; split_ifs <;> ring)
        (fun a x y ↦ by
          ext k; simp only [dfsPar_smul, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
          split_ifs <;> ring)
      linear :=
        { toFun := fun v k ↦
            if hk : k.val < n then dfsPar v ⟨k.val, hk⟩ else ∑ j : Fin n, dfsPar v j
          map_add' := fun x y ↦ by
            ext k; simp only [dfsPar_add, Pi.add_apply, Finset.sum_add_distrib]; split_ifs <;> rfl
          map_smul' := fun a x ↦ by
            ext k
            simp only [dfsPar_smul, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, RingHom.id_apply]
            split_ifs <;> rfl }
      bias := 0 }
  K := linToMatrix
    { toFun := fun v k ↦ if hk : k.val < n then dfsCur v ⟨k.val, hk⟩ else dfsFlg3 v
      map_add' := fun x y ↦ by
        ext k; simp only [dfsCur_add, dfsFlg3_add, Pi.add_apply]; split_ifs <;> rfl
      map_smul' := fun a x ↦ by
        ext k; simp only [dfsCur_smul, dfsFlg3_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs <;> rfl }
  V := linToMatrix
    { toFun := fun v ↦
        packDfsVec (-dfsCur v) (-dfsPar v) 0 0 (dfsNbr v) 0 0 0 0
      map_add' := fun x y ↦ by
        simp only [dfsCur_add, dfsPar_add, dfsNbr_add, packDfsVec_add, add_zero, neg_add]
      map_smul' := fun a x ↦ by
        simp only [dfsCur_smul, dfsPar_smul, dfsNbr_smul, packDfsVec_smul, smul_zero, mul_zero,
          RingHom.id_apply, smul_neg] }

/-- Layer 2 FFN first projection `W₁^{(2)}` (`main.tex:811`). -/
def dfsW1_2 (n : ℕ) : BilinProj (dfsDim n) (dfsDim n) :=
  BilinProj.ofLinear
    { toFun := fun v ↦
        packDfsVec (-dfsCur v) (-dfsPar v) (dfsVis v) (dfsTmp v) 0 (dfsBuf v)
          (dfsFlg1 v) 0 (dfsFlg3 v)
      map_add' := fun x y ↦ by
        simp only [dfsCur_add, dfsPar_add, dfsVis_add, dfsTmp_add, dfsBuf_add, dfsFlg1_add,
          dfsFlg3_add, packDfsVec_add, add_zero, neg_add]
      map_smul' := fun a x ↦ by
        simp only [dfsCur_smul, dfsPar_smul, dfsVis_smul, dfsTmp_smul, dfsBuf_smul, dfsFlg1_smul,
          dfsFlg3_smul, packDfsVec_smul, smul_zero, mul_zero, RingHom.id_apply, smul_neg] }

/-- Layer 2 FFN second projection `W₂^{(2)}` (`main.tex:811`). -/
def dfsW2_2 (n : ℕ) : BilinProj (dfsDim n) (dfsDim n) where
  bilin := LinearMap.mk₂ ℝ
    (fun x y ↦ packDfsVec 0 (dfsFlg1 x • (dfsBuf y - dfsPar y)) 0 0 0 0 0 0 0)
    (fun x₁ x₂ y ↦ by
      simp only [dfsFlg1_add, add_smul, packDfsVec_add, add_zero])
    (fun a x y ↦ by
      simp only [dfsFlg1_smul, mul_smul, packDfsVec_smul, smul_zero, mul_zero])
    (fun x y₁ y₂ ↦ by
      simp only [dfsBuf_add, dfsPar_add, packDfsVec_add, add_zero]
      congr 1; ext i; simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul]; ring)
    (fun a x y ↦ by
      simp only [dfsBuf_smul, dfsPar_smul, packDfsVec_smul, smul_zero, mul_zero]
      congr 1; ext i; simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring)
  linear :=
    { toFun := fun v ↦
        packDfsVec (dfsCur v) (dfsPar v) (dfsVis v) (dfsNbr v) 0 0 (dfsFlg1 v) 0 (dfsFlg3 v)
      map_add' := fun x y ↦ by
        simp only [dfsCur_add, dfsPar_add, dfsVis_add, dfsNbr_add, dfsFlg1_add, dfsFlg3_add,
          packDfsVec_add, add_zero]
      map_smul' := fun a x ↦ by
        simp only [dfsCur_smul, dfsPar_smul, dfsVis_smul, dfsNbr_smul, dfsFlg1_smul, dfsFlg3_smul,
          packDfsVec_smul, smul_zero, mul_zero, RingHom.id_apply] }
  bias := 0

/-- Layer 2 of the DFS decoder. -/
def dfsLayer2 (n : ℕ) : DecoderLayer (dfsDim n) 2 where
  dK := n + 1
  dV := dfsDim n
  dFF := dfsDim n
  heads := ![dfsHeadT n, dfsHeadB n]
  W_O := Matrix.of fun i p ↦ if p.2 = i then 1 else 0
  W1 := dfsW1_2 n
  W2 := dfsW2_2 n

/-- Uniform two-layer, two-head Transformer decoder for DFS on `n`-vertex simple digraphs
(`thm:cotdfs`, `main.tex:778-812`). -/
def dfsDecoder (n : ℕ) : TransformerDecoder (dfsDim n) 2 2 where
  layers := ![dfsLayer1 n, dfsLayer2 n]

/-! ### Section 3: Step-by-Step Verification (`thm:cotdfs`) -/

private theorem dfsHeadT_score {n : ℕ} (α q : Fin (dfsDim n) → ℝ) :
    dotProduct ((dfsHeadT n).K.mulVec α) ((dfsHeadT n).Q.eval q) =
      ∑ j : Fin n, dfsCur α j * ((1 - dfsVis q j) * dfsNbr q j) := by
  simp only [dfsHeadT, linToMatrix_mulVec, BilinProj.eval_eq, LinearMap.mk₂_apply,
    LinearMap.coe_mk, AddHom.coe_mk, add_zero]
  rw [dotProduct, Fin.sum_univ_castSucc]
  have hlast : ¬ ((Fin.last n).val < n) := by simp
  simp only [Pi.add_apply, hlast, ↓reduceDIte, mul_zero, add_zero]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Fin.val_castSucc, j.isLt, ↓reduceDIte, Fin.eta]
  ring

private theorem dfsHeadB_score {n : ℕ} (α q : Fin (dfsDim n) → ℝ) :
    dotProduct ((dfsHeadB n).K.mulVec α) ((dfsHeadB n).Q.eval q) =
      (1 - dfsFlg1 q) *
        ((∑ j : Fin n, dfsCur α j * dfsPar q j) + dfsFlg3 α * (∑ j : Fin n, dfsPar q j)) := by
  simp only [dfsHeadB, linToMatrix_mulVec, BilinProj.eval_eq, LinearMap.mk₂_apply,
    LinearMap.coe_mk, AddHom.coe_mk, add_zero]
  rw [dotProduct, Fin.sum_univ_castSucc]
  have hlast : ¬ ((Fin.last n).val < n) := by simp
  simp only [Pi.add_apply, hlast, ↓reduceDIte]
  have hsum :
      (∑ x : Fin n,
        (if hk : (x.castSucc : Fin (n + 1)).val < n then
            dfsCur α ⟨(x.castSucc : Fin (n + 1)).val, hk⟩ else dfsFlg3 α) *
        ((if hk : (x.castSucc : Fin (n + 1)).val < n then
            -(dfsFlg1 q * dfsPar q ⟨(x.castSucc : Fin (n + 1)).val, hk⟩)
            else -(dfsFlg1 q * ∑ j : Fin n, dfsPar q j)) +
          if hk : (x.castSucc : Fin (n + 1)).val < n then
            dfsPar q ⟨(x.castSucc : Fin (n + 1)).val, hk⟩
            else ∑ j : Fin n, dfsPar q j)) =
      (1 - dfsFlg1 q) * ∑ j : Fin n, dfsCur α j * dfsPar q j := by
    simp only [Fin.val_castSucc, Fin.is_lt, ↓reduceDIte, Fin.eta]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hsum]
  ring

private theorem dfsLayer2_attnOut_eq {n m : ℕ} (hm : 0 < m) (seq : Fin m → Fin (dfsDim n) → ℝ) :
    (dfsLayer2 n).attnOut hm seq =
      (dfsHeadT n).eval hm seq + (dfsHeadB n).eval hm seq := by
  rw [DecoderLayer.attnOut_twoHead]
  ext i
  change (∑ x : Fin (dfsDim n), (if x = i then (1 : ℝ) else 0) * (dfsHeadT n).eval hm seq x) +
      (∑ x : Fin (dfsDim n), (if x = i then (1 : ℝ) else 0) * (dfsHeadB n).eval hm seq x) =
    (dfsHeadT n).eval hm seq i + (dfsHeadB n).eval hm seq i
  simp

private theorem dfsLayer2_ffn_pack {n : ℕ} (cur par vis nbr tmp buf : Fin n → ℝ)
    (f1 f2 f3 : ℝ) :
    (dfsLayer2 n).W2.eval (reluVec ((dfsLayer2 n).W1.eval
      (packDfsVec cur par vis nbr tmp buf f1 f2 f3))) =
      packDfsVec (reluVec (-cur))
        (relu f1 • (reluVec buf - reluVec (-par)) + reluVec (-par))
        (reluVec vis) (reluVec tmp) 0 0 (relu f1) 0 (relu f3) := by
  change (dfsW2_2 n).eval (reluVec ((dfsW1_2 n).eval
    (packDfsVec cur par vis nbr tmp buf f1 f2 f3))) = _
  have hw1 : (dfsW1_2 n).eval (packDfsVec cur par vis nbr tmp buf f1 f2 f3) =
      packDfsVec (-cur) (-par) vis tmp 0 buf f1 0 f3 := by
    simp [dfsW1_2, BilinProj.eval_ofLinear]
  rw [hw1, reluVec_packDfsVec, BilinProj.eval_eq]
  simp [dfsW2_2, packDfsVec_add, relu_of_nonneg le_rfl]

private theorem dfsEncodeState_nonneg {n : ℕ} (G : SimpleDigraph n) (st : DfsState n) :
    (∀ i, 0 ≤ dfsCur (dfsEncodeState G st) i) ∧
    (∀ i, 0 ≤ dfsPar (dfsEncodeState G st) i) ∧
    (∀ i, 0 ≤ dfsVis (dfsEncodeState G st) i) ∧
    (∀ i, 0 ≤ dfsNbr (dfsEncodeState G st) i) ∧
    0 ≤ dfsFlg3 (dfsEncodeState G st) := by
  unfold dfsEncodeState
  simp only [dfsCur_pack, dfsPar_pack, dfsVis_pack, dfsNbr_pack, dfsFlg3_pack]
  refine ⟨optOneHot_nonneg _, ?_, ?_, ?_, by norm_num⟩
  · cases st.cur with
    | none => intro _; exact le_rfl
    | some u => exact optOneHot_nonneg _
  · intro j; split_ifs <;> norm_num
  · cases st.cur with
    | none => intro _; exact le_rfl
    | some u => exact G.adjRow_nonneg u

/-- Main step-by-step induction for Theorem `thm:cotdfs`: for every simple digraph `G`, source
`s`, and step `t`, the `t`-th CoT token generated by `dfsDecoder n` equals
`dfsEncodeState G (dfsRun G s t)`. -/
theorem dfsDecoder_cotOutput_eq {n : ℕ} (G : SimpleDigraph n) (s : Fin n) :
    ∀ t : ℕ,
      (dfsDecoder n).cotOutput (dfsPrompt G) (dfsInitToken G s) t =
        dfsEncodeState G (dfsRun G s t) := by
  intro t
  induction t using Nat.strong_induction_on with
  | ind t ih =>
      cases t with
      | zero => simp [dfsInitToken, dfsRun_zero]
      | succ t =>
          rw [TransformerDecoder.cotOutput_succ, TransformerDecoder.nextToken_eq,
            TransformerDecoder.evalSeq_two]
          set ctx := (dfsDecoder n).cotTokens (dfsPrompt G) (dfsInitToken G s) t
          have hlen : ctx.length = n + 1 + t + 1 := by
            simp [ctx, TransformerDecoder.cotTokens_length, dfsPrompt_length]
          have hpos : 0 < ctx.length := by omega
          set seq0 : Fin ctx.length → Fin (dfsDim n) → ℝ := fun idx ↦ ctx[idx.val]
          have hseq0_0 : seq0 ⟨0, hpos⟩ = dfsSentinel n := by
            simp only [seq0, ctx]
            rw [TransformerDecoder.cotTokens_getElem_prompt _ _ _ _ _
              (by rw [dfsPrompt_length]; omega)]
            rfl
          have hseq0_node : ∀ i : Fin n,
              seq0 ⟨i.val + 1, by omega⟩ = dfsNodeToken G i := by
            intro i
            simp only [seq0, ctx]
            rw [TransformerDecoder.cotTokens_getElem_prompt _ _ _ _ _
              (by rw [dfsPrompt_length]; omega)]
            exact dfsPrompt_getElem_succ G i
          have hseq0_cot : ∀ k : ℕ, (hk : k ≤ t) →
              seq0 ⟨n + 1 + k, by omega⟩ = dfsEncodeState G (dfsRun G s k) := by
            intro k hk
            simp only [seq0, ctx]
            have hidx : (dfsPrompt G).length + k = n + 1 + k := by rw [dfsPrompt_length]
            have hget := TransformerDecoder.cotTokens_getElem_cot
              (dfsDecoder n) (dfsPrompt G) (dfsInitToken G s) t k hk
            rw [← ih k (Nat.lt_succ_of_le hk)]
            simpa [hidx] using hget
          set seq1 := (dfsLayer1 n).evalSeq seq0
          have hseq1_pres : ∀ idx : Fin ctx.length,
              dfsCur (seq1 idx) = dfsCur (seq0 idx) ∧
              dfsPar (seq1 idx) = dfsPar (seq0 idx) ∧
              dfsVis (seq1 idx) = dfsVis (seq0 idx) ∧
              dfsNbr (seq1 idx) = dfsNbr (seq0 idx) ∧
              dfsFlg3 (seq1 idx) = dfsFlg3 (seq0 idx) := by
            intro idx
            by_cases h0 : idx.val = 0
            · have hidx0 : idx = ⟨0, hpos⟩ := Fin.ext h0
              subst hidx0
              have htok : seq0 ⟨0, hpos⟩ = packDfsVec 0 0 0 0 0 0 0 0 0 := by
                rw [packDfsVec_zero]; exact hseq0_0
              have hev := dfsLayer1_evalSeq_pack seq0 ⟨0, hpos⟩ 0 0 0 0 0 0 0 0 0 htok
                (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) le_rfl
              dsimp only [seq1]
              rw [hev, htok]
              simp
            · by_cases hnode : idx.val < n + 1
              · set j : Fin n := ⟨idx.val - 1, by omega⟩
                have hj_eq : idx = ⟨j.val + 1, by omega⟩ := Fin.ext (by dsimp [j]; omega)
                have htok : seq0 idx = packDfsVec (oneHot j) 0 0 (G.adjRow j) 0 0 (-1) (-1) 0 := by
                  rw [hj_eq, hseq0_node j]; rfl
                have hev := dfsLayer1_evalSeq_pack seq0 idx
                  (oneHot j) 0 0 (G.adjRow j) 0 0 (-1) (-1) 0 htok
                  (oneHot_nonneg j) (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) (G.adjRow_nonneg j) le_rfl
                dsimp only [seq1]
                rw [hev, htok]
                simp
              · set k : ℕ := idx.val - (n + 1)
                have hk : k ≤ t := by omega
                have hk_eq : idx = ⟨n + 1 + k, by omega⟩ := Fin.ext (by dsimp [k]; omega)
                have htok : seq0 idx = dfsEncodeState G (dfsRun G s k) := by
                  rw [hk_eq, hseq0_cot k hk]
                obtain ⟨h1, h2, h3, h4, _⟩ := dfsEncodeState_nonneg G (dfsRun G s k)
                have hev := dfsLayer1_evalSeq_pack seq0 idx
                  (optOneHot (dfsRun G s k).cur)
                  (match (dfsRun G s k).cur with
                    | some u => optOneHot ((dfsRun G s k).par u) | none => 0)
                  (fun j ↦ if (dfsRun G s k).vis j then 1 else 0)
                  (match (dfsRun G s k).cur with | some u => G.adjRow u | none => 0)
                  0 0 ((dfsRun G s k).lastMove : ℝ)
                  (if (dfsRun G s k).lastMove = -1 then -1 else 0) 1
                  htok
                  (by simpa [dfsEncodeState] using h1)
                  (by simpa [dfsEncodeState] using h2)
                  (by simpa [dfsEncodeState] using h3)
                  (by simpa [dfsEncodeState] using h4)
                  (by norm_num)
                dsimp only [seq1]
                rw [hev, htok]
                unfold dfsEncodeState
                simp
          set st := dfsRun G s t
          have hlast_idx : (⟨ctx.length - 1, Nat.sub_lt hpos Nat.one_pos⟩ : Fin ctx.length) =
              ⟨n + 1 + t, by omega⟩ := Fin.ext (by dsimp only; omega)
          have hseq0_last : seq0 ⟨ctx.length - 1, Nat.sub_lt hpos Nat.one_pos⟩ =
              dfsEncodeState G st := by
            rw [hlast_idx, hseq0_cot t le_rfl]
          set curV := optOneHot st.cur
          set parV : Fin n → ℝ := match st.cur with | some u => optOneHot (st.par u) | none => 0
          set visV : Fin n → ℝ := fun j ↦ if st.vis j then 1 else 0
          set nbrV : Fin n → ℝ := match st.cur with | some u => G.adjRow u | none => 0
          set γ : ℝ := ∑ j : Fin n, (1 - visV j) * nbrV j
          have hseq1_last : seq1 ⟨ctx.length - 1, Nat.sub_lt hpos Nat.one_pos⟩ =
              packDfsVec curV parV visV nbrV 0 curV (relu γ - relu (γ - 1)) 0 1 := by
            obtain ⟨h1, h2, h3, h4, _⟩ := dfsEncodeState_nonneg G st
            exact dfsLayer1_evalSeq_pack seq0 ⟨ctx.length - 1, Nat.sub_lt hpos Nat.one_pos⟩
              curV parV visV nbrV 0 0
              (st.lastMove : ℝ) (if st.lastMove = -1 then -1 else 0) 1 hseq0_last
              (by simpa [dfsEncodeState] using h1)
              (by simpa [dfsEncodeState] using h2)
              (by simpa [dfsEncodeState] using h3)
              (by simpa [dfsEncodeState] using h4)
              (by norm_num)
          have hL2_eq :
              (dfsLayer2 n).evalSeq seq1 ⟨ctx.length - 1, Nat.sub_lt hpos Nat.one_pos⟩ =
                (dfsLayer2 n).eval hpos seq1 := by
            rw [DecoderLayer.evalSeq_eq]
            have hcast : ∀ (m₁ m₂ : ℕ) (hm : m₁ = m₂) (h1 : 0 < m₁) (h2 : 0 < m₂)
                (s₁ : Fin m₁ → Fin (dfsDim n) → ℝ) (s₂ : Fin m₂ → Fin (dfsDim n) → ℝ),
                (∀ i : Fin m₁, s₁ i = s₂ ⟨i.val, by omega⟩) →
                (dfsLayer2 n).eval h1 s₁ = (dfsLayer2 n).eval h2 s₂ := by
              rintro m₁ _ rfl h1 h2 s₁ s₂ hs
              have hfun : s₁ = s₂ := funext hs
              rw [hfun]
            exact hcast _ _ (by dsimp only; omega) _ _ _ _ fun i ↦ rfl
          change (dfsLayer2 n).evalSeq seq1 ⟨ctx.length - 1, Nat.sub_lt hpos Nat.one_pos⟩ =
            dfsEncodeState G (dfsRun G s (t + 1))
          rw [hL2_eq, DecoderLayer.eval_eq, dfsLayer2_attnOut_eq, dfsRun_succ]
          obtain ⟨stk, closed, hinv, _, _⟩ := dfsRun_stackInv G s t
          have hγ_int : ∀ u : Fin n, st.cur = some u →
              γ = (((Finset.univ.filter fun j : Fin n ↦
                G.adj u j = true ∧ st.vis j = false).card : ℕ) : ℝ) := by
            intro u hcu
            simp only [γ, visV, nbrV, hcu, SimpleDigraph.adjRow_apply]
            rw [Finset.card_filter, Nat.cast_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            cases G.adj u j <;> cases st.vis j <;> norm_num
          cases hcur : st.cur with
          | none =>
              have hcurV : curV = 0 := by simp [curV, hcur]
              have hparV : parV = 0 := by simp [parV, hcur]
              have hnbrV : nbrV = 0 := by simp [nbrV, hcur]
              have hγ0 : γ = 0 := by simp [γ, hnbrV]
              have hlast1 : seq1 ⟨ctx.length - 1, Nat.sub_lt hpos Nat.one_pos⟩ =
                  packDfsVec 0 0 visV 0 0 0 0 0 1 := by
                rw [hseq1_last, hcurV, hparV, hnbrV, hγ0]
                simp [relu_of_nonpos]
              have hT0 : (dfsHeadT n).eval hpos seq1 = 0 := by
                rw [AttentionHead.eval_eq]
                have harg : uhaArgmax hpos (fun i ↦
                    dotProduct ((dfsHeadT n).K.mulVec (seq1 i))
                      ((dfsHeadT n).Q.eval (seq1 ⟨ctx.length - 1, Nat.sub_lt hpos Nat.one_pos⟩))) =
                    ⟨0, hpos⟩ := by
                  rw [uhaArgmax_eq_iff]
                  refine ⟨fun i ↦ ?_, fun i hi ↦ absurd hi (by simp [Fin.lt_def])⟩
                  rw [dfsHeadT_score, dfsHeadT_score, hlast1]
                  simp
                rw [harg]
                have h0p := hseq1_pres ⟨0, hpos⟩
                rw [hseq0_0, dfsSentinel, ← packDfsVec_zero] at h0p
                simp [dfsHeadT, linToMatrix_mulVec, h0p.1, h0p.2.1, h0p.2.2.2.1, packDfsVec_zero]
              have hB0 : (dfsHeadB n).eval hpos seq1 = 0 := by
                rw [AttentionHead.eval_eq]
                have harg : uhaArgmax hpos (fun i ↦
                    dotProduct ((dfsHeadB n).K.mulVec (seq1 i))
                      ((dfsHeadB n).Q.eval (seq1 ⟨ctx.length - 1, Nat.sub_lt hpos Nat.one_pos⟩))) =
                    ⟨0, hpos⟩ := by
                  rw [uhaArgmax_eq_iff]
                  refine ⟨fun i ↦ ?_, fun i hi ↦ absurd hi (by simp [Fin.lt_def])⟩
                  rw [dfsHeadB_score, dfsHeadB_score, hlast1]
                  simp
                rw [harg]
                have h0p := hseq1_pres ⟨0, hpos⟩
                rw [hseq0_0, dfsSentinel, ← packDfsVec_zero] at h0p
                simp [dfsHeadB, linToMatrix_mulVec, h0p.1, h0p.2.1, h0p.2.2.2.1, packDfsVec_zero]
              rw [hT0, hB0, add_zero, zero_add, hlast1, dfsStep_of_none G hcur, dfsLayer2_ffn_pack]
              have hvis_nn : ∀ i, 0 ≤ visV i := fun i ↦ by
                dsimp [visV]; split_ifs <;> norm_num
              have h0nn : ∀ i : Fin n, (0 : ℝ) ≤ (0 : Fin n → ℝ) i := fun _ ↦ le_rfl
              rw [neg_zero, reluVec_of_nonneg h0nn, reluVec_of_nonneg hvis_nn,
                relu_of_nonneg le_rfl, relu_of_nonneg (show (0 : ℝ) ≤ 1 by norm_num)]
              simp [dfsEncodeState, visV]
          | some u =>
              have hcurV : curV = oneHot u := by simp [curV, hcur]
              have hparV : parV = optOneHot (st.par u) := by simp [parV, hcur]
              have hnbrV : nbrV = G.adjRow u := by simp [nbrV, hcur]
              have hvisV_nn : ∀ i, 0 ≤ visV i := fun i ↦ by
                dsimp [visV]; split_ifs <;> norm_num
              cases hnext : nextUnvisitedNeighbor G st.vis u with
              | some jstar =>
                  obtain ⟨hadj_uj, hvis_j, hmin_j⟩ :=
                    (nextUnvisitedNeighbor_eq_some_iff G st.vis u jstar).mp hnext
                  have hj_ne_u : jstar ≠ u := fun h ↦ by
                    subst h; rw [G.loopless jstar] at hadj_uj; simp at hadj_uj
                  have hγ_ne : (Finset.univ.filter fun j : Fin n ↦
                      G.adj u j = true ∧ st.vis j = false).Nonempty :=
                    ⟨jstar, by simp [hadj_uj, hvis_j]⟩
                  have hf1_eq : relu γ - relu (γ - 1) = 1 := by
                    rw [hγ_int u hcur]
                    have hz := relu_int_gt_zero
                      ((Finset.univ.filter fun j : Fin n ↦
                        G.adj u j = true ∧ st.vis j = false).card : ℤ)
                    simpa [hγ_ne] using hz
                  have hlast1 : seq1 ⟨ctx.length - 1, Nat.sub_lt hpos Nat.one_pos⟩ =
                      packDfsVec (oneHot u) (optOneHot (st.par u)) visV (G.adjRow u) 0
                        (oneHot u) 1 0 1 := by
                    rw [hseq1_last, hcurV, hparV, hnbrV, hf1_eq]
                  have hT_score_eq : ∀ idx : Fin ctx.length,
                      dotProduct ((dfsHeadT n).K.mulVec (seq1 idx))
                        ((dfsHeadT n).Q.eval (seq1 ⟨ctx.length - 1, Nat.sub_lt hpos Nat.one_pos⟩)) =
                      ∑ j : Fin n, dfsCur (seq0 idx) j * ((1 - visV j) * G.adjRow u j) := by
                    intro idx
                    rw [dfsHeadT_score, (hseq1_pres idx).1, hlast1]
                    simp
                  have hT_arg : uhaArgmax hpos (fun i ↦
                      dotProduct ((dfsHeadT n).K.mulVec (seq1 i))
                        ((dfsHeadT n).Q.eval
                          (seq1 ⟨ctx.length - 1, Nat.sub_lt hpos Nat.one_pos⟩))) =
                      ⟨jstar.val + 1, by omega⟩ := by
                    rw [uhaArgmax_eq_iff]
                    have hscore_j : dotProduct
                        ((dfsHeadT n).K.mulVec (seq1 ⟨jstar.val + 1, by omega⟩))
                        ((dfsHeadT n).Q.eval
                          (seq1 ⟨ctx.length - 1, Nat.sub_lt hpos Nat.one_pos⟩)) = 1 := by
                      rw [hT_score_eq, hseq0_node jstar]
                      simp only [dfsNodeToken, dfsCur_pack]
                      rw [show (∑ j : Fin n, oneHot jstar j * ((1 - visV j) * G.adjRow u j)) =
                          dotProduct (oneHot jstar) (fun j ↦ (1 - visV j) * G.adjRow u j) from rfl,
                        dotProduct_oneHot_left]
                      simp [visV, hvis_j, SimpleDigraph.adjRow_apply, hadj_uj]
                    rw [hscore_j]
                    have hscore_val : ∀ idx : Fin ctx.length,
                        dotProduct ((dfsHeadT n).K.mulVec (seq1 idx))
                          ((dfsHeadT n).Q.eval
                            (seq1 ⟨ctx.length - 1, Nat.sub_lt hpos Nat.one_pos⟩)) ≤ 1 ∧
                        (idx.val < jstar.val + 1 →
                          dotProduct ((dfsHeadT n).K.mulVec (seq1 idx))
                            ((dfsHeadT n).Q.eval
                              (seq1 ⟨ctx.length - 1, Nat.sub_lt hpos Nat.one_pos⟩)) = 0) := by
                      intro idx
                      rw [hT_score_eq]
                      by_cases h0 : idx.val = 0
                      · have : idx = ⟨0, hpos⟩ := Fin.ext h0
                        subst this; rw [hseq0_0, dfsSentinel, ← packDfsVec_zero]
                        simp
                      · by_cases hnode : idx.val < n + 1
                        · set j : Fin n := ⟨idx.val - 1, by omega⟩
                          have hjeq : idx = ⟨j.val + 1, by omega⟩ := Fin.ext (by dsimp [j]; omega)
                          rw [hjeq, hseq0_node j]
                          simp only [dfsNodeToken, dfsCur_pack]
                          rw [show (∑ x : Fin n, oneHot j x * ((1 - visV x) * G.adjRow u x)) =
                              dotProduct (oneHot j) (fun x ↦ (1 - visV x) * G.adjRow u x) from rfl,
                            dotProduct_oneHot_left]
                          constructor
                          · dsimp [visV]; rw [SimpleDigraph.adjRow_apply]
                            cases G.adj u j <;> cases st.vis j <;> norm_num
                          · intro hlt
                            have hjlt : j < jstar := by dsimp [j, Fin.lt_def]; omega
                            have hno := hmin_j j hjlt
                            dsimp [visV]; rw [SimpleDigraph.adjRow_apply]
                            cases hga : G.adj u j <;> cases hgv : st.vis j <;> simp_all
                        · set k : ℕ := idx.val - (n + 1)
                          have hk : k ≤ t := by omega
                          have hkeq : idx = ⟨n + 1 + k, by omega⟩ := Fin.ext (by dsimp [k]; omega)
                          rw [hkeq, hseq0_cot k hk]
                          simp only [dfsEncodeState, dfsCur_pack]
                          have hzero : (∑ x : Fin n, optOneHot (dfsRun G s k).cur x *
                              ((1 - visV x) * G.adjRow u x)) = 0 := by
                            cases hkcur : (dfsRun G s k).cur with
                            | none => simp
                            | some w =>
                                rw [optOneHot_some]
                                rw [show (∑ x : Fin n, oneHot w x * ((1 - visV x) * G.adjRow u x)) =
                                    dotProduct (oneHot w)
                                      (fun x ↦ (1 - visV x) * G.adjRow u x) from rfl,
                                  dotProduct_oneHot_left]
                                obtain ⟨stkk, closedk, hinvk, _, _⟩ := dfsRun_stackInv G s k
                                have hw_visk : (dfsRun G s k).vis w = true :=
                                  (hinvk.vis_iff w).mpr
                                    (Or.inl (List.mem_of_head? (hinvk.head_eq.trans hkcur)))
                                have hw_vist : st.vis w = true := dfsRun_vis_mono G s hk w hw_visk
                                simp [visV, hw_vist]
                          rw [hzero]
                          exact ⟨by norm_num, fun _ ↦ rfl⟩
                    exact ⟨fun i ↦ (hscore_val i).1,
                      fun i hi ↦ by rw [(hscore_val i).2 hi]; norm_num⟩
                  have hTeval : (dfsHeadT n).eval hpos seq1 =
                      packDfsVec (-oneHot jstar) 0 (oneHot jstar) 0 (G.adjRow jstar) 0 0 0 0 := by
                    rw [AttentionHead.eval_eq, hT_arg]
                    have hp := hseq1_pres ⟨jstar.val + 1, by omega⟩
                    rw [hseq0_node jstar, dfsNodeToken] at hp
                    simp only [dfsCur_pack, dfsPar_pack, dfsNbr_pack] at hp
                    simp [dfsHeadT, linToMatrix_mulVec, hp.1, hp.2.1, hp.2.2.2.1]
                  have hBeval : (dfsHeadB n).eval hpos seq1 = 0 := by
                    rw [AttentionHead.eval_eq]
                    have harg : uhaArgmax hpos (fun i ↦
                        dotProduct ((dfsHeadB n).K.mulVec (seq1 i))
                          ((dfsHeadB n).Q.eval
                            (seq1 ⟨ctx.length - 1, Nat.sub_lt hpos Nat.one_pos⟩))) =
                        ⟨0, hpos⟩ := by
                      rw [uhaArgmax_eq_iff]
                      refine ⟨fun i ↦ ?_, fun i hi ↦ absurd hi (by simp [Fin.lt_def])⟩
                      rw [dfsHeadB_score, dfsHeadB_score, hlast1]
                      simp
                    rw [harg]
                    have h0p := hseq1_pres ⟨0, hpos⟩
                    rw [hseq0_0, dfsSentinel, ← packDfsVec_zero] at h0p
                    simp [dfsHeadB, linToMatrix_mulVec, h0p.1, h0p.2.1, h0p.2.2.2.1,
                      packDfsVec_zero]
                  rw [hTeval, hBeval, add_zero, hlast1, packDfsVec_add,
                    dfsStep_of_traverse G hcur hnext]
                  simp only [zero_add, add_zero]
                  rw [dfsLayer2_ffn_pack]
                  have hcur_rel : reluVec (-(-oneHot jstar + oneHot u)) = oneHot jstar := by
                    have : -(-oneHot jstar + oneHot u) = oneHot jstar - oneHot u := by
                      ext x; simp only [Pi.neg_apply, Pi.add_apply, Pi.sub_apply]; ring
                    rw [this]
                    exact reluVec_oneHot_sub_oneHot hj_ne_u
                  have hpar_rel : reluVec (-optOneHot (st.par u)) = 0 :=
                    reluVec_neg_of_nonneg (optOneHot_nonneg _)
                  have hvis_eq : oneHot jstar + visV =
                      fun j ↦ if Function.update st.vis jstar true j then 1 else 0 := by
                    ext j
                    by_cases hjj : j = jstar
                    · subst hjj; simp [visV, hvis_j]
                    · simp [oneHot_apply_ne hjj, Function.update_of_ne hjj, visV]
                  have hvis_nn' : ∀ j, 0 ≤ (oneHot jstar + visV) j := fun j ↦
                    add_nonneg (oneHot_nonneg jstar j) (hvisV_nn j)
                  rw [hcur_rel, hpar_rel, reluVec_of_nonneg hvis_nn',
                    reluVec_of_nonneg (G.adjRow_nonneg jstar),
                    reluVec_of_nonneg (oneHot_nonneg u),
                    relu_of_nonneg (show (0 : ℝ) ≤ 1 by norm_num)]
                  simp [dfsEncodeState, hvis_eq]
              | none =>
                  have hno_unvis := (nextUnvisitedNeighbor_eq_none_iff G st.vis u).mp hnext
                  have hγ0 : γ = 0 := by
                    rw [hγ_int u hcur]
                    have hemp : (Finset.univ.filter fun j : Fin n ↦
                        G.adj u j = true ∧ st.vis j = false) = ∅ := by
                      rw [Finset.filter_eq_empty_iff]
                      intro j _ ⟨hadj, hvis⟩
                      have := hno_unvis j hadj
                      simp [this] at hvis
                    simp [hemp]
                  have hf1_eq : relu γ - relu (γ - 1) = 0 := by
                    rw [hγ0]
                    simp [relu_of_nonpos]
                  have hlast1 : seq1 ⟨ctx.length - 1, Nat.sub_lt hpos Nat.one_pos⟩ =
                      packDfsVec (oneHot u) (optOneHot (st.par u)) visV (G.adjRow u) 0
                        (oneHot u) 0 0 1 := by
                    rw [hseq1_last, hcurV, hparV, hnbrV, hf1_eq]
                  have hTeval : (dfsHeadT n).eval hpos seq1 = 0 := by
                    rw [AttentionHead.eval_eq]
                    have hzero_q : ∀ j : Fin n, (1 - visV j) * G.adjRow u j = 0 := by
                      intro j
                      by_cases hadj : G.adj u j = true
                      · simp [visV, hno_unvis j hadj]
                      · have : G.adj u j = false := Bool.eq_false_iff.mpr hadj
                        simp [SimpleDigraph.adjRow_apply, this]
                    have harg : uhaArgmax hpos (fun i ↦
                        dotProduct ((dfsHeadT n).K.mulVec (seq1 i))
                          ((dfsHeadT n).Q.eval
                            (seq1 ⟨ctx.length - 1, Nat.sub_lt hpos Nat.one_pos⟩))) =
                        ⟨0, hpos⟩ := by
                      rw [uhaArgmax_eq_iff]
                      refine ⟨fun i ↦ ?_, fun i hi ↦ absurd hi (by simp [Fin.lt_def])⟩
                      rw [dfsHeadT_score, dfsHeadT_score, hlast1]
                      simp [hzero_q]
                    rw [harg]
                    have h0p := hseq1_pres ⟨0, hpos⟩
                    rw [hseq0_0, dfsSentinel, ← packDfsVec_zero] at h0p
                    simp [dfsHeadT, linToMatrix_mulVec, h0p.1, h0p.2.1, h0p.2.2.2.1,
                      packDfsVec_zero]
                  cases hpar_u : st.par u with
                  | none =>
                      have hBeval : (dfsHeadB n).eval hpos seq1 = 0 := by
                        rw [AttentionHead.eval_eq]
                        have harg : uhaArgmax hpos (fun i ↦
                            dotProduct ((dfsHeadB n).K.mulVec (seq1 i))
                              ((dfsHeadB n).Q.eval
                                (seq1 ⟨ctx.length - 1, Nat.sub_lt hpos Nat.one_pos⟩))) =
                            ⟨0, hpos⟩ := by
                          rw [uhaArgmax_eq_iff]
                          refine ⟨fun i ↦ ?_, fun i hi ↦ absurd hi (by simp [Fin.lt_def])⟩
                          rw [dfsHeadB_score, dfsHeadB_score, hlast1, hpar_u]
                          simp
                        rw [harg]
                        have h0p := hseq1_pres ⟨0, hpos⟩
                        rw [hseq0_0, dfsSentinel, ← packDfsVec_zero] at h0p
                        simp [dfsHeadB, linToMatrix_mulVec, h0p.1, h0p.2.1, h0p.2.2.2.1,
                          packDfsVec_zero]
                      rw [hTeval, hBeval, add_zero, zero_add, hlast1, hpar_u, optOneHot_none,
                        dfsStep_of_backtrack G hcur hnext, dfsLayer2_ffn_pack]
                      have h0nn : ∀ i : Fin n, (0 : ℝ) ≤ (0 : Fin n → ℝ) i := fun _ ↦ le_rfl
                      rw [neg_zero, reluVec_neg_of_nonneg (oneHot_nonneg u),
                        reluVec_of_nonneg h0nn, reluVec_of_nonneg hvisV_nn,
                        reluVec_of_nonneg (oneHot_nonneg u),
                        relu_of_nonneg le_rfl, relu_of_nonneg (show (0 : ℝ) ≤ 1 by norm_num)]
                      simp [hpar_u, dfsEncodeState, visV]
                  | some p =>
                      obtain ⟨hadj_pu, hp_vis⟩ := hinv.par_edge u p hpar_u
                      have hp_ne_u : p ≠ u := fun h ↦ by
                        subst h; rw [G.loopless p] at hadj_pu; simp at hadj_pu
                      have hpar_p_ne : st.par p ≠ some p := fun h ↦ by
                        have := (hinv.par_edge p p h).1
                        rw [G.loopless p] at this; simp at this
                      obtain ⟨k0, hk0_le, hk0_cur⟩ := dfsRun_visited_appeared G s t p hp_vis
                      have hB_score_eq : ∀ idx : Fin ctx.length,
                          dotProduct ((dfsHeadB n).K.mulVec (seq1 idx))
                            ((dfsHeadB n).Q.eval
                              (seq1 ⟨ctx.length - 1, Nat.sub_lt hpos Nat.one_pos⟩)) =
                          dfsCur (seq0 idx) p + dfsFlg3 (seq0 idx) := by
                        intro idx
                        rw [dfsHeadB_score, (hseq1_pres idx).1, (hseq1_pres idx).2.2.2.2,
                          hlast1, hpar_u]
                        simp only [dfsFlg1_pack, dfsPar_pack, optOneHot_some, sub_zero, one_mul,
                          sum_oneHot, mul_one]
                        rw [show (∑ j : Fin n, dfsCur (seq0 idx) j * oneHot p j) =
                            dotProduct (dfsCur (seq0 idx)) (oneHot p) from rfl,
                          dotProduct_oneHot_right]
                      set idxB := uhaArgmax hpos (fun i ↦
                        dotProduct ((dfsHeadB n).K.mulVec (seq1 i))
                          ((dfsHeadB n).Q.eval
                            (seq1 ⟨ctx.length - 1, Nat.sub_lt hpos Nat.one_pos⟩)))
                      have hscore_k0 : dotProduct
                          ((dfsHeadB n).K.mulVec (seq1 ⟨n + 1 + k0, by omega⟩))
                          ((dfsHeadB n).Q.eval
                            (seq1 ⟨ctx.length - 1, Nat.sub_lt hpos Nat.one_pos⟩)) = 2 := by
                        rw [hB_score_eq, hseq0_cot k0 hk0_le]
                        simp [dfsEncodeState, hk0_cur]
                        norm_num
                      have hscore_ge : 2 ≤ dotProduct ((dfsHeadB n).K.mulVec (seq1 idxB))
                          ((dfsHeadB n).Q.eval
                            (seq1 ⟨ctx.length - 1, Nat.sub_lt hpos Nat.one_pos⟩)) := by
                        have hmax :=
                          ((uhaArgmax_eq_iff hpos _ idxB).mp rfl).1 ⟨n + 1 + k0, by omega⟩
                        linarith
                      have hidxB_props :
                          dfsCur (seq0 idxB) = oneHot p ∧
                          dfsPar (seq0 idxB) = optOneHot (st.par p) ∧
                          dfsNbr (seq0 idxB) = G.adjRow p := by
                        rw [hB_score_eq] at hscore_ge
                        by_cases h0 : idxB.val = 0
                        · have : idxB = ⟨0, hpos⟩ := Fin.ext h0
                          rw [this, hseq0_0, dfsSentinel, ← packDfsVec_zero] at hscore_ge
                          simp at hscore_ge; linarith
                        · by_cases hnode : idxB.val < n + 1
                          · set j : Fin n := ⟨idxB.val - 1, by omega⟩
                            have hjeq : idxB = ⟨j.val + 1, by omega⟩ :=
                              Fin.ext (by dsimp [j]; omega)
                            rw [hjeq, hseq0_node j] at hscore_ge
                            simp only [dfsNodeToken, dfsCur_pack, dfsFlg3_pack, add_zero,
                              oneHot_apply] at hscore_ge
                            split_ifs at hscore_ge <;> linarith
                          · set k : ℕ := idxB.val - (n + 1)
                            have hk : k ≤ t := by omega
                            have hkeq : idxB = ⟨n + 1 + k, by omega⟩ :=
                              Fin.ext (by dsimp [k]; omega)
                            rw [hkeq, hseq0_cot k hk] at hscore_ge ⊢
                            simp only [dfsEncodeState, dfsCur_pack, dfsPar_pack, dfsNbr_pack,
                              dfsFlg3_pack] at hscore_ge ⊢
                            have hkcur : (dfsRun G s k).cur = some p := by
                              cases hc : (dfsRun G s k).cur with
                              | none => rw [hc] at hscore_ge; simp at hscore_ge
                              | some w =>
                                  rw [hc, optOneHot_some, oneHot_apply] at hscore_ge
                                  by_cases hpw : p = w
                                  · subst hpw; rfl
                                  · simp [hpw] at hscore_ge
                            obtain ⟨stkk, closedk, hinvk, _, _⟩ := dfsRun_stackInv G s k
                            have hp_visk : (dfsRun G s k).vis p = true :=
                              (hinvk.vis_iff p).mpr
                                (Or.inl (List.mem_of_head? (hinvk.head_eq.trans hkcur)))
                            have hpar_eq : (dfsRun G s k).par p = st.par p :=
                              (dfsRun_par_stable G s hk p hp_visk).symm
                            simp [hkcur, hpar_eq]
                      have hBeval : (dfsHeadB n).eval hpos seq1 =
                          packDfsVec (-oneHot p) (-optOneHot (st.par p)) 0 0
                            (G.adjRow p) 0 0 0 0 := by
                        rw [AttentionHead.eval_eq]
                        change (dfsHeadB n).V.mulVec (seq1 idxB) = _
                        have hp := hseq1_pres idxB
                        simp [dfsHeadB, linToMatrix_mulVec, hp.1, hp.2.1, hp.2.2.2.1,
                          hidxB_props.1, hidxB_props.2.1, hidxB_props.2.2]
                      rw [hTeval, hBeval, zero_add, hlast1, hpar_u, optOneHot_some, packDfsVec_add,
                        dfsStep_of_backtrack G hcur hnext]
                      simp only [zero_add, add_zero]
                      rw [dfsLayer2_ffn_pack]
                      have hcur_rel : reluVec (-(-oneHot p + oneHot u)) = oneHot p := by
                        have : -(-oneHot p + oneHot u) = oneHot p - oneHot u := by
                          ext x; simp only [Pi.neg_apply, Pi.add_apply, Pi.sub_apply]; ring
                        rw [this]
                        exact reluVec_oneHot_sub_oneHot hp_ne_u
                      have hpar_rel :
                          reluVec (-(-optOneHot (st.par p) + oneHot p)) = optOneHot (st.par p) := by
                        have : -(-optOneHot (st.par p) + oneHot p) =
                            optOneHot (st.par p) - oneHot p := by
                          ext x; simp only [Pi.neg_apply, Pi.add_apply, Pi.sub_apply]; ring
                        rw [this]
                        exact reluVec_optOneHot_sub_oneHot hpar_p_ne
                      rw [hcur_rel, hpar_rel, reluVec_of_nonneg hvisV_nn,
                        reluVec_of_nonneg (G.adjRow_nonneg p),
                        reluVec_of_nonneg (oneHot_nonneg u),
                        relu_of_nonneg le_rfl, relu_of_nonneg (show (0 : ℝ) ≤ 1 by norm_num)]
                      simp [hpar_u, dfsEncodeState, visV]

/-- Theorem `thm:cotdfs` (`main.tex:568-570`, `778-812`): for every `n`, a single uniform
two-layer, two-head unique hard-attention Transformer decoder of dimension `6n + 3` realizes the
DFS traversal `DFS^{(t)}` on every `n`-vertex simple directed graph `G` and source `s` in
`T = 2 |R(G, s)| - 1 ≤ 2n - 1` (`O(|V| + |E|)`) chain-of-thought steps, halting with
`π_cur(y_T) = 0^n` and `π_vis(y_T)` equal to the reachability indicator from `s`. -/
theorem thm_cotdfs (n : ℕ) :
    ∃ dec : TransformerDecoder (dfsDim n) 2 2,
      RealizesViaCoT dec
        (fun (_ : SimpleDigraph n × Fin n) ↦ True)
        (fun inp ↦ dfsPrompt inp.1)
        (fun inp ↦ dfsInitToken inp.1 inp.2)
        (fun inp ↦ 2 * (inp.1.reachableFinset inp.2).card - 1)
        (fun inp t ↦ (inp.1, dfsRun inp.1 inp.2 t))
        LinearMap.id
        (fun st ↦ dfsEncodeState st.1 st.2) ∧
      ∀ (G : SimpleDigraph n) (s : Fin n),
        let T := 2 * (G.reachableFinset s).card - 1
        T ≤ 2 * n - 1 ∧
        dfsCur (dec.cotOutput (dfsPrompt G) (dfsInitToken G s) T) = 0 ∧
        ∀ v : Fin n,
          dfsVis (dec.cotOutput (dfsPrompt G) (dfsInitToken G s) T) v =
            if v ∈ G.reachableFinset s then 1 else 0 := by
  refine ⟨dfsDecoder n, ?_, ?_⟩
  · rw [realizesViaCoT_iff]
    intro inp _ t _ _
    simpa using dfsDecoder_cotOutput_eq inp.1 inp.2 t
  · intro G s
    obtain ⟨hTle, hcurT, _, hvisT⟩ := dfsRun_terminates G s
    refine ⟨hTle, ?_, ?_⟩
    · rw [dfsDecoder_cotOutput_eq]
      simp [dfsEncodeState, hcurT]
    · intro v
      rw [dfsDecoder_cotOutput_eq]
      simp only [dfsEncodeState, dfsVis_pack]
      by_cases hv : v ∈ G.reachableFinset s
      · have hv' : (dfsRun G s (2 * (G.reachableFinset s).card - 1)).vis v = true :=
          (hvisT v).mpr ((G.mem_reachableFinset s v).mp hv)
        simp [hv, hv']
      · have hv' : (dfsRun G s (2 * (G.reachableFinset s).card - 1)).vis v ≠ true := fun h ↦
          hv ((G.mem_reachableFinset s v).mpr ((hvisT v).mp h))
        simp [hv, hv']

end Papers.arxiv_2608_11716
