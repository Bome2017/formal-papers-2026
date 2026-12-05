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
public import Papers.arxiv_2608_11716.DijkstraDyn
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# CoT Realization of Tree Width (`thm:cotwidoftree`)

This module constructs the explicit uniform three-layer, single-head unique hard-attention
Transformer decoder of embedding dimension `5n + 4` that computes the tree width `treeWidth T r`
during Dijkstra / BFS simulation in `n - 1` chain-of-thought steps (`main.tex:607-609, 1340-1354`).

## Main definitions

* `twidDim`: embedding dimension `5n + 4`.
* `twidLam`: universal sentinel `n^2 + 1` strictly exceeding `totalWeight (ofSimpleGraph T)`.
* `twidPrompt`, `twidInitToken`, `twidEncodeState`: input and CoT token encodings.
* `twidDecoder`: the uniform 3-layer, 1-head Transformer decoder.

## Main results

* `twidDecoder_cotOutput_eq`: exact step-by-step simulation of Dijkstra and `bfsWidthRun` for
  `0 ≤ t < n`.
* `thm_cotwidoftree`: Theorem `thm:cotwidoftree` (`main.tex:607-609, 1340-1354`).
-/

public section

namespace Papers.arxiv_2608_11716

/-! ### Section 1: Embedding Layout (`d = 5n + 4`) -/

/-- Embedding dimension `5n + 4` for Theorem `thm:cotwidoftree` (`main.tex:1349`). -/
abbrev twidDim (n : ℕ) : ℕ := 5 * n + 4

/-- Layer 3 FFN hidden dimension `5n + 5` (adds 4 width-update hidden units to the `5n + 1`
Dijkstra coordinates, matching Lemma `lem:widsupffn`). -/
abbrev twidFF3Dim (n : ℕ) : ℕ := 5 * n + 5

/-- Universal sentinel `λ = n^2 + 1` strictly exceeding `totalWeight (ofSimpleGraph T)` for every
`n`-vertex simple graph `T`. -/
def twidLam (n : ℕ) : ℝ := (n : ℝ) * n + 1

theorem twidLam_pos (n : ℕ) : 0 < twidLam n := by
  unfold twidLam; positivity

theorem totalWeight_ofSimpleGraph_lt_twidLam {n : ℕ} (T : SimpleGraph (Fin n))
    [DecidableRel T.Adj] :
    (WeightedDigraph.ofSimpleGraph T).totalWeight < twidLam n := by
  have h := WeightedDigraph.totalWeight_ofSimpleGraph_le T
  unfold twidLam
  linarith

/-- Block selector `π_cur`. -/
def twidCur {n : ℕ} (x : Fin (twidDim n) → ℝ) : Fin n → ℝ :=
  fun i ↦ x ⟨i.val, by have := i.isLt; dsimp only [twidDim]; omega⟩

/-- Scalar selector `π_crd`. -/
def twidCrd {n : ℕ} (x : Fin (twidDim n) → ℝ) : ℝ :=
  x ⟨n, by dsimp only [twidDim]; omega⟩

/-- Block selector `π_vis`. -/
def twidVis {n : ℕ} (x : Fin (twidDim n) → ℝ) : Fin n → ℝ :=
  fun i ↦ x ⟨n + 1 + i.val, by have := i.isLt; dsimp only [twidDim]; omega⟩

/-- Block selector `π_wei`. -/
def twidWei {n : ℕ} (x : Fin (twidDim n) → ℝ) : Fin n → ℝ :=
  fun i ↦ x ⟨2 * n + 1 + i.val, by have := i.isLt; dsimp only [twidDim]; omega⟩

/-- Block selector `π_dis`. -/
def twidDis {n : ℕ} (x : Fin (twidDim n) → ℝ) : Fin n → ℝ :=
  fun i ↦ x ⟨3 * n + 1 + i.val, by have := i.isLt; dsimp only [twidDim]; omega⟩

/-- Block selector `π_buf`. -/
def twidBuf {n : ℕ} (x : Fin (twidDim n) → ℝ) : Fin n → ℝ :=
  fun i ↦ x ⟨4 * n + 1 + i.val, by have := i.isLt; dsimp only [twidDim]; omega⟩

/-- Scalar depth-increment selector `π_dif`. -/
def twidDif {n : ℕ} (x : Fin (twidDim n) → ℝ) : ℝ :=
  x ⟨5 * n + 1, by dsimp only [twidDim]; omega⟩

/-- Scalar current-level width selector `π_twd`. -/
def twidTwd {n : ℕ} (x : Fin (twidDim n) → ℝ) : ℝ :=
  x ⟨5 * n + 2, by dsimp only [twidDim]; omega⟩

/-- Scalar maximum-width selector `π_mwd`. -/
def twidMwd {n : ℕ} (x : Fin (twidDim n) → ℝ) : ℝ :=
  x ⟨5 * n + 3, by dsimp only [twidDim]; omega⟩

@[simp] theorem twidCur_add {n : ℕ} (x y : Fin (twidDim n) → ℝ) :
    twidCur (x + y) = twidCur x + twidCur y := by rfl
@[simp] theorem twidCur_smul {n : ℕ} (a : ℝ) (x : Fin (twidDim n) → ℝ) :
    twidCur (a • x) = a • twidCur x := by rfl
@[simp] theorem twidCrd_add {n : ℕ} (x y : Fin (twidDim n) → ℝ) :
    twidCrd (x + y) = twidCrd x + twidCrd y := by rfl
@[simp] theorem twidCrd_smul {n : ℕ} (a : ℝ) (x : Fin (twidDim n) → ℝ) :
    twidCrd (a • x) = a * twidCrd x := by rfl
@[simp] theorem twidVis_add {n : ℕ} (x y : Fin (twidDim n) → ℝ) :
    twidVis (x + y) = twidVis x + twidVis y := by rfl
@[simp] theorem twidVis_smul {n : ℕ} (a : ℝ) (x : Fin (twidDim n) → ℝ) :
    twidVis (a • x) = a • twidVis x := by rfl
@[simp] theorem twidWei_add {n : ℕ} (x y : Fin (twidDim n) → ℝ) :
    twidWei (x + y) = twidWei x + twidWei y := by rfl
@[simp] theorem twidWei_smul {n : ℕ} (a : ℝ) (x : Fin (twidDim n) → ℝ) :
    twidWei (a • x) = a • twidWei x := by rfl
@[simp] theorem twidDis_add {n : ℕ} (x y : Fin (twidDim n) → ℝ) :
    twidDis (x + y) = twidDis x + twidDis y := by rfl
@[simp] theorem twidDis_smul {n : ℕ} (a : ℝ) (x : Fin (twidDim n) → ℝ) :
    twidDis (a • x) = a • twidDis x := by rfl
@[simp] theorem twidBuf_add {n : ℕ} (x y : Fin (twidDim n) → ℝ) :
    twidBuf (x + y) = twidBuf x + twidBuf y := by rfl
@[simp] theorem twidBuf_smul {n : ℕ} (a : ℝ) (x : Fin (twidDim n) → ℝ) :
    twidBuf (a • x) = a • twidBuf x := by rfl
@[simp] theorem twidDif_add {n : ℕ} (x y : Fin (twidDim n) → ℝ) :
    twidDif (x + y) = twidDif x + twidDif y := by rfl
@[simp] theorem twidDif_smul {n : ℕ} (a : ℝ) (x : Fin (twidDim n) → ℝ) :
    twidDif (a • x) = a * twidDif x := by rfl
@[simp] theorem twidTwd_add {n : ℕ} (x y : Fin (twidDim n) → ℝ) :
    twidTwd (x + y) = twidTwd x + twidTwd y := by rfl
@[simp] theorem twidTwd_smul {n : ℕ} (a : ℝ) (x : Fin (twidDim n) → ℝ) :
    twidTwd (a • x) = a * twidTwd x := by rfl
@[simp] theorem twidMwd_add {n : ℕ} (x y : Fin (twidDim n) → ℝ) :
    twidMwd (x + y) = twidMwd x + twidMwd y := by rfl
@[simp] theorem twidMwd_smul {n : ℕ} (a : ℝ) (x : Fin (twidDim n) → ℝ) :
    twidMwd (a • x) = a * twidMwd x := by rfl

/-- Pack `[cur ‖ crd ‖ vis ‖ wei ‖ dis ‖ buf ‖ dif ‖ twd ‖ mwd]` into `ℝ^{5n + 4}`. -/
def packTwidVec {n : ℕ} (cur : Fin n → ℝ) (crd : ℝ) (vis wei dis buf : Fin n → ℝ)
    (dif twd mwd : ℝ) : Fin (twidDim n) → ℝ := fun k ↦
  if h0 : k.val < n then cur ⟨k.val, h0⟩
  else if h0' : k.val = n then crd
  else if h1 : k.val < 2 * n + 1 then vis ⟨k.val - (n + 1), by omega⟩
  else if h2 : k.val < 3 * n + 1 then wei ⟨k.val - (2 * n + 1), by omega⟩
  else if h3 : k.val < 4 * n + 1 then dis ⟨k.val - (3 * n + 1), by omega⟩
  else if h4 : k.val < 5 * n + 1 then buf ⟨k.val - (4 * n + 1), by omega⟩
  else if h5 : k.val = 5 * n + 1 then dif
  else if h6 : k.val = 5 * n + 2 then twd
  else mwd

@[simp] theorem twidCur_pack {n : ℕ} (cur : Fin n → ℝ) (crd : ℝ) (vis wei dis buf : Fin n → ℝ)
    (dif twd mwd : ℝ) :
    twidCur (packTwidVec cur crd vis wei dis buf dif twd mwd) = cur := by
  ext i; simp [twidCur, packTwidVec, i.isLt]

@[simp] theorem twidCrd_pack {n : ℕ} (cur : Fin n → ℝ) (crd : ℝ) (vis wei dis buf : Fin n → ℝ)
    (dif twd mwd : ℝ) :
    twidCrd (packTwidVec cur crd vis wei dis buf dif twd mwd) = crd := by
  unfold twidCrd packTwidVec; simp

@[simp] theorem twidVis_pack {n : ℕ} (cur : Fin n → ℝ) (crd : ℝ) (vis wei dis buf : Fin n → ℝ)
    (dif twd mwd : ℝ) :
    twidVis (packTwidVec cur crd vis wei dis buf dif twd mwd) = vis := by
  ext i; unfold twidVis packTwidVec
  have h0 : ¬ (n + 1 + i.val < n) := by omega
  have h1 : n + 1 + i.val ≠ n := by omega
  have h2 : n + 1 + i.val < 2 * n + 1 := by omega
  simp [h0, h1, h2]

@[simp] theorem twidWei_pack {n : ℕ} (cur : Fin n → ℝ) (crd : ℝ) (vis wei dis buf : Fin n → ℝ)
    (dif twd mwd : ℝ) :
    twidWei (packTwidVec cur crd vis wei dis buf dif twd mwd) = wei := by
  ext i; unfold twidWei packTwidVec
  have h0 : ¬ (2 * n + 1 + i.val < n) := by omega
  have h1 : 2 * n + 1 + i.val ≠ n := by omega
  have h2 : ¬ (2 * n + 1 + i.val < 2 * n + 1) := by omega
  have h3 : 2 * n + 1 + i.val < 3 * n + 1 := by omega
  simp [h0, h1, h2, h3]

@[simp] theorem twidDis_pack {n : ℕ} (cur : Fin n → ℝ) (crd : ℝ) (vis wei dis buf : Fin n → ℝ)
    (dif twd mwd : ℝ) :
    twidDis (packTwidVec cur crd vis wei dis buf dif twd mwd) = dis := by
  ext i; unfold twidDis packTwidVec
  have h0 : ¬ (3 * n + 1 + i.val < n) := by omega
  have h1 : 3 * n + 1 + i.val ≠ n := by omega
  have h2 : ¬ (3 * n + 1 + i.val < 2 * n + 1) := by omega
  have h3 : ¬ (3 * n + 1 + i.val < 3 * n + 1) := by omega
  have h4 : 3 * n + 1 + i.val < 4 * n + 1 := by omega
  simp [h0, h1, h2, h3, h4]

@[simp] theorem twidBuf_pack {n : ℕ} (cur : Fin n → ℝ) (crd : ℝ) (vis wei dis buf : Fin n → ℝ)
    (dif twd mwd : ℝ) :
    twidBuf (packTwidVec cur crd vis wei dis buf dif twd mwd) = buf := by
  ext i; unfold twidBuf packTwidVec
  have h0 : ¬ (4 * n + 1 + i.val < n) := by omega
  have h1 : 4 * n + 1 + i.val ≠ n := by omega
  have h2 : ¬ (4 * n + 1 + i.val < 2 * n + 1) := by omega
  have h3 : ¬ (4 * n + 1 + i.val < 3 * n + 1) := by omega
  have h4 : ¬ (4 * n + 1 + i.val < 4 * n + 1) := by omega
  have h5 : 4 * n + 1 + i.val < 5 * n + 1 := by omega
  simp [h0, h1, h2, h3, h4, h5]

@[simp] theorem twidDif_pack {n : ℕ} (cur : Fin n → ℝ) (crd : ℝ) (vis wei dis buf : Fin n → ℝ)
    (dif twd mwd : ℝ) :
    twidDif (packTwidVec cur crd vis wei dis buf dif twd mwd) = dif := by
  unfold twidDif packTwidVec
  have h0 : ¬ (5 * n + 1 < n) := by omega
  have h1 : 5 * n + 1 ≠ n := by omega
  have h2 : ¬ (5 * n + 1 < 2 * n + 1) := by omega
  have h3 : ¬ (5 * n + 1 < 3 * n + 1) := by omega
  have h4 : ¬ (5 * n + 1 < 4 * n + 1) := by omega
  simp [h0, h1, h2, h3, h4]

@[simp] theorem twidTwd_pack {n : ℕ} (cur : Fin n → ℝ) (crd : ℝ) (vis wei dis buf : Fin n → ℝ)
    (dif twd mwd : ℝ) :
    twidTwd (packTwidVec cur crd vis wei dis buf dif twd mwd) = twd := by
  unfold twidTwd packTwidVec
  have h0 : ¬ (5 * n + 2 < n) := by omega
  have h1 : 5 * n + 2 ≠ n := by omega
  have h2 : ¬ (5 * n + 2 < 2 * n + 1) := by omega
  have h3 : ¬ (5 * n + 2 < 3 * n + 1) := by omega
  have h4 : ¬ (5 * n + 2 < 4 * n + 1) := by omega
  have h5 : ¬ (5 * n + 2 < 5 * n + 1) := by omega
  simp [h0, h1, h2, h3, h4, h5]

@[simp] theorem twidMwd_pack {n : ℕ} (cur : Fin n → ℝ) (crd : ℝ) (vis wei dis buf : Fin n → ℝ)
    (dif twd mwd : ℝ) :
    twidMwd (packTwidVec cur crd vis wei dis buf dif twd mwd) = mwd := by
  unfold twidMwd packTwidVec
  have h0 : ¬ (5 * n + 3 < n) := by omega
  have h1 : 5 * n + 3 ≠ n := by omega
  have h2 : ¬ (5 * n + 3 < 2 * n + 1) := by omega
  have h3 : ¬ (5 * n + 3 < 3 * n + 1) := by omega
  have h4 : ¬ (5 * n + 3 < 4 * n + 1) := by omega
  have h5 : ¬ (5 * n + 3 < 5 * n + 1) := by omega
  simp [h0, h1, h2, h3, h4, h5]

theorem packTwidVec_add {n : ℕ} (c₁ : Fin n → ℝ) (r₁ : ℝ) (v₁ w₁ d₁ b₁ : Fin n → ℝ)
    (df₁ tw₁ mw₁ : ℝ) (c₂ : Fin n → ℝ) (r₂ : ℝ) (v₂ w₂ d₂ b₂ : Fin n → ℝ) (df₂ tw₂ mw₂ : ℝ) :
    packTwidVec c₁ r₁ v₁ w₁ d₁ b₁ df₁ tw₁ mw₁ + packTwidVec c₂ r₂ v₂ w₂ d₂ b₂ df₂ tw₂ mw₂ =
      packTwidVec (c₁ + c₂) (r₁ + r₂) (v₁ + v₂) (w₁ + w₂) (d₁ + d₂) (b₁ + b₂)
        (df₁ + df₂) (tw₁ + tw₂) (mw₁ + mw₂) := by
  ext k; unfold packTwidVec; simp only [Pi.add_apply]; split_ifs <;> rfl

theorem packTwidVec_smul {n : ℕ} (a : ℝ) (c : Fin n → ℝ) (r : ℝ) (v w d b : Fin n → ℝ)
    (df tw mw : ℝ) :
    a • packTwidVec c r v w d b df tw mw =
      packTwidVec (a • c) (a * r) (a • v) (a • w) (a • d) (a • b)
        (a * df) (a * tw) (a * mw) := by
  ext k; unfold packTwidVec; simp only [Pi.smul_apply, smul_eq_mul]; split_ifs <;> rfl

theorem reluVec_packTwidVec {n : ℕ} (c : Fin n → ℝ) (r : ℝ) (v w d b : Fin n → ℝ)
    (df tw mw : ℝ) :
    reluVec (packTwidVec c r v w d b df tw mw) =
      packTwidVec (reluVec c) (relu r) (reluVec v) (reluVec w) (reluVec d) (reluVec b)
        (relu df) (relu tw) (relu mw) := by
  ext k; unfold packTwidVec; simp only [reluVec_apply]; split_ifs <;> rfl

/-- Layer 3 hidden vector packer: `5n + 1` pass-through coordinates plus 4 width-update units. -/
private def packTwidFF3 {n : ℕ} (cur : Fin n → ℝ) (crd : ℝ) (vis wei dis buf : Fin n → ℝ)
    (h0 h1 h2 h3 : ℝ) : Fin (twidFF3Dim n) → ℝ := fun k ↦
  if c0 : k.val < n then cur ⟨k.val, c0⟩
  else if c0' : k.val = n then crd
  else if c1 : k.val < 2 * n + 1 then vis ⟨k.val - (n + 1), by omega⟩
  else if c2 : k.val < 3 * n + 1 then wei ⟨k.val - (2 * n + 1), by omega⟩
  else if c3 : k.val < 4 * n + 1 then dis ⟨k.val - (3 * n + 1), by omega⟩
  else if c4 : k.val < 5 * n + 1 then buf ⟨k.val - (4 * n + 1), by omega⟩
  else if c5 : k.val = 5 * n + 1 then h0
  else if c6 : k.val = 5 * n + 2 then h1
  else if c7 : k.val = 5 * n + 3 then h2
  else h3

private theorem packTwidFF3_add {n : ℕ} (c₁ : Fin n → ℝ) (r₁ : ℝ) (v₁ w₁ d₁ b₁ : Fin n → ℝ)
    (a₁ b₁' c₁' d₁' : ℝ) (c₂ : Fin n → ℝ) (r₂ : ℝ) (v₂ w₂ d₂ b₂ : Fin n → ℝ)
    (a₂ b₂' c₂' d₂' : ℝ) :
    packTwidFF3 c₁ r₁ v₁ w₁ d₁ b₁ a₁ b₁' c₁' d₁' +
        packTwidFF3 c₂ r₂ v₂ w₂ d₂ b₂ a₂ b₂' c₂' d₂' =
      packTwidFF3 (c₁ + c₂) (r₁ + r₂) (v₁ + v₂) (w₁ + w₂) (d₁ + d₂) (b₁ + b₂)
        (a₁ + a₂) (b₁' + b₂') (c₁' + c₂') (d₁' + d₂') := by
  ext k; unfold packTwidFF3; simp only [Pi.add_apply]
  by_cases h0 : k.val < n
  · rw [dite_eq_left h0, dite_eq_left h0, dite_eq_left h0]
  rw [dite_eq_right h0, dite_eq_right h0, dite_eq_right h0]
  by_cases h0' : k.val = n
  · rw [dite_eq_left h0', dite_eq_left h0', dite_eq_left h0']
  rw [dite_eq_right h0', dite_eq_right h0', dite_eq_right h0']
  by_cases h1 : k.val < 2 * n + 1
  · rw [dite_eq_left h1, dite_eq_left h1, dite_eq_left h1]
  rw [dite_eq_right h1, dite_eq_right h1, dite_eq_right h1]
  by_cases h2 : k.val < 3 * n + 1
  · rw [dite_eq_left h2, dite_eq_left h2, dite_eq_left h2]
  rw [dite_eq_right h2, dite_eq_right h2, dite_eq_right h2]
  by_cases h3 : k.val < 4 * n + 1
  · rw [dite_eq_left h3, dite_eq_left h3, dite_eq_left h3]
  rw [dite_eq_right h3, dite_eq_right h3, dite_eq_right h3]
  by_cases h4 : k.val < 5 * n + 1
  · rw [dite_eq_left h4, dite_eq_left h4, dite_eq_left h4]
  rw [dite_eq_right h4, dite_eq_right h4, dite_eq_right h4]
  by_cases h5 : k.val = 5 * n + 1
  · rw [dite_eq_left h5, dite_eq_left h5, dite_eq_left h5]
  rw [dite_eq_right h5, dite_eq_right h5, dite_eq_right h5]
  by_cases h6 : k.val = 5 * n + 2
  · rw [dite_eq_left h6, dite_eq_left h6, dite_eq_left h6]
  rw [dite_eq_right h6, dite_eq_right h6, dite_eq_right h6]
  by_cases h7 : k.val = 5 * n + 3
  · rw [dite_eq_left h7, dite_eq_left h7, dite_eq_left h7]
  · rw [dite_eq_right h7, dite_eq_right h7, dite_eq_right h7]

private theorem packTwidFF3_smul {n : ℕ} (s : ℝ) (c : Fin n → ℝ) (r : ℝ) (v w d b : Fin n → ℝ)
    (h0 h1 h2 h3 : ℝ) :
    s • packTwidFF3 c r v w d b h0 h1 h2 h3 =
      packTwidFF3 (s • c) (s * r) (s • v) (s • w) (s • d) (s • b)
        (s * h0) (s * h1) (s * h2) (s * h3) := by
  ext k; unfold packTwidFF3; simp only [Pi.smul_apply, smul_eq_mul]; split_ifs <;> rfl

private theorem reluVec_packTwidFF3 {n : ℕ} (c : Fin n → ℝ) (r : ℝ) (v w d b : Fin n → ℝ)
    (h0 h1 h2 h3 : ℝ) :
    reluVec (packTwidFF3 c r v w d b h0 h1 h2 h3) =
      packTwidFF3 (reluVec c) (relu r) (reluVec v) (reluVec w) (reluVec d) (reluVec b)
        (relu h0) (relu h1) (relu h2) (relu h3) := by
  ext k; unfold packTwidFF3; simp only [reluVec_apply]; split_ifs <;> rfl

/-! ### Section 2: Prompt, Expected Tokens, and Three-Layer Single-Head Decoder -/

/-- Graph vertex prompt token `x_i` (`main.tex:1347`). -/
def twidNodeToken {n : ℕ} (T : SimpleGraph (Fin n)) [DecidableRel T.Adj] (i : Fin n) :
    Fin (twidDim n) → ℝ :=
  packTwidVec (oneHot i) (-twidLam n) 0
    ((WeightedDigraph.ofSimpleGraph T).edgeRow (twidLam n) i) (fun _ ↦ twidLam n) 0 0 0 0

/-- Prompt `[x_0, ..., x_{n-1}]` for an `n`-vertex tree `T`. -/
def twidPrompt {n : ℕ} (T : SimpleGraph (Fin n)) [DecidableRel T.Adj] :
    List (Fin (twidDim n) → ℝ) :=
  (List.finRange n).map (twidNodeToken T)

theorem twidPrompt_length {n : ℕ} (T : SimpleGraph (Fin n)) [DecidableRel T.Adj] :
    (twidPrompt T).length = n := by
  simp [twidPrompt]

theorem twidPrompt_getElem {n : ℕ} (T : SimpleGraph (Fin n)) [DecidableRel T.Adj] (i : Fin n) :
    (twidPrompt T)[i.val]'(by rw [twidPrompt_length]; exact i.isLt) = twidNodeToken T i := by
  simp [twidPrompt]

/-- Expected `t`-th CoT token `y_t` combining `dijkstraRun` and `bfsWidthRun`. -/
noncomputable def twidEncodeState {n : ℕ} (T : SimpleGraph (Fin n)) [DecidableRel T.Adj]
    (r : Fin n) (t : ℕ) : Fin (twidDim n) → ℝ :=
  let st := dijkstraRun (WeightedDigraph.ofSimpleGraph T) (twidLam n) r t
  let w := bfsWidthRun T (twidLam n) r t
  packTwidVec (oneHot st.cur) (st.dis st.cur) (fun j ↦ if st.vis j then 1 else 0)
    0 st.dis 0 0 (w.1 : ℝ) (w.2 : ℝ)

/-- Initial CoT token `y_0 = [ỹ_0 ‖ 0 ‖ 1 ‖ 1]` (`main.tex:1347`). -/
def twidInitToken (n : ℕ) (r : Fin n) : Fin (twidDim n) → ℝ :=
  packTwidVec (oneHot r) 0 (fun j ↦ if j = r then 1 else 0) 0
    (fun j ↦ if j = r then 0 else twidLam n) 0 0 1 1

/-- Layer 1 Head 0 (`main.tex:1351`): matches `cur` against `cur`, copies `wei`. -/
def twidHead1 (n : ℕ) : AttentionHead (twidDim n) n (twidDim n) where
  Q := BilinProj.ofLinear
    { toFun := twidCur
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  K := linToMatrix
    { toFun := twidCur
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  V := linToMatrix
    { toFun := fun v ↦ packTwidVec 0 0 0 (twidWei v) 0 0 0 0 0
      map_add' := fun x y ↦ by simp [packTwidVec_add]
      map_smul' := fun a x ↦ by simp [packTwidVec_smul] }

/-- Layer 1 FFN projections `W₁^{(1)}, W₂^{(1)}` (relaxation + preserving `dif, twd, mwd`). -/
def twidW1_1 (n : ℕ) : BilinProj (twidDim n) (twidDim n) :=
  BilinProj.ofLinear
    { toFun := fun v ↦
        packTwidVec (twidCur v) (twidCrd v) (twidVis v)
          (fun j ↦ twidDis v j - twidCrd v - twidWei v j) (twidDis v) (twidBuf v)
          (twidDif v) (twidTwd v) (twidMwd v)
      map_add' := fun x y ↦ by
        simp only [twidCur_add, twidCrd_add, twidVis_add, twidWei_add, twidDis_add, twidBuf_add,
          twidDif_add, twidTwd_add, twidMwd_add, packTwidVec_add]
        congr 1; ext j; simp only [Pi.add_apply]; ring
      map_smul' := fun a x ↦ by
        simp only [twidCur_smul, twidCrd_smul, twidVis_smul, twidWei_smul, twidDis_smul,
          twidBuf_smul, twidDif_smul, twidTwd_smul, twidMwd_smul, packTwidVec_smul,
          RingHom.id_apply]
        congr 1; ext j; simp only [Pi.smul_apply, smul_eq_mul]; ring }

/-- Layer 1 FFN second projection `W₂^{(1)}` for `twidDecoder`. -/
def twidW2_1 (n : ℕ) : BilinProj (twidDim n) (twidDim n) :=
  BilinProj.ofLinear
    { toFun := fun v ↦
        packTwidVec (twidCur v) (twidCrd v) (twidVis v) 0 (twidDis v - twidWei v) (twidBuf v)
          (twidDif v) (twidTwd v) (twidMwd v)
      map_add' := fun x y ↦ by
        simp only [twidCur_add, twidCrd_add, twidVis_add, twidWei_add, twidDis_add, twidBuf_add,
          twidDif_add, twidTwd_add, twidMwd_add, packTwidVec_add, add_zero]
        congr 1; ext j; simp only [Pi.sub_apply, Pi.add_apply]; ring
      map_smul' := fun a x ↦ by
        simp only [twidCur_smul, twidCrd_smul, twidVis_smul, twidWei_smul, twidDis_smul,
          twidBuf_smul, twidDif_smul, twidTwd_smul, twidMwd_smul, packTwidVec_smul, smul_zero,
          RingHom.id_apply]
        congr 1; ext j; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring }

/-- Layer 1 of `twidDecoder`. -/
def twidLayer1 (n : ℕ) : DecoderLayer (twidDim n) 1 where
  dK := n
  dV := twidDim n
  dFF := twidDim n
  heads := ![twidHead1 n]
  W_O := Matrix.of fun i p ↦ if p.2 = i then 1 else 0
  W1 := twidW1_1 n
  W2 := twidW2_1 n

/-- Layer 2 Head 0 (`main.tex:1351`): Dijkstra argmin over unvisited nodes. -/
def twidHead2 (n : ℕ) : AttentionHead (twidDim n) n (twidDim n) where
  Q :=
    { bilin := LinearMap.mk₂ ℝ
        (fun x y j ↦ twidVis x j * twidDis y j)
        (fun x₁ x₂ y ↦ by ext j; simp only [twidVis_add, Pi.add_apply]; ring)
        (fun a x y ↦ by ext j; simp only [twidVis_smul, Pi.smul_apply, smul_eq_mul]; ring)
        (fun x y₁ y₂ ↦ by ext j; simp only [twidDis_add, Pi.add_apply]; ring)
        (fun a x y ↦ by ext j; simp only [twidDis_smul, Pi.smul_apply, smul_eq_mul]; ring)
      linear :=
        { toFun := fun v j ↦ -(twidLam n * twidVis v j + twidDis v j)
          map_add' := fun x y ↦ by
            ext j; simp only [twidVis_add, twidDis_add, Pi.add_apply]; ring
          map_smul' := fun a x ↦ by
            ext j; simp only [twidVis_smul, twidDis_smul, Pi.smul_apply, smul_eq_mul,
              RingHom.id_apply]; ring }
      bias := fun _ ↦ twidLam n }
  K := linToMatrix
    { toFun := twidCur
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  V := linToMatrix
    { toFun := fun v ↦ packTwidVec (-twidCur v) 0 (twidCur v) 0 0 (twidCur v) 0 0 0
      map_add' := fun x y ↦ by
        simp only [twidCur_add, packTwidVec_add, add_zero, neg_add_rev]
        congr 1; exact add_comm _ _
      map_smul' := fun a x ↦ by simp [packTwidVec_smul, smul_neg] }

/-- Layer 2 FFN: `W₁^{(2)}` extracts `dis'[jstar]` into `buf`, and `W₂^{(2)}` writes
`crd ← ∑ buf` and `dif ← ∑ buf - crd` (`main.tex:1351`). -/
def twidW1_2 (n : ℕ) : BilinProj (twidDim n) (twidDim n) :=
  BilinProj.ofLinear
    { toFun := fun v ↦
        packTwidVec (-twidCur v) (twidCrd v) (twidVis v) (twidWei v) (twidDis v)
          (fun i ↦ twidDis v i + twidLam n * twidBuf v i - twidLam n * ∑ j : Fin n, twidBuf v j)
          (twidDif v) (twidTwd v) (twidMwd v)
      map_add' := fun x y ↦ by
        simp only [twidCur_add, twidCrd_add, twidVis_add, twidWei_add, twidDis_add, twidBuf_add,
          twidDif_add, twidTwd_add, twidMwd_add, packTwidVec_add, neg_add_rev]
        congr 1
        · exact add_comm _ _
        · ext i; simp only [Pi.add_apply, Finset.sum_add_distrib]; ring
      map_smul' := fun a x ↦ by
        simp only [twidCur_smul, twidCrd_smul, twidVis_smul, twidWei_smul, twidDis_smul,
          twidBuf_smul, twidDif_smul, twidTwd_smul, twidMwd_smul, packTwidVec_smul, smul_neg,
          RingHom.id_apply]
        congr 1; ext i; simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]; ring }

/-- Layer 2 FFN second projection `W₂^{(2)}` for `twidDecoder`. -/
def twidW2_2 (n : ℕ) : BilinProj (twidDim n) (twidDim n) :=
  BilinProj.ofLinear
    { toFun := fun v ↦
        packTwidVec (twidCur v) (∑ i : Fin n, twidBuf v i) (twidVis v) (twidWei v) (twidDis v) 0
          ((∑ i : Fin n, twidBuf v i) - twidCrd v) (twidTwd v) (twidMwd v)
      map_add' := fun x y ↦ by
        simp only [twidCur_add, twidCrd_add, twidVis_add, twidWei_add, twidDis_add, twidBuf_add,
          twidTwd_add, twidMwd_add, packTwidVec_add, add_zero, Pi.add_apply,
          Finset.sum_add_distrib]
        congr 1; ring
      map_smul' := fun a x ↦ by
        simp only [twidCur_smul, twidCrd_smul, twidVis_smul, twidWei_smul, twidDis_smul,
          twidBuf_smul, twidTwd_smul, twidMwd_smul, packTwidVec_smul, smul_zero, Pi.smul_apply,
          smul_eq_mul, ← Finset.mul_sum, RingHom.id_apply]
        congr 1; ring }

/-- Layer 2 of `twidDecoder`. -/
def twidLayer2 (n : ℕ) : DecoderLayer (twidDim n) 1 where
  dK := n
  dV := twidDim n
  dFF := twidDim n
  heads := ![twidHead2 n]
  W_O := Matrix.of fun i p ↦ if p.2 = i then 1 else 0
  W1 := twidW1_2 n
  W2 := twidW2_2 n

/-- Layer 3 FFN implementing Lemma `lem:widsupffn` (`main.tex:1336, 1353`) with `V_max = n` and
clearing `dif ← 0`. -/
def twidW1_3 (n : ℕ) : BilinProj (twidDim n) (twidFF3Dim n) where
  bilin := 0
  linear :=
    { toFun := fun v ↦
        packTwidFF3 (twidCur v) (twidCrd v) (twidVis v) (twidWei v) (twidDis v) (twidBuf v)
          (twidDif v)
          (-(n : ℝ) * twidDif v + twidTwd v)
          (twidMwd v)
          (-(n : ℝ) * twidDif v + twidTwd v - twidMwd v)
      map_add' := fun x y ↦ by
        simp only [twidCur_add, twidCrd_add, twidVis_add, twidWei_add, twidDis_add, twidBuf_add,
          twidDif_add, twidTwd_add, twidMwd_add, packTwidFF3_add]
        congr 1 <;> ring
      map_smul' := fun a x ↦ by
        simp only [twidCur_smul, twidCrd_smul, twidVis_smul, twidWei_smul, twidDis_smul,
          twidBuf_smul, twidDif_smul, twidTwd_smul, twidMwd_smul, packTwidFF3_smul,
          RingHom.id_apply]
        congr 1 <;> ring }
  bias := packTwidFF3 0 0 0 0 0 0 0 0 0 1

/-- Layer 3 FFN second projection `W₂^{(3)}` for `twidDecoder`. -/
def twidW2_3 (n : ℕ) : BilinProj (twidFF3Dim n) (twidDim n) where
  bilin := 0
  linear :=
    { toFun := fun h ↦
        packTwidVec
          (fun i ↦ h ⟨i.val, by have := i.isLt; dsimp only [twidFF3Dim]; omega⟩)
          (h ⟨n, by dsimp only [twidFF3Dim]; omega⟩)
          (fun i ↦ h ⟨n + 1 + i.val, by have := i.isLt; dsimp only [twidFF3Dim]; omega⟩)
          (fun i ↦ h ⟨2 * n + 1 + i.val, by have := i.isLt; dsimp only [twidFF3Dim]; omega⟩)
          (fun i ↦ h ⟨3 * n + 1 + i.val, by have := i.isLt; dsimp only [twidFF3Dim]; omega⟩)
          (fun i ↦ h ⟨4 * n + 1 + i.val, by have := i.isLt; dsimp only [twidFF3Dim]; omega⟩)
          0
          (h ⟨5 * n + 2, by dsimp only [twidFF3Dim]; omega⟩)
          (h ⟨5 * n + 3, by dsimp only [twidFF3Dim]; omega⟩ +
            h ⟨5 * n + 4, by dsimp only [twidFF3Dim]; omega⟩)
      map_add' := fun x y ↦ by
        simp only [Pi.add_apply, packTwidVec_add, add_zero]
        congr 1; ring
      map_smul' := fun a x ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, packTwidVec_smul, mul_zero, RingHom.id_apply]
        congr 1; ring }
  bias := packTwidVec 0 0 0 0 0 0 0 1 0

/-- Layer 3 of `twidDecoder`. -/
def twidLayer3 (n : ℕ) : DecoderLayer (twidDim n) 1 :=
  DecoderLayer.trivialAttn (twidDim n) 1 (twidFF3Dim n) (twidW1_3 n) (twidW2_3 n)

/-- Uniform three-layer, single-head Transformer decoder for tree width (`thm:cotwidoftree`,
`main.tex:1340-1354`) on all `n`-vertex trees. -/
def twidDecoder (n : ℕ) : TransformerDecoder (twidDim n) 3 1 where
  layers := ![twidLayer1 n, twidLayer2 n, twidLayer3 n]

/-! ### Section 3: Step-by-Step Verification (`thm:cotwidoftree`) -/

private theorem twidLayer1_attnOut_eq {n m : ℕ} (hm : 0 < m)
    (seq : Fin m → Fin (twidDim n) → ℝ) :
    (twidLayer1 n).attnOut hm seq = (twidHead1 n).eval hm seq := by
  rw [DecoderLayer.attnOut_oneHead]
  ext i
  change (∑ x : Fin (twidDim n), (if x = i then (1 : ℝ) else 0) * (twidHead1 n).eval hm seq x) =
    (twidHead1 n).eval hm seq i
  simp

private theorem twidLayer2_attnOut_eq {n m : ℕ} (hm : 0 < m)
    (seq : Fin m → Fin (twidDim n) → ℝ) :
    (twidLayer2 n).attnOut hm seq = (twidHead2 n).eval hm seq := by
  rw [DecoderLayer.attnOut_oneHead]
  ext i
  change (∑ x : Fin (twidDim n), (if x = i then (1 : ℝ) else 0) * (twidHead2 n).eval hm seq x) =
    (twidHead2 n).eval hm seq i
  simp

private theorem twidLayer1_ffn_pack {n : ℕ} (cur : Fin n → ℝ) (crd : ℝ)
    (vis wei dis buf : Fin n → ℝ) (dif twd mwd : ℝ) :
    (twidLayer1 n).W2.eval (reluVec ((twidLayer1 n).W1.eval
      (packTwidVec cur crd vis wei dis buf dif twd mwd))) =
      packTwidVec (reluVec cur) (relu crd) (reluVec vis) 0
        (reluVec dis - reluVec (fun j ↦ dis j - crd - wei j)) (reluVec buf)
        (relu dif) (relu twd) (relu mwd) := by
  change (twidW2_1 n).eval (reluVec ((twidW1_1 n).eval
    (packTwidVec cur crd vis wei dis buf dif twd mwd))) = _
  simp [twidW1_1, twidW2_1, BilinProj.eval_ofLinear, reluVec_packTwidVec]

private theorem twidLayer2_ffn_pack {n : ℕ} (cur : Fin n → ℝ) (crd : ℝ)
    (vis wei dis buf : Fin n → ℝ) (dif twd mwd : ℝ) :
    (twidLayer2 n).W2.eval (reluVec ((twidLayer2 n).W1.eval
      (packTwidVec cur crd vis wei dis buf dif twd mwd))) =
      let s := ∑ i : Fin n, relu (dis i + twidLam n * buf i - twidLam n * ∑ j : Fin n, buf j)
      packTwidVec (reluVec (-cur)) s (reluVec vis) (reluVec wei) (reluVec dis) 0
        (s - relu crd) (relu twd) (relu mwd) := by
  change (twidW2_2 n).eval (reluVec ((twidW1_2 n).eval
    (packTwidVec cur crd vis wei dis buf dif twd mwd))) = _
  simp [twidW1_2, twidW2_2, BilinProj.eval_ofLinear, reluVec_packTwidVec]

private theorem twidLayer3_ffn_pack {n : ℕ} (cur : Fin n → ℝ) (crd : ℝ)
    (vis wei dis buf : Fin n → ℝ) (dif twd mwd : ℝ) :
    (twidW2_3 n).eval (reluVec ((twidW1_3 n).eval
      (packTwidVec cur crd vis wei dis buf dif twd mwd))) =
      packTwidVec (reluVec cur) (relu crd) (reluVec vis) (reluVec wei) (reluVec dis) (reluVec buf)
        0
        (relu (-(n : ℝ) * dif + twd) + 1)
        (relu mwd + relu (-(n : ℝ) * dif + twd - mwd + 1)) := by
  have hw1 : (twidW1_3 n).eval (packTwidVec cur crd vis wei dis buf dif twd mwd) =
      packTwidFF3 cur crd vis wei dis buf dif (-(n : ℝ) * dif + twd) mwd
        (-(n : ℝ) * dif + twd - mwd + 1) := by
    simp only [twidW1_3, BilinProj.eval_eq, LinearMap.zero_apply, LinearMap.coe_mk, AddHom.coe_mk,
      zero_add, twidCur_pack, twidCrd_pack, twidVis_pack, twidWei_pack, twidDis_pack, twidBuf_pack,
      twidDif_pack, twidTwd_pack, twidMwd_pack, packTwidFF3_add, add_zero]
  rw [hw1, reluVec_packTwidFF3]
  have hget : ∀ (c : Fin n → ℝ) (r : ℝ) (v w d b : Fin n → ℝ) (h0 h1 h2 h3 : ℝ),
      (twidW2_3 n).eval (packTwidFF3 c r v w d b h0 h1 h2 h3) =
        packTwidVec c r v w d b 0 (h1 + 1) (h2 + h3) := by
    intro c r v w d b h0 h1 h2 h3
    simp only [twidW2_3, BilinProj.eval_eq, LinearMap.zero_apply, LinearMap.coe_mk, AddHom.coe_mk,
      zero_add, packTwidVec_add, add_zero]
    congr 1
    · ext i; simp [packTwidFF3, i.isLt]
    · simp [packTwidFF3]
    · ext i; unfold packTwidFF3
      have c0 : ¬ (n + 1 + i.val < n) := by omega
      have c1 : n + 1 + i.val ≠ n := by omega
      have c2 : n + 1 + i.val < 2 * n + 1 := by omega
      simp [c0, c1, c2]
    · ext i; unfold packTwidFF3
      have c0 : ¬ (2 * n + 1 + i.val < n) := by omega
      have c1 : 2 * n + 1 + i.val ≠ n := by omega
      have c2 : ¬ (2 * n + 1 + i.val < 2 * n + 1) := by omega
      have c3 : 2 * n + 1 + i.val < 3 * n + 1 := by omega
      simp [c0, c1, c2, c3]
    · ext i; unfold packTwidFF3
      have c0 : ¬ (3 * n + 1 + i.val < n) := by omega
      have c1 : 3 * n + 1 + i.val ≠ n := by omega
      have c2 : ¬ (3 * n + 1 + i.val < 2 * n + 1) := by omega
      have c3 : ¬ (3 * n + 1 + i.val < 3 * n + 1) := by omega
      have c4 : 3 * n + 1 + i.val < 4 * n + 1 := by omega
      simp [c0, c1, c2, c3, c4]
    · ext i; unfold packTwidFF3
      have c0 : ¬ (4 * n + 1 + i.val < n) := by omega
      have c1 : 4 * n + 1 + i.val ≠ n := by omega
      have c2 : ¬ (4 * n + 1 + i.val < 2 * n + 1) := by omega
      have c3 : ¬ (4 * n + 1 + i.val < 3 * n + 1) := by omega
      have c4 : ¬ (4 * n + 1 + i.val < 4 * n + 1) := by omega
      have c5 : 4 * n + 1 + i.val < 5 * n + 1 := by omega
      simp [c0, c1, c2, c3, c4, c5]
    · unfold packTwidFF3
      have c0 : ¬ (5 * n + 2 < n) := by omega
      have c1 : 5 * n + 2 ≠ n := by omega
      have c2 : ¬ (5 * n + 2 < 2 * n + 1) := by omega
      have c3 : ¬ (5 * n + 2 < 3 * n + 1) := by omega
      have c4 : ¬ (5 * n + 2 < 4 * n + 1) := by omega
      have c5 : ¬ (5 * n + 2 < 5 * n + 1) := by omega
      simp [c0, c1, c2, c3, c4, c5]
    · unfold packTwidFF3
      have c0a : ¬ (5 * n + 3 < n) := by omega
      have c1a : 5 * n + 3 ≠ n := by omega
      have c2a : ¬ (5 * n + 3 < 2 * n + 1) := by omega
      have c3a : ¬ (5 * n + 3 < 3 * n + 1) := by omega
      have c4a : ¬ (5 * n + 3 < 4 * n + 1) := by omega
      have c5a : ¬ (5 * n + 3 < 5 * n + 1) := by omega
      have c0b : ¬ (5 * n + 4 < n) := by omega
      have c1b : 5 * n + 4 ≠ n := by omega
      have c2b : ¬ (5 * n + 4 < 2 * n + 1) := by omega
      have c3b : ¬ (5 * n + 4 < 3 * n + 1) := by omega
      have c4b : ¬ (5 * n + 4 < 4 * n + 1) := by omega
      have c5b : ¬ (5 * n + 4 < 5 * n + 1) := by omega
      simp [c0a, c1a, c2a, c3a, c4a, c5a, c0b, c1b, c2b, c3b, c4b, c5b]
  exact hget _ _ _ _ _ _ _ _ _ _

private theorem twidHead1_score {n : ℕ} (α q : Fin (twidDim n) → ℝ) :
    dotProduct ((twidHead1 n).K.mulVec α) ((twidHead1 n).Q.eval q) =
      dotProduct (twidCur α) (twidCur q) := by
  simp only [twidHead1, linToMatrix_mulVec, BilinProj.eval_ofLinear]; rfl

private theorem twidHead2_score {n : ℕ} (α q : Fin (twidDim n) → ℝ) :
    dotProduct ((twidHead2 n).K.mulVec α) ((twidHead2 n).Q.eval q) =
      ∑ j : Fin n, twidCur α j * ((1 - twidVis q j) * (twidLam n - twidDis q j)) := by
  simp only [twidHead2, linToMatrix_mulVec, BilinProj.eval_eq, LinearMap.mk₂_apply,
    LinearMap.coe_mk, AddHom.coe_mk, dotProduct, Pi.add_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  change twidCur α j * (twidVis q j * twidDis q j +
    -(twidLam n * twidVis q j + twidDis q j) + twidLam n) = _
  ring

private theorem twid_sub_relu_sub_eq_min (a b : ℝ) : a - relu (a - b) = min a b := by
  rcases le_total a b with h | h
  · rw [relu_of_nonpos (by linarith), min_eq_left h]; ring
  · rw [relu_of_nonneg (by linarith), min_eq_right h]; ring

/-- Main step-by-step induction for Theorem `thm:cotwidoftree`: for every `n`-vertex tree `T`
with root `r` and every `0 ≤ t < n`, the `t`-th CoT token generated by `twidDecoder n` equals
`twidEncodeState T r t`. -/
theorem twidDecoder_cotOutput_eq {n : ℕ} (hn : 0 < n) (T : SimpleGraph (Fin n))
    [DecidableRel T.Adj] (hT : T.IsTree) (r : Fin n) :
    ∀ t : ℕ, t < n →
      (twidDecoder n).cotOutput (twidPrompt T) (twidInitToken n r) t =
        twidEncodeState T r t := by
  set lam := twidLam n
  set G := WeightedDigraph.ofSimpleGraph T
  have hlam_pos : 0 < lam := twidLam_pos n
  have hlam : G.totalWeight < lam := totalWeight_ofSimpleGraph_lt_twidLam T
  have hconn : ∀ v : Fin n, G.Reachable r v :=
    WeightedDigraph.reachable_ofSimpleGraph_connected T hT.connected r
  have hobs := obs_dynamicwidbfs hn T hT r hlam_pos hlam
  intro t
  induction t using Nat.strong_induction_on with
  | ind t ih =>
      intro ht
      cases t with
      | zero =>
          rw [TransformerDecoder.cotOutput_zero]
          unfold twidInitToken twidEncodeState
          simp [dijkstraRun_zero, dijkstraInit_cur, dijkstraInit_vis, dijkstraInit_dis,
            bfsWidthRun_zero]
      | succ t =>
          rw [TransformerDecoder.cotOutput_succ, TransformerDecoder.nextToken_eq,
            TransformerDecoder.evalSeq_three]
          set ctx := (twidDecoder n).cotTokens (twidPrompt T) (twidInitToken n r) t
          have hlen : ctx.length = n + t + 1 := by simp [ctx, twidPrompt_length]
          have hpos : 0 < ctx.length := by omega
          set seq0 : Fin ctx.length → Fin (twidDim n) → ℝ := fun idx ↦ ctx[idx.val]
          have hseq0_node : ∀ i : Fin n, seq0 ⟨i.val, by omega⟩ = twidNodeToken T i := by
            intro i
            simp only [seq0, ctx]
            have hget := TransformerDecoder.cotTokens_getElem_prompt (twidDecoder n)
              (twidPrompt T) (twidInitToken n r) t i.val (by rw [twidPrompt_length]; exact i.isLt)
            rw [hget, twidPrompt_getElem]
          have hseq0_cot : ∀ k : ℕ, (hk : k ≤ t) →
              seq0 ⟨n + k, by omega⟩ = twidEncodeState T r k := by
            intro k hk
            simp only [seq0, ctx]
            have hidx : (twidPrompt T).length + k = n + k := by rw [twidPrompt_length]
            have hget := TransformerDecoder.cotTokens_getElem_cot (twidDecoder n)
              (twidPrompt T) (twidInitToken n r) t k hk
            rw [← ih k (Nat.lt_succ_of_le hk) (by omega)]
            simpa [hidx] using hget
          have hseq0_cur : ∀ idx : Fin ctx.length,
              ∃ v : Fin n, twidCur (seq0 idx) = oneHot v := by
            intro idx
            by_cases hnode : idx.val < n
            · set j : Fin n := ⟨idx.val, hnode⟩
              refine ⟨j, ?_⟩
              have heq : idx = ⟨j.val, by omega⟩ := Fin.ext rfl
              rw [heq, hseq0_node j]; simp [twidNodeToken]
            · set k := idx.val - n
              have hk : k ≤ t := by omega
              have heq : idx = ⟨n + k, by omega⟩ := Fin.ext (by dsimp [k]; omega)
              rw [heq, hseq0_cot k hk]
              exact ⟨(dijkstraRun G lam r k).cur, by simp [twidEncodeState, G, lam]⟩
          set seq1 := (twidLayer1 n).evalSeq seq0
          have hseq1_cur : ∀ idx : Fin ctx.length, twidCur (seq1 idx) = twidCur (seq0 idx) := by
            intro idx
            simp only [seq1, DecoderLayer.evalSeq_eq, DecoderLayer.eval_eq, twidLayer1_attnOut_eq]
            obtain ⟨v, hv⟩ := hseq0_cur idx
            set sub : Fin (idx.val + 1) → Fin (twidDim n) → ℝ :=
              fun i ↦ seq0 ⟨i.val, Nat.lt_of_lt_of_le i.isLt idx.isLt⟩
            have hlast : sub ⟨idx.val, Nat.lt_succ_self _⟩ = seq0 idx := by simp [sub]
            have hattn_cur : twidCur ((twidHead1 n).eval (Nat.succ_pos idx.val) sub) = 0 := by
              rw [AttentionHead.eval_eq]; simp [twidHead1, linToMatrix_mulVec]
            have hpack : ∀ x : Fin (twidDim n) → ℝ,
                x = packTwidVec (twidCur x) (twidCrd x) (twidVis x)
                  (twidWei x) (twidDis x) (twidBuf x) (twidDif x) (twidTwd x) (twidMwd x) := by
              intro x; ext k
              have hk : k.val < 5 * n + 4 := k.isLt
              unfold packTwidVec twidCur twidCrd twidVis twidWei twidDis twidBuf twidDif twidTwd
                twidMwd
              split_ifs <;> congr 1 <;> apply Fin.ext <;> dsimp only <;> omega
            rw [hpack ((twidHead1 n).eval (Nat.succ_pos idx.val) sub +
              sub ⟨(idx.val + 1) - 1, Nat.sub_lt (Nat.succ_pos idx.val) Nat.one_pos⟩),
              twidLayer1_ffn_pack]
            simp only [twidCur_pack, twidCur_add, hattn_cur, zero_add]
            have hidx_eq : sub ⟨idx.val + 1 - 1, Nat.sub_lt (Nat.succ_pos idx.val) Nat.one_pos⟩ =
                seq0 idx := hlast
            rw [hidx_eq, hv, reluVec_of_nonneg (oneHot_nonneg v)]
          set st := dijkstraRun G lam r t
          set wt := bfsWidthRun T lam r t
          have hinv := dijkstraRun_inv G lam r hconn hlam_pos hlam t (Nat.lt_of_succ_lt ht)
          have hlast_idx : (⟨ctx.length - 1, Nat.sub_lt hpos Nat.one_pos⟩ : Fin ctx.length) =
              ⟨n + t, by omega⟩ := Fin.ext (by dsimp only; omega)
          have hseq0_last : seq0 ⟨ctx.length - 1, Nat.sub_lt hpos Nat.one_pos⟩ =
              twidEncodeState T r t := by
            rw [hlast_idx, hseq0_cot t le_rfl]
          set visV : Fin n → ℝ := fun j ↦ if st.vis j then 1 else 0
          set dis' := dijkstraRelax G lam st
          have hseq1_last : seq1 ⟨ctx.length - 1, Nat.sub_lt hpos Nat.one_pos⟩ =
              packTwidVec (oneHot st.cur) (st.dis st.cur) visV 0 dis' 0 0
                (wt.1 : ℝ) (wt.2 : ℝ) := by
            have hL1_eq : seq1 ⟨ctx.length - 1, Nat.sub_lt hpos Nat.one_pos⟩ =
                (twidLayer1 n).eval hpos seq0 := by
              simp only [seq1, DecoderLayer.evalSeq_eq]
              have hcast : ∀ (m₁ m₂ : ℕ) (hm : m₁ = m₂) (h1 : 0 < m₁) (h2 : 0 < m₂)
                  (s₁ : Fin m₁ → Fin (twidDim n) → ℝ) (s₂ : Fin m₂ → Fin (twidDim n) → ℝ),
                  (∀ i : Fin m₁, s₁ i = s₂ ⟨i.val, by omega⟩) →
                  (twidLayer1 n).eval h1 s₁ = (twidLayer1 n).eval h2 s₂ := by
                rintro m₁ _ rfl h1 h2 s₁ s₂ hs
                have : s₁ = s₂ := funext hs; rw [this]
              exact hcast _ _ (by omega) _ _ _ _ fun i ↦ rfl
            rw [hL1_eq, DecoderLayer.eval_eq, twidLayer1_attnOut_eq]
            have hH1_arg : uhaArgmax hpos (fun i ↦
                dotProduct ((twidHead1 n).K.mulVec (seq0 i))
                  ((twidHead1 n).Q.eval (seq0 ⟨ctx.length - 1, Nat.sub_lt hpos Nat.one_pos⟩))) =
                ⟨st.cur.val, by omega⟩ := by
              rw [uhaArgmax_eq_iff]
              have hsc : ∀ idx : Fin ctx.length,
                  dotProduct ((twidHead1 n).K.mulVec (seq0 idx))
                    ((twidHead1 n).Q.eval (seq0 ⟨ctx.length - 1, Nat.sub_lt hpos Nat.one_pos⟩)) =
                  twidCur (seq0 idx) st.cur := by
                intro idx
                rw [twidHead1_score, hseq0_last, twidEncodeState, twidCur_pack,
                  dotProduct_oneHot_right]
              have hsc_cur : twidCur (seq0 ⟨st.cur.val, by omega⟩) st.cur = 1 := by
                rw [hseq0_node st.cur]; simp [twidNodeToken]
              refine ⟨fun idx ↦ ?_, fun idx hlt ↦ ?_⟩
              · rw [hsc idx, hsc ⟨st.cur.val, by omega⟩, hsc_cur]
                obtain ⟨v, hv⟩ := hseq0_cur idx
                rw [hv, oneHot_apply]; split_ifs <;> norm_num
              · rw [hsc idx, hsc ⟨st.cur.val, by omega⟩, hsc_cur]
                have hidx_lt : idx.val < n := lt_trans hlt st.cur.isLt
                have heq : idx = ⟨idx.val, by omega⟩ := Fin.ext rfl
                rw [heq, hseq0_node ⟨idx.val, hidx_lt⟩]
                have hne : st.cur ≠ ⟨idx.val, hidx_lt⟩ := fun h ↦ by
                  have hval := congrArg Fin.val h
                  have hlt' : idx.val < st.cur.val := hlt
                  simp only at hval; omega
                simp [twidNodeToken, oneHot_apply_ne hne]
            have hH1_eval : (twidHead1 n).eval hpos seq0 =
                packTwidVec 0 0 0 (G.edgeRow lam st.cur) 0 0 0 0 0 := by
              rw [AttentionHead.eval_eq, hH1_arg, hseq0_node st.cur]
              simp [twidHead1, linToMatrix_mulVec, twidNodeToken, G, lam]
            rw [hH1_eval, hseq0_last, twidEncodeState, packTwidVec_add]
            simp only [zero_add, add_zero]
            rw [twidLayer1_ffn_pack]
            have hvis_nn : ∀ i, 0 ≤ visV i := fun i ↦ by dsimp [visV]; split_ifs <;> norm_num
            have h0nn : ∀ i : Fin n, (0 : ℝ) ≤ (0 : Fin n → ℝ) i := fun _ ↦ le_rfl
            rw [reluVec_of_nonneg (oneHot_nonneg st.cur),
              relu_of_nonneg (hinv.dis_nonneg st.cur),
              reluVec_of_nonneg hvis_nn, reluVec_of_nonneg hinv.dis_nonneg,
              reluVec_of_nonneg h0nn, relu_of_nonneg le_rfl,
              relu_of_nonneg (Nat.cast_nonneg _), relu_of_nonneg (Nat.cast_nonneg _)]
            congr 1
            ext j
            simp only [Pi.sub_apply, reluVec_apply, dis', dijkstraRelax_apply]
            have hsub : st.dis j - st.dis st.cur - G.edgeRow lam st.cur j =
                st.dis j - (st.dis st.cur + G.edgeRow lam st.cur j) := by ring
            rw [hsub, twid_sub_relu_sub_eq_min]
          -- Layer 2 at the last position
          set seq2 := (twidLayer2 n).evalSeq seq1
          have hL2_eq :
              seq2 ⟨ctx.length - 1, Nat.sub_lt hpos Nat.one_pos⟩ =
                (twidLayer2 n).eval hpos seq1 := by
            simp only [seq2, DecoderLayer.evalSeq_eq]
            have hcast : ∀ (m₁ m₂ : ℕ) (hm : m₁ = m₂) (h1 : 0 < m₁) (h2 : 0 < m₂)
                (s₁ : Fin m₁ → Fin (twidDim n) → ℝ) (s₂ : Fin m₂ → Fin (twidDim n) → ℝ),
                (∀ i : Fin m₁, s₁ i = s₂ ⟨i.val, by omega⟩) →
                (twidLayer2 n).eval h1 s₁ = (twidLayer2 n).eval h2 s₂ := by
              rintro m₁ _ rfl h1 h2 s₁ s₂ hs
              have : s₁ = s₂ := funext hs; rw [this]
            exact hcast _ _ (by omega) _ _ _ _ fun i ↦ rfl
          have hex_unvis : ∃ j : Fin n, st.vis j = false := by
            by_contra hall
            push Not at hall
            have hfull : (Finset.univ.filter fun v : Fin n ↦ st.vis v = true) = Finset.univ := by
              ext v; simp [Bool.eq_true_of_not_eq_false (hall v)]
            have hcard := hinv.vis_card
            rw [hfull, Finset.card_univ, Fintype.card_fin] at hcard
            omega
          set jstar := nextMinUnvisited dis' st.vis st.cur
          have hspec := nextMinUnvisited_spec dis' st.vis st.cur hex_unvis
          have hj_unvis : st.vis jstar = false := hspec.1
          have hj_min : ∀ j : Fin n, st.vis j = false → dis' jstar ≤ dis' j := hspec.2.1
          have hj_strict : ∀ j : Fin n, j < jstar → st.vis j = false → dis' jstar < dis' j :=
            hspec.2.2
          have hinv' := dijkstraRun_inv G lam r hconn hlam_pos hlam (t + 1) ht
          have hdis'_eq : (dijkstraRun G lam r (t + 1)).dis = dis' := by
            rw [dijkstraRun_succ, dijkstraStep_dis]
          have hcur'_eq : (dijkstraRun G lam r (t + 1)).cur = jstar := by
            rw [dijkstraRun_succ, dijkstraStep_cur]
          have hj_lt_lam : dis' jstar < lam := by
            have hvis' : (dijkstraRun G lam r (t + 1)).vis jstar = true := by
              rw [dijkstraRun_succ, dijkstraStep_vis]; exact Function.update_self _ _ _
            have h := (hinv'.vis_exact jstar hvis').2
            rwa [hdis'_eq] at h
          have hj_ne_cur : jstar ≠ st.cur := fun h ↦ by
            have h1 : st.vis jstar = false := hj_unvis
            rw [h, hinv.cur_vis] at h1; simp at h1
          have hH2_score : ∀ idx : Fin ctx.length,
              dotProduct ((twidHead2 n).K.mulVec (seq1 idx))
                ((twidHead2 n).Q.eval (seq1 ⟨ctx.length - 1, Nat.sub_lt hpos Nat.one_pos⟩)) =
              ∑ j : Fin n, twidCur (seq0 idx) j * ((1 - visV j) * (lam - dis' j)) := by
            intro idx
            rw [twidHead2_score, hseq1_cur idx, hseq1_last]
            simp [lam]
          have hvis_mono : ∀ k ≤ t, st.vis (dijkstraRun G lam r k).cur = true := fun k hk ↦
            dijkstraRun_vis_mono G lam r hk _
              (dijkstraRun_inv G lam r hconn hlam_pos hlam k (by omega)).cur_vis
          have hH2_arg : uhaArgmax hpos (fun i ↦
              dotProduct ((twidHead2 n).K.mulVec (seq1 i))
                ((twidHead2 n).Q.eval (seq1 ⟨ctx.length - 1, Nat.sub_lt hpos Nat.one_pos⟩))) =
              ⟨jstar.val, by omega⟩ := by
            rw [uhaArgmax_eq_iff]
            have hsc_jstar : dotProduct ((twidHead2 n).K.mulVec (seq1 ⟨jstar.val, by omega⟩))
                ((twidHead2 n).Q.eval (seq1 ⟨ctx.length - 1, Nat.sub_lt hpos Nat.one_pos⟩)) =
                lam - dis' jstar := by
              rw [hH2_score, hseq0_node jstar]
              simp only [twidNodeToken, twidCur_pack]
              rw [show (∑ j : Fin n, oneHot jstar j * ((1 - visV j) * (lam - dis' j))) =
                  dotProduct (oneHot jstar) (fun j ↦ (1 - visV j) * (lam - dis' j)) from rfl,
                dotProduct_oneHot_left]
              simp [visV, hj_unvis]
            rw [hsc_jstar]
            refine ⟨fun idx ↦ ?_, fun idx hlt ↦ ?_⟩
            · rw [hH2_score]
              by_cases hnode : idx.val < n
              · set j : Fin n := ⟨idx.val, hnode⟩
                have heq : idx = ⟨j.val, by omega⟩ := Fin.ext rfl
                rw [heq, hseq0_node j]
                simp only [twidNodeToken, twidCur_pack]
                rw [show (∑ x : Fin n, oneHot j x * ((1 - visV x) * (lam - dis' x))) =
                    dotProduct (oneHot j) (fun x ↦ (1 - visV x) * (lam - dis' x)) from rfl,
                  dotProduct_oneHot_left]
                cases hvj : st.vis j with
                | true => simp only [visV, hvj, ↓reduceIte, sub_self, zero_mul]; linarith
                | false =>
                    simp only [visV, hvj, Bool.false_eq_true, ↓reduceIte, sub_zero, one_mul]
                    linarith [hj_min j hvj]
              · set k := idx.val - n
                have hk : k ≤ t := by omega
                have heq : idx = ⟨n + k, by omega⟩ := Fin.ext (by dsimp [k]; omega)
                rw [heq, hseq0_cot k hk]
                simp only [twidEncodeState, twidCur_pack]
                rw [show (∑ x : Fin n, oneHot (dijkstraRun G lam r k).cur x *
                      ((1 - visV x) * (lam - dis' x))) =
                    dotProduct (oneHot (dijkstraRun G lam r k).cur)
                      (fun x ↦ (1 - visV x) * (lam - dis' x)) from rfl,
                  dotProduct_oneHot_left]
                simp only [visV, hvis_mono k hk, ↓reduceIte, sub_self, zero_mul]
                linarith
            · rw [hH2_score]
              have hidx_lt : idx.val < n := lt_trans hlt jstar.isLt
              set j : Fin n := ⟨idx.val, hidx_lt⟩
              have heq : idx = ⟨j.val, by omega⟩ := Fin.ext rfl
              rw [heq, hseq0_node j]
              simp only [twidNodeToken, twidCur_pack]
              rw [show (∑ x : Fin n, oneHot j x * ((1 - visV x) * (lam - dis' x))) =
                  dotProduct (oneHot j) (fun x ↦ (1 - visV x) * (lam - dis' x)) from rfl,
                dotProduct_oneHot_left]
              cases hvj : st.vis j with
              | true => simp only [visV, hvj, ↓reduceIte, sub_self, zero_mul]; linarith
              | false =>
                  simp only [visV, hvj, Bool.false_eq_true, ↓reduceIte, sub_zero, one_mul]
                  have hjlt : j < jstar := hlt
                  linarith [hj_strict j hjlt hvj]
          have hH2_eval : (twidHead2 n).eval hpos seq1 =
              packTwidVec (-oneHot jstar) 0 (oneHot jstar) 0 0 (oneHot jstar) 0 0 0 := by
            rw [AttentionHead.eval_eq, hH2_arg]
            have hcur_j : twidCur (seq1 ⟨jstar.val, by omega⟩) = oneHot jstar := by
              rw [hseq1_cur, hseq0_node jstar]; simp [twidNodeToken]
            simp [twidHead2, linToMatrix_mulVec, hcur_j]
          have hcur_rel : reluVec (-(-oneHot jstar + oneHot st.cur)) = oneHot jstar := by
            have : -(-oneHot jstar + oneHot st.cur) = oneHot jstar - oneHot st.cur := by
              ext x; simp only [Pi.neg_apply, Pi.add_apply, Pi.sub_apply]; ring
            rw [this]
            exact reluVec_oneHot_sub_oneHot hj_ne_cur
          have hvis_eq : oneHot jstar + visV =
              fun j ↦ if Function.update st.vis jstar true j then 1 else 0 := by
            ext j
            by_cases hjj : j = jstar
            · subst hjj; simp [visV, hj_unvis]
            · simp [oneHot_apply_ne hjj, Function.update_of_ne hjj, visV]
          have hvis_nn' : ∀ j, 0 ≤ (oneHot jstar + visV) j := fun j ↦
            add_nonneg (oneHot_nonneg jstar j) (by dsimp [visV]; split_ifs <;> norm_num)
          have hdis'_nn : ∀ j, 0 ≤ dis' j := hdis'_eq ▸ hinv'.dis_nonneg
          have hdis'_le : ∀ j, dis' j ≤ lam := hdis'_eq ▸ hinv'.dis_le_lam
          have hsum_buf : (∑ i : Fin n, relu (dis' i + lam * oneHot jstar i -
              lam * ∑ j : Fin n, oneHot jstar j)) = dis' jstar := by
            rw [sum_oneHot, mul_one]
            rw [Finset.sum_eq_single jstar]
            · simp only [oneHot_apply_self, mul_one, add_sub_cancel_right]
              exact relu_of_nonneg (hdis'_nn jstar)
            · intro i _ hine
              rw [oneHot_apply_ne hine, mul_zero, add_zero]
              exact relu_of_nonpos (by linarith [hdis'_le i])
            · intro h; exact (h (Finset.mem_univ jstar)).elim
          have h0nn : ∀ i : Fin n, (0 : ℝ) ≤ (0 : Fin n → ℝ) i := fun _ ↦ le_rfl
          have hseq2_last : seq2 ⟨ctx.length - 1, Nat.sub_lt hpos Nat.one_pos⟩ =
              packTwidVec (oneHot jstar) (dis' jstar)
                (fun j ↦ if Function.update st.vis jstar true j then 1 else 0)
                0 dis' 0 (dis' jstar - st.dis st.cur) (wt.1 : ℝ) (wt.2 : ℝ) := by
            rw [hL2_eq, DecoderLayer.eval_eq, twidLayer2_attnOut_eq, hH2_eval, hseq1_last,
              packTwidVec_add]
            simp only [zero_add, add_zero]
            rw [twidLayer2_ffn_pack]
            rw [hcur_rel, show (∑ i : Fin n, relu (dis' i + twidLam n * oneHot jstar i -
                twidLam n * ∑ j : Fin n, oneHot jstar j)) = dis' jstar from hsum_buf,
              reluVec_of_nonneg hvis_nn', reluVec_of_nonneg h0nn,
              reluVec_of_nonneg hdis'_nn, relu_of_nonneg (hinv.dis_nonneg st.cur),
              relu_of_nonneg (Nat.cast_nonneg _), relu_of_nonneg (Nat.cast_nonneg _), hvis_eq]
          -- Layer 3 (trivial attention + widthUpdate FFN)
          change (twidLayer3 n).evalSeq seq2 ⟨ctx.length - 1, Nat.sub_lt hpos Nat.one_pos⟩ =
            twidEncodeState T r (t + 1)
          rw [twidLayer3, DecoderLayer.evalSeq_trivialAttn, hseq2_last, twidLayer3_ffn_pack]
          have hvis'_nn : ∀ j : Fin n,
              0 ≤ (if Function.update st.vis jstar true j = true then (1 : ℝ) else 0) :=
            fun j ↦ by split_ifs <;> norm_num
          rw [reluVec_of_nonneg (oneHot_nonneg jstar), relu_of_nonneg (hdis'_nn jstar),
            reluVec_of_nonneg hvis'_nn, reluVec_of_nonneg h0nn, reluVec_of_nonneg hdis'_nn,
            relu_of_nonneg (Nat.cast_nonneg _)]
          -- Compute exact distance difference `dif = dis' jstar - st.dis st.cur ∈ {0, 1}`
          have hd0 : st.dis st.cur = (T.dist r st.cur : ℝ) := by
            rw [(hinv.vis_exact st.cur hinv.cur_vis).1,
              shortestPathDist_ofSimpleGraph_eq_dist T hT.connected]
          have hd1 : dis' jstar = (T.dist r jstar : ℝ) := by
            have h1 := (hinv'.vis_exact (dijkstraRun G lam r (t + 1)).cur hinv'.cur_vis).1
            rw [hdis'_eq, hcur'_eq, shortestPathDist_ofSimpleGraph_eq_dist T hT.connected] at h1
            exact h1
          obtain ⟨hstep_d, hbounds, _⟩ := hobs
          have hd_step := hstep_d t ht
          have hwt_b := hbounds t (Nat.lt_of_succ_lt ht)
          have htwd1 : (1 : ℝ) ≤ (wt.1 : ℝ) := by exact_mod_cast hwt_b.1
          have htwd_le_mwd : (wt.1 : ℝ) ≤ (wt.2 : ℝ) := by exact_mod_cast hwt_b.2.1
          have hmwd_le_n : (wt.2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hwt_b.2.2
          have hd01 : T.dist r st.cur ≤ T.dist r jstar ∧ T.dist r jstar ≤ T.dist r st.cur + 1 := by
            have h1 : T.dist r st.cur ≤ T.dist r (dijkstraRun G lam r (t + 1)).cur ∧
                T.dist r (dijkstraRun G lam r (t + 1)).cur ≤ T.dist r st.cur + 1 := hd_step
            rwa [hcur'_eq] at h1
          have hdif_eq : dis' jstar - st.dis st.cur =
              ((T.dist r jstar - T.dist r st.cur : ℕ) : ℝ) := by
            rw [hd1, hd0, Nat.cast_sub hd01.1]
          have htwd_upd : relu (-(n : ℝ) * (dis' jstar - st.dis st.cur) + (wt.1 : ℝ)) + 1 =
              ((bfsWidthRun T lam r (t + 1)).1 : ℝ) ∧
              (wt.2 : ℝ) +
                relu (-(n : ℝ) * (dis' jstar - st.dis st.cur) + (wt.1 : ℝ) - (wt.2 : ℝ) + 1) =
              ((bfsWidthRun T lam r (t + 1)).2 : ℝ) := by
            have hst_cur : (dijkstraRun (WeightedDigraph.ofSimpleGraph T) lam r t).cur = st.cur :=
              rfl
            have hwt_eq : bfsWidthRun T lam r t = wt := rfl
            rw [hdif_eq, bfsWidthRun_succ, bfsWidthStep_eq, hcur'_eq, hst_cur, hwt_eq]
            by_cases hdeq : T.dist r jstar - T.dist r st.cur = 0
            · simp only [hdeq, Nat.cast_zero, mul_zero, zero_add, ↓reduceIte, Nat.cast_add,
                Nat.cast_one, Nat.cast_max]
              constructor
              · rw [relu_of_nonneg (by linarith)]
              · rcases le_total (wt.2 : ℝ) ((wt.1 : ℝ) + 1) with h | h
                · rw [relu_of_nonneg (by linarith), max_eq_right h]; ring
                · rw [relu_of_nonpos (by linarith), max_eq_left h]; ring
            · have h1 : T.dist r jstar - T.dist r st.cur = 1 := by omega
              simp only [h1, Nat.cast_one, mul_one, one_ne_zero, ↓reduceIte]
              constructor
              · rw [relu_of_nonpos (by linarith)]; ring
              · rw [relu_of_nonpos (by linarith)]; ring
          rw [htwd_upd.1, htwd_upd.2]
          unfold twidEncodeState
          simp [dijkstraRun_succ, dijkstraStep_cur, dijkstraStep_vis, dijkstraStep_dis,
            dis', jstar, st, G, lam]

/-- Linear projection extracting the scalar `π_mwd` block as a 1-vector. -/
def twidMwdLin (n : ℕ) : (Fin (twidDim n) → ℝ) →ₗ[ℝ] (Fin 1 → ℝ) where
  toFun v _ := twidMwd v
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem twidMwdLin_apply (n : ℕ) (v : Fin (twidDim n) → ℝ) (i : Fin 1) :
    twidMwdLin n v i = twidMwd v := by rfl

/-- Theorem `thm:cotwidoftree` (`main.tex:607-609, 1340-1354`): for every `n ≥ 1`, a single
uniform three-layer, single-head unique hard-attention Transformer decoder of dimension `5n + 4`
computes `treeWidth T r` during Dijkstra / BFS simulation on every `n`-vertex rooted tree `(T, r)`
in exactly `n - 1` chain-of-thought steps, writing `((bfsWidthRun T (twidLam n) r t).2 : ℝ)` into
`π_mwd(y_t)` at every step `1 ≤ t ≤ n - 1` and `(treeWidth T r : ℝ)` into `π_mwd(y_{n-1})`. -/
theorem thm_cotwidoftree (n : ℕ) (hn : 0 < n) :
    ∃ dec : TransformerDecoder (twidDim n) 3 1,
      RealizesViaCoT dec
        (fun inp : Σ T : SimpleGraph (Fin n), DecidableRel T.Adj × Fin n ↦ inp.1.IsTree)
        (fun inp ↦ let _ := inp.2.1; twidPrompt inp.1)
        (fun inp ↦ twidInitToken n inp.2.2)
        (fun _ ↦ n - 1)
        (fun inp t ↦ let _ := inp.2.1; (bfsWidthRun inp.1 (twidLam n) inp.2.2 t).2)
        (twidMwdLin n)
        (fun w _ ↦ (w : ℝ)) ∧
      ∀ (T : SimpleGraph (Fin n)) [DecidableRel T.Adj], T.IsTree → ∀ (r : Fin n),
        twidMwd (dec.cotOutput (twidPrompt T) (twidInitToken n r) (n - 1)) =
          (treeWidth T r : ℝ) := by
  refine ⟨twidDecoder n, ?_, ?_⟩
  · rw [realizesViaCoT_iff]
    intro inp hT t _ ht
    rw [@twidDecoder_cotOutput_eq n hn inp.1 inp.2.1 hT inp.2.2 t (by omega)]
    ext _
    simp [twidEncodeState]
  · intro T _ hT r
    rw [twidDecoder_cotOutput_eq hn T hT r (n - 1) (by omega)]
    simp only [twidEncodeState, twidMwd_pack]
    have hobs := obs_dynamicwidbfs hn T hT r (twidLam_pos n)
      (totalWeight_ofSimpleGraph_lt_twidLam T)
    exact_mod_cast hobs.2.2

end Papers.arxiv_2608_11716
