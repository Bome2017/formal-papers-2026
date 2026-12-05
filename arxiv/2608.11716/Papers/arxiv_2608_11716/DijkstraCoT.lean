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

public import Papers.arxiv_2608_11716.DijkstraDyn

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# CoT Realization of Dijkstra's Algorithm (`thm:cotdijkstra`)

This module formalizes Theorem `thm:cotdijkstra` (`main.tex:577-579`, `817-852`) from
*Chain-of-Thought Shows the Path to a Tree: Realizing Branching Complexity* (`arXiv:2608.11716`):
a uniform two-layer, single-head unique hard-attention Transformer decoder of embedding dimension
`5n + 1` simulates Dijkstra's algorithm `dij^{(t)}` on any `n`-vertex source-connected simple
directed graph with positive edge weights (`totalWeight G < λ`) in exactly `n - 1` CoT steps.

## Main definitions

* `Papers.arxiv_2608_11716.dijPrompt`, `dijInitToken`, `dijEncodeState`: token encoding in
  `ℝ^{5n + 1}`.
* `Papers.arxiv_2608_11716.dijDecoder`: explicit uniform two-layer, single-head Transformer
  decoder in `ℝ^{5n + 1}`.

## Main results

* `Papers.arxiv_2608_11716.dijDecoder_cotOutput_eq`: exact step-by-step agreement between
  generated CoT tokens `y_t` and `dijEncodeState (dijkstraRun G lam s t)` for `0 ≤ t ≤ n - 1`.
* `Papers.arxiv_2608_11716.thm_cotdijkstra`: Theorem `thm:cotdijkstra` (`RealizesViaCoT`
  witness, exact shortest-path distances, and halting criterion `π_vis(y_{n-1}) = 1^n`).
-/

public section

namespace Papers.arxiv_2608_11716

/-! ### Section 1: Embedding Layout (`d = 5n + 1`) and Block Helpers -/

/-- Embedding dimension `d = 5n + 1` for the Dijkstra decoder (`main.tex:822`). -/
def dijDim (n : ℕ) : ℕ := 5 * n + 1

/-- Block selector `π_cur`. -/
def dijCur {n : ℕ} (v : Fin (dijDim n) → ℝ) : Fin n → ℝ :=
  fun i ↦ v ⟨i.val, by unfold dijDim; omega⟩
/-- Scalar selector `π_crd`. -/
def dijCrd {n : ℕ} (v : Fin (dijDim n) → ℝ) : ℝ :=
  v ⟨n, by unfold dijDim; omega⟩
/-- Block selector `π_vis`. -/
def dijVis {n : ℕ} (v : Fin (dijDim n) → ℝ) : Fin n → ℝ :=
  fun i ↦ v ⟨n + 1 + i.val, by unfold dijDim; omega⟩
/-- Block selector `π_wei`. -/
def dijWei {n : ℕ} (v : Fin (dijDim n) → ℝ) : Fin n → ℝ :=
  fun i ↦ v ⟨2 * n + 1 + i.val, by unfold dijDim; omega⟩
/-- Block selector `π_dis`. -/
def dijDis {n : ℕ} (v : Fin (dijDim n) → ℝ) : Fin n → ℝ :=
  fun i ↦ v ⟨3 * n + 1 + i.val, by unfold dijDim; omega⟩
/-- Block selector `π_buf`. -/
def dijBuf {n : ℕ} (v : Fin (dijDim n) → ℝ) : Fin n → ℝ :=
  fun i ↦ v ⟨4 * n + 1 + i.val, by unfold dijDim; omega⟩

@[simp] theorem dijCur_add {n : ℕ} (x y : Fin (dijDim n) → ℝ) :
    dijCur (x + y) = dijCur x + dijCur y := by rfl
@[simp] theorem dijCur_smul {n : ℕ} (a : ℝ) (x : Fin (dijDim n) → ℝ) :
    dijCur (a • x) = a • dijCur x := by rfl
@[simp] theorem dijCrd_add {n : ℕ} (x y : Fin (dijDim n) → ℝ) :
    dijCrd (x + y) = dijCrd x + dijCrd y := by rfl
@[simp] theorem dijCrd_smul {n : ℕ} (a : ℝ) (x : Fin (dijDim n) → ℝ) :
    dijCrd (a • x) = a * dijCrd x := by rfl
@[simp] theorem dijVis_add {n : ℕ} (x y : Fin (dijDim n) → ℝ) :
    dijVis (x + y) = dijVis x + dijVis y := by rfl
@[simp] theorem dijVis_smul {n : ℕ} (a : ℝ) (x : Fin (dijDim n) → ℝ) :
    dijVis (a • x) = a • dijVis x := by rfl
@[simp] theorem dijWei_add {n : ℕ} (x y : Fin (dijDim n) → ℝ) :
    dijWei (x + y) = dijWei x + dijWei y := by rfl
@[simp] theorem dijWei_smul {n : ℕ} (a : ℝ) (x : Fin (dijDim n) → ℝ) :
    dijWei (a • x) = a • dijWei x := by rfl
@[simp] theorem dijDis_add {n : ℕ} (x y : Fin (dijDim n) → ℝ) :
    dijDis (x + y) = dijDis x + dijDis y := by rfl
@[simp] theorem dijDis_smul {n : ℕ} (a : ℝ) (x : Fin (dijDim n) → ℝ) :
    dijDis (a • x) = a • dijDis x := by rfl
@[simp] theorem dijBuf_add {n : ℕ} (x y : Fin (dijDim n) → ℝ) :
    dijBuf (x + y) = dijBuf x + dijBuf y := by rfl
@[simp] theorem dijBuf_smul {n : ℕ} (a : ℝ) (x : Fin (dijDim n) → ℝ) :
    dijBuf (a • x) = a • dijBuf x := by rfl

/-- Pack the six blocks `[cur ‖ crd ‖ vis ‖ wei ‖ dis ‖ buf]` into `ℝ^{5n + 1}`. -/
def packDijVec {n : ℕ} (cur : Fin n → ℝ) (crd : ℝ) (vis wei dis buf : Fin n → ℝ) :
    Fin (dijDim n) → ℝ := fun k ↦
  if h0 : k.val < n then cur ⟨k.val, h0⟩
  else if h0' : k.val = n then crd
  else if h1 : k.val < 2 * n + 1 then vis ⟨k.val - (n + 1), by omega⟩
  else if h2 : k.val < 3 * n + 1 then wei ⟨k.val - (2 * n + 1), by omega⟩
  else if h3 : k.val < 4 * n + 1 then dis ⟨k.val - (3 * n + 1), by omega⟩
  else buf ⟨k.val - (4 * n + 1), by have hlt : k.val < 5 * n + 1 := k.isLt; omega⟩

@[simp] theorem dijCur_pack {n : ℕ} (cur : Fin n → ℝ) (crd : ℝ) (vis wei dis buf : Fin n → ℝ) :
    dijCur (packDijVec cur crd vis wei dis buf) = cur := by
  ext i; simp [dijCur, packDijVec, i.isLt]

@[simp] theorem dijCrd_pack {n : ℕ} (cur : Fin n → ℝ) (crd : ℝ) (vis wei dis buf : Fin n → ℝ) :
    dijCrd (packDijVec cur crd vis wei dis buf) = crd := by
  unfold dijCrd packDijVec
  simp

@[simp] theorem dijVis_pack {n : ℕ} (cur : Fin n → ℝ) (crd : ℝ) (vis wei dis buf : Fin n → ℝ) :
    dijVis (packDijVec cur crd vis wei dis buf) = vis := by
  ext i; unfold dijVis packDijVec
  have h0 : ¬ (n + 1 + i.val < n) := by omega
  have h1 : n + 1 + i.val ≠ n := by omega
  have h2 : n + 1 + i.val < 2 * n + 1 := by omega
  simp [h0, h1, h2]

@[simp] theorem dijWei_pack {n : ℕ} (cur : Fin n → ℝ) (crd : ℝ) (vis wei dis buf : Fin n → ℝ) :
    dijWei (packDijVec cur crd vis wei dis buf) = wei := by
  ext i; unfold dijWei packDijVec
  have h0 : ¬ (2 * n + 1 + i.val < n) := by omega
  have h1 : 2 * n + 1 + i.val ≠ n := by omega
  have h2 : ¬ (2 * n + 1 + i.val < 2 * n + 1) := by omega
  have h3 : 2 * n + 1 + i.val < 3 * n + 1 := by omega
  simp [h0, h1, h2, h3]

@[simp] theorem dijDis_pack {n : ℕ} (cur : Fin n → ℝ) (crd : ℝ) (vis wei dis buf : Fin n → ℝ) :
    dijDis (packDijVec cur crd vis wei dis buf) = dis := by
  ext i; unfold dijDis packDijVec
  have h0 : ¬ (3 * n + 1 + i.val < n) := by omega
  have h1 : 3 * n + 1 + i.val ≠ n := by omega
  have h2 : ¬ (3 * n + 1 + i.val < 2 * n + 1) := by omega
  have h3 : ¬ (3 * n + 1 + i.val < 3 * n + 1) := by omega
  have h4 : 3 * n + 1 + i.val < 4 * n + 1 := by omega
  simp [h0, h1, h2, h3, h4]

@[simp] theorem dijBuf_pack {n : ℕ} (cur : Fin n → ℝ) (crd : ℝ) (vis wei dis buf : Fin n → ℝ) :
    dijBuf (packDijVec cur crd vis wei dis buf) = buf := by
  ext i; unfold dijBuf packDijVec
  have h0 : ¬ (4 * n + 1 + i.val < n) := by omega
  have h1 : 4 * n + 1 + i.val ≠ n := by omega
  have h2 : ¬ (4 * n + 1 + i.val < 2 * n + 1) := by omega
  have h3 : ¬ (4 * n + 1 + i.val < 3 * n + 1) := by omega
  have h4 : ¬ (4 * n + 1 + i.val < 4 * n + 1) := by omega
  simp [h0, h1, h2, h3, h4]

theorem packDijVec_add {n : ℕ} (c₁ : Fin n → ℝ) (r₁ : ℝ) (v₁ w₁ d₁ b₁ : Fin n → ℝ)
    (c₂ : Fin n → ℝ) (r₂ : ℝ) (v₂ w₂ d₂ b₂ : Fin n → ℝ) :
    packDijVec c₁ r₁ v₁ w₁ d₁ b₁ + packDijVec c₂ r₂ v₂ w₂ d₂ b₂ =
      packDijVec (c₁ + c₂) (r₁ + r₂) (v₁ + v₂) (w₁ + w₂) (d₁ + d₂) (b₁ + b₂) := by
  ext k; unfold packDijVec; simp only [Pi.add_apply]; split_ifs <;> rfl

theorem packDijVec_smul {n : ℕ} (a : ℝ) (c : Fin n → ℝ) (r : ℝ) (v w d b : Fin n → ℝ) :
    a • packDijVec c r v w d b =
      packDijVec (a • c) (a * r) (a • v) (a • w) (a • d) (a • b) := by
  ext k; unfold packDijVec; simp only [Pi.smul_apply, smul_eq_mul]; split_ifs <;> rfl

theorem reluVec_packDijVec {n : ℕ} (c : Fin n → ℝ) (r : ℝ) (v w d b : Fin n → ℝ) :
    reluVec (packDijVec c r v w d b) =
      packDijVec (reluVec c) (relu r) (reluVec v) (reluVec w) (reluVec d) (reluVec b) := by
  ext k; unfold packDijVec; simp only [reluVec_apply]; split_ifs <;> rfl

/-- Graph vertex prompt token `x_i` (`main.tex:824`). -/
def dijNodeToken {n : ℕ} (G : WeightedDigraph n) (lam : ℝ) (i : Fin n) : Fin (dijDim n) → ℝ :=
  packDijVec (oneHot i) (-lam) 0 (G.edgeRow lam i) (fun _ ↦ lam) 0

/-- Prompt `[x_0, ..., x_{n-1}]` of length `n`. -/
def dijPrompt {n : ℕ} (G : WeightedDigraph n) (lam : ℝ) : List (Fin (dijDim n) → ℝ) :=
  (List.finRange n).map (dijNodeToken G lam)

theorem dijPrompt_length {n : ℕ} (G : WeightedDigraph n) (lam : ℝ) :
    (dijPrompt G lam).length = n := by
  simp [dijPrompt]

theorem dijPrompt_getElem {n : ℕ} (G : WeightedDigraph n) (lam : ℝ) (i : Fin n) :
    (dijPrompt G lam)[i.val]'(by rw [dijPrompt_length]; exact i.isLt) = dijNodeToken G lam i := by
  simp [dijPrompt]

/-- Canonical state encoding `y_t` of `st : DijkstraState n` (`main.tex:828-851`). -/
def dijEncodeState {n : ℕ} (st : DijkstraState n) : Fin (dijDim n) → ℝ :=
  packDijVec (oneHot st.cur) (st.dis st.cur) (fun j ↦ if st.vis j then 1 else 0) 0 st.dis 0

/-- Initial CoT token `y_0` for source `s` (`main.tex:264, 828`). -/
def dijInitToken (n : ℕ) (lam : ℝ) (s : Fin n) : Fin (dijDim n) → ℝ :=
  dijEncodeState (dijkstraInit n lam s)

/-! ### Section 2: Explicit Two-Layer, Single-Head Dijkstra Transformer Decoder -/

/-- Layer 1 Head 0 (`main.tex:837`): matches `cur` against `cur`, copies `wei` (`A_{i,:}`). -/
def dijHead1 (n : ℕ) : AttentionHead (dijDim n) n (dijDim n) where
  Q := BilinProj.ofLinear
    { toFun := dijCur
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  K := linToMatrix
    { toFun := dijCur
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  V := linToMatrix
    { toFun := fun v ↦ packDijVec 0 0 0 (dijWei v) 0 0
      map_add' := fun x y ↦ by simp [packDijVec_add]
      map_smul' := fun a x ↦ by simp [packDijVec_smul] }

/-- Layer 1 FFN first projection `W₁^{(1)}` (`main.tex:837`): sets
`wei[j] ← dis[j] - crd - wei[j]`. -/
def dijW1_1 (n : ℕ) : BilinProj (dijDim n) (dijDim n) :=
  BilinProj.ofLinear
    { toFun := fun v ↦
        packDijVec (dijCur v) (dijCrd v) (dijVis v)
          (fun j ↦ dijDis v j - dijCrd v - dijWei v j) (dijDis v) (dijBuf v)
      map_add' := fun x y ↦ by
        simp only [dijCur_add, dijCrd_add, dijVis_add, dijWei_add, dijDis_add, dijBuf_add,
          packDijVec_add]
        congr 1; ext j; simp only [Pi.add_apply]; ring
      map_smul' := fun a x ↦ by
        simp only [dijCur_smul, dijCrd_smul, dijVis_smul, dijWei_smul, dijDis_smul, dijBuf_smul,
          packDijVec_smul, RingHom.id_apply]
        congr 1; ext j; simp only [Pi.smul_apply, smul_eq_mul]; ring }

/-- Layer 1 FFN second projection `W₂^{(1)}` (`main.tex:837`): sets `dis ← dis - wei` and
clears `wei ← 0`. -/
def dijW2_1 (n : ℕ) : BilinProj (dijDim n) (dijDim n) :=
  BilinProj.ofLinear
    { toFun := fun v ↦
        packDijVec (dijCur v) (dijCrd v) (dijVis v) 0 (dijDis v - dijWei v) (dijBuf v)
      map_add' := fun x y ↦ by
        simp only [dijCur_add, dijCrd_add, dijVis_add, dijWei_add, dijDis_add, dijBuf_add,
          packDijVec_add, add_zero]
        congr 1; ext j; simp only [Pi.sub_apply, Pi.add_apply]; ring
      map_smul' := fun a x ↦ by
        simp only [dijCur_smul, dijCrd_smul, dijVis_smul, dijWei_smul, dijDis_smul, dijBuf_smul,
          packDijVec_smul, smul_zero, RingHom.id_apply]
        congr 1; ext j; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring }

/-- Layer 1 of the Dijkstra decoder. -/
def dijLayer1 (n : ℕ) : DecoderLayer (dijDim n) 1 where
  dK := n
  dV := dijDim n
  dFF := dijDim n
  heads := ![dijHead1 n]
  W_O := Matrix.of fun i p ↦ if p.2 = i then 1 else 0
  W1 := dijW1_1 n
  W2 := dijW2_1 n

/-- Layer 2 Head 0 (`main.tex:839-842`): bilinear query `(1 - vis) ⊙ (λ - dis)`, key `cur`,
value `[-cur ‖ 0 ‖ cur ‖ 0 ‖ 0 ‖ cur]`. -/
def dijHead2 (n : ℕ) (lam : ℝ) : AttentionHead (dijDim n) n (dijDim n) where
  Q :=
    { bilin := LinearMap.mk₂ ℝ
        (fun x y j ↦ dijVis x j * dijDis y j)
        (fun x₁ x₂ y ↦ by ext j; simp only [dijVis_add, Pi.add_apply]; ring)
        (fun a x y ↦ by ext j; simp only [dijVis_smul, Pi.smul_apply, smul_eq_mul]; ring)
        (fun x y₁ y₂ ↦ by ext j; simp only [dijDis_add, Pi.add_apply]; ring)
        (fun a x y ↦ by ext j; simp only [dijDis_smul, Pi.smul_apply, smul_eq_mul]; ring)
      linear :=
        { toFun := fun v j ↦ -(lam * dijVis v j + dijDis v j)
          map_add' := fun x y ↦ by
            ext j; simp only [dijVis_add, dijDis_add, Pi.add_apply]; ring
          map_smul' := fun a x ↦ by
            ext j; simp only [dijVis_smul, dijDis_smul, Pi.smul_apply, smul_eq_mul,
              RingHom.id_apply]; ring }
      bias := fun _ ↦ lam }
  K := linToMatrix
    { toFun := dijCur
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  V := linToMatrix
    { toFun := fun v ↦ packDijVec (-dijCur v) 0 (dijCur v) 0 0 (dijCur v)
      map_add' := fun x y ↦ by
        simp only [dijCur_add, packDijVec_add, add_zero, neg_add_rev]
        congr 1; exact add_comm _ _
      map_smul' := fun a x ↦ by simp [packDijVec_smul, smul_neg] }

/-- Layer 2 FFN first projection `W₁^{(2)}` (`main.tex:845`): negates `cur` and sets
`buf[i] ← dis[i] + λ · buf[i] - λ · ∑_j buf[j]`. -/
def dijW1_2 (n : ℕ) (lam : ℝ) : BilinProj (dijDim n) (dijDim n) :=
  BilinProj.ofLinear
    { toFun := fun v ↦
        packDijVec (-dijCur v) (dijCrd v) (dijVis v) (dijWei v) (dijDis v)
          (fun i ↦ dijDis v i + lam * dijBuf v i - lam * ∑ j : Fin n, dijBuf v j)
      map_add' := fun x y ↦ by
        simp only [dijCur_add, dijCrd_add, dijVis_add, dijWei_add, dijDis_add, dijBuf_add,
          packDijVec_add, neg_add]
        congr 1; ext i
        simp only [Pi.add_apply, Finset.sum_add_distrib]; ring
      map_smul' := fun a x ↦ by
        simp only [dijCur_smul, dijCrd_smul, dijVis_smul, dijWei_smul, dijDis_smul, dijBuf_smul,
          packDijVec_smul, smul_neg, RingHom.id_apply]
        congr 1; ext i
        simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]; ring }

/-- Layer 2 FFN second projection `W₂^{(2)}` (`main.tex:851`): sets `crd ← ∑_i buf[i]` and
clears `buf ← 0`. -/
def dijW2_2 (n : ℕ) : BilinProj (dijDim n) (dijDim n) :=
  BilinProj.ofLinear
    { toFun := fun v ↦
        packDijVec (dijCur v) (∑ i : Fin n, dijBuf v i) (dijVis v) (dijWei v) (dijDis v) 0
      map_add' := fun x y ↦ by
        simp only [dijCur_add, dijVis_add, dijWei_add, dijDis_add, dijBuf_add, packDijVec_add,
          add_zero, Pi.add_apply, Finset.sum_add_distrib]
      map_smul' := fun a x ↦ by
        simp only [dijCur_smul, dijVis_smul, dijWei_smul, dijDis_smul, dijBuf_smul,
          packDijVec_smul, smul_zero, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum,
          RingHom.id_apply] }

/-- Layer 2 of the Dijkstra decoder. -/
def dijLayer2 (n : ℕ) (lam : ℝ) : DecoderLayer (dijDim n) 1 where
  dK := n
  dV := dijDim n
  dFF := dijDim n
  heads := ![dijHead2 n lam]
  W_O := Matrix.of fun i p ↦ if p.2 = i then 1 else 0
  W1 := dijW1_2 n lam
  W2 := dijW2_2 n

/-- Uniform two-layer, single-head Transformer decoder for Dijkstra's algorithm on `n`-vertex
weighted digraphs with sentinel `λ` (`thm:cotdijkstra`, `main.tex:817-852`). -/
def dijDecoder (n : ℕ) (lam : ℝ) : TransformerDecoder (dijDim n) 2 1 where
  layers := ![dijLayer1 n, dijLayer2 n lam]

/-! ### Section 3: Step-by-Step Verification (`thm:cotdijkstra`) -/

private theorem dijLayer1_attnOut_eq {n m : ℕ} (hm : 0 < m) (seq : Fin m → Fin (dijDim n) → ℝ) :
    (dijLayer1 n).attnOut hm seq = (dijHead1 n).eval hm seq := by
  rw [DecoderLayer.attnOut_oneHead]
  ext i
  change (∑ x : Fin (dijDim n), (if x = i then (1 : ℝ) else 0) * (dijHead1 n).eval hm seq x) =
    (dijHead1 n).eval hm seq i
  simp

private theorem dijLayer2_attnOut_eq {n m : ℕ} (lam : ℝ) (hm : 0 < m)
    (seq : Fin m → Fin (dijDim n) → ℝ) :
    (dijLayer2 n lam).attnOut hm seq = (dijHead2 n lam).eval hm seq := by
  rw [DecoderLayer.attnOut_oneHead]
  ext i
  change (∑ x : Fin (dijDim n), (if x = i then (1 : ℝ) else 0) * (dijHead2 n lam).eval hm seq x) =
    (dijHead2 n lam).eval hm seq i
  simp

private theorem dijLayer1_ffn_pack {n : ℕ} (cur : Fin n → ℝ) (crd : ℝ)
    (vis wei dis buf : Fin n → ℝ) :
    (dijLayer1 n).W2.eval (reluVec ((dijLayer1 n).W1.eval
      (packDijVec cur crd vis wei dis buf))) =
      packDijVec (reluVec cur) (relu crd) (reluVec vis) 0
        (reluVec dis - reluVec (fun j ↦ dis j - crd - wei j)) (reluVec buf) := by
  change (dijW2_1 n).eval (reluVec ((dijW1_1 n).eval (packDijVec cur crd vis wei dis buf))) = _
  simp [dijW1_1, dijW2_1, BilinProj.eval_ofLinear, reluVec_packDijVec]

private theorem dijLayer2_ffn_pack {n : ℕ} (lam : ℝ) (cur : Fin n → ℝ) (crd : ℝ)
    (vis wei dis buf : Fin n → ℝ) :
    (dijLayer2 n lam).W2.eval (reluVec ((dijLayer2 n lam).W1.eval
      (packDijVec cur crd vis wei dis buf))) =
      packDijVec (reluVec (-cur))
        (∑ i : Fin n, relu (dis i + lam * buf i - lam * ∑ j : Fin n, buf j))
        (reluVec vis) (reluVec wei) (reluVec dis) 0 := by
  change (dijW2_2 n).eval (reluVec ((dijW1_2 n lam).eval (packDijVec cur crd vis wei dis buf))) = _
  simp [dijW1_2, dijW2_2, BilinProj.eval_ofLinear, reluVec_packDijVec]

private theorem dijHead1_score {n : ℕ} (α q : Fin (dijDim n) → ℝ) :
    dotProduct ((dijHead1 n).K.mulVec α) ((dijHead1 n).Q.eval q) =
      dotProduct (dijCur α) (dijCur q) := by
  simp only [dijHead1, linToMatrix_mulVec, BilinProj.eval_ofLinear]
  rfl

private theorem dijHead2_score {n : ℕ} (lam : ℝ) (α q : Fin (dijDim n) → ℝ) :
    dotProduct ((dijHead2 n lam).K.mulVec α) ((dijHead2 n lam).Q.eval q) =
      ∑ j : Fin n, dijCur α j * ((1 - dijVis q j) * (lam - dijDis q j)) := by
  simp only [dijHead2, linToMatrix_mulVec, BilinProj.eval_eq, LinearMap.mk₂_apply,
    LinearMap.coe_mk, AddHom.coe_mk, dotProduct, Pi.add_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  change dijCur α j * (dijVis q j * dijDis q j + -(lam * dijVis q j + dijDis q j) + lam) = _
  ring

private theorem sub_relu_sub_eq_min (a b : ℝ) : a - relu (a - b) = min a b := by
  rcases le_total a b with h | h
  · rw [relu_of_nonpos (by linarith), min_eq_left h]; ring
  · rw [relu_of_nonneg (by linarith), min_eq_right h]; ring

/-- Main step-by-step induction for Theorem `thm:cotdijkstra`: for every `0 ≤ t < n`, the `t`-th
CoT token generated by `dijDecoder n lam` equals `dijEncodeState (dijkstraRun G lam s t)`. -/
theorem dijDecoder_cotOutput_eq {n : ℕ} (G : WeightedDigraph n) (lam : ℝ) (s : Fin n)
    (hconn : ∀ v : Fin n, G.Reachable s v) (hlam_pos : 0 < lam) (hlam : G.totalWeight < lam) :
    ∀ t : ℕ, t < n →
      (dijDecoder n lam).cotOutput (dijPrompt G lam) (dijInitToken n lam s) t =
        dijEncodeState (dijkstraRun G lam s t) := by
  intro t
  induction t using Nat.strong_induction_on with
  | ind t ih =>
      intro ht
      cases t with
      | zero => simp [dijInitToken, dijkstraRun_zero]
      | succ t =>
          rw [TransformerDecoder.cotOutput_succ, TransformerDecoder.nextToken_eq,
            TransformerDecoder.evalSeq_two]
          set ctx := (dijDecoder n lam).cotTokens (dijPrompt G lam) (dijInitToken n lam s) t
          have hlen : ctx.length = n + t + 1 := by
            simp [ctx, TransformerDecoder.cotTokens_length, dijPrompt_length]
          have hpos : 0 < ctx.length := by omega
          set seq0 : Fin ctx.length → Fin (dijDim n) → ℝ := fun idx ↦ ctx[idx.val]
          have hseq0_node : ∀ i : Fin n,
              seq0 ⟨i.val, by omega⟩ = dijNodeToken G lam i := by
            intro i
            simp only [seq0, ctx]
            rw [TransformerDecoder.cotTokens_getElem_prompt _ _ _ _ _
              (by rw [dijPrompt_length]; exact i.isLt)]
            exact dijPrompt_getElem G lam i
          have hseq0_cot : ∀ k : ℕ, (hk : k ≤ t) →
              seq0 ⟨n + k, by omega⟩ = dijEncodeState (dijkstraRun G lam s k) := by
            intro k hk
            simp only [seq0, ctx]
            have hidx : (dijPrompt G lam).length + k = n + k := by rw [dijPrompt_length]
            have hget := TransformerDecoder.cotTokens_getElem_cot
              (dijDecoder n lam) (dijPrompt G lam) (dijInitToken n lam s) t k hk
            rw [← ih k (Nat.lt_succ_of_le hk) (by omega)]
            simpa [hidx] using hget
          have hseq0_cur : ∀ idx : Fin ctx.length,
              ∃ v : Fin n, dijCur (seq0 idx) = oneHot v := by
            intro idx
            by_cases hnode : idx.val < n
            · set j : Fin n := ⟨idx.val, hnode⟩
              refine ⟨j, ?_⟩
              have heq : idx = ⟨j.val, by omega⟩ := Fin.ext rfl
              rw [heq, hseq0_node j]
              simp [dijNodeToken]
            · set k := idx.val - n
              have hk : k ≤ t := by omega
              have heq : idx = ⟨n + k, by omega⟩ := Fin.ext (by dsimp [k]; omega)
              rw [heq, hseq0_cot k hk]
              exact ⟨(dijkstraRun G lam s k).cur, by simp [dijEncodeState]⟩
          set seq1 := (dijLayer1 n).evalSeq seq0
          have hseq1_cur : ∀ idx : Fin ctx.length, dijCur (seq1 idx) = dijCur (seq0 idx) := by
            intro idx
            simp only [seq1, DecoderLayer.evalSeq_eq, DecoderLayer.eval_eq, dijLayer1_attnOut_eq]
            obtain ⟨v, hv⟩ := hseq0_cur idx
            set sub : Fin (idx.val + 1) → Fin (dijDim n) → ℝ :=
              fun i ↦ seq0 ⟨i.val, Nat.lt_of_lt_of_le i.isLt idx.isLt⟩
            have hlast : sub ⟨idx.val, Nat.lt_succ_self _⟩ = seq0 idx := by
              simp [sub]
            have hattn_cur : dijCur ((dijHead1 n).eval (Nat.succ_pos idx.val) sub) = 0 := by
              rw [AttentionHead.eval_eq]
              simp [dijHead1, linToMatrix_mulVec]
            have hpack : ∀ x : Fin (dijDim n) → ℝ,
                x = packDijVec (dijCur x) (dijCrd x) (dijVis x)
                  (dijWei x) (dijDis x) (dijBuf x) := by
              intro x; ext k; unfold packDijVec dijCur dijCrd dijVis dijWei dijDis dijBuf
              split_ifs <;> congr 1 <;> apply Fin.ext <;> dsimp only <;> omega
            rw [hpack ((dijHead1 n).eval (Nat.succ_pos idx.val) sub +
              sub ⟨(idx.val + 1) - 1, Nat.sub_lt (Nat.succ_pos idx.val) Nat.one_pos⟩),
              dijLayer1_ffn_pack]
            simp only [dijCur_pack, dijCur_add, hattn_cur, zero_add]
            have hidx_eq : sub ⟨idx.val + 1 - 1, Nat.sub_lt (Nat.succ_pos idx.val) Nat.one_pos⟩ =
                seq0 idx := hlast
            rw [hidx_eq, hv, reluVec_of_nonneg (oneHot_nonneg v)]
          set st := dijkstraRun G lam s t
          have hinv := dijkstraRun_inv G lam s hconn hlam_pos hlam t (Nat.lt_of_succ_lt ht)
          have hlast_idx : (⟨ctx.length - 1, Nat.sub_lt hpos Nat.one_pos⟩ : Fin ctx.length) =
              ⟨n + t, by omega⟩ := Fin.ext (by dsimp only; omega)
          have hseq0_last : seq0 ⟨ctx.length - 1, Nat.sub_lt hpos Nat.one_pos⟩ =
              dijEncodeState st := by
            rw [hlast_idx, hseq0_cot t le_rfl]
          set visV : Fin n → ℝ := fun j ↦ if st.vis j then 1 else 0
          set dis' := dijkstraRelax G lam st
          have hseq1_last : seq1 ⟨ctx.length - 1, Nat.sub_lt hpos Nat.one_pos⟩ =
              packDijVec (oneHot st.cur) (st.dis st.cur) visV 0 dis' 0 := by
            have hL1_eq : seq1 ⟨ctx.length - 1, Nat.sub_lt hpos Nat.one_pos⟩ =
                (dijLayer1 n).eval hpos seq0 := by
              simp only [seq1, DecoderLayer.evalSeq_eq]
              have hcast : ∀ (m₁ m₂ : ℕ) (hm : m₁ = m₂) (h1 : 0 < m₁) (h2 : 0 < m₂)
                  (s₁ : Fin m₁ → Fin (dijDim n) → ℝ) (s₂ : Fin m₂ → Fin (dijDim n) → ℝ),
                  (∀ i : Fin m₁, s₁ i = s₂ ⟨i.val, by omega⟩) →
                  (dijLayer1 n).eval h1 s₁ = (dijLayer1 n).eval h2 s₂ := by
                rintro m₁ _ rfl h1 h2 s₁ s₂ hs
                have : s₁ = s₂ := funext hs; rw [this]
              exact hcast _ _ (by omega) _ _ _ _ fun i ↦ rfl
            rw [hL1_eq, DecoderLayer.eval_eq, dijLayer1_attnOut_eq]
            have hH1_arg : uhaArgmax hpos (fun i ↦
                dotProduct ((dijHead1 n).K.mulVec (seq0 i))
                  ((dijHead1 n).Q.eval (seq0 ⟨ctx.length - 1, Nat.sub_lt hpos Nat.one_pos⟩))) =
                ⟨st.cur.val, by omega⟩ := by
              rw [uhaArgmax_eq_iff]
              have hsc : ∀ idx : Fin ctx.length,
                  dotProduct ((dijHead1 n).K.mulVec (seq0 idx))
                    ((dijHead1 n).Q.eval (seq0 ⟨ctx.length - 1, Nat.sub_lt hpos Nat.one_pos⟩)) =
                  dijCur (seq0 idx) st.cur := by
                intro idx
                rw [dijHead1_score, hseq0_last, dijEncodeState, dijCur_pack,
                  dotProduct_oneHot_right]
              have hsc_cur : dijCur (seq0 ⟨st.cur.val, by omega⟩) st.cur = 1 := by
                rw [hseq0_node st.cur]; simp [dijNodeToken]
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
                  simp only at hval
                  omega
                simp [dijNodeToken, oneHot_apply_ne hne]
            have hH1_eval : (dijHead1 n).eval hpos seq0 =
                packDijVec 0 0 0 (G.edgeRow lam st.cur) 0 0 := by
              rw [AttentionHead.eval_eq, hH1_arg, hseq0_node st.cur]
              simp [dijHead1, linToMatrix_mulVec, dijNodeToken]
            rw [hH1_eval, hseq0_last, dijEncodeState, packDijVec_add]
            simp only [zero_add, add_zero]
            rw [dijLayer1_ffn_pack]
            have hvis_nn : ∀ i, 0 ≤ visV i := fun i ↦ by dsimp [visV]; split_ifs <;> norm_num
            have h0nn : ∀ i : Fin n, (0 : ℝ) ≤ (0 : Fin n → ℝ) i := fun _ ↦ le_rfl
            rw [reluVec_of_nonneg (oneHot_nonneg st.cur),
              relu_of_nonneg (hinv.dis_nonneg st.cur),
              reluVec_of_nonneg hvis_nn, reluVec_of_nonneg hinv.dis_nonneg,
              reluVec_of_nonneg h0nn]
            congr 1
            ext j
            simp only [Pi.sub_apply, reluVec_apply, dis', dijkstraRelax_apply]
            have hsub : st.dis j - st.dis st.cur - G.edgeRow lam st.cur j =
                st.dis j - (st.dis st.cur + G.edgeRow lam st.cur j) := by ring
            rw [hsub, sub_relu_sub_eq_min]
          have hL2_eq :
              (dijLayer2 n lam).evalSeq seq1 ⟨ctx.length - 1, Nat.sub_lt hpos Nat.one_pos⟩ =
                (dijLayer2 n lam).eval hpos seq1 := by
            rw [DecoderLayer.evalSeq_eq]
            have hcast : ∀ (m₁ m₂ : ℕ) (hm : m₁ = m₂) (h1 : 0 < m₁) (h2 : 0 < m₂)
                (s₁ : Fin m₁ → Fin (dijDim n) → ℝ) (s₂ : Fin m₂ → Fin (dijDim n) → ℝ),
                (∀ i : Fin m₁, s₁ i = s₂ ⟨i.val, by omega⟩) →
                (dijLayer2 n lam).eval h1 s₁ = (dijLayer2 n lam).eval h2 s₂ := by
              rintro m₁ _ rfl h1 h2 s₁ s₂ hs
              have : s₁ = s₂ := funext hs; rw [this]
            exact hcast _ _ (by dsimp only; omega) _ _ _ _ fun i ↦ rfl
          change (dijLayer2 n lam).evalSeq seq1 ⟨ctx.length - 1, Nat.sub_lt hpos Nat.one_pos⟩ =
            dijEncodeState (dijkstraRun G lam s (t + 1))
          rw [hL2_eq, DecoderLayer.eval_eq, dijLayer2_attnOut_eq, dijkstraRun_succ]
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
          have hinv' := dijkstraRun_inv G lam s hconn hlam_pos hlam (t + 1) ht
          have hdis'_eq : (dijkstraRun G lam s (t + 1)).dis = dis' := by
            rw [dijkstraRun_succ, dijkstraStep_dis]
          have hj_lt_lam : dis' jstar < lam := by
            have hvis' : (dijkstraRun G lam s (t + 1)).vis jstar = true := by
              rw [dijkstraRun_succ, dijkstraStep_vis]
              exact Function.update_self _ _ _
            have h := (hinv'.vis_exact jstar hvis').2
            rwa [hdis'_eq] at h
          have hj_ne_cur : jstar ≠ st.cur := fun h ↦ by
            have h1 : st.vis jstar = false := hj_unvis
            rw [h, hinv.cur_vis] at h1
            simp at h1
          have hH2_score : ∀ idx : Fin ctx.length,
              dotProduct ((dijHead2 n lam).K.mulVec (seq1 idx))
                ((dijHead2 n lam).Q.eval (seq1 ⟨ctx.length - 1, Nat.sub_lt hpos Nat.one_pos⟩)) =
              ∑ j : Fin n, dijCur (seq0 idx) j * ((1 - visV j) * (lam - dis' j)) := by
            intro idx
            rw [dijHead2_score, hseq1_cur idx, hseq1_last]
            simp
          have hvis_mono : ∀ k ≤ t, st.vis (dijkstraRun G lam s k).cur = true := fun k hk ↦
            dijkstraRun_vis_mono G lam s hk _
              (dijkstraRun_inv G lam s hconn hlam_pos hlam k (by omega)).cur_vis
          have hH2_arg : uhaArgmax hpos (fun i ↦
              dotProduct ((dijHead2 n lam).K.mulVec (seq1 i))
                ((dijHead2 n lam).Q.eval (seq1 ⟨ctx.length - 1, Nat.sub_lt hpos Nat.one_pos⟩))) =
              ⟨jstar.val, by omega⟩ := by
            rw [uhaArgmax_eq_iff]
            have hsc_jstar : dotProduct ((dijHead2 n lam).K.mulVec (seq1 ⟨jstar.val, by omega⟩))
                ((dijHead2 n lam).Q.eval (seq1 ⟨ctx.length - 1, Nat.sub_lt hpos Nat.one_pos⟩)) =
                lam - dis' jstar := by
              rw [hH2_score, hseq0_node jstar]
              simp only [dijNodeToken, dijCur_pack]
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
                simp only [dijNodeToken, dijCur_pack]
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
                simp only [dijEncodeState, dijCur_pack]
                rw [show (∑ x : Fin n, oneHot (dijkstraRun G lam s k).cur x *
                      ((1 - visV x) * (lam - dis' x))) =
                    dotProduct (oneHot (dijkstraRun G lam s k).cur)
                      (fun x ↦ (1 - visV x) * (lam - dis' x)) from rfl,
                  dotProduct_oneHot_left]
                simp only [visV, hvis_mono k hk, ↓reduceIte, sub_self, zero_mul]
                linarith
            · rw [hH2_score]
              have hidx_lt : idx.val < n := lt_trans hlt jstar.isLt
              set j : Fin n := ⟨idx.val, hidx_lt⟩
              have heq : idx = ⟨j.val, by omega⟩ := Fin.ext rfl
              rw [heq, hseq0_node j]
              simp only [dijNodeToken, dijCur_pack]
              rw [show (∑ x : Fin n, oneHot j x * ((1 - visV x) * (lam - dis' x))) =
                  dotProduct (oneHot j) (fun x ↦ (1 - visV x) * (lam - dis' x)) from rfl,
                dotProduct_oneHot_left]
              cases hvj : st.vis j with
              | true => simp only [visV, hvj, ↓reduceIte, sub_self, zero_mul]; linarith
              | false =>
                  simp only [visV, hvj, Bool.false_eq_true, ↓reduceIte, sub_zero, one_mul]
                  have hjlt : j < jstar := hlt
                  linarith [hj_strict j hjlt hvj]
          have hH2_eval : (dijHead2 n lam).eval hpos seq1 =
              packDijVec (-oneHot jstar) 0 (oneHot jstar) 0 0 (oneHot jstar) := by
            rw [AttentionHead.eval_eq, hH2_arg]
            have hcur_j : dijCur (seq1 ⟨jstar.val, by omega⟩) = oneHot jstar := by
              rw [hseq1_cur, hseq0_node jstar]; simp [dijNodeToken]
            simp [dijHead2, linToMatrix_mulVec, hcur_j]
          rw [hH2_eval, hseq1_last, packDijVec_add]
          simp only [zero_add, add_zero]
          rw [dijLayer2_ffn_pack]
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
          rw [hcur_rel, hsum_buf, reluVec_of_nonneg hvis_nn', reluVec_of_nonneg h0nn,
            reluVec_of_nonneg hdis'_nn, hvis_eq]
          simp [dijEncodeState, dijkstraStep_cur, dijkstraStep_vis, dijkstraStep_dis, dis',
            jstar, st]

/-- Theorem `thm:cotdijkstra` (`main.tex:577-579`, `817-852`): for every `n ≥ 1` and sentinel
`λ > 0`, a single uniform two-layer, single-head unique hard-attention Transformer decoder of
dimension `5n + 1` simulates Dijkstra's algorithm on every `n`-vertex source-connected simple
directed graph with positive edge weights satisfying `totalWeight G < λ` in exactly `n - 1`
chain-of-thought steps, producing exact shortest-path distances in `π_dis(y_{n-1})` and
`π_vis(y_{n-1}) = 1^n`. -/
theorem thm_cotdijkstra (n : ℕ) (hn : 0 < n) (lam : ℝ) (hlam_pos : 0 < lam) :
    ∃ dec : TransformerDecoder (dijDim n) 2 1,
      RealizesViaCoT dec
        (fun (inp : WeightedDigraph n × Fin n) ↦
          (∀ v : Fin n, inp.1.Reachable inp.2 v) ∧ inp.1.totalWeight < lam)
        (fun inp ↦ dijPrompt inp.1 lam)
        (fun inp ↦ dijInitToken n lam inp.2)
        (fun _ ↦ n - 1)
        (fun inp t ↦ dijkstraRun inp.1 lam inp.2 t)
        LinearMap.id
        dijEncodeState ∧
      ∀ (G : WeightedDigraph n) (s : Fin n),
        (∀ v : Fin n, G.Reachable s v) → G.totalWeight < lam →
        ∀ v : Fin n,
          dijVis (dec.cotOutput (dijPrompt G lam) (dijInitToken n lam s) (n - 1)) v = 1 ∧
          dijDis (dec.cotOutput (dijPrompt G lam) (dijInitToken n lam s) (n - 1)) v =
            shortestPathDist G s v := by
  refine ⟨dijDecoder n lam, ?_, ?_⟩
  · rw [realizesViaCoT_iff]
    intro inp hvalid t _ ht
    simpa using dijDecoder_cotOutput_eq inp.1 lam inp.2 hvalid.1 hlam_pos hvalid.2 t (by omega)
  · intro G s hconn hlam v
    rw [dijDecoder_cotOutput_eq G lam s hconn hlam_pos hlam (n - 1) (by omega)]
    obtain ⟨hvis, hdis⟩ := dijkstraRun_correct hn G lam s hconn hlam_pos hlam v
    simp [dijEncodeState, hvis, hdis]

end Papers.arxiv_2608_11716
