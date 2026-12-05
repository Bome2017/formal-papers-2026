module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wuyang Zhang, Zhen Luo, Chuqiao Gu,
   Jianming Ma, Yebo Cao, Wangming Yuan, Yinzhi Jin, "Bridging the Compression-Precision
   Paradox: A Hybrid Architecture for Clinical EEG Report Generation with Guaranteed Measurement
   Accuracy", arXiv:2602.10544 (v1), https://arxiv.org/abs/2602.10544v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Data.Matrix.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Hybrid Multirate Gating, Frozen Slot Preservation, and Graph-Aware Attention

Mathematical formalization of Section 4.3 and Section 4.6
(`eq:gating` and `eq:graph-attn`) of *Bridging the Compression-Precision Paradox: A Hybrid
Architecture for Clinical EEG Report Generation with Guaranteed Measurement Accuracy*
(`arXiv:2602.10544v1`):

- High-rate event window cropping.
- Cross-modal bridge concatenation `h_complete = [h_bridge; m_frozen; c_context]`
  (`sections/4_3_Cross_Modal_Bridge.tex:10`) and exact invariance of frozen measurement slots
  under arbitrary neural bridge compression.
- Channel-graph biased softmax attention, positivity, row-stochasticity,
  row-shift invariance, convex-combination value bounds, and recovery of standard scaled
  dot-product attention at $\beta = 0$.

## Main declarations (`Papers.arxiv_2602_10544.*`)

- `highRateCrop`: high-rate stream window extraction $\mathbf{Z}^{(H)}_m$.
- `hybridConcat`, `frozenSlotSlice`, `frozenSlotSlice_hybridConcat`,
  `hybridConcat_frozen_invariant`: hybrid representation and frozen-measurement preservation.
- `softmaxRow`, `graphAttentionLogits`, `graphAttentionWeights`, `graphAttention`:
  channel-graph biased attention operators.
- `graphAttentionWeights_pos`, `sum_graphAttentionWeights_eq_one`,
  `graphAttentionWeights_add_row_const`, `graphAttention_abs_le_max`,
  `graphAttention_zero_bias_eq_scaledDotProduct`: structural and bound guarantees.

## Source correspondence

- `sections/4_3_Cross_Modal_Bridge.tex:10`: `hybridConcat`, `frozenSlotSlice`,
  `frozenSlotSlice_hybridConcat`, `hybridConcat_frozen_invariant`.
- `\label{eq:gating}` (`sections/4_6_Formalization.tex:5-8`): `highRateCrop`.
- `\label{eq:graph-attn}` (`sections/4_6_Formalization.tex:12-15`): `softmaxRow`,
  `graphAttentionLogits`, `graphAttentionWeights`, `graphAttention`,
  `graphAttentionWeights_pos`, `sum_graphAttentionWeights_eq_one`,
  `graphAttentionWeights_add_row_const`, `graphAttention_abs_le_max`,
  `graphAttention_zero_bias_eq_scaledDotProduct`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2602_10544

/-! ### Section 4.6 Eq. (2): High-Rate Event Window Cropping -/

/-- High-rate stream crop $\mathbf{Z}^{(H)}_m = \mathbf{X}^{(H)}[:, t_s : t_s + W]$ of duration $W$
samples starting at $t_s$ with $t_s + W \le T_H$. -/
def highRateCrop {C T_H : ℕ} (X_H : Matrix (Fin C) (Fin T_H) ℝ)
    (t_s W : ℕ) (hbound : t_s + W ≤ T_H) : Matrix (Fin C) (Fin W) ℝ :=
  Matrix.of fun c k ↦ X_H c ⟨t_s + k.1, Nat.lt_of_lt_of_le (Nat.add_lt_add_left k.2 t_s) hbound⟩

@[simp]
lemma highRateCrop_apply {C T_H : ℕ} (X_H : Matrix (Fin C) (Fin T_H) ℝ)
    (t_s W : ℕ) (hbound : t_s + W ≤ T_H) (c : Fin C) (k : Fin W) :
    highRateCrop X_H t_s W hbound c k =
      X_H c ⟨t_s + k.1, Nat.lt_of_lt_of_le (Nat.add_lt_add_left k.2 t_s) hbound⟩ := rfl

/-! ### Section 4.3 Eq. (1): Cross-Modal Bridge Concatenation and Frozen Slots -/

/-- Concatenated hybrid representation
$\mathbf{h}_{\mathrm{complete}} = [\mathbf{h}_{\mathrm{bridge}}; \mathbf{m}_{\mathrm{frozen}};
\mathbf{c}_{\mathrm{context}}]$. -/
def hybridConcat {d_B d_M d_C : ℕ}
    (h_bridge : Fin d_B → ℝ) (m_frozen : Fin d_M → ℝ) (c_context : Fin d_C → ℝ) :
    Fin ((d_B + d_M) + d_C) → ℝ :=
  Fin.append (Fin.append h_bridge m_frozen) c_context

/-- Projection recovering the frozen measurement coordinates $\mathbf{m}_{\mathrm{frozen}}$
from $\mathbf{h}_{\mathrm{complete}}$. -/
def frozenSlotSlice {d_B d_M d_C : ℕ}
    (h_complete : Fin ((d_B + d_M) + d_C) → ℝ) (i : Fin d_M) : ℝ :=
  h_complete (Fin.castAdd d_C (Fin.natAdd d_B i))

/-- Extracting the frozen slot slice from `hybridConcat` recovers `m_frozen` identically. -/
@[simp]
theorem frozenSlotSlice_hybridConcat {d_B d_M d_C : ℕ}
    (h_bridge : Fin d_B → ℝ) (m_frozen : Fin d_M → ℝ) (c_context : Fin d_C → ℝ) :
    frozenSlotSlice (hybridConcat h_bridge m_frozen c_context) = m_frozen := by
  ext i
  simp [frozenSlotSlice, hybridConcat, Fin.append_left, Fin.append_right]

/-- Frozen clinical measurement slots in `hybridConcat` are invariant under arbitrary changes
or compression of `h_bridge` and `c_context`. -/
theorem hybridConcat_frozen_invariant {d_B d_M d_C : ℕ}
    (h_bridge₁ h_bridge₂ : Fin d_B → ℝ) (m_frozen : Fin d_M → ℝ)
    (c_context₁ c_context₂ : Fin d_C → ℝ) :
    frozenSlotSlice (hybridConcat h_bridge₁ m_frozen c_context₁) =
      frozenSlotSlice (hybridConcat h_bridge₂ m_frozen c_context₂) := by
  simp

/-! ### Section 4.6 Eq. (3): Graph-Aware Attention -/

/-- Row-wise softmax $\mathrm{softmax}(x)_j = \exp(x_j) / \sum_{j'} \exp(x_{j'})$. -/
noncomputable def softmaxRow {n : ℕ} (x : Fin n → ℝ) (j : Fin n) : ℝ :=
  Real.exp (x j) / ∑ j' : Fin n, Real.exp (x j')

lemma softmaxRow_def {n : ℕ} (x : Fin n → ℝ) (j : Fin n) :
    softmaxRow x j = Real.exp (x j) / ∑ j' : Fin n, Real.exp (x j') := rfl

/-- Graph-biased attention logits
$\mathbf{L}_{i,j} = (\mathbf{Q}\mathbf{K}^\top)_{i,j} / \sqrt{d} + \beta \mathbf{B}_{i,j}$. -/
noncomputable def graphAttentionLogits {T_q T_k d_k : ℕ}
    (Q : Matrix (Fin T_q) (Fin d_k) ℝ) (K : Matrix (Fin T_k) (Fin d_k) ℝ)
    (B : Matrix (Fin T_q) (Fin T_k) ℝ) (d : ℝ) (β : ℝ) :
    Matrix (Fin T_q) (Fin T_k) ℝ :=
  Matrix.of fun i j ↦ (∑ k : Fin d_k, Q i k * K j k) / Real.sqrt d + β * B i j

/-- Graph-aware attention weights $\mathbf{A} = \mathrm{softmax}(\mathbf{L})$. -/
noncomputable def graphAttentionWeights {T_q T_k d_k : ℕ}
    (Q : Matrix (Fin T_q) (Fin d_k) ℝ) (K : Matrix (Fin T_k) (Fin d_k) ℝ)
    (B : Matrix (Fin T_q) (Fin T_k) ℝ) (d : ℝ) (β : ℝ) :
    Matrix (Fin T_q) (Fin T_k) ℝ :=
  Matrix.of fun i j ↦ softmaxRow (fun j' ↦ graphAttentionLogits Q K B d β i j') j

/-- Graph-aware attention output $\mathrm{Attn}(\mathbf{Q}, \mathbf{K}, \mathbf{V}, \mathbf{B})
= \mathbf{A}\mathbf{V}$. -/
noncomputable def graphAttention {T_q T_k d_k d_v : ℕ}
    (Q : Matrix (Fin T_q) (Fin d_k) ℝ) (K : Matrix (Fin T_k) (Fin d_k) ℝ)
    (V : Matrix (Fin T_k) (Fin d_v) ℝ) (B : Matrix (Fin T_q) (Fin T_k) ℝ)
    (d : ℝ) (β : ℝ) : Matrix (Fin T_q) (Fin d_v) ℝ :=
  Matrix.of fun i m ↦ ∑ j : Fin T_k, graphAttentionWeights Q K B d β i j * V j m

/-- Every graph-aware attention weight is strictly positive when $T_k > 0$. -/
theorem graphAttentionWeights_pos {T_q T_k d_k : ℕ} [Nonempty (Fin T_k)]
    (Q : Matrix (Fin T_q) (Fin d_k) ℝ) (K : Matrix (Fin T_k) (Fin d_k) ℝ)
    (B : Matrix (Fin T_q) (Fin T_k) ℝ) (d : ℝ) (β : ℝ)
    (i : Fin T_q) (j : Fin T_k) :
    0 < graphAttentionWeights Q K B d β i j := by
  rw [graphAttentionWeights, Matrix.of_apply, softmaxRow_def]
  refine div_pos (Real.exp_pos _) ?_
  exact Finset.sum_pos (fun j' _ ↦ Real.exp_pos _) Finset.univ_nonempty

/-- Each row of graph-aware attention weights sums to $1$ when $T_k > 0$. -/
theorem sum_graphAttentionWeights_eq_one {T_q T_k d_k : ℕ} [Nonempty (Fin T_k)]
    (Q : Matrix (Fin T_q) (Fin d_k) ℝ) (K : Matrix (Fin T_k) (Fin d_k) ℝ)
    (B : Matrix (Fin T_q) (Fin T_k) ℝ) (d : ℝ) (β : ℝ) (i : Fin T_q) :
    ∑ j : Fin T_k, graphAttentionWeights Q K B d β i j = 1 := by
  simp only [graphAttentionWeights, Matrix.of_apply, softmaxRow_def, div_eq_mul_inv,
    ← Finset.sum_mul]
  have hden : ∑ j' : Fin T_k, Real.exp (graphAttentionLogits Q K B d β i j') ≠ 0 :=
    (Finset.sum_pos (fun j' _ ↦ Real.exp_pos _) Finset.univ_nonempty).ne'
  exact mul_inv_cancel₀ hden

/-- At spatial bias strength $\beta = 0$, graph-aware attention reduces to standard scaled
dot-product attention (independent of the channel graph bias $\mathbf{B}$). -/
theorem graphAttention_zero_bias_eq_scaledDotProduct {T_q T_k d_k d_v : ℕ}
    (Q : Matrix (Fin T_q) (Fin d_k) ℝ) (K : Matrix (Fin T_k) (Fin d_k) ℝ)
    (V : Matrix (Fin T_k) (Fin d_v) ℝ) (B₁ B₂ : Matrix (Fin T_q) (Fin T_k) ℝ) (d : ℝ) :
    graphAttention Q K V B₁ d 0 = graphAttention Q K V B₂ d 0 := by
  ext i m
  simp [graphAttention, graphAttentionWeights, softmaxRow, graphAttentionLogits]

/-- Adding a row-wise constant offset $c_i$ to the graph bias matrix $\mathbf{B}$ leaves the
softmax attention weights unchanged. -/
theorem graphAttentionWeights_add_row_const {T_q T_k d_k : ℕ}
    (Q : Matrix (Fin T_q) (Fin d_k) ℝ) (K : Matrix (Fin T_k) (Fin d_k) ℝ)
    (B : Matrix (Fin T_q) (Fin T_k) ℝ) (c : Fin T_q → ℝ) (d : ℝ) (β : ℝ) :
    graphAttentionWeights Q K (Matrix.of fun i j ↦ B i j + c i) d β =
      graphAttentionWeights Q K B d β := by
  ext i j
  simp only [graphAttentionWeights, Matrix.of_apply, softmaxRow_def, graphAttentionLogits]
  have hexp : ∀ j' : Fin T_k,
      Real.exp ((∑ k : Fin d_k, Q i k * K j' k) / Real.sqrt d + β * (B i j' + c i)) =
        Real.exp ((∑ k : Fin d_k, Q i k * K j' k) / Real.sqrt d + β * B i j') *
          Real.exp (β * c i) := by
    intro j'
    rw [← Real.exp_add]
    congr 1
    ring
  simp_rw [hexp, ← Finset.sum_mul]
  exact mul_div_mul_right _ _ (Real.exp_ne_zero _)

/-- Convex-combination bound: every coordinate of
$\mathrm{Attn}(\mathbf{Q}, \mathbf{K}, \mathbf{V}, \mathbf{B})$ is bounded in magnitude by any
uniform bound $M$ on the value entries $|\mathbf{V}_{j,m}|$. -/
theorem graphAttention_abs_le_max {T_q T_k d_k d_v : ℕ} [Nonempty (Fin T_k)]
    (Q : Matrix (Fin T_q) (Fin d_k) ℝ) (K : Matrix (Fin T_k) (Fin d_k) ℝ)
    (V : Matrix (Fin T_k) (Fin d_v) ℝ) (B : Matrix (Fin T_q) (Fin T_k) ℝ)
    (d : ℝ) (β : ℝ) (i : Fin T_q) (m : Fin d_v) {M : ℝ} (hV : ∀ j : Fin T_k, |V j m| ≤ M) :
    |graphAttention Q K V B d β i m| ≤ M := by
  rw [graphAttention, Matrix.of_apply]
  calc |∑ j : Fin T_k, graphAttentionWeights Q K B d β i j * V j m|
      ≤ ∑ j : Fin T_k, |graphAttentionWeights Q K B d β i j * V j m| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : Fin T_k, graphAttentionWeights Q K B d β i j * |V j m| := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [abs_mul, abs_of_pos (graphAttentionWeights_pos Q K B d β i j)]
    _ ≤ ∑ j : Fin T_k, graphAttentionWeights Q K B d β i j * M := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        exact mul_le_mul_of_nonneg_left (hV j)
          (graphAttentionWeights_pos Q K B d β i j).le
    _ = (∑ j : Fin T_k, graphAttentionWeights Q K B d β i j) * M := (Finset.sum_mul _ _ _).symm
    _ = M := by rw [sum_graphAttentionWeights_eq_one, one_mul]

end Papers.arxiv_2602_10544
