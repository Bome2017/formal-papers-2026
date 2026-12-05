module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobin A. Driscoll, Yuxing Zhou, "Stable
   evaluation of derivatives for barycentric and continued fraction representations of rational
   functions", arXiv:2601.10667 (v2), https://arxiv.org/abs/2601.10667, DOI:
   https://doi.org/10.1007/s40687-026-00655-6. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Papers.arxiv_2601_10667.ThieleContinuedFraction

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.IntervalCases

/-!
# Higher-Order Derivatives, Algorithm 2, and Rescaling Invariance for TCFs

Formalization of Section 3 (higher-order derivatives, rescaling invariance against underflow, and
Algorithm 2) of Tobin A. Driscoll and Yuxing Zhou, *Stable evaluation of derivatives for barycentric
and continued fraction representations of rational functions* (`arXiv:2601.10667v2`,
`main.tex`, compiled lines 233–270).

Whereas the source paper uses 1-based indexing for `n` nodes `z_1, ..., z_n` and weights
`w_1, ..., w_n`, `Papers.arxiv_2601_10667.ThieleContinuedFraction` uses 0-based indexing
`z w : Fin (n + 1) → 𝕜` (representing `n + 1` nodes and weights). Under this indexing:

- The paper's terminal index `n` corresponds to `n + 1` in `cfOneDivPair (tcfNumVec z ζ) w (n + 1)`
  and `tcfAlgPair z w ζ (n + 1) m`.
- The paper's loop `k = n - 1, ..., 1` corresponds to `1 ≤ k ≤ n`, with `w_{k+1}` given by
  `w ⟨k, _⟩` and `z_k` given by `z ⟨k - 1, _⟩`.
- The paper's final step `k = 0` corresponds to `k = 0`, using `w 0`.

## Main declarations

- **Algorithm 2 pair and derivative evaluators**:
  `Papers.arxiv_2601_10667.tcfAlgPair`, `Papers.arxiv_2601_10667.tcfDerivAlg`,
  `Papers.arxiv_2601_10667.tcfDerivAlgVec`, together with `_def` and recurrence/`@[simp]` APIs.
- **Smoothness and local single-division representation**:
  `Papers.arxiv_2601_10667.contDiffAt_cfOneDivPair_tcfNumVec`,
  `Papers.arxiv_2601_10667.contDiffAt_cfOneDivEval_tcfNumVec`,
  `Papers.arxiv_2601_10667.continuousAt_tcfTailEval_of_ne_zero`,
  `Papers.arxiv_2601_10667.eventually_tcfTailEval_ne_zero`,
  `Papers.arxiv_2601_10667.tcfEval_eventuallyEq_cfOneDivEval_tcfNumVec`,
  `Papers.arxiv_2601_10667.cfOneDivPair_tcfNumVec_zero_snd_ne_zero`,
  `Papers.arxiv_2601_10667.contDiffAt_tcfEval`.
- **Higher-derivative recurrences and Leibniz quotient rules**:
  `Papers.arxiv_2601_10667.iteratedDeriv_cfOneDivPair_tcfNumVec_succ`,
  `Papers.arxiv_2601_10667.iteratedDeriv_cfOneDivPair_tcfNumVec_of_gt`,
  `Papers.arxiv_2601_10667.iteratedDeriv_cfOneDivPair_tcfNumVec_of_one_le`,
  `Papers.arxiv_2601_10667.iteratedDeriv_cfOneDivPair_tcfNumVec_zero`,
  `Papers.arxiv_2601_10667.iteratedDeriv_cfOneDivEval_tcfNumVec`,
  `Papers.arxiv_2601_10667.iteratedDeriv_tcfEval_eq_cfOneDivEval`,
  `Papers.arxiv_2601_10667.iteratedDeriv_tcfEval`.
- **Exact correctness of Algorithm 2**:
  `Papers.arxiv_2601_10667.tcfAlgPair_eq_iteratedDeriv`,
  `Papers.arxiv_2601_10667.tcfDerivAlg_eq_iteratedDeriv_cfOneDivEval`,
  `Papers.arxiv_2601_10667.tcfDerivAlg_eq_iteratedDeriv`,
  `Papers.arxiv_2601_10667.tcfDerivAlgVec_eq_iteratedDeriv`.
- **Rescaling invariance against underflow**:
  `Papers.arxiv_2601_10667.tcfScaleProd`, `Papers.arxiv_2601_10667.tcfAlgPairScaled`,
  `Papers.arxiv_2601_10667.tcfAlgPairScaled_eq_mul`,
  `Papers.arxiv_2601_10667.tcfDerivAlgScaled`,
  `Papers.arxiv_2601_10667.tcfDerivAlgScaled_eq_tcfDerivAlg`,
  `Papers.arxiv_2601_10667.tcfDerivAlgScaled_eq_iteratedDeriv`,
  together with `_def` and recurrence/`@[simp]` APIs.
- **Concrete 3-node witnesses (off-node, nodal, and rescaled)**:
  `Papers.arxiv_2601_10667.tcf_higher_deriv_three_node_witness`,
  `Papers.arxiv_2601_10667.tcf_higher_deriv_nodal_witness`,
  `Papers.arxiv_2601_10667.tcf_rescaled_three_node_witness`.

## Source correspondence

- `main.tex` (`arXiv:2601.10667v2`), Section 3
  (, compiled lines 233–270):
  - Eq.  and initialization (lines 233–242):
    `Papers.arxiv_2601_10667.iteratedDeriv_cfOneDivPair_tcfNumVec_succ`,
    `Papers.arxiv_2601_10667.iteratedDeriv_cfOneDivPair_tcfNumVec_of_one_le`,
    `Papers.arxiv_2601_10667.iteratedDeriv_cfOneDivPair_tcfNumVec_zero`,
    `Papers.arxiv_2601_10667.iteratedDeriv_cfOneDivEval_tcfNumVec`,
    `Papers.arxiv_2601_10667.iteratedDeriv_tcfEval`.
  - Rescaling invariance against underflow (line 243):
    `Papers.arxiv_2601_10667.tcfScaleProd`, `Papers.arxiv_2601_10667.tcfAlgPairScaled`,
    `Papers.arxiv_2601_10667.tcfAlgPairScaled_eq_mul`,
    `Papers.arxiv_2601_10667.tcfDerivAlgScaled`,
    `Papers.arxiv_2601_10667.tcfDerivAlgScaled_eq_tcfDerivAlg`,
    `Papers.arxiv_2601_10667.tcfDerivAlgScaled_eq_iteratedDeriv`,
    `Papers.arxiv_2601_10667.tcf_rescaled_three_node_witness`.
  - Algorithm 2 ( / , lines 245–270):
    `Papers.arxiv_2601_10667.tcfAlgPair`, `Papers.arxiv_2601_10667.tcfDerivAlg`,
    `Papers.arxiv_2601_10667.tcfDerivAlgVec`,
    `Papers.arxiv_2601_10667.tcfAlgPair_eq_iteratedDeriv`,
    `Papers.arxiv_2601_10667.tcfDerivAlg_eq_iteratedDeriv_cfOneDivEval`,
    `Papers.arxiv_2601_10667.tcfDerivAlg_eq_iteratedDeriv`,
    `Papers.arxiv_2601_10667.tcfDerivAlgVec_eq_iteratedDeriv`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2601_10667

open Filter Topology

section AlgPair

variable {𝕜 : Type*} [Ring 𝕜]

/-- Forward-mode automatic differentiation pair `(p_k^{(m)}, q_k^{(m)})` for a Thiele continued
fraction at evaluation point `ζ`, node vector `z`, weight vector `w`, tail index `k`, and
derivative order `m`. Initialized at `(1, 0)` for `m = 0` and `(0, 0)` for `m ≥ 1` when `k > n`,
stepped backwards over `1 ≤ k ≤ n`, and closed at `k = 0`. -/
def tcfAlgPair {n : ℕ} (z w : Fin (n + 1) → 𝕜) (ζ : 𝕜) (k m : ℕ) : 𝕜 × 𝕜 :=
  if 1 ≤ k then
    if hkn : k ≤ n then
      (w ⟨k, Nat.lt_succ_of_le hkn⟩ * (tcfAlgPair z w ζ (k + 1) m).1 +
          (tcfAlgPair z w ζ (k + 1) m).2,
        (ζ - z ⟨k - 1, by omega⟩) * (tcfAlgPair z w ζ (k + 1) m).1 +
          if m = 0 then 0 else (m : 𝕜) * (tcfAlgPair z w ζ (k + 1) (m - 1)).1)
    else (if m = 0 then 1 else 0, 0)
  else
    (w 0 * (tcfAlgPair z w ζ 1 m).1 + (tcfAlgPair z w ζ 1 m).2,
      (tcfAlgPair z w ζ 1 m).1)
termination_by n + 1 - k

/-- Definitional unfolding of `Papers.arxiv_2601_10667.tcfAlgPair`. -/
theorem tcfAlgPair_def {n : ℕ} (z w : Fin (n + 1) → 𝕜) (ζ : 𝕜) (k m : ℕ) :
    tcfAlgPair z w ζ k m =
      if 1 ≤ k then
        if hkn : k ≤ n then
          (w ⟨k, Nat.lt_succ_of_le hkn⟩ * (tcfAlgPair z w ζ (k + 1) m).1 +
              (tcfAlgPair z w ζ (k + 1) m).2,
            (ζ - z ⟨k - 1, by omega⟩) * (tcfAlgPair z w ζ (k + 1) m).1 +
              if m = 0 then 0 else (m : 𝕜) * (tcfAlgPair z w ζ (k + 1) (m - 1)).1)
        else (if m = 0 then 1 else 0, 0)
      else
        (w 0 * (tcfAlgPair z w ζ 1 m).1 + (tcfAlgPair z w ζ 1 m).2,
          (tcfAlgPair z w ζ 1 m).1) := by
  rw [tcfAlgPair]

/-- Terminal initialization of `Papers.arxiv_2601_10667.tcfAlgPair` at `k = n + 1`. -/
theorem tcfAlgPair_succ {n : ℕ} (z w : Fin (n + 1) → 𝕜) (ζ : 𝕜) (m : ℕ) :
    tcfAlgPair z w ζ (n + 1) m = (if m = 0 then 1 else 0, 0) := by
  rw [tcfAlgPair_def]; split_ifs <;> first | rfl | omega

/-- Zero-order terminal initialization `(p_{n+1}^{(0)}, q_{n+1}^{(0)}) = (1, 0)` of
`Papers.arxiv_2601_10667.tcfAlgPair`. -/
@[simp, grind =] theorem tcfAlgPair_succ_zero {n : ℕ} (z w : Fin (n + 1) → 𝕜) (ζ : 𝕜) :
    tcfAlgPair z w ζ (n + 1) 0 = (1, 0) := by
  rw [tcfAlgPair_succ]; simp

/-- Positive-order terminal initialization `(p_{n+1}^{(m+1)}, q_{n+1}^{(m+1)}) = (0, 0)` of
`Papers.arxiv_2601_10667.tcfAlgPair`. -/
@[simp, grind =] theorem tcfAlgPair_succ_succ {n : ℕ} (z w : Fin (n + 1) → 𝕜) (ζ : 𝕜) (m : ℕ) :
    tcfAlgPair z w ζ (n + 1) (m + 1) = (0, 0) := by
  rw [tcfAlgPair_succ]; simp

/-- Out-of-bounds value of `Papers.arxiv_2601_10667.tcfAlgPair` for `n < k`. -/
theorem tcfAlgPair_of_gt {n : ℕ} (z w : Fin (n + 1) → 𝕜) (ζ : 𝕜) {k : ℕ} (hk : n < k)
    (m : ℕ) :
    tcfAlgPair z w ζ k m = (if m = 0 then 1 else 0, 0) := by
  rw [tcfAlgPair_def]; split_ifs <;> first | rfl | omega

/-- Backward recurrence step of `Papers.arxiv_2601_10667.tcfAlgPair` for `1 ≤ k ≤ n`. -/
theorem tcfAlgPair_of_one_le {n : ℕ} (z w : Fin (n + 1) → 𝕜) (ζ : 𝕜) {k : ℕ} (hk1 : 1 ≤ k)
    (hkn : k ≤ n) (m : ℕ) :
    tcfAlgPair z w ζ k m =
      (w ⟨k, Nat.lt_succ_of_le hkn⟩ * (tcfAlgPair z w ζ (k + 1) m).1 +
          (tcfAlgPair z w ζ (k + 1) m).2,
        (ζ - z ⟨k - 1, by omega⟩) * (tcfAlgPair z w ζ (k + 1) m).1 +
          if m = 0 then 0 else (m : 𝕜) * (tcfAlgPair z w ζ (k + 1) (m - 1)).1) := by
  rw [tcfAlgPair_def]
  simp only [hk1, hkn, ↓reduceIte, ↓reduceDIte]

/-- Zero-order backward recurrence step of `Papers.arxiv_2601_10667.tcfAlgPair` for
`1 ≤ k ≤ n`. -/
theorem tcfAlgPair_of_one_le_zero {n : ℕ} (z w : Fin (n + 1) → 𝕜) (ζ : 𝕜) {k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    tcfAlgPair z w ζ k 0 =
      (w ⟨k, Nat.lt_succ_of_le hkn⟩ * (tcfAlgPair z w ζ (k + 1) 0).1 +
          (tcfAlgPair z w ζ (k + 1) 0).2,
        (ζ - z ⟨k - 1, by omega⟩) * (tcfAlgPair z w ζ (k + 1) 0).1) := by
  rw [tcfAlgPair_of_one_le z w ζ hk1 hkn 0]; simp

/-- Positive-order backward recurrence step of `Papers.arxiv_2601_10667.tcfAlgPair` for
`1 ≤ k ≤ n`. -/
theorem tcfAlgPair_of_one_le_succ {n : ℕ} (z w : Fin (n + 1) → 𝕜) (ζ : 𝕜) {k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ n) (m : ℕ) :
    tcfAlgPair z w ζ k (m + 1) =
      (w ⟨k, Nat.lt_succ_of_le hkn⟩ * (tcfAlgPair z w ζ (k + 1) (m + 1)).1 +
          (tcfAlgPair z w ζ (k + 1) (m + 1)).2,
        (ζ - z ⟨k - 1, by omega⟩) * (tcfAlgPair z w ζ (k + 1) (m + 1)).1 +
          ((m + 1 : ℕ) : 𝕜) * (tcfAlgPair z w ζ (k + 1) m).1) := by
  rw [tcfAlgPair_of_one_le z w ζ hk1 hkn (m + 1)]; simp

/-- Final closure step `(p_0^{(m)}, q_0^{(m)}) = (w_0 p_1^{(m)} + q_1^{(m)}, p_1^{(m)})` of
`Papers.arxiv_2601_10667.tcfAlgPair`. -/
@[simp, grind =] theorem tcfAlgPair_zero {n : ℕ} (z w : Fin (n + 1) → 𝕜) (ζ : 𝕜) (m : ℕ) :
    tcfAlgPair z w ζ 0 m =
      (w 0 * (tcfAlgPair z w ζ 1 m).1 + (tcfAlgPair z w ζ 1 m).2,
        (tcfAlgPair z w ζ 1 m).1) := by
  rw [tcfAlgPair_def]; simp

end AlgPair

section DerivAlg

variable {𝕜 : Type*} [Field 𝕜]

/-- At derivative order `m = 0`, `Papers.arxiv_2601_10667.tcfAlgPair` agrees identically with
`Papers.arxiv_2601_10667.cfOneDivPair` under the TCF embedding
`Papers.arxiv_2601_10667.tcfNumVec`. -/
theorem tcfAlgPair_zero_order {n : ℕ} (z w : Fin (n + 1) → 𝕜) (ζ : 𝕜) (k : ℕ) :
    tcfAlgPair z w ζ k 0 = cfOneDivPair (tcfNumVec z ζ) w k := by
  rcases Nat.lt_or_ge n k with hgt | hle
  · rw [tcfAlgPair_of_gt z w ζ hgt 0, cfOneDivPair_of_gt (tcfNumVec z ζ) w hgt]
    simp
  · suffices ∀ d : ℕ, ∀ k : ℕ, k + d = n + 1 →
        tcfAlgPair z w ζ k 0 = cfOneDivPair (tcfNumVec z ζ) w k from
      this (n + 1 - k) k (by omega)
    intro d
    induction d with
    | zero =>
      intro k hk
      have hk_eq : k = n + 1 := by omega
      subst hk_eq
      rw [tcfAlgPair_succ_zero, cfOneDivPair_succ]
    | succ d ih =>
      intro k hk
      by_cases hk0 : k = 0
      · subst hk0
        have ih1 := ih 1 (by omega)
        rw [tcfAlgPair_zero, cfOneDivPair_zero, ih1]
      · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
        have hkn : k ≤ n := by omega
        have ih_next := ih (k + 1) (by omega)
        rw [tcfAlgPair_of_one_le_zero z w ζ hk1 hkn,
          cfOneDivPair_of_one_le (tcfNumVec z ζ) w hk1 hkn,
          tcfNumVec_of_pos z ζ hk1 hkn, ih_next]

/-- Nonvanishing of `(cfOneDivPair (tcfNumVec z ζ) w 0).2` when all TCF tail denominators
`tcfTailEval z w ζ j` (`1 ≤ j ≤ n`) are nonzero. -/
theorem cfOneDivPair_tcfNumVec_zero_snd_ne_zero {n : ℕ} (z w : Fin (n + 1) → 𝕜) {ζ : 𝕜}
    (hden : ∀ j : ℕ, 1 ≤ j → j ≤ n → tcfTailEval z w ζ j ≠ 0) :
    (cfOneDivPair (tcfNumVec z ζ) w 0).2 ≠ 0 := by
  refine cfOneDivPair_zero_snd_ne_zero (tcfNumVec z ζ) w fun j hj1 hjn ↦ ?_
  have htail := cfTailSeq_add_eq_tcfTailEval z w ζ (n - j) j hjn (Nat.add_sub_of_le hjn)
  rw [tcfDenVec_def] at htail
  rw [htail]
  exact hden j hj1 hjn

/-- Scalar evaluator for the `m`-th derivative `r^{(m)}(ζ)` of a Thiele continued fraction,
computed via strong recursion using Leibniz's rule on `r * q_0 = p_0`. -/
def tcfDerivAlg {n : ℕ} (z w : Fin (n + 1) → 𝕜) (ζ : 𝕜) (m : ℕ) : 𝕜 :=
  if m = 0 then
    (tcfAlgPair z w ζ 0 0).1 / (tcfAlgPair z w ζ 0 0).2
  else
    ((tcfAlgPair z w ζ 0 m).1 -
      ∑ j ∈ (Finset.Icc 1 m).attach,
        (m.choose j.1 : 𝕜) * tcfDerivAlg z w ζ (m - j.1) *
          (tcfAlgPair z w ζ 0 j.1).2) /
      (tcfAlgPair z w ζ 0 0).2
termination_by m
decreasing_by
  have hj := j.2
  rw [Finset.mem_Icc] at hj
  omega

/-- Definitional unfolding of `Papers.arxiv_2601_10667.tcfDerivAlg`. -/
theorem tcfDerivAlg_def {n : ℕ} (z w : Fin (n + 1) → 𝕜) (ζ : 𝕜) (m : ℕ) :
    tcfDerivAlg z w ζ m =
      if m = 0 then
        (tcfAlgPair z w ζ 0 0).1 / (tcfAlgPair z w ζ 0 0).2
      else
        ((tcfAlgPair z w ζ 0 m).1 -
          ∑ j ∈ Finset.Icc 1 m,
            (m.choose j : 𝕜) * tcfDerivAlg z w ζ (m - j) *
              (tcfAlgPair z w ζ 0 j).2) /
          (tcfAlgPair z w ζ 0 0).2 := by
  by_cases hm : m = 0
  · subst hm
    rw [tcfDerivAlg]
    simp
  · rw [tcfDerivAlg]
    simp only [hm, ↓reduceIte]
    congr 2
    exact Finset.sum_attach (Finset.Icc 1 m) fun j ↦
      (m.choose j : 𝕜) * tcfDerivAlg z w ζ (m - j) * (tcfAlgPair z w ζ 0 j).2

/-- Base step `r^{(0)} = p_0^{(0)} / q_0^{(0)}` of `Papers.arxiv_2601_10667.tcfDerivAlg`. -/
@[simp, grind =] theorem tcfDerivAlg_zero {n : ℕ} (z w : Fin (n + 1) → 𝕜) (ζ : 𝕜) :
    tcfDerivAlg z w ζ 0 = (tcfAlgPair z w ζ 0 0).1 / (tcfAlgPair z w ζ 0 0).2 := by
  rw [tcfDerivAlg_def]; simp

/-- Recursive Leibniz step of `Papers.arxiv_2601_10667.tcfDerivAlg` for positive derivative order
`m + 1`. -/
theorem tcfDerivAlg_succ {n : ℕ} (z w : Fin (n + 1) → 𝕜) (ζ : 𝕜) (m : ℕ) :
    tcfDerivAlg z w ζ (m + 1) =
      ((tcfAlgPair z w ζ 0 (m + 1)).1 -
        ∑ j ∈ Finset.Icc 1 (m + 1),
          ((m + 1).choose j : 𝕜) * tcfDerivAlg z w ζ (m + 1 - j) *
            (tcfAlgPair z w ζ 0 j).2) /
        (tcfAlgPair z w ζ 0 0).2 := by
  rw [tcfDerivAlg_def]; simp

/-- Unified formula for `Papers.arxiv_2601_10667.tcfDerivAlg` valid for all `m : ℕ`. -/
theorem tcfDerivAlg_eq {n : ℕ} (z w : Fin (n + 1) → 𝕜) (ζ : 𝕜) (m : ℕ) :
    tcfDerivAlg z w ζ m =
      ((tcfAlgPair z w ζ 0 m).1 -
        ∑ j ∈ Finset.Icc 1 m,
          (m.choose j : 𝕜) * tcfDerivAlg z w ζ (m - j) *
            (tcfAlgPair z w ζ 0 j).2) /
        (tcfAlgPair z w ζ 0 0).2 := by
  cases m with
  | zero => simp [tcfDerivAlg_zero]
  | succ m => exact tcfDerivAlg_succ z w ζ m

/-- Single-node evaluation `r^{(0)} = w_0` of `Papers.arxiv_2601_10667.tcfDerivAlg`. -/
theorem tcfDerivAlg_fin_one_zero (z w : Fin 1 → 𝕜) (ζ : 𝕜) :
    tcfDerivAlg z w ζ 0 = w 0 := by
  rw [tcfDerivAlg_zero, tcfAlgPair_zero, tcfAlgPair_succ_zero]
  simp

/-- Single-node higher derivative `r^{(m+1)} = 0` of `Papers.arxiv_2601_10667.tcfDerivAlg`. -/
@[simp, grind =] theorem tcfDerivAlg_fin_one_succ (z w : Fin 1 → 𝕜) (ζ : 𝕜) (m : ℕ) :
    tcfDerivAlg z w ζ (m + 1) = 0 := by
  rw [tcfDerivAlg_succ, tcfAlgPair_zero, tcfAlgPair_succ_succ, tcfAlgPair_zero,
    tcfAlgPair_succ_zero]
  have hsum : ∀ j ∈ Finset.Icc 1 (m + 1),
      ((m + 1).choose j : 𝕜) * tcfDerivAlg z w ζ (m + 1 - j) *
        (tcfAlgPair z w ζ 0 j).2 = 0 := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    obtain ⟨j', hj'⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hj.1)
    subst hj'
    rw [tcfAlgPair_zero, tcfAlgPair_succ_succ]
    simp
  rw [Finset.sum_eq_zero hsum]
  simp

/-- Vector evaluator returning Thiele continued fraction derivatives
`(r^{(0)}, r^{(1)}, ..., r^{(μ)})` up to maximum derivative order `μ`. -/
def tcfDerivAlgVec {n : ℕ} (z w : Fin (n + 1) → 𝕜) (ζ : 𝕜) (μ : ℕ) : Fin (μ + 1) → 𝕜 :=
  fun m ↦ tcfDerivAlg z w ζ m.1

/-- Definitional unfolding of `Papers.arxiv_2601_10667.tcfDerivAlgVec`. -/
theorem tcfDerivAlgVec_def {n : ℕ} (z w : Fin (n + 1) → 𝕜) (ζ : 𝕜) (μ : ℕ) :
    tcfDerivAlgVec z w ζ μ = fun m ↦ tcfDerivAlg z w ζ m.1 := by
  rfl

/-- Pointwise evaluation of `Papers.arxiv_2601_10667.tcfDerivAlgVec`. -/
@[simp, grind =] theorem tcfDerivAlgVec_apply {n : ℕ} (z w : Fin (n + 1) → 𝕜) (ζ : 𝕜)
    (μ : ℕ) (m : Fin (μ + 1)) :
    tcfDerivAlgVec z w ζ μ m = tcfDerivAlg z w ζ m.1 := by
  rw [tcfDerivAlgVec_def]

end DerivAlg

section Smoothness

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

/-- Both components of `fun x ↦ cfOneDivPair (tcfNumVec z x) w k` are `ContDiffAt 𝕜 s`
everywhere for every `k : ℕ`, `ζ : 𝕜`, and `s : WithTop ℕ∞`. -/
theorem contDiffAt_cfOneDivPair_tcfNumVec {n : ℕ} (z w : Fin (n + 1) → 𝕜) (k : ℕ)
    (ζ : 𝕜) (s : WithTop ℕ∞) :
    ContDiffAt 𝕜 s (fun x ↦ (cfOneDivPair (tcfNumVec z x) w k).1) ζ ∧
      ContDiffAt 𝕜 s (fun x ↦ (cfOneDivPair (tcfNumVec z x) w k).2) ζ := by
  rcases Nat.lt_or_ge n k with hgt | hle
  · have h1 : (fun x ↦ (cfOneDivPair (tcfNumVec z x) w k).1) = fun _ ↦ 1 := by
      funext x
      rw [cfOneDivPair_of_gt (tcfNumVec z x) w hgt]
    have h2 : (fun x ↦ (cfOneDivPair (tcfNumVec z x) w k).2) = fun _ ↦ 0 := by
      funext x
      rw [cfOneDivPair_of_gt (tcfNumVec z x) w hgt]
    rw [h1, h2]
    exact ⟨contDiffAt_const, contDiffAt_const⟩
  · suffices ∀ d : ℕ, ∀ k : ℕ, k + d = n + 1 →
        ContDiffAt 𝕜 s (fun x ↦ (cfOneDivPair (tcfNumVec z x) w k).1) ζ ∧
          ContDiffAt 𝕜 s (fun x ↦ (cfOneDivPair (tcfNumVec z x) w k).2) ζ from
      this (n + 1 - k) k (by omega)
    intro d
    induction d with
    | zero =>
      intro k hk
      have hk_eq : k = n + 1 := by omega
      subst hk_eq
      have h1 : (fun x ↦ (cfOneDivPair (tcfNumVec z x) w (n + 1)).1) = fun _ ↦ 1 := by
        funext x; rw [cfOneDivPair_succ]
      have h2 : (fun x ↦ (cfOneDivPair (tcfNumVec z x) w (n + 1)).2) = fun _ ↦ 0 := by
        funext x; rw [cfOneDivPair_succ]
      rw [h1, h2]
      exact ⟨contDiffAt_const, contDiffAt_const⟩
    | succ d ih =>
      intro k hk
      by_cases hk0 : k = 0
      · subst hk0
        obtain ⟨ih1, ih2⟩ := ih 1 (by omega)
        have h1 : (fun x ↦ (cfOneDivPair (tcfNumVec z x) w 0).1) =
            fun x ↦ w 0 * (cfOneDivPair (tcfNumVec z x) w 1).1 +
              (cfOneDivPair (tcfNumVec z x) w 1).2 := by
          funext x; rw [cfOneDivPair_zero]
        have h2 : (fun x ↦ (cfOneDivPair (tcfNumVec z x) w 0).2) =
            fun x ↦ (cfOneDivPair (tcfNumVec z x) w 1).1 := by
          funext x; rw [cfOneDivPair_zero]
        rw [h1, h2]
        exact ⟨(contDiffAt_const.mul ih1).add ih2, ih1⟩
      · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
        have hkn : k ≤ n := by omega
        obtain ⟨ih1, ih2⟩ := ih (k + 1) (by omega)
        have h1 : (fun x ↦ (cfOneDivPair (tcfNumVec z x) w k).1) =
            fun x ↦ w ⟨k, Nat.lt_succ_of_le hkn⟩ *
                (cfOneDivPair (tcfNumVec z x) w (k + 1)).1 +
              (cfOneDivPair (tcfNumVec z x) w (k + 1)).2 := by
          funext x; rw [cfOneDivPair_of_one_le (tcfNumVec z x) w hk1 hkn]
        have h2 : (fun x ↦ (cfOneDivPair (tcfNumVec z x) w k).2) =
            fun x ↦ (x - z ⟨k - 1, by omega⟩) *
              (cfOneDivPair (tcfNumVec z x) w (k + 1)).1 := by
          funext x
          rw [cfOneDivPair_of_one_le (tcfNumVec z x) w hk1 hkn, tcfNumVec_of_pos z x hk1 hkn]
        rw [h1, h2]
        exact ⟨(contDiffAt_const.mul ih1).add ih2,
          ((contDiffAt_id (𝕜 := 𝕜)).sub contDiffAt_const).mul ih1⟩

/-- Regularity (`ContDiffAt 𝕜 s`) of `fun x ↦ cfOneDivEval (tcfNumVec z x) w` whenever
`(cfOneDivPair (tcfNumVec z ζ) w 0).2 ≠ 0`. -/
theorem contDiffAt_cfOneDivEval_tcfNumVec {n : ℕ} (z w : Fin (n + 1) → 𝕜) {ζ : 𝕜}
    (hq0 : (cfOneDivPair (tcfNumVec z ζ) w 0).2 ≠ 0) (s : WithTop ℕ∞) :
    ContDiffAt 𝕜 s (fun x ↦ cfOneDivEval (tcfNumVec z x) w) ζ := by
  have heq : (fun x ↦ cfOneDivEval (tcfNumVec z x) w) =
      fun x ↦ (cfOneDivPair (tcfNumVec z x) w 0).1 / (cfOneDivPair (tcfNumVec z x) w 0).2 := by
    funext x; exact cfOneDivEval_def (tcfNumVec z x) w
  rw [heq]
  obtain ⟨hp0, hq0_diff⟩ := contDiffAt_cfOneDivPair_tcfNumVec z w 0 ζ s
  exact hp0.div hq0_diff hq0

/-- Continuity of `fun x ↦ tcfTailEval z w x j` at `ζ` whenever all strictly higher tail
denominators `tcfTailEval z w ζ i` (`j < i ≤ n`) are nonzero. -/
theorem continuousAt_tcfTailEval_of_ne_zero {n : ℕ} (z w : Fin (n + 1) → 𝕜) (ζ : 𝕜) (j : ℕ)
    (hden : ∀ i : ℕ, j < i → i ≤ n → tcfTailEval z w ζ i ≠ 0) :
    ContinuousAt (fun x ↦ tcfTailEval z w x j) ζ := by
  rcases Nat.lt_or_ge n j with hgt | hle
  · have hconst : (fun x ↦ tcfTailEval z w x j) = fun _ ↦ 0 := by
      funext x; exact tcfTailEval_of_gt z w x hgt
    rw [hconst]
    exact continuousAt_const
  · suffices ∀ d : ℕ, ∀ j : ℕ, j + d = n →
        (∀ i : ℕ, j < i → i ≤ n → tcfTailEval z w ζ i ≠ 0) →
        ContinuousAt (fun x ↦ tcfTailEval z w x j) ζ from
      this (n - j) j (by omega) hden
    intro d
    induction d with
    | zero =>
      intro j hj _
      have hj_eq : j = n := by omega
      have hconst : (fun x ↦ tcfTailEval z w x j) = fun _ ↦ w ⟨n, Nat.lt_succ_self n⟩ := by
        funext x; rw [hj_eq, tcfTailEval_last]
      rw [hconst]
      exact continuousAt_const
    | succ d ih =>
      intro j hj hdenj
      have hjn : j < n := by omega
      have ih_next : ContinuousAt (fun x ↦ tcfTailEval z w x (j + 1)) ζ :=
        ih (j + 1) (by omega) fun i hij hi ↦ hdenj i (by omega) hi
      have hne : tcfTailEval z w ζ (j + 1) ≠ 0 := hdenj (j + 1) (by omega) (by omega)
      have hfun : (fun x ↦ tcfTailEval z w x j) =
          fun x ↦ w ⟨j, Nat.lt_succ_of_lt hjn⟩ +
            (x - z ⟨j, Nat.lt_succ_of_lt hjn⟩) / tcfTailEval z w x (j + 1) := by
        funext x; exact tcfTailEval_of_lt z w x hjn
      rw [hfun]
      exact continuousAt_const.add
        ((continuousAt_id.sub continuousAt_const).div ih_next hne)

/-- Neighborhood persistence of nonzero TCF tail denominators: if `tcfTailEval z w ζ j ≠ 0` for
all `1 ≤ j ≤ n`, then the same holds on a neighborhood of `ζ`. -/
theorem eventually_tcfTailEval_ne_zero {n : ℕ} (z w : Fin (n + 1) → 𝕜) (ζ : 𝕜)
    (hden : ∀ j : ℕ, 1 ≤ j → j ≤ n → tcfTailEval z w ζ j ≠ 0) :
    ∀ᶠ x in 𝓝 ζ, ∀ j : ℕ, 1 ≤ j → j ≤ n → tcfTailEval z w x j ≠ 0 := by
  have hfin : ∀ j ∈ Finset.Icc 1 n, ∀ᶠ x in 𝓝 ζ, tcfTailEval z w x j ≠ 0 := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    have hcont : ContinuousAt (fun x ↦ tcfTailEval z w x j) ζ :=
      continuousAt_tcfTailEval_of_ne_zero z w ζ j fun i hij hi ↦ hden i (by omega) hi
    exact hcont.eventually_ne (hden j hj.1 hj.2)
  filter_upwards [(Filter.eventually_all_finset (Finset.Icc 1 n)).mpr hfin] with x hx j hj1 hjn
  exact hx j (Finset.mem_Icc.mpr ⟨hj1, hjn⟩)

/-- Local identification of `tcfEval z w` with `fun x ↦ cfOneDivEval (tcfNumVec z x) w` on a
neighborhood of `ζ` when all TCF tail denominators `1 ≤ j ≤ n` at `ζ` are nonzero. -/
theorem tcfEval_eventuallyEq_cfOneDivEval_tcfNumVec {n : ℕ} (z w : Fin (n + 1) → 𝕜) {ζ : 𝕜}
    (hden : ∀ j : ℕ, 1 ≤ j → j ≤ n → tcfTailEval z w ζ j ≠ 0) :
    tcfEval z w =ᶠ[𝓝 ζ] fun x ↦ cfOneDivEval (tcfNumVec z x) w := by
  filter_upwards [eventually_tcfTailEval_ne_zero z w ζ hden] with x hx
  exact (cfOneDivEval_tcfNumVec z w x hx).symm

/-- Arbitrary-order regularity (`ContDiffAt 𝕜 s`) of `tcfEval z w` at `ζ` whenever all TCF tail
denominators `1 ≤ j ≤ n` at `ζ` are nonzero. -/
theorem contDiffAt_tcfEval {n : ℕ} (z w : Fin (n + 1) → 𝕜) {ζ : 𝕜}
    (hden : ∀ j : ℕ, 1 ≤ j → j ≤ n → tcfTailEval z w ζ j ≠ 0) (s : WithTop ℕ∞) :
    ContDiffAt 𝕜 s (tcfEval z w) ζ := by
  have hq0 : (cfOneDivPair (tcfNumVec z ζ) w 0).2 ≠ 0 :=
    cfOneDivPair_tcfNumVec_zero_snd_ne_zero z w hden
  exact (contDiffAt_cfOneDivEval_tcfNumVec z w hq0 s).congr_of_eventuallyEq
    (tcfEval_eventuallyEq_cfOneDivEval_tcfNumVec z w hden)

end Smoothness

section HigherDerivatives

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

private lemma iteratedDeriv_sub_const_eq (c ζ : 𝕜) (m : ℕ) :
    iteratedDeriv m (fun x ↦ x - c) ζ = if m = 0 then ζ - c else if m = 1 then 1 else 0 := by
  have hsub : (fun x : 𝕜 ↦ x - c) = (id : 𝕜 → 𝕜) - fun _ ↦ c := rfl
  rw [hsub, iteratedDeriv_sub contDiffAt_id contDiffAt_const, iteratedDeriv_id,
    iteratedDeriv_const]
  cases m with
  | zero => simp
  | succ m =>
    cases m with
    | zero => simp
    | succ m => simp

private lemma iteratedDeriv_linear_mul {f : 𝕜 → 𝕜} (c ζ : 𝕜) (hf : ContDiffAt 𝕜 ⊤ f ζ)
    (m : ℕ) :
    iteratedDeriv m (fun x ↦ (x - c) * f x) ζ =
      (ζ - c) * iteratedDeriv m f ζ +
        if m = 0 then 0 else (m : 𝕜) * iteratedDeriv (m - 1) f ζ := by
  have hlin : ContDiffAt 𝕜 (m : WithTop ℕ∞) (fun x : 𝕜 ↦ x - c) ζ :=
    contDiffAt_id.sub contDiffAt_const
  rw [iteratedDeriv_fun_mul hlin (hf.of_le le_top)]
  cases m with
  | zero => simp
  | succ m =>
    rw [Finset.sum_range_succ', Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero,
      Finset.sum_range_succ', Nat.choose_one_right]
    have hrest : ∀ i ∈ Finset.range m,
        ((m + 1).choose (i + 2) : 𝕜) * iteratedDeriv (i + 2) (fun x ↦ x - c) ζ *
          iteratedDeriv (m + 1 - (i + 2)) f ζ = 0 := by
      intro i _
      simp [iteratedDeriv_sub_const_eq]
    rw [Finset.sum_eq_zero hrest, zero_add]
    simp [iteratedDeriv_sub_const_eq]
    ring

private lemma iteratedDeriv_div_eq {f g : 𝕜 → 𝕜} {m : ℕ} {ζ : 𝕜}
    (hf : ContDiffAt 𝕜 m f ζ) (hg : ContDiffAt 𝕜 m g ζ) (hg0 : g ζ ≠ 0) :
    iteratedDeriv m (fun x ↦ f x / g x) ζ =
      (iteratedDeriv m f ζ -
        ∑ j ∈ Finset.Icc 1 m,
          (m.choose j : 𝕜) * iteratedDeriv (m - j) (fun x ↦ f x / g x) ζ *
            iteratedDeriv j g ζ) / g ζ := by
  let r : 𝕜 → 𝕜 := fun x ↦ f x / g x
  have hr_cont : ContDiffAt 𝕜 m r ζ := hf.div hg hg0
  have hne_nhds : ∀ᶠ x in 𝓝 ζ, g x ≠ 0 := hg.continuousAt.eventually_ne hg0
  have hev : (fun x ↦ g x * r x) =ᶠ[𝓝 ζ] f := by
    filter_upwards [hne_nhds] with x hx
    exact mul_div_cancel₀ (f x) hx
  have hmul : iteratedDeriv m f ζ =
      ∑ j ∈ Finset.range (m + 1),
        (m.choose j : 𝕜) * iteratedDeriv j g ζ * iteratedDeriv (m - j) r ζ := by
    rw [← hev.iteratedDeriv_eq m]
    exact iteratedDeriv_fun_mul hg hr_cont
  rw [← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot (Nat.zero_lt_succ m)] at hmul
  simp only [zero_add, Nat.succ_eq_add_one, Finset.Ico_add_one_right_eq_Icc,
    Nat.choose_zero_right, Nat.cast_one, one_mul, iteratedDeriv_zero, Nat.sub_zero] at hmul
  have hsum : iteratedDeriv m f ζ -
      ∑ j ∈ Finset.Icc 1 m, (m.choose j : 𝕜) * iteratedDeriv (m - j) r ζ * iteratedDeriv j g ζ =
      g ζ * iteratedDeriv m r ζ := by
    have hcomm : ∑ j ∈ Finset.Icc 1 m,
          (m.choose j : 𝕜) * iteratedDeriv (m - j) r ζ * iteratedDeriv j g ζ =
        ∑ j ∈ Finset.Icc 1 m,
          (m.choose j : 𝕜) * iteratedDeriv j g ζ * iteratedDeriv (m - j) r ζ :=
      Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hcomm, hmul]
    ring
  rw [hsum, mul_div_cancel_left₀ _ hg0]

/-- Terminal higher-derivative initialization of `cfOneDivPair (tcfNumVec z ·) w (n + 1)`. -/
theorem iteratedDeriv_cfOneDivPair_tcfNumVec_succ {n : ℕ} (z w : Fin (n + 1) → 𝕜)
    (m : ℕ) (ζ : 𝕜) :
    iteratedDeriv m (fun x ↦ (cfOneDivPair (tcfNumVec z x) w (n + 1)).1) ζ =
        (if m = 0 then 1 else 0) ∧
      iteratedDeriv m (fun x ↦ (cfOneDivPair (tcfNumVec z x) w (n + 1)).2) ζ = 0 := by
  have h1 : (fun x ↦ (cfOneDivPair (tcfNumVec z x) w (n + 1)).1) = fun _ ↦ 1 := by
    funext x; rw [cfOneDivPair_succ]
  have h2 : (fun x ↦ (cfOneDivPair (tcfNumVec z x) w (n + 1)).2) = fun _ ↦ 0 := by
    funext x; rw [cfOneDivPair_succ]
  rw [h1, h2, iteratedDeriv_const, iteratedDeriv_fun_const_zero]
  exact ⟨rfl, rfl⟩

/-- Out-of-bounds higher-derivative initialization of `cfOneDivPair (tcfNumVec z ·) w k` for
`n < k`. -/
theorem iteratedDeriv_cfOneDivPair_tcfNumVec_of_gt {n : ℕ} (z w : Fin (n + 1) → 𝕜)
    {k : ℕ} (hk : n < k) (m : ℕ) (ζ : 𝕜) :
    iteratedDeriv m (fun x ↦ (cfOneDivPair (tcfNumVec z x) w k).1) ζ =
        (if m = 0 then 1 else 0) ∧
      iteratedDeriv m (fun x ↦ (cfOneDivPair (tcfNumVec z x) w k).2) ζ = 0 := by
  have h1 : (fun x ↦ (cfOneDivPair (tcfNumVec z x) w k).1) = fun _ ↦ 1 := by
    funext x; rw [cfOneDivPair_of_gt (tcfNumVec z x) w hk]
  have h2 : (fun x ↦ (cfOneDivPair (tcfNumVec z x) w k).2) = fun _ ↦ 0 := by
    funext x; rw [cfOneDivPair_of_gt (tcfNumVec z x) w hk]
  rw [h1, h2, iteratedDeriv_const, iteratedDeriv_fun_const_zero]
  exact ⟨rfl, rfl⟩

/-- Backward higher-derivative recurrence for `cfOneDivPair (tcfNumVec z ·) w k` on
`1 ≤ k ≤ n`. -/
theorem iteratedDeriv_cfOneDivPair_tcfNumVec_of_one_le {n : ℕ} (z w : Fin (n + 1) → 𝕜)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) (m : ℕ) (ζ : 𝕜) :
    iteratedDeriv m (fun x ↦ (cfOneDivPair (tcfNumVec z x) w k).1) ζ =
        w ⟨k, Nat.lt_succ_of_le hkn⟩ *
            iteratedDeriv m (fun x ↦ (cfOneDivPair (tcfNumVec z x) w (k + 1)).1) ζ +
          iteratedDeriv m (fun x ↦ (cfOneDivPair (tcfNumVec z x) w (k + 1)).2) ζ ∧
      iteratedDeriv m (fun x ↦ (cfOneDivPair (tcfNumVec z x) w k).2) ζ =
        (ζ - z ⟨k - 1, by omega⟩) *
            iteratedDeriv m (fun x ↦ (cfOneDivPair (tcfNumVec z x) w (k + 1)).1) ζ +
          if m = 0 then 0
          else (m : 𝕜) *
            iteratedDeriv (m - 1) (fun x ↦ (cfOneDivPair (tcfNumVec z x) w (k + 1)).1) ζ := by
  obtain ⟨hp_smooth, hq_smooth⟩ := contDiffAt_cfOneDivPair_tcfNumVec z w (k + 1) ζ ⊤
  have h1 : (fun x ↦ (cfOneDivPair (tcfNumVec z x) w k).1) =
      fun x ↦ w ⟨k, Nat.lt_succ_of_le hkn⟩ * (cfOneDivPair (tcfNumVec z x) w (k + 1)).1 +
        (cfOneDivPair (tcfNumVec z x) w (k + 1)).2 := by
    funext x; rw [cfOneDivPair_of_one_le (tcfNumVec z x) w hk1 hkn]
  have h2 : (fun x ↦ (cfOneDivPair (tcfNumVec z x) w k).2) =
      fun x ↦ (x - z ⟨k - 1, by omega⟩) * (cfOneDivPair (tcfNumVec z x) w (k + 1)).1 := by
    funext x
    rw [cfOneDivPair_of_one_le (tcfNumVec z x) w hk1 hkn, tcfNumVec_of_pos z x hk1 hkn]
  constructor
  · rw [h1, iteratedDeriv_fun_add (contDiffAt_const.mul (hp_smooth.of_le le_top))
      (hq_smooth.of_le le_top), iteratedDeriv_const_mul_field]
  · rw [h2]
    exact iteratedDeriv_linear_mul (z ⟨k - 1, by omega⟩) ζ hp_smooth m

/-- Final-step higher-derivative identity for `cfOneDivPair (tcfNumVec z ·) w 0`. -/
theorem iteratedDeriv_cfOneDivPair_tcfNumVec_zero {n : ℕ} (z w : Fin (n + 1) → 𝕜)
    (m : ℕ) (ζ : 𝕜) :
    iteratedDeriv m (fun x ↦ (cfOneDivPair (tcfNumVec z x) w 0).1) ζ =
        w 0 * iteratedDeriv m (fun x ↦ (cfOneDivPair (tcfNumVec z x) w 1).1) ζ +
          iteratedDeriv m (fun x ↦ (cfOneDivPair (tcfNumVec z x) w 1).2) ζ ∧
      iteratedDeriv m (fun x ↦ (cfOneDivPair (tcfNumVec z x) w 0).2) ζ =
        iteratedDeriv m (fun x ↦ (cfOneDivPair (tcfNumVec z x) w 1).1) ζ := by
  obtain ⟨hp_smooth, hq_smooth⟩ := contDiffAt_cfOneDivPair_tcfNumVec z w 1 ζ ⊤
  have h1 : (fun x ↦ (cfOneDivPair (tcfNumVec z x) w 0).1) =
      fun x ↦ w 0 * (cfOneDivPair (tcfNumVec z x) w 1).1 +
        (cfOneDivPair (tcfNumVec z x) w 1).2 := by
    funext x; rw [cfOneDivPair_zero]
  have h2 : (fun x ↦ (cfOneDivPair (tcfNumVec z x) w 0).2) =
      fun x ↦ (cfOneDivPair (tcfNumVec z x) w 1).1 := by
    funext x; rw [cfOneDivPair_zero]
  constructor
  · rw [h1, iteratedDeriv_fun_add (contDiffAt_const.mul (hp_smooth.of_le le_top))
      (hq_smooth.of_le le_top), iteratedDeriv_const_mul_field]
  · rw [h2]

/-- Leibniz quotient recurrence for `fun x ↦ cfOneDivEval (tcfNumVec z x) w` whenever
`(cfOneDivPair (tcfNumVec z ζ) w 0).2 ≠ 0`. -/
theorem iteratedDeriv_cfOneDivEval_tcfNumVec {n : ℕ} (z w : Fin (n + 1) → 𝕜) (m : ℕ)
    {ζ : 𝕜} (hq0 : (cfOneDivPair (tcfNumVec z ζ) w 0).2 ≠ 0) :
    iteratedDeriv m (fun x ↦ cfOneDivEval (tcfNumVec z x) w) ζ =
      (iteratedDeriv m (fun x ↦ (cfOneDivPair (tcfNumVec z x) w 0).1) ζ -
        ∑ j ∈ Finset.Icc 1 m,
          (m.choose j : 𝕜) *
            iteratedDeriv (m - j) (fun x ↦ cfOneDivEval (tcfNumVec z x) w) ζ *
            iteratedDeriv j (fun x ↦ (cfOneDivPair (tcfNumVec z x) w 0).2) ζ) /
        (cfOneDivPair (tcfNumVec z ζ) w 0).2 := by
  obtain ⟨hp_smooth, hq_smooth⟩ := contDiffAt_cfOneDivPair_tcfNumVec z w 0 ζ m
  have heq : (fun x ↦ cfOneDivEval (tcfNumVec z x) w) =
      fun x ↦ (cfOneDivPair (tcfNumVec z x) w 0).1 / (cfOneDivPair (tcfNumVec z x) w 0).2 := by
    funext x; exact cfOneDivEval_def (tcfNumVec z x) w
  simpa only [← heq] using iteratedDeriv_div_eq hp_smooth hq_smooth hq0

/-- Local equality of all higher derivatives of `tcfEval z w` and
`fun x ↦ cfOneDivEval (tcfNumVec z x) w` at `ζ` when all TCF tail denominators `1 ≤ j ≤ n` at `ζ`
are nonzero. -/
theorem iteratedDeriv_tcfEval_eq_cfOneDivEval {n : ℕ} (z w : Fin (n + 1) → 𝕜) (m : ℕ) {ζ : 𝕜}
    (hden : ∀ j : ℕ, 1 ≤ j → j ≤ n → tcfTailEval z w ζ j ≠ 0) :
    iteratedDeriv m (tcfEval z w) ζ =
      iteratedDeriv m (fun x ↦ cfOneDivEval (tcfNumVec z x) w) ζ :=
  (tcfEval_eventuallyEq_cfOneDivEval_tcfNumVec z w hden).iteratedDeriv_eq m

/-- Leibniz quotient recurrence for `iteratedDeriv m (tcfEval z w) ζ` whenever all TCF tail
denominators `1 ≤ j ≤ n` at `ζ` are nonzero. -/
theorem iteratedDeriv_tcfEval {n : ℕ} (z w : Fin (n + 1) → 𝕜) (m : ℕ) {ζ : 𝕜}
    (hden : ∀ j : ℕ, 1 ≤ j → j ≤ n → tcfTailEval z w ζ j ≠ 0) :
    iteratedDeriv m (tcfEval z w) ζ =
      (iteratedDeriv m (fun x ↦ (cfOneDivPair (tcfNumVec z x) w 0).1) ζ -
        ∑ j ∈ Finset.Icc 1 m,
          (m.choose j : 𝕜) * iteratedDeriv (m - j) (tcfEval z w) ζ *
            iteratedDeriv j (fun x ↦ (cfOneDivPair (tcfNumVec z x) w 0).2) ζ) /
        (cfOneDivPair (tcfNumVec z ζ) w 0).2 := by
  have hq0 : (cfOneDivPair (tcfNumVec z ζ) w 0).2 ≠ 0 :=
    cfOneDivPair_tcfNumVec_zero_snd_ne_zero z w hden
  rw [iteratedDeriv_tcfEval_eq_cfOneDivEval z w m hden,
    iteratedDeriv_cfOneDivEval_tcfNumVec z w m hq0]
  congr 2
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [iteratedDeriv_tcfEval_eq_cfOneDivEval z w (m - j) hden]

/-- Exact equivalence between the forward-mode pair `Papers.arxiv_2601_10667.tcfAlgPair` and
the `m`-th iterated derivatives of `cfOneDivPair (tcfNumVec z ·) w k` for all `k`, `m`, and `ζ`. -/
theorem tcfAlgPair_eq_iteratedDeriv {n : ℕ} (z w : Fin (n + 1) → 𝕜) (ζ : 𝕜) (k m : ℕ) :
    tcfAlgPair z w ζ k m =
      (iteratedDeriv m (fun x ↦ (cfOneDivPair (tcfNumVec z x) w k).1) ζ,
        iteratedDeriv m (fun x ↦ (cfOneDivPair (tcfNumVec z x) w k).2) ζ) := by
  rcases Nat.lt_or_ge n k with hgt | hle
  · obtain ⟨h1, h2⟩ := iteratedDeriv_cfOneDivPair_tcfNumVec_of_gt z w hgt m ζ
    rw [tcfAlgPair_of_gt z w ζ hgt m, h1, h2]
  · suffices ∀ d : ℕ, ∀ k m : ℕ, k + d = n + 1 →
        tcfAlgPair z w ζ k m =
          (iteratedDeriv m (fun x ↦ (cfOneDivPair (tcfNumVec z x) w k).1) ζ,
            iteratedDeriv m (fun x ↦ (cfOneDivPair (tcfNumVec z x) w k).2) ζ) from
      this (n + 1 - k) k m (by omega)
    intro d
    induction d with
    | zero =>
      intro k m hk
      have hk_eq : k = n + 1 := by omega
      subst hk_eq
      obtain ⟨h1, h2⟩ := iteratedDeriv_cfOneDivPair_tcfNumVec_succ z w m ζ
      rw [tcfAlgPair_succ, h1, h2]
    | succ d ih =>
      intro k m hk
      by_cases hk0 : k = 0
      · subst hk0
        have ih1 := ih 1 m (by omega)
        obtain ⟨h1, h2⟩ := iteratedDeriv_cfOneDivPair_tcfNumVec_zero z w m ζ
        rw [tcfAlgPair_zero, ih1, h1, h2]
      · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
        have hkn : k ≤ n := by omega
        have ih_m := ih (k + 1) m (by omega)
        have ih_pm := ih (k + 1) (m - 1) (by omega)
        obtain ⟨h1, h2⟩ := iteratedDeriv_cfOneDivPair_tcfNumVec_of_one_le z w hk1 hkn m ζ
        rw [tcfAlgPair_of_one_le z w ζ hk1 hkn m, ih_m, ih_pm, h1, h2]

/-- Exact equivalence between `Papers.arxiv_2601_10667.tcfDerivAlg` and the `m`-th iterated
derivative of `fun x ↦ cfOneDivEval (tcfNumVec z x) w` whenever
`(cfOneDivPair (tcfNumVec z ζ) w 0).2 ≠ 0`. -/
theorem tcfDerivAlg_eq_iteratedDeriv_cfOneDivEval {n : ℕ} (z w : Fin (n + 1) → 𝕜) (m : ℕ)
    {ζ : 𝕜} (hq0 : (cfOneDivPair (tcfNumVec z ζ) w 0).2 ≠ 0) :
    tcfDerivAlg z w ζ m = iteratedDeriv m (fun x ↦ cfOneDivEval (tcfNumVec z x) w) ζ := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    rw [tcfDerivAlg_eq, iteratedDeriv_cfOneDivEval_tcfNumVec z w m hq0]
    have hp0_m : (tcfAlgPair z w ζ 0 m).1 =
        iteratedDeriv m (fun x ↦ (cfOneDivPair (tcfNumVec z x) w 0).1) ζ :=
      congrArg Prod.fst (tcfAlgPair_eq_iteratedDeriv z w ζ 0 m)
    have hq0_0 : (tcfAlgPair z w ζ 0 0).2 = (cfOneDivPair (tcfNumVec z ζ) w 0).2 := by
      rw [tcfAlgPair_zero_order]
    rw [hp0_m, hq0_0]
    congr 2
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj
    have hj_lt : m - j < m := by omega
    have hq0_j : (tcfAlgPair z w ζ 0 j).2 =
        iteratedDeriv j (fun x ↦ (cfOneDivPair (tcfNumVec z x) w 0).2) ζ :=
      congrArg Prod.snd (tcfAlgPair_eq_iteratedDeriv z w ζ 0 j)
    rw [ih (m - j) hj_lt, hq0_j]

/-- Exact correctness of `Papers.arxiv_2601_10667.tcfDerivAlg` against
`iteratedDeriv m (tcfEval z w) ζ`: whenever all TCF tail denominators `1 ≤ j ≤ n` at `ζ` are
nonzero, `tcfDerivAlg z w ζ m` equals `iteratedDeriv m (tcfEval z w) ζ` for all `m : ℕ` (covering
`n = 0`, general `n ≥ 1`, off-node points, and non-degenerate on-node points). -/
theorem tcfDerivAlg_eq_iteratedDeriv {n : ℕ} (z w : Fin (n + 1) → 𝕜) (m : ℕ) {ζ : 𝕜}
    (hden : ∀ j : ℕ, 1 ≤ j → j ≤ n → tcfTailEval z w ζ j ≠ 0) :
    tcfDerivAlg z w ζ m = iteratedDeriv m (tcfEval z w) ζ := by
  have hq0 : (cfOneDivPair (tcfNumVec z ζ) w 0).2 ≠ 0 :=
    cfOneDivPair_tcfNumVec_zero_snd_ne_zero z w hden
  rw [tcfDerivAlg_eq_iteratedDeriv_cfOneDivEval z w m hq0,
    iteratedDeriv_tcfEval_eq_cfOneDivEval z w m hden]

/-- Vector correctness of `Papers.arxiv_2601_10667.tcfDerivAlgVec`: `tcfDerivAlgVec z w ζ μ`
returns `(r^{(0)}(ζ), ..., r^{(μ)}(ζ))` whenever all TCF tail denominators `1 ≤ j ≤ n` at `ζ`
are nonzero. -/
theorem tcfDerivAlgVec_eq_iteratedDeriv {n : ℕ} (z w : Fin (n + 1) → 𝕜) (μ : ℕ) {ζ : 𝕜}
    (hden : ∀ j : ℕ, 1 ≤ j → j ≤ n → tcfTailEval z w ζ j ≠ 0) :
    tcfDerivAlgVec z w ζ μ = fun m ↦ iteratedDeriv m.1 (tcfEval z w) ζ := by
  funext m
  exact tcfDerivAlg_eq_iteratedDeriv z w m.1 hden

end HigherDerivatives

section RescalingInvariance

/-- Cumulative tail product `∏_{j=k}^{n+1} c j` of rescaling factors applied from step `n + 1`
down to step `k`. Equals `1` for `k > n + 1`. -/
def tcfScaleProd {𝕜 : Type*} [Mul 𝕜] [One 𝕜] (c : ℕ → 𝕜) (n k : ℕ) : 𝕜 :=
  if k ≤ n + 1 then c k * tcfScaleProd c n (k + 1) else 1
termination_by n + 2 - k

/-- Definitional unfolding of `Papers.arxiv_2601_10667.tcfScaleProd`. -/
theorem tcfScaleProd_def {𝕜 : Type*} [Mul 𝕜] [One 𝕜] (c : ℕ → 𝕜) (n k : ℕ) :
    tcfScaleProd c n k = if k ≤ n + 1 then c k * tcfScaleProd c n (k + 1) else 1 := by
  rw [tcfScaleProd]

/-- Recursive step of `Papers.arxiv_2601_10667.tcfScaleProd` for `k ≤ n + 1`. -/
theorem tcfScaleProd_of_le {𝕜 : Type*} [Mul 𝕜] [One 𝕜] (c : ℕ → 𝕜) (n : ℕ) {k : ℕ}
    (hk : k ≤ n + 1) :
    tcfScaleProd c n k = c k * tcfScaleProd c n (k + 1) := by
  rw [tcfScaleProd_def]
  simp only [hk, ↓reduceIte]

/-- Out-of-bounds value `1` of `Papers.arxiv_2601_10667.tcfScaleProd` for `n + 1 < k`. -/
theorem tcfScaleProd_of_gt {𝕜 : Type*} [Mul 𝕜] [One 𝕜] (c : ℕ → 𝕜) (n : ℕ) {k : ℕ}
    (hk : n + 1 < k) :
    tcfScaleProd c n k = 1 := by
  rw [tcfScaleProd_def]
  split_ifs <;> first | rfl | omega

/-- Terminal value `tcfScaleProd c n (n + 1) = c (n + 1)`. -/
@[simp, grind =] theorem tcfScaleProd_succ {𝕜 : Type*} [MulOneClass 𝕜] (c : ℕ → 𝕜) (n : ℕ) :
    tcfScaleProd c n (n + 1) = c (n + 1) := by
  rw [tcfScaleProd_of_le c n le_rfl, tcfScaleProd_of_gt c n (by omega), mul_one]

/-- Nonvanishing of `Papers.arxiv_2601_10667.tcfScaleProd` whenever `c j ≠ 0` for all
`j ≤ n + 1`. -/
theorem tcfScaleProd_ne_zero {𝕜 : Type*} [MulZeroOneClass 𝕜] [NoZeroDivisors 𝕜] [Nontrivial 𝕜]
    (c : ℕ → 𝕜) (n : ℕ) (hc : ∀ j ≤ n + 1, c j ≠ 0) (k : ℕ) :
    tcfScaleProd c n k ≠ 0 := by
  rcases Nat.lt_or_ge (n + 1) k with hgt | hle
  · rw [tcfScaleProd_of_gt c n hgt]
    exact one_ne_zero
  · suffices ∀ d : ℕ, ∀ k : ℕ, k + d = n + 2 → tcfScaleProd c n k ≠ 0 from
      this (n + 2 - k) k (by omega)
    intro d
    induction d with
    | zero =>
      intro k hk
      rw [tcfScaleProd_of_gt c n (by omega)]
      exact one_ne_zero
    | succ d ih =>
      intro k hk
      have hkn : k ≤ n + 1 := by omega
      rw [tcfScaleProd_of_le c n hkn]
      exact mul_ne_zero (hc k hkn) (ih (k + 1) (by omega))

/-- Rescaled forward-mode automatic differentiation pair `(p_k^{(m)}, q_k^{(m)})` for a Thiele
continued fraction, multiplying both components at each step `k` (`0 ≤ k ≤ n + 1`) by a common
scale factor `c k` to guard against numerical underflow while preserving quotient ratios. -/
def tcfAlgPairScaled {𝕜 : Type*} [Ring 𝕜] {n : ℕ} (z w : Fin (n + 1) → 𝕜) (ζ : 𝕜)
    (c : ℕ → 𝕜) (k m : ℕ) : 𝕜 × 𝕜 :=
  if 1 ≤ k then
    if hkn : k ≤ n then
      (c k * (w ⟨k, Nat.lt_succ_of_le hkn⟩ * (tcfAlgPairScaled z w ζ c (k + 1) m).1 +
          (tcfAlgPairScaled z w ζ c (k + 1) m).2),
        c k * ((ζ - z ⟨k - 1, by omega⟩) * (tcfAlgPairScaled z w ζ c (k + 1) m).1 +
          if m = 0 then 0 else (m : 𝕜) * (tcfAlgPairScaled z w ζ c (k + 1) (m - 1)).1))
    else (c (n + 1) * (if m = 0 then 1 else 0), 0)
  else
    (c 0 * (w 0 * (tcfAlgPairScaled z w ζ c 1 m).1 + (tcfAlgPairScaled z w ζ c 1 m).2),
      c 0 * (tcfAlgPairScaled z w ζ c 1 m).1)
termination_by n + 1 - k

/-- Definitional unfolding of `Papers.arxiv_2601_10667.tcfAlgPairScaled`. -/
theorem tcfAlgPairScaled_def {𝕜 : Type*} [Ring 𝕜] {n : ℕ} (z w : Fin (n + 1) → 𝕜) (ζ : 𝕜)
    (c : ℕ → 𝕜) (k m : ℕ) :
    tcfAlgPairScaled z w ζ c k m =
      if 1 ≤ k then
        if hkn : k ≤ n then
          (c k * (w ⟨k, Nat.lt_succ_of_le hkn⟩ * (tcfAlgPairScaled z w ζ c (k + 1) m).1 +
              (tcfAlgPairScaled z w ζ c (k + 1) m).2),
            c k * ((ζ - z ⟨k - 1, by omega⟩) * (tcfAlgPairScaled z w ζ c (k + 1) m).1 +
              if m = 0 then 0 else (m : 𝕜) * (tcfAlgPairScaled z w ζ c (k + 1) (m - 1)).1))
        else (c (n + 1) * (if m = 0 then 1 else 0), 0)
      else
        (c 0 * (w 0 * (tcfAlgPairScaled z w ζ c 1 m).1 + (tcfAlgPairScaled z w ζ c 1 m).2),
          c 0 * (tcfAlgPairScaled z w ζ c 1 m).1) := by
  rw [tcfAlgPairScaled]

/-- Terminal initialization of `Papers.arxiv_2601_10667.tcfAlgPairScaled` at `k = n + 1`. -/
theorem tcfAlgPairScaled_succ {𝕜 : Type*} [Ring 𝕜] {n : ℕ} (z w : Fin (n + 1) → 𝕜) (ζ : 𝕜)
    (c : ℕ → 𝕜) (m : ℕ) :
    tcfAlgPairScaled z w ζ c (n + 1) m = (c (n + 1) * (if m = 0 then 1 else 0), 0) := by
  rw [tcfAlgPairScaled_def]; split_ifs <;> first | rfl | omega

/-- Zero-order terminal initialization `(c (n + 1), 0)` of
`Papers.arxiv_2601_10667.tcfAlgPairScaled`. -/
@[simp, grind =] theorem tcfAlgPairScaled_succ_zero {𝕜 : Type*} [Ring 𝕜] {n : ℕ}
    (z w : Fin (n + 1) → 𝕜) (ζ : 𝕜) (c : ℕ → 𝕜) :
    tcfAlgPairScaled z w ζ c (n + 1) 0 = (c (n + 1), 0) := by
  rw [tcfAlgPairScaled_succ]; simp

/-- Positive-order terminal initialization `(0, 0)` of
`Papers.arxiv_2601_10667.tcfAlgPairScaled`. -/
@[simp, grind =] theorem tcfAlgPairScaled_succ_succ {𝕜 : Type*} [Ring 𝕜] {n : ℕ}
    (z w : Fin (n + 1) → 𝕜) (ζ : 𝕜) (c : ℕ → 𝕜) (m : ℕ) :
    tcfAlgPairScaled z w ζ c (n + 1) (m + 1) = (0, 0) := by
  rw [tcfAlgPairScaled_succ]; simp

/-- Out-of-bounds value of `Papers.arxiv_2601_10667.tcfAlgPairScaled` for `n < k`. -/
theorem tcfAlgPairScaled_of_gt {𝕜 : Type*} [Ring 𝕜] {n : ℕ} (z w : Fin (n + 1) → 𝕜) (ζ : 𝕜)
    (c : ℕ → 𝕜) {k : ℕ} (hk : n < k) (m : ℕ) :
    tcfAlgPairScaled z w ζ c k m = (c (n + 1) * (if m = 0 then 1 else 0), 0) := by
  rw [tcfAlgPairScaled_def]; split_ifs <;> first | rfl | omega

/-- Rescaled backward recurrence step of `Papers.arxiv_2601_10667.tcfAlgPairScaled` for
`1 ≤ k ≤ n`. -/
theorem tcfAlgPairScaled_of_one_le {𝕜 : Type*} [Ring 𝕜] {n : ℕ} (z w : Fin (n + 1) → 𝕜)
    (ζ : 𝕜) (c : ℕ → 𝕜) {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) (m : ℕ) :
    tcfAlgPairScaled z w ζ c k m =
      (c k * (w ⟨k, Nat.lt_succ_of_le hkn⟩ * (tcfAlgPairScaled z w ζ c (k + 1) m).1 +
          (tcfAlgPairScaled z w ζ c (k + 1) m).2),
        c k * ((ζ - z ⟨k - 1, by omega⟩) * (tcfAlgPairScaled z w ζ c (k + 1) m).1 +
          if m = 0 then 0 else (m : 𝕜) * (tcfAlgPairScaled z w ζ c (k + 1) (m - 1)).1)) := by
  rw [tcfAlgPairScaled_def]
  simp only [hk1, hkn, ↓reduceIte, ↓reduceDIte]

/-- Zero-order rescaled backward recurrence step of `Papers.arxiv_2601_10667.tcfAlgPairScaled`
for `1 ≤ k ≤ n`. -/
theorem tcfAlgPairScaled_of_one_le_zero {𝕜 : Type*} [Ring 𝕜] {n : ℕ} (z w : Fin (n + 1) → 𝕜)
    (ζ : 𝕜) (c : ℕ → 𝕜) {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    tcfAlgPairScaled z w ζ c k 0 =
      (c k * (w ⟨k, Nat.lt_succ_of_le hkn⟩ * (tcfAlgPairScaled z w ζ c (k + 1) 0).1 +
          (tcfAlgPairScaled z w ζ c (k + 1) 0).2),
        c k * ((ζ - z ⟨k - 1, by omega⟩) * (tcfAlgPairScaled z w ζ c (k + 1) 0).1)) := by
  rw [tcfAlgPairScaled_of_one_le z w ζ c hk1 hkn 0]; simp

/-- Positive-order rescaled backward recurrence step of
`Papers.arxiv_2601_10667.tcfAlgPairScaled` for `1 ≤ k ≤ n`. -/
theorem tcfAlgPairScaled_of_one_le_succ {𝕜 : Type*} [Ring 𝕜] {n : ℕ} (z w : Fin (n + 1) → 𝕜)
    (ζ : 𝕜) (c : ℕ → 𝕜) {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) (m : ℕ) :
    tcfAlgPairScaled z w ζ c k (m + 1) =
      (c k * (w ⟨k, Nat.lt_succ_of_le hkn⟩ * (tcfAlgPairScaled z w ζ c (k + 1) (m + 1)).1 +
          (tcfAlgPairScaled z w ζ c (k + 1) (m + 1)).2),
        c k * ((ζ - z ⟨k - 1, by omega⟩) * (tcfAlgPairScaled z w ζ c (k + 1) (m + 1)).1 +
          ((m + 1 : ℕ) : 𝕜) * (tcfAlgPairScaled z w ζ c (k + 1) m).1)) := by
  rw [tcfAlgPairScaled_of_one_le z w ζ c hk1 hkn (m + 1)]; simp

/-- Final closure step of `Papers.arxiv_2601_10667.tcfAlgPairScaled` at `k = 0`. -/
@[simp, grind =] theorem tcfAlgPairScaled_zero {𝕜 : Type*} [Ring 𝕜] {n : ℕ}
    (z w : Fin (n + 1) → 𝕜) (ζ : 𝕜) (c : ℕ → 𝕜) (m : ℕ) :
    tcfAlgPairScaled z w ζ c 0 m =
      (c 0 * (w 0 * (tcfAlgPairScaled z w ζ c 1 m).1 + (tcfAlgPairScaled z w ζ c 1 m).2),
        c 0 * (tcfAlgPairScaled z w ζ c 1 m).1) := by
  rw [tcfAlgPairScaled_def]; simp

/-- Exact proportionality of the rescaled forward-mode pair
`Papers.arxiv_2601_10667.tcfAlgPairScaled` to `Papers.arxiv_2601_10667.tcfAlgPair`: for all
`k ≤ n + 1` and `m : ℕ`, both components are scaled by the cumulative tail product
`tcfScaleProd c n k`. -/
theorem tcfAlgPairScaled_eq_mul {𝕜 : Type*} [CommRing 𝕜] {n : ℕ} (z w : Fin (n + 1) → 𝕜)
    (ζ : 𝕜) (c : ℕ → 𝕜) {k : ℕ} (hk : k ≤ n + 1) (m : ℕ) :
    tcfAlgPairScaled z w ζ c k m =
      (tcfScaleProd c n k * (tcfAlgPair z w ζ k m).1,
        tcfScaleProd c n k * (tcfAlgPair z w ζ k m).2) := by
  suffices ∀ d : ℕ, ∀ k m : ℕ, k + d = n + 1 →
      tcfAlgPairScaled z w ζ c k m =
        (tcfScaleProd c n k * (tcfAlgPair z w ζ k m).1,
          tcfScaleProd c n k * (tcfAlgPair z w ζ k m).2) from
    this (n + 1 - k) k m (by omega)
  intro d
  induction d with
  | zero =>
    intro k m hkd
    have hk_eq : k = n + 1 := by omega
    subst hk_eq
    rw [tcfAlgPairScaled_succ, tcfScaleProd_succ, tcfAlgPair_succ]
    simp
  | succ d ih =>
    intro k m hkd
    by_cases hk0 : k = 0
    · subst hk0
      have ih1 := ih 1 m (by omega)
      have hS0 : tcfScaleProd c n 0 = c 0 * tcfScaleProd c n 1 :=
        tcfScaleProd_of_le c n (by omega)
      rw [tcfAlgPairScaled_zero, tcfAlgPair_zero, ih1, hS0]
      ext <;> dsimp <;> ring
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
      have hkn : k ≤ n := by omega
      have ih_m := ih (k + 1) m (by omega)
      have ih_pm := ih (k + 1) (m - 1) (by omega)
      have hSk : tcfScaleProd c n k = c k * tcfScaleProd c n (k + 1) :=
        tcfScaleProd_of_le c n (by omega)
      rw [tcfAlgPairScaled_of_one_le z w ζ c hk1 hkn m,
        tcfAlgPair_of_one_le z w ζ hk1 hkn m, ih_m, ih_pm, hSk]
      by_cases hm : m = 0
      · subst hm
        ext <;> dsimp <;> ring
      · simp only [hm, ↓reduceIte]
        ext <;> dsimp <;> ring

/-- Scalar evaluator for the `m`-th derivative `r^{(m)}(ζ)` of a Thiele continued fraction,
computed via Leibniz's rule from the rescaled pairs
`Papers.arxiv_2601_10667.tcfAlgPairScaled`. -/
def tcfDerivAlgScaled {𝕜 : Type*} [Field 𝕜] {n : ℕ} (z w : Fin (n + 1) → 𝕜) (ζ : 𝕜)
    (c : ℕ → 𝕜) (m : ℕ) : 𝕜 :=
  if m = 0 then
    (tcfAlgPairScaled z w ζ c 0 0).1 / (tcfAlgPairScaled z w ζ c 0 0).2
  else
    ((tcfAlgPairScaled z w ζ c 0 m).1 -
      ∑ j ∈ (Finset.Icc 1 m).attach,
        (m.choose j.1 : 𝕜) * tcfDerivAlgScaled z w ζ c (m - j.1) *
          (tcfAlgPairScaled z w ζ c 0 j.1).2) /
      (tcfAlgPairScaled z w ζ c 0 0).2
termination_by m
decreasing_by
  have hj := j.2
  rw [Finset.mem_Icc] at hj
  omega

/-- Definitional unfolding of `Papers.arxiv_2601_10667.tcfDerivAlgScaled`. -/
theorem tcfDerivAlgScaled_def {𝕜 : Type*} [Field 𝕜] {n : ℕ} (z w : Fin (n + 1) → 𝕜) (ζ : 𝕜)
    (c : ℕ → 𝕜) (m : ℕ) :
    tcfDerivAlgScaled z w ζ c m =
      if m = 0 then
        (tcfAlgPairScaled z w ζ c 0 0).1 / (tcfAlgPairScaled z w ζ c 0 0).2
      else
        ((tcfAlgPairScaled z w ζ c 0 m).1 -
          ∑ j ∈ Finset.Icc 1 m,
            (m.choose j : 𝕜) * tcfDerivAlgScaled z w ζ c (m - j) *
              (tcfAlgPairScaled z w ζ c 0 j).2) /
          (tcfAlgPairScaled z w ζ c 0 0).2 := by
  by_cases hm : m = 0
  · subst hm
    rw [tcfDerivAlgScaled]
    simp
  · rw [tcfDerivAlgScaled]
    simp only [hm, ↓reduceIte]
    congr 2
    exact Finset.sum_attach (Finset.Icc 1 m) fun j ↦
      (m.choose j : 𝕜) * tcfDerivAlgScaled z w ζ c (m - j) *
        (tcfAlgPairScaled z w ζ c 0 j).2

/-- Base step `r^{(0)} = p_0^{(0)} / q_0^{(0)}` of
`Papers.arxiv_2601_10667.tcfDerivAlgScaled`. -/
@[simp, grind =] theorem tcfDerivAlgScaled_zero {𝕜 : Type*} [Field 𝕜] {n : ℕ}
    (z w : Fin (n + 1) → 𝕜) (ζ : 𝕜) (c : ℕ → 𝕜) :
    tcfDerivAlgScaled z w ζ c 0 =
      (tcfAlgPairScaled z w ζ c 0 0).1 / (tcfAlgPairScaled z w ζ c 0 0).2 := by
  rw [tcfDerivAlgScaled_def]; simp

/-- Recursive Leibniz step of `Papers.arxiv_2601_10667.tcfDerivAlgScaled` for positive
derivative order `m + 1`. -/
theorem tcfDerivAlgScaled_succ {𝕜 : Type*} [Field 𝕜] {n : ℕ} (z w : Fin (n + 1) → 𝕜) (ζ : 𝕜)
    (c : ℕ → 𝕜) (m : ℕ) :
    tcfDerivAlgScaled z w ζ c (m + 1) =
      ((tcfAlgPairScaled z w ζ c 0 (m + 1)).1 -
        ∑ j ∈ Finset.Icc 1 (m + 1),
          ((m + 1).choose j : 𝕜) * tcfDerivAlgScaled z w ζ c (m + 1 - j) *
            (tcfAlgPairScaled z w ζ c 0 j).2) /
        (tcfAlgPairScaled z w ζ c 0 0).2 := by
  rw [tcfDerivAlgScaled_def]; simp

/-- Unified formula for `Papers.arxiv_2601_10667.tcfDerivAlgScaled` valid for all `m : ℕ`. -/
theorem tcfDerivAlgScaled_eq {𝕜 : Type*} [Field 𝕜] {n : ℕ} (z w : Fin (n + 1) → 𝕜) (ζ : 𝕜)
    (c : ℕ → 𝕜) (m : ℕ) :
    tcfDerivAlgScaled z w ζ c m =
      ((tcfAlgPairScaled z w ζ c 0 m).1 -
        ∑ j ∈ Finset.Icc 1 m,
          (m.choose j : 𝕜) * tcfDerivAlgScaled z w ζ c (m - j) *
            (tcfAlgPairScaled z w ζ c 0 j).2) /
        (tcfAlgPairScaled z w ζ c 0 0).2 := by
  cases m with
  | zero => simp [tcfDerivAlgScaled_zero]
  | succ m => exact tcfDerivAlgScaled_succ z w ζ c m

/-- Exact rescaling invariance of Algorithm 2: for any nonzero scaling factors `c k ≠ 0`
(`0 ≤ k ≤ n + 1`), `Papers.arxiv_2601_10667.tcfDerivAlgScaled` produces the exact same
`m`-th derivative value as `Papers.arxiv_2601_10667.tcfDerivAlg` for every `m : ℕ`. -/
theorem tcfDerivAlgScaled_eq_tcfDerivAlg {𝕜 : Type*} [Field 𝕜] {n : ℕ}
    (z w : Fin (n + 1) → 𝕜) (ζ : 𝕜) (c : ℕ → 𝕜) (hc : ∀ k ≤ n + 1, c k ≠ 0) (m : ℕ) :
    tcfDerivAlgScaled z w ζ c m = tcfDerivAlg z w ζ m := by
  have hS : tcfScaleProd c n 0 ≠ 0 := tcfScaleProd_ne_zero c n hc 0
  induction m using Nat.strongRecOn with
  | ind m ih =>
    rw [tcfDerivAlgScaled_eq, tcfDerivAlg_eq]
    have hp_m : (tcfAlgPairScaled z w ζ c 0 m).1 =
        tcfScaleProd c n 0 * (tcfAlgPair z w ζ 0 m).1 :=
      congrArg Prod.fst (tcfAlgPairScaled_eq_mul z w ζ c (Nat.zero_le _) m)
    have hq_0 : (tcfAlgPairScaled z w ζ c 0 0).2 =
        tcfScaleProd c n 0 * (tcfAlgPair z w ζ 0 0).2 :=
      congrArg Prod.snd (tcfAlgPairScaled_eq_mul z w ζ c (Nat.zero_le _) 0)
    have hsum : ∑ j ∈ Finset.Icc 1 m,
          (m.choose j : 𝕜) * tcfDerivAlgScaled z w ζ c (m - j) *
            (tcfAlgPairScaled z w ζ c 0 j).2 =
        tcfScaleProd c n 0 * ∑ j ∈ Finset.Icc 1 m,
          (m.choose j : 𝕜) * tcfDerivAlg z w ζ (m - j) * (tcfAlgPair z w ζ 0 j).2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_Icc] at hj
      have hj_lt : m - j < m := by omega
      have hq_j : (tcfAlgPairScaled z w ζ c 0 j).2 =
          tcfScaleProd c n 0 * (tcfAlgPair z w ζ 0 j).2 :=
        congrArg Prod.snd (tcfAlgPairScaled_eq_mul z w ζ c (Nat.zero_le _) j)
      rw [ih (m - j) hj_lt, hq_j]
      ring
    rw [hp_m, hq_0, hsum, ← mul_sub]
    exact mul_div_mul_left _ _ hS

/-- Exact correctness of the rescaled Algorithm 2 evaluator
`Papers.arxiv_2601_10667.tcfDerivAlgScaled` against `iteratedDeriv m (tcfEval z w) ζ`: whenever
all scaling factors `c k` (`0 ≤ k ≤ n + 1`) and all TCF tail denominators `1 ≤ j ≤ n` at `ζ` are
nonzero, `tcfDerivAlgScaled z w ζ c m` equals `iteratedDeriv m (tcfEval z w) ζ`. -/
theorem tcfDerivAlgScaled_eq_iteratedDeriv {𝕜 : Type*} [NontriviallyNormedField 𝕜] {n : ℕ}
    (z w : Fin (n + 1) → 𝕜) (c : ℕ → 𝕜) (m : ℕ) {ζ : 𝕜}
    (hc : ∀ k ≤ n + 1, c k ≠ 0)
    (hden : ∀ j : ℕ, 1 ≤ j → j ≤ n → tcfTailEval z w ζ j ≠ 0) :
    tcfDerivAlgScaled z w ζ c m = iteratedDeriv m (tcfEval z w) ζ := by
  rw [tcfDerivAlgScaled_eq_tcfDerivAlg z w ζ c hc m, tcfDerivAlg_eq_iteratedDeriv z w m hden]

end RescalingInvariance

section Witness

private lemma three_node_real_weights :
    tcfCoeffsFromValues (![0, 1, 2] : Fin 3 → ℝ) ![1, 3, 2] = ![1, 1 / 2, 2 / 3] := by
  let z : Fin 3 → ℝ := ![0, 1, 2]
  let f : Fin 3 → ℝ := ![1, 3, 2]
  have hw0 : tcfCoeffsFromValues z f 0 = 1 := by
    rw [tcfCoeffsFromValues_zero]; norm_num [f]
  have ht1_0 : tcfInnerSeq z f 1 0 = 3 := by
    rw [tcfInnerSeq_zero]; norm_num [f]
  have hw1 : tcfCoeffsFromValues z f 1 = 1 / 2 := by
    rw [tcfCoeffsFromValues_def]
    change tcfInnerSeq z f 1 (0 + 1) = 1 / 2
    rw [tcfInnerSeq_succ_of_lt z f 1 (by decide)]
    change (z 1 - z 0) / (-tcfCoeffsFromValues z f 0 + tcfInnerSeq z f 1 0) = 1 / 2
    rw [hw0, ht1_0]
    norm_num [z]
  have ht2_0 : tcfInnerSeq z f 2 0 = 2 := by
    rw [tcfInnerSeq_zero]; norm_num [f]
  have ht2_1 : tcfInnerSeq z f 2 1 = 2 := by
    rw [tcfInnerSeq_succ_of_lt z f 2 (by decide)]
    change (z 2 - z 0) / (-tcfCoeffsFromValues z f 0 + tcfInnerSeq z f 2 0) = 2
    rw [hw0, ht2_0]
    norm_num [z]
  have hw2 : tcfCoeffsFromValues z f 2 = 2 / 3 := by
    rw [tcfCoeffsFromValues_def]
    change tcfInnerSeq z f 2 (1 + 1) = 2 / 3
    rw [tcfInnerSeq_succ_of_lt z f 2 (by decide)]
    change (z 2 - z 1) / (-tcfCoeffsFromValues z f 1 + tcfInnerSeq z f 2 1) = 2 / 3
    rw [hw1, ht2_1]
    norm_num [z]
  ext k
  fin_cases k
  · simp
  · simpa [z, f] using hw1
  · simpa [z, f] using hw2

private lemma three_node_real_injective :
    Function.Injective (![0, 1, 2] : Fin 3 → ℝ) := fun a b hab ↦ by
  fin_cases a <;> fin_cases b <;> first | rfl | norm_num at hab

private lemma three_node_real_interp :
    let z : Fin 3 → ℝ := ![0, 1, 2]
    let f : Fin 3 → ℝ := ![1, 3, 2]
    let w := tcfCoeffsFromValues z f
    ∀ k : Fin 3, tcfEval z w (z k) = f k := by
  intro z f w k
  have hw : w = ![1, 1 / 2, 2 / 3] := three_node_real_weights
  rw [hw]
  fin_cases k <;> rw [tcfEval_fin_three] <;> norm_num [z, f]

private lemma three_node_real_algPair_three :
    let z : Fin 3 → ℝ := ![0, 1, 2]
    let w : Fin 3 → ℝ := ![1, 1 / 2, 2 / 3]
    tcfAlgPair z w 3 0 0 = (13 / 3, 7 / 3) ∧
      tcfAlgPair z w 3 0 1 = (5 / 3, 1) ∧
      tcfAlgPair z w 3 0 2 = (0, 0) := by
  intro z w
  have hp2_0 : tcfAlgPair z w 3 2 0 = (2 / 3, 2) := by
    rw [tcfAlgPair_of_one_le_zero z w 3 (by omega) (by omega), tcfAlgPair_succ_zero]
    norm_num [z, w]
  have hp2_1 : tcfAlgPair z w 3 2 1 = (0, 1) := by
    rw [tcfAlgPair_of_one_le_succ z w 3 (by omega) (by omega) 0,
      tcfAlgPair_succ_succ, tcfAlgPair_succ_zero]
    norm_num [z, w]
  have hp2_2 : tcfAlgPair z w 3 2 2 = (0, 0) := by
    rw [tcfAlgPair_of_one_le_succ z w 3 (by omega) (by omega) 1,
      tcfAlgPair_succ_succ, tcfAlgPair_succ_succ]
    norm_num [z, w]
  have hp1_0 : tcfAlgPair z w 3 1 0 = (7 / 3, 2) := by
    rw [tcfAlgPair_of_one_le_zero z w 3 (by omega) (by omega), hp2_0]
    norm_num [z, w]
  have hp1_1 : tcfAlgPair z w 3 1 1 = (1, 2 / 3) := by
    rw [tcfAlgPair_of_one_le_succ z w 3 (by omega) (by omega) 0, hp2_1, hp2_0]
    norm_num [z, w]
  have hp1_2 : tcfAlgPair z w 3 1 2 = (0, 0) := by
    rw [tcfAlgPair_of_one_le_succ z w 3 (by omega) (by omega) 1, hp2_2, hp2_1]
    norm_num [z, w]
  refine ⟨?_, ?_, ?_⟩
  · rw [tcfAlgPair_zero, hp1_0]; norm_num [w]
  · rw [tcfAlgPair_zero, hp1_1]; norm_num [w]
  · rw [tcfAlgPair_zero, hp1_2]; norm_num [w]

private lemma three_node_real_algPair_one :
    let z : Fin 3 → ℝ := ![0, 1, 2]
    let w : Fin 3 → ℝ := ![1, 1 / 2, 2 / 3]
    tcfAlgPair z w 1 0 0 = (1, 1 / 3) ∧
      tcfAlgPair z w 1 0 1 = (5 / 3, 1) ∧
      tcfAlgPair z w 1 0 2 = (0, 0) := by
  intro z w
  have hp2_0 : tcfAlgPair z w 1 2 0 = (2 / 3, 0) := by
    rw [tcfAlgPair_of_one_le_zero z w 1 (by omega) (by omega), tcfAlgPair_succ_zero]
    norm_num [z, w]
  have hp2_1 : tcfAlgPair z w 1 2 1 = (0, 1) := by
    rw [tcfAlgPair_of_one_le_succ z w 1 (by omega) (by omega) 0,
      tcfAlgPair_succ_succ, tcfAlgPair_succ_zero]
    norm_num [z, w]
  have hp2_2 : tcfAlgPair z w 1 2 2 = (0, 0) := by
    rw [tcfAlgPair_of_one_le_succ z w 1 (by omega) (by omega) 1,
      tcfAlgPair_succ_succ, tcfAlgPair_succ_succ]
    norm_num [z, w]
  have hp1_0 : tcfAlgPair z w 1 1 0 = (1 / 3, 2 / 3) := by
    rw [tcfAlgPair_of_one_le_zero z w 1 (by omega) (by omega), hp2_0]
    norm_num [z, w]
  have hp1_1 : tcfAlgPair z w 1 1 1 = (1, 2 / 3) := by
    rw [tcfAlgPair_of_one_le_succ z w 1 (by omega) (by omega) 0, hp2_1, hp2_0]
    norm_num [z, w]
  have hp1_2 : tcfAlgPair z w 1 1 2 = (0, 0) := by
    rw [tcfAlgPair_of_one_le_succ z w 1 (by omega) (by omega) 1, hp2_2, hp2_1]
    norm_num [z, w]
  refine ⟨?_, ?_, ?_⟩
  · rw [tcfAlgPair_zero, hp1_0]; norm_num [w]
  · rw [tcfAlgPair_zero, hp1_1]; norm_num [w]
  · rw [tcfAlgPair_zero, hp1_2]; norm_num [w]

/-- Non-degenerate 3-node intended-domain witness over `ℝ` (`z = ![0, 1, 2]`, `f = ![1, 3, 2]`,
`w = tcfCoeffsFromValues z f = ![1, 1/2, 2/3]`, `ζ = 3`), verifying node injectivity, exact
interpolation at all 3 nodes, nonvanishing tail denominators at `ζ = 3`, and exact agreement of
`tcfDerivAlg z w 3 m` and `tcfDerivAlgVec z w 3 2` with `iteratedDeriv m (tcfEval z w) 3`, with
explicit values `13 / 7` (`m = 0`), `-4 / 49` (`m = 1`), and `24 / 343` (`m = 2`). -/
theorem tcf_higher_deriv_three_node_witness :
    let z : Fin 3 → ℝ := ![0, 1, 2]
    let f : Fin 3 → ℝ := ![1, 3, 2]
    let w := tcfCoeffsFromValues z f
    Function.Injective z ∧
      (∀ k : Fin 3, tcfEval z w (z k) = f k) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ 2 → tcfTailEval z w 3 j ≠ 0) ∧
      (∀ m : ℕ, tcfDerivAlg z w 3 m = iteratedDeriv m (tcfEval z w) 3) ∧
      tcfDerivAlgVec z w 3 2 = (fun m ↦ iteratedDeriv m.1 (tcfEval z w) 3) ∧
      tcfDerivAlgVec z w 3 2 = ![13 / 7, -4 / 49, 24 / 343] ∧
      tcfDerivAlg z w 3 0 = 13 / 7 ∧
      tcfDerivAlg z w 3 1 = -4 / 49 ∧
      tcfDerivAlg z w 3 2 = 24 / 343 ∧
      iteratedDeriv 0 (tcfEval z w) 3 = 13 / 7 ∧
      iteratedDeriv 1 (tcfEval z w) 3 = -4 / 49 ∧
      iteratedDeriv 2 (tcfEval z w) 3 = 24 / 343 := by
  intro z f w
  have hw : w = ![1, 1 / 2, 2 / 3] := three_node_real_weights
  have htail : ∀ j : ℕ, 1 ≤ j → j ≤ 2 → tcfTailEval z w 3 j ≠ 0 := by
    intro j hj1 hj2
    rw [hw]
    interval_cases j
    · rw [tcfTailEval_of_lt z _ 3 (by omega), tcfTailEval_last]; norm_num [z]
    · rw [tcfTailEval_last]; norm_num
  have halg_eq : ∀ m : ℕ, tcfDerivAlg z w 3 m = iteratedDeriv m (tcfEval z w) 3 :=
    fun m ↦ tcfDerivAlg_eq_iteratedDeriv z w m htail
  have hvec_eq : tcfDerivAlgVec z w 3 2 = fun m ↦ iteratedDeriv m.1 (tcfEval z w) 3 :=
    tcfDerivAlgVec_eq_iteratedDeriv z w 2 htail
  obtain ⟨hp0_0, hp0_1, hp0_2⟩ := three_node_real_algPair_three
  have hd0 : tcfDerivAlg z w 3 0 = 13 / 7 := by
    rw [hw, tcfDerivAlg_zero, hp0_0]; norm_num
  have hd1 : tcfDerivAlg z w 3 1 = -4 / 49 := by
    rw [hw, tcfDerivAlg_succ]
    have hIcc1 : Finset.Icc 1 1 = {1} := by decide
    rw [hIcc1, Finset.sum_singleton]
    have h0' : tcfDerivAlg z ![1, 1 / 2, 2 / 3] 3 0 = 13 / 7 := by
      rw [← hw]; exact hd0
    rw [hp0_1, hp0_0, h0']
    norm_num
  have hd2 : tcfDerivAlg z w 3 2 = 24 / 343 := by
    rw [hw, tcfDerivAlg_succ]
    have hIcc2 : Finset.Icc 1 2 = {1, 2} := by decide
    rw [hIcc2, Finset.sum_pair (by decide)]
    have h0' : tcfDerivAlg z ![1, 1 / 2, 2 / 3] 3 0 = 13 / 7 := by
      rw [← hw]; exact hd0
    have h1' : tcfDerivAlg z ![1, 1 / 2, 2 / 3] 3 1 = -4 / 49 := by
      rw [← hw]; exact hd1
    rw [hp0_2, hp0_1, hp0_0, h0', h1']
    norm_num
  have hvec_val : tcfDerivAlgVec z w 3 2 = ![13 / 7, -4 / 49, 24 / 343] := by
    ext m
    rw [tcfDerivAlgVec_apply]
    fin_cases m
    · simpa using hd0
    · simpa using hd1
    · simpa using hd2
  refine ⟨three_node_real_injective, three_node_real_interp, htail, halg_eq, hvec_eq,
    hvec_val, hd0, hd1, hd2, ?_, ?_, ?_⟩
  · rw [← halg_eq 0, hd0]
  · rw [← halg_eq 1, hd1]
  · rw [← halg_eq 2, hd2]

/-- Non-degenerate 3-node on-node witness over `ℝ`, verifying that `tcfDerivAlg` and
`iteratedDeriv` agree even at the interior interpolation node `z 1 = 1`, yielding
`r(1) = 3`, `r'(1) = -4`, and `r''(1) = 24`. -/
theorem tcf_higher_deriv_nodal_witness :
    let z : Fin 3 → ℝ := ![0, 1, 2]
    let f : Fin 3 → ℝ := ![1, 3, 2]
    let w := tcfCoeffsFromValues z f
    (∀ j : ℕ, 1 ≤ j → j ≤ 2 → tcfTailEval z w (z 1) j ≠ 0) ∧
      (∀ m : ℕ, tcfDerivAlg z w (z 1) m = iteratedDeriv m (tcfEval z w) (z 1)) ∧
      tcfDerivAlg z w (z 1) 0 = 3 ∧
      tcfDerivAlg z w (z 1) 1 = -4 ∧
      tcfDerivAlg z w (z 1) 2 = 24 := by
  intro z f w
  have hw : w = ![1, 1 / 2, 2 / 3] := three_node_real_weights
  have htail : ∀ j : ℕ, 1 ≤ j → j ≤ 2 → tcfTailEval z w (z 1) j ≠ 0 := by
    intro j hj1 hj2
    rw [hw]
    interval_cases j
    · rw [tcfTailEval_of_lt z _ (z 1) (by omega), tcfTailEval_last]; norm_num [z]
    · rw [tcfTailEval_last]; norm_num
  have halg_eq : ∀ m : ℕ, tcfDerivAlg z w (z 1) m = iteratedDeriv m (tcfEval z w) (z 1) :=
    fun m ↦ tcfDerivAlg_eq_iteratedDeriv z w m htail
  obtain ⟨hp0_0, hp0_1, hp0_2⟩ := three_node_real_algPair_one
  have hz1 : z 1 = 1 := by norm_num [z]
  have hd0 : tcfDerivAlg z w (z 1) 0 = 3 := by
    rw [hz1, hw, tcfDerivAlg_zero, hp0_0]; norm_num
  have hd1 : tcfDerivAlg z w (z 1) 1 = -4 := by
    rw [hz1, hw, tcfDerivAlg_succ]
    have hIcc1 : Finset.Icc 1 1 = {1} := by decide
    rw [hIcc1, Finset.sum_singleton]
    have h0' : tcfDerivAlg z ![1, 1 / 2, 2 / 3] 1 0 = 3 := by
      rw [← hw, ← hz1]; exact hd0
    rw [hp0_1, hp0_0, h0']
    norm_num
  have hd2 : tcfDerivAlg z w (z 1) 2 = 24 := by
    rw [hz1, hw, tcfDerivAlg_succ]
    have hIcc2 : Finset.Icc 1 2 = {1, 2} := by decide
    rw [hIcc2, Finset.sum_pair (by decide)]
    have h0' : tcfDerivAlg z ![1, 1 / 2, 2 / 3] 1 0 = 3 := by
      rw [← hw, ← hz1]; exact hd0
    have h1' : tcfDerivAlg z ![1, 1 / 2, 2 / 3] 1 1 = -4 := by
      rw [← hw, ← hz1]; exact hd1
    rw [hp0_2, hp0_1, hp0_0, h0', h1']
    norm_num
  exact ⟨htail, halg_eq, hd0, hd1, hd2⟩

/-- Non-degenerate 3-node rescaling witness over `ℝ` (`z = ![0, 1, 2]`, `w = ![1, 1/2, 2/3]`,
`ζ = 3`, and step scaling factors `![1/4, 2, 1/8, 4]`), verifying that the cumulative scaling
product is nontrivial (`tcfScaleProd c 2 0 = 1 / 4 ≠ 1`) and shifts the forward-mode pair
`tcfAlgPairScaled z w 3 c 0 0 ≠ tcfAlgPair z w 3 0 0`, while `tcfDerivAlgScaled z w 3 c m.1`
still equals `iteratedDeriv m.1 (tcfEval z w) 3` for every `m : Fin 3`. -/
theorem tcf_rescaled_three_node_witness :
    let z : Fin 3 → ℝ := ![0, 1, 2]
    let w : Fin 3 → ℝ := ![1, 1 / 2, 2 / 3]
    let cVec : Fin 4 → ℝ := ![1 / 4, 2, 1 / 8, 4]
    let c : ℕ → ℝ := fun k ↦ if hk : k < 4 then cVec ⟨k, hk⟩ else 1
    tcfScaleProd c 2 0 ≠ 1 ∧
      tcfAlgPairScaled z w 3 c 0 0 ≠ tcfAlgPair z w 3 0 0 ∧
      ∀ m : Fin 3, tcfDerivAlgScaled z w 3 c m.1 = iteratedDeriv m.1 (tcfEval z w) 3 := by
  intro z w cVec c
  have hc0 : c 0 = 1 / 4 := by simp [c, cVec]
  have hc1 : c 1 = 2 := by simp [c, cVec]
  have hc2 : c 2 = 1 / 8 := by simp [c, cVec]
  have hc3 : c 3 = 4 := by simp [c, cVec]
  have hprod : tcfScaleProd c 2 0 = 1 / 4 := by
    rw [tcfScaleProd_of_le c 2 (by omega), tcfScaleProd_of_le c 2 (by omega),
      tcfScaleProd_of_le c 2 (by omega), tcfScaleProd_succ, hc0, hc1, hc2, hc3]
    norm_num
  have hprod_ne : tcfScaleProd c 2 0 ≠ 1 := by
    rw [hprod]; norm_num
  have hpair_unscaled : tcfAlgPair z w 3 0 0 = (13 / 3, 7 / 3) :=
    three_node_real_algPair_three.1
  have hpair_scaled : tcfAlgPairScaled z w 3 c 0 0 = (13 / 12, 7 / 12) := by
    rw [tcfAlgPairScaled_eq_mul z w 3 c (Nat.zero_le _) 0, hprod, hpair_unscaled]
    norm_num
  have hpair_ne : tcfAlgPairScaled z w 3 c 0 0 ≠ tcfAlgPair z w 3 0 0 := by
    rw [hpair_scaled, hpair_unscaled]
    intro h
    have h1 : (13 / 12 : ℝ) = 13 / 3 := congrArg Prod.fst h
    norm_num at h1
  have hc_ne : ∀ k ≤ 3, c k ≠ 0 := by
    intro k hk
    interval_cases k
    · rw [hc0]; norm_num
    · rw [hc1]; norm_num
    · rw [hc2]; norm_num
    · rw [hc3]; norm_num
  have htail : ∀ j : ℕ, 1 ≤ j → j ≤ 2 → tcfTailEval z w 3 j ≠ 0 := by
    intro j hj1 hj2
    interval_cases j
    · rw [tcfTailEval_of_lt z w 3 (by omega), tcfTailEval_last]; norm_num [z, w]
    · rw [tcfTailEval_last]; norm_num [w]
  refine ⟨hprod_ne, hpair_ne, fun m ↦ ?_⟩
  exact tcfDerivAlgScaled_eq_iteratedDeriv z w c m.1 hc_ne htail

end Witness

end Papers.arxiv_2601_10667
