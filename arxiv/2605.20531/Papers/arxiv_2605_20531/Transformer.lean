module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Slim Barkallah, Luke Bailey, Kaiyue Wen,
   Mohammed Abouzaid, Tengyu Ma, "Pseudo-Formalization for Automatic Proof Verification",
   arXiv:2605.20531, https://arxiv.org/abs/2605.20531. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Matrix.Mul

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Decoder-Only Projected Pre-Norm Transformers with Strict Causal Saturated Attention

This module defines fixed-size decoder-only projected pre-norm Transformers with strict causal
saturated (averaging hard) attention over exact real arithmetic, following the architecture cited
in Appendix A (`main.tex:981-991`, Merrill & Sabharwal 2023) of `arXiv:2605.20531`.

## Main definitions

- `layerNorm`: exact mean-centered variance layer normalization on `Fin m → ℝ`.
- `phiVec`: the spherical integer embedding `x ↦ (x, 1) / √(x² + 1)` on `S¹`.
- `AttentionHead`: a single projected pre-norm strict causal saturated attention head.
- `FeedForwardBlock`: a two-layer ReLU feed-forward block with projected pre-norm.
- `TransformerLayer`: one pre-norm multi-head attention sublayer followed by a pre-norm MLP
  sublayer, each with residual connections.
- `ProjectedPreNormTransformer`: a fixed-size decoder-only Transformer with token embeddings,
  a finite stack of `TransformerLayer`s, and a linear unembedding head, together with
  autoregressive generation (`PredictsNext`, `Generates`).

## Main results

- `layerNorm_balanced_inl`: exact scale-cancelling behavior of `layerNorm` on any balanced
  `(u, -u)` projection indexed by `ι ⊕ ι ≃ Fin m`.
- `layerNorm_sign_pos`, `layerNorm_sign_neg`, `layerNorm_phi_scaled`: exact sign and spherical
  embedding extraction via `layerNorm`.
- `phiVec_dot_lt_one_of_ne`: strict Cauchy-Schwarz separation of distinct integer coordinates.
- `AttentionHead.apply_uniform` and `AttentionHead.apply_of_maxScore`: exact characterizations of
  strict causal saturated attention for uniform averaging and unique-maximum-score subsets.
-/

public section

namespace Papers.arxiv_2605_20531

open scoped BigOperators

/-- Scalar rectified linear unit `ReLU(x) = max 0 x`. -/
def relu (x : ℝ) : ℝ := max 0 x

/-- Coordinatewise ReLU activation on `Fin m → ℝ`. -/
def reluVec {m : ℕ} (v : Fin m → ℝ) : Fin m → ℝ := fun i ↦ relu (v i)

lemma reluVec_apply {m : ℕ} (v : Fin m → ℝ) (i : Fin m) : reluVec v i = relu (v i) := by rfl

lemma reluVec_zero {m : ℕ} : reluVec (0 : Fin m → ℝ) = 0 := by
  ext i
  simp [reluVec, relu]

lemma relu_nonneg (x : ℝ) : 0 ≤ relu x := le_max_left 0 x

lemma relu_of_nonneg {x : ℝ} (hx : 0 ≤ x) : relu x = x := max_eq_right hx

lemma relu_of_nonpos {x : ℝ} (hx : x ≤ 0) : relu x = 0 := max_eq_left hx

lemma relu_sub_relu_neg (x : ℝ) : relu x - relu (-x) = x := by
  rcases le_total 0 x with hx | hx
  · rw [relu_of_nonneg hx, relu_of_nonpos (neg_nonpos.mpr hx), sub_zero]
  · rw [relu_of_nonpos hx, relu_of_nonneg (neg_nonneg.mpr hx), zero_sub, neg_neg]

lemma relu_add_relu_neg (x : ℝ) : relu x + relu (-x) = |x| := by
  rcases le_total 0 x with hx | hx
  · rw [relu_of_nonneg hx, relu_of_nonpos (neg_nonpos.mpr hx), add_zero, abs_of_nonneg hx]
  · rw [relu_of_nonpos hx, relu_of_nonneg (neg_nonneg.mpr hx), zero_add, abs_of_nonpos hx]

lemma relu_mul_nonneg {c : ℝ} (hc : 0 ≤ c) (x : ℝ) : relu (c * x) = c * relu x := by
  simp only [relu]
  rcases le_total 0 x with hx | hx
  · rw [max_eq_right hx, max_eq_right (mul_nonneg hc hx)]
  · rw [max_eq_left hx, max_eq_left (mul_nonpos_of_nonneg_of_nonpos hc hx), mul_zero]

lemma relu_gate_unit {b y : ℝ} (hb : b = 0 ∨ b = 1) (hy : |y| ≤ 1) :
    relu (y + 2 * b - 2) - relu (-y + 2 * b - 2) = b * y := by
  have h1 : -1 ≤ y := (abs_le.mp hy).1
  have h2 : y ≤ 1 := (abs_le.mp hy).2
  rcases hb with rfl | rfl
  · rw [relu_of_nonpos (by linarith), relu_of_nonpos (by linarith)]
    ring
  · have heq1 : y + 2 * 1 - 2 = y := by ring
    have heq2 : -y + 2 * 1 - 2 = -y := by ring
    rw [heq1, heq2, relu_sub_relu_neg, one_mul]

/-- Exact mean of a vector `v : Fin m → ℝ`. -/
noncomputable def vecMean {m : ℕ} (v : Fin m → ℝ) : ℝ :=
  if m = 0 then 0 else (∑ i : Fin m, v i) / (m : ℝ)

/-- Exact variance of a vector `v : Fin m → ℝ`. -/
noncomputable def vecVar {m : ℕ} (v : Fin m → ℝ) : ℝ :=
  if m = 0 then 0 else (∑ i : Fin m, (v i - vecMean v) ^ 2) / (m : ℝ)

/-- Exact mean-centered variance layer normalization on `Fin m → ℝ` (returning `0` when the
variance vanishes). -/
noncomputable def layerNorm {m : ℕ} (v : Fin m → ℝ) : Fin m → ℝ :=
  if vecVar v = 0 then 0 else fun i ↦ (v i - vecMean v) / Real.sqrt (vecVar v)

lemma vecMean_eq_zero_of_sum_eq_zero {m : ℕ} {v : Fin m → ℝ} (h : ∑ i : Fin m, v i = 0) :
    vecMean v = 0 := by
  unfold vecMean
  split_ifs <;> simp [h]

lemma vecVar_nonneg {m : ℕ} (v : Fin m → ℝ) : 0 ≤ vecVar v := by
  unfold vecVar
  split_ifs with hm
  · exact le_rfl
  · exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg m)

lemma vecVar_eq_div_of_mean_zero {m : ℕ} (hm : m ≠ 0) {v : Fin m → ℝ}
    (hmean : vecMean v = 0) :
    vecVar v = (∑ i : Fin m, (v i) ^ 2) / (m : ℝ) := by
  simp only [vecVar, hm, ↓reduceIte, hmean, sub_zero]

lemma layerNorm_eq_zero_of_var_eq_zero {m : ℕ} {v : Fin m → ℝ} (hv : vecVar v = 0) :
    layerNorm v = 0 := by
  simp only [layerNorm, hv, ↓reduceIte]

lemma layerNorm_apply_of_var_ne_zero {m : ℕ} {v : Fin m → ℝ} (hv : vecVar v ≠ 0) (i : Fin m) :
    layerNorm v i = (v i - vecMean v) / Real.sqrt (vecVar v) := by
  simp only [layerNorm, hv, ↓reduceIte]

lemma layerNorm_apply_of_mean_zero_of_sq_pos {m : ℕ} (hm : 0 < m) {v : Fin m → ℝ}
    (hmean : ∑ i : Fin m, v i = 0) (hsq : 0 < ∑ i : Fin m, (v i) ^ 2) (i : Fin m) :
    layerNorm v i = v i / Real.sqrt ((∑ j : Fin m, (v j) ^ 2) / (m : ℝ)) := by
  have hm0 : m ≠ 0 := Nat.ne_of_gt hm
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hμ : vecMean v = 0 := vecMean_eq_zero_of_sum_eq_zero hmean
  have hvar : vecVar v = (∑ j : Fin m, (v j) ^ 2) / (m : ℝ) :=
    vecVar_eq_div_of_mean_zero hm0 hμ
  have hvar_pos : 0 < vecVar v := hvar ▸ div_pos hsq hmR
  rw [layerNorm_apply_of_var_ne_zero (ne_of_gt hvar_pos), hμ, sub_zero, hvar]

lemma layerNorm_zero {m : ℕ} : layerNorm (0 : Fin m → ℝ) = 0 := by
  apply layerNorm_eq_zero_of_var_eq_zero
  unfold vecVar vecMean
  split_ifs <;> simp

lemma layerNorm_sq_sum_eq {m : ℕ} (hm : m ≠ 0) {v : Fin m → ℝ} (hv : vecVar v ≠ 0) :
    ∑ i : Fin m, (layerNorm v i) ^ 2 = (m : ℝ) := by
  have hvar_pos : 0 < vecVar v := lt_of_le_of_ne (vecVar_nonneg v) (Ne.symm hv)
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  have hsum_sq : ∑ i : Fin m, (v i - vecMean v) ^ 2 = vecVar v * (m : ℝ) := by
    simp only [vecVar, hm, ↓reduceIte]
    exact (div_mul_cancel₀ _ hmR).symm
  calc
    ∑ i : Fin m, (layerNorm v i) ^ 2
        = ∑ i : Fin m, ((v i - vecMean v) / Real.sqrt (vecVar v)) ^ 2 := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [layerNorm_apply_of_var_ne_zero hv]
    _ = (∑ i : Fin m, (v i - vecMean v) ^ 2) / (Real.sqrt (vecVar v)) ^ 2 := by
            simp only [div_pow, ← Finset.sum_div]
    _ = (vecVar v * (m : ℝ)) / vecVar v := by
            rw [hsum_sq, Real.sq_sqrt (le_of_lt hvar_pos)]
    _ = (m : ℝ) := mul_div_cancel_left₀ (m : ℝ) hv

lemma layerNorm_sq_sum_le {m : ℕ} (v : Fin m → ℝ) :
    ∑ i : Fin m, (layerNorm v i) ^ 2 ≤ (m : ℝ) := by
  by_cases hm : m = 0
  · subst hm; simp
  · by_cases hv : vecVar v = 0
    · rw [layerNorm_eq_zero_of_var_eq_zero hv]
      simp
    · exact le_of_eq (layerNorm_sq_sum_eq hm hv)

lemma layerNorm_abs_le_sqrt {m : ℕ} (v : Fin m → ℝ) (i : Fin m) :
    |layerNorm v i| ≤ Real.sqrt (m : ℝ) := by
  have h1 : (layerNorm v i) ^ 2 ≤ ∑ j : Fin m, (layerNorm v j) ^ 2 :=
    Finset.single_le_sum (fun j _ ↦ sq_nonneg (layerNorm v j)) (Finset.mem_univ i)
  have h2 : (layerNorm v i) ^ 2 ≤ (m : ℝ) := h1.trans (layerNorm_sq_sum_le v)
  have h3 : Real.sqrt ((layerNorm v i) ^ 2) ≤ Real.sqrt (m : ℝ) := Real.sqrt_le_sqrt h2
  rwa [Real.sqrt_sq_eq_abs] at h3

lemma layerNorm_l1_norm_ge {m : ℕ} (hm : m ≠ 0) {v : Fin m → ℝ} (hv : vecVar v ≠ 0) :
    Real.sqrt (m : ℝ) ≤ ∑ i : Fin m, |layerNorm v i| := by
  have hnonneg : 0 ≤ ∑ i : Fin m, |layerNorm v i| :=
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hsq : (m : ℝ) ≤ (∑ i : Fin m, |layerNorm v i|) ^ 2 := by
    rw [← layerNorm_sq_sum_eq hm hv]
    calc
      ∑ i : Fin m, (layerNorm v i) ^ 2
          = ∑ i : Fin m, |layerNorm v i| ^ 2 := by
              refine Finset.sum_congr rfl fun i _ ↦ (sq_abs _).symm
      _ ≤ (∑ i : Fin m, |layerNorm v i|) ^ 2 := by
              rw [sq]
              calc
                ∑ i : Fin m, |layerNorm v i| ^ 2
                    = ∑ i : Fin m, |layerNorm v i| * |layerNorm v i| := by
                        refine Finset.sum_congr rfl fun i _ ↦ sq _
                _ ≤ ∑ i : Fin m, |layerNorm v i| * ∑ j : Fin m, |layerNorm v j| := by
                        refine Finset.sum_le_sum fun i _ ↦ ?_
                        have hle : |layerNorm v i| ≤ ∑ j : Fin m, |layerNorm v j| :=
                          Finset.single_le_sum (f := fun j ↦ |layerNorm v j|)
                            (fun j _ ↦ abs_nonneg _) (Finset.mem_univ i)
                        exact mul_le_mul_of_nonneg_left hle (abs_nonneg _)
                _ = (∑ i : Fin m, |layerNorm v i|) * (∑ j : Fin m, |layerNorm v j|) := by
                        rw [← Finset.sum_mul]
  calc
    Real.sqrt (m : ℝ) ≤ Real.sqrt ((∑ i : Fin m, |layerNorm v i|) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = ∑ i : Fin m, |layerNorm v i| := Real.sqrt_sq hnonneg

/-- Build a zero-mean balanced vector `(u, -u)` indexed by `Fin m` from an equivalence
`e : ι ⊕ ι ≃ Fin m`. -/
def balancedOfEquiv {ι : Type*} {m : ℕ} (e : ι ⊕ ι ≃ Fin m) (u : ι → ℝ) : Fin m → ℝ :=
  fun i ↦ match e.symm i with
    | .inl x => u x
    | .inr x => -u x

lemma balancedOfEquiv_inl {ι : Type*} {m : ℕ} (e : ι ⊕ ι ≃ Fin m) (u : ι → ℝ) (x : ι) :
    balancedOfEquiv e u (e (.inl x)) = u x := by
  simp [balancedOfEquiv]

lemma balancedOfEquiv_inr {ι : Type*} {m : ℕ} (e : ι ⊕ ι ≃ Fin m) (u : ι → ℝ) (x : ι) :
    balancedOfEquiv e u (e (.inr x)) = -u x := by
  simp [balancedOfEquiv]

lemma sum_balancedOfEquiv {ι : Type*} {m : ℕ} (e : ι ⊕ ι ≃ Fin m) (u : ι → ℝ) :
    ∑ i : Fin m, balancedOfEquiv e u i = 0 := by
  classical
  have : Fintype ι := Fintype.ofInjective (e ∘ Sum.inl) (e.injective.comp Sum.inl_injective)
  rw [← Equiv.sum_comp e]
  simp [balancedOfEquiv, Fintype.sum_sum_type]

lemma sum_sq_balancedOfEquiv {ι : Type*} [Fintype ι] {m : ℕ} (e : ι ⊕ ι ≃ Fin m) (u : ι → ℝ) :
    ∑ i : Fin m, (balancedOfEquiv e u i) ^ 2 = 2 * ∑ x : ι, (u x) ^ 2 := by
  rw [← Equiv.sum_comp e]
  simp only [balancedOfEquiv, Equiv.symm_apply_apply, Fintype.sum_sum_type, neg_sq]
  ring

lemma layerNorm_balancedOfEquiv_inl {ι : Type*} [Fintype ι] [Nonempty ι] {m : ℕ}
    (e : ι ⊕ ι ≃ Fin m) {u : ι → ℝ} (hsq : 0 < ∑ x : ι, (u x) ^ 2) (x : ι) :
    layerNorm (balancedOfEquiv e u) (e (.inl x)) =
      u x / Real.sqrt ((∑ y : ι, (u y) ^ 2) / (Fintype.card ι : ℝ)) := by
  have hm_eq : m = 2 * Fintype.card ι := by
    have hc := Fintype.card_congr e
    simp only [Fintype.card_sum, Fintype.card_fin] at hc
    omega
  have hm_pos : 0 < m := by
    have hι : 0 < Fintype.card ι := Fintype.card_pos
    omega
  have hsq' : 0 < ∑ i : Fin m, (balancedOfEquiv e u i) ^ 2 := by
    rw [sum_sq_balancedOfEquiv]
    linarith
  rw [layerNorm_apply_of_mean_zero_of_sq_pos hm_pos (sum_balancedOfEquiv e u) hsq',
    sum_sq_balancedOfEquiv]
  simp only [balancedOfEquiv, Equiv.symm_apply_apply, hm_eq]
  have hdiv :
      (2 * ∑ y : ι, (u y) ^ 2) / ((2 * Fintype.card ι : ℕ) : ℝ) =
        (∑ y : ι, (u y) ^ 2) / (Fintype.card ι : ℝ) := by
    push_cast
    ring
  rw [hdiv]

lemma layerNorm_balancedOfEquiv_inr {ι : Type*} [Fintype ι] [Nonempty ι] {m : ℕ}
    (e : ι ⊕ ι ≃ Fin m) {u : ι → ℝ} (hsq : 0 < ∑ x : ι, (u x) ^ 2) (x : ι) :
    layerNorm (balancedOfEquiv e u) (e (.inr x)) =
      -(u x / Real.sqrt ((∑ y : ι, (u y) ^ 2) / (Fintype.card ι : ℝ))) := by
  have hm_eq : m = 2 * Fintype.card ι := by
    have hc := Fintype.card_congr e
    simp only [Fintype.card_sum, Fintype.card_fin] at hc
    omega
  have hm_pos : 0 < m := by
    have hι : 0 < Fintype.card ι := Fintype.card_pos
    omega
  have hsq' : 0 < ∑ i : Fin m, (balancedOfEquiv e u i) ^ 2 := by
    rw [sum_sq_balancedOfEquiv]
    linarith
  rw [layerNorm_apply_of_mean_zero_of_sq_pos hm_pos (sum_balancedOfEquiv e u) hsq',
    sum_sq_balancedOfEquiv]
  simp only [balancedOfEquiv, Equiv.symm_apply_apply, hm_eq]
  have hdiv :
      (2 * ∑ y : ι, (u y) ^ 2) / ((2 * Fintype.card ι : ℕ) : ℝ) =
        (∑ y : ι, (u y) ^ 2) / (Fintype.card ι : ℝ) := by
    push_cast
    ring
  rw [hdiv, neg_div]

lemma layerNorm_sign_pos {a : ℝ} (ha : 0 < a) :
    layerNorm ![a, -a] = ![1, -1] := by
  have hmean : ∑ i : Fin 2, (![a, -a] : Fin 2 → ℝ) i = 0 := by
    simp [Fin.sum_univ_two]
  have hsq : ∑ i : Fin 2, ((![a, -a] : Fin 2 → ℝ) i) ^ 2 = 2 * a ^ 2 := by
    simp [Fin.sum_univ_two]
    ring
  have hsq_pos : 0 < ∑ i : Fin 2, ((![a, -a] : Fin 2 → ℝ) i) ^ 2 := by
    rw [hsq]
    positivity
  ext i
  rw [layerNorm_apply_of_mean_zero_of_sq_pos (by decide : 0 < 2) hmean hsq_pos, hsq]
  have hdiv : 2 * a ^ 2 / (2 : ℝ) = a ^ 2 := by ring
  rw [Nat.cast_ofNat, hdiv, Real.sqrt_sq (le_of_lt ha)]
  fin_cases i
  · simp [div_self (ne_of_gt ha)]
  · simp [neg_div, div_self (ne_of_gt ha)]

lemma layerNorm_sign_neg {a : ℝ} (ha : a < 0) :
    layerNorm ![a, -a] = ![-1, 1] := by
  have hmean : ∑ i : Fin 2, (![a, -a] : Fin 2 → ℝ) i = 0 := by
    simp [Fin.sum_univ_two]
  have hsq : ∑ i : Fin 2, ((![a, -a] : Fin 2 → ℝ) i) ^ 2 = 2 * a ^ 2 := by
    simp [Fin.sum_univ_two]
    ring
  have hneg : 0 < -a := neg_pos.mpr ha
  have hsq_pos : 0 < ∑ i : Fin 2, ((![a, -a] : Fin 2 → ℝ) i) ^ 2 := by
    rw [hsq]
    have : a ^ 2 = (-a) ^ 2 := by ring
    rw [this]
    positivity
  ext i
  rw [layerNorm_apply_of_mean_zero_of_sq_pos (by decide : 0 < 2) hmean hsq_pos, hsq]
  have hdiv : 2 * a ^ 2 / (2 : ℝ) = (-a) ^ 2 := by ring
  rw [Nat.cast_ofNat, hdiv, Real.sqrt_sq (le_of_lt hneg)]
  fin_cases i
  · have : a / (-a) = -1 := by field_simp [ne_of_lt ha]
    simpa using this
  · simp [div_self (ne_of_gt hneg)]

/-- Spherical unit-circle embedding `φ(x) = (x, 1) / √(x² + 1)` of an integer coordinate `x : ℤ`.
Used to cancel sequence-length denominators `1 / i` via projected layer normalization. -/
noncomputable def phiVec (x : ℤ) : Fin 2 → ℝ :=
  ![(x : ℝ) / Real.sqrt ((x : ℝ) ^ 2 + 1), 1 / Real.sqrt ((x : ℝ) ^ 2 + 1)]

lemma phiVec_sq_sum (x : ℤ) : (phiVec x 0) ^ 2 + (phiVec x 1) ^ 2 = 1 := by
  simp only [phiVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have hpos : 0 < (x : ℝ) ^ 2 + 1 := by positivity
  rw [div_pow, div_pow, Real.sq_sqrt (le_of_lt hpos), ← add_div, one_pow,
    div_self (ne_of_gt hpos)]

lemma phiVec_abs_le_one (x : ℤ) (c : Fin 2) : |phiVec x c| ≤ 1 := by
  have hsq : (phiVec x c) ^ 2 ≤ 1 := by
    have hsum := phiVec_sq_sum x
    fin_cases c
    · dsimp only [Fin.zero_eta]
      nlinarith [sq_nonneg (phiVec x 1)]
    · dsimp only [Fin.mk_one]
      nlinarith [sq_nonneg (phiVec x 0)]
  have h := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq_eq_abs, Real.sqrt_one] at h

lemma phiVec_dot_self (x : ℤ) :
    phiVec x 0 * phiVec x 0 + phiVec x 1 * phiVec x 1 = 1 := by
  simpa [sq] using phiVec_sq_sum x

lemma phiVec_dot_le_one (x y : ℤ) :
    phiVec x 0 * phiVec y 0 + phiVec x 1 * phiVec y 1 ≤ 1 := by
  have hx := phiVec_sq_sum x
  have hy := phiVec_sq_sum y
  nlinarith [sq_nonneg (phiVec x 0 - phiVec y 0), sq_nonneg (phiVec x 1 - phiVec y 1)]

lemma phiVec_dot_ge_neg_one (x y : ℤ) :
    -1 ≤ phiVec x 0 * phiVec y 0 + phiVec x 1 * phiVec y 1 := by
  have hx := phiVec_sq_sum x
  have hy := phiVec_sq_sum y
  nlinarith [sq_nonneg (phiVec x 0 + phiVec y 0), sq_nonneg (phiVec x 1 + phiVec y 1)]

lemma phiVec_dot_lt_one_of_ne {x y : ℤ} (hxy : x ≠ y) :
    phiVec x 0 * phiVec y 0 + phiVec x 1 * phiVec y 1 < 1 := by
  refine lt_of_le_of_ne (phiVec_dot_le_one x y) ?_
  intro heq
  have hx := phiVec_sq_sum x
  have hy := phiVec_sq_sum y
  have hdiff :
      (phiVec x 0 - phiVec y 0) ^ 2 + (phiVec x 1 - phiVec y 1) ^ 2 = 0 := by
    linarith
  have h0 : phiVec x 0 = phiVec y 0 := by nlinarith [sq_nonneg (phiVec x 1 - phiVec y 1)]
  have h1 : phiVec x 1 = phiVec y 1 := by nlinarith [sq_nonneg (phiVec x 0 - phiVec y 0)]
  simp only [phiVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h0 h1
  have hpx : 0 < Real.sqrt ((x : ℝ) ^ 2 + 1) := Real.sqrt_pos.mpr (by positivity)
  have hpy : 0 < Real.sqrt ((y : ℝ) ^ 2 + 1) := Real.sqrt_pos.mpr (by positivity)
  have hsqrt : Real.sqrt ((x : ℝ) ^ 2 + 1) = Real.sqrt ((y : ℝ) ^ 2 + 1) := by
    have h1' : 1 / Real.sqrt ((x : ℝ) ^ 2 + 1) = 1 / Real.sqrt ((y : ℝ) ^ 2 + 1) := h1
    field_simp [ne_of_gt hpx, ne_of_gt hpy] at h1'
    exact h1'.symm
  rw [hsqrt] at h0
  have hcast : (x : ℝ) = (y : ℝ) := (div_left_inj₀ (ne_of_gt hpy)).mp h0
  exact hxy (Int.cast_injective hcast)

lemma layerNorm_phi_scaled {k : ℕ} (hk : 0 < k) (x : ℤ) :
    let v : Fin 4 → ℝ := ![(x : ℝ) / (k : ℝ), 1 / (k : ℝ), -((x : ℝ) / (k : ℝ)), -(1 / (k : ℝ))]
    layerNorm v 0 = Real.sqrt 2 * phiVec x 0 ∧ layerNorm v 1 = Real.sqrt 2 * phiVec x 1 := by
  intro v
  have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hmean : ∑ i : Fin 4, v i = 0 := by
    simp only [v, Fin.sum_univ_four]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  have hsq : ∑ i : Fin 4, (v i) ^ 2 = 2 * ((x : ℝ) ^ 2 + 1) / (k : ℝ) ^ 2 := by
    simp only [v, Fin.sum_univ_four]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  have hxpos : 0 < (x : ℝ) ^ 2 + 1 := by positivity
  have hsq_pos : 0 < ∑ i : Fin 4, (v i) ^ 2 := by
    rw [hsq]
    positivity
  have hvar :
      (∑ i : Fin 4, (v i) ^ 2) / (4 : ℝ) = ((x : ℝ) ^ 2 + 1) / (2 * (k : ℝ) ^ 2) := by
    rw [hsq]
    ring
  have hstd :
      Real.sqrt ((∑ i : Fin 4, (v i) ^ 2) / (4 : ℝ)) =
        Real.sqrt ((x : ℝ) ^ 2 + 1) / (Real.sqrt 2 * (k : ℝ)) := by
    rw [hvar, Real.sqrt_div (le_of_lt hxpos), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
      Real.sqrt_sq (le_of_lt hkR)]
  constructor
  · rw [layerNorm_apply_of_mean_zero_of_sq_pos (by decide : 0 < 4) hmean hsq_pos,
      Nat.cast_ofNat, hstd]
    simp only [v, phiVec, Matrix.cons_val_zero]
    have hsqrt_x : Real.sqrt ((x : ℝ) ^ 2 + 1) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hxpos)
    have hsqrt_2 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    field_simp [ne_of_gt hkR, hsqrt_x, hsqrt_2]
  · rw [layerNorm_apply_of_mean_zero_of_sq_pos (by decide : 0 < 4) hmean hsq_pos,
      Nat.cast_ofNat, hstd]
    have hv1 : v 1 = 1 / (k : ℝ) := rfl
    have hp1 : phiVec x 1 = 1 / Real.sqrt ((x : ℝ) ^ 2 + 1) := rfl
    rw [hv1, hp1]
    have hsqrt_x : Real.sqrt ((x : ℝ) ^ 2 + 1) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hxpos)
    have hsqrt_2 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    field_simp [ne_of_gt hkR, hsqrt_x, hsqrt_2]

/-- A single strict causal saturated self-attention head with projected pre-norm. -/
structure AttentionHead (d dNorm dHead : ℕ) where
  /-- Linear projection into the pre-norm subspace. -/
  proj : Matrix (Fin dNorm) (Fin d) ℝ
  /-- Query projection matrix. -/
  wQ : Matrix (Fin dHead) (Fin dNorm) ℝ
  /-- Key projection matrix. -/
  wK : Matrix (Fin dHead) (Fin dNorm) ℝ
  /-- Value projection matrix. -/
  wV : Matrix (Fin dHead) (Fin dNorm) ℝ
  /-- Output projection back into the residual stream. -/
  wO : Matrix (Fin d) (Fin dHead) ℝ

/-- Strict causal past indices `{j : Fin S | j.val < i.val}` at position `i`. -/
def strictPast {S : ℕ} (i : Fin S) : Finset (Fin S) :=
  Finset.univ.filter fun j ↦ j.val < i.val

lemma mem_strictPast {S : ℕ} {i j : Fin S} : j ∈ strictPast i ↔ j.val < i.val := by
  simp [strictPast]

lemma strictPast_nonempty {S : ℕ} {i : Fin S} (hi : 0 < i.val) : (strictPast i).Nonempty :=
  ⟨⟨0, Nat.lt_trans hi i.isLt⟩, mem_strictPast.mpr hi⟩

lemma card_strictPast {S : ℕ} (i : Fin S) : (strictPast i).card = i.val := by
  have hbij :
      (strictPast i).card = (Finset.univ : Finset (Fin i.val)).card := by
    refine Finset.card_bij (fun j hj ↦ ⟨j.val, mem_strictPast.mp hj⟩) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro a _ b _ hab
      exact Fin.ext (congrArg (Fin.val (n := i.val)) hab)
    · intro k _
      refine ⟨⟨k.val, Nat.lt_trans k.isLt i.isLt⟩, mem_strictPast.mpr k.isLt, ?_⟩
      rfl
  rw [hbij, Finset.card_fin]

/-- Pre-normalized query-key-value representation of sequence `X` for head `h`. -/
noncomputable def AttentionHead.normed {d dNorm dHead S : ℕ}
    (h : AttentionHead d dNorm dHead) (X : Fin S → Fin d → ℝ) (j : Fin S) : Fin dNorm → ℝ :=
  layerNorm (h.proj.mulVec (X j))

lemma AttentionHead.normed_eq {d dNorm dHead S : ℕ}
    (h : AttentionHead d dNorm dHead) (X : Fin S → Fin d → ℝ) (j : Fin S) :
    h.normed X j = layerNorm (h.proj.mulVec (X j)) := by rfl

/-- Attention score `⟨q_i, k_j⟩` between query at `i` and key at `j`. -/
noncomputable def AttentionHead.score {d dNorm dHead S : ℕ}
    (h : AttentionHead d dNorm dHead) (X : Fin S → Fin d → ℝ) (i j : Fin S) : ℝ :=
  ∑ r : Fin dHead, (h.wQ.mulVec (h.normed X i) r) * (h.wK.mulVec (h.normed X j) r)

lemma AttentionHead.score_eq {d dNorm dHead S : ℕ}
    (h : AttentionHead d dNorm dHead) (X : Fin S → Fin d → ℝ) (i j : Fin S) :
    h.score X i j =
      ∑ r : Fin dHead, (h.wQ.mulVec (h.normed X i) r) * (h.wK.mulVec (h.normed X j) r) := by rfl

/-- Apply strict causal saturated self-attention head `h` to sequence `X` at position `i`. -/
noncomputable def AttentionHead.apply {d dNorm dHead S : ℕ}
    (h : AttentionHead d dNorm dHead) (X : Fin S → Fin d → ℝ) (i : Fin S) : Fin d → ℝ :=
  if hi : 0 < i.val then
    let past := strictPast i
    let maxScore := past.sup' (strictPast_nonempty hi) (h.score X i)
    let argmaxSet := past.filter fun j ↦ h.score X i j = maxScore
    let avgVal : Fin dHead → ℝ := fun r ↦
      (∑ j ∈ argmaxSet, h.wV.mulVec (h.normed X j) r) / (argmaxSet.card : ℝ)
    h.wO.mulVec avgVal
  else 0

lemma AttentionHead.apply_zero {d dNorm dHead S : ℕ}
    (h : AttentionHead d dNorm dHead) (X : Fin S → Fin d → ℝ) {i : Fin S} (hi : i.val = 0) :
    h.apply X i = 0 := by
  have hnot : ¬ (0 < i.val) := by omega
  simp only [AttentionHead.apply, hnot, ↓reduceDIte]

lemma AttentionHead.apply_of_maxScore {d dNorm dHead S : ℕ}
    (h : AttentionHead d dNorm dHead) (X : Fin S → Fin d → ℝ) {i : Fin S} (hi : 0 < i.val)
    {M : ℝ} (hle : ∀ j ∈ strictPast i, h.score X i j ≤ M)
    (hAtt : ∃ j ∈ strictPast i, h.score X i j = M) :
    let argmaxSet := (strictPast i).filter fun j ↦ h.score X i j = M
    h.apply X i = h.wO.mulVec fun r ↦
      (∑ j ∈ argmaxSet, h.wV.mulVec (h.normed X j) r) / (argmaxSet.card : ℝ) := by
  have hsup : (strictPast i).sup' (strictPast_nonempty hi) (h.score X i) = M := by
    apply le_antisymm
    · exact Finset.sup'_le _ _ hle
    · obtain ⟨j, hj, hjM⟩ := hAtt
      exact hjM ▸ Finset.le_sup' (h.score X i) hj
  simp only [AttentionHead.apply, hi, ↓reduceDIte, hsup]

lemma AttentionHead.apply_uniform {d dNorm dHead S : ℕ}
    (h : AttentionHead d dNorm dHead) (X : Fin S → Fin d → ℝ) {i : Fin S} (hi : 0 < i.val)
    (hQ : h.wQ = 0) :
    h.apply X i = h.wO.mulVec fun r ↦
      (∑ j ∈ strictPast i, h.wV.mulVec (h.normed X j) r) / (i.val : ℝ) := by
  have hscore : ∀ j : Fin S, h.score X i j = 0 := by
    intro j
    simp [AttentionHead.score, hQ]
  have hmain := h.apply_of_maxScore X hi (M := 0)
    (fun j _ ↦ le_of_eq (hscore j))
    (by obtain ⟨j, hj⟩ := strictPast_nonempty hi; exact ⟨j, hj, hscore j⟩)
  have hfilt : (strictPast i).filter (fun j ↦ h.score X i j = 0) = strictPast i := by
    ext j
    simp [hscore]
  simpa only [hfilt, card_strictPast] using hmain

/-- A two-layer ReLU feed-forward network with projected pre-norm. -/
structure FeedForwardBlock (d dNorm dFF : ℕ) where
  /-- Linear projection into the pre-norm subspace. -/
  proj : Matrix (Fin dNorm) (Fin d) ℝ
  /-- First linear layer weights. -/
  w1 : Matrix (Fin dFF) (Fin dNorm) ℝ
  /-- First linear layer bias. -/
  b1 : Fin dFF → ℝ
  /-- Second linear layer weights. -/
  w2 : Matrix (Fin d) (Fin dFF) ℝ
  /-- Second linear layer bias. -/
  b2 : Fin d → ℝ

/-- Apply feed-forward block `ff` to residual vector `x`. -/
noncomputable def FeedForwardBlock.apply {d dNorm dFF : ℕ}
    (ff : FeedForwardBlock d dNorm dFF) (x : Fin d → ℝ) : Fin d → ℝ :=
  ff.w2.mulVec (reluVec (ff.w1.mulVec (layerNorm (ff.proj.mulVec x)) + ff.b1)) + ff.b2

lemma FeedForwardBlock.apply_eq {d dNorm dFF : ℕ}
    (ff : FeedForwardBlock d dNorm dFF) (x : Fin d → ℝ) :
    ff.apply x =
      ff.w2.mulVec (reluVec (ff.w1.mulVec (layerNorm (ff.proj.mulVec x)) + ff.b1)) + ff.b2 := by
  rfl

/-- A single decoder-only projected pre-norm Transformer layer: multi-head strict causal
saturated attention with residual connection, followed by a projected pre-norm ReLU MLP with
residual connection. -/
structure TransformerLayer (d : ℕ) where
  /-- Number of attention heads in this layer. -/
  numHeads : ℕ
  /-- Pre-norm projection dimension for attention heads. -/
  dAttnNorm : ℕ
  /-- Per-head query/key/value dimension. -/
  dHead : ℕ
  /-- Attention heads. -/
  heads : Fin numHeads → AttentionHead d dAttnNorm dHead
  /-- Pre-norm projection dimension for the feed-forward block. -/
  dFFNorm : ℕ
  /-- Hidden width of the ReLU feed-forward block. -/
  dFF : ℕ
  /-- Feed-forward block. -/
  ff : FeedForwardBlock d dFFNorm dFF

/-- Apply one Transformer layer to a sequence of residual vectors `X : Fin S → Fin d → ℝ`. -/
noncomputable def TransformerLayer.apply {d S : ℕ}
    (L : TransformerLayer d) (X : Fin S → Fin d → ℝ) : Fin S → Fin d → ℝ :=
  let afterAttn : Fin S → Fin d → ℝ := fun i ↦
    X i + ∑ h : Fin L.numHeads, (L.heads h).apply X i
  fun i ↦ afterAttn i + L.ff.apply (afterAttn i)

lemma TransformerLayer.apply_eq {d S : ℕ}
    (L : TransformerLayer d) (X : Fin S → Fin d → ℝ) (i : Fin S) :
    L.apply X i =
      (X i + ∑ h : Fin L.numHeads, (L.heads h).apply X i) +
        L.ff.apply (X i + ∑ h : Fin L.numHeads, (L.heads h).apply X i) := by
  rfl

/-- A fixed-size decoder-only projected pre-norm Transformer over a finite vocabulary `Vocab`. -/
structure ProjectedPreNormTransformer (Vocab : Type) [Fintype Vocab] where
  /-- Residual stream dimension `d`, fixed independently of sequence length. -/
  d : ℕ
  /-- Token embedding table. -/
  embed : Vocab → Fin d → ℝ
  /-- Ordered list of Transformer layers (fixed depth). -/
  layers : List (TransformerLayer d)
  /-- Linear unembedding matrix rows producing one logit per vocabulary token. -/
  unembed : Vocab → Fin d → ℝ

/-- Run the full Transformer layer stack on an embedded token sequence `seq`. -/
noncomputable def ProjectedPreNormTransformer.forward {Vocab : Type} [Fintype Vocab]
    (T : ProjectedPreNormTransformer Vocab) (seq : List Vocab) :
    Fin seq.length → Fin T.d → ℝ :=
  T.layers.foldl (fun X L ↦ L.apply X) (fun i ↦ T.embed (seq.get i))

lemma ProjectedPreNormTransformer.forward_eq {Vocab : Type} [Fintype Vocab]
    (T : ProjectedPreNormTransformer Vocab) (seq : List Vocab) :
    T.forward seq = T.layers.foldl (fun X L ↦ L.apply X) (fun i ↦ T.embed (seq.get i)) := by
  rfl

/-- Output logits at the final position of a non-empty token sequence `seq`. -/
noncomputable def ProjectedPreNormTransformer.logits {Vocab : Type} [Fintype Vocab]
    (T : ProjectedPreNormTransformer Vocab) (seq : List Vocab) (h : 0 < seq.length)
    (tok : Vocab) : ℝ :=
  ∑ r : Fin T.d, T.unembed tok r * T.forward seq ⟨seq.length - 1, Nat.sub_lt h Nat.one_pos⟩ r

lemma ProjectedPreNormTransformer.logits_eq {Vocab : Type} [Fintype Vocab]
    (T : ProjectedPreNormTransformer Vocab) (seq : List Vocab) (h : 0 < seq.length)
    (tok : Vocab) :
    T.logits seq h tok =
      ∑ r : Fin T.d,
        T.unembed tok r * T.forward seq ⟨seq.length - 1, Nat.sub_lt h Nat.one_pos⟩ r := by
  rfl

/-- `T.PredictsNext seq next` holds when `seq` is non-empty and `next` is the unique strict
maximizer of `T.logits seq` over `Vocab`. -/
@[expose] def ProjectedPreNormTransformer.PredictsNext {Vocab : Type} [Fintype Vocab]
    (T : ProjectedPreNormTransformer Vocab) (seq : List Vocab) (next : Vocab) : Prop :=
  ∃ h : 0 < seq.length, ∀ tok : Vocab, tok ≠ next → T.logits seq h tok < T.logits seq h next

/-- `T.Generates prompt generated` states that starting from `prompt`, autoregressive greedy
decoding of `T` appends the tokens of `generated` one by one with strict unique argmax at every
step. -/
@[expose] def ProjectedPreNormTransformer.Generates {Vocab : Type} [Fintype Vocab]
    (T : ProjectedPreNormTransformer Vocab) (prompt generated : List Vocab) : Prop :=
  ∀ (k : ℕ) (hk : k < generated.length),
    T.PredictsNext (prompt ++ generated.take k) (generated[k]'hk)

lemma ProjectedPreNormTransformer.PredictsNext.unique {Vocab : Type} [Fintype Vocab]
    {T : ProjectedPreNormTransformer Vocab} {seq : List Vocab} {a b : Vocab}
    (ha : T.PredictsNext seq a) (hb : T.PredictsNext seq b) : a = b := by
  by_contra hne
  obtain ⟨_, ha'⟩ := ha
  obtain ⟨_, hb'⟩ := hb
  have h1 := ha' b (Ne.symm hne)
  have h2 := hb' a hne
  linarith

lemma ProjectedPreNormTransformer.Generates.unique {Vocab : Type} [Fintype Vocab]
    {T : ProjectedPreNormTransformer Vocab} {prompt g₁ g₂ : List Vocab}
    (h₁ : T.Generates prompt g₁) (h₂ : T.Generates prompt g₂)
    (hlen : g₁.length = g₂.length) : g₁ = g₂ := by
  refine List.ext_getElem hlen fun k hk₁ hk₂ ↦ ?_
  have htake : ∀ m, m ≤ k → g₁.take m = g₂.take m := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      have hm1 : m < g₁.length :=
        Nat.lt_of_lt_of_le (Nat.lt_succ_self m) (Nat.le_trans hm (Nat.le_of_lt hk₁))
      have hm2 : m < g₂.length := hlen ▸ hm1
      rw [List.take_succ_eq_append_getElem hm1, List.take_succ_eq_append_getElem hm2]
      have hprev := ih (Nat.le_of_succ_le hm)
      rw [hprev]
      have hstep1 := h₁ m hm1
      have hstep2 := h₂ m hm2
      rw [hprev] at hstep1
      rw [hstep1.unique hstep2]
  have hprev := htake k le_rfl
  have hstep1 := h₁ k hk₁
  have hstep2 := h₂ k hk₂
  rw [hprev] at hstep1
  exact hstep1.unique hstep2

end Papers.arxiv_2605_20531
