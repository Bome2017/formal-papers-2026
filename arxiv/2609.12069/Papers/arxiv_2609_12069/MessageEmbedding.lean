module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Fay, Oron Sabag, "Feedback Capacity
   of Stationary Gaussian Channels: An Optimal Schalkwijk-Kailath Scheme", arXiv:2609.12069
   (v1), https://arxiv.org/abs/2609.12069. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import PaperLib.Optimization.Control.Controllability.Basic
public import Papers.arxiv_2609_12069.ActiveModes
public import Papers.arxiv_2609_12069.OptimalInputLaw

import Mathlib.Analysis.SpecificLimits.Normed

/-!
# PAM Constellations, Rate Allocation, and Message Embedding

Formalizes Section III-A (PAM constellations, nearest-neighbor decoding, and rate allocation across
active modes) and Section IV-C Lemma 6 (`\label{lemma:embedding}`, message embedding into the
encoder–decoder mismatch state) of *Feedback Capacity of Stationary Gaussian Channels: An Optimal
Schalkwijk–Kailath Scheme* (David Fay and Oron Sabag, `arXiv:2609.12069v1`) under standard Lean
axioms:

1. **PAM constellations & rate allocation (Section III-A)**:
   - Equispaced constellation cardinality `pamCard` (in nats, matching the natural-log capacity
     objective `capacityObj` and equivalent to $2^{n R_j}$ in bits under $\log 2$ scaling),
     spacing `pamSpacing`, points `pamPoint` in $[-1/2, 1/2]$, nearest-neighbor decoder
     `nearestNeighborDecode` (`nearestNeighborDecode_eq_of_lt`), message vector `pamVector`, and
     rate allocation `exists_rate_allocation`.
2. **Embedding phase dynamics & reachability (Section IV-C, Lemma 6)**:
   - Embedding matrix `embeddingControlMatrix` ($C = [(F - K_p H)^{d-1} K_p \ \cdots \ K_p]$),
     decoder update `embeddingDecoderStep`, mismatch recursion `embeddingMismatchStep` /
     `embeddingMismatchSeq` (`observerState_sub_embeddingDecoderStep`,
     `embeddingMismatchSeq_card_eq`), embedding input `embeddingInput` ($x^d = -C^\dagger W a$),
     and `embedding_mismatch_eq` proving $\Delta_{d+1} = W \mathbf{a}(\theta)$ via the maximal
     filtering DARE bound $\rho(F - K_p H) \le 1$ and Cayley–Hamilton reachability.
3. **Norm and spectral-radius decay helpers**:
   - Frobenius operator-norm bound `frobenius_mulVec_le` and polynomial-exponential decay helpers
     `spectralRadius_smul_lt_one_of_le`, `frobenius_norm_pow_le_of_smul_schurStable`, and
     `tendsto_poly_mul_pow_zero`.

## Main declarations

- `Papers.arxiv_2609_12069.pamCard`, `Papers.arxiv_2609_12069.pamSpacing`,
  `Papers.arxiv_2609_12069.pamPoint`, `Papers.arxiv_2609_12069.nearestNeighborDecode`,
  `Papers.arxiv_2609_12069.pamVector`, `Papers.arxiv_2609_12069.nearestNeighborDecode_eq_of_lt`,
  `Papers.arxiv_2609_12069.exists_rate_allocation`.
- `Papers.arxiv_2609_12069.embeddingControlMatrix`,
  `Papers.arxiv_2609_12069.embeddingDecoderStep`,
  `Papers.arxiv_2609_12069.embeddingMismatchStep`,
  `Papers.arxiv_2609_12069.embeddingMismatchSeq`, `Papers.arxiv_2609_12069.embeddingInput`,
  `Papers.arxiv_2609_12069.embedding_mismatch_eq`.

## Source correspondence

- Section III-A (`\label{sec:scheme}`, lines 458–503): `pamCard`, `pamSpacing`, `pamPoint`,
  `nearestNeighborDecode`, `pamVector`, `nearestNeighborDecode_eq_of_lt`, `exists_rate_allocation`.
- Section III-A (`\eqref{eq:embedding_decoder}`, `\eqref{eq:def_C}`) & Section IV-C Lemma 6
  (`\label{lemma:embedding}`, `\eqref{eq:implant_projection}`, `\eqref{eq:implant_unreachable}`):
  `embeddingControlMatrix`, `embeddingDecoderStep`, `embeddingMismatchStep`,
  `embeddingMismatchSeq`, `observerState_sub_embeddingDecoderStep`,
  `embeddingMismatchSeq_card_eq`, `embeddingInput`, `embedding_mismatch_eq`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Matrix
open scoped Topology Matrix MatrixOrder Matrix.Norms.Frobenius NNReal ENNReal

namespace Papers.arxiv_2609_12069

/-! ### Section 1: PAM constellations, nearest-neighbor decoding, and rate allocation -/

/-- Cardinality of the $j$-th PAM constellation: $1$ if $R_j \le 0$, else
$\max(2, \lceil \exp(n R_j) \rceil)$. -/
noncomputable def pamCard (R_j : ℝ) (n : ℕ) : ℕ :=
  if R_j ≤ 0 then 1 else max 2 ⌈Real.exp ((n : ℝ) * R_j)⌉₊

/-- Definitional formula for `pamCard`. -/
theorem pamCard_def (R_j : ℝ) (n : ℕ) :
    pamCard R_j n = if R_j ≤ 0 then 1 else max 2 ⌈Real.exp ((n : ℝ) * R_j)⌉₊ := rfl

/-- Every PAM constellation is nonempty (`0 < pamCard R_j n`). -/
theorem pamCard_pos (R_j : ℝ) (n : ℕ) : 0 < pamCard R_j n := by
  unfold pamCard; split_ifs <;> positivity

/-- For positive sub-rate `0 < R_j`, the PAM constellation has at least two points. -/
theorem two_le_pamCard_of_pos {R_j : ℝ} (hR : 0 < R_j) (n : ℕ) : 2 ≤ pamCard R_j n := by
  simp only [pamCard, not_le.mpr hR, ↓reduceIte]; exact le_max_left 2 _

/-- Logarithmic cardinality bound $\log |\mathcal{A}_{j,n}| \ge n R_j$. -/
theorem log_pamCard_ge (R_j : ℝ) (n : ℕ) : (n : ℝ) * R_j ≤ Real.log (pamCard R_j n : ℝ) := by
  by_cases hR : R_j ≤ 0
  · simp [pamCard, hR, mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) hR]
  · simp only [pamCard, hR, ↓reduceIte]
    exact (Real.log_exp _).symm.trans_le (Real.log_le_log (Real.exp_pos _)
      ((Nat.le_ceil _).trans (by exact_mod_cast le_max_right 2 _)))

/-- Minimum spacing $d_{j,n} = 1 / (|\mathcal{A}_{j,n}| - 1)$ when $R_j > 0$ (else $0$). -/
noncomputable def pamSpacing (R_j : ℝ) (n : ℕ) : ℝ :=
  if R_j ≤ 0 then 0 else 1 / ((pamCard R_j n : ℝ) - 1)

/-- Definitional formula for `pamSpacing`. -/
theorem pamSpacing_def (R_j : ℝ) (n : ℕ) :
    pamSpacing R_j n = if R_j ≤ 0 then 0 else 1 / ((pamCard R_j n : ℝ) - 1) := rfl

/-- When $R_j > 0$, the PAM spacing `pamSpacing R_j n` is strictly positive. -/
theorem pamSpacing_pos_of_pos {R_j : ℝ} (hR : 0 < R_j) (n : ℕ) : 0 < pamSpacing R_j n := by
  have h2 : (2 : ℝ) ≤ (pamCard R_j n : ℝ) := by exact_mod_cast two_le_pamCard_of_pos hR n
  simp only [pamSpacing, not_le.mpr hR, ↓reduceIte]; exact div_pos zero_lt_one (by linarith)

/-- For $R_j > 0$ and any $n \in \mathbb{N}$, $d_{j,n} \ge \frac{1}{2} \exp(-n R_j)$. -/
theorem pamSpacing_ge_half_exp {R_j : ℝ} (hR : 0 < R_j) (n : ℕ) :
    (1 / 2 : ℝ) * Real.exp (-(n : ℝ) * R_j) ≤ pamSpacing R_j n := by
  have hexp1 : (1 : ℝ) ≤ Real.exp ((n : ℝ) * R_j) :=
    Real.one_le_exp_iff.mpr (mul_nonneg (Nat.cast_nonneg n) hR.le)
  have h2 : (2 : ℝ) ≤ (pamCard R_j n : ℝ) := by exact_mod_cast two_le_pamCard_of_pos hR n
  have hcard : (pamCard R_j n : ℝ) - 1 ≤ 2 * Real.exp ((n : ℝ) * R_j) := by
    simp only [pamCard, not_le.mpr hR, ↓reduceIte]
    rcases le_or_gt ⌈Real.exp ((n : ℝ) * R_j)⌉₊ 2 with hle | hgt
    · rw [max_eq_left hle, Nat.cast_ofNat]; linarith
    · rw [max_eq_right hgt.le]; linarith [Nat.ceil_lt_add_one (Real.exp_nonneg ((n : ℝ) * R_j))]
  simp only [pamSpacing, not_le.mpr hR, ↓reduceIte, neg_mul, Real.exp_neg, one_div]
  rw [← _root_.mul_inv_rev, mul_comm (Real.exp ((n : ℝ) * R_j)) 2]
  exact inv_anti₀ (by linarith) hcard

/-- The $k$-th equally spaced PAM constellation point in $[-1/2, 1/2]$. -/
noncomputable def pamPoint (R_j : ℝ) (n : ℕ) (k : Fin (pamCard R_j n)) : ℝ :=
  if pamCard R_j n ≤ 1 then 0 else -1 / 2 + (k : ℝ) / ((pamCard R_j n : ℝ) - 1)

/-- Definitional formula for `pamPoint`. -/
theorem pamPoint_def (R_j : ℝ) (n : ℕ) (k : Fin (pamCard R_j n)) :
    pamPoint R_j n k =
      if pamCard R_j n ≤ 1 then 0 else -1 / 2 + (k : ℝ) / ((pamCard R_j n : ℝ) - 1) := rfl

/-- Every PAM constellation point lies in $[-1/2, 1/2]$. -/
theorem abs_pamPoint_le_half (R_j : ℝ) (n : ℕ) (k : Fin (pamCard R_j n)) :
    |pamPoint R_j n k| ≤ 1 / 2 := by
  unfold pamPoint; split_ifs with h1
  · norm_num
  · have h2 : (2 : ℝ) ≤ (pamCard R_j n : ℝ) := by exact_mod_cast (show 2 ≤ pamCard R_j n by omega)
    have hden : 0 < (pamCard R_j n : ℝ) - 1 := by linarith
    have hk1 : (k : ℝ) + 1 ≤ (pamCard R_j n : ℝ) := by exact_mod_cast k.isLt
    rw [abs_le]; constructor <;>
      nlinarith [div_nonneg (Nat.cast_nonneg (k : ℕ)) hden.le, (div_le_one hden).mpr (by linarith)]

/-- Distinct PAM points at $R_j > 0$ are separated by at least `pamSpacing R_j n`. -/
theorem abs_pamPoint_sub_ge {R_j : ℝ} (hR : 0 < R_j) (n : ℕ) {k₁ k₂ : Fin (pamCard R_j n)}
    (hne : k₁ ≠ k₂) : pamSpacing R_j n ≤ |pamPoint R_j n k₁ - pamPoint R_j n k₂| := by
  have hnot1 : ¬ pamCard R_j n ≤ 1 := by have := two_le_pamCard_of_pos hR n; omega
  have h2 : (2 : ℝ) ≤ (pamCard R_j n : ℝ) := by exact_mod_cast two_le_pamCard_of_pos hR n
  have hden : 0 < (pamCard R_j n : ℝ) - 1 := by linarith
  simp only [pamSpacing, not_le.mpr hR, pamPoint, hnot1, ↓reduceIte]
  rw [show -1 / 2 + (k₁ : ℝ) / ((pamCard R_j n : ℝ) - 1) - (-1 / 2 + (k₂ : ℝ) /
      ((pamCard R_j n : ℝ) - 1)) = ((k₁ : ℝ) - (k₂ : ℝ)) / ((pamCard R_j n : ℝ) - 1) by ring,
    abs_div, abs_of_pos hden]
  refine div_le_div_of_nonneg_right ?_ hden.le
  rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · have : (k₁ : ℝ) + 1 ≤ (k₂ : ℝ) := by exact_mod_cast hlt
    rw [abs_of_neg (by linarith)]; linarith
  · have : (k₂ : ℝ) + 1 ≤ (k₁ : ℝ) := by exact_mod_cast hgt
    rw [abs_of_pos (by linarith)]; linarith

/-- Nearest-neighbor PAM decoder selecting a constellation index minimizing $|w - a_j(k)|$. -/
noncomputable def nearestNeighborDecode (R_j : ℝ) (n : ℕ) (w : ℝ) : Fin (pamCard R_j n) :=
  have : Nonempty (Fin (pamCard R_j n)) := ⟨⟨0, pamCard_pos R_j n⟩⟩
  (Finset.exists_min_image Finset.univ (fun k ↦ |w - pamPoint R_j n k|) Finset.univ_nonempty).choose

/-- Characterization of `nearestNeighborDecode` as a minimizer of $|w - \mathrm{pamPoint}(k)|$. -/
theorem nearestNeighborDecode_le (R_j : ℝ) (n : ℕ) (w : ℝ) (k : Fin (pamCard R_j n)) :
    |w - pamPoint R_j n (nearestNeighborDecode R_j n w)| ≤ |w - pamPoint R_j n k| :=
  have : Nonempty (Fin (pamCard R_j n)) := ⟨⟨0, pamCard_pos R_j n⟩⟩
  (Finset.exists_min_image Finset.univ (fun m ↦ |w - pamPoint R_j n m|)
    Finset.univ_nonempty).choose_spec.2 k (Finset.mem_univ k)

/-- Exact nearest-neighbor recovery when $R_j \le 0$ or $|w - a_j(\theta_j)| < d_{j,n}/2$. -/
theorem nearestNeighborDecode_eq_of_lt (R_j : ℝ) (n : ℕ) (w : ℝ) (θ_j : Fin (pamCard R_j n))
    (h : R_j ≤ 0 ∨ |w - pamPoint R_j n θ_j| < pamSpacing R_j n / 2) :
    nearestNeighborDecode R_j n w = θ_j := by
  rcases h with hle | hlt
  · have hcard1 : pamCard R_j n = 1 := by simp only [pamCard, hle, ↓reduceIte]
    ext; have := (nearestNeighborDecode R_j n w).isLt; have := θ_j.isLt; omega
  · by_contra hne; have hR_pos : 0 < R_j := by
      by_contra hle; push Not at hle; simp only [pamSpacing, hle, ↓reduceIte, zero_div] at hlt
      linarith [abs_nonneg (w - pamPoint R_j n θ_j)]
    have hsep := abs_pamPoint_sub_ge hR_pos n hne
    have hmin := nearestNeighborDecode_le R_j n w θ_j
    have htri : |pamPoint R_j n (nearestNeighborDecode R_j n w) - pamPoint R_j n θ_j| ≤
        |w - pamPoint R_j n (nearestNeighborDecode R_j n w)| + |w - pamPoint R_j n θ_j| :=
      (abs_sub_le _ w _).trans_eq (congrArg (· + |w - pamPoint R_j n θ_j|) (abs_sub_comm _ w))
    linarith

/-- Message-to-PAM vector $\mathbf{a}(\theta) = (a_1(\theta_1), \ldots, a_r(\theta_r))^\top$. -/
noncomputable def pamVector {r : ℕ} (R_vec : Fin r → ℝ) (n : ℕ)
    (θ : ∀ j : Fin r, Fin (pamCard (R_vec j) n)) : Fin r → ℝ := fun j ↦ pamPoint (R_vec j) n (θ j)

/-- Entrywise evaluation of `pamVector`. -/
@[simp, grind =]
theorem pamVector_apply {r : ℕ} (R_vec : Fin r → ℝ) (n : ℕ)
    (θ : ∀ j : Fin r, Fin (pamCard (R_vec j) n)) (j : Fin r) :
    pamVector R_vec n θ j = pamPoint (R_vec j) n (θ j) := rfl

/-- Rate allocation across active modes: given $\rho_j > 1$ and $R < \sum_j \log \rho_j$, there
exist $0 \le R_j < \log \rho_j$ with $\sum_j R_j = \max(R, 0) \ge R$. -/
theorem exists_rate_allocation {r : ℕ} {ρ : Fin r → ℝ} (hρ : ∀ j : Fin r, 1 < ρ j)
    {R : ℝ} (hR : R < ∑ j : Fin r, Real.log (ρ j)) :
    ∃ R_vec : Fin r → ℝ, (∀ j : Fin r, 0 ≤ R_vec j ∧ R_vec j < Real.log (ρ j)) ∧
      ∑ j : Fin r, R_vec j = max R 0 ∧ R ≤ ∑ j : Fin r, R_vec j := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp at hR; exact ⟨Fin.elim0, fun j ↦ j.elim0, by simp [max_eq_right hR.le], by simp [hR.le]⟩
  · have : Nonempty (Fin r) := Fin.pos_iff_nonempty.mp hr
    set C := ∑ j : Fin r, Real.log (ρ j); set R₀ := max R 0
    have hlog_pos : ∀ j : Fin r, 0 < Real.log (ρ j) := fun j ↦ Real.log_pos (hρ j)
    have hC_pos : 0 < C := Finset.sum_pos (fun j _ ↦ hlog_pos j) Finset.univ_nonempty
    have hα_lt := (div_lt_one hC_pos).mpr (max_lt hR hC_pos)
    have hsum : ∑ j : Fin r, (R₀ / C) * Real.log (ρ j) = R₀ :=
      (Finset.mul_sum _ _ _).symm.trans (div_mul_cancel₀ R₀ hC_pos.ne')
    refine ⟨fun j ↦ (R₀ / C) * Real.log (ρ j),
      fun j ↦ ⟨mul_nonneg (div_nonneg (le_max_right R 0) hC_pos.le) (hlog_pos j).le,
        by nlinarith [hlog_pos j]⟩, hsum, by rw [hsum]; exact le_max_left R 0⟩

/-! ### Section 2: Embedding phase dynamics and message embedding -/

section EmbeddingDefs

variable {d : ℕ} (F : Matrix (Fin d) (Fin d) ℝ) (H : Matrix (Fin 1) (Fin d) ℝ)
  (Kp : Matrix (Fin d) (Fin 1) ℝ)

/-- Embedding matrix $C = [(F - K_p H)^{d-1} K_p \ \cdots \ K_p] \in \mathbb{R}^{d \times d}$. -/
def embeddingControlMatrix : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ ((F - Kp * H) ^ (d - 1 - (j : ℕ)) * Kp) i 0

/-- Entrywise evaluation of `embeddingControlMatrix`. -/
@[simp, grind =]
theorem embeddingControlMatrix_apply (i j : Fin d) :
    embeddingControlMatrix F H Kp i j = ((F - Kp * H) ^ (d - 1 - (j : ℕ)) * Kp) i 0 := rfl

/-- Decoder state update during the embedding phase:
$\hat{\hat{s}}_{i+1} = F\hat{\hat{s}}_i + K_p(y_i - H\hat{\hat{s}}_i)$. -/
def embeddingDecoderStep (shathat : Fin d → ℝ) (y : ℝ) : Fin d → ℝ :=
  decoderEstimateStep F H Kp shathat y

/-- Definitional formula for `embeddingDecoderStep`. -/
theorem embeddingDecoderStep_def (shathat : Fin d → ℝ) (y : ℝ) :
    embeddingDecoderStep F H Kp shathat y = decoderEstimateStep F H Kp shathat y := rfl

/-- One-step embedding mismatch recursion $\Delta_{i+1} = (F - K_p H)\Delta_i - K_p x_i$. -/
def embeddingMismatchStep (Δ : Fin d → ℝ) (x : ℝ) : Fin d → ℝ :=
  ((F - Kp * H) *ᵥ Δ) - (Kp *ᵥ fun _ ↦ x)

/-- Definitional formula for `embeddingMismatchStep`. -/
theorem embeddingMismatchStep_def (Δ : Fin d → ℝ) (x : ℝ) :
    embeddingMismatchStep F H Kp Δ x = ((F - Kp * H) *ᵥ Δ) - (Kp *ᵥ fun _ ↦ x) := rfl

/-- Iterated embedding mismatch sequence $\Delta_k$ initialized at $\Delta_0 = 0$. -/
def embeddingMismatchSeq (x_vec : Fin d → ℝ) : ℕ → Fin d → ℝ
  | 0 => 0
  | k + 1 => embeddingMismatchStep F H Kp (embeddingMismatchSeq x_vec k)
      (if hk : k < d then x_vec ⟨k, hk⟩ else 0)

/-- Initial condition of `embeddingMismatchSeq`. -/
@[simp, grind =]
theorem embeddingMismatchSeq_zero (x_vec : Fin d → ℝ) :
    embeddingMismatchSeq F H Kp x_vec 0 = 0 := rfl

/-- One-step recursion of `embeddingMismatchSeq`. -/
@[simp, grind =]
theorem embeddingMismatchSeq_succ (x_vec : Fin d → ℝ) (k : ℕ) :
    embeddingMismatchSeq F H Kp x_vec (k + 1) = embeddingMismatchStep F H Kp
      (embeddingMismatchSeq F H Kp x_vec k) (if hk : k < d then x_vec ⟨k, hk⟩ else 0) := rfl

/-- Connection between `observerState`, `embeddingDecoderStep`, and `embeddingMismatchStep`. -/
theorem observerState_sub_embeddingDecoderStep (s₁ : Fin d → ℝ) (e : ℕ → ℝ)
    (shathat : Fin d → ℝ) (x : ℝ) (i : ℕ) :
    let shat := observerState F Kp s₁ e i; let z := observerOutput F H Kp s₁ e i
    let y := channelOutput x z
    observerState F Kp s₁ e (i + 1) - embeddingDecoderStep F H Kp shathat y =
      embeddingMismatchStep F H Kp (shat - shathat) x := by
  intro shat z y
  have h1 : y - (H *ᵥ shathat) 0 = x + (H *ᵥ (shat - shathat)) 0 + e i := by
    dsimp only [y, z, shat]; rw [channelOutput_def, observerOutput_def, mulVec_sub, Pi.sub_apply]
    ring
  rw [observerState_succ, embeddingDecoderStep, decoderEstimateStep_def, embeddingMismatchStep,
    h1]; dsimp only [shat]; ext j
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_mulVec, mulVec,
    dotProduct, Matrix.mul_apply, Fin.sum_univ_one]
  ring_nf; rw [Finset.mul_sum]; simp only [mul_sub, Finset.sum_sub_distrib, mul_assoc]; ring

/-- Closed-form sum expansion of `embeddingMismatchSeq` at step $k \le d$. -/
theorem embeddingMismatchSeq_eq_sum (x_vec : Fin d → ℝ) {k : ℕ} (hk : k ≤ d) :
    embeddingMismatchSeq F H Kp x_vec k = -∑ m ∈ Finset.range k,
      (if hm : m < d then x_vec ⟨m, hm⟩ else 0) •
        (((F - Kp * H) ^ (k - 1 - m) * Kp) *ᵥ fun _ ↦ 1) := by
  induction k with | zero => simp | succ k ih =>
    have hkd : k < d := hk
    rw [embeddingMismatchSeq_succ, embeddingMismatchStep, ih hkd.le, mulVec_neg,
      mulVec_sum (F - Kp * H) (Finset.range k), sub_eq_add_neg, ← neg_add, Finset.sum_range_succ]
    simp only [hkd, ↓reduceDIte, Nat.add_sub_cancel, Nat.sub_self, pow_zero, Matrix.one_mul]
    congr 2
    · refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hmk : m < k := Finset.mem_range.mp hm; have hmd : m < d := hmk.trans hkd
      simp only [hmd, ↓reduceDIte, mulVec_smul, mulVec_mulVec, ← Matrix.mul_assoc, ← pow_succ',
        show k - 1 - m + 1 = k - m by omega]
    · rw [show (fun _ : Fin 1 ↦ x_vec ⟨k, hkd⟩) = x_vec ⟨k, hkd⟩ • fun _ ↦ 1 by ext; simp,
        mulVec_smul]

/-- At step $d$, the embedding mismatch satisfies $\Delta_{d+1} = -C x^d$. -/
theorem embeddingMismatchSeq_card_eq (x_vec : Fin d → ℝ) :
    embeddingMismatchSeq F H Kp x_vec d = -(embeddingControlMatrix F H Kp *ᵥ x_vec) := by
  rw [embeddingMismatchSeq_eq_sum F H Kp x_vec le_rfl]; congr 1; ext i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct,
    embeddingControlMatrix_apply, Fin.sum_univ_one, mul_one]
  refine Finset.sum_bij (fun m hm ↦ (⟨m, Finset.mem_range.mp hm⟩ : Fin d))
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.mk.inj h)
    (fun j _ ↦ ⟨j.1, Finset.mem_range.mpr j.2, rfl⟩) fun m hm ↦ ?_
  have hmd : m < d := Finset.mem_range.mp hm; simp only [hmd, ↓reduceDIte]; ring

/-- Message-embedding input vector $x^d = -C^\dagger W \mathbf{a}(\theta) \in \mathbb{R}^d$. -/
noncomputable def embeddingInput {r : ℕ} (W : Matrix (Fin d) (Fin r) ℝ) (a : Fin r → ℝ) :
    Fin d → ℝ := -((embeddingControlMatrix F H Kp).pinv *ᵥ (W *ᵥ a))

/-- Definitional formula for `embeddingInput`. -/
theorem embeddingInput_def {r : ℕ} (W : Matrix (Fin d) (Fin r) ℝ) (a : Fin r → ℝ) :
    embeddingInput F H Kp W a = -((embeddingControlMatrix F H Kp).pinv *ᵥ (W *ᵥ a)) := rfl

end EmbeddingDefs

/-! ### Section 3: Frobenius norm, spectral scaling, and embedding theorem -/

/-- Frobenius-norm operator bound $\|M x\|_2 \le \|M\|_F \|x\|_2$ on finite-dimensional vectors. -/
theorem frobenius_mulVec_le {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℝ) (x : n → ℝ) : ‖WithLp.toLp 2 (M *ᵥ x)‖ ≤ ‖M‖ * ‖WithLp.toLp 2 x‖ := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [EuclideanSpace.norm_sq_eq, mul_pow, Matrix.frobenius_norm_def, ← Real.rpow_natCast,
    ← Real.rpow_mul (by positivity), show (1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = 1 by norm_num,
    Real.rpow_one, EuclideanSpace.norm_sq_eq, Finset.sum_mul]
  simp only [Real.norm_eq_abs, sq_abs]; exact Finset.sum_le_sum fun i _ ↦ by
    simpa [mulVec, dotProduct, sq_abs] using
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ M i j) x

/-- Scaling a matrix with complex spectral radius $\le q$ by $c^{-1}$ for $c > q > 0$ yields a
Schur-stable matrix. -/
theorem spectralRadius_smul_lt_one_of_le {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} {q : ℝ}
    (hq_pos : 0 < q) (hspec : spectralRadius ℂ (A.map Complex.ofRealHom) ≤ ENNReal.ofReal q)
    {c : ℝ} (hc_gt : q < c) : (c⁻¹ • A).IsSchurStable := by
  have hc_pos : 0 < c := hq_pos.trans hc_gt
  rw [Matrix.isSchurStable_iff_forall_mem_spectrum_norm_lt_one]; intro ν hν; by_cases hν0 : ν = 0
  · simp [hν0]
  · have hμ_mem : (c : ℂ) * ν ∈ spectrum ℂ (A.map Complex.ofRealHom) := by
      rw [spectrum.mem_iff] at hν ⊢; intro hunit; apply hν
      have hrel : algebraMap ℂ (Matrix (Fin d) (Fin d) ℂ) ν - (c⁻¹ • A).map Complex.ofRealHom =
          algebraMap ℂ (Matrix (Fin d) (Fin d) ℂ) ((c⁻¹ : ℝ) : ℂ) *
            (algebraMap ℂ (Matrix (Fin d) (Fin d) ℂ) ((c : ℂ) * ν) - A.map Complex.ofRealHom) := by
        ext i j; simp only [Matrix.sub_apply, Matrix.algebraMap_eq_diagonal, Matrix.diagonal_apply,
          Matrix.map_apply, Matrix.smul_apply, Complex.ofRealHom_eq_coe, Complex.ofReal_inv,
          Complex.ofReal_mul, smul_eq_mul, Matrix.diagonal_mul]
        split_ifs <;>
          simp [mul_sub, ← mul_assoc, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hc_pos.ne')]
      exact hrel ▸ ((Ne.isUnit (Complex.ofReal_ne_zero.mpr (inv_ne_zero hc_pos.ne'))).map _).mul
        hunit
    have hμ_le := ((le_iSup₂ (f := fun (z : ℂ) (_ : z ∈ spectrum ℂ (A.map Complex.ofRealHom)) ↦
      (‖z‖₊ : ℝ≥0∞)) ((c : ℂ) * ν) hμ_mem).trans_eq
      (spectralRadius_eq_of_unital _).symm).trans hspec
    have hμ_real : c * ‖ν‖ ≤ q := by
      have h1 : ‖(c : ℂ) * ν‖ ≤ q := NNReal.coe_le_coe.mp (ENNReal.coe_le_coe.mp
        (hμ_le.trans_eq (ENNReal.ofReal_eq_coe_nnreal hq_pos.le)))
      rwa [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc_pos.le] at h1
    calc ‖ν‖ = c⁻¹ * (c * ‖ν‖) := by field_simp [hc_pos.ne']
      _ ≤ c⁻¹ * q := mul_le_mul_of_nonneg_left hμ_real (inv_nonneg.mpr hc_pos.le)
      _ < c⁻¹ * c := mul_lt_mul_of_pos_left hc_gt (inv_pos.mpr hc_pos)
      _ = 1 := inv_mul_cancel₀ hc_pos.ne'

/-- If $c^{-1} A$ is Schur stable with $c > 0$, then $\|A^k\|_F \le M c^k$ for a uniform constant
$M \ge 1$. -/
theorem frobenius_norm_pow_le_of_smul_schurStable {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    {c : ℝ} (hc_pos : 0 < c) (hschur : (c⁻¹ • A).IsSchurStable) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ k : ℕ, ‖A ^ k‖ ≤ M * c ^ k := by
  obtain ⟨M₀, hM₀⟩ := (Metric.isBounded_range_of_tendsto _
    (Matrix.isSchurStable_iff.mp hschur)).subset_closedBall 0
  refine ⟨max M₀ 1, le_max_right M₀ 1, fun k ↦ ?_⟩
  have hk := hM₀ (Set.mem_range_self k); rw [Metric.mem_closedBall, dist_zero_right] at hk
  rw [show A ^ k = (c ^ k) • ((c⁻¹ • A) ^ k) by
      rw [smul_pow, smul_smul, ← mul_pow, mul_inv_cancel₀ hc_pos.ne', one_pow, one_smul],
    norm_smul, Real.norm_of_nonneg (pow_nonneg hc_pos.le k), mul_comm]
  exact mul_le_mul_of_nonneg_right (hk.trans (le_max_left M₀ 1)) (pow_nonneg hc_pos.le k)

/-- Polynomial-exponential sequence $(k + 1)^p q^k \to 0$ when $0 \le q < 1$. -/
theorem tendsto_poly_mul_pow_zero (p : ℕ) {q : ℝ} (hq_nn : 0 ≤ q) (hq_lt : q < 1) :
    Tendsto (fun k : ℕ ↦ ((k + 1 : ℝ) ^ p) * q ^ k) atTop (𝓝 0) := by
  by_cases hq0 : q = 0
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk; simp [hq0, zero_pow (by omega : k ≠ 0)]
  · have h1 := ((tendsto_pow_const_mul_const_pow_of_lt_one p hq_nn hq_lt).comp
      (tendsto_add_atTop_nat 1)).div_const q
    rw [zero_div] at h1; refine h1.congr fun k ↦ ?_; dsimp only [Function.comp_def]
    push_cast; rw [pow_succ, ← mul_assoc, mul_div_cancel_right₀ _ hq0]

private lemma frobenius_norm_le_of_row_norm_le {r : ℕ} (hr : 0 < r) (M : Matrix (Fin r) (Fin r) ℝ)
    {B : ℝ} (hB : 0 ≤ B) (hrow : ∀ i : Fin r, ‖WithLp.toLp 2 (M i)‖ ≤ B) : ‖M‖ ≤ (r : ℝ) * B := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [Matrix.frobenius_norm_def, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
    show (1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
  refine (Finset.sum_le_card_nsmul _ _ (B ^ 2) fun i _ ↦ ?_).trans (by
    simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    nlinarith [show (1 : ℝ) ≤ (r : ℝ) by exact_mod_cast hr, sq_nonneg B])
  rw [show ∑ j : Fin r, ‖M i j‖ ^ (2 : ℝ) = ‖WithLp.toLp 2 (M i)‖ ^ 2 by
    rw [EuclideanSpace.norm_sq_eq]; simp]
  exact sq_le_sq.mpr (by rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hB]; exact hrow i)

private lemma matrix_eq_zero_of_transpose_mul_self_eq_zero {d r : ℕ}
    {X : Matrix (Fin d) (Fin r) ℝ} (hX : Xᵀ * X = 0) : X = 0 := by
  ext i j; have hdiag : (Xᵀ * X) j j = 0 := congrFun (congrFun hX j) j
  simp only [Matrix.mul_apply, transpose_apply, ← sq] at hdiag
  exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦ sq_nonneg (X a j)).mp
    hdiag i (Finset.mem_univ i))

private lemma norm_inv_pow_conj_le {r : ℕ} (hr : 0 < r) (T J J₀ : Matrix (Fin r) (Fin r) ℝ)
    {ρ : Fin r → ℝ} {ρ_min c_J : ℝ} (hρ_min_pos : 0 < ρ_min)
    (hρ_min_le : ∀ i : Fin r, ρ_min ≤ ρ i) (hc_pos : 0 < c_J)
    (hJinv_pow : ∀ k : ℕ, J⁻¹ ^ k = T * (J₀⁻¹ ^ k) * T⁻¹)
    (hJ₀_col : ∀ (k : ℕ) (i : Fin r),
      ‖WithLp.toLp 2 ((J₀⁻¹ ^ k) i)‖ ≤ c_J * ((k + 1 : ℝ) ^ (r - 1)) * (ρ i)⁻¹ ^ k) (k : ℕ) :
    ‖J⁻¹ ^ k‖ ≤ ‖T‖ * ‖T⁻¹‖ * ((r : ℝ) * (c_J * ((k + 1 : ℝ) ^ (r - 1)) * ρ_min⁻¹ ^ k)) := by
  have hpoly : 0 ≤ c_J * ((k + 1 : ℝ) ^ (r - 1)) := mul_nonneg hc_pos.le (by positivity)
  have hrow : ∀ i : Fin r,
      ‖WithLp.toLp 2 ((J₀⁻¹ ^ k) i)‖ ≤ c_J * ((k + 1 : ℝ) ^ (r - 1)) * ρ_min⁻¹ ^ k := fun i ↦
    (hJ₀_col k i).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (inv_nonneg.mpr (hρ_min_pos.trans_le (hρ_min_le i)).le)
        (inv_anti₀ hρ_min_pos (hρ_min_le i)) k) hpoly)
  rw [hJinv_pow k]; refine ((frobenius_norm_mul _ _).trans
    (mul_le_mul_of_nonneg_right (frobenius_norm_mul _ _) (norm_nonneg _))).trans ?_
  rw [mul_right_comm ‖T‖ _ ‖T⁻¹‖]
  exact mul_le_mul_of_nonneg_left (frobenius_norm_le_of_row_norm_le hr _ (by positivity) hrow)
    (by positivity)

/-- Under a maximal positive-semidefinite filtering DARE solution $\Sigma^*$ (so
$\rho(F - K_p H) \le 1$) and an antistable modal factor $(W, J)$ satisfying $F_p W = W J$, the
embedding inputs $x^d = -C^\dagger W \mathbf{a}$ produce $\Delta_{d+1} = W \mathbf{a}$. -/
theorem embedding_mismatch_eq {d q r : ℕ} {F : Matrix (Fin d) (Fin d) ℝ}
    {G : Matrix (Fin d) (Fin q) ℝ} {H : Matrix (Fin 1) (Fin d) ℝ} {U : Matrix (Fin q) (Fin q) ℝ}
    {L : Matrix (Fin q) (Fin 1) ℝ} {R_noise : ℝ} {Sigma_star : Matrix (Fin d) (Fin d) ℝ}
    {Γ : Matrix (Fin 1) (Fin d) ℝ} {Sigmahat : Matrix (Fin d) (Fin d) ℝ}
    {W : Matrix (Fin d) (Fin r) ℝ} {J : Matrix (Fin r) (Fin r) ℝ}
    (hF : F.IsSchurStable) (hcov : (noiseCovMatrix U L R_noise).PosSemidef)
    (hR_noise : 0 < R_noise) (hmax : IsMaximalFilteringDARE F G H U L R_noise Sigma_star)
    (hFpW : activeClosedLoopFp F H (kalmanGainP F G H L R_noise Sigma_star) Γ Sigmahat * W = W * J)
    (hJ_unit : IsUnit J) (hJ_anti : ∀ μ ∈ spectrum ℂ (J.map Complex.ofRealHom), 1 < ‖μ‖)
    (a : Fin r → ℝ) :
    let Kp := kalmanGainP F G H L R_noise Sigma_star
    embeddingMismatchSeq F H Kp (embeddingInput F H Kp W a) d = W *ᵥ a := by
  intro Kp; set F₀ := F - Kp * H; set Fp := activeClosedLoopFp F H Kp Γ Sigmahat
  set C := embeddingControlMatrix F H Kp
  have hker_all : ∀ v : Fin d → ℝ, Cᵀ *ᵥ v = 0 →
      ∀ k : ℕ, ((F₀ ^ k * Kp) *ᵥ fun _ : Fin 1 ↦ (1 : ℝ)) ⬝ᵥ v = 0 := fun v hv k ↦ by
    refine Submodule.span_induction
      (p := fun M _ ↦ ((M * Kp) *ᵥ fun _ : Fin 1 ↦ (1 : ℝ)) ⬝ᵥ v = 0)
      (fun _ hx ↦ ?_) (by simp)
      (fun _ _ _ _ h₁ h₂ ↦ by rw [Matrix.add_mul, add_mulVec, add_dotProduct, h₁, h₂, add_zero])
      (fun c _ _ hM ↦ by rw [Matrix.smul_mul, smul_mulVec, smul_dotProduct, hM, smul_zero])
      (Matrix.pow_mem_span_range_card F₀ k)
    rcases hx with ⟨m, hm, rfl⟩; have hmd : m < d := by simpa using hm
    let j : Fin d := ⟨d - 1 - m, by omega⟩
    rw [show ((F₀ ^ m * Kp) *ᵥ fun _ : Fin 1 ↦ (1 : ℝ)) = C *ᵥ Pi.single j (1 : ℝ) by
          ext i; simp only [C, F₀, mulVec, dotProduct, embeddingControlMatrix_apply, j,
            Pi.single_apply, Fin.sum_univ_one, mul_one, mul_ite, mul_zero, Finset.sum_ite_eq',
            Finset.mem_univ, ↓reduceIte, show d - 1 - (d - 1 - m) = m by omega],
        dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, hv, zero_dotProduct]
  have hFp_eq_F₀ : ∀ v : Fin d → ℝ, Cᵀ *ᵥ v = 0 → ∀ k : ℕ, (Fpᵀ ^ k) *ᵥ v = (F₀ᵀ ^ k) *ᵥ v := by
    intro v hv k; have hKp_ann : ∀ m : ℕ, Kpᵀ *ᵥ ((F₀ᵀ ^ m) *ᵥ v) = 0 := fun m ↦ by
      ext idx; rw [Fin.eq_zero idx, Pi.zero_apply, ← hker_all v hv m, ← transpose_pow]
      simp only [mulVec, dotProduct, Matrix.mul_apply, transpose_apply, Fin.sum_univ_one, mul_one,
        Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
    have hFp_tr : Fpᵀ = F₀ᵀ - (Γ * Sigmahat.hermitianPseudoInverse)ᵀ * Kpᵀ := by
      rw [show Fp = F₀ - Kp * (Γ * Sigmahat.hermitianPseudoInverse) by
        dsimp only [Fp, F₀]; rw [activeClosedLoopFp_def, activeFeedbackH_def, Matrix.mul_add]; abel,
        transpose_sub, transpose_mul]
    induction k with | zero => simp | succ k ih =>
      rw [pow_succ', ← mulVec_mulVec, ih, hFp_tr, sub_mulVec, ← mulVec_mulVec, hKp_ann k,
        mulVec_zero, sub_zero, mulVec_mulVec, ← pow_succ']
  have hkerW : ∀ v : Fin d → ℝ, Cᵀ *ᵥ v = 0 → Wᵀ *ᵥ v = 0 := by
    intro v hv; by_cases hr : r = 0
    · ext j; exact (hr ▸ j).elim0
    · obtain ⟨T, J₀, ρ, hT_unit, hJ_eq, hρ_gt, _, c_J, hc_pos, hJ₀_col⟩ :=
        exists_real_modal_decomp hJ_anti
      have : Nonempty (Fin r) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hr)
      set ρ_min := Finset.univ.inf' Finset.univ_nonempty ρ
      have hρ_min_gt : 1 < ρ_min := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun j _ ↦ hρ_gt j
      have hρ_min_pos : 0 < ρ_min := zero_lt_one.trans hρ_min_gt
      set c_scale := (1 + ρ_min) / 2; have hc1 : 1 < c_scale := by dsimp only [c_scale]; linarith
      obtain ⟨M_B, _, hF₀_pow_norm⟩ := frobenius_norm_pow_le_of_smul_schurStable
        (zero_lt_one.trans hc1) (spectralRadius_smul_lt_one_of_le zero_lt_one
          (by simpa only [ENNReal.ofReal_one] using
            spectralRadius_le_one_of_isMaximalFilteringDARE hF hcov hR_noise hmax) hc1)
      have hT_det := (Matrix.isUnit_iff_isUnit_det T).mp hT_unit
      have hJ_det := (Matrix.isUnit_iff_isUnit_det J).mp hJ_unit
      have hJ₀_det := (Matrix.isUnit_iff_isUnit_det J₀).mp (by
        rw [hJ_eq] at hJ_unit; exact isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_left hJ_unit))
      have hJinv_eq : J⁻¹ = T * J₀⁻¹ * T⁻¹ := Matrix.inv_eq_right_inv (by
        rw [hJ_eq]; simp only [Matrix.mul_assoc, ← Matrix.mul_assoc T⁻¹ T,
          nonsing_inv_mul T hT_det, Matrix.one_mul, ← Matrix.mul_assoc J₀ J₀⁻¹,
          mul_nonsing_inv J₀ hJ₀_det, mul_nonsing_inv T hT_det])
      have hJinv_pow : ∀ k : ℕ, J⁻¹ ^ k = T * (J₀⁻¹ ^ k) * T⁻¹ := fun k ↦ by
        induction k with | zero => simp [mul_nonsing_inv T hT_det] | succ k ih =>
          rw [pow_succ', ih, hJinv_eq]; simp only [Matrix.mul_assoc, ← Matrix.mul_assoc T⁻¹ T,
            nonsing_inv_mul T hT_det, Matrix.one_mul, ← Matrix.mul_assoc J₀⁻¹, ← pow_succ']
      set q := c_scale * ρ_min⁻¹; have hq_lt : q < 1 := by
        dsimp only [q, c_scale]; rw [← div_eq_mul_inv, div_lt_one hρ_min_pos]; linarith
      set K_const := ‖T‖ * ‖T⁻¹‖ * (r : ℝ) * c_J * ‖Wᵀ‖ * M_B * ‖WithLp.toLp 2 v‖
      have hJpow_inv : ∀ k : ℕ, Jᵀ⁻¹ ^ k * Jᵀ ^ k = 1 := fun k ↦ by
        induction k with | zero => simp | succ k ih =>
          rw [pow_succ, pow_succ']; simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Jᵀ⁻¹ Jᵀ,
            nonsing_inv_mul Jᵀ (by rwa [det_transpose]), Matrix.one_mul, ih]
      have hJinv_norm := norm_inv_pow_conj_le (Nat.pos_of_ne_zero hr) T J J₀ hρ_min_pos
        (fun i ↦ Finset.inf'_le ρ (Finset.mem_univ i)) hc_pos hJinv_pow hJ₀_col
      have hnorm_le : ∀ k : ℕ,
          ‖WithLp.toLp 2 (Wᵀ *ᵥ v)‖ ≤ K_const * (((k + 1 : ℝ) ^ (r - 1)) * q ^ k) := fun k ↦ by
        have hFpW_pow : Fp ^ k * W = W * J ^ k := by
          induction k with | zero => simp | succ k ih =>
            rw [pow_succ', Matrix.mul_assoc, ih, ← Matrix.mul_assoc, hFpW, Matrix.mul_assoc,
              ← pow_succ']
        have htr := congrArg Matrix.transpose hFpW_pow
        simp only [transpose_mul, transpose_pow] at htr
        have h_id : Wᵀ *ᵥ v = (Jᵀ⁻¹ ^ k) *ᵥ (Wᵀ *ᵥ ((F₀ᵀ ^ k) *ᵥ v)) := by
          calc Wᵀ *ᵥ v = (Jᵀ⁻¹ ^ k * Jᵀ ^ k) *ᵥ (Wᵀ *ᵥ v) := by rw [hJpow_inv k, one_mulVec]
            _ = (Jᵀ⁻¹ ^ k) *ᵥ ((Jᵀ ^ k * Wᵀ) *ᵥ v) := by
              rw [mulVec_mulVec, Matrix.mul_assoc, ← mulVec_mulVec]
            _ = (Jᵀ⁻¹ ^ k) *ᵥ ((Wᵀ * Fpᵀ ^ k) *ᵥ v) := by rw [htr]
            _ = (Jᵀ⁻¹ ^ k) *ᵥ (Wᵀ *ᵥ ((Fpᵀ ^ k) *ᵥ v)) := by rw [← mulVec_mulVec]
            _ = (Jᵀ⁻¹ ^ k) *ᵥ (Wᵀ *ᵥ ((F₀ᵀ ^ k) *ᵥ v)) := by rw [hFp_eq_F₀ v hv k]
        rw [h_id]
        have h3 := (frobenius_mulVec_le (Jᵀ⁻¹ ^ k) _).trans (mul_le_mul_of_nonneg_left
          ((frobenius_mulVec_le Wᵀ _).trans (mul_le_mul_of_nonneg_left
            (frobenius_mulVec_le (F₀ᵀ ^ k) v) (norm_nonneg _))) (norm_nonneg _))
        rw [← transpose_nonsing_inv, ← transpose_pow, ← transpose_pow] at h3 ⊢
        rw [frobenius_norm_transpose (J⁻¹ ^ k), frobenius_norm_transpose (F₀ ^ k)] at h3
        have h_alg :
            (‖T‖ * ‖T⁻¹‖ * ((r : ℝ) * (c_J * ((k + 1 : ℝ) ^ (r - 1)) * ρ_min⁻¹ ^ k))) *
              (‖Wᵀ‖ * (M_B * c_scale ^ k * ‖WithLp.toLp 2 v‖)) =
            K_const * (((k + 1 : ℝ) ^ (r - 1)) * q ^ k) := by
          dsimp only [K_const, q]; rw [mul_pow]; ring
        exact h3.trans ((mul_le_mul (hJinv_norm k) (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (hF₀_pow_norm k) (norm_nonneg _)) (norm_nonneg _))
          (by positivity) (by positivity)).trans_eq h_alg)
      exact congrArg WithLp.ofLp (norm_eq_zero.mp (le_antisymm (ge_of_tendsto (by
        simpa only [mul_zero] using
          (tendsto_poly_mul_pow_zero (r - 1) (by positivity) hq_lt).const_mul K_const)
        (Eventually.of_forall hnorm_le)) (norm_nonneg _)))
  let P_orth : Matrix (Fin d) (Fin d) ℝ := 1 - C * C.pinv
  have hP_symm : P_orthᵀ = P_orth := by
    rw [transpose_sub, transpose_one, (Matrix.isHermitian_mul_pinv C).isSymm.eq]
  have hPC : P_orth * C = 0 := by
    dsimp only [P_orth]; rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_pinv_mul_self C, sub_self]
  have hCtP : Cᵀ * P_orth = 0 := by
    simpa only [transpose_mul, hP_symm, transpose_zero] using congrArg Matrix.transpose hPC
  have hPW0 := matrix_eq_zero_of_transpose_mul_self_eq_zero (X := P_orth * W) (by
    rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc P_orthᵀ, hP_symm,
      show P_orth * P_orth = P_orth by
        dsimp only [P_orth]; simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul,
          Matrix.mul_one, ← Matrix.mul_assoc, Matrix.mul_pinv_mul_self]; abel]
    ext j₁ j₂; refine congrFun (hkerW _ ?_) j₁
    rw [show Cᵀ *ᵥ (fun i ↦ (P_orth * W) i j₂) = ((Cᵀ * P_orth) * W) *ᵥ Pi.single j₂ (1 : ℝ) by
          ext i; simp only [mulVec, dotProduct, Matrix.mul_apply, transpose_apply, Pi.single_apply,
            mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
            Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring,
      hCtP, Matrix.zero_mul, zero_mulVec])
  dsimp only [P_orth] at hPW0; rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at hPW0
  rw [embeddingMismatchSeq_card_eq, embeddingInput, mulVec_neg, neg_neg, mulVec_mulVec,
    mulVec_mulVec, hPW0.symm]

end Papers.arxiv_2609_12069
