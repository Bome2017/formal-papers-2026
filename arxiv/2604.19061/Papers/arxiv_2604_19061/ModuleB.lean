module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tadashi Wadayama, Takumi Takahashi,
   "Three-Module SC-VAMP for LDPC-Coded Nonlinear Channels", arXiv:2604.19061 (v1),
   https://arxiv.org/abs/2604.19061v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Papers.arxiv_2604_19061.ChannelModel
public import Papers.arxiv_2604_19061.ScoreTweedieOnsager

import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FinCases

/-!
# Module B: LDPC Belief-Propagation Prior/Denoiser Module

Formalization of Module B (the LDPC belief-propagation prior/denoiser module), BPSK input LLR
conversion, log-domain sum-product belief propagation on the LDPC Tanner graph, exact single-parity-
check marginalization, the uncoded ($H_p = 0$) divergence-variance identity versus exact MMSE
codeword denoising, Onsager-corrected and clipped extrinsic outputs, and comparison against LLR
subtraction in turbo equalization for `arXiv:2604.19061v1` ("Three-Module SC-VAMP for LDPC-Coded
Nonlinear Channels" by Tadashi Wadayama and Takumi Takahashi).

## Main declarations

- **BPSK Input LLRs and Posterior Moments (Eq. 23)**: `bpskInputLLR`,
  `log_gaussianPDFReal_bpsk_ratio`, `bpskPostMeanFromLLR`, `tanh_half_eq_exp_ratio`,
  `abs_bpskPostMeanFromLLR_lt_one`, `sq_bpskPostMeanFromLLR_lt_one`, `moduleBPostVar`,
  `moduleBPostVar_pos`, `moduleBPostVar_le_one`.
- **Tanner Graph and Log-Domain Sum-Product BP**: `tannerGraph`, `tannerGraph_adj_inl_inr`,
  `tannerGraph_isColorable`, `BPMessages`, `bpInit`, `bpCheckUpdate`, `bpVarUpdate`, `bpStep`,
  `bpRun`, `bpPosteriorLLR`, `abs_bpCheckProd_lt_one`, `tanh_half_bpCheckUpdate_eq`.
- **Single-Parity-Check Exactness, Uncoded Limit, and Exact MMSE Denoiser**:
  `singleParityCheck_bp_exact`, `bpPosteriorLLR_zero_matrix`, `moduleBPostMean_zero_matrix`,
  `avg_deriv_moduleBPostMean_zero_matrix`, `exactCodePostMean`, `exactCodePostVar`,
  `exactCodePostVar_eq_moduleBPostVar`, `avg_deriv_exactCodePostMean_eq_div`.
- **Module B Extrinsic Interface, Clipping, and LLR Turbo Comparison (Eq. 24)**:
  `moduleBPostMean`, `moduleBAlpha`, `moduleBExtrinsic`, `moduleBExtrinsicClipped`,
  `moduleBExtrinsicClipped_var_pos`, `moduleBPostVar_lt_vxIn_of_one_lt`,
  `moduleBAlpha_lt_one_of_one_lt`, `llrTurboExtrinsicLLR`,
  `llrTurboExtrinsicLLR_eq_sum_checkToVar`.

## Source correspondence

- Section III-B3 (`\label{sec:modB}`, Eq. (23), lines 357--366): `bpskInputLLR`,
  `log_gaussianPDFReal_bpsk_ratio`, `bpskPostMeanFromLLR`, `moduleBPostVar`, `tannerGraph`,
  `BPMessages`, `bpInit`, `bpCheckUpdate`, `bpVarUpdate`, `bpStep`, `bpRun`, `bpPosteriorLLR`.
- Section III-B3 (`\label{sec:modB}`, Eq. (24), lines 367--378): `moduleBPostMean`,
  `moduleBAlpha`, `moduleBExtrinsic`, `moduleBExtrinsicClipped`,
  `moduleBExtrinsicClipped_var_pos`, `moduleBPostVar_lt_vxIn_of_one_lt`,
  `avg_deriv_moduleBPostMean_zero_matrix`, `exactCodePostMean`, `exactCodePostVar`,
  `avg_deriv_exactCodePostMean_eq_div`.
- Section IV-A (`\label{sec:exp_onsager}`, line 395): `llrTurboExtrinsicLLR`,
  `llrTurboExtrinsicLLR_eq_sum_checkToVar`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Real

namespace Papers.arxiv_2604_19061

/-! ### 1. BPSK Input LLRs, Posterior Mean, and Posterior Variance -/

section BpskLlrAndPosterior

/-- BPSK channel log-likelihood ratio `L_i^{in} = 2 r_{x,i}^{in} / v_x^{in}` for Gaussian
pseudo-observation `rxIn` with scalar noise variance `vxIn`. -/
noncomputable def bpskInputLLR {N : ℕ} (rxIn : Fin N → ℝ) (vxIn : ℝ) : Fin N → ℝ :=
  fun i ↦ 2 * rxIn i / vxIn

/-- Unfolding equation for `bpskInputLLR`. -/
@[grind =]
theorem bpskInputLLR_def {N : ℕ} (rxIn : Fin N → ℝ) (vxIn : ℝ) :
    bpskInputLLR rxIn vxIn = fun i ↦ 2 * rxIn i / vxIn :=
  rfl

/-- Coordinate evaluation of `bpskInputLLR`. -/
@[simp, grind =]
theorem bpskInputLLR_apply {N : ℕ} (rxIn : Fin N → ℝ) (vxIn : ℝ) (i : Fin N) :
    bpskInputLLR rxIn vxIn i = 2 * rxIn i / vxIn :=
  rfl

/-- Exact BPSK Gaussian log-likelihood ratio identity:
`log (N(r; +1, vxIn) / N(r; -1, vxIn)) = 2 * r / vxIn` for `0 < vxIn`. -/
theorem log_gaussianPDFReal_bpsk_ratio {vxIn : ℝ} (hvx : 0 < vxIn) (r : ℝ) :
    Real.log (ProbabilityTheory.gaussianPDFReal 1 vxIn.toNNReal r /
      ProbabilityTheory.gaussianPDFReal (-1) vxIn.toNNReal r) = 2 * r / vxIn := by
  rw [ProbabilityTheory.gaussianPDFReal_toNNReal_of_pos hvx 1 r,
    ProbabilityTheory.gaussianPDFReal_toNNReal_of_pos hvx (-1) r]
  have hc : (Real.sqrt (2 * Real.pi * vxIn))⁻¹ ≠ 0 := by positivity
  rw [mul_div_mul_left _ _ hc, ← Real.exp_sub, Real.log_exp]
  field_simp [hvx.ne']
  ring

/-- Coordinatewise BPSK Gaussian log-likelihood ratio representation of `bpskInputLLR`. -/
theorem bpskInputLLR_eq_log_gaussianPDFReal_ratio {N : ℕ} (rxIn : Fin N → ℝ)
    {vxIn : ℝ} (hvx : 0 < vxIn) (i : Fin N) :
    bpskInputLLR rxIn vxIn i =
      Real.log (ProbabilityTheory.gaussianPDFReal 1 vxIn.toNNReal (rxIn i) /
        ProbabilityTheory.gaussianPDFReal (-1) vxIn.toNNReal (rxIn i)) :=
  (log_gaussianPDFReal_bpsk_ratio hvx (rxIn i)).symm

/-- BPSK posterior mean `x̂_{post,i}^B = tanh(L_i^{app} / 2)` from a-posteriori LLRs `lApp`. -/
noncomputable def bpskPostMeanFromLLR {N : ℕ} (lApp : Fin N → ℝ) : Fin N → ℝ :=
  fun i ↦ Real.tanh (lApp i / 2)

/-- Unfolding equation for `bpskPostMeanFromLLR`. -/
@[grind =]
theorem bpskPostMeanFromLLR_def {N : ℕ} (lApp : Fin N → ℝ) :
    bpskPostMeanFromLLR lApp = fun i ↦ Real.tanh (lApp i / 2) :=
  rfl

/-- Coordinate evaluation of `bpskPostMeanFromLLR`. -/
@[simp, grind =]
theorem bpskPostMeanFromLLR_apply {N : ℕ} (lApp : Fin N → ℝ) (i : Fin N) :
    bpskPostMeanFromLLR lApp i = Real.tanh (lApp i / 2) :=
  rfl

/-- Exponential ratio identity for `Real.tanh (L / 2)`. -/
theorem tanh_half_eq_exp_ratio (L : ℝ) :
    Real.tanh (L / 2) =
      (Real.exp (L / 2) - Real.exp (-L / 2)) / (Real.exp (L / 2) + Real.exp (-L / 2)) := by
  rw [Real.tanh_eq, neg_div]

/-- Every coordinate of `bpskPostMeanFromLLR lApp` lies strictly inside `(-1, 1)`. -/
theorem abs_bpskPostMeanFromLLR_lt_one {N : ℕ} (lApp : Fin N → ℝ) (i : Fin N) :
    |bpskPostMeanFromLLR lApp i| < 1 :=
  Real.abs_tanh_lt_one (lApp i / 2)

/-- Every squared coordinate of `bpskPostMeanFromLLR lApp` is strictly less than `1`. -/
theorem sq_bpskPostMeanFromLLR_lt_one {N : ℕ} (lApp : Fin N → ℝ) (i : Fin N) :
    bpskPostMeanFromLLR lApp i ^ 2 < 1 :=
  Real.tanh_sq_lt_one (lApp i / 2)

/-- Module B scalar posterior variance `v_{post}^B = (1 / N) ∑_i (1 - (x̂_{post,i}^B)^2)`. -/
noncomputable def moduleBPostVar {N : ℕ} (xPost : Fin N → ℝ) : ℝ :=
  (∑ i : Fin N, (1 - (xPost i) ^ 2)) / N

/-- Unfolding equation for `moduleBPostVar`. -/
@[grind =]
theorem moduleBPostVar_def {N : ℕ} (xPost : Fin N → ℝ) :
    moduleBPostVar xPost = (∑ i : Fin N, (1 - (xPost i) ^ 2)) / N :=
  rfl

/-- For `0 < N` and any LLR vector `lApp`, `moduleBPostVar (bpskPostMeanFromLLR lApp)` is
strictly positive. -/
theorem moduleBPostVar_pos {N : ℕ} (hN : 0 < N) (lApp : Fin N → ℝ) :
    0 < moduleBPostVar (bpskPostMeanFromLLR lApp) := by
  rw [moduleBPostVar_def]
  refine div_pos (Finset.sum_pos (fun i _ ↦ ?_) ⟨⟨0, hN⟩, Finset.mem_univ _⟩)
    (Nat.cast_pos.mpr hN)
  exact sub_pos.mpr (sq_bpskPostMeanFromLLR_lt_one lApp i)

/-- For `0 < N` and any LLR vector `lApp`, `moduleBPostVar (bpskPostMeanFromLLR lApp) ≤ 1`. -/
theorem moduleBPostVar_le_one {N : ℕ} (hN : 0 < N) (lApp : Fin N → ℝ) :
    moduleBPostVar (bpskPostMeanFromLLR lApp) ≤ 1 := by
  rw [moduleBPostVar_def, div_le_one (Nat.cast_pos.mpr hN)]
  calc
    ∑ i : Fin N, (1 - bpskPostMeanFromLLR lApp i ^ 2)
      ≤ ∑ _i : Fin N, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ sub_le_self 1 (sq_nonneg _)
    _ = N := by simp

end BpskLlrAndPosterior

/-! ### 2. LDPC Tanner Graph and Log-Domain Sum-Product Belief Propagation -/

section TannerGraphAndBP

/-- Bipartite Tanner graph of a binary parity-check code `code : ParityCheckCode J N` on vertex
set `Fin J ⊕ Fin N` (check nodes `Sum.inl j` and variable nodes `Sum.inr i`), with an edge
between `Sum.inl j` and `Sum.inr i` iff `code.parityMatrix j i = 1`. -/
def tannerGraph {J N : ℕ} (code : ParityCheckCode J N) : SimpleGraph (Fin J ⊕ Fin N) where
  Adj u v := match u, v with
    | Sum.inl j, Sum.inr i => code.parityMatrix j i = 1
    | Sum.inr i, Sum.inl j => code.parityMatrix j i = 1
    | _, _ => False
  symm := ⟨fun u v h ↦ by
    rcases u with j | i <;> rcases v with j' | i' <;> exact h⟩
  loopless := ⟨fun u h ↦ by
    rcases u with j | i <;> exact h⟩

/-- Adjacency between check node `Sum.inl j` and variable node `Sum.inr i` in `tannerGraph`. -/
@[simp, grind =]
theorem tannerGraph_adj_inl_inr {J N : ℕ} (code : ParityCheckCode J N) (j : Fin J) (i : Fin N) :
    (tannerGraph code).Adj (Sum.inl j) (Sum.inr i) ↔ code.parityMatrix j i = 1 :=
  Iff.rfl

/-- Adjacency between variable node `Sum.inr i` and check node `Sum.inl j` in `tannerGraph`. -/
@[simp, grind =]
theorem tannerGraph_adj_inr_inl {J N : ℕ} (code : ParityCheckCode J N) (i : Fin N) (j : Fin J) :
    (tannerGraph code).Adj (Sum.inr i) (Sum.inl j) ↔ code.parityMatrix j i = 1 :=
  Iff.rfl

/-- No two check nodes are adjacent in `tannerGraph`. -/
@[simp]
theorem tannerGraph_not_adj_inl_inl {J N : ℕ} (code : ParityCheckCode J N) (j j' : Fin J) :
    ¬ (tannerGraph code).Adj (Sum.inl j) (Sum.inl j') :=
  not_false

/-- No two variable nodes are adjacent in `tannerGraph`. -/
@[simp]
theorem tannerGraph_not_adj_inr_inr {J N : ℕ} (code : ParityCheckCode J N) (i i' : Fin N) :
    ¬ (tannerGraph code).Adj (Sum.inr i) (Sum.inr i') :=
  not_false

/-- Every LDPC Tanner graph is 2-colorable (bipartite between check and variable nodes). -/
theorem tannerGraph_isColorable {J N : ℕ} (code : ParityCheckCode J N) :
    (tannerGraph code).Colorable 2 := by
  refine ⟨SimpleGraph.Coloring.mk (Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)) ?_⟩
  intro u v huv
  rcases u with j | i <;> rcases v with j' | i' <;> simp_all

/-- Log-domain belief-propagation message state on a `J × N` parity-check Tanner graph, storing
variable-to-check messages `varToCheck` and check-to-variable messages `checkToVar`. -/
@[ext]
structure BPMessages (J N : ℕ) where
  /-- Variable-to-check LLR messages `q_{i → j}`. -/
  varToCheck : Fin N → Fin J → ℝ
  /-- Check-to-variable LLR messages `u_{j → i}`. -/
  checkToVar : Fin J → Fin N → ℝ

/-- Initial BP messages from channel input LLRs `lIn`: `q_{i → j}^{(0)} = lIn i` on Tanner graph
edges (`H_{ji} = 1`), and `u_{j → i}^{(0)} = 0`. -/
def bpInit {J N : ℕ} (code : ParityCheckCode J N) (lIn : Fin N → ℝ) : BPMessages J N where
  varToCheck i j := if code.parityMatrix j i = 1 then lIn i else 0
  checkToVar _ _ := 0

/-- Initial variable-to-check message evaluation. -/
@[simp]
theorem bpInit_varToCheck {J N : ℕ} (code : ParityCheckCode J N) (lIn : Fin N → ℝ)
    (i : Fin N) (j : Fin J) :
    (bpInit code lIn).varToCheck i j = if code.parityMatrix j i = 1 then lIn i else 0 :=
  rfl

/-- Initial check-to-variable message evaluation. -/
@[simp]
theorem bpInit_checkToVar {J N : ℕ} (code : ParityCheckCode J N) (lIn : Fin N → ℝ)
    (j : Fin J) (i : Fin N) :
    (bpInit code lIn).checkToVar j i = 0 :=
  rfl

/-- Sum-product check-node update `u_{j → i}` from variable-to-check messages `q`. -/
noncomputable def bpCheckUpdate {J N : ℕ} (code : ParityCheckCode J N)
    (q : Fin N → Fin J → ℝ) (j : Fin J) (i : Fin N) : ℝ :=
  if code.parityMatrix j i = 1 then
    2 * Real.artanh (∏ i' ∈ Finset.univ.erase i,
      if code.parityMatrix j i' = 1 then Real.tanh (q i' j / 2) else 1)
  else 0

/-- Unfolding equation for `bpCheckUpdate`. -/
@[grind =]
theorem bpCheckUpdate_def {J N : ℕ} (code : ParityCheckCode J N)
    (q : Fin N → Fin J → ℝ) (j : Fin J) (i : Fin N) :
    bpCheckUpdate code q j i =
      if code.parityMatrix j i = 1 then
        2 * Real.artanh (∏ i' ∈ Finset.univ.erase i,
          if code.parityMatrix j i' = 1 then Real.tanh (q i' j / 2) else 1)
      else 0 :=
  rfl

/-- Sum-product variable-node update `q_{i → j}` from channel LLRs `lIn` and check-to-variable
messages `u`. -/
def bpVarUpdate {J N : ℕ} (code : ParityCheckCode J N) (lIn : Fin N → ℝ)
    (u : Fin J → Fin N → ℝ) (i : Fin N) (j : Fin J) : ℝ :=
  if code.parityMatrix j i = 1 then
    lIn i + ∑ j' ∈ Finset.univ.erase j, if code.parityMatrix j' i = 1 then u j' i else 0
  else 0

/-- Unfolding equation for `bpVarUpdate`. -/
@[grind =]
theorem bpVarUpdate_def {J N : ℕ} (code : ParityCheckCode J N) (lIn : Fin N → ℝ)
    (u : Fin J → Fin N → ℝ) (i : Fin N) (j : Fin J) :
    bpVarUpdate code lIn u i j =
      if code.parityMatrix j i = 1 then
        lIn i + ∑ j' ∈ Finset.univ.erase j, if code.parityMatrix j' i = 1 then u j' i else 0
      else 0 :=
  rfl

/-- One flooding iteration of log-domain sum-product BP (check update followed by variable
update). -/
noncomputable def bpStep {J N : ℕ} (code : ParityCheckCode J N) (lIn : Fin N → ℝ)
    (msg : BPMessages J N) : BPMessages J N :=
  let uNext : Fin J → Fin N → ℝ := fun j i ↦ bpCheckUpdate code msg.varToCheck j i
  let qNext : Fin N → Fin J → ℝ := fun i j ↦ bpVarUpdate code lIn uNext i j
  ⟨qNext, uNext⟩

/-- Check-to-variable component after one `bpStep`. -/
@[simp]
theorem bpStep_checkToVar {J N : ℕ} (code : ParityCheckCode J N) (lIn : Fin N → ℝ)
    (msg : BPMessages J N) (j : Fin J) (i : Fin N) :
    (bpStep code lIn msg).checkToVar j i = bpCheckUpdate code msg.varToCheck j i :=
  rfl

/-- Variable-to-check component after one `bpStep`. -/
theorem bpStep_varToCheck {J N : ℕ} (code : ParityCheckCode J N) (lIn : Fin N → ℝ)
    (msg : BPMessages J N) (i : Fin N) (j : Fin J) :
    (bpStep code lIn msg).varToCheck i j =
      bpVarUpdate code lIn (fun j' i' ↦ bpCheckUpdate code msg.varToCheck j' i') i j :=
  rfl

/-- Execute `numIter` flooding iterations of log-domain sum-product BP starting from
`bpInit code lIn`. -/
noncomputable def bpRun {J N : ℕ} (code : ParityCheckCode J N) (lIn : Fin N → ℝ) :
    ℕ → BPMessages J N
  | 0 => bpInit code lIn
  | k + 1 => bpStep code lIn (bpRun code lIn k)

/-- Zero BP iterations returns `bpInit code lIn`. -/
@[simp]
theorem bpRun_zero {J N : ℕ} (code : ParityCheckCode J N) (lIn : Fin N → ℝ) :
    bpRun code lIn 0 = bpInit code lIn :=
  rfl

/-- Successor step of `bpRun`. -/
@[simp]
theorem bpRun_succ {J N : ℕ} (code : ParityCheckCode J N) (lIn : Fin N → ℝ) (k : ℕ) :
    bpRun code lIn (k + 1) = bpStep code lIn (bpRun code lIn k) :=
  rfl

/-- Check-to-variable messages vanish off edges of the Tanner graph at every BP iteration. -/
theorem bpRun_checkToVar_of_ne_one {J N : ℕ} (code : ParityCheckCode J N)
    (lIn : Fin N → ℝ) (numIter : ℕ) {j : Fin J} {i : Fin N} (h : code.parityMatrix j i ≠ 1) :
    (bpRun code lIn numIter).checkToVar j i = 0 := by
  induction numIter with
  | zero => rfl
  | succ k _ => simp [bpCheckUpdate, h]

/-- A-posteriori log-likelihood ratios `L_i^{app} = L_i^{in} + ∑_{j : H_{ji} = 1} u_{j → i}`
after `numIter` BP iterations. -/
noncomputable def bpPosteriorLLR {J N : ℕ} (code : ParityCheckCode J N)
    (lIn : Fin N → ℝ) (numIter : ℕ) : Fin N → ℝ :=
  fun i ↦ lIn i + ∑ j : Fin J,
    if code.parityMatrix j i = 1 then (bpRun code lIn numIter).checkToVar j i else 0

/-- Unfolding equation for `bpPosteriorLLR`. -/
@[grind =]
theorem bpPosteriorLLR_def {J N : ℕ} (code : ParityCheckCode J N)
    (lIn : Fin N → ℝ) (numIter : ℕ) :
    bpPosteriorLLR code lIn numIter =
      fun i ↦ lIn i + ∑ j : Fin J,
        if code.parityMatrix j i = 1 then (bpRun code lIn numIter).checkToVar j i else 0 :=
  rfl

/-- Module B posterior mean `x̂_{post}^B` obtained by running `numIter` BP iterations on input
LLRs `bpskInputLLR rxIn vxIn` and mapping a-posteriori LLRs via `tanh(L^{app} / 2)`. -/
noncomputable def moduleBPostMean {J N : ℕ} (code : ParityCheckCode J N)
    (rxIn : Fin N → ℝ) (vxIn : ℝ) (numIter : ℕ) : Fin N → ℝ :=
  bpskPostMeanFromLLR (bpPosteriorLLR code (bpskInputLLR rxIn vxIn) numIter)

/-- Unfolding equation for `moduleBPostMean`. -/
@[grind =]
theorem moduleBPostMean_def {J N : ℕ} (code : ParityCheckCode J N)
    (rxIn : Fin N → ℝ) (vxIn : ℝ) (numIter : ℕ) :
    moduleBPostMean code rxIn vxIn numIter =
      bpskPostMeanFromLLR (bpPosteriorLLR code (bpskInputLLR rxIn vxIn) numIter) :=
  rfl

/-- Coordinate evaluation of `moduleBPostMean`. -/
@[simp]
theorem moduleBPostMean_apply {J N : ℕ} (code : ParityCheckCode J N)
    (rxIn : Fin N → ℝ) (vxIn : ℝ) (numIter : ℕ) (i : Fin N) :
    moduleBPostMean code rxIn vxIn numIter i =
      Real.tanh (bpPosteriorLLR code (bpskInputLLR rxIn vxIn) numIter i / 2) :=
  rfl

private lemma ite_true_eq {c : Prop} [Decidable c] {α : Type*} (a b : α) (h : c) :
    (if c then a else b) = a := by
  split_ifs
  rfl

private lemma ite_false_eq {c : Prop} [Decidable c] {α : Type*} (a b : α) (h : ¬c) :
    (if c then a else b) = b := by
  split_ifs
  rfl

private lemma abs_bpCheckFactor_le_one {J N : ℕ} (code : ParityCheckCode J N)
    (q : Fin N → Fin J → ℝ) (j : Fin J) (i' : Fin N) :
    |if code.parityMatrix j i' = 1 then Real.tanh (q i' j / 2) else 1| ≤ 1 := by
  split_ifs
  · exact (Real.abs_tanh_lt_one _).le
  · simp

private lemma abs_prod_le_one {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ x ∈ s, |f x| ≤ 1) : |∏ x ∈ s, f x| ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, abs_mul]
    have ha1 : |f a| ≤ 1 := hf a (Finset.mem_insert_self a s)
    have hs1 : |∏ x ∈ s, f x| ≤ 1 := ih fun x hx ↦ hf x (Finset.mem_insert_of_mem hx)
    calc
      |f a| * |∏ x ∈ s, f x| ≤ 1 * 1 := mul_le_mul ha1 hs1 (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1

/-- Domain guard for `bpCheckUpdate`: whenever check node `j` is connected to at least one
other variable node `i' ≠ i`, the extrinsic `tanh` product lies strictly inside `(-1, 1)`. -/
theorem abs_bpCheckProd_lt_one {J N : ℕ} (code : ParityCheckCode J N)
    (q : Fin N → Fin J → ℝ) (j : Fin J) (i : Fin N)
    (hdeg : ∃ i' ≠ i, code.parityMatrix j i' = 1) :
    |∏ i' ∈ Finset.univ.erase i,
      if code.parityMatrix j i' = 1 then Real.tanh (q i' j / 2) else 1| < 1 := by
  rcases hdeg with ⟨i₀, hi₀_ne, hi₀_one⟩
  have hi₀_mem : i₀ ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hi₀_ne, Finset.mem_univ i₀⟩
  rw [← Finset.mul_prod_erase (Finset.univ.erase i) _ hi₀_mem, abs_mul]
  have h0 : |if code.parityMatrix j i₀ = 1 then Real.tanh (q i₀ j / 2) else 1| < 1 := by
    rw [ite_true_eq _ _ hi₀_one]
    exact Real.abs_tanh_lt_one (q i₀ j / 2)
  have hrest : |∏ i' ∈ (Finset.univ.erase i).erase i₀,
      if code.parityMatrix j i' = 1 then Real.tanh (q i' j / 2) else 1| ≤ 1 :=
    abs_prod_le_one _ _ fun i' _ ↦ abs_bpCheckFactor_le_one code q j i'
  calc
    |if code.parityMatrix j i₀ = 1 then Real.tanh (q i₀ j / 2) else 1| *
        |∏ i' ∈ (Finset.univ.erase i).erase i₀,
          if code.parityMatrix j i' = 1 then Real.tanh (q i' j / 2) else 1|
      ≤ |if code.parityMatrix j i₀ = 1 then Real.tanh (q i₀ j / 2) else 1| * 1 :=
        mul_le_mul_of_nonneg_left hrest (abs_nonneg _)
    _ = |if code.parityMatrix j i₀ = 1 then Real.tanh (q i₀ j / 2) else 1| := mul_one _
    _ < 1 := h0

/-- Exact `tanh(u_{j → i} / 2)` product identity for `bpCheckUpdate` on edges `(j, i)` whose
check node `j` has at least one other neighbor `i' ≠ i`. -/
theorem tanh_half_bpCheckUpdate_eq {J N : ℕ} (code : ParityCheckCode J N)
    (q : Fin N → Fin J → ℝ) (j : Fin J) (i : Fin N)
    (hji : code.parityMatrix j i = 1) (hdeg : ∃ i' ≠ i, code.parityMatrix j i' = 1) :
    Real.tanh (bpCheckUpdate code q j i / 2) =
      ∏ i' ∈ Finset.univ.erase i,
        if code.parityMatrix j i' = 1 then Real.tanh (q i' j / 2) else 1 := by
  rw [bpCheckUpdate_def, ite_true_eq _ _ hji, mul_div_cancel_left₀ _ two_ne_zero]
  exact Real.tanh_artanh (abs_lt.mp (abs_bpCheckProd_lt_one code q j i hdeg))

end TannerGraphAndBP

/-! ### 3. Single-Parity-Check Marginal Exactness, Uncoded Limit, and Exact MMSE -/

section SingleParityCheckAndExactMMSE

private lemma tanh_add_eq (x y : ℝ) :
    Real.tanh (x + y) = (Real.tanh x + Real.tanh y) / (1 + Real.tanh x * Real.tanh y) := by
  rw [Real.tanh_eq (x + y), Real.tanh_eq x, Real.tanh_eq y, neg_add, Real.exp_add, Real.exp_add,
    Real.exp_neg x, Real.exp_neg y]
  have hu : 0 < Real.exp x := Real.exp_pos x
  have hv : 0 < Real.exp y := Real.exp_pos y
  generalize Real.exp x = u, Real.exp y = v at hu hv ⊢
  field_simp
  have hden : (u ^ 2 + 1) * (v ^ 2 + 1) + (u ^ 2 - 1) * (v ^ 2 - 1) ≠ 0 := by
    rw [show (u ^ 2 + 1) * (v ^ 2 + 1) + (u ^ 2 - 1) * (v ^ 2 - 1) =
      2 * (u ^ 2 * v ^ 2 + 1) by ring]
    positivity
  rw [eq_div_iff hden]
  ring

private lemma prod_bpskBit_eq_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod 2) :
    (∏ i ∈ s, bpskBit (f i)) = bpskBit (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, bpskBit_add]

private def finSuccPiEquiv (α : Type*) (N : ℕ) :
    α × (Fin N → α) ≃ (Fin (N + 1) → α) where
  toFun p := Fin.cons p.1 p.2
  invFun f := (f 0, fun i ↦ f i.succ)
  left_inv p := by ext <;> simp
  right_inv f := by
    ext i
    refine Fin.cases ?_ ?_ i <;> simp

private lemma sum_pi_zmod2 :
    ∀ {N : ℕ} (f : Fin N → ZMod 2 → ℝ),
      (∑ b : Fin N → ZMod 2, ∏ k : Fin N, f k (b k)) = ∏ k : Fin N, (f k 0 + f k 1)
  | 0, f => by simp
  | N + 1, f => by
    rw [← Equiv.sum_comp (finSuccPiEquiv (ZMod 2) N)]
    simp_rw [finSuccPiEquiv, Equiv.coe_fn_mk, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
      Fintype.sum_prod_type, ← Finset.mul_sum, ← Finset.sum_mul, sum_pi_zmod2]
    have hz : ∀ g : ZMod 2 → ℝ, (∑ x : ZMod 2, g x) = g 0 + g 1 := fun g ↦ Fin.sum_univ_two g
    rw [hz]

private lemma spc_indicator_eq (s : ZMod 2) :
    (if s = 0 then (1 : ℝ) else 0) = (1 + bpskBit s) / 2 := by
  fin_cases s
  · change (if (0 : ZMod 2) = 0 then (1 : ℝ) else 0) = (1 + bpskBit 0) / 2
    rw [ite_true_eq _ _ rfl, bpskBit_zero]
    norm_num
  · change (if (1 : ZMod 2) = 0 then (1 : ℝ) else 0) = (1 + bpskBit 1) / 2
    have h10 : (1 : ZMod 2) ≠ 0 := by decide
    rw [ite_false_eq _ _ h10, bpskBit_one]
    norm_num

private lemma spc_sum_binaryCodewordFinset {N : ℕ} (code : ParityCheckCode 1 N)
    (hH : code.parityMatrix = fun _ _ ↦ 1) (g : (Fin N → ZMod 2) → ℝ) :
    (∑ b ∈ binaryCodewordFinset code, g b) =
      (1 / 2) * ((∑ b : Fin N → ZMod 2, g b) +
        (∑ b : Fin N → ZMod 2, (∏ k : Fin N, bpskBit (b k)) * g b)) := by
  classical
  have hfilt : binaryCodewordFinset code =
      Finset.univ.filter (fun b : Fin N → ZMod 2 ↦ b ∈ binaryCodewordFinset code) := by
    ext b
    simp
  rw [hfilt, Finset.sum_filter]
  have hterm : ∀ b : Fin N → ZMod 2,
      (if b ∈ binaryCodewordFinset code then g b else 0) =
        (1 / 2) * (g b + (∏ k : Fin N, bpskBit (b k)) * g b) := fun b ↦ by
    have hmem : b ∈ binaryCodewordFinset code ↔ (∑ k : Fin N, b k) = 0 := by
      rw [mem_binaryCodewordFinset_iff, isBinaryCodeword_iff_forall_sum_eq_zero, hH]
      simp
    rw [prod_bpskBit_eq_sum]
    by_cases hb : b ∈ binaryCodewordFinset code
    · have hs0 : (∑ k : Fin N, b k) = 0 := hmem.mp hb
      rw [ite_true_eq _ _ hb, hs0, bpskBit_zero]
      ring
    · have hs1 : (∑ k : Fin N, b k) ≠ 0 := mt hmem.mpr hb
      have hsub := spc_indicator_eq (∑ k : Fin N, b k)
      rw [ite_false_eq _ _ hs1] at hsub
      rw [ite_false_eq _ _ hb,
        show (1 / 2 : ℝ) * (g b + bpskBit (∑ k : Fin N, b k) * g b) =
          ((1 + bpskBit (∑ k : Fin N, b k)) / 2) * g b by ring,
        ← hsub, zero_mul]
  simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib]

private lemma codewordFinset_eq_image {J N : ℕ} (code : ParityCheckCode J N) :
    codewordFinset code = (binaryCodewordFinset code).image bpskVec := by
  ext x
  rw [mem_codewordFinset_iff, isCodeword_iff_exists_isBinaryCodeword, Finset.mem_image]
  refine exists_congr fun b ↦ ?_
  rw [mem_binaryCodewordFinset_iff, eq_comm]

/-- **Exact single-parity-check marginal theorem**: for a single parity-check code of length
`2 ≤ N` (`code.parityMatrix = fun _ _ ↦ 1`), one step of log-domain sum-product BP recovers the
exact marginal BPSK posterior mean over `codewordFinset code`. -/
theorem singleParityCheck_bp_exact {N : ℕ} (hN : 2 ≤ N) (code : ParityCheckCode 1 N)
    (hH : code.parityMatrix = fun _ _ ↦ 1) (lIn : Fin N → ℝ) (i : Fin N) :
    Real.tanh (bpPosteriorLLR code lIn 1 i / 2) =
      (∑ x ∈ codewordFinset code, x i * Real.exp ((∑ k : Fin N, lIn k * x k) / 2)) /
        (∑ x ∈ codewordFinset code, Real.exp ((∑ k : Fin N, lIn k * x k) / 2)) := by
  have hdeg : ∃ i' ≠ i, code.parityMatrix 0 i' = 1 := by
    have hcard : 0 < (Finset.univ.erase i).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
      omega
    obtain ⟨i', hi'⟩ := Finset.card_pos.mp hcard
    exact ⟨i', (Finset.mem_erase.mp hi').1, by rw [hH]⟩
  have h1 : ∀ k : Fin N, code.parityMatrix 0 k = 1 := fun k ↦ by rw [hH]
  have hbp_lhs : Real.tanh (bpPosteriorLLR code lIn 1 i / 2) =
      (Real.tanh (lIn i / 2) + ∏ k ∈ Finset.univ.erase i, Real.tanh (lIn k / 2)) /
        (1 + Real.tanh (lIn i / 2) * ∏ k ∈ Finset.univ.erase i, Real.tanh (lIn k / 2)) := by
    have hllr : bpPosteriorLLR code lIn 1 i =
        lIn i + bpCheckUpdate code (bpInit code lIn).varToCheck 0 i := by
      simp [bpPosteriorLLR_def, h1 i]
    have htanh_u : Real.tanh (bpCheckUpdate code (bpInit code lIn).varToCheck 0 i / 2) =
        ∏ k ∈ Finset.univ.erase i, Real.tanh (lIn k / 2) := by
      rw [tanh_half_bpCheckUpdate_eq code (bpInit code lIn).varToCheck 0 i (h1 i) hdeg]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      simp [h1 k]
    rw [hllr, add_div, tanh_add_eq, htanh_u]
  rw [hbp_lhs]
  let w : (Fin N → ZMod 2) → ℝ := fun b ↦ Real.exp ((∑ k : Fin N, lIn k * bpskBit (b k)) / 2)
  have hw_prod : ∀ b : Fin N → ZMod 2,
      w b = ∏ k : Fin N, Real.exp (lIn k * bpskBit (b k) / 2) := fun b ↦ by
    simp_rw [w, Finset.sum_div, Real.exp_sum]
  let a : Fin N → ℝ := fun k ↦ Real.exp (lIn k / 2) + Real.exp (-lIn k / 2)
  let d : Fin N → ℝ := fun k ↦ Real.exp (lIn k / 2) - Real.exp (-lIn k / 2)
  have ha_pos : ∀ k : Fin N, 0 < a k := fun k ↦
    add_pos (Real.exp_pos _) (Real.exp_pos _)
  have hd_eq : ∀ k : Fin N, d k = Real.tanh (lIn k / 2) * a k := fun k ↦ by
    rw [tanh_half_eq_exp_ratio]
    exact (div_mul_cancel₀ _ (ha_pos k).ne').symm
  have hsum_w : (∑ b : Fin N → ZMod 2, w b) = ∏ k : Fin N, a k := by
    simp_rw [hw_prod]
    refine (sum_pi_zmod2 fun k s ↦ Real.exp (lIn k * bpskBit s / 2)).trans ?_
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    simp [a, mul_neg]
  have hsum_pw : (∑ b : Fin N → ZMod 2, (∏ k : Fin N, bpskBit (b k)) * w b) =
      ∏ k : Fin N, d k := by
    have hpt : ∀ b : Fin N → ZMod 2, (∏ k : Fin N, bpskBit (b k)) * w b =
        ∏ k : Fin N, (bpskBit (b k) * Real.exp (lIn k * bpskBit (b k) / 2)) := fun b ↦ by
      rw [hw_prod, ← Finset.prod_mul_distrib]
    simp_rw [hpt]
    refine (sum_pi_zmod2 fun k s ↦ bpskBit s * Real.exp (lIn k * bpskBit s / 2)).trans ?_
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    simp [d, mul_neg, sub_eq_add_neg]
  have hsum_bw : (∑ b : Fin N → ZMod 2, bpskBit (b i) * w b) =
      d i * ∏ k ∈ Finset.univ.erase i, a k := by
    let fbw : Fin N → ZMod 2 → ℝ := fun k s ↦
      if k = i then bpskBit s * Real.exp (lIn k * bpskBit s / 2)
      else Real.exp (lIn k * bpskBit s / 2)
    have hpt : ∀ b : Fin N → ZMod 2, bpskBit (b i) * w b = ∏ k : Fin N, fbw k (b k) := fun b ↦ by
      rw [hw_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
        ← Finset.mul_prod_erase Finset.univ (fun k ↦ fbw k (b k)) (Finset.mem_univ i), ← mul_assoc]
      congr 1
      · simp [fbw]
      · exact Finset.prod_congr rfl fun k hk ↦
          (ite_false_eq _ _ (Finset.mem_erase.mp hk).1).symm
    simp_rw [hpt]
    rw [sum_pi_zmod2, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    congr 1
    · simp [fbw, d, mul_neg, sub_eq_add_neg]
    · refine Finset.prod_congr rfl fun k hk ↦ ?_
      simp [fbw, (Finset.mem_erase.mp hk).1, a, mul_neg]
  have hsum_bpw : (∑ b : Fin N → ZMod 2,
      (∏ k : Fin N, bpskBit (b k)) * (bpskBit (b i) * w b)) =
      a i * ∏ k ∈ Finset.univ.erase i, d k := by
    let fbpw : Fin N → ZMod 2 → ℝ := fun k s ↦
      if k = i then Real.exp (lIn k * bpskBit s / 2)
      else bpskBit s * Real.exp (lIn k * bpskBit s / 2)
    have hpt : ∀ b : Fin N → ZMod 2,
        (∏ k : Fin N, bpskBit (b k)) * (bpskBit (b i) * w b) =
          ∏ k : Fin N, fbpw k (b k) := fun b ↦ by
      rw [hw_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
        ← Finset.mul_prod_erase Finset.univ (fun k ↦ fbpw k (b k)) (Finset.mem_univ i)]
      have hsq : bpskBit (b i) * bpskBit (b i) = 1 := by
        rw [← sq, bpskBit_sq]
      calc
        bpskBit (b i) * (∏ x ∈ Finset.univ.erase i, bpskBit (b x)) *
            (bpskBit (b i) * (Real.exp (lIn i * bpskBit (b i) / 2) *
              ∏ x ∈ Finset.univ.erase i, Real.exp (lIn x * bpskBit (b x) / 2)))
          = (bpskBit (b i) * bpskBit (b i)) * Real.exp (lIn i * bpskBit (b i) / 2) *
              ((∏ x ∈ Finset.univ.erase i, bpskBit (b x)) *
                ∏ x ∈ Finset.univ.erase i, Real.exp (lIn x * bpskBit (b x) / 2)) := by ring
        _ = fbpw i (b i) * ∏ k ∈ Finset.univ.erase i, fbpw k (b k) := by
          rw [hsq, one_mul, ← Finset.prod_mul_distrib]
          congr 1
          · simp [fbpw]
          · exact Finset.prod_congr rfl fun k hk ↦
              (ite_false_eq _ _ (Finset.mem_erase.mp hk).1).symm
    simp_rw [hpt]
    rw [sum_pi_zmod2, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    congr 1
    · simp [fbpw, a, mul_neg]
    · refine Finset.prod_congr rfl fun k hk ↦ ?_
      simp [fbpw, (Finset.mem_erase.mp hk).1, d, mul_neg, sub_eq_add_neg]
  have himg_num : (∑ x ∈ codewordFinset code, x i * Real.exp ((∑ k : Fin N, lIn k * x k) / 2)) =
      (1 / 2) * (d i * ∏ k ∈ Finset.univ.erase i, a k + a i * ∏ k ∈ Finset.univ.erase i, d k) := by
    rw [codewordFinset_eq_image, Finset.sum_image (fun _ _ _ _ h ↦ bpskVec_injective h)]
    simp_rw [bpskVec_apply]
    rw [spc_sum_binaryCodewordFinset code hH, hsum_bw, hsum_bpw]
  have himg_den : (∑ x ∈ codewordFinset code, Real.exp ((∑ k : Fin N, lIn k * x k) / 2)) =
      (1 / 2) * (a i * ∏ k ∈ Finset.univ.erase i, a k + d i * ∏ k ∈ Finset.univ.erase i, d k) := by
    rw [codewordFinset_eq_image, Finset.sum_image (fun _ _ _ _ h ↦ bpskVec_injective h)]
    simp_rw [bpskVec_apply]
    rw [spc_sum_binaryCodewordFinset code hH, hsum_w, hsum_pw,
      ← Finset.mul_prod_erase Finset.univ a (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ d (Finset.mem_univ i)]
  rw [himg_num, himg_den]
  have hprod_d : (∏ k ∈ Finset.univ.erase i, d k) =
      (∏ k ∈ Finset.univ.erase i, Real.tanh (lIn k / 2)) *
        (∏ k ∈ Finset.univ.erase i, a k) := by
    simp_rw [hd_eq, Finset.prod_mul_distrib]
  rw [hd_eq i, hprod_d]
  have ha_ne : a i ≠ 0 := (ha_pos i).ne'
  have hA_ne : (∏ k ∈ Finset.univ.erase i, a k) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ ↦ (ha_pos k).ne'
  have hden_ne : 1 + Real.tanh (lIn i / 2) * ∏ k ∈ Finset.univ.erase i, Real.tanh (lIn k / 2) ≠
      0 := by
    have hprod_lt : |∏ k ∈ Finset.univ.erase i, Real.tanh (lIn k / 2)| < 1 := by
      have h := abs_bpCheckProd_lt_one code (fun k _ ↦ lIn k) 0 i hdeg
      simpa [h1] using h
    have hmul_lt : |Real.tanh (lIn i / 2) * ∏ k ∈ Finset.univ.erase i, Real.tanh (lIn k / 2)| <
        1 := by
      rw [abs_mul]
      calc
        |Real.tanh (lIn i / 2)| * |∏ k ∈ Finset.univ.erase i, Real.tanh (lIn k / 2)|
          ≤ |Real.tanh (lIn i / 2)| * 1 := mul_le_mul_of_nonneg_left hprod_lt.le (abs_nonneg _)
        _ = |Real.tanh (lIn i / 2)| := mul_one _
        _ < 1 := Real.abs_tanh_lt_one _
    linarith [(abs_lt.mp hmul_lt).1]
  field_simp [ha_ne, hA_ne, hden_ne]

/-- For uncoded transmission (`code.parityMatrix = 0`), BP does not alter the channel LLRs. -/
theorem bpPosteriorLLR_zero_matrix {J N : ℕ} (code : ParityCheckCode J N)
    (h0 : code.parityMatrix = 0) (lIn : Fin N → ℝ) (numIter : ℕ) :
    bpPosteriorLLR code lIn numIter = lIn := by
  ext i
  simp [bpPosteriorLLR_def, h0]

/-- For uncoded transmission (`code.parityMatrix = 0`), Module B's posterior mean reduces to
coordinatewise `Real.tanh (rxIn i / vxIn)`. -/
theorem moduleBPostMean_zero_matrix {J N : ℕ} (code : ParityCheckCode J N)
    (h0 : code.parityMatrix = 0) (rxIn : Fin N → ℝ) (vxIn : ℝ) (numIter : ℕ) (i : Fin N) :
    moduleBPostMean code rxIn vxIn numIter i = Real.tanh (rxIn i / vxIn) := by
  rw [moduleBPostMean_def, bpPosteriorLLR_zero_matrix code h0, bpskPostMeanFromLLR_apply,
    bpskInputLLR_apply]
  congr 1
  ring

private lemma hasDerivAt_tanh_real (x : ℝ) :
    HasDerivAt Real.tanh (1 - Real.tanh x ^ 2) x := by
  have hcosh : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
  have hd : HasDerivAt (fun t ↦ Real.sinh t / Real.cosh t)
      ((Real.cosh x * Real.cosh x - Real.sinh x * Real.sinh x) / Real.cosh x ^ 2) x :=
    (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) hcosh
  refine (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦
    Real.tanh_eq_sinh_div_cosh t)).congr_deriv ?_
  rw [Real.tanh_eq_sinh_div_cosh]
  have hid := Real.cosh_sq_sub_sinh_sq x
  field_simp [hcosh]

/-- **Uncoded ($H_p = 0$) divergence-variance identity**: when `code.parityMatrix = 0`, `0 < N`,
and `0 < vxIn`, the average coordinate derivative of Module B's posterior mean equals
`moduleBPostVar xPost / vxIn` (so the variance-ratio Onsager coefficient is exact). -/
theorem avg_deriv_moduleBPostMean_zero_matrix {J N : ℕ} (hN : 0 < N)
    (code : ParityCheckCode J N) (h0 : code.parityMatrix = 0)
    (rxIn : Fin N → ℝ) {vxIn : ℝ} (hvx : 0 < vxIn) (numIter : ℕ) :
    (∑ i : Fin N,
      deriv (fun t ↦ moduleBPostMean code (Function.update rxIn i t) vxIn numIter i) (rxIn i)) /
        N =
      moduleBPostVar (moduleBPostMean code rxIn vxIn numIter) / vxIn := by
  have hderiv_i : ∀ i : Fin N,
      deriv (fun t ↦ moduleBPostMean code (Function.update rxIn i t) vxIn numIter i) (rxIn i) =
      (1 - Real.tanh (rxIn i / vxIn) ^ 2) / vxIn := fun i ↦ by
    have hfun :
        (fun t ↦ moduleBPostMean code (Function.update rxIn i t) vxIn numIter i) =
        fun t ↦ Real.tanh (t / vxIn) := by
      ext t
      rw [moduleBPostMean_zero_matrix code h0, Function.update_self]
    rw [hfun]
    have hd : HasDerivAt (fun t ↦ Real.tanh (t / vxIn))
        ((1 - Real.tanh (rxIn i / vxIn) ^ 2) * (1 / vxIn)) (rxIn i) := by
      convert (hasDerivAt_tanh_real (rxIn i / vxIn)).comp (rxIn i)
        ((hasDerivAt_id (rxIn i)).div_const vxIn) using 1
      rfl
    rw [hd.deriv, mul_one_div]
  simp_rw [hderiv_i, moduleBPostVar_def, moduleBPostMean_zero_matrix code h0]
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [← Finset.sum_div]
  field_simp [hN_ne, hvx.ne']

/-- Exact Bayes MMSE codeword denoiser `E[X | R_{in} = r_{in}]` under the uniform prior over
`codewordFinset code`, defined via `tweediePostMean`. -/
noncomputable def exactCodePostMean {J N : ℕ} (code : ParityCheckCode J N)
    (rxIn : Fin N → ℝ) (vxIn : ℝ) : Fin N → ℝ :=
  tweediePostMean (uniformCodewordMeasure code (codewordFinset_nonempty code)) vxIn rxIn

/-- Unfolding equation for `exactCodePostMean`. -/
@[grind =]
theorem exactCodePostMean_def {J N : ℕ} (code : ParityCheckCode J N)
    (rxIn : Fin N → ℝ) (vxIn : ℝ) :
    exactCodePostMean code rxIn vxIn =
      tweediePostMean (uniformCodewordMeasure code (codewordFinset_nonempty code)) vxIn rxIn :=
  rfl

/-- Coordinate evaluation of `exactCodePostMean`. -/
theorem exactCodePostMean_apply {J N : ℕ} (code : ParityCheckCode J N)
    (rxIn : Fin N → ℝ) (vxIn : ℝ) (i : Fin N) :
    exactCodePostMean code rxIn vxIn i =
      tweediePostMean (uniformCodewordMeasure code (codewordFinset_nonempty code)) vxIn rxIn i :=
  rfl

/-- Exact Bayes posterior variance `(1 / N) Tr(Cov(X | R_{in} = r_{in}))` under the uniform
codeword prior, defined via `tweediePostVar`. -/
noncomputable def exactCodePostVar {J N : ℕ} (code : ParityCheckCode J N)
    (rxIn : Fin N → ℝ) (vxIn : ℝ) : ℝ :=
  tweediePostVar (uniformCodewordMeasure code (codewordFinset_nonempty code)) vxIn rxIn

/-- Unfolding equation for `exactCodePostVar`. -/
@[grind =]
theorem exactCodePostVar_def {J N : ℕ} (code : ParityCheckCode J N)
    (rxIn : Fin N → ℝ) (vxIn : ℝ) :
    exactCodePostVar code rxIn vxIn =
      tweediePostVar (uniformCodewordMeasure code (codewordFinset_nonempty code)) vxIn rxIn :=
  rfl

/-- For any BPSK parity-check code and `0 < vxIn`, the exact posterior variance
`exactCodePostVar` coincides with `moduleBPostVar (exactCodePostMean code rxIn vxIn)`. -/
theorem exactCodePostVar_eq_moduleBPostVar {J N : ℕ} (code : ParityCheckCode J N)
    (rxIn : Fin N → ℝ) {vxIn : ℝ} (hvx : 0 < vxIn) :
    exactCodePostVar code rxIn vxIn = moduleBPostVar (exactCodePostMean code rxIn vxIn) := by
  let P := uniformCodewordMeasure code (codewordFinset_nonempty code)
  have hZ : 0 < smoothedDensity P vxIn rxIn := smoothedDensity_pos P hvx rxIn
  have hae : ∀ᵐ u ∂P, IsCodeword code u :=
    ae_isCodeword_uniformCodewordMeasure code (codewordFinset_nonempty code)
  rw [exactCodePostVar_def, tweediePostVar_def, moduleBPostVar_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hint : (∫ u, (u i) ^ 2 * gaussianKernel rxIn u vxIn ∂P) = smoothedDensity P vxIn rxIn := by
    rw [smoothedDensity_def]
    refine integral_congr_ae ?_
    filter_upwards [hae] with u hu
    rw [hu.1.sq_eq_one i, one_mul]
  rw [hint, div_self hZ.ne', exactCodePostMean_apply]

/-- **Exact codeword MMSE divergence-variance identity**: for `0 < N` and `0 < vxIn`, the
exact Bayes MMSE codeword denoiser `exactCodePostMean` satisfies the exact divergence-variance
identity `(1 / N) ∑_i ∂_{r_i} x̂_{MMSE,i} = exactCodePostVar / vxIn`. -/
theorem avg_deriv_exactCodePostMean_eq_div {J N : ℕ} (hN : 0 < N)
    (code : ParityCheckCode J N) (rxIn : Fin N → ℝ) {vxIn : ℝ} (hvx : 0 < vxIn) :
    (∑ i : Fin N,
      deriv (fun t ↦ exactCodePostMean code (Function.update rxIn i t) vxIn i) (rxIn i)) / N =
      exactCodePostVar code rxIn vxIn / vxIn :=
  avg_deriv_tweediePostMean_eq_div hN
    (uniformCodewordMeasure code (codewordFinset_nonempty code)) hvx rxIn

end SingleParityCheckAndExactMMSE

/-! ### 4. Module B Extrinsic Output, Onsager Clipping, and LLR Turbo Comparison -/

section ModuleBExtrinsicAndTurbo

/-- Module B variance-ratio Onsager coefficient `α^B = v_{post}^B / v_x^{in}`. -/
noncomputable def moduleBAlpha {J N : ℕ} (code : ParityCheckCode J N)
    (rxIn : Fin N → ℝ) (vxIn : ℝ) (numIter : ℕ) : ℝ :=
  onsagerCoeff (moduleBPostVar (moduleBPostMean code rxIn vxIn numIter)) vxIn

/-- Unfolding equation for `moduleBAlpha`. -/
@[grind =]
theorem moduleBAlpha_def {J N : ℕ} (code : ParityCheckCode J N)
    (rxIn : Fin N → ℝ) (vxIn : ℝ) (numIter : ℕ) :
    moduleBAlpha code rxIn vxIn numIter =
      onsagerCoeff (moduleBPostVar (moduleBPostMean code rxIn vxIn numIter)) vxIn :=
  rfl

/-- Strict positivity of `moduleBAlpha` when `0 < N` and `0 < vxIn`. -/
theorem moduleBAlpha_pos {J N : ℕ} (hN : 0 < N) (code : ParityCheckCode J N)
    (rxIn : Fin N → ℝ) {vxIn : ℝ} (hvx : 0 < vxIn) (numIter : ℕ) :
    0 < moduleBAlpha code rxIn vxIn numIter :=
  div_pos (moduleBPostVar_pos hN _) hvx

/-- Module B unclipped extrinsic output pair `(r_x^{B,out}, v_x^{B,out})` (Eq. 24). -/
noncomputable def moduleBExtrinsic {J N : ℕ} (code : ParityCheckCode J N)
    (rxIn : Fin N → ℝ) (vxIn : ℝ) (numIter : ℕ) : (Fin N → ℝ) × ℝ :=
  let xPost := moduleBPostMean code rxIn vxIn numIter
  let α := moduleBAlpha code rxIn vxIn numIter
  (extrinsicMean xPost rxIn α, extrinsicVar vxIn α)

/-- Unfolding equation for `moduleBExtrinsic`. -/
@[grind =]
theorem moduleBExtrinsic_def {J N : ℕ} (code : ParityCheckCode J N)
    (rxIn : Fin N → ℝ) (vxIn : ℝ) (numIter : ℕ) :
    moduleBExtrinsic code rxIn vxIn numIter =
      (extrinsicMean (moduleBPostMean code rxIn vxIn numIter) rxIn
        (moduleBAlpha code rxIn vxIn numIter),
       extrinsicVar vxIn (moduleBAlpha code rxIn vxIn numIter)) :=
  rfl

/-- Extrinsic mean component of `moduleBExtrinsic`. -/
@[simp]
theorem moduleBExtrinsic_fst {J N : ℕ} (code : ParityCheckCode J N)
    (rxIn : Fin N → ℝ) (vxIn : ℝ) (numIter : ℕ) :
    (moduleBExtrinsic code rxIn vxIn numIter).1 =
      extrinsicMean (moduleBPostMean code rxIn vxIn numIter) rxIn
        (moduleBAlpha code rxIn vxIn numIter) :=
  rfl

/-- Extrinsic variance component of `moduleBExtrinsic`. -/
@[simp]
theorem moduleBExtrinsic_snd {J N : ℕ} (code : ParityCheckCode J N)
    (rxIn : Fin N → ℝ) (vxIn : ℝ) (numIter : ℕ) :
    (moduleBExtrinsic code rxIn vxIn numIter).2 =
      extrinsicVar vxIn (moduleBAlpha code rxIn vxIn numIter) :=
  rfl

/-- Module B Onsager-clipped extrinsic output pair `(r_x^{B,out}, v_x^{B,out})` with Onsager
coefficient clipped to `[eps, 1 - eps]`. -/
noncomputable def moduleBExtrinsicClipped {J N : ℕ} (code : ParityCheckCode J N)
    (rxIn : Fin N → ℝ) (vxIn : ℝ) (numIter : ℕ) (eps : ℝ) : (Fin N → ℝ) × ℝ :=
  let xPost := moduleBPostMean code rxIn vxIn numIter
  let α := clipOnsager (moduleBAlpha code rxIn vxIn numIter) eps
  (extrinsicMean xPost rxIn α, extrinsicVar vxIn α)

/-- Unfolding equation for `moduleBExtrinsicClipped`. -/
@[grind =]
theorem moduleBExtrinsicClipped_def {J N : ℕ} (code : ParityCheckCode J N)
    (rxIn : Fin N → ℝ) (vxIn : ℝ) (numIter : ℕ) (eps : ℝ) :
    moduleBExtrinsicClipped code rxIn vxIn numIter eps =
      (extrinsicMean (moduleBPostMean code rxIn vxIn numIter) rxIn
        (clipOnsager (moduleBAlpha code rxIn vxIn numIter) eps),
       extrinsicVar vxIn (clipOnsager (moduleBAlpha code rxIn vxIn numIter) eps)) :=
  rfl

/-- Extrinsic mean component of `moduleBExtrinsicClipped`. -/
@[simp]
theorem moduleBExtrinsicClipped_fst {J N : ℕ} (code : ParityCheckCode J N)
    (rxIn : Fin N → ℝ) (vxIn : ℝ) (numIter : ℕ) (eps : ℝ) :
    (moduleBExtrinsicClipped code rxIn vxIn numIter eps).1 =
      extrinsicMean (moduleBPostMean code rxIn vxIn numIter) rxIn
        (clipOnsager (moduleBAlpha code rxIn vxIn numIter) eps) :=
  rfl

/-- Extrinsic variance component of `moduleBExtrinsicClipped`. -/
@[simp]
theorem moduleBExtrinsicClipped_snd {J N : ℕ} (code : ParityCheckCode J N)
    (rxIn : Fin N → ℝ) (vxIn : ℝ) (numIter : ℕ) (eps : ℝ) :
    (moduleBExtrinsicClipped code rxIn vxIn numIter eps).2 =
      extrinsicVar vxIn (clipOnsager (moduleBAlpha code rxIn vxIn numIter) eps) :=
  rfl

/-- Positivity of the clipped extrinsic variance `(moduleBExtrinsicClipped ...).2` whenever
`0 < vxIn`, `0 < eps`, and `eps < 1 / 2`. -/
theorem moduleBExtrinsicClipped_var_pos {J N : ℕ} (code : ParityCheckCode J N)
    (rxIn : Fin N → ℝ) {vxIn : ℝ} (hvx : 0 < vxIn) (numIter : ℕ)
    {eps : ℝ} (heps0 : 0 < eps) (heps1 : eps < 1 / 2) :
    0 < (moduleBExtrinsicClipped code rxIn vxIn numIter eps).2 := by
  rw [moduleBExtrinsicClipped_snd]
  exact extrinsicVar_pos hvx (clipOnsager_pos _ heps0) (clipOnsager_lt_one _ heps0 heps1)

/-- When `0 < N` and `1 < vxIn`, Module B's posterior variance is strictly less than `vxIn`. -/
theorem moduleBPostVar_lt_vxIn_of_one_lt {J N : ℕ} (hN : 0 < N)
    (code : ParityCheckCode J N) (rxIn : Fin N → ℝ) {vxIn : ℝ} (hvx : 1 < vxIn)
    (numIter : ℕ) :
    moduleBPostVar (moduleBPostMean code rxIn vxIn numIter) < vxIn :=
  (moduleBPostVar_le_one hN _).trans_lt hvx

/-- When `0 < N` and `1 < vxIn`, the unclipped Onsager coefficient `moduleBAlpha` is strictly
less than `1` automatically without clipping. -/
theorem moduleBAlpha_lt_one_of_one_lt {J N : ℕ} (hN : 0 < N)
    (code : ParityCheckCode J N) (rxIn : Fin N → ℝ) {vxIn : ℝ} (hvx : 1 < vxIn)
    (numIter : ℕ) :
    moduleBAlpha code rxIn vxIn numIter < 1 := by
  rw [moduleBAlpha_def, onsagerCoeff_def, div_lt_one (zero_lt_one.trans hvx)]
  exact moduleBPostVar_lt_vxIn_of_one_lt hN code rxIn hvx numIter

/-- Classical LLR-turbo extrinsic LLR subtraction `L_i^{ext} = L_i^{app} - L_i^{in}` (Section
IV-A baseline). -/
noncomputable def llrTurboExtrinsicLLR {J N : ℕ} (code : ParityCheckCode J N)
    (lIn : Fin N → ℝ) (numIter : ℕ) : Fin N → ℝ :=
  fun i ↦ bpPosteriorLLR code lIn numIter i - lIn i

/-- Unfolding equation for `llrTurboExtrinsicLLR`. -/
@[grind =]
theorem llrTurboExtrinsicLLR_def {J N : ℕ} (code : ParityCheckCode J N)
    (lIn : Fin N → ℝ) (numIter : ℕ) :
    llrTurboExtrinsicLLR code lIn numIter =
      fun i ↦ bpPosteriorLLR code lIn numIter i - lIn i :=
  rfl

/-- Coordinate evaluation of `llrTurboExtrinsicLLR`. -/
@[simp, grind =]
theorem llrTurboExtrinsicLLR_apply {J N : ℕ} (code : ParityCheckCode J N)
    (lIn : Fin N → ℝ) (numIter : ℕ) (i : Fin N) :
    llrTurboExtrinsicLLR code lIn numIter i = bpPosteriorLLR code lIn numIter i - lIn i :=
  rfl

/-- Classical LLR subtraction `L_i^{app} - L_i^{in}` equals the sum of incoming check-to-variable
messages `∑ j, u_{j → i}` at variable node `i`. -/
theorem llrTurboExtrinsicLLR_eq_sum_checkToVar {J N : ℕ} (code : ParityCheckCode J N)
    (lIn : Fin N → ℝ) (numIter : ℕ) (i : Fin N) :
    llrTurboExtrinsicLLR code lIn numIter i =
      ∑ j : Fin J, (bpRun code lIn numIter).checkToVar j i := by
  rw [llrTurboExtrinsicLLR_apply, bpPosteriorLLR_def, add_sub_cancel_left]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hj : code.parityMatrix j i = 1
  · exact ite_true_eq _ _ hj
  · rw [ite_false_eq _ _ hj, bpRun_checkToVar_of_ne_one code lIn numIter hj]

end ModuleBExtrinsicAndTurbo

/-! ### 5. Benchmark Instantiation on Concrete `[6, 3]` Code -/

section BenchmarkInstantiation

/-- Every check node `j : Fin 3` in `concreteRateHalfCode` has at least one neighbor `i' ≠ i`
for every bit `i : Fin 6`, so the strict `(-1, 1)` domain guard holds on all edges. -/
theorem concreteRateHalfCode_exists_other_neighbor (j : Fin 3) (i : Fin 6) :
    ∃ i' ≠ i, concreteRateHalfCode.parityMatrix j i' = 1 := by
  fin_cases j <;> fin_cases i
  · exact ⟨2, by decide, by decide⟩
  · exact ⟨2, by decide, by decide⟩
  · exact ⟨1, by decide, by decide⟩
  · exact ⟨1, by decide, by decide⟩
  · exact ⟨1, by decide, by decide⟩
  · exact ⟨1, by decide, by decide⟩
  · exact ⟨2, by decide, by decide⟩
  · exact ⟨0, by decide, by decide⟩
  · exact ⟨0, by decide, by decide⟩
  · exact ⟨0, by decide, by decide⟩
  · exact ⟨0, by decide, by decide⟩
  · exact ⟨0, by decide, by decide⟩
  · exact ⟨1, by decide, by decide⟩
  · exact ⟨0, by decide, by decide⟩
  · exact ⟨0, by decide, by decide⟩
  · exact ⟨0, by decide, by decide⟩
  · exact ⟨0, by decide, by decide⟩
  · exact ⟨0, by decide, by decide⟩

/-- On every edge `(j, i)` of `tannerGraph concreteRateHalfCode`, `tanh(u_{j → i} / 2)` equals
the exact extrinsic `tanh` product. -/
theorem concreteRateHalfCode_tanh_half_bpCheckUpdate_eq
    (q : Fin 6 → Fin 3 → ℝ) (j : Fin 3) (i : Fin 6)
    (hji : (tannerGraph concreteRateHalfCode).Adj (Sum.inl j) (Sum.inr i)) :
    Real.tanh (bpCheckUpdate concreteRateHalfCode q j i / 2) =
      ∏ i' ∈ Finset.univ.erase i,
        if concreteRateHalfCode.parityMatrix j i' = 1 then Real.tanh (q i' j / 2) else 1 :=
  tanh_half_bpCheckUpdate_eq concreteRateHalfCode q j i
    ((tannerGraph_adj_inl_inr concreteRateHalfCode j i).mp hji)
    (concreteRateHalfCode_exists_other_neighbor j i)

end BenchmarkInstantiation

end Papers.arxiv_2604_19061
