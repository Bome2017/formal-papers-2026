module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Shu, Junxiong Jia, Deyu Meng, Zongben
   Xu, "A Limit Theory of Foundation Models: A Mathematical Approach to Understanding Emergent
   Intelligence and Scaling Laws", arXiv:2604.24037 (v1), https://arxiv.org/abs/2604.24037.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_24037.CoveringNumbers.Core

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Covering Number Bounds for Finite-Depth and Exponential-Decay Transformers

This module formalizes softmax $\ell_1$-Lipschitzness, the Euclidean unit-ball row projection
$\Pi_{\mathrm{norm}}$, single-head self-attention input and parameter stability, Transformer
layer stability, finite-depth Transformer empirical $L_\infty$ covering number bounds, and the
exponentially decaying weight-bound regime in Lean with standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2604.24037».softmaxVec_l1_lipschitz`:
  $\|\mathrm{softmax}(u) - \mathrm{softmax}(v)\|_1 \le 2 \|u - v\|_\infty$.
- `Papers.«arxiv-2604.24037».unitBallRowProj`,
  `Papers.«arxiv-2604.24037».norm_unitBallRowProj_le_one`,
  `Papers.«arxiv-2604.24037».norm_radialProj_sub_le`,
  `Papers.«arxiv-2604.24037».norm_unitBallRowProj_sub_le`:
  row-wise Euclidean unit-ball retraction, unit-ball boundedness, and $1$-Lipschitzness.
- `Papers.«arxiv-2604.24037».selfAttnBatch`,
  `Papers.«arxiv-2604.24037».selfAttnBatch_input_stability`,
  `Papers.«arxiv-2604.24037».selfAttnBatch_param_stability`:
  single-head self-attention and its input and parameter stability on unit-ball activations.
- `Papers.«arxiv-2604.24037».TransformerBlockMatrices`,
  `Papers.«arxiv-2604.24037».transformerLayer`,
  `Papers.«arxiv-2604.24037».transformer_input_stability`,
  `Papers.«arxiv-2604.24037».transformer_param_stability`,
  `Papers.«arxiv-2604.24037».transformerFiniteDepthClass`,
  `Papers.«arxiv-2604.24037».transformerInfiniteDepthUnionClass`,
  `Papers.«arxiv-2604.24037».transformerFiniteComplexity`,
  `Papers.«arxiv-2604.24037».transformer_finite_depth_covering`,
  `Papers.«arxiv-2604.24037».transformer_exp_decay_complexity_bound`,
  `Papers.«arxiv-2604.24037».transformer_exp_decay_covering`,
  `Papers.«arxiv-2604.24037».norm_transformer_evalLayers_tail_le`,
  `Papers.«arxiv-2604.24037».transformer_infinite_depth_union_covering`:
  Transformer covering number bounds and exponentially decaying infinite-depth union corollary.

## Source correspondence

- Appendix C.2.4 (`LLMlimit.tex`, lines 4000–4203):
  `\label{trans}`, `\label{corollary-transformer-covering}`,
  `\label{remark:exponential-decay-special-case}`.
-/

@[expose] public section

noncomputable section

open Filter Real Set
open scoped BigOperators Matrix NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2604_24037

/-- Softmax $\ell_1$-to-$\ell_\infty$ Lipschitz bound:
$\|\mathrm{softmax}(u) - \mathrm{softmax}(v)\|_1 \le 2 \|u - v\|_\infty$. -/
theorem softmaxVec_l1_lipschitz {s : ℕ} (hs : 0 < s) (u v : Fin s → ℝ) :
    ∑ j : Fin s, |softmaxVec u j - softmaxVec v j| ≤
      2 * (Finset.univ : Finset (Fin s)).sup' ⟨⟨0, hs⟩, Finset.mem_univ _⟩
        (fun j ↦ |u j - v j|) := by
  set M : ℝ := (Finset.univ : Finset (Fin s)).sup' ⟨⟨0, hs⟩, Finset.mem_univ _⟩
    (fun j ↦ |u j - v j|)
  let sgn : Fin s → ℝ := fun j ↦ if softmaxVec u j ≥ softmaxVec v j then 1 else -1
  let d : Fin s → ℝ := fun r ↦ u r - v r
  let h : ℝ → ℝ := fun t ↦ ∑ j : Fin s, sgn j * softmaxVec (fun r ↦ v r + t * d r) j
  have h_eq : ∑ j : Fin s, |softmaxVec u j - softmaxVec v j| = h 1 - h 0 := by
    simp only [h, d, one_mul, add_sub_cancel, zero_mul, add_zero, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [sgn]; split_ifs with hge
    · rw [abs_of_nonneg (sub_nonneg.mpr hge)]; ring
    · push Not at hge; rw [abs_of_neg (sub_neg.mpr hge)]; ring
  have hderiv : ∀ t : ℝ, HasDerivAt h
      (let p := softmaxVec (fun r ↦ v r + t * d r)
       ∑ j : Fin s, p j * sgn j * (d j - ∑ r : Fin s, p r * d r)) t := by
    intro t
    let z : Fin s → ℝ → ℝ := fun r τ ↦ v r + τ * d r
    let S : ℝ → ℝ := fun τ ↦ ∑ r : Fin s, Real.exp (z r τ)
    have hS_pos : 0 < S t :=
      Finset.sum_pos (fun r _ ↦ Real.exp_pos _) ⟨⟨0, hs⟩, Finset.mem_univ _⟩
    have hz_d : ∀ r, HasDerivAt (fun τ ↦ Real.exp (z r τ)) (Real.exp (z r t) * d r) t := fun r ↦ by
      have h1 : HasDerivAt (z r) (d r) t := by
        simpa [z] using (hasDerivAt_id t |>.mul_const (d r)).const_add (v r)
      simpa using h1.exp
    have hS_d : HasDerivAt S (∑ r : Fin s, Real.exp (z r t) * d r) t :=
      HasDerivAt.fun_sum fun r _ ↦ hz_d r
    have hterm_d : ∀ j : Fin s, HasDerivAt (fun τ ↦ sgn j * (Real.exp (z j τ) / S τ))
        (softmaxVec (fun r ↦ z r t) j * sgn j *
          (d j - ∑ r : Fin s, softmaxVec (fun r ↦ z r t) r * d r)) t := fun j ↦ by
      have hq := (hz_d j).div hS_d hS_pos.ne'
      refine (hq.const_mul (sgn j)).congr_deriv ?_
      have hsum_eq : ∑ r : Fin s, softmaxVec (fun q ↦ z q t) r * d r =
          (∑ r : Fin s, Real.exp (z r t) * d r) / S t := by
        simp only [softmaxVec_apply, div_mul_eq_mul_div, ← Finset.sum_div]; rfl
      rw [hsum_eq, softmaxVec_apply]
      change sgn j * ((Real.exp (z j t) * d j * S t -
          Real.exp (z j t) * ∑ r : Fin s, Real.exp (z r t) * d r) / (S t) ^ 2) =
        Real.exp (z j t) / S t * sgn j * (d j - (∑ r : Fin s, Real.exp (z r t) * d r) / S t)
      field_simp [hS_pos.ne']
    have hfun_eq : (fun τ ↦ ∑ j : Fin s, sgn j * (Real.exp (z j τ) / S τ)) = h := by
      funext τ; refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [softmaxVec_apply]
    rw [← hfun_eq]
    exact HasDerivAt.fun_sum fun j _ ↦ hterm_d j
  have hbound : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(let p := softmaxVec (fun r ↦ v r + t * d r)
        ∑ j : Fin s, p j * sgn j * (d j - ∑ r : Fin s, p r * d r))‖ ≤ 2 * M := by
    intro t _
    set p := softmaxVec (fun r ↦ v r + t * d r)
    rw [Real.norm_eq_abs]
    have havg : |∑ r : Fin s, p r * d r| ≤ M := calc
      |∑ r : Fin s, p r * d r| ≤ ∑ r : Fin s, |p r * d r| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ r : Fin s, p r * |d r| := Finset.sum_congr rfl fun r _ ↦ by
          rw [abs_mul, abs_of_nonneg (softmaxVec_nonneg _ r)]
      _ ≤ ∑ r : Fin s, p r * M := Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left
          (Finset.le_sup' (fun j ↦ |u j - v j|) (Finset.mem_univ r)) (softmaxVec_nonneg _ r)
      _ = M := by rw [← Finset.sum_mul, sum_softmaxVec hs, one_mul]
    calc |∑ j : Fin s, p j * sgn j * (d j - ∑ r : Fin s, p r * d r)|
        ≤ ∑ j : Fin s, |p j * sgn j * (d j - ∑ r : Fin s, p r * d r)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin s, p j * (2 * M) := Finset.sum_le_sum fun j _ ↦ by
          have hsgn : |sgn j| = 1 := by dsimp only [sgn]; split_ifs <;> norm_num
          have hdj : |d j| ≤ M := Finset.le_sup' (fun r ↦ |u r - v r|) (Finset.mem_univ j)
          rw [abs_mul, abs_mul, abs_of_nonneg (softmaxVec_nonneg _ j), hsgn, mul_one]
          exact mul_le_mul_of_nonneg_left
            ((abs_sub _ _).trans (by linarith)) (softmaxVec_nonneg _ j)
      _ = 2 * M := by rw [← Finset.sum_mul, sum_softmaxVec hs, one_mul]
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ ↦ (hderiv t).hasDerivWithinAt) hbound (convex_Icc 0 1)
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  rw [h_eq]; simp only [sub_zero, Real.norm_eq_abs, abs_one, mul_one] at hmvt
  exact (le_abs_self _).trans hmvt

/-- Row-wise Euclidean unit-ball projection $\Pi_{\mathrm{norm}}(Z)_i = Z_i / \max(1, \|Z_i\|_2)$.
It is both unit-ball bounded ($\|\Pi_{\mathrm{norm}}(Z)\| \le 1$) and $1$-Lipschitz in
$\|\cdot\|_{2,\infty}$. -/
def unitBallRowProj {s n : ℕ} (Z : BatchAct s n) : BatchAct s n :=
  fun i ↦ (max 1 ‖Z i‖)⁻¹ • Z i

theorem unitBallRowProj_def {s n : ℕ} (Z : BatchAct s n) :
    unitBallRowProj Z = fun i ↦ (max 1 ‖Z i‖)⁻¹ • Z i := rfl

theorem norm_unitBallRowProj_le_one {s n : ℕ} (Z : BatchAct s n) : ‖unitBallRowProj Z‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_
  have hm : 0 < max 1 ‖Z i‖ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  rw [unitBallRowProj, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hm.le)]
  exact (inv_mul_le_iff₀ hm).mpr (by simp)

/-- Euclidean radial retraction $x \mapsto x / \max(1, \|x\|)$ is $1$-Lipschitz on Hilbert space. -/
theorem norm_radialProj_sub_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y : E) : ‖(max 1 ‖x‖)⁻¹ • x - (max 1 ‖y‖)⁻¹ • y‖ ≤ ‖x - y‖ := by
  set a : ℝ := max 1 ‖x‖; set b : ℝ := max 1 ‖y‖
  have ha1 : 1 ≤ a := le_max_left _ _; have hb1 : 1 ≤ b := le_max_left _ _
  have hxa : ‖x‖ ≤ a := le_max_right _ _; have hyb : ‖y‖ ≤ b := le_max_right _ _
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have hsq : ‖a⁻¹ • x - b⁻¹ • y‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_sub_sq_real, norm_smul, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr ha0.le), Real.norm_of_nonneg (inv_nonneg.mpr hb0.le),
      inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    have hcs : ⟪x, y⟫ ≤ ‖x‖ * ‖y‖ := real_inner_le_norm x y
    have hcoeff : 0 ≤ 1 - a⁻¹ * b⁻¹ := by
      have : a⁻¹ * b⁻¹ ≤ 1 := (mul_le_mul (inv_le_one_of_one_le₀ ha1) (inv_le_one_of_one_le₀ hb1)
        (inv_nonneg.mpr hb0.le) zero_le_one).trans_eq (one_mul 1)
      linarith
    have hinner_diff : 2 * (1 - a⁻¹ * b⁻¹) * ⟪x, y⟫ ≤ 2 * (1 - a⁻¹ * b⁻¹) * (‖x‖ * ‖y‖) :=
      mul_le_mul_of_nonneg_left hcs (by linarith)
    have h1 : (a⁻¹ * ‖x‖ - b⁻¹ * ‖y‖) ^ 2 ≤ (‖x‖ - ‖y‖) ^ 2 := by
      have hab : |a⁻¹ * ‖x‖ - b⁻¹ * ‖y‖| ≤ |‖x‖ - ‖y‖| := by
        rcases le_total 1 ‖x‖ with hx1 | hx1 <;> rcases le_total 1 ‖y‖ with hy1 | hy1
        · have hax : a = ‖x‖ := max_eq_right hx1; have hby : b = ‖y‖ := max_eq_right hy1
          rw [hax, hby, inv_mul_cancel₀ (by linarith), inv_mul_cancel₀ (by linarith), sub_self,
            abs_zero]; exact abs_nonneg _
        · have hax : a = ‖x‖ := max_eq_right hx1; have hby : b = 1 := max_eq_left hy1
          rw [hax, hby, inv_mul_cancel₀ (by linarith), inv_one, one_mul,
            abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
        · have hax : a = 1 := max_eq_left hx1; have hby : b = ‖y‖ := max_eq_right hy1
          rw [hax, hby, inv_one, one_mul, inv_mul_cancel₀ (by linarith),
            abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
        · have hax : a = 1 := max_eq_left hx1; have hby : b = 1 := max_eq_left hy1
          rw [hax, hby, inv_one, one_mul, one_mul]
      simpa [sq_abs] using (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).mpr hab
    nlinarith [h1, hinner_diff]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

theorem norm_unitBallRowProj_sub_le {s n : ℕ} (Z Z' : BatchAct s n) :
    ‖unitBallRowProj Z - unitBallRowProj Z'‖ ≤ ‖Z - Z'‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i ↦
    (norm_radialProj_sub_le (Z i) (Z' i)).trans (norm_le_pi_norm (Z - Z') i)

/-- Single-head self-attention $\mathrm{Attn}(Z; W_1, W_2) =
\mathrm{RowSoftmax}(Z W_1 Z^\top) Z W_2$ on `BatchAct s n`. -/
def selfAttnBatch {s n k : ℕ} (Z : BatchAct s n) (W₁ : Matrix (Fin n) (Fin n) ℝ)
    (W₂ : Matrix (Fin n) (Fin k) ℝ) : BatchAct s k :=
  fun i ↦
    let scores : Fin s → ℝ := fun r ↦ ⟪mulRightAct Z W₁ i, Z r⟫
    let p := softmaxVec scores
    ∑ r : Fin s, p r • mulRightAct Z W₂ r

/-- Convex combination bound $\|\sum_r p_r v_r\| \le \|v\|$ when $p$ is a probability vector. -/
private lemma norm_sum_smul_le_of_prob {s n : ℕ} {p : Fin s → ℝ} (hp : ∀ r, 0 ≤ p r)
    (hsum : ∑ r : Fin s, p r = 1) (v : BatchAct s n) : ‖∑ r : Fin s, p r • v r‖ ≤ ‖v‖ := by
  calc ‖∑ r : Fin s, p r • v r‖ ≤ ∑ r : Fin s, ‖p r • v r‖ := norm_sum_le _ _
    _ = ∑ r : Fin s, p r * ‖v r‖ := Finset.sum_congr rfl fun r _ ↦ by
        rw [norm_smul, Real.norm_of_nonneg (hp r)]
    _ ≤ ∑ r : Fin s, p r * ‖v‖ := Finset.sum_le_sum fun r _ ↦
        mul_le_mul_of_nonneg_left (norm_le_pi_norm v r) (hp r)
    _ = ‖v‖ := by rw [← Finset.sum_mul, hsum, one_mul]

/-- Signed linear combination bound $\|\sum_r c_r v_r\| \le (\sum_r |c_r|) \|v\|$. -/
private lemma norm_sum_smul_le_l1 {s n : ℕ} (c : Fin s → ℝ) (v : BatchAct s n) :
    ‖∑ r : Fin s, c r • v r‖ ≤ (∑ r : Fin s, |c r|) * ‖v‖ := by
  calc ‖∑ r : Fin s, c r • v r‖ ≤ ∑ r : Fin s, ‖c r • v r‖ := norm_sum_le _ _
    _ = ∑ r : Fin s, |c r| * ‖v r‖ := Finset.sum_congr rfl fun r _ ↦ by
        rw [norm_smul, Real.norm_eq_abs]
    _ ≤ ∑ r : Fin s, |c r| * ‖v‖ := Finset.sum_le_sum fun r _ ↦
        mul_le_mul_of_nonneg_left (norm_le_pi_norm v r) (abs_nonneg _)
    _ = (∑ r : Fin s, |c r|) * ‖v‖ := (Finset.sum_mul _ _ _).symm

/-- Self-attention input stability on unit-ball activations ($\|Z\|, \|\hat{Z}\| \le 1$):
$\|\mathrm{Attn}(Z; W_1, W_2) - \mathrm{Attn}(\hat{Z}; W_1, W_2)\| \le
\|W_2\|_2 (1 + 4 \|W_1\|_2) \|Z - \hat{Z}\|$. -/
theorem selfAttnBatch_input_stability {s n k : ℕ} (hs : 0 < s) {Z Z' : BatchAct s n}
    (hZ : ‖Z‖ ≤ 1) (hZ' : ‖Z'‖ ≤ 1) (W₁ : Matrix (Fin n) (Fin n) ℝ)
    (W₂ : Matrix (Fin n) (Fin k) ℝ) :
    ‖selfAttnBatch Z W₁ W₂ - selfAttnBatch Z' W₁ W₂‖ ≤
      matrixSpectralNorm W₂ * (1 + 4 * matrixSpectralNorm W₁) * ‖Z - Z'‖ := by
  have hW1_nn := matrixSpectralNorm_nonneg W₁
  have hW2_nn := matrixSpectralNorm_nonneg W₂
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg (mul_nonneg hW2_nn (by linarith))
    (norm_nonneg _))).mpr fun i ↦ ?_
  let u : Fin s → ℝ := fun r ↦ ⟪mulRightAct Z W₁ i, Z r⟫
  let v : Fin s → ℝ := fun r ↦ ⟪mulRightAct Z' W₁ i, Z' r⟫
  let p := softmaxVec u; let q := softmaxVec v
  let t₁ := ∑ r : Fin s, (p r - q r) • mulRightAct Z W₂ r
  let t₂ := ∑ r : Fin s, q r • (mulRightAct Z W₂ r - mulRightAct Z' W₂ r)
  have hsplit : (selfAttnBatch Z W₁ W₂ - selfAttnBatch Z' W₁ W₂) i = t₁ + t₂ := by
    simp only [Pi.sub_apply, selfAttnBatch, t₁, t₂, p, q, u, v, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_; rw [sub_smul, smul_sub]; abel
  have huv : ∀ r : Fin s, |u r - v r| ≤ 2 * matrixSpectralNorm W₁ * ‖Z - Z'‖ := fun r ↦ by
    have hdiff : u r - v r = ⟪mulRightAct (Z - Z') W₁ i, Z r⟫ +
        ⟪mulRightAct Z' W₁ i, Z r - Z' r⟫ := by
      dsimp only [u, v]; rw [mulRightAct_sub_left, Pi.sub_apply, inner_sub_left, inner_sub_right]
      ring
    rw [hdiff]
    have h1 : |⟪mulRightAct (Z - Z') W₁ i, Z r⟫| ≤ matrixSpectralNorm W₁ * ‖Z - Z'‖ :=
      (abs_real_inner_le_norm _ _).trans
        (mul_le_mul ((norm_le_pi_norm _ i).trans (norm_mulRightAct_le_spectralNorm _ _))
          ((norm_le_pi_norm Z r).trans hZ) (norm_nonneg _)
          (mul_nonneg hW1_nn (norm_nonneg _)) |>.trans_eq (mul_one _))
    have h2 : |⟪mulRightAct Z' W₁ i, Z r - Z' r⟫| ≤ matrixSpectralNorm W₁ * ‖Z - Z'‖ :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul ((norm_le_pi_norm _ i).trans
        ((norm_mulRightAct_le_spectralNorm Z' W₁).trans
          ((mul_le_mul_of_nonneg_left hZ' hW1_nn).trans_eq (mul_one _))))
        (norm_le_pi_norm (Z - Z') r) (norm_nonneg _) hW1_nn)
    exact (abs_add_le _ _).trans (by linarith)
  have hl1 : ∑ r : Fin s, |p r - q r| ≤ 4 * matrixSpectralNorm W₁ * ‖Z - Z'‖ :=
    (softmaxVec_l1_lipschitz hs u v).trans (by
      have hsup := Finset.sup'_le (s := (Finset.univ : Finset (Fin s)))
        ⟨⟨0, hs⟩, Finset.mem_univ _⟩ (fun r ↦ |u r - v r|) fun r _ ↦ huv r
      linarith)
  have ht1 : ‖t₁‖ ≤ matrixSpectralNorm W₂ * (4 * matrixSpectralNorm W₁ * ‖Z - Z'‖) :=
    (norm_sum_smul_le_l1 _ _).trans (by
      have hZW2 : ‖mulRightAct Z W₂‖ ≤ matrixSpectralNorm W₂ :=
        (norm_mulRightAct_le_spectralNorm Z W₂).trans
          ((mul_le_mul_of_nonneg_left hZ hW2_nn).trans_eq (mul_one _))
      calc (∑ r, |p r - q r|) * ‖mulRightAct Z W₂‖
          ≤ (4 * matrixSpectralNorm W₁ * ‖Z - Z'‖) * matrixSpectralNorm W₂ :=
            mul_le_mul hl1 hZW2 (norm_nonneg _) (mul_nonneg (mul_nonneg (by norm_num) hW1_nn)
              (norm_nonneg _))
        _ = _ := by ring)
  have ht2 : ‖t₂‖ ≤ matrixSpectralNorm W₂ * ‖Z - Z'‖ := by
    have hq_prob := norm_sum_smul_le_of_prob (softmaxVec_nonneg v) (sum_softmaxVec hs v)
      (fun r ↦ mulRightAct Z W₂ r - mulRightAct Z' W₂ r)
    exact hq_prob.trans (by
      have heq : (fun r ↦ mulRightAct Z W₂ r - mulRightAct Z' W₂ r) = mulRightAct (Z - Z') W₂ :=
        (mulRightAct_sub_left Z Z' W₂).symm
      rw [heq]; exact norm_mulRightAct_le_spectralNorm _ _)
  rw [hsplit]; exact (norm_add_le t₁ t₂).trans (by linarith)

/-- Self-attention parameter stability on unit-ball activations ($\|Z\| \le 1$):
$\|\mathrm{Attn}(Z; W_1, W_2) - \mathrm{Attn}(Z; \hat{W}_1, \hat{W}_2)\| \le
2 \|W_2\|_2 \|Z (W_1 - \hat{W}_1)\| + \|Z (W_2 - \hat{W}_2)\|$. -/
theorem selfAttnBatch_param_stability {s n k : ℕ} (hs : 0 < s) {Z : BatchAct s n} (hZ : ‖Z‖ ≤ 1)
    (W₁ Ŵ₁ : Matrix (Fin n) (Fin n) ℝ) (W₂ Ŵ₂ : Matrix (Fin n) (Fin k) ℝ) :
    ‖selfAttnBatch Z W₁ W₂ - selfAttnBatch Z Ŵ₁ Ŵ₂‖ ≤
      2 * matrixSpectralNorm W₂ * ‖mulRightAct Z (W₁ - Ŵ₁)‖ + ‖mulRightAct Z (W₂ - Ŵ₂)‖ := by
  have hW2_nn := matrixSpectralNorm_nonneg W₂
  refine (pi_norm_le_iff_of_nonneg (add_nonneg
    (mul_nonneg (mul_nonneg zero_le_two hW2_nn) (norm_nonneg _)) (norm_nonneg _))).mpr fun i ↦ ?_
  let u : Fin s → ℝ := fun r ↦ ⟪mulRightAct Z W₁ i, Z r⟫
  let v : Fin s → ℝ := fun r ↦ ⟪mulRightAct Z Ŵ₁ i, Z r⟫
  let p := softmaxVec u; let q := softmaxVec v
  let t₁ := ∑ r : Fin s, (p r - q r) • mulRightAct Z W₂ r
  let t₂ := ∑ r : Fin s, q r • (mulRightAct Z W₂ r - mulRightAct Z Ŵ₂ r)
  have hsplit : (selfAttnBatch Z W₁ W₂ - selfAttnBatch Z Ŵ₁ Ŵ₂) i = t₁ + t₂ := by
    simp only [Pi.sub_apply, selfAttnBatch, t₁, t₂, p, q, u, v, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_; rw [sub_smul, smul_sub]; abel
  have huv : ∀ r : Fin s, |u r - v r| ≤ ‖mulRightAct Z (W₁ - Ŵ₁)‖ := fun r ↦ by
    have hd : u r - v r = ⟪mulRightAct Z (W₁ - Ŵ₁) i, Z r⟫ := by
      dsimp only [u, v]; rw [mulRightAct_sub_right, Pi.sub_apply, inner_sub_left]
    rw [hd]; exact (abs_real_inner_le_norm _ _).trans
      ((mul_le_mul (norm_le_pi_norm _ i) ((norm_le_pi_norm Z r).trans hZ) (norm_nonneg _)
        (norm_nonneg _)).trans_eq (mul_one _))
  have hl1 : ∑ r : Fin s, |p r - q r| ≤ 2 * ‖mulRightAct Z (W₁ - Ŵ₁)‖ :=
    (softmaxVec_l1_lipschitz hs u v).trans (by
      have hsup := Finset.sup'_le (s := (Finset.univ : Finset (Fin s)))
        ⟨⟨0, hs⟩, Finset.mem_univ _⟩ (fun r ↦ |u r - v r|) fun r _ ↦ huv r
      linarith)
  have ht1 : ‖t₁‖ ≤ 2 * matrixSpectralNorm W₂ * ‖mulRightAct Z (W₁ - Ŵ₁)‖ :=
    (norm_sum_smul_le_l1 _ _).trans (by
      have hZW2 : ‖mulRightAct Z W₂‖ ≤ matrixSpectralNorm W₂ :=
        (norm_mulRightAct_le_spectralNorm Z W₂).trans
          ((mul_le_mul_of_nonneg_left hZ hW2_nn).trans_eq (mul_one _))
      calc (∑ r, |p r - q r|) * ‖mulRightAct Z W₂‖
          ≤ (2 * ‖mulRightAct Z (W₁ - Ŵ₁)‖) * matrixSpectralNorm W₂ :=
            mul_le_mul hl1 hZW2 (norm_nonneg _) (mul_nonneg zero_le_two (norm_nonneg _))
        _ = _ := by ring)
  have ht2 : ‖t₂‖ ≤ ‖mulRightAct Z (W₂ - Ŵ₂)‖ := by
    have hq_prob := norm_sum_smul_le_of_prob (softmaxVec_nonneg v) (sum_softmaxVec hs v)
      (fun r ↦ mulRightAct Z W₂ r - mulRightAct Z Ŵ₂ r)
    exact hq_prob.trans (by
      have heq : (fun r ↦ mulRightAct Z W₂ r - mulRightAct Z Ŵ₂ r) = mulRightAct Z (W₂ - Ŵ₂) :=
        (mulRightAct_sub_right Z W₂ Ŵ₂).symm
      rw [heq])
  rw [hsplit]; exact (norm_add_le t₁ t₂).trans (by linarith)

/-- Three-matrix Transformer parameter block $(W_1, W_2, W_3)$ with
$W_1 \in \mathbb{R}^{n \times n}$, $W_2 \in \mathbb{R}^{n \times k}$,
$W_3 \in \mathbb{R}^{k \times n}$. -/
abbrev TransformerBlockMatrices (n k : ℕ) : Type :=
  Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin k) ℝ × Matrix (Fin k) (Fin n) ℝ

/-- Transformer layer mapping with unit-ball row normalization:
$T(Z; W) = \Pi_{\mathrm{norm}}\bigl(Z_0 + \sigma(\Pi_{\mathrm{norm}}(Z_0^{\mathrm{mid}} +
\mathrm{Attn}(Z; W_1, W_2))) W_3\bigr)$. -/
def transformerLayer {s n k : ℕ} (σ : ℝ → ℝ) (Z₀_out : BatchAct s n) (Z₀_mid : BatchAct s k)
    (Z : BatchAct s n) (W : TransformerBlockMatrices n k) : BatchAct s n :=
  unitBallRowProj (Z₀_out +
    mulRightAct (batchElemAct σ (unitBallRowProj (Z₀_mid + selfAttnBatch Z W.1 W.2.1))) W.2.2)

/-- Transformer layer input stability on unit-ball activations:
$M_3(W) = L_\sigma \|W_3\|_2 \|W_2\|_2 (1 + 4 \|W_1\|_2)$. -/
theorem transformer_input_stability {s n k : ℕ} (hs : 0 < s) {σ : ℝ → ℝ} {L_σ : ℝ≥0}
    (hσ : LipschitzWith L_σ σ) (Z₀_out : BatchAct s n) (Z₀_mid : BatchAct s k)
    {Z Z' : BatchAct s n} (hZ : ‖Z‖ ≤ 1) (hZ' : ‖Z'‖ ≤ 1) (W : TransformerBlockMatrices n k) :
    ‖transformerLayer σ Z₀_out Z₀_mid Z W - transformerLayer σ Z₀_out Z₀_mid Z' W‖ ≤
      (L_σ : ℝ) * matrixSpectralNorm W.2.2 * matrixSpectralNorm W.2.1 *
        (1 + 4 * matrixSpectralNorm W.1) * ‖Z - Z'‖ := by
  let midZ := unitBallRowProj (Z₀_mid + selfAttnBatch Z W.1 W.2.1)
  let midZ' := unitBallRowProj (Z₀_mid + selfAttnBatch Z' W.1 W.2.1)
  calc ‖transformerLayer σ Z₀_out Z₀_mid Z W - transformerLayer σ Z₀_out Z₀_mid Z' W‖
      ≤ ‖(Z₀_out + mulRightAct (batchElemAct σ midZ) W.2.2) -
          (Z₀_out + mulRightAct (batchElemAct σ midZ') W.2.2)‖ := norm_unitBallRowProj_sub_le _ _
    _ = ‖mulRightAct (batchElemAct σ midZ - batchElemAct σ midZ') W.2.2‖ := by
        rw [add_sub_add_left_eq_sub, mulRightAct_sub_left]
    _ ≤ matrixSpectralNorm W.2.2 * ‖batchElemAct σ midZ - batchElemAct σ midZ'‖ :=
        norm_mulRightAct_le_spectralNorm _ _
    _ ≤ matrixSpectralNorm W.2.2 * ((L_σ : ℝ) * ‖midZ - midZ'‖) :=
        mul_le_mul_of_nonneg_left (norm_batchElemAct_sub_le hσ _ _) (matrixSpectralNorm_nonneg _)
    _ ≤ matrixSpectralNorm W.2.2 * ((L_σ : ℝ) *
          ‖(Z₀_mid + selfAttnBatch Z W.1 W.2.1) - (Z₀_mid + selfAttnBatch Z' W.1 W.2.1)‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (norm_unitBallRowProj_sub_le _ _) L_σ.coe_nonneg) (matrixSpectralNorm_nonneg _)
    _ = matrixSpectralNorm W.2.2 * ((L_σ : ℝ) *
          ‖selfAttnBatch Z W.1 W.2.1 - selfAttnBatch Z' W.1 W.2.1‖) := by
        rw [add_sub_add_left_eq_sub]
    _ ≤ matrixSpectralNorm W.2.2 * ((L_σ : ℝ) *
          (matrixSpectralNorm W.2.1 * (1 + 4 * matrixSpectralNorm W.1) * ‖Z - Z'‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (selfAttnBatch_input_stability hs hZ hZ' W.1 W.2.1) L_σ.coe_nonneg)
          (matrixSpectralNorm_nonneg _)
    _ = _ := by ring

/-- Transformer layer parameter stability on unit-ball activations:
$\|T(Z; W) - T(Z; \hat{W})\| \le 2 L_\sigma \|W_2\|_2 \|W_3\|_2 \|Z (W_1 - \hat{W}_1)\| +
L_\sigma \|W_3\|_2 \|Z (W_2 - \hat{W}_2)\| + \|g_3(Z; \hat{W}) (W_3 - \hat{W}_3)\|$. -/
theorem transformer_param_stability {s n k : ℕ} (hs : 0 < s) {σ : ℝ → ℝ} {L_σ : ℝ≥0}
    (hσ : LipschitzWith L_σ σ) (Z₀_out : BatchAct s n) (Z₀_mid : BatchAct s k)
    {Z : BatchAct s n} (hZ : ‖Z‖ ≤ 1) (W Ŵ : TransformerBlockMatrices n k) :
    let g₃ := batchElemAct σ (unitBallRowProj (Z₀_mid + selfAttnBatch Z Ŵ.1 Ŵ.2.1))
    ‖transformerLayer σ Z₀_out Z₀_mid Z W - transformerLayer σ Z₀_out Z₀_mid Z Ŵ‖ ≤
      2 * (L_σ : ℝ) * matrixSpectralNorm W.2.1 * matrixSpectralNorm W.2.2 *
        ‖mulRightAct Z (W.1 - Ŵ.1)‖ +
      (L_σ : ℝ) * matrixSpectralNorm W.2.2 * ‖mulRightAct Z (W.2.1 - Ŵ.2.1)‖ +
      ‖mulRightAct g₃ (W.2.2 - Ŵ.2.2)‖ := by
  intro g₃
  let midW := unitBallRowProj (Z₀_mid + selfAttnBatch Z W.1 W.2.1)
  let midŴ := unitBallRowProj (Z₀_mid + selfAttnBatch Z Ŵ.1 Ŵ.2.1)
  have h1 : ‖transformerLayer σ Z₀_out Z₀_mid Z W - transformerLayer σ Z₀_out Z₀_mid Z Ŵ‖ ≤
      ‖mulRightAct (batchElemAct σ midW) W.2.2 - mulRightAct g₃ Ŵ.2.2‖ :=
    (norm_unitBallRowProj_sub_le _ _).trans_eq (by rw [add_sub_add_left_eq_sub])
  have h2 : ‖mulRightAct (batchElemAct σ midW) W.2.2 - mulRightAct g₃ W.2.2‖ ≤
      (L_σ : ℝ) * matrixSpectralNorm W.2.2 *
        ‖selfAttnBatch Z W.1 W.2.1 - selfAttnBatch Z Ŵ.1 Ŵ.2.1‖ := by
    calc ‖mulRightAct (batchElemAct σ midW) W.2.2 - mulRightAct g₃ W.2.2‖
        = ‖mulRightAct (batchElemAct σ midW - batchElemAct σ midŴ) W.2.2‖ := by
          rw [mulRightAct_sub_left]
      _ ≤ matrixSpectralNorm W.2.2 * ‖batchElemAct σ midW - batchElemAct σ midŴ‖ :=
          norm_mulRightAct_le_spectralNorm _ _
      _ ≤ matrixSpectralNorm W.2.2 * ((L_σ : ℝ) * ‖midW - midŴ‖) :=
          mul_le_mul_of_nonneg_left (norm_batchElemAct_sub_le hσ _ _) (matrixSpectralNorm_nonneg _)
      _ ≤ matrixSpectralNorm W.2.2 * ((L_σ : ℝ) *
            ‖(Z₀_mid + selfAttnBatch Z W.1 W.2.1) - (Z₀_mid + selfAttnBatch Z Ŵ.1 Ŵ.2.1)‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (norm_unitBallRowProj_sub_le _ _) L_σ.coe_nonneg) (matrixSpectralNorm_nonneg _)
      _ = (L_σ : ℝ) * matrixSpectralNorm W.2.2 *
            ‖selfAttnBatch Z W.1 W.2.1 - selfAttnBatch Z Ŵ.1 Ŵ.2.1‖ := by
          rw [add_sub_add_left_eq_sub]; ring
  have h3 := h2.trans (mul_le_mul_of_nonneg_left
    (selfAttnBatch_param_stability hs hZ W.1 Ŵ.1 W.2.1 Ŵ.2.1)
    (mul_nonneg L_σ.coe_nonneg (matrixSpectralNorm_nonneg _)))
  have h4 : mulRightAct g₃ W.2.2 - mulRightAct g₃ Ŵ.2.2 = mulRightAct g₃ (W.2.2 - Ŵ.2.2) :=
    (mulRightAct_sub_right _ _ _).symm
  have htri := norm_sub_le_norm_sub_add_norm_sub (mulRightAct (batchElemAct σ midW) W.2.2)
    (mulRightAct g₃ W.2.2) (mulRightAct g₃ Ŵ.2.2)
  rw [h4] at htri; linarith

/-- Finite-depth Transformer class $\mathcal{F}_{\mathrm{trans}, K}$ with skip embeddings
$Z \mapsto (Z, Z_0^{\mathrm{mid}}(Z))$. -/
def transformerFiniteDepthClass {s n k : ℕ} (σ : ℝ → ℝ) (Z₀_mid : BatchAct s n → BatchAct s k)
    (B₁ B₂ B₃ : ℕ → ℝ) (K : ℕ) : Set (BatchAct s n → BatchAct s n) :=
  {f | ∃ W : ℕ → TransformerBlockMatrices n k,
    (∀ i < K, matrixTwoOneNorm (W i).1 ≤ B₁ i ∧ matrixTwoOneNorm (W i).2.1 ≤ B₂ i ∧
      matrixTwoOneNorm (W i).2.2 ≤ B₃ i) ∧
    f = fun Z ↦ evalLayers (fun _ ↦ transformerLayer σ Z (Z₀_mid Z)) K Z W}

/-- Infinite-depth union Transformer class
$\mathcal{F}_{\mathrm{trans}} = \bigcup_{K \ge 1} \mathcal{F}_{\mathrm{trans}, K}$. -/
def transformerInfiniteDepthUnionClass {s n k : ℕ} (σ : ℝ → ℝ)
    (Z₀_mid : BatchAct s n → BatchAct s k) (B₁ B₂ B₃ : ℕ → ℝ) :
    Set (BatchAct s n → BatchAct s n) :=
  ⋃ K ≥ 1, transformerFiniteDepthClass σ Z₀_mid B₁ B₂ B₃ K

/-- Layer-wise Transformer decay factor $\gamma_j = L_\sigma B_{j2} B_{j3} (1 + 4 B_{j1})$. -/
def transformerDecayFactor (L_σ : ℝ) (B₁ B₂ B₃ : ℕ → ℝ) (j : ℕ) : ℝ :=
  L_σ * B₂ j * B₃ j * (1 + 4 * B₁ j)

/-- Layer-wise Transformer inner complexity term
$T_i = (2 L_\sigma B_{i1} B_{i2} B_{i3})^{2/3} + (L_\sigma B_{i2} B_{i3})^{2/3} +
(L_\sigma B_{i3})^{2/3}$. -/
def transformerInnerTerm (L_σ : ℝ) (B₁ B₂ B₃ : ℕ → ℝ) (i : ℕ) : ℝ :=
  (2 * L_σ * B₁ i * B₂ i * B₃ i) ^ (2 / 3 : ℝ) +
  (L_σ * B₂ i * B₃ i) ^ (2 / 3 : ℝ) +
  (L_σ * B₃ i) ^ (2 / 3 : ℝ)

/-- Finite-depth Transformer complexity constant
$C_{\mathrm{trans}, K} = \Bigl(\sum_{i < K} \bigl(\prod_{j=i+1}^{K-1} \gamma_j\bigr)^{2/3}
T_i\Bigr)^3$. -/
def transformerFiniteComplexity (L_σ : ℝ) (B₁ B₂ B₃ : ℕ → ℝ) (K : ℕ) : ℝ :=
  (∑ i ∈ Finset.range K,
    (∏ j ∈ Finset.Ico (i + 1) K, transformerDecayFactor L_σ B₁ B₂ B₃ j) ^ (2 / 3 : ℝ) *
      transformerInnerTerm L_σ B₁ B₂ B₃ i) ^ 3

private lemma sum_range_three_mul (K : ℕ) (f : ℕ → ℝ) :
    ∑ t ∈ Finset.range (3 * K), f t =
      ∑ i ∈ Finset.range K, (f (3 * i) + f (3 * i + 1) + f (3 * i + 2)) := by
  induction K with
  | zero => simp
  | succ K' ih =>
    rw [mul_add, mul_one, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      ih, Finset.sum_range_succ]; ring

private lemma matrixTwoOneNorm_reindex {a₁ a₂ b₁ b₂ : ℕ} (ea : Fin a₁ ≃ Fin a₂)
    (eb : Fin b₁ ≃ Fin b₂) (M : Matrix (Fin a₁) (Fin b₁) ℝ) :
    matrixTwoOneNorm (Matrix.reindex ea eb M) = matrixTwoOneNorm M := by
  rw [matrixTwoOneNorm_def, matrixTwoOneNorm_def]
  refine Fintype.sum_equiv eb.symm _ _ fun j ↦ ?_
  have hsq : ‖WithLp.toLp 2 (fun i ↦ (Matrix.reindex ea eb M) i j)‖ ^ 2 =
      ‖WithLp.toLp 2 (fun i ↦ M i (eb.symm j))‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, Matrix.reindex_apply, Matrix.submatrix_apply]
    exact Fintype.sum_equiv ea.symm _ _ fun _ ↦ rfl
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- **Finite-depth Transformer covering number theorem** (via `exists_step_tree_cover`). -/
theorem transformer_finite_depth_covering {s n k N : ℕ} (hs : 0 < s) (hN : 0 < N)
    {σ : ℝ → ℝ} {L_σ : ℝ≥0} (hσ : LipschitzWith L_σ σ) (hσ0 : σ 0 = 0)
    (Z₀_mid : BatchAct s n → BatchAct s k)
    {B₁ B₂ B₃ : ℕ → ℝ} (hB1 : ∀ i, 0 ≤ B₁ i) (hB2 : ∀ i, 0 ≤ B₂ i) (hB3 : ∀ i, 0 ≤ B₃ i)
    (Z_sample : Fin N → BatchAct s n) (hZ : ∀ j, ‖Z_sample j‖ ≤ 1) (K : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : Finset (BatchAct s n → BatchAct s n),
      C.Nonempty ∧
      IsEmpiricalNet (transformerFiniteDepthClass σ Z₀_mid B₁ B₂ B₃ K) ε Z_sample C ∧
      Real.log (C.card : ℝ) ≤
        384 * (transformerFiniteComplexity (L_σ : ℝ) B₁ B₂ B₃ K / ε ^ 2) *
          Real.log (2 * ((max n k : ℝ) + 1) * ((s : ℝ) * (N : ℝ))) := by
  classical
  let nRow : ℕ → ℕ := fun t ↦ if t % 3 = 2 then k else n
  let nCol : ℕ → ℕ := fun t ↦ if t % 3 = 1 then k else n
  let Traj := ∀ r : ℕ, Matrix (Fin (nRow r)) (Fin (nCol r)) ℝ
  have hr0 : ∀ i, nRow (3 * i) = n := fun i ↦ by dsimp [nRow]; simp [show (3 * i) % 3 = 0 by omega]
  have hc0 : ∀ i, nCol (3 * i) = n := fun i ↦ by dsimp [nCol]; simp [show (3 * i) % 3 = 0 by omega]
  have hr1 : ∀ i, nRow (3 * i + 1) = n := fun i ↦ by
    dsimp [nRow]; simp [show (3 * i + 1) % 3 = 1 by omega]
  have hc1 : ∀ i, nCol (3 * i + 1) = k := fun i ↦ by
    dsimp [nCol]; simp [show (3 * i + 1) % 3 = 1 by omega]
  have hr2 : ∀ i, nRow (3 * i + 2) = k := fun i ↦ by
    dsimp [nRow]; simp [show (3 * i + 2) % 3 = 2 by omega]
  have hc2 : ∀ i, nCol (3 * i + 2) = n := fun i ↦ by
    dsimp [nCol]; simp [show (3 * i + 2) % 3 = 2 by omega]
  let get1 : Traj → ℕ → Matrix (Fin n) (Fin n) ℝ := fun X i ↦
    Matrix.reindex (finCongr (hr0 i)) (finCongr (hc0 i)) (X (3 * i))
  let get2 : Traj → ℕ → Matrix (Fin n) (Fin k) ℝ := fun X i ↦
    Matrix.reindex (finCongr (hr1 i)) (finCongr (hc1 i)) (X (3 * i + 1))
  let get3 : Traj → ℕ → Matrix (Fin k) (Fin n) ℝ := fun X i ↦
    Matrix.reindex (finCongr (hr2 i)) (finCongr (hc2 i)) (X (3 * i + 2))
  let dec : Traj → ℕ → TransformerBlockMatrices n k := fun X i ↦ (get1 X i, get2 X i, get3 X i)
  let enc : (ℕ → TransformerBlockMatrices n k) → Traj := fun W t ↦
    if h0 : t % 3 = 0 then
      Matrix.reindex (finCongr (by dsimp [nRow]; simp [h0]))
        (finCongr (by dsimp [nCol]; simp [h0])) (W (t / 3)).1
    else if h1 : t % 3 = 1 then
      Matrix.reindex (finCongr (by dsimp [nRow]; simp [h1]))
        (finCongr (by dsimp [nCol]; simp [h1])) (W (t / 3)).2.1
    else
      Matrix.reindex (finCongr (by dsimp [nRow]; simp [show t % 3 = 2 by omega]))
        (finCongr (by dsimp [nCol]; simp [show t % 3 = 2 by omega])) (W (t / 3)).2.2
  let evalT : ℕ → BatchAct s n → (ℕ → TransformerBlockMatrices n k) → BatchAct s n := fun i Z W ↦
    evalLayers (fun _ ↦ transformerLayer σ Z (Z₀_mid Z)) i Z W
  have hevalT_norm : ∀ i j W, ‖evalT i (Z_sample j) W‖ ≤ 1 := fun i j W ↦ by
    cases i with
    | zero => exact hZ j
    | succ i => exact norm_unitBallRowProj_le_one _
  let feat : (t : ℕ) → Traj → Fin N → BatchAct s (nRow t) := fun t X j ↦
    if h2 : t % 3 = 2 then
      fun r ↦ WithLp.toLp 2 fun c ↦
        (batchElemAct σ (unitBallRowProj (Z₀_mid (Z_sample j) +
          selfAttnBatch (evalT (t / 3) (Z_sample j) (dec X))
            (get1 X (t / 3)) (get2 X (t / 3)))) r).ofLp
          ((finCongr (by dsimp [nRow]; simp [h2])) c)
    else
      fun r ↦ WithLp.toLp 2 fun c ↦
        (evalT (t / 3) (Z_sample j) (dec X) r).ofLp
          ((finCongr (by dsimp [nRow]; simp [h2])) c)
  have hfeat_lt : ∀ t < 3 * K, ∀ X₁ X₂ : Traj, (∀ r < t, X₁ r = X₂ r) →
      ∀ j, feat t X₁ j = feat t X₂ j := fun t _ X₁ X₂ h j ↦ by
    have hlay : evalT (t / 3) (Z_sample j) (dec X₁) = evalT (t / 3) (Z_sample j) (dec X₂) :=
      evalLayers_congr_lt _ _ fun i hi ↦ by
        have h1 : X₁ (3 * i) = X₂ (3 * i) := h (3 * i) (by omega)
        have h2 : X₁ (3 * i + 1) = X₂ (3 * i + 1) := h (3 * i + 1) (by omega)
        have h3 : X₁ (3 * i + 2) = X₂ (3 * i + 2) := h (3 * i + 2) (by omega)
        simp [dec, get1, get2, get3, h1, h2, h3]
    dsimp only [feat]; split_ifs with h2
    · have hg1 : get1 X₁ (t / 3) = get1 X₂ (t / 3) := by
        simp [get1, h (3 * (t / 3)) (by omega)]
      have hg2 : get2 X₁ (t / 3) = get2 X₂ (t / 3) := by
        simp [get2, h (3 * (t / 3) + 1) (by omega)]
      simp [hlay, hg1, hg2]
    · simp [hlay]
  let B_Wstep : ℕ → ℝ := fun t ↦
    if t % 3 = 0 then B₁ (t / 3) else if t % 3 = 1 then B₂ (t / 3) else B₃ (t / 3)
  let B_Zstep : ℕ → ℝ := fun t ↦ if t % 3 = 2 then (L_σ : ℝ) else 1
  let prodTail : ℕ → ℝ := fun i ↦
    ∏ j ∈ Finset.Ico (i + 1) K, transformerDecayFactor (L_σ : ℝ) B₁ B₂ B₃ j
  let cstep : ℕ → ℝ := fun t ↦ prodTail (t / 3) *
    (if t % 3 = 0 then 2 * (L_σ : ℝ) * B₂ (t / 3) * B₃ (t / 3)
     else if t % 3 = 1 then (L_σ : ℝ) * B₃ (t / 3) else 1)
  have hprod_nn : ∀ i, 0 ≤ prodTail i := fun i ↦
    Finset.prod_nonneg fun j _ ↦ by
      dsimp [transformerDecayFactor]
      exact mul_nonneg (mul_nonneg (mul_nonneg L_σ.coe_nonneg (hB2 j)) (hB3 j))
        (by linarith [hB1 j])
  have hnorm_congr : ∀ {a b : ℕ} (h : a = b) (v : EuclideanSpace ℝ (Fin b)),
      ‖WithLp.toLp 2 (fun c : Fin a ↦ v.ofLp (finCongr h c))‖ = ‖v‖ := fun h v ↦ by
    subst h; rfl
  have hfeat_norm : ∀ t < 3 * K, ∀ X : Traj,
      (∀ r < t, matrixTwoOneNorm (X r) ≤ B_Wstep r) → ∀ j, ‖feat t X j‖ ≤ B_Zstep t := by
    intro t _ X _ j; dsimp only [feat, B_Zstep]; split_ifs with h2
    · refine (pi_norm_le_iff_of_nonneg L_σ.coe_nonneg).mpr fun r ↦ ?_
      rw [hnorm_congr]
      exact (norm_le_pi_norm _ r).trans ((norm_batchElemAct_le hσ hσ0 _).trans
        ((mul_le_mul_of_nonneg_left (norm_unitBallRowProj_le_one _) L_σ.coe_nonneg).trans_eq
          (mul_one _)))
    · refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun r ↦ ?_
      rw [hnorm_congr]; exact (norm_le_pi_norm _ r).trans (hevalT_norm (t / 3) j (dec X))
  obtain ⟨Net, hNe, hVal, hCov, hLog⟩ := exists_step_tree_cover hs hN (S := 3 * K)
    (mMax := max n k) (nRow := nRow) (nCol := nCol)
    (fun t _ ↦ by dsimp [nCol]; split_ifs <;> [exact le_max_right n k; exact le_max_left n k])
    feat hfeat_lt (B_Z := B_Zstep) (B_W := B_Wstep) (c := cstep)
    (fun t _ ↦ by dsimp [B_Zstep]; split_ifs <;> positivity)
    (fun t _ ↦ by dsimp [B_Wstep]; split_ifs <;> [exact hB1 _; exact hB2 _; exact hB3 _])
    (fun t _ ↦ mul_nonneg (hprod_nn _) (by
      split_ifs <;> [exact mul_nonneg (mul_nonneg (mul_nonneg zero_le_two L_σ.coe_nonneg) (hB2 _))
        (hB3 _); exact mul_nonneg L_σ.coe_nonneg (hB3 _); exact zero_le_one]))
    hfeat_norm hε
  have hdec_val : ∀ X ∈ Net, ∀ i < K, matrixTwoOneNorm (dec X i).1 ≤ B₁ i ∧
      matrixTwoOneNorm (dec X i).2.1 ≤ B₂ i ∧ matrixTwoOneNorm (dec X i).2.2 ≤ B₃ i :=
    fun X hX i hi ↦ by
      have h0 := (hVal X hX).1 (3 * i) (by omega)
      have h1 := (hVal X hX).1 (3 * i + 1) (by omega)
      have h2 := (hVal X hX).1 (3 * i + 2) (by omega)
      simp only [B_Wstep, show (3 * i) % 3 = 0 by omega, show (3 * i) / 3 = i by omega,
        show (3 * i + 1) % 3 = 1 by omega, show (3 * i + 1) / 3 = i by omega,
        show (3 * i + 2) % 3 = 2 by omega, show (3 * i + 2) / 3 = i by omega, ↓reduceIte,
        OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, one_ne_zero] at h0 h1 h2
      refine ⟨?_, ?_, ?_⟩
      · dsimp only [dec, get1]; rwa [matrixTwoOneNorm_reindex]
      · dsimp only [dec, get2]; rwa [matrixTwoOneNorm_reindex]
      · dsimp only [dec, get3]; rwa [matrixTwoOneNorm_reindex]
  let C := Net.image fun X Z ↦ evalT K Z (dec X)
  refine ⟨C, hNe.image _, ⟨fun g hg ↦ ?_, fun f hf ↦ ?_⟩, ?_⟩
  · rcases Finset.mem_image.mp (Finset.mem_coe.mp hg) with ⟨X, hX, rfl⟩
    exact ⟨dec X, hdec_val X hX, rfl⟩
  · obtain ⟨W, hW, rfl⟩ := hf
    obtain ⟨X, hX, herr⟩ := hCov (enc W) fun t ht ↦ by
      have hmod : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2 := by omega
      rcases hmod with h0 | h1 | h2
      · simp only [enc, B_Wstep, h0, ↓reduceDIte, ↓reduceIte, matrixTwoOneNorm_reindex]
        exact (hW (t / 3) (by omega)).1
      · simp only [enc, B_Wstep, h1, one_ne_zero, ↓reduceDIte, ↓reduceIte, matrixTwoOneNorm_reindex]
        exact (hW (t / 3) (by omega)).2.1
      · simp only [enc, B_Wstep, h2, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceDIte,
          ↓reduceIte, matrixTwoOneNorm_reindex]
        exact (hW (t / 3) (by omega)).2.2
    refine ⟨_, Finset.mem_image_of_mem _ hX, fun j ↦ ?_⟩
    have hmul_reindex : ∀ {a₁ a₂ b₁ b₂ : ℕ} (ha : a₁ = a₂) (hb : b₁ = b₂)
        (Z : BatchAct s a₂) (M : Matrix (Fin a₁) (Fin b₁) ℝ),
        ‖mulRightAct (fun r ↦ WithLp.toLp 2 fun c : Fin a₁ ↦ (Z r).ofLp (finCongr ha c)) M‖ =
          ‖mulRightAct Z (Matrix.reindex (finCongr ha) (finCongr hb) M)‖ := by
      intro a₁ a₂ b₁ b₂ ha hb Z M; subst ha; subst hb; rfl
    have hstep_norm_eq : ∀ i,
        ‖mulRightAct (feat (3 * i) X j) (enc W (3 * i) - X (3 * i))‖ =
          ‖mulRightAct (evalT i (Z_sample j) (dec X)) ((W i).1 - (dec X i).1)‖ ∧
        ‖mulRightAct (feat (3 * i + 1) X j) (enc W (3 * i + 1) - X (3 * i + 1))‖ =
          ‖mulRightAct (evalT i (Z_sample j) (dec X)) ((W i).2.1 - (dec X i).2.1)‖ ∧
        ‖mulRightAct (feat (3 * i + 2) X j) (enc W (3 * i + 2) - X (3 * i + 2))‖ =
          ‖mulRightAct (batchElemAct σ (unitBallRowProj (Z₀_mid (Z_sample j) +
            selfAttnBatch (evalT i (Z_sample j) (dec X)) (dec X i).1 (dec X i).2.1)))
            ((W i).2.2 - (dec X i).2.2)‖ := fun i ↦ by
      refine ⟨?_, ?_, ?_⟩
      · have h0 : (3 * i) % 3 = 0 := by omega
        have hd : (3 * i) / 3 = i := by omega
        have hne : (3 * i) % 3 ≠ 2 := by omega
        simp only [feat, hne, ↓reduceDIte, hd]
        rw [hmul_reindex (hr0 i) (hc0 i)]
        congr 2; ext p q; simp [enc, h0, hd, dec, get1]
      · have h1 : (3 * i + 1) % 3 = 1 := by omega
        have hd : (3 * i + 1) / 3 = i := by omega
        have hne2 : (3 * i + 1) % 3 ≠ 2 := by omega
        simp only [feat, hne2, ↓reduceDIte, hd]
        rw [hmul_reindex (hr1 i) (hc1 i)]
        congr 2; ext p q; simp [enc, h1, hd, dec, get2]
      · have h2 : (3 * i + 2) % 3 = 2 := by omega
        have hd : (3 * i + 2) / 3 = i := by omega
        simp only [feat, h2, ↓reduceDIte, hd]
        rw [hmul_reindex (hr2 i) (hc2 i)]
        congr 2; ext p q; simp [enc, h2, hd, dec, get3]
    have hdiff_ind : ∀ m ≤ K, ‖evalT m (Z_sample j) W - evalT m (Z_sample j) (dec X)‖ ≤
        ∑ i ∈ Finset.range m,
          (∏ r ∈ Finset.Ico (i + 1) m, transformerDecayFactor (L_σ : ℝ) B₁ B₂ B₃ r) *
          (2 * (L_σ : ℝ) * B₂ i * B₃ i *
            ‖mulRightAct (evalT i (Z_sample j) (dec X)) ((W i).1 - (dec X i).1)‖ +
          (L_σ : ℝ) * B₃ i *
            ‖mulRightAct (evalT i (Z_sample j) (dec X)) ((W i).2.1 - (dec X i).2.1)‖ +
          ‖mulRightAct (batchElemAct σ (unitBallRowProj (Z₀_mid (Z_sample j) +
            selfAttnBatch (evalT i (Z_sample j) (dec X)) (dec X i).1 (dec X i).2.1)))
            ((W i).2.2 - (dec X i).2.2)‖) := by
      intro m hm; induction m with
      | zero => simp [evalT]
      | succ m ih =>
        have hprev := ih (Nat.le_of_succ_le hm)
        have hWm := hW m hm
        have hM3 : (L_σ : ℝ) * matrixSpectralNorm (W m).2.2 * matrixSpectralNorm (W m).2.1 *
            (1 + 4 * matrixSpectralNorm (W m).1) ≤ transformerDecayFactor (L_σ : ℝ) B₁ B₂ B₃ m := by
          have hs1 := (matrixSpectralNorm_le_twoOneNorm (W m).1).trans hWm.1
          have hs2 := (matrixSpectralNorm_le_twoOneNorm (W m).2.1).trans hWm.2.1
          have hs3 := (matrixSpectralNorm_le_twoOneNorm (W m).2.2).trans hWm.2.2
          dsimp only [transformerDecayFactor]
          have h12 : (L_σ : ℝ) * matrixSpectralNorm (W m).2.2 * matrixSpectralNorm (W m).2.1 ≤
              (L_σ : ℝ) * B₂ m * B₃ m := by
            have := mul_le_mul (mul_le_mul_of_nonneg_left hs3 L_σ.coe_nonneg) hs2
              (matrixSpectralNorm_nonneg _) (mul_nonneg L_σ.coe_nonneg (hB3 m))
            linarith
          exact mul_le_mul h12 (by linarith) (by linarith [matrixSpectralNorm_nonneg (W m).1])
            (mul_nonneg (mul_nonneg L_σ.coe_nonneg (hB2 m)) (hB3 m))
        have hin := (transformer_input_stability hs hσ (Z_sample j) (Z₀_mid (Z_sample j))
          (hevalT_norm m j W) (hevalT_norm m j (dec X)) (W m)).trans
          (mul_le_mul_of_nonneg_right hM3 (norm_nonneg _))
        have hpar := transformer_param_stability hs hσ (Z_sample j) (Z₀_mid (Z_sample j))
          (hevalT_norm m j (dec X)) (W m) (dec X m)
        have hs2 := (matrixSpectralNorm_le_twoOneNorm (W m).2.1).trans hWm.2.1
        have hs3 := (matrixSpectralNorm_le_twoOneNorm (W m).2.2).trans hWm.2.2
        have hpar_le : ‖transformerLayer σ (Z_sample j) (Z₀_mid (Z_sample j))
              (evalT m (Z_sample j) (dec X)) (W m) -
            transformerLayer σ (Z_sample j) (Z₀_mid (Z_sample j))
              (evalT m (Z_sample j) (dec X)) (dec X m)‖ ≤
            2 * (L_σ : ℝ) * B₂ m * B₃ m *
              ‖mulRightAct (evalT m (Z_sample j) (dec X)) ((W m).1 - (dec X m).1)‖ +
            (L_σ : ℝ) * B₃ m *
              ‖mulRightAct (evalT m (Z_sample j) (dec X)) ((W m).2.1 - (dec X m).2.1)‖ +
            ‖mulRightAct (batchElemAct σ (unitBallRowProj (Z₀_mid (Z_sample j) +
              selfAttnBatch (evalT m (Z_sample j) (dec X)) (dec X m).1 (dec X m).2.1)))
              ((W m).2.2 - (dec X m).2.2)‖ := by
          have hc1 : 2 * (L_σ : ℝ) * matrixSpectralNorm (W m).2.1 * matrixSpectralNorm (W m).2.2 ≤
              2 * (L_σ : ℝ) * B₂ m * B₃ m := mul_le_mul
            (mul_le_mul_of_nonneg_left hs2 (by positivity)) hs3 (matrixSpectralNorm_nonneg _)
            (mul_nonneg (by positivity) (hB2 m))
          have hc2 : (L_σ : ℝ) * matrixSpectralNorm (W m).2.2 ≤ (L_σ : ℝ) * B₃ m :=
            mul_le_mul_of_nonneg_left hs3 L_σ.coe_nonneg
          linarith [hpar,
            mul_le_mul_of_nonneg_right hc1 (norm_nonneg
              (mulRightAct (evalT m (Z_sample j) (dec X)) ((W m).1 - (dec X m).1))),
            mul_le_mul_of_nonneg_right hc2 (norm_nonneg
              (mulRightAct (evalT m (Z_sample j) (dec X)) ((W m).2.1 - (dec X m).2.1)))]
        have hdec_nn : 0 ≤ transformerDecayFactor (L_σ : ℝ) B₁ B₂ B₃ m := by
          dsimp [transformerDecayFactor]
          exact mul_nonneg (mul_nonneg (mul_nonneg L_σ.coe_nonneg (hB2 m)) (hB3 m))
            (by linarith [hB1 m])
        rw [Finset.sum_range_succ, Finset.Ico_self, Finset.prod_empty, one_mul]
        refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add
          ((hin.trans (mul_le_mul_of_nonneg_left hprev hdec_nn)).trans_eq ?_) hpar_le)
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [← mul_assoc, mul_comm (transformerDecayFactor _ _ _ _ m),
          ← Finset.prod_Ico_succ_top (Nat.succ_le_of_lt (Finset.mem_range.mp hi))]
    refine (hdiff_ind K le_rfl).trans ((le_of_eq ?_).trans (herr j))
    rw [sum_range_three_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    obtain ⟨he0, he1, he2⟩ := hstep_norm_eq i
    rw [he0, he1, he2]
    simp only [cstep, prodTail, show (3 * i) % 3 = 0 by omega, show (3 * i) / 3 = i by omega,
      show (3 * i + 1) % 3 = 1 by omega, show (3 * i + 1) / 3 = i by omega,
      show (3 * i + 2) % 3 = 2 by omega, show (3 * i + 2) / 3 = i by omega, ↓reduceIte,
      OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, one_ne_zero, mul_one]; ring
  · have hpos : (0 : ℝ) < C.card := by exact_mod_cast (hNe.image _).card_pos
    have hcard : (C.card : ℝ) ≤ Net.card := by exact_mod_cast (Finset.card_image_le : C.card ≤ _)
    have hsum_eq : ∑ t ∈ Finset.range (3 * K), (B_Zstep t * B_Wstep t * cstep t) ^ (2 / 3 : ℝ) =
        ∑ i ∈ Finset.range K, (prodTail i) ^ (2 / 3 : ℝ) *
          transformerInnerTerm (L_σ : ℝ) B₁ B₂ B₃ i := by
      rw [sum_range_three_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [B_Zstep, B_Wstep, cstep, transformerInnerTerm,
        show (3 * i) % 3 = 0 by omega, show (3 * i) / 3 = i by omega,
        show (3 * i + 1) % 3 = 1 by omega, show (3 * i + 1) / 3 = i by omega,
        show (3 * i + 2) % 3 = 2 by omega, show (3 * i + 2) / 3 = i by omega, ↓reduceIte,
        OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, one_ne_zero,
        show (0 : ℕ) ≠ 2 by omega, show (1 : ℕ) ≠ 2 by omega, one_mul, mul_one]
      have h0 : B₁ i * (prodTail i * (2 * (L_σ : ℝ) * B₂ i * B₃ i)) =
          prodTail i * (2 * (L_σ : ℝ) * B₁ i * B₂ i * B₃ i) := by ring
      have h1 : B₂ i * (prodTail i * ((L_σ : ℝ) * B₃ i)) =
          prodTail i * ((L_σ : ℝ) * B₂ i * B₃ i) := by ring
      have h2 : (L_σ : ℝ) * B₃ i * prodTail i = prodTail i * ((L_σ : ℝ) * B₃ i) := by ring
      have ha0 : 0 ≤ 2 * (L_σ : ℝ) * B₁ i * B₂ i * B₃ i :=
        mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two L_σ.coe_nonneg) (hB1 i))
          (hB2 i)) (hB3 i)
      have ha1 : 0 ≤ (L_σ : ℝ) * B₂ i * B₃ i :=
        mul_nonneg (mul_nonneg L_σ.coe_nonneg (hB2 i)) (hB3 i)
      have ha2 : 0 ≤ (L_σ : ℝ) * B₃ i := mul_nonneg L_σ.coe_nonneg (hB3 i)
      rw [h0, h1, h2, Real.mul_rpow (hprod_nn i) ha0, Real.mul_rpow (hprod_nn i) ha1,
        Real.mul_rpow (hprod_nn i) ha2]
      ring
    exact (Real.log_le_log hpos hcard).trans (by
      simpa [hsum_eq, transformerFiniteComplexity, prodTail] using hLog)

/-- **Exponentially decaying weight bounds:** if
$\max\{B_{i1}, B_{i2}, B_{i3}\} \le C_W \rho^i$ with $\rho \in (0, 1)$, then
$\gamma_j^{2/3} \le C_\gamma \rho^{4j/3}$, $T_i \le C_T \rho^{2i/3}$, and
`transformerFiniteComplexity` is uniformly bounded over all depths `K : ℕ`. -/
theorem transformer_exp_decay_complexity_bound {L_σ C_W ρ : ℝ} (hL : 0 ≤ L_σ) (hCW : 0 ≤ C_W)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {B₁ B₂ B₃ : ℕ → ℝ} (hB1 : ∀ i, 0 ≤ B₁ i) (hB2 : ∀ i, 0 ≤ B₂ i)
    (hB3 : ∀ i, 0 ≤ B₃ i) (hdecay : ∀ i, B₁ i ≤ C_W * ρ ^ i ∧ B₂ i ≤ C_W * ρ ^ i ∧
      B₃ i ≤ C_W * ρ ^ i) :
    let C_γ := (L_σ * C_W ^ 2 * (1 + 4 * C_W)) ^ (2 / 3 : ℝ)
    let C_T := (2 * L_σ * C_W ^ 3) ^ (2 / 3 : ℝ) + (L_σ * C_W ^ 2) ^ (2 / 3 : ℝ) +
      (L_σ * C_W) ^ (2 / 3 : ℝ)
    (∀ j, (transformerDecayFactor L_σ B₁ B₂ B₃ j) ^ (2 / 3 : ℝ) ≤ C_γ * (ρ ^ (4 / 3 : ℝ)) ^ j) ∧
    (∀ i, transformerInnerTerm L_σ B₁ B₂ B₃ i ≤ C_T * (ρ ^ (2 / 3 : ℝ)) ^ i) ∧
    ∃ M_tr : ℝ, 0 ≤ M_tr ∧ ∀ K, transformerFiniteComplexity L_σ B₁ B₂ B₃ K ≤ M_tr := by
  intro C_γ C_T
  have hρ_pow_le1 : ∀ j : ℕ, ρ ^ j ≤ 1 := fun j ↦ pow_le_one₀ hρ0.le hρ1.le
  have hγ_bd : ∀ j, (transformerDecayFactor L_σ B₁ B₂ B₃ j) ^ (2 / 3 : ℝ) ≤
      C_γ * (ρ ^ (4 / 3 : ℝ)) ^ j := fun j ↦ by
    have hfac : transformerDecayFactor L_σ B₁ B₂ B₃ j ≤
        (L_σ * C_W ^ 2 * (1 + 4 * C_W)) * (ρ ^ 2) ^ j := by
      dsimp only [transformerDecayFactor]
      have hd := hdecay j
      have h1 : B₂ j * B₃ j ≤ C_W ^ 2 * (ρ ^ 2) ^ j :=
        (mul_le_mul hd.2.1 hd.2.2 (hB3 j) (by positivity)).trans_eq
          (by rw [← pow_mul, mul_comm 2 j, pow_mul, pow_two, pow_two]; ring)
      have h2 : 1 + 4 * B₁ j ≤ 1 + 4 * C_W := by
        have := hd.1.trans ((mul_le_mul_of_nonneg_left (hρ_pow_le1 j) hCW).trans_eq (mul_one _))
        linarith
      calc L_σ * B₂ j * B₃ j * (1 + 4 * B₁ j)
          = L_σ * (B₂ j * B₃ j) * (1 + 4 * B₁ j) := by ring
        _ ≤ L_σ * (C_W ^ 2 * (ρ ^ 2) ^ j) * (1 + 4 * C_W) := mul_le_mul
            (mul_le_mul_of_nonneg_left h1 hL) h2 (by linarith [hB1 j]) (by positivity)
        _ = _ := by ring
    refine (Real.rpow_le_rpow (by dsimp [transformerDecayFactor]; exact mul_nonneg (mul_nonneg
      (mul_nonneg hL (hB2 j)) (hB3 j)) (by linarith [hB1 j])) hfac (by norm_num)).trans_eq ?_
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast (ρ ^ 2) j,
      ← Real.rpow_natCast ρ 2, ← Real.rpow_mul hρ0.le, ← Real.rpow_mul hρ0.le,
      ← Real.rpow_natCast (ρ ^ (4 / 3 : ℝ)) j, ← Real.rpow_mul hρ0.le]
    congr 2; ring
  have hT_bd : ∀ i, transformerInnerTerm L_σ B₁ B₂ B₃ i ≤ C_T * (ρ ^ (2 / 3 : ℝ)) ^ i := fun i ↦ by
    have hd := hdecay i; have hp1 := hρ_pow_le1 i
    have hpow : (ρ ^ i) ^ (2 / 3 : ℝ) = (ρ ^ (2 / 3 : ℝ)) ^ i := by
      rw [← Real.rpow_natCast ρ i, ← Real.rpow_mul hρ0.le, mul_comm, Real.rpow_mul hρ0.le,
        Real.rpow_natCast]
    have ht1 : (2 * L_σ * B₁ i * B₂ i * B₃ i) ^ (2 / 3 : ℝ) ≤
        (2 * L_σ * C_W ^ 3) ^ (2 / 3 : ℝ) * (ρ ^ (2 / 3 : ℝ)) ^ i := by
      have harg : 2 * L_σ * B₁ i * B₂ i * B₃ i ≤ (2 * L_σ * C_W ^ 3) * ρ ^ i := by
        have h12 : B₁ i * B₂ i ≤ C_W ^ 2 * (ρ ^ i) ^ 2 :=
          (mul_le_mul hd.1 hd.2.1 (hB2 i) (by positivity)).trans_eq (by ring)
        have h123 : B₁ i * B₂ i * B₃ i ≤ C_W ^ 3 * (ρ ^ i) ^ 3 :=
          (mul_le_mul h12 hd.2.2 (hB3 i) (by positivity)).trans_eq (by ring)
        have hp3 : (ρ ^ i) ^ 3 ≤ ρ ^ i := by
          nlinarith [sq_nonneg (ρ ^ i), pow_nonneg hρ0.le i]
        calc 2 * L_σ * B₁ i * B₂ i * B₃ i = 2 * L_σ * (B₁ i * B₂ i * B₃ i) := by ring
          _ ≤ 2 * L_σ * (C_W ^ 3 * (ρ ^ i) ^ 3) := mul_le_mul_of_nonneg_left h123 (by positivity)
          _ ≤ 2 * L_σ * (C_W ^ 3 * ρ ^ i) := mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hp3 (by positivity)) (by positivity)
          _ = _ := by ring
      have hnn1 : 0 ≤ 2 * L_σ * B₁ i * B₂ i * B₃ i :=
        mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hL) (hB1 i)) (hB2 i)) (hB3 i)
      exact (Real.rpow_le_rpow hnn1 harg (by norm_num)).trans_eq
        (by rw [Real.mul_rpow (by positivity) (by positivity), hpow])
    have ht2 : (L_σ * B₂ i * B₃ i) ^ (2 / 3 : ℝ) ≤
        (L_σ * C_W ^ 2) ^ (2 / 3 : ℝ) * (ρ ^ (2 / 3 : ℝ)) ^ i := by
      have harg : L_σ * B₂ i * B₃ i ≤ (L_σ * C_W ^ 2) * ρ ^ i := by
        have h23 : B₂ i * B₃ i ≤ C_W ^ 2 * (ρ ^ i) ^ 2 :=
          (mul_le_mul hd.2.1 hd.2.2 (hB3 i) (by positivity)).trans_eq (by ring)
        have hp2 : (ρ ^ i) ^ 2 ≤ ρ ^ i := by nlinarith [pow_nonneg hρ0.le i]
        calc L_σ * B₂ i * B₃ i = L_σ * (B₂ i * B₃ i) := by ring
          _ ≤ L_σ * (C_W ^ 2 * (ρ ^ i) ^ 2) := mul_le_mul_of_nonneg_left h23 hL
          _ ≤ L_σ * (C_W ^ 2 * ρ ^ i) := mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hp2 (by positivity)) hL
          _ = _ := by ring
      have hnn2 : 0 ≤ L_σ * B₂ i * B₃ i := mul_nonneg (mul_nonneg hL (hB2 i)) (hB3 i)
      exact (Real.rpow_le_rpow hnn2 harg (by norm_num)).trans_eq
        (by rw [Real.mul_rpow (by positivity) (by positivity), hpow])
    have ht3 : (L_σ * B₃ i) ^ (2 / 3 : ℝ) ≤ (L_σ * C_W) ^ (2 / 3 : ℝ) * (ρ ^ (2 / 3 : ℝ)) ^ i :=
      (Real.rpow_le_rpow (mul_nonneg hL (hB3 i)) (by
        calc L_σ * B₃ i ≤ L_σ * (C_W * ρ ^ i) := mul_le_mul_of_nonneg_left hd.2.2 hL
          _ = (L_σ * C_W) * ρ ^ i := by ring) (by norm_num)).trans_eq
        (by rw [Real.mul_rpow (by positivity) (by positivity), hpow])
    dsimp only [transformerInnerTerm, C_T]; linarith
  refine ⟨hγ_bd, hT_bd, ?_⟩
  have hρ43_lt : ρ ^ (4 / 3 : ℝ) < 1 := Real.rpow_lt_one hρ0.le hρ1 (by norm_num)
  have hρ23_lt : ρ ^ (2 / 3 : ℝ) < 1 := Real.rpow_lt_one hρ0.le hρ1 (by norm_num)
  have hlim0 : Tendsto (fun j : ℕ ↦ C_γ * (ρ ^ (4 / 3 : ℝ)) ^ j) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.rpow_nonneg hρ0.le _)
      hρ43_lt).const_mul C_γ
  obtain ⟨J₀, hJ₀⟩ := eventually_atTop.mp (hlim0 (Iio_mem_nhds zero_lt_one))
  let P_max : ℝ := ∏ j ∈ Finset.range J₀, max 1 (C_γ * (ρ ^ (4 / 3 : ℝ)) ^ j)
  have hP_pos : 0 ≤ P_max := Finset.prod_nonneg fun _ _ ↦ le_trans zero_le_one (le_max_left _ _)
  have hprod_le : ∀ i K, (∏ j ∈ Finset.Ico (i + 1) K,
      transformerDecayFactor L_σ B₁ B₂ B₃ j) ^ (2 / 3 : ℝ) ≤ P_max := fun i K ↦ by
    have hnn : ∀ j, 0 ≤ transformerDecayFactor L_σ B₁ B₂ B₃ j := fun j ↦ by
      dsimp [transformerDecayFactor]
      exact mul_nonneg (mul_nonneg (mul_nonneg hL (hB2 j)) (hB3 j)) (by linarith [hB1 j])
    have hrpow_prod : (∏ j ∈ Finset.Ico (i + 1) K,
        transformerDecayFactor L_σ B₁ B₂ B₃ j) ^ (2 / 3 : ℝ) =
        ∏ j ∈ Finset.Ico (i + 1) K, (transformerDecayFactor L_σ B₁ B₂ B₃ j) ^ (2 / 3 : ℝ) := by
      classical
      induction (Finset.Ico (i + 1) K) using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Real.mul_rpow (hnn a) (Finset.prod_nonneg fun b _ ↦ hnn b),
          ih, Finset.prod_insert ha]
    let g : ℕ → ℝ := fun j ↦ if j < J₀ then max 1 (C_γ * (ρ ^ (4 / 3 : ℝ)) ^ j) else 1
    have hg_ge1 : ∀ j, 1 ≤ g j := fun j ↦ by
      dsimp only [g]; split_ifs
      · exact le_max_left _ _
      · exact le_rfl
    have hle_g : ∀ j, (transformerDecayFactor L_σ B₁ B₂ B₃ j) ^ (2 / 3 : ℝ) ≤ g j := fun j ↦ by
      dsimp only [g]; split_ifs with hj
      · exact (hγ_bd j).trans (le_max_right _ _)
      · exact (hγ_bd j).trans (hJ₀ j (not_lt.mp hj)).le
    have hprod_ge1 : ∀ s : Finset ℕ, 1 ≤ ∏ j ∈ s, g j := fun s ↦ by
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha]
        exact (one_mul 1).symm.trans_le (mul_le_mul (hg_ge1 a) ih zero_le_one
          (zero_le_one.trans (hg_ge1 a)))
    have hsub_prod : ∀ {s t : Finset ℕ}, s ⊆ t → ∏ j ∈ s, g j ≤ ∏ j ∈ t, g j := by
      intro s t hst
      rw [← Finset.prod_sdiff hst]
      have h1 : 1 ≤ ∏ j ∈ t \ s, g j := hprod_ge1 (t \ s)
      have h2 : 0 ≤ ∏ j ∈ s, g j := Finset.prod_nonneg fun j _ ↦ zero_le_one.trans (hg_ge1 j)
      simpa using mul_le_mul_of_nonneg_right h1 h2
    have hle_prod : ∀ s : Finset ℕ,
        ∏ j ∈ s, (transformerDecayFactor L_σ B₁ B₂ B₃ j) ^ (2 / 3 : ℝ) ≤ ∏ j ∈ s, g j := fun s ↦ by
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        exact mul_le_mul (hle_g a) ih
          (Finset.prod_nonneg fun j _ ↦ Real.rpow_nonneg (hnn j) _)
          (zero_le_one.trans (hg_ge1 a))
    rw [hrpow_prod]
    calc ∏ j ∈ Finset.Ico (i + 1) K, (transformerDecayFactor L_σ B₁ B₂ B₃ j) ^ (2 / 3 : ℝ)
        ≤ ∏ j ∈ Finset.Ico (i + 1) K, g j := hle_prod _
      _ ≤ ∏ j ∈ Finset.range (max K J₀), g j := hsub_prod fun j hj ↦
          Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_Ico.mp hj).2 (le_max_left K J₀))
      _ = P_max := by
          rw [← Finset.prod_subset (Finset.range_mono (le_max_right K J₀)) fun j _ hnot ↦ by
            have hge : ¬j < J₀ := fun h ↦ hnot (Finset.mem_range.mpr h)
            simp [g, hge]]
          refine Finset.prod_congr rfl fun j hj ↦ by simp [g, Finset.mem_range.mp hj]
  have hden : 0 < 1 - ρ ^ (2 / 3 : ℝ) := sub_pos.mpr hρ23_lt
  have hCT : 0 ≤ C_T := by dsimp [C_T]; positivity
  refine ⟨(P_max * C_T / (1 - ρ ^ (2 / 3 : ℝ))) ^ 3, by positivity, fun K ↦ ?_⟩
  have hT_nn : ∀ i, 0 ≤ transformerInnerTerm L_σ B₁ B₂ B₃ i := fun i ↦ by
    dsimp [transformerInnerTerm]
    exact add_nonneg (add_nonneg (Real.rpow_nonneg
      (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hL) (hB1 i)) (hB2 i)) (hB3 i)) _)
      (Real.rpow_nonneg (mul_nonneg (mul_nonneg hL (hB2 i)) (hB3 i)) _))
      (Real.rpow_nonneg (mul_nonneg hL (hB3 i)) _)
  refine pow_le_pow_left₀ (Finset.sum_nonneg fun i _ ↦ mul_nonneg
    (Real.rpow_nonneg (Finset.prod_nonneg fun j _ ↦ by
      dsimp [transformerDecayFactor]
      exact mul_nonneg (mul_nonneg (mul_nonneg hL (hB2 j)) (hB3 j)) (by linarith [hB1 j])) _)
    (hT_nn i)) ?_ 3
  have hgeom : ∑ i ∈ Finset.range K, (ρ ^ (2 / 3 : ℝ)) ^ i ≤ 1 / (1 - ρ ^ (2 / 3 : ℝ)) := by
    rw [geom_sum_eq hρ23_lt.ne, ← neg_div_neg_eq, neg_sub, neg_sub]
    have hnum : 1 - (ρ ^ (2 / 3 : ℝ)) ^ K ≤ 1 := by
      linarith [pow_nonneg (Real.rpow_nonneg hρ0.le (2 / 3 : ℝ)) K]
    exact div_le_div_of_nonneg_right hnum hden.le
  calc ∑ i ∈ Finset.range K, (∏ j ∈ Finset.Ico (i + 1) K,
          transformerDecayFactor L_σ B₁ B₂ B₃ j) ^ (2 / 3 : ℝ) *
          transformerInnerTerm L_σ B₁ B₂ B₃ i
      ≤ ∑ i ∈ Finset.range K, P_max * (C_T * (ρ ^ (2 / 3 : ℝ)) ^ i) := Finset.sum_le_sum fun i _ ↦
        mul_le_mul (hprod_le i K) (hT_bd i) (hT_nn i) hP_pos
    _ = P_max * C_T * ∑ i ∈ Finset.range K, (ρ ^ (2 / 3 : ℝ)) ^ i := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ P_max * C_T * (1 / (1 - ρ ^ (2 / 3 : ℝ))) :=
        mul_le_mul_of_nonneg_left hgeom (mul_nonneg hP_pos hCT)
    _ = P_max * C_T / (1 - ρ ^ (2 / 3 : ℝ)) := by ring

/-- **Depth-uniform Transformer covering theorem under exponentially decaying weight bounds.** -/
theorem transformer_exp_decay_covering {s n k N : ℕ} (hs : 0 < s) (hN : 0 < N)
    {σ : ℝ → ℝ} {L_σ : ℝ≥0} (hσ : LipschitzWith L_σ σ) (hσ0 : σ 0 = 0)
    (Z₀_mid : BatchAct s n → BatchAct s k) {C_W ρ : ℝ} (hCW : 0 ≤ C_W) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {B₁ B₂ B₃ : ℕ → ℝ} (hB1 : ∀ i, 0 ≤ B₁ i) (hB2 : ∀ i, 0 ≤ B₂ i) (hB3 : ∀ i, 0 ≤ B₃ i)
    (hdecay : ∀ i, B₁ i ≤ C_W * ρ ^ i ∧ B₂ i ≤ C_W * ρ ^ i ∧ B₃ i ≤ C_W * ρ ^ i)
    (Z_sample : Fin N → BatchAct s n) (hZ : ∀ j, ‖Z_sample j‖ ≤ 1) :
    ∃ M_tr : ℝ, 0 ≤ M_tr ∧ ∀ (K : ℕ) {ε : ℝ}, 0 < ε →
      ∃ C : Finset (BatchAct s n → BatchAct s n),
        C.Nonempty ∧
        IsEmpiricalNet (transformerFiniteDepthClass σ Z₀_mid B₁ B₂ B₃ K) ε Z_sample C ∧
        Real.log (C.card : ℝ) ≤
          384 * (M_tr / ε ^ 2) * Real.log (2 * ((max n k : ℝ) + 1) * ((s : ℝ) * (N : ℝ))) := by
  obtain ⟨_, _, M_tr, hM_nn, hM_bd⟩ := transformer_exp_decay_complexity_bound L_σ.coe_nonneg hCW
    hρ0 hρ1 hB1 hB2 hB3 hdecay
  refine ⟨M_tr, hM_nn, fun K {ε} hε ↦ ?_⟩
  obtain ⟨C, hne, hcov, hlog⟩ := transformer_finite_depth_covering hs hN hσ hσ0 Z₀_mid hB1 hB2 hB3
    Z_sample hZ K hε
  have hlog_nn : 0 ≤ Real.log (2 * ((max n k : ℝ) + 1) * ((s : ℝ) * (N : ℝ))) := by
    simpa [Nat.cast_mul] using log_two_add_one_mul_nonneg (max n k) (s * N) (Nat.mul_pos hs hN)
  exact ⟨C, hne, hcov, hlog.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (hM_bd K) (by positivity)) (by norm_num)) hlog_nn)⟩

/-- **Tail truncation bound for skip-connected Transformer layers** under exponentially decaying
weight norms: for `1 ≤ K ≤ L`, `‖f_L(Z; W) - f_K(Z; W)‖ ≤ 2 L_σ C_W ρ^(K - 1)`. -/
theorem norm_transformer_evalLayers_tail_le {s n k : ℕ} {σ : ℝ → ℝ} {L_σ : ℝ≥0}
    (hσ : LipschitzWith L_σ σ) (hσ0 : σ 0 = 0) (Z₀_mid : BatchAct s n → BatchAct s k)
    {C_W ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {B₃ : ℕ → ℝ}
    (hdecay : ∀ i, B₃ i ≤ C_W * ρ ^ i) {K L : ℕ} (hK : 1 ≤ K) (hKL : K ≤ L)
    (W : ℕ → TransformerBlockMatrices n k)
    (hW : ∀ i < L, matrixTwoOneNorm (W i).2.2 ≤ B₃ i) (Z : BatchAct s n) :
    ‖evalLayers (fun _ ↦ transformerLayer σ Z (Z₀_mid Z)) L Z W -
      evalLayers (fun _ ↦ transformerLayer σ Z (Z₀_mid Z)) K Z W‖ ≤
      2 * (L_σ : ℝ) * C_W * ρ ^ (K - 1) := by
  let T : BatchAct s n → TransformerBlockMatrices n k → BatchAct s n :=
    transformerLayer σ Z (Z₀_mid Z)
  have hterm : ∀ (m : ℕ), m < L → K - 1 ≤ m →
      ‖mulRightAct (batchElemAct σ (unitBallRowProj (Z₀_mid Z +
        selfAttnBatch (evalLayers (fun _ ↦ T) m Z W) (W m).1 (W m).2.1))) (W m).2.2‖ ≤
      (L_σ : ℝ) * C_W * ρ ^ (K - 1) := by
    intro m hm hm_ge
    have hs3 : matrixSpectralNorm (W m).2.2 ≤ C_W * ρ ^ m :=
      (matrixSpectralNorm_le_twoOneNorm _).trans ((hW m hm).trans (hdecay m))
    have hact : ‖batchElemAct σ (unitBallRowProj (Z₀_mid Z +
        selfAttnBatch (evalLayers (fun _ ↦ T) m Z W) (W m).1 (W m).2.1))‖ ≤ (L_σ : ℝ) :=
      (norm_batchElemAct_le hσ hσ0 _).trans ((mul_le_mul_of_nonneg_left
        (norm_unitBallRowProj_le_one _) L_σ.coe_nonneg).trans_eq (mul_one _))
    have hpow : ρ ^ m ≤ ρ ^ (K - 1) := pow_le_pow_of_le_one hρ0.le hρ1.le hm_ge
    have hCW_nn : 0 ≤ C_W := by
      have hpos_pow : 0 < ρ ^ m := pow_pos hρ0 m
      have h0 : 0 ≤ C_W * ρ ^ m := (matrixSpectralNorm_nonneg _).trans hs3
      exact nonneg_of_mul_nonneg_left h0 hpos_pow
    calc ‖mulRightAct _ (W m).2.2‖
        ≤ matrixSpectralNorm (W m).2.2 * ‖batchElemAct σ _‖ :=
          norm_mulRightAct_le_spectralNorm _ _
      _ ≤ (C_W * ρ ^ m) * (L_σ : ℝ) := mul_le_mul hs3 hact (norm_nonneg _)
          (mul_nonneg hCW_nn (pow_nonneg hρ0.le m))
      _ ≤ (C_W * ρ ^ (K - 1)) * (L_σ : ℝ) := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hpow hCW_nn) L_σ.coe_nonneg
      _ = (L_σ : ℝ) * C_W * ρ ^ (K - 1) := by ring
  have hsubK : K - 1 + 1 = K := Nat.sub_add_cancel hK
  have hsubL : L - 1 + 1 = L := Nat.sub_add_cancel (hK.trans hKL)
  have hK_lt : K - 1 < L := by omega
  have hL_lt : L - 1 < L := by omega
  have hfoldK : evalLayers (fun _ ↦ T) K Z W =
      transformerLayer σ Z (Z₀_mid Z) (evalLayers (fun _ ↦ T) (K - 1) Z W) (W (K - 1)) := by
    conv_lhs => rw [← hsubK]
    rfl
  have hfoldL : evalLayers (fun _ ↦ T) L Z W =
      transformerLayer σ Z (Z₀_mid Z) (evalLayers (fun _ ↦ T) (L - 1) Z W) (W (L - 1)) := by
    conv_lhs => rw [← hsubL]
    rfl
  rw [hfoldL, hfoldK]
  dsimp only [transformerLayer]
  have h1 := hterm (L - 1) hL_lt (by omega)
  have h2 := hterm (K - 1) hK_lt le_rfl
  calc ‖unitBallRowProj (Z + mulRightAct (batchElemAct σ (unitBallRowProj (Z₀_mid Z +
            selfAttnBatch (evalLayers (fun _ ↦ T) (L - 1) Z W) (W (L - 1)).1 (W (L - 1)).2.1)))
          (W (L - 1)).2.2) -
        unitBallRowProj (Z + mulRightAct (batchElemAct σ (unitBallRowProj (Z₀_mid Z +
            selfAttnBatch (evalLayers (fun _ ↦ T) (K - 1) Z W) (W (K - 1)).1 (W (K - 1)).2.1)))
          (W (K - 1)).2.2)‖
      ≤ ‖(Z + mulRightAct (batchElemAct σ (unitBallRowProj (Z₀_mid Z +
            selfAttnBatch (evalLayers (fun _ ↦ T) (L - 1) Z W) (W (L - 1)).1 (W (L - 1)).2.1)))
          (W (L - 1)).2.2) -
        (Z + mulRightAct (batchElemAct σ (unitBallRowProj (Z₀_mid Z +
            selfAttnBatch (evalLayers (fun _ ↦ T) (K - 1) Z W) (W (K - 1)).1 (W (K - 1)).2.1)))
          (W (K - 1)).2.2)‖ := norm_unitBallRowProj_sub_le _ _
    _ = ‖mulRightAct (batchElemAct σ (unitBallRowProj (Z₀_mid Z +
            selfAttnBatch (evalLayers (fun _ ↦ T) (L - 1) Z W) (W (L - 1)).1 (W (L - 1)).2.1)))
          (W (L - 1)).2.2 -
        mulRightAct (batchElemAct σ (unitBallRowProj (Z₀_mid Z +
            selfAttnBatch (evalLayers (fun _ ↦ T) (K - 1) Z W) (W (K - 1)).1 (W (K - 1)).2.1)))
          (W (K - 1)).2.2‖ := by rw [add_sub_add_left_eq_sub]
    _ ≤ ‖mulRightAct (batchElemAct σ (unitBallRowProj (Z₀_mid Z +
            selfAttnBatch (evalLayers (fun _ ↦ T) (L - 1) Z W) (W (L - 1)).1 (W (L - 1)).2.1)))
          (W (L - 1)).2.2‖ +
        ‖mulRightAct (batchElemAct σ (unitBallRowProj (Z₀_mid Z +
            selfAttnBatch (evalLayers (fun _ ↦ T) (K - 1) Z W) (W (K - 1)).1 (W (K - 1)).2.1)))
          (W (K - 1)).2.2‖ := norm_sub_le _ _
    _ ≤ 2 * (L_σ : ℝ) * C_W * ρ ^ (K - 1) := by linarith

/-- **Infinite-depth union Transformer covering theorem** (`LLMlimit.tex`, Corollary C.3,
lines 4137–4189): under exponentially decaying weight bounds `B₁, B₂, B₃ ≤ C_W ρ^i` (`0 < ρ < 1`),
the infinite-depth union class `transformerInfiniteDepthUnionClass` admits depth-independent
`O(log K_ε + M_tr / ε²)` empirical `L_∞` covering numbers. -/
theorem transformer_infinite_depth_union_covering {s n k N : ℕ} (hs : 0 < s) (hN : 0 < N)
    {σ : ℝ → ℝ} {L_σ : ℝ≥0} (hσ : LipschitzWith L_σ σ) (hσ0 : σ 0 = 0)
    (Z₀_mid : BatchAct s n → BatchAct s k) {C_W ρ : ℝ} (hCW : 0 ≤ C_W) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {B₁ B₂ B₃ : ℕ → ℝ} (hB1 : ∀ i, 0 ≤ B₁ i) (hB2 : ∀ i, 0 ≤ B₂ i) (hB3 : ∀ i, 0 ≤ B₃ i)
    (hdecay : ∀ i, B₁ i ≤ C_W * ρ ^ i ∧ B₂ i ≤ C_W * ρ ^ i ∧ B₃ i ≤ C_W * ρ ^ i) :
    ∃ M_tr : ℝ, 0 ≤ M_tr ∧ ∀ (Z_sample : Fin N → BatchAct s n), (∀ j, ‖Z_sample j‖ ≤ 1) →
      ∀ {ε : ℝ}, 0 < ε →
        ∃ (K_ε : ℕ) (C : Finset (BatchAct s n → BatchAct s n)),
          1 ≤ K_ε ∧ C.Nonempty ∧
          IsEmpiricalNet (transformerInfiniteDepthUnionClass σ Z₀_mid B₁ B₂ B₃) ε Z_sample C ∧
          Real.log (C.card : ℝ) ≤ Real.log (K_ε : ℝ) +
            1536 * (M_tr / ε ^ 2) * Real.log (2 * ((max n k : ℝ) + 1) * ((s : ℝ) * (N : ℝ))) := by
  classical
  obtain ⟨_, _, M_tr, hM_nn, hM_bd⟩ := transformer_exp_decay_complexity_bound L_σ.coe_nonneg hCW
    hρ0 hρ1 hB1 hB2 hB3 hdecay
  refine ⟨M_tr, hM_nn, fun Z_sample hZ {ε} hε ↦ ?_⟩
  have hlog_nn : 0 ≤ Real.log (2 * ((max n k : ℝ) + 1) * ((s : ℝ) * (N : ℝ))) := by
    simpa [Nat.cast_mul] using log_two_add_one_mul_nonneg (max n k) (s * N) (Nat.mul_pos hs hN)
  have htail_lim : Tendsto (fun K : ℕ ↦ 2 * (L_σ : ℝ) * C_W * ρ ^ K) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hρ0.le hρ1).const_mul
      (2 * (L_σ : ℝ) * C_W))
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp (htail_lim (Iio_mem_nhds (half_pos hε)))
  let K_ε : ℕ := K₀ + 1
  have hK1 : 1 ≤ K_ε := Nat.le_add_left 1 K₀
  have htail_Kε : 2 * (L_σ : ℝ) * C_W * ρ ^ (K_ε - 1) ≤ ε / 2 := by
    simpa [K_ε] using (hK₀ K₀ le_rfl).le
  set B_exp : ℝ := 1536 * (M_tr / ε ^ 2) *
    Real.log (2 * ((max n k : ℝ) + 1) * ((s : ℝ) * (N : ℝ)))
  have hcov_each : ∀ K : ℕ, ∃ CK : Finset (BatchAct s n → BatchAct s n),
      CK.Nonempty ∧
      IsEmpiricalNet (transformerFiniteDepthClass σ Z₀_mid B₁ B₂ B₃ K) (ε / 2) Z_sample CK ∧
      (CK.card : ℝ) ≤ Real.exp B_exp := fun K ↦ by
    obtain ⟨CK, hne, hcov, hlog⟩ := transformer_finite_depth_covering hs hN hσ hσ0 Z₀_mid
      hB1 hB2 hB3 Z_sample hZ K (half_pos hε)
    have hpos : (0 : ℝ) < CK.card := by exact_mod_cast hne.card_pos
    have hle : Real.log (CK.card : ℝ) ≤ B_exp :=
      hlog.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (hM_bd K) (by positivity)) (by norm_num)) hlog_nn).trans_eq
        (by dsimp only [B_exp]; ring))
    exact ⟨CK, hne, hcov, (Real.exp_log hpos).symm ▸ Real.exp_le_exp.mpr hle⟩
  choose CK hCK_ne hCK_cov hCK_card using hcov_each
  let C := (Finset.Icc 1 K_ε).biUnion CK
  obtain ⟨g₁, hg₁⟩ := hCK_ne 1
  have hCne : C.Nonempty := ⟨g₁, Finset.mem_biUnion.mpr ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hK1⟩, hg₁⟩⟩
  refine ⟨K_ε, C, hK1, hCne, ⟨fun g hg ↦ ?_, fun f hf ↦ ?_⟩, ?_⟩
  · rcases Finset.mem_biUnion.mp (Finset.mem_coe.mp hg) with ⟨K, hKm, hgK⟩
    exact Set.mem_iUnion₂.mpr ⟨K, (Finset.mem_Icc.mp hKm).1, (hCK_cov K).1 hgK⟩
  · rcases Set.mem_iUnion₂.mp hf with ⟨K, hK_ge1, hfK⟩
    by_cases hle : K ≤ K_ε
    · obtain ⟨g, hg, herr⟩ := (hCK_cov K).2 f hfK
      exact ⟨g, Finset.mem_biUnion.mpr ⟨K, Finset.mem_Icc.mpr ⟨hK_ge1, hle⟩, hg⟩,
        fun j ↦ (herr j).trans (by linarith)⟩
    · push Not at hle
      obtain ⟨W, hW, rfl⟩ := hfK
      obtain ⟨g, hg, herr⟩ := (hCK_cov K_ε).2
        (fun Z ↦ evalLayers (fun _ ↦ transformerLayer σ Z (Z₀_mid Z)) K_ε Z W)
        ⟨W, fun i hi ↦ hW i (lt_trans hi hle), rfl⟩
      refine ⟨g, Finset.mem_biUnion.mpr ⟨K_ε, Finset.mem_Icc.mpr ⟨hK1, le_rfl⟩, hg⟩, fun j ↦ ?_⟩
      have hdiff := norm_transformer_evalLayers_tail_le hσ hσ0 Z₀_mid hρ0 hρ1
        (fun i ↦ (hdecay i).2.2) hK1 hle.le W (fun i hi ↦ (hW i hi).2.2) (Z_sample j)
      linarith [norm_sub_le_norm_sub_add_norm_sub
        (evalLayers (fun _ ↦ transformerLayer σ (Z_sample j) (Z₀_mid (Z_sample j))) K
          (Z_sample j) W)
        (evalLayers (fun _ ↦ transformerLayer σ (Z_sample j) (Z₀_mid (Z_sample j))) K_ε
          (Z_sample j) W)
        (g (Z_sample j)), herr j]
  · have hpos : (0 : ℝ) < C.card := by exact_mod_cast hCne.card_pos
    have hKpos : (0 : ℝ) < K_ε := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
    have hbi : (C.card : ℝ) ≤ (K_ε : ℝ) * Real.exp B_exp := by
      have h1 : (C.card : ℝ) ≤ ∑ K ∈ Finset.Icc 1 K_ε, ((CK K).card : ℝ) := by
        exact_mod_cast (Finset.card_biUnion_le : C.card ≤ _)
      have hcard_Icc : (Finset.Icc 1 K_ε).card = K_ε := by simp
      calc (C.card : ℝ) ≤ ∑ _K ∈ Finset.Icc 1 K_ε, Real.exp B_exp :=
            h1.trans (Finset.sum_le_sum fun K _ ↦ hCK_card K)
        _ = (K_ε : ℝ) * Real.exp B_exp := by rw [Finset.sum_const, nsmul_eq_mul, hcard_Icc]
    exact (Real.log_le_log hpos hbi).trans_eq
      (by rw [Real.log_mul hKpos.ne' (Real.exp_pos _).ne', Real.log_exp])

end Papers.arxiv_2604_24037
