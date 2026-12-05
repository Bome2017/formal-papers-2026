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

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Covering Number Bounds for Finite-Depth and Infinite-Depth MLPs

This module specializes the sequential tree-covering engine from
`Papers.«arxiv-2604.24037».CoveringNumbers.Core` to Multi-Layer Perceptrons (MLPs)
$T_i(Z; W_i) = \sigma(Z W_{i2}) W_{i1}$ in Lean with standard Lean axioms. Using the
$\hat{W}_2$-anchored parameter decomposition avoids the spurious $\sqrt{n}$ factor in the
naive identity-feature decomposition and yields dimension-free finite-depth and infinite-depth
union covering number bounds.

## Main declarations

- `Papers.«arxiv-2604.24037».mlpLayer`, `Papers.«arxiv-2604.24037».mlp_input_stability`,
  `Papers.«arxiv-2604.24037».norm_mlpLayer_le`, `Papers.«arxiv-2604.24037».mlp_param_stability`:
  MLP layer definition and input/parameter stability bounds.
- `Papers.«arxiv-2604.24037».mlpFiniteDepthClass`,
  `Papers.«arxiv-2604.24037».mlpInfiniteDepthUnionClass`,
  `Papers.«arxiv-2604.24037».norm_mlp_evalLayers_le`,
  `Papers.«arxiv-2604.24037».mlpFiniteComplexity`,
  `Papers.«arxiv-2604.24037».mlpFiniteComplexity_le_uniform`:
  MLP function classes, contractive activation decay, and uniform complexity upper bound.
- `Papers.«arxiv-2604.24037».mlp_finite_depth_covering`,
  `Papers.«arxiv-2604.24037».mlp_infinite_depth_union_covering`:
  empirical $L_\infty$ covering number bounds for finite-depth and infinite-depth MLPs.

## Source correspondence

- Appendix C.2.3 (`LLMlimit.tex`, lines 3847–3998):
  `\label{mlp}`, `\label{corollary:mlp-covering-number}`.
-/

@[expose] public section

noncomputable section

open Filter Real Set
open scoped BigOperators Matrix NNReal Topology

namespace Papers.arxiv_2604_24037

/-- Two-matrix MLP layer $T(Z; (W_1, W_2)) = \sigma(Z W_2) W_1$ with $W_1, W_2 \in
\mathbb{R}^{n \times n}$. -/
def mlpLayer {s n : ℕ} (σ : ℝ → ℝ) (Z : BatchAct s n)
    (W : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ) : BatchAct s n :=
  mulRightAct (batchElemAct σ (mulRightAct Z W.2)) W.1

theorem mlpLayer_def {s n : ℕ} (σ : ℝ → ℝ) (Z : BatchAct s n)
    (W : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ) :
    mlpLayer σ Z W = mulRightAct (batchElemAct σ (mulRightAct Z W.2)) W.1 := rfl

/-- MLP input stability:
$\|(T(Z; W) - T(\hat{Z}; W))^\top\|_{2,\infty} \le L_\sigma \|W_1\|_2 \|W_2\|_2
\|(Z - \hat{Z})^\top\|_{2,\infty}$. -/
theorem mlp_input_stability {s n : ℕ} {σ : ℝ → ℝ} {L_σ : ℝ≥0} (hσ : LipschitzWith L_σ σ)
    (Z Z' : BatchAct s n) (W : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ) :
    ‖mlpLayer σ Z W - mlpLayer σ Z' W‖ ≤
      (L_σ : ℝ) * matrixSpectralNorm W.1 * matrixSpectralNorm W.2 * ‖Z - Z'‖ := by
  have h1 : mlpLayer σ Z W - mlpLayer σ Z' W =
      mulRightAct (batchElemAct σ (mulRightAct Z W.2) - batchElemAct σ (mulRightAct Z' W.2)) W.1 :=
    (mulRightAct_sub_left _ _ W.1).symm
  rw [h1]
  calc ‖mulRightAct (batchElemAct σ (mulRightAct Z W.2) - batchElemAct σ (mulRightAct Z' W.2)) W.1‖
      ≤ matrixSpectralNorm W.1 *
          ‖batchElemAct σ (mulRightAct Z W.2) - batchElemAct σ (mulRightAct Z' W.2)‖ :=
        norm_mulRightAct_le_spectralNorm _ _
    _ ≤ matrixSpectralNorm W.1 * ((L_σ : ℝ) * ‖mulRightAct Z W.2 - mulRightAct Z' W.2‖) :=
        mul_le_mul_of_nonneg_left (norm_batchElemAct_sub_le hσ _ _) (matrixSpectralNorm_nonneg _)
    _ = matrixSpectralNorm W.1 * ((L_σ : ℝ) * ‖mulRightAct (Z - Z') W.2‖) := by
        rw [← mulRightAct_sub_left]
    _ ≤ matrixSpectralNorm W.1 * ((L_σ : ℝ) * (matrixSpectralNorm W.2 * ‖Z - Z'‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (norm_mulRightAct_le_spectralNorm _ _) L_σ.coe_nonneg) (matrixSpectralNorm_nonneg _)
    _ = (L_σ : ℝ) * matrixSpectralNorm W.1 * matrixSpectralNorm W.2 * ‖Z - Z'‖ := by ring

/-- MLP norm bound $\|T(Z; W)\| \le L_\sigma \|W_1\|_2 \|W_2\|_2 \|Z\|$ when $\sigma(0) = 0$. -/
theorem norm_mlpLayer_le {s n : ℕ} {σ : ℝ → ℝ} {L_σ : ℝ≥0} (hσ : LipschitzWith L_σ σ)
    (hσ0 : σ 0 = 0) (Z : BatchAct s n)
    (W : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ) :
    ‖mlpLayer σ Z W‖ ≤ (L_σ : ℝ) * matrixSpectralNorm W.1 * matrixSpectralNorm W.2 * ‖Z‖ := by
  have hz : mlpLayer σ (0 : BatchAct s n) W = 0 := by
    rw [mlpLayer_def, mulRightAct_zero_left, batchElemAct_zero hσ0, mulRightAct_zero_left]
  simpa [hz] using mlp_input_stability hσ Z 0 W

/-- Dimension-free MLP parameter stability via the $\hat{W}_2$-anchored decomposition:
$\|T(Z; W) - T(Z; \hat{W})\| \le L_\sigma \|W_1\|_2 \|Z (W_2 - \hat{W}_2)\| +
\|\sigma(Z \hat{W}_2) (W_1 - \hat{W}_1)\|$. -/
theorem mlp_param_stability {s n : ℕ} {σ : ℝ → ℝ} {L_σ : ℝ≥0} (hσ : LipschitzWith L_σ σ)
    (Z : BatchAct s n) (W Ŵ : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ) :
    ‖mlpLayer σ Z W - mlpLayer σ Z Ŵ‖ ≤
      (L_σ : ℝ) * matrixSpectralNorm W.1 * ‖mulRightAct Z (W.2 - Ŵ.2)‖ +
      ‖mulRightAct (batchElemAct σ (mulRightAct Z Ŵ.2)) (W.1 - Ŵ.1)‖ := by
  let A := mulRightAct (batchElemAct σ (mulRightAct Z W.2)) W.1
  let B := mulRightAct (batchElemAct σ (mulRightAct Z Ŵ.2)) W.1
  let C := mulRightAct (batchElemAct σ (mulRightAct Z Ŵ.2)) Ŵ.1
  have hAB : ‖A - B‖ ≤ (L_σ : ℝ) * matrixSpectralNorm W.1 * ‖mulRightAct Z (W.2 - Ŵ.2)‖ := by
    calc ‖A - B‖ = ‖mulRightAct (batchElemAct σ (mulRightAct Z W.2) -
            batchElemAct σ (mulRightAct Z Ŵ.2)) W.1‖ := by rw [mulRightAct_sub_left]
      _ ≤ matrixSpectralNorm W.1 *
            ‖batchElemAct σ (mulRightAct Z W.2) - batchElemAct σ (mulRightAct Z Ŵ.2)‖ :=
          norm_mulRightAct_le_spectralNorm _ _
      _ ≤ matrixSpectralNorm W.1 * ((L_σ : ℝ) * ‖mulRightAct Z W.2 - mulRightAct Z Ŵ.2‖) :=
          mul_le_mul_of_nonneg_left (norm_batchElemAct_sub_le hσ _ _) (matrixSpectralNorm_nonneg _)
      _ = (L_σ : ℝ) * matrixSpectralNorm W.1 * ‖mulRightAct Z (W.2 - Ŵ.2)‖ := by
          rw [← mulRightAct_sub_right]; ring
  have hBC : B - C = mulRightAct (batchElemAct σ (mulRightAct Z Ŵ.2)) (W.1 - Ŵ.1) :=
    (mulRightAct_sub_right _ _ _).symm
  exact (norm_sub_le_norm_sub_add_norm_sub A B C).trans (by rw [hBC]; linarith)

/-- Finite-depth MLP function class $\mathcal{F}_{\mathrm{MLP}, K}$. -/
def mlpFiniteDepthClass {s n : ℕ} (σ : ℝ → ℝ) (B₁ B₂ : ℕ → ℝ) (K : ℕ) :
    Set (BatchAct s n → BatchAct s n) :=
  {f | ∃ W : ℕ → Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ,
    (∀ k < K, matrixTwoOneNorm (W k).1 ≤ B₁ k ∧ matrixTwoOneNorm (W k).2 ≤ B₂ k) ∧
    f = fun Z ↦ evalLayers (fun _ ↦ mlpLayer σ) K Z W}

/-- Infinite-depth union MLP function class $\mathcal{F}_{\mathrm{MLP}} =
\bigcup_{K \ge 1} \mathcal{F}_{\mathrm{MLP}, K}$. -/
def mlpInfiniteDepthUnionClass {s n : ℕ} (σ : ℝ → ℝ) (B₁ B₂ : ℕ → ℝ) :
    Set (BatchAct s n → BatchAct s n) :=
  ⋃ K ≥ 1, mlpFiniteDepthClass σ B₁ B₂ K

/-- Layer-wise activation norm bound $\|f_k(Z; W)\| \le \gamma^k \|Z\|$ for contractive MLPs. -/
theorem norm_mlp_evalLayers_le {s n : ℕ} {σ : ℝ → ℝ} {L_σ : ℝ≥0} (hσ : LipschitzWith L_σ σ)
    (hσ0 : σ 0 = 0) {B₁ B₂ : ℕ → ℝ} {γ : ℝ} (hγ_nn : 0 ≤ γ)
    (hcontr : ∀ k, (L_σ : ℝ) * B₁ k * B₂ k ≤ γ)
    (W : ℕ → Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ) (K : ℕ)
    (hW : ∀ k < K, matrixTwoOneNorm (W k).1 ≤ B₁ k ∧ matrixTwoOneNorm (W k).2 ≤ B₂ k)
    (Z : BatchAct s n) :
    ‖evalLayers (fun _ ↦ mlpLayer σ) K Z W‖ ≤ γ ^ K * ‖Z‖ := by
  induction K with
  | zero => simp
  | succ K ih =>
    have hprev := ih fun k hk ↦ hW k (Nat.lt_succ_of_lt hk)
    have hK := hW K (Nat.lt_succ_self K)
    have hcoef : (L_σ : ℝ) * matrixSpectralNorm (W K).1 * matrixSpectralNorm (W K).2 ≤ γ := by
      have h1 := (matrixSpectralNorm_le_twoOneNorm (W K).1).trans hK.1
      have h2 := (matrixSpectralNorm_le_twoOneNorm (W K).2).trans hK.2
      have hB1 : 0 ≤ B₁ K := (matrixTwoOneNorm_nonneg _).trans hK.1
      calc (L_σ : ℝ) * matrixSpectralNorm (W K).1 * matrixSpectralNorm (W K).2
          ≤ (L_σ : ℝ) * B₁ K * B₂ K := mul_le_mul (mul_le_mul_of_nonneg_left h1 L_σ.coe_nonneg) h2
              (matrixSpectralNorm_nonneg _) (mul_nonneg L_σ.coe_nonneg hB1)
        _ ≤ γ := hcontr K
    calc ‖evalLayers (fun _ ↦ mlpLayer σ) (K + 1) Z W‖
        ≤ (L_σ : ℝ) * matrixSpectralNorm (W K).1 * matrixSpectralNorm (W K).2 *
            ‖evalLayers (fun _ ↦ mlpLayer σ) K Z W‖ := norm_mlpLayer_le hσ hσ0 _ _
      _ ≤ γ * (γ ^ K * ‖Z‖) := mul_le_mul hcoef hprev (norm_nonneg _) hγ_nn
      _ = γ ^ (K + 1) * ‖Z‖ := by rw [pow_succ']; ring

/-- Finite-depth MLP complexity constant
$\Bigl(2 \sum_{k < K} \gamma^{2(K-1-k)/3} (L_\sigma B_Z B_{k1} B_{k2})^{2/3}\Bigr)^3$. -/
def mlpFiniteComplexity (L_σ B_Z γ : ℝ) (B₁ B₂ : ℕ → ℝ) (K : ℕ) : ℝ :=
  (2 * ∑ k ∈ Finset.range K,
    (γ ^ (K - 1 - k)) ^ (2 / 3 : ℝ) * (L_σ * B_Z * B₁ k * B₂ k) ^ (2 / 3 : ℝ)) ^ 3

/-- Uniform bound on `mlpFiniteComplexity` when $L_\sigma B_{k1} B_{k2} \le \gamma < 1$:
$C_{\mathrm{MLP}, K} \le \bigl(2 (B_Z \gamma)^{2/3} / (1 - \gamma^{2/3})\bigr)^3$. -/
theorem mlpFiniteComplexity_le_uniform {L_σ B_Z γ : ℝ} (hBZ : 0 ≤ B_Z) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {B₁ B₂ : ℕ → ℝ} (hL : 0 ≤ L_σ) (hB1 : ∀ k, 0 ≤ B₁ k) (hB2 : ∀ k, 0 ≤ B₂ k)
    (hcontr : ∀ k, L_σ * B₁ k * B₂ k ≤ γ) (K : ℕ) :
    mlpFiniteComplexity L_σ B_Z γ B₁ B₂ K ≤
      (2 * (B_Z * γ) ^ (2 / 3 : ℝ) / (1 - γ ^ (2 / 3 : ℝ))) ^ 3 := by
  have hγ23_lt : γ ^ (2 / 3 : ℝ) < 1 := by
    rcases eq_or_lt_of_le hγ0 with rfl | hpos
    · rw [Real.zero_rpow (by norm_num)]; norm_num
    · exact Real.rpow_lt_one hγ0 hγ1 (by norm_num)
  have hden_pos : 0 < 1 - γ ^ (2 / 3 : ℝ) := sub_pos.mpr hγ23_lt
  have hsum_le : ∑ k ∈ Finset.range K, (γ ^ (K - 1 - k)) ^ (2 / 3 : ℝ) *
      (L_σ * B_Z * B₁ k * B₂ k) ^ (2 / 3 : ℝ) ≤
      (B_Z * γ) ^ (2 / 3 : ℝ) / (1 - γ ^ (2 / 3 : ℝ)) := by
    have hterm : ∀ k ∈ Finset.range K, (γ ^ (K - 1 - k)) ^ (2 / 3 : ℝ) *
        (L_σ * B_Z * B₁ k * B₂ k) ^ (2 / 3 : ℝ) ≤
        (γ ^ (2 / 3 : ℝ)) ^ (K - 1 - k) * (B_Z * γ) ^ (2 / 3 : ℝ) := fun k _ ↦ by
      have hpow : (γ ^ (K - 1 - k)) ^ (2 / 3 : ℝ) = (γ ^ (2 / 3 : ℝ)) ^ (K - 1 - k) := by
        rw [← Real.rpow_natCast γ, ← Real.rpow_mul hγ0, mul_comm, Real.rpow_mul hγ0,
          Real.rpow_natCast]
      rw [hpow]
      have harg_nn : 0 ≤ L_σ * B_Z * B₁ k * B₂ k :=
        mul_nonneg (mul_nonneg (mul_nonneg hL hBZ) (hB1 k)) (hB2 k)
      refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow harg_nn ?_ (by norm_num))
        (pow_nonneg (Real.rpow_nonneg hγ0 _) _)
      calc L_σ * B_Z * B₁ k * B₂ k = B_Z * (L_σ * B₁ k * B₂ k) := by ring
        _ ≤ B_Z * γ := mul_le_mul_of_nonneg_left (hcontr k) hBZ
    have hgeom : ∑ k ∈ Finset.range K, (γ ^ (2 / 3 : ℝ)) ^ (K - 1 - k) ≤
        1 / (1 - γ ^ (2 / 3 : ℝ)) := by
      have hrev : ∑ k ∈ Finset.range K, (γ ^ (2 / 3 : ℝ)) ^ (K - 1 - k) =
          ∑ m ∈ Finset.range K, (γ ^ (2 / 3 : ℝ)) ^ m := Finset.sum_range_reflect _ K
      rw [hrev, geom_sum_eq hγ23_lt.ne, ← neg_div_neg_eq, neg_sub, neg_sub]
      have hnum : 1 - (γ ^ (2 / 3 : ℝ)) ^ K ≤ 1 := by
        linarith [pow_nonneg (Real.rpow_nonneg hγ0 (2 / 3 : ℝ)) K]
      exact div_le_div_of_nonneg_right hnum hden_pos.le
    calc ∑ k ∈ Finset.range K, (γ ^ (K - 1 - k)) ^ (2 / 3 : ℝ) *
            (L_σ * B_Z * B₁ k * B₂ k) ^ (2 / 3 : ℝ)
        ≤ (∑ k ∈ Finset.range K, (γ ^ (2 / 3 : ℝ)) ^ (K - 1 - k)) * (B_Z * γ) ^ (2 / 3 : ℝ) := by
          rw [Finset.sum_mul]; exact Finset.sum_le_sum hterm
      _ ≤ (1 / (1 - γ ^ (2 / 3 : ℝ))) * (B_Z * γ) ^ (2 / 3 : ℝ) :=
          mul_le_mul_of_nonneg_right hgeom (Real.rpow_nonneg (mul_nonneg hBZ hγ0) _)
      _ = (B_Z * γ) ^ (2 / 3 : ℝ) / (1 - γ ^ (2 / 3 : ℝ)) := by ring
  refine pow_le_pow_left₀ (mul_nonneg zero_le_two (Finset.sum_nonneg fun k _ ↦
    mul_nonneg (Real.rpow_nonneg (pow_nonneg hγ0 _) _)
      (Real.rpow_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hL hBZ) (hB1 k)) (hB2 k)) _))) ?_ 3
  calc 2 * ∑ k ∈ Finset.range K, _ ≤ 2 * ((B_Z * γ) ^ (2 / 3 : ℝ) / (1 - γ ^ (2 / 3 : ℝ))) :=
        mul_le_mul_of_nonneg_left hsum_le zero_le_two
    _ = 2 * (B_Z * γ) ^ (2 / 3 : ℝ) / (1 - γ ^ (2 / 3 : ℝ)) := by ring

private lemma sum_range_two_mul (K : ℕ) (f : ℕ → ℝ) :
    ∑ t ∈ Finset.range (2 * K), f t = ∑ k ∈ Finset.range K, (f (2 * k) + f (2 * k + 1)) := by
  induction K with
  | zero => simp
  | succ K' ih =>
    rw [mul_add, mul_one, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ]; ring

/-- **Finite-depth MLP covering number theorem** (dimension-free, via `exists_step_tree_cover`). -/
theorem mlp_finite_depth_covering {s n N : ℕ} (hs : 0 < s) (hN : 0 < N)
    {σ : ℝ → ℝ} {L_σ : ℝ≥0} (hσ : LipschitzWith L_σ σ) (hσ0 : σ 0 = 0)
    {B₁ B₂ : ℕ → ℝ} {B_Z γ : ℝ} (hBZ : 0 ≤ B_Z) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hB1 : ∀ k, 0 ≤ B₁ k) (hB2 : ∀ k, 0 ≤ B₂ k)
    (hcontr : ∀ k, (L_σ : ℝ) * B₁ k * B₂ k ≤ γ)
    (Z_sample : Fin N → BatchAct s n) (hZ : ∀ j, ‖Z_sample j‖ ≤ B_Z) (K : ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : Finset (BatchAct s n → BatchAct s n),
      C.Nonempty ∧ IsEmpiricalNet (mlpFiniteDepthClass σ B₁ B₂ K) ε Z_sample C ∧
      Real.log (C.card : ℝ) ≤
        384 * (mlpFiniteComplexity (L_σ : ℝ) B_Z γ B₁ B₂ K / ε ^ 2) *
          Real.log (2 * ((n : ℝ) + 1) * ((s : ℝ) * (N : ℝ))) := by
  classical
  let dec : (ℕ → Matrix (Fin n) (Fin n) ℝ) →
      (ℕ → Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ) :=
    fun X k ↦ (X (2 * k + 1), X (2 * k))
  let enc : (ℕ → Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ) →
      (ℕ → Matrix (Fin n) (Fin n) ℝ) :=
    fun W t ↦ if t % 2 = 0 then (W (t / 2)).2 else (W (t / 2)).1
  let feat : ℕ → (ℕ → Matrix (Fin n) (Fin n) ℝ) → Fin N → BatchAct s n := fun t X j ↦
    if t % 2 = 0 then evalLayers (fun _ ↦ mlpLayer σ) (t / 2) (Z_sample j) (dec X)
    else batchElemAct σ (mulRightAct
      (evalLayers (fun _ ↦ mlpLayer σ) (t / 2) (Z_sample j) (dec X)) (X (2 * (t / 2))))
  have hfeat_lt : ∀ t < 2 * K, ∀ X₁ X₂ : ℕ → Matrix (Fin n) (Fin n) ℝ,
      (∀ r < t, X₁ r = X₂ r) → ∀ j, feat t X₁ j = feat t X₂ j := fun t _ X₁ X₂ h j ↦ by
    have hlayer : evalLayers (fun _ ↦ mlpLayer σ) (t / 2) (Z_sample j) (dec X₁) =
        evalLayers (fun _ ↦ mlpLayer σ) (t / 2) (Z_sample j) (dec X₂) :=
      evalLayers_congr_lt _ _ fun k hk ↦ Prod.ext (h (2 * k + 1) (by omega)) (h (2 * k) (by omega))
    dsimp only [feat]; split_ifs with hev
    · exact hlayer
    · rw [hlayer, h (2 * (t / 2)) (by omega)]
  let B_Wstep : ℕ → ℝ := fun t ↦ if t % 2 = 0 then B₂ (t / 2) else B₁ (t / 2)
  let B_Zstep : ℕ → ℝ := fun t ↦ if t % 2 = 0 then B_Z else (L_σ : ℝ) * B_Z * B₂ (t / 2)
  let cstep : ℕ → ℝ := fun t ↦
    γ ^ (K - 1 - t / 2) * (if t % 2 = 0 then (L_σ : ℝ) * B₁ (t / 2) else 1)
  have hfeat_norm : ∀ t < 2 * K, ∀ X : ℕ → Matrix (Fin n) (Fin n) ℝ,
      (∀ r < t, matrixTwoOneNorm (X r) ≤ B_Wstep r) → ∀ j, ‖feat t X j‖ ≤ B_Zstep t := by
    intro t _ X hX j
    have hprev_W : ∀ k < t / 2, matrixTwoOneNorm (dec X k).1 ≤ B₁ k ∧
        matrixTwoOneNorm (dec X k).2 ≤ B₂ k := fun k hk ↦ by
      have h1 := hX (2 * k + 1) (by omega)
      have h2 := hX (2 * k) (by omega)
      simp only [B_Wstep, show (2 * k + 1) % 2 = 1 by omega, show (2 * k + 1) / 2 = k by omega,
        show (2 * k) % 2 = 0 by omega, show (2 * k) / 2 = k by omega, ↓reduceIte,
        one_ne_zero] at h1 h2
      exact ⟨h1, h2⟩
    have hZprev : ‖evalLayers (fun _ ↦ mlpLayer σ) (t / 2) (Z_sample j) (dec X)‖ ≤ B_Z := by
      have hpow := norm_mlp_evalLayers_le hσ hσ0 hγ0 hcontr (dec X) (t / 2) hprev_W (Z_sample j)
      have hgp : γ ^ (t / 2) ≤ 1 := pow_le_one₀ hγ0 hγ1
      calc ‖evalLayers (fun _ ↦ mlpLayer σ) (t / 2) (Z_sample j) (dec X)‖
          ≤ γ ^ (t / 2) * ‖Z_sample j‖ := hpow
        _ ≤ 1 * B_Z := mul_le_mul hgp (hZ j) (norm_nonneg _) zero_le_one
        _ = B_Z := one_mul B_Z
    dsimp only [feat, B_Zstep]; split_ifs with hev
    · exact hZprev
    · have hX2 : matrixTwoOneNorm (X (2 * (t / 2))) ≤ B₂ (t / 2) := by
        have h := hX (2 * (t / 2)) (by omega)
        simpa [B_Wstep, show (2 * (t / 2)) % 2 = 0 by omega,
          show (2 * (t / 2)) / 2 = t / 2 by omega] using h
      calc ‖batchElemAct σ (mulRightAct _ (X (2 * (t / 2))))‖
          ≤ (L_σ : ℝ) * ‖mulRightAct _ (X (2 * (t / 2)))‖ := norm_batchElemAct_le hσ hσ0 _
        _ ≤ (L_σ : ℝ) * (matrixTwoOneNorm (X (2 * (t / 2))) *
            ‖evalLayers (fun _ ↦ mlpLayer σ) (t / 2) (Z_sample j) (dec X)‖) :=
            mul_le_mul_of_nonneg_left (norm_mulRightAct_le_twoOneNorm _ _) L_σ.coe_nonneg
        _ ≤ (L_σ : ℝ) * (B₂ (t / 2) * B_Z) := mul_le_mul_of_nonneg_left
            (mul_le_mul hX2 hZprev (norm_nonneg _) (hB2 _)) L_σ.coe_nonneg
        _ = (L_σ : ℝ) * B_Z * B₂ (t / 2) := by ring
  obtain ⟨Net, hNe, hVal, hCov, hLog⟩ := exists_step_tree_cover hs hN (S := 2 * K) (mMax := n)
    (nRow := fun _ ↦ n) (nCol := fun _ ↦ n) (fun _ _ ↦ le_rfl) feat hfeat_lt
    (B_Z := B_Zstep) (B_W := B_Wstep) (c := cstep)
    (fun t _ ↦ by
      dsimp [B_Zstep]; split_ifs
      · exact hBZ
      · exact mul_nonneg (mul_nonneg L_σ.coe_nonneg hBZ) (hB2 (t / 2)))
    (fun t _ ↦ by dsimp [B_Wstep]; split_ifs <;> [exact hB2 _; exact hB1 _])
    (fun t _ ↦ by
      dsimp [cstep]; refine mul_nonneg (pow_nonneg hγ0 _) ?_
      split_ifs
      · exact mul_nonneg L_σ.coe_nonneg (hB1 (t / 2))
      · exact zero_le_one)
    hfeat_norm hε
  have hdec_val : ∀ X ∈ Net, ∀ k < K,
      matrixTwoOneNorm (dec X k).1 ≤ B₁ k ∧ matrixTwoOneNorm (dec X k).2 ≤ B₂ k := by
    intro X hX k hk
    have h1 := (hVal X hX).1 (2 * k + 1) (by omega)
    have h2 := (hVal X hX).1 (2 * k) (by omega)
    simp only [B_Wstep, show (2 * k + 1) % 2 = 1 by omega, show (2 * k + 1) / 2 = k by omega,
      show (2 * k) % 2 = 0 by omega, show (2 * k) / 2 = k by omega, ↓reduceIte,
      one_ne_zero] at h1 h2
    exact ⟨h1, h2⟩
  let C : Finset (BatchAct s n → BatchAct s n) :=
    Net.image fun X Z ↦ evalLayers (fun _ ↦ mlpLayer σ) K Z (dec X)
  refine ⟨C, hNe.image _, ⟨fun g hg ↦ ?_, fun f hf ↦ ?_⟩, ?_⟩
  · rcases Finset.mem_image.mp (Finset.mem_coe.mp hg) with ⟨X, hX, rfl⟩
    exact ⟨dec X, hdec_val X hX, rfl⟩
  · obtain ⟨W, hW, rfl⟩ := hf
    obtain ⟨X, hX, herr⟩ := hCov (enc W) fun t ht ↦ by
      dsimp only [enc, B_Wstep]; split_ifs
      · exact (hW (t / 2) (by omega)).2
      · exact (hW (t / 2) (by omega)).1
    refine ⟨_, Finset.mem_image_of_mem _ hX, fun j ↦ ?_⟩
    have hdiff_ind : ∀ m ≤ K, ‖evalLayers (fun _ ↦ mlpLayer σ) m (Z_sample j) W -
        evalLayers (fun _ ↦ mlpLayer σ) m (Z_sample j) (dec X)‖ ≤
        ∑ k ∈ Finset.range m, γ ^ (m - 1 - k) *
          ((L_σ : ℝ) * B₁ k * ‖mulRightAct (evalLayers (fun _ ↦ mlpLayer σ) k (Z_sample j) (dec X))
            ((W k).2 - (dec X k).2)‖ +
          ‖mulRightAct (batchElemAct σ (mulRightAct
            (evalLayers (fun _ ↦ mlpLayer σ) k (Z_sample j) (dec X)) (dec X k).2))
            ((W k).1 - (dec X k).1)‖) := by
      intro m hm; induction m with
      | zero => simp
      | succ m ih =>
        have hm_lt : m < K := hm
        have hW_m := hW m hm_lt
        have hprev := ih (Nat.le_of_succ_le hm)
        have hin := mlp_input_stability hσ
          (evalLayers (fun _ ↦ mlpLayer σ) m (Z_sample j) W)
          (evalLayers (fun _ ↦ mlpLayer σ) m (Z_sample j) (dec X)) (W m)
        have hM3 : (L_σ : ℝ) * matrixSpectralNorm (W m).1 * matrixSpectralNorm (W m).2 ≤ γ := by
          have h1 := (matrixSpectralNorm_le_twoOneNorm (W m).1).trans hW_m.1
          have h2 := (matrixSpectralNorm_le_twoOneNorm (W m).2).trans hW_m.2
          exact (mul_le_mul (mul_le_mul_of_nonneg_left h1 L_σ.coe_nonneg) h2
            (matrixSpectralNorm_nonneg _) (mul_nonneg L_σ.coe_nonneg (hB1 m))).trans (hcontr m)
        have hpar := mlp_param_stability hσ
          (evalLayers (fun _ ↦ mlpLayer σ) m (Z_sample j) (dec X)) (W m) (dec X m)
        have hW1_le : (L_σ : ℝ) * matrixSpectralNorm (W m).1 ≤ (L_σ : ℝ) * B₁ m :=
          mul_le_mul_of_nonneg_left
            ((matrixSpectralNorm_le_twoOneNorm _).trans hW_m.1) L_σ.coe_nonneg
        have hstep : ‖evalLayers (fun _ ↦ mlpLayer σ) (m + 1) (Z_sample j) W -
            evalLayers (fun _ ↦ mlpLayer σ) (m + 1) (Z_sample j) (dec X)‖ ≤
            γ * ‖evalLayers (fun _ ↦ mlpLayer σ) m (Z_sample j) W -
              evalLayers (fun _ ↦ mlpLayer σ) m (Z_sample j) (dec X)‖ +
            ((L_σ : ℝ) * B₁ m * ‖mulRightAct (evalLayers (fun _ ↦ mlpLayer σ) m (Z_sample j)
              (dec X)) ((W m).2 - (dec X m).2)‖ +
            ‖mulRightAct (batchElemAct σ (mulRightAct
              (evalLayers (fun _ ↦ mlpLayer σ) m (Z_sample j) (dec X)) (dec X m).2))
              ((W m).1 - (dec X m).1)‖) := by
          have h1 := hin.trans (mul_le_mul_of_nonneg_right hM3 (norm_nonneg _))
          have h2 : ‖mlpLayer σ (evalLayers (fun _ ↦ mlpLayer σ) m (Z_sample j) (dec X)) (W m) -
              mlpLayer σ (evalLayers (fun _ ↦ mlpLayer σ) m (Z_sample j) (dec X)) (dec X m)‖ ≤
              (L_σ : ℝ) * B₁ m * ‖mulRightAct (evalLayers (fun _ ↦ mlpLayer σ) m (Z_sample j)
                (dec X)) ((W m).2 - (dec X m).2)‖ +
              ‖mulRightAct (batchElemAct σ (mulRightAct
                (evalLayers (fun _ ↦ mlpLayer σ) m (Z_sample j) (dec X)) (dec X m).2))
                ((W m).1 - (dec X m).1)‖ := by
            linarith [hpar, mul_le_mul_of_nonneg_right hW1_le
              (norm_nonneg (mulRightAct (evalLayers (fun _ ↦ mlpLayer σ) m (Z_sample j) (dec X))
                ((W m).2 - (dec X m).2)))]
          exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h1 h2)
        rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul]
        have hmul_prev : γ * ‖evalLayers (fun _ ↦ mlpLayer σ) m (Z_sample j) W -
            evalLayers (fun _ ↦ mlpLayer σ) m (Z_sample j) (dec X)‖ ≤
            ∑ k ∈ Finset.range m, γ ^ (m - k) *
              ((L_σ : ℝ) * B₁ k * ‖mulRightAct (evalLayers (fun _ ↦ mlpLayer σ) k (Z_sample j)
                (dec X)) ((W k).2 - (dec X k).2)‖ +
              ‖mulRightAct (batchElemAct σ (mulRightAct
                (evalLayers (fun _ ↦ mlpLayer σ) k (Z_sample j) (dec X)) (dec X k).2))
                ((W k).1 - (dec X k).1)‖) := by
          refine (mul_le_mul_of_nonneg_left hprev hγ0).trans_eq ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hkl := Finset.mem_range.mp hk
          rw [← mul_assoc, ← pow_succ', show m - 1 - k + 1 = m - k by omega]
        linarith
    refine (hdiff_ind K le_rfl).trans ((le_of_eq ?_).trans (herr j))
    rw [sum_range_two_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [cstep, feat, enc, dec, show (2 * k) % 2 = 0 by omega, show (2 * k) / 2 = k by omega,
      show (2 * k + 1) % 2 = 1 by omega, show (2 * k + 1) / 2 = k by omega, ↓reduceIte,
      one_ne_zero, mul_one]; ring
  · have hpos : (0 : ℝ) < C.card := by exact_mod_cast (hNe.image _).card_pos
    have hcard : (C.card : ℝ) ≤ Net.card := by exact_mod_cast (Finset.card_image_le : C.card ≤ _)
    have hsum_eq : ∑ t ∈ Finset.range (2 * K), (B_Zstep t * B_Wstep t * cstep t) ^ (2 / 3 : ℝ) =
        2 * ∑ k ∈ Finset.range K, (γ ^ (K - 1 - k)) ^ (2 / 3 : ℝ) *
          ((L_σ : ℝ) * B_Z * B₁ k * B₂ k) ^ (2 / 3 : ℝ) := by
      rw [sum_range_two_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [B_Zstep, B_Wstep, cstep, show (2 * k) % 2 = 0 by omega,
        show (2 * k) / 2 = k by omega, show (2 * k + 1) % 2 = 1 by omega,
        show (2 * k + 1) / 2 = k by omega, ↓reduceIte, one_ne_zero, mul_one]
      have harg1 : B_Z * B₂ k * (γ ^ (K - 1 - k) * ((L_σ : ℝ) * B₁ k)) =
          γ ^ (K - 1 - k) * ((L_σ : ℝ) * B_Z * B₁ k * B₂ k) := by ring
      have harg2 : (L_σ : ℝ) * B_Z * B₂ k * B₁ k * γ ^ (K - 1 - k) =
          γ ^ (K - 1 - k) * ((L_σ : ℝ) * B_Z * B₁ k * B₂ k) := by ring
      have harg_nn : 0 ≤ (L_σ : ℝ) * B_Z * B₁ k * B₂ k :=
        mul_nonneg (mul_nonneg (mul_nonneg L_σ.coe_nonneg hBZ) (hB1 k)) (hB2 k)
      rw [harg1, harg2, Real.mul_rpow (pow_nonneg hγ0 _) harg_nn]; ring
    exact (Real.log_le_log hpos hcard).trans (by simpa [hsum_eq, mlpFiniteComplexity] using hLog)

/-- **Infinite-depth MLP union covering theorem** for
$\mathcal{F}_{\mathrm{MLP}} = \bigcup_{K \ge 1} \mathcal{F}_{\mathrm{MLP}, K}$ when
$L_\sigma B_{k1} B_{k2} \le \gamma < 1$. -/
theorem mlp_infinite_depth_union_covering {s n N : ℕ} (hs : 0 < s) (hN : 0 < N)
    {σ : ℝ → ℝ} {L_σ : ℝ≥0} (hσ : LipschitzWith L_σ σ) (hσ0 : σ 0 = 0)
    {B₁ B₂ : ℕ → ℝ} {B_Z γ : ℝ} (hBZ : 0 ≤ B_Z) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hB1 : ∀ k, 0 ≤ B₁ k) (hB2 : ∀ k, 0 ≤ B₂ k)
    (hcontr : ∀ k, (L_σ : ℝ) * B₁ k * B₂ k ≤ γ)
    (Z_sample : Fin N → BatchAct s n) (hZ : ∀ j, ‖Z_sample j‖ ≤ B_Z) {ε : ℝ} (hε : 0 < ε) :
    let C_MLP := (2 * (B_Z * γ) ^ (2 / 3 : ℝ) / (1 - γ ^ (2 / 3 : ℝ))) ^ 3
    ∃ (K_ε : ℕ) (C : Finset (BatchAct s n → BatchAct s n)),
      1 ≤ K_ε ∧ C.Nonempty ∧
      IsEmpiricalNet (mlpInfiniteDepthUnionClass σ B₁ B₂) ε Z_sample C ∧
      Real.log (C.card : ℝ) ≤ Real.log (K_ε : ℝ) +
        1536 * (C_MLP / ε ^ 2) * Real.log (2 * ((n : ℝ) + 1) * ((s : ℝ) * (N : ℝ))) := by
  classical
  intro C_MLP
  have hlog_nn : 0 ≤ Real.log (2 * ((n : ℝ) + 1) * ((s : ℝ) * (N : ℝ))) := by
    simpa [Nat.cast_mul] using log_two_add_one_mul_nonneg n (s * N) (Nat.mul_pos hs hN)
  have hpow_lim : Tendsto (fun K : ℕ ↦ 2 * γ ^ K * B_Z) atTop (𝓝 0) := by
    have h0 := tendsto_pow_atTop_nhds_zero_of_lt_one hγ0 hγ1
    simpa using (h0.const_mul 2).mul_const B_Z
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp (hpow_lim (Iio_mem_nhds (half_pos hε)))
  let K_ε := max 1 K₀; have hK1 : 1 ≤ K_ε := le_max_left 1 K₀
  have htail_Kε : 2 * γ ^ K_ε * B_Z ≤ ε / 2 := (hK₀ K_ε (le_max_right 1 K₀)).le
  set B_exp : ℝ := 1536 * (C_MLP / ε ^ 2) * Real.log (2 * ((n : ℝ) + 1) * ((s : ℝ) * (N : ℝ)))
  have hcov_each : ∀ K : ℕ, ∃ CK : Finset (BatchAct s n → BatchAct s n),
      CK.Nonempty ∧ IsEmpiricalNet (mlpFiniteDepthClass σ B₁ B₂ K) (ε / 2) Z_sample CK ∧
      (CK.card : ℝ) ≤ Real.exp B_exp := fun K ↦ by
    obtain ⟨CK, hne, hcov, hlog⟩ := mlp_finite_depth_covering hs hN hσ hσ0 hBZ hγ0 hγ1.le hB1 hB2
      hcontr Z_sample hZ K (half_pos hε)
    have hpos : (0 : ℝ) < CK.card := by exact_mod_cast hne.card_pos
    have hCF := mlpFiniteComplexity_le_uniform hBZ hγ0 hγ1 L_σ.coe_nonneg hB1 hB2 hcontr K
    have hle : Real.log (CK.card : ℝ) ≤ B_exp :=
      hlog.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right hCF (by positivity)) (by norm_num)) hlog_nn).trans_eq
        (by dsimp only [B_exp, C_MLP]; ring))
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
    · push Not at hle; obtain ⟨W, hW, rfl⟩ := hfK
      obtain ⟨g, hg, herr⟩ := (hCK_cov K_ε).2 (fun Z ↦ evalLayers (fun _ ↦ mlpLayer σ) K_ε Z W)
        ⟨W, fun k hk ↦ hW k (lt_trans hk hle), rfl⟩
      refine ⟨g, Finset.mem_biUnion.mpr ⟨K_ε, Finset.mem_Icc.mpr ⟨hK1, le_rfl⟩, hg⟩, fun j ↦ ?_⟩
      have hK_norm := (norm_mlp_evalLayers_le hσ hσ0 hγ0 hcontr W K hW (Z_sample j)).trans
        (mul_le_mul (pow_le_pow_of_le_one hγ0 hγ1.le hle.le) (hZ j) (norm_nonneg _)
          (pow_nonneg hγ0 _))
      have hKε_norm := (norm_mlp_evalLayers_le hσ hσ0 hγ0 hcontr W K_ε
        (fun k hk ↦ hW k (lt_trans hk hle)) (Z_sample j)).trans
        (mul_le_mul_of_nonneg_left (hZ j) (pow_nonneg hγ0 _))
      have hdiff : ‖evalLayers (fun _ ↦ mlpLayer σ) K (Z_sample j) W -
          evalLayers (fun _ ↦ mlpLayer σ) K_ε (Z_sample j) W‖ ≤ ε / 2 :=
        (norm_sub_le _ _).trans (by linarith)
      linarith [norm_sub_le_norm_sub_add_norm_sub
        (evalLayers (fun _ ↦ mlpLayer σ) K (Z_sample j) W)
        (evalLayers (fun _ ↦ mlpLayer σ) K_ε (Z_sample j) W) (g (Z_sample j)), herr j]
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
