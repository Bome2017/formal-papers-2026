module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xianchao Xiu, Shenghao Sun, Xinrong Li,
   Jiyuan Tao, "Heaviside Low-Rank Support Matrix Machine", arXiv:2603.00491 (v1),
   https://arxiv.org/abs/2603.00491. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_00491.HeavisideProx
public import Papers.arxiv_2603_00491.KKT

/-!
# Source Discrepancy Counterexamples and Repairs for HL-SMM (`arXiv:2603.00491v1`)

This module formalizes compiling counterexamples on genuine carriers (`EuclideanSpace ℝ (Fin 1)`,
`Matrix (Fin 2) (Fin 2) ℝ`, and bias-absorbed `Matrix (Fin 3) (Fin 2) ℝ`) together with exact
mathematical repairs for the three discrepancies in Section 3 (`\label{sec3}`) of Xianchao Xiu,
Shenghao Sun, Xinrong Li, and Jiyuan Tao, *Heaviside Low-Rank Support Matrix Machine*
(`arXiv:2603.00491v1`):

1. **$\mathbf{z}$-subproblem scaling typo (`manuscript.tex`, lines 674–685)**: completing the
   square on $\beta \|\mathbf{z}_+\|_0 + \sigma \|\mathbf{z} - \mathbf{v}\|^2 +
   \frac{\tau_2}{2}\|\mathbf{z} - \mathbf{z}^k\|^2$ divides by $\sigma + \tau_2$ instead of
   $2\sigma + \tau_2$, producing `zSubproblemUnscaledCandidate`, which fails to minimize
   `zSubproblemObj` (`zSubproblem_unscaled_formula_counterexample`). Dividing by $2\sigma + \tau_2$
   restores exact equivalence with `heavisideProxObj` (`zSubproblemObj_eq_heavisideProxObj`) and
   global optimality (`zSubproblemCandidate_isGlobalMin`).
2. **Proof constant typo in Theorem `\ref{C2}` (`manuscript.tex`, line 737)**: bounding
   $\frac{\tau_1}{2}\|\Delta\mathbf{W}\|_{\mathrm{F}}^2 + \frac{\tau_2}{2}\|\Delta\mathbf{z}\|^2 +
   \frac{\tau_3}{2}(\Delta b)^2$ below with $\tau = \max\{\tau_1, \tau_2, \tau_3\}$ fails when
   the step sizes differ (`max_tau_descent_counterexample`), whereas $\tau = \min\{\tau_1, \tau_2,
   \tau_3\}$ holds universally (`min_tau_weighted_sum_sq_le`).
3. **Full bias-absorption counterexample to unguarded Theorem 2 (`manuscript.tex`, lines 581–607)**:
   `exists_augmented_isKKTPoint_not_isLocalMinRSMM3` strengthens
   `exists_isKKTPoint_not_isLocalMinRSMM3` to satisfy every standing assumption of Subsection 3.1
   (`augmentSample`, `augmentWeight`, $y_i \in \{-1, 1\}$, $1 \le r < \min(p, q)$, $\mathbf{W} \ne
   0$, $b \ne 0$).

## Main declarations

- `Papers.«arxiv-2603.00491».zSubproblemObj`,
  `Papers.«arxiv-2603.00491».zSubproblemUnscaledCandidate`,
  `Papers.«arxiv-2603.00491».zSubproblemCandidate`,
  `Papers.«arxiv-2603.00491».zSubproblemObj_eq_heavisideProxObj`,
  `Papers.«arxiv-2603.00491».zSubproblemCandidate_isGlobalMin`,
  `Papers.«arxiv-2603.00491».zSubproblem_unscaled_formula_counterexample`,
  `Papers.«arxiv-2603.00491».not_forall_zSubproblemObj_le_unscaledCandidate`.
- `Papers.«arxiv-2603.00491».max_tau_descent_counterexample`,
  `Papers.«arxiv-2603.00491».min_tau_weighted_sum_sq_le`.
- `Papers.«arxiv-2603.00491».exists_augmented_isKKTPoint_not_isLocalMinRSMM3`.
-/

@[expose] public section

namespace Papers.arxiv_2603_00491

open Filter Set
open scoped Matrix Topology

/-! ### 1. $\mathbf{z}$-Subproblem Scaling Typo (`manuscript.tex`, Lines 674–685) -/

section ZSubproblemCounterexample

/-- The $\mathbf{z}$-subproblem objective in `\eqref{sub-z}` (`manuscript.tex`, line 670),
$\beta \|\mathbf{z}_+\|_0 + \sigma \|\mathbf{z} - \mathbf{v}\|^2 +
\frac{\tau_2}{2} \|\mathbf{z} - \mathbf{z}^k\|^2$, with $\mathbf{v} = \mathbf{1} -
\mathscr{A}(\mathbf{W}) - b\mathbf{y}$. -/
noncomputable def zSubproblemObj {m : ℕ} (β σ τ₂ : ℝ)
    (v zk z : EuclideanSpace ℝ (Fin m)) : ℝ :=
  β * heavisideLoss z + σ * ‖z - v‖ ^ 2 + (τ₂ / 2) * ‖z - zk‖ ^ 2

/-- Definitional expansion of `zSubproblemObj`. -/
theorem zSubproblemObj_def {m : ℕ} (β σ τ₂ : ℝ) (v zk z : EuclideanSpace ℝ (Fin m)) :
    zSubproblemObj β σ τ₂ v zk z =
      β * heavisideLoss z + σ * ‖z - v‖ ^ 2 + (τ₂ / 2) * ‖z - zk‖ ^ 2 := rfl

/-- The unscaled $\mathbf{z}$-subproblem candidate printed in `manuscript.tex` (lines 678–685),
which divides by $\sigma + \tau_2$ instead of $2\sigma + \tau_2$. -/
noncomputable def zSubproblemUnscaledCandidate {m : ℕ} (β σ τ₂ : ℝ)
    (v zk : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  heavisideProx (2 * β / (σ + τ₂)) ((2 * σ / (σ + τ₂)) • v + (τ₂ / (σ + τ₂)) • zk)

/-- Definitional expansion of `zSubproblemUnscaledCandidate`. -/
theorem zSubproblemUnscaledCandidate_def {m : ℕ} (β σ τ₂ : ℝ)
    (v zk : EuclideanSpace ℝ (Fin m)) :
    zSubproblemUnscaledCandidate β σ τ₂ v zk =
      heavisideProx (2 * β / (σ + τ₂))
        ((2 * σ / (σ + τ₂)) • v + (τ₂ / (σ + τ₂)) • zk) := rfl

/-- The corrected $\mathbf{z}$-subproblem proximal update obtained by completing the square with
denominator $2\sigma + \tau_2$ and proximal parameter $\gamma = \beta / (2\sigma + \tau_2)$. -/
noncomputable def zSubproblemCandidate {m : ℕ} (β σ τ₂ : ℝ)
    (v zk : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  heavisideProx (β / (2 * σ + τ₂))
    ((2 * σ / (2 * σ + τ₂)) • v + (τ₂ / (2 * σ + τ₂)) • zk)

/-- Definitional expansion of `zSubproblemCandidate`. -/
theorem zSubproblemCandidate_def {m : ℕ} (β σ τ₂ : ℝ)
    (v zk : EuclideanSpace ℝ (Fin m)) :
    zSubproblemCandidate β σ τ₂ v zk =
      heavisideProx (β / (2 * σ + τ₂))
        ((2 * σ / (2 * σ + τ₂)) • v + (τ₂ / (2 * σ + τ₂)) • zk) := rfl

/-- Exact completing-the-square identity for the $\mathbf{z}$-subproblem objective when
$2\sigma + \tau_2 \ne 0$. -/
theorem zSubproblemObj_eq_heavisideProxObj {m : ℕ} {β σ τ₂ : ℝ} (hden : 2 * σ + τ₂ ≠ 0)
    (v zk z : EuclideanSpace ℝ (Fin m)) :
    zSubproblemObj β σ τ₂ v zk z =
      (2 * σ + τ₂) * heavisideProxObj (β / (2 * σ + τ₂))
        ((2 * σ / (2 * σ + τ₂)) • v + (τ₂ / (2 * σ + τ₂)) • zk) z +
      (σ * τ₂ / (2 * σ + τ₂)) * ‖v - zk‖ ^ 2 := by
  have hden' : σ * 2 + τ₂ ≠ 0 := by rwa [mul_comm σ 2]
  rw [zSubproblemObj_def, heavisideProxObj_def, EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    add_assoc, mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  have hβ : (2 * σ + τ₂) * (β / (2 * σ + τ₂) * heavisideLoss z) = β * heavisideLoss z := by
    field_simp [hden, hden']
  have hsum : ∑ i : Fin m, (σ * (z i - v i) ^ 2 + τ₂ / 2 * (z i - zk i) ^ 2) =
      ∑ i : Fin m, ((2 * σ + τ₂) * (1 / 2 * (z i -
        ((2 * σ / (2 * σ + τ₂)) • v + (τ₂ / (2 * σ + τ₂)) • zk) i) ^ 2) +
        σ * τ₂ / (2 * σ + τ₂) * (v i - zk i) ^ 2) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp [hden, hden']
    ring
  simp only [Finset.sum_add_distrib, PiLp.sub_apply] at hsum ⊢
  rw [Finset.mul_sum]
  linarith

/-- Global optimality of the corrected proximal update `zSubproblemCandidate` when $\beta > 0$
and $2\sigma + \tau_2 > 0$. -/
theorem zSubproblemCandidate_isGlobalMin {m : ℕ} {β σ τ₂ : ℝ} (hβ : 0 < β)
    (hden : 0 < 2 * σ + τ₂) (v zk z : EuclideanSpace ℝ (Fin m)) :
    zSubproblemObj β σ τ₂ v zk (zSubproblemCandidate β σ τ₂ v zk) ≤
      zSubproblemObj β σ τ₂ v zk z := by
  rw [zSubproblemObj_eq_heavisideProxObj hden.ne', zSubproblemObj_eq_heavisideProxObj hden.ne']
  have hprox := (mem_heavisideProxSet_iff.mp
    (heavisideProx_mem_heavisideProxSet (by positivity : 0 < β / (2 * σ + τ₂))
      ((2 * σ / (2 * σ + τ₂)) • v + (τ₂ / (2 * σ + τ₂)) • zk))) z
  exact add_le_add_left (mul_le_mul_of_nonneg_left hprox hden.le) _

/-- Counterexample to the unscaled $\mathbf{z}$-subproblem update in `manuscript.tex`
(lines 674–685, `arXiv:2603.00491v1`): for $m = 1$, $\beta = \sigma = \tau_2 = 1$,
$\mathbf{v} = (13/10)$, and $\mathbf{z}^k = \mathbf{0}$, the unscaled candidate evaluates to
$\mathbf{0}$ with objective $169/100$, whereas $\mathbf{z}^* = (13/15)$ achieves strictly smaller
objective $469/300 < 169/100$, so the unscaled candidate is not a global minimizer. -/
theorem zSubproblem_unscaled_formula_counterexample :
    ∃ (β σ τ₂ : ℝ) (v zk : EuclideanSpace ℝ (Fin 1)),
      0 < β ∧ 0 < σ ∧ 0 < τ₂ ∧
      zSubproblemUnscaledCandidate β σ τ₂ v zk = 0 ∧
      ∃ z : EuclideanSpace ℝ (Fin 1),
        zSubproblemObj β σ τ₂ v zk z <
          zSubproblemObj β σ τ₂ v zk (zSubproblemUnscaledCandidate β σ τ₂ v zk) := by
  let v : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (13 / 10 : ℝ))
  let zStar : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (13 / 15 : ℝ))
  have hcand : zSubproblemUnscaledCandidate 1 1 1 v 0 = 0 := by
    ext i; fin_cases i
    rw [zSubproblemUnscaledCandidate_def, heavisideProx_apply_of_gt_le]
    · simp
    · simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul, mul_zero,
        add_zero, v]
      norm_num
    · simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul, mul_zero,
        add_zero, v]
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2 * 1 / (1 + 1) * (13 / 10))]
      exact Real.sqrt_le_sqrt (by norm_num)
  refine ⟨1, 1, 1, v, 0, zero_lt_one, zero_lt_one, zero_lt_one, hcand, zStar, ?_⟩
  rw [hcand]
  have h0 : zSubproblemObj 1 1 1 v 0 0 = 169 / 100 := by
    simp only [zSubproblemObj_def, heavisideLoss_zero, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_one, PiLp.zero_apply, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero, add_zero, v]
    norm_num
  have hz : zSubproblemObj 1 1 1 v 0 zStar = 469 / 300 := by
    simp only [zSubproblemObj_def, heavisideLoss_def, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_one, sub_zero, v, zStar]
    rw [heavisideStep_of_pos (by norm_num : (0 : ℝ) < 13 / 15)]
    norm_num
  linarith

/-- Negation of universal global optimality of the unscaled $\mathbf{z}$-subproblem formula. -/
theorem not_forall_zSubproblemObj_le_unscaledCandidate :
    ¬ ∀ (β σ τ₂ : ℝ) (v zk z : EuclideanSpace ℝ (Fin 1)),
      0 < β → 0 < σ → 0 < τ₂ →
      zSubproblemObj β σ τ₂ v zk (zSubproblemUnscaledCandidate β σ τ₂ v zk) ≤
        zSubproblemObj β σ τ₂ v zk z := by
  intro hall
  obtain ⟨β, σ, τ₂, v, zk, hβ, hσ, hτ₂, _, z, hlt⟩ := zSubproblem_unscaled_formula_counterexample
  exact not_lt_of_ge (hall β σ τ₂ v zk z hβ hσ hτ₂) hlt

end ZSubproblemCounterexample

/-! ### 2. Descent Constant Typo in Theorem `\ref{C2}` (`manuscript.tex`, Line 737) -/

section DescentConstantCounterexample

/-- Counterexample to the $\tau = \max\{\tau_1, \tau_2, \tau_3\}$ lower bound in the proof of
Theorem `\ref{C2}` (`manuscript.tex`, line 737, `arXiv:2603.00491v1`): taking $\tau_1 = 1$,
$\tau_2 = 2$, $\tau_3 = 2$, $\Delta \mathbf{W} = E_{0,0} \ne \mathbf{0}$ in
$\mathbb{R}^{2 \times 2}$, $\Delta \mathbf{z} = \mathbf{0} \in \mathbb{R}^1$, and
$\Delta b = 0$, the weighted descent quantity $1/2$ is strictly less than
$\frac{\max\{\tau_1, \tau_2, \tau_3\}}{2}(\|\Delta \mathbf{W}\|_{\mathrm{F}}^2 +
\|\Delta \mathbf{z}\|^2 + (\Delta b)^2) = 1$. -/
theorem max_tau_descent_counterexample :
    ∃ (τ₁ τ₂ τ₃ : ℝ) (ΔW : Matrix (Fin 2) (Fin 2) ℝ)
      (Δz : EuclideanSpace ℝ (Fin 1)) (Δb : ℝ),
      0 < τ₁ ∧ 0 < τ₂ ∧ 0 < τ₃ ∧ ΔW ≠ 0 ∧
      (τ₁ / 2) * Matrix.matrixFrobNorm ΔW ^ 2 + (τ₂ / 2) * ‖Δz‖ ^ 2 + (τ₃ / 2) * Δb ^ 2 <
        (max τ₁ (max τ₂ τ₃) / 2) *
          (Matrix.matrixFrobNorm ΔW ^ 2 + ‖Δz‖ ^ 2 + Δb ^ 2) := by
  let ΔW : Matrix (Fin 2) (Fin 2) ℝ := Matrix.single 0 0 1
  have hΔW : ΔW ≠ 0 := by
    intro h
    have h00 : ΔW 0 0 = (0 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 := congr_fun (congr_fun h 0) 0
    simp [ΔW] at h00
  have hfrob : Matrix.matrixFrobNorm ΔW ^ 2 = 1 := by
    rw [Matrix.matrixFrobNorm_sq]
    simp [Fin.sum_univ_two, ΔW]
  refine ⟨1, 2, 2, ΔW, 0, 0, zero_lt_one, zero_lt_two, zero_lt_two, hΔW, ?_⟩
  rw [hfrob]
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
  norm_num

/-- Corrected descent constant bound for Theorem `\ref{C2}` (`manuscript.tex`, line 737):
replacing $\max\{\tau_1, \tau_2, \tau_3\}$ by $\tau = \min\{\tau_1, \tau_2, \tau_3\}$ yields
$\frac{\tau}{2}(\|\Delta \mathbf{W}\|_{\mathrm{F}}^2 + \|\Delta \mathbf{z}\|^2 + (\Delta b)^2)
\le \frac{\tau_1}{2}\|\Delta \mathbf{W}\|_{\mathrm{F}}^2 + \frac{\tau_2}{2}\|\Delta \mathbf{z}\|^2
+ \frac{\tau_3}{2}(\Delta b)^2$ unconditionally for all step sizes $\tau_1, \tau_2, \tau_3 \in
\mathbb{R}$ and increments $(\Delta \mathbf{W}, \Delta \mathbf{z}, \Delta b)$. -/
theorem min_tau_weighted_sum_sq_le {p q m : ℕ} (τ₁ τ₂ τ₃ : ℝ)
    (ΔW : Matrix (Fin p) (Fin q) ℝ) (Δz : EuclideanSpace ℝ (Fin m)) (Δb : ℝ) :
    (min τ₁ (min τ₂ τ₃) / 2) *
        (Matrix.matrixFrobNorm ΔW ^ 2 + ‖Δz‖ ^ 2 + Δb ^ 2) ≤
      (τ₁ / 2) * Matrix.matrixFrobNorm ΔW ^ 2 + (τ₂ / 2) * ‖Δz‖ ^ 2 + (τ₃ / 2) * Δb ^ 2 := by
  have h1 : min τ₁ (min τ₂ τ₃) ≤ τ₁ := min_le_left _ _
  have h2 : min τ₁ (min τ₂ τ₃) ≤ τ₂ := (min_le_right _ _).trans (min_le_left _ _)
  have h3 : min τ₁ (min τ₂ τ₃) ≤ τ₃ := (min_le_right _ _).trans (min_le_right _ _)
  have hw : 0 ≤ Matrix.matrixFrobNorm ΔW ^ 2 := sq_nonneg _
  have hz : 0 ≤ ‖Δz‖ ^ 2 := sq_nonneg _
  have hb : 0 ≤ Δb ^ 2 := sq_nonneg _
  nlinarith

end DescentConstantCounterexample

/-! ### 3. Full Bias-Absorption Counterexample to Unguarded Theorem 2 (Lines 581–607) -/

section AugmentedTheorem2Counterexample

/-- **Full standing-assumption counterexample to unguarded Theorem 2 (`arXiv:2603.00491v1`,
lines 581–607)**: taking $p = q = 2$, $1 \le r = 1 < \min(p, q)$, $m = 1$, $y_1 = 1 \in \{-1, 1\}$,
$\beta = 1 > 0$, $\mathbf{X}_1 = \mathrm{diag}(3/4, -4)$, $\mathbf{W} = \mathrm{diag}(12/25, 0)
\ne \mathbf{0}$, and $b = 16/25 \ne 0$, the bias-absorbed pair
$(\hat{\mathbf{W}}^*, \mathbf{z}^*) = (\mathrm{augmentWeight}\, 0\, \mathbf{W}\, b, \mathbf{0})$
with $\mathbf{A} = \mathrm{augmentSample}\, 0\, \mathbf{X}\, \mathbf{y}$ satisfies Assumption 1
(`SatisfiesRankCQ`) and `IsKKTPoint`, yet is **not** a local minimizer of `\eqref{RSMM3}`. -/
theorem exists_augmented_isKKTPoint_not_isLocalMinRSMM3 :
    ∃ (X : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ) (y : EuclideanSpace ℝ (Fin 1))
      (W : Matrix (Fin 2) (Fin 2) ℝ) (b : ℝ) (D : Matrix.FullSVD 3 2)
      (z : EuclideanSpace ℝ (Fin 1)),
      (∀ i, y i = 1 ∨ y i = -1) ∧ W ≠ 0 ∧ b ≠ 0 ∧
        (augmentWeight (0 : Fin 2) W b).rank = 1 ∧
        D.IsFullSVD (augmentWeight (0 : Fin 2) W b) ∧
        SatisfiesRankCQ (augmentSample (0 : Fin 2) X y) 1 D (augmentWeight (0 : Fin 2) W b) ∧
        IsKKTPoint (augmentSample (0 : Fin 2) X y) 1 1 (augmentWeight (0 : Fin 2) W b) z ∧
        ¬ IsLocalMinRSMM3 (augmentSample (0 : Fin 2) X y) 1 1
          (augmentWeight (0 : Fin 2) W b, z) := by
  let X₀ : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ !![3 / 4, 0; 0, -4]
  let y₀ : EuclideanSpace ℝ (Fin 1) := allOnesVec 1
  let W₀ : Matrix (Fin 2) (Fin 2) ℝ := !![12 / 25, 0; 0, 0]
  let b₀ : ℝ := 16 / 25
  let What : Matrix (Fin 3) (Fin 2) ℝ := augmentWeight (0 : Fin 2) W₀ b₀
  let A₀ : Fin 1 → Matrix (Fin 3) (Fin 2) ℝ := augmentSample (0 : Fin 2) X₀ y₀
  let z₀ : EuclideanSpace ℝ (Fin 1) := 0
  let U₀ : Matrix (Fin 3) (Fin 3) ℝ := !![3 / 5, 0, 4 / 5; 0, 1, 0; 4 / 5, 0, -3 / 5]
  let D₀ : Matrix.FullSVD 3 2 := ⟨U₀, ![4 / 5, 0], 1⟩
  have hU₀ : U₀ ∈ Matrix.orthogonalGroup (Fin 3) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff']
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [U₀, Matrix.mul_apply, Fin.sum_univ_three, Function.swap] <;> norm_num
  have hsig₀ (i : Fin 3) (j : Fin 2) :
      D₀.sigmaMatrix i j = if i = 0 ∧ j = 0 then 4 / 5 else 0 := by
    rw [Matrix.FullSVD.sigmaMatrix_apply]; fin_cases i <;> fin_cases j <;> simp [D₀]
  have hWhat_eq : What = !![12 / 25, 0; 0, 0; 16 / 25, 0] := by
    refine Matrix.ext fun i j ↦ ?_
    refine Fin.lastCases ?_ (fun r ↦ ?_) i
    · rw [show What = augmentWeight (0 : Fin 2) W₀ b₀ from rfl, augmentWeight_last]
      fin_cases j <;> simp [b₀]
    · rw [show What = augmentWeight (0 : Fin 2) W₀ b₀ from rfl, augmentWeight_castSucc]
      fin_cases r <;> fin_cases j <;> simp [W₀]
  have hA₀_eq : A₀ 0 = !![-3 / 4, 0; 0, 4; -1, 0] := by
    refine Matrix.ext fun i j ↦ ?_
    refine Fin.lastCases ?_ (fun r ↦ ?_) i
    · rw [show A₀ = augmentSample (0 : Fin 2) X₀ y₀ from rfl, augmentSample_last]
      fin_cases j <;> simp [y₀]
    · rw [show A₀ = augmentSample (0 : Fin 2) X₀ y₀ from rfl, augmentSample_castSucc]
      fin_cases r <;> fin_cases j <;> simp [X₀, y₀]; norm_num
  have hD₀ : D₀.IsFullSVD What := by
    refine ⟨hU₀, Submonoid.one_mem _,
      fun i ↦ by dsimp [D₀]; fin_cases i <;> norm_num,
      fun i j hij ↦ by dsimp [D₀]; fin_cases i <;> fin_cases j <;> simp_all; norm_num, ?_⟩
    rw [hWhat_eq]
    ext i j; rw [Matrix.FullSVD.eval_def, Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;>
      simp only [U₀, D₀, hsig₀, Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply,
        Matrix.transpose_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Fin.zero_eta, Fin.mk_one, Fin.isValue] <;> norm_num
  have hWhat_rk : What.rank = 1 := by
    have h0 := (hD₀.toOrderedThinSVD.singularValues_pos_iff_lt_rank ⟨0, by decide⟩).mp
      (by simp [D₀])
    have h1 : ¬ ((1 : ℕ) < What.rank) := fun hlt ↦ by
      have hp := (hD₀.toOrderedThinSVD.singularValues_pos_iff_lt_rank ⟨1, by decide⟩).mpr hlt
      have hs1 : D₀.toThin.s ⟨1, by decide⟩ = 0 := rfl
      linarith
    omega
  have hfeas₀ : (What, z₀) ∈ hlSmmFeasibleSet A₀ 1 :=
    ⟨by ext i; fin_cases i
        simp [hWhat_eq, hA₀_eq, z₀, Matrix.frobeniusBilin_apply, Fin.sum_univ_two,
          Fin.sum_univ_three]; norm_num,
      by rw [mem_rankConstraintSet_iff, hWhat_rk]⟩
  have hcq₀ : SatisfiesRankCQ A₀ 1 D₀ What :=
    ⟨fun _ ↦ by
      rw [hWhat_rk, Fintype.linearIndependent_iff]; intro g hg i; fin_cases i
      have h00 := congrFun (congrFun hg 0) 0
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Matrix.smul_apply,
        Matrix.zero_apply, smul_eq_mul, tangentTestMatrix_apply, D₀, U₀, hA₀_eq, Matrix.mul_apply,
        Fin.sum_univ_two, Fin.sum_univ_three, Matrix.transpose_apply, Matrix.one_apply,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Fin.isValue, Fin.val_zero, Nat.zero_lt_one, or_self, ↓reduceIte] at h00
      norm_num at h00; exact h00,
      fun hlt ↦ absurd hWhat_rk hlt.ne⟩
  have hkkt₀ : IsKKTPoint A₀ 1 1 What z₀ := by
    let lam₀ : EuclideanSpace ℝ (Fin 1) := (16 / 25 : ℝ) • allOnesVec 1
    refine ⟨hfeas₀, D₀, lam₀, hD₀, ?_, lam₀,
      fun i ↦ by fin_cases i; simp [z₀, lam₀]; norm_num, by simp⟩
    rw [mem_rankRegularNormalCone_iff_forall_mul_eq_zero hD₀ hWhat_rk]
    intro a b hab
    have hgrad_eq : -(gradWLagrangian A₀ What lam₀) = !![0, 0; 0, -(64 / 25); 0, 0] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [gradWLagrangian_def, matrixMeasurementAdjoint_def, hWhat_eq, hA₀_eq, lam₀] <;>
        norm_num
    rw [hgrad_eq]
    fin_cases a <;> fin_cases b <;>
      simp [D₀, U₀, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three] at hab ⊢
  have hW₀_ne : W₀ ≠ 0 := fun h ↦ by
    have := congrFun (congrFun h 0) 0; simp [W₀] at this
  refine ⟨X₀, y₀, W₀, b₀, D₀, z₀, fun _ ↦ Or.inl rfl, hW₀_ne, by norm_num [b₀], hWhat_rk, hD₀,
    hcq₀, hkkt₀, fun hmin ↦ ?_⟩
  let c : ℝ → ℝ := fun t ↦ 4 / 5 - (3 / 2) * t ^ 2
  let Wtilde : ℝ → Matrix (Fin 3) (Fin 2) ℝ := fun t ↦ !![c t, t; -t, -(t ^ 2) / c t; 0, 0]
  let Wcurve : ℝ → Matrix (Fin 3) (Fin 2) ℝ := fun t ↦ U₀ * Wtilde t
  let zcurve : ℝ → EuclideanSpace ℝ (Fin 1) :=
    fun t ↦ allOnesVec 1 + matrixMeasurementOp A₀ (Wcurve t)
  have hc_ge {t : ℝ} (ht4 : t ≤ 1 / 4) (ht0 : 0 < t) : 3 / 5 ≤ c t := by dsimp [c]; nlinarith
  have hW_rk {t : ℝ} (ht0 : 0 < t) (ht4 : t ≤ 1 / 4) : (Wcurve t).rank ≤ 1 := by
    have hc0 : c t ≠ 0 := by linarith [hc_ge ht4 ht0]
    let L : Matrix (Fin 3) (Fin 1) ℝ := !![c t; -t; 0]
    let R : Matrix (Fin 1) (Fin 2) ℝ := !![1, t / c t]
    have hLR : Wtilde t = L * R := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Wtilde, L, R, Matrix.mul_apply] <;>
        field_simp [hc0]
    have htilde_rk : (Wtilde t).rank ≤ 1 := by
      rw [hLR]; exact (Matrix.rank_mul_le_left L R).trans
        ((Matrix.rank_le_card_width (A := L)).trans_eq (Fintype.card_fin 1))
    exact (Matrix.rank_mul_le_right U₀ (Wtilde t)).trans htilde_rk
  have hz_neg {t : ℝ} (ht0 : 0 < t) (ht4 : t ≤ 1 / 4) : zcurve t 0 < 0 := by
    have hc0 : 0 < c t := by linarith [hc_ge ht4 ht0]
    have hc_lt : c t < 4 / 5 := by dsimp [c]; nlinarith [sq_pos_of_pos ht0]
    have hval : zcurve t 0 = (15 / 8) * t ^ 2 - 4 * (t ^ 2 / c t) := by
      simp [zcurve, Wcurve, Wtilde, U₀, hA₀_eq, c, Matrix.frobeniusBilin_apply,
        Fin.sum_univ_two, Fin.sum_univ_three]; ring
    rw [hval, sub_lt_zero, mul_div_assoc', lt_div_iff₀ hc0]; nlinarith [sq_pos_of_pos ht0]
  have hobj_lt {t : ℝ} (ht0 : 0 < t) (ht4 : t ≤ 1 / 4) :
      hlSmmObj (1 : ℝ) (Wcurve t) (zcurve t) < hlSmmObj (1 : ℝ) What z₀ := by
    have hc0 : 0 < c t := by linarith [hc_ge ht4 ht0]
    have hloss : heavisideLoss (zcurve t) = 0 := by
      rw [heavisideLoss_def, Fin.sum_univ_one, heavisideStep_of_nonpos (hz_neg ht0 ht4).le]
    have hnorm0 : Matrix.matrixFrobNorm What ^ 2 = 16 / 25 := by
      rw [hWhat_eq, Matrix.matrixFrobNorm_sq]
      simp [Fin.sum_univ_two, Fin.sum_univ_three]; norm_num
    have hnorm_eq : Matrix.matrixFrobNorm (Wcurve t) ^ 2 =
        Matrix.matrixFrobNorm (Wtilde t) ^ 2 := by
      dsimp [Wcurve]
      rw [Matrix.matrixFrobNorm_sq, Matrix.matrixFrobNorm_sq]
      simp [Wtilde, U₀, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three]
      ring
    have hnorm_t : Matrix.matrixFrobNorm (Wcurve t) ^ 2 < 16 / 25 := by
      have hnorm_sum : Matrix.matrixFrobNorm (Wtilde t) ^ 2 =
          c t ^ 2 + t ^ 2 + ((-t) ^ 2 + (-(t ^ 2) / c t) ^ 2) := by
        rw [Matrix.matrixFrobNorm_sq]
        simp [Wtilde, Fin.sum_univ_two, Fin.sum_univ_three]
      rw [hnorm_eq, hnorm_sum]
      have hsq1 : (c t) ^ 2 = 16 / 25 - (12 / 5) * t ^ 2 + (9 / 4) * t ^ 4 := by dsimp [c]; ring
      have hc_sq : (9 / 25 : ℝ) ≤ (c t) ^ 2 := by nlinarith [hc_ge ht4 ht0]
      have hsq2 : (-(t ^ 2) / c t) ^ 2 ≤ (25 / 9) * t ^ 4 := by
        rw [div_pow, neg_sq, div_le_iff₀ (sq_pos_of_pos hc0)]; nlinarith [sq_nonneg (t ^ 2)]
      have hneg_sq : (-t) ^ 2 = t ^ 2 := neg_sq _
      have ht2_le : t ^ 2 ≤ 1 / 16 := by nlinarith
      have ht4_le : t ^ 4 ≤ (1 / 16) * t ^ 2 := by nlinarith [sq_nonneg (t ^ 2)]
      linarith [sq_pos_of_pos ht0]
    rw [hlSmmObj_def, hlSmmObj_def, hloss, heavisideLoss_zero, hnorm0]; linarith
  let Wlim : Matrix (Fin 3) (Fin 2) ℝ := !![4 / 5, 0; 0, 0; 0, 0]
  have hWtilde_tendsto : Tendsto Wtilde (𝓝 (0 : ℝ)) (𝓝 Wlim) := by
    refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
    fin_cases i <;> fin_cases j <;> dsimp [Wtilde, Wlim, c]
    · exact (continuous_const.sub (continuous_const.mul ((continuous_id (X := ℝ)).pow 2))).tendsto'
        0 (4 / 5) (by norm_num)
    · exact (continuous_id (X := ℝ)).tendsto 0
    · exact (continuous_neg (G := ℝ)).tendsto' 0 0 (by norm_num)
    · have hnum : Tendsto (fun t : ℝ ↦ -(t ^ 2)) (𝓝 0) (𝓝 0) := by
        simpa using ((tendsto_id (x := 𝓝 (0 : ℝ))).pow 2).neg
      have hden : Tendsto (fun t : ℝ ↦ 4 / 5 - (3 / 2 : ℝ) * t ^ 2) (𝓝 0) (𝓝 (4 / 5)) := by
        simpa using tendsto_const_nhds.sub
          (((tendsto_id (x := 𝓝 (0 : ℝ))).pow 2).const_mul (3 / 2))
      exact (by simpa using hnum.div hden (by norm_num : (4 / 5 : ℝ) ≠ 0) :
        Tendsto ((fun t : ℝ ↦ -(t ^ 2)) / fun t : ℝ ↦ 4 / 5 - (3 / 2 : ℝ) * t ^ 2) (𝓝 0) (𝓝 0))
    · exact tendsto_const_nhds
    · exact tendsto_const_nhds
  have hW_tendsto : Tendsto Wcurve (𝓝 (0 : ℝ)) (𝓝 What) := by
    have hmul_eq : U₀ * Wlim = What := by
      rw [hWhat_eq]; ext i j; fin_cases i <;> fin_cases j <;>
        simp [U₀, Wlim, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
    rw [← hmul_eq]
    exact (continuous_const.matrix_mul continuous_id).continuousAt.tendsto.comp hWtilde_tendsto
  have hz_tendsto : Tendsto zcurve (𝓝 (0 : ℝ)) (𝓝 z₀) := by
    have hlim := (tendsto_const_nhds (x := allOnesVec 1)).add
      (((LinearMap.continuous_of_finiteDimensional (matrixMeasurementOp A₀)).tendsto What).comp
        hW_tendsto)
    rwa [mem_hlSmmAffineSet_iff.mp hfeas₀.1] at hlim
  have hcont_pair : Tendsto (fun t ↦ (Wcurve t, zcurve t)) (𝓝[>] (0 : ℝ)) (𝓝 (What, z₀)) :=
    (hW_tendsto.prodMk_nhds hz_tendsto).mono_left nhdsWithin_le_nhds
  obtain ⟨t, hmin_t, ht0, ht4⟩ := (Filter.Eventually.and
    (hcont_pair.eventually (eventually_nhdsWithin_iff.mp hmin.2))
    (Filter.Eventually.and (self_mem_nhdsWithin : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioi (0 : ℝ))
      (nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))))).exists
  exact not_le_of_gt (hobj_lt ht0 ht4.le) (hmin_t ⟨rfl, hW_rk ht0 ht4.le⟩)

end AugmentedTheorem2Counterexample

end Papers.arxiv_2603_00491
