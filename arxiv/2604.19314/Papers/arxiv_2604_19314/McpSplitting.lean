module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heng Zhang, Reza Parvaz, Rui Yang,
   "Framelet-Based Blind Image Restoration with Minimax Concave Regularization",
   arXiv:2604.19314 (v1), https://arxiv.org/abs/2604.19314. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Strong
public import Papers.arxiv_2604_19314.Basic

/-!
# Difference-of-Convex Splitting and Convexity of the MCP Subproblem

This module formalizes the splitting of the MCP auxiliary subproblem `(3.5)` (`\label{eqb1}`,
`rezatext.tex:506–509, 589–605`) on `EuclideanSpace ℝ m`:

- Splitting of $\min_{\mathbf{u}} \lambda\sigma\|\mathbf{u}\|_{\mathrm{MCP}} +
  \beta\|W\mathbf{x} - \mathbf{u}\|_2^2$ into $F(\mathbf{u}) = f_1(\mathbf{u}) + f_2(\mathbf{u})$
  with smooth part $f_1(\mathbf{u}) = \frac{\beta}{\lambda\sigma}\|\mathbf{u} -
  \mathbf{y}_W\|_2^2 - S_\alpha(\mathbf{u})$ (`mcpSubproblemSmooth`) and nonsmooth part
  $f_2(\mathbf{u}) = \|\mathbf{u}\|_1$.
- Exact quadratic-plus-saddle representation of $f_1(\mathbf{u})$ (`mcpSubproblemSmooth_saddle_le`,
  `mcpSubproblemSmooth_eq_quad_add_saddle_at_prox`, `rezatext.tex:600–603`).
- Convexity of $f_1$ if and only if $\alpha \le \frac{2\beta}{\lambda\sigma}$
  (`convexOn_mcpSubproblemSmooth`, `convexOn_mcpSubproblemSmooth_iff`, `rezatext.tex:604`),
  strong convexity when $\alpha < \frac{2\beta}{\lambda\sigma}$
  (`strongConvexOn_mcpSubproblemSmooth`, `rezatext.tex:605`), and convexity of the total split
  objective $F$ (`convexOn_mcpSubproblemObj`).

## Main declarations

- `Papers.arxiv_2604_19314.mcpSubproblemSmooth`
- `Papers.arxiv_2604_19314.mcpSubproblemObj`
- `Papers.arxiv_2604_19314.mcpSubproblemObj_eq_scaled`
- `Papers.arxiv_2604_19314.mcpSubproblemSmooth_eq_quad_add_saddle_at_prox`
- `Papers.arxiv_2604_19314.convexOn_mcpSubproblemSmooth`
- `Papers.arxiv_2604_19314.convexOn_mcpSubproblemSmooth_iff`
- `Papers.arxiv_2604_19314.strongConvexOn_mcpSubproblemSmooth`
- `Papers.arxiv_2604_19314.convexOn_mcpSubproblemObj`

## Source correspondence

- Eq. (3.5) (`\label{eqb1}`, `rezatext.tex:506–509`)
- Proof of Proposition 3.2, splitting and convexity (`rezatext.tex:589–605`)

## Formalization Notes

- In `rezatext.tex:601–602`, the display formula for $f_1(\boldsymbol{u})$ omits the
  $-\|\boldsymbol{v}\|_1$ penalty inside the supremum and writes
  $-\frac{\beta}{\lambda\sigma}\boldsymbol{x}^\top W^\top$ instead of
  $-\frac{2\beta}{\lambda\sigma}(W\boldsymbol{x})^\top$; the exact identity is formalized in
  `mcpSubproblemSmooth_eq_quad_add_saddle_at_prox`.
-/

public section

open scoped RealInnerProductSpace

namespace Papers.arxiv_2604_19314

section McpSplitting

variable {m : Type*} [Fintype m]

/-- Smooth component $f_1(\mathbf{u}) = \frac{\beta}{\lambda\sigma}\|\mathbf{u} - \mathbf{y}_W\|_2^2
- S_\alpha(\mathbf{u})$ of the MCP subproblem (`rezatext.tex:595–596`). -/
@[expose] noncomputable def mcpSubproblemSmooth (β lam σ α : ℝ)
    (yW u : EuclideanSpace ℝ m) : ℝ :=
  (β / (lam * σ)) * ‖u - yW‖ ^ 2 - scaledL1Moreau α u

/-- Definitional unfolding lemma for `mcpSubproblemSmooth`. -/
lemma mcpSubproblemSmooth_def (β lam σ α : ℝ) (yW u : EuclideanSpace ℝ m) :
    mcpSubproblemSmooth β lam σ α yW u =
      (β / (lam * σ)) * ‖u - yW‖ ^ 2 - scaledL1Moreau α u := rfl

/-- Total split objective $F(\mathbf{u}) = f_1(\mathbf{u}) + \|\mathbf{u}\|_1$ for the MCP
subproblem (`rezatext.tex:591–598`). -/
@[expose] noncomputable def mcpSubproblemObj (β lam σ α : ℝ)
    (yW u : EuclideanSpace ℝ m) : ℝ :=
  mcpSubproblemSmooth β lam σ α yW u + l1Norm u

/-- Definitional unfolding lemma for `mcpSubproblemObj`. -/
lemma mcpSubproblemObj_def (β lam σ α : ℝ) (yW u : EuclideanSpace ℝ m) :
    mcpSubproblemObj β lam σ α yW u =
      mcpSubproblemSmooth β lam σ α yW u + l1Norm u := rfl

/-- Scaling relation between `mcpSubproblemObj` and the unnormalized MCP subproblem objective:
$\lambda\sigma F(\mathbf{u}) = \lambda\sigma\|\mathbf{u}\|_{\mathrm{MCP}} +
\beta\|W\mathbf{x} - \mathbf{u}\|_2^2$. -/
theorem mcpSubproblemObj_eq_scaled {β lam σ α : ℝ} (hlam : lam ≠ 0) (hσ : σ ≠ 0)
    (yW u : EuclideanSpace ℝ m) :
    (lam * σ) * mcpSubproblemObj β lam σ α yW u =
      (lam * σ) * mcpPenalty α u + β * ‖yW - u‖ ^ 2 := by
  have hls : lam * σ ≠ 0 := mul_ne_zero hlam hσ
  rw [mcpSubproblemObj_def, mcpSubproblemSmooth_def, mcpPenalty_def, norm_sub_rev yW u]
  field_simp [hls]
  ring

/-- Global nonnegativity of `mcpSubproblemObj` when $\beta \ge 0$, $\lambda > 0$, $\sigma > 0$,
and $\alpha \ge 0$. -/
theorem mcpSubproblemObj_nonneg {β lam σ α : ℝ} (hβ : 0 ≤ β) (hlam : 0 < lam)
    (hσ : 0 < σ) (hα : 0 ≤ α) (yW u : EuclideanSpace ℝ m) :
    0 ≤ mcpSubproblemObj β lam σ α yW u := by
  have h1 : 0 ≤ (β / (lam * σ)) * ‖u - yW‖ ^ 2 := by positivity
  have h2 : 0 ≤ l1Norm u - scaledL1Moreau α u :=
    sub_nonneg.mpr (scaledL1Moreau_le_l1Norm hα u)
  rw [mcpSubproblemObj_def, mcpSubproblemSmooth_def]
  linarith

/-- Quadratic lower bound $F(\mathbf{u}) \ge \frac{\beta}{\lambda\sigma}\|\mathbf{u} -
\mathbf{y}_W\|_2^2$ for $\alpha \ge 0$. -/
theorem quad_le_mcpSubproblemObj {α : ℝ} (hα : 0 ≤ α) (β lam σ : ℝ)
    (yW u : EuclideanSpace ℝ m) :
    (β / (lam * σ)) * ‖u - yW‖ ^ 2 ≤ mcpSubproblemObj β lam σ α yW u := by
  have h2 : 0 ≤ l1Norm u - scaledL1Moreau α u :=
    sub_nonneg.mpr (scaledL1Moreau_le_l1Norm hα u)
  rw [mcpSubproblemObj_def, mcpSubproblemSmooth_def]
  linarith

/-- Exact quadratic-plus-saddle identity for $f_1(\mathbf{u})$ at
$\mathbf{v}^* = \mathrm{prox}_{\alpha^{-1}\|\cdot\|_1}(\mathbf{u})$ ($\alpha > 0$,
`rezatext.tex:600–603`):
$$f_1(\mathbf{u}) = \left(\frac{\beta}{\lambda\sigma} - \frac{\alpha}{2}\right)\|\mathbf{u}\|_2^2
+ \left(\left\langle -\frac{2\beta}{\lambda\sigma}\mathbf{y}_W + \alpha\mathbf{v}^*,
\mathbf{u}\right\rangle - \|\mathbf{v}^*\|_1 - \frac{\alpha}{2}\|\mathbf{v}^*\|_2^2\right)
+ \frac{\beta}{\lambda\sigma}\|\mathbf{y}_W\|_2^2.$$ -/
theorem mcpSubproblemSmooth_eq_quad_add_saddle_at_prox {α : ℝ} (hα : 0 < α)
    (β lam σ : ℝ) (yW u : EuclideanSpace ℝ m) :
    let vStar := proximalL1 α u
    mcpSubproblemSmooth β lam σ α yW u =
      (β / (lam * σ) - α / 2) * ‖u‖ ^ 2 +
        (⟪-(2 * β / (lam * σ)) • yW + α • vStar, u⟫ -
          l1Norm vStar - (α / 2) * ‖vStar‖ ^ 2) +
        (β / (lam * σ)) * ‖yW‖ ^ 2 := by
  intro vStar
  rw [mcpSubproblemSmooth_def, scaledL1Moreau_pos_eq_prox hα, norm_sub_sq_real, norm_sub_sq_real,
    real_inner_comm yW u, real_inner_comm (proximalL1 α u) u,
    inner_add_left, inner_smul_left, inner_smul_left]
  dsimp only [vStar]
  simp only [conj_trivial]
  ring

private lemma convexOn_half_norm_sq_sub_scaledL1Moreau {α : ℝ} (hα : 0 < α) :
    ConvexOn ℝ Set.univ (fun u : EuclideanSpace ℝ m ↦ (α / 2) * ‖u‖ ^ 2 - scaledL1Moreau α u) := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  let w : EuclideanSpace ℝ m := a • u + b • v
  let p : EuclideanSpace ℝ m := proximalL1 α w
  have hquad_u :
      (α / 2) * ‖u‖ ^ 2 - (l1Norm p + (α / 2) * ‖u - p‖ ^ 2) =
        α * ⟪p, u⟫ - (α / 2) * ‖p‖ ^ 2 - l1Norm p := by
    rw [norm_sub_sq_real, ← real_inner_self_eq_norm_sq, real_inner_comm p u]
    ring
  have hquad_v :
      (α / 2) * ‖v‖ ^ 2 - (l1Norm p + (α / 2) * ‖v - p‖ ^ 2) =
        α * ⟪p, v⟫ - (α / 2) * ‖p‖ ^ 2 - l1Norm p := by
    rw [norm_sub_sq_real, ← real_inner_self_eq_norm_sq, real_inner_comm p v]
    ring
  have hquad_w :
      (α / 2) * ‖w‖ ^ 2 - scaledL1Moreau α w =
        α * ⟪p, w⟫ - (α / 2) * ‖p‖ ^ 2 - l1Norm p := by
    rw [scaledL1Moreau_pos_eq_prox hα, norm_sub_sq_real, ← real_inner_self_eq_norm_sq]
    dsimp only [p]
    rw [real_inner_comm (proximalL1 α w) w]
    ring
  have hle_u :
      α * ⟪p, u⟫ - (α / 2) * ‖p‖ ^ 2 - l1Norm p ≤
        (α / 2) * ‖u‖ ^ 2 - scaledL1Moreau α u := by
    have h1 := scaledL1Moreau_le hα.le u p
    linarith [hquad_u]
  have hle_v :
      α * ⟪p, v⟫ - (α / 2) * ‖p‖ ^ 2 - l1Norm p ≤
        (α / 2) * ‖v‖ ^ 2 - scaledL1Moreau α v := by
    have h1 := scaledL1Moreau_le hα.le v p
    linarith [hquad_v]
  have hlin :
      α * ⟪p, w⟫ - (α / 2) * ‖p‖ ^ 2 - l1Norm p =
        a * (α * ⟪p, u⟫ - (α / 2) * ‖p‖ ^ 2 - l1Norm p) +
          b * (α * ⟪p, v⟫ - (α / 2) * ‖p‖ ^ 2 - l1Norm p) := by
    dsimp only [w]
    rw [inner_add_right, inner_smul_right, inner_smul_right]
    calc
      α * (a * ⟪p, u⟫ + b * ⟪p, v⟫) - (α / 2) * ‖p‖ ^ 2 - l1Norm p
          = α * (a * ⟪p, u⟫ + b * ⟪p, v⟫) - (a + b) * ((α / 2) * ‖p‖ ^ 2 + l1Norm p) := by
              rw [hab, one_mul]
              ring
      _ = a * (α * ⟪p, u⟫ - (α / 2) * ‖p‖ ^ 2 - l1Norm p) +
            b * (α * ⟪p, v⟫ - (α / 2) * ‖p‖ ^ 2 - l1Norm p) := by ring
  dsimp only
  rw [hquad_w, hlin]
  exact add_le_add (mul_le_mul_of_nonneg_left hle_u ha) (mul_le_mul_of_nonneg_left hle_v hb)

private lemma convexOn_norm_sq_euclidean :
    ConvexOn ℝ Set.univ (fun u : EuclideanSpace ℝ m ↦ ‖u‖ ^ 2) := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  have htri : ‖a • u + b • v‖ ≤ a * ‖u‖ + b * ‖v‖ := by
    calc
      ‖a • u + b • v‖ ≤ ‖a • u‖ + ‖b • v‖ := norm_add_le _ _
      _ = a * ‖u‖ + b * ‖v‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  have hsq : ‖a • u + b • v‖ ^ 2 ≤ (a * ‖u‖ + b * ‖v‖) ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr htri
  have hdiff : 0 ≤ a * b * (‖u‖ - ‖v‖) ^ 2 := by positivity
  simp only [smul_eq_mul]
  calc
    ‖a • u + b • v‖ ^ 2 ≤ (a * ‖u‖ + b * ‖v‖) ^ 2 := hsq
    _ = (a + b) * (a * ‖u‖ ^ 2 + b * ‖v‖ ^ 2) - a * b * (‖u‖ - ‖v‖) ^ 2 := by ring
    _ ≤ 1 * (a * ‖u‖ ^ 2 + b * ‖v‖ ^ 2) - 0 := by rw [hab]; linarith
    _ = a * ‖u‖ ^ 2 + b * ‖v‖ ^ 2 := by ring

private lemma convexOn_affine_inner (yW : EuclideanSpace ℝ m) (c d : ℝ) :
    ConvexOn ℝ Set.univ (fun u : EuclideanSpace ℝ m ↦ c * ⟪yW, u⟫ + d) := by
  refine ⟨convex_univ, fun u _ v _ a b _ _ hab ↦ ?_⟩
  simp only [inner_add_right, inner_smul_right, smul_eq_mul]
  have h : c * (a * ⟪yW, u⟫ + b * ⟪yW, v⟫) + (a + b) * d =
      a * (c * ⟪yW, u⟫ + d) + b * (c * ⟪yW, v⟫ + d) := by ring
  rw [hab, one_mul] at h
  linarith

private lemma mcpSubproblemSmooth_split_quad (β lam σ α : ℝ)
    (yW u : EuclideanSpace ℝ m) :
    mcpSubproblemSmooth β lam σ α yW u =
      (β / (lam * σ) - α / 2) * ‖u‖ ^ 2 +
        ((α / 2) * ‖u‖ ^ 2 - scaledL1Moreau α u) +
        (-(2 * β / (lam * σ)) * ⟪yW, u⟫ + (β / (lam * σ)) * ‖yW‖ ^ 2) := by
  rw [mcpSubproblemSmooth_def, norm_sub_sq_real, real_inner_comm]
  ring

/-- Convexity of $f_1$: when $\alpha > 0$ and $\alpha \le \frac{2\beta}{\lambda\sigma}$, $f_1$
is convex on `EuclideanSpace ℝ m`. -/
theorem convexOn_mcpSubproblemSmooth {β lam σ α : ℝ} (hα : 0 < α)
    (hcond : α ≤ 2 * β / (lam * σ)) (yW : EuclideanSpace ℝ m) :
    ConvexOn ℝ Set.univ (mcpSubproblemSmooth β lam σ α yW) := by
  have h1 : ConvexOn ℝ Set.univ
      (fun u : EuclideanSpace ℝ m ↦ (β / (lam * σ) - α / 2) * ‖u‖ ^ 2) :=
    convexOn_norm_sq_euclidean.smul (by
      have h2x : 2 * β / (lam * σ) = 2 * (β / (lam * σ)) := by ring
      linarith)
  have h2 := convexOn_half_norm_sq_sub_scaledL1Moreau (m := m) hα
  have h3 := convexOn_affine_inner yW (-(2 * β / (lam * σ))) ((β / (lam * σ)) * ‖yW‖ ^ 2)
  have heq : mcpSubproblemSmooth β lam σ α yW =
      fun u ↦ (β / (lam * σ) - α / 2) * ‖u‖ ^ 2 +
        ((α / 2) * ‖u‖ ^ 2 - scaledL1Moreau α u) +
        (-(2 * β / (lam * σ)) * ⟪yW, u⟫ + (β / (lam * σ)) * ‖yW‖ ^ 2) :=
    funext (mcpSubproblemSmooth_split_quad β lam σ α yW)
  rw [heq]
  exact (h1.add h2).add h3

/-- Exact convexity equivalence for $f_1$ on any nonempty index set (`rezatext.tex:604`):
for $\alpha > 0$, $f_1$ is convex on $\mathbb{R}^m$ if and only if
$\alpha \le \frac{2\beta}{\lambda\sigma}$. -/
theorem convexOn_mcpSubproblemSmooth_iff [Nonempty m] {β lam σ α : ℝ} (hα : 0 < α)
    (yW : EuclideanSpace ℝ m) :
    ConvexOn ℝ Set.univ (mcpSubproblemSmooth β lam σ α yW) ↔ α ≤ 2 * β / (lam * σ) := by
  refine ⟨fun hconv ↦ ?_, fun hcond ↦ convexOn_mcpSubproblemSmooth hα hcond yW⟩
  by_contra hgt
  push Not at hgt
  obtain ⟨i₀⟩ := ‹Nonempty m›
  classical
  let t : ℝ := α⁻¹
  have ht_pos : 0 < t := inv_pos.mpr hα
  let uPos : EuclideanSpace ℝ m := WithLp.toLp 2 (fun i ↦ if i = i₀ then t else 0)
  let uNeg : EuclideanSpace ℝ m := WithLp.toLp 2 (fun i ↦ if i = i₀ then -t else 0)
  have hmid : (1 / 2 : ℝ) • uPos + (1 / 2 : ℝ) • uNeg = 0 := by
    ext i
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, uPos, uNeg, smul_eq_mul]
    split_ifs <;> ring
  have hnorm_pos : ‖uPos‖ ^ 2 = t ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [uPos]
  have hnorm_neg : ‖uNeg‖ ^ 2 = t ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [uNeg]
  have hS0 : scaledL1Moreau α (0 : EuclideanSpace ℝ m) = 0 := by
    rw [scaledL1Moreau_pos_eq_prox hα, proximalL1_def, l1Norm_def,
      EuclideanSpace.softThreshold_zero_right_of_nonneg (inv_nonneg.mpr hα.le)]
    simp
  have hSpos : scaledL1Moreau α uPos = (α / 2) * t ^ 2 := by
    have hst : proximalL1 α uPos = 0 := by
      rw [proximalL1_def, EuclideanSpace.softThreshold_eq_zero_iff (inv_nonneg.mpr hα.le)]
      intro i
      simp only [uPos]
      split_ifs
      · rw [abs_of_pos ht_pos]
      · simp [inv_nonneg.mpr hα.le]
    rw [scaledL1Moreau_pos_eq_prox hα, hst, l1Norm_def]
    simp only [PiLp.zero_apply, abs_zero, Finset.sum_const_zero, zero_add, sub_zero,
      hnorm_pos]
  have hSneg : scaledL1Moreau α uNeg = (α / 2) * t ^ 2 := by
    have hst : proximalL1 α uNeg = 0 := by
      rw [proximalL1_def, EuclideanSpace.softThreshold_eq_zero_iff (inv_nonneg.mpr hα.le)]
      intro i
      simp only [uNeg]
      split_ifs
      · rw [abs_neg, abs_of_pos ht_pos]
      · simp [inv_nonneg.mpr hα.le]
    rw [scaledL1Moreau_pos_eq_prox hα, hst, l1Norm_def]
    simp only [PiLp.zero_apply, abs_zero, Finset.sum_const_zero, zero_add, sub_zero,
      hnorm_neg]
  have hf0 : mcpSubproblemSmooth β lam σ α yW 0 = (β / (lam * σ)) * ‖yW‖ ^ 2 := by
    rw [mcpSubproblemSmooth_split_quad, hS0]
    simp
  have hfpos : mcpSubproblemSmooth β lam σ α yW uPos =
      (β / (lam * σ) - α / 2) * t ^ 2 - (2 * β / (lam * σ)) * ⟪yW, uPos⟫ +
        (β / (lam * σ)) * ‖yW‖ ^ 2 := by
    rw [mcpSubproblemSmooth_split_quad, hnorm_pos, hSpos]
    ring
  have hfneg : mcpSubproblemSmooth β lam σ α yW uNeg =
      (β / (lam * σ) - α / 2) * t ^ 2 - (2 * β / (lam * σ)) * ⟪yW, uNeg⟫ +
        (β / (lam * σ)) * ‖yW‖ ^ 2 := by
    rw [mcpSubproblemSmooth_split_quad, hnorm_neg, hSneg]
    ring
  have hinner_sum : ⟪yW, uPos⟫ + ⟪yW, uNeg⟫ = 0 := by
    have hsum : uPos + uNeg = 0 := by
      ext i
      simp only [PiLp.add_apply, PiLp.zero_apply, uPos, uNeg]
      split_ifs <;> ring
    rw [← inner_add_right, hsum, inner_zero_right]
  have hrhs_eq :
      (1 / 2 : ℝ) *
          ((β / (lam * σ) - α / 2) * t ^ 2 - (2 * β / (lam * σ)) * ⟪yW, uPos⟫ +
            (β / (lam * σ)) * ‖yW‖ ^ 2) +
        (1 / 2 : ℝ) *
          ((β / (lam * σ) - α / 2) * t ^ 2 - (2 * β / (lam * σ)) * ⟪yW, uNeg⟫ +
            (β / (lam * σ)) * ‖yW‖ ^ 2) =
        (β / (lam * σ)) * ‖yW‖ ^ 2 + (β / (lam * σ) - α / 2) * t ^ 2 := by
    linear_combination -(β / (lam * σ)) * hinner_sum
  have hineq := hconv.2 (Set.mem_univ uPos) (Set.mem_univ uNeg)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  rw [hmid, hf0, hfpos, hfneg] at hineq
  simp only [smul_eq_mul] at hineq
  rw [hrhs_eq] at hineq
  have hgt' : β / (lam * σ) < α / 2 := by
    have h2x : 2 * β / (lam * σ) = 2 * (β / (lam * σ)) := by ring
    linarith
  have ht_sq_pos : 0 < t ^ 2 := sq_pos_of_pos ht_pos
  nlinarith

/-- Strong convexity of $f_1$ (`rezatext.tex:605`): when $\alpha > 0$ and
$\alpha < \frac{2\beta}{\lambda\sigma}$, $f_1$ is strongly convex with modulus
$\frac{2\beta}{\lambda\sigma} - \alpha > 0$. -/
theorem strongConvexOn_mcpSubproblemSmooth {β lam σ α : ℝ} (hα : 0 < α)
    (hcond : α < 2 * β / (lam * σ)) (yW : EuclideanSpace ℝ m) :
    StrongConvexOn Set.univ (2 * β / (lam * σ) - α)
      (mcpSubproblemSmooth β lam σ α yW) := by
  have hc_pos : 0 < 2 * β / (lam * σ) - α := by linarith
  let c : ℝ := 2 * β / (lam * σ) - α
  have hrem : ConvexOn ℝ Set.univ
      (fun u : EuclideanSpace ℝ m ↦ mcpSubproblemSmooth β lam σ α yW u - (c / 2) * ‖u‖ ^ 2) := by
    have h2 := convexOn_half_norm_sq_sub_scaledL1Moreau (m := m) hα
    have h3 := convexOn_affine_inner yW (-(2 * β / (lam * σ))) ((β / (lam * σ)) * ‖yW‖ ^ 2)
    have heq :
        (fun u : EuclideanSpace ℝ m ↦
            mcpSubproblemSmooth β lam σ α yW u - (c / 2) * ‖u‖ ^ 2) =
          fun u ↦ ((α / 2) * ‖u‖ ^ 2 - scaledL1Moreau α u) +
            (-(2 * β / (lam * σ)) * ⟪yW, u⟫ + (β / (lam * σ)) * ‖yW‖ ^ 2) := by
      ext u
      rw [mcpSubproblemSmooth_split_quad]
      dsimp only [c]
      ring
    rw [heq]
    exact h2.add h3
  exact (strongConvexOn_iff_convex).mpr hrem

/-- Convexity of the total MCP subproblem objective $F = f_1 + \|\cdot\|_1$ when
$0 < \alpha \le \frac{2\beta}{\lambda\sigma}$. -/
theorem convexOn_mcpSubproblemObj {β lam σ α : ℝ} (hα : 0 < α)
    (hcond : α ≤ 2 * β / (lam * σ)) (yW : EuclideanSpace ℝ m) :
    ConvexOn ℝ Set.univ (mcpSubproblemObj β lam σ α yW) :=
  (convexOn_mcpSubproblemSmooth hα hcond yW).add convexOn_l1Norm

end McpSplitting

end Papers.arxiv_2604_19314
