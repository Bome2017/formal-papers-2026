module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Witold Bednorz, Rafal Martynek, Rafal
   Meller, "A Gaussian Chain Rule Proof of the Banach Space Hanson Wright Bound",
   arXiv:2609.23147, https://arxiv.org/abs/2609.23147. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_23147.Defs

import PaperLib.Analysis.BanachLocalTheory.GaussianTail
import PaperLib.Probability.LogSobolev.Gaussian
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Normed-Space Quadratic Chaos Moments and Gaussian Concentration

Formalizes the normed-space quadratic chaos parameters and the Gaussian concentration `L^p`
moment bound under standard Lean axioms for Witold Bednorz, Rafal Martynek, and Rafal Meller,
*A Gaussian Chain-Rule Proof of the Banach-Space Hanson-Wright Bound* (`arXiv:2609.23147`,
Section 4).

## Main declarations

- `Papers.arxiv_2609_23147.banachQuadChaos`: centered quadratic chaos
  `X(g) = ∑_{i, j} (g_i g_j - δ_{i j}) • a_{i j}`, with continuity and integrability of
  `‖X(g)‖` and `‖X(g)‖ ^ p` (`integrable_norm_banachQuadChaos`,
  `integrable_norm_banachQuadChaos_rpow`).
- `Papers.arxiv_2609_23147.banachChaosMean` (`M`),
  `Papers.arxiv_2609_23147.banachFrobNorm` (`H_F`),
  `Papers.arxiv_2609_23147.banachOpNorm` (`D_F`),
  `Papers.arxiv_2609_23147.banachOffDiagWidth` (`B_0`),
  `Papers.arxiv_2609_23147.banachGaussianWidth` (`W_F`),
  `Papers.arxiv_2609_23147.banachFixedWidth` (`B_F`), and
  `Papers.arxiv_2609_23147.banachDecoupledSup` (`S_F`).
- `Papers.arxiv_2609_23147.banachQuadChaos_add_smul`: symmetric quadratic shift identity.
- `Papers.arxiv_2609_23147.measureReal_norm_banachQuadChaos_gt_le`: Gaussian distance-set
  tail bound `ℙ(‖X(g)‖ > 4 M + 8 t W_F + t^2 D_F) ≤ exp(-(t - 2)^2 / 2)`.
- `Papers.arxiv_2609_23147.momentConst`, `Papers.arxiv_2609_23147.momentConst_pos`,
  `Papers.arxiv_2609_23147.banachQuadChaos_lp_le_moment`,
  `Papers.arxiv_2609_23147.exists_banachQuadChaos_lp_le_moment`: universal `L^p` moment
  estimate `(𝔼 ‖X(g)‖^p)^(1/p) ≤ C (M + √p W_F + p D_F)` for `p ≥ 1`.

## Source correspondence

- `arXiv:2609.23147`, Section 4 (`\label{lem:moment}`, `\eqref{eq:standard-moment}`):
  `banachQuadChaos`, `banachChaosMean`, `banachFrobNorm`, `banachOpNorm`, `banachOffDiagWidth`,
  `banachGaussianWidth`, `banachFixedWidth`, `banachDecoupledSup`, `banachQuadChaos_lp_le_moment`,
  `exists_banachQuadChaos_lp_le_moment`.

## Formalization Notes

None.
-/
public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Real Set
open scoped BigOperators ENNReal Matrix Matrix.Norms.L2Operator NNReal RealInnerProductSpace
  Topology

namespace Papers.arxiv_2609_23147

/-! ### 1. Banach-Space Quadratic Form and Parameter Definitions -/

section Definitions

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ}

/-- Centered normed-space quadratic chaos `X(g) = ∑ i, ∑ j, (g i * g j - δ_{i j}) • a i j`. -/
def banachQuadChaos (a : Fin n → Fin n → F) (g : EuclideanSpace ℝ (Fin n)) : F :=
  ∑ i : Fin n, ∑ j : Fin n, (g i * g j - if i = j then 1 else 0) • a i j

theorem banachQuadChaos_def (a : Fin n → Fin n → F) (g : EuclideanSpace ℝ (Fin n)) :
    banachQuadChaos a g =
      ∑ i : Fin n, ∑ j : Fin n, (g i * g j - if i = j then 1 else 0) • a i j := by rfl

/-- Mean norm `M = 𝔼_g[‖X(g)‖]` of the normed-space quadratic chaos. -/
def banachChaosMean (a : Fin n → Fin n → F) : ℝ :=
  ∫ g, ‖banachQuadChaos a g‖ ∂stdGaussian (EuclideanSpace ℝ (Fin n))

theorem banachChaosMean_def (a : Fin n → Fin n → F) :
    banachChaosMean a =
      ∫ g, ‖banachQuadChaos a g‖ ∂stdGaussian (EuclideanSpace ℝ (Fin n)) := by rfl

/-- Weak Hilbert-Schmidt norm `H_F = sup_{‖x‖_HS ≤ 1} ‖∑_{i, j} x_{i j} • a_{i j}‖`. -/
def banachFrobNorm (a : Fin n → Fin n → F) : ℝ :=
  sSup ((fun x : Matrix (Fin n) (Fin n) ℝ ↦ ‖∑ i : Fin n, ∑ j : Fin n, x i j • a i j‖) ''
    {x : Matrix (Fin n) (Fin n) ℝ | Matrix.matrixFrobNorm x ≤ 1})

theorem banachFrobNorm_def (a : Fin n → Fin n → F) :
    banachFrobNorm a =
      sSup ((fun x : Matrix (Fin n) (Fin n) ℝ ↦ ‖∑ i : Fin n, ∑ j : Fin n, x i j • a i j‖) ''
        {x : Matrix (Fin n) (Fin n) ℝ | Matrix.matrixFrobNorm x ≤ 1}) := by rfl

/-- Weak operator norm `D_F = sup_{‖x‖₂, ‖y‖₂ ≤ 1} ‖∑_{i, j} (x_i y_j) • a_{i j}‖`. -/
def banachOpNorm (a : Fin n → Fin n → F) : ℝ :=
  sSup ((fun xy : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
    ‖∑ i : Fin n, ∑ j : Fin n, (xy.1 i * xy.2 j) • a i j‖) ''
    (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ×ˢ
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1))

theorem banachOpNorm_def (a : Fin n → Fin n → F) :
    banachOpNorm a =
      sSup ((fun xy : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        ‖∑ i : Fin n, ∑ j : Fin n, (xy.1 i * xy.2 j) • a i j‖) ''
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ×ˢ
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)) := by rfl

/-- Off-diagonal fixed-input Gaussian width
`B_0 = sup_{‖x‖₂ ≤ 1} 𝔼_g[‖∑_{i ≠ j} (g_i x_j) • a_{i j}‖]`. -/
def banachOffDiagWidth (a : Fin n → Fin n → F) : ℝ :=
  sSup ((fun x : EuclideanSpace ℝ (Fin n) ↦
    ∫ g, ‖∑ i : Fin n, ∑ j : Fin n, if i = j then 0 else (g i * x j) • a i j‖
      ∂stdGaussian (EuclideanSpace ℝ (Fin n))) ''
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)

theorem banachOffDiagWidth_def (a : Fin n → Fin n → F) :
    banachOffDiagWidth a =
      sSup ((fun x : EuclideanSpace ℝ (Fin n) ↦
        ∫ g, ‖∑ i : Fin n, ∑ j : Fin n, if i = j then 0 else (g i * x j) • a i j‖
          ∂stdGaussian (EuclideanSpace ℝ (Fin n))) ''
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) := by rfl

/-- Full linear Gaussian width `W_F = 𝔼_g[sup_{‖x‖₂ ≤ 1} ‖∑_{i, j} (g_i x_j) • a_{i j}‖]`. -/
def banachGaussianWidth (a : Fin n → Fin n → F) : ℝ :=
  ∫ g, sSup ((fun x : EuclideanSpace ℝ (Fin n) ↦
    ‖∑ i : Fin n, ∑ j : Fin n, (g i * x j) • a i j‖) ''
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)
    ∂stdGaussian (EuclideanSpace ℝ (Fin n))

theorem banachGaussianWidth_def (a : Fin n → Fin n → F) :
    banachGaussianWidth a =
      ∫ g, sSup ((fun x : EuclideanSpace ℝ (Fin n) ↦
        ‖∑ i : Fin n, ∑ j : Fin n, (g i * x j) • a i j‖) ''
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)
        ∂stdGaussian (EuclideanSpace ℝ (Fin n)) := by rfl

/-- Full fixed-input Gaussian width
`B_F = sup_{‖x‖₂ ≤ 1} 𝔼_g[‖∑_{i, j} (g_i x_j) • a_{i j}‖]`. -/
def banachFixedWidth (a : Fin n → Fin n → F) : ℝ :=
  sSup ((fun x : EuclideanSpace ℝ (Fin n) ↦
    ∫ g, ‖∑ i : Fin n, ∑ j : Fin n, (g i * x j) • a i j‖
      ∂stdGaussian (EuclideanSpace ℝ (Fin n))) ''
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)

theorem banachFixedWidth_def (a : Fin n → Fin n → F) :
    banachFixedWidth a =
      sSup ((fun x : EuclideanSpace ℝ (Fin n) ↦
        ∫ g, ‖∑ i : Fin n, ∑ j : Fin n, (g i * x j) • a i j‖
          ∂stdGaussian (EuclideanSpace ℝ (Fin n))) ''
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) := by rfl

/-- Decoupled bilinear Gaussian expectation `S_F = 𝔼_{g, h}[‖∑_{i, j} (g_i h_j) • a_{i j}‖]`. -/
def banachDecoupledSup (a : Fin n → Fin n → F) : ℝ :=
  ∫ gh, ‖∑ i : Fin n, ∑ j : Fin n, (gh.1 i * gh.2 j) • a i j‖
    ∂((stdGaussian (EuclideanSpace ℝ (Fin n))).prod (stdGaussian (EuclideanSpace ℝ (Fin n))))

theorem banachDecoupledSup_def (a : Fin n → Fin n → F) :
    banachDecoupledSup a =
      ∫ gh, ‖∑ i : Fin n, ∑ j : Fin n, (gh.1 i * gh.2 j) • a i j‖
        ∂((stdGaussian (EuclideanSpace ℝ (Fin n))).prod
          (stdGaussian (EuclideanSpace ℝ (Fin n)))) := by rfl

/-! ### Nonnegativity, Continuity, Boundedness, and Integrability -/

private lemma sSup_image_nonneg' {α : Type*} (S : Set α) {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) :
    0 ≤ sSup (f '' S) :=
  Real.sSup_nonneg fun _ ⟨x, _, hx⟩ ↦ hx ▸ hf x

private lemma csSup_image_le_of_forall' {α : Type*} {S : Set α} (hS : S.Nonempty)
    {f : α → ℝ} {b : ℝ} (hf : ∀ x ∈ S, f x ≤ b) : sSup (f '' S) ≤ b :=
  csSup_le (hS.image f) fun _ hy ↦ by obtain ⟨x, hx, rfl⟩ := hy; exact hf x hx

private lemma abs_coord_le_norm {n : ℕ} (g : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    |g i| ≤ ‖g‖ := by
  rw [← sq_le_sq₀ (abs_nonneg _) (norm_nonneg _), sq_abs, EuclideanSpace.real_norm_sq_eq]
  exact Finset.single_le_sum (f := fun j ↦ (g j) ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)

private lemma continuous_coord {n : ℕ} (i : Fin n) :
    Continuous (fun g : EuclideanSpace ℝ (Fin n) ↦ g i) :=
  (continuous_apply i).comp (EuclideanSpace.equiv (Fin n) ℝ).continuous

private lemma integrable_norm_rpow_stdGaussian (n : ℕ) {q : ℝ} (hq : 0 ≤ q) :
    Integrable (fun g : EuclideanSpace ℝ (Fin n) ↦ ‖g‖ ^ q)
      (stdGaussian (EuclideanSpace ℝ (Fin n))) := by
  have h1 := TauCeti.integrable_norm_comp_rpow_stdGaussian
    (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) (q := max 1 q) (le_max_left 1 q)
  refine ((integrable_const (1 : ℝ)).add h1).mono'
    (continuous_norm.rpow_const fun _ ↦ Or.inr hq).aestronglyMeasurable
    (ae_of_all _ fun g ↦ ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg g) q)]
  rcases le_or_gt ‖g‖ 1 with hg | hg
  · have hle : ‖g‖ ^ q ≤ 1 := Real.rpow_le_one (norm_nonneg g) hg hq
    have hnn : 0 ≤ ‖g‖ ^ max 1 q := Real.rpow_nonneg (norm_nonneg g) _
    change ‖g‖ ^ q ≤ 1 + ‖g‖ ^ max 1 q
    linarith
  · have hle : ‖g‖ ^ q ≤ ‖g‖ ^ max 1 q :=
      Real.rpow_le_rpow_of_exponent_le hg.le (le_max_right 1 q)
    change ‖g‖ ^ q ≤ 1 + ‖g‖ ^ max 1 q
    linarith

/-- Continuity of the normed-space quadratic chaos `g ↦ banachQuadChaos a g`. -/
theorem continuous_banachQuadChaos (a : Fin n → Fin n → F) :
    Continuous (banachQuadChaos a) := by
  have h := continuous_coord (n := n)
  rw [funext (banachQuadChaos_def a)]
  fun_prop

/-- Continuity of `g ↦ ‖banachQuadChaos a g‖`. -/
theorem continuous_norm_banachQuadChaos (a : Fin n → Fin n → F) :
    Continuous (fun g ↦ ‖banachQuadChaos a g‖) :=
  (continuous_banachQuadChaos a).norm

/-- Gaussian integrability of `‖banachQuadChaos a g‖ ^ p` for every `p ≥ 0`. -/
theorem integrable_norm_banachQuadChaos_rpow (a : Fin n → Fin n → F) {p : ℝ} (hp : 0 ≤ p) :
    Integrable (fun g ↦ ‖banachQuadChaos a g‖ ^ p)
      (stdGaussian (EuclideanSpace ℝ (Fin n))) := by
  set C : ℝ := ∑ i : Fin n, ∑ j : Fin n, ‖a i j‖
  have hC_nn : 0 ≤ C := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hpt : ∀ g : EuclideanSpace ℝ (Fin n), ‖banachQuadChaos a g‖ ≤ C * (‖g‖ ^ 2 + 1) :=
    fun g ↦ by
      rw [banachQuadChaos_def]
      refine (norm_sum_le _ _).trans <|
        ((Finset.sum_le_sum fun i _ ↦ norm_sum_le _ _).trans ?_)
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [norm_smul, Real.norm_eq_abs, mul_comm]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      have h1 : |g i * g j - if i = j then 1 else 0| ≤ |g i| * |g j| + 1 := by
        refine (abs_sub _ _).trans (add_le_add (abs_mul _ _).le ?_)
        split_ifs <;> simp
      have h2 : |g i| * |g j| ≤ ‖g‖ ^ 2 := by
        rw [sq]
        exact mul_le_mul (abs_coord_le_norm g i) (abs_coord_le_norm g j)
          (abs_nonneg _) (norm_nonneg _)
      linarith
  have hdom : Integrable (fun g : EuclideanSpace ℝ (Fin n) ↦
      (2 * C) ^ p * (‖g‖ ^ (2 * p) + 1)) (stdGaussian (EuclideanSpace ℝ (Fin n))) :=
    ((integrable_norm_rpow_stdGaussian n (by positivity)).add
      (integrable_const 1)).const_mul ((2 * C) ^ p)
  refine hdom.mono'
    ((continuous_norm_banachQuadChaos a).rpow_const fun _ ↦ Or.inr hp).aestronglyMeasurable
    (ae_of_all _ fun g ↦ ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)]
  have hmax : ‖g‖ ^ 2 + 1 ≤ 2 * max (‖g‖ ^ 2) 1 := by
    linarith [le_max_left (‖g‖ ^ 2) 1, le_max_right (‖g‖ ^ 2) 1]
  have hbase : ‖banachQuadChaos a g‖ ≤ (2 * C) * max (‖g‖ ^ 2) 1 :=
    (hpt g).trans (by nlinarith)
  calc ‖banachQuadChaos a g‖ ^ p
      ≤ ((2 * C) * max (‖g‖ ^ 2) 1) ^ p :=
        Real.rpow_le_rpow (norm_nonneg _) hbase hp
    _ = (2 * C) ^ p * (max (‖g‖ ^ 2) 1) ^ p :=
        Real.mul_rpow (by positivity) (by positivity)
    _ ≤ (2 * C) ^ p * (‖g‖ ^ (2 * p) + 1) := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (by positivity) p)
        rcases le_total (‖g‖ ^ 2) 1 with h | h
        · rw [max_eq_right h, Real.one_rpow]
          linarith [Real.rpow_nonneg (norm_nonneg g) (2 * p)]
        · rw [max_eq_left h, ← Real.rpow_natCast ‖g‖ 2, ← Real.rpow_mul (norm_nonneg g),
            Nat.cast_ofNat]
          linarith

/-- Gaussian integrability of `‖banachQuadChaos a g‖`. -/
theorem integrable_norm_banachQuadChaos (a : Fin n → Fin n → F) :
    Integrable (fun g ↦ ‖banachQuadChaos a g‖)
      (stdGaussian (EuclideanSpace ℝ (Fin n))) := by
  simpa [Real.rpow_one] using integrable_norm_banachQuadChaos_rpow a zero_le_one

/-- Nonnegativity of `banachChaosMean`. -/
theorem banachChaosMean_nonneg (a : Fin n → Fin n → F) : 0 ≤ banachChaosMean a :=
  integral_nonneg fun _ ↦ norm_nonneg _

/-- Nonnegativity of `banachFrobNorm`. -/
theorem banachFrobNorm_nonneg (a : Fin n → Fin n → F) : 0 ≤ banachFrobNorm a :=
  sSup_image_nonneg' _ fun _ ↦ norm_nonneg _

/-- Nonnegativity of `banachOpNorm`. -/
theorem banachOpNorm_nonneg (a : Fin n → Fin n → F) : 0 ≤ banachOpNorm a :=
  sSup_image_nonneg' _ fun _ ↦ norm_nonneg _

/-- Nonnegativity of `banachOffDiagWidth`. -/
theorem banachOffDiagWidth_nonneg (a : Fin n → Fin n → F) : 0 ≤ banachOffDiagWidth a :=
  sSup_image_nonneg' _ fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _

/-- Nonnegativity of `banachGaussianWidth`. -/
theorem banachGaussianWidth_nonneg (a : Fin n → Fin n → F) : 0 ≤ banachGaussianWidth a :=
  integral_nonneg fun _ ↦ sSup_image_nonneg' _ fun _ ↦ norm_nonneg _

/-- Nonnegativity of `banachFixedWidth`. -/
theorem banachFixedWidth_nonneg (a : Fin n → Fin n → F) : 0 ≤ banachFixedWidth a :=
  sSup_image_nonneg' _ fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _

/-- Nonnegativity of `banachDecoupledSup`. -/
theorem banachDecoupledSup_nonneg (a : Fin n → Fin n → F) : 0 ≤ banachDecoupledSup a :=
  integral_nonneg fun _ ↦ norm_nonneg _

private lemma abs_matrix_entry_le_frobNorm {n : ℕ} (x : Matrix (Fin n) (Fin n) ℝ)
    (i j : Fin n) : |x i j| ≤ Matrix.matrixFrobNorm x := by
  rw [← sq_le_sq₀ (abs_nonneg _) (Matrix.matrixFrobNorm_nonneg x),
    ← Real.norm_eq_abs, Matrix.matrixFrobNorm_sq]
  refine (Finset.single_le_sum (f := fun k ↦ ‖x i k‖ ^ 2) (fun _ _ ↦ sq_nonneg _)
    (Finset.mem_univ j)).trans ?_
  exact Finset.single_le_sum (f := fun k ↦ ∑ l : Fin n, ‖x k l‖ ^ 2)
    (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)

private lemma continuous_sSup_of_le' {α X : Type*} [TopologicalSpace X] (S : Set α)
    (f : α → X → ℝ) (M : X → X → ℝ)
    (hbdd : ∀ x, BddAbove ((fun u ↦ f u x) '' S))
    (hM0 : ∀ x, M x x = 0) (hMc : ∀ x, Continuous (M x))
    (hle : ∀ u ∈ S, ∀ x y, |f u x - f u y| ≤ M x y) :
    Continuous (fun x ↦ sSup ((fun u ↦ f u x) '' S)) := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simpa using continuous_const
  have hdiff : ∀ x y, |sSup ((fun u ↦ f u y) '' S) - sSup ((fun u ↦ f u x) '' S)| ≤ M x y :=
    fun x y ↦ abs_sub_le_iff.mpr
      ⟨sub_le_iff_le_add'.mpr <| csSup_image_le_of_forall' hS fun u hu ↦ by
        linarith [(abs_sub_comm (f u x) (f u y) ▸ le_abs_self (f u y - f u x)).trans
          (hle u hu x y), le_csSup (hbdd x) ⟨u, hu, rfl⟩],
       sub_le_iff_le_add'.mpr <| csSup_image_le_of_forall' hS fun u hu ↦ by
        linarith [(le_abs_self (f u x - f u y)).trans (hle u hu x y),
          le_csSup (hbdd y) ⟨u, hu, rfl⟩]⟩
  refine continuous_iff_continuousAt.mpr fun x ↦ tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  have hlim : Tendsto (M x) (𝓝 x) (𝓝 0) := hM0 x ▸ (hMc x).continuousAt
  exact squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun y ↦ (Real.norm_eq_abs _).trans_le (hdiff x y)) hlim

/-- Boundedness above of the Frobenius unit-ball image defining `banachFrobNorm`. -/
theorem bddAbove_banachFrobNorm_image (a : Fin n → Fin n → F) :
    BddAbove ((fun x : Matrix (Fin n) (Fin n) ℝ ↦ ‖∑ i : Fin n, ∑ j : Fin n, x i j • a i j‖) ''
      {x : Matrix (Fin n) (Fin n) ℝ | Matrix.matrixFrobNorm x ≤ 1}) := by
  refine ⟨∑ i : Fin n, ∑ j : Fin n, ‖a i j‖, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  refine (norm_sum_le _ _).trans <| (Finset.sum_le_sum fun i _ ↦ norm_sum_le _ _).trans ?_
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) ((abs_matrix_entry_le_frobNorm x i j).trans hx)

/-- Scaling bound `‖∑_{i, j} x_{i j} • a_{i j}‖ ≤ H_F ‖x‖_HS` for any matrix `x`. -/
theorem norm_sum_smul_le_banachFrobNorm (a : Fin n → Fin n → F) (x : Matrix (Fin n) (Fin n) ℝ) :
    ‖∑ i : Fin n, ∑ j : Fin n, x i j • a i j‖ ≤ banachFrobNorm a * Matrix.matrixFrobNorm x := by
  by_cases hx : x = 0
  · subst hx; simp
  have hpos : 0 < Matrix.matrixFrobNorm x :=
    (Matrix.matrixFrobNorm_nonneg x).lt_of_ne' (Matrix.matrixFrobNorm_eq_zero_iff.not.mpr hx)
  let y : Matrix (Fin n) (Fin n) ℝ := (Matrix.matrixFrobNorm x)⁻¹ • x
  have hy_mem : y ∈ {z : Matrix (Fin n) (Fin n) ℝ | Matrix.matrixFrobNorm z ≤ 1} := by
    change Matrix.matrixFrobNorm y ≤ 1
    rw [Matrix.matrixFrobNorm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
      inv_mul_cancel₀ hpos.ne']
  have hxy : ∑ i : Fin n, ∑ j : Fin n, x i j • a i j =
      Matrix.matrixFrobNorm x • ∑ i : Fin n, ∑ j : Fin n, y i j • a i j := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [y, smul_smul, hpos.ne']
  rw [hxy, norm_smul, Real.norm_of_nonneg hpos.le, mul_comm]
  exact mul_le_mul_of_nonneg_right
    (le_csSup (bddAbove_banachFrobNorm_image a) ⟨y, hy_mem, rfl⟩) hpos.le

/-- Boundedness above of the unit-ball product image defining `banachOpNorm`. -/
theorem bddAbove_banachOpNorm_image (a : Fin n → Fin n → F) :
    BddAbove ((fun xy : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      ‖∑ i : Fin n, ∑ j : Fin n, (xy.1 i * xy.2 j) • a i j‖) ''
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ×ˢ
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)) := by
  refine ⟨∑ i : Fin n, ∑ j : Fin n, ‖a i j‖, ?_⟩
  rintro _ ⟨⟨x, y⟩, hxy, rfl⟩
  have hx1 : ‖x‖ ≤ 1 := by simpa using hxy.1
  have hy1 : ‖y‖ ≤ 1 := by simpa using hxy.2
  refine (norm_sum_le _ _).trans <| (Finset.sum_le_sum fun i _ ↦ norm_sum_le _ _).trans ?_
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  rw [norm_smul, Real.norm_eq_abs, abs_mul]
  have h1 : |x i| * |y j| ≤ 1 :=
    (mul_le_mul ((abs_coord_le_norm x i).trans hx1) ((abs_coord_le_norm y j).trans hy1)
      (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  exact mul_le_of_le_one_left (norm_nonneg _) h1

/-- Bilinear scaling bound `‖∑_{i, j} (x_i y_j) • a_{i j}‖ ≤ D_F ‖x‖₂ ‖y‖₂`. -/
theorem norm_bilinear_le_banachOpNorm (a : Fin n → Fin n → F)
    (x y : EuclideanSpace ℝ (Fin n)) :
    ‖∑ i : Fin n, ∑ j : Fin n, (x i * y j) • a i j‖ ≤ banachOpNorm a * ‖x‖ * ‖y‖ := by
  by_cases hx : x = 0
  · subst hx; simp
  by_cases hy : y = 0
  · subst hy; simp
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
  let ux : EuclideanSpace ℝ (Fin n) := (‖x‖)⁻¹ • x
  let uy : EuclideanSpace ℝ (Fin n) := (‖y‖)⁻¹ • y
  have hux : ux ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le), inv_mul_cancel₀ hx_pos.ne']
  have huy : uy ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hy_pos.le), inv_mul_cancel₀ hy_pos.ne']
  have heq : ∑ i : Fin n, ∑ j : Fin n, (x i * y j) • a i j =
      (‖x‖ * ‖y‖) • ∑ i : Fin n, ∑ j : Fin n, (ux i * uy j) • a i j := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_smul]
    congr 1
    change x i * y j = ‖x‖ * ‖y‖ * ((‖x‖⁻¹ * x i) * (‖y‖⁻¹ * y j))
    field_simp [hx_pos.ne', hy_pos.ne']
  rw [heq, norm_smul, Real.norm_of_nonneg (by positivity), mul_assoc (banachOpNorm a), mul_comm]
  exact mul_le_mul_of_nonneg_right
    (le_csSup (bddAbove_banachOpNorm_image a) ⟨(ux, uy), ⟨hux, huy⟩, rfl⟩) (by positivity)

/-- Boundedness above of `{‖∑_{i, j} (z_i x_j) • a_{i j}‖ : ‖x‖₂ ≤ 1}` for fixed `z`. -/
theorem bddAbove_banachGaussianWidth_inner (a : Fin n → Fin n → F)
    (z : EuclideanSpace ℝ (Fin n)) :
    BddAbove ((fun x : EuclideanSpace ℝ (Fin n) ↦
      ‖∑ i : Fin n, ∑ j : Fin n, (z i * x j) • a i j‖) ''
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  refine ⟨banachOpNorm a * ‖z‖, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hx1 : ‖x‖ ≤ 1 := by simpa using hx
  exact (norm_bilinear_le_banachOpNorm a z x).trans <|
    mul_le_of_le_one_right (mul_nonneg (banachOpNorm_nonneg a) (norm_nonneg z)) hx1

/-- Continuity of `z ↦ sup_{‖x‖₂ ≤ 1} ‖∑_{i, j} (z_i x_j) • a_{i j}‖`. -/
theorem continuous_sSup_bilinear_unitBall (a : Fin n → Fin n → F) :
    Continuous (fun z : EuclideanSpace ℝ (Fin n) ↦
      sSup ((fun x : EuclideanSpace ℝ (Fin n) ↦
        ‖∑ i : Fin n, ∑ j : Fin n, (z i * x j) • a i j‖) ''
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)) := by
  let S : Set (EuclideanSpace ℝ (Fin n)) := Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1
  let f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun x z ↦ ‖∑ i : Fin n, ∑ j : Fin n, (z i * x j) • a i j‖
  let M : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun z₁ z₂ ↦ banachOpNorm a * ‖z₁ - z₂‖
  refine continuous_sSup_of_le' S f M (bddAbove_banachGaussianWidth_inner a)
    (fun _ ↦ by simp [M])
    (fun _ ↦ continuous_const.mul (continuous_const.sub continuous_id).norm)
    fun x hx z₁ z₂ ↦ ?_
  have hx1 : ‖x‖ ≤ 1 := by simpa [S] using hx
  have hsub : (∑ i : Fin n, ∑ j : Fin n, (z₁ i * x j) • a i j) -
      (∑ i : Fin n, ∑ j : Fin n, (z₂ i * x j) • a i j) =
      ∑ i : Fin n, ∑ j : Fin n, ((z₁ - z₂) i * x j) • a i j := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← sub_smul]
    congr 1
    change z₁ i * x j - z₂ i * x j = (z₁ i - z₂ i) * x j
    ring
  refine ((abs_norm_sub_norm_le _ _).trans_eq (by rw [hsub])).trans ?_
  exact (norm_bilinear_le_banachOpNorm a (z₁ - z₂) x).trans <|
    mul_le_of_le_one_right (mul_nonneg (banachOpNorm_nonneg a) (norm_nonneg _)) hx1

/-- Gaussian integrability of `g ↦ sup_{‖x‖₂ ≤ 1} ‖∑_{i, j} (g_i x_j) • a_{i j}‖`
(guarding `banachGaussianWidth`). -/
theorem integrable_banachGaussianWidth_integrand (a : Fin n → Fin n → F) :
    Integrable (fun g : EuclideanSpace ℝ (Fin n) ↦
      sSup ((fun x : EuclideanSpace ℝ (Fin n) ↦
        ‖∑ i : Fin n, ∑ j : Fin n, (g i * x j) • a i j‖) ''
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1))
      (stdGaussian (EuclideanSpace ℝ (Fin n))) := by
  have hnorm1 : Integrable (fun g : EuclideanSpace ℝ (Fin n) ↦ ‖g‖)
      (stdGaussian (EuclideanSpace ℝ (Fin n))) := by
    simpa [Real.rpow_one] using integrable_norm_rpow_stdGaussian n zero_le_one
  refine (hnorm1.const_mul (banachOpNorm a)).mono'
    (continuous_sSup_bilinear_unitBall a).aestronglyMeasurable (ae_of_all _ fun g ↦ ?_)
  rw [Real.norm_of_nonneg (sSup_image_nonneg' _ fun _ ↦ norm_nonneg _)]
  exact csSup_image_le_of_forall' ⟨0, Metric.mem_closedBall_self zero_le_one⟩ fun x hx ↦
    (norm_bilinear_le_banachOpNorm a g x).trans <|
      mul_le_of_le_one_right (mul_nonneg (banachOpNorm_nonneg a) (norm_nonneg g))
        (by simpa using hx)

/-- Gaussian integrability of `g ↦ ‖∑_{i, j} (g_i x_j) • a_{i j}‖` for fixed `x`. -/
theorem integrable_norm_bilinear_stdGaussian (a : Fin n → Fin n → F)
    (x : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun g : EuclideanSpace ℝ (Fin n) ↦
      ‖∑ i : Fin n, ∑ j : Fin n, (g i * x j) • a i j‖)
      (stdGaussian (EuclideanSpace ℝ (Fin n))) := by
  have hcont : Continuous (fun g : EuclideanSpace ℝ (Fin n) ↦
      ‖∑ i : Fin n, ∑ j : Fin n, (g i * x j) • a i j‖) := by
    have h := continuous_coord (n := n)
    fun_prop
  have hnorm1 : Integrable (fun g : EuclideanSpace ℝ (Fin n) ↦ ‖g‖)
      (stdGaussian (EuclideanSpace ℝ (Fin n))) := by
    simpa [Real.rpow_one] using integrable_norm_rpow_stdGaussian n zero_le_one
  refine (hnorm1.const_mul (banachOpNorm a * ‖x‖)).mono' hcont.aestronglyMeasurable
    (ae_of_all _ fun g ↦ ?_)
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  exact (norm_bilinear_le_banachOpNorm a g x).trans_eq (by ring)

/-- Gaussian integrability of the off-diagonal norm `g ↦ ‖∑_{i ≠ j} (g_i x_j) • a_{i j}‖`. -/
theorem integrable_norm_offDiag_stdGaussian (a : Fin n → Fin n → F)
    (x : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun g : EuclideanSpace ℝ (Fin n) ↦
      ‖∑ i : Fin n, ∑ j : Fin n, if i = j then 0 else (g i * x j) • a i j‖)
      (stdGaussian (EuclideanSpace ℝ (Fin n))) := by
  let b : Fin n → Fin n → F := fun i j ↦ if i = j then 0 else a i j
  refine (integrable_norm_bilinear_stdGaussian b x).congr (ae_of_all _ fun g ↦ ?_)
  dsimp only [b]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs <;> simp

/-- Boundedness above of the unit-ball image defining `banachFixedWidth`. -/
theorem bddAbove_banachFixedWidth_image (a : Fin n → Fin n → F) :
    BddAbove ((fun x : EuclideanSpace ℝ (Fin n) ↦
      ∫ g, ‖∑ i : Fin n, ∑ j : Fin n, (g i * x j) • a i j‖
        ∂stdGaussian (EuclideanSpace ℝ (Fin n))) ''
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  have hnorm1 : Integrable (fun g : EuclideanSpace ℝ (Fin n) ↦ ‖g‖)
      (stdGaussian (EuclideanSpace ℝ (Fin n))) := by
    simpa [Real.rpow_one] using integrable_norm_rpow_stdGaussian n zero_le_one
  refine ⟨banachOpNorm a * ∫ g, ‖g‖ ∂stdGaussian (EuclideanSpace ℝ (Fin n)), ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hx1 : ‖x‖ ≤ 1 := by simpa using hx
  rw [← integral_const_mul]
  exact integral_mono (integrable_norm_bilinear_stdGaussian a x)
    (hnorm1.const_mul (banachOpNorm a)) fun g ↦
      (norm_bilinear_le_banachOpNorm a g x).trans <|
        mul_le_of_le_one_right (mul_nonneg (banachOpNorm_nonneg a) (norm_nonneg g)) hx1

/-- Boundedness above of the unit-ball image defining `banachOffDiagWidth`. -/
theorem bddAbove_banachOffDiagWidth_image (a : Fin n → Fin n → F) :
    BddAbove ((fun x : EuclideanSpace ℝ (Fin n) ↦
      ∫ g, ‖∑ i : Fin n, ∑ j : Fin n, if i = j then 0 else (g i * x j) • a i j‖
        ∂stdGaussian (EuclideanSpace ℝ (Fin n))) ''
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  let b : Fin n → Fin n → F := fun i j ↦ if i = j then 0 else a i j
  refine (bddAbove_banachFixedWidth_image b).mono ?_
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨x, hx, integral_congr_ae (ae_of_all _ fun g ↦ ?_)⟩
  dsimp only [b]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs <;> simp

/-- Product-Gaussian integrability of `(g, h) ↦ ‖∑_{i, j} (g_i h_j) • a_{i j}‖`
(guarding `banachDecoupledSup`). -/
theorem integrable_banachDecoupledSup_integrand (a : Fin n → Fin n → F) :
    Integrable (fun gh : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      ‖∑ i : Fin n, ∑ j : Fin n, (gh.1 i * gh.2 j) • a i j‖)
      ((stdGaussian (EuclideanSpace ℝ (Fin n))).prod
        (stdGaussian (EuclideanSpace ℝ (Fin n)))) := by
  have hnorm1 : Integrable (fun g : EuclideanSpace ℝ (Fin n) ↦ ‖g‖)
      (stdGaussian (EuclideanSpace ℝ (Fin n))) := by
    simpa [Real.rpow_one] using integrable_norm_rpow_stdGaussian n zero_le_one
  have hcont : Continuous (fun gh : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      ‖∑ i : Fin n, ∑ j : Fin n, (gh.1 i * gh.2 j) • a i j‖) := by
    have hc1 : ∀ i : Fin n,
        Continuous (fun gh : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ gh.1 i) :=
      fun i ↦ (continuous_coord i).comp continuous_fst
    have hc2 : ∀ j : Fin n,
        Continuous (fun gh : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ gh.2 j) :=
      fun j ↦ (continuous_coord j).comp continuous_snd
    fun_prop
  refine ((hnorm1.mul_prod hnorm1).const_mul (banachOpNorm a)).mono' hcont.aestronglyMeasurable
    (ae_of_all _ fun gh ↦ ?_)
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  exact (norm_bilinear_le_banachOpNorm a gh.1 gh.2).trans_eq (mul_assoc _ _ _)

end Definitions

/-! ### 2. Gaussian Concentration Tail and `L^p` Moment Bound -/

section MomentBound

/-- Universal numerical constant for the normed-space quadratic chaos `L^p` moment bound. -/
def momentConst : ℝ := 208

theorem momentConst_def : momentConst = 208 := by rfl

theorem momentConst_pos : 0 < momentConst := by
  rw [momentConst_def]; norm_num

private lemma measureReal_gt_four_mul_integral_le_quarter {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Y : Ω → ℝ}
    (hnn : ∀ ω, 0 ≤ Y ω) (hint : Integrable Y μ) :
    μ.real {ω | 4 * ∫ x, Y x ∂μ < Y ω} ≤ 1 / 4 := by
  set m := ∫ x, Y x ∂μ
  have hm : 0 ≤ m := integral_nonneg hnn
  rcases eq_or_lt_of_le hm with hm0 | hm_pos
  · have hae : Y =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg hnn hint).mp hm0.symm
    have hsub : {ω | 4 * m < Y ω} ⊆ {ω | Y ω ≠ 0} := fun ω hω ↦ by
      rw [mem_ofPred_eq, ← hm0, mul_zero] at hω
      exact hω.ne'
    have hnull : μ {ω | 4 * m < Y ω} = 0 :=
      measure_mono_null hsub (ae_iff.mp hae)
    simp [measureReal_def, hnull]
  · have hmark : 4 * m * μ.real {x | 4 * m ≤ Y x} ≤ m :=
      mul_meas_ge_le_integral_of_nonneg (ae_of_all _ hnn) hint (4 * m)
    have hmono : μ.real {ω | 4 * m < Y ω} ≤ μ.real {ω | 4 * m ≤ Y ω} :=
      measureReal_mono fun _ h ↦ le_of_lt (mem_ofPred_eq.mp h)
    nlinarith

/-- Symmetric quadratic shift identity:
`X(z + t • u) = X(z) + (2 t) • ∑_{i, j} (z_i u_j) • a_{i j} + t² • ∑_{i, j} (u_i u_j) • a_{i j}`. -/
theorem banachQuadChaos_add_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ}
    (a : Fin n → Fin n → F) (ha : ∀ i j, a i j = a j i)
    (z u : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    banachQuadChaos a (z + t • u) =
      banachQuadChaos a z +
        (2 * t) • (∑ i : Fin n, ∑ j : Fin n, (z i * u j) • a i j) +
        (t ^ 2) • (∑ i : Fin n, ∑ j : Fin n, (u i * u j) • a i j) := by
  rw [banachQuadChaos_def, banachQuadChaos_def]
  have hcross : ∑ i : Fin n, ∑ j : Fin n, (u i * z j) • a i j =
      ∑ i : Fin n, ∑ j : Fin n, (z i * u j) • a i j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_comm (u j) (z i), ha j i]
  have hexp : ∀ i j : Fin n,
      (((z + t • u) i * (z + t • u) j - if i = j then 1 else 0) • a i j) =
        (z i * z j - if i = j then 1 else 0) • a i j +
          t • ((z i * u j) • a i j) + t • ((u i * z j) • a i j) +
          (t ^ 2) • ((u i * u j) • a i j) := fun i j ↦ by
    have hcoord : (z + t • u) i * (z + t • u) j - (if i = j then (1 : ℝ) else 0) =
        (z i * z j - if i = j then 1 else 0) + t * (z i * u j) +
          t * (u i * z j) + t ^ 2 * (u i * u j) := by
      change (z i + t * u i) * (z j + t * u j) - (if i = j then 1 else 0) = _
      ring
    rw [hcoord, add_smul, add_smul, add_smul, smul_smul, smul_smul, smul_smul]
  simp_rw [hexp, Finset.sum_add_distrib, ← Finset.smul_sum]
  rw [hcross, two_mul, add_smul]
  abel

private def concentrationSet {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ}
    (a : Fin n → Fin n → F) : Set (EuclideanSpace ℝ (Fin n)) :=
  {z : EuclideanSpace ℝ (Fin n) | ‖banachQuadChaos a z‖ ≤ 4 * banachChaosMean a ∧
    sSup ((fun x : EuclideanSpace ℝ (Fin n) ↦
      ‖∑ i : Fin n, ∑ j : Fin n, (z i * x j) • a i j‖) ''
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) ≤ 4 * banachGaussianWidth a}

private lemma isClosed_concentrationSet {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : ℕ} (a : Fin n → Fin n → F) : IsClosed (concentrationSet a) :=
  (isClosed_le (continuous_norm_banachQuadChaos a) continuous_const).inter
    (isClosed_le (continuous_sSup_bilinear_unitBall a) continuous_const)

private lemma half_le_measureReal_concentrationSet {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {n : ℕ} (a : Fin n → Fin n → F) :
    (1 / 2 : ℝ) ≤ (stdGaussian (EuclideanSpace ℝ (Fin n))).real (concentrationSet a) := by
  set γ := stdGaussian (EuclideanSpace ℝ (Fin n))
  set A₁ : Set (EuclideanSpace ℝ (Fin n)) := {z | 4 * banachChaosMean a < ‖banachQuadChaos a z‖}
  set A₂ : Set (EuclideanSpace ℝ (Fin n)) := {z | 4 * banachGaussianWidth a <
    sSup ((fun x : EuclideanSpace ℝ (Fin n) ↦
      ‖∑ i : Fin n, ∑ j : Fin n, (z i * x j) • a i j‖) ''
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)}
  have h1 : γ.real A₁ ≤ 1 / 4 :=
    measureReal_gt_four_mul_integral_le_quarter (fun _ ↦ norm_nonneg _)
      (integrable_norm_banachQuadChaos a)
  have h2 : γ.real A₂ ≤ 1 / 4 :=
    measureReal_gt_four_mul_integral_le_quarter
      (fun _ ↦ sSup_image_nonneg' _ fun _ ↦ norm_nonneg _)
      (integrable_banachGaussianWidth_integrand a)
  have hcompl : (concentrationSet a)ᶜ ⊆ A₁ ∪ A₂ := fun z hz ↦ by
    simp only [concentrationSet, mem_compl_iff, mem_ofPred_eq, not_and_or, not_le] at hz
    exact hz
  have hc_le : γ.real (concentrationSet a)ᶜ ≤ 1 / 2 :=
    (measureReal_mono hcompl).trans ((measureReal_union_le A₁ A₂).trans (by linarith))
  have hprob := probReal_compl_eq_one_sub (μ := γ) (isClosed_concentrationSet a).measurableSet
  linarith

private lemma nonempty_concentrationSet {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : ℕ} (a : Fin n → Fin n → F) : (concentrationSet a).Nonempty := by
  by_contra h
  rw [Set.not_nonempty_iff_eq_empty] at h
  have hle := half_le_measureReal_concentrationSet a
  rw [h, measureReal_empty] at hle
  linarith

private lemma norm_banachQuadChaos_le_of_infDist {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {n : ℕ} (a : Fin n → Fin n → F) (ha : ∀ i j, a i j = a j i)
    (g : EuclideanSpace ℝ (Fin n)) :
    ‖banachQuadChaos a g‖ ≤
      4 * banachChaosMean a +
        8 * Metric.infDist g (concentrationSet a) * banachGaussianWidth a +
        Metric.infDist g (concentrationSet a) ^ 2 * banachOpNorm a := by
  obtain ⟨z, hzK, hdist⟩ := (isClosed_concentrationSet a).exists_infDist_eq_dist
    (nonempty_concentrationSet a) g
  set d := Metric.infDist g (concentrationSet a)
  have hd_nn : 0 ≤ d := Metric.infDist_nonneg
  have hnorm_gz : ‖g - z‖ = d := by rw [← dist_eq_norm, ← hdist]
  by_cases hd0 : d = 0
  · have hgz : g = z := sub_eq_zero.mp (norm_eq_zero.mp (hnorm_gz.trans hd0))
    subst hgz
    have h1 := hzK.1
    rw [hd0]
    nlinarith [banachGaussianWidth_nonneg a, banachOpNorm_nonneg a]
  · have hd_pos : 0 < d := hd_nn.lt_of_ne' hd0
    let u : EuclideanSpace ℝ (Fin n) := d⁻¹ • (g - z)
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd_pos.le), hnorm_gz,
        inv_mul_cancel₀ hd_pos.ne']
    have hu_mem : u ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right, hu_norm]
    have hg_eq : g = z + d • u := by
      simp [u, smul_smul, hd_pos.ne']
    rw [hg_eq, banachQuadChaos_add_smul a ha z u d]
    have hlin : ‖(2 * d) • ∑ i : Fin n, ∑ j : Fin n, (z i * u j) • a i j‖ ≤
        8 * d * banachGaussianWidth a := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      have hle_sup : ‖∑ i : Fin n, ∑ j : Fin n, (z i * u j) • a i j‖ ≤
          4 * banachGaussianWidth a :=
        (le_csSup (bddAbove_banachGaussianWidth_inner a z) ⟨u, hu_mem, rfl⟩).trans hzK.2
      nlinarith
    have hquad : ‖(d ^ 2) • ∑ i : Fin n, ∑ j : Fin n, (u i * u j) • a i j‖ ≤
        d ^ 2 * banachOpNorm a := by
      rw [norm_smul, Real.norm_of_nonneg (sq_nonneg d)]
      have hop := norm_bilinear_le_banachOpNorm a u u
      rw [hu_norm, mul_one, mul_one] at hop
      exact mul_le_mul_of_nonneg_left hop (sq_nonneg d)
    calc ‖banachQuadChaos a z +
            (2 * d) • ∑ i : Fin n, ∑ j : Fin n, (z i * u j) • a i j +
            (d ^ 2) • ∑ i : Fin n, ∑ j : Fin n, (u i * u j) • a i j‖
        ≤ ‖banachQuadChaos a z‖ +
            ‖(2 * d) • ∑ i : Fin n, ∑ j : Fin n, (z i * u j) • a i j‖ +
            ‖(d ^ 2) • ∑ i : Fin n, ∑ j : Fin n, (u i * u j) • a i j‖ :=
          (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
      _ ≤ 4 * banachChaosMean a + 8 * d * banachGaussianWidth a + d ^ 2 * banachOpNorm a :=
          by linarith [hzK.1]

private lemma integral_infDist_concentrationSet_le_two {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {n : ℕ} (a : Fin n → Fin n → F) :
    ∫ y, Metric.infDist y (concentrationSet a) ∂stdGaussian (EuclideanSpace ℝ (Fin n)) ≤ 2 := by
  set γ := stdGaussian (EuclideanSpace ℝ (Fin n))
  set K := concentrationSet a
  set f : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ Metric.infDist y K
  set m := ∫ y, f y ∂γ
  by_contra hm
  push Not at hm
  have hlip : LipschitzWith 1 (fun y ↦ -f y) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [NNReal.coe_one, one_mul, Real.dist_eq, neg_sub_neg]
      exact (abs_sub_comm _ _).trans_le ((Metric.lipschitz_infDist_pt K).dist_le_mul x y |>.trans_eq
        (by simp))
  have hint_f : Integrable f γ :=
    (Metric.lipschitz_infDist_pt K).integrable_stdGaussian
  have hint_neg : ∫ y, -f y ∂γ = -m := integral_neg f
  have hsub : K ⊆ {x | m ≤ -f x - ∫ y, -f y ∂γ} := fun x hx ↦ by
    rw [mem_ofPred_eq, hint_neg, sub_neg_eq_add]
    have h0 : f x = 0 := Metric.infDist_zero_of_mem hx
    linarith
  have htail := ProbabilityTheory.measureReal_stdGaussian_sub_integral_ge_le_of_lipschitzWith
    hlip (ε := m) (by linarith)
  simp only [NNReal.coe_one, one_pow, mul_one] at htail
  have hhalf : (1 / 2 : ℝ) ≤ Real.exp (-m ^ 2 / 2) :=
    (half_le_measureReal_concentrationSet a).trans ((measureReal_mono hsub).trans htail)
  have hm2 : 4 < m ^ 2 := by nlinarith
  have hexp_le : Real.exp (-m ^ 2 / 2) < Real.exp (-2) :=
    Real.exp_lt_exp.mpr (by linarith)
  have hexp2 : Real.exp (-2) < 1 / 2 := by
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 2) (by positivity)]
    have h1 : (3 : ℝ) ≤ Real.exp 2 := by
      have := Real.add_one_le_exp (1 : ℝ)
      have hsq : Real.exp 1 * Real.exp 1 = Real.exp 2 := by rw [← Real.exp_add]; norm_num
      nlinarith
    linarith
  linarith

/-- Gaussian concentration tail bound for the normed-space quadratic chaos: for `t ≥ 2`,
`ℙ(‖X(g)‖ > 4 M + 8 t W_F + t² D_F) ≤ exp(-(t - 2)² / 2)`. -/
theorem measureReal_norm_banachQuadChaos_gt_le {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {n : ℕ} (a : Fin n → Fin n → F) (ha : ∀ i j, a i j = a j i)
    {t : ℝ} (ht : 2 ≤ t) :
    (stdGaussian (EuclideanSpace ℝ (Fin n))).real
        {g | 4 * banachChaosMean a + 8 * t * banachGaussianWidth a + t ^ 2 * banachOpNorm a <
          ‖banachQuadChaos a g‖} ≤
      Real.exp (-(t - 2) ^ 2 / 2) := by
  set γ := stdGaussian (EuclideanSpace ℝ (Fin n))
  set K := concentrationSet a
  set f : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ Metric.infDist y K
  set m := ∫ y, f y ∂γ
  have hm_le : m ≤ 2 := integral_infDist_concentrationSet_le_two a
  have hsub : {g | 4 * banachChaosMean a + 8 * t * banachGaussianWidth a +
      t ^ 2 * banachOpNorm a < ‖banachQuadChaos a g‖} ⊆
      {g | t - 2 ≤ f g - m} := fun g hg ↦ by
    rw [mem_ofPred_eq] at hg ⊢
    have hpt := norm_banachQuadChaos_le_of_infDist a ha g
    have hfg_nn : 0 ≤ f g := Metric.infDist_nonneg
    have hlt : t < f g := by
      by_contra hle
      push Not at hle
      have h1 : 8 * f g * banachGaussianWidth a ≤ 8 * t * banachGaussianWidth a :=
        mul_le_mul_of_nonneg_right (by linarith) (banachGaussianWidth_nonneg a)
      have h2 : f g ^ 2 * banachOpNorm a ≤ t ^ 2 * banachOpNorm a :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hfg_nn hle 2) (banachOpNorm_nonneg a)
      linarith
    linarith
  have htail := ProbabilityTheory.measureReal_stdGaussian_sub_integral_ge_le_of_lipschitzWith
    (Metric.lipschitz_infDist_pt K) (ε := t - 2) (by linarith)
  simp only [NNReal.coe_one, one_pow, mul_one] at htail
  exact (measureReal_mono hsub).trans htail

private lemma centered_subgaussian_moment_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {f : E → ℝ} (hf : LipschitzWith 1 f) {q : ℝ} (hq : 1 ≤ q) :
    Integrable (fun x ↦ |f x - ∫ y, f y ∂stdGaussian E| ^ q) (stdGaussian E) ∧
      (∫ x, |f x - ∫ y, f y ∂stdGaussian E| ^ q ∂stdGaussian E) ^ (1 / q) ≤ 4 * Real.sqrt q := by
  set γ := stdGaussian E
  set Z : E → ℝ := fun x ↦ |f x - ∫ y, f y ∂γ|
  have hK : 0 < 2 * Real.sqrt q := by positivity
  have hmeas : AEMeasurable Z γ :=
    (hf.continuous.sub continuous_const).abs.aemeasurable
  have htail : ∀ u : ℝ, 1 ≤ u →
      γ.real {x | (2 * Real.sqrt q) * u < Z x} ≤ 2 * Real.exp (-2 * q * u ^ 2) := fun u hu ↦ by
    have hε : 0 ≤ (2 * Real.sqrt q) * u := by positivity
    have h1 : γ.real {x | (2 * Real.sqrt q) * u < Z x} ≤
        γ.real {x | (2 * Real.sqrt q) * u ≤ Z x} :=
      measureReal_mono fun _ h ↦ le_of_lt (mem_ofPred_eq.mp h)
    have h2 := ProbabilityTheory.measureReal_stdGaussian_abs_sub_integral_ge_le_of_lipschitzWith
      hf hε
    simp only [NNReal.coe_one, one_pow, mul_one] at h2
    refine h1.trans (h2.trans_eq ?_)
    congr 2
    have hsq : ((2 * Real.sqrt q) * u) ^ 2 = 4 * q * u ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith)]; ring
    rw [hsq]; ring
  have hres := ProbabilityTheory.integrable_rpow_of_subgaussian_tail hq hK zero_lt_two
    (fun _ ↦ abs_nonneg _) hmeas htail
  refine ⟨hres.1, hres.2.trans_eq ?_⟩
  ring

private lemma infDist_concentrationSet_lp_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : ℕ} (a : Fin n → Fin n → F) {q : ℝ} (hq : 1 ≤ q) :
    Integrable (fun g ↦ Metric.infDist g (concentrationSet a) ^ q)
      (stdGaussian (EuclideanSpace ℝ (Fin n))) ∧
    (∫ g, Metric.infDist g (concentrationSet a) ^ q
      ∂stdGaussian (EuclideanSpace ℝ (Fin n))) ^ (1 / q) ≤ 6 * Real.sqrt q := by
  set γ := stdGaussian (EuclideanSpace ℝ (Fin n))
  set K := concentrationSet a
  set f : EuclideanSpace ℝ (Fin n) → ℝ := fun g ↦ Metric.infDist g K
  set m := ∫ y, f y ∂γ
  have hq0 : 0 < q := by linarith
  have hm_nn : 0 ≤ m := integral_nonneg fun _ ↦ Metric.infDist_nonneg
  have hm_le : m ≤ 2 := integral_infDist_concentrationSet_le_two a
  have hcent := centered_subgaussian_moment_le (Metric.lipschitz_infDist_pt K) hq
  have hmink := TauCeti.lp_integral_add_le (f := fun g ↦ |f g - m|) (g := fun _ ↦ m) hq
    (fun g ↦ abs_nonneg (f g - m)) (fun _ ↦ hm_nn)
    (Metric.lipschitz_infDist_pt K |>.continuous.sub continuous_const).abs.aestronglyMeasurable
    continuous_const.aestronglyMeasurable
    hcent.1 (integrable_const (m ^ q))
  have hf_le : ∀ g, f g ≤ |f g - m| + m := fun g ↦ by linarith [le_abs_self (f g - m)]
  have hf_cont : Continuous (fun g ↦ f g ^ q) :=
    (Metric.lipschitz_infDist_pt K).continuous.rpow_const fun _ ↦ Or.inr hq0.le
  have hf_int : Integrable (fun g ↦ f g ^ q) γ :=
    hmink.1.mono' hf_cont.aestronglyMeasurable (ae_of_all _ fun g ↦ by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg Metric.infDist_nonneg q)]
      exact Real.rpow_le_rpow Metric.infDist_nonneg (hf_le g) hq0.le)
  refine ⟨hf_int, ?_⟩
  have hconst : (∫ _ : EuclideanSpace ℝ (Fin n), m ^ q ∂γ) ^ (1 / q) = m := by
    rw [integral_const, probReal_univ, one_smul, ← Real.rpow_mul hm_nn,
      mul_one_div_cancel hq0.ne', Real.rpow_one]
  have hle_int : (∫ g, f g ^ q ∂γ) ^ (1 / q) ≤
      (∫ g, (|f g - m| + m) ^ q ∂γ) ^ (1 / q) :=
    Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg Metric.infDist_nonneg q)
      (integral_mono hf_int hmink.1 fun g ↦
        Real.rpow_le_rpow Metric.infDist_nonneg (hf_le g) hq0.le)
      (by positivity)
  have hsqrt1 : 1 ≤ Real.sqrt q := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hq
  have htri : (∫ g, (|f g - m| + m) ^ q ∂γ) ^ (1 / q) ≤
      (∫ g, |f g - m| ^ q ∂γ) ^ (1 / q) + m := by
    have h2 := hmink.2
    rwa [hconst] at h2
  calc (∫ g, f g ^ q ∂γ) ^ (1 / q)
      ≤ (∫ g, |f g - m| ^ q ∂γ) ^ (1 / q) + m := hle_int.trans htri
    _ ≤ 4 * Real.sqrt q + 2 := add_le_add hcent.2 hm_le
    _ ≤ 6 * Real.sqrt q := by linarith

/-- **Gaussian concentration `L^p` moment bound** for centered normed-space quadratic chaos:
for symmetric coefficients `a_{i j} = a_{j i}` in any real normed space `F` and every `p ≥ 1`,
`(𝔼 ‖X(g)‖^p)^(1/p) ≤ momentConst * (M + √p W_F + p D_F)`. -/
theorem banachQuadChaos_lp_le_moment {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : ℕ} (a : Fin n → Fin n → F) (ha : ∀ i j, a i j = a j i) {p : ℝ} (hp : 1 ≤ p) :
    (∫ g, ‖banachQuadChaos a g‖ ^ p ∂stdGaussian (EuclideanSpace ℝ (Fin n))) ^ (1 / p) ≤
      momentConst *
        (banachChaosMean a + Real.sqrt p * banachGaussianWidth a + p * banachOpNorm a) := by
  set γ := stdGaussian (EuclideanSpace ℝ (Fin n))
  set K := concentrationSet a
  set d : EuclideanSpace ℝ (Fin n) → ℝ := fun g ↦ Metric.infDist g K
  have hp0 : 0 < p := by linarith
  have hd_p := infDist_concentrationSet_lp_le a hp
  have hd_2p := infDist_concentrationSet_lp_le a (q := 2 * p) (by linarith)
  set f₁ : EuclideanSpace ℝ (Fin n) → ℝ := fun _ ↦ 4 * banachChaosMean a
  set f₂ : EuclideanSpace ℝ (Fin n) → ℝ := fun g ↦ 8 * banachGaussianWidth a * d g
  set f₃ : EuclideanSpace ℝ (Fin n) → ℝ := fun g ↦ banachOpNorm a * d g ^ 2
  have hf₁_nn : ∀ g, 0 ≤ f₁ g := fun _ ↦ mul_nonneg (by positivity) (banachChaosMean_nonneg a)
  have hf₂_nn : ∀ g, 0 ≤ f₂ g := fun _ ↦
    mul_nonneg (mul_nonneg (by positivity) (banachGaussianWidth_nonneg a)) Metric.infDist_nonneg
  have hf₃_nn : ∀ g, 0 ≤ f₃ g := fun _ ↦
    mul_nonneg (banachOpNorm_nonneg a) (sq_nonneg _)
  have hf₁_int : Integrable (fun g ↦ f₁ g ^ p) γ :=
    integrable_const ((4 * banachChaosMean a) ^ p)
  have hf₂_eq : ∀ g, f₂ g ^ p = (8 * banachGaussianWidth a) ^ p * d g ^ p := fun g ↦
    Real.mul_rpow (mul_nonneg (by positivity) (banachGaussianWidth_nonneg a)) Metric.infDist_nonneg
  have hf₂_int : Integrable (fun g ↦ f₂ g ^ p) γ := by
    simp_rw [hf₂_eq]; exact hd_p.1.const_mul _
  have hf₃_eq : ∀ g, f₃ g ^ p = banachOpNorm a ^ p * d g ^ (2 * p) := fun g ↦ by
    rw [Real.mul_rpow (banachOpNorm_nonneg a) (sq_nonneg _), ← Real.rpow_natCast (d g) 2,
      ← Real.rpow_mul Metric.infDist_nonneg, Nat.cast_ofNat]
  have hf₃_int : Integrable (fun g ↦ f₃ g ^ p) γ := by
    simp_rw [hf₃_eq]; exact hd_2p.1.const_mul _
  have hm12 := TauCeti.lp_integral_add_le hp hf₁_nn hf₂_nn
    continuous_const.aestronglyMeasurable
    (continuous_const.mul (Metric.lipschitz_infDist_pt K).continuous).aestronglyMeasurable
    hf₁_int hf₂_int
  have hf12_cont : Continuous (fun g ↦ f₁ g + f₂ g) :=
    continuous_const.add (continuous_const.mul (Metric.lipschitz_infDist_pt K).continuous)
  have hf3_cont : Continuous f₃ :=
    continuous_const.mul ((Metric.lipschitz_infDist_pt K).continuous.pow 2)
  have hm123 := TauCeti.lp_integral_add_le hp (fun g ↦ add_nonneg (hf₁_nn g) (hf₂_nn g)) hf₃_nn
    hf12_cont.aestronglyMeasurable hf3_cont.aestronglyMeasurable hm12.1 hf₃_int
  have hpt : ∀ g, ‖banachQuadChaos a g‖ ^ p ≤ (f₁ g + f₂ g + f₃ g) ^ p := fun g ↦ by
    refine Real.rpow_le_rpow (norm_nonneg _) ?_ hp0.le
    exact (norm_banachQuadChaos_le_of_infDist a ha g).trans_eq (by dsimp [f₁, f₂, f₃]; ring)
  have hmono : (∫ g, ‖banachQuadChaos a g‖ ^ p ∂γ) ^ (1 / p) ≤
      (∫ g, (f₁ g + f₂ g + f₃ g) ^ p ∂γ) ^ (1 / p) :=
    Real.rpow_le_rpow
      (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p)
      (integral_mono (integrable_norm_banachQuadChaos_rpow a hp0.le) hm123.1 hpt)
      (by positivity)
  have hI1 : (∫ g, f₁ g ^ p ∂γ) ^ (1 / p) = 4 * banachChaosMean a := by
    dsimp [f₁]
    rw [integral_const, probReal_univ, one_smul,
      ← Real.rpow_mul (mul_nonneg (by positivity) (banachChaosMean_nonneg a)),
      mul_one_div_cancel hp0.ne', Real.rpow_one]
  have hI2 : (∫ g, f₂ g ^ p ∂γ) ^ (1 / p) ≤ 48 * Real.sqrt p * banachGaussianWidth a := by
    simp_rw [hf₂_eq]
    rw [integral_const_mul, Real.mul_rpow (Real.rpow_nonneg (mul_nonneg (by positivity)
      (banachGaussianWidth_nonneg a)) p)
      (integral_nonneg fun _ ↦ Real.rpow_nonneg Metric.infDist_nonneg p),
      ← Real.rpow_mul (mul_nonneg (by positivity) (banachGaussianWidth_nonneg a)),
      mul_one_div_cancel hp0.ne', Real.rpow_one]
    calc (8 * banachGaussianWidth a) * (∫ g, d g ^ p ∂γ) ^ (1 / p)
        ≤ (8 * banachGaussianWidth a) * (6 * Real.sqrt p) :=
          mul_le_mul_of_nonneg_left hd_p.2 (mul_nonneg (by positivity)
            (banachGaussianWidth_nonneg a))
      _ = 48 * Real.sqrt p * banachGaussianWidth a := by ring
  have hI3 : (∫ g, f₃ g ^ p ∂γ) ^ (1 / p) ≤ 72 * p * banachOpNorm a := by
    simp_rw [hf₃_eq]
    rw [integral_const_mul, Real.mul_rpow (Real.rpow_nonneg (banachOpNorm_nonneg a) p)
      (integral_nonneg fun _ ↦ Real.rpow_nonneg Metric.infDist_nonneg (2 * p)),
      ← Real.rpow_mul (banachOpNorm_nonneg a), mul_one_div_cancel hp0.ne', Real.rpow_one]
    have hexp_sq : (∫ g, d g ^ (2 * p) ∂γ) ^ (1 / p) =
        ((∫ g, d g ^ (2 * p) ∂γ) ^ (1 / (2 * p))) ^ 2 := by
      rw [← Real.rpow_natCast _ 2,
        ← Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg Metric.infDist_nonneg (2 * p)),
        Nat.cast_ofNat]
      congr 1; field_simp [hp0.ne']
    have hsq_le : ((∫ g, d g ^ (2 * p) ∂γ) ^ (1 / (2 * p))) ^ 2 ≤ 72 * p := by
      have hnn : 0 ≤ (∫ g, d g ^ (2 * p) ∂γ) ^ (1 / (2 * p)) :=
        Real.rpow_nonneg
          (integral_nonneg fun _ ↦ Real.rpow_nonneg Metric.infDist_nonneg (2 * p)) (1 / (2 * p))
      calc ((∫ g, d g ^ (2 * p) ∂γ) ^ (1 / (2 * p))) ^ 2
          ≤ (6 * Real.sqrt (2 * p)) ^ 2 := pow_le_pow_left₀ hnn hd_2p.2 2
        _ = 36 * (2 * p) := by rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
        _ = 72 * p := by ring
    calc banachOpNorm a * (∫ g, d g ^ (2 * p) ∂γ) ^ (1 / p)
        = banachOpNorm a * ((∫ g, d g ^ (2 * p) ∂γ) ^ (1 / (2 * p))) ^ 2 := by rw [hexp_sq]
      _ ≤ banachOpNorm a * (72 * p) :=
          mul_le_mul_of_nonneg_left hsq_le (banachOpNorm_nonneg a)
      _ = 72 * p * banachOpNorm a := by ring
  rw [momentConst_def]
  have hM := banachChaosMean_nonneg a
  have hW := mul_nonneg (Real.sqrt_nonneg p) (banachGaussianWidth_nonneg a)
  have hD := mul_nonneg hp0.le (banachOpNorm_nonneg a)
  linarith [hmono, hm123.2, hm12.2, hI1, hI2, hI3]

/-- Existential universal-constant form of the normed-space quadratic chaos `L^p` moment bound. -/
theorem exists_banachQuadChaos_lp_le_moment.{u} :
    ∃ C > (0 : ℝ), ∀ {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ}
      (a : Fin n → Fin n → F), (∀ i j, a i j = a j i) → ∀ {p : ℝ}, 1 ≤ p →
      (∫ g, ‖banachQuadChaos a g‖ ^ p ∂stdGaussian (EuclideanSpace ℝ (Fin n))) ^ (1 / p) ≤
        C * (banachChaosMean a + Real.sqrt p * banachGaussianWidth a + p * banachOpNorm a) :=
  ⟨momentConst, momentConst_pos, fun a ha _ hp ↦ banachQuadChaos_lp_le_moment a ha hp⟩

end MomentBound

end Papers.arxiv_2609_23147
