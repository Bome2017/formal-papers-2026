module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Mihailo Stojnic, "RDT based upper bounds on
the largest average submatrix values", arXiv:2609.18312 (v1), https://arxiv.org/abs/2609.18312.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2609_18312.Defs

import PaperLib.Probability.GaussianCorrelation.GordonComparison
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.Transforms

/-!
# Finite-Dimensional Gaussian Comparison for Plain and Lifted Random Duality

Finite-dimensional Gaussian process comparison inequalities and general probability-space bridges
for the Largest Average Submatrix Problem (LASP) and its plain and lifted Random Duality Theory
(RDT) upper bounds in `arXiv:2609.18312v1` (Sections 3.2 and 4).

## Main declarations

- **Canonical Gaussian ensembles and probability-space bridges (`Papers.arxiv_2609_18312`)**:
  `expectedMaxAvgSubmatrix`, `expectedMaxAvgSubmatrix_def`,
  `integrable_maxAvgSubmatrix_pi_gaussianReal`,
  `expectedMaxAvgSubmatrix_nonneg`,
  `expectedPlainRandomDual`, `expectedPlainRandomDual_def`,
  `integrable_submatrixMaxLinear_pi_gaussianReal`,
  `integrable_plainRandomDual_prod_pi_gaussianReal`,
  `expectedPlainRandomDual_eq_add`,
  `integral_maxAvgSubmatrix_eq_expectedMaxAvgSubmatrix`,
  `integral_plainRandomDual_eq_expectedPlainRandomDual`.
- **Gaussian comparison processes and covariance identities (`Papers.arxiv_2609_18312`)**:
  `primalGaussianProc`, `primalGaussianProc_def`,
  `dualGaussianProc`, `dualGaussianProc_def`,
  `integral_mul_primalGaussianProc`,
  `integral_mul_dualGaussianProc`,
  `integral_mul_primalGaussianProc_sub_dualGaussianProc`,
  `integral_mul_primalGaussianProc_sub_dualGaussianProc_nonneg`,
  `integral_mul_primalGaussianProc_sub_dualGaussianProc_self_eq_zero`.
- **Finite-dimensional Slepian comparisons and lifted duality bounds**:
  `integrable_exp_mul_maxAvgSubmatrix_pi_gaussianReal`,
  `integral_exp_mul_maxAvgSubmatrix_le`,
  `half_c₃_le_liftedRandomDualObj`,
  `bddBelow_image_liftedRandomDualObj`,
  `liftedRandomDual_nonneg`,
  `sqrt_mul_expectedMaxAvgSubmatrix_le_liftedRandomDualObj`,
  `expectedMaxAvgSubmatrix_le_liftedRandomDualObj_mul`,
  `expectedMaxAvgSubmatrix_le_liftedRandomDual`,
  `tendsto_liftedRandomDualObj_atZero`,
  `liftedRandomDual_le_expectedPlainRandomDual`,
  `integral_sup_primalGaussianProc_le_dualGaussianProc`,
  `expectedMaxAvgSubmatrix_le_expectedPlainRandomDual`,
  `integral_maxAvgSubmatrix_le_integral_plainRandomDual`,
  `integral_maxAvgSubmatrix_le_liftedRandomDual`,
  `liftedRandomDual_le_integral_plainRandomDual`.

## Source correspondence

`submatub.tex` (`arXiv:2609.18312v1`, Sections 3.2 and 4):
- `\label{eq:mr1}`: `primalGaussianProc`,
  `primalGaussianProc_def`, `dualGaussianProc`,
  `dualGaussianProc_def`.
- `\label{eq:mr2}`, `\label{eq:mr5a0}`:
  `integral_mul_primalGaussianProc`,
  `integral_mul_dualGaussianProc`,
  `integral_mul_primalGaussianProc_sub_dualGaussianProc`,
  `integral_mul_primalGaussianProc_sub_dualGaussianProc_nonneg`,
  `integral_mul_primalGaussianProc_sub_dualGaussianProc_self_eq_zero`.
- `\label{eq:mt5a1a0}`: `integral_sup_primalGaussianProc_le_dualGaussianProc`.
- `\label{thm:thm1}`, `\label{rem:rem0}`:
  `expectedMaxAvgSubmatrix`, `expectedPlainRandomDual`,
  `expectedPlainRandomDual_eq_add`,
  `integral_maxAvgSubmatrix_eq_expectedMaxAvgSubmatrix`,
  `integral_plainRandomDual_eq_expectedPlainRandomDual`,
  `expectedMaxAvgSubmatrix_le_expectedPlainRandomDual`,
  `integral_maxAvgSubmatrix_le_integral_plainRandomDual`.
- `\label{eq:mr6}`–`\label{eq:mr10}`:
  `integral_exp_mul_maxAvgSubmatrix_le`,
  `sqrt_mul_expectedMaxAvgSubmatrix_le_liftedRandomDualObj`,
  `expectedMaxAvgSubmatrix_le_liftedRandomDualObj_mul`.
- `\label{thm:thm4}`, `\label{eq:thm4eq2}`:
  `half_c₃_le_liftedRandomDualObj`,
  `bddBelow_image_liftedRandomDualObj`,
  `liftedRandomDual_nonneg`,
  `expectedMaxAvgSubmatrix_le_liftedRandomDual`,
  `tendsto_liftedRandomDualObj_atZero`,
  `liftedRandomDual_le_expectedPlainRandomDual`,
  `integral_maxAvgSubmatrix_le_liftedRandomDual`,
  `liftedRandomDual_le_integral_plainRandomDual`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace Matrix NNReal Topology

namespace Papers.arxiv_2609_18312

open Matrix ProbabilityTheory

/-! ### 1. Canonical Gaussian Ensembles and Probability-Space Bridges -/

private lemma maxAvgSubmatrix_eq_zero_of_not_bounds {m n k₁ k₂ : ℕ}
    (h : ¬ (1 ≤ k₁ ∧ k₁ ≤ m ∧ 1 ≤ k₂ ∧ k₂ ≤ n)) (M : Matrix (Fin m) (Fin n) ℝ) :
    maxAvgSubmatrix k₁ k₂ M = 0 := by
  rw [maxAvgSubmatrix_def]
  dsimp only
  split_ifs with hne
  · obtain ⟨⟨I₁, I₂⟩, hmem⟩ := hne
    rcases Finset.mem_product.mp hmem with ⟨hI₁, hI₂⟩
    have hk₁m : k₁ ≤ m :=
      (Finset.mem_powersetCard.mp hI₁).2 ▸ I₁.card_le_univ.trans_eq (Fintype.card_fin m)
    have hk₂n : k₂ ≤ n :=
      (Finset.mem_powersetCard.mp hI₂).2 ▸ I₂.card_le_univ.trans_eq (Fintype.card_fin n)
    have hk0 : k₁ = 0 ∨ k₂ = 0 := by omega
    rcases hk0 with rfl | rfl <;> simp
  · rfl

private lemma submatrixUnitSphere_eq_empty_of_not_bounds {d k : ℕ} (h : ¬ (1 ≤ k ∧ k ≤ d)) :
    submatrixUnitSphere d k = ∅ := by
  ext x; simp only [Set.mem_empty_iff_false, iff_false]; intro hx
  by_cases hk0 : k = 0
  · subst hk0
    have hx' := mem_submatrixUnitSphere_iff.mp hx
    have hx0 : x = 0 := by ext i; rcases hx'.2 i with hi | hi <;> simp [hi]
    have hnorm := hx'.1; simp [hx0] at hnorm
  · have hcard := card_filter_ne_zero_of_mem_submatrixUnitSphere (by omega) hx
    have hle : (Finset.univ.filter fun i : Fin d ↦ x i ≠ 0).card ≤ d := by
      simpa using (Finset.univ.filter fun i : Fin d ↦ x i ≠ 0).card_le_univ
    omega

private lemma plainRandomDual_eq_zero_of_not_bounds {m n k₁ k₂ : ℕ}
    (h : ¬ (1 ≤ k₁ ∧ k₁ ≤ m ∧ 1 ≤ k₂ ∧ k₂ ≤ n)) (u : Fin m → ℝ) (v : Fin n → ℝ) :
    plainRandomDual k₁ k₂ u v = 0 := by
  rw [plainRandomDual_def]
  have hempty : submatrixUnitSphere n k₂ ×ˢ submatrixUnitSphere m k₁ = ∅ := by
    by_cases hk₁ : 1 ≤ k₁ ∧ k₁ ≤ m
    · have hk₂ : ¬ (1 ≤ k₂ ∧ k₂ ≤ n) := fun hk₂ ↦ h ⟨hk₁.1, hk₁.2, hk₂.1, hk₂.2⟩
      simp [submatrixUnitSphere_eq_empty_of_not_bounds hk₂]
    · simp [submatrixUnitSphere_eq_empty_of_not_bounds hk₁]
  simp [hempty]

private lemma continuous_maxAvgSubmatrix_of (m n k₁ k₂ : ℕ) :
    Continuous
      (fun A : Fin m × Fin n → ℝ ↦ maxAvgSubmatrix k₁ k₂ (Matrix.of fun i j ↦ A (i, j))) := by
  by_cases hkm : k₁ ≤ m ∧ k₂ ≤ n
  · let P := (Finset.univ : Finset (Fin m)).powersetCard k₁ ×ˢ
      (Finset.univ : Finset (Fin n)).powersetCard k₂
    have hne : P.Nonempty := powersetCard_product_nonempty hkm.1 hkm.2
    have heq : (fun A : Fin m × Fin n → ℝ ↦
        maxAvgSubmatrix k₁ k₂ (Matrix.of fun i j ↦ A (i, j))) =
        fun A ↦ ((k₁ : ℝ) * (k₂ : ℝ))⁻¹ * P.sup' hne (fun p ↦ ∑ i ∈ p.1, ∑ j ∈ p.2, A (i, j)) := by
      ext A; rw [maxAvgSubmatrix_eq_sup' hkm.1 hkm.2]; rfl
    rw [heq]
    exact continuous_const.mul (Continuous.finset_sup'_apply hne fun p _ ↦
      continuous_finsetSum p.1 fun i _ ↦ continuous_finsetSum p.2 fun j _ ↦ continuous_apply (i, j))
  · have hnot : ¬ (1 ≤ k₁ ∧ k₁ ≤ m ∧ 1 ≤ k₂ ∧ k₂ ≤ n) := by omega
    have heq : (fun A : Fin m × Fin n → ℝ ↦
        maxAvgSubmatrix k₁ k₂ (Matrix.of fun i j ↦ A (i, j))) = fun _ ↦ 0 :=
      funext fun A ↦ maxAvgSubmatrix_eq_zero_of_not_bounds hnot _
    rw [heq]; exact continuous_const

private lemma abs_maxAvgSubmatrix_of_le (m n k₁ k₂ : ℕ) (A : Fin m × Fin n → ℝ) :
    |maxAvgSubmatrix k₁ k₂ (Matrix.of fun i j ↦ A (i, j))| ≤
      ((k₁ : ℝ) * (k₂ : ℝ))⁻¹ * ∑ p : Fin m × Fin n, |A p| := by
  rw [maxAvgSubmatrix_def]
  dsimp only [Matrix.of_apply]
  split_ifs with hne
  · rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ ((k₁ : ℝ) * (k₂ : ℝ))⁻¹)]
    refine mul_le_mul_of_nonneg_left (abs_le.mpr ⟨?_, ?_⟩) (by positivity)
    · obtain ⟨p₀, hp₀⟩ := hne
      refine le_trans ?_ (Finset.le_sup'
        (fun p : Finset (Fin m) × Finset (Fin n) ↦ ∑ i ∈ p.1, ∑ j ∈ p.2, A (i, j)) hp₀)
      have hsub : ∑ i ∈ p₀.1, ∑ j ∈ p₀.2, |A (i, j)| ≤ ∑ p : Fin m × Fin n, |A p| := by
        rw [Fintype.sum_prod_type]
        exact (Finset.sum_le_univ_sum_of_nonneg fun i ↦
          Finset.sum_nonneg fun j _ ↦ abs_nonneg _).trans
          (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_univ_sum_of_nonneg fun j ↦ abs_nonneg _)
      have hneg : -(∑ i ∈ p₀.1, ∑ j ∈ p₀.2, |A (i, j)|) ≤ ∑ i ∈ p₀.1, ∑ j ∈ p₀.2, A (i, j) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_le_sum fun j _ ↦ neg_abs_le _
      linarith
    · refine Finset.sup'_le _ _ fun p _ ↦ ?_
      calc ∑ i ∈ p.1, ∑ j ∈ p.2, A (i, j)
          ≤ ∑ i ∈ p.1, ∑ j ∈ p.2, |A (i, j)| :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ le_abs_self _
        _ ≤ ∑ i : Fin m, ∑ j : Fin n, |A (i, j)| :=
            (Finset.sum_le_univ_sum_of_nonneg fun i ↦
              Finset.sum_nonneg fun j _ ↦ abs_nonneg _).trans
              (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_univ_sum_of_nonneg fun j ↦ abs_nonneg _)
        _ = ∑ q : Fin m × Fin n, |A q| := (Fintype.sum_prod_type fun q : Fin m × Fin n ↦ |A q|).symm
  · rw [abs_zero]; positivity

private lemma integrable_sum_abs_pi_gaussianReal (ι : Type*) [Fintype ι] :
    Integrable (fun x : ι → ℝ ↦ ∑ i : ι, |x i|) (Measure.pi fun _ : ι ↦ gaussianReal 0 1) :=
  integrable_finsetSum Finset.univ fun i _ ↦
    (measurePreserving_eval (fun _ : ι ↦ gaussianReal 0 1) i).integrable_comp_of_integrable
      (TauCeti.Probability.integrable_abs_gaussianReal 0 1)

private lemma integral_eval_pi_gaussianReal {ι : Type*} [Fintype ι] (i : ι) :
    ∫ x : ι → ℝ, x i ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1) = 0 := by
  have him := integral_map (μ := Measure.pi fun _ : ι ↦ gaussianReal 0 1)
    (φ := Function.eval i) (f := fun z : ℝ ↦ z)
    (measurable_pi_apply i).aemeasurable continuous_id.aestronglyMeasurable
  rw [(measurePreserving_eval (fun _ : ι ↦ gaussianReal 0 1) i).map_eq,
    integral_id_gaussianReal] at him
  exact him.symm

private lemma integrable_eval_pi_gaussianReal {ι : Type*} [Fintype ι] (i : ι) :
    Integrable (fun x : ι → ℝ ↦ x i) (Measure.pi fun _ : ι ↦ gaussianReal 0 1) :=
  (measurePreserving_eval (fun _ : ι ↦ gaussianReal 0 1) i).integrable_comp_of_integrable
    ((memLp_id_gaussianReal' 2 (by simp)).integrable one_le_two)

/-- Expected largest average of a $k_1 \times k_2$ submatrix of an $m \times n$ matrix with
independent standard normal entries under the canonical product Gaussian measure. -/
noncomputable def expectedMaxAvgSubmatrix (m n k₁ k₂ : ℕ) : ℝ :=
  ∫ A : Fin m × Fin n → ℝ, maxAvgSubmatrix k₁ k₂ (Matrix.of fun i j ↦ A (i, j))
    ∂(Measure.pi fun _ ↦ gaussianReal 0 1)

/-- Defining formula for `expectedMaxAvgSubmatrix`. -/
theorem expectedMaxAvgSubmatrix_def (m n k₁ k₂ : ℕ) :
    expectedMaxAvgSubmatrix m n k₁ k₂ =
      ∫ A : Fin m × Fin n → ℝ, maxAvgSubmatrix k₁ k₂ (Matrix.of fun i j ↦ A (i, j))
        ∂(Measure.pi fun _ ↦ gaussianReal 0 1) := by rfl

/-- Integrability of `maxAvgSubmatrix k₁ k₂` under the canonical $m \times n$ standard
Gaussian product measure for all $m, n, k_1, k_2 \in \mathbb{N}$. -/
theorem integrable_maxAvgSubmatrix_pi_gaussianReal (m n k₁ k₂ : ℕ) :
    Integrable (fun A : Fin m × Fin n → ℝ ↦ maxAvgSubmatrix k₁ k₂ (Matrix.of fun i j ↦ A (i, j)))
      (Measure.pi fun _ ↦ gaussianReal 0 1) :=
  ((integrable_sum_abs_pi_gaussianReal (Fin m × Fin n)).const_mul
    (((k₁ : ℝ) * (k₂ : ℝ))⁻¹)).mono'
    (continuous_maxAvgSubmatrix_of m n k₁ k₂).aestronglyMeasurable
    (ae_of_all _ fun A ↦ by rw [Real.norm_eq_abs]; exact abs_maxAvgSubmatrix_of_le m n k₁ k₂ A)

/-- Nonnegativity of `expectedMaxAvgSubmatrix m n k₁ k₂` for all $m, n, k_1, k_2 \in \mathbb{N}$. -/
theorem expectedMaxAvgSubmatrix_nonneg (m n k₁ k₂ : ℕ) :
    0 ≤ expectedMaxAvgSubmatrix m n k₁ k₂ := by
  rw [expectedMaxAvgSubmatrix_def]
  by_cases hk : 1 ≤ k₁ ∧ k₁ ≤ m ∧ 1 ≤ k₂ ∧ k₂ ≤ n
  · obtain ⟨⟨I₁, I₂⟩, hmem⟩ := powersetCard_product_nonempty hk.2.1 hk.2.2.2
    rcases Finset.mem_product.mp hmem with ⟨hI₁, hI₂⟩
    have hc₁ : I₁.card = k₁ := (Finset.mem_powersetCard.mp hI₁).2
    have hc₂ : I₂.card = k₂ := (Finset.mem_powersetCard.mp hI₂).2
    let μ : Measure (Fin m × Fin n → ℝ) := Measure.pi fun _ ↦ gaussianReal 0 1
    have hint_avg : Integrable
        (fun A : Fin m × Fin n → ℝ ↦ submatrixAvg I₁ I₂ (Matrix.of fun i j ↦ A (i, j))) μ := by
      simp_rw [submatrixAvg_def, Matrix.of_apply]
      exact (integrable_finsetSum I₁ fun i _ ↦ integrable_finsetSum I₂ fun j _ ↦
        integrable_eval_pi_gaussianReal (i, j)).const_mul _
    have hzero : ∫ A : Fin m × Fin n → ℝ,
        submatrixAvg I₁ I₂ (Matrix.of fun i j ↦ A (i, j)) ∂μ = 0 := by
      simp_rw [submatrixAvg_def, Matrix.of_apply]
      rw [integral_const_mul, integral_finsetSum I₁ fun i _ ↦
        integrable_finsetSum I₂ fun j _ ↦ integrable_eval_pi_gaussianReal (i, j)]
      rw [Finset.sum_eq_zero fun i _ ↦ ?_, mul_zero]
      rw [integral_finsetSum I₂ fun j _ ↦ integrable_eval_pi_gaussianReal (i, j)]
      exact Finset.sum_eq_zero fun j _ ↦ integral_eval_pi_gaussianReal (i, j)
    have hmono : ∫ A : Fin m × Fin n → ℝ,
        submatrixAvg I₁ I₂ (Matrix.of fun i j ↦ A (i, j)) ∂μ ≤
        ∫ A : Fin m × Fin n → ℝ, maxAvgSubmatrix k₁ k₂ (Matrix.of fun i j ↦ A (i, j)) ∂μ :=
      integral_mono hint_avg (integrable_maxAvgSubmatrix_pi_gaussianReal m n k₁ k₂)
        fun A ↦ submatrixAvg_le_maxAvgSubmatrix hk.1 hk.2.2.1 hc₁ hc₂ _
    rwa [hzero] at hmono
  · simp [maxAvgSubmatrix_eq_zero_of_not_bounds hk]

/-- Expected plain random dual functional under independent standard normal vectors
$h \in \mathbb{R}^m$ and $g \in \mathbb{R}^n$. -/
noncomputable def expectedPlainRandomDual (m n k₁ k₂ : ℕ) : ℝ :=
  ∫ p : (Fin m → ℝ) × (Fin n → ℝ), plainRandomDual k₁ k₂ p.1 p.2
    ∂((Measure.pi fun _ ↦ gaussianReal 0 1).prod (Measure.pi fun _ ↦ gaussianReal 0 1))

/-- Defining formula for `expectedPlainRandomDual`. -/
theorem expectedPlainRandomDual_def (m n k₁ k₂ : ℕ) :
    expectedPlainRandomDual m n k₁ k₂ =
      ∫ p : (Fin m → ℝ) × (Fin n → ℝ), plainRandomDual k₁ k₂ p.1 p.2
        ∂((Measure.pi fun _ ↦ gaussianReal 0 1).prod (Measure.pi fun _ ↦ gaussianReal 0 1)) := by
  rfl

/-- Integrability of `submatrixMaxLinear k` under the $m$-dimensional standard Gaussian product
measure for all $m, k \in \mathbb{N}$. -/
theorem integrable_submatrixMaxLinear_pi_gaussianReal (m k : ℕ) :
    Integrable (fun h : Fin m → ℝ ↦ submatrixMaxLinear k h)
      (Measure.pi fun _ ↦ gaussianReal 0 1) :=
  ((integrable_sum_abs_pi_gaussianReal (Fin m)).const_mul (1 / √(k : ℝ))).mono'
    (continuous_submatrixMaxLinear m k).aestronglyMeasurable
    (ae_of_all _ fun h ↦ by rw [Real.norm_eq_abs]; exact abs_submatrixMaxLinear_le k h)

private lemma continuous_plainRandomDual (m n k₁ k₂ : ℕ) :
    Continuous (fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦ plainRandomDual k₁ k₂ p.1 p.2) := by
  by_cases hk : 1 ≤ k₁ ∧ k₁ ≤ m ∧ 1 ≤ k₂ ∧ k₂ ≤ n
  · have heq : (fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦ plainRandomDual k₁ k₂ p.1 p.2) =
        fun p ↦ (1 / √((k₁ : ℝ) * (k₂ : ℝ))) *
          (submatrixMaxLinear k₁ p.1 + submatrixMaxLinear k₂ p.2) :=
      funext fun p ↦ plainRandomDual_eq_add hk.1 hk.2.1 hk.2.2.1 hk.2.2.2 p.1 p.2
    rw [heq]
    exact continuous_const.mul (((continuous_submatrixMaxLinear m k₁).comp continuous_fst).add
      ((continuous_submatrixMaxLinear n k₂).comp continuous_snd))
  · have heq : (fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦ plainRandomDual k₁ k₂ p.1 p.2) = fun _ ↦ 0 :=
      funext fun p ↦ plainRandomDual_eq_zero_of_not_bounds hk p.1 p.2
    rw [heq]; exact continuous_const

/-- Integrability of `plainRandomDual k₁ k₂` under the product of standard Gaussian measures on
$\mathbb{R}^m \times \mathbb{R}^n$ for all $m, n, k_1, k_2 \in \mathbb{N}$. -/
theorem integrable_plainRandomDual_prod_pi_gaussianReal (m n k₁ k₂ : ℕ) :
    Integrable (fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦ plainRandomDual k₁ k₂ p.1 p.2)
      ((Measure.pi fun _ ↦ gaussianReal 0 1).prod (Measure.pi fun _ ↦ gaussianReal 0 1)) := by
  by_cases hk : 1 ≤ k₁ ∧ k₁ ≤ m ∧ 1 ≤ k₂ ∧ k₂ ≤ n
  · have heq : (fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦ plainRandomDual k₁ k₂ p.1 p.2) =
        fun p ↦ (1 / √((k₁ : ℝ) * (k₂ : ℝ))) *
          (submatrixMaxLinear k₁ p.1 + submatrixMaxLinear k₂ p.2) :=
      funext fun p ↦ plainRandomDual_eq_add hk.1 hk.2.1 hk.2.2.1 hk.2.2.2 p.1 p.2
    rw [heq]
    have h1 := (integrable_submatrixMaxLinear_pi_gaussianReal m k₁).comp_fst
      (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)
    have h2 := (integrable_submatrixMaxLinear_pi_gaussianReal n k₂).comp_snd
      (Measure.pi fun _ : Fin m ↦ gaussianReal 0 1)
    exact (h1.add h2).const_mul _
  · simp [plainRandomDual_eq_zero_of_not_bounds hk]

/-- Decoupling of `expectedPlainRandomDual m n k₁ k₂` into the sum of row and column expectations
of `submatrixMaxLinear` when $1 \le k_1 \le m$ and $1 \le k_2 \le n$. -/
theorem expectedPlainRandomDual_eq_add {m n k₁ k₂ : ℕ}
    (hk₁ : 1 ≤ k₁) (hk₁m : k₁ ≤ m) (hk₂ : 1 ≤ k₂) (hk₂n : k₂ ≤ n) :
    expectedPlainRandomDual m n k₁ k₂ =
      (1 / √((k₁ : ℝ) * (k₂ : ℝ))) *
        ((∫ h : Fin m → ℝ, submatrixMaxLinear k₁ h ∂(Measure.pi fun _ ↦ gaussianReal 0 1)) +
          (∫ g : Fin n → ℝ, submatrixMaxLinear k₂ g ∂(Measure.pi fun _ ↦ gaussianReal 0 1))) := by
  let μ₁ : Measure (Fin m → ℝ) := Measure.pi fun _ ↦ gaussianReal 0 1
  let μ₂ : Measure (Fin n → ℝ) := Measure.pi fun _ ↦ gaussianReal 0 1
  have h1 : Integrable (fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦ submatrixMaxLinear k₁ p.1)
      (μ₁.prod μ₂) := (integrable_submatrixMaxLinear_pi_gaussianReal m k₁).comp_fst μ₂
  have h2 : Integrable (fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦ submatrixMaxLinear k₂ p.2)
      (μ₁.prod μ₂) := (integrable_submatrixMaxLinear_pi_gaussianReal n k₂).comp_snd μ₁
  rw [expectedPlainRandomDual_def]
  simp_rw [plainRandomDual_eq_add hk₁ hk₁m hk₂ hk₂n]
  rw [integral_const_mul, integral_add h1 h2, integral_prod _ h1, integral_prod_symm _ h2]
  simp [μ₁, μ₂]

private lemma aemeasurable_and_map_eq_pi_gaussianReal {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] [Nonempty ι] {P : Measure Ω} {f : ι → Ω → ℝ}
    (hf_indep : iIndepFun f P) (hf_std : ∀ i : ι, P.map (f i) = gaussianReal 0 1) :
    AEMeasurable (fun ω i ↦ f i ω) P ∧
      P.map (fun ω i ↦ f i ω) = Measure.pi fun _ : ι ↦ gaussianReal 0 1 := by
  have hP_ne : P ≠ 0 := by
    intro h0
    let i₀ : ι := Classical.arbitrary ι
    have hm := hf_std i₀
    rw [h0, Measure.map_zero] at hm
    have hu := congr_arg (fun μ : Measure ℝ ↦ μ Set.univ) hm
    simp at hu
  have hf_ae (i : ι) : AEMeasurable (f i) P := by
    by_contra hnot
    have hdir := Measure.map_of_not_aemeasurable_of_ne_zero hnot hP_ne
    rw [hf_std i] at hdir
    let x₀ : ℝ := Classical.ofNonempty
    have hs := congr_arg (fun μ : Measure ℝ ↦ μ {x₀}) hdir
    have hatom : NullSingletonClass (gaussianReal 0 1) :=
      nullSingletonClass_gaussianReal one_ne_zero
    rw [measure_singleton, Measure.dirac_apply_of_mem (Set.mem_singleton x₀)] at hs
    exact one_ne_zero hs.symm
  let i₀ : ι := Classical.arbitrary ι
  have hP : IsProbabilityMeasure P := ⟨by
    have hu := congr_arg (fun μ : Measure ℝ ↦ μ Set.univ) (hf_std i₀)
    rwa [Measure.map_apply_of_aemeasurable (hf_ae i₀) MeasurableSet.univ, Set.preimage_univ,
      measure_univ (μ := gaussianReal 0 1)] at hu⟩
  refine ⟨AEMeasurable.of_eval hf_ae, ?_⟩
  rw [hf_indep.map_fun_eq_pi_map hf_ae]
  simp_rw [hf_std]

/-- Law invariance for the random primal: for any measurable space $(\Omega, P)$ and random matrix
$A : \Omega \to \mathrm{Matrix}\,(\mathrm{Fin}\,m)\,(\mathrm{Fin}\,n)\,\mathbb{R}$ with mutually
independent standard normal entries, $\int \mathrm{maxAvgSubmatrix}\,k_1\,k_2\,(A(\omega))\,dP$
equals `expectedMaxAvgSubmatrix m n k₁ k₂`. -/
theorem integral_maxAvgSubmatrix_eq_expectedMaxAvgSubmatrix {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {m n : ℕ} (k₁ k₂ : ℕ) {A : Ω → Matrix (Fin m) (Fin n) ℝ}
    (hA_indep : iIndepFun (fun p : Fin m × Fin n ↦ fun ω ↦ A ω p.1 p.2) P)
    (hA_std : ∀ (i : Fin m) (j : Fin n), P.map (fun ω ↦ A ω i j) = gaussianReal 0 1) :
    ∫ ω, maxAvgSubmatrix k₁ k₂ (A ω) ∂P = expectedMaxAvgSubmatrix m n k₁ k₂ := by
  by_cases hmn : m = 0 ∨ n = 0
  · have hnot : ¬ (1 ≤ k₁ ∧ k₁ ≤ m ∧ 1 ≤ k₂ ∧ k₂ ≤ n) := by rcases hmn with rfl | rfl <;> omega
    rw [expectedMaxAvgSubmatrix_def]
    simp [maxAvgSubmatrix_eq_zero_of_not_bounds hnot]
  · have hm : 0 < m := by omega
    have hn : 0 < n := by omega
    have : Nonempty (Fin m × Fin n) := ⟨(⟨0, hm⟩, ⟨0, hn⟩)⟩
    obtain ⟨hae, hmap⟩ := aemeasurable_and_map_eq_pi_gaussianReal hA_indep (fun p ↦ hA_std p.1 p.2)
    rw [expectedMaxAvgSubmatrix_def, ← hmap,
      integral_map hae (continuous_maxAvgSubmatrix_of m n k₁ k₂).aestronglyMeasurable]
    rfl

/-- Law invariance for the plain random dual: for any measurable space $(\Omega', P')$ and mutually
independent standard normal families $h : \Omega' \to \mathrm{Fin}\,m \to \mathbb{R}$ and
$g : \Omega' \to \mathrm{Fin}\,n \to \mathbb{R}$, $\int \mathrm{plainRandomDual}\,k_1\,k_2\,
(h(\omega'))\,(g(\omega'))\,dP'$ equals `expectedPlainRandomDual m n k₁ k₂`. -/
theorem integral_plainRandomDual_eq_expectedPlainRandomDual {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} {m n : ℕ} (k₁ k₂ : ℕ) {h : Ω' → Fin m → ℝ} {g : Ω' → Fin n → ℝ}
    (hhg_indep : iIndepFun (Sum.elim (fun i ω' ↦ h ω' i) (fun j ω' ↦ g ω' j)) P')
    (hh_std : ∀ i : Fin m, P'.map (fun ω' ↦ h ω' i) = gaussianReal 0 1)
    (hg_std : ∀ j : Fin n, P'.map (fun ω' ↦ g ω' j) = gaussianReal 0 1) :
    ∫ ω', plainRandomDual k₁ k₂ (h ω') (g ω') ∂P' = expectedPlainRandomDual m n k₁ k₂ := by
  by_cases hmn : m = 0 ∨ n = 0
  · have hnot : ¬ (1 ≤ k₁ ∧ k₁ ≤ m ∧ 1 ≤ k₂ ∧ k₂ ≤ n) := by rcases hmn with rfl | rfl <;> omega
    rw [expectedPlainRandomDual_def]
    simp [plainRandomDual_eq_zero_of_not_bounds hnot]
  · have hm : 0 < m := by omega
    have : Nonempty (Fin m ⊕ Fin n) := ⟨Sum.inl ⟨0, hm⟩⟩
    obtain ⟨hae, hmap⟩ := aemeasurable_and_map_eq_pi_gaussianReal hhg_indep
      (fun s ↦ Sum.casesOn s hh_std hg_std)
    let e := MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin m ⊕ Fin n ↦ ℝ)
    have hmp := (measurePreserving_sumPiEquivProdPi_symm
      (fun _ : Fin m ⊕ Fin n ↦ gaussianReal 0 1)).symm e.symm
    have hcont : Continuous (fun z : Fin m ⊕ Fin n → ℝ ↦
        plainRandomDual k₁ k₂ (fun i ↦ z (Sum.inl i)) (fun j ↦ z (Sum.inr j))) :=
      Continuous.comp (g := fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦ plainRandomDual k₁ k₂ p.1 p.2)
        (f := fun z : Fin m ⊕ Fin n → ℝ ↦ (fun i ↦ z (Sum.inl i), fun j ↦ z (Sum.inr j)))
        (continuous_plainRandomDual m n k₁ k₂)
        ((continuous_pi fun i ↦ continuous_apply (Sum.inl i)).prodMk
          (continuous_pi fun j ↦ continuous_apply (Sum.inr j)))
    rw [expectedPlainRandomDual_def,
      ← hmp.integral_comp' (fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦ plainRandomDual k₁ k₂ p.1 p.2)]
    change ∫ ω', plainRandomDual k₁ k₂ (h ω') (g ω') ∂P' =
      ∫ z : Fin m ⊕ Fin n → ℝ, plainRandomDual k₁ k₂ (fun i ↦ z (Sum.inl i))
        (fun j ↦ z (Sum.inr j)) ∂(Measure.pi fun _ ↦ gaussianReal 0 1)
    rw [← hmap, integral_map hae hcont.aestronglyMeasurable]
    rfl

/-! ### 2. Gaussian Comparison Processes and Covariance Identities -/

/-- Centered primal Gaussian process $\mathcal{G}(x, y) = y^\top A x + g_0$ on the canonical space
$(\mathrm{Fin}\,m \times \mathrm{Fin}\,n \oplus \mathrm{Unit}) \to \mathbb{R}$. -/
def primalGaussianProc {m n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m))
    (ω : (Fin m × Fin n ⊕ Unit) → ℝ) : ℝ :=
  (∑ p : Fin m × Fin n, (y p.1 * x p.2) * ω (Sum.inl p)) + ω (Sum.inr ())

/-- Defining formula for `primalGaussianProc`. -/
theorem primalGaussianProc_def {m n : ℕ} (x : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin m)) (ω : (Fin m × Fin n ⊕ Unit) → ℝ) :
    primalGaussianProc x y ω =
      (∑ p : Fin m × Fin n, (y p.1 * x p.2) * ω (Sum.inl p)) + ω (Sum.inr ()) := by rfl

/-- Centered dual Gaussian process $\mathcal{G}_u(x, y) = h^\top y + g^\top x$ on the canonical
space $(\mathrm{Fin}\,m \oplus \mathrm{Fin}\,n) \to \mathbb{R}$. -/
def dualGaussianProc {m n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m))
    (ω : (Fin m ⊕ Fin n) → ℝ) : ℝ :=
  (∑ i : Fin m, y i * ω (Sum.inl i)) + (∑ j : Fin n, x j * ω (Sum.inr j))

/-- Defining formula for `dualGaussianProc`. -/
theorem dualGaussianProc_def {m n : ℕ} (x : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin m)) (ω : (Fin m ⊕ Fin n) → ℝ) :
    dualGaussianProc x y ω =
      (∑ i : Fin m, y i * ω (Sum.inl i)) + (∑ j : Fin n, x j * ω (Sum.inr j)) := by rfl

private def primalCoeff {m n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    (Fin m × Fin n ⊕ Unit) → ℝ
  | Sum.inl p => y p.1 * x p.2
  | Sum.inr () => 1

private def dualCoeff {m n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    (Fin m ⊕ Fin n) → ℝ
  | Sum.inl i => y i
  | Sum.inr j => x j

private lemma primalGaussianProc_eq_sum {m n : ℕ} (x : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin m)) (ω : (Fin m × Fin n ⊕ Unit) → ℝ) :
    primalGaussianProc x y ω =
      ∑ s : Fin m × Fin n ⊕ Unit, primalCoeff x y s * ω s := by
  rw [Fintype.sum_sum_type, Fintype.sum_unique (fun u : Unit ↦ primalCoeff x y (Sum.inr u) *
    ω (Sum.inr u))]
  simp [primalGaussianProc_def, primalCoeff]

private lemma dualGaussianProc_eq_sum {m n : ℕ} (x : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin m)) (ω : (Fin m ⊕ Fin n) → ℝ) :
    dualGaussianProc x y ω = ∑ s : Fin m ⊕ Fin n, dualCoeff x y s * ω s := by
  rw [Fintype.sum_sum_type]; simp [dualGaussianProc_def, dualCoeff]

private lemma sum_mul_primalCoeff {m n : ℕ} (x₁ x₂ : EuclideanSpace ℝ (Fin n))
    (y₁ y₂ : EuclideanSpace ℝ (Fin m)) :
    (∑ s : Fin m × Fin n ⊕ Unit, primalCoeff x₁ y₁ s * primalCoeff x₂ y₂ s) =
      ⟪y₁, y₂⟫_ℝ * ⟪x₁, x₂⟫_ℝ + 1 := by
  rw [Fintype.sum_sum_type, Fintype.sum_unique (fun u : Unit ↦
    primalCoeff x₁ y₁ (Sum.inr u) * primalCoeff x₂ y₂ (Sum.inr u))]
  simp only [primalCoeff, mul_one]
  congr 1
  rw [Fintype.sum_prod_type, PiLp.inner_apply, PiLp.inner_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by simp only [RCLike.inner_apply, conj_trivial]; ring

private lemma sum_mul_dualCoeff {m n : ℕ} (x₁ x₂ : EuclideanSpace ℝ (Fin n))
    (y₁ y₂ : EuclideanSpace ℝ (Fin m)) :
    (∑ s : Fin m ⊕ Fin n, dualCoeff x₁ y₁ s * dualCoeff x₂ y₂ s) =
      ⟪y₁, y₂⟫_ℝ + ⟪x₁, x₂⟫_ℝ := by
  rw [Fintype.sum_sum_type]
  simp only [dualCoeff, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private lemma integral_mul_linear_pi_gaussianReal {ι : Type*} [Fintype ι] (u v : ι → ℝ) :
    ∫ ω : ι → ℝ, (∑ a : ι, u a * ω a) * (∑ b : ι, v b * ω b)
      ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1) = ∑ a : ι, u a * v a := by
  classical
  let μ : Measure (ι → ℝ) := Measure.pi fun _ : ι ↦ gaussianReal 0 1
  have hmem (a : ι) : MemLp (fun ω : ι → ℝ ↦ ω a) 2 μ :=
    (memLp_id_gaussianReal' 2 (by simp)).comp_measurePreserving
      (measurePreserving_eval (fun _ : ι ↦ gaussianReal 0 1) a)
  have hint (a b : ι) : Integrable (fun ω : ι → ℝ ↦ (u a * v b) * (ω a * ω b)) μ :=
    ((hmem a).integrable_mul (hmem b)).const_mul (u a * v b)
  have hpair (a b : ι) : ∫ ω : ι → ℝ, ω a * ω b ∂μ = if a = b then 1 else 0 := by
    by_cases hab : a = b
    · subst hab; simp only [↓reduceIte, ← sq]
      have him := integral_map (μ := μ) (φ := Function.eval a) (f := fun z : ℝ ↦ z ^ 2)
        (measurable_pi_apply a).aemeasurable (continuous_pow 2).aestronglyMeasurable
      rw [(measurePreserving_eval (fun _ : ι ↦ gaussianReal 0 1) a).map_eq,
        TauCeti.Probability.integral_sq_gaussianReal] at him
      simpa using him.symm
    · simp only [hab, ↓reduceIte]
      have hind : cov[fun ω : ι → ℝ ↦ ω a, fun ω : ι → ℝ ↦ ω b; μ] = 0 := by
        have hpi := iIndepFun_pi (μ := fun _ : ι ↦ gaussianReal 0 1)
          (X := fun _ : ι ↦ (id : ℝ → ℝ)) (fun _ ↦ aemeasurable_id)
        exact (hpi.indepFun hab).covariance_eq_zero (hmem a) (hmem b)
      rw [covariance_eq_sub (hmem a) (hmem b)] at hind
      have ha0 : μ[fun ω : ι → ℝ ↦ ω a] = 0 := integral_eval_pi_gaussianReal a
      have hb0 : μ[fun ω : ι → ℝ ↦ ω b] = 0 := integral_eval_pi_gaussianReal b
      rw [ha0, hb0, zero_mul, sub_zero] at hind
      exact hind
  have hexpand : (fun ω : ι → ℝ ↦ (∑ a : ι, u a * ω a) * (∑ b : ι, v b * ω b)) =
      fun ω ↦ ∑ a : ι, ∑ b : ι, (u a * v b) * (ω a * ω b) := by
    ext ω; rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ ↦ by ring
  rw [hexpand, integral_finsetSum Finset.univ fun a _ ↦
    integrable_finsetSum Finset.univ fun b _ ↦ hint a b]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun b _ ↦ hint a b]
  simp_rw [integral_const_mul, hpair a]
  rw [Finset.sum_eq_single a (fun b _ hba ↦ by simp [Ne.symm hba])
    (fun hm ↦ absurd (Finset.mem_univ a) hm)]
  simp

/-- Second-moment identity for `primalGaussianProc`:
$\mathbb{E}[\mathcal{G}(x_1, y_1)\,\mathcal{G}(x_2, y_2)] =
\langle y_1, y_2 \rangle_{\mathbb{R}} \langle x_1, x_2 \rangle_{\mathbb{R}} + 1$. -/
theorem integral_mul_primalGaussianProc {m n : ℕ} (x₁ x₂ : EuclideanSpace ℝ (Fin n))
    (y₁ y₂ : EuclideanSpace ℝ (Fin m)) :
    ∫ ω, primalGaussianProc x₁ y₁ ω * primalGaussianProc x₂ y₂ ω
      ∂(Measure.pi fun _ ↦ gaussianReal 0 1) = ⟪y₁, y₂⟫_ℝ * ⟪x₁, x₂⟫_ℝ + 1 := by
  simp_rw [primalGaussianProc_eq_sum]
  rw [integral_mul_linear_pi_gaussianReal, sum_mul_primalCoeff]

/-- Second-moment identity for `dualGaussianProc`:
$\mathbb{E}[\mathcal{G}_u(x_1, y_1)\,\mathcal{G}_u(x_2, y_2)] =
\langle y_1, y_2 \rangle_{\mathbb{R}} + \langle x_1, x_2 \rangle_{\mathbb{R}}$. -/
theorem integral_mul_dualGaussianProc {m n : ℕ} (x₁ x₂ : EuclideanSpace ℝ (Fin n))
    (y₁ y₂ : EuclideanSpace ℝ (Fin m)) :
    ∫ ω, dualGaussianProc x₁ y₁ ω * dualGaussianProc x₂ y₂ ω
      ∂(Measure.pi fun _ ↦ gaussianReal 0 1) = ⟪y₁, y₂⟫_ℝ + ⟪x₁, x₂⟫_ℝ := by
  simp_rw [dualGaussianProc_eq_sum]
  rw [integral_mul_linear_pi_gaussianReal, sum_mul_dualCoeff]

/-- Exact covariance difference factorization between `primalGaussianProc` and `dualGaussianProc`:
$(1 - \langle y_1, y_2 \rangle_{\mathbb{R}})(1 - \langle x_1, x_2 \rangle_{\mathbb{R}})$. -/
theorem integral_mul_primalGaussianProc_sub_dualGaussianProc {m n : ℕ}
    (x₁ x₂ : EuclideanSpace ℝ (Fin n)) (y₁ y₂ : EuclideanSpace ℝ (Fin m)) :
    (∫ ω, primalGaussianProc x₁ y₁ ω * primalGaussianProc x₂ y₂ ω
        ∂(Measure.pi fun _ ↦ gaussianReal 0 1)) -
      (∫ ω, dualGaussianProc x₁ y₁ ω * dualGaussianProc x₂ y₂ ω
        ∂(Measure.pi fun _ ↦ gaussianReal 0 1)) =
      (1 - ⟪y₁, y₂⟫_ℝ) * (1 - ⟪x₁, x₂⟫_ℝ) := by
  rw [integral_mul_primalGaussianProc, integral_mul_dualGaussianProc]; ring

/-- Nonnegativity of the covariance difference on the unit Euclidean balls
$\|x_1\|, \|x_2\|, \|y_1\|, \|y_2\| \le 1$. -/
theorem integral_mul_primalGaussianProc_sub_dualGaussianProc_nonneg {m n : ℕ}
    {x₁ x₂ : EuclideanSpace ℝ (Fin n)} {y₁ y₂ : EuclideanSpace ℝ (Fin m)}
    (hx₁ : ‖x₁‖ ≤ 1) (hx₂ : ‖x₂‖ ≤ 1) (hy₁ : ‖y₁‖ ≤ 1) (hy₂ : ‖y₂‖ ≤ 1) :
    0 ≤ (∫ ω, primalGaussianProc x₁ y₁ ω * primalGaussianProc x₂ y₂ ω
          ∂(Measure.pi fun _ ↦ gaussianReal 0 1)) -
        (∫ ω, dualGaussianProc x₁ y₁ ω * dualGaussianProc x₂ y₂ ω
          ∂(Measure.pi fun _ ↦ gaussianReal 0 1)) := by
  rw [integral_mul_primalGaussianProc_sub_dualGaussianProc]
  have hiy : ⟪y₁, y₂⟫_ℝ ≤ 1 :=
    (real_inner_le_norm y₁ y₂).trans (by nlinarith [norm_nonneg y₁, norm_nonneg y₂])
  have hix : ⟪x₁, x₂⟫_ℝ ≤ 1 :=
    (real_inner_le_norm x₁ x₂).trans (by nlinarith [norm_nonneg x₁, norm_nonneg x₂])
  exact mul_nonneg (sub_nonneg.mpr hiy) (sub_nonneg.mpr hix)

/-- Vanishing of the covariance difference on the diagonal whenever $\|x\| = 1$ or $\|y\| = 1$. -/
theorem integral_mul_primalGaussianProc_sub_dualGaussianProc_self_eq_zero {m n : ℕ}
    {x : EuclideanSpace ℝ (Fin n)} {y : EuclideanSpace ℝ (Fin m)} (hxy : ‖x‖ = 1 ∨ ‖y‖ = 1) :
    (∫ ω, primalGaussianProc x y ω * primalGaussianProc x y ω
        ∂(Measure.pi fun _ ↦ gaussianReal 0 1)) -
      (∫ ω, dualGaussianProc x y ω * dualGaussianProc x y ω
        ∂(Measure.pi fun _ ↦ gaussianReal 0 1)) = 0 := by
  rw [integral_mul_primalGaussianProc_sub_dualGaussianProc,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  rcases hxy with hx | hy
  · rw [hx, one_pow, sub_self, mul_zero]
  · rw [hy, one_pow, sub_self, zero_mul]

/-! ### 3. Finite-Dimensional Exponential and Linear Slepian Comparisons -/

private lemma hasGaussianLaw_linear_pi_local {I ι : Type*} [Finite I] [Fintype ι]
    (M : I → ι → ℝ) :
    HasGaussianLaw (fun ω : ι → ℝ ↦ fun i : I ↦ ∑ a : ι, M i a * ω a)
      (Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
  let μ₀ : Measure (ι → ℝ) := Measure.pi fun _ : ι ↦ gaussianReal 0 1
  have hcoord (a : ι) : HasGaussianLaw (fun ω : ι → ℝ ↦ ω a) μ₀ := by
    refine ⟨(measurable_pi_apply a).aemeasurable, ?_⟩
    change IsGaussian (μ₀.map (Function.eval a))
    rw [(measurePreserving_eval (fun _ : ι ↦ gaussianReal 0 1) a).map_eq]; infer_instance
  let L : (ι → ℝ) →L[ℝ] (I → ℝ) :=
    { toFun ω i := ∑ a : ι, M i a * ω a
      map_add' _ _ := by ext i; simp [mul_add, Finset.sum_add_distrib]
      map_smul' _ _ := by ext i; simp [Finset.mul_sum, mul_left_comm]
      cont := continuous_pi fun i ↦ continuous_finsetSum Finset.univ fun a _ ↦
        continuous_const.mul (continuous_apply a) }
  exact ((iIndepFun_pi (μ := fun _ : ι ↦ gaussianReal 0 1) (X := fun _ : ι ↦ (id : ℝ → ℝ))
    (fun _ ↦ aemeasurable_id)).hasGaussianLaw hcoord).map_of_measurable L L.continuous.measurable

private lemma sup'_subtype_eq {α : Type*} (S : Finset α) (hne : S.Nonempty) (f : α → ℝ) :
    have : Nonempty {x // x ∈ S} := hne.to_subtype
    Finset.univ.sup' Finset.univ_nonempty (fun q : {x // x ∈ S} ↦ f q.1) = S.sup' hne f := by
  intro _
  exact le_antisymm
    (Finset.sup'_le _ _ fun q _ ↦ Finset.le_sup' f q.2)
    (Finset.sup'_le _ _ fun x hx ↦
      Finset.le_sup' (fun q : {y // y ∈ S} ↦ f q.1) (Finset.mem_univ ⟨x, hx⟩))

private lemma sup'_primalGaussianProc_eq {m n k₁ k₂ : ℕ}
    (hk₁ : 1 ≤ k₁) (hk₁m : k₁ ≤ m) (hk₂ : 1 ≤ k₂) (hk₂n : k₂ ≤ n)
    (ω : (Fin m × Fin n ⊕ Unit) → ℝ) :
    let P := (Finset.univ : Finset (Fin m)).powersetCard k₁ ×ˢ
      (Finset.univ : Finset (Fin n)).powersetCard k₂
    have : Nonempty {p // p ∈ P} := (powersetCard_product_nonempty hk₁m hk₂n).to_subtype
    Finset.univ.sup' Finset.univ_nonempty
        (fun q : {p // p ∈ P} ↦ primalGaussianProc
          (submatrixIndicatorVec k₂ q.1.2) (submatrixIndicatorVec k₁ q.1.1) ω) =
      √((k₁ : ℝ) * (k₂ : ℝ)) *
        maxAvgSubmatrix k₁ k₂ (Matrix.of fun i j ↦ ω (Sum.inl (i, j))) + ω (Sum.inr ()) := by
  intro P _
  have hne := powersetCard_product_nonempty hk₁m hk₂n
  have hterm (I₁ : Finset (Fin m)) (I₂ : Finset (Fin n)) :
      primalGaussianProc (submatrixIndicatorVec k₂ I₂) (submatrixIndicatorVec k₁ I₁) ω =
        (1 / √((k₁ : ℝ) * (k₂ : ℝ))) *
          (∑ i ∈ I₁, ∑ j ∈ I₂, ω (Sum.inl (i, j))) + ω (Sum.inr ()) := by
    rw [primalGaussianProc_def, Fintype.sum_prod_type, Real.sqrt_mul (Nat.cast_nonneg k₁)]
    congr 1
    have hrow (i : Fin m) :
        (∑ j : Fin n, (submatrixIndicatorVec k₁ I₁ i * submatrixIndicatorVec k₂ I₂ j) *
            ω (Sum.inl (i, j))) =
          submatrixIndicatorVec k₁ I₁ i * ((1 / √(k₂ : ℝ)) * ∑ j ∈ I₂, ω (Sum.inl (i, j))) := by
      simp only [submatrixIndicatorVec_apply, ite_mul, zero_mul, mul_ite, mul_zero]
      by_cases hi : i ∈ I₁
      · simp only [hi, ↓reduceIte, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
          Finset.univ_inter, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      · simp [hi]
    simp_rw [hrow, submatrixIndicatorVec_apply, ite_mul, zero_mul, ← Finset.sum_filter,
      Finset.filter_mem_eq_inter, Finset.univ_inter, ← Finset.mul_sum, ← mul_assoc,
      one_div_mul_one_div]
  simp_rw [hterm]
  rw [sup'_subtype_eq P hne
    (fun p ↦ (1 / √((k₁ : ℝ) * (k₂ : ℝ))) * (∑ i ∈ p.1, ∑ j ∈ p.2, ω (Sum.inl (i, j))) +
      ω (Sum.inr ()))]
  have hprod_pos : (0 : ℝ) < (k₁ : ℝ) * (k₂ : ℝ) :=
    mul_pos (Nat.cast_pos.mpr hk₁) (Nat.cast_pos.mpr hk₂)
  have hsqrt_ne : √((k₁ : ℝ) * (k₂ : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr hprod_pos).ne'
  have hscale : √((k₁ : ℝ) * (k₂ : ℝ)) * ((k₁ : ℝ) * (k₂ : ℝ))⁻¹ =
      1 / √((k₁ : ℝ) * (k₂ : ℝ)) := by
    field_simp; exact Real.sq_sqrt hprod_pos.le
  rw [maxAvgSubmatrix_eq_sup' hk₁m hk₂n, ← mul_assoc, hscale]
  simp only [Matrix.of_apply]
  have ha : 0 ≤ 1 / √((k₁ : ℝ) * (k₂ : ℝ)) := by positivity
  refine le_antisymm (Finset.sup'_le _ _ fun p hp ↦ ?_) ?_
  · have hsup := mul_le_mul_of_nonneg_left
      (Finset.le_sup' (fun r : Finset (Fin m) × Finset (Fin n) ↦
        ∑ i ∈ r.1, ∑ j ∈ r.2, ω (Sum.inl (i, j))) hp) ha
    linarith
  obtain ⟨p₀, hp₀, hmax⟩ := P.exists_max_image
    (fun r ↦ ∑ i ∈ r.1, ∑ j ∈ r.2, ω (Sum.inl (i, j))) hne
  rw [le_antisymm (Finset.sup'_le _ _ hmax)
    (Finset.le_sup' (fun r : Finset (Fin m) × Finset (Fin n) ↦
      ∑ i ∈ r.1, ∑ j ∈ r.2, ω (Sum.inl (i, j))) hp₀)]
  exact Finset.le_sup'
    (fun r : Finset (Fin m) × Finset (Fin n) ↦
      (1 / √((k₁ : ℝ) * (k₂ : ℝ))) * (∑ i ∈ r.1, ∑ j ∈ r.2, ω (Sum.inl (i, j))) + ω (Sum.inr ()))
    hp₀

private lemma sup'_dualGaussianProc_eq {m n k₁ k₂ : ℕ}
    (hk₁ : 1 ≤ k₁) (hk₁m : k₁ ≤ m) (hk₂ : 1 ≤ k₂) (hk₂n : k₂ ≤ n)
    (ω : (Fin m ⊕ Fin n) → ℝ) :
    let P := (Finset.univ : Finset (Fin m)).powersetCard k₁ ×ˢ
      (Finset.univ : Finset (Fin n)).powersetCard k₂
    have : Nonempty {p // p ∈ P} := (powersetCard_product_nonempty hk₁m hk₂n).to_subtype
    Finset.univ.sup' Finset.univ_nonempty
        (fun q : {p // p ∈ P} ↦ dualGaussianProc
          (submatrixIndicatorVec k₂ q.1.2) (submatrixIndicatorVec k₁ q.1.1) ω) =
      submatrixMaxLinear k₁ (fun i ↦ ω (Sum.inl i)) +
        submatrixMaxLinear k₂ (fun j ↦ ω (Sum.inr j)) := by
  intro P _
  have hne := powersetCard_product_nonempty hk₁m hk₂n
  have hlin {d : ℕ} (k : ℕ) (S : Finset (Fin d)) (v : Fin d → ℝ) :
      (∑ i : Fin d, submatrixIndicatorVec k S i * v i) = (1 / √(k : ℝ)) * ∑ i ∈ S, v i := by
    simp only [submatrixIndicatorVec_apply, ite_mul, zero_mul]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.mul_sum]
  have hterm (I₁ : Finset (Fin m)) (I₂ : Finset (Fin n)) :
      dualGaussianProc (submatrixIndicatorVec k₂ I₂) (submatrixIndicatorVec k₁ I₁) ω =
        (1 / √(k₁ : ℝ)) * (∑ i ∈ I₁, ω (Sum.inl i)) +
          (1 / √(k₂ : ℝ)) * (∑ j ∈ I₂, ω (Sum.inr j)) := by
    rw [dualGaussianProc_def, hlin, hlin]
  simp_rw [hterm]
  rw [sup'_subtype_eq P hne (fun p ↦ (1 / √(k₁ : ℝ)) * (∑ i ∈ p.1, ω (Sum.inl i)) +
      (1 / √(k₂ : ℝ)) * (∑ j ∈ p.2, ω (Sum.inr j))),
    submatrixMaxLinear_eq_sup'_powersetCard hk₁ hk₁m,
    submatrixMaxLinear_eq_sup'_powersetCard hk₂ hk₂n]
  let P₁ := (Finset.univ : Finset (Fin m)).powersetCard k₁
  let P₂ := (Finset.univ : Finset (Fin n)).powersetCard k₂
  have hne₁ : P₁.Nonempty := Finset.powersetCard_nonempty.mpr (by simpa using hk₁m)
  have hne₂ : P₂.Nonempty := Finset.powersetCard_nonempty.mpr (by simpa using hk₂n)
  refine le_antisymm (Finset.sup'_le _ _ fun p hp ↦ ?_) ?_
  · rcases Finset.mem_product.mp hp with ⟨hp₁, hp₂⟩
    exact add_le_add
      (mul_le_mul_of_nonneg_left
        (Finset.le_sup' (fun S : Finset (Fin m) ↦ ∑ i ∈ S, ω (Sum.inl i)) hp₁) (by positivity))
      (mul_le_mul_of_nonneg_left
        (Finset.le_sup' (fun T : Finset (Fin n) ↦ ∑ j ∈ T, ω (Sum.inr j)) hp₂) (by positivity))
  · obtain ⟨I₁, hI₁, hmax₁⟩ := P₁.exists_max_image (fun S ↦ ∑ i ∈ S, ω (Sum.inl i)) hne₁
    obtain ⟨I₂, hI₂, hmax₂⟩ := P₂.exists_max_image (fun T ↦ ∑ j ∈ T, ω (Sum.inr j)) hne₂
    rw [le_antisymm (Finset.sup'_le _ _ hmax₁)
        (Finset.le_sup' (fun S : Finset (Fin m) ↦ ∑ i ∈ S, ω (Sum.inl i)) hI₁),
      le_antisymm (Finset.sup'_le _ _ hmax₂)
        (Finset.le_sup' (fun T : Finset (Fin n) ↦ ∑ j ∈ T, ω (Sum.inr j)) hI₂)]
    have hmem_prod : (I₁, I₂) ∈ P := Finset.mem_product.mpr ⟨hI₁, hI₂⟩
    exact Finset.le_sup'
      (fun p : Finset (Fin m) × Finset (Fin n) ↦
        (1 / √(k₁ : ℝ)) * (∑ i ∈ p.1, ω (Sum.inl i)) +
          (1 / √(k₂ : ℝ)) * (∑ j ∈ p.2, ω (Sum.inr j)))
      hmem_prod

private lemma slepian_cov_bounds_on_powersetCard {m n k₁ k₂ : ℕ}
    (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂)
    (q₁ q₂ : {p // p ∈ (Finset.univ : Finset (Fin m)).powersetCard k₁ ×ˢ
      (Finset.univ : Finset (Fin n)).powersetCard k₂}) :
    let x := fun q : {p // p ∈ (Finset.univ : Finset (Fin m)).powersetCard k₁ ×ˢ
      (Finset.univ : Finset (Fin n)).powersetCard k₂} ↦ submatrixIndicatorVec k₂ q.1.2
    let y := fun q : {p // p ∈ (Finset.univ : Finset (Fin m)).powersetCard k₁ ×ˢ
      (Finset.univ : Finset (Fin n)).powersetCard k₂} ↦ submatrixIndicatorVec k₁ q.1.1
    (∑ a : Fin m ⊕ Fin n, (dualCoeff (x q₁) (y q₁) a) ^ 2 =
      ∑ b : Fin m × Fin n ⊕ Unit, (primalCoeff (x q₁) (y q₁) b) ^ 2) ∧
    (∑ a : Fin m ⊕ Fin n, dualCoeff (x q₁) (y q₁) a * dualCoeff (x q₂) (y q₂) a ≤
      ∑ b : Fin m × Fin n ⊕ Unit, primalCoeff (x q₁) (y q₁) b * primalCoeff (x q₂) (y q₂) b) := by
  intro x y
  have hnorm (q : {p // p ∈ (Finset.univ : Finset (Fin m)).powersetCard k₁ ×ˢ
      (Finset.univ : Finset (Fin n)).powersetCard k₂}) : ‖x q‖ = 1 ∧ ‖y q‖ = 1 := by
    rcases Finset.mem_product.mp q.2 with ⟨hq₁, hq₂⟩
    exact ⟨(mem_submatrixUnitSphere_iff.mp (submatrixIndicatorVec_mem_submatrixUnitSphere hk₂
        (Finset.mem_powersetCard.mp hq₂).2)).1,
      (mem_submatrixUnitSphere_iff.mp (submatrixIndicatorVec_mem_submatrixUnitSphere hk₁
        (Finset.mem_powersetCard.mp hq₁).2)).1⟩
  refine ⟨?_, ?_⟩
  · simp_rw [sq]
    rw [sum_mul_dualCoeff, sum_mul_primalCoeff, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq, (hnorm q₁).1, (hnorm q₁).2]; ring
  · rw [sum_mul_dualCoeff, sum_mul_primalCoeff]
    have hiy : ⟪y q₁, y q₂⟫_ℝ ≤ 1 := (real_inner_le_norm _ _).trans
      (by rw [(hnorm q₁).2, (hnorm q₂).2, mul_one])
    have hix : ⟪x q₁, x q₂⟫_ℝ ≤ 1 := (real_inner_le_norm _ _).trans
      (by rw [(hnorm q₁).1, (hnorm q₂).1, mul_one])
    nlinarith [mul_nonneg (sub_nonneg.mpr hiy) (sub_nonneg.mpr hix)]

/-- Exponential-moment integrability of `maxAvgSubmatrix k₁ k₂` under the canonical
$m \times n$ standard Gaussian product measure for all $c \in \mathbb{R}$. -/
theorem integrable_exp_mul_maxAvgSubmatrix_pi_gaussianReal (m n k₁ k₂ : ℕ) (c : ℝ) :
    Integrable
      (fun A : Fin m × Fin n → ℝ ↦
        Real.exp (c * maxAvgSubmatrix k₁ k₂ (Matrix.of fun i j ↦ A (i, j))))
      (Measure.pi fun _ ↦ gaussianReal 0 1) := by
  let C : ℝ := |c| * ((k₁ : ℝ) * (k₂ : ℝ))⁻¹
  have h1d : Integrable (fun x : ℝ ↦ Real.exp (C * |x|)) (gaussianReal 0 1) :=
    integrable_exp_mul_abs (X := fun x : ℝ ↦ x) (t := C)
      (integrable_exp_mul_gaussianReal C) (integrable_exp_mul_gaussianReal (-C))
  refine (Integrable.fintype_prod fun _ : Fin m × Fin n ↦ h1d).mono'
    (Real.continuous_exp.comp (continuous_const.mul
      (continuous_maxAvgSubmatrix_of m n k₁ k₂))).aestronglyMeasurable (ae_of_all _ fun A ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_nonneg _), ← Real.exp_sum, ← Finset.mul_sum]
  refine Real.exp_le_exp.mpr ((le_abs_self _).trans ?_)
  rw [abs_mul, show C * ∑ p : Fin m × Fin n, |A p| =
    |c| * (((k₁ : ℝ) * (k₂ : ℝ))⁻¹ * ∑ p : Fin m × Fin n, |A p|) by ring]
  exact mul_le_mul_of_nonneg_left (abs_maxAvgSubmatrix_of_le m n k₁ k₂ A) (abs_nonneg c)

/-- Exponential Slepian comparison for `maxAvgSubmatrix`: for $1 \le k_1 \le m$,
$1 \le k_2 \le n$, and $c_3 \ge 0$,
$e^{c_3^2 / 2}\,\mathbb{E}[\exp(c_3 \sqrt{k_1 k_2}\,\xi(A))]$ is bounded above by the product of
the row and column moment-generating functions of `submatrixMaxLinear`. -/
theorem integral_exp_mul_maxAvgSubmatrix_le {m n k₁ k₂ : ℕ}
    (hk₁ : 1 ≤ k₁) (hk₁m : k₁ ≤ m) (hk₂ : 1 ≤ k₂) (hk₂n : k₂ ≤ n) {c₃ : ℝ} (hc₃ : 0 ≤ c₃) :
    Real.exp (c₃ ^ 2 / 2) *
        ∫ A : Fin m × Fin n → ℝ, Real.exp (c₃ * √((k₁ : ℝ) * (k₂ : ℝ)) *
          maxAvgSubmatrix k₁ k₂ (Matrix.of fun i j ↦ A (i, j)))
          ∂(Measure.pi fun _ ↦ gaussianReal 0 1) ≤
      (∫ h : Fin m → ℝ, Real.exp (c₃ * submatrixMaxLinear k₁ h)
          ∂(Measure.pi fun _ ↦ gaussianReal 0 1)) *
        (∫ g : Fin n → ℝ, Real.exp (c₃ * submatrixMaxLinear k₂ g)
          ∂(Measure.pi fun _ ↦ gaussianReal 0 1)) := by
  let P := (Finset.univ : Finset (Fin m)).powersetCard k₁ ×ˢ
    (Finset.univ : Finset (Fin n)).powersetCard k₂
  have : Nonempty {p // p ∈ P} := (powersetCard_product_nonempty hk₁m hk₂n).to_subtype
  let A_mat (q : {p // p ∈ P}) : (Fin m ⊕ Fin n) → ℝ :=
    dualCoeff (submatrixIndicatorVec k₂ q.1.2) (submatrixIndicatorVec k₁ q.1.1)
  let B_mat (q : {p // p ∈ P}) : (Fin m × Fin n ⊕ Unit) → ℝ :=
    primalCoeff (submatrixIndicatorVec k₂ q.1.2) (submatrixIndicatorVec k₁ q.1.1)
  have hslep := slepian_integral_exp_mul_sup'_linear_pi_gaussianReal A_mat B_mat
    (fun q ↦ (slepian_cov_bounds_on_powersetCard hk₁ hk₂ q q).1)
    (fun q₁ q₂ _ ↦ (slepian_cov_bounds_on_powersetCard hk₁ hk₂ q₁ q₂).2) hc₃
  have hlhs : ∫ ω : (Fin m × Fin n ⊕ Unit) → ℝ,
      Real.exp (c₃ * Finset.univ.sup' Finset.univ_nonempty fun q : {p // p ∈ P} ↦
        ∑ b : Fin m × Fin n ⊕ Unit, B_mat q b * ω b)
        ∂(Measure.pi fun _ ↦ gaussianReal 0 1) =
      Real.exp (c₃ ^ 2 / 2) *
        ∫ A : Fin m × Fin n → ℝ, Real.exp (c₃ * √((k₁ : ℝ) * (k₂ : ℝ)) *
          maxAvgSubmatrix k₁ k₂ (Matrix.of fun i j ↦ A (i, j)))
          ∂(Measure.pi fun _ ↦ gaussianReal 0 1) := by
    have hcongr (ω : (Fin m × Fin n ⊕ Unit) → ℝ) :
        Real.exp (c₃ * Finset.univ.sup' Finset.univ_nonempty fun q : {p // p ∈ P} ↦
          ∑ b : Fin m × Fin n ⊕ Unit, B_mat q b * ω b) =
        Real.exp (c₃ * √((k₁ : ℝ) * (k₂ : ℝ)) *
          maxAvgSubmatrix k₁ k₂ (Matrix.of fun i j ↦ ω (Sum.inl (i, j)))) *
          Real.exp (c₃ * ω (Sum.inr ())) := by
      have hb (q : {p // p ∈ P}) : (∑ b : Fin m × Fin n ⊕ Unit, B_mat q b * ω b) =
          primalGaussianProc (submatrixIndicatorVec k₂ q.1.2)
            (submatrixIndicatorVec k₁ q.1.1) ω := (primalGaussianProc_eq_sum _ _ _).symm
      simp_rw [hb]
      rw [sup'_primalGaussianProc_eq hk₁ hk₁m hk₂ hk₂n ω, mul_add, ← mul_assoc, Real.exp_add]
    simp_rw [hcongr]
    rw [TauCeti.integral_pi_sum_mul (fun _ : Fin m × Fin n ⊕ Unit ↦ gaussianReal 0 1)
      (fun A : Fin m × Fin n → ℝ ↦ Real.exp (c₃ * √((k₁ : ℝ) * (k₂ : ℝ)) *
        maxAvgSubmatrix k₁ k₂ (Matrix.of fun i j ↦ A (i, j))))
      (fun u : Unit → ℝ ↦ Real.exp (c₃ * u ())), mul_comm]
    congr 1
    have him := integral_map (μ := Measure.pi fun _ : Unit ↦ gaussianReal 0 1)
      (φ := Function.eval ()) (f := fun z : ℝ ↦ Real.exp (c₃ * z))
      (measurable_pi_apply ()).aemeasurable
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
    rw [(measurePreserving_eval (fun _ : Unit ↦ gaussianReal 0 1) ()).map_eq,
      TauCeti.Probability.gaussian_exp_integral] at him
    exact him.symm
  have hrhs : ∫ ω : (Fin m ⊕ Fin n) → ℝ,
      Real.exp (c₃ * Finset.univ.sup' Finset.univ_nonempty fun q : {p // p ∈ P} ↦
        ∑ a : Fin m ⊕ Fin n, A_mat q a * ω a)
        ∂(Measure.pi fun _ ↦ gaussianReal 0 1) =
      (∫ h : Fin m → ℝ, Real.exp (c₃ * submatrixMaxLinear k₁ h)
          ∂(Measure.pi fun _ ↦ gaussianReal 0 1)) *
        (∫ g : Fin n → ℝ, Real.exp (c₃ * submatrixMaxLinear k₂ g)
          ∂(Measure.pi fun _ ↦ gaussianReal 0 1)) := by
    have hcongr (ω : (Fin m ⊕ Fin n) → ℝ) :
        Real.exp (c₃ * Finset.univ.sup' Finset.univ_nonempty fun q : {p // p ∈ P} ↦
          ∑ a : Fin m ⊕ Fin n, A_mat q a * ω a) =
        Real.exp (c₃ * submatrixMaxLinear k₁ (fun i ↦ ω (Sum.inl i))) *
          Real.exp (c₃ * submatrixMaxLinear k₂ (fun j ↦ ω (Sum.inr j))) := by
      have ha (q : {p // p ∈ P}) : (∑ a : Fin m ⊕ Fin n, A_mat q a * ω a) =
          dualGaussianProc (submatrixIndicatorVec k₂ q.1.2)
            (submatrixIndicatorVec k₁ q.1.1) ω := (dualGaussianProc_eq_sum _ _ _).symm
      simp_rw [ha]
      rw [sup'_dualGaussianProc_eq hk₁ hk₁m hk₂ hk₂n ω, mul_add, Real.exp_add]
    simp_rw [hcongr]
    exact TauCeti.integral_pi_sum_mul (fun _ : Fin m ⊕ Fin n ↦ gaussianReal 0 1)
      (fun h : Fin m → ℝ ↦ Real.exp (c₃ * submatrixMaxLinear k₁ h))
      (fun g : Fin n → ℝ ↦ Real.exp (c₃ * submatrixMaxLinear k₂ g))
  rwa [hlhs, hrhs] at hslep

private lemma exp_half_sq_le_integral_exp_submatrixMaxLinear {d k : ℕ}
    (hk : 1 ≤ k) (hkd : k ≤ d) {c₃ : ℝ} (hc₃ : 0 ≤ c₃) :
    Real.exp (c₃ ^ 2 / 2) ≤ ∫ h : Fin d → ℝ, Real.exp (c₃ * submatrixMaxLinear k h)
      ∂(Measure.pi fun _ ↦ gaussianReal 0 1) := by
  obtain ⟨y₀, hy₀⟩ := nonempty_submatrixUnitSphere hk hkd
  let μ : Measure (Fin d → ℝ) := Measure.pi fun _ ↦ gaussianReal 0 1
  have h1d (i : Fin d) : Integrable (fun z : ℝ ↦ Real.exp ((c₃ * y₀ i) * z))
      (gaussianReal 0 1) := integrable_exp_mul_gaussianReal (c₃ * y₀ i)
  have hprod_int : Integrable (fun h : Fin d → ℝ ↦ ∏ i : Fin d, Real.exp ((c₃ * y₀ i) * h i)) μ :=
    Integrable.fintype_prod h1d
  have hmgf : ∫ h : Fin d → ℝ, (∏ i : Fin d, Real.exp ((c₃ * y₀ i) * h i)) ∂μ =
      Real.exp (c₃ ^ 2 / 2) := by
    rw [integral_fintype_prod_eq_prod fun i ↦ fun z : ℝ ↦ Real.exp ((c₃ * y₀ i) * z)]
    simp_rw [TauCeti.Probability.gaussian_exp_integral, ← Real.exp_sum]
    congr 1
    have hnorm : ∑ i : Fin d, (y₀ i) ^ 2 = 1 := by
      rw [← EuclideanSpace.real_norm_sq_eq, (mem_submatrixUnitSphere_iff.mp hy₀).1, one_pow]
    calc ∑ i : Fin d, (c₃ * y₀ i) ^ 2 / 2
        = (c₃ ^ 2 / 2) * ∑ i : Fin d, (y₀ i) ^ 2 := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = c₃ ^ 2 / 2 := by rw [hnorm, mul_one]
  rw [← hmgf]
  refine integral_mono hprod_int (integrable_exp_mul_submatrixMaxLinear_pi_gaussianReal k c₃)
    fun h ↦ ?_
  rw [← Real.exp_sum]
  refine Real.exp_le_exp.mpr ?_
  rw [show (∑ i : Fin d, c₃ * y₀ i * h i) = c₃ * ∑ i : Fin d, h i * y₀ i by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
  exact mul_le_mul_of_nonneg_left
    (by rw [submatrixMaxLinear_def]
        exact le_csSup ((finite_submatrixUnitSphere d k).image _).bddAbove ⟨y₀, hy₀, rfl⟩) hc₃

/-- Linear coercivity lower bound $c_3 / 2 \le \mathrm{liftedRandomDualObj}\,m\,n\,k_1\,k_2\,c_3$
for $1 \le k_1 \le m$, $1 \le k_2 \le n$, and $c_3 > 0$. -/
theorem half_c₃_le_liftedRandomDualObj {m n k₁ k₂ : ℕ}
    (hk₁ : 1 ≤ k₁) (hk₁m : k₁ ≤ m) (hk₂ : 1 ≤ k₂) (hk₂n : k₂ ≤ n) {c₃ : ℝ} (hc₃ : 0 < c₃) :
    c₃ / 2 ≤ liftedRandomDualObj m n k₁ k₂ c₃ := by
  rw [liftedRandomDualObj_def]
  have hlog₁ : c₃ ^ 2 / 2 ≤ Real.log (∫ h : Fin m → ℝ, Real.exp (c₃ * submatrixMaxLinear k₁ h)
      ∂(Measure.pi fun _ ↦ gaussianReal 0 1)) := by
    rw [← Real.log_exp (c₃ ^ 2 / 2)]
    exact Real.log_le_log (Real.exp_pos _)
      (exp_half_sq_le_integral_exp_submatrixMaxLinear hk₁ hk₁m hc₃.le)
  have hlog₂ : c₃ ^ 2 / 2 ≤ Real.log (∫ g : Fin n → ℝ, Real.exp (c₃ * submatrixMaxLinear k₂ g)
      ∂(Measure.pi fun _ ↦ gaussianReal 0 1)) := by
    rw [← Real.log_exp (c₃ ^ 2 / 2)]
    exact Real.log_le_log (Real.exp_pos _)
      (exp_half_sq_le_integral_exp_submatrixMaxLinear hk₂ hk₂n hc₃.le)
  have h1 : c₃ / 2 ≤ (1 / c₃) * Real.log (∫ h : Fin m → ℝ, Real.exp (c₃ * submatrixMaxLinear k₁ h)
      ∂(Measure.pi fun _ ↦ gaussianReal 0 1)) := by
    calc c₃ / 2 = (1 / c₃) * (c₃ ^ 2 / 2) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hlog₁ (one_div_pos.mpr hc₃).le
  have h2 : c₃ / 2 ≤ (1 / c₃) * Real.log (∫ g : Fin n → ℝ, Real.exp (c₃ * submatrixMaxLinear k₂ g)
      ∂(Measure.pi fun _ ↦ gaussianReal 0 1)) := by
    calc c₃ / 2 = (1 / c₃) * (c₃ ^ 2 / 2) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hlog₂ (one_div_pos.mpr hc₃).le
  linarith

/-- Lower boundedness of `liftedRandomDualObj m n k₁ k₂ '' Set.Ioi 0` when $1 \le k_1 \le m$ and
$1 \le k_2 \le n$. -/
theorem bddBelow_image_liftedRandomDualObj {m n k₁ k₂ : ℕ}
    (hk₁ : 1 ≤ k₁) (hk₁m : k₁ ≤ m) (hk₂ : 1 ≤ k₂) (hk₂n : k₂ ≤ n) :
    BddBelow (liftedRandomDualObj m n k₁ k₂ '' Set.Ioi (0 : ℝ)) :=
  ⟨0, by rintro _ ⟨c₃, hc₃, rfl⟩
         linarith [half_c₃_le_liftedRandomDualObj hk₁ hk₁m hk₂ hk₂n hc₃, Set.mem_Ioi.mp hc₃]⟩

/-- Nonnegativity of `liftedRandomDual m n k₁ k₂` when $1 \le k_1 \le m$ and $1 \le k_2 \le n$. -/
theorem liftedRandomDual_nonneg {m n k₁ k₂ : ℕ}
    (hk₁ : 1 ≤ k₁) (hk₁m : k₁ ≤ m) (hk₂ : 1 ≤ k₂) (hk₂n : k₂ ≤ n) :
    0 ≤ liftedRandomDual m n k₁ k₂ := by
  rw [liftedRandomDual_def]
  refine mul_nonneg (by positivity) (le_csInf (Set.nonempty_Ioi.image _) ?_)
  rintro _ ⟨c₃, hc₃, rfl⟩
  linarith [half_c₃_le_liftedRandomDualObj hk₁ hk₁m hk₂ hk₂n hc₃, Set.mem_Ioi.mp hc₃]

private lemma exp_integral_le_integral_exp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {f : α → ℝ} (hf : Integrable f μ)
    (hexp : Integrable (fun x ↦ Real.exp (f x)) μ) :
    Real.exp (∫ x, f x ∂μ) ≤ ∫ x, Real.exp (f x) ∂μ := by
  let m₀ := ∫ x, f x ∂μ
  have hpt (x : α) : f x - m₀ + 1 ≤ Real.exp (-m₀) * Real.exp (f x) := by
    calc f x - m₀ + 1 ≤ Real.exp (f x - m₀) := Real.add_one_le_exp (f x - m₀)
      _ = Real.exp (-m₀) * Real.exp (f x) := by rw [← Real.exp_add]; ring_nf
  have hint_sub : Integrable (fun x ↦ f x - m₀) μ := hf.sub (integrable_const m₀)
  have hint_lhs : Integrable (fun x ↦ (f x - m₀) + 1) μ := hint_sub.add (integrable_const 1)
  have hle := integral_mono hint_lhs (hexp.const_mul (Real.exp (-m₀))) hpt
  have hlhs_eq : ∫ x, ((f x - m₀) + 1) ∂μ = 1 := by
    rw [integral_add hint_sub (integrable_const 1), integral_sub hf (integrable_const m₀)]
    simp [m₀]
  rw [hlhs_eq, integral_const_mul] at hle
  calc Real.exp m₀ = Real.exp m₀ * 1 := (mul_one _).symm
    _ ≤ Real.exp m₀ * (Real.exp (-m₀) * ∫ x, Real.exp (f x) ∂μ) :=
        mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le
    _ = ∫ x, Real.exp (f x) ∂μ := by rw [← mul_assoc, ← Real.exp_add, add_neg_cancel,
        Real.exp_zero, one_mul]

/-- Unscaled lifted random duality bound: for $1 \le k_1 \le m$, $1 \le k_2 \le n$, and $c_3 > 0$,
$\sqrt{k_1 k_2}\,\mathrm{expectedMaxAvgSubmatrix}\,m\,n\,k_1\,k_2 \le
\mathrm{liftedRandomDualObj}\,m\,n\,k_1\,k_2\,c_3$. -/
theorem sqrt_mul_expectedMaxAvgSubmatrix_le_liftedRandomDualObj {m n k₁ k₂ : ℕ}
    (hk₁ : 1 ≤ k₁) (hk₁m : k₁ ≤ m) (hk₂ : 1 ≤ k₂) (hk₂n : k₂ ≤ n) {c₃ : ℝ} (hc₃ : 0 < c₃) :
    √((k₁ : ℝ) * (k₂ : ℝ)) * expectedMaxAvgSubmatrix m n k₁ k₂ ≤
      liftedRandomDualObj m n k₁ k₂ c₃ := by
  let μ : Measure (Fin m × Fin n → ℝ) := Measure.pi fun _ ↦ gaussianReal 0 1
  let f : (Fin m × Fin n → ℝ) → ℝ := fun A ↦
    (c₃ * √((k₁ : ℝ) * (k₂ : ℝ))) * maxAvgSubmatrix k₁ k₂ (Matrix.of fun i j ↦ A (i, j))
  have hf_int : Integrable f μ :=
    (integrable_maxAvgSubmatrix_pi_gaussianReal m n k₁ k₂).const_mul _
  have hexp_int : Integrable (fun A ↦ Real.exp (f A)) μ :=
    integrable_exp_mul_maxAvgSubmatrix_pi_gaussianReal m n k₁ k₂ (c₃ * √((k₁ : ℝ) * (k₂ : ℝ)))
  have hjensen : Real.exp (c₃ * (√((k₁ : ℝ) * (k₂ : ℝ)) * expectedMaxAvgSubmatrix m n k₁ k₂)) ≤
      ∫ A, Real.exp (f A) ∂μ := by
    have hint_eq : ∫ A, f A ∂μ =
        c₃ * (√((k₁ : ℝ) * (k₂ : ℝ)) * expectedMaxAvgSubmatrix m n k₁ k₂) := by
      rw [integral_const_mul, expectedMaxAvgSubmatrix_def, mul_assoc]
    rw [← hint_eq]; exact exp_integral_le_integral_exp hf_int hexp_int
  have hM₁_pos := integral_exp_mul_submatrixMaxLinear_pi_gaussianReal_pos (m := m) k₁ c₃
  have hM₂_pos := integral_exp_mul_submatrixMaxLinear_pi_gaussianReal_pos (m := n) k₂ c₃
  have hcomb : Real.exp (c₃ ^ 2 / 2 +
      c₃ * (√((k₁ : ℝ) * (k₂ : ℝ)) * expectedMaxAvgSubmatrix m n k₁ k₂)) ≤
      (∫ h : Fin m → ℝ, Real.exp (c₃ * submatrixMaxLinear k₁ h)
          ∂(Measure.pi fun _ ↦ gaussianReal 0 1)) *
        (∫ g : Fin n → ℝ, Real.exp (c₃ * submatrixMaxLinear k₂ g)
          ∂(Measure.pi fun _ ↦ gaussianReal 0 1)) := by
    rw [Real.exp_add]
    exact (mul_le_mul_of_nonneg_left hjensen (Real.exp_pos _).le).trans
      (integral_exp_mul_maxAvgSubmatrix_le hk₁ hk₁m hk₂ hk₂n hc₃.le)
  have hlog := Real.log_le_log (Real.exp_pos _) hcomb
  rw [Real.log_exp, Real.log_mul hM₁_pos.ne' hM₂_pos.ne'] at hlog
  rw [liftedRandomDualObj_def]
  have hdiv : (1 / c₃) * (c₃ ^ 2 / 2 +
      c₃ * (√((k₁ : ℝ) * (k₂ : ℝ)) * expectedMaxAvgSubmatrix m n k₁ k₂)) ≤
      (1 / c₃) * (Real.log (∫ h : Fin m → ℝ, Real.exp (c₃ * submatrixMaxLinear k₁ h)
          ∂(Measure.pi fun _ ↦ gaussianReal 0 1)) +
        Real.log (∫ g : Fin n → ℝ, Real.exp (c₃ * submatrixMaxLinear k₂ g)
          ∂(Measure.pi fun _ ↦ gaussianReal 0 1))) :=
    mul_le_mul_of_nonneg_left hlog (one_div_pos.mpr hc₃).le
  have hlhs : (1 / c₃) * (c₃ ^ 2 / 2 +
      c₃ * (√((k₁ : ℝ) * (k₂ : ℝ)) * expectedMaxAvgSubmatrix m n k₁ k₂)) =
      c₃ / 2 + √((k₁ : ℝ) * (k₂ : ℝ)) * expectedMaxAvgSubmatrix m n k₁ k₂ := by
    have hc₃_ne : c₃ ≠ 0 := hc₃.ne'
    field_simp
  linarith

/-- Pointwise lifted random duality bound at $c_3 > 0$ for $1 \le k_1 \le m$ and $1 \le k_2 \le n$:
`expectedMaxAvgSubmatrix m n k₁ k₂` is at most
`liftedRandomDualObj m n k₁ k₂ c₃ * (1 / √(k₁ * k₂))`. -/
theorem expectedMaxAvgSubmatrix_le_liftedRandomDualObj_mul {m n k₁ k₂ : ℕ}
    (hk₁ : 1 ≤ k₁) (hk₁m : k₁ ≤ m) (hk₂ : 1 ≤ k₂) (hk₂n : k₂ ≤ n) {c₃ : ℝ} (hc₃ : 0 < c₃) :
    expectedMaxAvgSubmatrix m n k₁ k₂ ≤
      liftedRandomDualObj m n k₁ k₂ c₃ * (1 / √((k₁ : ℝ) * (k₂ : ℝ))) := by
  have hsqrt_pos : 0 < √((k₁ : ℝ) * (k₂ : ℝ)) :=
    Real.sqrt_pos.mpr (mul_pos (Nat.cast_pos.mpr hk₁) (Nat.cast_pos.mpr hk₂))
  have hle := mul_le_mul_of_nonneg_right
    (sqrt_mul_expectedMaxAvgSubmatrix_le_liftedRandomDualObj hk₁ hk₁m hk₂ hk₂n hc₃)
    (one_div_pos.mpr hsqrt_pos).le
  have hcancel : √((k₁ : ℝ) * (k₂ : ℝ)) * expectedMaxAvgSubmatrix m n k₁ k₂ *
      (1 / √((k₁ : ℝ) * (k₂ : ℝ))) = expectedMaxAvgSubmatrix m n k₁ k₂ := by
    have hne := hsqrt_pos.ne'; field_simp
  rwa [hcancel] at hle

/-- Finite-dimensional lifted random duality upper bound: for $1 \le k_1 \le m$ and
$1 \le k_2 \le n$, `expectedMaxAvgSubmatrix m n k₁ k₂ ≤ liftedRandomDual m n k₁ k₂`. -/
theorem expectedMaxAvgSubmatrix_le_liftedRandomDual {m n k₁ k₂ : ℕ}
    (hk₁ : 1 ≤ k₁) (hk₁m : k₁ ≤ m) (hk₂ : 1 ≤ k₂) (hk₂n : k₂ ≤ n) :
    expectedMaxAvgSubmatrix m n k₁ k₂ ≤ liftedRandomDual m n k₁ k₂ := by
  rw [liftedRandomDual_def]
  have hsqrt_pos : 0 < √((k₁ : ℝ) * (k₂ : ℝ)) :=
    Real.sqrt_pos.mpr (mul_pos (Nat.cast_pos.mpr hk₁) (Nat.cast_pos.mpr hk₂))
  have hsInf : √((k₁ : ℝ) * (k₂ : ℝ)) * expectedMaxAvgSubmatrix m n k₁ k₂ ≤
      sInf (liftedRandomDualObj m n k₁ k₂ '' Set.Ioi (0 : ℝ)) := by
    refine le_csInf (Set.nonempty_Ioi.image _) ?_
    rintro _ ⟨c₃, hc₃, rfl⟩
    exact sqrt_mul_expectedMaxAvgSubmatrix_le_liftedRandomDualObj hk₁ hk₁m hk₂ hk₂n hc₃
  have hle := mul_le_mul_of_nonneg_left hsInf (one_div_pos.mpr hsqrt_pos).le
  have hcancel : (1 / √((k₁ : ℝ) * (k₂ : ℝ))) *
      (√((k₁ : ℝ) * (k₂ : ℝ)) * expectedMaxAvgSubmatrix m n k₁ k₂) =
      expectedMaxAvgSubmatrix m n k₁ k₂ := by
    have hne := hsqrt_pos.ne'; field_simp
  rwa [hcancel] at hle

private lemma hasDerivAt_log_integral_exp_submatrixMaxLinear_zero (d k : ℕ) :
    HasDerivAt
      (fun c : ℝ ↦ Real.log (∫ h : Fin d → ℝ, Real.exp (c * submatrixMaxLinear k h)
        ∂(Measure.pi fun _ ↦ gaussianReal 0 1)))
      (∫ h : Fin d → ℝ, submatrixMaxLinear k h ∂(Measure.pi fun _ ↦ gaussianReal 0 1)) 0 := by
  let μ : Measure (Fin d → ℝ) := Measure.pi fun _ ↦ gaussianReal 0 1
  let Z : (Fin d → ℝ) → ℝ := submatrixMaxLinear k
  let F (c : ℝ) (h : Fin d → ℝ) : ℝ := Real.exp (c * Z h)
  let F' (c : ℝ) (h : Fin d → ℝ) : ℝ := Z h * Real.exp (c * Z h)
  let bound (h : Fin d → ℝ) : ℝ := Real.exp (2 * Z h) + Real.exp ((-2) * Z h)
  have hcont_F (c : ℝ) : Continuous (F c) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_submatrixMaxLinear d k))
  have hcont_F'0 : Continuous (F' 0) :=
    (continuous_submatrixMaxLinear d k).mul (hcont_F 0)
  have hbound_int : Integrable bound μ :=
    (integrable_exp_mul_submatrixMaxLinear_pi_gaussianReal k 2).add
      (integrable_exp_mul_submatrixMaxLinear_pi_gaussianReal k (-2))
  have hM_deriv : HasDerivAt (fun c : ℝ ↦ ∫ h, F c h ∂μ) (∫ h, F' 0 h ∂μ) 0 := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := F) (F' := F') (s := Set.Ioo (-1 : ℝ) 1)
      (Ioo_mem_nhds (by norm_num) (by norm_num))
      (Eventually.of_forall fun c ↦ (hcont_F c).aestronglyMeasurable)
      (integrable_exp_mul_submatrixMaxLinear_pi_gaussianReal k 0)
      hcont_F'0.aestronglyMeasurable
      (ae_of_all _ fun h c hc ↦ ?_) hbound_int (ae_of_all _ fun h c _ ↦ ?_)).2
    · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      rcases Set.mem_Ioo.mp hc with ⟨hc_lo, hc_hi⟩
      rcases le_total 0 (Z h) with hz | hz
      · have hz_le : |Z h| ≤ Real.exp (Z h) := by
          rw [abs_of_nonneg hz]; linarith [Real.add_one_le_exp (Z h)]
        have hcz : Real.exp (c * Z h) ≤ Real.exp (Z h) :=
          Real.exp_le_exp.mpr (by nlinarith)
        calc |Z h| * Real.exp (c * Z h)
            ≤ Real.exp (Z h) * Real.exp (Z h) :=
              mul_le_mul hz_le hcz (Real.exp_pos _).le (Real.exp_pos _).le
          _ = Real.exp (2 * Z h) := by rw [← Real.exp_add]; ring_nf
          _ ≤ bound h := le_add_of_nonneg_right (Real.exp_pos _).le
      · have hz_le : |Z h| ≤ Real.exp (-Z h) := by
          rw [abs_of_nonpos hz]; linarith [Real.add_one_le_exp (-Z h)]
        have hcz : Real.exp (c * Z h) ≤ Real.exp (-Z h) :=
          Real.exp_le_exp.mpr (by nlinarith)
        calc |Z h| * Real.exp (c * Z h)
            ≤ Real.exp (-Z h) * Real.exp (-Z h) :=
              mul_le_mul hz_le hcz (Real.exp_pos _).le (Real.exp_pos _).le
          _ = Real.exp ((-2) * Z h) := by rw [← Real.exp_add]; ring_nf
          _ ≤ bound h := le_add_of_nonneg_left (Real.exp_pos _).le
    · exact (((hasDerivAt_id c).mul_const (Z h)).exp).congr_deriv (by dsimp [F']; ring)
  have hM0 : ∫ h, F 0 h ∂μ = 1 := by simp [F, μ]
  have hF'0_eq : ∫ h, F' 0 h ∂μ = ∫ h, Z h ∂μ := by simp [F']
  rw [hF'0_eq] at hM_deriv
  have hlog : HasDerivAt Real.log 1⁻¹ (∫ h, F 0 h ∂μ) := by
    rw [hM0]; exact Real.hasDerivAt_log one_ne_zero
  exact (hlog.comp (h₂ := Real.log) (h := fun c : ℝ ↦ ∫ h, F c h ∂μ) 0 hM_deriv).congr_deriv
    (by dsimp [Z, μ]; simp)

private lemma tendsto_one_div_mul_log_integral_exp_atZero (d k : ℕ) :
    Tendsto
      (fun c₃ : ℝ ↦ (1 / c₃) * Real.log (∫ h : Fin d → ℝ, Real.exp (c₃ * submatrixMaxLinear k h)
        ∂(Measure.pi fun _ ↦ gaussianReal 0 1)))
      (𝓝[>] (0 : ℝ))
      (𝓝 (∫ h : Fin d → ℝ, submatrixMaxLinear k h ∂(Measure.pi fun _ ↦ gaussianReal 0 1))) := by
  have hslope := (hasDerivAt_iff_tendsto_slope_left_right.mp
    (hasDerivAt_log_integral_exp_submatrixMaxLinear_zero d k)).2
  refine hslope.congr' (eventually_of_mem self_mem_nhdsWithin fun c _ ↦ ?_)
  simp [slope, one_div]

/-- Small-$c_3$ limit of `liftedRandomDualObj`: as $c_3 \to 0^+$,
`liftedRandomDualObj m n k₁ k₂ c₃` converges to the sum of the row and column expectations of
`submatrixMaxLinear` for all $m, n, k_1, k_2 \in \mathbb{N}$. -/
theorem tendsto_liftedRandomDualObj_atZero (m n k₁ k₂ : ℕ) :
    Tendsto (liftedRandomDualObj m n k₁ k₂) (𝓝[>] (0 : ℝ))
      (𝓝 ((∫ h : Fin m → ℝ, submatrixMaxLinear k₁ h ∂(Measure.pi fun _ ↦ gaussianReal 0 1)) +
        (∫ g : Fin n → ℝ, submatrixMaxLinear k₂ g ∂(Measure.pi fun _ ↦ gaussianReal 0 1)))) := by
  have h0 : Tendsto (fun c₃ : ℝ ↦ -(c₃ / 2)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hc : Continuous (fun c₃ : ℝ ↦ -(c₃ / 2)) := (continuous_id.div_const 2).neg
    simpa using hc.tendsto 0 |>.mono_left nhdsWithin_le_nhds
  have hsum := (h0.add (tendsto_one_div_mul_log_integral_exp_atZero m k₁)).add
    (tendsto_one_div_mul_log_integral_exp_atZero n k₂)
  rw [zero_add] at hsum
  exact hsum.congr fun c₃ ↦ (liftedRandomDualObj_def m n k₁ k₂ c₃).symm

/-- Lifted-versus-plain finite-dimensional inequality: for $1 \le k_1 \le m$ and
$1 \le k_2 \le n$, `liftedRandomDual m n k₁ k₂ ≤ expectedPlainRandomDual m n k₁ k₂`. -/
theorem liftedRandomDual_le_expectedPlainRandomDual {m n k₁ k₂ : ℕ}
    (hk₁ : 1 ≤ k₁) (hk₁m : k₁ ≤ m) (hk₂ : 1 ≤ k₂) (hk₂n : k₂ ≤ n) :
    liftedRandomDual m n k₁ k₂ ≤ expectedPlainRandomDual m n k₁ k₂ := by
  rw [liftedRandomDual_def, expectedPlainRandomDual_eq_add hk₁ hk₁m hk₂ hk₂n]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hbdd := bddBelow_image_liftedRandomDualObj hk₁ hk₁m hk₂ hk₂n
  exact le_of_tendsto_of_tendsto tendsto_const_nhds
    (tendsto_liftedRandomDualObj_atZero m n k₁ k₂)
    (eventually_of_mem self_mem_nhdsWithin fun c₃ hc₃ ↦ csInf_le hbdd ⟨c₃, hc₃, rfl⟩)

/-- Direct linear Slepian comparison between the maxima of `primalGaussianProc` and
`dualGaussianProc` over $k_1 \times k_2$ indicator-sphere pairs when $1 \le k_1 \le m$ and
$1 \le k_2 \le n$. -/
theorem integral_sup_primalGaussianProc_le_dualGaussianProc {m n k₁ k₂ : ℕ}
    (hk₁ : 1 ≤ k₁) (hk₁m : k₁ ≤ m) (hk₂ : 1 ≤ k₂) (hk₂n : k₂ ≤ n) :
    let P := (Finset.univ : Finset (Fin m)).powersetCard k₁ ×ˢ
      (Finset.univ : Finset (Fin n)).powersetCard k₂
    have : Nonempty {p // p ∈ P} :=
      (powersetCard_product_nonempty hk₁m hk₂n).to_subtype
    (∫ ω, Finset.univ.sup' Finset.univ_nonempty
        (fun q : {p // p ∈ P} ↦ primalGaussianProc
          (submatrixIndicatorVec k₂ q.1.2) (submatrixIndicatorVec k₁ q.1.1) ω)
        ∂(Measure.pi fun _ ↦ gaussianReal 0 1)) ≤
      ∫ ω, Finset.univ.sup' Finset.univ_nonempty
        (fun q : {p // p ∈ P} ↦ dualGaussianProc
          (submatrixIndicatorVec k₂ q.1.2) (submatrixIndicatorVec k₁ q.1.1) ω)
        ∂(Measure.pi fun _ ↦ gaussianReal 0 1) := by
  intro P _
  let A_mat (q : {p // p ∈ P}) : (Fin m ⊕ Fin n) → ℝ :=
    dualCoeff (submatrixIndicatorVec k₂ q.1.2) (submatrixIndicatorVec k₁ q.1.1)
  let B_mat (q : {p // p ∈ P}) : (Fin m × Fin n ⊕ Unit) → ℝ :=
    primalCoeff (submatrixIndicatorVec k₂ q.1.2) (submatrixIndicatorVec k₁ q.1.1)
  have hmean_lin {ι : Type} [Fintype ι] (M : {p // p ∈ P} → ι → ℝ) (q : {p // p ∈ P}) :
      ∫ ω : ι → ℝ, (∑ a : ι, M q a * ω a) ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1) = 0 := by
    rw [integral_finsetSum Finset.univ fun a _ ↦
      (integrable_eval_pi_gaussianReal a).const_mul (M q a)]
    exact Finset.sum_eq_zero fun a _ ↦ by
      rw [integral_const_mul, integral_eval_pi_gaussianReal a, mul_zero]
  simp_rw [primalGaussianProc_eq_sum, dualGaussianProc_eq_sum]
  refine slepian_integral_sup'_ge_of_integral_mul
    (hasGaussianLaw_linear_pi_local A_mat) (hasGaussianLaw_linear_pi_local B_mat)
    (hmean_lin A_mat) (hmean_lin B_mat) (fun q ↦ ?_) (fun q₁ q₂ _ ↦ ?_)
  · simp_rw [sq, integral_mul_linear_pi_gaussianReal, ← sq]
    exact (slepian_cov_bounds_on_powersetCard hk₁ hk₂ q q).1
  · rw [integral_mul_linear_pi_gaussianReal, integral_mul_linear_pi_gaussianReal]
    exact (slepian_cov_bounds_on_powersetCard hk₁ hk₂ q₁ q₂).2

/-- Unconditional finite-dimensional plain random duality bound:
`expectedMaxAvgSubmatrix m n k₁ k₂ ≤ expectedPlainRandomDual m n k₁ k₂` for all
$m, n, k_1, k_2 \in \mathbb{N}$. -/
theorem expectedMaxAvgSubmatrix_le_expectedPlainRandomDual (m n k₁ k₂ : ℕ) :
    expectedMaxAvgSubmatrix m n k₁ k₂ ≤ expectedPlainRandomDual m n k₁ k₂ := by
  by_cases hk : 1 ≤ k₁ ∧ k₁ ≤ m ∧ 1 ≤ k₂ ∧ k₂ ≤ n
  · exact (expectedMaxAvgSubmatrix_le_liftedRandomDual hk.1 hk.2.1 hk.2.2.1 hk.2.2.2).trans
      (liftedRandomDual_le_expectedPlainRandomDual hk.1 hk.2.1 hk.2.2.1 hk.2.2.2)
  · rw [expectedMaxAvgSubmatrix_def, expectedPlainRandomDual_def]
    simp [maxAvgSubmatrix_eq_zero_of_not_bounds hk, plainRandomDual_eq_zero_of_not_bounds hk]

/-- General probability-space plain random duality upper bound for all $m, n, k_1, k_2 \in
\mathbb{N}$: for any measurable spaces $(\Omega, P)$ and $(\Omega', P')$, if $A$ has mutually
independent standard normal entries under $P$ and $(h, g)$ has mutually independent standard normal
coordinates under $P'$, then
$\int \mathrm{maxAvgSubmatrix}\,k_1\,k_2\,(A(\omega))\,dP \le
\int \mathrm{plainRandomDual}\,k_1\,k_2\,(h(\omega'))\,(g(\omega'))\,dP'$. -/
theorem integral_maxAvgSubmatrix_le_integral_plainRandomDual
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} {m n : ℕ} (k₁ k₂ : ℕ)
    {A : Ω → Matrix (Fin m) (Fin n) ℝ} {h : Ω' → Fin m → ℝ} {g : Ω' → Fin n → ℝ}
    (hA_indep : iIndepFun (fun p : Fin m × Fin n ↦ fun ω ↦ A ω p.1 p.2) P)
    (hA_std : ∀ (i : Fin m) (j : Fin n), P.map (fun ω ↦ A ω i j) = gaussianReal 0 1)
    (hhg_indep : iIndepFun (Sum.elim (fun i ω' ↦ h ω' i) (fun j ω' ↦ g ω' j)) P')
    (hh_std : ∀ i : Fin m, P'.map (fun ω' ↦ h ω' i) = gaussianReal 0 1)
    (hg_std : ∀ j : Fin n, P'.map (fun ω' ↦ g ω' j) = gaussianReal 0 1) :
    ∫ ω, maxAvgSubmatrix k₁ k₂ (A ω) ∂P ≤ ∫ ω', plainRandomDual k₁ k₂ (h ω') (g ω') ∂P' := by
  rw [integral_maxAvgSubmatrix_eq_expectedMaxAvgSubmatrix k₁ k₂ hA_indep hA_std,
    integral_plainRandomDual_eq_expectedPlainRandomDual k₁ k₂ hhg_indep hh_std hg_std]
  exact expectedMaxAvgSubmatrix_le_expectedPlainRandomDual m n k₁ k₂

/-- General probability-space lifted random duality upper bound: for $1 \le k_1 \le m$ and
$1 \le k_2 \le n$, if $A : \Omega \to \mathrm{Matrix}\,(\mathrm{Fin}\,m)\,(\mathrm{Fin}\,n)\,
\mathbb{R}$ has mutually independent standard normal entries under $P$, then
$\int \mathrm{maxAvgSubmatrix}\,k_1\,k_2\,(A(\omega))\,dP \le \mathrm{liftedRandomDual}\,m\,n\,
k_1\,k_2$. -/
theorem integral_maxAvgSubmatrix_le_liftedRandomDual
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {m n k₁ k₂ : ℕ}
    (hk₁ : 1 ≤ k₁) (hk₁m : k₁ ≤ m) (hk₂ : 1 ≤ k₂) (hk₂n : k₂ ≤ n)
    {A : Ω → Matrix (Fin m) (Fin n) ℝ}
    (hA_indep : iIndepFun (fun p : Fin m × Fin n ↦ fun ω ↦ A ω p.1 p.2) P)
    (hA_std : ∀ (i : Fin m) (j : Fin n), P.map (fun ω ↦ A ω i j) = gaussianReal 0 1) :
    ∫ ω, maxAvgSubmatrix k₁ k₂ (A ω) ∂P ≤ liftedRandomDual m n k₁ k₂ := by
  rw [integral_maxAvgSubmatrix_eq_expectedMaxAvgSubmatrix k₁ k₂ hA_indep hA_std]
  exact expectedMaxAvgSubmatrix_le_liftedRandomDual hk₁ hk₁m hk₂ hk₂n

/-- General probability-space comparison between lifted and plain random duals: for
$1 \le k_1 \le m$ and $1 \le k_2 \le n$, if $(h, g)$ has mutually independent standard normal
coordinates under $P'$, then
$\mathrm{liftedRandomDual}\,m\,n\,k_1\,k_2 \le
\int \mathrm{plainRandomDual}\,k_1\,k_2\,(h(\omega'))\,(g(\omega'))\,dP'$. -/
theorem liftedRandomDual_le_integral_plainRandomDual
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} {m n k₁ k₂ : ℕ}
    (hk₁ : 1 ≤ k₁) (hk₁m : k₁ ≤ m) (hk₂ : 1 ≤ k₂) (hk₂n : k₂ ≤ n)
    {h : Ω' → Fin m → ℝ} {g : Ω' → Fin n → ℝ}
    (hhg_indep : iIndepFun (Sum.elim (fun i ω' ↦ h ω' i) (fun j ω' ↦ g ω' j)) P')
    (hh_std : ∀ i : Fin m, P'.map (fun ω' ↦ h ω' i) = gaussianReal 0 1)
    (hg_std : ∀ j : Fin n, P'.map (fun ω' ↦ g ω' j) = gaussianReal 0 1) :
    liftedRandomDual m n k₁ k₂ ≤ ∫ ω', plainRandomDual k₁ k₂ (h ω') (g ω') ∂P' := by
  rw [integral_plainRandomDual_eq_expectedPlainRandomDual k₁ k₂ hhg_indep hh_std hg_std]
  exact liftedRandomDual_le_expectedPlainRandomDual hk₁ hk₁m hk₂ hk₂n

end Papers.arxiv_2609_18312
