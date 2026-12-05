module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu Zhang, Bing-Zhao Li, "Spectral Graph
   Uncertainty Principles via the Graph Fractional Fourier Transform", arXiv:2607.06574 (v1),
   https://arxiv.org/abs/2607.06574. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Papers.arxiv_2607_06574.JointOperators

/-!
# Sandwiched-Operator Graph Fractional Uncertainty Principles

Formalizes Lemma 1 (the angular and closed-form trade-off inequality for sandwiched localization
operators), the uncertainty boundary curve $\gamma(\zeta; \sigma_1)$ and its monotone inclusions
on $[\sigma_1, 1]^2$, complementary filters $\bar{f} = 1 - f$ and $\widehat{\bar{g}} = 1 - \hat{g}$,
Theorem 3 (the four-corner uncertainty region characterization), and the Markov- and
Chebyshev-type spectral truncation bounds for $\mathbf{S}^\alpha_{f,g}$ and
$\mathbf{R}^\alpha_{f,g}(\beta)$ from
*Spectral Graph Uncertainty Principles via the Graph Fractional Fourier Transform*
(`arXiv:2607.06574v1`).

## Main declarations

- `uncertaintyCurve`, `uncertaintyCurve_eq_cos_sub_sq`, `sigma_div_le_uncertaintyCurve`:
  the boundary curve
  $\gamma(z; \sigma_1) = (\sqrt{z \sigma_1} + \sqrt{(1 - z)(1 - \sigma_1)})^2$ and its chain
  of inequalities on $[\sigma_1, 1]$.
- `arccos_sqrt_add_ge_of_sandwiched`, `specLocMeasure_le_uncertaintyCurve`:
  Lemma 1 in quadratic-form formulation ($\zeta_f(\mathbf{x}) = \mathbf{x}^{\mathrm{H}}
  \mathbf{D}_f \mathbf{x}$, $\eta^\alpha_g(\mathbf{x}) = \mathbf{x}^{\mathrm{H}}
  \mathbf{B}^\alpha_g \mathbf{x}$).
- `arccos_sqrt_normSq_add_ge`:
  Lemma 1 in operator-norm-squared formulation ($\|\mathbf{D}_f \mathbf{x}\|_2^2$,
  $\|\mathbf{B}^\alpha_g \mathbf{x}\|_2^2$).
- `compFilter`, `vertexLocMeasure_compFilter`, `specLocMeasure_compFilter`,
  `fourCornerUncertaintyRegion`, `admissibleRegion_subset_fourCornerUncertaintyRegion`,
  `exists_signal_mem_fourCornerUncertaintyRegion`: complementary filters and Theorem 3.
- `hermitian_spectral_truncation_markov`, `hermitian_spectral_truncation_chebyshev`:
  spectral truncation bounds for $\mathbf{S}^\alpha_{f,g}$ and $\mathbf{R}^\alpha_{f,g}(\beta)$.

## Source correspondence

- `one-column.tex:578-627` (Lemma 1): `uncertaintyCurve`, `arccos_sqrt_add_ge_of_sandwiched`,
  `specLocMeasure_le_uncertaintyCurve`, `arccos_sqrt_normSq_add_ge`,
  `sigma_div_le_uncertaintyCurve`.
- `one-column.tex:633-672` (Theorem 3): `compFilter`,
  `vertexLocMeasure_compFilter`, `specLocMeasure_compFilter`, `fourCornerUncertaintyRegion`,
  `admissibleRegion_subset_fourCornerUncertaintyRegion`,
  `exists_signal_mem_fourCornerUncertaintyRegion`.
- `one-column.tex:680-721` and `one-column.tex:862-896`:
  `hermitian_spectral_truncation_markov`, `hermitian_spectral_truncation_chebyshev`.

## Formalization Notes

- In `one-column.tex:579` (Lemma 1), the statement writes $\zeta_f(\mathbf{x}) = \|\mathbf{D}_f
  \mathbf{x}\|_2^2$ and $\eta^\alpha_g(\mathbf{x}) = \|\mathbf{B}^\alpha_g \mathbf{x}\|_2^2$
  (matching the idempotent projection case) whereas `one-column.tex:287-291` defines them as
  quadratic forms $\mathbf{x}^{\mathrm{H}} \mathbf{D}_f \mathbf{x}$ and $\mathbf{x}^{\mathrm{H}}
  \mathbf{B}^\alpha_g \mathbf{x}$; both formulations hold and are formalized here.
- In `one-column.tex:659-664` (Theorem 3), the bottom-right, top-left, and bottom-left corner
  conditions apply Lemma 1 to the complementary filters $\bar{f}, \bar{g}$ where
  $\eta^\alpha_{\bar{g}}(\mathbf{x}) = 1 - \eta^\alpha_g(\mathbf{x})$ and
  $\zeta_{\bar{f}}(\mathbf{x}) = 1 - \zeta_f(\mathbf{x})$; see `README.md#formalization-notes` for
  details.
-/

public section

noncomputable section

open Matrix Finset Complex
open scoped Matrix.Norms.L2Operator InnerProductSpace ComplexOrder

namespace Papers.arxiv_2607_06574

/-! ### Uncertainty Boundary Curve and Trigonometric Equivalence -/

section UncertaintyCurve

/-- The sandwiched uncertainty boundary curve
$\gamma(z; \sigma) := (\sqrt{z \sigma} + \sqrt{(1 - z)(1 - \sigma)})^2$. -/
def uncertaintyCurve (z σ : ℝ) : ℝ :=
  (Real.sqrt (z * σ) + Real.sqrt ((1 - z) * (1 - σ))) ^ 2

/-- Definitional expansion of `uncertaintyCurve`. -/
theorem uncertaintyCurve_def (z σ : ℝ) :
    uncertaintyCurve z σ = (Real.sqrt (z * σ) + Real.sqrt ((1 - z) * (1 - σ))) ^ 2 := by rfl

/-- Trigonometric identity: for `z, σ ∈ [0, 1]`,
`uncertaintyCurve z σ = (Real.cos (Real.arccos (Real.sqrt σ) - Real.arccos (Real.sqrt z))) ^ 2`. -/
theorem uncertaintyCurve_eq_cos_sub_sq {z σ : ℝ} (hz : z ∈ Set.Icc 0 1) (hσ : σ ∈ Set.Icc 0 1) :
    uncertaintyCurve z σ =
      (Real.cos (Real.arccos (Real.sqrt σ) - Real.arccos (Real.sqrt z))) ^ 2 := by
  have hz0 : 0 ≤ Real.sqrt z := Real.sqrt_nonneg z
  have hz1 : Real.sqrt z ≤ 1 := Real.sqrt_le_one.mpr hz.2
  have hσ0 : 0 ≤ Real.sqrt σ := Real.sqrt_nonneg σ
  have hσ1 : Real.sqrt σ ≤ 1 := Real.sqrt_le_one.mpr hσ.2
  rw [uncertaintyCurve_def, Real.cos_sub, Real.cos_arccos (by linarith) hσ1,
    Real.cos_arccos (by linarith) hz1, Real.sin_arccos, Real.sin_arccos,
    Real.sq_sqrt hσ.1, Real.sq_sqrt hz.1]
  have h1 : Real.sqrt σ * Real.sqrt z = Real.sqrt (z * σ) := by
    rw [Real.sqrt_mul hz.1 σ, mul_comm]
  have h2 : Real.sqrt (1 - σ) * Real.sqrt (1 - z) = Real.sqrt ((1 - z) * (1 - σ)) := by
    rw [Real.sqrt_mul (by linarith [hz.2]) (1 - σ), mul_comm]
  rw [h1, h2]

private lemma cos_le_cos_imp_ge {x y : ℝ} (hx0 : 0 ≤ x)
    (hypi : y ≤ Real.pi) (hcos : Real.cos x ≤ Real.cos y) : y ≤ x := by
  by_contra hlt
  push Not at hlt
  have hstrict : Real.cos y < Real.cos x :=
    Real.cos_lt_cos_of_nonneg_of_le_pi hx0 hypi hlt
  linarith

/-- Equivalence between the angular uncertainty inequality
$\arccos\sqrt{\zeta} + \arccos\sqrt{\eta} \ge \arccos\sqrt{\sigma}$ and the closed-form curve
bound $\eta \le \gamma(\zeta; \sigma)$ for $\zeta, \eta, \sigma \in [0, 1]$ with
$\sigma \le \zeta \eta$. -/
theorem arccos_sqrt_add_ge_iff_le_uncertaintyCurve {ζ η σ : ℝ}
    (hζ : ζ ∈ Set.Icc 0 1) (hη : η ∈ Set.Icc 0 1) (hσ : σ ∈ Set.Icc 0 1)
    (hprod : σ ≤ ζ * η) :
    Real.arccos (Real.sqrt σ) ≤ Real.arccos (Real.sqrt ζ) + Real.arccos (Real.sqrt η) ↔
      η ≤ uncertaintyCurve ζ σ := by
  have hζ0 : 0 ≤ Real.sqrt ζ := Real.sqrt_nonneg ζ
  have hζ1 : Real.sqrt ζ ≤ 1 := Real.sqrt_le_one.mpr hζ.2
  have hη0 : 0 ≤ Real.sqrt η := Real.sqrt_nonneg η
  have hη1 : Real.sqrt η ≤ 1 := Real.sqrt_le_one.mpr hη.2
  have hσ0 : 0 ≤ Real.sqrt σ := Real.sqrt_nonneg σ
  have hσ1 : Real.sqrt σ ≤ 1 := Real.sqrt_le_one.mpr hσ.2
  set θ := Real.arccos (Real.sqrt ζ)
  set φ := Real.arccos (Real.sqrt η)
  set ψ := Real.arccos (Real.sqrt σ)
  have hθ : θ ∈ Set.Icc 0 (Real.pi / 2) :=
    ⟨Real.arccos_nonneg _, Real.arccos_le_pi_div_two.mpr hζ0⟩
  have hφ : φ ∈ Set.Icc 0 (Real.pi / 2) :=
    ⟨Real.arccos_nonneg _, Real.arccos_le_pi_div_two.mpr hη0⟩
  have hψ : ψ ∈ Set.Icc 0 (Real.pi / 2) :=
    ⟨Real.arccos_nonneg _, Real.arccos_le_pi_div_two.mpr hσ0⟩
  have hcos_θ : Real.cos θ = Real.sqrt ζ := Real.cos_arccos (by linarith) hζ1
  have hcos_φ : Real.cos φ = Real.sqrt η := Real.cos_arccos (by linarith) hη1
  have hcos_ψ : Real.cos ψ = Real.sqrt σ := Real.cos_arccos (by linarith) hσ1
  have hσ_le_ζ : σ ≤ ζ := by nlinarith [hζ.1, hη.2]
  have hθ_le_ψ : θ ≤ ψ := Real.arccos_le_arccos (Real.sqrt_le_sqrt hσ_le_ζ)
  have hdiff_nonneg : 0 ≤ ψ - θ := sub_nonneg.mpr hθ_le_ψ
  have hdiff_le : ψ - θ ≤ Real.pi / 2 := by linarith [hψ.2, hθ.1]
  have hcos_diff_nonneg : 0 ≤ Real.cos (ψ - θ) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hdiff_le⟩
  rw [uncertaintyCurve_eq_cos_sub_sq hζ hσ]
  change ψ ≤ θ + φ ↔ η ≤ Real.cos (ψ - θ) ^ 2
  constructor
  · intro hang
    have h1 : ψ - θ ≤ φ := by linarith
    have h2 : Real.cos φ ≤ Real.cos (ψ - θ) :=
      Real.cos_le_cos_of_nonneg_of_le_pi hdiff_nonneg
        (by linarith [hφ.2, Real.pi_pos]) h1
    rw [hcos_φ] at h2
    calc
      η = Real.sqrt η ^ 2 := (Real.sq_sqrt hη.1).symm
      _ ≤ Real.cos (ψ - θ) ^ 2 := sq_le_sq.mpr (by
          rw [abs_of_nonneg hη0, abs_of_nonneg hcos_diff_nonneg]
          exact h2)
  · intro hcurve
    have hsqrt_le : Real.sqrt η ≤ Real.cos (ψ - θ) := by
      have hsq : Real.sqrt η ^ 2 ≤ Real.cos (ψ - θ) ^ 2 := by
        rwa [Real.sq_sqrt hη.1]
      nlinarith [hη0, hcos_diff_nonneg]
    rw [← hcos_φ] at hsqrt_le
    have hψθ_le_pi : ψ - θ ≤ Real.pi := by linarith [hψ.2, hθ.1, Real.pi_pos]
    have hle : ψ - θ ≤ φ := cos_le_cos_imp_ge hφ.1 hψθ_le_pi hsqrt_le
    linarith

/-- Monotone chain of inequalities on `[σ, 1]` (`Eq. 29`, `one-column.tex:605-615`):
`σ ≤ σ / ζ ≤ 1 - ζ + σ ≤ uncertaintyCurve ζ σ ≤ 1` for `0 < σ ≤ ζ ≤ 1`. -/
theorem sigma_div_le_uncertaintyCurve {ζ σ : ℝ} (hσ0 : 0 < σ) (hσζ : σ ≤ ζ) (hζ1 : ζ ≤ 1) :
    σ ≤ σ / ζ ∧ σ / ζ ≤ 1 - ζ + σ ∧ 1 - ζ + σ ≤ uncertaintyCurve ζ σ ∧
      uncertaintyCurve ζ σ ≤ 1 := by
  have hζ0 : 0 < ζ := lt_of_lt_of_le hσ0 hσζ
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (le_div_iff₀ hζ0).mpr (mul_le_of_le_one_right hσ0.le hζ1)
  · rw [div_le_iff₀ hζ0]
    nlinarith [sq_nonneg (1 - ζ)]
  · rw [uncertaintyCurve_def]
    have ha : 0 ≤ Real.sqrt (ζ * σ) := Real.sqrt_nonneg _
    have hb : 0 ≤ Real.sqrt ((1 - ζ) * (1 - σ)) := Real.sqrt_nonneg _
    have hsq1 : Real.sqrt (ζ * σ) ^ 2 = ζ * σ :=
      Real.sq_sqrt (mul_nonneg hζ0.le hσ0.le)
    have hsq2 : Real.sqrt ((1 - ζ) * (1 - σ)) ^ 2 = (1 - ζ) * (1 - σ) :=
      Real.sq_sqrt (mul_nonneg (by linarith) (by linarith [hσζ, hζ1]))
    have hexpand :
        (Real.sqrt (ζ * σ) + Real.sqrt ((1 - ζ) * (1 - σ))) ^ 2 =
          (1 - ζ + σ) - 2 * (1 - ζ) * σ +
            2 * Real.sqrt (ζ * σ) * Real.sqrt ((1 - ζ) * (1 - σ)) := by
      calc
        (Real.sqrt (ζ * σ) + Real.sqrt ((1 - ζ) * (1 - σ))) ^ 2
            = Real.sqrt (ζ * σ) ^ 2 + Real.sqrt ((1 - ζ) * (1 - σ)) ^ 2 +
                2 * Real.sqrt (ζ * σ) * Real.sqrt ((1 - ζ) * (1 - σ)) := by ring
        _ = ζ * σ + (1 - ζ) * (1 - σ) +
              2 * Real.sqrt (ζ * σ) * Real.sqrt ((1 - ζ) * (1 - σ)) := by rw [hsq1, hsq2]
        _ = (1 - ζ + σ) - 2 * (1 - ζ) * σ +
              2 * Real.sqrt (ζ * σ) * Real.sqrt ((1 - ζ) * (1 - σ)) := by ring
    have hcross : (1 - ζ) * σ ≤ Real.sqrt (ζ * σ) * Real.sqrt ((1 - ζ) * (1 - σ)) := by
      have hsq_cross :
          ((1 - ζ) * σ) ^ 2 ≤ (Real.sqrt (ζ * σ) * Real.sqrt ((1 - ζ) * (1 - σ))) ^ 2 := by
        calc
          ((1 - ζ) * σ) ^ 2 ≤ (ζ * σ) * ((1 - ζ) * (1 - σ)) := by
            have hdiff :
                (ζ * σ) * ((1 - ζ) * (1 - σ)) - ((1 - ζ) * σ) ^ 2 =
                  σ * (1 - ζ) * (ζ - σ) := by ring
            have hnonneg : 0 ≤ σ * (1 - ζ) * (ζ - σ) :=
              mul_nonneg (mul_nonneg hσ0.le (by linarith)) (by linarith)
            linarith
          _ = Real.sqrt (ζ * σ) ^ 2 * Real.sqrt ((1 - ζ) * (1 - σ)) ^ 2 := by rw [hsq1, hsq2]
          _ = (Real.sqrt (ζ * σ) * Real.sqrt ((1 - ζ) * (1 - σ))) ^ 2 := (mul_pow _ _ 2).symm
      nlinarith [mul_nonneg (show 0 ≤ 1 - ζ by linarith) hσ0.le, mul_nonneg ha hb]
    linarith
  · rw [uncertaintyCurve_eq_cos_sub_sq ⟨hζ0.le, hζ1⟩ ⟨hσ0.le, hσζ.trans hζ1⟩]
    have habs := Real.abs_cos_le_one (Real.arccos (Real.sqrt σ) - Real.arccos (Real.sqrt ζ))
    rw [abs_le] at habs
    nlinarith

end UncertaintyCurve

/-! ### Lemma 1: Sandwiched Operator Uncertainty Relation -/

section LemmaOne

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma inner_conjTranspose_mul_mul (A M : Matrix n n ℂ) (x : EuclideanSpace ℂ n) :
    ⟪A.toEuclideanLin x, M.toEuclideanLin (A.toEuclideanLin x)⟫_ℂ =
      ⟪x, (Aᴴ * M * A).toEuclideanLin x⟫_ℂ := by
  rw [← LinearMap.adjoint_inner_right, ← toEuclideanLin_conjTranspose_eq_adjoint]
  congr 1
  apply WithLp.ofLp_injective 2
  simp [toLpLin_apply, Matrix.mul_assoc]

private lemma norm_sub_proj_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {x : E} (hx : ‖x‖ = 1) (w : E) :
    ‖w - ⟪x, w⟫_ℂ • x‖ ^ 2 = ‖w‖ ^ 2 - ‖⟪x, w⟫_ℂ‖ ^ 2 := by
  have hxx : ⟪x, x⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hx]
    norm_num
  have horth : ⟪w - ⟪x, w⟫_ℂ • x, ⟪x, w⟫_ℂ • x⟫_ℂ = 0 := by
    rw [inner_sub_left, inner_smul_left, inner_smul_right, inner_smul_right, hxx,
      ← inner_conj_symm w x]
    ring
  have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
  have hsum : w - ⟪x, w⟫_ℂ • x + ⟪x, w⟫_ℂ • x = w := sub_add_cancel _ _
  rw [hsum, norm_smul, hx, mul_one] at hpyth
  linarith

private lemma dilation_split_sq {f : n → ℝ} (hf0 : ∀ i, 0 ≤ f i) (hf1 : ∀ i, f i ≤ 1)
    (w : EuclideanSpace ℂ n) :
    ‖(vertexLocSqrt f).toEuclideanLin w‖ ^ 2 +
      ‖(vertexLocSqrt (fun i ↦ 1 - f i)).toEuclideanLin w‖ ^ 2 = ‖w‖ ^ 2 := by
  have h1 : ‖(vertexLocSqrt f).toEuclideanLin w‖ ^ 2 = ∑ i : n, f i * ‖w.ofLp i‖ ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [toLpLin_apply, vertexLocSqrt_def, mulVec_diagonal, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (hf0 i)]
  have h2 :
      ‖(vertexLocSqrt (fun i ↦ 1 - f i)).toEuclideanLin w‖ ^ 2 =
        ∑ i : n, (1 - f i) * ‖w.ofLp i‖ ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [toLpLin_apply, vertexLocSqrt_def, mulVec_diagonal, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (sub_nonneg.mpr (hf1 i))]
  rw [h1, h2, ← Finset.sum_add_distrib, EuclideanSpace.norm_eq,
    Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- Core Naimark-dilated quadratic-form inequality underlying Lemma 1: for any unit signal
`‖x‖ = 1`,
`ζ_f(x) * η^α_g(x) - √(ζ_f(x) (1 - ζ_f(x)) η^α_g(x) (1 - η^α_g(x))) ≤ √ζ_f(x) √η^α_g(x) √σ₁`. -/
theorem quad_prod_sub_sqrt_le_sqrt_sandwichedMaxEig [Nonempty n]
    {f : n → ℝ} (hf0 : ∀ i, 0 ≤ f i) (hf1 : ∀ i, f i ≤ 1)
    {F : Matrix n n ℂ} (hF : F ∈ unitaryGroup n ℂ)
    {gHat : n → ℝ} (hg0 : ∀ i, 0 ≤ gHat i) (hg1 : ∀ i, gHat i ≤ 1)
    {x : EuclideanSpace ℂ n} (hx : ‖x‖ = 1) :
    vertexLocMeasure f x * specLocMeasure F gHat x -
        Real.sqrt (vertexLocMeasure f x * (1 - vertexLocMeasure f x) *
          specLocMeasure F gHat x * (1 - specLocMeasure F gHat x)) ≤
      Real.sqrt (vertexLocMeasure f x) * Real.sqrt (specLocMeasure F gHat x) *
        Real.sqrt (sandwichedMaxEig f F gHat) := by
  let A := vertexLocSqrt f
  let A' := vertexLocSqrt (fun i ↦ 1 - f i)
  let B := specLocSqrt F gHat
  let B' := specLocSqrt F (fun i ↦ 1 - gHat i)
  let u := A.toEuclideanLin x
  let v := B.toEuclideanLin x
  let u₁ := A.toEuclideanLin u
  let u₂ := A'.toEuclideanLin u
  let v₁ := B.toEuclideanLin v
  let v₂ := B'.toEuclideanLin v
  set ζ := vertexLocMeasure f x
  set η := specLocMeasure F gHat x
  set σ₁ := sandwichedMaxEig f F gHat
  have hζ_mem : ζ ∈ Set.Icc 0 1 := vertexLocMeasure_mem_Icc hf0 hf1 x
  have hη_mem : η ∈ Set.Icc 0 1 := specLocMeasure_mem_Icc hF hg0 hg1 x
  have hu_sq : ‖u‖ ^ 2 = ζ := by
    have hH : Aᴴ = A := (vertexLocSqrt_isHermitian f).eq
    have hinner : ⟪u, u⟫_ℂ = ⟪x, (vertexLocOp f).toEuclideanLin x⟫_ℂ := by
      have h0 := inner_conjTranspose_mul_mul A (1 : Matrix n n ℂ) x
      simp only [toEuclideanLin, toLpLin_one, LinearMap.id_apply] at h0
      dsimp [u]
      rw [h0, Matrix.mul_one, hH, vertexLocSqrt_mul_self hf0]
    rw [inner_self_eq_norm_sq_to_K] at hinner
    have hre : ‖u‖ ^ 2 = (⟪x, (vertexLocOp f).toEuclideanLin x⟫_ℂ).re := by
      exact_mod_cast congrArg Complex.re hinner
    rw [hre, ← vertexLocMeasure_of_norm_eq_one f hx]
  have hv_sq : ‖v‖ ^ 2 = η := by
    simpa [v, B, hx] using norm_specLocSqrt_sq hF hg0 x
  have hu₁_le : ‖u₁‖ ^ 2 ≤ ζ := by
    have hsplit := dilation_split_sq hf0 hf1 u
    rw [hu_sq] at hsplit
    nlinarith [sq_nonneg ‖u₂‖]
  have hv₁_le : ‖v₁‖ ^ 2 ≤ η := by
    have hsplit : ‖v₁‖ ^ 2 + ‖v₂‖ ^ 2 = η := by
      rw [norm_specLocSqrt_sq hF hg0 v, norm_specLocSqrt_sq hF (fun i ↦ sub_nonneg.mpr (hg1 i)) v,
        specLocMeasure_eq_vertexLocMeasure_gfrft hF, specLocMeasure_eq_vertexLocMeasure_gfrft hF,
        vertexLocMeasure_eq_sum, vertexLocMeasure_eq_sum, norm_gfrft hF]
      by_cases hv0 : ‖v‖ = 0
      · rw [← hv_sq, hv0]
        ring
      · have hv_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_ne_zero hv0
        rw [div_mul_cancel₀ _ hv_pos.ne', div_mul_cancel₀ _ hv_pos.ne', ← Finset.sum_add_distrib]
        have hsum :
            ∑ i : n, (gHat i * ‖(gfrft F v).ofLp i‖ ^ 2 +
              (1 - gHat i) * ‖(gfrft F v).ofLp i‖ ^ 2) = ‖v‖ ^ 2 := by
          have h1 :
              ∑ i : n, (gHat i * ‖(gfrft F v).ofLp i‖ ^ 2 +
                (1 - gHat i) * ‖(gfrft F v).ofLp i‖ ^ 2) = ‖gfrft F v‖ ^ 2 := by
            rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)]
            refine Finset.sum_congr rfl fun i _ ↦ by ring
          rw [h1, norm_gfrft hF]
        rw [hsum, hv_sq]
    nlinarith [sq_nonneg ‖v₂‖]
  have hxu₁ : ⟪x, u₁⟫_ℂ = (ζ : ℂ) := by
    have hHA : Aᴴ = A := (vertexLocSqrt_isHermitian f).eq
    have h1 : ⟪A.toEuclideanLin x, u⟫_ℂ = ⟪u, u⟫_ℂ := rfl
    dsimp [u₁]
    rw [← LinearMap.adjoint_inner_left, ← toEuclideanLin_conjTranspose_eq_adjoint, hHA, h1]
    exact Complex.ext (by rw [inner_self_eq_norm_sq_to_K]; exact_mod_cast hu_sq)
      (inner_self_im (𝕜 := ℂ) u)
  have hxv₁ : ⟪x, v₁⟫_ℂ = (η : ℂ) := by
    have hHB : Bᴴ = B := (specLocSqrt_isHermitian F gHat).eq
    have h1 : ⟪B.toEuclideanLin x, v⟫_ℂ = ⟪v, v⟫_ℂ := rfl
    dsimp [v₁]
    rw [← LinearMap.adjoint_inner_left, ← toEuclideanLin_conjTranspose_eq_adjoint, hHB, h1]
    exact Complex.ext (by rw [inner_self_eq_norm_sq_to_K]; exact_mod_cast hv_sq)
      (inner_self_im (𝕜 := ℂ) v)
  have hu₁_perp_sq : ‖u₁ - (ζ : ℂ) • x‖ ^ 2 ≤ ζ * (1 - ζ) := by
    have h1 := norm_sub_proj_sq hx u₁
    rw [hxu₁, Complex.norm_real, Real.norm_of_nonneg hζ_mem.1] at h1
    nlinarith
  have hv₁_perp_sq : ‖v₁ - (η : ℂ) • x‖ ^ 2 ≤ η * (1 - η) := by
    have h1 := norm_sub_proj_sq hx v₁
    rw [hxv₁, Complex.norm_real, Real.norm_of_nonneg hη_mem.1] at h1
    nlinarith
  have hdecomp :
      ⟪u₁, v₁⟫_ℂ = ((ζ * η : ℝ) : ℂ) + ⟪u₁ - (ζ : ℂ) • x, v₁ - (η : ℂ) • x⟫_ℂ := by
    have hxx : ⟪x, x⟫_ℂ = 1 := by
      rw [inner_self_eq_norm_sq_to_K, hx]
      norm_num
    have hu₁x : ⟪u₁, x⟫_ℂ = (ζ : ℂ) := by
      rw [← inner_conj_symm, hxu₁, Complex.conj_ofReal]
    rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_right,
      inner_smul_left, inner_smul_right, hu₁x, hxv₁, hxx, Complex.conj_ofReal]
    push_cast
    ring
  have hupper : ‖⟪u₁, v₁⟫_ℂ‖ ≤ Real.sqrt ζ * Real.sqrt η * Real.sqrt σ₁ := by
    have hHA : Aᴴ = A := (vertexLocSqrt_isHermitian f).eq
    have hu₁v₁ : ⟪u₁, v₁⟫_ℂ = ⟪u, (A * B).toEuclideanLin v⟫_ℂ := by
      have hABv : (A * B).toEuclideanLin v = A.toEuclideanLin (B.toEuclideanLin v) := by
        apply WithLp.ofLp_injective 2
        simp [toLpLin_apply, mulVec_mulVec]
      dsimp [u₁, v₁]
      rw [hABv, ← LinearMap.adjoint_inner_right, ← toEuclideanLin_conjTranspose_eq_adjoint, hHA]
    have hnormAB : ‖A * B‖ = Real.sqrt σ₁ := by
      have hsq := sandwichedJointOp_l2_opNorm_eq_alt_norm_sq hf0 F gHat
      rw [← sandwichedMaxEig_eq_l2_opNorm hf0] at hsq
      have h1 : Real.sqrt σ₁ = Real.sqrt (‖A * B‖ ^ 2) := congrArg Real.sqrt hsq
      rw [Real.sqrt_sq (norm_nonneg _)] at h1
      exact h1.symm
    have hnorm_lin : ‖(A * B).toEuclideanLin v‖ ≤ ‖A * B‖ * ‖v‖ := by
      have hvec := l2_opNorm_mulVec (A * B) v
      simpa [toLpLin_apply] using hvec
    have hu_norm : ‖u‖ = Real.sqrt ζ := by
      have h1 : Real.sqrt ζ = Real.sqrt (‖u‖ ^ 2) := congrArg Real.sqrt hu_sq.symm
      rw [Real.sqrt_sq (norm_nonneg _)] at h1
      exact h1.symm
    have hv_norm : ‖v‖ = Real.sqrt η := by
      have h1 : Real.sqrt η = Real.sqrt (‖v‖ ^ 2) := congrArg Real.sqrt hv_sq.symm
      rw [Real.sqrt_sq (norm_nonneg _)] at h1
      exact h1.symm
    calc
      ‖⟪u₁, v₁⟫_ℂ‖ = ‖⟪u, (A * B).toEuclideanLin v⟫_ℂ‖ := by rw [hu₁v₁]
      _ ≤ ‖u‖ * ‖(A * B).toEuclideanLin v‖ := norm_inner_le_norm _ _
      _ ≤ ‖u‖ * (‖A * B‖ * ‖v‖) := mul_le_mul_of_nonneg_left hnorm_lin (norm_nonneg u)
      _ = Real.sqrt ζ * Real.sqrt η * Real.sqrt σ₁ := by rw [hu_norm, hv_norm, hnormAB]; ring
  have hlower :
      ζ * η - Real.sqrt (ζ * (1 - ζ) * η * (1 - η)) ≤ ‖⟪u₁, v₁⟫_ℂ‖ := by
    have htri :
        ‖((ζ * η : ℝ) : ℂ)‖ - ‖⟪u₁ - (ζ : ℂ) • x, v₁ - (η : ℂ) • x⟫_ℂ‖ ≤ ‖⟪u₁, v₁⟫_ℂ‖ := by
      have h1 := norm_sub_norm_le ((ζ * η : ℝ) : ℂ) (-⟪u₁ - (ζ : ℂ) • x, v₁ - (η : ℂ) • x⟫_ℂ)
      rw [sub_neg_eq_add, norm_neg, ← hdecomp] at h1
      exact h1
    have hζη_norm : ‖((ζ * η : ℝ) : ℂ)‖ = ζ * η := by
      rw [Complex.norm_real, Real.norm_of_nonneg (mul_nonneg hζ_mem.1 hη_mem.1)]
    have hcs :
        ‖⟪u₁ - (ζ : ℂ) • x, v₁ - (η : ℂ) • x⟫_ℂ‖ ≤
          Real.sqrt (ζ * (1 - ζ) * η * (1 - η)) := by
      calc
        ‖⟪u₁ - (ζ : ℂ) • x, v₁ - (η : ℂ) • x⟫_ℂ‖
            ≤ ‖u₁ - (ζ : ℂ) • x‖ * ‖v₁ - (η : ℂ) • x‖ := norm_inner_le_norm _ _
        _ ≤ Real.sqrt (ζ * (1 - ζ)) * Real.sqrt (η * (1 - η)) :=
            mul_le_mul (Real.le_sqrt_of_sq_le hu₁_perp_sq)
              (Real.le_sqrt_of_sq_le hv₁_perp_sq) (norm_nonneg _) (Real.sqrt_nonneg _)
        _ = Real.sqrt (ζ * (1 - ζ) * η * (1 - η)) := by
            rw [← Real.sqrt_mul (mul_nonneg hζ_mem.1 (by linarith [hζ_mem.2]))]
            ring_nf
    linarith
  exact hlower.trans hupper

/-- **Lemma 1 (angular form, `Eq. 27`)**: For any unit signal `‖x‖ = 1` (in particular when
$\sigma_1 \le \zeta_f(\mathbf{x})\,\eta^\alpha_g(\mathbf{x})$),
$\arccos\sqrt{\zeta_f(\mathbf{x})} + \arccos\sqrt{\eta^\alpha_g(\mathbf{x})} \ge
\arccos\sqrt{\sigma_1}$. -/
theorem arccos_sqrt_add_ge_of_sandwiched [Nonempty n]
    {f : n → ℝ} (hf0 : ∀ i, 0 ≤ f i) (hf1 : ∀ i, f i ≤ 1)
    {F : Matrix n n ℂ} (hF : F ∈ unitaryGroup n ℂ)
    {gHat : n → ℝ} (hg0 : ∀ i, 0 ≤ gHat i) (hg1 : ∀ i, gHat i ≤ 1)
    {x : EuclideanSpace ℂ n} (hx : ‖x‖ = 1) :
    Real.arccos (Real.sqrt (sandwichedMaxEig f F gHat)) ≤
      Real.arccos (Real.sqrt (vertexLocMeasure f x)) +
        Real.arccos (Real.sqrt (specLocMeasure F gHat x)) := by
  set ζ := vertexLocMeasure f x
  set η := specLocMeasure F gHat x
  set σ₁ := sandwichedMaxEig f F gHat
  have hζ : ζ ∈ Set.Icc 0 1 := vertexLocMeasure_mem_Icc hf0 hf1 x
  have hη : η ∈ Set.Icc 0 1 := specLocMeasure_mem_Icc hF hg0 hg1 x
  have hσ : σ₁ ∈ Set.Icc 0 1 := sandwichedMaxEig_mem_Icc hf0 hf1 hF hg0 hg1
  set θ := Real.arccos (Real.sqrt ζ)
  set φ := Real.arccos (Real.sqrt η)
  set ψ := Real.arccos (Real.sqrt σ₁)
  have hζ0 : 0 ≤ Real.sqrt ζ := Real.sqrt_nonneg ζ
  have hζ1 : Real.sqrt ζ ≤ 1 := Real.sqrt_le_one.mpr hζ.2
  have hη0 : 0 ≤ Real.sqrt η := Real.sqrt_nonneg η
  have hη1 : Real.sqrt η ≤ 1 := Real.sqrt_le_one.mpr hη.2
  have hσ0 : 0 ≤ Real.sqrt σ₁ := Real.sqrt_nonneg σ₁
  have hσ1 : Real.sqrt σ₁ ≤ 1 := Real.sqrt_le_one.mpr hσ.2
  have hθ : θ ∈ Set.Icc 0 (Real.pi / 2) :=
    ⟨Real.arccos_nonneg _, Real.arccos_le_pi_div_two.mpr hζ0⟩
  have hφ : φ ∈ Set.Icc 0 (Real.pi / 2) :=
    ⟨Real.arccos_nonneg _, Real.arccos_le_pi_div_two.mpr hη0⟩
  have hψ : ψ ∈ Set.Icc 0 (Real.pi / 2) :=
    ⟨Real.arccos_nonneg _, Real.arccos_le_pi_div_two.mpr hσ0⟩
  have hcos_θ : Real.cos θ = Real.sqrt ζ := Real.cos_arccos (by linarith) hζ1
  have hcos_φ : Real.cos φ = Real.sqrt η := Real.cos_arccos (by linarith) hη1
  have hcos_ψ : Real.cos ψ = Real.sqrt σ₁ := Real.cos_arccos (by linarith) hσ1
  have hsin_θ : Real.sin θ = Real.sqrt (1 - ζ) := by
    rw [Real.sin_arccos, Real.sq_sqrt hζ.1]
  have hsin_φ : Real.sin φ = Real.sqrt (1 - η) := by
    rw [Real.sin_arccos, Real.sq_sqrt hη.1]
  have hcore := quad_prod_sub_sqrt_le_sqrt_sandwichedMaxEig hf0 hf1 hF hg0 hg1 hx
  have hsqrt_id :
      Real.sqrt (ζ * (1 - ζ) * η * (1 - η)) =
        Real.cos θ * Real.sin θ * Real.cos φ * Real.sin φ := by
    rw [hcos_θ, hsin_θ, hcos_φ, hsin_φ, ← Real.sqrt_mul hζ.1,
      ← Real.sqrt_mul (mul_nonneg hζ.1 (by linarith [hζ.2])),
      ← Real.sqrt_mul (mul_nonneg (mul_nonneg hζ.1 (by linarith [hζ.2])) hη.1)]
  have htrig_ineq :
      Real.cos θ * Real.cos φ * Real.cos (θ + φ) ≤
        Real.cos θ * Real.cos φ * Real.cos ψ := by
    have h1 :
        Real.cos θ * Real.cos φ * Real.cos (θ + φ) =
          ζ * η - Real.sqrt (ζ * (1 - ζ) * η * (1 - η)) := by
      rw [Real.cos_add, hsqrt_id]
      have hζ_eq : Real.cos θ ^ 2 = ζ := by rw [hcos_θ, Real.sq_sqrt hζ.1]
      have hη_eq : Real.cos φ ^ 2 = η := by rw [hcos_φ, Real.sq_sqrt hη.1]
      nlinarith
    rw [h1, hcos_θ, hcos_φ, hcos_ψ]
    exact hcore
  by_cases hsum_gt : Real.pi / 2 ≤ θ + φ
  · exact hψ.2.trans hsum_gt
  · push Not at hsum_gt
    have hcos_θ_pos : 0 < Real.cos θ := by
      rw [hcos_θ]
      by_contra h0
      push Not at h0
      have hζ_zero : ζ = 0 := by nlinarith [hζ.1, Real.sq_sqrt hζ.1]
      have hθ_eq : θ = Real.pi / 2 := by simp [θ, hζ_zero]
      linarith [hφ.1]
    have hcos_φ_pos : 0 < Real.cos φ := by
      rw [hcos_φ]
      by_contra h0
      push Not at h0
      have hη_zero : η = 0 := by nlinarith [hη.1, Real.sq_sqrt hη.1]
      have hφ_eq : φ = Real.pi / 2 := by simp [φ, hη_zero]
      linarith [hθ.1]
    have hcos_le : Real.cos (θ + φ) ≤ Real.cos ψ :=
      le_of_mul_le_mul_left htrig_ineq (mul_pos hcos_θ_pos hcos_φ_pos)
    exact cos_le_cos_imp_ge (add_nonneg hθ.1 hφ.1)
      (by linarith [hψ.2, Real.pi_pos]) hcos_le

/-- **Lemma 1 (closed-form upper bound, `Eq. 28`)**: For any unit signal `‖x‖ = 1` with
$\sigma_1 \le \zeta_f(\mathbf{x})\,\eta^\alpha_g(\mathbf{x})$,
$\eta^\alpha_g(\mathbf{x}) \le \gamma(\zeta_f(\mathbf{x}); \sigma_1)$. -/
theorem specLocMeasure_le_uncertaintyCurve [Nonempty n]
    {f : n → ℝ} (hf0 : ∀ i, 0 ≤ f i) (hf1 : ∀ i, f i ≤ 1)
    {F : Matrix n n ℂ} (hF : F ∈ unitaryGroup n ℂ)
    {gHat : n → ℝ} (hg0 : ∀ i, 0 ≤ gHat i) (hg1 : ∀ i, gHat i ≤ 1)
    {x : EuclideanSpace ℂ n} (hx : ‖x‖ = 1)
    (hprod : sandwichedMaxEig f F gHat ≤ vertexLocMeasure f x * specLocMeasure F gHat x) :
    specLocMeasure F gHat x ≤
      uncertaintyCurve (vertexLocMeasure f x) (sandwichedMaxEig f F gHat) :=
  (arccos_sqrt_add_ge_iff_le_uncertaintyCurve
    (vertexLocMeasure_mem_Icc hf0 hf1 x)
    (specLocMeasure_mem_Icc hF hg0 hg1 x)
    (sandwichedMaxEig_mem_Icc hf0 hf1 hF hg0 hg1) hprod).mp
    (arccos_sqrt_add_ge_of_sandwiched hf0 hf1 hF hg0 hg1 hx)

/-- **Lemma 1 (operator-norm-squared formulation, `one-column.tex:579`)**: With
$\tilde{\zeta}_f(\mathbf{x}) = \|\mathbf{D}_f \mathbf{x}\|_2^2$ and
$\tilde{\eta}^\alpha_g(\mathbf{x}) = \|\mathbf{B}^\alpha_g \mathbf{x}\|_2^2$, if
$\sigma_1 \le \tilde{\zeta}_f(\mathbf{x})\,\tilde{\eta}^\alpha_g(\mathbf{x})$, then both
the angular inequality and the curve bound $\tilde{\eta}^\alpha_g(\mathbf{x}) \le
\gamma(\tilde{\zeta}_f(\mathbf{x}); \sigma_1)$ hold. -/
theorem arccos_sqrt_normSq_add_ge [Nonempty n]
    {f : n → ℝ} (hf0 : ∀ i, 0 ≤ f i) (hf1 : ∀ i, f i ≤ 1)
    {F : Matrix n n ℂ} (hF : F ∈ unitaryGroup n ℂ)
    {gHat : n → ℝ} (hg0 : ∀ i, 0 ≤ gHat i) (hg1 : ∀ i, gHat i ≤ 1)
    {x : EuclideanSpace ℂ n} (hx : ‖x‖ = 1)
    (hprod : sandwichedMaxEig f F gHat ≤
      ‖(vertexLocOp f).toEuclideanLin x‖ ^ 2 * ‖(specLocOp F gHat).toEuclideanLin x‖ ^ 2) :
    Real.arccos (Real.sqrt (sandwichedMaxEig f F gHat)) ≤
      Real.arccos (Real.sqrt (‖(vertexLocOp f).toEuclideanLin x‖ ^ 2)) +
        Real.arccos (Real.sqrt (‖(specLocOp F gHat).toEuclideanLin x‖ ^ 2)) ∧
      ‖(specLocOp F gHat).toEuclideanLin x‖ ^ 2 ≤
        uncertaintyCurve (‖(vertexLocOp f).toEuclideanLin x‖ ^ 2)
          (sandwichedMaxEig f F gHat) := by
  set zt := ‖(vertexLocOp f).toEuclideanLin x‖ ^ 2
  set et := ‖(specLocOp F gHat).toEuclideanLin x‖ ^ 2
  have hzt_le : zt ≤ vertexLocMeasure f x := by
    rw [vertexLocMeasure_eq_sum, hx, one_pow, div_one]
    have hnorm_sq : zt = ∑ i : n, ‖(f i : ℂ) * x.ofLp i‖ ^ 2 := by
      dsimp [zt]
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)]
      simp [toLpLin_apply, vertexLocOp_mulVec]
    rw [hnorm_sq]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hf0 i), mul_pow]
    have hfi : f i ^ 2 ≤ f i := by nlinarith [hf0 i, hf1 i]
    exact mul_le_mul_of_nonneg_right hfi (sq_nonneg _)
  have het_le : et ≤ specLocMeasure F gHat x := by
    have hF1 : F * Fᴴ = 1 := by simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hF
    have hnorm_eq : ‖(specLocOp F gHat).toEuclideanLin x‖ =
        ‖(vertexLocOp gHat).toEuclideanLin (gfrft F x)‖ := by
      have h1 : (specLocOp F gHat).toEuclideanLin x =
          invGfrft F ((vertexLocOp gHat).toEuclideanLin (gfrft F x)) := by
        apply WithLp.ofLp_injective 2
        simp [specLocOp_def, invGfrft_def, gfrft_def, toLpLin_apply, Matrix.mul_assoc,
          mulVec_mulVec]
      rw [h1]
      have hinv_norm : ∀ y : EuclideanSpace ℂ n, ‖invGfrft F y‖ = ‖y‖ := by
        intro y
        have hsq : ‖invGfrft F y‖ ^ 2 = ‖y‖ ^ 2 := by
          have hinner : ⟪invGfrft F y, invGfrft F y⟫_ℂ = ⟪y, y⟫_ℂ := by
            have h0 := inner_conjTranspose_mul_mul Fᴴ (1 : Matrix n n ℂ) y
            simp only [toEuclideanLin, toLpLin_one, LinearMap.id_apply] at h0
            rw [invGfrft_def, h0, Matrix.mul_one, conjTranspose_conjTranspose, hF1]
            simp only [toLpLin_one, LinearMap.id_apply]
          rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at hinner
          exact_mod_cast hinner
        nlinarith [norm_nonneg (invGfrft F y), norm_nonneg y]
      exact hinv_norm _
    rw [specLocMeasure_eq_vertexLocMeasure_gfrft hF, vertexLocMeasure_eq_sum, norm_gfrft hF, hx,
      one_pow, div_one]
    have hsq : et = ∑ i : n, ‖(gHat i : ℂ) * (gfrft F x).ofLp i‖ ^ 2 := by
      dsimp [et]
      rw [hnorm_eq, EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)]
      simp [toLpLin_apply, vertexLocOp_mulVec]
    rw [hsq]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hg0 i), mul_pow]
    have hgi : gHat i ^ 2 ≤ gHat i := by nlinarith [hg0 i, hg1 i]
    exact mul_le_mul_of_nonneg_right hgi (sq_nonneg _)
  have hprod' : sandwichedMaxEig f F gHat ≤ vertexLocMeasure f x * specLocMeasure F gHat x :=
    hprod.trans (mul_le_mul hzt_le het_le (sq_nonneg _) (vertexLocMeasure_mem_Icc hf0 hf1 x).1)
  have hang0 := arccos_sqrt_add_ge_of_sandwiched hf0 hf1 hF hg0 hg1 hx
  have hang_zt :
      Real.arccos (Real.sqrt (vertexLocMeasure f x)) ≤ Real.arccos (Real.sqrt zt) :=
    Real.arccos_le_arccos (Real.sqrt_le_sqrt hzt_le)
  have hang_et :
      Real.arccos (Real.sqrt (specLocMeasure F gHat x)) ≤ Real.arccos (Real.sqrt et) :=
    Real.arccos_le_arccos (Real.sqrt_le_sqrt het_le)
  have hang : Real.arccos (Real.sqrt (sandwichedMaxEig f F gHat)) ≤
      Real.arccos (Real.sqrt zt) + Real.arccos (Real.sqrt et) := by linarith
  have hzt_mem : zt ∈ Set.Icc 0 1 :=
    ⟨sq_nonneg _, hzt_le.trans (vertexLocMeasure_mem_Icc hf0 hf1 x).2⟩
  have het_mem : et ∈ Set.Icc 0 1 :=
    ⟨sq_nonneg _, het_le.trans (specLocMeasure_mem_Icc hF hg0 hg1 x).2⟩
  exact ⟨hang, (arccos_sqrt_add_ge_iff_le_uncertaintyCurve hzt_mem het_mem
    (sandwichedMaxEig_mem_Icc hf0 hf1 hF hg0 hg1) hprod).mp hang⟩

end LemmaOne

/-! ### Theorem 3: Four-Corner Uncertainty Region Characterization -/

section ComplementaryFilters

variable {n : Type*}

/-- The complementary filter $\bar{f}_i := 1 - f_i$ (`one-column.tex:636`). -/
def compFilter (f : n → ℝ) : n → ℝ :=
  fun i ↦ 1 - f i

/-- Definitional expansion of `compFilter`. -/
theorem compFilter_def (f : n → ℝ) : compFilter f = fun i ↦ 1 - f i := by rfl

/-- If `0 ≤ f i ≤ 1`, then `0 ≤ compFilter f i ≤ 1`. -/
theorem compFilter_mem_Icc {f : n → ℝ} (hf0 : ∀ i, 0 ≤ f i) (hf1 : ∀ i, f i ≤ 1) (i : n) :
    compFilter f i ∈ Set.Icc 0 1 := by
  dsimp [compFilter]
  exact ⟨by linarith [hf1 i], by linarith [hf0 i]⟩

end ComplementaryFilters

section TheoremThree

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- For any unit signal `‖x‖ = 1`,
`vertexLocMeasure (compFilter f) x = 1 - vertexLocMeasure f x`. -/
theorem vertexLocMeasure_compFilter (f : n → ℝ) {x : EuclideanSpace ℂ n} (hx : ‖x‖ = 1) :
    vertexLocMeasure (compFilter f) x = 1 - vertexLocMeasure f x := by
  have hnorm_sq : ∑ i : n, ‖x.ofLp i‖ ^ 2 = 1 := by
    have h1 : ‖x‖ ^ 2 = ∑ i : n, ‖x.ofLp i‖ ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)]
    rw [hx, one_pow] at h1
    exact h1.symm
  rw [vertexLocMeasure_eq_sum, vertexLocMeasure_eq_sum, hx, one_pow, div_one, div_one]
  simp only [compFilter_def, sub_mul, Finset.sum_sub_distrib, one_mul, hnorm_sq]

/-- For unitary `F` and unit signal `‖x‖ = 1`,
`specLocMeasure F (compFilter gHat) x = 1 - specLocMeasure F gHat x`. -/
theorem specLocMeasure_compFilter {F : Matrix n n ℂ} (hF : F ∈ unitaryGroup n ℂ)
    (gHat : n → ℝ) {x : EuclideanSpace ℂ n} (hx : ‖x‖ = 1) :
    specLocMeasure F (compFilter gHat) x = 1 - specLocMeasure F gHat x := by
  rw [specLocMeasure_eq_vertexLocMeasure_gfrft hF, specLocMeasure_eq_vertexLocMeasure_gfrft hF,
    vertexLocMeasure_compFilter gHat (by rw [norm_gfrft hF, hx])]

/-- The four-corner sandwiched uncertainty region (`Theorem 3`, `Eq. 31`) corresponding to
applying Lemma 1 to the four filter pairs `(f, g)`, `(f, ḡ)`, `(f̄, g)`, and `(f̄, ḡ)`. -/
def fourCornerUncertaintyRegion [Nonempty n]
    (f : n → ℝ) (F : Matrix n n ℂ) (gHat : n → ℝ) : Set (ℝ × ℝ) :=
  {p ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 |
    (sandwichedMaxEig f F gHat ≤ p.1 * p.2 →
      p.2 ≤ uncertaintyCurve p.1 (sandwichedMaxEig f F gHat)) ∧
    (sandwichedMaxEig f F (compFilter gHat) ≤ p.1 * (1 - p.2) →
      1 - p.2 ≤ uncertaintyCurve p.1 (sandwichedMaxEig f F (compFilter gHat))) ∧
    (sandwichedMaxEig (compFilter f) F gHat ≤ (1 - p.1) * p.2 →
      p.2 ≤ uncertaintyCurve (1 - p.1) (sandwichedMaxEig (compFilter f) F gHat)) ∧
    (sandwichedMaxEig (compFilter f) F (compFilter gHat) ≤ (1 - p.1) * (1 - p.2) →
      1 - p.2 ≤ uncertaintyCurve (1 - p.1)
        (sandwichedMaxEig (compFilter f) F (compFilter gHat)))}

/-- **Theorem 3 (universal containment)**: Every achievable localization pair
$(\zeta_f(\mathbf{x}), \eta^\alpha_g(\mathbf{x})) \in \Gamma(\mathbf{D}_f, \mathbf{B}^\alpha_g)$
lies in `fourCornerUncertaintyRegion f F gHat`. -/
theorem admissibleRegion_subset_fourCornerUncertaintyRegion [Nonempty n]
    {f : n → ℝ} (hf0 : ∀ i, 0 ≤ f i) (hf1 : ∀ i, f i ≤ 1)
    {F : Matrix n n ℂ} (hF : F ∈ unitaryGroup n ℂ)
    {gHat : n → ℝ} (hg0 : ∀ i, 0 ≤ gHat i) (hg1 : ∀ i, gHat i ≤ 1) :
    admissibleRegion f F gHat ⊆ fourCornerUncertaintyRegion f F gHat := by
  intro p hp
  obtain ⟨x, hx, rfl⟩ := mem_admissibleRegion_iff.mp hp
  have hfbar0 : ∀ i, 0 ≤ compFilter f i := fun i ↦ (compFilter_mem_Icc hf0 hf1 i).1
  have hfbar1 : ∀ i, compFilter f i ≤ 1 := fun i ↦ (compFilter_mem_Icc hf0 hf1 i).2
  have hgbar0 : ∀ i, 0 ≤ compFilter gHat i := fun i ↦ (compFilter_mem_Icc hg0 hg1 i).1
  have hgbar1 : ∀ i, compFilter gHat i ≤ 1 := fun i ↦ (compFilter_mem_Icc hg0 hg1 i).2
  refine ⟨⟨vertexLocMeasure_mem_Icc hf0 hf1 x, specLocMeasure_mem_Icc hF hg0 hg1 x⟩,
    ?_, ?_, ?_, ?_⟩
  · intro hprod
    exact specLocMeasure_le_uncertaintyCurve hf0 hf1 hF hg0 hg1 hx hprod
  · intro hprod
    have hcomp := specLocMeasure_compFilter hF gHat hx
    rw [← hcomp] at hprod ⊢
    exact specLocMeasure_le_uncertaintyCurve hf0 hf1 hF hgbar0 hgbar1 hx hprod
  · intro hprod
    have hcomp := vertexLocMeasure_compFilter f hx
    rw [← hcomp] at hprod ⊢
    exact specLocMeasure_le_uncertaintyCurve hfbar0 hfbar1 hF hg0 hg1 hx hprod
  · intro hprod
    have hcompf := vertexLocMeasure_compFilter f hx
    have hcompg := specLocMeasure_compFilter hF gHat hx
    rw [← hcompf, ← hcompg] at hprod ⊢
    exact specLocMeasure_le_uncertaintyCurve hfbar0 hfbar1 hF hgbar0 hgbar1 hx hprod

/-- **Theorem 3 (existential statement, `one-column.tex:645-648`)**: On a nonempty vertex set,
there exists a unit signal `‖x‖ = 1` whose localization pair lies in
`fourCornerUncertaintyRegion f F gHat`. -/
theorem exists_signal_mem_fourCornerUncertaintyRegion [Nonempty n]
    {f : n → ℝ} (hf0 : ∀ i, 0 ≤ f i) (hf1 : ∀ i, f i ≤ 1)
    {F : Matrix n n ℂ} (hF : F ∈ unitaryGroup n ℂ)
    {gHat : n → ℝ} (hg0 : ∀ i, 0 ≤ gHat i) (hg1 : ∀ i, gHat i ≤ 1) :
    ∃ x : EuclideanSpace ℂ n, ‖x‖ = 1 ∧
      (vertexLocMeasure f x, specLocMeasure F gHat x) ∈ fourCornerUncertaintyRegion f F gHat := by
  obtain ⟨i₀⟩ := ‹Nonempty n›
  let x : EuclideanSpace ℂ n := EuclideanSpace.single i₀ 1
  have hx : ‖x‖ = 1 := by simp [x]
  exact ⟨x, hx, admissibleRegion_subset_fourCornerUncertaintyRegion hf0 hf1 hF hg0 hg1
    (mem_admissibleRegion_iff.mpr ⟨x, hx, rfl⟩)⟩

end TheoremThree

/-! ### Spectral Truncation Error Bounds (Markov & Chebyshev Types) -/

section SpectralTruncation

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma norm_sum_smul_basis_sq {m : Type*} [Fintype m]
    (b : OrthonormalBasis m ℂ (EuclideanSpace ℂ m)) (s : Finset m) (c : m → ℂ) :
    ‖∑ i ∈ s, c i • b i‖ ^ 2 = ∑ i ∈ s, ‖c i‖ ^ 2 := by
  classical
  have horth := orthonormal_iff_ite.mp b.orthonormal
  have hinner :
      ⟪∑ i ∈ s, c i • b i, ∑ i ∈ s, c i • b i⟫_ℂ = ((∑ i ∈ s, ‖c i‖ ^ 2 : ℝ) : ℂ) := by
    rw [sum_inner, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [inner_sum]
    refine (Finset.sum_eq_single_of_mem i hi fun j _ hji ↦ ?_).trans ?_
    · rw [inner_smul_left, inner_smul_right, horth i j]
      simp [hji.symm]
    · rw [inner_smul_left, inner_smul_right, horth i i]
      simp only [↓reduceIte, mul_one, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [inner_self_eq_norm_sq_to_K] at hinner
  exact_mod_cast congrArg Complex.re hinner

/-- **Markov-type spectral truncation inequality (`Eq. 33` and `Eq. 45`)**:
For any Hermitian operator `H` with eigenbasis `ψ = hH.eigenvectorBasis`, eigenvalues
`hH.eigenvalues`, upper eigenvalue bound `hH.eigenvalues i ≤ lmax`, threshold `τ < lmax`, and
retained index set `I_τ = {i | τ ≤ hH.eigenvalues i}`, the squared truncation residual is bounded
by `(lmax * ‖x‖ ^ 2 - (⟪x, H.toEuclideanLin x⟫_ℂ).re) / (lmax - τ)`. -/
theorem hermitian_spectral_truncation_markov {H : Matrix n n ℂ} (hH : H.IsHermitian)
    {lmax τ : ℝ} (hle : ∀ i, hH.eigenvalues i ≤ lmax) (hτ : τ < lmax)
    (x : EuclideanSpace ℂ n) :
    ‖x - ∑ i ∈ Finset.univ.filter (fun i ↦ τ ≤ hH.eigenvalues i),
      ⟪hH.eigenvectorBasis i, x⟫_ℂ • hH.eigenvectorBasis i‖ ^ 2 ≤
      (lmax * ‖x‖ ^ 2 - (⟪x, H.toEuclideanLin x⟫_ℂ).re) / (lmax - τ) := by
  let b := hH.eigenvectorBasis
  let Iτ := Finset.univ.filter (fun i ↦ τ ≤ hH.eigenvalues i)
  let Iτc := Finset.univ.filter (fun i ↦ ¬ τ ≤ hH.eigenvalues i)
  have hsum_all : ∑ i : n, ⟪b i, x⟫_ℂ • b i = x := by
    simpa [b.repr_apply_apply] using b.sum_repr x
  have hsplit : x - ∑ i ∈ Iτ, ⟪b i, x⟫_ℂ • b i = ∑ i ∈ Iτc, ⟪b i, x⟫_ℂ • b i := by
    have hpart : ∑ i ∈ Iτ, ⟪b i, x⟫_ℂ • b i + ∑ i ∈ Iτc, ⟪b i, x⟫_ℂ • b i = x := by
      rw [Finset.sum_filter_add_sum_filter_not, hsum_all]
    exact (eq_sub_of_add_eq' hpart).symm
  have horth_sum :
      ‖∑ i ∈ Iτc, ⟪b i, x⟫_ℂ • b i‖ ^ 2 = ∑ i ∈ Iτc, ‖⟪b i, x⟫_ℂ‖ ^ 2 :=
    norm_sum_smul_basis_sq b Iτc _
  have hnorm_parseval : ‖x‖ ^ 2 = ∑ i : n, ‖⟪b i, x⟫_ℂ‖ ^ 2 := by
    rw [← norm_sum_smul_basis_sq b Finset.univ _, hsum_all]
  have hquad_spec :
      (⟪x, H.toEuclideanLin x⟫_ℂ).re = ∑ i : n, hH.eigenvalues i * ‖⟪b i, x⟫_ℂ‖ ^ 2 := by
    have hHx : H.toEuclideanLin x = ∑ i : n, ((hH.eigenvalues i : ℂ) * ⟪b i, x⟫_ℂ) • b i := by
      calc
        H.toEuclideanLin x = H.toEuclideanLin (∑ i : n, ⟪b i, x⟫_ℂ • b i) := by rw [hsum_all]
        _ = ∑ i : n, ⟪b i, x⟫_ℂ • H.toEuclideanLin (b i) := by
            rw [map_sum]
            refine Finset.sum_congr rfl fun i _ ↦ map_smul _ _ _
        _ = ∑ i : n, ((hH.eigenvalues i : ℂ) * ⟪b i, x⟫_ℂ) • b i := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            have heig : H.toEuclideanLin (b i) = (hH.eigenvalues i : ℂ) • b i := by
              apply WithLp.ofLp_injective 2
              simpa [toLpLin_apply, b] using hH.mulVec_eigenvectorBasis i
            rw [heig, smul_smul, mul_comm]
    rw [hHx, inner_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_smul_right]
    have hmul : ((hH.eigenvalues i : ℂ) * ⟪b i, x⟫_ℂ) * ⟪x, b i⟫_ℂ =
        (hH.eigenvalues i : ℂ) * (⟪b i, x⟫_ℂ * starRingEnd ℂ ⟪b i, x⟫_ℂ) := by
      rw [← inner_conj_symm x (b i)]
      ring
    rw [hmul, Complex.re_ofReal_mul, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  have hgap :
      (lmax - τ) * ∑ i ∈ Iτc, ‖⟪b i, x⟫_ℂ‖ ^ 2 ≤
        lmax * ‖x‖ ^ 2 - (⟪x, H.toEuclideanLin x⟫_ℂ).re := by
    rw [hnorm_parseval, hquad_spec, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    calc
      ∑ i ∈ Iτc, (lmax - τ) * ‖⟪b i, x⟫_ℂ‖ ^ 2
          ≤ ∑ i ∈ Iτc, (lmax * ‖⟪b i, x⟫_ℂ‖ ^ 2 - hH.eigenvalues i * ‖⟪b i, x⟫_ℂ‖ ^ 2) := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            have hlt : hH.eigenvalues i < τ := not_le.mp (Finset.mem_filter.mp hi).2
            nlinarith [sq_nonneg ‖⟪b i, x⟫_ℂ‖]
      _ ≤ ∑ i : n, (lmax * ‖⟪b i, x⟫_ℂ‖ ^ 2 - hH.eigenvalues i * ‖⟪b i, x⟫_ℂ‖ ^ 2) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun i _ _ ↦ ?_
            nlinarith [hle i, sq_nonneg ‖⟪b i, x⟫_ℂ‖]
  rw [hsplit, horth_sum]
  exact (le_div_iff₀' (sub_pos.mpr hτ)).mpr hgap

/-- **Chebyshev-type spectral concentration inequality (`Eq. 35` and `Eq. 47`)**:
For any Hermitian operator `H`, center `μ : ℝ`, radius `a > 0`, and band set
`I_{μ, a} = {i | |hH.eigenvalues i - μ| ≤ a}`, the squared residual outside `I_{μ, a}` is
bounded by `((⟪x, ((H - (μ : ℂ) • 1) ^ 2).toEuclideanLin x⟫_ℂ).re) / a ^ 2`. -/
theorem hermitian_spectral_truncation_chebyshev {H : Matrix n n ℂ} (hH : H.IsHermitian)
    (μ : ℝ) {a : ℝ} (ha : 0 < a) (x : EuclideanSpace ℂ n) :
    ‖x - ∑ i ∈ Finset.univ.filter (fun i ↦ |hH.eigenvalues i - μ| ≤ a),
      ⟪hH.eigenvectorBasis i, x⟫_ℂ • hH.eigenvectorBasis i‖ ^ 2 ≤
      (⟪x, ((H - (μ : ℂ) • (1 : Matrix n n ℂ)) ^ 2).toEuclideanLin x⟫_ℂ).re / a ^ 2 := by
  let b := hH.eigenvectorBasis
  let Ia := Finset.univ.filter (fun i ↦ |hH.eigenvalues i - μ| ≤ a)
  let Iac := Finset.univ.filter (fun i ↦ ¬ |hH.eigenvalues i - μ| ≤ a)
  have hsum_all : ∑ i : n, ⟪b i, x⟫_ℂ • b i = x := by
    simpa [b.repr_apply_apply] using b.sum_repr x
  have hsplit : x - ∑ i ∈ Ia, ⟪b i, x⟫_ℂ • b i = ∑ i ∈ Iac, ⟪b i, x⟫_ℂ • b i := by
    have hpart : ∑ i ∈ Ia, ⟪b i, x⟫_ℂ • b i + ∑ i ∈ Iac, ⟪b i, x⟫_ℂ • b i = x := by
      rw [Finset.sum_filter_add_sum_filter_not, hsum_all]
    exact (eq_sub_of_add_eq' hpart).symm
  have horth_sum :
      ‖∑ i ∈ Iac, ⟪b i, x⟫_ℂ • b i‖ ^ 2 = ∑ i ∈ Iac, ‖⟪b i, x⟫_ℂ‖ ^ 2 :=
    norm_sum_smul_basis_sq b Iac _
  let M : Matrix n n ℂ := H - (μ : ℂ) • (1 : Matrix n n ℂ)
  have hM_herm : M.IsHermitian := by
    have h1 : ((μ : ℂ) • (1 : Matrix n n ℂ)).IsHermitian := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij, Ne.symm hij]
    exact hH.sub h1
  have hvar :
      (⟪x, (M ^ 2).toEuclideanLin x⟫_ℂ).re =
        ∑ i : n, (hH.eigenvalues i - μ) ^ 2 * ‖⟪b i, x⟫_ℂ‖ ^ 2 := by
    have horth := orthonormal_iff_ite.mp b.orthonormal
    have hMx :
        M.toEuclideanLin x =
          ∑ i : n, (((hH.eigenvalues i - μ : ℝ) : ℂ) * ⟪b i, x⟫_ℂ) • b i := by
      calc
        M.toEuclideanLin x = M.toEuclideanLin (∑ i : n, ⟪b i, x⟫_ℂ • b i) := by rw [hsum_all]
        _ = ∑ i : n, ⟪b i, x⟫_ℂ • M.toEuclideanLin (b i) := by
            rw [map_sum]
            refine Finset.sum_congr rfl fun i _ ↦ map_smul _ _ _
        _ = ∑ i : n, (((hH.eigenvalues i - μ : ℝ) : ℂ) * ⟪b i, x⟫_ℂ) • b i := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            have heig : M.toEuclideanLin (b i) = ((hH.eigenvalues i - μ : ℝ) : ℂ) • b i := by
              apply WithLp.ofLp_injective 2
              have hHmul : H *ᵥ (b i).ofLp = (hH.eigenvalues i : ℂ) • (b i).ofLp := by
                simpa [b] using hH.mulVec_eigenvectorBasis i
              dsimp [M]
              simp [sub_mulVec, smul_mulVec, one_mulVec, hHmul, sub_smul]
            rw [heig, smul_smul, mul_comm]
    have hinner_sq :
        ⟪x, (M ^ 2).toEuclideanLin x⟫_ℂ = ⟪M.toEuclideanLin x, M.toEuclideanLin x⟫_ℂ := by
      have h0 := inner_conjTranspose_mul_mul M (1 : Matrix n n ℂ) x
      simp only [toEuclideanLin, toLpLin_one, LinearMap.id_apply] at h0
      rw [sq, h0, Matrix.mul_one, hM_herm.eq]
    rw [hinner_sq, hMx, inner_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [sum_inner]
    have hdiag :
        ∑ j : n, ⟪(((hH.eigenvalues j - μ : ℝ) : ℂ) * ⟪b j, x⟫_ℂ) • b j,
          (((hH.eigenvalues i - μ : ℝ) : ℂ) * ⟪b i, x⟫_ℂ) • b i⟫_ℂ =
          (((hH.eigenvalues i - μ) ^ 2 : ℝ) : ℂ) *
            (⟪b i, x⟫_ℂ * starRingEnd ℂ ⟪b i, x⟫_ℂ) := by
      refine (Finset.sum_eq_single_of_mem i (Finset.mem_univ i) fun j _ hji ↦ ?_).trans ?_
      · rw [inner_smul_left, inner_smul_right, horth j i]
        simp [hji]
      · rw [inner_smul_left, inner_smul_right, horth i i]
        simp only [↓reduceIte, mul_one, map_mul, Complex.conj_ofReal]
        push_cast
        ring
    rw [hdiag, Complex.re_ofReal_mul, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      Complex.ofReal_re]
  have hgap :
      a ^ 2 * ∑ i ∈ Iac, ‖⟪b i, x⟫_ℂ‖ ^ 2 ≤ (⟪x, (M ^ 2).toEuclideanLin x⟫_ℂ).re := by
    rw [hvar, Finset.mul_sum]
    calc
      ∑ i ∈ Iac, a ^ 2 * ‖⟪b i, x⟫_ℂ‖ ^ 2
          ≤ ∑ i ∈ Iac, (hH.eigenvalues i - μ) ^ 2 * ‖⟪b i, x⟫_ℂ‖ ^ 2 := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            have hgt : a < |hH.eigenvalues i - μ| := not_le.mp (Finset.mem_filter.mp hi).2
            have hsq : a ^ 2 ≤ (hH.eigenvalues i - μ) ^ 2 := by
              nlinarith [sq_abs (hH.eigenvalues i - μ)]
            exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
      _ ≤ ∑ i : n, (hH.eigenvalues i - μ) ^ 2 * ‖⟪b i, x⟫_ℂ‖ ^ 2 := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun i _ _ ↦ ?_
            positivity
  rw [hsplit, horth_sum]
  exact (le_div_iff₀' (sq_pos_of_pos ha)).mpr hgap

end SpectralTruncation

end Papers.arxiv_2607_06574
