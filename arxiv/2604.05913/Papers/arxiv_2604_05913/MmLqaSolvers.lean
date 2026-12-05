module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joonas Lahtinen and Alexandra Koulouri,
   "Overview of Bayesian Solvers in EEG Distributed Source Models: Prior Selection, Algorithmic
   Implementation, and Depth Bias Reduction", arXiv:2604.05913 (v1),
   https://arxiv.org/abs/2604.05913v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Papers.arxiv_2604_05913.ForwardModel
public import Papers.arxiv_2604_05913.GaussianScaleMixtures

/-!
# Weighted Laplace and Group Laplace MAP Objectives and MM-LQA Solvers

This module formalizes the weighted Laplace (`wMCE`), coordinatewise weighted $\ell_1$, and
weighted Group Laplace (`wGL`) Maximum a Posteriori (MAP) objectives together with the
Majorization-Minimization via Local Quadratic Approximation (MM-LQA) solvers from Sections 2.2.2,
3, 3.1, and 4 of Joonas Lahtinen and Alexandra Koulouri, *Overview of Bayesian Solvers in EEG
Distributed Source Models: Prior Selection, Algorithmic Implementation, and Depth Bias Reduction*
(`arXiv:2604.05913v1`).

## Main declarations

- **Weighted Laplace (`wMCE`) and Group Laplace (`wGL`) MAP objectives**:
  `weightedLaplaceObjective`, `coordWeightedL1Objective`,
  `weightedGroupLaplaceObjective`,
  `eegMapObjective_prod_blockLaplacePDF`,
  `eegMapObjective_prod_groupLaplacePDF`,
  `isMaxOn_eegPosteriorDensity_blockLaplace_iff`,
  `isMaxOn_eegPosteriorDensity_groupLaplace_iff`,
  `convexOn_coordWeightedL1Objective`,
  `convexOn_weightedLaplaceObjective`,
  `convexOn_weightedGroupLaplaceObjective`,
  `tendsto_weightedLaplaceObjective_cocompact_atTop`,
  `tendsto_weightedGroupLaplaceObjective_cocompact_atTop`,
  `exists_isMinOn_coordWeightedL1Objective`,
  `exists_isMinOn_weightedLaplaceObjective`,
  `exists_isMinOn_weightedGroupLaplaceObjective`.
- **$\epsilon$-smoothed norm penalty and quadratic majorization**:
  `lqaSmoothedNorm`, `lqaSmoothedNorm_nonneg`,
  `sub_lqaSmoothedNorm_bounds`,
  `lqaSmoothedNorm_le_quad_surrogate`,
  `lqaSmoothedNorm_eq_quad_surrogate_iff`.
- **MM-LQA solvers and strict monotone descent**:
  `mmLqaCoordWeight`, `mmLqaCoordStep`,
  `mmLqaCoordSmoothedObjective`, `posDef_mmLqaCoordSystem`,
  `mmLqaCoordSmoothedObjective_step_lt`,
  `mmLqaGroupWeight`, `mmLqaGroupStep`,
  `mmLqaGroupSmoothedObjective`, `posDef_mmLqaGroupSystem`,
  `mmLqaGroupSmoothedObjective_step_lt`,
  `mmLqaGroupStep_fin_one_eq_mmLqaCoordStep`,
  `mmLqaBlockL1Step`,
  `mmLqaBlockL1Step_fin_two_discrepancy_witness`.

## Source correspondence

- `imag-ms-template-instr.tex`:
  - Section 2.2.2 (`\label{Alg:MM-LQA }`, lines 549--568): coordinatewise $\ell_1$ MM-LQA solver.
  - Section 3 (`\label{eq:LapPrior}`, lines 607--622): weighted block Laplace and Group Laplace
    product priors.
  - Section 3.1 (`\label{MM-LQA_L_p}`, lines 765--790): block-weighted MM-LQA algorithm.
  - Section 4 (`\label{tab:map-costs}`, lines 931--939): `wMCE` and `wGL` MAP cost functions.

## Formalization Notes

- In Section 3.1 (`\label{MM-LQA_L_p}`, `arXiv:2604.05913v1`, lines 768--784), setting $p = 1$
  with $d \ge 2$ forms an isotropic scalar block weight $q_k^{(t)} I_d$ with
  $q_k^{(t)} = w_k / (\|\mathbf{x}_k^{(t)}\|_1 + \epsilon)$ instead of coordinatewise diagonal
  weights (as in `\label{Alg:MM-LQA }`). Isotropic block scaling majorizes the Euclidean norm
  $\|\mathbf{x}_k\|_2$ rather than $\|\mathbf{x}_k\|_1$: on the orthogonal $m = 2, n = 1, d = 2$
  system with $L = I_2$, $\Gamma_{\bm{\xi}} = I_2$, $w_1 = 1$, and $\mathbf{y} = (3, 2)^\top$, the
  unique global minimizer of `weightedLaplaceObjective` is $\mathbf{x}^* = (2, 1)^\top$, whereas
  `mmLqaBlockL1Step` maps $\mathbf{x}^*$ at $\epsilon = 0$ to $(9/4, 3/2)^\top \ne (2, 1)^\top$
  (and is never a fixed point for any $\epsilon \ge 0$).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2604_05913

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Matrix RealInnerProductSpace BigOperators

section WeightedLaplaceObjectives

/-- Weighted Laplace (`wMCE`) MAP objective (`\label{tab:map-costs}`, line 932):
`½ (y - L x)ᵀ Γ_ξ⁻¹ (y - L x) + ∑ k, w_k ‖x_k‖₁`. -/
def weightedLaplaceObjective {m n d : ℕ} (L : Matrix (Fin m) (Fin n × Fin d) ℝ)
    (Γξ : Matrix (Fin m) (Fin m) ℝ) (w : Fin n → ℝ) (y : Fin m → ℝ)
    (x : Fin n × Fin d → ℝ) : ℝ :=
  (1 / 2) * noiseMisfitSq Γξ (y - L *ᵥ x) + ∑ k : Fin n, w k * dipoleBlockL1 x k

/-- Unfolding formula for `weightedLaplaceObjective`. -/
theorem weightedLaplaceObjective_def {m n d : ℕ} (L : Matrix (Fin m) (Fin n × Fin d) ℝ)
    (Γξ : Matrix (Fin m) (Fin m) ℝ) (w : Fin n → ℝ) (y : Fin m → ℝ) (x : Fin n × Fin d → ℝ) :
    weightedLaplaceObjective L Γξ w y x =
      (1 / 2) * noiseMisfitSq Γξ (y - L *ᵥ x) + ∑ k : Fin n, w k * dipoleBlockL1 x k := rfl

/-- Coordinatewise weighted `ℓ₁` MAP objective (`½ (y - L x)ᵀ Γ_ξ⁻¹ (y - L x) + ∑ p, γ_p |x_p|`). -/
def coordWeightedL1Objective {m n d : ℕ} (L : Matrix (Fin m) (Fin n × Fin d) ℝ)
    (Γξ : Matrix (Fin m) (Fin m) ℝ) (γ : Fin n × Fin d → ℝ) (y : Fin m → ℝ)
    (x : Fin n × Fin d → ℝ) : ℝ :=
  (1 / 2) * noiseMisfitSq Γξ (y - L *ᵥ x) + ∑ p : Fin n × Fin d, γ p * |x p|

/-- Unfolding formula for `coordWeightedL1Objective`. -/
theorem coordWeightedL1Objective_def {m n d : ℕ} (L : Matrix (Fin m) (Fin n × Fin d) ℝ)
    (Γξ : Matrix (Fin m) (Fin m) ℝ) (γ : Fin n × Fin d → ℝ) (y : Fin m → ℝ)
    (x : Fin n × Fin d → ℝ) :
    coordWeightedL1Objective L Γξ γ y x =
      (1 / 2) * noiseMisfitSq Γξ (y - L *ᵥ x) + ∑ p : Fin n × Fin d, γ p * |x p| := rfl

/-- `weightedLaplaceObjective` specializes `coordWeightedL1Objective` to `p ↦ w p.1`. -/
theorem weightedLaplaceObjective_eq_coordWeightedL1Objective {m n d : ℕ}
    (L : Matrix (Fin m) (Fin n × Fin d) ℝ) (Γξ : Matrix (Fin m) (Fin m) ℝ)
    (w : Fin n → ℝ) (y : Fin m → ℝ) (x : Fin n × Fin d → ℝ) :
    weightedLaplaceObjective L Γξ w y x =
      coordWeightedL1Objective L Γξ (fun p ↦ w p.1) y x := by
  rw [weightedLaplaceObjective_def, coordWeightedL1Objective_def, Fintype.sum_prod_type]
  congr 1; exact Finset.sum_congr rfl fun k _ ↦ by rw [dipoleBlockL1_def, Finset.mul_sum]

/-- Weighted Group Laplace (`wGL`) MAP objective (`\label{tab:map-costs}`, line 937):
`½ (y - L x)ᵀ Γ_ξ⁻¹ (y - L x) + ∑ k, w_k ‖x_k‖₂`. -/
def weightedGroupLaplaceObjective {m n d : ℕ} (L : Matrix (Fin m) (Fin n × Fin d) ℝ)
    (Γξ : Matrix (Fin m) (Fin m) ℝ) (w : Fin n → ℝ) (y : Fin m → ℝ)
    (x : Fin n × Fin d → ℝ) : ℝ :=
  (1 / 2) * noiseMisfitSq Γξ (y - L *ᵥ x) + ∑ k : Fin n, w k * ‖dipoleBlock x k‖

/-- Unfolding formula for `weightedGroupLaplaceObjective`. -/
theorem weightedGroupLaplaceObjective_def {m n d : ℕ} (L : Matrix (Fin m) (Fin n × Fin d) ℝ)
    (Γξ : Matrix (Fin m) (Fin m) ℝ) (w : Fin n → ℝ) (y : Fin m → ℝ) (x : Fin n × Fin d → ℝ) :
    weightedGroupLaplaceObjective L Γξ w y x =
      (1 / 2) * noiseMisfitSq Γξ (y - L *ᵥ x) + ∑ k : Fin n, w k * ‖dipoleBlock x k‖ := rfl

/-- For `d = 1`, `weightedGroupLaplaceObjective` coincides with `weightedLaplaceObjective`. -/
theorem weightedGroupLaplaceObjective_fin_one {m n : ℕ}
    (L : Matrix (Fin m) (Fin n × Fin 1) ℝ) (Γξ : Matrix (Fin m) (Fin m) ℝ)
    (w : Fin n → ℝ) (y : Fin m → ℝ) (x : Fin n × Fin 1 → ℝ) :
    weightedGroupLaplaceObjective L Γξ w y x = weightedLaplaceObjective L Γξ w y x := by
  rw [weightedGroupLaplaceObjective_def, weightedLaplaceObjective_def]
  simp_rw [dipoleBlockL1_fin_one]

/-- Exact negative-log-posterior MAP identity connecting the product block-Laplace prior
`∏ k, blockLaplacePDF d (w k) (dipoleBlock x k)` to `weightedLaplaceObjective`. -/
theorem eegMapObjective_prod_blockLaplacePDF {m n d : ℕ}
    (L : Matrix (Fin m) (Fin n × Fin d) ℝ) (Γξ : Matrix (Fin m) (Fin m) ℝ)
    {w : Fin n → ℝ} (hw : ∀ k, 0 < w k) (y : Fin m → ℝ) (x : Fin n × Fin d → ℝ) :
    eegMapObjective L 0 Γξ
        (fun z ↦ ∏ k : Fin n, blockLaplacePDF d (w k) (dipoleBlock z k)) y x =
      weightedLaplaceObjective L Γξ w y x - ∑ k : Fin n, (d : ℝ) * Real.log (w k / 2) := by
  rw [eegMapObjective_def, weightedLaplaceObjective_def, sub_zero,
    Real.log_prod fun k _ ↦ (blockLaplacePDF_pos d (hw k) (dipoleBlock x k)).ne']
  have hterm : ∀ k : Fin n, Real.log (blockLaplacePDF d (w k) (dipoleBlock x k)) =
      (d : ℝ) * Real.log (w k / 2) - w k * dipoleBlockL1 x k := fun k ↦ by
    rw [blockLaplacePDF_of_pos d (hw k),
      Real.log_mul (pow_pos (div_pos (hw k) two_pos) d).ne' (Real.exp_pos _).ne',
      Real.log_pow, Real.log_exp]
    simp only [dipoleBlock_apply, ← dipoleBlockL1_def]; ring
  simp_rw [hterm, Finset.sum_sub_distrib]; ring

/-- Exact negative-log-posterior MAP identity connecting the product Group-Laplace prior
`∏ k, groupLaplacePDF d (w k) (dipoleBlock x k)` to `weightedGroupLaplaceObjective`. -/
theorem eegMapObjective_prod_groupLaplacePDF {m n d : ℕ}
    (L : Matrix (Fin m) (Fin n × Fin d) ℝ) (Γξ : Matrix (Fin m) (Fin m) ℝ)
    {w : Fin n → ℝ} (hw : ∀ k, 0 < w k) (y : Fin m → ℝ) (x : Fin n × Fin d → ℝ) :
    eegMapObjective L 0 Γξ
        (fun z ↦ ∏ k : Fin n, groupLaplacePDF d (w k) (dipoleBlock z k)) y x =
      weightedGroupLaplaceObjective L Γξ w y x -
        ∑ k : Fin n, Real.log (groupLaplaceNormConst d (w k)) := by
  rw [eegMapObjective_def, weightedGroupLaplaceObjective_def, sub_zero,
    Real.log_prod fun k _ ↦ (groupLaplacePDF_pos d (hw k) (dipoleBlock x k)).ne']
  have hterm : ∀ k : Fin n, Real.log (groupLaplacePDF d (w k) (dipoleBlock x k)) =
      Real.log (groupLaplaceNormConst d (w k)) - w k * ‖dipoleBlock x k‖ := fun k ↦ by
    rw [groupLaplacePDF_of_pos d (hw k),
      Real.log_mul (groupLaplaceNormConst_pos d (hw k)).ne' (Real.exp_pos _).ne', Real.log_exp]
    ring
  simp_rw [hterm, Finset.sum_sub_distrib]; ring

private lemma integrable_prod_blockLaplacePDF {n d : ℕ} {w : Fin n → ℝ} (hw : ∀ k, 0 < w k) :
    Integrable (fun z : Fin n × Fin d → ℝ ↦
      ∏ k : Fin n, blockLaplacePDF d (w k) (dipoleBlock z k)) volume := by
  have heq : (fun z : Fin n × Fin d → ℝ ↦
      ∏ k : Fin n, blockLaplacePDF d (w k) (dipoleBlock z k)) =
      fun z ↦ ∏ p : Fin n × Fin d, TauCeti.Probability.laplacePDFReal 0 (w p.1)⁻¹ (z p) := by
    funext z; rw [Fintype.prod_prod_type]
    exact Finset.prod_congr rfl fun k _ ↦ blockLaplacePDF_eq_prod_laplacePDFReal d (hw k) _
  rw [heq]
  simpa only [volume_pi] using Integrable.fintype_prod
    (f := fun (p : Fin n × Fin d) (r : ℝ) ↦ TauCeti.Probability.laplacePDFReal 0 (w p.1)⁻¹ r)
    fun _ ↦ TauCeti.Probability.integrable_laplacePDFReal 0

private lemma abs_coord_le_norm_dipoleBlock {n d : ℕ} (z : Fin n × Fin d → ℝ)
    (k : Fin n) (i : Fin d) : |z (k, i)| ≤ ‖dipoleBlock z k‖ := by
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (norm_nonneg (dipoleBlock z k))]
  refine Real.sqrt_le_sqrt ?_
  rw [norm_dipoleBlock_sq]
  exact Finset.single_le_sum (f := fun j : Fin d ↦ (z (k, j)) ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)

private lemma dipoleBlockL1_le_dim_mul_norm {n d : ℕ} (z : Fin n × Fin d → ℝ) (k : Fin n) :
    dipoleBlockL1 z k ≤ (d : ℝ) * ‖dipoleBlock z k‖ := by
  rw [dipoleBlockL1_def]
  calc ∑ i : Fin d, |z (k, i)|
      ≤ ∑ _i : Fin d, ‖dipoleBlock z k‖ :=
        Finset.sum_le_sum fun i _ ↦ abs_coord_le_norm_dipoleBlock z k i
    _ = (d : ℝ) * ‖dipoleBlock z k‖ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

private lemma integrable_prod_groupLaplacePDF {n d : ℕ} {w : Fin n → ℝ} (hw : ∀ k, 0 < w k) :
    Integrable (fun z : Fin n × Fin d → ℝ ↦
      ∏ k : Fin n, groupLaplacePDF d (w k) (dipoleBlock z k)) volume := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact Integrable.of_finite
  · have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    let c : Fin n → ℝ := fun k ↦ w k / (d : ℝ)
    have hc : ∀ k, 0 < c k := fun k ↦ div_pos (hw k) hd_pos
    have hdom_int := (integrable_prod_blockLaplacePDF (d := d) hc).const_mul
      (∏ k : Fin n, groupLaplaceNormConst d (w k) / (c k / 2) ^ d)
    have hcont : Continuous (fun z : Fin n × Fin d → ℝ ↦
        ∏ k : Fin n, groupLaplacePDF d (w k) (dipoleBlock z k)) := by
      have heq : (fun z : Fin n × Fin d → ℝ ↦
          ∏ k : Fin n, groupLaplacePDF d (w k) (dipoleBlock z k)) =
          fun z ↦ ∏ k : Fin n, groupLaplaceNormConst d (w k) *
            Real.exp (-w k * Real.sqrt (∑ i : Fin d, (z (k, i)) ^ 2)) := by
        funext z; refine Finset.prod_congr rfl fun k _ ↦ ?_
        rw [groupLaplacePDF_of_pos d (hw k), ← Real.sqrt_sq (norm_nonneg _), norm_dipoleBlock_sq]
      rw [heq]; fun_prop
    refine hdom_int.mono' hcont.aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_of_nonneg
      (Finset.prod_nonneg fun k _ ↦ groupLaplacePDF_nonneg d (w k) (dipoleBlock z k)),
      ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀
      (fun k _ ↦ groupLaplacePDF_nonneg d (w k) (dipoleBlock z k)) fun k _ ↦ ?_
    rw [groupLaplacePDF_of_pos d (hw k), blockLaplacePDF_of_pos d (hc k)]
    have hc_ne : (c k / 2) ^ d ≠ 0 := (pow_pos (div_pos (hc k) two_pos) d).ne'
    have hexp : Real.exp (-w k * ‖dipoleBlock z k‖) ≤
        Real.exp (-c k * ∑ i : Fin d, |(dipoleBlock z k) i|) := by
      rw [Real.exp_le_exp]; simp only [dipoleBlock_apply, ← dipoleBlockL1_def]
      have h1 := mul_le_mul_of_nonneg_left (dipoleBlockL1_le_dim_mul_norm z k) (hc k).le
      rw [← mul_assoc, div_mul_cancel₀ (w k) hd_pos.ne'] at h1; linarith
    calc groupLaplaceNormConst d (w k) * Real.exp (-w k * ‖dipoleBlock z k‖)
        ≤ groupLaplaceNormConst d (w k) * Real.exp (-c k * ∑ i : Fin d, |(dipoleBlock z k) i|) :=
          mul_le_mul_of_nonneg_left hexp (groupLaplaceNormConst_pos d (hw k)).le
      _ = groupLaplaceNormConst d (w k) / (c k / 2) ^ d *
            ((c k / 2) ^ d * Real.exp (-c k * ∑ i : Fin d, |(dipoleBlock z k) i|)) := by
          field_simp [hc_ne]

private lemma pos_marginal_likelihood_of_prior {m n d : ℕ}
    (L : Matrix (Fin m) (Fin n × Fin d) ℝ) {Γξ : Matrix (Fin m) (Fin m) ℝ} (hΓξ : Γξ.PosDef)
    (y : Fin m → ℝ) {prior : (Fin n × Fin d → ℝ) → ℝ}
    (hprior_int : Integrable prior volume) (hprior_pos : ∀ z, 0 < prior z) :
    0 < ∫ x' : Fin n × Fin d → ℝ, eegGaussianLikelihood L 0 Γξ x' y * prior x' := by
  have hcont : Continuous (fun z ↦ eegGaussianLikelihood L 0 Γξ z y) := by
    have heq : (fun z ↦ eegGaussianLikelihood L 0 Γξ z y) = fun z ↦
        ((2 * π) ^ m * Γξ.det) ^ (-(1 : ℝ) / 2) *
          Real.exp (-(1 / 2) * (∑ i : Fin m, (y i - ∑ k, L i k * z k) *
            ∑ j : Fin m, Γξ⁻¹ i j * (y j - ∑ k, L j k * z k))) := by
      funext z; rw [eegGaussianLikelihood_eq L 0 hΓξ, sub_zero, noiseMisfitSq_def]
      simp only [dotProduct, Matrix.mulVec, Pi.sub_apply]
    rw [heq]; fun_prop
  have hbdd : ∀ z, ‖eegGaussianLikelihood L 0 Γξ z y‖ ≤
      ((2 * π) ^ m * Γξ.det) ^ (-(1 : ℝ) / 2) := fun z ↦ by
    rw [Real.norm_of_nonneg (eegGaussianLikelihood_pos L 0 hΓξ z y).le,
      eegGaussianLikelihood_eq L 0 hΓξ]
    refine mul_le_of_le_one_right (Real.rpow_nonneg (mul_nonneg (by positivity) hΓξ.det_pos.le) _)
      (Real.exp_le_one_iff.mpr (by linarith [noiseMisfitSq_nonneg hΓξ (y - L *ᵥ z - 0)]))
  have hint := hprior_int.bdd_mul hcont.aestronglyMeasurable (.of_forall hbdd)
  have hnn : 0 ≤ fun z ↦ eegGaussianLikelihood L 0 Γξ z y * prior z :=
    fun z ↦ mul_nonneg (eegGaussianLikelihood_nonneg L 0 Γξ z y) (hprior_pos z).le
  rw [integral_pos_iff_support_of_nonneg hnn hint]
  have hsupp : Function.support (fun z ↦ eegGaussianLikelihood L 0 Γξ z y * prior z) =
      Set.univ := by
    ext z; simp only [Function.mem_support, Set.mem_univ, iff_true, ne_eq, mul_eq_zero, not_or]
    exact ⟨(eegGaussianLikelihood_pos L 0 hΓξ z y).ne', (hprior_pos z).ne'⟩
  rw [hsupp]; exact isOpen_univ.measure_pos volume Set.univ_nonempty

private lemma isMaxOn_eegPosteriorDensity_iff_of_map_eq {m n d : ℕ}
    (L : Matrix (Fin m) (Fin n × Fin d) ℝ) {Γξ : Matrix (Fin m) (Fin m) ℝ} (hΓξ : Γξ.PosDef)
    (y : Fin m → ℝ) {prior obj : (Fin n × Fin d → ℝ) → ℝ} {c : ℝ}
    (hprior_int : Integrable prior volume) (hprior_pos : ∀ z, 0 < prior z)
    (hmap : ∀ z, eegMapObjective L 0 Γξ prior y z = obj z - c) (xhat : Fin n × Fin d → ℝ) :
    IsMaxOn (eegPosteriorDensity L 0 Γξ prior y) Set.univ xhat ↔ IsMinOn obj Set.univ xhat := by
  have hset : {z : Fin n × Fin d → ℝ | 0 < prior z} = Set.univ := Set.eq_univ_of_forall hprior_pos
  have hmarg := pos_marginal_likelihood_of_prior L hΓξ y hprior_int hprior_pos
  rw [← hset, isMaxOn_eegPosteriorDensity_iff_isMinOn_eegMapObjective L 0 hΓξ prior y hmarg xhat
    (hprior_pos xhat), hset]
  simp only [isMinOn_iff, Set.mem_univ, forall_true_left, hmap, sub_le_sub_iff_right]

/-- Exact bidirectional MAP equivalence between maximizing the normalized posterior density under
the weighted block-Laplace prior and minimizing `weightedLaplaceObjective` (`wMCE`). -/
theorem isMaxOn_eegPosteriorDensity_blockLaplace_iff {m n d : ℕ}
    (L : Matrix (Fin m) (Fin n × Fin d) ℝ) {Γξ : Matrix (Fin m) (Fin m) ℝ} (hΓξ : Γξ.PosDef)
    {w : Fin n → ℝ} (hw : ∀ k, 0 < w k) (y : Fin m → ℝ) (xhat : Fin n × Fin d → ℝ) :
    IsMaxOn (eegPosteriorDensity L 0 Γξ
        (fun z ↦ ∏ k : Fin n, blockLaplacePDF d (w k) (dipoleBlock z k)) y) Set.univ xhat ↔
      IsMinOn (weightedLaplaceObjective L Γξ w y) Set.univ xhat :=
  isMaxOn_eegPosteriorDensity_iff_of_map_eq L hΓξ y (integrable_prod_blockLaplacePDF hw)
    (fun z ↦ Finset.prod_pos fun k _ ↦ blockLaplacePDF_pos d (hw k) (dipoleBlock z k))
    (eegMapObjective_prod_blockLaplacePDF L Γξ hw y) xhat

/-- Exact bidirectional MAP equivalence between maximizing the normalized posterior density under
the weighted Group-Laplace prior and minimizing `weightedGroupLaplaceObjective` (`wGL`). -/
theorem isMaxOn_eegPosteriorDensity_groupLaplace_iff {m n d : ℕ}
    (L : Matrix (Fin m) (Fin n × Fin d) ℝ) {Γξ : Matrix (Fin m) (Fin m) ℝ} (hΓξ : Γξ.PosDef)
    {w : Fin n → ℝ} (hw : ∀ k, 0 < w k) (y : Fin m → ℝ) (xhat : Fin n × Fin d → ℝ) :
    IsMaxOn (eegPosteriorDensity L 0 Γξ
        (fun z ↦ ∏ k : Fin n, groupLaplacePDF d (w k) (dipoleBlock z k)) y) Set.univ xhat ↔
      IsMinOn (weightedGroupLaplaceObjective L Γξ w y) Set.univ xhat :=
  isMaxOn_eegPosteriorDensity_iff_of_map_eq L hΓξ y (integrable_prod_groupLaplacePDF hw)
    (fun z ↦ Finset.prod_pos fun k _ ↦ groupLaplacePDF_pos d (hw k) (dipoleBlock z k))
    (eegMapObjective_prod_groupLaplacePDF L Γξ hw y) xhat

private lemma convexOn_half_noiseMisfitSq {m n d : ℕ}
    (L : Matrix (Fin m) (Fin n × Fin d) ℝ) {Γξ : Matrix (Fin m) (Fin m) ℝ} (hΓξ : Γξ.PosDef)
    (y : Fin m → ℝ) :
    ConvexOn ℝ Set.univ
      (fun x : Fin n × Fin d → ℝ ↦ (1 / 2) * noiseMisfitSq Γξ (y - L *ᵥ x)) := by
  have heq : (fun x : Fin n × Fin d → ℝ ↦ (1 / 2) * noiseMisfitSq Γξ (y - L *ᵥ x)) =
      mceObjective L 0 Γξ 0 y := by
    funext x; rw [mceObjective_def, sub_zero, zero_mul, add_zero]
  rw [heq]; exact convexOn_mceObjective L 0 hΓξ le_rfl y

/-- Convexity of `coordWeightedL1Objective` when `Γ_ξ.PosDef` and `∀ p, 0 ≤ γ p`. -/
theorem convexOn_coordWeightedL1Objective {m n d : ℕ}
    (L : Matrix (Fin m) (Fin n × Fin d) ℝ) {Γξ : Matrix (Fin m) (Fin m) ℝ} (hΓξ : Γξ.PosDef)
    {γ : Fin n × Fin d → ℝ} (hγ : ∀ p, 0 ≤ γ p) (y : Fin m → ℝ) :
    ConvexOn ℝ Set.univ (coordWeightedL1Objective L Γξ γ y) := by
  have hpen : ConvexOn ℝ Set.univ
      (fun x : Fin n × Fin d → ℝ ↦ ∑ p : Fin n × Fin d, γ p * |x p|) := by
    refine ⟨convex_univ, fun x _ z _ a b ha hb _ ↦ ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun p _ ↦ ?_
    calc γ p * |a * x p + b * z p|
        ≤ γ p * (|a * x p| + |b * z p|) := mul_le_mul_of_nonneg_left (abs_add_le _ _) (hγ p)
      _ = a * (γ p * |x p|) + b * (γ p * |z p|) := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]; ring
  exact (convexOn_half_noiseMisfitSq L hΓξ y).add hpen

/-- Convexity of `weightedLaplaceObjective` (`wMCE`) when `Γ_ξ.PosDef` and `∀ k, 0 ≤ w k`. -/
theorem convexOn_weightedLaplaceObjective {m n d : ℕ}
    (L : Matrix (Fin m) (Fin n × Fin d) ℝ) {Γξ : Matrix (Fin m) (Fin m) ℝ} (hΓξ : Γξ.PosDef)
    {w : Fin n → ℝ} (hw : ∀ k, 0 ≤ w k) (y : Fin m → ℝ) :
    ConvexOn ℝ Set.univ (weightedLaplaceObjective L Γξ w y) := by
  rw [show weightedLaplaceObjective L Γξ w y =
      coordWeightedL1Objective L Γξ (fun p ↦ w p.1) y from
    funext (weightedLaplaceObjective_eq_coordWeightedL1Objective L Γξ w y)]
  exact convexOn_coordWeightedL1Objective L hΓξ (fun p ↦ hw p.1) y

/-- Convexity of `weightedGroupLaplaceObjective` (`wGL`) when `Γ_ξ.PosDef` and `∀ k, 0 ≤ w k`. -/
theorem convexOn_weightedGroupLaplaceObjective {m n d : ℕ}
    (L : Matrix (Fin m) (Fin n × Fin d) ℝ) {Γξ : Matrix (Fin m) (Fin m) ℝ} (hΓξ : Γξ.PosDef)
    {w : Fin n → ℝ} (hw : ∀ k, 0 ≤ w k) (y : Fin m → ℝ) :
    ConvexOn ℝ Set.univ (weightedGroupLaplaceObjective L Γξ w y) := by
  have hpen : ConvexOn ℝ Set.univ
      (fun x : Fin n × Fin d → ℝ ↦ ∑ k : Fin n, w k * ‖dipoleBlock x k‖) := by
    refine ⟨convex_univ, fun x _ z _ a b ha hb _ ↦ ?_⟩
    simp only [dipoleBlock_add, dipoleBlock_smul, smul_eq_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    calc w k * ‖a • dipoleBlock x k + b • dipoleBlock z k‖
        ≤ w k * (‖a • dipoleBlock x k‖ + ‖b • dipoleBlock z k‖) :=
          mul_le_mul_of_nonneg_left (norm_add_le _ _) (hw k)
      _ = a * (w k * ‖dipoleBlock x k‖) + b * (w k * ‖dipoleBlock z k‖) := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]; ring
  exact (convexOn_half_noiseMisfitSq L hΓξ y).add hpen

private lemma isBounded_sublevel_coordWeightedL1Objective {m n d : ℕ}
    (L : Matrix (Fin m) (Fin n × Fin d) ℝ) {Γξ : Matrix (Fin m) (Fin m) ℝ} (hΓξ : Γξ.PosDef)
    {γ : Fin n × Fin d → ℝ} (hγ : ∀ p, 0 < γ p) (y : Fin m → ℝ) (B : ℝ) :
    Bornology.IsBounded {z : Fin n × Fin d → ℝ | coordWeightedL1Objective L Γξ γ y z ≤ B} := by
  rw [Metric.isBounded_iff_subset_closedBall 0]
  let R : ℝ := ∑ q : Fin n × Fin d, max B 0 / γ q
  have hR : 0 ≤ R := Finset.sum_nonneg fun q _ ↦ div_nonneg (le_max_right B 0) (hγ q).le
  refine ⟨R, fun z hz ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hR]
  intro p; rw [Real.norm_eq_abs]
  have hle : coordWeightedL1Objective L Γξ γ y z ≤ B := hz
  rw [coordWeightedL1Objective_def] at hle
  have hsum : ∑ q : Fin n × Fin d, γ q * |z q| ≤ max B 0 :=
    (by linarith [noiseMisfitSq_nonneg hΓξ (y - L *ᵥ z)] :
      ∑ q, γ q * |z q| ≤ B).trans (le_max_left B 0)
  have hp : γ p * |z p| ≤ max B 0 :=
    (Finset.single_le_sum (f := fun q ↦ γ q * |z q|)
      (fun q _ ↦ mul_nonneg (hγ q).le (abs_nonneg _)) (Finset.mem_univ p)).trans hsum
  exact ((le_div_iff₀' (hγ p)).mpr hp).trans
    (Finset.single_le_sum (f := fun q ↦ max B 0 / γ q)
      (fun q _ ↦ div_nonneg (le_max_right B 0) (hγ q).le) (Finset.mem_univ p))

private lemma isBounded_sublevel_weightedGroupLaplaceObjective {m n d : ℕ}
    (L : Matrix (Fin m) (Fin n × Fin d) ℝ) {Γξ : Matrix (Fin m) (Fin m) ℝ} (hΓξ : Γξ.PosDef)
    {w : Fin n → ℝ} (hw : ∀ k, 0 < w k) (y : Fin m → ℝ) (B : ℝ) :
    Bornology.IsBounded
      {z : Fin n × Fin d → ℝ | weightedGroupLaplaceObjective L Γξ w y z ≤ B} := by
  rw [Metric.isBounded_iff_subset_closedBall 0]
  let R : ℝ := ∑ k : Fin n, max B 0 / w k
  have hR : 0 ≤ R := Finset.sum_nonneg fun k _ ↦ div_nonneg (le_max_right B 0) (hw k).le
  refine ⟨R, fun z hz ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hR]
  rintro ⟨k, i⟩; rw [Real.norm_eq_abs]
  have hle : weightedGroupLaplaceObjective L Γξ w y z ≤ B := hz
  rw [weightedGroupLaplaceObjective_def] at hle
  have hsum : ∑ j : Fin n, w j * ‖dipoleBlock z j‖ ≤ max B 0 :=
    (by linarith [noiseMisfitSq_nonneg hΓξ (y - L *ᵥ z)] :
      ∑ j, w j * ‖dipoleBlock z j‖ ≤ B).trans (le_max_left B 0)
  have hk : w k * ‖dipoleBlock z k‖ ≤ max B 0 :=
    (Finset.single_le_sum (f := fun j ↦ w j * ‖dipoleBlock z j‖)
      (fun j _ ↦ mul_nonneg (hw j).le (norm_nonneg _)) (Finset.mem_univ k)).trans hsum
  exact (abs_coord_le_norm_dipoleBlock z k i).trans (((le_div_iff₀' (hw k)).mpr hk).trans
    (Finset.single_le_sum (f := fun j ↦ max B 0 / w j)
      (fun j _ ↦ div_nonneg (le_max_right B 0) (hw j).le) (Finset.mem_univ k)))

/-- Coercivity (`Filter.cocompact` → `Filter.atTop`) of `weightedLaplaceObjective` when
`Γ_ξ.PosDef` and `∀ k, 0 < w k`. -/
theorem tendsto_weightedLaplaceObjective_cocompact_atTop {m n d : ℕ}
    (L : Matrix (Fin m) (Fin n × Fin d) ℝ) {Γξ : Matrix (Fin m) (Fin m) ℝ} (hΓξ : Γξ.PosDef)
    {w : Fin n → ℝ} (hw : ∀ k, 0 < w k) (y : Fin m → ℝ) :
    Tendsto (weightedLaplaceObjective L Γξ w y) (cocompact (Fin n × Fin d → ℝ)) atTop := by
  rw [tendsto_atTop]; intro B; rw [Filter.Eventually, Filter.mem_cocompact]
  have hbd : Bornology.IsBounded
      {z : Fin n × Fin d → ℝ | weightedLaplaceObjective L Γξ w y z ≤ B} := by
    simp_rw [weightedLaplaceObjective_eq_coordWeightedL1Objective]
    exact isBounded_sublevel_coordWeightedL1Objective L hΓξ (fun p ↦ hw p.1) y B
  exact ⟨closure {z | weightedLaplaceObjective L Γξ w y z ≤ B}, hbd.isCompact_closure,
    fun z hz ↦ le_of_lt (not_le.mp fun hle ↦ hz (subset_closure hle))⟩

/-- Coercivity (`Filter.cocompact` → `Filter.atTop`) of `weightedGroupLaplaceObjective` when
`Γ_ξ.PosDef` and `∀ k, 0 < w k`. -/
theorem tendsto_weightedGroupLaplaceObjective_cocompact_atTop {m n d : ℕ}
    (L : Matrix (Fin m) (Fin n × Fin d) ℝ) {Γξ : Matrix (Fin m) (Fin m) ℝ} (hΓξ : Γξ.PosDef)
    {w : Fin n → ℝ} (hw : ∀ k, 0 < w k) (y : Fin m → ℝ) :
    Tendsto (weightedGroupLaplaceObjective L Γξ w y) (cocompact (Fin n × Fin d → ℝ)) atTop := by
  rw [tendsto_atTop]; intro B; rw [Filter.Eventually, Filter.mem_cocompact]
  have hbd := isBounded_sublevel_weightedGroupLaplaceObjective L hΓξ hw y B
  exact ⟨closure {z | weightedGroupLaplaceObjective L Γξ w y z ≤ B}, hbd.isCompact_closure,
    fun z hz ↦ le_of_lt (not_le.mp fun hle ↦ hz (subset_closure hle))⟩

private lemma continuous_half_noiseMisfitSq {m n d : ℕ}
    (L : Matrix (Fin m) (Fin n × Fin d) ℝ) (Γξ : Matrix (Fin m) (Fin m) ℝ) (y : Fin m → ℝ) :
    Continuous (fun z : Fin n × Fin d → ℝ ↦ (1 / 2) * noiseMisfitSq Γξ (y - L *ᵥ z)) := by
  have heq : (fun z : Fin n × Fin d → ℝ ↦ (1 / 2) * noiseMisfitSq Γξ (y - L *ᵥ z)) = fun z ↦
      (1 / 2 : ℝ) * (∑ i : Fin m, (y i - ∑ k, L i k * z k) *
        ∑ j : Fin m, Γξ⁻¹ i j * (y j - ∑ k, L j k * z k)) := by
    funext z; rw [noiseMisfitSq_def]; simp only [dotProduct, Matrix.mulVec, Pi.sub_apply]
  rw [heq]; fun_prop

/-- Unconditional existence of a global minimizer of `coordWeightedL1Objective` when `Γ_ξ.PosDef`
and `∀ p, 0 < γ p`. -/
theorem exists_isMinOn_coordWeightedL1Objective {m n d : ℕ}
    (L : Matrix (Fin m) (Fin n × Fin d) ℝ) {Γξ : Matrix (Fin m) (Fin m) ℝ} (hΓξ : Γξ.PosDef)
    {γ : Fin n × Fin d → ℝ} (hγ : ∀ p, 0 < γ p) (y : Fin m → ℝ) :
    ∃ xhat : Fin n × Fin d → ℝ, IsMinOn (coordWeightedL1Objective L Γξ γ y) Set.univ xhat := by
  have hcont : Continuous (coordWeightedL1Objective L Γξ γ y) :=
    (continuous_half_noiseMisfitSq L Γξ y).add (by fun_prop)
  obtain ⟨xhat, hxhat⟩ := hcont.exists_forall_le_of_isBounded 0
    (isBounded_sublevel_coordWeightedL1Objective L hΓξ hγ y
      (coordWeightedL1Objective L Γξ γ y 0))
  exact ⟨xhat, fun z _ ↦ hxhat z⟩

/-- Unconditional existence of a global minimizer of `weightedLaplaceObjective` (`wMCE`) when
`Γ_ξ.PosDef` and `∀ k, 0 < w k`. -/
theorem exists_isMinOn_weightedLaplaceObjective {m n d : ℕ}
    (L : Matrix (Fin m) (Fin n × Fin d) ℝ) {Γξ : Matrix (Fin m) (Fin m) ℝ} (hΓξ : Γξ.PosDef)
    {w : Fin n → ℝ} (hw : ∀ k, 0 < w k) (y : Fin m → ℝ) :
    ∃ xhat : Fin n × Fin d → ℝ, IsMinOn (weightedLaplaceObjective L Γξ w y) Set.univ xhat := by
  rw [show weightedLaplaceObjective L Γξ w y =
      coordWeightedL1Objective L Γξ (fun p ↦ w p.1) y from
    funext (weightedLaplaceObjective_eq_coordWeightedL1Objective L Γξ w y)]
  exact exists_isMinOn_coordWeightedL1Objective L hΓξ (fun p ↦ hw p.1) y

/-- Unconditional existence of a global minimizer of `weightedGroupLaplaceObjective` (`wGL`) when
`Γ_ξ.PosDef` and `∀ k, 0 < w k`. -/
theorem exists_isMinOn_weightedGroupLaplaceObjective {m n d : ℕ}
    (L : Matrix (Fin m) (Fin n × Fin d) ℝ) {Γξ : Matrix (Fin m) (Fin m) ℝ} (hΓξ : Γξ.PosDef)
    {w : Fin n → ℝ} (hw : ∀ k, 0 < w k) (y : Fin m → ℝ) :
    ∃ xhat : Fin n × Fin d → ℝ,
      IsMinOn (weightedGroupLaplaceObjective L Γξ w y) Set.univ xhat := by
  have hpen : Continuous (fun z : Fin n × Fin d → ℝ ↦ ∑ k : Fin n, w k * ‖dipoleBlock z k‖) := by
    have heq : (fun z : Fin n × Fin d → ℝ ↦ ∑ k : Fin n, w k * ‖dipoleBlock z k‖) =
        fun z ↦ ∑ k : Fin n, w k * Real.sqrt (∑ i : Fin d, (z (k, i)) ^ 2) := by
      funext z; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Real.sqrt_sq (norm_nonneg _), norm_dipoleBlock_sq]
    rw [heq]; fun_prop
  obtain ⟨xhat, hxhat⟩ := ((continuous_half_noiseMisfitSq L Γξ y).add
    hpen).exists_forall_le_of_isBounded 0
    (isBounded_sublevel_weightedGroupLaplaceObjective L hΓξ hw y
      (weightedGroupLaplaceObjective L Γξ w y 0))
  exact ⟨xhat, fun z _ ↦ hxhat z⟩

end WeightedLaplaceObjectives

section LqaSmoothedPenalty

/-- `ε`-smoothed norm penalty `ψ_ε(r) = r - ε * log (1 + r / ε)` underlying MM-LQA. -/
def lqaSmoothedNorm (ε r : ℝ) : ℝ := r - ε * Real.log (1 + r / ε)

theorem lqaSmoothedNorm_def (ε r : ℝ) : lqaSmoothedNorm ε r = r - ε * Real.log (1 + r / ε) := rfl

@[simp, grind =]
theorem lqaSmoothedNorm_zero_right (ε : ℝ) : lqaSmoothedNorm ε 0 = 0 := by simp [lqaSmoothedNorm]

/-- Nonnegativity `0 ≤ lqaSmoothedNorm ε r` for `0 < ε` and `0 ≤ r`. -/
theorem lqaSmoothedNorm_nonneg {ε r : ℝ} (hε : 0 < ε) (hr : 0 ≤ r) :
    0 ≤ lqaSmoothedNorm ε r := by
  rw [lqaSmoothedNorm]
  have hpos : 0 < 1 + r / ε := add_pos_of_pos_of_nonneg one_pos (div_nonneg hr hε.le)
  have hmul := mul_le_mul_of_nonneg_left
    (by linarith [Real.log_le_sub_one_of_pos hpos] : Real.log (1 + r / ε) ≤ r / ε) hε.le
  rw [mul_div_cancel₀ r hε.ne'] at hmul; linarith

/-- Exact smoothing-error bounds `0 ≤ r - lqaSmoothedNorm ε r ≤ ε * log (1 + r / ε)` for `0 < ε`
and `0 ≤ r`. -/
theorem sub_lqaSmoothedNorm_bounds {ε r : ℝ} (hε : 0 < ε) (hr : 0 ≤ r) :
    0 ≤ r - lqaSmoothedNorm ε r ∧ r - lqaSmoothedNorm ε r ≤ ε * Real.log (1 + r / ε) := by
  have heq : r - lqaSmoothedNorm ε r = ε * Real.log (1 + r / ε) := by rw [lqaSmoothedNorm]; ring
  rw [heq]
  exact ⟨mul_nonneg hε.le (Real.log_nonneg (by linarith [div_nonneg hr hε.le])), le_rfl⟩

private lemma lqaSmoothedNorm_lt_quad_surrogate_of_ne {ε r r₀ : ℝ}
    (hε : 0 < ε) (hr : 0 ≤ r) (hr₀ : 0 ≤ r₀) (hne : r ≠ r₀) :
    lqaSmoothedNorm ε r < lqaSmoothedNorm ε r₀ + (r ^ 2 - r₀ ^ 2) / (2 * (r₀ + ε)) := by
  let φ : ℝ → ℝ := fun t ↦
    lqaSmoothedNorm ε r₀ + (t ^ 2 - r₀ ^ 2) / (2 * (r₀ + ε)) - lqaSmoothedNorm ε t
  have hu₀ : 0 < r₀ + ε := by linarith
  have hderiv : ∀ t, -ε < t → HasDerivAt φ (t * (t - r₀) / ((r₀ + ε) * (t + ε))) t := by
    intro t ht
    have htu : 0 < t + ε := by linarith
    have h1eq : 1 + t / ε = (t + ε) / ε := by field_simp [hε.ne']; ring
    have h1pos : 1 + t / ε ≠ 0 := by rw [h1eq]; exact (div_pos htu hε).ne'
    have hd_quad : HasDerivAt (fun s ↦ (s ^ 2 - r₀ ^ 2) / (2 * (r₀ + ε))) (t / (r₀ + ε)) t := by
      have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
      have hq := (hsq.sub_const (r₀ ^ 2)).div_const (2 * (r₀ + ε))
      rwa [show 2 * t / (2 * (r₀ + ε)) = t / (r₀ + ε) by field_simp [hu₀.ne']] at hq
    have hd_lqa : HasDerivAt (lqaSmoothedNorm ε) (t / (t + ε)) t := by
      have hlin : HasDerivAt (fun s ↦ 1 + s / ε) (1 / ε) t := by
        simpa using ((hasDerivAt_id' t).div_const ε).const_add 1
      have hsub := (hasDerivAt_id' t).sub ((hlin.log h1pos).const_mul ε)
      have heq : 1 - ε * (1 / ε / (1 + t / ε)) = t / (t + ε) := by
        rw [h1eq]; field_simp [hε.ne', htu.ne']; ring
      rwa [heq] at hsub
    have hd_tot := (hd_quad.const_add (lqaSmoothedNorm ε r₀)).sub hd_lqa
    rwa [show t / (r₀ + ε) - t / (t + ε) = t * (t - r₀) / ((r₀ + ε) * (t + ε)) by
      field_simp [hu₀.ne', htu.ne']; ring] at hd_tot
  have hφ0 : φ r₀ = 0 := by simp [φ]
  have hpos : 0 < φ r := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hanti : StrictAntiOn φ (Icc r r₀) := by
        refine strictAntiOn_of_deriv_neg (convex_Icc r r₀)
          (fun t ht ↦ (hderiv t (by linarith [ht.1])).continuousAt.continuousWithinAt)
          fun t ht ↦ ?_
        rw [interior_Icc] at ht; rw [(hderiv t (by linarith [ht.1])).deriv]
        exact div_neg_of_neg_of_pos
          (mul_neg_of_pos_of_neg (lt_of_le_of_lt hr ht.1) (by linarith [ht.2]))
          (mul_pos hu₀ (by linarith [ht.1]))
      simpa only [hφ0] using hanti ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ hlt
    · have hmono : StrictMonoOn φ (Icc r₀ r) := by
        refine strictMonoOn_of_deriv_pos (convex_Icc r₀ r)
          (fun t ht ↦ (hderiv t (by linarith [ht.1])).continuousAt.continuousWithinAt)
          fun t ht ↦ ?_
        rw [interior_Icc] at ht; rw [(hderiv t (by linarith [ht.1])).deriv]
        exact div_pos (mul_pos (lt_of_le_of_lt hr₀ ht.1) (by linarith [ht.1]))
          (mul_pos hu₀ (by linarith [ht.1]))
      simpa only [hφ0] using hmono ⟨le_rfl, hgt.le⟩ ⟨hgt.le, le_rfl⟩ hgt
  dsimp only [φ] at hpos; linarith

/-- Quadratic majorization inequality for `lqaSmoothedNorm`: for `0 < ε`, `0 ≤ r`, and `0 ≤ r₀`,
`lqaSmoothedNorm ε r ≤ lqaSmoothedNorm ε r₀ + (r ^ 2 - r₀ ^ 2) / (2 * (r₀ + ε))`. -/
theorem lqaSmoothedNorm_le_quad_surrogate {ε r r₀ : ℝ}
    (hε : 0 < ε) (hr : 0 ≤ r) (hr₀ : 0 ≤ r₀) :
    lqaSmoothedNorm ε r ≤ lqaSmoothedNorm ε r₀ + (r ^ 2 - r₀ ^ 2) / (2 * (r₀ + ε)) := by
  by_cases h : r = r₀
  · subst h; simp
  · exact (lqaSmoothedNorm_lt_quad_surrogate_of_ne hε hr hr₀ h).le

/-- Equality holds in the local quadratic majorization of `lqaSmoothedNorm` on `[0, ∞)` if and
only if `r = r₀`. -/
theorem lqaSmoothedNorm_eq_quad_surrogate_iff {ε r r₀ : ℝ}
    (hε : 0 < ε) (hr : 0 ≤ r) (hr₀ : 0 ≤ r₀) :
    lqaSmoothedNorm ε r = lqaSmoothedNorm ε r₀ + (r ^ 2 - r₀ ^ 2) / (2 * (r₀ + ε)) ↔
      r = r₀ := by
  refine ⟨fun heq ↦ ?_, fun h ↦ by subst h; simp⟩
  by_contra hne; linarith [lqaSmoothedNorm_lt_quad_surrogate_of_ne hε hr hr₀ hne]

end LqaSmoothedPenalty

section MmLqaSolvers

/-- Coordinatewise MM-LQA weight `q_p = 2 * γ_p / (2 * |u_p| + ε)`. -/
def mmLqaCoordWeight (γp ε up : ℝ) : ℝ := 2 * γp / (2 * |up| + ε)

theorem mmLqaCoordWeight_def (γp ε up : ℝ) :
    mmLqaCoordWeight γp ε up = 2 * γp / (2 * |up| + ε) := rfl

/-- Equivalent `ε / 2`-shifted representation `mmLqaCoordWeight γp ε up = γp / (|up| + ε / 2)`. -/
theorem mmLqaCoordWeight_eq_div_half (γp ε up : ℝ) :
    mmLqaCoordWeight γp ε up = γp / (|up| + ε / 2) := by
  rw [mmLqaCoordWeight_def, show 2 * |up| + ε = 2 * (|up| + ε / 2) by ring,
    mul_div_mul_left γp (|up| + ε / 2) two_ne_zero]

/-- Positivity of `mmLqaCoordWeight` when `0 < γp` and `0 < ε`. -/
theorem mmLqaCoordWeight_pos {γp ε : ℝ} (hγ : 0 < γp) (hε : 0 < ε) (up : ℝ) :
    0 < mmLqaCoordWeight γp ε up :=
  div_pos (mul_pos two_pos hγ) (add_pos_of_nonneg_of_pos (mul_nonneg two_pos.le (abs_nonneg up)) hε)

/-- Single MM-LQA coordinatewise $\ell_1$ update (`\label{Alg:MM-LQA }`, line 562). -/
def mmLqaCoordStep {m n d : ℕ} (L : Matrix (Fin m) (Fin n × Fin d) ℝ)
    (Γξ : Matrix (Fin m) (Fin m) ℝ) (γ : Fin n × Fin d → ℝ) (ε : ℝ)
    (y : Fin m → ℝ) (u : Fin n × Fin d → ℝ) : Fin n × Fin d → ℝ :=
  (Lᵀ * Γξ⁻¹ * L + Matrix.diagonal (fun p ↦ mmLqaCoordWeight (γ p) ε (u p)))⁻¹ *ᵥ
    (Lᵀ *ᵥ (Γξ⁻¹ *ᵥ y))

theorem mmLqaCoordStep_def {m n d : ℕ} (L : Matrix (Fin m) (Fin n × Fin d) ℝ)
    (Γξ : Matrix (Fin m) (Fin m) ℝ) (γ : Fin n × Fin d → ℝ) (ε : ℝ)
    (y : Fin m → ℝ) (u : Fin n × Fin d → ℝ) :
    mmLqaCoordStep L Γξ γ ε y u =
      (Lᵀ * Γξ⁻¹ * L + Matrix.diagonal (fun p ↦ mmLqaCoordWeight (γ p) ε (u p)))⁻¹ *ᵥ
        (Lᵀ *ᵥ (Γξ⁻¹ *ᵥ y)) := rfl

/-- Positive definiteness of the MM-LQA coordinatewise normal matrix
`Lᵀ Γ_ξ⁻¹ L + diag(q)` when `Γ_ξ.PosDef`, `∀ p, 0 < γ p`, and `0 < ε`. -/
theorem posDef_mmLqaCoordSystem {m n d : ℕ} (L : Matrix (Fin m) (Fin n × Fin d) ℝ)
    {Γξ : Matrix (Fin m) (Fin m) ℝ} (hΓξ : Γξ.PosDef)
    {γ : Fin n × Fin d → ℝ} (hγ : ∀ p, 0 < γ p) {ε : ℝ} (hε : 0 < ε)
    (u : Fin n × Fin d → ℝ) :
    (Lᵀ * Γξ⁻¹ * L + Matrix.diagonal (fun p ↦ mmLqaCoordWeight (γ p) ε (u p))).PosDef := by
  have hQ : (Matrix.diagonal (fun p ↦ mmLqaCoordWeight (γ p) ε (u p))).PosDef :=
    Matrix.posDef_diagonal_iff.mpr fun p ↦ mmLqaCoordWeight_pos (hγ p) hε (u p)
  have hL : (Lᵀ * Γξ⁻¹ * L).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hΓξ.inv.posSemidef.conjTranspose_mul_mul_same L
  exact hQ.posSemidef_add hL

/-- `ε / 2`-smoothed coordinatewise $\ell_1$ objective majorized by `\label{Alg:MM-LQA }`. -/
def mmLqaCoordSmoothedObjective {m n d : ℕ} (L : Matrix (Fin m) (Fin n × Fin d) ℝ)
    (Γξ : Matrix (Fin m) (Fin m) ℝ) (γ : Fin n × Fin d → ℝ) (ε : ℝ)
    (y : Fin m → ℝ) (u : Fin n × Fin d → ℝ) : ℝ :=
  (1 / 2) * noiseMisfitSq Γξ (y - L *ᵥ u) +
    ∑ p : Fin n × Fin d, γ p * lqaSmoothedNorm (ε / 2) |u p|

theorem mmLqaCoordSmoothedObjective_def {m n d : ℕ} (L : Matrix (Fin m) (Fin n × Fin d) ℝ)
    (Γξ : Matrix (Fin m) (Fin m) ℝ) (γ : Fin n × Fin d → ℝ) (ε : ℝ)
    (y : Fin m → ℝ) (u : Fin n × Fin d → ℝ) :
    mmLqaCoordSmoothedObjective L Γξ γ ε y u =
      (1 / 2) * noiseMisfitSq Γξ (y - L *ᵥ u) +
        ∑ p : Fin n × Fin d, γ p * lqaSmoothedNorm (ε / 2) |u p| := rfl

private lemma sum_lqaSmoothedNorm_le_add_quad_diff {ι : Type*} [Fintype ι]
    {w r₁ r₀ : ι → ℝ} {δ : ℝ} (hδ : 0 < δ) (hw : ∀ i, 0 ≤ w i)
    (hr₁ : ∀ i, 0 ≤ r₁ i) (hr₀ : ∀ i, 0 ≤ r₀ i) :
    ∑ i : ι, w i * lqaSmoothedNorm δ (r₁ i) ≤
      (∑ i : ι, w i * lqaSmoothedNorm δ (r₀ i)) +
        (∑ i : ι, w i * (r₁ i ^ 2 / (2 * (r₀ i + δ)))) -
        (∑ i : ι, w i * (r₀ i ^ 2 / (2 * (r₀ i + δ)))) := by
  have hmaj : ∑ i : ι, w i * lqaSmoothedNorm δ (r₁ i) ≤
      ∑ i : ι, (w i * lqaSmoothedNorm δ (r₀ i) +
        (w i * (r₁ i ^ 2 / (2 * (r₀ i + δ))) - w i * (r₀ i ^ 2 / (2 * (r₀ i + δ))))) := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hmul := mul_le_mul_of_nonneg_left
      (lqaSmoothedNorm_le_quad_surrogate hδ (hr₁ i) (hr₀ i)) (hw i)
    linarith [show w i * ((r₁ i ^ 2 - r₀ i ^ 2) / (2 * (r₀ i + δ))) =
      w i * (r₁ i ^ 2 / (2 * (r₀ i + δ))) - w i * (r₀ i ^ 2 / (2 * (r₀ i + δ))) by ring]
  simpa only [Finset.sum_add_distrib, Finset.sum_sub_distrib, add_sub_assoc] using hmaj

/-- Quantitative MM-LQA descent inequality for `\label{Alg:MM-LQA }`: each step decreases
`mmLqaCoordSmoothedObjective` by at least the SPD quadratic norm of `u - u⁺`. -/
theorem mmLqaCoordSmoothedObjective_step_gap {m n d : ℕ}
    (L : Matrix (Fin m) (Fin n × Fin d) ℝ) {Γξ : Matrix (Fin m) (Fin m) ℝ} (hΓξ : Γξ.PosDef)
    {γ : Fin n × Fin d → ℝ} (hγ : ∀ p, 0 < γ p) {ε : ℝ} (hε : 0 < ε)
    (y : Fin m → ℝ) (u : Fin n × Fin d → ℝ) :
    let u₁ := mmLqaCoordStep L Γξ γ ε y u
    let P := Lᵀ * Γξ⁻¹ * L + Matrix.diagonal (fun p ↦ mmLqaCoordWeight (γ p) ε (u p))
    mmLqaCoordSmoothedObjective L Γξ γ ε y u₁ +
        (1 / 2) * ((u - u₁) ⬝ᵥ (P *ᵥ (u - u₁))) ≤
      mmLqaCoordSmoothedObjective L Γξ γ ε y u := by
  intro u₁ P
  let Γx : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ :=
    Matrix.diagonal (fun p ↦ (mmLqaCoordWeight (γ p) ε (u p))⁻¹)
  have hΓx : Γx.PosDef := Matrix.posDef_diagonal_iff.mpr fun p ↦
    inv_pos.mpr (mmLqaCoordWeight_pos (hγ p) hε (u p))
  have hΓx_inv : Γx⁻¹ = Matrix.diagonal (fun p ↦ mmLqaCoordWeight (γ p) ε (u p)) := by
    apply Matrix.inv_eq_right_inv; ext p q
    simp only [Γx, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs with h
    · exact inv_mul_cancel₀ (mmLqaCoordWeight_pos (hγ p) hε (u p)).ne'
    · rfl
  have hgap := regularizedLS_sq_gap L hΓξ hΓx y u
  dsimp only at hgap
  rw [hΓx_inv, ← mmLqaCoordStep_def, ← noiseMisfitSq_def, ← noiseMisfitSq_def] at hgap
  have hquad : ∀ v : Fin n × Fin d → ℝ,
      (1 / 2) * (v ⬝ᵥ ((Matrix.diagonal fun p ↦ mmLqaCoordWeight (γ p) ε (u p)) *ᵥ v)) =
        ∑ p : Fin n × Fin d, γ p * (|v p| ^ 2 / (2 * (|u p| + ε / 2))) := fun v ↦ by
    simp only [dotProduct, Matrix.mulVec_diagonal, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hden : |u p| + ε / 2 ≠ 0 :=
      (add_pos_of_nonneg_of_pos (abs_nonneg (u p)) (half_pos hε)).ne'
    rw [sq_abs, mmLqaCoordWeight_eq_div_half]; field_simp [hden]
  rw [hquad u, hquad u₁] at hgap
  have hmaj := sum_lqaSmoothedNorm_le_add_quad_diff (half_pos hε) (fun p ↦ (hγ p).le)
    (fun p ↦ abs_nonneg (u₁ p)) (fun p ↦ abs_nonneg (u p))
  rw [mmLqaCoordSmoothedObjective_def, mmLqaCoordSmoothedObjective_def]
  linarith

/-- Non-strict monotone descent of `mmLqaCoordSmoothedObjective` under `mmLqaCoordStep`. -/
theorem mmLqaCoordSmoothedObjective_step_le {m n d : ℕ}
    (L : Matrix (Fin m) (Fin n × Fin d) ℝ) {Γξ : Matrix (Fin m) (Fin m) ℝ} (hΓξ : Γξ.PosDef)
    {γ : Fin n × Fin d → ℝ} (hγ : ∀ p, 0 < γ p) {ε : ℝ} (hε : 0 < ε)
    (y : Fin m → ℝ) (u : Fin n × Fin d → ℝ) :
    mmLqaCoordSmoothedObjective L Γξ γ ε y (mmLqaCoordStep L Γξ γ ε y u) ≤
      mmLqaCoordSmoothedObjective L Γξ γ ε y u := by
  have hnn := (posDef_mmLqaCoordSystem L hΓξ hγ hε u).posSemidef.dotProduct_mulVec_nonneg
    (u - mmLqaCoordStep L Γξ γ ε y u)
  simp only [star_trivial] at hnn
  linarith [mmLqaCoordSmoothedObjective_step_gap L hΓξ hγ hε y u]

/-- Strict monotone descent of the `ε / 2`-smoothed coordinate $\ell_1$ objective whenever
`mmLqaCoordStep L Γξ γ ε y u ≠ u`. -/
theorem mmLqaCoordSmoothedObjective_step_lt {m n d : ℕ}
    (L : Matrix (Fin m) (Fin n × Fin d) ℝ) {Γξ : Matrix (Fin m) (Fin m) ℝ} (hΓξ : Γξ.PosDef)
    {γ : Fin n × Fin d → ℝ} (hγ : ∀ p, 0 < γ p) {ε : ℝ} (hε : 0 < ε)
    (y : Fin m → ℝ) {u : Fin n × Fin d → ℝ} (hne : mmLqaCoordStep L Γξ γ ε y u ≠ u) :
    mmLqaCoordSmoothedObjective L Γξ γ ε y (mmLqaCoordStep L Γξ γ ε y u) <
      mmLqaCoordSmoothedObjective L Γξ γ ε y u := by
  have hpos := (posDef_mmLqaCoordSystem L hΓξ hγ hε u).dotProduct_mulVec_pos
    (sub_ne_zero.mpr hne.symm)
  simp only [star_trivial] at hpos
  linarith [mmLqaCoordSmoothedObjective_step_gap L hΓξ hγ hε y u]

/-- Group-Laplace MM-LQA block weight `q_k = w_k / (‖x_k‖₂ + ε)` (`\label{MM-LQA_L_p}`, $p = 2$). -/
def mmLqaGroupWeight {d : ℕ} (wk ε : ℝ) (xk : EuclideanSpace ℝ (Fin d)) : ℝ := wk / (‖xk‖ + ε)

theorem mmLqaGroupWeight_def {d : ℕ} (wk ε : ℝ) (xk : EuclideanSpace ℝ (Fin d)) :
    mmLqaGroupWeight wk ε xk = wk / (‖xk‖ + ε) := rfl

/-- Positivity of `mmLqaGroupWeight` when `0 < wk` and `0 < ε`. -/
theorem mmLqaGroupWeight_pos {d : ℕ} {wk ε : ℝ} (hw : 0 < wk) (hε : 0 < ε)
    (xk : EuclideanSpace ℝ (Fin d)) : 0 < mmLqaGroupWeight wk ε xk :=
  div_pos hw (add_pos_of_nonneg_of_pos (norm_nonneg xk) hε)

/-- Single MM-LQA Group-Laplace ($p = 2$) update (`\label{MM-LQA_L_p}`, line 784). -/
def mmLqaGroupStep {m n d : ℕ} (L : Matrix (Fin m) (Fin n × Fin d) ℝ)
    (Γξ : Matrix (Fin m) (Fin m) ℝ) (w : Fin n → ℝ) (ε : ℝ)
    (y : Fin m → ℝ) (x : Fin n × Fin d → ℝ) : Fin n × Fin d → ℝ :=
  (Lᵀ * Γξ⁻¹ * L +
      blockDiagMatrix d (fun k ↦ mmLqaGroupWeight (w k) ε (dipoleBlock x k)))⁻¹ *ᵥ
    (Lᵀ *ᵥ (Γξ⁻¹ *ᵥ y))

theorem mmLqaGroupStep_def {m n d : ℕ} (L : Matrix (Fin m) (Fin n × Fin d) ℝ)
    (Γξ : Matrix (Fin m) (Fin m) ℝ) (w : Fin n → ℝ) (ε : ℝ)
    (y : Fin m → ℝ) (x : Fin n × Fin d → ℝ) :
    mmLqaGroupStep L Γξ w ε y x =
      (Lᵀ * Γξ⁻¹ * L +
          blockDiagMatrix d (fun k ↦ mmLqaGroupWeight (w k) ε (dipoleBlock x k)))⁻¹ *ᵥ
        (Lᵀ *ᵥ (Γξ⁻¹ *ᵥ y)) := rfl

/-- Positive definiteness of the Group-Laplace MM-LQA normal matrix when `Γ_ξ.PosDef`,
`∀ k, 0 < w k`, and `0 < ε`. -/
theorem posDef_mmLqaGroupSystem {m n d : ℕ} (L : Matrix (Fin m) (Fin n × Fin d) ℝ)
    {Γξ : Matrix (Fin m) (Fin m) ℝ} (hΓξ : Γξ.PosDef)
    {w : Fin n → ℝ} (hw : ∀ k, 0 < w k) {ε : ℝ} (hε : 0 < ε)
    (x : Fin n × Fin d → ℝ) :
    (Lᵀ * Γξ⁻¹ * L +
      blockDiagMatrix d (fun k ↦ mmLqaGroupWeight (w k) ε (dipoleBlock x k))).PosDef := by
  have hQ := posDef_blockDiagMatrix (d := d)
    (fun k ↦ mmLqaGroupWeight_pos (hw k) hε (dipoleBlock x k))
  have hL : (Lᵀ * Γξ⁻¹ * L).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hΓξ.inv.posSemidef.conjTranspose_mul_mul_same L
  exact hQ.posSemidef_add hL

/-- `ε`-smoothed Group-Laplace objective majorized by `\label{MM-LQA_L_p}` ($p = 2$). -/
def mmLqaGroupSmoothedObjective {m n d : ℕ} (L : Matrix (Fin m) (Fin n × Fin d) ℝ)
    (Γξ : Matrix (Fin m) (Fin m) ℝ) (w : Fin n → ℝ) (ε : ℝ)
    (y : Fin m → ℝ) (x : Fin n × Fin d → ℝ) : ℝ :=
  (1 / 2) * noiseMisfitSq Γξ (y - L *ᵥ x) +
    ∑ k : Fin n, w k * lqaSmoothedNorm ε ‖dipoleBlock x k‖

/-- Unfolding formula for `mmLqaGroupSmoothedObjective`. -/
theorem mmLqaGroupSmoothedObjective_def {m n d : ℕ} (L : Matrix (Fin m) (Fin n × Fin d) ℝ)
    (Γξ : Matrix (Fin m) (Fin m) ℝ) (w : Fin n → ℝ) (ε : ℝ)
    (y : Fin m → ℝ) (x : Fin n × Fin d → ℝ) :
    mmLqaGroupSmoothedObjective L Γξ w ε y x =
      (1 / 2) * noiseMisfitSq Γξ (y - L *ᵥ x) +
        ∑ k : Fin n, w k * lqaSmoothedNorm ε ‖dipoleBlock x k‖ := rfl

/-- Quantitative MM-LQA descent inequality for `\label{MM-LQA_L_p}` ($p = 2$). -/
theorem mmLqaGroupSmoothedObjective_step_gap {m n d : ℕ}
    (L : Matrix (Fin m) (Fin n × Fin d) ℝ) {Γξ : Matrix (Fin m) (Fin m) ℝ} (hΓξ : Γξ.PosDef)
    {w : Fin n → ℝ} (hw : ∀ k, 0 < w k) {ε : ℝ} (hε : 0 < ε)
    (y : Fin m → ℝ) (x : Fin n × Fin d → ℝ) :
    let x₁ := mmLqaGroupStep L Γξ w ε y x
    let P := Lᵀ * Γξ⁻¹ * L +
      blockDiagMatrix d (fun k ↦ mmLqaGroupWeight (w k) ε (dipoleBlock x k))
    mmLqaGroupSmoothedObjective L Γξ w ε y x₁ +
        (1 / 2) * ((x - x₁) ⬝ᵥ (P *ᵥ (x - x₁))) ≤
      mmLqaGroupSmoothedObjective L Γξ w ε y x := by
  intro x₁ P
  let q : Fin n → ℝ := fun k ↦ mmLqaGroupWeight (w k) ε (dipoleBlock x k)
  have hq : ∀ k, 0 < q k := fun k ↦ mmLqaGroupWeight_pos (hw k) hε (dipoleBlock x k)
  let Γx : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ := blockDiagMatrix d (fun k ↦ (q k)⁻¹)
  have hΓx : Γx.PosDef := posDef_blockDiagMatrix (fun k ↦ inv_pos.mpr (hq k))
  have hΓx_inv : Γx⁻¹ = blockDiagMatrix d q := by
    rw [blockDiagMatrix_inv (fun k ↦ inv_ne_zero (hq k).ne')]
    congr 1; funext k; exact inv_inv (q k)
  have hgap := regularizedLS_sq_gap L hΓξ hΓx y x
  dsimp only at hgap
  rw [hΓx_inv, ← mmLqaGroupStep_def, ← noiseMisfitSq_def, ← noiseMisfitSq_def] at hgap
  have hquad : ∀ v : Fin n × Fin d → ℝ,
      (1 / 2) * (v ⬝ᵥ (blockDiagMatrix d q *ᵥ v)) =
        ∑ k : Fin n, w k * (‖dipoleBlock v k‖ ^ 2 / (2 * (‖dipoleBlock x k‖ + ε))) := fun v ↦ by
    rw [dotProduct_blockDiagMatrix_mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp [q]; rw [mmLqaGroupWeight_def]
    have hden : ‖dipoleBlock x k‖ + ε ≠ 0 :=
      (add_pos_of_nonneg_of_pos (norm_nonneg _) hε).ne'
    field_simp [hden]
  rw [hquad x, hquad x₁] at hgap
  have hmaj := sum_lqaSmoothedNorm_le_add_quad_diff hε (fun k ↦ (hw k).le)
    (fun k ↦ norm_nonneg (dipoleBlock x₁ k)) (fun k ↦ norm_nonneg (dipoleBlock x k))
  rw [mmLqaGroupSmoothedObjective_def, mmLqaGroupSmoothedObjective_def]
  linarith

/-- Non-strict monotone descent of `mmLqaGroupSmoothedObjective` under `mmLqaGroupStep`. -/
theorem mmLqaGroupSmoothedObjective_step_le {m n d : ℕ}
    (L : Matrix (Fin m) (Fin n × Fin d) ℝ) {Γξ : Matrix (Fin m) (Fin m) ℝ} (hΓξ : Γξ.PosDef)
    {w : Fin n → ℝ} (hw : ∀ k, 0 < w k) {ε : ℝ} (hε : 0 < ε)
    (y : Fin m → ℝ) (x : Fin n × Fin d → ℝ) :
    mmLqaGroupSmoothedObjective L Γξ w ε y (mmLqaGroupStep L Γξ w ε y x) ≤
      mmLqaGroupSmoothedObjective L Γξ w ε y x := by
  have hnn := (posDef_mmLqaGroupSystem L hΓξ hw hε x).posSemidef.dotProduct_mulVec_nonneg
    (x - mmLqaGroupStep L Γξ w ε y x)
  simp only [star_trivial] at hnn
  linarith [mmLqaGroupSmoothedObjective_step_gap L hΓξ hw hε y x]

/-- Strict monotone descent of the `ε`-smoothed Group-Laplace objective whenever
`mmLqaGroupStep L Γξ w ε y x ≠ x`. -/
theorem mmLqaGroupSmoothedObjective_step_lt {m n d : ℕ}
    (L : Matrix (Fin m) (Fin n × Fin d) ℝ) {Γξ : Matrix (Fin m) (Fin m) ℝ} (hΓξ : Γξ.PosDef)
    {w : Fin n → ℝ} (hw : ∀ k, 0 < w k) {ε : ℝ} (hε : 0 < ε)
    (y : Fin m → ℝ) {x : Fin n × Fin d → ℝ} (hne : mmLqaGroupStep L Γξ w ε y x ≠ x) :
    mmLqaGroupSmoothedObjective L Γξ w ε y (mmLqaGroupStep L Γξ w ε y x) <
      mmLqaGroupSmoothedObjective L Γξ w ε y x := by
  have hpos := (posDef_mmLqaGroupSystem L hΓξ hw hε x).dotProduct_mulVec_pos
    (sub_ne_zero.mpr hne.symm)
  simp only [star_trivial] at hpos
  linarith [mmLqaGroupSmoothedObjective_step_gap L hΓξ hw hε y x]

/-- For scalar dipoles (`d = 1`), `\label{MM-LQA_L_p}` ($p = 2$) with smoothing `ε / 2` coincides
identically with `\label{Alg:MM-LQA }` with smoothing `ε`. -/
theorem mmLqaGroupStep_fin_one_eq_mmLqaCoordStep {m n : ℕ}
    (L : Matrix (Fin m) (Fin n × Fin 1) ℝ) (Γξ : Matrix (Fin m) (Fin m) ℝ)
    (w : Fin n → ℝ) (ε : ℝ) (y : Fin m → ℝ) (x : Fin n × Fin 1 → ℝ) :
    mmLqaGroupStep L Γξ w (ε / 2) y x = mmLqaCoordStep L Γξ (fun p ↦ w p.1) ε y x ∧
      mmLqaGroupSmoothedObjective L Γξ w (ε / 2) y x =
        mmLqaCoordSmoothedObjective L Γξ (fun p ↦ w p.1) ε y x := by
  have hnorm : ∀ k : Fin n, ‖dipoleBlock x k‖ = |x (k, 0)| := fun k ↦ by
    rw [← dipoleBlockL1_fin_one, dipoleBlockL1_def, Fin.sum_univ_one]
  refine ⟨?_, ?_⟩
  · rw [mmLqaGroupStep_def, mmLqaCoordStep_def]; congr 3; ext p q
    rw [blockDiagMatrix_apply, Matrix.diagonal_apply]
    split_ifs with hpq
    · rw [mmLqaGroupWeight_def, hnorm p.1, ← Fin.fin_one_eq_zero p.2,
        ← mmLqaCoordWeight_eq_div_half]
    · rfl
  · rw [mmLqaGroupSmoothedObjective_def, mmLqaCoordSmoothedObjective_def, Fintype.sum_prod_type]
    congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Fin.sum_univ_one, hnorm k]

/-- Isotropic block-$\ell_1$ step written in `\label{MM-LQA_L_p}` at $p = 1$. -/
def mmLqaBlockL1Step {m n d : ℕ} (L : Matrix (Fin m) (Fin n × Fin d) ℝ)
    (Γξ : Matrix (Fin m) (Fin m) ℝ) (w : Fin n → ℝ) (ε : ℝ)
    (y : Fin m → ℝ) (x : Fin n × Fin d → ℝ) : Fin n × Fin d → ℝ :=
  (Lᵀ * Γξ⁻¹ * L + blockDiagMatrix d (fun k ↦ w k / (dipoleBlockL1 x k + ε)))⁻¹ *ᵥ
    (Lᵀ *ᵥ (Γξ⁻¹ *ᵥ y))

theorem mmLqaBlockL1Step_def {m n d : ℕ} (L : Matrix (Fin m) (Fin n × Fin d) ℝ)
    (Γξ : Matrix (Fin m) (Fin m) ℝ) (w : Fin n → ℝ) (ε : ℝ)
    (y : Fin m → ℝ) (x : Fin n × Fin d → ℝ) :
    mmLqaBlockL1Step L Γξ w ε y x =
      (Lᵀ * Γξ⁻¹ * L + blockDiagMatrix d (fun k ↦ w k / (dipoleBlockL1 x k + ε)))⁻¹ *ᵥ
        (Lᵀ *ᵥ (Γξ⁻¹ *ᵥ y)) := rfl

private lemma strict_min_half_sq_add_abs {a : ℝ} (ha : 1 ≤ a) {t : ℝ} (ht : t ≠ a - 1) :
    (1 / 2 : ℝ) * (a - (a - 1)) ^ 2 + |a - 1| < (1 / 2 : ℝ) * (a - t) ^ 2 + |t| := by
  rw [abs_of_nonneg (by linarith : 0 ≤ a - 1)]
  have hpos : 0 < (1 / 2 : ℝ) * (t - (a - 1)) ^ 2 :=
    mul_pos (by norm_num) (sq_pos_of_ne_zero (sub_ne_zero.mpr ht))
  rcases le_total t 0 with hle | hge
  · rw [abs_of_nonpos hle]
    linarith [show ((1 / 2 : ℝ) * (a - t) ^ 2 + -t) -
      ((1 / 2 : ℝ) * (a - (a - 1)) ^ 2 + (a - 1)) =
      (1 / 2 : ℝ) * (t - (a - 1)) ^ 2 + (-2 * t) by ring]
  · rw [abs_of_nonneg hge]
    linarith [show ((1 / 2 : ℝ) * (a - t) ^ 2 + t) -
      ((1 / 2 : ℝ) * (a - (a - 1)) ^ 2 + (a - 1)) =
      (1 / 2 : ℝ) * (t - (a - 1)) ^ 2 by ring]

/-- Nondegenerate $m = 2, n = 1, d = 2$ counterexample to `\label{MM-LQA_L_p}` at $p = 1$: for
orthogonal `L = I_2`, `Γ_ξ = I_2`, `w = ![1]`, and `y = ![3, 2]`, the unique global minimizer of
`weightedLaplaceObjective` (`wMCE`) is `x* = (2, 1)`, whereas `mmLqaBlockL1Step` maps `x*` at
`ε = 0` to `(9 / 4, 3 / 2) ≠ x*` and has `mmLqaBlockL1Step L Γ_ξ w ε y x* ≠ x*` for every
`ε ≥ 0`. -/
theorem mmLqaBlockL1Step_fin_two_discrepancy_witness :
    let L : Matrix (Fin 2) (Fin 1 × Fin 2) ℝ := Matrix.of fun r p ↦ if r = p.2 then 1 else 0
    let Γξ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let w : Fin 1 → ℝ := ![1]
    let y : Fin 2 → ℝ := ![3, 2]
    let xstar : Fin 1 × Fin 2 → ℝ := fun p ↦ ![2, 1] p.2
    Γξ.PosDef ∧ (∀ k, 0 < w k) ∧ xstar (0, 0) = 2 ∧ xstar (0, 1) = 1 ∧
      (∀ x, x ≠ xstar → weightedLaplaceObjective L Γξ w y xstar <
        weightedLaplaceObjective L Γξ w y x) ∧
      IsMinOn (weightedLaplaceObjective L Γξ w y) Set.univ xstar ∧
      mmLqaBlockL1Step L Γξ w 0 y xstar (0, 0) = 9 / 4 ∧
      mmLqaBlockL1Step L Γξ w 0 y xstar (0, 1) = 3 / 2 ∧
      (∀ ε ≥ 0, mmLqaBlockL1Step L Γξ w ε y xstar ≠ xstar) := by
  intro L Γξ w y xstar
  have hΓξ : Γξ.PosDef := Matrix.PosDef.one
  have hw : ∀ k : Fin 1, 0 < w k := fun k ↦ by rw [Fin.fin_one_eq_zero k]; norm_num [w]
  have hΓinv : Γξ⁻¹ = 1 := inv_one
  have hLx : ∀ z : Fin 1 × Fin 2 → ℝ, ∀ r : Fin 2, (L *ᵥ z) r = z (0, r) := fun z r ↦ by
    simp [L, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  have hLty : ∀ p : Fin 1 × Fin 2, (Lᵀ *ᵥ (Γξ⁻¹ *ᵥ y)) p = y p.2 := by
    rintro ⟨p1, p2⟩; rw [hΓinv, Matrix.one_mulVec]
    fin_cases p2 <;> simp [L, Matrix.mulVec, dotProduct]
  have hLtL : Lᵀ * Γξ⁻¹ * L = (1 : Matrix (Fin 1 × Fin 2) (Fin 1 × Fin 2) ℝ) := by
    rw [hΓinv, Matrix.mul_one]; ext ⟨p1, p2⟩ ⟨q1, q2⟩
    rw [Fin.fin_one_eq_zero p1, Fin.fin_one_eq_zero q1]
    simp only [L, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply,
      Prod.mk.injEq, true_and]
    fin_cases p2 <;> fin_cases q2 <;> simp
  have hobj : ∀ z : Fin 1 × Fin 2 → ℝ, weightedLaplaceObjective L Γξ w y z =
      ((1 / 2 : ℝ) * (3 - z (0, 0)) ^ 2 + |z (0, 0)|) +
        ((1 / 2 : ℝ) * (2 - z (0, 1)) ^ 2 + |z (0, 1)|) := fun z ↦ by
    rw [weightedLaplaceObjective_def, noiseMisfitSq_def, hΓinv, Matrix.one_mulVec]
    simp only [dotProduct, Fin.sum_univ_two, Fin.sum_univ_one, Pi.sub_apply, hLx z,
      dipoleBlockL1_def, y, w, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  have hcoord : ∀ (a : ℝ) (ha : 1 ≤ a) (t : ℝ),
      (1 / 2 : ℝ) * (a - (a - 1)) ^ 2 + |a - 1| ≤ (1 / 2 : ℝ) * (a - t) ^ 2 + |t| := fun a ha t ↦ by
    by_cases ht : t = a - 1
    · rw [ht]
    · exact (strict_min_half_sq_add_abs ha ht).le
  have hstrict : ∀ x, x ≠ xstar → weightedLaplaceObjective L Γξ w y xstar <
      weightedLaplaceObjective L Γξ w y x := by
    intro x hx
    have hne_or : x (0, 0) ≠ 2 ∨ x (0, 1) ≠ 1 := by
      by_contra hnot; push Not at hnot; apply hx; ext ⟨k, i⟩
      rw [Fin.fin_one_eq_zero k]; fin_cases i <;> [exact hnot.1; exact hnot.2]
    rw [hobj xstar, hobj x]
    change ((1 / 2 : ℝ) * (3 - 2) ^ 2 + |(2 : ℝ)|) + ((1 / 2 : ℝ) * (2 - 1) ^ 2 + |(1 : ℝ)|) < _
    rcases hne_or with h0 | h1
    · have hlt0 := strict_min_half_sq_add_abs (a := 3) (t := x (0, 0)) (by norm_num)
        (by intro heq; exact h0 (by linarith))
      have hle1 := hcoord 2 (by norm_num) (x (0, 1))
      norm_num at hlt0 hle1 ⊢; linarith
    · have hlt1 := strict_min_half_sq_add_abs (a := 2) (t := x (0, 1)) (by norm_num)
        (by intro heq; exact h1 (by linarith))
      have hle0 := hcoord 3 (by norm_num) (x (0, 0))
      norm_num at hlt1 hle0 ⊢; linarith
  have hmin : IsMinOn (weightedLaplaceObjective L Γξ w y) Set.univ xstar := by
    rw [isMinOn_univ_iff]; intro x
    by_cases hx : x = xstar <;> [rw [hx]; exact (hstrict x hx).le]
  have hstep_eval : ∀ ε : ℝ, 0 ≤ ε → ∀ p : Fin 1 × Fin 2,
      mmLqaBlockL1Step L Γξ w ε y xstar p = y p.2 * (3 + ε) / (4 + ε) := by
    intro ε hε p
    have hl1 : dipoleBlockL1 xstar 0 = 3 := by
      rw [dipoleBlockL1_def, Fin.sum_univ_two]; norm_num [xstar]
    have hsys : Lᵀ * Γξ⁻¹ * L + blockDiagMatrix 2 (fun k ↦ w k / (dipoleBlockL1 xstar k + ε)) =
        Matrix.diagonal (fun _ : Fin 1 × Fin 2 ↦ (4 + ε) / (3 + ε)) := by
      rw [hLtL]; ext a b
      rw [Matrix.add_apply, Matrix.one_apply, blockDiagMatrix_apply, Matrix.diagonal_apply]
      split_ifs with hab
      · rw [Fin.fin_one_eq_zero a.1, hl1]; simp only [w, Matrix.cons_val_zero]
        field_simp [show 3 + ε ≠ 0 by linarith]; ring
      · ring
    have hinv : (Matrix.diagonal (fun _ : Fin 1 × Fin 2 ↦ (4 + ε) / (3 + ε)))⁻¹ =
        Matrix.diagonal (fun _ : Fin 1 × Fin 2 ↦ (3 + ε) / (4 + ε)) := by
      apply Matrix.inv_eq_right_inv; ext a b
      simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
      split_ifs
      · field_simp [show 3 + ε ≠ 0 by linarith, show 4 + ε ≠ 0 by linarith]
      · rfl
    rw [mmLqaBlockL1Step_def, hsys, hinv, Matrix.mulVec_diagonal, hLty]; ring
  refine ⟨hΓξ, hw, rfl, rfl, hstrict, hmin, ?_, ?_, fun ε hε hfp ↦ ?_⟩
  · have h := hstep_eval 0 le_rfl (0, 0); norm_num [y] at h; exact h
  · have h := hstep_eval 0 le_rfl (0, 1); norm_num [y] at h; exact h
  · have h0 := congrArg (fun f ↦ f (0, 0)) hfp
    rw [hstep_eval ε hε (0, 0)] at h0; simp only [y, xstar, Matrix.cons_val_zero] at h0
    rw [div_eq_iff (show (4 + ε : ℝ) ≠ 0 by linarith)] at h0; linarith

end MmLqaSolvers

end Papers.arxiv_2604_05913
