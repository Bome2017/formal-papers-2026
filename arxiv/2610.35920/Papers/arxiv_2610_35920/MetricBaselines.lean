module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: D Yang Eng, "Geometric priors for
   single-patch neural Calabi--Yau metrics on the quintic: a conservative fixed-$ψ$ Ablation
   study", arXiv:2610.35920, https://arxiv.org/abs/2610.35920, DOI:
   https://doi.org/10.1088/2632-2153/ae7494. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
- Author: D Yang Eng
- Title: "Geometric priors for single-patch neural Calabi-Yau metrics on the quintic:
  a conservative fixed-ψ Ablation study"
- Source: arXiv:2610.35920 (v1), https://arxiv.org/abs/2610.35920
  (2026 Mach. Learn.: Sci. Technol. 7 035049, DOI: 10.1088/2632-2153/ae7494)
- Copyright (c) 2026 D Yang Eng. Licensed under Creative Commons Attribution 4.0
  International (CC BY 4.0): https://creativecommons.org/licenses/by/4.0/
  (legal code: https://creativecommons.org/licenses/by/4.0/legalcode).
- Disclaimer of warranties: the source work is provided "as is" without warranties of
  any kind, as set out in Section 5 of CC BY 4.0.
- Adaptation notice: this Lean 4 module is an AI-generated formalization adapted from
  the mathematical formulations in the source paper.
- Non-endorsement notice: nothing in this adaptation implies endorsement by the
  original author or licensor.
-/

public import Papers.arxiv_2610_35920.DispersionLoss
public import Papers.arxiv_2610_35920.DworkQuintic

/-!
# Coordinate Metric Baselines, Structural Obstructions, and Projective Feature Controls

Formalization under standard Lean axioms of the coordinate-based neural Calabi–Yau metric
baselines, their structural Kähler and positivity obstructions, and the rank-one projective feature
control map from D Yang Eng, *Geometric priors for single-patch neural Calabi–Yau metrics on the
quintic: a conservative fixed-$\psi$ Ablation study* (`arXiv:2610.35920v1`):

1. **Cholesky direct-metric architecture and non-Kähler obstruction**: defines `choleskyMetric`,
   `ablationCholeskyMetric`, and `nonKahlerCholeskyFactor`, proving Hermitian symmetry, positive
   definiteness, `ε ^ n ≤ (choleskyMetric ε L).det.re`, positivity of `directMetricRatio` and the
   shared affine-$\eta$ evaluator, and non-existence of a `C³` local Kähler potential.
2. **SIREN periodic-activation coordinate potential and open positivity constraint**: defines
   `sirenActivation`, `sirenLayer`, `homogNormSq`, `sirenPotential`, and `affineSirenPotential`,
   proving smoothness, Hermitian and Kähler symmetries, Fubini–Study baseline positivity, openness
   of positivity under `C²` perturbations, and positivity failure at `fermatPointA` for every
   `ω₀ > 0`.
3. **Rank-one projective feature projector vs raw homogeneous coordinates**: defines
   `projectiveRankOne` ($z z^\dagger / \|z\|^2$) and `rawHomogFeatures`, proving rescaling
   invariance, positive semidefiniteness, idempotence, unit trace, projective faithfulness,
   smoothness on `ℂⁿ \ {0}`, and rescaling gauge failure of raw coordinates.

## Main declarations

All declarations reside in `Papers.arxiv_2610_35920`:

- **Cholesky direct-metric baseline and non-Kähler obstruction**: `choleskyMetric`,
  `ablationCholeskyMetric`, `choleskyMetric_isHermitian`, `ablationCholeskyMetric_isHermitian`,
  `choleskyMetric_posDef`, `ablationCholeskyMetric_posDef`, `pow_le_det_re_choleskyMetric`,
  `directMetricRatio_ablationCholeskyMetric_pos`, `sharedAffineEta_ablationCholeskyMetric_pos`,
  `nonKahlerCholeskyFactor`, `nonKahlerCholeskyFactor_lowerTriangular`,
  `contDiff_nonKahlerCholeskyFactor`, `ablationCholeskyMetric_nonKahlerCholeskyFactor_posDef`,
  `wirtDel_ablationCholeskyMetric_nonKahlerCholeskyFactor_ne`,
  `not_exists_potential_ablationCholeskyMetric_nonKahlerCholeskyFactor`.
- **SIREN periodic-activation coordinate potential and positivity**: `sirenActivation`,
  `contDiff_sirenActivation`, `sirenLayer`, `contDiff_sirenLayer`, `homogNormSq`,
  `homogNormSq_nonneg`, `homogNormSq_pos_iff`, `homogNormSq_smul`, `sirenPotential`,
  `affineSirenPotential`, `complexHessian_affineSirenPotential_isHermitian`,
  `complexHessian_affineSirenPotential_wirtDel_comm`,
  `complexHessian_affineSirenPotential_zero_posDef`, `exists_pos_sirenPotential_posDef`,
  `exists_siren_perturbation_not_posDef_fermatPointA`.
- **Rank-one projective feature control vs raw homogeneous coordinates**: `projectiveRankOne`,
  `projectiveRankOne_smul`, `projectiveRankOne_isHermitian`, `projectiveRankOne_posSemidef`,
  `projectiveRankOne_mul_self`, `trace_projectiveRankOne`, `projectiveRankOne_eq_iff`,
  `contDiffAt_projectiveRankOne`, `rawHomogFeatures`, `rawHomogFeatures_injective`,
  `rawHomogFeatures_smul_ne`.

## Source correspondence

- `\label{sec:related}` (`related_work_section.tex`, Section 2.2.2): structural Kähler obstruction
  for direct Cholesky metrics (`nonKahlerCholeskyFactor`,
  `wirtDel_ablationCholeskyMetric_nonKahlerCholeskyFactor_ne`,
  `not_exists_potential_ablationCholeskyMetric_nonKahlerCholeskyFactor`) and open pointwise
  positivity constraint vs unconstrained parameter steps (`exists_pos_sirenPotential_posDef`,
  `exists_siren_perturbation_not_posDef_fermatPointA`).
- `\label{sec:methodology}` (`methodology_section.tex`, Sections 3.3–3.4): SIREN coordinate
  potential with explicit $\log \|z\|^2$ term (`sirenActivation`, `sirenLayer`, `homogNormSq`,
  `sirenPotential`, `affineSirenPotential`, `complexHessian_affineSirenPotential_zero_posDef`),
  Cholesky metric $L_\theta L_\theta^\dagger + 10^{-6} I_3$ (`choleskyMetric`,
  `ablationCholeskyMetric`, `choleskyMetric_posDef`, `ablationCholeskyMetric_posDef`,
  `pow_le_det_re_choleskyMetric`, `directMetricRatio_ablationCholeskyMetric_pos`), and rank-one
  projective feature map $z z^\dagger / \|z\|^2$ vs raw coordinates (`projectiveRankOne`,
  `rawHomogFeatures`, `projectiveRankOne_smul`, `projectiveRankOne_eq_iff`,
  `rawHomogFeatures_smul_ne`).
- `\label{sec:results}` and `\label{sec:results-supplementary-controls}` (`results_section.tex`,
  Sections 4.4–4.5): projective-feature stress controls (`projectiveRankOne_posSemidef`,
  `projectiveRankOne_mul_self`, `trace_projectiveRankOne`, `contDiffAt_projectiveRankOne`) and
  shared affine-$\eta$ evaluator positivity (`sharedAffineEta_ablationCholeskyMetric_pos`).
- `\label{sec:discussion}` (`discussion_section.tex`, Section 5.2): positive definiteness without
  Kählerity (`ablationCholeskyMetric_nonKahlerCholeskyFactor_posDef`,
  `not_exists_potential_ablationCholeskyMetric_nonKahlerCholeskyFactor`) and gauge dependence of
  raw homogeneous representatives (`rawHomogFeatures_injective`, `rawHomogFeatures_smul_ne`).
-/

@[expose] public section

namespace Papers.arxiv_2610_35920

open Finset Matrix Topology
open scoped ComplexOrder ContDiff Matrix Matrix.Norms.Elementwise

/-! ### 1. Cholesky Direct-Metric Architecture and Structural Non-Kähler Obstruction -/

section CholeskyBaseline

/-- Positive-definite Hermitian Cholesky metric ansatz `L * Lᴴ + (ε : ℂ) • 1` formed from a complex
factor `L : Matrix (Fin n) (Fin n) ℂ` and diagonal shift `ε : ℝ`. -/
noncomputable def choleskyMetric {n : ℕ} (ε : ℝ) (L : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  L * Lᴴ + (ε : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)

/-- Definitional unfolding of `choleskyMetric`. -/
theorem choleskyMetric_def {n : ℕ} (ε : ℝ) (L : Matrix (Fin n) (Fin n) ℂ) :
    choleskyMetric ε L = L * Lᴴ + (ε : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) := rfl

@[simp, grind =] theorem choleskyMetric_apply {n : ℕ} (ε : ℝ) (L : Matrix (Fin n) (Fin n) ℂ)
    (i j : Fin n) :
    choleskyMetric ε L i j =
      (∑ k : Fin n, L i k * star (L j k)) + if i = j then (ε : ℂ) else 0 := by
  simp [choleskyMetric_def, Matrix.mul_apply, Matrix.one_apply]

/-- The archived `3 × 3` Cholesky direct-metric baseline
`g_θ(z) = L_θ(z) L_θ(z)ᴴ + 10⁻⁶ I_3` (`ε = 1 / 1000000`). -/
noncomputable def ablationCholeskyMetric (L : Matrix (Fin 3) (Fin 3) ℂ) :
    Matrix (Fin 3) (Fin 3) ℂ :=
  choleskyMetric (1 / 1000000) L

/-- Definitional unfolding of `ablationCholeskyMetric`. -/
theorem ablationCholeskyMetric_def (L : Matrix (Fin 3) (Fin 3) ℂ) :
    ablationCholeskyMetric L = choleskyMetric (1 / 1000000) L := rfl

/-- For every real shift `ε` and complex matrix `L`, `choleskyMetric ε L` is Hermitian. -/
theorem choleskyMetric_isHermitian {n : ℕ} (ε : ℝ) (L : Matrix (Fin n) (Fin n) ℂ) :
    (choleskyMetric ε L).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, choleskyMetric_apply, star_add, star_sum, star_mul,
    star_star]
  by_cases hij : i = j <;> simp [hij, eq_comm]

/-- For every `3 × 3` complex matrix `L`, `ablationCholeskyMetric L` is Hermitian. -/
theorem ablationCholeskyMetric_isHermitian (L : Matrix (Fin 3) (Fin 3) ℂ) :
    (ablationCholeskyMetric L).IsHermitian := by
  rw [ablationCholeskyMetric_def]; exact choleskyMetric_isHermitian _ L

private lemma mul_re_dotProduct_le_choleskyMetric {n : ℕ} (ε : ℝ)
    (L : Matrix (Fin n) (Fin n) ℂ) (v : Fin n → ℂ) :
    ε * (star v ⬝ᵥ v).re ≤ (star v ⬝ᵥ (choleskyMetric ε L *ᵥ v)).re := by
  rw [choleskyMetric_def, Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec,
    Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, Complex.add_re, Complex.re_ofReal_mul]
  have hpsd : 0 ≤ (star v ⬝ᵥ ((L * Lᴴ) *ᵥ v)).re :=
    (Matrix.posSemidef_self_mul_conjTranspose L).re_dotProduct_nonneg v
  linarith

/-- Whenever `0 < ε`, `choleskyMetric ε L` is strictly positive definite for every matrix `L`. -/
theorem choleskyMetric_posDef {n : ℕ} {ε : ℝ} (hε : 0 < ε) (L : Matrix (Fin n) (Fin n) ℂ) :
    (choleskyMetric ε L).PosDef := by
  rw [choleskyMetric_def]
  exact Matrix.PosDef.posSemidef_add (Matrix.posSemidef_self_mul_conjTranspose L)
    (Matrix.PosDef.one.smul (RCLike.ofReal_pos.mpr hε))

/-- Pointwise positive definiteness of `ablationCholeskyMetric L` for every `3 × 3` factor `L`. -/
theorem ablationCholeskyMetric_posDef (L : Matrix (Fin 3) (Fin 3) ℂ) :
    (ablationCholeskyMetric L).PosDef := by
  rw [ablationCholeskyMetric_def]; exact choleskyMetric_posDef (by norm_num) L

/-- Uniform determinant lower bound `ε ^ n ≤ Re(det (choleskyMetric ε L))` for `0 < ε`. -/
theorem pow_le_det_re_choleskyMetric {n : ℕ} {ε : ℝ} (hε : 0 < ε)
    (L : Matrix (Fin n) (Fin n) ℂ) :
    ε ^ n ≤ (choleskyMetric ε L).det.re := by
  let hHerm := choleskyMetric_isHermitian ε L
  let U : Matrix (Fin n) (Fin n) ℂ := hHerm.eigenvectorUnitary
  have hU_star : star U * U = 1 := Unitary.star_mul_self_of_mem hHerm.eigenvectorUnitary.2
  have heig (i : Fin n) : ε ≤ hHerm.eigenvalues i := by
    let v : Fin n → ℂ := fun k ↦ U k i
    have hv_norm : (star v ⬝ᵥ v).re = 1 := by
      have h1 := congrArg Complex.re (congrFun (congrFun hU_star i) i)
      simpa [v, Matrix.mul_apply, dotProduct, Matrix.star_apply, Matrix.one_apply_eq] using h1
    have hv_eq : v = ⇑(hHerm.eigenvectorBasis i) := rfl
    rw [hHerm.eigenvalues_eq i, ← hv_eq]
    calc ε = ε * (star v ⬝ᵥ v).re := by rw [hv_norm, mul_one]
      _ ≤ (star v ⬝ᵥ (choleskyMetric ε L *ᵥ v)).re := mul_re_dotProduct_le_choleskyMetric ε L v
  have hdet : (choleskyMetric ε L).det.re = ∏ i : Fin n, hHerm.eigenvalues i := by
    rw [hHerm.det_eq_prod_eigenvalues]
    simpa only [RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_prod] using
      Complex.ofReal_re (∏ i : Fin n, hHerm.eigenvalues i)
  rw [hdet, show ε ^ n = ∏ _i : Fin n, ε by simp]
  exact Finset.prod_le_prod₀ (fun _ _ ↦ hε.le) fun i _ ↦ heig i

/-- Strict positivity of the direct-metric density ratio `directMetricRatio` for
`ablationCholeskyMetric L` whenever `0 < omegaNormSq`. -/
theorem directMetricRatio_ablationCholeskyMetric_pos {omegaNormSq : ℝ}
    (L : Matrix (Fin 3) (Fin 3) ℂ) (hΩ : 0 < omegaNormSq) :
    0 < directMetricRatio (ablationCholeskyMetric L) omegaNormSq :=
  directMetricRatio_pos (ablationCholeskyMetric_posDef L) hΩ

/-- Strict positivity of the shared post-hoc affine density
`Re(det (ablationCholeskyMetric L)) * ‖dworkAffineGrad ψ w δ‖ ^ 2` whenever the eliminated affine
gradient component `dworkAffineGrad ψ w δ` is nonzero. -/
theorem sharedAffineEta_ablationCholeskyMetric_pos (L : Matrix (Fin 3) (Fin 3) ℂ)
    {ψ : ℂ} {w : Fin 4 → ℂ} {δ : Fin 4} (hg : dworkAffineGrad ψ w δ ≠ 0) :
    0 < (ablationCholeskyMetric L).det.re * ‖dworkAffineGrad ψ w δ‖ ^ 2 := by
  rw [← directMetricRatio_inv_eq_mul]
  exact directMetricRatio_ablationCholeskyMetric_pos L
    (inv_pos.mpr (sq_pos_of_pos (norm_pos_iff.mpr hg)))

/-- Smooth lower-triangular `3 × 3` Cholesky factor `I_3 + E_{1, 0} w̄₁` witnessing that smooth
positive-definite Cholesky metrics need not be locally Kähler. -/
noncomputable def nonKahlerCholeskyFactor (w : Fin 3 → ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  1 + Matrix.single 1 0 (star (w 1))

/-- Definitional unfolding of `nonKahlerCholeskyFactor`. -/
theorem nonKahlerCholeskyFactor_def (w : Fin 3 → ℂ) :
    nonKahlerCholeskyFactor w = 1 + Matrix.single 1 0 (star (w 1)) := rfl

/-- `nonKahlerCholeskyFactor w` is lower-triangular: all strictly superdiagonal entries `i < j`
vanish. -/
theorem nonKahlerCholeskyFactor_lowerTriangular (w : Fin 3 → ℂ) {i j : Fin 3} (hij : i < j) :
    nonKahlerCholeskyFactor w i j = 0 := by
  rw [nonKahlerCholeskyFactor_def, Matrix.add_apply, Matrix.one_apply_ne hij.ne,
    Matrix.single_apply, zero_add, ite_eq_right_iff]
  rintro ⟨rfl, rfl⟩; omega

/-- `nonKahlerCholeskyFactor` is `ℝ`-smooth (`C^∞`) on `ℂ³`. -/
theorem contDiff_nonKahlerCholeskyFactor : ContDiff ℝ ∞ nonKahlerCholeskyFactor := by
  have heq : nonKahlerCholeskyFactor =
      fun w : Fin 3 → ℂ ↦ 1 + star (w 1) • Matrix.single (1 : Fin 3) (0 : Fin 3) (1 : ℂ) := by
    ext w i j; simp [nonKahlerCholeskyFactor_def, Matrix.smul_single]
  rw [heq]
  exact contDiff_const.add
    ((Complex.conjCLE.contDiff.comp (contDiff_apply ℝ (fun _ : Fin 3 ↦ ℂ) 1)).smul contDiff_const)

/-- Pointwise positive definiteness of `ablationCholeskyMetric (nonKahlerCholeskyFactor w)`. -/
theorem ablationCholeskyMetric_nonKahlerCholeskyFactor_posDef (w : Fin 3 → ℂ) :
    (ablationCholeskyMetric (nonKahlerCholeskyFactor w)).PosDef :=
  ablationCholeskyMetric_posDef (nonKahlerCholeskyFactor w)

private lemma wirtDel_coord {n : ℕ} (w : Fin n → ℂ) (k j : Fin n) :
    TauCeti.wirtDel (fun u : Fin n → ℂ ↦ u k) w j = if k = j then 1 else 0 := by
  rw [TauCeti.wirtDel_def, show fderiv ℝ (fun u : Fin n → ℂ ↦ u k) w =
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℂ) k from
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℂ) k).hasFDerivAt.fderiv]
  simp only [ContinuousLinearMap.proj_apply, TauCeti.stdReVec_apply, TauCeti.stdImVec_apply]
  split_ifs
  · simp only [smul_eq_mul, Complex.I_mul_I]; ring
  · simp

private lemma wirtDelBar_coord {n : ℕ} (w : Fin n → ℂ) (k j : Fin n) :
    TauCeti.wirtDelBar (fun u : Fin n → ℂ ↦ u k) w j = 0 := by
  rw [TauCeti.wirtDelBar_def, show fderiv ℝ (fun u : Fin n → ℂ ↦ u k) w =
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℂ) k from
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℂ) k).hasFDerivAt.fderiv]
  simp only [ContinuousLinearMap.proj_apply, TauCeti.stdReVec_apply, TauCeti.stdImVec_apply]
  split_ifs <;> simp [smul_eq_mul]

private lemma wirtDel_star_coord {n : ℕ} (w : Fin n → ℂ) (k j : Fin n) :
    TauCeti.wirtDel (fun u : Fin n → ℂ ↦ star (u k)) w j = 0 := by
  let L : (Fin n → ℂ) →L[ℝ] ℂ :=
    Complex.conjCLE.toContinuousLinearMap.comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℂ) k)
  rw [TauCeti.wirtDel_def, show fderiv ℝ (fun u : Fin n → ℂ ↦ star (u k)) w = L from
    L.hasFDerivAt.fderiv]
  simp only [L, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    Complex.conjCLE_apply, ContinuousLinearMap.proj_apply, TauCeti.stdReVec_apply,
    TauCeti.stdImVec_apply]
  split_ifs <;> simp [smul_eq_mul]

private lemma wirtDelBar_star_coord {n : ℕ} (w : Fin n → ℂ) (k j : Fin n) :
    TauCeti.wirtDelBar (fun u : Fin n → ℂ ↦ star (u k)) w j = if k = j then 1 else 0 := by
  let L : (Fin n → ℂ) →L[ℝ] ℂ :=
    Complex.conjCLE.toContinuousLinearMap.comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℂ) k)
  rw [TauCeti.wirtDelBar_def, show fderiv ℝ (fun u : Fin n → ℂ ↦ star (u k)) w = L from
    L.hasFDerivAt.fderiv]
  simp only [L, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    Complex.conjCLE_apply, ContinuousLinearMap.proj_apply, TauCeti.stdReVec_apply,
    TauCeti.stdImVec_apply]
  split_ifs
  · simp only [map_one, Complex.conj_I, smul_eq_mul, mul_neg, Complex.I_mul_I]; ring
  · simp

/-- Failure of the Kähler closure symmetry `∂_{w₁} g_{0 1̄} = ∂_{w₀} g_{1 1̄}` for
`ablationCholeskyMetric (nonKahlerCholeskyFactor ·)` at every point `w : Fin 3 → ℂ`. -/
theorem wirtDel_ablationCholeskyMetric_nonKahlerCholeskyFactor_ne (w : Fin 3 → ℂ) :
    TauCeti.wirtDel (fun u ↦ ablationCholeskyMetric (nonKahlerCholeskyFactor u) 0 1) w 1 ≠
      TauCeti.wirtDel (fun u ↦ ablationCholeskyMetric (nonKahlerCholeskyFactor u) 1 1) w 0 := by
  have hentry01 :
      (fun u : Fin 3 → ℂ ↦ ablationCholeskyMetric (nonKahlerCholeskyFactor u) 0 1) =
        fun u ↦ u 1 := by
    ext u; rw [ablationCholeskyMetric_def, choleskyMetric_apply, Fin.sum_univ_three]
    simp [nonKahlerCholeskyFactor_def]
  have hentry11 :
      (fun u : Fin 3 → ℂ ↦ ablationCholeskyMetric (nonKahlerCholeskyFactor u) 1 1) =
        fun u ↦ star (u 1) * u 1 + ((1000001 / 1000000 : ℝ) : ℂ) := by
    ext u; rw [ablationCholeskyMetric_def, choleskyMetric_apply, Fin.sum_univ_three]
    simp only [nonKahlerCholeskyFactor_def, Matrix.add_apply, Matrix.one_apply,
      Matrix.single_apply, Fin.reduceEq, and_self, and_false, ↓reduceIte,
      add_zero, zero_add, star_star, star_one, star_zero, mul_one, mul_zero]
    push_cast; ring
  have hdiff_u1 : DifferentiableAt ℝ (fun u : Fin 3 → ℂ ↦ u 1) w :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℂ) 1).differentiableAt
  have hdiff_star : DifferentiableAt ℝ (fun u : Fin 3 → ℂ ↦ star (u 1)) w :=
    Complex.conjCLE.differentiableAt.comp w hdiff_u1
  rw [hentry01, hentry11, wirtDel_coord w 1 1,
    TauCeti.wirtDel_add (hdiff_star.fun_mul hdiff_u1) (differentiableAt_const _) 0,
    TauCeti.wirtDel_mul hdiff_star hdiff_u1 0, TauCeti.wirtDel_const,
    wirtDel_star_coord w 1 0, wirtDel_coord w 1 0]
  norm_num

/-- **Non-Kähler obstruction for smooth lower-triangular Cholesky metrics**: no `C³` real-valued
potential `K : (Fin 3 → ℂ) → ℝ` has `complexHessian K w` equal to
`ablationCholeskyMetric (nonKahlerCholeskyFactor w)` for all `w`. -/
theorem not_exists_potential_ablationCholeskyMetric_nonKahlerCholeskyFactor :
    ¬ ∃ K : (Fin 3 → ℂ) → ℝ, ContDiff ℝ 3 K ∧
        ∀ w : Fin 3 → ℂ, complexHessian K w =
          ablationCholeskyMetric (nonKahlerCholeskyFactor w) := by
  rintro ⟨K, hK, hH⟩
  have hcomm := complexHessian_wirtDel_comm (w := 0) hK.contDiffAt 0 1 1
  simp only [hH] at hcomm
  exact wirtDel_ablationCholeskyMetric_nonKahlerCholeskyFactor_ne 0 hcomm

end CholeskyBaseline

/-! ### 2. SIREN Periodic-Activation Potential Architecture and Open Positivity Constraint -/

section SirenPotentialBaseline

/-- Sinusoidal periodic activation `sin (ω₀ * t)` with frequency scale `ω₀ : ℝ`. -/
noncomputable def sirenActivation (ω₀ t : ℝ) : ℝ := Real.sin (ω₀ * t)

/-- Definitional unfolding of `sirenActivation`. -/
theorem sirenActivation_def (ω₀ t : ℝ) : sirenActivation ω₀ t = Real.sin (ω₀ * t) := rfl

/-- `sirenActivation ω₀` is `C^∞` on `ℝ` for every frequency scale `ω₀`. -/
theorem contDiff_sirenActivation (ω₀ : ℝ) : ContDiff ℝ ∞ (sirenActivation ω₀) :=
  Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)

@[simp, grind =] theorem sirenActivation_zero_left (t : ℝ) : sirenActivation 0 t = 0 := by
  simp [sirenActivation_def]

@[simp, grind =] theorem sirenActivation_zero_right (ω₀ : ℝ) : sirenActivation ω₀ 0 = 0 := by
  simp [sirenActivation_def]

/-- Single dense SIREN layer `x ↦ (i ↦ sin (ω₀ * ((W *ᵥ x)_i + b_i)))` with weight matrix `W`,
bias vector `b`, and frequency scale `ω₀`. -/
noncomputable def sirenLayer {m n : ℕ} (ω₀ : ℝ) (W : Matrix (Fin n) (Fin m) ℝ) (b : Fin n → ℝ)
    (x : Fin m → ℝ) : Fin n → ℝ :=
  fun i ↦ sirenActivation ω₀ ((W.mulVec x) i + b i)

/-- Definitional unfolding of `sirenLayer`. -/
theorem sirenLayer_def {m n : ℕ} (ω₀ : ℝ) (W : Matrix (Fin n) (Fin m) ℝ) (b : Fin n → ℝ)
    (x : Fin m → ℝ) :
    sirenLayer ω₀ W b x = fun i ↦ sirenActivation ω₀ ((W.mulVec x) i + b i) := rfl

@[simp, grind =] theorem sirenLayer_apply {m n : ℕ} (ω₀ : ℝ) (W : Matrix (Fin n) (Fin m) ℝ)
    (b : Fin n → ℝ) (x : Fin m → ℝ) (i : Fin n) :
    sirenLayer ω₀ W b x i = sirenActivation ω₀ ((W.mulVec x) i + b i) := rfl

/-- Every SIREN layer `sirenLayer ω₀ W b` is `C^∞` on `ℝᵐ`. -/
theorem contDiff_sirenLayer {m n : ℕ} (ω₀ : ℝ) (W : Matrix (Fin n) (Fin m) ℝ) (b : Fin n → ℝ) :
    ContDiff ℝ ∞ (sirenLayer ω₀ W b) := by
  rw [contDiff_pi]; intro i
  have hlin : ContDiff ℝ ∞ (fun x : Fin m → ℝ ↦ (W.mulVec x) i + b i) := by
    simp only [Matrix.mulVec, dotProduct]
    exact (ContDiff.sum fun j _ ↦ contDiff_const.mul (contDiff_apply ℝ (fun _ : Fin m ↦ ℝ) j)).add
      contDiff_const
  exact (contDiff_sirenActivation ω₀).comp hlin

/-- Squared Euclidean norm `‖z‖² = ∑_{i = 0}^{n - 1} ‖z_i‖²` of `z : Fin n → ℂ`. -/
noncomputable def homogNormSq {n : ℕ} (z : Fin n → ℂ) : ℝ := ∑ i : Fin n, ‖z i‖ ^ 2

/-- Definitional unfolding of `homogNormSq`. -/
theorem homogNormSq_def {n : ℕ} (z : Fin n → ℂ) : homogNormSq z = ∑ i : Fin n, ‖z i‖ ^ 2 := rfl

@[simp, grind =] theorem homogNormSq_zero {n : ℕ} : homogNormSq (0 : Fin n → ℂ) = 0 := by
  simp [homogNormSq_def]

/-- `homogNormSq z` is nonnegative for every `z : Fin n → ℂ`. -/
theorem homogNormSq_nonneg {n : ℕ} (z : Fin n → ℂ) : 0 ≤ homogNormSq z :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- `homogNormSq z` is strictly positive if and only if `z ≠ 0`. -/
theorem homogNormSq_pos_iff {n : ℕ} {z : Fin n → ℂ} : 0 < homogNormSq z ↔ z ≠ 0 := by
  rw [(homogNormSq_nonneg z).lt_iff_ne', ne_eq, homogNormSq_def,
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  simp [funext_iff]

/-- Quadratic rescaling `homogNormSq (c • z) = ‖c‖ ^ 2 * homogNormSq z` under `c : ℂ`. -/
theorem homogNormSq_smul {n : ℕ} (c : ℂ) (z : Fin n → ℂ) :
    homogNormSq (c • z) = ‖c‖ ^ 2 * homogNormSq z := by
  simp only [homogNormSq_def, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

@[simp, grind =] theorem homogNormSq_affineLift (i₀ : Fin 5) (w : Fin 4 → ℂ) :
    homogNormSq (affineLift i₀ w) = 1 + homogNormSq w := by
  rw [homogNormSq_def, homogNormSq_def, Fin.sum_univ_succAbove _ i₀, affineLift_same]
  simp [affineLift_succAbove]

private lemma sum_mul_star_self_eq_homogNormSq {n : ℕ} (z : Fin n → ℂ) :
    ∑ k : Fin n, z k * star (z k) = (homogNormSq z : ℂ) := by
  simp only [homogNormSq_def, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

/-- Ambient SIREN coordinate potential ansatz `K(z) = log ‖z‖² + f(z)` combining the Fubini–Study
logarithmic norm term with a scalar neural output `f : (Fin 5 → ℂ) → ℝ`. -/
noncomputable def sirenPotential (f : (Fin 5 → ℂ) → ℝ) (z : Fin 5 → ℂ) : ℝ :=
  Real.log (homogNormSq z) + f z

/-- Definitional unfolding of `sirenPotential`. -/
theorem sirenPotential_def (f : (Fin 5 → ℂ) → ℝ) (z : Fin 5 → ℂ) :
    sirenPotential f z = Real.log (homogNormSq z) + f z := rfl

/-- Local representation `w ↦ sirenPotential f (affineLift i₀ w)` of `sirenPotential` in the `i₀`-th
standard affine chart of `ℙ⁴`. -/
noncomputable def affineSirenPotential (i₀ : Fin 5) (f : (Fin 5 → ℂ) → ℝ) (w : Fin 4 → ℂ) : ℝ :=
  sirenPotential f (affineLift i₀ w)

/-- Definitional unfolding of `affineSirenPotential`. -/
theorem affineSirenPotential_def (i₀ : Fin 5) (f : (Fin 5 → ℂ) → ℝ) (w : Fin 4 → ℂ) :
    affineSirenPotential i₀ f w = sirenPotential f (affineLift i₀ w) := rfl

private lemma one_add_homogNormSq_pos {n : ℕ} (w : Fin n → ℂ) : 0 < 1 + homogNormSq w :=
  add_pos_of_pos_of_nonneg zero_lt_one (homogNormSq_nonneg w)

private lemma contDiff_one_add_homogNormSq {n : ℕ} :
    ContDiff ℝ ∞ (fun u : Fin n → ℂ ↦ 1 + homogNormSq u) := by
  have hsum : ContDiff ℝ ∞ (homogNormSq : (Fin n → ℂ) → ℝ) := by
    rw [funext homogNormSq_def]
    exact ContDiff.sum fun j _ ↦
      (contDiff_norm_sq ℝ).comp (contDiff_apply ℝ (fun _ : Fin n ↦ ℂ) j)
  exact contDiff_const.add hsum

private lemma contDiff_log_homogNormSq_affineLift (i₀ : Fin 5) :
    ContDiff ℝ ∞ (fun u : Fin 4 → ℂ ↦ Real.log (homogNormSq (affineLift i₀ u))) := by
  have heq : (fun u : Fin 4 → ℂ ↦ Real.log (homogNormSq (affineLift i₀ u))) =
      fun u ↦ Real.log (1 + homogNormSq u) := funext fun u ↦ by rw [homogNormSq_affineLift]
  rw [heq]; exact contDiff_one_add_homogNormSq.log fun u ↦ (one_add_homogNormSq_pos u).ne'

/-- When `u ↦ f (affineLift i₀ u)` is `C²` at `w`, `complexHessian (affineSirenPotential i₀ f) w`
is Hermitian. -/
theorem complexHessian_affineSirenPotential_isHermitian {i₀ : Fin 5}
    {f : (Fin 5 → ℂ) → ℝ} {w : Fin 4 → ℂ}
    (hf : ContDiffAt ℝ 2 (fun u ↦ f (affineLift i₀ u)) w) :
    (complexHessian (affineSirenPotential i₀ f) w).IsHermitian := by
  have hK : ContDiffAt ℝ 2 (affineSirenPotential i₀ f) w := by
    change ContDiffAt ℝ 2 (fun u ↦ Real.log (homogNormSq (affineLift i₀ u)) + f (affineLift i₀ u)) w
    exact (((contDiff_log_homogNormSq_affineLift i₀).of_le (by simp)).contDiffAt).add hf
  exact complexHessian_isHermitian hK

/-- When `u ↦ f (affineLift i₀ u)` is `C³` at `w`, `complexHessian (affineSirenPotential i₀ f)`
satisfies the Kähler closure symmetry `∂_{w_k} H_{i j̄}(w) = ∂_{w_i} H_{k j̄}(w)`. -/
theorem complexHessian_affineSirenPotential_wirtDel_comm {i₀ : Fin 5}
    {f : (Fin 5 → ℂ) → ℝ} {w : Fin 4 → ℂ}
    (hf : ContDiffAt ℝ 3 (fun u ↦ f (affineLift i₀ u)) w) (i j k : Fin 4) :
    TauCeti.wirtDel (fun u ↦ complexHessian (affineSirenPotential i₀ f) u i j) w k =
      TauCeti.wirtDel (fun u ↦ complexHessian (affineSirenPotential i₀ f) u k j) w i := by
  have hK : ContDiffAt ℝ 3 (affineSirenPotential i₀ f) w := by
    change ContDiffAt ℝ 3 (fun u ↦ Real.log (homogNormSq (affineLift i₀ u)) + f (affineLift i₀ u)) w
    exact (((contDiff_log_homogNormSq_affineLift i₀).of_le (by simp)).contDiffAt).add hf
  exact complexHessian_wirtDel_comm hK i j k

private lemma wirtDelBar_ofReal_log_local {n : ℕ} {g : (Fin n → ℂ) → ℝ} {z : Fin n → ℂ}
    (hg : DifferentiableAt ℝ g z) (hpos : 0 < g z) (a : Fin n) :
    TauCeti.wirtDelBar (fun w ↦ (Real.log (g w) : ℂ)) z a =
      (g z : ℂ)⁻¹ * TauCeti.wirtDelBar (fun w ↦ (g w : ℂ)) z a := by
  have hlog : DifferentiableAt ℝ (fun w ↦ Real.log (g w)) z := hg.log hpos.ne'
  have hderiv (v : Fin n → ℂ) :
      fderiv ℝ (fun w ↦ Real.log (g w)) z v = (g z)⁻¹ * fderiv ℝ g z v := by
    have h := ((Real.hasDerivAt_log hpos.ne').hasFDerivAt.comp z hg.hasFDerivAt).fderiv
    simpa [Function.comp_def, ContinuousLinearMap.comp_apply, mul_comm] using
      congrArg (fun L ↦ L v) h
  simp only [TauCeti.wirtDelBar_def, TauCeti.fderiv_ofReal_apply hlog,
    TauCeti.fderiv_ofReal_apply hg, hderiv, Complex.ofReal_mul, Complex.ofReal_inv, smul_eq_mul]
  ring

private lemma wirtDel_ofReal_inv_local {n : ℕ} {g : (Fin n → ℂ) → ℝ} {z : Fin n → ℂ}
    (hg : DifferentiableAt ℝ g z) (hne : g z ≠ 0) (a : Fin n) :
    TauCeti.wirtDel (fun w ↦ (g w : ℂ)⁻¹) z a =
      -((g z : ℂ) ^ 2)⁻¹ * TauCeti.wirtDel (fun w ↦ (g w : ℂ)) z a := by
  let gInv : (Fin n → ℂ) → ℝ := fun w ↦ (g w)⁻¹
  have hinv : DifferentiableAt ℝ gInv z := hg.inv hne
  have hderiv (v : Fin n → ℂ) :
      fderiv ℝ gInv z v = -(g z ^ 2)⁻¹ * fderiv ℝ g z v := by
    have h := ((hasDerivAt_inv hne).hasFDerivAt.comp z hg.hasFDerivAt).fderiv
    simpa [gInv, Function.comp_def, ContinuousLinearMap.comp_apply, mul_comm] using
      congrArg (fun L ↦ L v) h
  have hcast : (fun w ↦ (g w : ℂ)⁻¹) = fun w ↦ (gInv w : ℂ) := funext fun w ↦ by simp [gInv]
  rw [hcast, TauCeti.wirtDel_def, TauCeti.fderiv_ofReal_apply hinv,
    TauCeti.fderiv_ofReal_apply hinv, hderiv, hderiv,
    TauCeti.wirtDel_def, TauCeti.fderiv_ofReal_apply hg, TauCeti.fderiv_ofReal_apply hg]
  push_cast; simp only [smul_eq_mul]; ring

private lemma complexHessian_affineSirenPotential_zero_apply (i₀ : Fin 5) (w : Fin 4 → ℂ)
    (i j : Fin 4) :
    complexHessian (affineSirenPotential i₀ 0) w i j =
      (((1 + homogNormSq w : ℝ) : ℂ) * (if i = j then 1 else 0) - star (w i) * w j) /
        ((1 + homogNormSq w : ℝ) : ℂ) ^ 2 := by
  let S : (Fin 4 → ℂ) → ℝ := fun u ↦ 1 + homogNormSq u
  have hS_diff (u : Fin 4 → ℂ) : DifferentiableAt ℝ S u :=
    contDiff_one_add_homogNormSq.differentiable (by simp) u
  have hS_cast : (fun u ↦ (S u : ℂ)) = fun u ↦ 1 + ∑ k : Fin 4, u k * star (u k) :=
    funext fun u ↦ by simp [S, ← sum_mul_star_self_eq_homogNormSq]
  have hcoord_diff (u : Fin 4 → ℂ) (k : Fin 4) :
      DifferentiableAt ℝ (fun v : Fin 4 → ℂ ↦ v k) u :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℂ) k).differentiableAt
  have hstar_diff (u : Fin 4 → ℂ) (k : Fin 4) :
      DifferentiableAt ℝ (fun v : Fin 4 → ℂ ↦ star (v k)) u :=
    Complex.conjCLE.differentiableAt.comp u (hcoord_diff u k)
  have hdelBar_S (u : Fin 4 → ℂ) : TauCeti.wirtDelBar (fun v ↦ (S v : ℂ)) u j = u j := by
    rw [hS_cast, TauCeti.wirtDelBar_add (differentiableAt_const _)
      (DifferentiableAt.fun_sum fun k _ ↦ (hcoord_diff u k).fun_mul (hstar_diff u k)) j,
      TauCeti.wirtDelBar_const, zero_add,
      TauCeti.wirtDelBar_sum Finset.univ
        (fun k _ ↦ (hcoord_diff u k).fun_mul (hstar_diff u k)) j]
    have hterm (k : Fin 4) :
        TauCeti.wirtDelBar (fun v : Fin 4 → ℂ ↦ v k * star (v k)) u j =
          if k = j then u k else 0 := by
      rw [TauCeti.wirtDelBar_mul (hcoord_diff u k) (hstar_diff u k) j,
        wirtDelBar_coord u k j, wirtDelBar_star_coord u k j, zero_mul, zero_add]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl fun k _ ↦ hterm k]; simp
  have hdel_S : TauCeti.wirtDel (fun v ↦ (S v : ℂ)) w i = star (w i) := by
    rw [hS_cast, TauCeti.wirtDel_add (differentiableAt_const _)
      (DifferentiableAt.fun_sum fun k _ ↦ (hcoord_diff w k).fun_mul (hstar_diff w k)) i,
      TauCeti.wirtDel_const, zero_add,
      TauCeti.wirtDel_sum Finset.univ
        (fun k _ ↦ (hcoord_diff w k).fun_mul (hstar_diff w k)) i]
    have hterm (k : Fin 4) :
        TauCeti.wirtDel (fun v : Fin 4 → ℂ ↦ v k * star (v k)) w i =
          if k = i then star (w k) else 0 := by
      rw [TauCeti.wirtDel_mul (hcoord_diff w k) (hstar_diff w k) i,
        wirtDel_coord w k i, wirtDel_star_coord w k i, mul_zero, add_zero]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl fun k _ ↦ hterm k]; simp
  have hpot : affineSirenPotential i₀ 0 = fun u ↦ Real.log (S u) :=
    funext fun u ↦ by simp [affineSirenPotential_def, sirenPotential_def, S]
  have hfirst : (fun u ↦ TauCeti.wirtDelBar (fun v ↦ (Real.log (S v) : ℂ)) u j) =
      fun u ↦ (S u : ℂ)⁻¹ * u j := funext fun u ↦ by
    rw [wirtDelBar_ofReal_log_local (hS_diff u) (one_add_homogNormSq_pos u) j, hdelBar_S u]
  have hSinv_diff : DifferentiableAt ℝ (fun u ↦ (S u : ℂ)⁻¹) w :=
    (Complex.ofRealCLM.differentiableAt.comp w (hS_diff w)).inv
      (Complex.ofReal_ne_zero.mpr (one_add_homogNormSq_pos w).ne')
  have hSw_ne : (S w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (one_add_homogNormSq_pos w).ne'
  rw [hpot, complexHessian_apply, hfirst,
    TauCeti.wirtDel_mul hSinv_diff (hcoord_diff w j) i,
    wirtDel_ofReal_inv_local (hS_diff w) (one_add_homogNormSq_pos w).ne' i,
    hdel_S, wirtDel_coord w j i]
  have hij_eq : (if j = i then (1 : ℂ) else 0) = if i = j then 1 else 0 := by
    by_cases hij : i = j <;> simp [hij, eq_comm]
  rw [hij_eq]; dsimp only [S]; field_simp [hSw_ne]; ring

/-- **Strict positive definiteness of the Fubini–Study baseline** (`f = 0`) of
`affineSirenPotential` in every affine chart `i₀` and at every point `w : Fin 4 → ℂ`. -/
theorem complexHessian_affineSirenPotential_zero_posDef (i₀ : Fin 5) (w : Fin 4 → ℂ) :
    (complexHessian (affineSirenPotential i₀ 0) w).PosDef := by
  have hHerm := complexHessian_affineSirenPotential_isHermitian (i₀ := i₀) (f := 0) (w := w)
    contDiffAt_const
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hHerm fun v hv ↦ ?_
  set S : ℝ := 1 + homogNormSq w
  have hS_pos : 0 < S := one_add_homogNormSq_pos w
  have hSw_ne : (S : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hS_pos.ne'
  have hmat : complexHessian (affineSirenPotential i₀ 0) w =
      ((S : ℂ)⁻¹ • (1 : Matrix (Fin 4) (Fin 4) ℂ)) -
        ((S : ℂ) ^ 2)⁻¹ • Matrix.vecMulVec (star w) w := by
    ext i j; rw [complexHessian_affineSirenPotential_zero_apply]
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.vecMulVec_apply,
      Pi.star_apply, smul_eq_mul]
    change (((S : ℂ) * if i = j then 1 else 0) - star (w i) * w j) / (S : ℂ) ^ 2 = _
    field_simp [hSw_ne]
  have hquad : star v ⬝ᵥ (complexHessian (affineSirenPotential i₀ 0) w *ᵥ v) =
      (((S * homogNormSq v - ‖w ⬝ᵥ v‖ ^ 2) / S ^ 2 : ℝ) : ℂ) := by
    have hnorm_v : star v ⬝ᵥ v = (homogNormSq v : ℂ) := by
      simp only [dotProduct, Pi.star_apply, ← sum_mul_star_self_eq_homogNormSq]
      exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    have hvec : star v ⬝ᵥ (Matrix.vecMulVec (star w) w *ᵥ v) = ((‖w ⬝ᵥ v‖ ^ 2 : ℝ) : ℂ) := by
      have hfactor : star v ⬝ᵥ (Matrix.vecMulVec (star w) w *ᵥ v) =
          (star v ⬝ᵥ star w) * (w ⬝ᵥ v) := by
        simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Pi.star_apply, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      have hst : star v ⬝ᵥ star w = star (w ⬝ᵥ v) := by
        simp only [dotProduct, Pi.star_apply, star_sum, star_mul, mul_comm]
      rw [hfactor, hst, RCLike.star_def, Complex.conj_mul', Complex.ofReal_pow]
    rw [hmat, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_smul, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      hnorm_v, hvec]
    push_cast; field_simp [hSw_ne]
  rw [hquad]
  refine RCLike.ofReal_pos.mpr (div_pos ?_ (sq_pos_of_pos hS_pos))
  have hcs1 : ‖w ⬝ᵥ v‖ ≤ ∑ j : Fin 4, ‖w j‖ * ‖v j‖ := by
    simpa only [dotProduct, norm_mul] using norm_sum_le Finset.univ (fun j : Fin 4 ↦ w j * v j)
  have hcs2 : ‖w ⬝ᵥ v‖ ^ 2 ≤ homogNormSq w * homogNormSq v := by
    calc ‖w ⬝ᵥ v‖ ^ 2
        ≤ (∑ j : Fin 4, ‖w j‖ * ‖v j‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hcs1 2
      _ ≤ (∑ j : Fin 4, ‖w j‖ ^ 2) * (∑ j : Fin 4, ‖v j‖ ^ 2) :=
          Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ ‖w j‖) (fun j ↦ ‖v j‖)
      _ = homogNormSq w * homogNormSq v := by rw [homogNormSq_def, homogNormSq_def]
  have hv_pos : 0 < homogNormSq v := homogNormSq_pos_iff.mpr hv
  dsimp only [S]; linarith

/-- **Openness of Kähler positivity for SIREN potential perturbations**: for any chart `i₀`, point
`w`, and `C²` potential correction `f`, all sufficiently small scalings `|ε| < δ` keep
`complexHessian (affineSirenPotential i₀ (fun z ↦ ε * f z)) w` strictly positive definite. -/
theorem exists_pos_sirenPotential_posDef {i₀ : Fin 5} {f : (Fin 5 → ℂ) → ℝ} {w : Fin 4 → ℂ}
    (hf : ContDiffAt ℝ 2 (fun u ↦ f (affineLift i₀ u)) w) :
    ∃ δ > 0, ∀ ε : ℝ, |ε| < δ →
      (complexHessian (affineSirenPotential i₀ (fun z ↦ ε * f z)) w).PosDef := by
  let φ : (Fin 4 → ℂ) → ℝ := fun u ↦ f (affineLift i₀ u)
  have h0_pos : (complexHessian (affineSirenPotential i₀ 0) w).PosDef :=
    complexHessian_affineSirenPotential_zero_posDef i₀ w
  have h0_c2 : ContDiffAt ℝ 2 (affineSirenPotential i₀ 0) w := by
    have heq : affineSirenPotential i₀ 0 =
        fun u ↦ Real.log (homogNormSq (affineLift i₀ u)) :=
      funext fun u ↦ by simp [affineSirenPotential_def, sirenPotential_def]
    rw [heq]; exact ((contDiff_log_homogNormSq_affineLift i₀).of_le (by simp)).contDiffAt
  obtain ⟨η, hη, hopen⟩ := TauCeti.exists_posDef_of_norm_sub_lt h0_pos
  refine ⟨η / (‖complexHessian φ w‖ + 1), div_pos hη (by positivity), fun ε hε ↦ ?_⟩
  have hdecomp : affineSirenPotential i₀ (fun z ↦ ε * f z) =
      fun u ↦ affineSirenPotential i₀ 0 u + ε * φ u :=
    funext fun u ↦ by simp [affineSirenPotential_def, sirenPotential_def, φ]
  have hHerm : (complexHessian (affineSirenPotential i₀ (fun z ↦ ε * f z)) w).IsHermitian :=
    complexHessian_affineSirenPotential_isHermitian (contDiffAt_const.mul hf)
  have hH_eq : complexHessian (affineSirenPotential i₀ (fun z ↦ ε * f z)) w -
      complexHessian (affineSirenPotential i₀ 0) w = (ε : ℂ) • complexHessian φ w := by
    rw [hdecomp, complexHessian_add h0_c2 (contDiffAt_const.mul hf),
      complexHessian_const_smul ε hf, add_sub_cancel_left]
  refine hopen _ hHerm ?_
  rw [hH_eq, norm_smul, Complex.norm_real, Real.norm_eq_abs]
  have hlt : |ε| * (‖complexHessian φ w‖ + 1) < η := (lt_div_iff₀ (by positivity)).mp hε
  nlinarith [abs_nonneg ε, norm_nonneg (complexHessian φ w)]

private lemma hasFDerivAt_comp_re_coord {n : ℕ} {g : ℝ → ℝ} {g' : ℝ} {u : Fin n → ℂ} (k : Fin n)
    (hg : HasDerivAt g g' (u k).re) :
    HasFDerivAt (fun v : Fin n → ℂ ↦ g (v k).re)
      (g' • (Complex.reCLM.comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℂ) k))) u := by
  let L : (Fin n → ℂ) →L[ℝ] ℝ :=
    Complex.reCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℂ) k)
  refine (hg.hasFDerivAt.comp u L.hasFDerivAt).congr_fderiv ?_
  ext v
  simp only [L, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
    Complex.reCLM_apply, ContinuousLinearMap.toSpanSingleton_apply, FunLike.coe_smul,
    Pi.smul_apply, smul_eq_mul]
  ring

/-- **Failure of positivity under unconstrained smooth periodic SIREN outputs**: for every frequency
scale `ω₀ > 0`, there exists a `C^∞` sinusoidal function `f` built from `sirenActivation ω₀` such
that `complexHessian (affineSirenPotential 0 f) fermatPointA` is not positive definite. -/
theorem exists_siren_perturbation_not_posDef_fermatPointA {ω₀ : ℝ} (hω₀ : 0 < ω₀) :
    ∃ f : (Fin 5 → ℂ) → ℝ,
      (∃ (a b : ℝ) (j : Fin 5), f = fun z ↦ a * sirenActivation ω₀ ((z j).re + b)) ∧
      ContDiff ℝ ∞ f ∧
      ¬ (complexHessian (affineSirenPotential 0 f) fermatPointA).PosDef := by
  let a : ℝ := 4 / ω₀ ^ 2
  let b : ℝ := Real.pi / (2 * ω₀)
  let f : (Fin 5 → ℂ) → ℝ := fun z ↦ a * sirenActivation ω₀ ((z 2).re + b)
  refine ⟨f, ⟨a, b, 2, rfl⟩, ?_, ?_⟩
  · have harg : ContDiff ℝ ∞ (fun z : Fin 5 → ℂ ↦ (z 2).re + b) :=
      (Complex.reCLM.contDiff.comp (contDiff_apply ℝ (fun _ : Fin 5 ↦ ℂ) 2)).add contDiff_const
    exact contDiff_const.mul ((contDiff_sirenActivation ω₀).comp harg)
  · intro hPos
    let g : ℝ → ℝ := fun t ↦ a * Real.cos (ω₀ * t)
    let φ : (Fin 4 → ℂ) → ℝ := fun u ↦ f (affineLift 0 u)
    have hφ_eq : φ = fun u ↦ g (u 1).re := by
      ext u
      have hlift : affineLift 0 u 2 = u 1 := affineLift_succAbove 0 u 1
      have hphase : ω₀ * ((u 1).re + b) = ω₀ * (u 1).re + Real.pi / 2 := by
        dsimp only [b]; field_simp [hω₀.ne']
      simp only [φ, f, g, hlift, sirenActivation_def, hphase, Real.sin_add_pi_div_two]
    have hg1 (t : ℝ) : HasDerivAt g (-(a * ω₀) * Real.sin (ω₀ * t)) t :=
      (((hasDerivAt_id' t).const_mul ω₀).cos.const_mul a).congr_deriv (by ring)
    let g₁ : ℝ → ℝ := fun t ↦ -(a * ω₀) * Real.sin (ω₀ * t)
    have hg2 (t : ℝ) : HasDerivAt g₁ (-(a * ω₀ ^ 2) * Real.cos (ω₀ * t)) t :=
      (((hasDerivAt_id' t).const_mul ω₀).sin.const_mul (-(a * ω₀))).congr_deriv (by ring)
    have hdelBar_φ :
        (fun u ↦ TauCeti.wirtDelBar (fun v ↦ (φ v : ℂ)) u 1) =
          fun u ↦ (2⁻¹ : ℂ) * (g₁ (u 1).re : ℂ) := by
      ext u
      have hfd_at : HasFDerivAt φ
          (g₁ (u 1).re • (Complex.reCLM.comp
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℂ) 1))) u := by
        rw [hφ_eq]; exact hasFDerivAt_comp_re_coord 1 (hg1 (u 1).re)
      have hd : DifferentiableAt ℝ φ u := hfd_at.differentiableAt
      rw [TauCeti.wirtDelBar_def, TauCeti.fderiv_ofReal_apply hd, TauCeti.fderiv_ofReal_apply hd,
        hfd_at.fderiv]
      simp [TauCeti.stdReVec_apply, TauCeti.stdImVec_apply]
    have hφ_hess : complexHessian φ fermatPointA 1 1 = -1 := by
      have hfd1_at := hasFDerivAt_comp_re_coord 1 (hg2 (fermatPointA 1).re)
      have hd1 : DifferentiableAt ℝ (fun u : Fin 4 → ℂ ↦ g₁ (u 1).re) fermatPointA :=
        hfd1_at.differentiableAt
      have hd1C : DifferentiableAt ℝ (fun u : Fin 4 → ℂ ↦ (g₁ (u 1).re : ℂ)) fermatPointA :=
        Complex.ofRealCLM.differentiableAt.comp fermatPointA hd1
      have hfA1 : fermatPointA 1 = 0 := by rw [fermatPointA_def]; simp
      have ha_mul : a * ω₀ ^ 2 = 4 := by dsimp only [a]; field_simp [hω₀.ne']
      rw [complexHessian_apply, hdelBar_φ,
        show (fun u : Fin 4 → ℂ ↦ (2⁻¹ : ℂ) * (g₁ (u 1).re : ℂ)) =
          fun u ↦ (2⁻¹ : ℂ) • (g₁ (u 1).re : ℂ) from rfl,
        TauCeti.wirtDel_const_smul (2⁻¹ : ℂ) hd1C 1,
        TauCeti.wirtDel_def, TauCeti.fderiv_ofReal_apply hd1, TauCeti.fderiv_ofReal_apply hd1,
        hfd1_at.fderiv, hfA1, ha_mul]
      simp only [Complex.zero_re, mul_zero, Real.cos_zero, mul_one,
        FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.proj_apply, Complex.reCLM_apply, TauCeti.stdReVec_apply,
        TauCeti.stdImVec_apply, ↓reduceIte, Complex.one_re, Complex.I_re, smul_eq_mul,
        Complex.ofReal_neg, Complex.ofReal_ofNat, Complex.ofReal_zero, sub_zero]
      norm_num
    have h0_c2 : ContDiffAt ℝ 2 (affineSirenPotential 0 0) fermatPointA := by
      have heq : affineSirenPotential 0 0 =
          fun u ↦ Real.log (homogNormSq (affineLift 0 u)) :=
        funext fun u ↦ by simp [affineSirenPotential_def, sirenPotential_def]
      rw [heq]; exact ((contDiff_log_homogNormSq_affineLift 0).of_le (by simp)).contDiffAt
    have hφ_c2 : ContDiffAt ℝ 2 φ fermatPointA := by
      rw [hφ_eq]
      have hg_smooth : ContDiff ℝ ∞ g :=
        contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))
      exact ((hg_smooth.comp
        (Complex.reCLM.contDiff.comp (contDiff_apply ℝ (fun _ : Fin 4 ↦ ℂ) 1))).of_le
        (by simp)).contDiffAt
    have hdecomp : affineSirenPotential 0 f = fun u ↦ affineSirenPotential 0 0 u + φ u :=
      funext fun u ↦ by simp [affineSirenPotential_def, sirenPotential_def, φ]
    have hnormA : homogNormSq fermatPointA = 1 := by
      rw [homogNormSq_def, Fin.sum_univ_four, fermatPointA_def]; norm_num
    have h0_hess : complexHessian (affineSirenPotential 0 0) fermatPointA 1 1 = (1 / 2 : ℂ) := by
      rw [complexHessian_affineSirenPotential_zero_apply, hnormA, fermatPointA_def]; norm_num
    have hpos_diag : 0 < (complexHessian (affineSirenPotential 0 f) fermatPointA 1 1).re :=
      (Complex.pos_iff.mp (hPos.diag_pos (i := 1))).1
    rw [hdecomp, complexHessian_add h0_c2 hφ_c2, Matrix.add_apply, h0_hess, hφ_hess] at hpos_diag
    norm_num at hpos_diag

end SirenPotentialBaseline

/-! ### 3. Rank-One Projective Feature Map vs Raw Homogeneous Representative -/

section ProjectiveFeatureControl

/-- Rank-one Hermitian projective feature matrix
`P(z)_{i j} = z_i z̄_j / ‖z‖²` invariant under nonzero complex rescalings of `z : Fin n → ℂ`. -/
noncomputable def projectiveRankOne {n : ℕ} (z : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j ↦ (z i * star (z j)) / (homogNormSq z : ℂ)

/-- Definitional unfolding of `projectiveRankOne`. -/
theorem projectiveRankOne_def {n : ℕ} (z : Fin n → ℂ) :
    projectiveRankOne z = Matrix.of fun i j ↦ (z i * star (z j)) / (homogNormSq z : ℂ) := rfl

@[simp, grind =] theorem projectiveRankOne_apply {n : ℕ} (z : Fin n → ℂ) (i j : Fin n) :
    projectiveRankOne z i j = (z i * star (z j)) / (homogNormSq z : ℂ) := rfl

/-- Raw coordinate feature map sending a homogeneous representative `z : Fin n → ℂ` to its
coordinatewise real and imaginary parts `i ↦ ((z i).re, (z i).im)`. -/
def rawHomogFeatures {n : ℕ} (z : Fin n → ℂ) : Fin n → ℝ × ℝ := fun i ↦ ((z i).re, (z i).im)

/-- Definitional unfolding of `rawHomogFeatures`. -/
theorem rawHomogFeatures_def {n : ℕ} (z : Fin n → ℂ) :
    rawHomogFeatures z = fun i ↦ ((z i).re, (z i).im) := rfl

@[simp, grind =] theorem rawHomogFeatures_apply {n : ℕ} (z : Fin n → ℂ) (i : Fin n) :
    rawHomogFeatures z i = ((z i).re, (z i).im) := rfl

/-- `rawHomogFeatures` is injective on `Fin n → ℂ`. -/
theorem rawHomogFeatures_injective {n : ℕ} :
    Function.Injective (rawHomogFeatures (n := n)) := by
  intro z₁ z₂ h; ext i
  have hi := congr_fun h i
  simp only [rawHomogFeatures_apply, Prod.mk.injEq] at hi
  exact Complex.ext hi.1 hi.2

/-- Exact projective rescaling invariance `projectiveRankOne (c • z) = projectiveRankOne z` for
every nonzero complex scalar `c ≠ 0`. -/
theorem projectiveRankOne_smul {n : ℕ} {c : ℂ} (hc : c ≠ 0) (z : Fin n → ℂ) :
    projectiveRankOne (c • z) = projectiveRankOne z := by
  have hc_norm : ((‖c‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 (norm_ne_zero_iff.mpr hc))
  have hcc : c * star c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
    rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  ext i j
  rw [projectiveRankOne_apply, projectiveRankOne_apply, homogNormSq_smul, Pi.smul_apply,
    Pi.smul_apply, smul_eq_mul, smul_eq_mul, star_mul, Complex.ofReal_mul]
  calc c * z i * (star (z j) * star c) / (((‖c‖ ^ 2 : ℝ) : ℂ) * (homogNormSq z : ℂ))
      = (c * star c) * (z i * star (z j)) / (((‖c‖ ^ 2 : ℝ) : ℂ) * (homogNormSq z : ℂ)) := by ring
    _ = z i * star (z j) / (homogNormSq z : ℂ) := by rw [hcc, mul_div_mul_left _ _ hc_norm]

/-- `projectiveRankOne z` is Hermitian for every `z : Fin n → ℂ`. -/
theorem projectiveRankOne_isHermitian {n : ℕ} (z : Fin n → ℂ) :
    (projectiveRankOne z).IsHermitian := by
  ext i j
  rw [Matrix.conjTranspose_apply, projectiveRankOne_apply, projectiveRankOne_apply, star_div₀,
    star_mul, star_star]
  exact congrArg _ (Complex.conj_ofReal (homogNormSq z))

/-- `projectiveRankOne z` is Hermitian positive semidefinite for every `z : Fin n → ℂ`. -/
theorem projectiveRankOne_posSemidef {n : ℕ} (z : Fin n → ℂ) :
    (projectiveRankOne z).PosSemidef := by
  have heq : projectiveRankOne z =
      (((homogNormSq z)⁻¹ : ℝ) : ℂ) • Matrix.vecMulVec z (star z) := by
    ext i j; simp [projectiveRankOne_apply, Matrix.vecMulVec_apply, div_eq_inv_mul]
  rw [heq]
  exact (Matrix.posSemidef_vecMulVec_self_star z).smul
    (RCLike.ofReal_nonneg.mpr (inv_nonneg.mpr (homogNormSq_nonneg z)))

/-- Orthogonal-projector idempotence `P(z) * P(z) = P(z)` for every nonzero `z ≠ 0`. -/
theorem projectiveRankOne_mul_self {n : ℕ} {z : Fin n → ℂ} (hz : z ≠ 0) :
    projectiveRankOne z * projectiveRankOne z = projectiveRankOne z := by
  have h0 : (homogNormSq z : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (homogNormSq_pos_iff.mpr hz).ne'
  ext i j; rw [Matrix.mul_apply, projectiveRankOne_apply]
  have hsum :
      (∑ k : Fin n, projectiveRankOne z i k * projectiveRankOne z k j) =
        (z i * star (z j) * ∑ k : Fin n, z k * star (z k)) /
          ((homogNormSq z : ℂ) * (homogNormSq z : ℂ)) := by
    simp only [projectiveRankOne_apply, div_mul_div_comm]
    rw [← Finset.sum_div, Finset.mul_sum]
    exact congrArg (· / _) (Finset.sum_congr rfl fun k _ ↦ by ring)
  rw [hsum, sum_mul_star_self_eq_homogNormSq, mul_div_mul_right _ _ h0]

/-- Unit-trace normalization `tr (projectiveRankOne z) = 1` for every nonzero `z ≠ 0`. -/
theorem trace_projectiveRankOne {n : ℕ} {z : Fin n → ℂ} (hz : z ≠ 0) :
    (projectiveRankOne z).trace = 1 := by
  have h0 : (homogNormSq z : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (homogNormSq_pos_iff.mpr hz).ne'
  rw [Matrix.trace]; simp only [Matrix.diag_apply, projectiveRankOne_apply]
  rw [← Finset.sum_div, sum_mul_star_self_eq_homogNormSq, div_self h0]

/-- **Projective faithfulness of `projectiveRankOne`**: for nonzero `z₁, z₂ : Fin n → ℂ`,
`projectiveRankOne z₁ = projectiveRankOne z₂` if and only if `[z₁] = [z₂]` in `ℙ(ℂⁿ)`. -/
theorem projectiveRankOne_eq_iff {n : ℕ} {z₁ z₂ : Fin n → ℂ} (hz₁ : z₁ ≠ 0)
    (hz₂ : z₂ ≠ 0) :
    projectiveRankOne z₁ = projectiveRankOne z₂ ↔
      Projectivization.mk ℂ z₁ hz₁ = Projectivization.mk ℂ z₂ hz₂ := by
  constructor
  · intro hP
    obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin n, z₁ j₀ ≠ 0 := by
      by_contra h; push Not at h; exact hz₁ (funext h)
    have hnorm₁ : (homogNormSq z₁ : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (homogNormSq_pos_iff.mpr hz₁).ne'
    have hnorm₂ : (homogNormSq z₂ : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (homogNormSq_pos_iff.mpr hz₂).ne'
    let a : ℂ := ((homogNormSq z₁ : ℂ) * star (z₂ j₀)) / ((homogNormSq z₂ : ℂ) * star (z₁ j₀))
    refine (Projectivization.mk_eq_mk_iff' ℂ z₁ z₂ hz₁ hz₂).mpr ⟨a, funext fun i ↦ ?_⟩
    have hi := congrFun (congrFun hP i) j₀
    rw [projectiveRankOne_apply, projectiveRankOne_apply, div_eq_div_iff hnorm₁ hnorm₂] at hi
    have hst₁ : star (z₁ j₀) ≠ 0 := star_ne_zero.mpr hj₀
    rw [Pi.smul_apply, smul_eq_mul]; dsimp only [a]
    apply mul_right_cancel₀ (mul_ne_zero hnorm₂ hst₁)
    calc ((homogNormSq z₁ : ℂ) * star (z₂ j₀) / ((homogNormSq z₂ : ℂ) * star (z₁ j₀)) * z₂ i) *
            ((homogNormSq z₂ : ℂ) * star (z₁ j₀))
        = (((homogNormSq z₁ : ℂ) * star (z₂ j₀)) / ((homogNormSq z₂ : ℂ) * star (z₁ j₀)) *
            ((homogNormSq z₂ : ℂ) * star (z₁ j₀))) * z₂ i := by ring
      _ = ((homogNormSq z₁ : ℂ) * star (z₂ j₀)) * z₂ i := by
          rw [div_mul_cancel₀ _ (mul_ne_zero hnorm₂ hst₁)]
      _ = z₂ i * star (z₂ j₀) * (homogNormSq z₁ : ℂ) := by ring
      _ = z₁ i * star (z₁ j₀) * (homogNormSq z₂ : ℂ) := hi.symm
      _ = z₁ i * ((homogNormSq z₂ : ℂ) * star (z₁ j₀)) := by ring
  · intro hmk
    obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff ℂ z₁ z₂ hz₁ hz₂).mp hmk
    rw [← ha]; exact projectiveRankOne_smul a.ne_zero z₂

/-- `projectiveRankOne` is `ℝ`-smooth (`C^∞`) in a neighborhood of every nonzero `z ≠ 0`. -/
theorem contDiffAt_projectiveRankOne {n : ℕ} {z : Fin n → ℂ} (hz : z ≠ 0) :
    ContDiffAt ℝ ∞ projectiveRankOne z := by
  have hexp : projectiveRankOne = fun u : Fin n → ℂ ↦
      ∑ i : Fin n, ∑ j : Fin n,
        ((u i * star (u j)) * (((homogNormSq u)⁻¹ : ℝ) : ℂ)) • Matrix.single i j (1 : ℂ) := by
    ext u k l; conv_lhs => rw [Matrix.matrix_eq_sum_single (projectiveRankOne u)]
    simp [Matrix.smul_single, div_eq_mul_inv]
  rw [hexp]
  have hnorm_r : ContDiff ℝ ∞ (homogNormSq : (Fin n → ℂ) → ℝ) := by
    rw [funext homogNormSq_def]
    exact ContDiff.sum fun k _ ↦ (contDiff_norm_sq ℝ).comp (contDiff_apply ℝ (fun _ : Fin n ↦ ℂ) k)
  have hinv_c : ContDiffAt ℝ ∞ (fun u : Fin n → ℂ ↦ (((homogNormSq u)⁻¹ : ℝ) : ℂ)) z :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp z
      (hnorm_r.contDiffAt.inv (homogNormSq_pos_iff.mpr hz).ne')
  refine ContDiffAt.sum fun i _ ↦ ContDiffAt.sum fun j _ ↦ ?_
  have hnum : ContDiff ℝ ∞ (fun u : Fin n → ℂ ↦ u i * star (u j)) :=
    (contDiff_apply ℝ (fun _ : Fin n ↦ ℂ) i).mul
      (Complex.conjCLE.contDiff.comp (contDiff_apply ℝ (fun _ : Fin n ↦ ℂ) j))
  exact (hnum.contDiffAt.mul hinv_c).smul contDiffAt_const

/-- **Projective gauge non-invariance of `rawHomogFeatures`**: for every `c ≠ 1` and nonzero
`z ≠ 0`, rescaling `z` by `c` strictly changes `rawHomogFeatures (c • z) ≠ rawHomogFeatures z`. -/
theorem rawHomogFeatures_smul_ne {n : ℕ} {c : ℂ} {z : Fin n → ℂ} (hc : c ≠ 1) (hz : z ≠ 0) :
    rawHomogFeatures (c • z) ≠ rawHomogFeatures z := by
  intro h; have hcz : c • z = z := rawHomogFeatures_injective h
  obtain ⟨i, hi⟩ : ∃ i : Fin n, z i ≠ 0 := by
    by_contra hall; push Not at hall; exact hz (funext hall)
  have hi_eq := congr_fun hcz i; rw [Pi.smul_apply, smul_eq_mul] at hi_eq
  exact hc (mul_right_cancel₀ hi (by simpa using hi_eq))

end ProjectiveFeatureControl

end Papers.arxiv_2610_35920
