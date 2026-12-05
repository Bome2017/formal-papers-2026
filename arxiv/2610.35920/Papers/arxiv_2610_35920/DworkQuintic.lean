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

public import PaperLib.AlgebraicGeometry.CalabiYau.Quintic.FourfoldChart
public import PaperLib.AlgebraicGeometry.CalabiYau.Quintic.HodgeWall
public import PaperLib.AlgebraicGeometry.LangWeilHypersurface.ProjectiveHypersurface.Basic
public import PaperLib.Geometry.ComplexGeometricAnalysis.KahlerHessian

/-!
# Dwork Quintic Family, Dominant-Modulus Affine Charts, and Local Monge–Ampère Density

This module formalizes the geometric foundations of `arXiv:2610.35920v1` (Sections 1.1–1.3 and
Sections 3.1–3.2) for single-patch complex Monge–Ampère metric evaluation on the Dwork one-parameter
family of quintic Calabi–Yau threefolds in `ℙ⁴`:

1. **Dwork quintic family and critical-locus criterion**:
   records `h^{1,1} = 1` and `h^{2,1} = 101` for a smooth quintic, defines `dworkQuinticPoly ψ`,
   `dworkQuinticEval ψ`, and `dworkQuinticHypersurface ψ`, computes its partial derivatives, and
   proves that `dworkQuinticPoly ψ` admits a nonzero critical point in `ℂ⁵` iff `ψ ^ 5 = 1`.
2. **Dominant-modulus affine charts and affine defining equation**:
   defines `affineChartCoords`, `affineLift`, and `dworkAffinePoly`, identifies
   `TauCeti.dehomogenize i₀ (dworkQuinticPoly ψ) = dworkAffinePoly ψ` across all five standard
   charts, proves existence of a dominant coordinate with unit-polydisk bounds
   `‖affineChartCoords i₀ z j‖ ≤ 1`, and relates homogeneous and affine evaluations.
3. **Wirtinger complex Hessian and holomorphic pullback**:
   defines `complexHessian K w` via `∂_{z_i} ∂_{z̄_j} K`, bridges it to `TauCeti.wirtHess` via
   `complexHessian K w = (2⁻¹ : ℂ) • (TauCeti.wirtHess K w)ᵀ`, derives the `1 / 4` real-Hessian
   formula, and proves Hermitian symmetry, Kähler third-derivative symmetry, rectangular holomorphic
   pullback `Jᵀ * complexHessian K (Φ ζ) * J.map star`, and pluriharmonicity of `c * log ‖h u‖`.
4. **Affine gradient, induced tangent metric, and Monge–Ampère scalar density `η`**:
   defines `dworkAffineGrad`, `tangentJacobian`, `inducedMetric`, `mongeAmpereEta`, and
   `potentialEta`, proves nonvanishing of the affine gradient when `ψ ^ 5 ≠ 1`, characterizes the
   holomorphic tangent space `∑ i, g i * u i = 0`, proves Hermitian/`PosDef` preservation, strict
   positivity `0 < mongeAmpereEta H ψ w δ`, and chart-elimination independence across all choices of
   dependent coordinate `δ` with `dworkAffineGrad ψ w δ ≠ 0`, and constructs distinct Fermat quintic
   points `fermatPointA` and `fermatPointB`.

## Main declarations

- `Papers.arxiv_2610_35920.quinticHodgeDiamond_h11_and_h21`,
  `Papers.arxiv_2610_35920.dworkQuinticPoly`,
  `Papers.arxiv_2610_35920.isHomogeneous_dworkQuinticPoly`,
  `Papers.arxiv_2610_35920.dworkQuinticEval`,
  `Papers.arxiv_2610_35920.dworkQuinticHypersurface`,
  `Papers.arxiv_2610_35920.pderiv_dworkQuinticPoly`,
  `Papers.arxiv_2610_35920.exists_nonzero_critical_dworkQuinticPoly_iff`
- `Papers.arxiv_2610_35920.affineChartCoords`, `Papers.arxiv_2610_35920.affineLift`,
  `Papers.arxiv_2610_35920.exists_dominant_coord`,
  `Papers.arxiv_2610_35920.norm_affineChartCoords_le_one`,
  `Papers.arxiv_2610_35920.dworkAffinePoly`,
  `Papers.arxiv_2610_35920.dehomogenize_dworkQuinticPoly`,
  `Papers.arxiv_2610_35920.dworkQuinticEval_eq_pow_mul_affine`,
  `Papers.arxiv_2610_35920.dworkQuinticEval_eq_zero_iff_affine`
- `Papers.arxiv_2610_35920.complexHessian`,
  `Papers.arxiv_2610_35920.complexHessian_eq_half_transpose_wirtHess`,
  `Papers.arxiv_2610_35920.complexHessian_eq_real_partials`,
  `Papers.arxiv_2610_35920.complexHessian_isHermitian`,
  `Papers.arxiv_2610_35920.complexHessian_wirtDel_comm`,
  `Papers.arxiv_2610_35920.complexHessian_comp_holo`,
  `Papers.arxiv_2610_35920.complexHessian_const_mul_log_norm_eq_zero`
- `Papers.arxiv_2610_35920.dworkAffineGrad`,
  `Papers.arxiv_2610_35920.exists_dworkAffineGrad_ne_zero`,
  `Papers.arxiv_2610_35920.exists_dominant_dworkAffineGrad`,
  `Papers.arxiv_2610_35920.tangentJacobian`,
  `Papers.arxiv_2610_35920.mem_range_tangentJacobian_mulVec_iff`,
  `Papers.arxiv_2610_35920.inducedMetric`,
  `Papers.arxiv_2610_35920.inducedMetric_isHermitian`,
  `Papers.arxiv_2610_35920.inducedMetric_posDef`,
  `Papers.arxiv_2610_35920.mongeAmpereEta`, `Papers.arxiv_2610_35920.potentialEta`,
  `Papers.arxiv_2610_35920.mongeAmpereEta_pos`,
  `Papers.arxiv_2610_35920.mongeAmpereEta_eq_of_ne_zero`,
  `Papers.arxiv_2610_35920.fermatPointA`, `Papers.arxiv_2610_35920.fermatPointB`

## Source correspondence

- `\label{sec:ml-background}` (`introduction_section.tex`, Section 1.1) and Section 1.3 Eq. (2):
  `quinticHodgeDiamond_h11_and_h21`, `dworkQuinticPoly`, `dworkQuinticPoly_zero`,
  `dworkQuinticHypersurface`.
- `\label{sec:methodology}` (`methodology_section.tex`, Section 3.1 Eqs. (3)–(5)):
  `dworkQuinticEval`, `dworkQuinticEval_smul`, `exists_nonzero_critical_dworkQuinticPoly_iff`,
  `affineChartCoords`, `affineChartCoords_zero_apply`, `affineLift`, `exists_dominant_coord`,
  `norm_affineChartCoords_le_one`, `dworkAffinePoly`, `dehomogenize_dworkQuinticPoly`,
  `dworkQuinticEval_eq_pow_mul_affine`, `dworkQuinticEval_eq_zero_iff_affine`.
- `\label{sec:metric-density}` (`methodology_section.tex`, Section 3.2 Eqs. (6)–(8)):
  `complexHessian`, `complexHessian_eq_real_partials`, `complexHessian_isHermitian`,
  `complexHessian_wirtDel_comm`, `complexHessian_comp_holo`,
  `complexHessian_const_mul_log_norm_eq_zero`, `dworkAffineGrad`,
  `exists_dworkAffineGrad_ne_zero`, `exists_dominant_dworkAffineGrad`, `tangentJacobian`,
  `inducedMetric`, `mongeAmpereEta`, `potentialEta`, `mongeAmpereEta_pos`,
  `mongeAmpereEta_eq_of_ne_zero`.
-/

@[expose] public section

namespace Papers.arxiv_2610_35920

open AlgebraicGeometry Finset Matrix MvPolynomial Topology
open scoped ComplexOrder ContDiff Matrix

/-! ### 1. Dwork Quintic Family and Smoothness Criterion -/

section DworkQuinticFamily

/-- For a smooth quintic hypersurface in `ℙ⁴`, the Kähler and complex-structure Hodge numbers
satisfy `h^{1,1} = 1` and `h^{2,1} = 101`. -/
theorem quinticHodgeDiamond_h11_and_h21 :
    quinticHodgeDiamond 1 1 = 1 ∧ quinticHodgeDiamond 2 1 = 101 :=
  ⟨quinticHodgeDiamond_one_one, quinticHodgeDiamond_two_one⟩

/-- The homogeneous Dwork quintic polynomial
`Q_ψ(X₀, …, X₄) = ∑_{i = 0}^4 Xᵢ⁵ - 5 ψ ∏_{i = 0}^4 Xᵢ` over `ℂ`. -/
noncomputable def dworkQuinticPoly (ψ : ℂ) : MvPolynomial (Fin 5) ℂ :=
  (∑ i : Fin 5, MvPolynomial.X i ^ 5) - MvPolynomial.C (5 * ψ) * ∏ i : Fin 5, MvPolynomial.X i

/-- Definitional unfolding of `dworkQuinticPoly`. -/
theorem dworkQuinticPoly_def (ψ : ℂ) :
    dworkQuinticPoly ψ =
      (∑ i : Fin 5, MvPolynomial.X i ^ 5) -
        MvPolynomial.C (5 * ψ) * ∏ i : Fin 5, MvPolynomial.X i := rfl

/-- At the Fermat point `ψ = 0`, `dworkQuinticPoly 0` coincides with
`AlgebraicGeometry.fermatQuinticHomogPoly ℂ`. -/
@[simp, grind =] theorem dworkQuinticPoly_zero :
    dworkQuinticPoly 0 = fermatQuinticHomogPoly ℂ := by
  rw [dworkQuinticPoly_def, fermatQuinticHomogPoly_def]; simp

/-- For every `ψ : ℂ`, `dworkQuinticPoly ψ` is homogeneous of degree `5`. -/
theorem isHomogeneous_dworkQuinticPoly (ψ : ℂ) : (dworkQuinticPoly ψ).IsHomogeneous 5 := by
  rw [dworkQuinticPoly_def, ← fermatQuinticHomogPoly_def]
  refine (isHomogeneous_fermatQuinticHomogPoly ℂ).sub ?_
  have hprod : (∏ i : Fin 5, (MvPolynomial.X i : MvPolynomial (Fin 5) ℂ)).IsHomogeneous 5 := by
    rw [Fin.prod_univ_five]
    exact (((((isHomogeneous_X ℂ (0 : Fin 5)).mul (isHomogeneous_X ℂ 1)).mul
      (isHomogeneous_X ℂ 2)).mul (isHomogeneous_X ℂ 3)).mul (isHomogeneous_X ℂ 4))
  simpa using (isHomogeneous_C (Fin 5) (5 * ψ)).mul hprod

/-- Homogeneous evaluation `Q_ψ(z)` of `dworkQuinticPoly ψ` at `z : Fin 5 → ℂ`. -/
noncomputable def dworkQuinticEval (ψ : ℂ) (z : Fin 5 → ℂ) : ℂ :=
  MvPolynomial.aeval z (dworkQuinticPoly ψ)

/-- Definitional unfolding of `dworkQuinticEval`. -/
theorem dworkQuinticEval_def (ψ : ℂ) (z : Fin 5 → ℂ) :
    dworkQuinticEval ψ z = MvPolynomial.aeval z (dworkQuinticPoly ψ) := rfl

/-- Explicit coordinate formula for `dworkQuinticEval ψ z`. -/
theorem dworkQuinticEval_eq (ψ : ℂ) (z : Fin 5 → ℂ) :
    dworkQuinticEval ψ z = (∑ i : Fin 5, z i ^ 5) - 5 * ψ * ∏ i : Fin 5, z i := by
  rw [dworkQuinticEval_def, dworkQuinticPoly_def]; simp

/-- At `ψ = 0`, `dworkQuinticEval 0 z` reduces to the Fermat sum `∑ i, z i ^ 5`. -/
@[simp, grind =] theorem dworkQuinticEval_zero (z : Fin 5 → ℂ) :
    dworkQuinticEval 0 z = ∑ i : Fin 5, z i ^ 5 := by
  rw [dworkQuinticEval_eq]; simp

/-- Degree-`5` homogeneity of `dworkQuinticEval` under complex rescaling `z ↦ c • z`. -/
theorem dworkQuinticEval_smul (ψ c : ℂ) (z : Fin 5 → ℂ) :
    dworkQuinticEval ψ (c • z) = c ^ 5 * dworkQuinticEval ψ z := by
  rw [dworkQuinticEval_def, dworkQuinticEval_def,
    (isHomogeneous_dworkQuinticPoly ψ).aeval_smul c z, smul_eq_mul]

/-- The projective Dwork quintic hypersurface `X_ψ ⊆ ℙ(ℂ⁵)` cut out by `dworkQuinticPoly ψ`. -/
noncomputable def dworkQuinticHypersurface (ψ : ℂ) : Set (Projectivization ℂ (Fin 5 → ℂ)) :=
  (dworkQuinticPoly ψ).projectiveZeroSet ℂ

/-- Definitional unfolding of `dworkQuinticHypersurface`. -/
theorem dworkQuinticHypersurface_def (ψ : ℂ) :
    dworkQuinticHypersurface ψ = (dworkQuinticPoly ψ).projectiveZeroSet ℂ := rfl

/-- A projective point `[z]` (`z ≠ 0`) lies on `dworkQuinticHypersurface ψ` if and only if
`dworkQuinticEval ψ z = 0`. -/
@[simp, grind =] theorem mem_dworkQuinticHypersurface_mk_iff (ψ : ℂ) {z : Fin 5 → ℂ} (hz : z ≠ 0) :
    Projectivization.mk ℂ z hz ∈ dworkQuinticHypersurface ψ ↔ dworkQuinticEval ψ z = 0 := by
  rw [dworkQuinticHypersurface_def,
    (isHomogeneous_dworkQuinticPoly ψ).mem_projectiveZeroSet_mk_iff hz, dworkQuinticEval_def]

private lemma pderiv_prod_X_of_notMem {σ R : Type*} [CommSemiring R]
    {i : σ} {s : Finset σ} (hi : i ∉ s) :
    MvPolynomial.pderiv i (∏ j ∈ s, (MvPolynomial.X j : MvPolynomial σ R)) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.mem_insert, not_or] at hi
    obtain ⟨hia, his⟩ := hi
    rw [Finset.prod_insert ha, Derivation.leibniz, MvPolynomial.pderiv_X,
      Pi.single_eq_of_ne (Ne.symm hia), ih his]; simp

private lemma pderiv_prod_univ_X {n : ℕ} {R : Type*} [CommSemiring R] (i : Fin n) :
    MvPolynomial.pderiv i (∏ j : Fin n, (MvPolynomial.X j : MvPolynomial (Fin n) R)) =
      ∏ j ∈ Finset.univ.erase i, MvPolynomial.X j := by
  rw [← Finset.mul_prod_erase Finset.univ
      (fun j : Fin n ↦ (MvPolynomial.X j : MvPolynomial (Fin n) R)) (Finset.mem_univ i),
    Derivation.leibniz, MvPolynomial.pderiv_X_self,
    pderiv_prod_X_of_notMem (Finset.notMem_erase i Finset.univ)]; simp

/-- Symbolic partial derivative of `dworkQuinticPoly ψ` with respect to homogeneous variable `i`. -/
@[simp, grind =] theorem pderiv_dworkQuinticPoly (ψ : ℂ) (i : Fin 5) :
    MvPolynomial.pderiv i (dworkQuinticPoly ψ) =
      5 * MvPolynomial.X i ^ 4 -
        MvPolynomial.C (5 * ψ) * ∏ j ∈ Finset.univ.erase i, MvPolynomial.X j := by
  rw [dworkQuinticPoly_def, ← fermatQuinticHomogPoly_def, map_sub,
    pderiv_fermatQuinticHomogPoly ℂ i, Derivation.leibniz, MvPolynomial.pderiv_C,
    pderiv_prod_univ_X i]; simp

/-- **Critical-locus criterion for the Dwork quintic**: `dworkQuinticPoly ψ` admits a nonzero
critical point in `ℂ⁵` if and only if `ψ ^ 5 = 1`. -/
theorem exists_nonzero_critical_dworkQuinticPoly_iff (ψ : ℂ) :
    (∃ z : Fin 5 → ℂ, z ≠ 0 ∧
        ∀ i : Fin 5, MvPolynomial.aeval z (MvPolynomial.pderiv i (dworkQuinticPoly ψ)) = 0) ↔
      ψ ^ 5 = 1 := by
  constructor
  · rintro ⟨z, hz, hcrit⟩
    have hpow (i : Fin 5) : z i ^ 5 = ψ * ∏ j : Fin 5, z j := by
      have hi := hcrit i
      rw [pderiv_dworkQuinticPoly] at hi
      simp only [map_sub, map_mul, map_ofNat, map_pow, aeval_X, aeval_C, Algebra.algebraMap_self,
        RingHom.id_apply, map_prod] at hi
      have hmul : z i * (5 * z i ^ 4 - 5 * ψ * ∏ j ∈ Finset.univ.erase i, z j) = 0 := by
        rw [hi, mul_zero]
      have hexp : z i * (5 * z i ^ 4 - 5 * ψ * ∏ j ∈ Finset.univ.erase i, z j) =
          5 * (z i ^ 5 - ψ * (z i * ∏ j ∈ Finset.univ.erase i, z j)) := by ring
      rw [hexp, Finset.mul_prod_erase Finset.univ z (Finset.mem_univ i), mul_eq_zero] at hmul
      exact sub_eq_zero.mp (hmul.resolve_left (by norm_num))
    set P : ℂ := ∏ j : Fin 5, z j
    have hP : P ≠ 0 := fun hP0 ↦ hz <| funext fun i ↦
      (pow_eq_zero_iff (by decide : 5 ≠ 0)).mp (by rw [hpow i, hP0, mul_zero])
    have hprod : ∏ i : Fin 5, z i ^ 5 = ∏ _i : Fin 5, (ψ * P) :=
      Finset.prod_congr rfl fun i _ ↦ hpow i
    rw [Finset.prod_pow, Finset.prod_const, Finset.card_fin, mul_pow] at hprod
    exact mul_right_cancel₀ (pow_ne_zero 5 hP) (by simpa [P] using hprod.symm)
  · intro hψ
    let z : Fin 5 → ℂ := ![ψ ^ 4, 1, 1, 1, 1]
    have hz : z ≠ 0 := fun h0 ↦ by have h1 : z 1 = 0 := congr_fun h0 1; norm_num [z] at h1
    refine ⟨z, hz, fun i ↦ ?_⟩
    rw [pderiv_dworkQuinticPoly]
    simp only [map_sub, map_mul, map_ofNat, map_pow, aeval_X, aeval_C, Algebra.algebraMap_self,
      RingHom.id_apply, map_prod]
    have hψ0 : ψ ≠ 0 := by rintro rfl; simp at hψ
    have hzi : z i ≠ 0 := by fin_cases i <;> simp [z, pow_ne_zero 4 hψ0]
    have hP : ∏ j : Fin 5, z j = ψ ^ 4 := by rw [Fin.prod_univ_five]; simp [z]
    have hzi5 : z i ^ 5 = 1 := by
      have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
      rcases hi with rfl | rfl | rfl | rfl | rfl <;> simp only [z, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
        Matrix.head_cons, Matrix.tail_cons, one_pow]
      rw [show (ψ ^ 4) ^ 5 = (ψ ^ 5) ^ 4 by ring, hψ, one_pow]
    apply mul_left_cancel₀ hzi
    rw [mul_zero]
    calc z i * (5 * z i ^ 4 - 5 * ψ * ∏ j ∈ Finset.univ.erase i, z j)
        = 5 * z i ^ 5 - 5 * ψ * (z i * ∏ j ∈ Finset.univ.erase i, z j) := by ring
      _ = 5 * z i ^ 5 - 5 * ψ * ∏ j : Fin 5, z j := by
          rw [Finset.mul_prod_erase Finset.univ z (Finset.mem_univ i)]
      _ = 5 * 1 - 5 * (ψ * ψ ^ 4) := by rw [hzi5, hP]; ring
      _ = 5 - 5 * ψ ^ 5 := by ring
      _ = 0 := by rw [hψ]; ring

end DworkQuinticFamily

/-! ### 2. Dominant-Modulus Affine Charts and Affine Equation -/

section AffineCharts

/-- Affine chart coordinates `w_j = z_{i₀.succAbove j} / z_{i₀}` (`j : Fin 4`) on the standard
open affine chart `{z : z_{i₀} ≠ 0}` of `ℙ⁴`. -/
noncomputable def affineChartCoords (i₀ : Fin 5) (z : Fin 5 → ℂ) : Fin 4 → ℂ :=
  fun j ↦ z (i₀.succAbove j) / z i₀

/-- Definitional unfolding of `affineChartCoords`. -/
theorem affineChartCoords_def (i₀ : Fin 5) (z : Fin 5 → ℂ) :
    affineChartCoords i₀ z = fun j ↦ z (i₀.succAbove j) / z i₀ := rfl

@[simp, grind =] theorem affineChartCoords_apply (i₀ : Fin 5) (z : Fin 5 → ℂ) (j : Fin 4) :
    affineChartCoords i₀ z j = z (i₀.succAbove j) / z i₀ := rfl

/-- In the `i₀ = 0` chart, `affineChartCoords 0 z j = z j.succ / z 0`. -/
theorem affineChartCoords_zero_apply (z : Fin 5 → ℂ) (j : Fin 4) :
    affineChartCoords 0 z j = z j.succ / z 0 := by simp

/-- Canonical affine chart lift `w ↦ i₀.insertNth 1 w` inserting `1` in homogeneous slot `i₀`. -/
def affineLift (i₀ : Fin 5) (w : Fin 4 → ℂ) : Fin 5 → ℂ := i₀.insertNth 1 w

/-- Definitional unfolding of `affineLift`. -/
theorem affineLift_def (i₀ : Fin 5) (w : Fin 4 → ℂ) : affineLift i₀ w = i₀.insertNth 1 w := rfl

@[simp, grind =] theorem affineLift_same (i₀ : Fin 5) (w : Fin 4 → ℂ) : affineLift i₀ w i₀ = 1 := by
  simp [affineLift_def]

@[simp, grind =] theorem affineLift_succAbove (i₀ : Fin 5) (w : Fin 4 → ℂ) (j : Fin 4) :
    affineLift i₀ w (i₀.succAbove j) = w j := by
  simp [affineLift_def]

/-- Every affine lift `affineLift i₀ w` is a nonzero homogeneous coordinate vector. -/
theorem affineLift_ne_zero (i₀ : Fin 5) (w : Fin 4 → ℂ) : affineLift i₀ w ≠ 0 :=
  Fin.insertNth_one_ne_zero i₀ w

@[simp, grind =] theorem affineChartCoords_affineLift (i₀ : Fin 5) (w : Fin 4 → ℂ) :
    affineChartCoords i₀ (affineLift i₀ w) = w := by ext j; simp

/-- Rescaling `affineLift i₀ (affineChartCoords i₀ z)` by `z i₀ ≠ 0` recovers `z`. -/
theorem smul_affineLift_affineChartCoords (i₀ : Fin 5) {z : Fin 5 → ℂ} (hz : z i₀ ≠ 0) :
    z i₀ • affineLift i₀ (affineChartCoords i₀ z) = z := by
  rw [affineLift_def, affineChartCoords_def, Fin.insertNth_one_div_eq_inv_smul i₀ z hz,
    smul_inv_smul₀ hz]

/-- Projective rescaling invariance of `affineChartCoords` under nonzero `c : ℂ`. -/
theorem affineChartCoords_smul (i₀ : Fin 5) {c : ℂ} (hc : c ≠ 0) (z : Fin 5 → ℂ) :
    affineChartCoords i₀ (c • z) = affineChartCoords i₀ z := by
  ext j; simp [mul_div_mul_left _ _ hc]

/-- Every nonzero homogeneous vector `z : Fin 5 → ℂ` has a nonzero coordinate of maximal modulus. -/
theorem exists_dominant_coord {z : Fin 5 → ℂ} (hz : z ≠ 0) :
    ∃ i₀ : Fin 5, z i₀ ≠ 0 ∧ ∀ j : Fin 5, ‖z j‖ ≤ ‖z i₀‖ := by
  obtain ⟨i₀, -, hmax⟩ :=
    Finset.exists_max_image Finset.univ (fun j : Fin 5 ↦ ‖z j‖) Finset.univ_nonempty
  refine ⟨i₀, fun hzi ↦ hz <| funext fun j ↦ ?_, fun j ↦ hmax j (Finset.mem_univ j)⟩
  exact norm_le_zero_iff.mp (by simpa [hzi] using hmax j (Finset.mem_univ j))

/-- In a dominant-modulus chart (`z i₀ ≠ 0` and `∀ j, ‖z j‖ ≤ ‖z i₀‖`), all affine coordinates lie
in the closed unit polydisk `‖affineChartCoords i₀ z j‖ ≤ 1`. -/
theorem norm_affineChartCoords_le_one {i₀ : Fin 5} {z : Fin 5 → ℂ} (hz : z i₀ ≠ 0)
    (hdom : ∀ j : Fin 5, ‖z j‖ ≤ ‖z i₀‖) (j : Fin 4) :
    ‖affineChartCoords i₀ z j‖ ≤ 1 := by
  rw [affineChartCoords_apply, norm_div, div_le_one (norm_pos_iff.mpr hz)]
  exact hdom (i₀.succAbove j)

/-- The affine Dwork quintic polynomial
`Q_ψ^{aff}(w₀, …, w₃) = 1 + ∑_{j = 0}^3 w_j⁵ - 5 ψ ∏_{j = 0}^3 w_j` over `ℂ`. -/
noncomputable def dworkAffinePoly (ψ : ℂ) : MvPolynomial (Fin 4) ℂ :=
  1 + (∑ j : Fin 4, MvPolynomial.X j ^ 5) - MvPolynomial.C (5 * ψ) * ∏ j : Fin 4, MvPolynomial.X j

/-- Definitional unfolding of `dworkAffinePoly`. -/
theorem dworkAffinePoly_def (ψ : ℂ) :
    dworkAffinePoly ψ =
      1 + (∑ j : Fin 4, MvPolynomial.X j ^ 5) -
        MvPolynomial.C (5 * ψ) * ∏ j : Fin 4, MvPolynomial.X j := rfl

/-- At `ψ = 0`, `dworkAffinePoly 0` coincides with `AlgebraicGeometry.fermatQuinticChartPoly ℂ`. -/
@[simp, grind =] theorem dworkAffinePoly_zero : dworkAffinePoly 0 = fermatQuinticChartPoly ℂ := by
  rw [dworkAffinePoly_def, fermatQuinticChartPoly_def]; simp

/-- Dehomogenizing `dworkQuinticPoly ψ` at any slot `i₀ : Fin 5` yields `dworkAffinePoly ψ`. -/
@[simp, grind =] theorem dehomogenize_dworkQuinticPoly (i₀ : Fin 5) (ψ : ℂ) :
    TauCeti.dehomogenize i₀ (dworkQuinticPoly ψ) = dworkAffinePoly ψ := by
  rw [dworkQuinticPoly_def, dworkAffinePoly_def, map_sub, map_sum, map_mul, map_prod,
    Fin.sum_univ_succAbove _ i₀, Fin.prod_univ_succAbove _ i₀]; simp

/-- On `{z : z i₀ ≠ 0}`, homogeneous evaluation factors as `z i₀ ^ 5` times affine evaluation. -/
theorem dworkQuinticEval_eq_pow_mul_affine (ψ : ℂ) (i₀ : Fin 5) {z : Fin 5 → ℂ} (hz : z i₀ ≠ 0) :
    dworkQuinticEval ψ z =
      z i₀ ^ 5 * MvPolynomial.aeval (affineChartCoords i₀ z) (dworkAffinePoly ψ) := by
  rw [← dehomogenize_dworkQuinticPoly i₀ ψ, TauCeti.aeval_dehomogenize, ← affineLift_def,
    ← dworkQuinticEval_def]
  conv_lhs => rw [← smul_affineLift_affineChartCoords i₀ hz]
  rw [dworkQuinticEval_smul]

/-- On `{z : z i₀ ≠ 0}`, `dworkQuinticEval ψ z = 0` holds if and only if `affineChartCoords i₀ z`
satisfies `dworkAffinePoly ψ = 0`. -/
theorem dworkQuinticEval_eq_zero_iff_affine (ψ : ℂ) (i₀ : Fin 5) {z : Fin 5 → ℂ} (hz : z i₀ ≠ 0) :
    dworkQuinticEval ψ z = 0 ↔
      MvPolynomial.aeval (affineChartCoords i₀ z) (dworkAffinePoly ψ) = 0 := by
  rw [dworkQuinticEval_eq_pow_mul_affine ψ i₀ hz, mul_eq_zero, pow_eq_zero_iff (by decide : 5 ≠ 0)]
  simp [hz]

end AffineCharts

/-! ### 3. Wirtinger Complex Hessian and Holomorphic Pullback -/

section WirtingerComplexHessian

/-- The ambient complex Hessian matrix `H_{i j̄}(w) = ∂_{z_i} ∂_{z̄_j} K(w)` of a real-valued
potential `K : (Fin n → ℂ) → ℝ` at `w : Fin n → ℂ`. -/
noncomputable def complexHessian {n : ℕ} (K : (Fin n → ℂ) → ℝ) (w : Fin n → ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j ↦ TauCeti.wirtDel (fun u ↦ TauCeti.wirtDelBar (fun v ↦ (K v : ℂ)) u j) w i

/-- Definitional unfolding of `complexHessian`. -/
theorem complexHessian_def {n : ℕ} (K : (Fin n → ℂ) → ℝ) (w : Fin n → ℂ) :
    complexHessian K w =
      Matrix.of fun i j ↦
        TauCeti.wirtDel (fun u ↦ TauCeti.wirtDelBar (fun v ↦ (K v : ℂ)) u j) w i := rfl

@[simp, grind =] theorem complexHessian_apply {n : ℕ} (K : (Fin n → ℂ) → ℝ) (w : Fin n → ℂ)
    (i j : Fin n) :
    complexHessian K w i j =
      TauCeti.wirtDel (fun u ↦ TauCeti.wirtDelBar (fun v ↦ (K v : ℂ)) u j) w i := rfl

/-- Local germ invariance of `complexHessian` under equality in `𝓝 w`. -/
theorem complexHessian_congr_of_eventuallyEq {n : ℕ} {K₁ K₂ : (Fin n → ℂ) → ℝ} {w : Fin n → ℂ}
    (h : K₁ =ᶠ[nhds w] K₂) : complexHessian K₁ w = complexHessian K₂ w := by
  ext i j; rw [complexHessian_apply, complexHessian_apply]
  refine TauCeti.wirtDel_congr_of_eventuallyEq ?_ i
  filter_upwards [h.eventually_nhds] with u hu
  exact TauCeti.wirtDelBar_congr_of_eventuallyEq (hu.mono fun v hv ↦ congrArg Complex.ofReal hv) j

/-- For a `C²` real potential `K`, `complexHessian K w` equals `(1 / 2) (TauCeti.wirtHess K w)ᵀ`. -/
theorem complexHessian_eq_half_transpose_wirtHess {n : ℕ} {K : (Fin n → ℂ) → ℝ} {w : Fin n → ℂ}
    (hK : ContDiffAt ℝ 2 K w) :
    complexHessian K w = (2⁻¹ : ℂ) • (TauCeti.wirtHess K w)ᵀ := by
  have hKC : ContDiffAt ℝ 2 (fun v ↦ (K v : ℂ)) w :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp w hK
  ext i j
  rw [complexHessian_apply, Matrix.smul_apply, Matrix.transpose_apply, TauCeti.wirtHess_apply,
    TauCeti.wirtDelBar_wirtDel_comm hKC j i, smul_eq_mul]; ring

/-- Explicit expansion of `complexHessian K w i j` in terms of real second directional derivatives
with prefactor `1 / 4`. -/
theorem complexHessian_eq_real_partials {n : ℕ} {K : (Fin n → ℂ) → ℝ} {w : Fin n → ℂ}
    (hK : ContDiffAt ℝ 2 K w) (i j : Fin n) :
    complexHessian K w i j =
      (4⁻¹ : ℂ) *
        (((fderiv ℝ (fderiv ℝ K) w (TauCeti.stdReVec i) (TauCeti.stdReVec j) +
            fderiv ℝ (fderiv ℝ K) w (TauCeti.stdImVec i) (TauCeti.stdImVec j) : ℝ) : ℂ) +
          Complex.I *
            ((fderiv ℝ (fderiv ℝ K) w (TauCeti.stdReVec i) (TauCeti.stdImVec j) -
                fderiv ℝ (fderiv ℝ K) w (TauCeti.stdImVec i) (TauCeti.stdReVec j) : ℝ) : ℂ)) := by
  have hsymm := (hK.isSymmSndFDerivAt (by simp)).eq
  rw [complexHessian_eq_half_transpose_wirtHess hK, Matrix.smul_apply, Matrix.transpose_apply,
    TauCeti.wirtHess_eq_fderiv_fderiv hK j i,
    hsymm (TauCeti.stdReVec j) (TauCeti.stdReVec i),
    hsymm (TauCeti.stdImVec j) (TauCeti.stdImVec i),
    hsymm (TauCeti.stdImVec j) (TauCeti.stdReVec i),
    hsymm (TauCeti.stdReVec j) (TauCeti.stdImVec i), smul_eq_mul]
  push_cast; ring

/-- For a `C²` real potential `K`, `complexHessian K w` is a Hermitian matrix. -/
theorem complexHessian_isHermitian {n : ℕ} {K : (Fin n → ℂ) → ℝ} {w : Fin n → ℂ}
    (hK : ContDiffAt ℝ 2 K w) : (complexHessian K w).IsHermitian := by
  rw [complexHessian_eq_half_transpose_wirtHess hK]; ext i j
  have hW := congr_fun (congr_fun (TauCeti.wirtHess_isHermitian hK).eq j) i
  simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.transpose_apply, smul_eq_mul,
    star_mul', star_inv₀, star_ofNat] at hW ⊢
  rw [hW]

@[simp] theorem complexHessian_const {n : ℕ} (c : ℝ) (w : Fin n → ℂ) :
    complexHessian (fun _ ↦ c) w = 0 := by ext i j; simp [complexHessian_apply]

/-- Additivity of `complexHessian` on `C²` real potentials. -/
theorem complexHessian_add {n : ℕ} {K₁ K₂ : (Fin n → ℂ) → ℝ} {w : Fin n → ℂ}
    (hK₁ : ContDiffAt ℝ 2 K₁ w) (hK₂ : ContDiffAt ℝ 2 K₂ w) :
    complexHessian (fun u ↦ K₁ u + K₂ u) w = complexHessian K₁ w + complexHessian K₂ w := by
  rw [complexHessian_eq_half_transpose_wirtHess (hK₁.add hK₂),
    complexHessian_eq_half_transpose_wirtHess hK₁, complexHessian_eq_half_transpose_wirtHess hK₂,
    TauCeti.wirtHess_add hK₁ hK₂, Matrix.transpose_add, smul_add]

/-- Real scalar homogeneity of `complexHessian` on a `C²` real potential. -/
theorem complexHessian_const_smul {n : ℕ} (c : ℝ) {K : (Fin n → ℂ) → ℝ} {w : Fin n → ℂ}
    (hK : ContDiffAt ℝ 2 K w) :
    complexHessian (fun u ↦ c * K u) w = (c : ℂ) • complexHessian K w := by
  rw [complexHessian_eq_half_transpose_wirtHess (contDiffAt_const.mul hK),
    complexHessian_eq_half_transpose_wirtHess hK, TauCeti.wirtHess_const_smul c hK,
    Matrix.transpose_smul, smul_comm]

private lemma wirtDel_wirtDel_comm {n : ℕ} {g : (Fin n → ℂ) → ℂ} {w : Fin n → ℂ}
    (hg : ContDiffAt ℝ 2 g w) (i k : Fin n) :
    TauCeti.wirtDel (fun u ↦ TauCeti.wirtDel g u i) w k =
      TauCeti.wirtDel (fun u ↦ TauCeti.wirtDel g u k) w i := by
  have hsymm := hg.isSymmSndFDerivAt (by simp)
  have h2 (u v : Fin n → ℂ) :
      fderiv ℝ (fun x ↦ fderiv ℝ g x v) w u = fderiv ℝ (fderiv ℝ g) w u v := by
    have hD : DifferentiableAt ℝ (fderiv ℝ g) w :=
      (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
    have hL : HasFDerivAt (fun x ↦ (ContinuousLinearMap.apply ℝ ℂ v) (fderiv ℝ g x))
        ((ContinuousLinearMap.apply ℝ ℂ v).comp (fderiv ℝ (fderiv ℝ g) w)) w :=
      (ContinuousLinearMap.apply ℝ ℂ v).hasFDerivAt.comp w hD.hasFDerivAt
    exact congrArg (fun L ↦ L u) hL.fderiv
  have hdd (v : Fin n → ℂ) : DifferentiableAt ℝ (fun x ↦ fderiv ℝ g x v) w :=
    ((hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).clm_apply
      (differentiableAt_const v)
  have hdd_smul (c : ℂ) (v : Fin n → ℂ) :
      DifferentiableAt ℝ (fun x ↦ c • fderiv ℝ g x v) w :=
    ((ContinuousLinearMap.lsmul ℂ ℂ c).restrictScalars ℝ).differentiableAt.comp w (hdd v)
  have hsw (u v : Fin n → ℂ) :
      fderiv ℝ (fun x ↦ fderiv ℝ g x v) w u = fderiv ℝ (fun x ↦ fderiv ℝ g x u) w v := by
    rw [h2 u v, h2 v u]; exact hsymm.eq u v
  have hexp (a : Fin n) : (fun u ↦ TauCeti.wirtDel g u a) =
      fun u ↦ (2⁻¹ : ℂ) •
        (fderiv ℝ g u (TauCeti.stdReVec a) + (-Complex.I) • fderiv ℝ g u (TauCeti.stdImVec a)) := by
    ext u; simp [TauCeti.wirtDel_def, sub_eq_add_neg]
  rw [hexp i, hexp k,
    TauCeti.wirtDel_const_smul (2⁻¹ : ℂ) ((hdd _).fun_add (hdd_smul _ _)) k,
    TauCeti.wirtDel_add (hdd _) (hdd_smul _ _) k,
    TauCeti.wirtDel_const_smul (-Complex.I) (hdd _) k,
    TauCeti.wirtDel_const_smul (2⁻¹ : ℂ) ((hdd _).fun_add (hdd_smul _ _)) i,
    TauCeti.wirtDel_add (hdd _) (hdd_smul _ _) i,
    TauCeti.wirtDel_const_smul (-Complex.I) (hdd _) i]
  simp only [TauCeti.wirtDel_def, hsw (TauCeti.stdReVec k) (TauCeti.stdReVec i),
    hsw (TauCeti.stdImVec k) (TauCeti.stdReVec i),
    hsw (TauCeti.stdReVec k) (TauCeti.stdImVec i),
    hsw (TauCeti.stdImVec k) (TauCeti.stdImVec i), smul_eq_mul]; ring

/-- **Kähler symmetry** of the complex Hessian: for a `C³` real potential `K`,
`∂_{z_k} H_{i j̄}(w) = ∂_{z_i} H_{k j̄}(w)`. -/
theorem complexHessian_wirtDel_comm {n : ℕ} {K : (Fin n → ℂ) → ℝ} {w : Fin n → ℂ}
    (hK : ContDiffAt ℝ 3 K w) (i j k : Fin n) :
    TauCeti.wirtDel (fun u ↦ complexHessian K u i j) w k =
      TauCeti.wirtDel (fun u ↦ complexHessian K u k j) w i := by
  have hKC : ContDiffAt ℝ ((2 : ℕ∞ω) + 1) (fun v ↦ (K v : ℂ)) w :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp w hK
  exact wirtDel_wirtDel_comm (TauCeti.contDiffAt_wirtDelBar hKC j) i k

private lemma wirtDelBar_of_differentiableAt_complex {m : ℕ} {ψ : (Fin m → ℂ) → ℂ}
    {ζ : Fin m → ℂ} (hψ : DifferentiableAt ℂ ψ ζ) (a : Fin m) :
    TauCeti.wirtDelBar ψ ζ a = 0 := by
  have hfR : fderiv ℝ ψ ζ = (fderiv ℂ ψ ζ).restrictScalars ℝ :=
    (hψ.hasFDerivAt.restrictScalars ℝ).fderiv
  rw [TauCeti.wirtDelBar_def, hfR, ContinuousLinearMap.coe_restrictScalars',
    ← TauCeti.I_smul_stdReVec, map_smul]
  simp only [smul_eq_mul, ← mul_assoc, Complex.I_mul_I]; ring

private lemma wirtDel_star_of_differentiableAt_complex {m : ℕ} {ψ : (Fin m → ℂ) → ℂ}
    {ζ : Fin m → ℂ} (hψ : DifferentiableAt ℂ ψ ζ) (a : Fin m) :
    TauCeti.wirtDel (fun u ↦ star (ψ u)) ζ a = 0 := by
  have hfR (v : Fin m → ℂ) : fderiv ℝ (fun u ↦ star (ψ u)) ζ v = star (fderiv ℂ ψ ζ v) := by
    have h : HasFDerivAt (fun u ↦ star (ψ u))
        (Complex.conjCLE.toContinuousLinearMap.comp ((fderiv ℂ ψ ζ).restrictScalars ℝ)) ζ :=
      Complex.conjCLE.hasFDerivAt.comp ζ (hψ.hasFDerivAt.restrictScalars ℝ)
    exact congrArg (fun L ↦ L v) h.fderiv
  rw [TauCeti.wirtDel_def, hfR, hfR, ← TauCeti.I_smul_stdReVec, map_smul]
  simp only [smul_eq_mul, star_mul', RCLike.star_def, Complex.conj_I]
  ring_nf; simp only [Complex.I_sq]; ring

private lemma wirtDelBar_star_of_differentiableAt_complex {m : ℕ} {ψ : (Fin m → ℂ) → ℂ}
    {ζ : Fin m → ℂ} (hψ : DifferentiableAt ℂ ψ ζ) (a : Fin m) :
    TauCeti.wirtDelBar (fun u ↦ star (ψ u)) ζ a = star (fderiv ℂ ψ ζ (TauCeti.stdReVec a)) := by
  have hfR (v : Fin m → ℂ) : fderiv ℝ (fun u ↦ star (ψ u)) ζ v = star (fderiv ℂ ψ ζ v) := by
    have h : HasFDerivAt (fun u ↦ star (ψ u))
        (Complex.conjCLE.toContinuousLinearMap.comp ((fderiv ℂ ψ ζ).restrictScalars ℝ)) ζ :=
      Complex.conjCLE.hasFDerivAt.comp ζ (hψ.hasFDerivAt.restrictScalars ℝ)
    exact congrArg (fun L ↦ L v) h.fderiv
  rw [TauCeti.wirtDelBar_def, hfR, hfR, ← TauCeti.I_smul_stdReVec, map_smul]
  simp only [smul_eq_mul, star_mul', RCLike.star_def, Complex.conj_I]
  ring_nf; simp only [Complex.I_sq]; ring

private lemma complex_vec_expand {n : ℕ} (v : Fin n → ℂ) :
    v = ∑ i : Fin n, (v i).re • TauCeti.stdReVec i +
      ∑ i : Fin n, (v i).im • TauCeti.stdImVec i := by
  ext k
  simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, TauCeti.stdReVec_apply,
    TauCeti.stdImVec_apply, Complex.real_smul]
  rw [Finset.sum_eq_single k, Finset.sum_eq_single k]
  · simp [Complex.re_add_im]
  · intro i _ hik; simp [hik.symm]
  · intro hk; exact absurd (Finset.mem_univ k) hk
  · intro i _ hik; simp [hik.symm]
  · intro hk; exact absurd (Finset.mem_univ k) hk

private lemma wirtDel_comp_holo {m n : ℕ} {g : (Fin n → ℂ) → ℂ} {Φ : (Fin m → ℂ) → (Fin n → ℂ)}
    {ζ : Fin m → ℂ} (hg : DifferentiableAt ℝ g (Φ ζ)) (hΦ : DifferentiableAt ℂ Φ ζ) (a : Fin m) :
    TauCeti.wirtDel (g ∘ Φ) ζ a =
      ∑ i : Fin n, fderiv ℂ Φ ζ (TauCeti.stdReVec a) i * TauCeti.wirtDel g (Φ ζ) i := by
  let L := fderiv ℂ Φ ζ
  have hf : fderiv ℝ (g ∘ Φ) ζ = (fderiv ℝ g (Φ ζ)).comp (L.restrictScalars ℝ) :=
    (hg.hasFDerivAt.comp ζ (hΦ.hasFDerivAt.restrictScalars ℝ)).fderiv
  have h1 := complex_vec_expand (L (TauCeti.stdReVec a))
  have h2 : L (TauCeti.stdImVec a) =
      ∑ i : Fin n, (-(L (TauCeti.stdReVec a) i).im) • TauCeti.stdReVec i +
        ∑ i : Fin n, (L (TauCeti.stdReVec a) i).re • TauCeti.stdImVec i := by
    rw [← TauCeti.I_smul_stdReVec, map_smul,
      complex_vec_expand (Complex.I • L (TauCeti.stdReVec a))]
    congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ ?_ <;> simp [Pi.smul_apply]
  conv_lhs =>
    rw [TauCeti.wirtDel_def, hf, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_restrictScalars', h1, h2]
    simp only [map_add, map_sum, map_smul, Complex.real_smul, smul_eq_mul, mul_sub, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Complex.ofReal_neg]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hre_im : fderiv ℂ Φ ζ (TauCeti.stdReVec a) i =
      ((L (TauCeti.stdReVec a) i).re : ℂ) + ((L (TauCeti.stdReVec a) i).im : ℂ) * Complex.I :=
    (Complex.re_add_im _).symm
  conv_rhs => rw [TauCeti.wirtDel_def, hre_im]
  simp only [smul_eq_mul]
  ring_nf; simp only [Complex.I_sq]; ring

private lemma wirtDelBar_comp_holo {m n : ℕ} {g : (Fin n → ℂ) → ℂ} {Φ : (Fin m → ℂ) → (Fin n → ℂ)}
    {ζ : Fin m → ℂ} (hg : DifferentiableAt ℝ g (Φ ζ)) (hΦ : DifferentiableAt ℂ Φ ζ) (b : Fin m) :
    TauCeti.wirtDelBar (g ∘ Φ) ζ b =
      ∑ j : Fin n, star (fderiv ℂ Φ ζ (TauCeti.stdReVec b) j) * TauCeti.wirtDelBar g (Φ ζ) j := by
  let L := fderiv ℂ Φ ζ
  have hf : fderiv ℝ (g ∘ Φ) ζ = (fderiv ℝ g (Φ ζ)).comp (L.restrictScalars ℝ) :=
    (hg.hasFDerivAt.comp ζ (hΦ.hasFDerivAt.restrictScalars ℝ)).fderiv
  have h1 := complex_vec_expand (L (TauCeti.stdReVec b))
  have h2 : L (TauCeti.stdImVec b) =
      ∑ j : Fin n, (-(L (TauCeti.stdReVec b) j).im) • TauCeti.stdReVec j +
        ∑ j : Fin n, (L (TauCeti.stdReVec b) j).re • TauCeti.stdImVec j := by
    rw [← TauCeti.I_smul_stdReVec, map_smul,
      complex_vec_expand (Complex.I • L (TauCeti.stdReVec b))]
    congr 1 <;> refine Finset.sum_congr rfl fun j _ ↦ ?_ <;> simp [Pi.smul_apply]
  conv_lhs =>
    rw [TauCeti.wirtDelBar_def, hf, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_restrictScalars', h1, h2]
    simp only [map_add, map_sum, map_smul, Complex.real_smul, smul_eq_mul, mul_add, Finset.mul_sum,
      ← Finset.sum_add_distrib, Complex.ofReal_neg]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hstar_re_im : star (fderiv ℂ Φ ζ (TauCeti.stdReVec b) j) =
      ((L (TauCeti.stdReVec b) j).re : ℂ) - ((L (TauCeti.stdReVec b) j).im : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [L]
  rw [TauCeti.wirtDelBar_def, hstar_re_im, smul_eq_mul, smul_eq_mul]
  ring_nf; simp only [Complex.I_sq]; ring

/-- **Holomorphic pullback of `complexHessian`**: for a `C²` real potential `K` on `ℂⁿ` and a `C²`
holomorphic map `Φ : ℂᵐ → ℂⁿ`, `complexHessian (K ∘ Φ) ζ = Jᵀ * complexHessian K (Φ ζ) * J.map star`
where `J_{i a} = (DΦ(ζ) e_a)_i` is the `n × m` complex Jacobian matrix. -/
theorem complexHessian_comp_holo {m n : ℕ} {K : (Fin n → ℂ) → ℝ} {Φ : (Fin m → ℂ) → (Fin n → ℂ)}
    {ζ : Fin m → ℂ} (hK : ContDiffAt ℝ 2 K (Φ ζ)) (hΦ : ContDiffAt ℂ 2 Φ ζ) :
    let J : Matrix (Fin n) (Fin m) ℂ :=
      Matrix.of fun i a ↦ fderiv ℂ Φ ζ (TauCeti.stdReVec a) i
    complexHessian (K ∘ Φ) ζ = Jᵀ * complexHessian K (Φ ζ) * J.map star := by
  intro J
  let g : (Fin n → ℂ) → ℂ := fun y ↦ (K y : ℂ)
  have hg : ContDiffAt ℝ 2 g (Φ ζ) := Complex.ofRealCLM.contDiff.contDiffAt.comp (Φ ζ) hK
  have hΦR : ContDiffAt ℝ 2 Φ ζ := hΦ.restrict_scalars ℝ
  have hg_ev : ∀ᶠ u in nhds ζ, DifferentiableAt ℝ g (Φ u) :=
    hΦR.continuousAt.eventually
      ((hg.eventually (by simp : (2 : ℕ∞ω) ≠ ∞)).mono fun y hy ↦ hy.differentiableAt (by simp))
  have hΦ_ev : ∀ᶠ u in nhds ζ, DifferentiableAt ℂ Φ u :=
    (hΦ.eventually (by simp : (2 : ℕ∞ω) ≠ ∞)).mono fun u hu ↦ hu.differentiableAt (by simp)
  have hDΦ_C : DifferentiableAt ℂ (fderiv ℂ Φ) ζ :=
    (hΦ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  ext a b; rw [complexHessian_apply]
  have hev : (fun u ↦ TauCeti.wirtDelBar (fun v ↦ ((K ∘ Φ) v : ℂ)) u b) =ᶠ[nhds ζ]
      fun u ↦ ∑ j : Fin n,
        star (fderiv ℂ Φ u (TauCeti.stdReVec b) j) * TauCeti.wirtDelBar g (Φ u) j := by
    filter_upwards [hg_ev, hΦ_ev] with u hgu hΦu; exact wirtDelBar_comp_holo hgu hΦu b
  rw [TauCeti.wirtDel_congr_of_eventuallyEq hev a]
  have hJ_holo (j : Fin n) :
      DifferentiableAt ℂ (fun u ↦ fderiv ℂ Φ u (TauCeti.stdReVec b) j) ζ := by
    change DifferentiableAt ℂ
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) j) ∘
        fun u ↦ fderiv ℂ Φ u (TauCeti.stdReVec b)) ζ
    exact (ContinuousLinearMap.proj j).differentiableAt.comp ζ
      (hDΦ_C.clm_apply (differentiableAt_const (TauCeti.stdReVec b)))
  have hJ_diff (j : Fin n) :
      DifferentiableAt ℝ (fun u ↦ star (fderiv ℂ Φ u (TauCeti.stdReVec b) j)) ζ :=
    Complex.conjCLE.differentiableAt.comp ζ ((hJ_holo j).restrictScalars ℝ)
  have hw_diff (j : Fin n) : DifferentiableAt ℝ (fun y ↦ TauCeti.wirtDelBar g y j) (Φ ζ) := by
    have hg1 : ContDiffAt ℝ ((1 : ℕ∞ω) + 1) g (Φ ζ) := hg
    exact (TauCeti.contDiffAt_wirtDelBar hg1 j).differentiableAt one_ne_zero
  have hwΦ_diff (j : Fin n) : DifferentiableAt ℝ (fun u ↦ TauCeti.wirtDelBar g (Φ u) j) ζ :=
    (hw_diff j).comp ζ (hΦR.differentiableAt (by simp))
  rw [TauCeti.wirtDel_sum Finset.univ (fun j _ ↦ (hJ_diff j).fun_mul (hwΦ_diff j)) a]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply, J, Matrix.of_apply,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [TauCeti.wirtDel_mul (hJ_diff j) (hwΦ_diff j) a,
    wirtDel_star_of_differentiableAt_complex (hJ_holo j) a, zero_mul, zero_add]
  have hcomp_j : TauCeti.wirtDel (fun u ↦ TauCeti.wirtDelBar g (Φ u) j) ζ a =
      ∑ i : Fin n, fderiv ℂ Φ ζ (TauCeti.stdReVec a) i *
        TauCeti.wirtDel (fun y ↦ TauCeti.wirtDelBar g y j) (Φ ζ) i :=
    wirtDel_comp_holo (hw_diff j) (hΦ.differentiableAt (by simp)) a
  rw [hcomp_j, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [complexHessian_apply]; ring

private lemma wirtDelBar_ofReal_log {n : ℕ} {g : (Fin n → ℂ) → ℝ} {z : Fin n → ℂ}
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

/-- **Pluriharmonicity of `c * log ‖h u‖`**: for any `C²` holomorphic function `h` on `ℂⁿ` that is
nonzero at `w`, `complexHessian (fun u ↦ c * Real.log ‖h u‖) w = 0`. -/
theorem complexHessian_const_mul_log_norm_eq_zero {n : ℕ} {h : (Fin n → ℂ) → ℂ} {w : Fin n → ℂ}
    (hh : ContDiffAt ℂ 2 h w) (hw : h w ≠ 0) (c : ℝ) :
    complexHessian (fun u ↦ c * Real.log ‖h u‖) w = 0 := by
  have hh_diff_ev : ∀ᶠ u in nhds w, DifferentiableAt ℂ h u :=
    (hh.eventually (by simp : (2 : ℕ∞ω) ≠ ∞)).mono fun u hu ↦ hu.differentiableAt (by simp)
  have hh_ne_ev : ∀ᶠ u in nhds w, h u ≠ 0 := hh.continuousAt.eventually_ne hw
  have hrewrite : (fun u ↦ c * Real.log ‖h u‖) =ᶠ[nhds w]
      fun u ↦ (c * 2⁻¹) * Real.log (Complex.normSq (h u)) := by
    filter_upwards [hh_ne_ev] with u _
    rw [Complex.normSq_eq_norm_sq, Real.log_pow]; push_cast; ring
  rw [complexHessian_congr_of_eventuallyEq hrewrite]
  ext i j; rw [complexHessian_apply, Matrix.zero_apply]
  have hdelbar : (fun u ↦ TauCeti.wirtDelBar
      (fun v ↦ (((c * 2⁻¹) * Real.log (Complex.normSq (h v)) : ℝ) : ℂ)) u j) =ᶠ[nhds w]
      fun u ↦ ((c * 2⁻¹ : ℝ) : ℂ) * star ((h u)⁻¹ * fderiv ℂ h u (TauCeti.stdReVec j)) := by
    filter_upwards [hh_diff_ev, hh_ne_ev] with u hhu hne
    have hhuR : DifferentiableAt ℝ h u := hhu.restrictScalars ℝ
    have hconjR : DifferentiableAt ℝ (fun v ↦ star (h v)) u :=
      Complex.conjCLE.differentiableAt.comp u hhuR
    have hnsq_eq : (fun v ↦ (Complex.normSq (h v) : ℂ)) = fun v ↦ h v * star (h v) :=
      funext fun v ↦ (Complex.mul_conj (h v)).symm
    have hnsqR : DifferentiableAt ℝ (fun v ↦ Complex.normSq (h v)) u := by
      have hre : (fun v ↦ Complex.normSq (h v)) = Complex.reCLM ∘ fun v ↦ h v * star (h v) :=
        funext fun v ↦ by simpa using congrArg Complex.re (Complex.mul_conj (h v)).symm
      rw [hre]; exact Complex.reCLM.differentiableAt.comp u (hhuR.fun_mul hconjR)
    have hpos : 0 < Complex.normSq (h u) := Complex.normSq_pos.mpr hne
    have hlogR : DifferentiableAt ℝ (fun v ↦ (Real.log (Complex.normSq (h v)) : ℂ)) u := by
      change DifferentiableAt ℝ (Complex.ofRealCLM ∘ fun v ↦ Real.log (Complex.normSq (h v))) u
      exact Complex.ofRealCLM.differentiableAt.comp u (hnsqR.log hpos.ne')
    have hsmul_fun : (fun v ↦ (((c * 2⁻¹) * Real.log (Complex.normSq (h v)) : ℝ) : ℂ)) =
        fun v ↦ ((c * 2⁻¹ : ℝ) : ℂ) • (Real.log (Complex.normSq (h v)) : ℂ) := by ext v; simp
    have hnorm_c : (Complex.normSq (h u) : ℂ) = h u * star (h u) := (Complex.mul_conj (h u)).symm
    rw [hsmul_fun, TauCeti.wirtDelBar_const_smul ((c * 2⁻¹ : ℝ) : ℂ) hlogR j,
      wirtDelBar_ofReal_log hnsqR hpos j, hnsq_eq, TauCeti.wirtDelBar_mul hhuR hconjR j,
      wirtDelBar_of_differentiableAt_complex hhu j,
      wirtDelBar_star_of_differentiableAt_complex hhu j, hnorm_c]
    simp only [smul_eq_mul, zero_mul, zero_add, star_mul', star_inv₀]
    congr 1
    rw [mul_inv, mul_comm (h u)⁻¹, mul_assoc, inv_mul_cancel_left₀ hne, mul_comm]
  rw [TauCeti.wirtDel_congr_of_eventuallyEq hdelbar i]
  have hDh : DifferentiableAt ℂ (fun u ↦ fderiv ℂ h u (TauCeti.stdReVec j)) w :=
    ((hh.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).clm_apply
      (differentiableAt_const (TauCeti.stdReVec j))
  have hquot_holo : DifferentiableAt ℂ (fun u ↦ (h u)⁻¹ * fderiv ℂ h u (TauCeti.stdReVec j)) w :=
    ((hh.differentiableAt (by simp)).inv hw).mul hDh
  have hstar_diff : DifferentiableAt ℝ
      (fun u ↦ star ((h u)⁻¹ * fderiv ℂ h u (TauCeti.stdReVec j))) w :=
    Complex.conjCLE.differentiableAt.comp w (hquot_holo.restrictScalars ℝ)
  rw [show (fun u ↦ ((c * 2⁻¹ : ℝ) : ℂ) * star ((h u)⁻¹ * fderiv ℂ h u (TauCeti.stdReVec j))) =
      fun u ↦ ((c * 2⁻¹ : ℝ) : ℂ) • star ((h u)⁻¹ * fderiv ℂ h u (TauCeti.stdReVec j)) from rfl,
    TauCeti.wirtDel_const_smul _ hstar_diff i,
    wirtDel_star_of_differentiableAt_complex hquot_holo i, smul_zero]

end WirtingerComplexHessian

/-! ### 4. Affine Gradient, Tangent Pullback `g_ind`, and Monge–Ampère Density `η` -/

section MongeAmpereDensity

/-- The `i`-th component `∂Q_ψ^{aff}/∂w_i = 5 w_i⁴ - 5 ψ ∏_{j ≠ i} w_j` of the complex gradient of
`dworkAffinePoly ψ` at `w : Fin 4 → ℂ`. -/
noncomputable def dworkAffineGrad (ψ : ℂ) (w : Fin 4 → ℂ) (i : Fin 4) : ℂ :=
  5 * w i ^ 4 - 5 * ψ * ∏ j ∈ Finset.univ.erase i, w j

/-- Definitional unfolding of `dworkAffineGrad`. -/
theorem dworkAffineGrad_def (ψ : ℂ) (w : Fin 4 → ℂ) (i : Fin 4) :
    dworkAffineGrad ψ w i = 5 * w i ^ 4 - 5 * ψ * ∏ j ∈ Finset.univ.erase i, w j := rfl

@[simp, grind =] theorem pderiv_dworkAffinePoly (ψ : ℂ) (i : Fin 4) :
    MvPolynomial.pderiv i (dworkAffinePoly ψ) =
      5 * MvPolynomial.X i ^ 4 -
        MvPolynomial.C (5 * ψ) * ∏ j ∈ Finset.univ.erase i, MvPolynomial.X j := by
  rw [dworkAffinePoly_def, ← fermatQuinticChartPoly_def, map_sub,
    pderiv_fermatQuinticChartPoly ℂ i, Derivation.leibniz, MvPolynomial.pderiv_C,
    pderiv_prod_univ_X i]; simp

/-- Identification of `dworkAffineGrad ψ w i` with polynomial evaluation of
`pderiv i (dworkAffinePoly ψ)`. -/
theorem dworkAffineGrad_eq_aeval_pderiv (ψ : ℂ) (w : Fin 4 → ℂ) (i : Fin 4) :
    dworkAffineGrad ψ w i = MvPolynomial.aeval w (MvPolynomial.pderiv i (dworkAffinePoly ψ)) := by
  rw [pderiv_dworkAffinePoly, dworkAffineGrad_def]; simp

@[simp, grind =] theorem dworkAffineGrad_zero_apply (w : Fin 4 → ℂ) (i : Fin 4) :
    dworkAffineGrad 0 w i = 5 * w i ^ 4 := by rw [dworkAffineGrad_def]; simp

/-- At any smooth parameter `ψ ^ 5 ≠ 1` and affine quintic point `w`, at least one component of
`dworkAffineGrad ψ w` is nonzero. -/
theorem exists_dworkAffineGrad_ne_zero {ψ : ℂ} (hψ : ψ ^ 5 ≠ 1) {w : Fin 4 → ℂ}
    (hw : MvPolynomial.aeval w (dworkAffinePoly ψ) = 0) :
    ∃ δ : Fin 4, dworkAffineGrad ψ w δ ≠ 0 := by
  have hw_eval : MvPolynomial.eval w (TauCeti.dehomogenize 0 (dworkQuinticPoly ψ)) = 0 := by
    rwa [dehomogenize_dworkQuinticPoly, ← MvPolynomial.aeval_eq_eval]
  have hex : ∃ l : Fin 5,
      MvPolynomial.eval ((0 : Fin 5).insertNth 1 w)
        (MvPolynomial.pderiv l (dworkQuinticPoly ψ)) ≠ 0 := by
    by_contra hall; push Not at hall; apply hψ
    refine (exists_nonzero_critical_dworkQuinticPoly_iff ψ).mp
      ⟨(0 : Fin 5).insertNth 1 w, Fin.insertNth_one_ne_zero 0 w, fun l ↦ ?_⟩
    rw [MvPolynomial.aeval_eq_eval]; exact hall l
  obtain ⟨δ, hδ⟩ :=
    (TauCeti.exists_eval_pderiv_ne_zero_iff_dehomogenize 0
      (isHomogeneous_dworkQuinticPoly ψ) w hw_eval).mp hex
  refine ⟨δ, ?_⟩
  rwa [dworkAffineGrad_eq_aeval_pderiv, MvPolynomial.aeval_eq_eval,
    ← dehomogenize_dworkQuinticPoly 0 ψ]

/-- At any smooth parameter `ψ ^ 5 ≠ 1` and affine quintic point `w`, there exists a dependent
affine coordinate `δ : Fin 4` of maximal gradient modulus with `dworkAffineGrad ψ w δ ≠ 0`. -/
theorem exists_dominant_dworkAffineGrad {ψ : ℂ} (hψ : ψ ^ 5 ≠ 1) {w : Fin 4 → ℂ}
    (hw : MvPolynomial.aeval w (dworkAffinePoly ψ) = 0) :
    ∃ δ : Fin 4, dworkAffineGrad ψ w δ ≠ 0 ∧
      ∀ j : Fin 4, ‖dworkAffineGrad ψ w j‖ ≤ ‖dworkAffineGrad ψ w δ‖ := by
  obtain ⟨δ₀, hδ₀⟩ := exists_dworkAffineGrad_ne_zero hψ hw
  obtain ⟨δ, -, hmax⟩ :=
    Finset.exists_max_image Finset.univ (fun j : Fin 4 ↦ ‖dworkAffineGrad ψ w j‖)
      Finset.univ_nonempty
  refine ⟨δ, fun h0 ↦ hδ₀ ?_, fun j ↦ hmax j (Finset.mem_univ j)⟩
  exact norm_le_zero_iff.mp (by simpa [h0] using hmax δ₀ (Finset.mem_univ δ₀))

/-- The `4 × 3` holomorphic tangent-space Jacobian matrix `J_{g, δ}` eliminating dependent affine
coordinate `δ : Fin 4`. -/
noncomputable def tangentJacobian (g : Fin 4 → ℂ) (δ : Fin 4) : Matrix (Fin 4) (Fin 3) ℂ :=
  Matrix.of fun i a ↦
    Fin.insertNth (α := fun _ ↦ ℂ) δ (-g (δ.succAbove a) / g δ) (Pi.single a (1 : ℂ)) i

/-- Definitional unfolding of `tangentJacobian`. -/
theorem tangentJacobian_def (g : Fin 4 → ℂ) (δ : Fin 4) :
    tangentJacobian g δ =
      Matrix.of fun i a ↦
        Fin.insertNth (α := fun _ ↦ ℂ) δ (-g (δ.succAbove a) / g δ) (Pi.single a (1 : ℂ)) i := rfl

@[simp, grind =] theorem tangentJacobian_apply (g : Fin 4 → ℂ) (δ : Fin 4) (i : Fin 4)
    (a : Fin 3) :
    tangentJacobian g δ i a =
      Fin.insertNth (α := fun _ ↦ ℂ) δ (-g (δ.succAbove a) / g δ) (Pi.single a (1 : ℂ)) i := rfl

@[simp, grind =] theorem tangentJacobian_mulVec_succAbove (g : Fin 4 → ℂ) (δ : Fin 4)
    (v : Fin 3 → ℂ) (a : Fin 3) :
    (tangentJacobian g δ).mulVec v (δ.succAbove a) = v a := by
  simp only [Matrix.mulVec, dotProduct, tangentJacobian_apply, Fin.insertNth_apply_succAbove]
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hba; simp [Pi.single_eq_of_ne (Ne.symm hba)]
  · intro ha; exact absurd (Finset.mem_univ a) ha

@[simp, grind =] theorem tangentJacobian_mulVec_self (g : Fin 4 → ℂ) (δ : Fin 4) (v : Fin 3 → ℂ) :
    (tangentJacobian g δ).mulVec v δ = -(∑ a : Fin 3, g (δ.succAbove a) * v a) / g δ := by
  simp only [Matrix.mulVec, dotProduct, tangentJacobian_apply, Fin.insertNth_apply_same]
  rw [← Finset.sum_neg_distrib, Finset.sum_div]
  exact Finset.sum_congr rfl fun a _ ↦ by ring

/-- `tangentJacobian g δ` has injective linear action `(tangentJacobian g δ).mulVec` on `ℂ³`. -/
theorem tangentJacobian_mulVec_injective (g : Fin 4 → ℂ) (δ : Fin 4) :
    Function.Injective (tangentJacobian g δ).mulVec := fun v₁ v₂ hv ↦
  funext fun a ↦ by simpa only [tangentJacobian_mulVec_succAbove] using congr_fun hv (δ.succAbove a)

/-- Whenever `g δ ≠ 0`, the columns of `tangentJacobian g δ` span the complex tangent hyperplane
`{u : Fin 4 → ℂ | ∑ i : Fin 4, g i * u i = 0}`. -/
theorem mem_range_tangentJacobian_mulVec_iff {g : Fin 4 → ℂ} {δ : Fin 4} (hg : g δ ≠ 0)
    (u : Fin 4 → ℂ) :
    u ∈ Set.range (tangentJacobian g δ).mulVec ↔ ∑ i : Fin 4, g i * u i = 0 := by
  constructor
  · rintro ⟨v, rfl⟩
    rw [Fin.sum_univ_succAbove _ δ, tangentJacobian_mulVec_self]
    simp only [tangentJacobian_mulVec_succAbove]; rw [mul_div_cancel₀ _ hg, neg_add_cancel]
  · intro hu
    refine ⟨fun a ↦ u (δ.succAbove a), funext fun i ↦ Fin.succAboveCases δ ?_ (fun a ↦ ?_) i⟩
    · rw [tangentJacobian_mulVec_self]
      rw [Fin.sum_univ_succAbove _ δ] at hu
      rw [← eq_neg_of_add_eq_zero_left hu, mul_div_cancel_left₀ _ hg]
    · simp

/-- The `3 × 3` induced tangent metric `g_{ind} = Jᵀ H J̄` pulled back from an ambient `4 × 4`
matrix `H` along `tangentJacobian g δ`. -/
noncomputable def inducedMetric (H : Matrix (Fin 4) (Fin 4) ℂ) (g : Fin 4 → ℂ) (δ : Fin 4) :
    Matrix (Fin 3) (Fin 3) ℂ :=
  (tangentJacobian g δ)ᵀ * H * (tangentJacobian g δ).map star

/-- Definitional unfolding of `inducedMetric`. -/
theorem inducedMetric_def (H : Matrix (Fin 4) (Fin 4) ℂ) (g : Fin 4 → ℂ) (δ : Fin 4) :
    inducedMetric H g δ = (tangentJacobian g δ)ᵀ * H * (tangentJacobian g δ).map star := rfl

private lemma inducedMetric_eq_conjTranspose_mul_mul (H : Matrix (Fin 4) (Fin 4) ℂ)
    (g : Fin 4 → ℂ) (δ : Fin 4) :
    inducedMetric H g δ =
      ((tangentJacobian g δ).map star)ᴴ * H * (tangentJacobian g δ).map star := by
  rw [inducedMetric_def]; congr 2; ext a i; simp [Matrix.conjTranspose_apply]

/-- If `H` is Hermitian, then `inducedMetric H g δ` is Hermitian. -/
theorem inducedMetric_isHermitian {H : Matrix (Fin 4) (Fin 4) ℂ} (hH : H.IsHermitian)
    (g : Fin 4 → ℂ) (δ : Fin 4) : (inducedMetric H g δ).IsHermitian := by
  rw [inducedMetric_eq_conjTranspose_mul_mul]
  exact Matrix.isHermitian_conjTranspose_mul_mul _ hH

/-- If `H` is Hermitian positive definite, then `inducedMetric H g δ` is Hermitian positive
definite. -/
theorem inducedMetric_posDef {H : Matrix (Fin 4) (Fin 4) ℂ} (hH : H.PosDef)
    (g : Fin 4 → ℂ) (δ : Fin 4) : (inducedMetric H g δ).PosDef := by
  rw [inducedMetric_eq_conjTranspose_mul_mul]
  refine hH.conjTranspose_mul_mul_same fun v₁ v₂ hv ↦ funext fun a ↦ ?_
  have ha := congr_fun hv (δ.succAbove a)
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, tangentJacobian_apply,
    Fin.insertNth_apply_succAbove] at ha
  have heval (v : Fin 3 → ℂ) :
      (∑ b : Fin 3, star (Pi.single (M := fun _ : Fin 3 ↦ ℂ) b 1 a) * v b) = v a := by
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hba; simp [Pi.single_eq_of_ne (Ne.symm hba)]
    · intro ha'; exact absurd (Finset.mem_univ a) ha'
  rwa [heval v₁, heval v₂] at ha

/-- The local Monge–Ampère scalar density `η(H, ψ, w, δ) = Re(det g_{ind}) · ‖∂Q_ψ^{aff}/∂w_δ‖²`
associated to an ambient `4 × 4` matrix `H` at `w : Fin 4 → ℂ` eliminating coordinate `δ`. -/
noncomputable def mongeAmpereEta (H : Matrix (Fin 4) (Fin 4) ℂ) (ψ : ℂ) (w : Fin 4 → ℂ)
    (δ : Fin 4) : ℝ :=
  (inducedMetric H (dworkAffineGrad ψ w) δ).det.re * ‖dworkAffineGrad ψ w δ‖ ^ 2

/-- Definitional unfolding of `mongeAmpereEta`. -/
theorem mongeAmpereEta_def (H : Matrix (Fin 4) (Fin 4) ℂ) (ψ : ℂ) (w : Fin 4 → ℂ) (δ : Fin 4) :
    mongeAmpereEta H ψ w δ =
      (inducedMetric H (dworkAffineGrad ψ w) δ).det.re * ‖dworkAffineGrad ψ w δ‖ ^ 2 := rfl

/-- The potential-derived Monge–Ampère scalar density
`η_K(ψ, w, δ) = mongeAmpereEta (complexHessian K w) ψ w δ` for a real Kähler potential `K`. -/
noncomputable def potentialEta (K : (Fin 4 → ℂ) → ℝ) (ψ : ℂ) (w : Fin 4 → ℂ) (δ : Fin 4) : ℝ :=
  mongeAmpereEta (complexHessian K w) ψ w δ

/-- Definitional unfolding of `potentialEta`. -/
theorem potentialEta_def (K : (Fin 4 → ℂ) → ℝ) (ψ : ℂ) (w : Fin 4 → ℂ) (δ : Fin 4) :
    potentialEta K ψ w δ = mongeAmpereEta (complexHessian K w) ψ w δ := rfl

/-- Strict positivity `0 < mongeAmpereEta H ψ w δ` whenever `H` is positive definite and
`dworkAffineGrad ψ w δ ≠ 0`. -/
theorem mongeAmpereEta_pos {H : Matrix (Fin 4) (Fin 4) ℂ} (hH : H.PosDef) {ψ : ℂ}
    {w : Fin 4 → ℂ} {δ : Fin 4} (hg : dworkAffineGrad ψ w δ ≠ 0) :
    0 < mongeAmpereEta H ψ w δ := by
  rw [mongeAmpereEta_def]
  exact mul_pos (RCLike.pos_iff.mp (inducedMetric_posDef hH (dworkAffineGrad ψ w) δ).det_pos).1
    (sq_pos_of_pos (norm_pos_iff.mpr hg))

/-- Strict positivity `0 < potentialEta K ψ w δ` whenever `complexHessian K w` is positive definite
and `dworkAffineGrad ψ w δ ≠ 0`. -/
theorem potentialEta_pos {K : (Fin 4 → ℂ) → ℝ} {ψ : ℂ} {w : Fin 4 → ℂ} {δ : Fin 4}
    (hH : (complexHessian K w).PosDef) (hg : dworkAffineGrad ψ w δ ≠ 0) :
    0 < potentialEta K ψ w δ :=
  mongeAmpereEta_pos hH hg

private lemma tangentJacobian_eq_ite (g : Fin 4 → ℂ) (δ i : Fin 4) (b : Fin 3) :
    tangentJacobian g δ i b =
      if i = δ then -g (δ.succAbove b) / g δ
      else if i = δ.succAbove b then 1 else 0 := by
  refine Fin.succAboveCases δ ?_ (fun c ↦ ?_) i
  · simp
  · simp [Fin.succAbove_right_injective.eq_iff, Pi.single_apply, eq_comm]

private lemma succAbove_fin4_table :
    ((0 : Fin 4).succAbove 0 = 1 ∧ (0 : Fin 4).succAbove 1 = 2 ∧ (0 : Fin 4).succAbove 2 = 3) ∧
      ((1 : Fin 4).succAbove 0 = 0 ∧ (1 : Fin 4).succAbove 1 = 2 ∧
        (1 : Fin 4).succAbove 2 = 3) ∧
      ((2 : Fin 4).succAbove 0 = 0 ∧ (2 : Fin 4).succAbove 1 = 1 ∧
        (2 : Fin 4).succAbove 2 = 3) ∧
      ((3 : Fin 4).succAbove 0 = 0 ∧ (3 : Fin 4).succAbove 1 = 1 ∧
        (3 : Fin 4).succAbove 2 = 2) := by
  decide

private lemma tangentJacobian_transition {g : Fin 4 → ℂ} {δ₁ δ₂ : Fin 4}
    (hg₁ : g δ₁ ≠ 0) (hg₂ : g δ₂ ≠ 0) :
    let C : Matrix (Fin 3) (Fin 3) ℂ :=
      Matrix.of fun a b ↦ tangentJacobian g δ₁ (δ₂.succAbove a) b
    tangentJacobian g δ₁ = tangentJacobian g δ₂ * C ∧ (C.det * g δ₁) ^ 2 = g δ₂ ^ 2 := by
  intro C; refine ⟨?_, ?_⟩
  · have hcol (b : Fin 3) :
        (fun i ↦ tangentJacobian g δ₁ i b) = (tangentJacobian g δ₂).mulVec (fun a ↦ C a b) := by
      let u : Fin 4 → ℂ := (tangentJacobian g δ₁).mulVec (Pi.single b 1)
      have hu_eq (i : Fin 4) : u i = tangentJacobian g δ₁ i b := by
        simp only [u, Matrix.mulVec, dotProduct]; rw [Finset.sum_eq_single b]
        · simp
        · intro c _ hcb; simp [Pi.single_eq_of_ne hcb]
        · intro hb; exact absurd (Finset.mem_univ b) hb
      have hu_mem : u ∈ Set.range (tangentJacobian g δ₂).mulVec := by
        rw [mem_range_tangentJacobian_mulVec_iff hg₂, ← mem_range_tangentJacobian_mulVec_iff hg₁]
        exact ⟨Pi.single b 1, rfl⟩
      obtain ⟨v, hv⟩ := hu_mem
      have hv_eq : v = fun a ↦ C a b := funext fun a ↦ by
        have ha := congr_fun hv (δ₂.succAbove a)
        rwa [tangentJacobian_mulVec_succAbove, hu_eq] at ha
      ext i; rw [← hu_eq i, ← hv, hv_eq]
    ext i b; simpa only [Matrix.mul_apply, Matrix.mulVec, dotProduct] using congr_fun (hcol b) i
  · obtain rfl | hne := eq_or_ne δ₁ δ₂
    · have hC1 : C = 1 := by
        ext a b; simp [C, tangentJacobian_apply, Pi.single_apply, Matrix.one_apply]
      rw [hC1, Matrix.det_one, one_mul]
    · obtain ⟨⟨s00, s01, s02⟩, ⟨s10, s11, s12⟩, ⟨s20, s21, s22⟩, ⟨s30, s31, s32⟩⟩ :=
        succAbove_fin4_table
      have h₁ : δ₁ = 0 ∨ δ₁ = 1 ∨ δ₁ = 2 ∨ δ₁ = 3 := by omega
      have h₂ : δ₂ = 0 ∨ δ₂ = 1 ∨ δ₂ = 2 ∨ δ₂ = 3 := by omega
      rcases h₁ with rfl | rfl | rfl | rfl <;> rcases h₂ with rfl | rfl | rfl | rfl <;>
        first
        | exact absurd rfl hne
        | (simp only [C, Matrix.det_fin_three, Matrix.of_apply, tangentJacobian_eq_ite,
              s00, s01, s02, s10, s11, s12, s20, s21, s22, s30, s31, s32, Fin.reduceEq,
              ↓reduceIte]; field_simp [hg₁]; ring)

/-- **Chart-elimination independence of `mongeAmpereEta`**: at any point `w` where two gradient
components `δ₁, δ₂` are both nonzero, eliminating `δ₁` or `δ₂` produces the exact same scalar
density `mongeAmpereEta H ψ w δ₁ = mongeAmpereEta H ψ w δ₂`. -/
theorem mongeAmpereEta_eq_of_ne_zero (H : Matrix (Fin 4) (Fin 4) ℂ) {ψ : ℂ} {w : Fin 4 → ℂ}
    {δ₁ δ₂ : Fin 4} (hg₁ : dworkAffineGrad ψ w δ₁ ≠ 0) (hg₂ : dworkAffineGrad ψ w δ₂ ≠ 0) :
    mongeAmpereEta H ψ w δ₁ = mongeAmpereEta H ψ w δ₂ := by
  set g := dworkAffineGrad ψ w
  obtain ⟨hJ, hdet_sq⟩ := tangentJacobian_transition (g := g) hg₁ hg₂
  set C : Matrix (Fin 3) (Fin 3) ℂ :=
    Matrix.of fun a b ↦ tangentJacobian g δ₁ (δ₂.succAbove a) b
  have hmap_mul : (tangentJacobian g δ₂ * C).map star =
      (tangentJacobian g δ₂).map star * C.map star := by
    ext i b; simp [Matrix.mul_apply]
  have hind : inducedMetric H g δ₁ = Cᵀ * inducedMetric H g δ₂ * C.map star := by
    rw [inducedMetric_def, inducedMetric_def, hJ, Matrix.transpose_mul, hmap_mul]
    simp only [Matrix.mul_assoc]
  have hstar_det : (C.map star).det = star C.det := by
    simpa only [RCLike.star_def, RingHom.mapMatrix_apply] using
      (RingHom.map_det (starRingEnd ℂ) C).symm
  have hdet : (inducedMetric H g δ₁).det =
      ((‖C.det‖ ^ 2 : ℝ) : ℂ) * (inducedMetric H g δ₂).det := by
    rw [hind, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hstar_det]
    have hnorm : C.det * star C.det = ((‖C.det‖ ^ 2 : ℝ) : ℂ) := by
      rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    calc C.det * (inducedMetric H g δ₂).det * star C.det
        = (C.det * star C.det) * (inducedMetric H g δ₂).det := by ring
      _ = ((‖C.det‖ ^ 2 : ℝ) : ℂ) * (inducedMetric H g δ₂).det := by rw [hnorm]
  have hre : (inducedMetric H g δ₁).det.re = ‖C.det‖ ^ 2 * (inducedMetric H g δ₂).det.re := by
    rw [hdet, Complex.re_ofReal_mul]
  have hnorm_sq : ‖C.det‖ ^ 2 * ‖g δ₁‖ ^ 2 = ‖g δ₂‖ ^ 2 := by
    simpa only [norm_pow, norm_mul, mul_pow] using congrArg norm hdet_sq
  rw [mongeAmpereEta_def, mongeAmpereEta_def]
  change (inducedMetric H g δ₁).det.re * ‖g δ₁‖ ^ 2 = (inducedMetric H g δ₂).det.re * ‖g δ₂‖ ^ 2
  rw [hre]
  calc ‖C.det‖ ^ 2 * (inducedMetric H g δ₂).det.re * ‖g δ₁‖ ^ 2
      = (inducedMetric H g δ₂).det.re * (‖C.det‖ ^ 2 * ‖g δ₁‖ ^ 2) := by ring
    _ = (inducedMetric H g δ₂).det.re * ‖g δ₂‖ ^ 2 := by rw [hnorm_sq]

/-- Chart-elimination independence of `potentialEta` across any two nonzero gradient coordinates. -/
theorem potentialEta_eq_of_ne_zero (K : (Fin 4 → ℂ) → ℝ) {ψ : ℂ} {w : Fin 4 → ℂ}
    {δ₁ δ₂ : Fin 4} (hg₁ : dworkAffineGrad ψ w δ₁ ≠ 0) (hg₂ : dworkAffineGrad ψ w δ₂ ≠ 0) :
    potentialEta K ψ w δ₁ = potentialEta K ψ w δ₂ :=
  mongeAmpereEta_eq_of_ne_zero (complexHessian K w) hg₁ hg₂

/-- First explicit smooth affine point `(-1, 0, 0, 0)` on the Fermat quintic (`ψ = 0`). -/
def fermatPointA : Fin 4 → ℂ := ![-1, 0, 0, 0]

/-- Definitional unfolding of `fermatPointA`. -/
theorem fermatPointA_def : fermatPointA = ![-1, 0, 0, 0] := rfl

/-- Second explicit smooth affine point `(-1, 1, -1, 0)` on the Fermat quintic (`ψ = 0`). -/
def fermatPointB : Fin 4 → ℂ := ![-1, 1, -1, 0]

/-- Definitional unfolding of `fermatPointB`. -/
theorem fermatPointB_def : fermatPointB = ![-1, 1, -1, 0] := rfl

/-- `fermatPointA` lies on the affine Fermat quintic `dworkAffinePoly 0 = 0`. -/
theorem aeval_fermatPointA_dworkAffinePoly_zero :
    MvPolynomial.aeval fermatPointA (dworkAffinePoly 0) = 0 := by
  rw [dworkAffinePoly_zero, fermatQuinticChartPoly_eq]; simp [fermatPointA_def]; norm_num

/-- `fermatPointB` lies on the affine Fermat quintic `dworkAffinePoly 0 = 0`. -/
theorem aeval_fermatPointB_dworkAffinePoly_zero :
    MvPolynomial.aeval fermatPointB (dworkAffinePoly 0) = 0 := by
  rw [dworkAffinePoly_zero, fermatQuinticChartPoly_eq]; simp [fermatPointB_def]; norm_num

/-- At `fermatPointA`, the `0`-th affine gradient component equals `5`. -/
theorem dworkAffineGrad_zero_fermatPointA_zero :
    dworkAffineGrad 0 fermatPointA 0 = 5 := by
  rw [dworkAffineGrad_zero_apply, fermatPointA_def]; norm_num

/-- At `fermatPointB`, the `0`-th affine gradient component equals `5`. -/
theorem dworkAffineGrad_zero_fermatPointB_zero :
    dworkAffineGrad 0 fermatPointB 0 = 5 := by
  rw [dworkAffineGrad_zero_apply, fermatPointB_def]; norm_num

/-- The two explicit Fermat quintic points `fermatPointA` and `fermatPointB` are distinct. -/
theorem fermatPointA_ne_fermatPointB : fermatPointA ≠ fermatPointB := by
  intro h; have h1 := congr_fun h 1; norm_num [fermatPointA_def, fermatPointB_def] at h1

end MongeAmpereDensity

end Papers.arxiv_2610_35920
