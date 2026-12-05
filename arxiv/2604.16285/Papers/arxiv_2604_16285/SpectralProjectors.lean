module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter T. J. Bradshaw, Marcus Gouveia, Jonte
   R. Hance, "How to unitarily map between any two pure states with a single closed-form
   exponential", arXiv:2604.16285 (v1), https://arxiv.org/abs/2604.16285. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.RankOneUnitaryGenerator.SpectralProjectors
public import Papers.arxiv_2604_16285.Annihilating
public import Papers.arxiv_2604_16285.Defs

import Mathlib.Analysis.InnerProductSpace.Basic
import Papers.arxiv_2604_16285.Generators

/-!
# Spectral Projectors for `t(a; b)`

Formalizes the Lagrange spectral projection operators `Π₀, Π₁, Π₂` (Case i: `H ≠ 0`) and
`Π'₀, Π'₁` (Case ii: `H = 0, t(a; b) ≠ 0`), their resolutions of the identity, mutual
orthogonality, idempotence, eigenspace actions, Hermiticity, and explicit actions on `a` and `b`,
recalling the canonical `PaperLib` projector theorems.

## Main results

- Case i (`H ≠ 0`): `projZero_add_projOne_add_projTwo`, `projZero_comp_projOne`,
  `projOne_comp_projZero`, `projZero_comp_projTwo`, `projTwo_comp_projZero`,
  `projOne_comp_projTwo`, `projTwo_comp_projOne`, `projZero_comp_projZero`,
  `projOne_comp_projOne`, `projTwo_comp_projTwo`, `unitaryGenerator_comp_projZero`,
  `unitaryGenerator_comp_projOne`, `unitaryGenerator_comp_projTwo`, `projZero_hermitian`,
  `projOne_hermitian`, `projTwo_hermitian`, `projZero_apply_left`, `projZero_apply_right`,
  `projOne_apply_left`, `projTwo_apply_left`.
- Case ii (`H = 0, t(a; b) ≠ 0`): `edgeProjZero_add_edgeProjOne`,
  `edgeProjZero_comp_edgeProjOne`, `edgeProjOne_comp_edgeProjZero`,
  `edgeProjZero_comp_edgeProjZero`, `edgeProjOne_comp_edgeProjOne`,
  `unitaryGenerator_comp_edgeProjZero`, `unitaryGenerator_comp_edgeProjOne`,
  `edgeProjZero_hermitian`, `edgeProjOne_hermitian`, `edgeProjZero_apply_left`,
  `edgeProjOne_apply_left`.

## Source correspondence

Formalizes Section 4 (`main.tex`, lines 138–149 and 157–168,
equations (14a)–(15) and (17a)–(18)) without requiring `[CompleteSpace H]`.
-/

public section

namespace Papers.arxiv_2604_16285

open InnerProductSpace Polynomial
open scoped ComplexConjugate

section CaseOneProjectors

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private lemma inner_self_eq_norm_sq (x : H) :
    ⟪x, x⟫_ℂ = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
  simp

/-- Resolution of the identity `Π₀ + Π₁ + Π₂ = I` in Case i (`H ≠ 0`). -/
theorem projZero_add_projOne_add_projTwo {a b : H} (hH : bigInner a b ≠ 0) :
    projZero a b + projOne a b + projTwo a b = ContinuousLinearMap.id ℂ H :=
  InnerProductSpace.projZero_add_projOne_add_projTwo hH

/-- `Π₀ ∘ Π₁ = 0`. -/
theorem projZero_comp_projOne {a b : H} (hH : bigInner a b ≠ 0) :
    (projZero a b).comp (projOne a b) = 0 :=
  (InnerProductSpace.projZero_projOne_projTwo_rel hH).1.2.1

/-- `Π₁ ∘ Π₀ = 0`. -/
theorem projOne_comp_projZero {a b : H} (hH : bigInner a b ≠ 0) :
    (projOne a b).comp (projZero a b) = 0 :=
  (InnerProductSpace.projZero_projOne_projTwo_rel hH).2.1.1

/-- `Π₀ ∘ Π₂ = 0`. -/
theorem projZero_comp_projTwo {a b : H} (hH : bigInner a b ≠ 0) :
    (projZero a b).comp (projTwo a b) = 0 :=
  (InnerProductSpace.projZero_projOne_projTwo_rel hH).1.2.2

/-- `Π₂ ∘ Π₀ = 0`. -/
theorem projTwo_comp_projZero {a b : H} (hH : bigInner a b ≠ 0) :
    (projTwo a b).comp (projZero a b) = 0 :=
  (InnerProductSpace.projZero_projOne_projTwo_rel hH).2.2.1

/-- `Π₁ ∘ Π₂ = 0`. -/
theorem projOne_comp_projTwo {a b : H} (hH : bigInner a b ≠ 0) :
    (projOne a b).comp (projTwo a b) = 0 :=
  (InnerProductSpace.projZero_projOne_projTwo_rel hH).2.1.2.2

/-- `Π₂ ∘ Π₁ = 0`. -/
theorem projTwo_comp_projOne {a b : H} (hH : bigInner a b ≠ 0) :
    (projTwo a b).comp (projOne a b) = 0 :=
  (InnerProductSpace.projZero_projOne_projTwo_rel hH).2.2.2.1

/-- Idempotence `Π₀ ∘ Π₀ = Π₀`. -/
theorem projZero_comp_projZero {a b : H} (hH : bigInner a b ≠ 0) :
    (projZero a b).comp (projZero a b) = projZero a b :=
  (InnerProductSpace.projZero_projOne_projTwo_rel hH).1.1

/-- Idempotence `Π₁ ∘ Π₁ = Π₁`. -/
theorem projOne_comp_projOne {a b : H} (hH : bigInner a b ≠ 0) :
    (projOne a b).comp (projOne a b) = projOne a b :=
  (InnerProductSpace.projZero_projOne_projTwo_rel hH).2.1.2.1

/-- Idempotence `Π₂ ∘ Π₂ = Π₂`. -/
theorem projTwo_comp_projTwo {a b : H} (hH : bigInner a b ≠ 0) :
    (projTwo a b).comp (projTwo a b) = projTwo a b :=
  (InnerProductSpace.projZero_projOne_projTwo_rel hH).2.2.2.2

/-- `t(a; b) ∘ Π₀ = 0`. -/
theorem unitaryGenerator_comp_projZero {a b : H} (_hH : bigInner a b ≠ 0) :
    (unitaryGenerator a b).comp (projZero a b) = 0 :=
  InnerProductSpace.unitaryGenerator_comp_projZero

/-- `t(a; b) ∘ Π₁ = λ₁ • Π₁`. -/
theorem unitaryGenerator_comp_projOne {a b : H} (_hH : bigInner a b ≠ 0) :
    (unitaryGenerator a b).comp (projOne a b) = eigOne a b • projOne a b :=
  InnerProductSpace.unitaryGenerator_comp_projOne

/-- `t(a; b) ∘ Π₂ = λ₂ • Π₂`. -/
theorem unitaryGenerator_comp_projTwo {a b : H} (_hH : bigInner a b ≠ 0) :
    (unitaryGenerator a b).comp (projTwo a b) = eigTwo a b • projTwo a b :=
  InnerProductSpace.unitaryGenerator_comp_projTwo

/-- `Π₀` is Hermitian. -/
theorem projZero_hermitian {a b : H} (_hH : bigInner a b ≠ 0) (x y : H) :
    ⟪projZero a b x, y⟫_ℂ = ⟪x, projZero a b y⟫_ℂ :=
  (InnerProductSpace.projZero_projOne_projTwo_hermitian).1 x y

/-- `Π₁` is Hermitian. -/
theorem projOne_hermitian {a b : H} (_hH : bigInner a b ≠ 0) (x y : H) :
    ⟪projOne a b x, y⟫_ℂ = ⟪x, projOne a b y⟫_ℂ :=
  (InnerProductSpace.projZero_projOne_projTwo_hermitian).2.1 x y

/-- `Π₂` is Hermitian. -/
theorem projTwo_hermitian {a b : H} (_hH : bigInner a b ≠ 0) (x y : H) :
    ⟪projTwo a b x, y⟫_ℂ = ⟪x, projTwo a b y⟫_ℂ :=
  (InnerProductSpace.projZero_projOne_projTwo_hermitian).2.2 x y

/-- `Π₀ a = 0`. -/
theorem projZero_apply_left {a b : H} (_hH : bigInner a b ≠ 0) : projZero a b a = 0 := by
  have h0 := quadFactorPoly_aeval_apply_mem_span (a := a) (b := b)
    (Submodule.subset_span (by simp : a ∈ ({a, b} : Set H)))
  rw [quadFactorPoly_eq_factor] at h0
  simp only [map_mul, map_sub, map_smul, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one,
    ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, sub_apply, smul_apply,
    ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply, smul_sub, smul_smul] at h0
  rw [projZero_def, smul_apply]
  refine Eq.trans (congrArg ((eigOne a b * eigTwo a b)⁻¹ • ·) ?_) (smul_zero _)
  simp only [ContinuousLinearMap.comp_apply, sub_apply, smul_apply, ContinuousLinearMap.id_apply,
    map_sub, map_smul]
  rw [← h0]
  module

/-- `Π₀ b = 0`. -/
theorem projZero_apply_right {a b : H} (_hH : bigInner a b ≠ 0) : projZero a b b = 0 := by
  have h0 := quadFactorPoly_aeval_apply_mem_span (a := a) (b := b)
    (Submodule.subset_span (by simp : b ∈ ({a, b} : Set H)))
  rw [quadFactorPoly_eq_factor] at h0
  simp only [map_mul, map_sub, map_smul, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one,
    ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, sub_apply, smul_apply,
    ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply, smul_sub, smul_smul] at h0
  rw [projZero_def, smul_apply]
  refine Eq.trans (congrArg ((eigOne a b * eigTwo a b)⁻¹ • ·) ?_) (smul_zero _)
  simp only [ContinuousLinearMap.comp_apply, sub_apply, smul_apply, ContinuousLinearMap.id_apply,
    map_sub, map_smul]
  rw [← h0]
  module

private lemma eigenspace_step_left {a b : H} {μ ν : ℂ}
    (hadd : μ + ν = -2 * Complex.I * (symplecticForm a b : ℂ))
    (hmul : μ * ν = (bigInnerSq a b : ℂ)) :
    unitaryGenerator a b (unitaryGenerator a b a - μ • a) =
      ν • (unitaryGenerator a b a - μ • a) := by
  have h0 := quadFactorPoly_aeval_apply_mem_span
    (Submodule.subset_span (by simp : a ∈ ({a, b} : Set H)))
  rw [aeval_quadFactorPoly_apply] at h0
  have hω : (2 * Complex.I * (symplecticForm a b : ℂ)) = -(μ + ν) := by rw [hadd]; ring
  rw [hω, ← hmul] at h0
  rw [map_sub, map_smul]
  calc
    unitaryGenerator a b (unitaryGenerator a b a) - μ • unitaryGenerator a b a
        = unitaryGenerator a b (unitaryGenerator a b a) +
            (-(μ + ν)) • unitaryGenerator a b a + (μ * ν) • a +
            ν • (unitaryGenerator a b a - μ • a) := by module
    _ = ν • (unitaryGenerator a b a - μ • a) := by rw [h0, zero_add]

/-- Closed-form action of `Π₁` on `a`. -/
theorem projOne_apply_left {a b : H} (hH : bigInner a b ≠ 0) :
    projOne a b a = (2 * (bigMetric a b : ℂ))⁻¹ •
      ((Complex.I * ((‖a‖ ^ 2 : ℝ) : ℂ)) • b +
        ((bigMetric a b : ℂ) - Complex.I * (metricG a b : ℂ)) • a) := by
  have heig : unitaryGenerator a b (unitaryGenerator a b a - eigTwo a b • a) =
      eigOne a b • (unitaryGenerator a b a - eigTwo a b • a) :=
    eigenspace_step_left (by rw [add_comm, eigOne_add_eigTwo])
      (by rw [mul_comm, eigOne_mul_eigTwo])
  have h1ne : eigOne a b ≠ 0 := eigOne_ne_zero hH
  have hGne : (bigMetric a b : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (bigMetric_pos_of_bigInner_ne_zero hH).ne'
  have hinv : (eigOne a b - eigTwo a b)⁻¹ = (2 * (bigMetric a b : ℂ))⁻¹ * Complex.I := by
    rw [eigOne_sub_eigTwo]
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    field_simp [hGne, hI]
    rw [Complex.I_sq]
  have hTa : unitaryGenerator a b a - eigTwo a b • a = ((‖a‖ ^ 2 : ℝ) : ℂ) • b +
      (-(metricG a b : ℂ) - Complex.I * (bigMetric a b : ℂ)) • a := by
    simp only [unitaryGenerator_apply, inner_self_eq_norm_sq,
      inner_eq_metricG_add_I_mul_symplecticForm, eigTwo_def]
    module
  calc
    projOne a b a
        = (eigOne a b * (eigOne a b - eigTwo a b))⁻¹ •
            (eigOne a b • (unitaryGenerator a b a - eigTwo a b • a)) := by
          rw [projOne_def, smul_apply, ContinuousLinearMap.comp_apply, sub_apply, smul_apply,
            ContinuousLinearMap.id_apply, heig]
    _ = (2 * (bigMetric a b : ℂ))⁻¹ • (Complex.I • (unitaryGenerator a b a - eigTwo a b • a)) := by
          rw [smul_smul, mul_inv_rev, mul_assoc, inv_mul_cancel₀ h1ne, mul_one, hinv, smul_smul]
    _ = (2 * (bigMetric a b : ℂ))⁻¹ •
          ((Complex.I * ((‖a‖ ^ 2 : ℝ) : ℂ)) • b +
            ((bigMetric a b : ℂ) - Complex.I * (metricG a b : ℂ)) • a) := by
          rw [hTa, smul_add, smul_smul, smul_smul,
            show Complex.I * (-(metricG a b : ℂ) - Complex.I * (bigMetric a b : ℂ)) =
              -(Complex.I ^ 2 * (bigMetric a b : ℂ)) - Complex.I * (metricG a b : ℂ) by ring,
            Complex.I_sq]
          simp [sub_eq_add_neg]

/-- Closed-form action of `Π₂` on `a`. -/
theorem projTwo_apply_left {a b : H} (hH : bigInner a b ≠ 0) :
    projTwo a b a = (2 * (bigMetric a b : ℂ))⁻¹ •
      ((-Complex.I * ((‖a‖ ^ 2 : ℝ) : ℂ)) • b +
        ((bigMetric a b : ℂ) + Complex.I * (metricG a b : ℂ)) • a) := by
  have heig : unitaryGenerator a b (unitaryGenerator a b a - eigOne a b • a) =
      eigTwo a b • (unitaryGenerator a b a - eigOne a b • a) :=
    eigenspace_step_left (eigOne_add_eigTwo a b) (eigOne_mul_eigTwo a b)
  have h2ne : eigTwo a b ≠ 0 := eigTwo_ne_zero hH
  have hGne : (bigMetric a b : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (bigMetric_pos_of_bigInner_ne_zero hH).ne'
  have hinv : (eigTwo a b - eigOne a b)⁻¹ = (2 * (bigMetric a b : ℂ))⁻¹ * (-Complex.I) := by
    have hsub : eigTwo a b - eigOne a b = 2 * Complex.I * (bigMetric a b : ℂ) := by
      linear_combination -(eigOne_sub_eigTwo a b)
    rw [hsub]
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    field_simp [hGne, hI]
    rw [Complex.I_sq]
    ring
  have hTa : unitaryGenerator a b a - eigOne a b • a = ((‖a‖ ^ 2 : ℝ) : ℂ) • b +
      (-(metricG a b : ℂ) + Complex.I * (bigMetric a b : ℂ)) • a := by
    simp only [unitaryGenerator_apply, inner_self_eq_norm_sq,
      inner_eq_metricG_add_I_mul_symplecticForm, eigOne_def]
    module
  calc
    projTwo a b a
        = (eigTwo a b * (eigTwo a b - eigOne a b))⁻¹ •
            (eigTwo a b • (unitaryGenerator a b a - eigOne a b • a)) := by
          rw [projTwo_def, smul_apply, ContinuousLinearMap.comp_apply, sub_apply, smul_apply,
            ContinuousLinearMap.id_apply, heig]
    _ = (2 * (bigMetric a b : ℂ))⁻¹ •
          ((-Complex.I) • (unitaryGenerator a b a - eigOne a b • a)) := by
          rw [smul_smul, mul_inv_rev, mul_assoc, inv_mul_cancel₀ h2ne, mul_one, hinv, smul_smul]
    _ = (2 * (bigMetric a b : ℂ))⁻¹ •
          ((-Complex.I * ((‖a‖ ^ 2 : ℝ) : ℂ)) • b +
            ((bigMetric a b : ℂ) + Complex.I * (metricG a b : ℂ)) • a) := by
          rw [hTa, smul_add, smul_smul, smul_smul,
            show -Complex.I * (-(metricG a b : ℂ) + Complex.I * (bigMetric a b : ℂ)) =
              -(Complex.I ^ 2 * (bigMetric a b : ℂ)) + Complex.I * (metricG a b : ℂ) by ring,
            Complex.I_sq]
          simp

end CaseOneProjectors

section CaseTwoProjectors

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Resolution of the identity `Π'₀ + Π'₁ = I` in Case ii (`H = 0, t(a; b) ≠ 0`). -/
theorem edgeProjZero_add_edgeProjOne {a b : H}
    (hH : bigInner a b = 0) (ht : unitaryGenerator a b ≠ 0) :
    edgeProjZero a b + edgeProjOne a b = ContinuousLinearMap.id ℂ H :=
  InnerProductSpace.edgeProjZero_add_edgeProjOne hH ht

/-- `Π'₀ ∘ Π'₁ = 0`. -/
theorem edgeProjZero_comp_edgeProjOne {a b : H}
    (hH : bigInner a b = 0) (ht : unitaryGenerator a b ≠ 0) :
    (edgeProjZero a b).comp (edgeProjOne a b) = 0 :=
  (InnerProductSpace.edgeProjZero_edgeProjOne_rel_hermitian hH ht).1.2.1

/-- `Π'₁ ∘ Π'₀ = 0`. -/
theorem edgeProjOne_comp_edgeProjZero {a b : H}
    (hH : bigInner a b = 0) (ht : unitaryGenerator a b ≠ 0) :
    (edgeProjOne a b).comp (edgeProjZero a b) = 0 :=
  (InnerProductSpace.edgeProjZero_edgeProjOne_rel_hermitian hH ht).1.2.2.1

/-- Idempotence `Π'₀ ∘ Π'₀ = Π'₀`. -/
theorem edgeProjZero_comp_edgeProjZero {a b : H}
    (hH : bigInner a b = 0) (ht : unitaryGenerator a b ≠ 0) :
    (edgeProjZero a b).comp (edgeProjZero a b) = edgeProjZero a b :=
  (InnerProductSpace.edgeProjZero_edgeProjOne_rel_hermitian hH ht).1.1

/-- Idempotence `Π'₁ ∘ Π'₁ = Π'₁`. -/
theorem edgeProjOne_comp_edgeProjOne {a b : H}
    (hH : bigInner a b = 0) (ht : unitaryGenerator a b ≠ 0) :
    (edgeProjOne a b).comp (edgeProjOne a b) = edgeProjOne a b :=
  (InnerProductSpace.edgeProjZero_edgeProjOne_rel_hermitian hH ht).1.2.2.2

/-- `t(a; b) ∘ Π'₀ = 0`. -/
theorem unitaryGenerator_comp_edgeProjZero {a b : H}
    (hH : bigInner a b = 0) (_ht : unitaryGenerator a b ≠ 0) :
    (unitaryGenerator a b).comp (edgeProjZero a b) = 0 :=
  InnerProductSpace.unitaryGenerator_comp_edgeProjZero hH

/-- `t(a; b) ∘ Π'₁ = -2iω • Π'₁`. -/
theorem unitaryGenerator_comp_edgeProjOne {a b : H}
    (hH : bigInner a b = 0) (_ht : unitaryGenerator a b ≠ 0) :
    (unitaryGenerator a b).comp (edgeProjOne a b) =
      (-2 * Complex.I * (symplecticForm a b : ℂ)) • edgeProjOne a b :=
  InnerProductSpace.unitaryGenerator_comp_edgeProjOne hH

/-- `Π'₀` is Hermitian. -/
theorem edgeProjZero_hermitian {a b : H}
    (hH : bigInner a b = 0) (ht : unitaryGenerator a b ≠ 0) (x y : H) :
    ⟪edgeProjZero a b x, y⟫_ℂ = ⟪x, edgeProjZero a b y⟫_ℂ :=
  (InnerProductSpace.edgeProjZero_edgeProjOne_rel_hermitian hH ht).2.1 x y

/-- `Π'₁` is Hermitian. -/
theorem edgeProjOne_hermitian {a b : H}
    (hH : bigInner a b = 0) (ht : unitaryGenerator a b ≠ 0) (x y : H) :
    ⟪edgeProjOne a b x, y⟫_ℂ = ⟪x, edgeProjOne a b y⟫_ℂ :=
  (InnerProductSpace.edgeProjZero_edgeProjOne_rel_hermitian hH ht).2.2 x y

/-- `Π'₀ a = 0`. -/
theorem edgeProjZero_apply_left {a b : H}
    (hH : bigInner a b = 0) (_ht : unitaryGenerator a b ≠ 0) :
    edgeProjZero a b a = 0 := by
  rw [edgeProjZero_def, smul_apply, add_apply, smul_apply, ContinuousLinearMap.id_apply,
    unitaryGenerator_apply_left_of_bigInner_eq_zero hH, ← add_smul]
  simp

/-- `Π'₁ a = a`. -/
theorem edgeProjOne_apply_left {a b : H}
    (hH : bigInner a b = 0) (ht : unitaryGenerator a b ≠ 0) :
    edgeProjOne a b a = a := by
  have hω := symplecticForm_ne_zero_of_bigInner_eq_zero hH ht
  have hα : (-2 * Complex.I * (symplecticForm a b : ℂ)) ≠ 0 := by
    simp [Complex.I_ne_zero, Complex.ofReal_ne_zero.mpr hω]
  rw [edgeProjOne_def, smul_apply, unitaryGenerator_apply_left_of_bigInner_eq_zero hH,
    smul_smul, inv_mul_cancel₀ hα, one_smul]

end CaseTwoProjectors

end Papers.arxiv_2604_16285
