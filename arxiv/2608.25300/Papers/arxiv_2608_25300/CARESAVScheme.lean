module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bingcheng Hu, Zhaoxiang Li,
   "CARE-SAV: A Conditioning-Aware Random-Feature Framework for Energy-Stable Simulation of
   Gradient Flows", arXiv:2608.25300 (v1), https://arxiv.org/abs/2608.25300v1. Original paper
   Copyright © 2026 Bingcheng Hu, Zhaoxiang Li, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# CARE-SAV Semidiscrete and Fully Discrete Schemes and Decoupled Two-Solve Procedure

Formalization of the admissible reduced CARE-SAV operators and weak-form structure inheritance,
the spatially semidiscrete CARE-SAV ODE system and semidiscrete energy dissipation, the coupled
Crank--Nicolson fully discrete CARE-SAV scheme with explicit extrapolation, and the decoupled
two-solve time-integration algorithm (`careSAVStep` and `careSAVRollout`).

## Main declarations

- **Admissible reduced operators and weak-form inheritance**:
  `IsAdmissibleCARESAVOperators`, `mulVec_eq_zero_of_posSemidef_of_dotProduct_eq_zero`,
  `mulVec_eq_zero_iff_dotProduct_eq_zero_of_posSemidef`, `careSAVWeakGramMatrix`,
  `dotProduct_mulVec_careSAVWeakGramMatrix`, `posSemidef_careSAVWeakGramMatrix`,
  `dotProduct_neg_careSAVWeakGramMatrix_nonpos`,
  `isAdmissibleCARESAVOperators_careSAVWeakGramMatrix`.
- **Spatially semidiscrete CARE-SAV system and energy dissipation**:
  `careSAVSemidiscreteEnergy`, `IsSemidiscreteCARESAV`, `hasDerivAt_careSAVSemidiscreteEnergy`,
  `deriv_careSAVSemidiscreteEnergy_nonpos`, `antitoneOn_careSAVSemidiscreteEnergy`,
  `antitone_careSAVSemidiscreteEnergy`.
- **Fully discrete CARE-SAV scheme**:
  `careSAVExtrapolate`, `IsCARESAVStep`, `isCARESAVStep_iff_of_ne_zero`,
  `careSAVDiscreteEnergy`.
- **Efficient two-solve procedure and time-integration rollout**:
  `careSAVSystemMatrix`, `isUnit_careSAVSystemMatrix_of_nonneg`, `isUnit_careSAVSystemMatrix`,
  `careSAVRhsVec`, `careSAVSolveCStar`, `careSAVSolveQ`, `inner_careSAVSolveQ_eq`,
  `inner_careSAVSolveQ_nonpos`, `careSAVScalarDenom`, `one_le_careSAVScalarDenom`,
  `careSAVScalarAlpha`, `careSAVStep`, `careSAVRolloutState`, `careSAVRollout`,
  `isCARESAVStep_careSAVStep`, `isCARESAVStep_careSAVRollout`.

## Source correspondence

- `CARE-SAV0824.tex` (`arXiv:2608.25300v1`):
  - Subsection 4.1 (lines 394--424, Eqs. (4.1)--(4.5)): `careSAVSemidiscreteEnergy`,
    `IsSemidiscreteCARESAV`, `hasDerivAt_careSAVSemidiscreteEnergy`,
    `antitoneOn_careSAVSemidiscreteEnergy`.
  - Subsection 4.2 (lines 425--459):
    `careSAVExtrapolate`, `IsCARESAVStep`, `isCARESAVStep_iff_of_ne_zero`,
    `careSAVDiscreteEnergy`.
  - Subsection 4.3 (lines 460--573, `\label{eq:r_half_elimination}`--`\label{alg:care_sav}`):
    `careSAVSystemMatrix`, `careSAVRhsVec`, `careSAVSolveCStar`, `careSAVSolveQ`,
    `careSAVScalarDenom`, `careSAVScalarAlpha`, `careSAVStep`, `careSAVRollout`.
  - Section 5.1 (`\label{as1}`, and Appendices A--B, lines 586--663, 739--747, 1305--1346):
    `IsAdmissibleCARESAVOperators`, `careSAVWeakGramMatrix`,
    `isAdmissibleCARESAVOperators_careSAVWeakGramMatrix`, `isUnit_careSAVSystemMatrix`,
    `inner_careSAVSolveQ_eq`, `inner_careSAVSolveQ_nonpos`, `one_le_careSAVScalarDenom`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped InnerProductSpace
open Matrix

namespace Papers.arxiv_2608_25300

/-! ### Private Euclidean and Matrix Inner-Product Helpers -/

private lemma euclidean_inner_eq_dotProduct {K : ℕ} (x y : EuclideanSpace ℝ (Fin K)) :
    ⟪x, y⟫_ℝ = dotProduct x.ofLp y.ofLp := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

private lemma euclidean_inner_toEuclideanLin_right {K : ℕ} (M : Matrix (Fin K) (Fin K) ℝ)
    (x y : EuclideanSpace ℝ (Fin K)) :
    ⟪x, M.toEuclideanLin y⟫_ℝ = dotProduct x.ofLp (M *ᵥ y.ofLp) := by
  rw [euclidean_inner_eq_dotProduct]
  rfl

private lemma isSymm_of_posSemidef_real {K : ℕ} {M : Matrix (Fin K) (Fin K) ℝ}
    (hM : M.PosSemidef) : M.IsSymm := by
  simpa [Matrix.IsHermitian, Matrix.IsSymm] using hM.isHermitian

private lemma dotProduct_mulVec_comm_of_isSymm {K : ℕ} {M : Matrix (Fin K) (Fin K) ℝ}
    (hM : M.IsSymm) (x y : Fin K → ℝ) :
    dotProduct x (M *ᵥ y) = dotProduct y (M *ᵥ x) := by
  calc
    dotProduct x (M *ᵥ y) = dotProduct (vecMul x M) y := dotProduct_mulVec x M y
    _ = dotProduct (Mᵀ *ᵥ x) y := by rw [← mulVec_transpose]
    _ = dotProduct (M *ᵥ x) y := by rw [hM.eq]
    _ = dotProduct y (M *ᵥ x) := dotProduct_comm _ _

private lemma euclidean_inner_toEuclideanLin_left_of_isSymm {K : ℕ}
    {M : Matrix (Fin K) (Fin K) ℝ} (hM : M.IsSymm) (x y : EuclideanSpace ℝ (Fin K)) :
    ⟪M.toEuclideanLin x, y⟫_ℝ = ⟪x, M.toEuclideanLin y⟫_ℝ := by
  rw [real_inner_comm, euclidean_inner_toEuclideanLin_right,
    euclidean_inner_toEuclideanLin_right, dotProduct_mulVec_comm_of_isSymm hM]

/-! ### Admissible Reduced Operators and Structure-Preserving Weak-Form Inheritance -/

/-- Admissibility of the reduced CARE-SAV linear energy matrix `L_K` and mobility matrix `G_K`:
`L_K` is symmetric positive semidefinite and `G_K` is negative semidefinite on `Fin K → ℝ`. -/
def IsAdmissibleCARESAVOperators {K : ℕ} (L_K G_K : Matrix (Fin K) (Fin K) ℝ) : Prop :=
  L_K.PosSemidef ∧ ∀ z : Fin K → ℝ, dotProduct z (G_K *ᵥ z) ≤ 0

theorem isAdmissibleCARESAVOperators_def {K : ℕ} (L_K G_K : Matrix (Fin K) (Fin K) ℝ) :
    IsAdmissibleCARESAVOperators L_K G_K =
      (L_K.PosSemidef ∧ ∀ z : Fin K → ℝ, dotProduct z (G_K *ᵥ z) ≤ 0) := rfl

@[simp, grind =] theorem isAdmissibleCARESAVOperators_iff {K : ℕ}
    (L_K G_K : Matrix (Fin K) (Fin K) ℝ) :
    IsAdmissibleCARESAVOperators L_K G_K ↔
      L_K.PosSemidef ∧ ∀ z : Fin K → ℝ, dotProduct z (G_K *ᵥ z) ≤ 0 := Iff.rfl

/-- Positive semidefiniteness of `L_K` extracted from `IsAdmissibleCARESAVOperators`. -/
theorem IsAdmissibleCARESAVOperators.posSemidef {K : ℕ} {L_K G_K : Matrix (Fin K) (Fin K) ℝ}
    (h : IsAdmissibleCARESAVOperators L_K G_K) : L_K.PosSemidef := h.1

/-- Symmetry of `L_K` extracted from `IsAdmissibleCARESAVOperators`. -/
theorem IsAdmissibleCARESAVOperators.isSymm {K : ℕ} {L_K G_K : Matrix (Fin K) (Fin K) ℝ}
    (h : IsAdmissibleCARESAVOperators L_K G_K) : L_K.IsSymm := isSymm_of_posSemidef_real h.1

/-- Nonnegativity of the quadratic form of `L_K` under `IsAdmissibleCARESAVOperators`. -/
theorem IsAdmissibleCARESAVOperators.dotProduct_mulVec_nonneg {K : ℕ}
    {L_K G_K : Matrix (Fin K) (Fin K) ℝ} (h : IsAdmissibleCARESAVOperators L_K G_K)
    (x : Fin K → ℝ) : 0 ≤ dotProduct x (L_K *ᵥ x) := by
  simpa using h.1.dotProduct_mulVec_nonneg x

/-- Nonpositivity of the quadratic form of `G_K` under `IsAdmissibleCARESAVOperators`. -/
theorem IsAdmissibleCARESAVOperators.dotProduct_mulVec_nonpos {K : ℕ}
    {L_K G_K : Matrix (Fin K) (Fin K) ℝ} (h : IsAdmissibleCARESAVOperators L_K G_K)
    (z : Fin K → ℝ) : dotProduct z (G_K *ᵥ z) ≤ 0 := h.2 z

/-- For a real positive semidefinite matrix `L_K`, vanishing of the quadratic form
`dotProduct x (L_K *ᵥ x)` implies `L_K *ᵥ x = 0`. -/
theorem mulVec_eq_zero_of_posSemidef_of_dotProduct_eq_zero {K : ℕ}
    {L_K : Matrix (Fin K) (Fin K) ℝ} (hL : L_K.PosSemidef) {x : Fin K → ℝ}
    (hx : dotProduct x (L_K *ᵥ x) = 0) : L_K *ᵥ x = 0 := by
  have hSymm : L_K.IsSymm := isSymm_of_posSemidef_real hL
  set y : Fin K → ℝ := L_K *ᵥ x
  set a : ℝ := dotProduct y (L_K *ᵥ y)
  have ha : 0 ≤ a := by simpa [a] using hL.dotProduct_mulVec_nonneg y
  have ha1 : 0 < a + 1 := by linarith
  set t : ℝ := dotProduct y y / (a + 1)
  have hnonneg : 0 ≤ dotProduct (x + (-t) • y) (L_K *ᵥ (x + (-t) • y)) := by
    simpa using hL.dotProduct_mulVec_nonneg (x + (-t) • y)
  have hxy : dotProduct x (L_K *ᵥ y) = dotProduct y y := by
    rw [dotProduct_mulVec_comm_of_isSymm hSymm x y]
  have hyx : dotProduct y (L_K *ᵥ x) = dotProduct y y := rfl
  have hexpand :
      dotProduct (x + (-t) • y) (L_K *ᵥ (x + (-t) • y)) =
        dotProduct x (L_K *ᵥ x) - 2 * t * dotProduct y y + t ^ 2 * a := by
    simp only [mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul,
      smul_dotProduct, smul_eq_mul, hxy, hyx, a]
    ring
  rw [hexpand, hx] at hnonneg
  have hta : t * (a + 1) = dotProduct y y := div_mul_cancel₀ (dotProduct y y) ha1.ne'
  have hyy_nonneg : 0 ≤ dotProduct y y :=
    Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (y i)
  have ht_nonneg : 0 ≤ t := div_nonneg hyy_nonneg ha1.le
  have hyy_le : dotProduct y y ≤ 0 := by
    nlinarith [mul_nonneg ht_nonneg ha]
  have hyy_zero : dotProduct y y = 0 := le_antisymm hyy_le hyy_nonneg
  ext i
  exact mul_self_eq_zero.mp
    ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_self_nonneg (y j)).mp
      hyy_zero i (Finset.mem_univ i))

/-- For a real positive semidefinite matrix `L_K`, `L_K *ᵥ x = 0` if and only if
`dotProduct x (L_K *ᵥ x) = 0`. -/
theorem mulVec_eq_zero_iff_dotProduct_eq_zero_of_posSemidef {K : ℕ}
    {L_K : Matrix (Fin K) (Fin K) ℝ} (hL : L_K.PosSemidef) (x : Fin K → ℝ) :
    L_K *ᵥ x = 0 ↔ dotProduct x (L_K *ᵥ x) = 0 :=
  ⟨fun h ↦ by simp [h], mulVec_eq_zero_of_posSemidef_of_dotProduct_eq_zero hL⟩

/-- Symmetric quadrature Gram matrix assembled from quadrature weights `w : Fin N → ℝ` and
nodal operator evaluations `B : Fin N → Fin K → EuclideanSpace ℝ (Fin m)`. -/
noncomputable def careSAVWeakGramMatrix {N K m : ℕ} (w : Fin N → ℝ)
    (B : Fin N → Fin K → EuclideanSpace ℝ (Fin m)) : Matrix (Fin K) (Fin K) ℝ :=
  Matrix.of fun i j ↦ ∑ q, w q * ⟪B q j, B q i⟫_ℝ

theorem careSAVWeakGramMatrix_def {N K m : ℕ} (w : Fin N → ℝ)
    (B : Fin N → Fin K → EuclideanSpace ℝ (Fin m)) :
    careSAVWeakGramMatrix w B = Matrix.of fun i j ↦ ∑ q, w q * ⟪B q j, B q i⟫_ℝ := rfl

@[simp, grind =] theorem careSAVWeakGramMatrix_apply {N K m : ℕ} (w : Fin N → ℝ)
    (B : Fin N → Fin K → EuclideanSpace ℝ (Fin m)) (i j : Fin K) :
    careSAVWeakGramMatrix w B i j = ∑ q, w q * ⟪B q j, B q i⟫_ℝ := rfl

/-- Symmetry of the quadrature-assembled weak-form Gram matrix `careSAVWeakGramMatrix w B`. -/
theorem isSymm_careSAVWeakGramMatrix {N K m : ℕ} (w : Fin N → ℝ)
    (B : Fin N → Fin K → EuclideanSpace ℝ (Fin m)) :
    (careSAVWeakGramMatrix w B).IsSymm := by
  ext i j
  simp only [transpose_apply, careSAVWeakGramMatrix_apply]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [real_inner_comm]

/-- Quadratic-form identity expressing `dotProduct z (careSAVWeakGramMatrix w B *ᵥ z)` as the
quadrature-weighted sum of squared Euclidean norms `∑ q, w q * ‖∑ j, z j • B q j‖ ^ 2`. -/
theorem dotProduct_mulVec_careSAVWeakGramMatrix {N K m : ℕ} (w : Fin N → ℝ)
    (B : Fin N → Fin K → EuclideanSpace ℝ (Fin m)) (z : Fin K → ℝ) :
    dotProduct z (careSAVWeakGramMatrix w B *ᵥ z) = ∑ q, w q * ‖∑ j, z j • B q j‖ ^ 2 := by
  have hquad : ∀ q : Fin N,
      w q * ‖∑ j, z j • B q j‖ ^ 2 =
        ∑ i, ∑ j, w q * (z i * z j * ⟪B q j, B q i⟫_ℝ) := by
    intro q
    rw [← real_inner_self_eq_norm_sq, inner_sum]
    simp_rw [sum_inner, real_inner_smul_left, real_inner_smul_right]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  calc
    dotProduct z (careSAVWeakGramMatrix w B *ᵥ z)
        = ∑ i, z i * ∑ j, (∑ q, w q * ⟪B q j, B q i⟫_ℝ) * z j := by
          simp [dotProduct, mulVec, careSAVWeakGramMatrix_apply]
    _ = ∑ i, ∑ j, ∑ q, w q * (z i * z j * ⟪B q j, B q i⟫_ℝ) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          ring
    _ = ∑ i : Fin K, ∑ q : Fin N, ∑ j : Fin K, w q * (z i * z j * ⟪B q j, B q i⟫_ℝ) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_comm]
    _ = ∑ q : Fin N, ∑ i : Fin K, ∑ j : Fin K, w q * (z i * z j * ⟪B q j, B q i⟫_ℝ) := by
          rw [Finset.sum_comm]
    _ = ∑ q, w q * ‖∑ j, z j • B q j‖ ^ 2 :=
          Finset.sum_congr rfl fun q _ ↦ (hquad q).symm

/-- Structure-preserving weak-form inheritance: for nonnegative quadrature weights `w`, the
symmetric Gram matrix `careSAVWeakGramMatrix w B` is positive semidefinite. -/
theorem posSemidef_careSAVWeakGramMatrix {N K m : ℕ} {w : Fin N → ℝ}
    (hw : ∀ q, 0 ≤ w q) (B : Fin N → Fin K → EuclideanSpace ℝ (Fin m)) :
    (careSAVWeakGramMatrix w B).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun z ↦ ?_
  · simpa [Matrix.IsHermitian, Matrix.IsSymm] using isSymm_careSAVWeakGramMatrix w B
  · simp only [star_trivial, dotProduct_mulVec_careSAVWeakGramMatrix]
    exact Finset.sum_nonneg fun q _ ↦ mul_nonneg (hw q) (sq_nonneg _)

/-- Negating a positive semidefinite matrix yields a dissipative (negative semidefinite) matrix
satisfying `dotProduct z ((-M) *ᵥ z) ≤ 0` for all `z`. -/
theorem dotProduct_neg_mulVec_nonpos_of_posSemidef {K : ℕ} {M : Matrix (Fin K) (Fin K) ℝ}
    (hM : M.PosSemidef) (z : Fin K → ℝ) :
    dotProduct z ((-M) *ᵥ z) ≤ 0 := by
  rw [neg_mulVec, dotProduct_neg, Left.neg_nonpos_iff]
  simpa using hM.dotProduct_mulVec_nonneg z

/-- Negating a quadrature-assembled weak-form Gram matrix with nonnegative weights yields a
dissipative mobility matrix satisfying `dotProduct z ((-careSAVWeakGramMatrix w B) *ᵥ z) ≤ 0`. -/
theorem dotProduct_neg_careSAVWeakGramMatrix_nonpos {N K m : ℕ} {w : Fin N → ℝ}
    (hw : ∀ q, 0 ≤ w q) (B : Fin N → Fin K → EuclideanSpace ℝ (Fin m)) (z : Fin K → ℝ) :
    dotProduct z ((-careSAVWeakGramMatrix w B) *ᵥ z) ≤ 0 :=
  dotProduct_neg_mulVec_nonpos_of_posSemidef (posSemidef_careSAVWeakGramMatrix hw B) z

/-- Any pair of reduced operators assembled via structure-preserving quadrature Gram forms with
nonnegative weights automatically satisfies `IsAdmissibleCARESAVOperators`. -/
theorem isAdmissibleCARESAVOperators_careSAVWeakGramMatrix {NL NG K mL mG : ℕ}
    {wL : Fin NL → ℝ} {wG : Fin NG → ℝ} (hwL : ∀ q, 0 ≤ wL q) (hwG : ∀ q, 0 ≤ wG q)
    (BL : Fin NL → Fin K → EuclideanSpace ℝ (Fin mL))
    (BG : Fin NG → Fin K → EuclideanSpace ℝ (Fin mG)) :
    IsAdmissibleCARESAVOperators (careSAVWeakGramMatrix wL BL)
      (-careSAVWeakGramMatrix wG BG) :=
  ⟨posSemidef_careSAVWeakGramMatrix hwL BL, dotProduct_neg_careSAVWeakGramMatrix_nonpos hwG BG⟩

/-! ### Spatially Semidiscrete CARE-SAV System and Energy Dissipation -/

/-- Modified SAV energy `(1 / 2) * dotProduct c.ofLp (L_K *ᵥ c.ofLp) + r ^ 2 - C₀` of the
reduced spatially semidiscrete CARE-SAV system. -/
noncomputable def careSAVSemidiscreteEnergy {K : ℕ} (L_K : Matrix (Fin K) (Fin K) ℝ) (C₀ : ℝ)
    (c : EuclideanSpace ℝ (Fin K)) (r : ℝ) : ℝ :=
  (1 / 2 : ℝ) * dotProduct c.ofLp (L_K *ᵥ c.ofLp) + r ^ 2 - C₀

theorem careSAVSemidiscreteEnergy_def {K : ℕ} (L_K : Matrix (Fin K) (Fin K) ℝ) (C₀ : ℝ)
    (c : EuclideanSpace ℝ (Fin K)) (r : ℝ) :
    careSAVSemidiscreteEnergy L_K C₀ c r =
      (1 / 2 : ℝ) * dotProduct c.ofLp (L_K *ᵥ c.ofLp) + r ^ 2 - C₀ := rfl

/-- Inner-product representation of `careSAVSemidiscreteEnergy` on `EuclideanSpace ℝ (Fin K)`. -/
theorem careSAVSemidiscreteEnergy_eq_inner {K : ℕ} (L_K : Matrix (Fin K) (Fin K) ℝ) (C₀ : ℝ)
    (c : EuclideanSpace ℝ (Fin K)) (r : ℝ) :
    careSAVSemidiscreteEnergy L_K C₀ c r =
      (1 / 2 : ℝ) * ⟪c, L_K.toEuclideanLin c⟫_ℝ + r ^ 2 - C₀ := by
  rw [careSAVSemidiscreteEnergy_def, euclidean_inner_toEuclideanLin_right]

@[simp, grind =] theorem careSAVSemidiscreteEnergy_zero {K : ℕ} (L_K : Matrix (Fin K) (Fin K) ℝ)
    (C₀ r : ℝ) : careSAVSemidiscreteEnergy L_K C₀ 0 r = r ^ 2 - C₀ := by
  simp [careSAVSemidiscreteEnergy_def]

/-- Lower bound `-C₀ ≤ careSAVSemidiscreteEnergy L_K C₀ c r` when `L_K` is positive
semidefinite. -/
theorem neg_le_careSAVSemidiscreteEnergy {K : ℕ} {L_K : Matrix (Fin K) (Fin K) ℝ}
    (hL : L_K.PosSemidef) (C₀ : ℝ) (c : EuclideanSpace ℝ (Fin K)) (r : ℝ) :
    -C₀ ≤ careSAVSemidiscreteEnergy L_K C₀ c r := by
  rw [careSAVSemidiscreteEnergy_def]
  have hc : 0 ≤ dotProduct c.ofLp (L_K *ᵥ c.ofLp) := by
    simpa using hL.dotProduct_mulVec_nonneg c.ofLp
  nlinarith [sq_nonneg r]

/-- Pointwise satisfaction at time `t` of the spatially semidiscrete CARE-SAV differential-algebraic
coefficient system `c' t = G_K d t`, `d t = L_K c t + r t • b_K (c t)`, and
`r' t = (1 / 2) * ⟪b_K (c t), c' t⟫_ℝ`, with `HasDerivAt c (c' t) t` and `HasDerivAt r (r' t) t`. -/
def IsSemidiscreteCARESAV {K : ℕ} (L_K G_K : Matrix (Fin K) (Fin K) ℝ)
    (b_K : EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin K))
    (c d c' : ℝ → EuclideanSpace ℝ (Fin K)) (r r' : ℝ → ℝ) (t : ℝ) : Prop :=
  HasDerivAt c (c' t) t ∧ HasDerivAt r (r' t) t ∧ c' t = G_K.toEuclideanLin (d t) ∧
    d t = L_K.toEuclideanLin (c t) + r t • b_K (c t) ∧ r' t = (1 / 2 : ℝ) * ⟪b_K (c t), c' t⟫_ℝ

theorem isSemidiscreteCARESAV_def {K : ℕ} (L_K G_K : Matrix (Fin K) (Fin K) ℝ)
    (b_K : EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin K))
    (c d c' : ℝ → EuclideanSpace ℝ (Fin K)) (r r' : ℝ → ℝ) (t : ℝ) :
    IsSemidiscreteCARESAV L_K G_K b_K c d c' r r' t =
      (HasDerivAt c (c' t) t ∧ HasDerivAt r (r' t) t ∧ c' t = G_K.toEuclideanLin (d t) ∧
        d t = L_K.toEuclideanLin (c t) + r t • b_K (c t) ∧
        r' t = (1 / 2 : ℝ) * ⟪b_K (c t), c' t⟫_ℝ) := rfl

@[simp, grind =] theorem isSemidiscreteCARESAV_iff {K : ℕ} (L_K G_K : Matrix (Fin K) (Fin K) ℝ)
    (b_K : EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin K))
    (c d c' : ℝ → EuclideanSpace ℝ (Fin K)) (r r' : ℝ → ℝ) (t : ℝ) :
    IsSemidiscreteCARESAV L_K G_K b_K c d c' r r' t ↔
      HasDerivAt c (c' t) t ∧ HasDerivAt r (r' t) t ∧ c' t = G_K.toEuclideanLin (d t) ∧
        d t = L_K.toEuclideanLin (c t) + r t • b_K (c t) ∧
        r' t = (1 / 2 : ℝ) * ⟪b_K (c t), c' t⟫_ℝ := Iff.rfl

/-- Exact semidiscrete energy-dissipation identity: if `L_K` is symmetric and `(c, d, r)`
satisfies `IsSemidiscreteCARESAV` at `t`, then `t ↦ careSAVSemidiscreteEnergy L_K C₀ (c t) (r t)`
has derivative `dotProduct (d t).ofLp (G_K *ᵥ (d t).ofLp)` at `t`. -/
theorem hasDerivAt_careSAVSemidiscreteEnergy {K : ℕ}
    {L_K G_K : Matrix (Fin K) (Fin K) ℝ} (hSymm : L_K.IsSymm) (C₀ : ℝ)
    {b_K : EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin K)}
    {c d c' : ℝ → EuclideanSpace ℝ (Fin K)} {r r' : ℝ → ℝ} {t : ℝ}
    (hSys : IsSemidiscreteCARESAV L_K G_K b_K c d c' r r' t) :
    HasDerivAt (fun s ↦ careSAVSemidiscreteEnergy L_K C₀ (c s) (r s))
      (dotProduct (d t).ofLp (G_K *ᵥ (d t).ofLp)) t := by
  rcases hSys with ⟨hc, hr, hc', hd, hr'⟩
  have hLc : HasDerivAt (fun s ↦ L_K.toEuclideanLin (c s)) (L_K.toEuclideanLin (c' t)) t :=
    L_K.toEuclideanLin.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hc
  have hInner : HasDerivAt (fun s ↦ ⟪c s, L_K.toEuclideanLin (c s)⟫_ℝ)
      (⟪c t, L_K.toEuclideanLin (c' t)⟫_ℝ + ⟪c' t, L_K.toEuclideanLin (c t)⟫_ℝ) t :=
    hc.inner ℝ hLc
  have hQuad : HasDerivAt (fun s ↦ (1 / 2 : ℝ) * ⟪c s, L_K.toEuclideanLin (c s)⟫_ℝ)
      ((1 / 2 : ℝ) *
        (⟪c t, L_K.toEuclideanLin (c' t)⟫_ℝ + ⟪c' t, L_K.toEuclideanLin (c t)⟫_ℝ)) t :=
    hInner.const_mul (1 / 2 : ℝ)
  have hSq : HasDerivAt (fun s ↦ r s ^ 2) ((2 : ℕ) * r t ^ (2 - 1) * r' t) t :=
    hr.pow 2
  have hSum := (hQuad.add hSq).sub_const C₀
  have hEq :
      (fun x ↦
          ((fun s ↦ (1 / 2 : ℝ) * ⟪c s, L_K.toEuclideanLin (c s)⟫_ℝ) + fun s ↦ r s ^ 2) x - C₀) =
        fun s ↦ careSAVSemidiscreteEnergy L_K C₀ (c s) (r s) := by
    ext s
    simp only [Pi.add_apply, careSAVSemidiscreteEnergy_eq_inner]
  rw [hEq] at hSum
  convert hSum using 1
  have hSymmInner : ⟪c t, L_K.toEuclideanLin (c' t)⟫_ℝ = ⟪L_K.toEuclideanLin (c t), c' t⟫_ℝ :=
    (euclidean_inner_toEuclideanLin_left_of_isSymm hSymm (c t) (c' t)).symm
  have hComm : ⟪c' t, L_K.toEuclideanLin (c t)⟫_ℝ = ⟪L_K.toEuclideanLin (c t), c' t⟫_ℝ :=
    real_inner_comm _ _
  have hd_inner :
      ⟪d t, c' t⟫_ℝ = ⟪L_K.toEuclideanLin (c t), c' t⟫_ℝ + r t * ⟪b_K (c t), c' t⟫_ℝ := by
    rw [hd, inner_add_left, real_inner_smul_left]
  have hdc' : ⟪d t, c' t⟫_ℝ = dotProduct (d t).ofLp (G_K *ᵥ (d t).ofLp) := by
    rw [hc', euclidean_inner_toEuclideanLin_right]
  rw [hSymmInner, hComm, hr', ← hdc', hd_inner]
  ring

/-- Nonpositivity of the time derivative of `careSAVSemidiscreteEnergy` along solutions of
`IsSemidiscreteCARESAV` under `IsAdmissibleCARESAVOperators`. -/
theorem deriv_careSAVSemidiscreteEnergy_nonpos {K : ℕ}
    {L_K G_K : Matrix (Fin K) (Fin K) ℝ} (hAdm : IsAdmissibleCARESAVOperators L_K G_K) (C₀ : ℝ)
    {b_K : EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin K)}
    {c d c' : ℝ → EuclideanSpace ℝ (Fin K)} {r r' : ℝ → ℝ} {t : ℝ}
    (hSys : IsSemidiscreteCARESAV L_K G_K b_K c d c' r r' t) :
    deriv (fun s ↦ careSAVSemidiscreteEnergy L_K C₀ (c s) (r s)) t ≤ 0 := by
  rw [(hasDerivAt_careSAVSemidiscreteEnergy hAdm.isSymm C₀ hSys).deriv]
  exact hAdm.dotProduct_mulVec_nonpos (d t).ofLp

/-- Semidiscrete energy stability on convex time intervals: if `(c, d, r)` satisfies
`IsSemidiscreteCARESAV` on a convex set `D ⊆ ℝ` under `IsAdmissibleCARESAVOperators`, then
`t ↦ careSAVSemidiscreteEnergy L_K C₀ (c t) (r t)` is antitone on `D`. -/
theorem antitoneOn_careSAVSemidiscreteEnergy {K : ℕ}
    {L_K G_K : Matrix (Fin K) (Fin K) ℝ} (hAdm : IsAdmissibleCARESAVOperators L_K G_K) (C₀ : ℝ)
    {b_K : EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin K)}
    {c d c' : ℝ → EuclideanSpace ℝ (Fin K)} {r r' : ℝ → ℝ} {D : Set ℝ} (hD : Convex ℝ D)
    (hSys : ∀ t ∈ D, IsSemidiscreteCARESAV L_K G_K b_K c d c' r r' t) :
    AntitoneOn (fun t ↦ careSAVSemidiscreteEnergy L_K C₀ (c t) (r t)) D := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos
    (f' := fun t ↦ dotProduct (d t).ofLp (G_K *ᵥ (d t).ofLp)) hD ?_ ?_ ?_
  · intro t ht
    exact (hasDerivAt_careSAVSemidiscreteEnergy hAdm.isSymm C₀
      (hSys t ht)).continuousAt.continuousWithinAt
  · intro t ht
    exact (hasDerivAt_careSAVSemidiscreteEnergy hAdm.isSymm C₀
      (hSys t (interior_subset ht))).hasDerivWithinAt
  · intro t ht
    exact hAdm.dotProduct_mulVec_nonpos (d t).ofLp

/-- Global semidiscrete energy monotonicity on `ℝ` for everywhere-defined solutions of
`IsSemidiscreteCARESAV` under `IsAdmissibleCARESAVOperators`. -/
theorem antitone_careSAVSemidiscreteEnergy {K : ℕ}
    {L_K G_K : Matrix (Fin K) (Fin K) ℝ} (hAdm : IsAdmissibleCARESAVOperators L_K G_K) (C₀ : ℝ)
    {b_K : EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin K)}
    {c d c' : ℝ → EuclideanSpace ℝ (Fin K)} {r r' : ℝ → ℝ}
    (hSys : ∀ t, IsSemidiscreteCARESAV L_K G_K b_K c d c' r r' t) :
    Antitone (fun t ↦ careSAVSemidiscreteEnergy L_K C₀ (c t) (r t)) :=
  antitone_of_hasDerivAt_nonpos
    (fun t ↦ hasDerivAt_careSAVSemidiscreteEnergy hAdm.isSymm C₀ (hSys t))
    (fun t ↦ hAdm.dotProduct_mulVec_nonpos (d t).ofLp)

/-! ### Fully Discrete CARE-SAV Scheme -/

/-- Explicit CARE-SAV extrapolation operator at step `n`: returns `cCurr` at the initial step
`n = 0` and the second-order Adams--Bashforth extrapolation `(3 / 2) • cCurr - (1 / 2) • cPrev`
for `n ≥ 1`. -/
noncomputable def careSAVExtrapolate {E : Type*} [AddCommGroup E] [Module ℝ E]
    (n : ℕ) (cPrev cCurr : E) : E :=
  if n = 0 then cCurr else (3 / 2 : ℝ) • cCurr - (1 / 2 : ℝ) • cPrev

theorem careSAVExtrapolate_def {E : Type*} [AddCommGroup E] [Module ℝ E] (n : ℕ) (cPrev cCurr : E) :
    careSAVExtrapolate n cPrev cCurr =
      if n = 0 then cCurr else (3 / 2 : ℝ) • cCurr - (1 / 2 : ℝ) • cPrev := rfl

@[simp, grind =] theorem careSAVExtrapolate_zero {E : Type*} [AddCommGroup E] [Module ℝ E]
    (cPrev cCurr : E) : careSAVExtrapolate 0 cPrev cCurr = cCurr := rfl

@[simp, grind =] theorem careSAVExtrapolate_succ {E : Type*} [AddCommGroup E] [Module ℝ E]
    (n : ℕ) (cPrev cCurr : E) :
    careSAVExtrapolate (n + 1) cPrev cCurr = (3 / 2 : ℝ) • cCurr - (1 / 2 : ℝ) • cPrev := by
  simp [careSAVExtrapolate_def]

theorem careSAVExtrapolate_of_ne_zero {E : Type*} [AddCommGroup E] [Module ℝ E]
    {n : ℕ} (hn : n ≠ 0) (cPrev cCurr : E) :
    careSAVExtrapolate n cPrev cCurr = (3 / 2 : ℝ) • cCurr - (1 / 2 : ℝ) • cPrev := by
  simp [careSAVExtrapolate_def, hn]

@[simp, grind =] theorem careSAVExtrapolate_self {E : Type*} [AddCommGroup E] [Module ℝ E]
    (n : ℕ) (c : E) : careSAVExtrapolate n c c = c := by
  by_cases hn : n = 0
  · simp [careSAVExtrapolate_def, hn]
  · rw [careSAVExtrapolate_of_ne_zero hn, ← sub_smul]; norm_num

/-- Any `ℝ`-linear map commutes with `careSAVExtrapolate`. -/
theorem map_careSAVExtrapolate {E E' F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup E'] [Module ℝ E'] [FunLike F E E'] [LinearMapClass F ℝ E E']
    (f : F) (n : ℕ) (cPrev cCurr : E) :
    f (careSAVExtrapolate n cPrev cCurr) = careSAVExtrapolate n (f cPrev) (f cCurr) := by
  by_cases hn : n = 0 <;> simp [careSAVExtrapolate_def, hn, map_sub, map_smul]

/-- Coupled Crank--Nicolson CARE-SAV single-step equations relating `(c_n, r_n)` and explicit
nonlinear SAV vector `b` to `(c_next, d_half, r_next)` at time-step size `dt`. -/
def IsCARESAVStep {K : ℕ} (L_K G_K : Matrix (Fin K) (Fin K) ℝ) (dt : ℝ)
    (b c_n : EuclideanSpace ℝ (Fin K)) (r_n : ℝ)
    (c_next d_half : EuclideanSpace ℝ (Fin K)) (r_next : ℝ) : Prop :=
  ((dt)⁻¹ • (c_next - c_n) = G_K.toEuclideanLin d_half) ∧
    (d_half = L_K.toEuclideanLin ((1 / 2 : ℝ) • (c_next + c_n)) +
      ((1 / 2 : ℝ) * (r_next + r_n)) • b) ∧
    ((dt)⁻¹ * (r_next - r_n) = (1 / 2 : ℝ) * ⟪b, (dt)⁻¹ • (c_next - c_n)⟫_ℝ)

theorem isCARESAVStep_def {K : ℕ} (L_K G_K : Matrix (Fin K) (Fin K) ℝ) (dt : ℝ)
    (b c_n : EuclideanSpace ℝ (Fin K)) (r_n : ℝ)
    (c_next d_half : EuclideanSpace ℝ (Fin K)) (r_next : ℝ) :
    IsCARESAVStep L_K G_K dt b c_n r_n c_next d_half r_next =
      (((dt)⁻¹ • (c_next - c_n) = G_K.toEuclideanLin d_half) ∧
        (d_half = L_K.toEuclideanLin ((1 / 2 : ℝ) • (c_next + c_n)) +
          ((1 / 2 : ℝ) * (r_next + r_n)) • b) ∧
        ((dt)⁻¹ * (r_next - r_n) = (1 / 2 : ℝ) * ⟪b, (dt)⁻¹ • (c_next - c_n)⟫_ℝ)) := rfl

theorem isCARESAVStep_iff {K : ℕ} (L_K G_K : Matrix (Fin K) (Fin K) ℝ) (dt : ℝ)
    (b c_n : EuclideanSpace ℝ (Fin K)) (r_n : ℝ)
    (c_next d_half : EuclideanSpace ℝ (Fin K)) (r_next : ℝ) :
    IsCARESAVStep L_K G_K dt b c_n r_n c_next d_half r_next ↔
      ((dt)⁻¹ • (c_next - c_n) = G_K.toEuclideanLin d_half) ∧
        (d_half = L_K.toEuclideanLin ((1 / 2 : ℝ) • (c_next + c_n)) +
          ((1 / 2 : ℝ) * (r_next + r_n)) • b) ∧
        ((dt)⁻¹ * (r_next - r_n) = (1 / 2 : ℝ) * ⟪b, (dt)⁻¹ • (c_next - c_n)⟫_ℝ) := Iff.rfl

/-- Cleared-denominator characterization of `IsCARESAVStep` for any nonzero time step `dt ≠ 0`. -/
@[simp, grind =] theorem isCARESAVStep_iff_of_ne_zero {K : ℕ} {L_K G_K : Matrix (Fin K) (Fin K) ℝ}
    {dt : ℝ} (hdt : dt ≠ 0) (b c_n : EuclideanSpace ℝ (Fin K)) (r_n : ℝ)
    (c_next d_half : EuclideanSpace ℝ (Fin K)) (r_next : ℝ) :
    IsCARESAVStep L_K G_K dt b c_n r_n c_next d_half r_next ↔
      (c_next - c_n = dt • G_K.toEuclideanLin d_half) ∧
        (d_half = L_K.toEuclideanLin ((1 / 2 : ℝ) • (c_next + c_n)) +
          ((1 / 2 : ℝ) * (r_next + r_n)) • b) ∧
        (r_next - r_n = (1 / 2 : ℝ) * ⟪b, c_next - c_n⟫_ℝ) := by
  rw [isCARESAVStep_iff]
  have hdt_inv : dt⁻¹ ≠ 0 := inv_ne_zero hdt
  refine and_congr ?_ (and_congr Iff.rfl ?_)
  · refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, smul_smul, inv_mul_cancel₀ hdt, one_smul]⟩
    calc c_next - c_n = (dt * dt⁻¹) • (c_next - c_n) := by rw [mul_inv_cancel₀ hdt, one_smul]
      _ = dt • (dt⁻¹ • (c_next - c_n)) := mul_smul dt dt⁻¹ _
      _ = dt • G_K.toEuclideanLin d_half := by rw [h]
  · rw [real_inner_smul_right]
    have hmul : (1 / 2 : ℝ) * (dt⁻¹ * ⟪b, c_next - c_n⟫_ℝ) =
        dt⁻¹ * ((1 / 2 : ℝ) * ⟪b, c_next - c_n⟫_ℝ) := by ring
    rw [hmul, mul_right_inj' hdt_inv]

/-- Elimination of the midpoint auxiliary scalar `(1 / 2) * (r_next + r_n)` in terms of `r_n`
and `⟪b, c_next - c_n⟫_ℝ` for any `IsCARESAVStep` with `dt ≠ 0`. -/
theorem IsCARESAVStep.r_midpoint_eq {K : ℕ} {L_K G_K : Matrix (Fin K) (Fin K) ℝ} {dt : ℝ}
    (hdt : dt ≠ 0) {b c_n : EuclideanSpace ℝ (Fin K)} {r_n : ℝ}
    {c_next d_half : EuclideanSpace ℝ (Fin K)} {r_next : ℝ}
    (hStep : IsCARESAVStep L_K G_K dt b c_n r_n c_next d_half r_next) :
    (1 / 2 : ℝ) * (r_next + r_n) = r_n + (1 / 4 : ℝ) * ⟪b, c_next - c_n⟫_ℝ := by
  linarith [((isCARESAVStep_iff_of_ne_zero hdt b c_n r_n c_next d_half r_next).mp hStep).2.2]

/-- Discrete modified SAV energy `(1 / 2) * dotProduct c.ofLp (L_K *ᵥ c.ofLp) + r ^ 2 - C₀`
associated with the fully discrete CARE-SAV scheme. -/
noncomputable def careSAVDiscreteEnergy {K : ℕ} (L_K : Matrix (Fin K) (Fin K) ℝ) (C₀ : ℝ)
    (c : EuclideanSpace ℝ (Fin K)) (r : ℝ) : ℝ :=
  (1 / 2 : ℝ) * dotProduct c.ofLp (L_K *ᵥ c.ofLp) + r ^ 2 - C₀

theorem careSAVDiscreteEnergy_def {K : ℕ} (L_K : Matrix (Fin K) (Fin K) ℝ) (C₀ : ℝ)
    (c : EuclideanSpace ℝ (Fin K)) (r : ℝ) :
    careSAVDiscreteEnergy L_K C₀ c r =
      (1 / 2 : ℝ) * dotProduct c.ofLp (L_K *ᵥ c.ofLp) + r ^ 2 - C₀ := rfl

/-- Coincidence of the fully discrete and semidiscrete modified SAV energy functionals on the
same reduced state `(c, r)`. -/
theorem careSAVDiscreteEnergy_eq_semidiscreteEnergy {K : ℕ} (L_K : Matrix (Fin K) (Fin K) ℝ)
    (C₀ : ℝ) (c : EuclideanSpace ℝ (Fin K)) (r : ℝ) :
    careSAVDiscreteEnergy L_K C₀ c r = careSAVSemidiscreteEnergy L_K C₀ c r := rfl

@[simp, grind =] theorem careSAVDiscreteEnergy_zero {K : ℕ} (L_K : Matrix (Fin K) (Fin K) ℝ)
    (C₀ r : ℝ) : careSAVDiscreteEnergy L_K C₀ 0 r = r ^ 2 - C₀ := by
  simp [careSAVDiscreteEnergy_def]

/-- Lower bound `-C₀ ≤ careSAVDiscreteEnergy L_K C₀ c r` when `L_K` is positive semidefinite. -/
theorem neg_le_careSAVDiscreteEnergy {K : ℕ} {L_K : Matrix (Fin K) (Fin K) ℝ}
    (hL : L_K.PosSemidef) (C₀ : ℝ) (c : EuclideanSpace ℝ (Fin K)) (r : ℝ) :
    -C₀ ≤ careSAVDiscreteEnergy L_K C₀ c r :=
  neg_le_careSAVSemidiscreteEnergy hL C₀ c r

/-! ### Efficient Two-Solve Procedure, Well-Posedness, and Coupled Block Solvability -/

/-- Time-step-invariant reduced coefficient matrix `1 - (dt / 2) • (G_K * L_K)` used in both
linear solves of the efficient CARE-SAV implementation. -/
noncomputable def careSAVSystemMatrix {K : ℕ} (L_K G_K : Matrix (Fin K) (Fin K) ℝ) (dt : ℝ) :
    Matrix (Fin K) (Fin K) ℝ := 1 - (dt / 2) • (G_K * L_K)

theorem careSAVSystemMatrix_def {K : ℕ} (L_K G_K : Matrix (Fin K) (Fin K) ℝ) (dt : ℝ) :
    careSAVSystemMatrix L_K G_K dt = 1 - (dt / 2) • (G_K * L_K) := rfl

@[simp, grind =]
theorem careSAVSystemMatrix_zero {K : ℕ} (L_K G_K : Matrix (Fin K) (Fin K) ℝ) :
    careSAVSystemMatrix L_K G_K 0 = 1 := by
  simp [careSAVSystemMatrix_def]

/-- Nonsingularity (`IsUnit`) of `careSAVSystemMatrix L_K G_K dt` for every `0 ≤ dt` under
`IsAdmissibleCARESAVOperators L_K G_K`. -/
theorem isUnit_careSAVSystemMatrix_of_nonneg {K : ℕ} {L_K G_K : Matrix (Fin K) (Fin K) ℝ}
    (hAdm : IsAdmissibleCARESAVOperators L_K G_K) {dt : ℝ} (hdt : 0 ≤ dt) :
    IsUnit (careSAVSystemMatrix L_K G_K dt) := by
  rw [← mulVec_injective_iff_isUnit]
  intro x y hxy
  set z : Fin K → ℝ := x - y
  have hz : careSAVSystemMatrix L_K G_K dt *ᵥ z = 0 := by
    simp only [z, mulVec_sub, hxy, sub_self]
  have hz_eq : z = (dt / 2) • (G_K *ᵥ (L_K *ᵥ z)) := by
    rw [careSAVSystemMatrix_def, sub_mulVec, one_mulVec, smul_mulVec, ← mulVec_mulVec] at hz
    exact sub_eq_zero.mp hz
  have hLz_quad_le : dotProduct z (L_K *ᵥ z) ≤ 0 := by
    calc
      dotProduct z (L_K *ᵥ z)
          = dotProduct ((dt / 2) • (G_K *ᵥ (L_K *ᵥ z))) (L_K *ᵥ z) := by
            nth_rw 1 [hz_eq]
      _ = (dt / 2) * dotProduct (L_K *ᵥ z) (G_K *ᵥ (L_K *ᵥ z)) := by
            rw [smul_dotProduct, smul_eq_mul, dotProduct_comm]
      _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith)
            (hAdm.dotProduct_mulVec_nonpos (L_K *ᵥ z))
  have hLz_quad_eq : dotProduct z (L_K *ᵥ z) = 0 :=
    le_antisymm hLz_quad_le (hAdm.dotProduct_mulVec_nonneg z)
  have hLz_zero : L_K *ᵥ z = 0 :=
    mulVec_eq_zero_of_posSemidef_of_dotProduct_eq_zero hAdm.posSemidef hLz_quad_eq
  have hz_zero : z = 0 := by
    rw [hz_eq, hLz_zero, mulVec_zero, smul_zero]
  exact sub_eq_zero.mp hz_zero

/-- Nonsingularity (`IsUnit`) of `careSAVSystemMatrix L_K G_K dt` for every positive time step
`0 < dt` under `IsAdmissibleCARESAVOperators L_K G_K`. -/
theorem isUnit_careSAVSystemMatrix {K : ℕ} {L_K G_K : Matrix (Fin K) (Fin K) ℝ}
    (hAdm : IsAdmissibleCARESAVOperators L_K G_K) {dt : ℝ} (hdt : 0 < dt) :
    IsUnit (careSAVSystemMatrix L_K G_K dt) :=
  isUnit_careSAVSystemMatrix_of_nonneg hAdm hdt.le

private lemma careSAVSystemMatrix_mul_inv {K : ℕ} {L_K G_K : Matrix (Fin K) (Fin K) ℝ}
    (hAdm : IsAdmissibleCARESAVOperators L_K G_K) {dt : ℝ} (hdt : 0 ≤ dt) :
    careSAVSystemMatrix L_K G_K dt * (careSAVSystemMatrix L_K G_K dt)⁻¹ = 1 :=
  mul_nonsing_inv _ (isUnit_iff_isUnit_det _ |>.mp (isUnit_careSAVSystemMatrix_of_nonneg hAdm hdt))

/-- Explicit right-hand side vector `(1 + (dt / 2) • (G_K * L_K)) c_n + (dt * r_n) • (G_K b)`
for the first linear solve in the efficient CARE-SAV step. -/
noncomputable def careSAVRhsVec {K : ℕ} (L_K G_K : Matrix (Fin K) (Fin K) ℝ) (dt : ℝ)
    (b c_n : EuclideanSpace ℝ (Fin K)) (r_n : ℝ) : EuclideanSpace ℝ (Fin K) :=
  (1 + (dt / 2) • (G_K * L_K)).toEuclideanLin c_n + (dt * r_n) • G_K.toEuclideanLin b

theorem careSAVRhsVec_def {K : ℕ} (L_K G_K : Matrix (Fin K) (Fin K) ℝ) (dt : ℝ)
    (b c_n : EuclideanSpace ℝ (Fin K)) (r_n : ℝ) :
    careSAVRhsVec L_K G_K dt b c_n r_n =
      (1 + (dt / 2) • (G_K * L_K)).toEuclideanLin c_n + (dt * r_n) • G_K.toEuclideanLin b := rfl

/-- Solution `c_*^{n+1} = A_K⁻¹ g^n` of the first decoupled `K × K` linear system
`A_K c_*^{n+1} = g^n`. -/
noncomputable def careSAVSolveCStar {K : ℕ} (L_K G_K : Matrix (Fin K) (Fin K) ℝ) (dt : ℝ)
    (b c_n : EuclideanSpace ℝ (Fin K)) (r_n : ℝ) : EuclideanSpace ℝ (Fin K) :=
  (careSAVSystemMatrix L_K G_K dt)⁻¹.toEuclideanLin (careSAVRhsVec L_K G_K dt b c_n r_n)

theorem careSAVSolveCStar_def {K : ℕ} (L_K G_K : Matrix (Fin K) (Fin K) ℝ) (dt : ℝ)
    (b c_n : EuclideanSpace ℝ (Fin K)) (r_n : ℝ) :
    careSAVSolveCStar L_K G_K dt b c_n r_n =
      (careSAVSystemMatrix L_K G_K dt)⁻¹.toEuclideanLin (careSAVRhsVec L_K G_K dt b c_n r_n) := rfl

/-- Verification that `careSAVSolveCStar` solves `A_K c_*^{n+1} = g^n` for `0 ≤ dt` under
`IsAdmissibleCARESAVOperators`. -/
theorem careSAVSystemMatrix_careSAVSolveCStar {K : ℕ} {L_K G_K : Matrix (Fin K) (Fin K) ℝ}
    (hAdm : IsAdmissibleCARESAVOperators L_K G_K) {dt : ℝ} (hdt : 0 ≤ dt)
    (b c_n : EuclideanSpace ℝ (Fin K)) (r_n : ℝ) :
    (careSAVSystemMatrix L_K G_K dt).toEuclideanLin (careSAVSolveCStar L_K G_K dt b c_n r_n) =
      careSAVRhsVec L_K G_K dt b c_n r_n := by
  rw [careSAVSolveCStar_def, ← LinearMap.comp_apply, ← toLpLin_mul_same,
    careSAVSystemMatrix_mul_inv hAdm hdt, toLpLin_one, LinearMap.id_apply]

/-- Solution `q^{n+1/2} = A_K⁻¹ (G_K b)` of the second decoupled `K × K` linear system
`A_K q^{n+1/2} = G_K b`. -/
noncomputable def careSAVSolveQ {K : ℕ} (L_K G_K : Matrix (Fin K) (Fin K) ℝ) (dt : ℝ)
    (b : EuclideanSpace ℝ (Fin K)) : EuclideanSpace ℝ (Fin K) :=
  (careSAVSystemMatrix L_K G_K dt)⁻¹.toEuclideanLin (G_K.toEuclideanLin b)

theorem careSAVSolveQ_def {K : ℕ} (L_K G_K : Matrix (Fin K) (Fin K) ℝ) (dt : ℝ)
    (b : EuclideanSpace ℝ (Fin K)) :
    careSAVSolveQ L_K G_K dt b =
      (careSAVSystemMatrix L_K G_K dt)⁻¹.toEuclideanLin (G_K.toEuclideanLin b) := rfl

/-- Verification that `careSAVSolveQ` solves `A_K q^{n+1/2} = G_K b` for `0 ≤ dt` under
`IsAdmissibleCARESAVOperators`. -/
theorem careSAVSystemMatrix_careSAVSolveQ {K : ℕ} {L_K G_K : Matrix (Fin K) (Fin K) ℝ}
    (hAdm : IsAdmissibleCARESAVOperators L_K G_K) {dt : ℝ} (hdt : 0 ≤ dt)
    (b : EuclideanSpace ℝ (Fin K)) :
    (careSAVSystemMatrix L_K G_K dt).toEuclideanLin (careSAVSolveQ L_K G_K dt b) =
      G_K.toEuclideanLin b := by
  rw [careSAVSolveQ_def, ← LinearMap.comp_apply, ← toLpLin_mul_same,
    careSAVSystemMatrix_mul_inv hAdm hdt, toLpLin_one, LinearMap.id_apply]

/-- Exact quadratic decomposition of `⟪b, careSAVSolveQ L_K G_K dt b⟫_ℝ` in terms of
`z = b + (dt / 2) • L_K q` and `q = careSAVSolveQ L_K G_K dt b`. -/
theorem inner_careSAVSolveQ_eq {K : ℕ} {L_K G_K : Matrix (Fin K) (Fin K) ℝ}
    (hAdm : IsAdmissibleCARESAVOperators L_K G_K) {dt : ℝ} (hdt : 0 ≤ dt)
    (b : EuclideanSpace ℝ (Fin K)) :
    let q := careSAVSolveQ L_K G_K dt b
    let z := b + (dt / 2) • L_K.toEuclideanLin q
    ⟪b, q⟫_ℝ =
      dotProduct z.ofLp (G_K *ᵥ z.ofLp) - (dt / 2) * dotProduct q.ofLp (L_K *ᵥ q.ofLp) := by
  intro q z
  have hAq := careSAVSystemMatrix_careSAVSolveQ hAdm hdt b
  have hq_eq : q = G_K.toEuclideanLin z := by
    rw [careSAVSystemMatrix_def, map_sub, map_smul, toLpLin_one, toLpLin_mul_same,
      LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smul_apply, LinearMap.comp_apply] at hAq
    simpa only [z, map_add, map_smul] using eq_add_of_sub_eq hAq
  have hb_eq : b = z - (dt / 2) • L_K.toEuclideanLin q := by simp [z]
  calc ⟪b, q⟫_ℝ = ⟪z - (dt / 2) • L_K.toEuclideanLin q, q⟫_ℝ := by nth_rw 1 [hb_eq]
    _ = ⟪z, q⟫_ℝ - (dt / 2) * ⟪L_K.toEuclideanLin q, q⟫_ℝ := by
          rw [inner_sub_left, real_inner_smul_left]
    _ = ⟪z, G_K.toEuclideanLin z⟫_ℝ - (dt / 2) * ⟪q, L_K.toEuclideanLin q⟫_ℝ := by
          nth_rw 1 [hq_eq]; rw [euclidean_inner_toEuclideanLin_left_of_isSymm hAdm.isSymm q q]
    _ = dotProduct z.ofLp (G_K *ᵥ z.ofLp) - (dt / 2) * dotProduct q.ofLp (L_K *ᵥ q.ofLp) := by
          rw [euclidean_inner_toEuclideanLin_right, euclidean_inner_toEuclideanLin_right]

/-- Nonpositivity `⟪b, careSAVSolveQ L_K G_K dt b⟫_ℝ ≤ 0` for all `0 ≤ dt` under
`IsAdmissibleCARESAVOperators`. -/
theorem inner_careSAVSolveQ_nonpos {K : ℕ} {L_K G_K : Matrix (Fin K) (Fin K) ℝ}
    (hAdm : IsAdmissibleCARESAVOperators L_K G_K) {dt : ℝ} (hdt : 0 ≤ dt)
    (b : EuclideanSpace ℝ (Fin K)) :
    ⟪b, careSAVSolveQ L_K G_K dt b⟫_ℝ ≤ 0 := by
  rw [inner_careSAVSolveQ_eq hAdm hdt b]
  have h1 := hAdm.dotProduct_mulVec_nonpos
    (b + (dt / 2) • L_K.toEuclideanLin (careSAVSolveQ L_K G_K dt b)).ofLp
  have h2 := mul_nonneg (by linarith : 0 ≤ dt / 2)
    (hAdm.dotProduct_mulVec_nonneg (careSAVSolveQ L_K G_K dt b).ofLp)
  linarith

/-- Scalar coupling denominator `1 - (dt / 4) * ⟪b, careSAVSolveQ L_K G_K dt b⟫_ℝ` in the
decoupled CARE-SAV update. -/
noncomputable def careSAVScalarDenom {K : ℕ} (L_K G_K : Matrix (Fin K) (Fin K) ℝ) (dt : ℝ)
    (b : EuclideanSpace ℝ (Fin K)) : ℝ :=
  1 - (dt / 4) * ⟪b, careSAVSolveQ L_K G_K dt b⟫_ℝ

theorem careSAVScalarDenom_def {K : ℕ} (L_K G_K : Matrix (Fin K) (Fin K) ℝ) (dt : ℝ)
    (b : EuclideanSpace ℝ (Fin K)) :
    careSAVScalarDenom L_K G_K dt b = 1 - (dt / 4) * ⟪b, careSAVSolveQ L_K G_K dt b⟫_ℝ := rfl

@[simp, grind =] theorem careSAVScalarDenom_zero {K : ℕ} (L_K G_K : Matrix (Fin K) (Fin K) ℝ)
    (b : EuclideanSpace ℝ (Fin K)) : careSAVScalarDenom L_K G_K 0 b = 1 := by
  simp [careSAVScalarDenom_def]

/-- Uniform lower bound `1 ≤ careSAVScalarDenom L_K G_K dt b` for every `0 ≤ dt` under
`IsAdmissibleCARESAVOperators`. -/
theorem one_le_careSAVScalarDenom_of_nonneg {K : ℕ} {L_K G_K : Matrix (Fin K) (Fin K) ℝ}
    (hAdm : IsAdmissibleCARESAVOperators L_K G_K) {dt : ℝ} (hdt : 0 ≤ dt)
    (b : EuclideanSpace ℝ (Fin K)) : 1 ≤ careSAVScalarDenom L_K G_K dt b := by
  rw [careSAVScalarDenom_def]
  linarith [mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ dt / 4)
    (inner_careSAVSolveQ_nonpos hAdm hdt b)]

/-- Uniform lower bound `1 ≤ careSAVScalarDenom L_K G_K dt b` for every positive time step
`0 < dt` under `IsAdmissibleCARESAVOperators`, establishing both well-posedness and ideal
conditioning of the scalar coupling solve. -/
theorem one_le_careSAVScalarDenom {K : ℕ} {L_K G_K : Matrix (Fin K) (Fin K) ℝ}
    (hAdm : IsAdmissibleCARESAVOperators L_K G_K) {dt : ℝ} (hdt : 0 < dt)
    (b : EuclideanSpace ℝ (Fin K)) : 1 ≤ careSAVScalarDenom L_K G_K dt b :=
  one_le_careSAVScalarDenom_of_nonneg hAdm hdt.le b

/-- Strict positivity `0 < careSAVScalarDenom L_K G_K dt b` for `0 ≤ dt` under
`IsAdmissibleCARESAVOperators`. -/
theorem careSAVScalarDenom_pos {K : ℕ} {L_K G_K : Matrix (Fin K) (Fin K) ℝ}
    (hAdm : IsAdmissibleCARESAVOperators L_K G_K) {dt : ℝ} (hdt : 0 ≤ dt)
    (b : EuclideanSpace ℝ (Fin K)) : 0 < careSAVScalarDenom L_K G_K dt b :=
  lt_of_lt_of_le zero_lt_one (one_le_careSAVScalarDenom_of_nonneg hAdm hdt b)

/-- Nonvanishing `careSAVScalarDenom L_K G_K dt b ≠ 0` for `0 ≤ dt` under
`IsAdmissibleCARESAVOperators`. -/
theorem careSAVScalarDenom_ne_zero {K : ℕ} {L_K G_K : Matrix (Fin K) (Fin K) ℝ}
    (hAdm : IsAdmissibleCARESAVOperators L_K G_K) {dt : ℝ} (hdt : 0 ≤ dt)
    (b : EuclideanSpace ℝ (Fin K)) : careSAVScalarDenom L_K G_K dt b ≠ 0 :=
  (careSAVScalarDenom_pos hAdm hdt b).ne'

/-- Scalar coupling coefficient `α^{n+1/2} = ⟪b, c_*^{n+1} - c^n⟫_ℝ / D_n` in the efficient
two-solve CARE-SAV procedure. -/
noncomputable def careSAVScalarAlpha {K : ℕ} (L_K G_K : Matrix (Fin K) (Fin K) ℝ) (dt : ℝ)
    (b c_n : EuclideanSpace ℝ (Fin K)) (r_n : ℝ) : ℝ :=
  ⟪b, careSAVSolveCStar L_K G_K dt b c_n r_n - c_n⟫_ℝ / careSAVScalarDenom L_K G_K dt b

theorem careSAVScalarAlpha_def {K : ℕ} (L_K G_K : Matrix (Fin K) (Fin K) ℝ) (dt : ℝ)
    (b c_n : EuclideanSpace ℝ (Fin K)) (r_n : ℝ) :
    careSAVScalarAlpha L_K G_K dt b c_n r_n =
      ⟪b, careSAVSolveCStar L_K G_K dt b c_n r_n - c_n⟫_ℝ / careSAVScalarDenom L_K G_K dt b := rfl

/-- Single-step decoupled CARE-SAV solver returning `(c^{n+1}, d^{n+1/2}, r^{n+1})` via two
linear solves with `careSAVSystemMatrix L_K G_K dt`. -/
noncomputable def careSAVStep {K : ℕ} (L_K G_K : Matrix (Fin K) (Fin K) ℝ) (dt : ℝ)
    (b c_n : EuclideanSpace ℝ (Fin K)) (r_n : ℝ) :
    EuclideanSpace ℝ (Fin K) × EuclideanSpace ℝ (Fin K) × ℝ :=
  let α := careSAVScalarAlpha L_K G_K dt b c_n r_n
  let c_next := careSAVSolveCStar L_K G_K dt b c_n r_n + (dt / 4 * α) • careSAVSolveQ L_K G_K dt b
  let r_next := r_n + (1 / 2 : ℝ) * α
  let d_half := L_K.toEuclideanLin ((1 / 2 : ℝ) • (c_next + c_n)) +
    ((1 / 2 : ℝ) * (r_next + r_n)) • b
  (c_next, d_half, r_next)

theorem careSAVStep_def {K : ℕ} (L_K G_K : Matrix (Fin K) (Fin K) ℝ) (dt : ℝ)
    (b c_n : EuclideanSpace ℝ (Fin K)) (r_n : ℝ) :
    careSAVStep L_K G_K dt b c_n r_n =
      let α := careSAVScalarAlpha L_K G_K dt b c_n r_n
      let c_next := careSAVSolveCStar L_K G_K dt b c_n r_n +
        (dt / 4 * α) • careSAVSolveQ L_K G_K dt b
      let r_next := r_n + (1 / 2 : ℝ) * α
      let d_half := L_K.toEuclideanLin ((1 / 2 : ℝ) • (c_next + c_n)) +
        ((1 / 2 : ℝ) * (r_next + r_n)) • b
      (c_next, d_half, r_next) := rfl

/-- Consistency of the scalar coupling coefficient: `⟪b, c^{n+1} - c^n⟫_ℝ` equals
`careSAVScalarAlpha L_K G_K dt b c_n r_n` for `0 ≤ dt` under `IsAdmissibleCARESAVOperators`. -/
theorem inner_sub_careSAVStep_fst {K : ℕ} {L_K G_K : Matrix (Fin K) (Fin K) ℝ}
    (hAdm : IsAdmissibleCARESAVOperators L_K G_K) {dt : ℝ} (hdt : 0 ≤ dt)
    (b c_n : EuclideanSpace ℝ (Fin K)) (r_n : ℝ) :
    ⟪b, (careSAVStep L_K G_K dt b c_n r_n).1 - c_n⟫_ℝ =
      careSAVScalarAlpha L_K G_K dt b c_n r_n := by
  set α := careSAVScalarAlpha L_K G_K dt b c_n r_n
  set cStar := careSAVSolveCStar L_K G_K dt b c_n r_n
  set q := careSAVSolveQ L_K G_K dt b
  have hDenNe : careSAVScalarDenom L_K G_K dt b ≠ 0 := careSAVScalarDenom_ne_zero hAdm hdt b
  have hαD : α * careSAVScalarDenom L_K G_K dt b = ⟪b, cStar - c_n⟫_ℝ :=
    div_mul_cancel₀ _ hDenNe
  rw [careSAVScalarDenom_def] at hαD
  have hSub : (careSAVStep L_K G_K dt b c_n r_n).1 - c_n =
      (cStar - c_n) + (dt / 4 * α) • q := by
    simp only [careSAVStep_def, α, cStar, q]
    abel
  rw [hSub, inner_add_right, real_inner_smul_right]
  linarith

/-- Every tuple `(c^{n+1}, d^{n+1/2}, r^{n+1})` produced by the decoupled two-solve solver
`careSAVStep` satisfies the coupled Crank--Nicolson equations `IsCARESAVStep` for `0 < dt`. -/
theorem isCARESAVStep_careSAVStep {K : ℕ} {L_K G_K : Matrix (Fin K) (Fin K) ℝ}
    (hAdm : IsAdmissibleCARESAVOperators L_K G_K) {dt : ℝ} (hdt : 0 < dt)
    (b c_n : EuclideanSpace ℝ (Fin K)) (r_n : ℝ) :
    let sol := careSAVStep L_K G_K dt b c_n r_n
    IsCARESAVStep L_K G_K dt b c_n r_n sol.1 sol.2.1 sol.2.2 := by
  dsimp only
  rw [isCARESAVStep_iff_of_ne_zero hdt.ne']
  set α := careSAVScalarAlpha L_K G_K dt b c_n r_n
  set c_next := (careSAVStep L_K G_K dt b c_n r_n).1
  set d_half := (careSAVStep L_K G_K dt b c_n r_n).2.1
  set r_next := (careSAVStep L_K G_K dt b c_n r_n).2.2
  have hα : ⟪b, c_next - c_n⟫_ℝ = α := inner_sub_careSAVStep_fst hAdm hdt.le b c_n r_n
  have hr_diff : r_next - r_n = (1 / 2 : ℝ) * ⟪b, c_next - c_n⟫_ℝ := by
    rw [hα]
    simp only [r_next, careSAVStep_def, α]
    ring
  have hr_mid : (1 / 2 : ℝ) * (r_next + r_n) = r_n + (1 / 4 : ℝ) * α := by
    simp only [r_next, careSAVStep_def, α]
    ring
  have hd : d_half = L_K.toEuclideanLin ((1 / 2 : ℝ) • (c_next + c_n)) +
      ((1 / 2 : ℝ) * (r_next + r_n)) • b := rfl
  refine ⟨?_, hd, hr_diff⟩
  have hAc :
      (careSAVSystemMatrix L_K G_K dt).toEuclideanLin c_next =
        careSAVRhsVec L_K G_K dt b c_n r_n + (dt / 4 * α) • G_K.toEuclideanLin b := by
    change (careSAVSystemMatrix L_K G_K dt).toEuclideanLin
        (careSAVSolveCStar L_K G_K dt b c_n r_n + (dt / 4 * α) • careSAVSolveQ L_K G_K dt b) = _
    rw [map_add, map_smul, careSAVSystemMatrix_careSAVSolveCStar hAdm hdt.le,
      careSAVSystemMatrix_careSAVSolveQ hAdm hdt.le]
  rw [hd, hr_mid]
  ext i
  have hAc_i := congrArg (fun v : EuclideanSpace ℝ (Fin K) ↦ v.ofLp i) hAc
  simp only [careSAVSystemMatrix_def, careSAVRhsVec_def, map_sub, map_add, map_smul,
    LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, PiLp.sub_apply,
    PiLp.add_apply, PiLp.smul_apply, toLpLin_apply, one_mulVec, ← mulVec_mulVec,
    smul_eq_mul] at hAc_i ⊢
  linarith

/-- Three-component recurrence state `(c^{n-1}, c^n, r^n)` (with `c^{-1} = c₀` at `n = 0`)
driving the two-step explicit extrapolation in `careSAVRollout`. -/
noncomputable def careSAVRolloutState {K : ℕ} (L_K G_K : Matrix (Fin K) (Fin K) ℝ)
    (dt : ℝ) (b_K : EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin K))
    (c₀ : EuclideanSpace ℝ (Fin K)) (r₀ : ℝ) :
    ℕ → EuclideanSpace ℝ (Fin K) × EuclideanSpace ℝ (Fin K) × ℝ
  | 0 => (c₀, c₀, r₀)
  | n + 1 =>
    let st := careSAVRolloutState L_K G_K dt b_K c₀ r₀ n
    let b := b_K (careSAVExtrapolate n st.1 st.2.1)
    let sol := careSAVStep L_K G_K dt b st.2.1 st.2.2
    (st.2.1, sol.1, sol.2.2)

/-- Complete multi-step CARE-SAV time-integration trajectory returning `(c^n, r^n)` at step
`n : ℕ` using `careSAVExtrapolate` (`c^0` at `n = 0`, `(3 c^n - c^{n-1}) / 2` for `n ≥ 1`) and
the two-solve update `careSAVStep`. -/
noncomputable def careSAVRollout {K : ℕ} (L_K G_K : Matrix (Fin K) (Fin K) ℝ) (dt : ℝ)
    (b_K : EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin K))
    (c₀ : EuclideanSpace ℝ (Fin K)) (r₀ : ℝ) (n : ℕ) :
    EuclideanSpace ℝ (Fin K) × ℝ :=
  (careSAVRolloutState L_K G_K dt b_K c₀ r₀ n).2

theorem careSAVRollout_def {K : ℕ} (L_K G_K : Matrix (Fin K) (Fin K) ℝ) (dt : ℝ)
    (b_K : EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin K))
    (c₀ : EuclideanSpace ℝ (Fin K)) (r₀ : ℝ) (n : ℕ) :
    careSAVRollout L_K G_K dt b_K c₀ r₀ n = (careSAVRolloutState L_K G_K dt b_K c₀ r₀ n).2 := rfl

@[simp, grind =] theorem careSAVRollout_zero {K : ℕ} (L_K G_K : Matrix (Fin K) (Fin K) ℝ) (dt : ℝ)
    (b_K : EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin K))
    (c₀ : EuclideanSpace ℝ (Fin K)) (r₀ : ℝ) :
    careSAVRollout L_K G_K dt b_K c₀ r₀ 0 = (c₀, r₀) := rfl

/-- First time step `n = 1` of `careSAVRollout`, using initial explicit vector `b_K c₀`. -/
theorem careSAVRollout_one {K : ℕ} (L_K G_K : Matrix (Fin K) (Fin K) ℝ) (dt : ℝ)
    (b_K : EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin K))
    (c₀ : EuclideanSpace ℝ (Fin K)) (r₀ : ℝ) :
    careSAVRollout L_K G_K dt b_K c₀ r₀ 1 =
      ((careSAVStep L_K G_K dt (b_K c₀) c₀ r₀).1,
        (careSAVStep L_K G_K dt (b_K c₀) c₀ r₀).2.2) := by
  simp [careSAVRollout, careSAVRolloutState]

/-- General step recursion for `careSAVRollout` at step `n + 1`, with extrapolated state
`careSAVExtrapolate n c^{n-1} c^n` (equal to `c^0` when `n = 0` and `(3 c^n - c^{n-1}) / 2`
when `n ≥ 1`). -/
theorem careSAVRollout_succ {K : ℕ} (L_K G_K : Matrix (Fin K) (Fin K) ℝ) (dt : ℝ)
    (b_K : EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin K))
    (c₀ : EuclideanSpace ℝ (Fin K)) (r₀ : ℝ) (n : ℕ) :
    careSAVRollout L_K G_K dt b_K c₀ r₀ (n + 1) =
      let cPrev := (careSAVRollout L_K G_K dt b_K c₀ r₀ (n - 1)).1
      let curr := careSAVRollout L_K G_K dt b_K c₀ r₀ n
      let b := b_K (careSAVExtrapolate n cPrev curr.1)
      let sol := careSAVStep L_K G_K dt b curr.1 curr.2
      (sol.1, sol.2.2) := by
  have hprev : (careSAVRolloutState L_K G_K dt b_K c₀ r₀ n).1 =
      (careSAVRollout L_K G_K dt b_K c₀ r₀ (n - 1)).1 := by cases n <;> rfl
  dsimp only [careSAVRollout, careSAVRolloutState]; rw [hprev]; rfl

/-- Every transition `n ↦ n + 1` along `careSAVRollout` satisfies `IsCARESAVStep` for `0 < dt`
under `IsAdmissibleCARESAVOperators`. -/
theorem isCARESAVStep_careSAVRollout {K : ℕ} {L_K G_K : Matrix (Fin K) (Fin K) ℝ}
    (hAdm : IsAdmissibleCARESAVOperators L_K G_K) {dt : ℝ} (hdt : 0 < dt)
    (b_K : EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin K))
    (c₀ : EuclideanSpace ℝ (Fin K)) (r₀ : ℝ) (n : ℕ) :
    let cPrev := (careSAVRollout L_K G_K dt b_K c₀ r₀ (n - 1)).1
    let curr := careSAVRollout L_K G_K dt b_K c₀ r₀ n
    let next := careSAVRollout L_K G_K dt b_K c₀ r₀ (n + 1)
    let b := b_K (careSAVExtrapolate n cPrev curr.1)
    let d_half := (careSAVStep L_K G_K dt b curr.1 curr.2).2.1
    IsCARESAVStep L_K G_K dt b curr.1 curr.2 next.1 d_half next.2 := by
  dsimp only; rw [careSAVRollout_succ]; exact isCARESAVStep_careSAVStep hAdm hdt _ _ _

end Papers.arxiv_2608_25300
