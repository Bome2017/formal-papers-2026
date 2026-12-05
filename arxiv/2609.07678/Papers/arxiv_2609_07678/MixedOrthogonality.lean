module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amílcar Branquinho, Juan E. F. Díaz, Ana
   Foulquié-Moreno, Manuel Mañas, "Piñeiro mixed orthogonal polynomials and bidiagonal
   factorization", arXiv:2609.07678, https://arxiv.org/abs/2609.07678. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_07678.MixedHypergeometric
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.Matrix.Nondegenerate
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.MeasureTheory.Measure.Support

import Mathlib.Analysis.Convex.Topology
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Order.IntermediateValue

/-!
# Rank-One Mixed Orthogonality, Andréief's Identity, AT Perfectness, and Biorthogonality

Formalization under standard Lean axioms of Section 1.3 and Proposition 1.2 of Branquinho, Díaz,
Foulquié-Moreno, and Mañas, *Piñeiro mixed orthogonal polynomials and bidiagonal factorization*
(`arXiv:2609.07678`):

1. **Rank-one matrix measures and linear forms**: rank-one weight systems `(Δ, w, u, v)`, their
   induced `q × p` measure matrix `dμ_{j,i} = v_j(x) u_i(x) dw|_Δ`, Type-I and Type-II mixed
   linear forms, and moment-matrix characterizations.
2. **AT systems and Andréief's identity**: Algebraic Chebyshev (AT) systems (`IsATSystemOn`),
   collocation zero-count equivalence, and Andréief's integral identity on `(Δ, w)`.
3. **AT perfectness and mixed biorthogonality**: nonsingularity of square mixed moment matrices,
   full row/column rank of rectangular mixed moment matrices, normality and uniqueness up to
   scalar of Type-I (`|n| = |m| + 1`) and Type-II (`|m| = |n| + 1`) solutions, and mixed
   biorthogonality with nonvanishing adjacent pairings and pivot factorizations.

## Main declarations

* `Papers.arxiv_2609_07678.RankOneWeightSystem`, `Papers.arxiv_2609_07678.typeILinearForm`,
  `Papers.arxiv_2609_07678.typeIILinearForm`, `Papers.arxiv_2609_07678.IsRankOneTypeI`,
  `Papers.arxiv_2609_07678.IsRankOneTypeII`, `Papers.arxiv_2609_07678.IsATSystemOn`,
  `Papers.arxiv_2609_07678.AdmissibleATMeasure`, `Papers.arxiv_2609_07678.andreief_identity`,
  `Papers.arxiv_2609_07678.mixedMomentMatrix`,
  `Papers.arxiv_2609_07678.mixedMomentMatrix_det_ne_zero`,
  `Papers.arxiv_2609_07678.mixedMomentMatrix_rows_linearIndependent`,
  `Papers.arxiv_2609_07678.isRankOneTypeI_unique_up_to_scalar`,
  `Papers.arxiv_2609_07678.isRankOneTypeI_natDegree_eq`,
  `Papers.arxiv_2609_07678.isRankOneTypeII_unique_up_to_scalar`,
  `Papers.arxiv_2609_07678.isRankOneTypeII_natDegree_eq`,
  `Papers.arxiv_2609_07678.mixed_biorthogonality_eq_zero`,
  `Papers.arxiv_2609_07678.mixed_biorthogonality_pivot_right`,
  `Papers.arxiv_2609_07678.mixed_biorthogonality_pivot_left`,
  `Papers.arxiv_2609_07678.mixed_biorthogonality_adjacent_ne_zero`.

## Source correspondence

* Section 1.3 (`\label{MOI}`, `\label{MOII}`, AT perfectness / normality, Proposition 1.2
  `\label{prop:biorthogonality}`, `\label{MixedBiorthogonality}`, `\label{eq:bio-adjacent}`):
  all declarations in this module.
-/

@[expose] public section

namespace Papers.arxiv_2609_07678

open Finset MeasureTheory Polynomial Set
open scoped BigOperators ENNReal Matrix Topology

/-! ### 1.3 Rank-One Matrix Measures, Andréief's Identity, AT Perfectness, and Biorthogonality -/

section RankOneAndAT

/-- Rank-one weight system on a measurable support `Δ ⊆ ℝ` with positive Borel measure `w`,
measurable weight vectors `u : Fin p → ℝ → ℝ` and `v : Fin q → ℝ → ℝ` nonnegative a.e. on `Δ`,
and finite absolute moments `∫_Δ |x|^r u_i(x) v_j(x) dw(x) < ∞` for all `r : ℕ`. -/
structure RankOneWeightSystem (p q : ℕ) where
  /-- Measurable support `Δ ⊆ ℝ` of the weight system. -/
  Δ : Set ℝ
  measurableSet_Δ : MeasurableSet Δ
  /-- Underlying positive Borel measure `w` on `ℝ`. -/
  w : Measure ℝ
  /-- Left (`p`-component) weight functions `u_1, …, u_p`. -/
  u : Fin p → ℝ → ℝ
  /-- Right (`q`-component) weight functions `v_1, …, v_q`. -/
  v : Fin q → ℝ → ℝ
  aemeasurable_u : ∀ i : Fin p, AEMeasurable (u i) (w.restrict Δ)
  aemeasurable_v : ∀ j : Fin q, AEMeasurable (v j) (w.restrict Δ)
  u_nonneg_ae : ∀ i : Fin p, ∀ᵐ x ∂(w.restrict Δ), 0 ≤ u i x
  v_nonneg_ae : ∀ j : Fin q, ∀ᵐ x ∂(w.restrict Δ), 0 ≤ v j x
  integrableOn_abs_pow :
    ∀ (r : ℕ) (i : Fin p) (j : Fin q),
      IntegrableOn (fun x : ℝ ↦ |x| ^ r * u i x * v j x) Δ w

/-- Type-I mixed linear form `A(x) = ∑ i, A^{(i)}(x) u_i(x)`. -/
def typeILinearForm {p : ℕ} (u : Fin p → ℝ → ℝ) (A : Fin p → ℝ[X]) (x : ℝ) : ℝ :=
  ∑ i : Fin p, (A i).eval x * u i x

theorem typeILinearForm_def {p : ℕ} (u : Fin p → ℝ → ℝ) (A : Fin p → ℝ[X]) (x : ℝ) :
    typeILinearForm u A x = ∑ i : Fin p, (A i).eval x * u i x := rfl

@[simp, grind =] theorem typeILinearForm_zero {p : ℕ} (u : Fin p → ℝ → ℝ) (x : ℝ) :
    typeILinearForm u 0 x = 0 := by simp [typeILinearForm]

theorem typeILinearForm_add {p : ℕ} (u : Fin p → ℝ → ℝ) (A₁ A₂ : Fin p → ℝ[X]) (x : ℝ) :
    typeILinearForm u (A₁ + A₂) x = typeILinearForm u A₁ x + typeILinearForm u A₂ x := by
  simp [typeILinearForm, Polynomial.eval_add, add_mul, Finset.sum_add_distrib]

theorem typeILinearForm_smul {p : ℕ} (u : Fin p → ℝ → ℝ) (c : ℝ) (A : Fin p → ℝ[X]) (x : ℝ) :
    typeILinearForm u (c • A) x = c * typeILinearForm u A x := by
  simp [typeILinearForm, Polynomial.eval_smul, smul_eq_mul, mul_assoc, Finset.mul_sum]

/-- Type-II mixed linear form `B(x) = ∑ j, B^{(j)}(x) v_j(x)`. -/
def typeIILinearForm {q : ℕ} (v : Fin q → ℝ → ℝ) (B : Fin q → ℝ[X]) (x : ℝ) : ℝ :=
  ∑ j : Fin q, (B j).eval x * v j x

theorem typeIILinearForm_def {q : ℕ} (v : Fin q → ℝ → ℝ) (B : Fin q → ℝ[X]) (x : ℝ) :
    typeIILinearForm v B x = ∑ j : Fin q, (B j).eval x * v j x := rfl

@[simp, grind =] theorem typeIILinearForm_zero {q : ℕ} (v : Fin q → ℝ → ℝ) (x : ℝ) :
    typeIILinearForm v 0 x = 0 := by simp [typeIILinearForm]

theorem typeIILinearForm_add {q : ℕ} (v : Fin q → ℝ → ℝ) (B₁ B₂ : Fin q → ℝ[X]) (x : ℝ) :
    typeIILinearForm v (B₁ + B₂) x = typeIILinearForm v B₁ x + typeIILinearForm v B₂ x := by
  simp [typeIILinearForm, Polynomial.eval_add, add_mul, Finset.sum_add_distrib]

theorem typeIILinearForm_smul {q : ℕ} (v : Fin q → ℝ → ℝ) (c : ℝ) (B : Fin q → ℝ[X]) (x : ℝ) :
    typeIILinearForm v (c • B) x = c * typeIILinearForm v B x := by
  simp [typeIILinearForm, Polynomial.eval_smul, smul_eq_mul, mul_assoc, Finset.mul_sum]

namespace RankOneWeightSystem

variable {p q : ℕ} (W : RankOneWeightSystem p q)

/-- The `q × p` rank-one matrix of measures `dμ_{j,i} = v_j(x) u_i(x) dw|_Δ`. -/
noncomputable def measureMatrix : Matrix (Fin q) (Fin p) (Measure ℝ) :=
  Matrix.of fun j i ↦ (W.w.restrict W.Δ).withDensity fun x ↦ ENNReal.ofReal (W.v j x * W.u i x)

@[simp, grind =] theorem measureMatrix_apply (j : Fin q) (i : Fin p) :
    W.measureMatrix j i =
      (W.w.restrict W.Δ).withDensity fun x ↦ ENNReal.ofReal (W.v j x * W.u i x) := rfl

/-- Integrability of signed monomial moments `x^r u_i(x) v_j(x)` on `(Δ, w)`. -/
theorem integrableOn_pow_mul_weights (r : ℕ) (i : Fin p) (j : Fin q) :
    IntegrableOn (fun x : ℝ ↦ x ^ r * W.u i x * W.v j x) W.Δ W.w := by
  refine (W.integrableOn_abs_pow r i j).mono' ?_ ?_
  · exact ((measurable_id.pow_const r).aemeasurable.mul (W.aemeasurable_u i) |>.mul
      (W.aemeasurable_v j)).aestronglyMeasurable
  · filter_upwards [W.u_nonneg_ae i, W.v_nonneg_ae j] with x hu hv
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_of_nonneg hu, abs_of_nonneg hv]

/-- Integrability of `P(x) * Q(x) * u_i(x) * v_j(x)` on `(Δ, w)` for `P, Q : ℝ[X]`. -/
theorem integrableOn_eval_mul_eval (P Q : ℝ[X]) (i : Fin p) (j : Fin q) :
    IntegrableOn (fun x : ℝ ↦ P.eval x * Q.eval x * W.u i x * W.v j x) W.Δ W.w := by
  let R := P * Q
  have hR : HasMixedDegreeBound (fun _ : Fin 1 ↦ R.natDegree + 1) (fun _ ↦ R) := by
    rw [hasMixedDegreeBound_iff_natDegree]; intro _; exact ⟨by omega, fun _ ↦ le_rfl⟩
  have heq : (fun x : ℝ ↦ P.eval x * Q.eval x * W.u i x * W.v j x) =
      fun x : ℝ ↦ ∑ l ∈ range (R.natDegree + 1), R.coeff l * (x ^ l * W.u i x * W.v j x) := by
    ext x; have hmul : P.eval x * Q.eval x = R.eval x := (Polynomial.eval_mul).symm
    rw [hmul, hR.eval_eq_sum_range 0 x, Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun l _ ↦ by ring
  rw [heq]
  exact integrable_finsetSum _ fun l _ ↦ (W.integrableOn_pow_mul_weights l i j).const_mul _

theorem integrableOn_eval_mul_weights (P : ℝ[X]) (i : Fin p) (j : Fin q) :
    IntegrableOn (fun x : ℝ ↦ P.eval x * W.u i x * W.v j x) W.Δ W.w := by
  simpa using W.integrableOn_eval_mul_eval P 1 i j

theorem integrableOn_pow_mul_typeILinearForm (k : ℕ) (A : Fin p → ℝ[X]) (j : Fin q) :
    IntegrableOn (fun x : ℝ ↦ x ^ k * typeILinearForm W.u A x * W.v j x) W.Δ W.w := by
  have heq : (fun x : ℝ ↦ x ^ k * typeILinearForm W.u A x * W.v j x) =
      fun x : ℝ ↦ ∑ i : Fin p, ((Polynomial.X ^ k).eval x * (A i).eval x * W.u i x * W.v j x) := by
    ext x; simp only [typeILinearForm, Polynomial.eval_pow, Polynomial.eval_X, Finset.mul_sum,
      Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [heq]
  exact integrable_finsetSum _ fun i _ ↦ W.integrableOn_eval_mul_eval (Polynomial.X ^ k) (A i) i j

theorem integrableOn_pow_mul_typeIILinearForm (k : ℕ) (B : Fin q → ℝ[X]) (i : Fin p) :
    IntegrableOn (fun x : ℝ ↦ x ^ k * typeIILinearForm W.v B x * W.u i x) W.Δ W.w := by
  have heq : (fun x : ℝ ↦ x ^ k * typeIILinearForm W.v B x * W.u i x) =
      fun x : ℝ ↦ ∑ j : Fin q, ((Polynomial.X ^ k).eval x * (B j).eval x * W.u i x * W.v j x) := by
    ext x; simp only [typeIILinearForm, Polynomial.eval_pow, Polynomial.eval_X, Finset.mul_sum,
      Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [heq]
  exact integrable_finsetSum _ fun j _ ↦ W.integrableOn_eval_mul_eval (Polynomial.X ^ k) (B j) i j

theorem integrableOn_eval_mul_linearForms (Q : ℝ[X]) (A : Fin p → ℝ[X]) (B : Fin q → ℝ[X]) :
    IntegrableOn
      (fun x : ℝ ↦ Q.eval x * typeILinearForm W.u A x * typeIILinearForm W.v B x) W.Δ W.w := by
  have heq : (fun x : ℝ ↦ Q.eval x * typeILinearForm W.u A x * typeIILinearForm W.v B x) =
      fun x : ℝ ↦ ∑ j : Fin q, ∑ i : Fin p,
        ((Q * A i).eval x * (B j).eval x * W.u i x * W.v j x) := by
    ext x
    simp only [typeILinearForm, typeIILinearForm, Polynomial.eval_mul, Finset.mul_sum,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [heq]
  exact integrable_finsetSum _ fun j _ ↦
    integrable_finsetSum _ fun i _ ↦ W.integrableOn_eval_mul_eval (Q * A i) (B j) i j

theorem integrableOn_typeILinearForm_mul_typeIILinearForm
    (A : Fin p → ℝ[X]) (B : Fin q → ℝ[X]) :
    IntegrableOn (fun x : ℝ ↦ typeILinearForm W.u A x * typeIILinearForm W.v B x) W.Δ W.w := by
  simpa using W.integrableOn_eval_mul_linearForms 1 A B

/-- Set integral identity with respect to `W.measureMatrix j i`. -/
theorem setIntegral_measureMatrix (j : Fin q) (i : Fin p) (g : ℝ → ℝ) :
    ∫ x in W.Δ, g x ∂(W.measureMatrix j i) =
      ∫ x in W.Δ, g x * W.u i x * W.v j x ∂W.w := by
  let ρ : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (W.v j x * W.u i x)
  have hρ_meas : AEMeasurable ρ (W.w.restrict W.Δ) :=
    ((W.aemeasurable_v j).mul (W.aemeasurable_u i)).ennreal_ofReal
  have hρ_top : ∀ᵐ x : ℝ ∂(W.w.restrict W.Δ), ρ x < ∞ :=
    ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
  rw [measureMatrix_apply, restrict_withDensity W.measurableSet_Δ,
    Measure.restrict_restrict W.measurableSet_Δ, Set.inter_self,
    integral_withDensity_eq_integral_toReal_smul₀ hρ_meas hρ_top g]
  refine integral_congr_ae ?_
  filter_upwards [W.u_nonneg_ae i, W.v_nonneg_ae j] with x hu hv
  simp only [ρ, smul_eq_mul, ENNReal.toReal_ofReal (mul_nonneg hv hu)]; ring

end RankOneWeightSystem

/-- Rank-one Type-I mixed orthogonality with respect to `W`. -/
def IsRankOneTypeI {p q : ℕ} (W : RankOneWeightSystem p q)
    (n : Fin p → ℕ) (m : Fin q → ℕ) (A : Fin p → ℝ[X]) : Prop :=
  HasMixedDegreeBound n A ∧
    ∀ (j : Fin q) (k : ℕ), k < m j →
      ∫ x in W.Δ, x ^ k * typeILinearForm W.u A x * W.v j x ∂W.w = 0

theorem isRankOneTypeI_def {p q : ℕ} (W : RankOneWeightSystem p q)
    (n : Fin p → ℕ) (m : Fin q → ℕ) (A : Fin p → ℝ[X]) :
    IsRankOneTypeI W n m A ↔
      HasMixedDegreeBound n A ∧
        ∀ (j : Fin q) (k : ℕ), k < m j →
          ∫ x in W.Δ, x ^ k * typeILinearForm W.u A x * W.v j x ∂W.w = 0 := Iff.rfl

/-- Rank-one Type-II mixed orthogonality with respect to `W`. -/
def IsRankOneTypeII {p q : ℕ} (W : RankOneWeightSystem p q)
    (n : Fin p → ℕ) (m : Fin q → ℕ) (B : Fin q → ℝ[X]) : Prop :=
  HasMixedDegreeBound m B ∧
    ∀ (i : Fin p) (k : ℕ), k < n i →
      ∫ x in W.Δ, x ^ k * typeIILinearForm W.v B x * W.u i x ∂W.w = 0

theorem isRankOneTypeII_def {p q : ℕ} (W : RankOneWeightSystem p q)
    (n : Fin p → ℕ) (m : Fin q → ℕ) (B : Fin q → ℝ[X]) :
    IsRankOneTypeII W n m B ↔
      HasMixedDegreeBound m B ∧
        ∀ (i : Fin p) (k : ℕ), k < n i →
          ∫ x in W.Δ, x ^ k * typeIILinearForm W.v B x * W.u i x ∂W.w = 0 := Iff.rfl

/-- Equivalence between `IsRankOneTypeI` and `IsMixedTypeIPoly` for `W.measureMatrix`. -/
theorem isRankOneTypeI_iff_isMixedTypeIPoly {p q : ℕ} (W : RankOneWeightSystem p q)
    (n : Fin p → ℕ) (m : Fin q → ℕ) (A : Fin p → ℝ[X]) :
    IsRankOneTypeI W n m A ↔ IsMixedTypeIPoly W.Δ W.measureMatrix n m A := by
  refine and_congr_right' (forall_congr' fun j ↦ forall_congr' fun k ↦ imp_congr_right fun _ ↦ ?_)
  have hsum : ∫ x in W.Δ, x ^ k * typeILinearForm W.u A x * W.v j x ∂W.w =
      ∑ i : Fin p, ∫ x in W.Δ, (A i).eval x * x ^ k ∂(W.measureMatrix j i) := by
    have heq : (fun x : ℝ ↦ x ^ k * typeILinearForm W.u A x * W.v j x) =
        fun x : ℝ ↦ ∑ i : Fin p, (((A i).eval x * x ^ k) * W.u i x * W.v j x) := by
      ext x; simp only [typeILinearForm, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [heq, integral_finsetSum]
    · refine Finset.sum_congr rfl fun i _ ↦ (W.setIntegral_measureMatrix j i _).symm
    · intro i _
      refine (W.integrableOn_eval_mul_eval (A i) (Polynomial.X ^ k) i j).congr_fun_ae
        (ae_of_all _ fun x ↦ ?_)
      simp only [Polynomial.eval_pow, Polynomial.eval_X]
  rw [hsum]

/-- Equivalence between `IsRankOneTypeII` and `IsMixedTypeIIPoly` for `W.measureMatrix`. -/
theorem isRankOneTypeII_iff_isMixedTypeIIPoly {p q : ℕ} (W : RankOneWeightSystem p q)
    (n : Fin p → ℕ) (m : Fin q → ℕ) (B : Fin q → ℝ[X]) :
    IsRankOneTypeII W n m B ↔ IsMixedTypeIIPoly W.Δ W.measureMatrix n m B := by
  refine and_congr_right' (forall_congr' fun i ↦ forall_congr' fun k ↦ imp_congr_right fun _ ↦ ?_)
  have hsum : ∫ x in W.Δ, x ^ k * typeIILinearForm W.v B x * W.u i x ∂W.w =
      ∑ j : Fin q, ∫ x in W.Δ, (B j).eval x * x ^ k ∂(W.measureMatrix j i) := by
    have heq : (fun x : ℝ ↦ x ^ k * typeIILinearForm W.v B x * W.u i x) =
        fun x : ℝ ↦ ∑ j : Fin q, (((B j).eval x * x ^ k) * W.u i x * W.v j x) := by
      ext x; simp only [typeIILinearForm, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [heq, integral_finsetSum]
    · refine Finset.sum_congr rfl fun j _ ↦ (W.setIntegral_measureMatrix j i _).symm
    · intro j _
      refine (W.integrableOn_eval_mul_eval (B j) (Polynomial.X ^ k) i j).congr_fun_ae
        (ae_of_all _ fun x ↦ ?_)
      simp only [Polynomial.eval_pow, Polynomial.eval_X]
  rw [hsum]

/-- The `ℝ`-submodule of Type-I polynomial tuples `{A | IsRankOneTypeI W n m A}`. -/
noncomputable def rankOneTypeISubmodule {p q : ℕ} (W : RankOneWeightSystem p q)
    (n : Fin p → ℕ) (m : Fin q → ℕ) : Submodule ℝ (Fin p → ℝ[X]) where
  carrier := {A | IsRankOneTypeI W n m A}
  zero_mem' := ⟨fun _ ↦ Submodule.zero_mem _, fun _ _ _ ↦ by simp⟩
  add_mem' {A₁ A₂} h₁ h₂ := by
    refine ⟨fun i ↦ Submodule.add_mem _ (h₁.1 i) (h₂.1 i), fun j k hk ↦ ?_⟩
    have heq : (fun x : ℝ ↦ x ^ k * typeILinearForm W.u (A₁ + A₂) x * W.v j x) =
        fun x : ℝ ↦ (x ^ k * typeILinearForm W.u A₁ x * W.v j x) +
          (x ^ k * typeILinearForm W.u A₂ x * W.v j x) := by
      ext x; simp [typeILinearForm_add]; ring
    rw [heq, integral_add (W.integrableOn_pow_mul_typeILinearForm k A₁ j)
      (W.integrableOn_pow_mul_typeILinearForm k A₂ j), h₁.2 j k hk, h₂.2 j k hk, add_zero]
  smul_mem' c {A} hA := by
    refine ⟨fun i ↦ Submodule.smul_mem _ c (hA.1 i), fun j k hk ↦ ?_⟩
    have heq : (fun x : ℝ ↦ x ^ k * typeILinearForm W.u (c • A) x * W.v j x) =
        fun x : ℝ ↦ c * (x ^ k * typeILinearForm W.u A x * W.v j x) := by
      ext x; simp [typeILinearForm_smul]; ring
    rw [heq, integral_const_mul, hA.2 j k hk, mul_zero]

@[simp, grind =] theorem mem_rankOneTypeISubmodule {p q : ℕ} (W : RankOneWeightSystem p q)
    {n : Fin p → ℕ} {m : Fin q → ℕ} {A : Fin p → ℝ[X]} :
    A ∈ rankOneTypeISubmodule W n m ↔ IsRankOneTypeI W n m A := Iff.rfl

/-- The `ℝ`-submodule of Type-II polynomial tuples `{B | IsRankOneTypeII W n m B}`. -/
noncomputable def rankOneTypeIISubmodule {p q : ℕ} (W : RankOneWeightSystem p q)
    (n : Fin p → ℕ) (m : Fin q → ℕ) : Submodule ℝ (Fin q → ℝ[X]) where
  carrier := {B | IsRankOneTypeII W n m B}
  zero_mem' := ⟨fun _ ↦ Submodule.zero_mem _, fun _ _ _ ↦ by simp⟩
  add_mem' {B₁ B₂} h₁ h₂ := by
    refine ⟨fun j ↦ Submodule.add_mem _ (h₁.1 j) (h₂.1 j), fun i k hk ↦ ?_⟩
    have heq : (fun x : ℝ ↦ x ^ k * typeIILinearForm W.v (B₁ + B₂) x * W.u i x) =
        fun x : ℝ ↦ (x ^ k * typeIILinearForm W.v B₁ x * W.u i x) +
          (x ^ k * typeIILinearForm W.v B₂ x * W.u i x) := by
      ext x; simp [typeIILinearForm_add]; ring
    rw [heq, integral_add (W.integrableOn_pow_mul_typeIILinearForm k B₁ i)
      (W.integrableOn_pow_mul_typeIILinearForm k B₂ i), h₁.2 i k hk, h₂.2 i k hk, add_zero]
  smul_mem' c {B} hB := by
    refine ⟨fun j ↦ Submodule.smul_mem _ c (hB.1 j), fun i k hk ↦ ?_⟩
    have heq : (fun x : ℝ ↦ x ^ k * typeIILinearForm W.v (c • B) x * W.u i x) =
        fun x : ℝ ↦ c * (x ^ k * typeIILinearForm W.v B x * W.u i x) := by
      ext x; simp [typeIILinearForm_smul]; ring
    rw [heq, integral_const_mul, hB.2 i k hk, mul_zero]

@[simp, grind =] theorem mem_rankOneTypeIISubmodule {p q : ℕ} (W : RankOneWeightSystem p q)
    {n : Fin p → ℕ} {m : Fin q → ℕ} {B : Fin q → ℝ[X]} :
    B ∈ rankOneTypeIISubmodule W n m ↔ IsRankOneTypeII W n m B := Iff.rfl

/-- Flattened basis function `(i, k) ↦ (t ↦ t^k * u_i(t))` of an AT system. -/
def atBasisFun {d : ℕ} (u : Fin d → ℝ → ℝ) (n : Fin d → ℕ)
    (a : Fin (multiIndexModulus n)) (t : ℝ) : ℝ :=
  let ik := finSigmaFinEquiv.symm a
  t ^ (ik.2 : ℕ) * u ik.1 t

theorem atBasisFun_def {d : ℕ} (u : Fin d → ℝ → ℝ) (n : Fin d → ℕ)
    (a : Fin (multiIndexModulus n)) (t : ℝ) :
    atBasisFun u n a t =
      t ^ ((finSigmaFinEquiv.symm a).2 : ℕ) * u (finSigmaFinEquiv.symm a).1 t := rfl

@[simp, grind =] theorem atBasisFun_finSigmaFinEquiv {d : ℕ} (u : Fin d → ℝ → ℝ) (n : Fin d → ℕ)
    (i : Fin d) (k : Fin (n i)) (t : ℝ) :
    atBasisFun u n (finSigmaFinEquiv ⟨i, k⟩) t = t ^ (k : ℕ) * u i t := by
  change t ^ ((finSigmaFinEquiv.symm (finSigmaFinEquiv (⟨i, k⟩ : Σ i, Fin (n i)))).2 : ℕ) *
      u (finSigmaFinEquiv.symm (finSigmaFinEquiv (⟨i, k⟩ : Σ i, Fin (n i)))).1 t = _
  rw [finSigmaFinEquiv.symm_apply_apply]

/-- Generalized collocation matrix `(x_b^k u_i(x_b))` associated with `(u, n)`. -/
def atCollocationMatrix {d : ℕ} (u : Fin d → ℝ → ℝ) (n : Fin d → ℕ)
    (x : Fin (multiIndexModulus n) → ℝ) :
    Matrix (Fin (multiIndexModulus n)) (Fin (multiIndexModulus n)) ℝ :=
  Matrix.of fun a b ↦ atBasisFun u n a (x b)

@[simp, grind =] theorem atCollocationMatrix_apply {d : ℕ} (u : Fin d → ℝ → ℝ) (n : Fin d → ℕ)
    (x : Fin (multiIndexModulus n) → ℝ) (a b : Fin (multiIndexModulus n)) :
    atCollocationMatrix u n x a b = atBasisFun u n a (x b) := rfl

/-- Linear-form expansion of flattened coefficient dot products against `atBasisFun`. -/
theorem sum_coeff_mul_atBasisFun {d : ℕ} (u : Fin d → ℝ → ℝ) (n : Fin d → ℕ)
    (P : mixedDegreeSubmodule ℝ n) (t : ℝ) :
    (∑ a : Fin (multiIndexModulus n), mixedDegreeEquiv ℝ n P a * atBasisFun u n a t) =
      typeILinearForm u P.1 t := by
  rw [← finSigmaFinEquiv.sum_comp (fun a ↦ mixedDegreeEquiv ℝ n P a * atBasisFun u n a t),
    Fintype.sum_sigma]
  simp only [typeILinearForm, mixedDegreeEquiv_apply, atBasisFun_finSigmaFinEquiv]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [(mem_mixedDegreeSubmodule.mp P.2).eval_eq_sum_fin i t, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

theorem sum_coeff_mul_atBasisFun_typeII {q : ℕ} (v : Fin q → ℝ → ℝ) (m : Fin q → ℕ)
    (B : mixedDegreeSubmodule ℝ m) (t : ℝ) :
    (∑ a : Fin (multiIndexModulus m), mixedDegreeEquiv ℝ m B a * atBasisFun v m a t) =
      typeIILinearForm v B.1 t :=
  sum_coeff_mul_atBasisFun v m B t

/-- A tuple `u : Fin d → ℝ → ℝ` is an **Algebraic Chebyshev (AT) system** on `S ⊆ ℝ` if `S` is
convex, each `u i` is continuous on `S`, and for every `n : Fin d → ℕ` and every `StrictMono`
`x : Fin |n| → ℝ` in `S`, `(atCollocationMatrix u n x).det ≠ 0`. -/
def IsATSystemOn {d : ℕ} (u : Fin d → ℝ → ℝ) (S : Set ℝ) : Prop :=
  Convex ℝ S ∧ (∀ i : Fin d, ContinuousOn (u i) S) ∧
    ∀ (n : Fin d → ℕ) (x : Fin (multiIndexModulus n) → ℝ),
      (∀ b, x b ∈ S) → StrictMono x → (atCollocationMatrix u n x).det ≠ 0

theorem isATSystemOn_def {d : ℕ} (u : Fin d → ℝ → ℝ) (S : Set ℝ) :
    IsATSystemOn u S ↔
      Convex ℝ S ∧ (∀ i : Fin d, ContinuousOn (u i) S) ∧
        ∀ (n : Fin d → ℕ) (x : Fin (multiIndexModulus n) → ℝ),
          (∀ b, x b ∈ S) → StrictMono x → (atCollocationMatrix u n x).det ≠ 0 := Iff.rfl

/-- Zero-count characterization of `IsATSystemOn`: no nonzero linear form `∑ i, P_i(t) u_i(t)`
with `deg P_i < n_i` vanishes at `|n|` distinct points of `S`. -/
theorem isATSystemOn_iff_no_zeros {d : ℕ} {u : Fin d → ℝ → ℝ} {S : Set ℝ} :
    IsATSystemOn u S ↔
      Convex ℝ S ∧ (∀ i : Fin d, ContinuousOn (u i) S) ∧
        ∀ (n : Fin d → ℕ) (P : Fin d → ℝ[X]),
          HasMixedDegreeBound n P → P ≠ 0 →
          ∀ x : Fin (multiIndexModulus n) → ℝ,
            (∀ b, x b ∈ S) → StrictMono x → ∃ b, typeILinearForm u P (x b) ≠ 0 := by
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun hdet n P hP hP_ne x hxS hmono ↦ ?_,
    fun hno n x hxS hmono hdet0 ↦ ?_⟩
  · by_contra hall; push Not at hall
    let Psub : mixedDegreeSubmodule ℝ n := ⟨P, mem_mixedDegreeSubmodule.mpr hP⟩
    let c : Fin (multiIndexModulus n) → ℝ := mixedDegreeEquiv ℝ n Psub
    have hc_ne : c ≠ 0 := fun hc0 ↦
      hP_ne (congrArg Subtype.val ((mixedDegreeEquiv ℝ n).map_eq_zero_iff.mp hc0))
    have hvec : c ᵥ* atCollocationMatrix u n x = 0 := by
      ext b; simp only [Matrix.vecMul, dotProduct, atCollocationMatrix_apply, Pi.zero_apply]
      rw [sum_coeff_mul_atBasisFun u n Psub (x b), hall b]
    exact hc_ne (Matrix.eq_zero_of_vecMul_eq_zero (hdet n x hxS hmono) hvec)
  · obtain ⟨c, hc_ne, hvec⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hdet0
    let Psub : mixedDegreeSubmodule ℝ n := (mixedDegreeEquiv ℝ n).symm c
    have hP_ne : Psub.1 ≠ 0 := fun h0 ↦
      hc_ne (by
        have hsub0 : Psub = 0 := Subtype.ext h0
        simpa [Psub] using congrArg (mixedDegreeEquiv ℝ n) hsub0)
    obtain ⟨b, hb⟩ := hno n Psub.1 (mem_mixedDegreeSubmodule.mp Psub.2) hP_ne x hxS hmono
    apply hb
    have hb0 := congrFun hvec b
    simp only [Matrix.vecMul, dotProduct, atCollocationMatrix_apply, Pi.zero_apply] at hb0
    have hc_eq : mixedDegreeEquiv ℝ n Psub = c := (mixedDegreeEquiv ℝ n).apply_symm_apply c
    rw [← sum_coeff_mul_atBasisFun u n Psub (x b), hc_eq, hb0]

/-- **Andréief's integral identity** on `(Δ, w)` with σ-finite restriction `w.restrict Δ`. -/
theorem andreief_identity {N : ℕ} {Δ : Set ℝ} {w : Measure ℝ} [SigmaFinite (w.restrict Δ)]
    {f g : Fin N → ℝ → ℝ}
    (hfg : ∀ a b : Fin N, IntegrableOn (fun t : ℝ ↦ f a t * g b t) Δ w) :
    ∫ x : Fin N → ℝ,
        (Matrix.of fun a b : Fin N ↦ f a (x b)).det *
          (Matrix.of fun a b : Fin N ↦ g a (x b)).det
        ∂(Measure.pi fun _ : Fin N ↦ w.restrict Δ) =
      (N.factorial : ℝ) * (Matrix.of fun a b : Fin N ↦ ∫ t in Δ, f a t * g b t ∂w).det := by
  let μ := Measure.pi fun _ : Fin N ↦ w.restrict Δ
  have hexp (x : Fin N → ℝ) :
      (Matrix.of fun a b : Fin N ↦ f a (x b)).det *
          (Matrix.of fun a b : Fin N ↦ g a (x b)).det =
        ∑ σ : Equiv.Perm (Fin N), ∑ τ : Equiv.Perm (Fin N),
          ((Equiv.Perm.sign σ : ℝ) * (Equiv.Perm.sign τ : ℝ)) *
            ∏ j : Fin N, (f (σ j) (x j) * g (τ j) (x j)) := by
    rw [Matrix.det_apply, Matrix.det_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun τ _ ↦ ?_
    simp only [Matrix.of_apply, Units.smul_def, zsmul_eq_mul, Finset.prod_mul_distrib]; ring
  have hint (σ τ : Equiv.Perm (Fin N)) :
      Integrable (fun x : Fin N → ℝ ↦
        ((Equiv.Perm.sign σ : ℝ) * (Equiv.Perm.sign τ : ℝ)) *
          ∏ j : Fin N, (f (σ j) (x j) * g (τ j) (x j))) μ :=
    (Integrable.fintype_prod fun j ↦ hfg (σ j) (τ j)).const_mul _
  simp_rw [hexp]
  rw [integral_finsetSum _ fun σ _ ↦ integrable_finsetSum _ fun τ _ ↦ hint σ τ]
  have hterm (σ : Equiv.Perm (Fin N)) :
      ∫ x : Fin N → ℝ,
          (∑ τ : Equiv.Perm (Fin N),
            ((Equiv.Perm.sign σ : ℝ) * (Equiv.Perm.sign τ : ℝ)) *
              ∏ j : Fin N, (f (σ j) (x j) * g (τ j) (x j))) ∂μ =
        (Matrix.of fun a b : Fin N ↦ ∫ t in Δ, f a t * g b t ∂w).det := by
    rw [integral_finsetSum _ fun τ _ ↦ hint σ τ]
    have hinner (τ : Equiv.Perm (Fin N)) :
        ∫ x : Fin N → ℝ,
            (((Equiv.Perm.sign σ : ℝ) * (Equiv.Perm.sign τ : ℝ)) *
              ∏ j : Fin N, (f (σ j) (x j) * g (τ j) (x j))) ∂μ =
          ((Equiv.Perm.sign σ : ℝ) * (Equiv.Perm.sign τ : ℝ)) *
            ∏ j : Fin N, ∫ t in Δ, f (σ j) t * g (τ j) t ∂w := by
      rw [integral_const_mul]; congr 1
      exact MeasureTheory.integral_fintype_prod_eq_prod
        (μ := fun _ : Fin N ↦ w.restrict Δ)
        (fun (j : Fin N) (t : ℝ) ↦ f (σ j) t * g (τ j) t)
    simp_rw [hinner]
    rw [← Matrix.det_transpose, Matrix.det_apply]
    refine Fintype.sum_equiv (Equiv.mulRight σ).symm _ _ fun τ ↦ ?_
    simp only [Equiv.mulRight_symm_apply, Matrix.transpose_apply, Matrix.of_apply,
      Units.smul_def, zsmul_eq_mul]
    have hsign : (Equiv.Perm.sign σ : ℝ) * (Equiv.Perm.sign τ : ℝ) =
        (Equiv.Perm.sign (τ * σ⁻¹) : ℝ) := by
      rw [map_mul, map_inv, Units.val_mul, Int.cast_mul, mul_comm]
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs]
    rw [hsign]; congr 1; exact Fintype.prod_equiv σ _ _ fun j ↦ by simp
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

/-- Mixed moment matrix `M_{a,b} = ∫_Δ x^{k + l} u_i(x) v_j(x) dw(x)` of size `|m| × |n|`. -/
noncomputable def mixedMomentMatrix {p q : ℕ} (W : RankOneWeightSystem p q)
    (n : Fin p → ℕ) (m : Fin q → ℕ) :
    Matrix (Fin (multiIndexModulus m)) (Fin (multiIndexModulus n)) ℝ :=
  Matrix.of fun a b ↦ ∫ x in W.Δ, atBasisFun W.v m a x * atBasisFun W.u n b x ∂W.w

@[simp, grind =] theorem mixedMomentMatrix_apply {p q : ℕ} (W : RankOneWeightSystem p q)
    (n : Fin p → ℕ) (m : Fin q → ℕ)
    (a : Fin (multiIndexModulus m)) (b : Fin (multiIndexModulus n)) :
    mixedMomentMatrix W n m a b =
      ∫ x in W.Δ, atBasisFun W.v m a x * atBasisFun W.u n b x ∂W.w := rfl

theorem mixedMomentMatrix_apply_finSigmaFinEquiv {p q : ℕ} (W : RankOneWeightSystem p q)
    (n : Fin p → ℕ) (m : Fin q → ℕ)
    (j : Fin q) (l : Fin (m j)) (i : Fin p) (k : Fin (n i)) :
    mixedMomentMatrix W n m (finSigmaFinEquiv ⟨j, l⟩) (finSigmaFinEquiv ⟨i, k⟩) =
      ∫ x in W.Δ, x ^ ((k : ℕ) + (l : ℕ)) * W.u i x * W.v j x ∂W.w := by
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [atBasisFun_finSigmaFinEquiv W.v m j l x, atBasisFun_finSigmaFinEquiv W.u n i k x, pow_add]
  ring

/-- Matrix-vector characterization of Type-I mixed orthogonality. -/
theorem isRankOneTypeI_iff_mulVec_eq_zero {p q : ℕ} (W : RankOneWeightSystem p q)
    (n : Fin p → ℕ) (m : Fin q → ℕ) (A : mixedDegreeSubmodule ℝ n) :
    IsRankOneTypeI W n m A.1 ↔
      mixedMomentMatrix W n m *ᵥ mixedDegreeEquiv ℝ n A = 0 := by
  have hrow (a : Fin (multiIndexModulus m)) :
      (mixedMomentMatrix W n m *ᵥ mixedDegreeEquiv ℝ n A) a =
        ∫ x in W.Δ, atBasisFun W.v m a x * typeILinearForm W.u A.1 x ∂W.w := by
    simp only [Matrix.mulVec, dotProduct, mixedMomentMatrix_apply]
    have hint : ∀ b : Fin (multiIndexModulus n),
        IntegrableOn
          (fun x : ℝ ↦ mixedDegreeEquiv ℝ n A b * (atBasisFun W.v m a x * atBasisFun W.u n b x))
          W.Δ W.w := by
      intro b
      obtain ⟨⟨j, l⟩, rfl⟩ := finSigmaFinEquiv.surjective a
      obtain ⟨⟨i, k⟩, rfl⟩ := finSigmaFinEquiv.surjective b
      have h0 : IntegrableOn
          (fun x : ℝ ↦ mixedDegreeEquiv ℝ n A (finSigmaFinEquiv ⟨i, k⟩) *
            (x ^ ((k : ℕ) + (l : ℕ)) * W.u i x * W.v j x)) W.Δ W.w :=
        (W.integrableOn_pow_mul_weights ((k : ℕ) + (l : ℕ)) i j).const_mul _
      have heq : (fun x : ℝ ↦ mixedDegreeEquiv ℝ n A (finSigmaFinEquiv ⟨i, k⟩) *
            (atBasisFun W.v m (finSigmaFinEquiv ⟨j, l⟩) x *
              atBasisFun W.u n (finSigmaFinEquiv ⟨i, k⟩) x)) =
          fun x : ℝ ↦ mixedDegreeEquiv ℝ n A (finSigmaFinEquiv ⟨i, k⟩) *
            (x ^ ((k : ℕ) + (l : ℕ)) * W.u i x * W.v j x) := by
        ext x; rw [atBasisFun_finSigmaFinEquiv, atBasisFun_finSigmaFinEquiv, pow_add]; ring
      rwa [heq]
    have hpull : (∑ b : Fin (multiIndexModulus n),
          (∫ x in W.Δ, atBasisFun W.v m a x * atBasisFun W.u n b x ∂W.w) *
            mixedDegreeEquiv ℝ n A b) =
        ∑ b : Fin (multiIndexModulus n),
          ∫ x in W.Δ, mixedDegreeEquiv ℝ n A b *
            (atBasisFun W.v m a x * atBasisFun W.u n b x) ∂W.w := by
      refine Finset.sum_congr rfl fun b _ ↦ ?_; rw [mul_comm, ← integral_const_mul]
    rw [hpull, ← integral_finsetSum _ fun b _ ↦ hint b]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    have hlin : (∑ b : Fin (multiIndexModulus n),
          mixedDegreeEquiv ℝ n A b * (atBasisFun W.v m a x * atBasisFun W.u n b x)) =
        atBasisFun W.v m a x * typeILinearForm W.u A.1 x := by
      rw [← sum_coeff_mul_atBasisFun W.u n A x, Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ ↦ by ring
    exact hlin
  refine ⟨fun hA ↦ ?_, fun hvec ↦ ⟨mem_mixedDegreeSubmodule.mp A.2, fun j k hk ↦ ?_⟩⟩
  · ext a; obtain ⟨⟨j, l⟩, rfl⟩ := finSigmaFinEquiv.surjective a
    rw [hrow, Pi.zero_apply]
    have heq : (fun x : ℝ ↦ atBasisFun W.v m (finSigmaFinEquiv ⟨j, l⟩) x *
          typeILinearForm W.u A.1 x) =
        fun x : ℝ ↦ x ^ (l : ℕ) * typeILinearForm W.u A.1 x * W.v j x := by
      ext x; rw [atBasisFun_finSigmaFinEquiv]; ring
    rw [heq]; exact hA.2 j (l : ℕ) l.2
  · have ha := congrFun hvec (finSigmaFinEquiv ⟨j, ⟨k, hk⟩⟩)
    rw [hrow, Pi.zero_apply] at ha
    have heq : (fun x : ℝ ↦ x ^ k * typeILinearForm W.u A.1 x * W.v j x) =
        fun x : ℝ ↦ atBasisFun W.v m (finSigmaFinEquiv ⟨j, ⟨k, hk⟩⟩) x *
          typeILinearForm W.u A.1 x := by
      ext x; rw [atBasisFun_finSigmaFinEquiv]; ring
    rw [heq, ha]

/-- Dual transposition `W.swap` interchanging `(u, p)` and `(v, q)`. -/
def RankOneWeightSystem.swap {p q : ℕ} (W : RankOneWeightSystem p q) :
    RankOneWeightSystem q p where
  Δ := W.Δ
  measurableSet_Δ := W.measurableSet_Δ
  w := W.w
  u := W.v
  v := W.u
  aemeasurable_u := W.aemeasurable_v
  aemeasurable_v := W.aemeasurable_u
  u_nonneg_ae := W.v_nonneg_ae
  v_nonneg_ae := W.u_nonneg_ae
  integrableOn_abs_pow r j i := by
    refine (W.integrableOn_abs_pow r i j).congr_fun_ae ?_
    filter_upwards with x; ring

@[simp] theorem mixedMomentMatrix_swap {p q : ℕ} (W : RankOneWeightSystem p q)
    (n : Fin p → ℕ) (m : Fin q → ℕ) :
    mixedMomentMatrix W.swap m n = (mixedMomentMatrix W n m)ᵀ := by
  ext a b
  simp only [mixedMomentMatrix_apply, Matrix.transpose_apply, RankOneWeightSystem.swap]
  exact integral_congr_ae (ae_of_all _ fun x ↦ mul_comm _ _)

@[simp] theorem isRankOneTypeII_iff_swap_typeI {p q : ℕ} (W : RankOneWeightSystem p q)
    (n : Fin p → ℕ) (m : Fin q → ℕ) (B : Fin q → ℝ[X]) :
    IsRankOneTypeII W n m B ↔ IsRankOneTypeI W.swap m n B := Iff.rfl

/-- Matrix-vector characterization of Type-II mixed orthogonality. -/
theorem isRankOneTypeII_iff_vecMul_eq_zero {p q : ℕ} (W : RankOneWeightSystem p q)
    (n : Fin p → ℕ) (m : Fin q → ℕ) (B : mixedDegreeSubmodule ℝ m) :
    IsRankOneTypeII W n m B.1 ↔
      mixedDegreeEquiv ℝ m B ᵥ* mixedMomentMatrix W n m = 0 := by
  rw [isRankOneTypeII_iff_swap_typeI, isRankOneTypeI_iff_mulVec_eq_zero, mixedMomentMatrix_swap,
    Matrix.mulVec_transpose]

private def orderedSimplex (N : ℕ) (S : Set ℝ) : Set (Fin N → ℝ) :=
  {x : Fin N → ℝ | (∀ b, x b ∈ S) ∧ StrictMono x}

private lemma convex_orderedSimplex (N : ℕ) {S : Set ℝ} (hS : Convex ℝ S) :
    Convex ℝ (orderedSimplex N S) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun k ↦ hS (hx.1 k) (hy.1 k) ha hb hab, fun j k hjk ↦ ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    subst hb1; simp [hy.2 hjk]
  · rcases eq_or_lt_of_le hb with rfl | hb_pos
    · have ha1 : a = 1 := by linarith
      subst ha1; simp [hx.2 hjk]
    · exact add_lt_add (mul_lt_mul_of_pos_left (hx.2 hjk) ha_pos)
        (mul_lt_mul_of_pos_left (hy.2 hjk) hb_pos)

private lemma exists_strictMono_in_infinite (N : ℕ) {S : Set ℝ} (hS : S.Infinite) :
    ∃ x : Fin N → ℝ, (∀ b, x b ∈ S) ∧ StrictMono x := by
  obtain ⟨F, hFS, hFcard⟩ := hS.exists_subset_card_eq N
  let e : Fin N ≃o F := F.orderIsoOfFin hFcard
  exact ⟨fun b ↦ (e b : ℝ), fun b ↦ hFS (e b).2, fun a b hab ↦ e.strictMono hab⟩

private lemma continuousOn_det_atCollocationMatrix {d : ℕ} {u : Fin d → ℝ → ℝ} {S : Set ℝ}
    (hu : ∀ i : Fin d, ContinuousOn (u i) S) (n : Fin d → ℕ) :
    ContinuousOn (fun x : Fin (multiIndexModulus n) → ℝ ↦ (atCollocationMatrix u n x).det)
      (Set.univ.pi fun _ ↦ S) := by
  have hexp : (fun x : Fin (multiIndexModulus n) → ℝ ↦ (atCollocationMatrix u n x).det) =
      fun x ↦ ∑ σ : Equiv.Perm (Fin (multiIndexModulus n)),
        (Equiv.Perm.sign σ : ℝ) *
          ∏ b : Fin (multiIndexModulus n), atBasisFun u n (σ b) (x b) := by
    ext x; simp [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  rw [hexp]
  refine continuousOn_finsetSum Finset.univ fun σ _ ↦ continuousOn_const.mul ?_
  refine continuousOn_finsetProd Finset.univ fun b _ ↦ ?_
  simp only [atBasisFun_def]
  exact ((continuous_apply b).continuousOn.pow _).mul
    ((hu (finSigmaFinEquiv.symm (σ b)).1).comp (continuous_apply b).continuousOn
      fun x hx ↦ hx b (mem_univ b))

private lemma atCollocationMatrix_det_const_sign {d : ℕ} {u : Fin d → ℝ → ℝ} {S : Set ℝ}
    (hu : IsATSystemOn u S) (hS_inf : S.Infinite) (n : Fin d → ℕ) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      ∀ x ∈ orderedSimplex (multiIndexModulus n) S,
        0 < ε * (atCollocationMatrix u n x).det := by
  let Ω := orderedSimplex (multiIndexModulus n) S
  have hΩ_pre : IsPreconnected Ω := (convex_orderedSimplex _ hu.1).isPreconnected
  obtain ⟨x₀, hx₀S, hx₀_mono⟩ := exists_strictMono_in_infinite (multiIndexModulus n) hS_inf
  have hx₀ : x₀ ∈ Ω := ⟨hx₀S, hx₀_mono⟩
  let f : (Fin (multiIndexModulus n) → ℝ) → ℝ := fun x ↦ (atCollocationMatrix u n x).det
  have hf_cont : ContinuousOn f Ω :=
    (continuousOn_det_atCollocationMatrix hu.2.1 n).mono fun x hx b _ ↦ hx.1 b
  have hf_ne : ∀ x ∈ Ω, f x ≠ 0 := fun x hx ↦ hu.2.2 n x hx.1 hx.2
  rcases lt_or_gt_of_ne (hf_ne x₀ hx₀) with hneg | hpos
  · refine ⟨-1, Or.inr rfl, fun x hx ↦ ?_⟩
    by_contra hle; push Not at hle
    obtain ⟨y, hyΩ, hy0⟩ := hΩ_pre.intermediate_value hx₀ hx hf_cont ⟨hneg.le, by linarith⟩
    exact hf_ne y hyΩ hy0
  · refine ⟨1, Or.inl rfl, fun x hx ↦ ?_⟩
    by_contra hle; push Not at hle
    obtain ⟨y, hyΩ, hy0⟩ := hΩ_pre.intermediate_value hx hx₀ hf_cont ⟨by linarith, hpos.le⟩
    exact hf_ne y hyΩ hy0

/-- Hypothesis bundle certifying `(S, W)` is an admissible AT measure environment on `Δ`: `S ⊆ W.Δ`
is a measurable full-measure subset (`W.w (W.Δ \ S) = 0`) on which `W.w` has infinite support
(`∀ F : Finset ℝ, W.w (S \ ↑F) ≠ 0`) and `W.u`, `W.v` are AT systems. -/
structure AdmissibleATMeasure {p q : ℕ} (W : RankOneWeightSystem p q) (S : Set ℝ) : Prop where
  subset_Δ : S ⊆ W.Δ
  measurableSet_S : MeasurableSet S
  null_diff : W.w (W.Δ \ S) = 0
  infinite_support : ∀ F : Finset ℝ, W.w (S \ (F : Set ℝ)) ≠ 0
  sigmaFinite_restrict : SigmaFinite (W.w.restrict W.Δ)
  at_u : IsATSystemOn W.u S
  at_v : IsATSystemOn W.v S

namespace AdmissibleATMeasure

variable {p q : ℕ} {W : RankOneWeightSystem p q} {S : Set ℝ}

theorem swap (hAT : AdmissibleATMeasure W S) : AdmissibleATMeasure W.swap S where
  subset_Δ := hAT.subset_Δ
  measurableSet_S := hAT.measurableSet_S
  null_diff := hAT.null_diff
  infinite_support := hAT.infinite_support
  sigmaFinite_restrict := hAT.sigmaFinite_restrict
  at_u := hAT.at_v
  at_v := hAT.at_u

private lemma infinite_support_inter_S (hAT : AdmissibleATMeasure W S) :
    ((W.w.restrict S).support ∩ S).Infinite := by
  rw [← Set.not_finite]
  intro hfin
  let F : Finset ℝ := hfin.toFinset
  have hsub : S \ (F : Set ℝ) ⊆ ((W.w.restrict S).support)ᶜ := by
    intro x hx
    rw [Set.mem_sdiff, Finset.mem_coe, Set.Finite.mem_toFinset] at hx
    exact fun hsupp ↦ hx.2 ⟨hsupp, hx.1⟩
  have hzero : W.w (S \ (F : Set ℝ)) = 0 := by
    have h1 : (W.w.restrict S) (S \ (F : Set ℝ)) = 0 :=
      measure_mono_null hsub Measure.measure_compl_support
    rwa [Measure.restrict_apply (hAT.measurableSet_S.diff F.measurableSet),
      Set.inter_eq_self_of_subset_left Set.sdiff_subset] at h1
  exact hAT.infinite_support F hzero

theorem infinite_S (hAT : AdmissibleATMeasure W S) : S.Infinite :=
  hAT.infinite_support_inter_S.mono Set.inter_subset_right

private lemma restrict_eq_restrict_S (hAT : AdmissibleATMeasure W S) :
    W.w.restrict W.Δ = W.w.restrict S := by
  ext T hT; rw [Measure.restrict_apply hT, Measure.restrict_apply hT]
  have hsplit : T ∩ W.Δ = (T ∩ S) ∪ (T ∩ (W.Δ \ S)) := by
    ext x; have hsub := @hAT.subset_Δ x
    simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_sdiff]; tauto
  have hdisj : Disjoint (T ∩ S) (T ∩ (W.Δ \ S)) :=
    Set.disjoint_left.mpr fun _ hxS hxD ↦ hxD.2.2 hxS.2
  rw [hsplit, measure_union hdisj (hT.inter (W.measurableSet_Δ.diff hAT.measurableSet_S)),
    measure_mono_null Set.inter_subset_right hAT.null_diff, add_zero]

private lemma pi_orderedSimplex_pos (hAT : AdmissibleATMeasure W S) (N : ℕ) :
    0 < (Measure.pi fun _ : Fin N ↦ W.w.restrict S) (orderedSimplex N S) := by
  have _ : SigmaFinite (W.w.restrict W.Δ) := hAT.sigmaFinite_restrict
  have _ : SigmaFinite (W.w.restrict S) := hAT.restrict_eq_restrict_S ▸ hAT.sigmaFinite_restrict
  obtain ⟨x₀, hx₀, hx₀_mono⟩ := exists_strictMono_in_infinite N hAT.infinite_support_inter_S
  have hx₀_supp : ∀ b, x₀ b ∈ (W.w.restrict S).support := fun b ↦ (hx₀ b).1
  have hx₀S : ∀ b, x₀ b ∈ S := fun b ↦ (hx₀ b).2
  have hopen_lt : IsOpen {x : Fin N → ℝ | StrictMono x} := by
    have heq : {x : Fin N → ℝ | StrictMono x} =
        ⋂ p : {p : Fin N × Fin N // p.1 < p.2}, {x : Fin N → ℝ | x p.1.1 < x p.1.2} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Subtype.forall, Prod.forall, StrictMono]
    rw [heq]
    exact isOpen_iInter_of_finite fun p ↦
      isOpen_lt (continuous_apply p.1.1) (continuous_apply p.1.2)
  obtain ⟨r, hr_pos, hball⟩ := Metric.isOpen_iff.mp hopen_lt x₀ hx₀_mono
  let B : Fin N → Set ℝ := fun b ↦ Metric.ball (x₀ b) r ∩ S
  have hB_sub : Set.univ.pi B ⊆ orderedSimplex N S := by
    intro y hy
    refine ⟨fun b ↦ (hy b (mem_univ b)).2, hball ?_⟩
    rw [Metric.mem_ball, dist_pi_lt_iff hr_pos]
    exact fun b ↦ (hy b (mem_univ b)).1
  have hB_ne : ∀ b : Fin N, (W.w.restrict S) (B b) ≠ 0 := by
    intro b
    have hpos : 0 < (W.w.restrict S) (Metric.ball (x₀ b) r) :=
      (Measure.mem_support_iff_forall (x₀ b)).mp (hx₀_supp b) _
        (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr_pos))
    have heq : (W.w.restrict S) (B b) = (W.w.restrict S) (Metric.ball (x₀ b) r) := by
      rw [Measure.restrict_apply (Metric.isOpen_ball.measurableSet.inter hAT.measurableSet_S),
        Measure.restrict_apply Metric.isOpen_ball.measurableSet, Set.inter_assoc, Set.inter_self]
    rw [heq]
    exact hpos.ne'
  have hprod_pos : 0 < ∏ b : Fin N, (W.w.restrict S) (B b) :=
    pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun b _ ↦ hB_ne b)
  calc
    0 < ∏ b : Fin N, (W.w.restrict S) (B b) := hprod_pos
    _ = (Measure.pi fun _ : Fin N ↦ W.w.restrict S) (Set.univ.pi B) := (Measure.pi_pi _ B).symm
    _ ≤ (Measure.pi fun _ : Fin N ↦ W.w.restrict S) (orderedSimplex N S) := measure_mono hB_sub

end AdmissibleATMeasure

private lemma det_collocation_mul_comp_perm {p q : ℕ}
    (u : Fin p → ℝ → ℝ) (v : Fin q → ℝ → ℝ) (n : Fin p → ℕ) (m : Fin q → ℕ)
    {N : ℕ} (hn : multiIndexModulus n = N) (hm : multiIndexModulus m = N)
    (σ : Equiv.Perm (Fin N)) (x : Fin N → ℝ) :
    (Matrix.of fun a b : Fin N ↦ atBasisFun v m (finCongr hm.symm a) (x (σ b))).det *
        (Matrix.of fun a b : Fin N ↦ atBasisFun u n (finCongr hn.symm a) (x (σ b))).det =
      (Matrix.of fun a b : Fin N ↦ atBasisFun v m (finCongr hm.symm a) (x b)).det *
        (Matrix.of fun a b : Fin N ↦ atBasisFun u n (finCongr hn.symm a) (x b)).det := by
  let Mv : Matrix (Fin N) (Fin N) ℝ :=
    Matrix.of fun a b ↦ atBasisFun v m (finCongr hm.symm a) (x b)
  let Mu : Matrix (Fin N) (Fin N) ℝ :=
    Matrix.of fun a b ↦ atBasisFun u n (finCongr hn.symm a) (x b)
  have hv : (Matrix.of fun a b : Fin N ↦ atBasisFun v m (finCongr hm.symm a) (x (σ b))) =
      Mv.submatrix id σ := rfl
  have hu : (Matrix.of fun a b : Fin N ↦ atBasisFun u n (finCongr hn.symm a) (x (σ b))) =
      Mu.submatrix id σ := rfl
  rw [hv, hu, Matrix.det_permute' σ Mv, Matrix.det_permute' σ Mu]
  have hsign : (Equiv.Perm.sign σ : ℝ) * (Equiv.Perm.sign σ : ℝ) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs]
  calc
    ((Equiv.Perm.sign σ : ℝ) * Mv.det) * ((Equiv.Perm.sign σ : ℝ) * Mu.det) =
        ((Equiv.Perm.sign σ : ℝ) * (Equiv.Perm.sign σ : ℝ)) * (Mv.det * Mu.det) := by ring
    _ = Mv.det * Mu.det := by rw [hsign, one_mul]

/-- **Fidalgo–Medina–Mínguez square mixed moment determinant theorem**: under
`AdmissibleATMeasure W S`, for any `n : Fin p → ℕ` and `m : Fin q → ℕ` with `|n| = |m|`,
the square mixed moment matrix `mixedMomentMatrix W n m` has nonzero determinant. -/
theorem mixedMomentMatrix_det_ne_zero {p q : ℕ} {W : RankOneWeightSystem p q} {S : Set ℝ}
    (hAT : AdmissibleATMeasure W S) {n : Fin p → ℕ} {m : Fin q → ℕ}
    (hnm : multiIndexModulus m = multiIndexModulus n) :
    ((mixedMomentMatrix W n m).submatrix id (finCongr hnm)).det ≠ 0 := by
  let N := multiIndexModulus m
  have _ : SigmaFinite (W.w.restrict W.Δ) := hAT.sigmaFinite_restrict
  have _ : SigmaFinite (W.w.restrict S) := hAT.restrict_eq_restrict_S ▸ hAT.sigmaFinite_restrict
  let f : Fin N → ℝ → ℝ := fun a t ↦ atBasisFun W.v m a t
  let g : Fin N → ℝ → ℝ := fun b t ↦ atBasisFun W.u n (finCongr hnm b) t
  have hfg_int : ∀ a b : Fin N, IntegrableOn (fun t : ℝ ↦ f a t * g b t) W.Δ W.w := by
    intro a b
    obtain ⟨⟨j, l⟩, rfl⟩ := finSigmaFinEquiv.surjective a
    obtain ⟨⟨i, k⟩, hb⟩ := finSigmaFinEquiv.surjective (finCongr hnm b)
    simp only [f, g, ← hb]
    refine (W.integrableOn_pow_mul_weights ((k : ℕ) + (l : ℕ)) i j).congr_fun_ae ?_
    filter_upwards with t
    rw [atBasisFun_finSigmaFinEquiv, atBasisFun_finSigmaFinEquiv, pow_add]; ring
  have handreief := andreief_identity (Δ := W.Δ) (w := W.w) hfg_int
  have hmat_eq : (Matrix.of fun a b : Fin N ↦ ∫ t in W.Δ, f a t * g b t ∂W.w) =
      (mixedMomentMatrix W n m).submatrix id (finCongr hnm) := by
    ext a b; rfl
  rw [hmat_eq, hAT.restrict_eq_restrict_S] at handreief
  obtain ⟨εv, _, hsign_v⟩ := atCollocationMatrix_det_const_sign hAT.at_v hAT.infinite_S m
  obtain ⟨εu, _, hsign_u⟩ := atCollocationMatrix_det_const_sign hAT.at_u hAT.infinite_S n
  let ε : ℝ := εv * εu
  let μS := Measure.pi fun _ : Fin N ↦ W.w.restrict S
  let F : (Fin N → ℝ) → ℝ := fun x ↦
    ε * ((Matrix.of fun a b : Fin N ↦ f a (x b)).det *
      (Matrix.of fun a b : Fin N ↦ g a (x b)).det)
  have hF_int : Integrable F μS := by
    have hbase : Integrable
        (fun x : Fin N → ℝ ↦
          (Matrix.of fun a b : Fin N ↦ f a (x b)).det *
            (Matrix.of fun a b : Fin N ↦ g a (x b)).det) μS := by
      change Integrable _ (Measure.pi fun _ : Fin N ↦ W.w.restrict S)
      rw [← hAT.restrict_eq_restrict_S]
      have hexp : (fun x : Fin N → ℝ ↦
            (Matrix.of fun a b : Fin N ↦ f a (x b)).det *
              (Matrix.of fun a b : Fin N ↦ g a (x b)).det) =
          fun x ↦ ∑ σ : Equiv.Perm (Fin N), ∑ τ : Equiv.Perm (Fin N),
            ((Equiv.Perm.sign σ : ℝ) * (Equiv.Perm.sign τ : ℝ)) *
              ∏ j : Fin N, (f (σ j) (x j) * g (τ j) (x j)) := by
        ext x; rw [Matrix.det_apply, Matrix.det_apply, Finset.sum_mul]
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun τ _ ↦ ?_
        simp only [Matrix.of_apply, Units.smul_def, zsmul_eq_mul, Finset.prod_mul_distrib]; ring
      rw [hexp]
      exact integrable_finsetSum _ fun σ _ ↦ integrable_finsetSum _ fun τ _ ↦
        (Integrable.fintype_prod fun j ↦ hfg_int (σ j) (τ j)).const_mul _
    exact hbase.const_mul ε
  have hdet_u_reindex (y : Fin N → ℝ) :
      (Matrix.of fun a b : Fin N ↦ g a (y b)).det =
        (atCollocationMatrix W.u n (y ∘ finCongr hnm.symm)).det := by
    have hsub : (Matrix.of fun a b : Fin N ↦ g a (y b)) =
        (atCollocationMatrix W.u n (y ∘ finCongr hnm.symm)).submatrix
          (finCongr hnm) (finCongr hnm) := by
      ext a b; simp [g, atCollocationMatrix]
    rw [hsub, Matrix.det_submatrix_equiv_self]
  have hF_pos_simplex : ∀ x ∈ orderedSimplex N S, 0 < F x := by
    intro x hx
    have hv_pos : 0 < εv * (Matrix.of fun a b : Fin N ↦ f a (x b)).det := hsign_v x hx
    have hx' : (x ∘ finCongr hnm.symm) ∈ orderedSimplex (multiIndexModulus n) S :=
      ⟨fun b ↦ hx.1 _, fun a b hab ↦ hx.2 (by simpa using hab)⟩
    have hu_pos : 0 < εu * (Matrix.of fun a b : Fin N ↦ g a (x b)).det := by
      rw [hdet_u_reindex x]; exact hsign_u _ hx'
    simpa only [F, ε, mul_mul_mul_comm] using mul_pos hv_pos hu_pos
  have hF_nonneg_ae : 0 ≤ᵐ[μS] F := by
    have houtside : {x : Fin N → ℝ | ¬ 0 ≤ F x} ⊆ ⋃ b : Fin N, Function.eval b ⁻¹' Sᶜ := by
      intro x hx; by_contra hmem
      simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_compl_iff, not_exists, not_not] at hmem
      apply hx
      by_cases hinj : Function.Injective x
      · obtain ⟨σ, hσ⟩ : ∃ σ : Equiv.Perm (Fin N), StrictMono (x ∘ σ) := by
          let img := Finset.univ.image x
          have hcard : img.card = N := by
            rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
          let iso : Fin N ≃o img := img.orderIsoOfFin hcard
          let fn : Fin N → Fin N := fun k ↦ Classical.choose (Finset.mem_image.mp (iso k).2)
          have hfn_spec : ∀ k : Fin N, x (fn k) = (iso k : ℝ) := fun k ↦
            (Classical.choose_spec (Finset.mem_image.mp (iso k).2)).2
          have hfn_inj : Function.Injective fn := fun a b hab ↦ by
            apply iso.injective; apply Subtype.ext; rw [← hfn_spec a, ← hfn_spec b, hab]
          refine ⟨Equiv.ofBijective fn (Finite.injective_iff_bijective.mp hfn_inj),
            fun a b hab ↦ ?_⟩
          change x (fn a) < x (fn b); rw [hfn_spec a, hfn_spec b]; exact iso.strictMono hab
        have hsym := det_collocation_mul_comp_perm W.u W.v n m hnm.symm rfl σ x
        have hF_eq : F x = F (x ∘ σ) := by
          simp only [F, f, g]; congr 1; simpa using hsym.symm
        rw [hF_eq]; exact (hF_pos_simplex (x ∘ σ) ⟨fun b ↦ hmem (σ b), hσ⟩).le
      · simp only [Function.Injective, not_forall] at hinj
        obtain ⟨b₁, b₂, hxeq, hbne⟩ := hinj
        have hdet0 : (Matrix.of fun a b : Fin N ↦ f a (x b)).det = 0 :=
          Matrix.det_zero_of_column_eq hbne fun a ↦ by simp [hxeq]
        simp [F, hdet0]
    change ∀ᵐ x ∂μS, 0 ≤ F x; rw [ae_iff]
    refine measure_mono_null houtside (measure_iUnion_null fun b ↦ ?_)
    refine Measure.pi_eval_preimage_null _ ?_
    rw [Measure.restrict_apply hAT.measurableSet_S.compl, Set.compl_inter_self,
      measure_empty]
  have hint_pos : 0 < ∫ x, F x ∂μS := by
    rw [integral_pos_iff_support_of_nonneg_ae hF_nonneg_ae hF_int]
    exact (hAT.pi_orderedSimplex_pos N).trans_le (measure_mono fun x hx ↦ (hF_pos_simplex x hx).ne')
  have hint_eq : ∫ x, F x ∂μS =
      ε * ((N.factorial : ℝ) * ((mixedMomentMatrix W n m).submatrix id (finCongr hnm)).det) := by
    simp only [F]; rw [integral_const_mul, handreief]
  intro hdet0; rw [hdet0, mul_zero, mul_zero] at hint_eq; linarith

private lemma exists_le_of_multiIndexModulus_ge {p : ℕ} (n : Fin p → ℕ) :
    ∀ M ≤ multiIndexModulus n, ∃ n' : Fin p → ℕ, n' ≤ n ∧ multiIndexModulus n' = M := by
  have haux : ∀ k : ℕ, ∀ m : Fin p → ℕ, multiIndexModulus m = k →
      ∀ M ≤ k, ∃ n' : Fin p → ℕ, n' ≤ m ∧ multiIndexModulus n' = M := by
    intro k; induction k with
    | zero =>
      intro m _ M hM; have hM0 : M = 0 := Nat.eq_zero_of_le_zero hM; subst hM0
      exact ⟨0, fun _ ↦ Nat.zero_le _, multiIndexModulus_zero p⟩
    | succ k ih =>
      intro m hm M hM
      rcases eq_or_lt_of_le hM with rfl | hlt
      · exact ⟨m, le_rfl, hm⟩
      · obtain ⟨i₀, hi₀⟩ := exists_pos_of_multiIndexModulus_pos (by omega : 0 < multiIndexModulus m)
        let m₁ : Fin p → ℕ := Function.update m i₀ (m i₀ - 1)
        have hm₁_le : m₁ ≤ m := fun i ↦ by
          by_cases hi : i = i₀
          · subst hi; simp [m₁]
          · simp [m₁, hi]
        have hm₁_mod : multiIndexModulus m₁ = k := by
          have hadd : m = m₁ + stdMultiIndex p i₀ := by
            ext i; by_cases hi : i = i₀
            · subst hi; simp [m₁, stdMultiIndex_apply_self]; omega
            · simp [m₁, stdMultiIndex_apply_of_ne hi, hi]
          have hmod := congrArg multiIndexModulus hadd
          rw [multiIndexModulus_add, multiIndexModulus_stdMultiIndex] at hmod; omega
        obtain ⟨n', hn'_le, hn'_mod⟩ := ih m₁ hm₁_mod M (Nat.lt_succ_iff.mp hlt)
        exact ⟨n', hn'_le.trans hm₁_le, hn'_mod⟩
  exact haux (multiIndexModulus n) n rfl

/-- **Full row rank of rectangular mixed moment matrices** (`|m| ≤ |n|`). -/
theorem mixedMomentMatrix_eq_zero_of_vecMul_eq_zero {p q : ℕ}
    {W : RankOneWeightSystem p q} {S : Set ℝ} (hAT : AdmissibleATMeasure W S)
    {n : Fin p → ℕ} {m : Fin q → ℕ} (hmn : multiIndexModulus m ≤ multiIndexModulus n)
    {c : Fin (multiIndexModulus m) → ℝ} (hc : c ᵥ* mixedMomentMatrix W n m = 0) :
    c = 0 := by
  obtain ⟨n', hn'_le, hn'_mod⟩ := exists_le_of_multiIndexModulus_ge n (multiIndexModulus m) hmn
  let emb : Fin (multiIndexModulus n') → Fin (multiIndexModulus n) := fun b ↦
    let ik := finSigmaFinEquiv.symm b
    finSigmaFinEquiv ⟨ik.1, ⟨ik.2.1, lt_of_lt_of_le ik.2.2 (hn'_le ik.1)⟩⟩
  have hsub : mixedMomentMatrix W n' m = (mixedMomentMatrix W n m).submatrix id emb := by
    ext a b; obtain ⟨⟨i, k⟩, rfl⟩ := finSigmaFinEquiv.surjective b
    have hemb : emb (finSigmaFinEquiv ⟨i, k⟩) =
        finSigmaFinEquiv ⟨i, ⟨k.1, lt_of_lt_of_le k.2 (hn'_le i)⟩⟩ := by
      simp only [emb]
      rw [finSigmaFinEquiv.symm_apply_apply]
    simp only [Matrix.submatrix_apply, id_eq, hemb, mixedMomentMatrix_apply]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    have h1 := atBasisFun_finSigmaFinEquiv W.u n' i k x
    have h2 := atBasisFun_finSigmaFinEquiv W.u n i ⟨k.1, lt_of_lt_of_le k.2 (hn'_le i)⟩ x
    dsimp only; rw [h1, h2]
  have hc' : c ᵥ* (mixedMomentMatrix W n' m).submatrix id (finCongr hn'_mod.symm) = 0 := by
    ext b; have hb := congrFun hc (emb (finCongr hn'_mod.symm b))
    simpa [hsub, Matrix.vecMul, dotProduct] using hb
  exact Matrix.eq_zero_of_vecMul_eq_zero (mixedMomentMatrix_det_ne_zero hAT hn'_mod.symm) hc'

/-- Linear independence of the rows of `mixedMomentMatrix W n m` whenever `|m| ≤ |n|`. -/
theorem mixedMomentMatrix_rows_linearIndependent {p q : ℕ}
    {W : RankOneWeightSystem p q} {S : Set ℝ} (hAT : AdmissibleATMeasure W S)
    {n : Fin p → ℕ} {m : Fin q → ℕ} (hmn : multiIndexModulus m ≤ multiIndexModulus n) :
    LinearIndependent ℝ (fun a : Fin (multiIndexModulus m) ↦ mixedMomentMatrix W n m a) := by
  rw [Fintype.linearIndependent_iff]; intro c hc
  have hvec : c ᵥ* mixedMomentMatrix W n m = 0 := by
    ext b; simpa [Matrix.vecMul, dotProduct] using congrFun hc b
  exact funext_iff.mp (mixedMomentMatrix_eq_zero_of_vecMul_eq_zero hAT hmn hvec)

/-- Dual full column rank (`M *ᵥ c = 0 → c = 0`) whenever `|n| ≤ |m|`. -/
theorem mixedMomentMatrix_eq_zero_of_mulVec_eq_zero {p q : ℕ}
    {W : RankOneWeightSystem p q} {S : Set ℝ} (hAT : AdmissibleATMeasure W S)
    {n : Fin p → ℕ} {m : Fin q → ℕ} (hnm : multiIndexModulus n ≤ multiIndexModulus m)
    {c : Fin (multiIndexModulus n) → ℝ} (hc : mixedMomentMatrix W n m *ᵥ c = 0) :
    c = 0 := by
  have htr : c ᵥ* mixedMomentMatrix W.swap m n = 0 := by
    rw [mixedMomentMatrix_swap, Matrix.vecMul_transpose, hc]
  exact mixedMomentMatrix_eq_zero_of_vecMul_eq_zero hAT.swap hnm htr

/-- Triviality of Type-I solutions when `|n| ≤ |m|` under `AdmissibleATMeasure`. -/
theorem isRankOneTypeI_eq_zero_of_le {p q : ℕ} {W : RankOneWeightSystem p q} {S : Set ℝ}
    (hAT : AdmissibleATMeasure W S) {n : Fin p → ℕ} {m : Fin q → ℕ}
    (hnm : multiIndexModulus n ≤ multiIndexModulus m) {A : Fin p → ℝ[X]}
    (hA : IsRankOneTypeI W n m A) : A = 0 := by
  let Asub : mixedDegreeSubmodule ℝ n := ⟨A, mem_mixedDegreeSubmodule.mpr hA.1⟩
  have hmul : mixedMomentMatrix W n m *ᵥ mixedDegreeEquiv ℝ n Asub = 0 :=
    (isRankOneTypeI_iff_mulVec_eq_zero W n m Asub).mp hA
  have hc0 := mixedMomentMatrix_eq_zero_of_mulVec_eq_zero hAT hnm hmul
  exact congrArg Subtype.val ((mixedDegreeEquiv ℝ n).map_eq_zero_iff.mp hc0)

/-- Triviality of Type-II solutions when `|m| ≤ |n|` under `AdmissibleATMeasure`. -/
theorem isRankOneTypeII_eq_zero_of_le {p q : ℕ} {W : RankOneWeightSystem p q} {S : Set ℝ}
    (hAT : AdmissibleATMeasure W S) {n : Fin p → ℕ} {m : Fin q → ℕ}
    (hmn : multiIndexModulus m ≤ multiIndexModulus n) {B : Fin q → ℝ[X]}
    (hB : IsRankOneTypeII W n m B) : B = 0 :=
  isRankOneTypeI_eq_zero_of_le hAT.swap hmn hB

/-- Existence of a nonzero Type-I polynomial tuple for `|n| = |m| + 1`. -/
theorem exists_nontrivial_isRankOneTypeI {p q : ℕ} (W : RankOneWeightSystem p q)
    (n : Fin p → ℕ) (m : Fin q → ℕ) (hmn : multiIndexModulus n = multiIndexModulus m + 1) :
    ∃ A : Fin p → ℝ[X], A ≠ 0 ∧ IsRankOneTypeI W n m A := by
  have hmom : ∀ (j : Fin q) (i : Fin p) (r : ℕ), r < n i + m j →
      IntegrableOn (fun x : ℝ ↦ x ^ r) W.Δ (W.measureMatrix j i) := by
    intro j i r _
    let ρ : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (W.v j x * W.u i x)
    have hρ_meas : AEMeasurable ρ (W.w.restrict W.Δ) :=
      ((W.aemeasurable_v j).mul (W.aemeasurable_u i)).ennreal_ofReal
    have hρ_top : ∀ᵐ x : ℝ ∂(W.w.restrict W.Δ), ρ x < ∞ :=
      ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
    rw [IntegrableOn, W.measureMatrix_apply, restrict_withDensity W.measurableSet_Δ,
      Measure.restrict_restrict W.measurableSet_Δ, Set.inter_self,
      integrable_withDensity_iff_integrable_smul₀' hρ_meas hρ_top]
    refine (W.integrableOn_pow_mul_weights r i j).congr_fun_ae ?_
    filter_upwards [W.u_nonneg_ae i, W.v_nonneg_ae j] with x hu hv
    simp only [ρ, ENNReal.toReal_ofReal (mul_nonneg hv hu), smul_eq_mul]; ring
  obtain ⟨A, hA_ne, hA⟩ := exists_nontrivial_isMixedTypeIPoly W.Δ W.measureMatrix n m hmn hmom
  exact ⟨A, hA_ne, (isRankOneTypeI_iff_isMixedTypeIPoly W n m A).mpr hA⟩

/-- Existence of a nonzero Type-II polynomial tuple for `|m| = |n| + 1`. -/
theorem exists_nontrivial_isRankOneTypeII {p q : ℕ} (W : RankOneWeightSystem p q)
    (n : Fin p → ℕ) (m : Fin q → ℕ) (hnm : multiIndexModulus m = multiIndexModulus n + 1) :
    ∃ B : Fin q → ℝ[X], B ≠ 0 ∧ IsRankOneTypeII W n m B :=
  exists_nontrivial_isRankOneTypeI W.swap m n hnm

/-- **Normality of Type-I multi-indices**: for `|n| = |m| + 1` and nonzero Type-I `A`, every
component with `0 < n i` has `(A i).coeff (n i - 1) ≠ 0`. -/
theorem isRankOneTypeI_coeff_pred_ne_zero {p q : ℕ} {W : RankOneWeightSystem p q} {S : Set ℝ}
    (hAT : AdmissibleATMeasure W S) {n : Fin p → ℕ} {m : Fin q → ℕ}
    (hmn : multiIndexModulus n = multiIndexModulus m + 1)
    {A : Fin p → ℝ[X]} (hA : IsRankOneTypeI W n m A) (hA_ne : A ≠ 0)
    {i : Fin p} (hi : 0 < n i) :
    (A i).coeff (n i - 1) ≠ 0 := by
  intro hcoeff0
  let n' : Fin p → ℕ := Function.update n i (n i - 1)
  have hn'_mod : multiIndexModulus n' = multiIndexModulus m := by
    have hsplit : n = n' + stdMultiIndex p i := by
      ext r; by_cases hr : r = i
      · subst hr; simp [n', stdMultiIndex_apply_self]; omega
      · simp [n', stdMultiIndex_apply_of_ne hr, hr]
    have hmod := congrArg multiIndexModulus hsplit
    rw [multiIndexModulus_add, multiIndexModulus_stdMultiIndex] at hmod; omega
  have hdeg' : HasMixedDegreeBound n' A := by
    rw [hasMixedDegreeBound_iff_coeff_eq_zero]; intro r k hk
    by_cases hr : r = i
    · subst hr; simp only [n', Function.update_self] at hk
      rcases eq_or_lt_of_le hk with rfl | hgt
      · exact hcoeff0
      · exact hA.1.coeff_eq_zero (by omega)
    · simp only [n', Function.update_of_ne hr] at hk; exact hA.1.coeff_eq_zero hk
  exact hA_ne (isRankOneTypeI_eq_zero_of_le hAT hn'_mod.le ⟨hdeg', hA.2⟩)

/-- Exact component degree `(A i).natDegree = n i - 1` for every `0 < n i`. -/
theorem isRankOneTypeI_natDegree_eq {p q : ℕ} {W : RankOneWeightSystem p q} {S : Set ℝ}
    (hAT : AdmissibleATMeasure W S) {n : Fin p → ℕ} {m : Fin q → ℕ}
    (hmn : multiIndexModulus n = multiIndexModulus m + 1)
    {A : Fin p → ℝ[X]} (hA : IsRankOneTypeI W n m A) (hA_ne : A ≠ 0)
    {i : Fin p} (hi : 0 < n i) :
    (A i).natDegree = n i - 1 :=
  le_antisymm (hA.1.natDegree_le hi)
    (Polynomial.le_natDegree_of_ne_zero (isRankOneTypeI_coeff_pred_ne_zero hAT hmn hA hA_ne hi))

/-- **Uniqueness up to nonzero scalar of Type-I mixed orthogonal polynomials**. -/
theorem isRankOneTypeI_unique_up_to_scalar {p q : ℕ} {W : RankOneWeightSystem p q} {S : Set ℝ}
    (hAT : AdmissibleATMeasure W S) {n : Fin p → ℕ} {m : Fin q → ℕ}
    (hmn : multiIndexModulus n = multiIndexModulus m + 1)
    {A₀ A : Fin p → ℝ[X]} (hA₀ : IsRankOneTypeI W n m A₀) (hA₀_ne : A₀ ≠ 0)
    (hA : IsRankOneTypeI W n m A) :
    ∃! c : ℝ, A = c • A₀ := by
  obtain ⟨i₀, hi₀⟩ := exists_pos_of_multiIndexModulus_pos (by omega : 0 < multiIndexModulus n)
  have hlc₀ : (A₀ i₀).coeff (n i₀ - 1) ≠ 0 :=
    isRankOneTypeI_coeff_pred_ne_zero hAT hmn hA₀ hA₀_ne hi₀
  let c₀ : ℝ := (A i₀).coeff (n i₀ - 1) / (A₀ i₀).coeff (n i₀ - 1)
  refine ⟨c₀, ?_, fun c hc ↦ ?_⟩
  · by_contra hdiff_ne
    have hdiff_mem : A - c₀ • A₀ ∈ rankOneTypeISubmodule W n m :=
      Submodule.sub_mem _ hA (Submodule.smul_mem _ c₀ hA₀)
    have hlc_diff := isRankOneTypeI_coeff_pred_ne_zero hAT hmn hdiff_mem
      (sub_ne_zero.mpr hdiff_ne) hi₀
    apply hlc_diff
    simp only [Pi.sub_apply, Pi.smul_apply, Polynomial.coeff_sub, AddMonoidAlgebra.coeff_smul_apply,
      smul_eq_mul, c₀, div_mul_cancel₀ _ hlc₀, sub_self]
  · have hcoeff := congrArg (fun P : Fin p → ℝ[X] ↦ (P i₀).coeff (n i₀ - 1)) hc
    simp only [Pi.smul_apply, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul] at hcoeff
    exact eq_div_of_mul_eq hlc₀ hcoeff.symm

/-- `rankOneTypeISubmodule W n m` has dimension `1` when `|n| = |m| + 1`. -/
theorem finrank_rankOneTypeISubmodule_eq_one {p q : ℕ} {W : RankOneWeightSystem p q} {S : Set ℝ}
    (hAT : AdmissibleATMeasure W S) {n : Fin p → ℕ} {m : Fin q → ℕ}
    (hmn : multiIndexModulus n = multiIndexModulus m + 1) :
    Module.finrank ℝ (rankOneTypeISubmodule W n m) = 1 := by
  obtain ⟨A₀, hA₀_ne, hA₀⟩ := exists_nontrivial_isRankOneTypeI W n m hmn
  let v₀ : rankOneTypeISubmodule W n m := ⟨A₀, hA₀⟩
  have hv₀_ne : v₀ ≠ 0 := fun h0 ↦ hA₀_ne (congrArg Subtype.val h0)
  have hspan : Submodule.span ℝ ({v₀} : Set (rankOneTypeISubmodule W n m)) = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro ⟨A, hA⟩
    obtain ⟨c, hc, _⟩ := isRankOneTypeI_unique_up_to_scalar hAT hmn hA₀ hA₀_ne hA
    rw [Submodule.mem_span_singleton]; exact ⟨c, Subtype.ext hc.symm⟩
  rw [← finrank_top ℝ (rankOneTypeISubmodule W n m), ← hspan, finrank_span_singleton hv₀_ne]

/-- **Normality of Type-II multi-indices**: `(B j).coeff (m j - 1) ≠ 0` for `0 < m j`. -/
theorem isRankOneTypeII_coeff_pred_ne_zero {p q : ℕ} {W : RankOneWeightSystem p q} {S : Set ℝ}
    (hAT : AdmissibleATMeasure W S) {n : Fin p → ℕ} {m : Fin q → ℕ}
    (hnm : multiIndexModulus m = multiIndexModulus n + 1)
    {B : Fin q → ℝ[X]} (hB : IsRankOneTypeII W n m B) (hB_ne : B ≠ 0)
    {j : Fin q} (hj : 0 < m j) :
    (B j).coeff (m j - 1) ≠ 0 :=
  isRankOneTypeI_coeff_pred_ne_zero hAT.swap hnm hB hB_ne hj

/-- Exact component degree `(B j).natDegree = m j - 1` for every `0 < m j`. -/
theorem isRankOneTypeII_natDegree_eq {p q : ℕ} {W : RankOneWeightSystem p q} {S : Set ℝ}
    (hAT : AdmissibleATMeasure W S) {n : Fin p → ℕ} {m : Fin q → ℕ}
    (hnm : multiIndexModulus m = multiIndexModulus n + 1)
    {B : Fin q → ℝ[X]} (hB : IsRankOneTypeII W n m B) (hB_ne : B ≠ 0)
    {j : Fin q} (hj : 0 < m j) :
    (B j).natDegree = m j - 1 :=
  isRankOneTypeI_natDegree_eq hAT.swap hnm hB hB_ne hj

/-- **Uniqueness up to nonzero scalar of Type-II mixed orthogonal polynomials**. -/
theorem isRankOneTypeII_unique_up_to_scalar {p q : ℕ} {W : RankOneWeightSystem p q} {S : Set ℝ}
    (hAT : AdmissibleATMeasure W S) {n : Fin p → ℕ} {m : Fin q → ℕ}
    (hnm : multiIndexModulus m = multiIndexModulus n + 1)
    {B₀ B : Fin q → ℝ[X]} (hB₀ : IsRankOneTypeII W n m B₀) (hB₀_ne : B₀ ≠ 0)
    (hB : IsRankOneTypeII W n m B) :
    ∃! c : ℝ, B = c • B₀ :=
  isRankOneTypeI_unique_up_to_scalar hAT.swap hnm hB₀ hB₀_ne hB

theorem finrank_rankOneTypeIISubmodule_eq_one {p q : ℕ} {W : RankOneWeightSystem p q} {S : Set ℝ}
    (hAT : AdmissibleATMeasure W S) {n : Fin p → ℕ} {m : Fin q → ℕ}
    (hnm : multiIndexModulus m = multiIndexModulus n + 1) :
    Module.finrank ℝ (rankOneTypeIISubmodule W n m) = 1 :=
  finrank_rankOneTypeISubmodule_eq_one hAT.swap hnm

theorem exists_typeILinearForm_ne_zero_on {d : ℕ} {u : Fin d → ℝ → ℝ} {S : Set ℝ}
    (hu : IsATSystemOn u S) (hS_inf : S.Infinite) {n : Fin d → ℕ} {A : Fin d → ℝ[X]}
    (hA : HasMixedDegreeBound n A) (hA_ne : A ≠ 0) :
    ∃ x ∈ S, typeILinearForm u A x ≠ 0 := by
  obtain ⟨pts, hptsS, hmono⟩ := exists_strictMono_in_infinite (multiIndexModulus n) hS_inf
  obtain ⟨b, hb⟩ := (isATSystemOn_iff_no_zeros.mp hu).2.2 n A hA hA_ne pts hptsS hmono
  exact ⟨pts b, hptsS b, hb⟩

/-! ### 1.4 Mixed Biorthogonality and Adjacent Nonvanishing (`\label{prop:biorthogonality}`) -/

theorem integral_linearForms_eq_sum_typeII_moments {p q : ℕ} (W : RankOneWeightSystem p q)
    {n : Fin p → ℕ} {A : Fin p → ℝ[X]} (hA : HasMixedDegreeBound n A) (B : Fin q → ℝ[X]) :
    ∫ x in W.Δ, typeILinearForm W.u A x * typeIILinearForm W.v B x ∂W.w =
      ∑ i : Fin p, ∑ l ∈ range (n i),
        (A i).coeff l * ∫ x in W.Δ, x ^ l * typeIILinearForm W.v B x * W.u i x ∂W.w := by
  have heq : (fun x : ℝ ↦ typeILinearForm W.u A x * typeIILinearForm W.v B x) =
      fun x : ℝ ↦ ∑ i : Fin p, ∑ l ∈ range (n i),
        (A i).coeff l * (x ^ l * typeIILinearForm W.v B x * W.u i x) := by
    ext x; simp only [typeILinearForm, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hA.eval_eq_sum_range i x, Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun l _ ↦ by ring
  rw [heq, integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun l _ ↦
    (W.integrableOn_pow_mul_typeIILinearForm l B i).const_mul _]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum _ fun l _ ↦ (W.integrableOn_pow_mul_typeIILinearForm l B i).const_mul _]
  exact Finset.sum_congr rfl fun l _ ↦ integral_const_mul _ _

theorem integral_linearForms_eq_sum_typeI_moments {p q : ℕ} (W : RankOneWeightSystem p q)
    (A : Fin p → ℝ[X]) {m' : Fin q → ℕ} {B : Fin q → ℝ[X]} (hB : HasMixedDegreeBound m' B) :
    ∫ x in W.Δ, typeILinearForm W.u A x * typeIILinearForm W.v B x ∂W.w =
      ∑ j : Fin q, ∑ l ∈ range (m' j),
        (B j).coeff l * ∫ x in W.Δ, x ^ l * typeILinearForm W.u A x * W.v j x ∂W.w := by
  have hcomm : (fun x : ℝ ↦ typeILinearForm W.u A x * typeIILinearForm W.v B x) =
      fun x : ℝ ↦ typeILinearForm W.swap.u B x * typeIILinearForm W.swap.v A x := by
    ext x; exact mul_comm _ _
  rw [hcomm]
  exact integral_linearForms_eq_sum_typeII_moments W.swap hB A

/-- **Mixed biorthogonality vanishing**: `∫_Δ A(x) B(x) dw(x) = 0` whenever `n ≤ n'` or
`m' ≤ m`. -/
theorem mixed_biorthogonality_eq_zero {p q : ℕ} (W : RankOneWeightSystem p q)
    {n n' : Fin p → ℕ} {m m' : Fin q → ℕ} {A : Fin p → ℝ[X]} {B : Fin q → ℝ[X]}
    (hA : IsRankOneTypeI W n m A) (hB : IsRankOneTypeII W n' m' B)
    (hcond : n ≤ n' ∨ m' ≤ m) :
    ∫ x in W.Δ, typeILinearForm W.u A x * typeIILinearForm W.v B x ∂W.w = 0 := by
  rcases hcond with hnn' | hm'm
  · rw [integral_linearForms_eq_sum_typeII_moments W hA.1 B]
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun l hl ↦ ?_
    rw [hB.2 i l (lt_of_lt_of_le (mem_range.mp hl) (hnn' i)), mul_zero]
  · rw [integral_linearForms_eq_sum_typeI_moments W A hB.1]
    refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun l hl ↦ ?_
    rw [hA.2 j l (lt_of_lt_of_le (mem_range.mp hl) (hm'm j)), mul_zero]

/-- **Right adjacent pivot factorization** (`m' = m + e_{j₀}`). -/
theorem mixed_biorthogonality_pivot_right {p q : ℕ} (W : RankOneWeightSystem p q)
    {n : Fin p → ℕ} {m m' : Fin q → ℕ} {A : Fin p → ℝ[X]} {B : Fin q → ℝ[X]}
    (hA : IsRankOneTypeI W n m A) (hB_deg : HasMixedDegreeBound m' B)
    (j₀ : Fin q) (hm' : m' = m + stdMultiIndex q j₀) :
    ∫ x in W.Δ, typeILinearForm W.u A x * typeIILinearForm W.v B x ∂W.w =
      (B j₀).coeff (m j₀) *
        ∫ x in W.Δ, x ^ (m j₀) * W.v j₀ x * typeILinearForm W.u A x ∂W.w := by
  rw [integral_linearForms_eq_sum_typeI_moments W A hB_deg, Finset.sum_eq_single j₀]
  · have hm'j₀ : m' j₀ = m j₀ + 1 := by simp [hm']
    rw [hm'j₀, Finset.sum_range_succ, Finset.sum_eq_zero (fun l hl ↦ by
      rw [hA.2 j₀ l (mem_range.mp hl), mul_zero]), zero_add]
    congr 1; exact integral_congr_ae (ae_of_all _ fun x ↦ by ring)
  · intro j _ hj
    have hm'j : m' j = m j := by simp [hm', stdMultiIndex_apply_of_ne hj]
    rw [hm'j]; exact Finset.sum_eq_zero fun l hl ↦ by rw [hA.2 j l (mem_range.mp hl), mul_zero]
  · intro hj₀; exact (hj₀ (mem_univ j₀)).elim

/-- **Left adjacent pivot factorization** (`n = n' + e_{i₀}`). -/
theorem mixed_biorthogonality_pivot_left {p q : ℕ} (W : RankOneWeightSystem p q)
    {n n' : Fin p → ℕ} {m' : Fin q → ℕ} {A : Fin p → ℝ[X]} {B : Fin q → ℝ[X]}
    (hA_deg : HasMixedDegreeBound n A) (hB : IsRankOneTypeII W n' m' B)
    (i₀ : Fin p) (hn : n = n' + stdMultiIndex p i₀) :
    ∫ x in W.Δ, typeILinearForm W.u A x * typeIILinearForm W.v B x ∂W.w =
      (A i₀).coeff (n' i₀) *
        ∫ x in W.Δ, x ^ (n' i₀) * W.u i₀ x * typeIILinearForm W.v B x ∂W.w := by
  have hcomm : (fun x : ℝ ↦ typeILinearForm W.u A x * typeIILinearForm W.v B x) =
      fun x : ℝ ↦ typeILinearForm W.swap.u B x * typeILinearForm W.swap.v A x := by
    ext x; exact mul_comm _ _
  have hswap := mixed_biorthogonality_pivot_right W.swap hB hA_deg i₀ hn
  change ∫ x in W.Δ, typeILinearForm W.swap.u B x * typeIILinearForm W.swap.v A x ∂W.w =
      (A i₀).coeff (n' i₀) *
        ∫ x in W.Δ, x ^ (n' i₀) * W.u i₀ x * typeIILinearForm W.v B x ∂W.w at hswap
  rw [hcomm]
  exact hswap

/-- **Nonvanishing of the first-omitted Type-I moment**. -/
theorem isRankOneTypeI_next_moment_ne_zero {p q : ℕ} {W : RankOneWeightSystem p q} {S : Set ℝ}
    (hAT : AdmissibleATMeasure W S) {n : Fin p → ℕ} {m : Fin q → ℕ}
    (hmn : multiIndexModulus n = multiIndexModulus m + 1)
    {A : Fin p → ℝ[X]} (hA : IsRankOneTypeI W n m A) (hA_ne : A ≠ 0) (j₀ : Fin q) :
    ∫ x in W.Δ, x ^ (m j₀) * W.v j₀ x * typeILinearForm W.u A x ∂W.w ≠ 0 := by
  intro hmom0
  obtain ⟨i₀, _⟩ := exists_pos_of_multiIndexModulus_pos (by omega : 0 < multiIndexModulus n)
  let n_enl := n + stdMultiIndex p i₀
  let m_enl := m + stdMultiIndex q j₀
  have hmod_enl : multiIndexModulus n_enl = multiIndexModulus m_enl + 1 := by
    simp [n_enl, m_enl, hmn]
  have hA_enl : IsRankOneTypeI W n_enl m_enl A := by
    refine ⟨hA.1.mono fun i ↦ Nat.le_add_right _ _, fun j k hk ↦ ?_⟩
    by_cases hj : j = j₀
    · subst hj
      have hlt : k < m j + 1 := by simpa [m_enl] using hk
      rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hk_lt | rfl
      · exact hA.2 j k hk_lt
      · refine (integral_congr_ae (ae_of_all _ fun x ↦ ?_)).trans hmom0; ring
    · exact hA.2 j k (by simpa [m_enl, stdMultiIndex_apply_of_ne hj] using hk)
  have hcoeff_ne := isRankOneTypeI_coeff_pred_ne_zero hAT hmod_enl hA_enl hA_ne
    (by simp [n_enl] : 0 < n_enl i₀)
  have hn_enl_pred : n_enl i₀ - 1 = n i₀ := by simp [n_enl]
  rw [hn_enl_pred] at hcoeff_ne
  exact hcoeff_ne (hA.1.coeff_eq_zero le_rfl)

/-- **Nonvanishing of the first-omitted Type-II moment**. -/
theorem isRankOneTypeII_next_moment_ne_zero {p q : ℕ} {W : RankOneWeightSystem p q} {S : Set ℝ}
    (hAT : AdmissibleATMeasure W S) {n' : Fin p → ℕ} {m' : Fin q → ℕ}
    (hnm' : multiIndexModulus m' = multiIndexModulus n' + 1)
    {B : Fin q → ℝ[X]} (hB : IsRankOneTypeII W n' m' B) (hB_ne : B ≠ 0) (i₀ : Fin p) :
    ∫ x in W.Δ, x ^ (n' i₀) * W.u i₀ x * typeIILinearForm W.v B x ∂W.w ≠ 0 :=
  isRankOneTypeI_next_moment_ne_zero hAT.swap hnm' hB hB_ne i₀

/-- **Adjacent mixed biorthogonality nonvanishing**: `∫_Δ A(x) B(x) dw(x) ≠ 0` whenever
`m' = m + e_{j₀}` or `n = n' + e_{i₀}`. -/
theorem mixed_biorthogonality_adjacent_ne_zero {p q : ℕ} {W : RankOneWeightSystem p q} {S : Set ℝ}
    (hAT : AdmissibleATMeasure W S)
    {n n' : Fin p → ℕ} {m m' : Fin q → ℕ} {A : Fin p → ℝ[X]} {B : Fin q → ℝ[X]}
    (hmn : multiIndexModulus n = multiIndexModulus m + 1)
    (hnm' : multiIndexModulus m' = multiIndexModulus n' + 1)
    (hA : IsRankOneTypeI W n m A) (hA_ne : A ≠ 0)
    (hB : IsRankOneTypeII W n' m' B) (hB_ne : B ≠ 0)
    (hadj : (∃ j₀ : Fin q, m' = m + stdMultiIndex q j₀) ∨
      (∃ i₀ : Fin p, n = n' + stdMultiIndex p i₀)) :
    ∫ x in W.Δ, typeILinearForm W.u A x * typeIILinearForm W.v B x ∂W.w ≠ 0 := by
  rcases hadj with ⟨j₀, hm'⟩ | ⟨i₀, hn⟩
  · rw [mixed_biorthogonality_pivot_right W hA hB.1 j₀ hm']
    have hm'j₀_pred : m' j₀ - 1 = m j₀ := by simp [hm']
    have hcoeff_ne : (B j₀).coeff (m j₀) ≠ 0 := by
      rw [← hm'j₀_pred]
      exact isRankOneTypeII_coeff_pred_ne_zero hAT hnm' hB hB_ne (by simp [hm'])
    exact mul_ne_zero hcoeff_ne (isRankOneTypeI_next_moment_ne_zero hAT hmn hA hA_ne j₀)
  · rw [mixed_biorthogonality_pivot_left W hA.1 hB i₀ hn]
    have hni₀_pred : n i₀ - 1 = n' i₀ := by simp [hn]
    have hcoeff_ne : (A i₀).coeff (n' i₀) ≠ 0 := by
      rw [← hni₀_pred]
      exact isRankOneTypeI_coeff_pred_ne_zero hAT hmn hA hA_ne (by simp [hn])
    exact mul_ne_zero hcoeff_ne (isRankOneTypeII_next_moment_ne_zero hAT hnm' hB hB_ne i₀)

end RankOneAndAT

end Papers.arxiv_2609_07678
