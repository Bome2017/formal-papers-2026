module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Sicheng Zhou and Kai Zhang,
"Binary Expansion Group Intersection Network", arXiv:2603.24763 (v1),
https://arxiv.org/abs/2603.24763v1. Original paper copyright (c) 2026 Sicheng Zhou and Kai Zhang,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Probability.GraphicalModel.Graphoid
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.Algebra.Order.Star.Real
import TauCeti.MeasureTheory.Function.ConditionalExpectation

/-!
# Binary Interaction Groups, Walsh–Hadamard Duality, and Interaction Covariance Rank

Foundational algebraic, Walsh–Hadamard, covariance-matrix, and conditional-independence theory for
multivariate binary random vectors valued in `Fin p → ℤˣ` (`{±1}^p`).

## Main declarations

- `Papers.arxiv_2603_24763.binaryVal`, `Papers.arxiv_2603_24763.binaryInteraction`,
  `Papers.arxiv_2603_24763.closure_coord_eq_range_binaryInteraction`,
  `Papers.arxiv_2603_24763.binaryPowerVec`, `Papers.arxiv_2603_24763.binaryInteractionFun`
- `Papers.arxiv_2603_24763.sum_binaryPowerVec_mul_eq`,
  `Papers.arxiv_2603_24763.sum_univ_binaryPowerVec_mul_eq`,
  `Papers.arxiv_2603_24763.ite_eq_sum_binaryPowerVec`, `Papers.arxiv_2603_24763.walshEvalEquiv`
- `Papers.arxiv_2603_24763.familyCovMatrix`,
  `Papers.arxiv_2603_24763.dotProduct_mulVec_familyCovMatrix`,
  `Papers.arxiv_2603_24763.posSemidef_familyCovMatrix`,
  `Papers.arxiv_2603_24763.mem_ker_mulVecLin_familyCovMatrix_iff`,
  `Papers.arxiv_2603_24763.binarySupport`
- `Papers.arxiv_2603_24763.NonconstBitVec`, `Papers.arxiv_2603_24763.nonconstInteractionCov`,
  `Papers.arxiv_2603_24763.rank_nonconstInteractionCov`,
  `Papers.arxiv_2603_24763.rank_nonconstInteractionCov_add_one`
- `Papers.arxiv_2603_24763.BinaryCondIndep`, `Papers.arxiv_2603_24763.binaryCondIndep_iff_mul`,
  `Papers.arxiv_2603_24763.binaryCellCondExp`,
  `Papers.arxiv_2603_24763.condExp_comap_binary_ae_eq`,
  `Papers.arxiv_2603_24763.exists_condExp_comap_binary_eq_sum_powerVec`,
  `Papers.arxiv_2603_24763.binaryCondIndep_iff_subsigmaCondIndep`,
  `Papers.arxiv_2603_24763.binaryCondIndep_iff_condIndepFun`

## Source correspondence

`BEGIN2026.tex` (`arXiv:2603.24763v1`):
- Notation (lines 64–74): `binaryVal`, `binaryInteraction`,
  `closure_coord_eq_range_binaryInteraction`, `binaryPowerVec`, `binaryInteractionFun`,
  `walshEvalEquiv`, `binarySupport`.
- Section 2.1, Definition 2.1 (lines 79–87): `BinaryCondIndep`, `binaryCondIndep_iff_mul`,
  `binaryCellCondExp`, `condExp_comap_binary_ae_eq`, `exists_condExp_comap_binary_eq_sum_powerVec`,
  `binaryCondIndep_iff_subsigmaCondIndep`, `binaryCondIndep_iff_condIndepFun`.
- Section 2.1, Theorem 2.2 (`\label{thm:rank}`, lines 91–102): `NonconstBitVec`,
  `nonconstInteractionCov`, `rank_nonconstInteractionCov`, `rank_nonconstInteractionCov_add_one`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2603_24763

open MeasureTheory Matrix ProbabilityTheory
open scoped BigOperators ENNReal Matrix ProbabilityTheory

/-! ### 1. Binary Sign Values, Interaction Monomials, Power Vector, and Generated Group -/

section BinaryAlgebra

/-- Real-valued embedding of a binary sign unit `u : ℤˣ` into `{-1, 1} ⊂ ℝ`. -/
def binaryVal (u : ℤˣ) : ℝ := ((u : ℤ) : ℝ)

/-- Definitional equality for `binaryVal`. -/
lemma binaryVal_def (u : ℤˣ) : binaryVal u = ((u : ℤ) : ℝ) := rfl

/-- Evaluation of `binaryVal` at `1 : ℤˣ`. -/
@[simp, grind =] lemma binaryVal_one : binaryVal 1 = 1 := by simp [binaryVal]

/-- Evaluation of `binaryVal` at `-1 : ℤˣ`. -/
@[simp, grind =] lemma binaryVal_neg_one : binaryVal (-1) = -1 := by simp [binaryVal]

/-- Multiplicativity of `binaryVal` on `ℤˣ`. -/
@[simp] lemma binaryVal_mul (u v : ℤˣ) : binaryVal (u * v) = binaryVal u * binaryVal v := by
  simp [binaryVal]

/-- Compatibility of `binaryVal` with natural-number powers. -/
@[simp] lemma binaryVal_pow (u : ℤˣ) (n : ℕ) : binaryVal (u ^ n) = binaryVal u ^ n := by
  simp [binaryVal]

/-- Every unit `u : ℤˣ` maps under `binaryVal` to `1` or `-1`. -/
lemma binaryVal_eq_one_or_neg_one (u : ℤˣ) : binaryVal u = 1 ∨ binaryVal u = -1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

/-- The square of `binaryVal u` is `1` for every `u : ℤˣ`. -/
@[simp] lemma binaryVal_sq (u : ℤˣ) : binaryVal u ^ 2 = 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> norm_num

/-- The absolute value of `binaryVal u` is `1` for every `u : ℤˣ`. -/
@[simp] lemma abs_binaryVal (u : ℤˣ) : |binaryVal u| = 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> norm_num

private def binaryValMonoidHom : ℤˣ →* ℝ := ⟨⟨binaryVal, binaryVal_one⟩, binaryVal_mul⟩

private lemma units_mul_self_eq_one (u : ℤˣ) : u * u = 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> decide

private lemma units_pow_fin2_add (u : ℤˣ) (a b : Fin 2) :
    u ^ (a + b).val = u ^ a.val * u ^ b.val := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> fin_cases a <;> fin_cases b <;> decide

/-- Multiplicative binary interaction monomial `∏ j, (x j) ^ (Λ j).val` in `ℤˣ` indexed by a
0-1 exponent vector `Λ : Fin p → Fin 2`. -/
def binaryInteraction {p : ℕ} (x : Fin p → ℤˣ) (Λ : Fin p → Fin 2) : ℤˣ :=
  ∏ j : Fin p, (x j) ^ (Λ j).val

/-- Definitional equality for `binaryInteraction`. -/
lemma binaryInteraction_def {p : ℕ} (x : Fin p → ℤˣ) (Λ : Fin p → Fin 2) :
    binaryInteraction x Λ = ∏ j : Fin p, (x j) ^ (Λ j).val := rfl

/-- At the zero exponent vector `0`, `binaryInteraction x 0` equals `1`. -/
@[simp, grind =] lemma binaryInteraction_zero {p : ℕ} (x : Fin p → ℤˣ) :
    binaryInteraction x 0 = 1 := by simp [binaryInteraction]

/-- Addition of exponent vectors in `Fin p → Fin 2` corresponds to multiplication of binary
interaction monomials in `ℤˣ`. -/
@[simp] lemma binaryInteraction_add {p : ℕ} (x : Fin p → ℤˣ) (Λ₁ Λ₂ : Fin p → Fin 2) :
    binaryInteraction x (Λ₁ + Λ₂) = binaryInteraction x Λ₁ * binaryInteraction x Λ₂ := by
  simp only [binaryInteraction, Pi.add_apply, units_pow_fin2_add, Finset.prod_mul_distrib]

/-- Every binary interaction monomial has order at most two in `ℤˣ`. -/
lemma binaryInteraction_mul_self {p : ℕ} (x : Fin p → ℤˣ) (Λ : Fin p → Fin 2) :
    binaryInteraction x Λ * binaryInteraction x Λ = 1 :=
  units_mul_self_eq_one _

/-- At the standard basis vector `Pi.single j 1`, `binaryInteraction` extracts coordinate `x j`. -/
@[simp] lemma binaryInteraction_single {p : ℕ} (x : Fin p → ℤˣ) (j : Fin p) :
    binaryInteraction x (Pi.single j 1) = x j := by
  rw [binaryInteraction_def, Finset.prod_eq_single j]
  · simp
  · exact fun k _ hkj ↦ by simp [Pi.single_eq_of_ne hkj]
  · exact fun hj ↦ (hj (Finset.mem_univ j)).elim

/-- Multiplicativity of `binaryInteraction` in the configuration argument `x : Fin p → ℤˣ`. -/
@[simp] lemma binaryInteraction_mul {p : ℕ} (x y : Fin p → ℤˣ) (Λ : Fin p → Fin 2) :
    binaryInteraction (x * y) Λ = binaryInteraction x Λ * binaryInteraction y Λ := by
  simp only [binaryInteraction, Pi.mul_apply, mul_pow, Finset.prod_mul_distrib]

/-- The multiplicative subgroup of `Ω → ℤˣ` generated by the coordinate functions `ω ↦ X ω j`
(`j : Fin p`) coincides with the range of all `2 ^ p` interaction monomials
`ω ↦ binaryInteraction (X ω) Λ` (`Λ : Fin p → Fin 2`). -/
theorem closure_coord_eq_range_binaryInteraction {Ω : Type*} {p : ℕ}
    (X : Ω → Fin p → ℤˣ) :
    (Subgroup.closure (Set.range fun j : Fin p ↦ fun ω ↦ X ω j) : Set (Ω → ℤˣ)) =
      Set.range (fun Λ : Fin p → Fin 2 ↦ fun ω ↦ binaryInteraction (X ω) Λ) := by
  let S : Set (Ω → ℤˣ) := Set.range fun j : Fin p ↦ fun ω ↦ X ω j
  let R : Subgroup (Ω → ℤˣ) :=
    { carrier := Set.range fun Λ : Fin p → Fin 2 ↦ fun ω ↦ binaryInteraction (X ω) Λ
      one_mem' := ⟨0, funext fun ω ↦ binaryInteraction_zero (X ω)⟩
      mul_mem' := by
        rintro _ _ ⟨Λ₁, rfl⟩ ⟨Λ₂, rfl⟩
        exact ⟨Λ₁ + Λ₂, funext fun ω ↦ binaryInteraction_add (X ω) Λ₁ Λ₂⟩
      inv_mem' := by
        rintro _ ⟨Λ, rfl⟩
        refine ⟨Λ, funext fun ω ↦ ?_⟩
        exact (inv_eq_of_mul_eq_one_right (binaryInteraction_mul_self (X ω) Λ)).symm }
  refine Set.Subset.antisymm ?_ ?_
  · change (Subgroup.closure S : Set (Ω → ℤˣ)) ⊆ (R : Set (Ω → ℤˣ))
    rw [SetLike.coe_subset_coe, Subgroup.closure_le]
    rintro _ ⟨j, rfl⟩
    exact ⟨Pi.single j 1, funext fun ω ↦ binaryInteraction_single (X ω) j⟩
  · rintro _ ⟨Λ, rfl⟩
    have hprod : (fun ω ↦ binaryInteraction (X ω) Λ) =
        ∏ j : Fin p, (fun ω ↦ X ω j) ^ (Λ j).val := by
      funext ω
      simp [binaryInteraction, Finset.prod_apply]
    change (fun ω ↦ binaryInteraction (X ω) Λ) ∈ (Subgroup.closure S : Set (Ω → ℤˣ))
    rw [hprod, SetLike.mem_coe]
    exact prod_mem fun j _ ↦
      pow_mem (Subgroup.subset_closure (⟨j, rfl⟩ : (fun ω ↦ X ω j) ∈ S)) (Λ j).val

/-- Real-valued power vector `x^⊗` indexed by `Λ : Fin p → Fin 2`, assigning to `Λ` the real sign
`∏ j, (x j) ^ (Λ j) ∈ {-1, 1}`. -/
def binaryPowerVec {p : ℕ} (x : Fin p → ℤˣ) (Λ : Fin p → Fin 2) : ℝ :=
  binaryVal (binaryInteraction x Λ)

/-- Definitional equality for `binaryPowerVec`. -/
lemma binaryPowerVec_def {p : ℕ} (x : Fin p → ℤˣ) (Λ : Fin p → Fin 2) :
    binaryPowerVec x Λ = binaryVal (binaryInteraction x Λ) := rfl

/-- Product expansion of `binaryPowerVec x Λ` across coordinates `j : Fin p`. -/
lemma binaryPowerVec_eq_prod {p : ℕ} (x : Fin p → ℤˣ) (Λ : Fin p → Fin 2) :
    binaryPowerVec x Λ = ∏ j : Fin p, binaryVal (x j) ^ (Λ j).val := by
  change binaryValMonoidHom (∏ j : Fin p, (x j) ^ (Λ j).val) = _
  rw [map_prod]
  exact Finset.prod_congr rfl fun j _ ↦ binaryVal_pow (x j) (Λ j).val

/-- At exponent `0`, `binaryPowerVec x 0` equals `1`. -/
@[simp, grind =] lemma binaryPowerVec_zero {p : ℕ} (x : Fin p → ℤˣ) :
    binaryPowerVec x 0 = 1 := by simp [binaryPowerVec]

/-- Addition of exponent vectors in `Fin p → Fin 2` multiplies real power-vector entries. -/
@[simp] lemma binaryPowerVec_add {p : ℕ} (x : Fin p → ℤˣ) (Λ₁ Λ₂ : Fin p → Fin 2) :
    binaryPowerVec x (Λ₁ + Λ₂) = binaryPowerVec x Λ₁ * binaryPowerVec x Λ₂ := by
  simp [binaryPowerVec]

/-- Every coordinate of `binaryPowerVec x` squares to `1`. -/
@[simp] lemma binaryPowerVec_sq {p : ℕ} (x : Fin p → ℤˣ) (Λ : Fin p → Fin 2) :
    binaryPowerVec x Λ ^ 2 = 1 := by simp [binaryPowerVec]

/-- At `Pi.single j 1`, `binaryPowerVec` evaluates to the real sign `binaryVal (x j)`. -/
@[simp] lemma binaryPowerVec_single {p : ℕ} (x : Fin p → ℤˣ) (j : Fin p) :
    binaryPowerVec x (Pi.single j 1) = binaryVal (x j) := by simp [binaryPowerVec]

/-- Multiplicativity of `binaryPowerVec` in the configuration `x : Fin p → ℤˣ`. -/
@[simp] lemma binaryPowerVec_mul {p : ℕ} (x y : Fin p → ℤˣ) (Λ : Fin p → Fin 2) :
    binaryPowerVec (x * y) Λ = binaryPowerVec x Λ * binaryPowerVec y Λ := by simp [binaryPowerVec]

/-- Real-valued binary interaction observable `ω ↦ binaryPowerVec (X ω) Λ` associated with a
binary random vector `X : Ω → Fin p → ℤˣ` and exponent vector `Λ : Fin p → Fin 2`. -/
def binaryInteractionFun {Ω : Type*} {p : ℕ} (X : Ω → Fin p → ℤˣ) (Λ : Fin p → Fin 2)
    (ω : Ω) : ℝ :=
  binaryPowerVec (X ω) Λ

/-- Definitional equality for `binaryInteractionFun`. -/
lemma binaryInteractionFun_def {Ω : Type*} {p : ℕ} (X : Ω → Fin p → ℤˣ) (Λ : Fin p → Fin 2) :
    binaryInteractionFun X Λ = fun ω ↦ binaryPowerVec (X ω) Λ := rfl

/-- Pointwise evaluation of `binaryInteractionFun`. -/
@[simp, grind =] lemma binaryInteractionFun_apply {Ω : Type*} {p : ℕ} (X : Ω → Fin p → ℤˣ)
    (Λ : Fin p → Fin 2) (ω : Ω) :
    binaryInteractionFun X Λ ω = binaryPowerVec (X ω) Λ := rfl

/-- At `Λ = 0`, `binaryInteractionFun X 0` is the constant function `1`. -/
@[simp] lemma binaryInteractionFun_zero {Ω : Type*} {p : ℕ} (X : Ω → Fin p → ℤˣ) :
    binaryInteractionFun X 0 = fun _ ↦ 1 := by ext ω; simp

/-- Addition in `Fin p → Fin 2` corresponds to pointwise multiplication of
`binaryInteractionFun`. -/
lemma binaryInteractionFun_add {Ω : Type*} {p : ℕ} (X : Ω → Fin p → ℤˣ)
    (Λ₁ Λ₂ : Fin p → Fin 2) :
    binaryInteractionFun X (Λ₁ + Λ₂) = binaryInteractionFun X Λ₁ * binaryInteractionFun X Λ₂ := by
  ext ω; simp

private lemma measurableSingletonClass_unitsInt : MeasurableSingletonClass ℤˣ :=
  ⟨fun u ↦ ⟨{(u : ℤ)}, trivial, by ext v; simp [Units.ext_iff]⟩⟩

private lemma discreteMeasurableSpace_pi_unitsInt (p : ℕ) :
    DiscreteMeasurableSpace (Fin p → ℤˣ) := by
  let _ : MeasurableSingletonClass ℤˣ := measurableSingletonClass_unitsInt
  infer_instance

/-- If `X : Ω → Fin p → ℤˣ` is measurable, then every real interaction observable
`binaryInteractionFun X Λ` is measurable. -/
lemma measurable_binaryInteractionFun {Ω : Type*} [MeasurableSpace Ω] {p : ℕ}
    {X : Ω → Fin p → ℤˣ} (hX : Measurable X) (Λ : Fin p → Fin 2) :
    Measurable (binaryInteractionFun X Λ) := by
  let _ : DiscreteMeasurableSpace (Fin p → ℤˣ) := discreteMeasurableSpace_pi_unitsInt p
  exact (Measurable.of_discrete (f := fun x : Fin p → ℤˣ ↦ binaryPowerVec x Λ)).comp hX

/-- Under a finite measure `P`, every binary interaction observable of a measurable binary random
vector `X` belongs to `L^q(P)` for all `q : ℝ≥0∞`. -/
lemma memLp_binaryInteractionFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {p : ℕ} {X : Ω → Fin p → ℤˣ} {q : ℝ≥0∞} (hX : Measurable X)
    (Λ : Fin p → Fin 2) :
    MemLp (binaryInteractionFun X Λ) q P := by
  refine MemLp.of_bound (measurable_binaryInteractionFun hX Λ).aestronglyMeasurable 1 ?_
  exact Filter.Eventually.of_forall fun ω ↦ by simp [Real.norm_eq_abs, binaryPowerVec]

end BinaryAlgebra

/-! ### 2. Walsh–Hadamard Orthogonality, Indicator Expansion, and Basis Isomorphism -/

section WalshHadamard

private lemma finset_univ_unitsInt : (Finset.univ : Finset ℤˣ) = {1, -1} := by
  ext u
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

/-- Walsh–Hadamard character orthogonality across exponent vectors `Λ : Fin p → Fin 2`:
`∑ Λ, x^Λ y^Λ` equals `2 ^ p` when `x = y` and `0` otherwise. -/
theorem sum_binaryPowerVec_mul_eq {p : ℕ} (x y : Fin p → ℤˣ) :
    ∑ Λ : Fin p → Fin 2, binaryPowerVec x Λ * binaryPowerVec y Λ =
      if x = y then (2 : ℝ) ^ p else 0 := by
  have hfact : ∑ Λ : Fin p → Fin 2, binaryPowerVec x Λ * binaryPowerVec y Λ =
      ∏ j : Fin p, (1 + binaryVal (x j * y j)) := by
    simp_rw [← binaryPowerVec_mul, binaryPowerVec_eq_prod]
    rw [← Fintype.prod_sum (fun j (b : Fin 2) ↦ binaryVal ((x * y) j) ^ b.val)]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [Fin.sum_univ_two]; simp
  rw [hfact]
  split_ifs with hxy
  · subst hxy; simp only [units_mul_self_eq_one, binaryVal_one]; norm_num
  · obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hxy
    refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
    rcases Int.units_eq_one_or (x j₀) with hx | hx <;>
      rcases Int.units_eq_one_or (y j₀) with hy | hy
    · exact (hj₀ (hx.trans hy.symm)).elim
    · simp [hx, hy]
    · simp [hx, hy]
    · exact (hj₀ (hx.trans hy.symm)).elim

private lemma fin2_add_self_val (b : Fin 2) : (b + b).val = 0 := by fin_cases b <;> decide

private lemma fin2_add_val_eq_one_of_ne {b₁ b₂ : Fin 2} (h : b₁ ≠ b₂) : (b₁ + b₂).val = 1 := by
  fin_cases b₁ <;> fin_cases b₂ <;> simp_all

/-- Dual Walsh–Hadamard orthogonality across binary configurations `x : Fin p → ℤˣ`:
`∑ x, x^Λ₁ x^Λ₂` equals `2 ^ p` when `Λ₁ = Λ₂` and `0` otherwise. -/
theorem sum_univ_binaryPowerVec_mul_eq {p : ℕ} (Λ₁ Λ₂ : Fin p → Fin 2) :
    ∑ x : Fin p → ℤˣ, binaryPowerVec x Λ₁ * binaryPowerVec x Λ₂ =
      if Λ₁ = Λ₂ then (2 : ℝ) ^ p else 0 := by
  have hfact : ∑ x : Fin p → ℤˣ, binaryPowerVec x Λ₁ * binaryPowerVec x Λ₂ =
      ∏ j : Fin p, (1 + (-1 : ℝ) ^ ((Λ₁ + Λ₂) j).val) := by
    simp_rw [← binaryPowerVec_add, binaryPowerVec_eq_prod]
    rw [← Fintype.prod_sum (fun j (u : ℤˣ) ↦ binaryVal u ^ ((Λ₁ + Λ₂) j).val)]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [finset_univ_unitsInt, Finset.sum_pair (by decide : (1 : ℤˣ) ≠ -1)]; simp
  rw [hfact]
  split_ifs with hΛ
  · subst hΛ
    have hzero : ∀ j : Fin p, ((Λ₁ + Λ₁) j).val = 0 := fun j ↦ fin2_add_self_val (Λ₁ j)
    simp only [hzero, pow_zero]; norm_num
  · obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hΛ
    refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
    rw [Pi.add_apply, fin2_add_val_eq_one_of_ne hj₀]; norm_num

/-- Expansion of the point-mass indicator `x = x₀` on `Fin p → ℤˣ` in the binary interaction
basis `binaryPowerVec`. -/
theorem ite_eq_sum_binaryPowerVec {p : ℕ} (x₀ x : Fin p → ℤˣ) :
    (if x = x₀ then (1 : ℝ) else 0) =
      ((2 : ℝ) ^ p)⁻¹ * ∑ Λ : Fin p → Fin 2, binaryPowerVec x₀ Λ * binaryPowerVec x Λ := by
  rw [sum_binaryPowerVec_mul_eq]
  by_cases h : x = x₀
  · subst h; simp only [↓reduceIte]
    exact (inv_mul_cancel₀ (pow_ne_zero p (two_ne_zero : (2 : ℝ) ≠ 0))).symm
  · have h' : x₀ ≠ x := Ne.symm h; simp [h, h']

/-- Walsh–Hadamard linear isomorphism identifying real coefficient vectors on `Fin p → Fin 2` with
real-valued functions on the binary hypercube `Fin p → ℤˣ`. -/
noncomputable def walshEvalEquiv (p : ℕ) :
    ((Fin p → Fin 2) → ℝ) ≃ₗ[ℝ] ((Fin p → ℤˣ) → ℝ) where
  toFun c x := ∑ Λ : Fin p → Fin 2, c Λ * binaryPowerVec x Λ
  map_add' c₁ c₂ := by ext x; simp [add_mul, Finset.sum_add_distrib]
  map_smul' r c := by ext x; simp [Finset.mul_sum, mul_assoc]
  invFun f Λ := ((2 : ℝ) ^ p)⁻¹ • ∑ x : Fin p → ℤˣ, f x * binaryPowerVec x Λ
  left_inv c := by
    ext Λ₀; simp only [smul_eq_mul]
    have hsum : (∑ x : Fin p → ℤˣ,
          (∑ Λ : Fin p → Fin 2, c Λ * binaryPowerVec x Λ) * binaryPowerVec x Λ₀) =
        ∑ Λ : Fin p → Fin 2,
          c Λ * ∑ x : Fin p → ℤˣ, binaryPowerVec x Λ * binaryPowerVec x Λ₀ := by
      simp_rw [Finset.sum_mul, mul_assoc, Finset.mul_sum]; exact Finset.sum_comm
    rw [hsum]
    simp only [sum_univ_binaryPowerVec_mul_eq, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    rw [mul_comm (c Λ₀), ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero p two_ne_zero), one_mul]
  right_inv f := by
    ext x₀; simp only [smul_eq_mul]
    have hsum : (∑ Λ : Fin p → Fin 2,
          (((2 : ℝ) ^ p)⁻¹ * ∑ x : Fin p → ℤˣ, f x * binaryPowerVec x Λ) *
            binaryPowerVec x₀ Λ) =
        ∑ x : Fin p → ℤˣ, f x * (((2 : ℝ) ^ p)⁻¹ *
          ∑ Λ : Fin p → Fin 2, binaryPowerVec x₀ Λ * binaryPowerVec x Λ) := by
      simp_rw [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun Λ _ ↦ by ring
    rw [hsum]; simp_rw [← ite_eq_sum_binaryPowerVec]; simp

/-- Evaluation formula for `walshEvalEquiv`. -/
@[simp, grind =] lemma walshEvalEquiv_apply (p : ℕ) (c : (Fin p → Fin 2) → ℝ)
    (x : Fin p → ℤˣ) :
    walshEvalEquiv p c x = ∑ Λ : Fin p → Fin 2, c Λ * binaryPowerVec x Λ := rfl

/-- Inverse evaluation formula for `(walshEvalEquiv p).symm`. -/
@[simp, grind =] lemma walshEvalEquiv_symm_apply (p : ℕ) (f : (Fin p → ℤˣ) → ℝ)
    (Λ : Fin p → Fin 2) :
    (walshEvalEquiv p).symm f Λ =
      ((2 : ℝ) ^ p)⁻¹ • ∑ x : Fin p → ℤˣ, f x * binaryPowerVec x Λ := rfl

end WalshHadamard

/-! ### 3. Indexed Cross-Covariance Matrix API and Positive-Probability Support -/

section FamilyCovMatrix

/-- Cross-covariance matrix of two indexed families of real random variables `U : ι → Ω → ℝ` and
`V : κ → Ω → ℝ` under a measure `P`, with `(i, j)` entry `cov[U i, V j; P]`. -/
noncomputable def familyCovMatrix {Ω ι κ : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (U : ι → Ω → ℝ) (V : κ → Ω → ℝ) : Matrix ι κ ℝ :=
  Matrix.of fun i j ↦ cov[U i, V j; P]

/-- Definitional equality for `familyCovMatrix`. -/
lemma familyCovMatrix_def {Ω ι κ : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (U : ι → Ω → ℝ) (V : κ → Ω → ℝ) :
    familyCovMatrix P U V = Matrix.of fun i j ↦ cov[U i, V j; P] := rfl

/-- Entrywise evaluation of `familyCovMatrix`. -/
@[simp, grind =] lemma familyCovMatrix_apply {Ω ι κ : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (U : ι → Ω → ℝ) (V : κ → Ω → ℝ) (i : ι) (j : κ) :
    familyCovMatrix P U V i j = cov[U i, V j; P] := rfl

/-- Transposing `familyCovMatrix P U V` swaps the two observable families `U` and `V`. -/
lemma transpose_familyCovMatrix {Ω ι κ : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (U : ι → Ω → ℝ) (V : κ → Ω → ℝ) :
    (familyCovMatrix P U V)ᵀ = familyCovMatrix P V U := by
  ext j i; exact covariance_comm (U i) (V j)

/-- The auto-covariance matrix `familyCovMatrix P U U` of an indexed family `U` is symmetric. -/
lemma isSymm_familyCovMatrix {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (U : ι → Ω → ℝ) : (familyCovMatrix P U U).IsSymm :=
  transpose_familyCovMatrix P U U

/-- The auto-covariance matrix `familyCovMatrix P U U` of an indexed family `U` is Hermitian. -/
lemma isHermitian_familyCovMatrix {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (U : ι → Ω → ℝ) : (familyCovMatrix P U U).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_familyCovMatrix P U)

/-- Bilinear-form identity for `familyCovMatrix`: for `L^2(P)` families `U` and `V` under a finite
measure `P`, `c ⬝ᵥ familyCovMatrix P U V *ᵥ d` equals the covariance of the linear combinations
`∑ i, c i * U i` and `∑ j, d j * V j`. -/
lemma dotProduct_mulVec_familyCovMatrix {Ω ι κ : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] [Fintype ι] [Fintype κ] {U : ι → Ω → ℝ} {V : κ → Ω → ℝ}
    (hU : ∀ i, MemLp (U i) 2 P) (hV : ∀ j, MemLp (V j) 2 P) (c : ι → ℝ) (d : κ → ℝ) :
    c ⬝ᵥ familyCovMatrix P U V *ᵥ d =
      cov[fun ω ↦ ∑ i, c i * U i ω, fun ω ↦ ∑ j, d j * V j ω; P] := by
  have hcU : ∀ i : ι, MemLp (fun ω ↦ c i * U i ω) 2 P := fun i ↦ (hU i).const_mul (c i)
  have hdV : ∀ j : κ, MemLp (fun ω ↦ d j * V j ω) 2 P := fun j ↦ (hV j).const_mul (d j)
  rw [covariance_fun_sum_fun_sum hcU hdV]
  simp only [dotProduct, Matrix.mulVec, familyCovMatrix_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [covariance_const_mul_left, covariance_const_mul_right]
  ring

/-- Quadratic-form variance identity for `familyCovMatrix P U U` on an `L^2(P)` family `U`. -/
lemma dotProduct_mulVec_familyCovMatrix_self {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] [Fintype ι] {U : ι → Ω → ℝ} (hU : ∀ i, MemLp (U i) 2 P)
    (c : ι → ℝ) :
    c ⬝ᵥ familyCovMatrix P U U *ᵥ c = Var[fun ω ↦ ∑ i, c i * U i ω; P] := by
  have hsum : MemLp (fun ω ↦ ∑ i, c i * U i ω) 2 P := by
    convert memLp_finsetSum' Finset.univ fun i _ ↦ (hU i).const_mul (c i) with ω
    simp
  rw [dotProduct_mulVec_familyCovMatrix hU hU c c, covariance_self hsum.aemeasurable]

/-- For a finite measure `P` and a finite `L^2(P)` family `U`, `familyCovMatrix P U U` is positive
semidefinite. -/
lemma posSemidef_familyCovMatrix {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] [Finite ι] {U : ι → Ω → ℝ} (hU : ∀ i, MemLp (U i) 2 P) :
    (familyCovMatrix P U U).PosSemidef := by
  have _ : Fintype ι := Fintype.ofFinite ι
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_familyCovMatrix P U) fun c ↦ ?_
  simpa only [star_trivial, dotProduct_mulVec_familyCovMatrix_self hU c] using
    variance_nonneg (fun ω ↦ ∑ i, c i * U i ω) P

/-- Kernel characterization of `familyCovMatrix P U U`: a coefficient vector `c` lies in the
nullspace of `(familyCovMatrix P U U).mulVecLin` if and only if `∑ i, c i * U i` has zero variance
under `P`. -/
lemma mem_ker_mulVecLin_familyCovMatrix_iff {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] [Fintype ι] {U : ι → Ω → ℝ} (hU : ∀ i, MemLp (U i) 2 P)
    {c : ι → ℝ} :
    c ∈ LinearMap.ker (familyCovMatrix P U U).mulVecLin ↔
      Var[fun ω ↦ ∑ i, c i * U i ω; P] = 0 := by
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply,
    ← (posSemidef_familyCovMatrix hU).dotProduct_mulVec_zero_iff, star_trivial,
    dotProduct_mulVec_familyCovMatrix_self hU c]

end FamilyCovMatrix

section BinarySupport

/-- Positive-probability support `Supp(X) ⊆ {±1}^p` of a binary random vector
`X : Ω → Fin p → ℤˣ` under `P`, consisting of all `x` with `0 < P.real (X ⁻¹' {x})`. -/
noncomputable def binarySupport {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {p : ℕ}
    (X : Ω → Fin p → ℤˣ) : Finset (Fin p → ℤˣ) := by
  classical exact Finset.univ.filter fun x ↦ 0 < P.real (X ⁻¹' {x})

/-- Definitional equality for `binarySupport`. -/
lemma binarySupport_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {p : ℕ}
    (X : Ω → Fin p → ℤˣ) :
    binarySupport P X =
      (by classical exact Finset.univ.filter fun x ↦ 0 < P.real (X ⁻¹' {x})) := rfl

/-- Membership in `binarySupport P X` is equivalent to `0 < P.real (X ⁻¹' {x})`. -/
@[simp, grind =] lemma mem_binarySupport_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p : ℕ} {X : Ω → Fin p → ℤˣ} {x : Fin p → ℤˣ} :
    x ∈ binarySupport P X ↔ 0 < P.real (X ⁻¹' {x}) := by dsimp only [binarySupport]; simp

/-- Under a finite measure `P`, a configuration `x` lies outside `binarySupport P X` if and only if
the fiber `X ⁻¹' {x}` has `P`-measure zero. -/
lemma not_mem_binarySupport_iff_measure_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {p : ℕ} {X : Ω → Fin p → ℤˣ} {x : Fin p → ℤˣ} :
    x ∉ binarySupport P X ↔ P (X ⁻¹' {x}) = 0 := by
  rw [mem_binarySupport_iff, not_lt]
  exact ⟨fun hle ↦ (measureReal_eq_zero_iff (measure_ne_top P _)).mp
    (le_antisymm hle measureReal_nonneg),
    fun h0 ↦ le_of_eq ((measureReal_eq_zero_iff (measure_ne_top P _)).mpr h0)⟩

/-- Under a probability measure `P`, the cell probabilities `P.real (X ⁻¹' {x})` summed over
`x ∈ binarySupport P X` total `1`. -/
lemma sum_binarySupport_measureReal_eq_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p : ℕ} {X : Ω → Fin p → ℤˣ} (hX : Measurable X) :
    ∑ x ∈ binarySupport P X, P.real (X ⁻¹' {x}) = 1 := by
  let _ : DiscreteMeasurableSpace (Fin p → ℤˣ) := discreteMeasurableSpace_pi_unitsInt p
  have hsub : ∑ x ∈ binarySupport P X, P.real (X ⁻¹' {x}) =
      ∑ x : Fin p → ℤˣ, P.real (X ⁻¹' {x}) := by
    refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx ↦ ?_
    rw [not_mem_binarySupport_iff_measure_eq_zero] at hx; simp [Measure.real, hx]
  rw [hsub, ← measureReal_biUnion_finset
    (fun x _ y _ hxy ↦ Function.onFun_apply _ _ _ _ ▸ pairwise_disjoint_fiber X hxy)
    (fun x _ ↦ hX .of_discrete)]
  have hunion : (⋃ x ∈ (Finset.univ : Finset (Fin p → ℤˣ)), X ⁻¹' {x}) = Set.univ := by ext ω; simp
  rw [hunion, probReal_univ]

/-- Under a probability measure `P`, the support `binarySupport P X` of any measurable binary
random vector `X` is nonempty. -/
lemma binarySupport_nonempty {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p : ℕ} {X : Ω → Fin p → ℤˣ} (hX : Measurable X) :
    (binarySupport P X).Nonempty := by
  by_contra hemp
  have hsum := sum_binarySupport_measureReal_eq_one (P := P) hX
  rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.sum_empty] at hsum
  exact zero_ne_one hsum

/-- Under a probability measure `P`, `(binarySupport P X).card` is at least `1` for any measurable
binary random vector `X`. -/
lemma one_le_card_binarySupport {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p : ℕ} {X : Ω → Fin p → ℤˣ} (hX : Measurable X) :
    1 ≤ (binarySupport P X).card :=
  Finset.one_le_card.mpr (binarySupport_nonempty hX)

end BinarySupport

/-! ### 4. Rank of the Nonconstant Interaction Covariance Matrix -/

section NonconstInteractionRank

/-- Subtype of nonzero 0-1 exponent vectors in `Fin p → Fin 2`, indexing the `2 ^ p - 1`
nonconstant binary interaction monomials. -/
abbrev NonconstBitVec (p : ℕ) : Type := {Λ : Fin p → Fin 2 // Λ ≠ 0}

/-- Covariance matrix `Σ_{⟨X⟩ \ {1}}` of all nonconstant binary interaction observables of
`X : Ω → Fin p → ℤˣ` under `P`. -/
noncomputable def nonconstInteractionCov {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {p : ℕ} (X : Ω → Fin p → ℤˣ) : Matrix (NonconstBitVec p) (NonconstBitVec p) ℝ :=
  familyCovMatrix P (fun Λ : NonconstBitVec p ↦ binaryInteractionFun X Λ.val)
    (fun Λ : NonconstBitVec p ↦ binaryInteractionFun X Λ.val)

/-- Definitional equality for `nonconstInteractionCov`. -/
lemma nonconstInteractionCov_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {p : ℕ}
    (X : Ω → Fin p → ℤˣ) :
    nonconstInteractionCov P X =
      familyCovMatrix P (fun Λ : NonconstBitVec p ↦ binaryInteractionFun X Λ.val)
        (fun Λ : NonconstBitVec p ↦ binaryInteractionFun X Λ.val) := rfl

/-- Entrywise evaluation of `nonconstInteractionCov`. -/
@[simp, grind =] lemma nonconstInteractionCov_apply {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {p : ℕ} (X : Ω → Fin p → ℤˣ) (Λ₁ Λ₂ : NonconstBitVec p) :
    nonconstInteractionCov P X Λ₁ Λ₂ =
      cov[binaryInteractionFun X Λ₁.val, binaryInteractionFun X Λ₂.val; P] := rfl

/-- Symmetry of `nonconstInteractionCov P X`. -/
lemma isSymm_nonconstInteractionCov {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {p : ℕ}
    (X : Ω → Fin p → ℤˣ) :
    (nonconstInteractionCov P X).IsSymm :=
  isSymm_familyCovMatrix P _

/-- Positive semidefiniteness of `nonconstInteractionCov P X` for measurable `X` under a finite
measure `P`. -/
lemma posSemidef_nonconstInteractionCov {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {p : ℕ} {X : Ω → Fin p → ℤˣ} (hX : Measurable X) :
    (nonconstInteractionCov P X).PosSemidef :=
  posSemidef_familyCovMatrix fun Λ ↦ memLp_binaryInteractionFun hX Λ.val

private lemma variance_comp_binary_eq_zero_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p : ℕ} {X : Ω → Fin p → ℤˣ} (hX : Measurable X)
    (f : (Fin p → ℤˣ) → ℝ) :
    Var[fun ω ↦ f (X ω); P] = 0 ↔ ∃ m : ℝ, ∀ x ∈ binarySupport P X, f x = m := by
  let _ : DiscreteMeasurableSpace (Fin p → ℤˣ) := discreteMeasurableSpace_pi_unitsInt p
  have hf_lp : MemLp (fun ω ↦ f (X ω)) 2 P := by
    refine MemLp.of_bound (Measurable.of_discrete.comp hX).aestronglyMeasurable
      (∑ x : Fin p → ℤˣ, |f x|) ?_
    exact Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs]
      exact Finset.single_le_sum (fun x _ ↦ abs_nonneg (f x)) (Finset.mem_univ (X ω))
  refine ⟨fun hvar ↦ ?_, fun ⟨m, hm⟩ ↦ ?_⟩
  · refine ⟨P[fun ω ↦ f (X ω)], fun x hx ↦ ?_⟩
    rw [mem_binarySupport_iff] at hx
    have hne : P (X ⁻¹' {x}) ≠ 0 := fun h0 ↦ by simp [Measure.real, h0] at hx
    have hae := ae_eq_integral_of_variance_eq_zero hf_lp hvar
    by_contra hfx
    apply hne
    refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.mp hae)
    rw [Set.mem_preimage, Set.mem_singleton_iff] at hω
    simpa [hω] using hfx
  · have hae : (fun ω ↦ f (X ω)) =ᵐ[P] fun _ ↦ m := by
      rw [Filter.EventuallyEq, ae_iff]
      classical
      let Sc : Finset (Fin p → ℤˣ) := (binarySupport P X)ᶜ
      refine measure_mono_null
        (s := {ω | f (X ω) ≠ m})
        (t := ⋃ x ∈ (Sc : Set (Fin p → ℤˣ)), X ⁻¹' {x})
        (fun ω hω ↦ ?_) ?_
      · rw [Set.mem_iUnion₂]
        refine ⟨X ω, Finset.mem_coe.mpr (Finset.mem_compl.mpr fun hmem ↦ hω (hm (X ω) hmem)), rfl⟩
      · rw [measure_biUnion_null_iff (Finset.countable_toSet Sc)]
        intro x hx
        exact not_mem_binarySupport_iff_measure_eq_zero.mp
          (Finset.mem_compl.mp (Finset.mem_coe.mp hx))
    rw [variance_congr hae, ← covariance_self aemeasurable_const, covariance_const_left]

private def splitZeroEquiv (p : ℕ) :
    (ℝ × (NonconstBitVec p → ℝ)) ≃ₗ[ℝ] ((Fin p → Fin 2) → ℝ) where
  toFun u Λ := if h : Λ = 0 then u.1 else u.2 ⟨Λ, h⟩
  map_add' u v := by ext Λ; simp only [Pi.add_apply]; split_ifs <;> rfl
  map_smul' r u := by ext Λ; simp only [RingHom.id_apply, Pi.smul_apply]; split_ifs <;> rfl
  invFun d := (d 0, fun Λ ↦ d Λ.val)
  left_inv u := by
    ext
    · simp
    · rename_i Λ; exact dite_eq_right Λ.property
  right_inv d := by
    ext Λ
    by_cases h : Λ = 0
    · subst h; simp
    · exact dite_eq_right h

private lemma walshEvalEquiv_splitZeroEquiv (p : ℕ) (c₀ : ℝ) (c : NonconstBitVec p → ℝ)
    (x : Fin p → ℤˣ) :
    walshEvalEquiv p (splitZeroEquiv p (c₀, c)) x =
      c₀ + ∑ Λ : NonconstBitVec p, c Λ * binaryPowerVec x Λ.val := by
  rw [walshEvalEquiv_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin p → Fin 2))]
  have h0 : splitZeroEquiv p (c₀, c) 0 * binaryPowerVec x 0 = c₀ := by simp [splitZeroEquiv]
  rw [h0]
  congr 1
  refine Finset.sum_bij (fun Λ hΛ ↦ ⟨Λ, Finset.ne_of_mem_erase hΛ⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Subtype.ext_iff.mp h)
    (fun Λ _ ↦ ⟨Λ.val, Finset.mem_erase.mpr ⟨Λ.property, Finset.mem_univ _⟩, rfl⟩)
    fun Λ hΛ ↦ ?_
  have hne : Λ ≠ 0 := Finset.ne_of_mem_erase hΛ
  simp [splitZeroEquiv, hne]

/-- Adding `1` to the rank of `nonconstInteractionCov P X` yields the support cardinality
`(binarySupport P X).card`. -/
theorem rank_nonconstInteractionCov_add_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p : ℕ} {X : Ω → Fin p → ℤˣ} (hX : Measurable X) :
    (nonconstInteractionCov P X).rank + 1 = (binarySupport P X).card := by
  set S := binarySupport P X
  set M := nonconstInteractionCov P X
  have hU : ∀ Λ : NonconstBitVec p, MemLp (binaryInteractionFun X Λ.val) 2 P :=
    fun Λ ↦ memLp_binaryInteractionFun hX Λ.val
  let resLin : ((Fin p → ℤˣ) → ℝ) →ₗ[ℝ] (S → ℝ) :=
    { toFun := fun f x ↦ f x.val
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hres_surj : Function.Surjective resLin := fun g ↦ by
    classical
    refine ⟨fun x ↦ if hx : x ∈ S then g ⟨x, hx⟩ else 0, ?_⟩
    ext x
    exact dite_eq_left x.property
  let T : (ℝ × (NonconstBitVec p → ℝ)) →ₗ[ℝ] (S → ℝ) :=
    resLin.comp ((walshEvalEquiv p).toLinearMap.comp (splitZeroEquiv p).toLinearMap)
  have hT_surj : Function.Surjective T :=
    hres_surj.comp ((walshEvalEquiv p).surjective.comp (splitZeroEquiv p).surjective)
  have hker_mem : ∀ (c₀ : ℝ) (c : NonconstBitVec p → ℝ),
      (c₀, c) ∈ LinearMap.ker T ↔
        ∀ x ∈ S, c₀ + ∑ Λ : NonconstBitVec p, c Λ * binaryPowerVec x Λ.val = 0 := by
    intro c₀ c
    rw [LinearMap.mem_ker, funext_iff]
    refine ⟨fun h x hx ↦ ?_, fun h ⟨x, hx⟩ ↦ ?_⟩
    · simpa only [T, resLin, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply,
        LinearEquiv.coe_coe, Pi.zero_apply, walshEvalEquiv_splitZeroEquiv] using h ⟨x, hx⟩
    · simpa only [T, resLin, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply,
        LinearEquiv.coe_coe, Pi.zero_apply, walshEvalEquiv_splitZeroEquiv] using h x hx
  have hc_ker : ∀ {c : NonconstBitVec p → ℝ},
      c ∈ LinearMap.ker M.mulVecLin ↔
        ∃ m : ℝ, ∀ x ∈ S, ∑ Λ : NonconstBitVec p, c Λ * binaryPowerVec x Λ.val = m := by
    intro c
    dsimp only [M]
    rw [nonconstInteractionCov_def, mem_ker_mulVecLin_familyCovMatrix_iff hU]
    exact variance_comp_binary_eq_zero_iff hX
      (fun x ↦ ∑ Λ : NonconstBitVec p, c Λ * binaryPowerVec x Λ.val)
  let proj : LinearMap.ker T →ₗ[ℝ] LinearMap.ker M.mulVecLin :=
    { toFun := fun u ↦ ⟨u.val.2, hc_ker.mpr ⟨-u.val.1, fun x hx ↦ by
        linarith [(hker_mem u.val.1 u.val.2).mp u.property x hx]⟩⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hproj_bij : Function.Bijective proj := by
    refine ⟨fun u v huv ↦ ?_, fun w ↦ ?_⟩
    · have hc : u.val.2 = v.val.2 := congrArg Subtype.val huv
      obtain ⟨x₀, hx₀⟩ := binarySupport_nonempty (P := P) hX
      have hu0 := (hker_mem u.val.1 u.val.2).mp u.property x₀ hx₀
      have hv0 := (hker_mem v.val.1 v.val.2).mp v.property x₀ hx₀
      rw [hc] at hu0
      exact Subtype.ext (Prod.ext (by linarith) hc)
    · obtain ⟨m, hm⟩ := hc_ker.mp w.property
      refine ⟨⟨(-m, w.val), (hker_mem (-m) w.val).mpr fun x hx ↦ by linarith [hm x hx]⟩, ?_⟩
      exact Subtype.ext rfl
  have hfin_ker : Module.finrank ℝ (LinearMap.ker T) =
      Module.finrank ℝ (LinearMap.ker M.mulVecLin) :=
    (LinearEquiv.ofBijective proj hproj_bij).finrank_eq
  have hT_rn := LinearMap.finrank_range_add_finrank_ker T
  rw [LinearMap.range_eq_top.mpr hT_surj, finrank_top, Module.finrank_pi, Fintype.card_coe,
    Module.finrank_prod, Module.finrank_self, Module.finrank_pi, hfin_ker] at hT_rn
  have hM_rn := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  rw [Module.finrank_pi] at hM_rn
  change M.rank + Module.finrank ℝ (LinearMap.ker M.mulVecLin) =
    Fintype.card (NonconstBitVec p) at hM_rn
  omega

/-- The rank of the nonconstant binary interaction covariance matrix `nonconstInteractionCov P X`
of a measurable binary random vector `X : Ω → Fin p → ℤˣ` under a probability measure `P` equals
`(binarySupport P X).card - 1`. -/
theorem rank_nonconstInteractionCov {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p : ℕ} {X : Ω → Fin p → ℤˣ} (hX : Measurable X) :
    (nonconstInteractionCov P X).rank = (binarySupport P X).card - 1 := by
  have h := rank_nonconstInteractionCov_add_one (P := P) hX; omega

end NonconstInteractionRank

/-! ### 5. Binary Conditional Independence, BELIEF Expansion, and Measure-Theoretic Bridges -/

section BinaryCondIndep

/-- Elementary cell-probability conditional independence `A ⊥ C | B` for binary random vectors
`A : Ω → Fin r → ℤˣ`, `B : Ω → Fin s → ℤˣ`, and `C : Ω → Fin t → ℤˣ` under `P`: on every
positive-probability conditioning cell `0 < P.real (B ⁻¹' {b})`, the conditional joint cell
probability factorizes as the product of the conditional marginals. -/
def BinaryCondIndep {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {r s t : ℕ}
    (A : Ω → Fin r → ℤˣ) (B : Ω → Fin s → ℤˣ) (C : Ω → Fin t → ℤˣ) : Prop :=
  ∀ (a : Fin r → ℤˣ) (b : Fin s → ℤˣ) (c : Fin t → ℤˣ),
    0 < P.real (B ⁻¹' {b}) →
    P.real ((A ⁻¹' {a} ∩ C ⁻¹' {c}) ∩ B ⁻¹' {b}) / P.real (B ⁻¹' {b}) =
      (P.real (A ⁻¹' {a} ∩ B ⁻¹' {b}) / P.real (B ⁻¹' {b})) *
        (P.real (C ⁻¹' {c} ∩ B ⁻¹' {b}) / P.real (B ⁻¹' {b}))

/-- Definitional equality for `BinaryCondIndep`. -/
lemma binaryCondIndep_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {r s t : ℕ}
    (A : Ω → Fin r → ℤˣ) (B : Ω → Fin s → ℤˣ) (C : Ω → Fin t → ℤˣ) :
    BinaryCondIndep P A B C =
      (∀ (a : Fin r → ℤˣ) (b : Fin s → ℤˣ) (c : Fin t → ℤˣ),
        0 < P.real (B ⁻¹' {b}) →
        P.real ((A ⁻¹' {a} ∩ C ⁻¹' {c}) ∩ B ⁻¹' {b}) / P.real (B ⁻¹' {b}) =
          (P.real (A ⁻¹' {a} ∩ B ⁻¹' {b}) / P.real (B ⁻¹' {b})) *
            (P.real (C ⁻¹' {c} ∩ B ⁻¹' {b}) / P.real (B ⁻¹' {b}))) := rfl

/-- Cell-probability characterization of `BinaryCondIndep`. -/
@[simp, grind =] lemma binaryCondIndep_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {r s t : ℕ} {A : Ω → Fin r → ℤˣ} {B : Ω → Fin s → ℤˣ} {C : Ω → Fin t → ℤˣ} :
    BinaryCondIndep P A B C ↔
      ∀ (a : Fin r → ℤˣ) (b : Fin s → ℤˣ) (c : Fin t → ℤˣ),
        0 < P.real (B ⁻¹' {b}) →
        P.real ((A ⁻¹' {a} ∩ C ⁻¹' {c}) ∩ B ⁻¹' {b}) / P.real (B ⁻¹' {b}) =
          (P.real (A ⁻¹' {a} ∩ B ⁻¹' {b}) / P.real (B ⁻¹' {b})) *
            (P.real (C ⁻¹' {c} ∩ B ⁻¹' {b}) / P.real (B ⁻¹' {b})) := Iff.rfl

/-- Symmetry of `BinaryCondIndep` between `A` and `C` given `B`. -/
@[symm] lemma BinaryCondIndep.symm {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {r s t : ℕ}
    {A : Ω → Fin r → ℤˣ} {B : Ω → Fin s → ℤˣ} {C : Ω → Fin t → ℤˣ}
    (h : BinaryCondIndep P A B C) :
    BinaryCondIndep P C B A := fun c b a hb ↦ by
  rw [Set.inter_comm (C ⁻¹' {c}), mul_comm]
  exact h a b c hb

/-- Equivalence form of symmetry for `BinaryCondIndep`. -/
lemma binaryCondIndep_comm {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {r s t : ℕ}
    {A : Ω → Fin r → ℤˣ} {B : Ω → Fin s → ℤˣ} {C : Ω → Fin t → ℤˣ} :
    BinaryCondIndep P A B C ↔ BinaryCondIndep P C B A :=
  ⟨.symm, .symm⟩

/-- Under a finite measure `P`, `BinaryCondIndep P A B C` is equivalent to the cleared-denominator
identity `P(A = a, C = c, B = b) P(B = b) = P(A = a, B = b) P(C = c, B = b)` across all cells
`(a, b, c)`, including zero-probability conditioning cells. -/
lemma binaryCondIndep_iff_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {r s t : ℕ} {A : Ω → Fin r → ℤˣ} {B : Ω → Fin s → ℤˣ}
    {C : Ω → Fin t → ℤˣ} :
    BinaryCondIndep P A B C ↔
      ∀ (a : Fin r → ℤˣ) (b : Fin s → ℤˣ) (c : Fin t → ℤˣ),
        P.real ((A ⁻¹' {a} ∩ C ⁻¹' {c}) ∩ B ⁻¹' {b}) * P.real (B ⁻¹' {b}) =
          P.real (A ⁻¹' {a} ∩ B ⁻¹' {b}) * P.real (C ⁻¹' {c} ∩ B ⁻¹' {b}) := by
  refine ⟨fun h a b c ↦ ?_, fun hmul a b c hb ↦ ?_⟩
  · by_cases hb : 0 < P.real (B ⁻¹' {b})
    · have hdiv := h a b c hb
      have hne : P.real (B ⁻¹' {b}) ≠ 0 := hb.ne'
      field_simp [hne] at hdiv
      linarith
    · have hb0 : P.real (B ⁻¹' {b}) = 0 := le_antisymm (not_lt.mp hb) measureReal_nonneg
      have hP0 : P (B ⁻¹' {b}) = 0 := (measureReal_eq_zero_iff (measure_ne_top P _)).mp hb0
      have hAB0 : P (A ⁻¹' {a} ∩ B ⁻¹' {b}) = 0 := measure_mono_null Set.inter_subset_right hP0
      have hABr0 : P.real (A ⁻¹' {a} ∩ B ⁻¹' {b}) = 0 :=
        (measureReal_eq_zero_iff (measure_ne_top P _)).mpr hAB0
      rw [hb0, hABr0, mul_zero, zero_mul]
  · have hne : P.real (B ⁻¹' {b}) ≠ 0 := hb.ne'
    field_simp [hne]
    exact hmul a b c

/-- Cellwise conditional expectation of a real random variable `Z` on the fiber `B ⁻¹' {b}` of a
binary random vector `B : Ω → Fin s → ℤˣ`, set to `0` on zero-probability fibers. -/
noncomputable def binaryCellCondExp {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {s : ℕ} (B : Ω → Fin s → ℤˣ) (Z : Ω → ℝ) (b : Fin s → ℤˣ) : ℝ :=
  if 0 < P.real (B ⁻¹' {b}) then (∫ ω in B ⁻¹' {b}, Z ω ∂P) / P.real (B ⁻¹' {b}) else 0

/-- Definitional equality for `binaryCellCondExp`. -/
lemma binaryCellCondExp_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {s : ℕ} (B : Ω → Fin s → ℤˣ) (Z : Ω → ℝ) (b : Fin s → ℤˣ) :
    binaryCellCondExp P B Z b =
      if 0 < P.real (B ⁻¹' {b}) then (∫ ω in B ⁻¹' {b}, Z ω ∂P) / P.real (B ⁻¹' {b}) else 0 := rfl

/-- Measure-theoretic conditional expectation `P[Z | σ(B)]` given a measurable binary random vector
`B : Ω → Fin s → ℤˣ` agrees `P`-almost everywhere with the cellwise conditional average
`ω ↦ binaryCellCondExp P B Z (B ω)`. -/
theorem condExp_comap_binary_ae_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {s : ℕ} {B : Ω → Fin s → ℤˣ} {Z : Ω → ℝ}
    (hB : Measurable B) (hZ : Integrable Z P) :
    P[Z | MeasurableSpace.comap B inferInstance] =ᵐ[P]
      fun ω ↦ binaryCellCondExp P B Z (B ω) := by
  let _ : MeasurableSingletonClass ℤˣ := measurableSingletonClass_unitsInt
  let _ : DiscreteMeasurableSpace (Fin s → ℤˣ) := discreteMeasurableSpace_pi_unitsInt s
  let φ : (Fin s → ℤˣ) → ℝ := binaryCellCondExp P B Z
  have hφ_disc : Measurable φ := Measurable.of_discrete
  have hφ_meas : Measurable[MeasurableSpace.comap B inferInstance] (fun ω ↦ φ (B ω)) :=
    hφ_disc.comp (comap_measurable B)
  have hφ_lp : MemLp (fun ω ↦ φ (B ω)) 1 P := by
    refine MemLp.of_bound (hφ_disc.comp hB).aestronglyMeasurable (∑ b : Fin s → ℤˣ, |φ b|) ?_
    exact Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs]
      exact Finset.single_le_sum (fun b _ ↦ abs_nonneg (φ b)) (Finset.mem_univ (B ω))
  have _ : SigmaFinite (P.trim hB.comap_le) :=
    (inferInstance : IsFiniteMeasure (P.trim hB.comap_le)).toSigmaFinite
  refine (TauCeti.MeasureTheory.ae_eq_condExp_of_forall_setIntegral_fiber_eq hB hZ
    (hφ_lp.integrable le_rfl) hφ_meas.stronglyMeasurable.aestronglyMeasurable fun b ↦ ?_).symm
  have hcongr : ∫ ω in B ⁻¹' {b}, φ (B ω) ∂P = ∫ _ in B ⁻¹' {b}, φ b ∂P :=
    setIntegral_congr_fun (hB .of_discrete) fun ω hω ↦ by
      rw [Set.mem_preimage, Set.mem_singleton_iff] at hω
      rw [hω]
  rw [hcongr, setIntegral_const, smul_eq_mul]
  dsimp only [φ, binaryCellCondExp]
  by_cases hb : 0 < P.real (B ⁻¹' {b})
  · rw [ite_eq_left hb, mul_div_cancel₀ _ hb.ne']
  · have hb0 : P.real (B ⁻¹' {b}) = 0 := le_antisymm (not_lt.mp hb) measureReal_nonneg
    have hP0 : P (B ⁻¹' {b}) = 0 := (measureReal_eq_zero_iff (measure_ne_top P _)).mp hb0
    rw [ite_eq_right hb, mul_zero, setIntegral_measure_zero _ hP0]

/-- Binary expansion linear effect (BELIEF) representation: for any integrable `Z : Ω → ℝ` and
measurable binary random vector `B : Ω → Fin s → ℤˣ`, the conditional expectation `P[Z | σ(B)]`
admits an exact `P`-almost-everywhere linear expansion in the `2 ^ s` binary interaction features
`binaryPowerVec (B ω) Δ`. -/
theorem exists_condExp_comap_binary_eq_sum_powerVec {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {s : ℕ} {B : Ω → Fin s → ℤˣ} {Z : Ω → ℝ}
    (hB : Measurable B) (hZ : Integrable Z P) :
    ∃ α : (Fin s → Fin 2) → ℝ,
      P[Z | MeasurableSpace.comap B inferInstance] =ᵐ[P]
        fun ω ↦ ∑ Δ : Fin s → Fin 2, α Δ * binaryPowerVec (B ω) Δ := by
  refine ⟨(walshEvalEquiv s).symm (binaryCellCondExp P B Z), ?_⟩
  refine (condExp_comap_binary_ae_eq hB hZ).trans (Filter.EventuallyEq.of_eq ?_)
  ext ω
  exact ((walshEvalEquiv s).apply_symm_apply (binaryCellCondExp P B Z) |> congrFun <| B ω).symm

private lemma binaryCellCondExp_indicator_one {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {s : ℕ} (B : Ω → Fin s → ℤˣ) {E : Set Ω} (hE : MeasurableSet E) (b : Fin s → ℤˣ) :
    binaryCellCondExp P B (E.indicator fun _ ↦ (1 : ℝ)) b =
      if 0 < P.real (B ⁻¹' {b}) then P.real (E ∩ B ⁻¹' {b}) / P.real (B ⁻¹' {b}) else 0 := by
  simp only [binaryCellCondExp]
  congr 1
  rw [setIntegral_indicator hE, setIntegral_const, smul_eq_mul, mul_one, Set.inter_comm]

private lemma comp_binary_ae_eq_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {s : ℕ} {B : Ω → Fin s → ℤˣ} {f g : (Fin s → ℤˣ) → ℝ} :
    ((fun ω ↦ f (B ω)) =ᵐ[P] fun ω ↦ g (B ω)) ↔
      ∀ b : Fin s → ℤˣ, 0 < P.real (B ⁻¹' {b}) → f b = g b := by
  refine ⟨fun hae b hb ↦ ?_, fun hall ↦ ?_⟩
  · have hne : P (B ⁻¹' {b}) ≠ 0 := fun h0 ↦ by simp [Measure.real, h0] at hb
    by_contra hfg
    apply hne
    refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.mp hae)
    rw [Set.mem_preimage, Set.mem_singleton_iff] at hω
    simpa [hω] using hfg
  · rw [Filter.EventuallyEq, ae_iff]
    classical
    let Sc : Finset (Fin s → ℤˣ) := (binarySupport P B)ᶜ
    refine measure_mono_null
      (s := {ω | f (B ω) ≠ g (B ω)})
      (t := ⋃ b ∈ (Sc : Set (Fin s → ℤˣ)), B ⁻¹' {b})
      (fun ω hω ↦ ?_) ?_
    · rw [Set.mem_iUnion₂]
      refine ⟨B ω, Finset.mem_coe.mpr (Finset.mem_compl.mpr fun hmem ↦ hω (hall (B ω) ?_)), rfl⟩
      exact mem_binarySupport_iff.mp hmem
    · rw [measure_biUnion_null_iff (Finset.countable_toSet Sc)]
      intro b hb
      exact not_mem_binarySupport_iff_measure_eq_zero.mp
        (Finset.mem_compl.mp (Finset.mem_coe.mp hb))

/-- Equivalence between elementary cell-probability conditional independence `BinaryCondIndep` and
measure-theoretic sub-`σ`-algebra conditional independence `SubsigmaCondIndep` on an arbitrary
probability space (without `[StandardBorelSpace Ω]`). -/
theorem binaryCondIndep_iff_subsigmaCondIndep {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {r s t : ℕ}
    {A : Ω → Fin r → ℤˣ} {B : Ω → Fin s → ℤˣ} {C : Ω → Fin t → ℤˣ}
    (hA : Measurable A) (hB : Measurable B) (hC : Measurable C) :
    BinaryCondIndep P A B C ↔
      SubsigmaCondIndep (MeasurableSpace.comap B inferInstance)
        (MeasurableSpace.comap A inferInstance)
        (MeasurableSpace.comap C inferInstance) P := by
  let _ : DiscreteMeasurableSpace (Fin r → ℤˣ) := discreteMeasurableSpace_pi_unitsInt r
  let _ : DiscreteMeasurableSpace (Fin s → ℤˣ) := discreteMeasurableSpace_pi_unitsInt s
  let _ : DiscreteMeasurableSpace (Fin t → ℤˣ) := discreteMeasurableSpace_pi_unitsInt t
  have hind_iff : ∀ {t₁ t₂ : Set Ω}, MeasurableSet t₁ → MeasurableSet t₂ →
      ((P[(t₁ ∩ t₂).indicator (fun _ ↦ (1 : ℝ)) | MeasurableSpace.comap B inferInstance] =ᵐ[P]
        P[t₁.indicator (fun _ ↦ (1 : ℝ)) | MeasurableSpace.comap B inferInstance] *
          P[t₂.indicator (fun _ ↦ (1 : ℝ)) | MeasurableSpace.comap B inferInstance]) ↔
        ∀ b : Fin s → ℤˣ, 0 < P.real (B ⁻¹' {b}) →
          P.real ((t₁ ∩ t₂) ∩ B ⁻¹' {b}) / P.real (B ⁻¹' {b}) =
            (P.real (t₁ ∩ B ⁻¹' {b}) / P.real (B ⁻¹' {b})) *
              (P.real (t₂ ∩ B ⁻¹' {b}) / P.real (B ⁻¹' {b}))) := by
    intro t₁ t₂ ht₁ ht₂
    have ce12 := condExp_comap_binary_ae_eq (P := P) hB
      ((integrable_const (μ := P) (1 : ℝ)).indicator (ht₁.inter ht₂))
    have ce1 := condExp_comap_binary_ae_eq (P := P) hB
      ((integrable_const (μ := P) (1 : ℝ)).indicator ht₁)
    have ce2 := condExp_comap_binary_ae_eq (P := P) hB
      ((integrable_const (μ := P) (1 : ℝ)).indicator ht₂)
    let g₁₂ : (Fin s → ℤˣ) → ℝ := fun b ↦
      binaryCellCondExp P B (t₁.indicator fun _ ↦ (1 : ℝ)) b *
        binaryCellCondExp P B (t₂.indicator fun _ ↦ (1 : ℝ)) b
    have hmul_eq : ((fun ω ↦ binaryCellCondExp P B (t₁.indicator fun _ ↦ (1 : ℝ)) (B ω)) *
        fun ω ↦ binaryCellCondExp P B (t₂.indicator fun _ ↦ (1 : ℝ)) (B ω)) =
        fun ω ↦ g₁₂ (B ω) := funext fun _ ↦ rfl
    refine ⟨fun h b hb ↦ ?_, fun h ↦ ?_⟩
    · have hae : (fun ω ↦ binaryCellCondExp P B ((t₁ ∩ t₂).indicator fun _ ↦ (1 : ℝ)) (B ω)) =ᵐ[P]
          fun ω ↦ g₁₂ (B ω) :=
        ce12.symm.trans (h.trans (hmul_eq ▸ Filter.EventuallyEq.mul ce1 ce2))
      have hb_eq := (comp_binary_ae_eq_iff (P := P) (B := B)).mp hae b hb
      simpa only [g₁₂, binaryCellCondExp_indicator_one P B (ht₁.inter ht₂),
        binaryCellCondExp_indicator_one P B ht₁, binaryCellCondExp_indicator_one P B ht₂,
        ite_eq_left hb] using hb_eq
    · have hae : (fun ω ↦ binaryCellCondExp P B ((t₁ ∩ t₂).indicator fun _ ↦ (1 : ℝ)) (B ω)) =ᵐ[P]
          fun ω ↦ g₁₂ (B ω) :=
        (comp_binary_ae_eq_iff (P := P) (B := B)).mpr fun b hb ↦ by
          simpa only [g₁₂, binaryCellCondExp_indicator_one P B (ht₁.inter ht₂),
            binaryCellCondExp_indicator_one P B ht₁, binaryCellCondExp_indicator_one P B ht₂,
            ite_eq_left hb] using h b hb
      exact ce12.trans (hae.trans (hmul_eq ▸ Filter.EventuallyEq.mul ce1 ce2).symm)
  refine ⟨fun hCI t₁ ht₁ t₂ ht₂ ↦ ?_, fun hSub a b c hb ↦ ?_⟩
  · obtain ⟨S₁, _, rfl⟩ := ht₁
    obtain ⟨S₂, _, rfl⟩ := ht₂
    rw [hind_iff (hA .of_discrete) (hC .of_discrete)]
    intro b hb
    classical
    let F₁ : Finset (Fin r → ℤˣ) := Finset.univ.filter (· ∈ S₁)
    let F₂ : Finset (Fin t → ℤˣ) := Finset.univ.filter (· ∈ S₂)
    have hpre₁ : A ⁻¹' S₁ ∩ B ⁻¹' {b} = ⋃ a ∈ F₁, A ⁻¹' {a} ∩ B ⁻¹' {b} := by ext ω; simp [F₁]
    have hpre₂ : C ⁻¹' S₂ ∩ B ⁻¹' {b} = ⋃ c ∈ F₂, C ⁻¹' {c} ∩ B ⁻¹' {b} := by ext ω; simp [F₂]
    have hpre₁₂ : (A ⁻¹' S₁ ∩ C ⁻¹' S₂) ∩ B ⁻¹' {b} =
        ⋃ p ∈ F₁ ×ˢ F₂, (A ⁻¹' {p.1} ∩ C ⁻¹' {p.2}) ∩ B ⁻¹' {b} := by ext ω; simp [F₁, F₂]
    have hsum₁ : P.real (A ⁻¹' S₁ ∩ B ⁻¹' {b}) =
        ∑ a ∈ F₁, P.real (A ⁻¹' {a} ∩ B ⁻¹' {b}) := by
      rw [hpre₁, measureReal_biUnion_finset]
      · exact fun a₁ _ a₂ _ hne ↦
          (pairwise_disjoint_fiber A hne).mono Set.inter_subset_left Set.inter_subset_left
      · exact fun _ _ ↦ (hA .of_discrete).inter (hB .of_discrete)
    have hsum₂ : P.real (C ⁻¹' S₂ ∩ B ⁻¹' {b}) =
        ∑ c ∈ F₂, P.real (C ⁻¹' {c} ∩ B ⁻¹' {b}) := by
      rw [hpre₂, measureReal_biUnion_finset]
      · exact fun c₁ _ c₂ _ hne ↦
          (pairwise_disjoint_fiber C hne).mono Set.inter_subset_left Set.inter_subset_left
      · exact fun _ _ ↦ (hC .of_discrete).inter (hB .of_discrete)
    have hsum₁₂ : P.real ((A ⁻¹' S₁ ∩ C ⁻¹' S₂) ∩ B ⁻¹' {b}) =
        ∑ a ∈ F₁, ∑ c ∈ F₂, P.real ((A ⁻¹' {a} ∩ C ⁻¹' {c}) ∩ B ⁻¹' {b}) := by
      rw [hpre₁₂, measureReal_biUnion_finset, Finset.sum_product]
      · intro p₁ _ p₂ _ hne
        change Disjoint _ _
        rw [Set.disjoint_left]
        rintro ω ⟨⟨ha₁, hc₁⟩, -⟩ ⟨⟨ha₂, hc₂⟩, -⟩
        exact hne (Prod.ext (ha₁.symm.trans ha₂) (hc₁.symm.trans hc₂))
      · exact fun _ _ ↦ ((hA .of_discrete).inter (hC .of_discrete)).inter (hB .of_discrete)
    rw [hsum₁₂, hsum₁, hsum₂, Finset.sum_div, Finset.sum_div, Finset.sum_div, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun c _ ↦ hCI a b c hb
  · have ht₁ : MeasurableSet[MeasurableSpace.comap A inferInstance] (A ⁻¹' {a}) :=
      ⟨{a}, .of_discrete, rfl⟩
    have ht₂ : MeasurableSet[MeasurableSpace.comap C inferInstance] (C ⁻¹' {c}) :=
      ⟨{c}, .of_discrete, rfl⟩
    exact (hind_iff (hA .of_discrete) (hC .of_discrete)).mp (hSub ht₁ ht₂) b hb

/-- On a standard Borel probability space, elementary binary conditional independence
`BinaryCondIndep P A B C` coincides with Mathlib's `A ⟂ᵢ[B, hB; P] C`. -/
theorem binaryCondIndep_iff_condIndepFun {Ω : Type*} [MeasurableSpace Ω]
    [StandardBorelSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {r s t : ℕ}
    {A : Ω → Fin r → ℤˣ} {B : Ω → Fin s → ℤˣ} {C : Ω → Fin t → ℤˣ}
    (hA : Measurable A) (hB : Measurable B) (hC : Measurable C) :
    BinaryCondIndep P A B C ↔ A ⟂ᵢ[B, hB; P] C := by
  rw [binaryCondIndep_iff_subsigmaCondIndep hA hB hC,
    subsigmaCondIndep_iff_condIndep hB.comap_le hA.comap_le hC.comap_le,
    ← condIndepFun_iff_condIndep]

end BinaryCondIndep

end Papers.arxiv_2603_24763
