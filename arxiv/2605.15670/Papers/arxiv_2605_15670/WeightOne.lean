module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Azhar Farooq, "Rota Baxter Operators on
   Truncated Polynomial Algebras", arXiv:2605.15670, https://arxiv.org/abs/2605.15670. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_15670.Preliminaries
public import PaperLib.AlgebraicGeometry.Variety.AffineZariski
public import Mathlib.Data.Matrix.Basis
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Topology.Homeomorph.Defs

import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Weight-One Rota–Baxter Operators and Idempotent Matrix Varieties

This module formalizes the rescaling reduction for nonzero weights, the structural analysis and
complete classification of weight-one Rota–Baxter operators on
$R = K[x_1, \dots, x_n] / \mathfrak{m}^2$ over a field $K$ of characteristic zero for every
$n \in \mathbb{N}$, the disjoint-union parameterization by pairs of idempotent $n \times n$
matrices, and the affine Zariski variety isomorphism onto two disjoint copies of the variety of
idempotent matrices. All results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2605_15670.isRotaBaxterOperator_inv_smul_of_ne_zero`,
  `Papers.arxiv_2605_15670.isRotaBaxterOperator_iff_inv_smul`,
  `Papers.arxiv_2605_15670.rotaBaxterRescaleEquiv`: nonzero-weight rescaling reduction.
- `Papers.arxiv_2605_15670.map_linPart_le_of_isRotaBaxterOperator_one`,
  `Papers.arxiv_2605_15670.wtOneRestrict`,
  `Papers.arxiv_2605_15670.wtOneRestrict_sq_add_self_eq_zero`,
  `Papers.arxiv_2605_15670.apply_one_eq_zero_or_neg_one_of_isRotaBaxterOperator_one`,
  `Papers.arxiv_2605_15670.wtOne_form_of_isRotaBaxterOperator_one`: $V$-invariance,
  $L^2 + L = 0$ on $V$, and $P(1) \in \{0, -1\}$.
- `Papers.arxiv_2605_15670.wtOneOp`, `Papers.arxiv_2605_15670.isRotaBaxterOperator_one_iff`,
  `Papers.arxiv_2605_15670.isRotaBaxterOperator_one_iff_eq_wtOneOp`,
  `Papers.arxiv_2605_15670.isRotaBaxterOperator_of_ne_zero_iff`: full weight-one and
  nonzero-weight classifications on `TruncPolyAlg K n`.
- `Papers.arxiv_2605_15670.idempotentMatrixSet`, `Papers.arxiv_2605_15670.IdempotentMatrix`,
  `Papers.arxiv_2605_15670.idempotentMatrixEquivEnd`,
  `Papers.arxiv_2605_15670.rotaBaxterOneEquivDisjointIdempotents`,
  `Papers.arxiv_2605_15670.rotaBaxterOneEquivSumIdempotentMatrix`: disjoint-union bijections.
- `Papers.arxiv_2605_15670.idempotentMatrixCoordSet`,
  `Papers.arxiv_2605_15670.wtOneMatrixCoordSet`,
  `Papers.arxiv_2605_15670.wtOneZeroBranchCoordSet`,
  `Papers.arxiv_2605_15670.wtOneNegOneBranchCoordSet`,
  `Papers.arxiv_2605_15670.wtOneVarietyEmbed`, `Papers.arxiv_2605_15670.wtOneVarietyRetract`,
  `Papers.arxiv_2605_15670.wtOneDisjointIdempotentCoordSet`,
  `Papers.arxiv_2605_15670.wtOneMatrixCoordHomeomorph`,
  `Papers.arxiv_2605_15670.wtOneMatrixCoordHomeomorphSum`: affine Zariski closed loci,
  clopen decomposition, polynomial morphisms, and Zariski homeomorphisms.
- `Papers.arxiv_2605_15670.wtOneAlphaZeroSampleOp`,
  `Papers.arxiv_2605_15670.wtOneAlphaNegOneSampleOp`: $n = 2$ non-scalar witnesses.

## Source correspondence

- `main.tex` (`arXiv:2605.15670`), Section 4 `\label{sec:wt1}`:
  - Lemma `\label{lem:rescale}`: `isRotaBaxterOperator_inv_smul_of_ne_zero`,
    `isRotaBaxterOperator_iff_inv_smul`, `rotaBaxterRescaleEquiv`,
    `isRotaBaxterOperator_of_ne_zero_iff`.
  - Lemma `\label{lem:wt1_form}`: `map_linPart_le_of_isRotaBaxterOperator_one`, `wtOneRestrict`,
    `wtOneRestrict_sq_add_self_eq_zero`, `apply_one_eq_zero_or_neg_one_of_isRotaBaxterOperator_one`,
    `wtOne_form_of_isRotaBaxterOperator_one`.
  - Theorem `\label{thm:wt1}`: `wtOneOp`, `isRotaBaxterOperator_one_wtOneOp`,
    `isRotaBaxterOperator_one_iff`, `isRotaBaxterOperator_one_iff_eq_wtOneOp`.
  - Corollary `\label{cor:wt1geo}`: `idempotentMatrixSet`, `IdempotentMatrix`,
    `idempotentMatrixEquivEnd`, `rotaBaxterOneEquivDisjointIdempotents`,
    `rotaBaxterOneEquivSumIdempotentMatrix`, `idempotentMatrixCoordSet`, `wtOneMatrixCoordSet`,
    `wtOneZeroBranchCoordSet`, `wtOneNegOneBranchCoordSet`, `wtOneVarietyEmbed`,
    `wtOneVarietyRetract`, `wtOneDisjointIdempotentCoordSet`, `wtOneMatrixCoordHomeomorph`,
    `wtOneMatrixCoordHomeomorphSum`.

## Formalization Notes

None.
-/

@[expose] public section
namespace Papers.arxiv_2605_15670
noncomputable section

section Rescale
variable {K A : Type*} [Field K] [NonUnitalSemiring A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A]

/-- Rescaling a Rota–Baxter operator of nonzero weight $w$ by $w^{-1}$ gives weight $1$. -/
theorem isRotaBaxterOperator_inv_smul_of_ne_zero {w : K} (hw : w ≠ 0) {P : A →ₗ[K] A}
    (hP : IsRotaBaxterOperator w P) : IsRotaBaxterOperator (1 : K) (w⁻¹ • P) := by
  simpa only [inv_mul_cancel₀ hw] using hP.smul w⁻¹

/-- $P$ has nonzero weight $w$ iff $w^{-1} \cdot P$ has weight $1$. -/
theorem isRotaBaxterOperator_iff_inv_smul {w : K} {P : A →ₗ[K] A} (hw : w ≠ 0) :
    IsRotaBaxterOperator w P ↔ IsRotaBaxterOperator (1 : K) (w⁻¹ • P) := by
  refine ⟨isRotaBaxterOperator_inv_smul_of_ne_zero hw, fun hQ ↦ ?_⟩
  have hsmul := hQ.smul w
  rwa [mul_one, smul_smul, mul_inv_cancel₀ hw, one_smul] at hsmul

/-- Canonical bijection between weight-$w$ ($w \neq 0$) and weight-$1$ Rota–Baxter operators. -/
def rotaBaxterRescaleEquiv {w : K} (hw : w ≠ 0) :
    RotaBaxterOperator w A ≃ RotaBaxterOperator (1 : K) A where
  toFun P := RotaBaxterOperator.ofIsRotaBaxterOperator (w⁻¹ • P.toLinearMap)
    (isRotaBaxterOperator_inv_smul_of_ne_zero hw P.isRotaBaxterOperator)
  invFun Q := RotaBaxterOperator.ofIsRotaBaxterOperator (w • Q.toLinearMap)
    (by simpa only [mul_one] using Q.isRotaBaxterOperator.smul w)
  left_inv P := by ext x; simp [smul_smul, mul_inv_cancel₀ hw]
  right_inv Q := by ext x; simp [smul_smul, inv_mul_cancel₀ hw]

/-- Definitional unfolding of `rotaBaxterRescaleEquiv`. -/
theorem rotaBaxterRescaleEquiv_def {w : K} (hw : w ≠ 0) :
    rotaBaxterRescaleEquiv (A := A) hw =
      ⟨fun P ↦ RotaBaxterOperator.ofIsRotaBaxterOperator (w⁻¹ • P.toLinearMap)
        (isRotaBaxterOperator_inv_smul_of_ne_zero hw P.isRotaBaxterOperator),
       fun Q ↦ RotaBaxterOperator.ofIsRotaBaxterOperator (w • Q.toLinearMap)
        (by simpa only [mul_one] using Q.isRotaBaxterOperator.smul w),
       fun P ↦ by ext x; simp [smul_smul, mul_inv_cancel₀ hw],
       fun Q ↦ by ext x; simp [smul_smul, inv_mul_cancel₀ hw]⟩ := rfl

/-- Pointwise evaluation of `rotaBaxterRescaleEquiv hw P`. -/
@[simp, grind =] theorem rotaBaxterRescaleEquiv_apply {w : K} (hw : w ≠ 0)
    (P : RotaBaxterOperator w A) (x : A) : rotaBaxterRescaleEquiv hw P x = w⁻¹ • P x := rfl

/-- Underlying linear map of `rotaBaxterRescaleEquiv hw P`. -/
@[simp, grind =] theorem toLinearMap_rotaBaxterRescaleEquiv {w : K} (hw : w ≠ 0)
    (P : RotaBaxterOperator w A) :
    (rotaBaxterRescaleEquiv hw P).toLinearMap = w⁻¹ • P.toLinearMap := rfl

/-- Pointwise evaluation of `(rotaBaxterRescaleEquiv hw).symm Q`. -/
@[simp, grind =] theorem rotaBaxterRescaleEquiv_symm_apply {w : K} (hw : w ≠ 0)
    (Q : RotaBaxterOperator (1 : K) A) (x : A) :
    (rotaBaxterRescaleEquiv hw).symm Q x = w • Q x := rfl

/-- Underlying linear map of `(rotaBaxterRescaleEquiv hw).symm Q`. -/
@[simp, grind =] theorem toLinearMap_rotaBaxterRescaleEquiv_symm {w : K} (hw : w ≠ 0)
    (Q : RotaBaxterOperator (1 : K) A) :
    ((rotaBaxterRescaleEquiv hw).symm Q).toLinearMap = w • Q.toLinearMap := rfl
end Rescale

section WeightOneForm

/-- Any weight-one Rota–Baxter operator on `TruncPolyAlg K n` preserves
$V = \mathfrak{m}/\mathfrak{m}^2$. -/
theorem map_linPart_le_of_isRotaBaxterOperator_one {K : Type*} [Field K] {n : ℕ}
    {P : Module.End K (TruncPolyAlg K n)} (hP : IsRotaBaxterOperator (1 : K) P) :
    (linPart K n).map P ≤ linPart K n := by
  rintro _ ⟨x, hx, rfl⟩
  rw [mem_linPart_iff]
  have hid := (isRotaBaxterOperator_one_iff_paper P).mp hP x x
  have hmul : x * P x + P x * x + x * x = (2 * scalarPart (P x)) • x := by
    have hmul1 : x * P x = scalarPart (P x) • x := by
      conv_lhs => rw [eq_algebraMap_scalarPart_add_linProj (P x)]
      rw [mul_add, mul_comm x (algebraMap K _ _), algebraMap_mul_eq_smul,
        mul_eq_zero_of_mem_linPart hx (linProj (P x)).2, add_zero]
    rw [hmul1, mul_comm (P x) x, hmul1, mul_eq_zero_of_mem_linPart hx hx, add_zero, two_mul,
      add_smul]
  have hid' : P x * P x = (2 * scalarPart (P x)) • P x := by rw [hid, hmul, map_smul]
  have hscal := congr_arg scalarPart hid'
  simp only [scalarPart_mul, map_smul, smul_eq_mul] at hscal
  exact mul_self_eq_zero.mp (by linear_combination -hscal)

/-- Restriction of a weight-one Rota–Baxter operator $P$ to $L = P|_V \in \mathrm{End}_K(V)$. -/
def wtOneRestrict {K : Type*} [Field K] {n : ℕ} {P : Module.End K (TruncPolyAlg K n)}
    (hP : IsRotaBaxterOperator (1 : K) P) : Module.End K (linPart K n) :=
  P.restrict (Submodule.map_le_iff_le_comap.mp (map_linPart_le_of_isRotaBaxterOperator_one hP))

/-- Coercing `wtOneRestrict hP u` to `TruncPolyAlg K n` equals `P u.1`. -/
@[simp, grind =] theorem coe_wtOneRestrict_apply {K : Type*} [Field K] {n : ℕ}
    {P : Module.End K (TruncPolyAlg K n)} (hP : IsRotaBaxterOperator (1 : K) P)
    (u : linPart K n) : (wtOneRestrict hP u : TruncPolyAlg K n) = P u.1 := rfl

/-- The restricted endomorphism $L = P|_V$ satisfies $L^2 + L = 0$. -/
theorem wtOneRestrict_sq_add_self_eq_zero {K : Type*} [Field K] {n : ℕ}
    {P : Module.End K (TruncPolyAlg K n)} (hP : IsRotaBaxterOperator (1 : K) P) :
    wtOneRestrict hP ^ 2 + wtOneRestrict hP = 0 := by
  refine LinearMap.ext fun u ↦ Subtype.ext ?_
  rw [LinearMap.add_apply, LinearMap.zero_apply, Submodule.coe_add, Submodule.coe_zero,
    pow_apply_eq_iterate, Function.iterate_succ_apply', Function.iterate_one]
  set α := scalarPart (P 1); set v₀ := linProj (P 1)
  have hP1 : P 1 = algebraMap K (TruncPolyAlg K n) α + v₀.1 :=
    eq_algebraMap_scalarPart_add_linProj (P 1)
  have hid := (isRotaBaxterOperator_one_iff_paper P).mp hP u.1 1
  have hlhs : P u.1 * P 1 = α • (wtOneRestrict hP u : TruncPolyAlg K n) := by
    rw [← coe_wtOneRestrict_apply hP u, hP1, mul_add, mul_comm _ (algebraMap K _ α),
      algebraMap_mul_eq_smul, coe_linPart_mul_coe_linPart, add_zero]
  have hrhs_arg : u.1 * P 1 + P u.1 * 1 + u.1 * 1 =
      (α + 1) • u.1 + (wtOneRestrict hP u : TruncPolyAlg K n) := by
    have huP1 : u.1 * P 1 = α • u.1 := by
      rw [hP1, mul_add, mul_comm u.1 (algebraMap K _ α), algebraMap_mul_eq_smul,
        coe_linPart_mul_coe_linPart, add_zero]
    rw [huP1, mul_one, mul_one, ← coe_wtOneRestrict_apply hP u, add_smul, one_smul]; abel
  have hrhs : P (u.1 * P 1 + P u.1 * 1 + u.1 * 1) =
      (α + 1) • (wtOneRestrict hP u : TruncPolyAlg K n) +
        (wtOneRestrict hP (wtOneRestrict hP u) : TruncPolyAlg K n) := by
    rw [hrhs_arg, map_add, map_smul, ← coe_wtOneRestrict_apply hP u,
      ← coe_wtOneRestrict_apply hP (wtOneRestrict hP u)]
  rw [hlhs, hrhs, add_smul, one_smul] at hid
  calc (wtOneRestrict hP (wtOneRestrict hP u) : TruncPolyAlg K n) +
        (wtOneRestrict hP u : TruncPolyAlg K n)
      = (α • (wtOneRestrict hP u : TruncPolyAlg K n) + (wtOneRestrict hP u : TruncPolyAlg K n) +
          (wtOneRestrict hP (wtOneRestrict hP u) : TruncPolyAlg K n)) -
          α • (wtOneRestrict hP u : TruncPolyAlg K n) := by abel
    _ = 0 := by rw [← hid, sub_self]

/-- Helper identity $(-L)^2 = -L$ for $L = P|_V$. -/
theorem neg_wtOneRestrict_sq {K : Type*} [Field K] {n : ℕ}
    {P : Module.End K (TruncPolyAlg K n)} (hP : IsRotaBaxterOperator (1 : K) P) :
    (-wtOneRestrict hP) ^ 2 = -wtOneRestrict hP := by
  rw [neg_sq]; exact add_eq_zero_iff_eq_neg.mp (wtOneRestrict_sq_add_self_eq_zero hP)

private theorem wtOne_apply_one_components {K : Type*} [Field K] {n : ℕ}
    {P : Module.End K (TruncPolyAlg K n)} (hP : IsRotaBaxterOperator (1 : K) P) :
    scalarPart (P 1) ^ 2 = (2 * scalarPart (P 1) + 1) * scalarPart (P 1) ∧
      (2 * scalarPart (P 1)) • linProj (P 1) =
        (2 * scalarPart (P 1) + 1) • linProj (P 1) + 2 • wtOneRestrict hP (linProj (P 1)) := by
  set α := scalarPart (P 1); set v₀ := linProj (P 1)
  have hP1 : P 1 = algebraMap K (TruncPolyAlg K n) α + v₀.1 :=
    eq_algebraMap_scalarPart_add_linProj (P 1)
  have hid := (isRotaBaxterOperator_one_iff_paper P).mp hP 1 1
  have hlhs : P 1 * P 1 =
      algebraMap K (TruncPolyAlg K n) (α ^ 2) + ((2 * α) • v₀ : linPart K n).1 := by
    conv_lhs => rw [hP1]
    rw [algebraMap_add_mul_algebraMap_add α α v₀.2 v₀.2]
    congr 1
    · exact congr_arg (algebraMap K (TruncPolyAlg K n)) (pow_two α).symm
    · rw [Submodule.coe_smul]; simp only [two_mul, add_smul]
  have hrhs_arg : 1 * P 1 + P 1 * 1 + 1 * 1 =
      algebraMap K (TruncPolyAlg K n) (2 * α + 1) + (2 • v₀ : linPart K n).1 := by
    rw [one_mul, mul_one, mul_one, hP1, two_mul, map_add, map_add, map_one]
    simp only [two_smul, Submodule.coe_add]; abel
  have hrhs : P (1 * P 1 + P 1 * 1 + 1 * 1) =
      algebraMap K (TruncPolyAlg K n) ((2 * α + 1) * α) +
        ((2 * α + 1) • v₀ + 2 • wtOneRestrict hP v₀ : linPart K n).1 := by
    rw [hrhs_arg, map_add, Algebra.algebraMap_eq_smul_one (2 * α + 1), map_smul, hP1, smul_add,
      Algebra.smul_def, ← map_mul, two_smul, Submodule.coe_add, map_add,
      ← coe_wtOneRestrict_apply hP v₀, Submodule.coe_add, Submodule.coe_smul,
      two_smul ℕ (wtOneRestrict hP v₀), Submodule.coe_add]
    abel
  rw [hlhs, hrhs, algebraMap_add_linPart_eq_iff] at hid
  exact ⟨hid.1, hid.2⟩

/-- Over any field $K$, the scalar part of $P(1)$ for a weight-one Rota–Baxter operator lies in
$\{0, -1\}$. -/
theorem scalarPart_apply_one_mem_of_isRotaBaxterOperator_one {K : Type*} [Field K]
    {n : ℕ} {P : Module.End K (TruncPolyAlg K n)} (hP : IsRotaBaxterOperator (1 : K) P) :
    scalarPart (P 1) ∈ ({(0 : K), -1} : Set K) := by
  have h1 := (wtOne_apply_one_components hP).1
  rcases mul_eq_zero.mp (by linear_combination -h1 : scalarPart (P 1) * (scalarPart (P 1) + 1) = 0)
    with h0 | h1'
  · exact Or.inl h0
  · exact Or.inr (eq_neg_of_add_eq_zero_left h1')

/-- For a weight-one Rota–Baxter operator over a characteristic-zero field, $P(1)$ has zero
linear part. -/
theorem apply_one_eq_algebraMap_scalarPart_of_isRotaBaxterOperator_one {K : Type*} [Field K]
    [CharZero K] {n : ℕ} {P : Module.End K (TruncPolyAlg K n)}
    (hP : IsRotaBaxterOperator (1 : K) P) :
    P 1 = algebraMap K (TruncPolyAlg K n) (scalarPart (P 1)) := by
  set v₀ := linProj (P 1)
  have h2 := (wtOne_apply_one_components hP).2
  have hB_int : (2 : K) • wtOneRestrict hP v₀ = -v₀ := by
    have hsub : v₀ + (2 : K) • wtOneRestrict hP v₀ = 0 := by
      calc v₀ + (2 : K) • wtOneRestrict hP v₀
          = ((2 * scalarPart (P 1) + 1) • v₀ + 2 • wtOneRestrict hP v₀) -
              (2 * scalarPart (P 1)) • v₀ := by
            rw [add_smul, one_smul, two_smul K (wtOneRestrict hP v₀),
              two_smul ℕ (wtOneRestrict hP v₀)]; abel
        _ = 0 := by rw [← h2, sub_self]
    exact eq_neg_of_add_eq_zero_right hsub
  have hB : wtOneRestrict hP v₀ = -((2 : K)⁻¹ • v₀) := by
    calc wtOneRestrict hP v₀
        = (2 : K)⁻¹ • ((2 : K) • wtOneRestrict hP v₀) := by
            rw [smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
      _ = -((2 : K)⁻¹ • v₀) := by rw [hB_int, smul_neg]
  have hLsq := LinearMap.congr_fun (wtOneRestrict_sq_add_self_eq_zero hP) v₀
  have hLsq1 : (wtOneRestrict hP ^ 2) v₀ = (4 : K)⁻¹ • v₀ := by
    rw [pow_apply_eq_iterate, Function.iterate_succ_apply', Function.iterate_one]
    conv_lhs => arg 2; rw [hB]
    rw [map_neg, map_smul, hB, smul_neg, neg_neg, smul_smul]; norm_num
  have hLsq2 : (wtOneRestrict hP ^ 2) v₀ = (2 : K)⁻¹ • v₀ := by
    rw [LinearMap.add_apply, LinearMap.zero_apply, add_eq_zero_iff_eq_neg] at hLsq
    rw [hLsq, hB, neg_neg]
  have h4eq2 : (-(4 : K)⁻¹) • v₀ = 0 := by
    calc (-(4 : K)⁻¹) • v₀ = ((4 : K)⁻¹ - (2 : K)⁻¹) • v₀ := by congr 1; norm_num
      _ = (4 : K)⁻¹ • v₀ - (2 : K)⁻¹ • v₀ := sub_smul _ _ _
      _ = 0 := by rw [← hLsq1, ← hLsq2, sub_self]
  have hv₀ : v₀ = 0 :=
    (smul_eq_zero.mp h4eq2).resolve_left (neg_ne_zero.mpr (inv_ne_zero (by norm_num)))
  have hP1 := eq_algebraMap_scalarPart_add_linProj (P 1)
  change P 1 = algebraMap K (TruncPolyAlg K n) (scalarPart (P 1)) + v₀.1 at hP1
  rwa [hv₀, Submodule.coe_zero, add_zero] at hP1

/-- Any weight-one Rota–Baxter operator over a characteristic-zero field satisfies $P(1) = 0$ or
$P(1) = -1$. -/
theorem apply_one_eq_zero_or_neg_one_of_isRotaBaxterOperator_one {K : Type*} [Field K] [CharZero K]
    {n : ℕ} {P : Module.End K (TruncPolyAlg K n)} (hP : IsRotaBaxterOperator (1 : K) P) :
    P 1 = 0 ∨ P 1 = -1 := by
  rw [apply_one_eq_algebraMap_scalarPart_of_isRotaBaxterOperator_one hP]
  rcases scalarPart_apply_one_mem_of_isRotaBaxterOperator_one hP with h0 | h1
  · exact Or.inl (by rw [h0, map_zero])
  · exact Or.inr (by rw [h1, map_neg, map_one])

/-- Any weight-one Rota–Baxter operator on `TruncPolyAlg K n` satisfies $P(1) \in \{0, -1\}$. -/
theorem apply_one_mem_zero_neg_one_of_isRotaBaxterOperator_one {K : Type*} [Field K] [CharZero K]
    {n : ℕ} {P : Module.End K (TruncPolyAlg K n)} (hP : IsRotaBaxterOperator (1 : K) P) :
    P 1 ∈ ({0, -1} : Set (TruncPolyAlg K n)) :=
  apply_one_eq_zero_or_neg_one_of_isRotaBaxterOperator_one hP

/-- Combined structural lemma for weight-one Rota–Baxter operators on `TruncPolyAlg K n`. -/
theorem wtOne_form_of_isRotaBaxterOperator_one {K : Type*} [Field K] [CharZero K] {n : ℕ}
    {P : Module.End K (TruncPolyAlg K n)} (hP : IsRotaBaxterOperator (1 : K) P) :
    (linPart K n).map P ≤ linPart K n ∧ P 1 ∈ ({0, -1} : Set (TruncPolyAlg K n)) ∧
      ∃ L : Module.End K (linPart K n), L ^ 2 + L = 0 ∧ ∀ u : linPart K n, P u.1 = (L u).1 :=
  ⟨map_linPart_le_of_isRotaBaxterOperator_one hP,
    apply_one_mem_zero_neg_one_of_isRotaBaxterOperator_one hP,
    wtOneRestrict hP, wtOneRestrict_sq_add_self_eq_zero hP,
    fun u ↦ (coe_wtOneRestrict_apply hP u).symm⟩
end WeightOneForm

section WeightOneClassification

/-- Explicit linear operator $a + u \mapsto \alpha a - Q(u)$ on `TruncPolyAlg K n`. -/
def wtOneOp {K : Type*} [CommRing K] {n : ℕ} (α : K) (Q : Module.End K (linPart K n)) :
    Module.End K (TruncPolyAlg K n) where
  toFun x := algebraMap K (TruncPolyAlg K n) (α * scalarPart x) - (Q (linProj x) : TruncPolyAlg K n)
  map_add' x y := by simp only [map_add, mul_add, Submodule.coe_add]; abel
  map_smul' c x := by
    simp only [map_smul, smul_eq_mul, RingHom.id_apply, Submodule.coe_smul, smul_sub,
      Algebra.algebraMap_eq_smul_one, smul_smul]
    congr 2; ring

/-- Definitional evaluation of `wtOneOp α Q`. -/
theorem wtOneOp_def {K : Type*} [CommRing K] {n : ℕ} (α : K) (Q : Module.End K (linPart K n))
    (x : TruncPolyAlg K n) :
    wtOneOp α Q x =
      algebraMap K (TruncPolyAlg K n) (α * scalarPart x) - (Q (linProj x) : TruncPolyAlg K n) :=
  rfl

/-- Evaluating `wtOneOp α Q` at `1` yields `algebraMap K _ α`. -/
@[simp, grind =] theorem wtOneOp_one {K : Type*} [CommRing K] {n : ℕ} (α : K)
    (Q : Module.End K (linPart K n)) : wtOneOp α Q 1 = algebraMap K (TruncPolyAlg K n) α := by
  simp [wtOneOp_def, scalarPart_one]

/-- Evaluating `wtOneOp α Q` on a scalar yields `algebraMap K _ (α * a)`. -/
@[simp, grind =] theorem wtOneOp_algebraMap {K : Type*} [CommRing K] {n : ℕ} (α a : K)
    (Q : Module.End K (linPart K n)) :
    wtOneOp α Q (algebraMap K (TruncPolyAlg K n) a) = algebraMap K (TruncPolyAlg K n) (α * a) := by
  simp [wtOneOp_def]

/-- Evaluating `wtOneOp α Q` on `u : linPart K n` yields `-(Q u : TruncPolyAlg K n)`. -/
@[simp, grind =] theorem wtOneOp_coe_linPart {K : Type*} [CommRing K] {n : ℕ} (α : K)
    (Q : Module.End K (linPart K n)) (u : linPart K n) :
    wtOneOp α Q (u : TruncPolyAlg K n) = -(Q u : TruncPolyAlg K n) := by simp [wtOneOp_def]

/-- Evaluating `wtOneOp α Q` on $a + u$ gives $\alpha a - Q(u)$. -/
theorem wtOneOp_algebraMap_add_linPart {K : Type*} [CommRing K] {n : ℕ} (α a : K)
    (Q : Module.End K (linPart K n)) (u : linPart K n) :
    wtOneOp α Q (algebraMap K (TruncPolyAlg K n) a + u.1) =
      algebraMap K (TruncPolyAlg K n) (α * a) - (Q u).1 := by
  rw [map_add, wtOneOp_algebraMap, wtOneOp_coe_linPart, sub_eq_add_neg]

/-- Injectivity of the parameterization $(\alpha, Q) \mapsto \mathrm{wtOneOp}\,\alpha\,Q$. -/
theorem wtOneOp_eq_iff {K : Type*} [CommRing K] {n : ℕ} {α₁ α₂ : K}
    {Q₁ Q₂ : Module.End K (linPart K n)} :
    wtOneOp α₁ Q₁ = wtOneOp α₂ Q₂ ↔ α₁ = α₂ ∧ Q₁ = Q₂ := by
  refine ⟨fun h ↦ ?_, by rintro ⟨rfl, rfl⟩; rfl⟩
  have h1 : α₁ = α₂ := by
    have h1' := LinearMap.congr_fun h 1
    rwa [wtOneOp_one, wtOneOp_one, algebraMap_truncPolyAlg_eq_iff] at h1'
  refine ⟨h1, LinearMap.ext fun u ↦ Subtype.ext ?_⟩
  have hu := LinearMap.congr_fun h u.1
  rwa [wtOneOp_coe_linPart, wtOneOp_coe_linPart, neg_inj] at hu

/-- Sufficiency of the weight-one classification over any commutative ring $K$. -/
theorem isRotaBaxterOperator_one_wtOneOp {K : Type*} [CommRing K] {n : ℕ} {α : K}
    (hα : α = 0 ∨ α = -1) {Q : Module.End K (linPart K n)} (hQ : Q ^ 2 = Q) :
    IsRotaBaxterOperator (1 : K) (wtOneOp α Q) := by
  rw [isRotaBaxterOperator_one_iff_paper]
  intro x y
  set a := scalarPart x; set u := linProj x; set b := scalarPart y; set v := linProj y
  have hx := eq_algebraMap_scalarPart_add_linProj x
  have hy := eq_algebraMap_scalarPart_add_linProj y
  have hPx : wtOneOp α Q x = algebraMap K _ (α * a) + ((-Q u : linPart K n) : _) := by
    conv_lhs => rw [hx]
    rw [wtOneOp_algebraMap_add_linPart, Submodule.coe_neg, sub_eq_add_neg]
  have hPy : wtOneOp α Q y = algebraMap K _ (α * b) + ((-Q v : linPart K n) : _) := by
    conv_lhs => rw [hy]
    rw [wtOneOp_algebraMap_add_linPart, Submodule.coe_neg, sub_eq_add_neg]
  have hlhs : wtOneOp α Q x * wtOneOp α Q y =
      algebraMap K _ (α * a * (α * b)) + ((α * a) • (-Q v).1 + (α * b) • (-Q u).1) := by
    rw [hPx, hPy, algebraMap_add_mul_algebraMap_add _ _ (-Q u).2 (-Q v).2]
  have hsum : x * wtOneOp α Q y + wtOneOp α Q x * y + x * y =
      algebraMap K _ (a * (α * b) + α * a * b + a * b) +
        ((a • (-Q v) + (α * b) • u + (α * a) • v + b • (-Q u) + a • v + b • u :
          linPart K n) : TruncPolyAlg K n) := by
    have hxPy : x * wtOneOp α Q y =
        algebraMap K _ (a * (α * b)) + (a • (-Q v).1 + (α * b) • u.1) := by
      conv_lhs => rw [hx, hPy]; rw [algebraMap_add_mul_algebraMap_add _ _ u.2 (-Q v).2]
    have hPxy : wtOneOp α Q x * y =
        algebraMap K _ (α * a * b) + ((α * a) • v.1 + b • (-Q u).1) := by
      conv_lhs => rw [hPx, hy]; rw [algebraMap_add_mul_algebraMap_add _ _ (-Q u).2 v.2]
    have hxy : x * y = algebraMap K _ (a * b) + (a • v.1 + b • u.1) := by
      conv_lhs => rw [hx, hy]; rw [algebraMap_add_mul_algebraMap_add _ _ u.2 v.2]
    rw [hxPy, hPxy, hxy, map_add, map_add]; simp only [Submodule.coe_add, Submodule.coe_smul]; abel
  have hQQ : ∀ w : linPart K n, Q (Q w) = Q w := fun w ↦ by
    have := LinearMap.congr_fun hQ w
    rwa [pow_apply_eq_iterate, Function.iterate_succ_apply', Function.iterate_one] at this
  have hscal_eq : α * (a * (α * b) + α * a * b + a * b) = α * a * (α * b) := by
    rcases hα with rfl | rfl <;> ring
  have hlin_eq : -Q (a • (-Q v) + (α * b) • u + (α * a) • v + b • (-Q u) + a • v + b • u) =
      (α * a) • (-Q v) + (α * b) • (-Q u) := by
    simp only [map_add, map_neg, map_smul, hQQ, neg_add_rev, smul_neg]
    rcases hα with rfl | rfl
    · simp
    · simp; abel
  rw [hlhs, hsum, wtOneOp_algebraMap_add_linPart, hscal_eq, sub_eq_add_neg,
    ← Submodule.coe_neg, hlin_eq, Submodule.coe_add, Submodule.coe_smul, Submodule.coe_smul]

/-- Classification of weight-one Rota–Baxter operators on `TruncPolyAlg K n` over a
characteristic-zero field. -/
theorem isRotaBaxterOperator_one_iff {K : Type*} [Field K] [CharZero K] {n : ℕ}
    (P : Module.End K (TruncPolyAlg K n)) :
    IsRotaBaxterOperator (1 : K) P ↔
      ∃ α ∈ ({(0 : K), -1} : Set K), ∃ Q : Module.End K (linPart K n),
        Q ^ 2 = Q ∧ ∀ (a : K) (u : linPart K n),
          P (algebraMap K (TruncPolyAlg K n) a + u.1) =
            algebraMap K (TruncPolyAlg K n) (α * a) - (Q u).1 := by
  refine ⟨fun hP ↦ ?_, fun ⟨α, hα, Q, hQ, hform⟩ ↦ ?_⟩
  · refine ⟨scalarPart (P 1), scalarPart_apply_one_mem_of_isRotaBaxterOperator_one hP,
      -wtOneRestrict hP, neg_wtOneRestrict_sq hP, fun a u ↦ ?_⟩
    rw [map_add, Algebra.algebraMap_eq_smul_one a, map_smul,
      apply_one_eq_algebraMap_scalarPart_of_isRotaBaxterOperator_one hP, scalarPart_algebraMap,
      Algebra.smul_def, ← map_mul, mul_comm a _, ← coe_wtOneRestrict_apply hP u,
      LinearMap.neg_apply, Submodule.coe_neg, sub_neg_eq_add]
  · have hPeq : P = wtOneOp α Q := LinearMap.ext fun x ↦ by
      rw [eq_algebraMap_scalarPart_add_linProj x, hform (scalarPart x) (linProj x),
        wtOneOp_algebraMap_add_linPart]
    exact hPeq ▸ isRotaBaxterOperator_one_wtOneOp hα hQ

/-- Bundled-operator formulation of the weight-one classification. -/
theorem isRotaBaxterOperator_one_iff_eq_wtOneOp {K : Type*} [Field K] [CharZero K] {n : ℕ}
    (P : Module.End K (TruncPolyAlg K n)) :
    IsRotaBaxterOperator (1 : K) P ↔
      ∃ α ∈ ({(0 : K), -1} : Set K), ∃ Q : Module.End K (linPart K n),
        IsIdempotentElem Q ∧ P = wtOneOp α Q := by
  rw [isRotaBaxterOperator_one_iff]
  constructor
  · rintro ⟨α, hα, Q, hQ, hform⟩
    refine ⟨α, hα, Q, (isIdempotentElem_end_iff_sq_eq_self Q).mpr hQ, LinearMap.ext fun x ↦ ?_⟩
    rw [eq_algebraMap_scalarPart_add_linProj x, hform (scalarPart x) (linProj x),
      wtOneOp_algebraMap_add_linPart]
  · rintro ⟨α, hα, Q, hQ, rfl⟩
    exact ⟨α, hα, Q, (isIdempotentElem_end_iff_sq_eq_self Q).mp hQ,
      fun a u ↦ wtOneOp_algebraMap_add_linPart α a Q u⟩

/-- Classification of Rota–Baxter operators of nonzero weight $w \neq 0$ on `TruncPolyAlg K n`. -/
theorem isRotaBaxterOperator_of_ne_zero_iff {K : Type*} [Field K] [CharZero K] {n : ℕ} {w : K}
    (hw : w ≠ 0) (P : Module.End K (TruncPolyAlg K n)) :
    IsRotaBaxterOperator w P ↔
      ∃ α ∈ ({(0 : K), -1} : Set K), ∃ Q : Module.End K (linPart K n),
        Q ^ 2 = Q ∧ P = w • wtOneOp α Q := by
  rw [isRotaBaxterOperator_iff_inv_smul hw, isRotaBaxterOperator_one_iff_eq_wtOneOp]
  constructor
  · rintro ⟨α, hα, Q, hQ, hP⟩
    refine ⟨α, hα, Q, (isIdempotentElem_end_iff_sq_eq_self Q).mp hQ, ?_⟩
    calc P = w • (w⁻¹ • P) := by rw [smul_smul, mul_inv_cancel₀ hw, one_smul]
      _ = w • wtOneOp α Q := by rw [hP]
  · rintro ⟨α, hα, Q, hQ, rfl⟩
    exact ⟨α, hα, Q, (isIdempotentElem_end_iff_sq_eq_self Q).mpr hQ,
      by rw [smul_smul, inv_mul_cancel₀ hw, one_smul]⟩
end WeightOneClassification

section IdempotentMatrixVariety

/-- The set $\mathcal{P} = \{Q \in M_n(K) \mid Q^2 = Q\}$ of idempotent $n \times n$ matrices. -/
def idempotentMatrixSet (K : Type*) [CommRing K] (n : ℕ) : Set (Matrix (Fin n) (Fin n) K) :=
  {Q | Q ^ 2 = Q}

/-- Membership characterization for `idempotentMatrixSet`. -/
@[simp, grind =] theorem mem_idempotentMatrixSet_iff {K : Type*} [CommRing K] {n : ℕ}
    (Q : Matrix (Fin n) (Fin n) K) : Q ∈ idempotentMatrixSet K n ↔ Q ^ 2 = Q := Iff.rfl

/-- The type $\mathcal{P}$ of idempotent $n \times n$ matrices over $K$. -/
abbrev IdempotentMatrix (K : Type*) [CommRing K] (n : ℕ) : Type _ :=
  {Q : Matrix (Fin n) (Fin n) K // Q ^ 2 = Q}

/-- Canonical bijection between idempotent matrices and idempotent endomorphisms of $V$. -/
def idempotentMatrixEquivEnd (K : Type*) [CommRing K] (n : ℕ) :
    IdempotentMatrix K n ≃ {Q : Module.End K (linPart K n) // Q ^ 2 = Q} where
  toFun Q := ⟨Matrix.toLinAlgEquiv (barXBasis K n) Q.1, by rw [← map_pow, Q.2]⟩
  invFun L := ⟨LinearMap.toMatrixAlgEquiv (barXBasis K n) L.1, by rw [← map_pow, L.2]⟩
  left_inv Q := Subtype.ext (LinearMap.toMatrixAlgEquiv_toLinAlgEquiv (barXBasis K n) Q.1)
  right_inv L := Subtype.ext (Matrix.toLinAlgEquiv_toMatrixAlgEquiv (barXBasis K n) L.1)

/-- Definitional unfolding of `idempotentMatrixEquivEnd`. -/
theorem idempotentMatrixEquivEnd_def (K : Type*) [CommRing K] (n : ℕ) :
    idempotentMatrixEquivEnd K n =
      ⟨fun Q ↦ ⟨Matrix.toLinAlgEquiv (barXBasis K n) Q.1, by rw [← map_pow, Q.2]⟩,
       fun L ↦ ⟨LinearMap.toMatrixAlgEquiv (barXBasis K n) L.1, by rw [← map_pow, L.2]⟩,
       fun Q ↦ Subtype.ext (LinearMap.toMatrixAlgEquiv_toLinAlgEquiv (barXBasis K n) Q.1),
       fun L ↦ Subtype.ext (Matrix.toLinAlgEquiv_toMatrixAlgEquiv (barXBasis K n) L.1)⟩ := rfl

/-- Underlying linear endomorphism of `idempotentMatrixEquivEnd K n Q`. -/
@[simp, grind =] theorem coe_idempotentMatrixEquivEnd_apply {K : Type*} [CommRing K] {n : ℕ}
    (Q : IdempotentMatrix K n) :
    (idempotentMatrixEquivEnd K n Q : Module.End K (linPart K n)) =
      Matrix.toLinAlgEquiv (barXBasis K n) Q.1 := rfl

/-- Underlying matrix of `(idempotentMatrixEquivEnd K n).symm L`. -/
@[simp, grind =] theorem coe_idempotentMatrixEquivEnd_symm_apply {K : Type*} [CommRing K] {n : ℕ}
    (L : {Q : Module.End K (linPart K n) // Q ^ 2 = Q}) :
    ((idempotentMatrixEquivEnd K n).symm L : Matrix (Fin n) (Fin n) K) =
      LinearMap.toMatrixAlgEquiv (barXBasis K n) L.1 := rfl

/-- Canonical bijection $\mathcal{RB}_1 \simeq (\{0\} \times \mathcal{P}) \sqcup
(\{-1\} \times \mathcal{P})$. -/
def rotaBaxterOneEquivDisjointIdempotents (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    RotaBaxterOperator (1 : K) (TruncPolyAlg K n) ≃
      (({(0 : K)} : Set K) × IdempotentMatrix K n) ⊕
        (({(-1 : K)} : Set K) × IdempotentMatrix K n) where
  toFun P := by
    classical
    let Qmat : IdempotentMatrix K n := (idempotentMatrixEquivEnd K n).symm
      ⟨-wtOneRestrict P.isRotaBaxterOperator, neg_wtOneRestrict_sq P.isRotaBaxterOperator⟩
    exact if scalarPart (P 1) = 0 then Sum.inl (⟨0, rfl⟩, Qmat) else Sum.inr (⟨-1, rfl⟩, Qmat)
  invFun
    | Sum.inl (_, Qmat) => RotaBaxterOperator.ofIsRotaBaxterOperator
        (wtOneOp (0 : K) (idempotentMatrixEquivEnd K n Qmat).1)
        (isRotaBaxterOperator_one_wtOneOp (Or.inl rfl) (idempotentMatrixEquivEnd K n Qmat).2)
    | Sum.inr (_, Qmat) => RotaBaxterOperator.ofIsRotaBaxterOperator
        (wtOneOp (-1 : K) (idempotentMatrixEquivEnd K n Qmat).1)
        (isRotaBaxterOperator_one_wtOneOp (Or.inr rfl) (idempotentMatrixEquivEnd K n Qmat).2)
  left_inv P := by
    classical
    have hP1 : P 1 = algebraMap K (TruncPolyAlg K n) (scalarPart (P 1)) :=
      apply_one_eq_algebraMap_scalarPart_of_isRotaBaxterOperator_one P.isRotaBaxterOperator
    let Q := idempotentMatrixEquivEnd K n ((idempotentMatrixEquivEnd K n).symm
      ⟨-wtOneRestrict P.isRotaBaxterOperator, neg_wtOneRestrict_sq P.isRotaBaxterOperator⟩)
    have hlin (α : K) (hα : scalarPart (P 1) = α) (hmem : α = 0 ∨ α = -1) :
        RotaBaxterOperator.ofIsRotaBaxterOperator (wtOneOp α Q.1)
          (isRotaBaxterOperator_one_wtOneOp hmem Q.2) = P := RotaBaxterOperator.ext fun x ↦ by
      simp only [Q, RotaBaxterOperator.ofIsRotaBaxterOperator_apply, Equiv.apply_symm_apply]
      rw [eq_algebraMap_scalarPart_add_linProj x, wtOneOp_algebraMap_add_linPart, map_add,
        Algebra.algebraMap_eq_smul_one (scalarPart x), map_smul, hP1, hα, Algebra.smul_def,
        ← map_mul, mul_comm (scalarPart x) α,
        ← RotaBaxterOperator.toLinearMap_apply P (linProj x).1,
        ← coe_wtOneRestrict_apply P.isRotaBaxterOperator, LinearMap.neg_apply,
        Submodule.coe_neg, sub_neg_eq_add]
    dsimp only; split_ifs with h0
    · exact hlin 0 h0 (Or.inl rfl)
    · exact hlin (-1) ((scalarPart_apply_one_mem_of_isRotaBaxterOperator_one
        P.isRotaBaxterOperator).resolve_left h0) (Or.inr rfl)
  right_inv x := by
    classical
    have hQend (α : K) (hα : α = 0 ∨ α = -1) (Qmat : IdempotentMatrix K n) :
        (idempotentMatrixEquivEnd K n).symm ⟨-wtOneRestrict
          (isRotaBaxterOperator_one_wtOneOp hα (idempotentMatrixEquivEnd K n Qmat).2),
          neg_wtOneRestrict_sq _⟩ = Qmat := by
      apply (idempotentMatrixEquivEnd K n).injective; rw [Equiv.apply_symm_apply]
      exact Subtype.ext (LinearMap.ext fun u ↦ Subtype.ext (by simp))
    rcases x with ⟨⟨a, ha⟩, Qmat⟩ | ⟨⟨a, ha⟩, Qmat⟩
    · obtain rfl : a = 0 := Set.mem_singleton_iff.mp ha
      dsimp only; simp only [RotaBaxterOperator.ofIsRotaBaxterOperator_apply, wtOneOp_one,
        scalarPart_algebraMap, ↓reduceIte]
      exact congrArg Sum.inl (Prod.ext (Subtype.ext rfl) (hQend 0 (Or.inl rfl) Qmat))
    · obtain rfl : a = -1 := Set.mem_singleton_iff.mp ha
      dsimp only; have hne : (-1 : K) ≠ 0 := neg_ne_zero.mpr one_ne_zero
      simp only [RotaBaxterOperator.ofIsRotaBaxterOperator_apply, wtOneOp_one,
        scalarPart_algebraMap, hne, ↓reduceIte]
      exact congrArg Sum.inr (Prod.ext (Subtype.ext rfl) (hQend (-1) (Or.inr rfl) Qmat))

/-- Definitional forward evaluation of `rotaBaxterOneEquivDisjointIdempotents`. -/
theorem rotaBaxterOneEquivDisjointIdempotents_def (K : Type*) [Field K] [CharZero K] (n : ℕ)
    (P : RotaBaxterOperator (1 : K) (TruncPolyAlg K n)) :
    rotaBaxterOneEquivDisjointIdempotents K n P = by
      classical
      let Qmat : IdempotentMatrix K n := (idempotentMatrixEquivEnd K n).symm
        ⟨-wtOneRestrict P.isRotaBaxterOperator, neg_wtOneRestrict_sq P.isRotaBaxterOperator⟩
      exact if scalarPart (P 1) = 0 then Sum.inl (⟨0, rfl⟩, Qmat) else Sum.inr (⟨-1, rfl⟩, Qmat) :=
  rfl

/-- Inverse evaluation of `rotaBaxterOneEquivDisjointIdempotents` on the $\alpha = 0$ branch. -/
@[simp, grind =] theorem rotaBaxterOneEquivDisjointIdempotents_symm_inl {K : Type*} [Field K]
    [CharZero K] {n : ℕ} (a : ({(0 : K)} : Set K)) (Qmat : IdempotentMatrix K n) :
    (rotaBaxterOneEquivDisjointIdempotents K n).symm (Sum.inl (a, Qmat)) =
      RotaBaxterOperator.ofIsRotaBaxterOperator
        (wtOneOp (0 : K) (idempotentMatrixEquivEnd K n Qmat).1)
        (isRotaBaxterOperator_one_wtOneOp (Or.inl rfl) (idempotentMatrixEquivEnd K n Qmat).2) := rfl

/-- Inverse evaluation of `rotaBaxterOneEquivDisjointIdempotents` on the $\alpha = -1$ branch. -/
@[simp, grind =] theorem rotaBaxterOneEquivDisjointIdempotents_symm_inr {K : Type*} [Field K]
    [CharZero K] {n : ℕ} (a : ({(-1 : K)} : Set K)) (Qmat : IdempotentMatrix K n) :
    (rotaBaxterOneEquivDisjointIdempotents K n).symm (Sum.inr (a, Qmat)) =
      RotaBaxterOperator.ofIsRotaBaxterOperator
        (wtOneOp (-1 : K) (idempotentMatrixEquivEnd K n Qmat).1)
        (isRotaBaxterOperator_one_wtOneOp (Or.inr rfl) (idempotentMatrixEquivEnd K n Qmat).2) := rfl

/-- Forward evaluation of `rotaBaxterOneEquivDisjointIdempotents` when $P(1) = 0$. -/
theorem rotaBaxterOneEquivDisjointIdempotents_apply_of_apply_one_eq_zero {K : Type*} [Field K]
    [CharZero K] {n : ℕ} {P : RotaBaxterOperator (1 : K) (TruncPolyAlg K n)} (hP1 : P 1 = 0) :
    rotaBaxterOneEquivDisjointIdempotents K n P =
      Sum.inl (⟨0, rfl⟩, (idempotentMatrixEquivEnd K n).symm
        ⟨-wtOneRestrict P.isRotaBaxterOperator, neg_wtOneRestrict_sq P.isRotaBaxterOperator⟩) := by
  classical
  rw [rotaBaxterOneEquivDisjointIdempotents_def]
  exact ite_eq_left (by rw [hP1, scalarPart_zero])

/-- Forward evaluation of `rotaBaxterOneEquivDisjointIdempotents` when $P(1) = -1$. -/
theorem rotaBaxterOneEquivDisjointIdempotents_apply_of_apply_one_eq_neg_one {K : Type*} [Field K]
    [CharZero K] {n : ℕ} {P : RotaBaxterOperator (1 : K) (TruncPolyAlg K n)} (hP1 : P 1 = -1) :
    rotaBaxterOneEquivDisjointIdempotents K n P =
      Sum.inr (⟨-1, rfl⟩, (idempotentMatrixEquivEnd K n).symm
        ⟨-wtOneRestrict P.isRotaBaxterOperator, neg_wtOneRestrict_sq P.isRotaBaxterOperator⟩) := by
  classical
  rw [rotaBaxterOneEquivDisjointIdempotents_def]
  exact ite_eq_right (by rw [hP1, map_neg, scalarPart_one]; exact neg_ne_zero.mpr one_ne_zero)

/-- Canonical bijection $\mathcal{RB}_1 \simeq \mathcal{P} \sqcup \mathcal{P}$. -/
def rotaBaxterOneEquivSumIdempotentMatrix (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    RotaBaxterOperator (1 : K) (TruncPolyAlg K n) ≃
      IdempotentMatrix K n ⊕ IdempotentMatrix K n :=
  (rotaBaxterOneEquivDisjointIdempotents K n).trans
    (Equiv.sumCongr (Equiv.uniqueProd _ _) (Equiv.uniqueProd _ _))

/-- Definitional unfolding of `rotaBaxterOneEquivSumIdempotentMatrix`. -/
theorem rotaBaxterOneEquivSumIdempotentMatrix_def (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    rotaBaxterOneEquivSumIdempotentMatrix K n =
      (rotaBaxterOneEquivDisjointIdempotents K n).trans
        (Equiv.sumCongr (Equiv.uniqueProd _ _) (Equiv.uniqueProd _ _)) := rfl

/-- Inverse evaluation of `rotaBaxterOneEquivSumIdempotentMatrix` on the left summand. -/
@[simp, grind =] theorem rotaBaxterOneEquivSumIdempotentMatrix_symm_inl {K : Type*} [Field K]
    [CharZero K] {n : ℕ} (Qmat : IdempotentMatrix K n) :
    (rotaBaxterOneEquivSumIdempotentMatrix K n).symm (Sum.inl Qmat) =
      RotaBaxterOperator.ofIsRotaBaxterOperator
        (wtOneOp (0 : K) (idempotentMatrixEquivEnd K n Qmat).1)
        (isRotaBaxterOperator_one_wtOneOp (Or.inl rfl) (idempotentMatrixEquivEnd K n Qmat).2) := rfl

/-- Inverse evaluation of `rotaBaxterOneEquivSumIdempotentMatrix` on the right summand. -/
@[simp, grind =] theorem rotaBaxterOneEquivSumIdempotentMatrix_symm_inr {K : Type*} [Field K]
    [CharZero K] {n : ℕ} (Qmat : IdempotentMatrix K n) :
    (rotaBaxterOneEquivSumIdempotentMatrix K n).symm (Sum.inr Qmat) =
      RotaBaxterOperator.ofIsRotaBaxterOperator
        (wtOneOp (-1 : K) (idempotentMatrixEquivEnd K n Qmat).1)
        (isRotaBaxterOperator_one_wtOneOp (Or.inr rfl) (idempotentMatrixEquivEnd K n Qmat).2) := rfl

/-- Forward evaluation of `rotaBaxterOneEquivSumIdempotentMatrix` when $P(1) = 0$. -/
theorem rotaBaxterOneEquivSumIdempotentMatrix_apply_of_apply_one_eq_zero {K : Type*} [Field K]
    [CharZero K] {n : ℕ} {P : RotaBaxterOperator (1 : K) (TruncPolyAlg K n)} (hP1 : P 1 = 0) :
    rotaBaxterOneEquivSumIdempotentMatrix K n P =
      Sum.inl ((idempotentMatrixEquivEnd K n).symm
        ⟨-wtOneRestrict P.isRotaBaxterOperator, neg_wtOneRestrict_sq P.isRotaBaxterOperator⟩) := by
  simp [rotaBaxterOneEquivSumIdempotentMatrix_def,
    rotaBaxterOneEquivDisjointIdempotents_apply_of_apply_one_eq_zero hP1]

/-- Forward evaluation of `rotaBaxterOneEquivSumIdempotentMatrix` when $P(1) = -1$. -/
theorem rotaBaxterOneEquivSumIdempotentMatrix_apply_of_apply_one_eq_neg_one {K : Type*} [Field K]
    [CharZero K] {n : ℕ} {P : RotaBaxterOperator (1 : K) (TruncPolyAlg K n)} (hP1 : P 1 = -1) :
    rotaBaxterOneEquivSumIdempotentMatrix K n P =
      Sum.inr ((idempotentMatrixEquivEnd K n).symm
        ⟨-wtOneRestrict P.isRotaBaxterOperator, neg_wtOneRestrict_sq P.isRotaBaxterOperator⟩) := by
  simp [rotaBaxterOneEquivSumIdempotentMatrix_def,
    rotaBaxterOneEquivDisjointIdempotents_apply_of_apply_one_eq_neg_one hP1]
end IdempotentMatrixVariety

section AffineZariskiVariety

/-- Coordinate identification $M_n(K) \simeq_K (\mathrm{Fin}\,n \times \mathrm{Fin}\,n \to K)$. -/
@[simps] def wtOneMatrixFinEquivCoord (K : Type*) [CommRing K] (n : ℕ) :
    Matrix (Fin n) (Fin n) K ≃ₗ[K] (Fin n × Fin n → K) where
  toFun Q p := Q p.1 p.2
  map_add' _ _ := rfl; map_smul' _ _ := rfl
  invFun p := Matrix.of fun i j ↦ p (i, j)
  left_inv _ := rfl; right_inv _ := rfl

/-- Coordinate identification $M_{1+n}(K) \simeq_K
((\mathrm{Unit} \oplus \mathrm{Fin}\,n) \times (\mathrm{Unit} \oplus \mathrm{Fin}\,n) \to K)$. -/
@[simps] def wtOneBlockMatrixEquivCoord (K : Type*) [CommRing K] (n : ℕ) :
    Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) K ≃ₗ[K]
      ((Unit ⊕ Fin n) × (Unit ⊕ Fin n) → K) where
  toFun M p := M p.1 p.2
  map_add' _ _ := rfl; map_smul' _ _ := rfl
  invFun p := Matrix.of fun i j ↦ p (i, j)
  left_inv _ := rfl; right_inv _ := rfl

/-- Coordinate identification $(K \times M_n(K)) \simeq_K
(\mathrm{Unit} \oplus (\mathrm{Fin}\,n \times \mathrm{Fin}\,n) \to K)$. -/
@[simps] def wtOneProdMatrixEquivCoord (K : Type*) [CommRing K] (n : ℕ) :
    (K × Matrix (Fin n) (Fin n) K) ≃ₗ[K] (Unit ⊕ (Fin n × Fin n) → K) where
  toFun p := Sum.elim (fun _ ↦ p.1) (fun ij ↦ p.2 ij.1 ij.2)
  map_add' _ _ := by ext (_ | _) <;> rfl
  map_smul' _ _ := by ext (_ | _) <;> rfl
  invFun q := (q (.inl ()), Matrix.of fun i j ↦ q (.inr (i, j)))
  left_inv _ := by ext <;> rfl
  right_inv _ := by ext (⟨⟨⟩⟩ | ⟨i, j⟩) <;> rfl

/-- Affine coordinate locus of idempotent $n \times n$ matrices. -/
def idempotentMatrixCoordSet (K : Type*) [CommRing K] (n : ℕ) : Set (Fin n × Fin n → K) :=
  {p | Matrix.of (fun i j ↦ p (i, j)) ^ 2 = Matrix.of (fun i j ↦ p (i, j))}

/-- Membership characterization for `idempotentMatrixCoordSet`. -/
@[simp, grind =] theorem mem_idempotentMatrixCoordSet_iff {K : Type*} [CommRing K] {n : ℕ}
    (p : Fin n × Fin n → K) :
    p ∈ idempotentMatrixCoordSet K n ↔
      Matrix.of (fun i j ↦ p (i, j)) ^ 2 = Matrix.of (fun i j ↦ p (i, j)) := Iff.rfl

/-- Quadratic defining polynomial $(\sum_k X_{i,k} X_{k,j}) - X_{i,j}$ of the idempotent locus. -/
def idempotentMatrixCoordPoly (K : Type*) [CommRing K] (n : ℕ) (ij : Fin n × Fin n) :
    MvPolynomial (Fin n × Fin n) K :=
  (∑ k : Fin n, MvPolynomial.X (ij.1, k) * MvPolynomial.X (k, ij.2)) - MvPolynomial.X ij

/-- `idempotentMatrixCoordSet K n` equals the zero locus of `idempotentMatrixCoordPoly K n`. -/
theorem idempotentMatrixCoordSet_eq_zeroLocus (K : Type*) [Field K] (n : ℕ) :
    idempotentMatrixCoordSet K n =
      MvPolynomial.zeroLocus K (Ideal.span (Set.range (idempotentMatrixCoordPoly K n))) := by
  ext p; rw [mem_idempotentMatrixCoordSet_iff, MvPolynomial.zeroLocus_span]
  simp only [Set.mem_ofPred_eq, Set.mem_range, forall_exists_index, forall_apply_eq_imp_iff]
  rw [pow_two, ← Matrix.ext_iff]
  simp only [Matrix.mul_apply, Matrix.of_apply, idempotentMatrixCoordPoly, map_sub, map_sum,
    map_mul, MvPolynomial.aeval_X, sub_eq_zero]
  exact ⟨fun h ⟨i, j⟩ ↦ h i j, fun h i j ↦ h (i, j)⟩

/-- `idempotentMatrixCoordSet K n` is closed in the classical affine Zariski topology. -/
theorem isClosed_affineZariski_idempotentMatrixCoordSet (K : Type*) [Field K] (n : ℕ) :
    @IsClosed (Fin n × Fin n → K) (AlgebraicGeometry.affineZariskiTopology K (Fin n × Fin n))
      (idempotentMatrixCoordSet K n) := by
  rw [idempotentMatrixCoordSet_eq_zeroLocus]
  exact AlgebraicGeometry.isClosed_affineZariski_zeroLocus _

/-- Affine coordinate locus of $(n + 1) \times (n + 1)$ matrices representing weight-one
Rota–Baxter operators on `TruncPolyAlg K n` in `stdBasis K n`. -/
def wtOneMatrixCoordSet (K : Type*) [CommRing K] (n : ℕ) :
    Set ((Unit ⊕ Fin n) × (Unit ⊕ Fin n) → K) :=
  {p | IsRotaBaxterOperator (1 : K)
    (Matrix.toLin (stdBasis K n) (stdBasis K n) (Matrix.of fun i j ↦ p (i, j)))}

/-- Membership characterization for `wtOneMatrixCoordSet`. -/
@[simp, grind =] theorem mem_wtOneMatrixCoordSet_iff {K : Type*} [CommRing K] {n : ℕ}
    (p : (Unit ⊕ Fin n) × (Unit ⊕ Fin n) → K) :
    p ∈ wtOneMatrixCoordSet K n ↔
      IsRotaBaxterOperator (1 : K)
        (Matrix.toLin (stdBasis K n) (stdBasis K n) (Matrix.of fun i j ↦ p (i, j))) := Iff.rfl

/-- Canonical bijection between weight-one Rota–Baxter operators and `wtOneMatrixCoordSet K n`. -/
def rotaBaxterOneEquivWtOneMatrixCoord (K : Type*) [CommRing K] (n : ℕ) :
    RotaBaxterOperator (1 : K) (TruncPolyAlg K n) ≃ wtOneMatrixCoordSet K n where
  toFun P := ⟨fun ij ↦ LinearMap.toMatrix (stdBasis K n) (stdBasis K n) P.toLinearMap ij.1 ij.2, by
    rw [mem_wtOneMatrixCoordSet_iff]
    have hmat : (Matrix.of fun i j ↦
          LinearMap.toMatrix (stdBasis K n) (stdBasis K n) P.toLinearMap i j) =
        LinearMap.toMatrix (stdBasis K n) (stdBasis K n) P.toLinearMap := rfl
    rw [hmat, Matrix.toLin_toMatrix]; exact P.isRotaBaxterOperator⟩
  invFun p := RotaBaxterOperator.ofIsRotaBaxterOperator
    (Matrix.toLin (stdBasis K n) (stdBasis K n) (Matrix.of fun i j ↦ p.1 (i, j))) p.2
  left_inv P := RotaBaxterOperator.ext fun x ↦ by
    change Matrix.toLin (stdBasis K n) (stdBasis K n)
        (LinearMap.toMatrix (stdBasis K n) (stdBasis K n) P.toLinearMap) x = P x
    rw [Matrix.toLin_toMatrix, RotaBaxterOperator.toLinearMap_apply]
  right_inv p := Subtype.ext <| funext fun ⟨i, j⟩ ↦ by
    change LinearMap.toMatrix (stdBasis K n) (stdBasis K n)
        (Matrix.toLin (stdBasis K n) (stdBasis K n) (Matrix.of fun i j ↦ p.1 (i, j))) i j =
      p.1 (i, j)
    rw [LinearMap.toMatrix_toLin, Matrix.of_apply]

/-- Multiplication rule for coordinates in the basis `stdBasis K n`. -/
def wtOneMulCoord {R : Type*} [CommSemiring R] {n : ℕ}
    (x y : Unit ⊕ Fin n → R) : Unit ⊕ Fin n → R
  | .inl () => x (.inl ()) * y (.inl ())
  | .inr k => x (.inl ()) * y (.inr k) + y (.inl ()) * x (.inr k)

private theorem repr_stdBasis_mul {K : Type*} [CommRing K] {n : ℕ}
    (x y : TruncPolyAlg K n) (r : Unit ⊕ Fin n) :
    (stdBasis K n).repr (x * y) r =
      wtOneMulCoord (fun c ↦ (stdBasis K n).repr x c) (fun c ↦ (stdBasis K n).repr y c) r := by
  rcases r with ⟨⟨⟩⟩ | k
  · simp [wtOneMulCoord]
  · simp [wtOneMulCoord, linCoord_mul]

private theorem wtOneMulCoord_map {R S : Type*} [CommSemiring R] [CommSemiring S] {n : ℕ}
    (φ : R →+* S) (x y : Unit ⊕ Fin n → R) (r : Unit ⊕ Fin n) :
    φ (wtOneMulCoord x y r) = wtOneMulCoord (fun c ↦ φ (x c)) (fun c ↦ φ (y c)) r := by
  rcases r with ⟨⟨⟩⟩ | k <;> simp [wtOneMulCoord, map_mul, map_add]

/-- Quadratic polynomial in matrix entries encoding the $(a, b, r)$-coordinate of the weight-one
Rota–Baxter identity. -/
def wtOneRBCoordPoly (K : Type*) [CommRing K] (n : ℕ)
    (t : (Unit ⊕ Fin n) × (Unit ⊕ Fin n) × (Unit ⊕ Fin n)) :
    MvPolynomial ((Unit ⊕ Fin n) × (Unit ⊕ Fin n)) K :=
  let a := t.1; let b := t.2.1; let r := t.2.2
  let col : Unit ⊕ Fin n → Unit ⊕ Fin n → MvPolynomial ((Unit ⊕ Fin n) × (Unit ⊕ Fin n)) K :=
    fun u c ↦ MvPolynomial.X (c, u)
  let delta : Unit ⊕ Fin n → Unit ⊕ Fin n → MvPolynomial ((Unit ⊕ Fin n) × (Unit ⊕ Fin n)) K :=
    fun u c ↦ if u = c then 1 else 0
  let arg : Unit ⊕ Fin n → MvPolynomial ((Unit ⊕ Fin n) × (Unit ⊕ Fin n)) K :=
    fun c ↦ wtOneMulCoord (col a) (delta b) c + wtOneMulCoord (delta a) (col b) c +
      wtOneMulCoord (delta a) (delta b) c
  wtOneMulCoord (col a) (col b) r - ∑ c : Unit ⊕ Fin n, MvPolynomial.X (r, c) * arg c

private theorem isRotaBaxterOperator_one_iff_forall_basis {K : Type*} [CommRing K] {n : ℕ}
    (P : Module.End K (TruncPolyAlg K n)) :
    IsRotaBaxterOperator (1 : K) P ↔
      ∀ a b : Unit ⊕ Fin n, P (stdBasis K n a) * P (stdBasis K n b) =
        P (P (stdBasis K n a) * stdBasis K n b + stdBasis K n a * P (stdBasis K n b) +
          stdBasis K n a * stdBasis K n b) := by
  rw [isRotaBaxterOperator_one_iff_paper]
  refine ⟨fun h a b ↦ by rw [add_comm (P (stdBasis K n a) * stdBasis K n b)]; exact h _ _,
    fun h x y ↦ ?_⟩
  have hx := ((stdBasis K n).sum_repr x).symm
  have hy := ((stdBasis K n).sum_repr y).symm
  conv_lhs => rw [hx, hy]
  conv_rhs => rw [hx, hy]
  simp only [map_sum, map_smul, map_add, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc,
    mul_smul_comm, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  rw [h b a, map_add, map_add, smul_add, smul_add, smul_add, smul_add]; abel

/-- Pointwise coordinate characterization of `wtOneMatrixCoordSet` via `wtOneRBCoordPoly`. -/
theorem mem_wtOneMatrixCoordSet_iff_eval {K : Type*} [CommRing K] {n : ℕ}
    (p : (Unit ⊕ Fin n) × (Unit ⊕ Fin n) → K) :
    p ∈ wtOneMatrixCoordSet K n ↔ ∀ t, MvPolynomial.eval p (wtOneRBCoordPoly K n t) = 0 := by
  set P := Matrix.toLin (stdBasis K n) (stdBasis K n) (Matrix.of fun i j ↦ p (i, j))
  rw [mem_wtOneMatrixCoordSet_iff, isRotaBaxterOperator_one_iff_forall_basis]
  have hcol (u c : Unit ⊕ Fin n) : (stdBasis K n).repr (P (stdBasis K n u)) c = p (c, u) := by
    rw [← LinearMap.toMatrix_apply (stdBasis K n) (stdBasis K n) P c u, LinearMap.toMatrix_toLin,
      Matrix.of_apply]
  have hdelta (u c : Unit ⊕ Fin n) :
      (stdBasis K n).repr (stdBasis K n u) c = if u = c then 1 else 0 := by
    rw [Module.Basis.repr_self, Finsupp.single_apply]
  have heval (a b r : Unit ⊕ Fin n) :
      MvPolynomial.eval p (wtOneRBCoordPoly K n (a, b, r)) =
        (stdBasis K n).repr (P (stdBasis K n a) * P (stdBasis K n b)) r -
          (stdBasis K n).repr (P (P (stdBasis K n a) * stdBasis K n b +
            stdBasis K n a * P (stdBasis K n b) + stdBasis K n a * stdBasis K n b)) r := by
    dsimp only [wtOneRBCoordPoly]; rw [map_sub, map_sum, wtOneMulCoord_map]
    have hmap_delta (u c : Unit ⊕ Fin n) :
        MvPolynomial.eval p (if u = c then (1 : MvPolynomial _ K) else 0) =
          if u = c then 1 else 0 := by split_ifs <;> simp
    have hcol_eval (u c : Unit ⊕ Fin n) :
        MvPolynomial.eval p (MvPolynomial.X (c, u)) = p (c, u) := MvPolynomial.eval_X _
    congr 1
    · rw [repr_stdBasis_mul]; simp [hcol, hcol_eval]
    · set z := P (stdBasis K n a) * stdBasis K n b + stdBasis K n a * P (stdBasis K n b) +
        stdBasis K n a * stdBasis K n b
      have hPz : (stdBasis K n).repr (P z) r =
          ∑ c : Unit ⊕ Fin n, p (r, c) * (stdBasis K n).repr z c := by
        rw [← LinearMap.toMatrix_mulVec_repr (stdBasis K n) (stdBasis K n) P z]
        simp [P, Matrix.mulVec, dotProduct]
      rw [hPz]; refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [map_mul, MvPolynomial.eval_X, map_add, map_add, wtOneMulCoord_map, wtOneMulCoord_map,
        wtOneMulCoord_map]
      congr 1; simp only [z, map_add, Finsupp.coe_add, Pi.add_apply, repr_stdBasis_mul, hcol,
        hdelta, hcol_eval, hmap_delta]
  refine ⟨fun h ⟨a, b, r⟩ ↦ by rw [heval, h a b, sub_self], fun h a b ↦ ?_⟩
  apply (stdBasis K n).repr.injective; ext r
  have hr := h (a, b, r); rwa [heval, sub_eq_zero] at hr

/-- `wtOneMatrixCoordSet K n` equals the zero locus of `wtOneRBCoordPoly K n`. -/
theorem wtOneMatrixCoordSet_eq_zeroLocus (K : Type*) [Field K] (n : ℕ) :
    wtOneMatrixCoordSet K n =
      MvPolynomial.zeroLocus K (Ideal.span (Set.range (wtOneRBCoordPoly K n))) := by
  ext p; rw [mem_wtOneMatrixCoordSet_iff_eval, MvPolynomial.zeroLocus_span]
  simp only [Set.mem_ofPred_eq, Set.mem_range, forall_exists_index, forall_apply_eq_imp_iff]; rfl

/-- `wtOneMatrixCoordSet K n` is closed in the classical affine Zariski topology. -/
theorem isClosed_affineZariski_wtOneMatrixCoordSet (K : Type*) [Field K] (n : ℕ) :
    @IsClosed ((Unit ⊕ Fin n) × (Unit ⊕ Fin n) → K)
      (AlgebraicGeometry.affineZariskiTopology K ((Unit ⊕ Fin n) × (Unit ⊕ Fin n)))
      (wtOneMatrixCoordSet K n) := by
  rw [wtOneMatrixCoordSet_eq_zeroLocus]; exact AlgebraicGeometry.isClosed_affineZariski_zeroLocus _

/-- The $\alpha = 0$ branch of `wtOneMatrixCoordSet K n`. -/
def wtOneZeroBranchCoordSet (K : Type*) [CommRing K] (n : ℕ) :
    Set ((Unit ⊕ Fin n) × (Unit ⊕ Fin n) → K) :=
  {p | p ∈ wtOneMatrixCoordSet K n ∧ p (.inl (), .inl ()) = 0}

/-- The $\alpha = -1$ branch of `wtOneMatrixCoordSet K n`. -/
def wtOneNegOneBranchCoordSet (K : Type*) [CommRing K] (n : ℕ) :
    Set ((Unit ⊕ Fin n) × (Unit ⊕ Fin n) → K) :=
  {p | p ∈ wtOneMatrixCoordSet K n ∧ p (.inl (), .inl ()) = -1}

private theorem isClosed_affineZariski_wtOneMatrix_inter_X_add (K : Type*) [Field K] (n : ℕ)
    (c : K) :
    @IsClosed ((Unit ⊕ Fin n) × (Unit ⊕ Fin n) → K)
      (AlgebraicGeometry.affineZariskiTopology K ((Unit ⊕ Fin n) × (Unit ⊕ Fin n)))
      {p | p ∈ wtOneMatrixCoordSet K n ∧ p (.inl (), .inl ()) = -c} := by
  let _ := AlgebraicGeometry.affineZariskiTopology K ((Unit ⊕ Fin n) × (Unit ⊕ Fin n))
  have heq : {p : (Unit ⊕ Fin n) × (Unit ⊕ Fin n) → K |
        p ∈ wtOneMatrixCoordSet K n ∧ p (.inl (), .inl ()) = -c} =
      wtOneMatrixCoordSet K n ∩ MvPolynomial.zeroLocus K (Ideal.span
        {(MvPolynomial.X (.inl (), .inl ()) + MvPolynomial.C c :
          MvPolynomial ((Unit ⊕ Fin n) × (Unit ⊕ Fin n)) K)}) := by
    ext p; simp [MvPolynomial.zeroLocus_span, add_eq_zero_iff_eq_neg]
  rw [heq]
  exact (isClosed_affineZariski_wtOneMatrixCoordSet K n).inter
    (AlgebraicGeometry.isClosed_affineZariski_zeroLocus _)

/-- The $\alpha = 0$ branch is Zariski closed. -/
theorem isClosed_affineZariski_wtOneZeroBranchCoordSet (K : Type*) [Field K] (n : ℕ) :
    @IsClosed ((Unit ⊕ Fin n) × (Unit ⊕ Fin n) → K)
      (AlgebraicGeometry.affineZariskiTopology K ((Unit ⊕ Fin n) × (Unit ⊕ Fin n)))
      (wtOneZeroBranchCoordSet K n) := by
  simpa only [wtOneZeroBranchCoordSet, neg_zero] using
    isClosed_affineZariski_wtOneMatrix_inter_X_add K n 0

/-- The $\alpha = -1$ branch is Zariski closed. -/
theorem isClosed_affineZariski_wtOneNegOneBranchCoordSet (K : Type*) [Field K] (n : ℕ) :
    @IsClosed ((Unit ⊕ Fin n) × (Unit ⊕ Fin n) → K)
      (AlgebraicGeometry.affineZariskiTopology K ((Unit ⊕ Fin n) × (Unit ⊕ Fin n)))
      (wtOneNegOneBranchCoordSet K n) :=
  isClosed_affineZariski_wtOneMatrix_inter_X_add K n 1

/-- Over any field, `wtOneMatrixCoordSet K n` is the union of its two branches. -/
theorem wtOneMatrixCoordSet_eq_union_branches (K : Type*) [Field K] (n : ℕ) :
    wtOneMatrixCoordSet K n = wtOneZeroBranchCoordSet K n ∪ wtOneNegOneBranchCoordSet K n := by
  ext p; refine ⟨fun hp ↦ ?_, fun hp ↦ hp.elim And.left And.left⟩
  set P := Matrix.toLin (stdBasis K n) (stdBasis K n) (Matrix.of fun i j ↦ p (i, j))
  have hscal := scalarPart_apply_one_mem_of_isRotaBaxterOperator_one hp
  have hp0 : p (.inl (), .inl ()) = scalarPart (P 1) := by
    rw [← stdBasis_repr_inl (P 1), ← stdBasis_inl (K := K) (n := n),
      ← LinearMap.toMatrix_apply (stdBasis K n) (stdBasis K n) P, LinearMap.toMatrix_toLin,
      Matrix.of_apply]
  rw [← hp0] at hscal
  exact hscal.imp (fun h ↦ ⟨hp, h⟩) (fun h ↦ ⟨hp, h⟩)

/-- The $\alpha = 0$ and $\alpha = -1$ branches of `wtOneMatrixCoordSet K n` are disjoint. -/
theorem disjoint_wtOneZeroBranchCoordSet_wtOneNegOneBranchCoordSet (K : Type*) [Field K]
    [CharZero K] (n : ℕ) :
    Disjoint (wtOneZeroBranchCoordSet K n) (wtOneNegOneBranchCoordSet K n) := by
  rw [Set.disjoint_left]; rintro p ⟨_, h0⟩ ⟨_, h1⟩
  exact one_ne_zero (neg_eq_zero.mp (h0.symm.trans h1).symm)

private theorem preimage_wtOneBranches_compl (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    (((↑) : wtOneMatrixCoordSet K n → _) ⁻¹' wtOneZeroBranchCoordSet K n)ᶜ =
      ((↑) : wtOneMatrixCoordSet K n → _) ⁻¹' wtOneNegOneBranchCoordSet K n := by
  ext ⟨p, hp⟩; have hun := wtOneMatrixCoordSet_eq_union_branches K n ▸ hp
  have hdisj :=
    Set.disjoint_left.mp (disjoint_wtOneZeroBranchCoordSet_wtOneNegOneBranchCoordSet K n)
  simp only [Set.mem_compl_iff, Set.mem_preimage]
  exact ⟨fun hnot ↦ hun.resolve_left hnot, fun h1 h0 ↦ hdisj h0 h1⟩

/-- The $\alpha = 0$ branch is clopen in the subspace Zariski topology. -/
theorem isClopen_wtOneZeroBranchCoordSet_subtype (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    @IsClopen (wtOneMatrixCoordSet K n)
      (@instTopologicalSpaceSubtype _ _
        (AlgebraicGeometry.affineZariskiTopology K ((Unit ⊕ Fin n) × (Unit ⊕ Fin n))))
      (((↑) : wtOneMatrixCoordSet K n → _) ⁻¹' wtOneZeroBranchCoordSet K n) := by
  let _ := AlgebraicGeometry.affineZariskiTopology K ((Unit ⊕ Fin n) × (Unit ⊕ Fin n))
  refine ⟨(isClosed_affineZariski_wtOneZeroBranchCoordSet K n).preimage continuous_subtype_val, ?_⟩
  rw [← isClosed_compl_iff, preimage_wtOneBranches_compl]
  exact (isClosed_affineZariski_wtOneNegOneBranchCoordSet K n).preimage continuous_subtype_val

/-- The $\alpha = -1$ branch is clopen in the subspace Zariski topology. -/
theorem isClopen_wtOneNegOneBranchCoordSet_subtype (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    @IsClopen (wtOneMatrixCoordSet K n)
      (@instTopologicalSpaceSubtype _ _
        (AlgebraicGeometry.affineZariskiTopology K ((Unit ⊕ Fin n) × (Unit ⊕ Fin n))))
      (((↑) : wtOneMatrixCoordSet K n → _) ⁻¹' wtOneNegOneBranchCoordSet K n) := by
  let _ := AlgebraicGeometry.affineZariskiTopology K ((Unit ⊕ Fin n) × (Unit ⊕ Fin n))
  rw [← preimage_wtOneBranches_compl]; exact (isClopen_wtOneZeroBranchCoordSet_subtype K n).compl

/-- Block matrix of `wtOneOp α Q` in `stdBasis K n`. -/
theorem toMatrix_stdBasis_wtOneOp {K : Type*} [CommRing K] {n : ℕ} (α : K)
    (Q : Module.End K (linPart K n)) :
    LinearMap.toMatrix (stdBasis K n) (stdBasis K n) (wtOneOp α Q) =
      Matrix.fromBlocks (Matrix.of fun _ _ ↦ α) 0 0
        (-LinearMap.toMatrix (barXBasis K n) (barXBasis K n) Q) := by
  ext i j; rcases i with ⟨⟨⟩⟩ | i <;> rcases j with ⟨⟨⟩⟩ | j
  · simp [LinearMap.toMatrix_apply, Matrix.fromBlocks_apply₁₁]
  · simp [LinearMap.toMatrix_apply, Matrix.fromBlocks_apply₁₂, ← coe_barXBasis_apply]
  · simp [LinearMap.toMatrix_apply, Matrix.fromBlocks_apply₂₁]
  · simp [LinearMap.toMatrix_apply, Matrix.fromBlocks_apply₂₂, ← coe_barXBasis_apply]

/-- Ambient $K$-linear block-matrix embedding $(\alpha, Q) \mapsto \mathrm{diag}(\alpha, -Q)$. -/
def wtOneVarietyEmbed (K : Type*) [CommRing K] (n : ℕ) :
    (Unit ⊕ (Fin n × Fin n) → K) →ₗ[K] ((Unit ⊕ Fin n) × (Unit ⊕ Fin n) → K) where
  toFun p ij :=
    Matrix.fromBlocks (Matrix.of fun _ _ ↦ p (.inl ())) 0 0
      (-Matrix.of fun i j ↦ p (.inr (i, j))) ij.1 ij.2
  map_add' _ _ := by ext ⟨i, j⟩; rcases i with ⟨⟨⟩⟩ | i <;> rcases j with ⟨⟨⟩⟩ | j <;> simp; abel
  map_smul' _ _ := by ext ⟨i, j⟩; rcases i with ⟨⟨⟩⟩ | i <;> rcases j with ⟨⟨⟩⟩ | j <;> simp

/-- Top-left scalar entry of `wtOneVarietyEmbed K n p` equals `p (.inl ())`. -/
@[simp, grind =] theorem wtOneVarietyEmbed_apply_inl_inl {K : Type*} [CommRing K] {n : ℕ}
    (p : Unit ⊕ (Fin n × Fin n) → K) :
    wtOneVarietyEmbed K n p (.inl (), .inl ()) = p (.inl ()) := rfl

/-- Top-right off-diagonal entries of `wtOneVarietyEmbed K n p` vanish. -/
@[simp, grind =] theorem wtOneVarietyEmbed_apply_inl_inr {K : Type*} [CommRing K] {n : ℕ}
    (p : Unit ⊕ (Fin n × Fin n) → K) (j : Fin n) :
    wtOneVarietyEmbed K n p (.inl (), .inr j) = 0 := rfl

/-- Bottom-left off-diagonal entries of `wtOneVarietyEmbed K n p` vanish. -/
@[simp, grind =] theorem wtOneVarietyEmbed_apply_inr_inl {K : Type*} [CommRing K] {n : ℕ}
    (p : Unit ⊕ (Fin n × Fin n) → K) (i : Fin n) :
    wtOneVarietyEmbed K n p (.inr i, .inl ()) = 0 := rfl

/-- Bottom-right matrix entries of `wtOneVarietyEmbed K n p` equal `-p (.inr (i, j))`. -/
@[simp, grind =] theorem wtOneVarietyEmbed_apply_inr_inr {K : Type*} [CommRing K] {n : ℕ}
    (p : Unit ⊕ (Fin n × Fin n) → K) (i j : Fin n) :
    wtOneVarietyEmbed K n p (.inr i, .inr j) = -p (.inr (i, j)) := rfl

/-- Ambient $K$-linear retraction $M \mapsto (M_{0,0}, -M_{V,V})$. -/
def wtOneVarietyRetract (K : Type*) [CommRing K] (n : ℕ) :
    ((Unit ⊕ Fin n) × (Unit ⊕ Fin n) → K) →ₗ[K] (Unit ⊕ (Fin n × Fin n) → K) where
  toFun q := Sum.elim (fun _ ↦ q (.inl (), .inl ())) (fun ij ↦ -q (.inr ij.1, .inr ij.2))
  map_add' _ _ := by
    ext (⟨⟨⟩⟩ | ⟨i, j⟩)
    · rfl
    · simp; abel
  map_smul' _ _ := by ext (⟨⟨⟩⟩ | ⟨i, j⟩) <;> simp

/-- Scalar coordinate of `wtOneVarietyRetract K n q` is `q (.inl (), .inl ())`. -/
@[simp, grind =] theorem wtOneVarietyRetract_apply_inl {K : Type*} [CommRing K] {n : ℕ}
    (q : (Unit ⊕ Fin n) × (Unit ⊕ Fin n) → K) :
    wtOneVarietyRetract K n q (.inl ()) = q (.inl (), .inl ()) := rfl

/-- Matrix coordinate of `wtOneVarietyRetract K n q` is `-q (.inr ij.1, .inr ij.2)`. -/
@[simp, grind =] theorem wtOneVarietyRetract_apply_inr {K : Type*} [CommRing K] {n : ℕ}
    (q : (Unit ⊕ Fin n) × (Unit ⊕ Fin n) → K) (ij : Fin n × Fin n) :
    wtOneVarietyRetract K n q (.inr ij) = -q (.inr ij.1, .inr ij.2) := rfl

/-- Degree-one coordinate polynomial representing `wtOneVarietyEmbed K n`. -/
def wtOneEmbedPoly (K : Type*) [CommRing K] (n : ℕ) :
    (Unit ⊕ Fin n) × (Unit ⊕ Fin n) → MvPolynomial (Unit ⊕ (Fin n × Fin n)) K
  | (.inl (), .inl ()) => MvPolynomial.X (.inl ())
  | (.inl (), .inr _) => 0
  | (.inr _, .inl ()) => 0
  | (.inr i, .inr j) => -MvPolynomial.X (.inr (i, j))

/-- Every coordinate of `wtOneVarietyEmbed K n` equals `MvPolynomial.eval` of `wtOneEmbedPoly`. -/
theorem wtOneVarietyEmbed_apply_eq_eval {K : Type*} [CommRing K] {n : ℕ}
    (p : Unit ⊕ (Fin n × Fin n) → K) (idx : (Unit ⊕ Fin n) × (Unit ⊕ Fin n)) :
    wtOneVarietyEmbed K n p idx = MvPolynomial.eval p (wtOneEmbedPoly K n idx) := by
  rcases idx with ⟨⟨⟨⟩⟩ | i, ⟨⟨⟩⟩ | j⟩ <;> simp [wtOneEmbedPoly]

/-- Degree-one coordinate polynomial representing `wtOneVarietyRetract K n`. -/
def wtOneRetractPoly (K : Type*) [CommRing K] (n : ℕ) :
    Unit ⊕ (Fin n × Fin n) → MvPolynomial ((Unit ⊕ Fin n) × (Unit ⊕ Fin n)) K
  | .inl () => MvPolynomial.X (.inl (), .inl ())
  | .inr ij => -MvPolynomial.X (.inr ij.1, .inr ij.2)

/-- Every coordinate of `wtOneVarietyRetract K n` equals `MvPolynomial.eval` of
`wtOneRetractPoly`. -/
theorem wtOneVarietyRetract_apply_eq_eval {K : Type*} [CommRing K] {n : ℕ}
    (q : (Unit ⊕ Fin n) × (Unit ⊕ Fin n) → K) (idx : Unit ⊕ (Fin n × Fin n)) :
    wtOneVarietyRetract K n q idx = MvPolynomial.eval q (wtOneRetractPoly K n idx) := by
  rcases idx with ⟨⟨⟩⟩ | ⟨i, j⟩ <;> simp [wtOneRetractPoly]

/-- The Zariski-closed disjoint-union locus $(\{0\} \times \mathcal{P}) \sqcup
(\{-1\} \times \mathcal{P})$ in $\mathrm{Unit} \oplus (\mathrm{Fin}\,n \times \mathrm{Fin}\,n)
\to K$. -/
def wtOneDisjointIdempotentCoordSet (K : Type*) [CommRing K] (n : ℕ) :
    Set (Unit ⊕ (Fin n × Fin n) → K) :=
  {p | (p (.inl ()) = 0 ∨ p (.inl ()) = -1) ∧
    Matrix.of (fun i j ↦ p (.inr (i, j))) ^ 2 = Matrix.of (fun i j ↦ p (.inr (i, j)))}

/-- Membership characterization for `wtOneDisjointIdempotentCoordSet`. -/
@[simp, grind =] theorem mem_wtOneDisjointIdempotentCoordSet_iff {K : Type*} [CommRing K] {n : ℕ}
    (p : Unit ⊕ (Fin n × Fin n) → K) :
    p ∈ wtOneDisjointIdempotentCoordSet K n ↔
      (p (.inl ()) = 0 ∨ p (.inl ()) = -1) ∧
        Matrix.of (fun i j ↦ p (.inr (i, j))) ^ 2 = Matrix.of (fun i j ↦ p (.inr (i, j))) :=
  Iff.rfl

/-- Polynomial generators for `wtOneDisjointIdempotentCoordSet K n`. -/
def wtOneDisjointIdempotentCoordPoly (K : Type*) [CommRing K] (n : ℕ) :
    Unit ⊕ (Fin n × Fin n) → MvPolynomial (Unit ⊕ (Fin n × Fin n)) K
  | .inl () => MvPolynomial.X (.inl ()) * (MvPolynomial.X (.inl ()) + 1)
  | .inr ij => (∑ k : Fin n, MvPolynomial.X (.inr (ij.1, k)) * MvPolynomial.X (.inr (k, ij.2))) -
      MvPolynomial.X (.inr ij)

/-- `wtOneDisjointIdempotentCoordSet K n` equals the zero locus of
`wtOneDisjointIdempotentCoordPoly K n`. -/
theorem wtOneDisjointIdempotentCoordSet_eq_zeroLocus (K : Type*) [Field K] (n : ℕ) :
    wtOneDisjointIdempotentCoordSet K n =
      MvPolynomial.zeroLocus K (Ideal.span (Set.range (wtOneDisjointIdempotentCoordPoly K n))) := by
  ext p; rw [mem_wtOneDisjointIdempotentCoordSet_iff, MvPolynomial.zeroLocus_span]
  simp only [Set.mem_ofPred_eq, Set.mem_range, forall_exists_index, forall_apply_eq_imp_iff]
  constructor
  · rintro ⟨hα, hQ⟩ (⟨⟨⟩⟩ | ⟨i, j⟩)
    · simp only [wtOneDisjointIdempotentCoordPoly, map_mul, map_add, map_one, MvPolynomial.aeval_X]
      rcases hα with h0 | h1
      · simp [h0]
      · simp [h1]
    · have hij := congr_fun₂ hQ i j; rw [pow_two, Matrix.mul_apply] at hij
      simpa [wtOneDisjointIdempotentCoordPoly, sub_eq_zero] using hij
  · intro h
    refine ⟨by simpa [wtOneDisjointIdempotentCoordPoly, add_eq_zero_iff_eq_neg] using h (.inl ()),
      ?_⟩
    rw [pow_two]; ext i j
    simpa [wtOneDisjointIdempotentCoordPoly, Matrix.mul_apply, sub_eq_zero] using h (.inr (i, j))

/-- `wtOneDisjointIdempotentCoordSet K n` is Zariski closed. -/
theorem isClosed_affineZariski_wtOneDisjointIdempotentCoordSet (K : Type*) [Field K] (n : ℕ) :
    @IsClosed (Unit ⊕ (Fin n × Fin n) → K)
      (AlgebraicGeometry.affineZariskiTopology K (Unit ⊕ (Fin n × Fin n)))
      (wtOneDisjointIdempotentCoordSet K n) := by
  rw [wtOneDisjointIdempotentCoordSet_eq_zeroLocus]
  exact AlgebraicGeometry.isClosed_affineZariski_zeroLocus _

/-- Any $K$-linear map on finite coordinate spaces is Zariski continuous. -/
theorem continuous_wtOneLinearMap {K σ τ : Type*} [Field K] [Finite σ]
    (f : (σ → K) →ₗ[K] (τ → K)) :
    @Continuous (σ → K) (τ → K) (AlgebraicGeometry.affineZariskiTopology K σ)
      (AlgebraicGeometry.affineZariskiTopology K τ) f := by
  let _ := AlgebraicGeometry.affineZariskiTopology K σ
  let _ := AlgebraicGeometry.affineZariskiTopology K τ
  rw [continuous_iff_image_closure_subset_closure_image]; intro S
  rw [AlgebraicGeometry.closure_affineZariski_eq_zariskiClosure,
    AlgebraicGeometry.closure_affineZariski_eq_zariskiClosure]
  exact MvPolynomial.image_zariskiClosure_subset_zariskiClosure_image_linearMap f S

/-- `wtOneVarietyEmbed K n` is Zariski continuous. -/
theorem continuous_wtOneVarietyEmbed (K : Type*) [Field K] (n : ℕ) :
    @Continuous (Unit ⊕ (Fin n × Fin n) → K) ((Unit ⊕ Fin n) × (Unit ⊕ Fin n) → K)
      (AlgebraicGeometry.affineZariskiTopology K (Unit ⊕ (Fin n × Fin n)))
      (AlgebraicGeometry.affineZariskiTopology K ((Unit ⊕ Fin n) × (Unit ⊕ Fin n)))
      (wtOneVarietyEmbed K n) := continuous_wtOneLinearMap (wtOneVarietyEmbed K n)

/-- `wtOneVarietyRetract K n` is Zariski continuous. -/
theorem continuous_wtOneVarietyRetract (K : Type*) [Field K] (n : ℕ) :
    @Continuous ((Unit ⊕ Fin n) × (Unit ⊕ Fin n) → K) (Unit ⊕ (Fin n × Fin n) → K)
      (AlgebraicGeometry.affineZariskiTopology K ((Unit ⊕ Fin n) × (Unit ⊕ Fin n)))
      (AlgebraicGeometry.affineZariskiTopology K (Unit ⊕ (Fin n × Fin n)))
      (wtOneVarietyRetract K n) := continuous_wtOneLinearMap (wtOneVarietyRetract K n)

/-- Zariski continuity of the branch inclusion `q ↦ Sum.elim (fun _ ↦ α) q`. -/
theorem continuous_wtOneBranchEmbed (K : Type*) [Field K] (n : ℕ) (α : K) :
    @Continuous (Fin n × Fin n → K) (Unit ⊕ (Fin n × Fin n) → K)
      (AlgebraicGeometry.affineZariskiTopology K (Fin n × Fin n))
      (AlgebraicGeometry.affineZariskiTopology K (Unit ⊕ (Fin n × Fin n)))
      (fun q ↦ Sum.elim (fun _ ↦ α) q) := by
  let _ := AlgebraicGeometry.affineZariskiTopology K (Fin n × Fin n)
  let _ := AlgebraicGeometry.affineZariskiTopology K (Unit ⊕ (Fin n × Fin n))
  rw [continuous_iff_image_closure_subset_closure_image]; intro S
  rw [AlgebraicGeometry.closure_affineZariski_eq_zariskiClosure,
    AlgebraicGeometry.closure_affineZariski_eq_zariskiClosure]
  let P : Unit ⊕ (Fin n × Fin n) → MvPolynomial (Fin n × Fin n) K
    | .inl () => MvPolynomial.C α | .inr ij => MvPolynomial.X ij
  have hP : (fun q t ↦ MvPolynomial.aeval q (P t)) = fun q ↦ Sum.elim (fun _ ↦ α) q := by
    ext q (⟨⟨⟩⟩ | ij) <;> simp [P]
  simpa only [hP] using MvPolynomial.image_zariskiClosure_subset_zariskiClosure_image P S

/-- `wtOneVarietyEmbed K n` maps `wtOneDisjointIdempotentCoordSet K n` into
`wtOneMatrixCoordSet K n`. -/
theorem wtOneVarietyEmbed_mem_wtOneMatrixCoordSet {K : Type*} [CommRing K] {n : ℕ}
    {p : Unit ⊕ (Fin n × Fin n) → K} (hp : p ∈ wtOneDisjointIdempotentCoordSet K n) :
    wtOneVarietyEmbed K n p ∈ wtOneMatrixCoordSet K n := by
  rw [mem_wtOneMatrixCoordSet_iff]
  let Qmat : Matrix (Fin n) (Fin n) K := Matrix.of fun i j ↦ p (.inr (i, j))
  let Q : Module.End K (linPart K n) := Matrix.toLinAlgEquiv (barXBasis K n) Qmat
  have hQ : Q ^ 2 = Q := by rw [← map_pow, hp.2]
  have heq : LinearMap.toMatrix (barXBasis K n) (barXBasis K n) Q = Qmat :=
    LinearMap.toMatrixAlgEquiv_toLinAlgEquiv (barXBasis K n) Qmat
  have hmat : (Matrix.of fun i j ↦ wtOneVarietyEmbed K n p (i, j)) =
      LinearMap.toMatrix (stdBasis K n) (stdBasis K n) (wtOneOp (p (.inl ())) Q) := by
    rw [toMatrix_stdBasis_wtOneOp, heq]
    ext i j; rcases i with ⟨⟨⟩⟩ | i <;> rcases j with ⟨⟨⟩⟩ | j <;> simp [Qmat]
  rw [hmat, Matrix.toLin_toMatrix]; exact isRotaBaxterOperator_one_wtOneOp hp.1 hQ

/-- `wtOneVarietyRetract K n` maps `wtOneMatrixCoordSet K n` into
`wtOneDisjointIdempotentCoordSet K n`. -/
theorem wtOneVarietyRetract_mem_wtOneDisjointIdempotentCoordSet {K : Type*} [Field K] [CharZero K]
    {n : ℕ} {q : (Unit ⊕ Fin n) × (Unit ⊕ Fin n) → K} (hq : q ∈ wtOneMatrixCoordSet K n) :
    wtOneVarietyRetract K n q ∈ wtOneDisjointIdempotentCoordSet K n := by
  rw [mem_wtOneMatrixCoordSet_iff] at hq
  obtain ⟨α, hα, Q, hQ, hP⟩ := (isRotaBaxterOperator_one_iff_eq_wtOneOp _).mp hq
  have hmat : (Matrix.of fun i j ↦ q (i, j)) =
      LinearMap.toMatrix (stdBasis K n) (stdBasis K n) (wtOneOp α Q) := by
    rw [← hP, LinearMap.toMatrix_toLin]
  have hmat' := hmat.trans (toMatrix_stdBasis_wtOneOp α Q)
  have h00 : q (.inl (), .inl ()) = α := by
    simpa [Matrix.fromBlocks_apply₁₁] using congr_fun₂ hmat' (.inl ()) (.inl ())
  have hQeq : (Matrix.of fun i j ↦ -q (.inr i, .inr j)) =
      LinearMap.toMatrix (barXBasis K n) (barXBasis K n) Q := by
    ext i j; have hij := congr_fun₂ hmat' (.inr i) (.inr j)
    simp only [Matrix.of_apply, Matrix.fromBlocks_apply₂₂, Matrix.neg_apply] at hij
    rw [Matrix.of_apply, hij, neg_neg]
  rw [mem_wtOneDisjointIdempotentCoordSet_iff]
  refine ⟨by simpa [wtOneVarietyRetract_apply_inl, h00] using hα, ?_⟩
  have hQpow : (Matrix.of fun i j ↦ -q (.inr i, .inr j)) ^ 2 =
      Matrix.of fun i j ↦ -q (.inr i, .inr j) := by
    rw [hQeq, LinearMap.toMatrix_pow, (isIdempotentElem_end_iff_sq_eq_self Q).mp hQ]
  simpa [wtOneVarietyRetract_apply_inr] using hQpow

/-- Left inverse identity: `wtOneVarietyRetract K n (wtOneVarietyEmbed K n p) = p`. -/
theorem wtOneVarietyRetract_wtOneVarietyEmbed {K : Type*} [CommRing K] {n : ℕ}
    (p : Unit ⊕ (Fin n × Fin n) → K) :
    wtOneVarietyRetract K n (wtOneVarietyEmbed K n p) = p := by
  ext (⟨⟨⟩⟩ | ⟨i, j⟩) <;> simp

/-- Right inverse identity on `wtOneMatrixCoordSet K n`. -/
theorem wtOneVarietyEmbed_wtOneVarietyRetract_of_mem {K : Type*} [Field K] [CharZero K] {n : ℕ}
    {q : (Unit ⊕ Fin n) × (Unit ⊕ Fin n) → K} (hq : q ∈ wtOneMatrixCoordSet K n) :
    wtOneVarietyEmbed K n (wtOneVarietyRetract K n q) = q := by
  rw [mem_wtOneMatrixCoordSet_iff] at hq
  obtain ⟨α, _, Q, _, hP⟩ := (isRotaBaxterOperator_one_iff_eq_wtOneOp _).mp hq
  have hmat : (Matrix.of fun i j ↦ q (i, j)) =
      LinearMap.toMatrix (stdBasis K n) (stdBasis K n) (wtOneOp α Q) := by
    rw [← hP, LinearMap.toMatrix_toLin]
  have hmat' := hmat.trans (toMatrix_stdBasis_wtOneOp α Q)
  ext ⟨a, b⟩; rcases a with ⟨⟨⟩⟩ | i <;> rcases b with ⟨⟨⟩⟩ | j
  · rfl
  · simpa [Matrix.fromBlocks_apply₁₂] using (congr_fun₂ hmat' (.inl ()) (.inr j)).symm
  · simpa [Matrix.fromBlocks_apply₂₁] using (congr_fun₂ hmat' (.inr i) (.inl ())).symm
  · simp

/-- Affine Zariski homeomorphism between `wtOneMatrixCoordSet K n` and
`wtOneDisjointIdempotentCoordSet K n`. -/
def wtOneMatrixCoordHomeomorph (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    @Homeomorph (wtOneMatrixCoordSet K n) (wtOneDisjointIdempotentCoordSet K n)
      (@instTopologicalSpaceSubtype _ _
        (AlgebraicGeometry.affineZariskiTopology K ((Unit ⊕ Fin n) × (Unit ⊕ Fin n))))
      (@instTopologicalSpaceSubtype _ _
        (AlgebraicGeometry.affineZariskiTopology K (Unit ⊕ (Fin n × Fin n)))) := by
  let _ := AlgebraicGeometry.affineZariskiTopology K ((Unit ⊕ Fin n) × (Unit ⊕ Fin n))
  let _ := AlgebraicGeometry.affineZariskiTopology K (Unit ⊕ (Fin n × Fin n))
  exact
    { toFun := fun q ↦ ⟨wtOneVarietyRetract K n q.1,
        wtOneVarietyRetract_mem_wtOneDisjointIdempotentCoordSet q.2⟩
      invFun := fun p ↦ ⟨wtOneVarietyEmbed K n p.1,
        wtOneVarietyEmbed_mem_wtOneMatrixCoordSet p.2⟩
      left_inv := fun q ↦ Subtype.ext (wtOneVarietyEmbed_wtOneVarietyRetract_of_mem q.2)
      right_inv := fun p ↦ Subtype.ext (wtOneVarietyRetract_wtOneVarietyEmbed p.1)
      continuous_toFun :=
        ((continuous_wtOneVarietyRetract K n).comp continuous_subtype_val).subtype_mk _
      continuous_invFun :=
        ((continuous_wtOneVarietyEmbed K n).comp continuous_subtype_val).subtype_mk _ }

/-- Affine Zariski homeomorphism from `wtOneDisjointIdempotentCoordSet K n` to the topological
disjoint union of two copies of `idempotentMatrixCoordSet K n`. -/
def wtOneDisjointIdempotentHomeomorphSum (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    @Homeomorph (wtOneDisjointIdempotentCoordSet K n)
      (idempotentMatrixCoordSet K n ⊕ idempotentMatrixCoordSet K n)
      (@instTopologicalSpaceSubtype _ _
        (AlgebraicGeometry.affineZariskiTopology K (Unit ⊕ (Fin n × Fin n))))
      (@instTopologicalSpaceSum _ _
        (@instTopologicalSpaceSubtype _ _
          (AlgebraicGeometry.affineZariskiTopology K (Fin n × Fin n)))
        (@instTopologicalSpaceSubtype _ _
          (AlgebraicGeometry.affineZariskiTopology K (Fin n × Fin n)))) := by
  classical
  let _ := AlgebraicGeometry.affineZariskiTopology K (Unit ⊕ (Fin n × Fin n))
  let _ := AlgebraicGeometry.affineZariskiTopology K (Fin n × Fin n)
  let proj : wtOneDisjointIdempotentCoordSet K n → idempotentMatrixCoordSet K n :=
    fun p ↦ ⟨fun ij ↦ p.1 (.inr ij), p.2.2⟩
  let lin : (Unit ⊕ (Fin n × Fin n) → K) →ₗ[K] (Fin n × Fin n → K) :=
    { toFun := fun x ij ↦ x (.inr ij), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hproj : Continuous proj :=
    ((continuous_wtOneLinearMap lin).comp continuous_subtype_val).subtype_mk _
  let S0 : Set (wtOneDisjointIdempotentCoordSet K n) := {p | p.1 (.inl ()) = 0}
  let S1 : Set (wtOneDisjointIdempotentCoordSet K n) := {p | p.1 (.inl ()) = -1}
  have hS_cl (c : K) : IsClosed {p : wtOneDisjointIdempotentCoordSet K n | p.1 (.inl ()) = -c} := by
    have heq : {p : wtOneDisjointIdempotentCoordSet K n | p.1 (.inl ()) = -c} = Subtype.val ⁻¹'
        MvPolynomial.zeroLocus K (Ideal.span {(MvPolynomial.X (.inl ()) + MvPolynomial.C c :
          MvPolynomial (Unit ⊕ (Fin n × Fin n)) K)}) := by
      ext p; simp [MvPolynomial.zeroLocus_span, add_eq_zero_iff_eq_neg]
    rw [heq]
    exact (AlgebraicGeometry.isClosed_affineZariski_zeroLocus _).preimage continuous_subtype_val
  have hS0_cl : IsClosed S0 := by simpa only [S0, neg_zero] using hS_cl 0
  have hS1_cl : IsClosed S1 := hS_cl 1
  have hcompl : S0ᶜ = S1 := by
    ext p; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, S0, S1]
    exact ⟨fun h ↦ p.2.1.resolve_left h,
      fun h1 h0 ↦ one_ne_zero (neg_eq_zero.mp (h0.symm.trans h1).symm)⟩
  have hS0_op : IsOpen S0 := by rw [← isClosed_compl_iff, hcompl]; exact hS1_cl
  have hS1_op : IsOpen S1 := by rw [← hcompl, isOpen_compl_iff]; exact hS0_cl
  refine
    { toFun := fun p ↦ if p.1 (.inl ()) = 0 then Sum.inl (proj p) else Sum.inr (proj p)
      invFun := fun
        | Sum.inl q => ⟨Sum.elim (fun _ ↦ (0 : K)) q.1, Or.inl rfl, q.2⟩
        | Sum.inr q => ⟨Sum.elim (fun _ ↦ (-1 : K)) q.1, Or.inr rfl, q.2⟩
      left_inv := fun p ↦ by
        dsimp only; split_ifs with h0
        · ext (⟨⟨⟩⟩ | ij)
          · exact h0.symm
          · rfl
        · ext (⟨⟨⟩⟩ | ij)
          · exact (p.2.1.resolve_left h0).symm
          · rfl
      right_inv := by
        rintro (q | q); · simp [proj]
        · have hne : (-1 : K) ≠ 0 := neg_ne_zero.mpr one_ne_zero; simp [proj, hne]
      continuous_toFun := by
        rw [continuous_def]; intro U hU; rw [isOpen_sum_iff] at hU
        have hpre : (fun p : wtOneDisjointIdempotentCoordSet K n ↦
              if p.1 (.inl ()) = 0 then Sum.inl (proj p) else Sum.inr (proj p)) ⁻¹' U =
            (S0 ∩ proj ⁻¹' (Sum.inl ⁻¹' U)) ∪ (S1 ∩ proj ⁻¹' (Sum.inr ⁻¹' U)) := by
          ext p; simp only [Set.mem_preimage, Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq,
            S0, S1]
          by_cases h0 : p.1 (.inl ()) = 0
          · have hne : (0 : K) ≠ -1 := fun h ↦ one_ne_zero (neg_eq_zero.mp h.symm); simp [h0, hne]
          · simp [p.2.1.resolve_left h0]
        rw [hpre]
        exact (hS0_op.inter (hU.1.preimage hproj)).union (hS1_op.inter (hU.2.preimage hproj))
      continuous_invFun := continuous_sum_dom.mpr
        ⟨((continuous_wtOneBranchEmbed K n 0).comp continuous_subtype_val).subtype_mk _,
         ((continuous_wtOneBranchEmbed K n (-1)).comp continuous_subtype_val).subtype_mk _⟩ }

/-- Affine Zariski homeomorphism from `wtOneMatrixCoordSet K n` to the topological disjoint
union of two copies of `idempotentMatrixCoordSet K n`. -/
def wtOneMatrixCoordHomeomorphSum (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    @Homeomorph (wtOneMatrixCoordSet K n)
      (idempotentMatrixCoordSet K n ⊕ idempotentMatrixCoordSet K n)
      (@instTopologicalSpaceSubtype _ _
        (AlgebraicGeometry.affineZariskiTopology K ((Unit ⊕ Fin n) × (Unit ⊕ Fin n))))
      (@instTopologicalSpaceSum _ _
        (@instTopologicalSpaceSubtype _ _
          (AlgebraicGeometry.affineZariskiTopology K (Fin n × Fin n)))
        (@instTopologicalSpaceSubtype _ _
          (AlgebraicGeometry.affineZariskiTopology K (Fin n × Fin n)))) := by
  let _ := AlgebraicGeometry.affineZariskiTopology K ((Unit ⊕ Fin n) × (Unit ⊕ Fin n))
  let _ := AlgebraicGeometry.affineZariskiTopology K (Unit ⊕ (Fin n × Fin n))
  let _ := AlgebraicGeometry.affineZariskiTopology K (Fin n × Fin n)
  exact (wtOneMatrixCoordHomeomorph K n).trans (wtOneDisjointIdempotentHomeomorphSum K n)
end AffineZariskiVariety

section WeightOneWitnesses

/-- The rank-one non-scalar idempotent $2 \times 2$ matrix $E_{0,0}$. -/
def wtOneSampleIdempotentMatrix (K : Type*) [CommRing K] : IdempotentMatrix K 2 :=
  ⟨Matrix.single (0 : Fin 2) 0 (1 : K), by rw [pow_two, Matrix.single_mul_single_same, mul_one]⟩

/-- Over a nontrivial commutative ring, `wtOneSampleIdempotentMatrix K` is neither $0$ nor $1$. -/
theorem wtOneSampleIdempotentMatrix_ne_zero_ne_one (K : Type*) [CommRing K] [Nontrivial K] :
    (wtOneSampleIdempotentMatrix K : Matrix (Fin 2) (Fin 2) K) ≠ 0 ∧
      (wtOneSampleIdempotentMatrix K : Matrix (Fin 2) (Fin 2) K) ≠ 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h00 := congr_fun₂ h 0 0; simp [wtOneSampleIdempotentMatrix] at h00
  · have h11 := congr_fun₂ h 1 1; simp [wtOneSampleIdempotentMatrix] at h11

/-- Endomorphism of `linPart K 2` corresponding to $E_{0,0}$. -/
def wtOneSampleIdempotentEnd (K : Type*) [CommRing K] : Module.End K (linPart K 2) :=
  (idempotentMatrixEquivEnd K 2 (wtOneSampleIdempotentMatrix K)).1

/-- `wtOneSampleIdempotentEnd K` is idempotent. -/
theorem wtOneSampleIdempotentEnd_sq (K : Type*) [CommRing K] :
    wtOneSampleIdempotentEnd K ^ 2 = wtOneSampleIdempotentEnd K :=
  (idempotentMatrixEquivEnd K 2 (wtOneSampleIdempotentMatrix K)).2

/-- Action of `wtOneSampleIdempotentEnd K` on the first basis vector `barXBasis K 2 0`. -/
@[simp, grind =] theorem wtOneSampleIdempotentEnd_barXBasis_zero (K : Type*) [CommRing K] :
    wtOneSampleIdempotentEnd K (barXBasis K 2 0) = barXBasis K 2 0 := by
  rw [wtOneSampleIdempotentEnd, coe_idempotentMatrixEquivEnd_apply, Matrix.toLinAlgEquiv_self,
    Fin.sum_univ_two]; simp [wtOneSampleIdempotentMatrix]

/-- Action of `wtOneSampleIdempotentEnd K` on the second basis vector `barXBasis K 2 1`. -/
@[simp, grind =] theorem wtOneSampleIdempotentEnd_barXBasis_one (K : Type*) [CommRing K] :
    wtOneSampleIdempotentEnd K (barXBasis K 2 1) = 0 := by
  rw [wtOneSampleIdempotentEnd, coe_idempotentMatrixEquivEnd_apply, Matrix.toLinAlgEquiv_self,
    Fin.sum_univ_two]; simp [wtOneSampleIdempotentMatrix]

/-- Sample weight-one Rota–Baxter operator on `TruncPolyAlg K 2` in the $\alpha = 0$ branch. -/
def wtOneAlphaZeroSampleOp (K : Type*) [CommRing K] : Module.End K (TruncPolyAlg K 2) :=
  wtOneOp (0 : K) (wtOneSampleIdempotentEnd K)

/-- Sample weight-one Rota–Baxter operator on `TruncPolyAlg K 2` in the $\alpha = -1$ branch. -/
def wtOneAlphaNegOneSampleOp (K : Type*) [CommRing K] : Module.End K (TruncPolyAlg K 2) :=
  wtOneOp (-1 : K) (wtOneSampleIdempotentEnd K)

/-- Action of `wtOneAlphaZeroSampleOp K` on `1`. -/
@[simp, grind =] theorem wtOneAlphaZeroSampleOp_one (K : Type*) [CommRing K] :
    wtOneAlphaZeroSampleOp K 1 = 0 := by simp [wtOneAlphaZeroSampleOp]

/-- Action of `wtOneAlphaZeroSampleOp K` on `barX K 2 0`. -/
@[simp, grind =] theorem wtOneAlphaZeroSampleOp_barX_zero (K : Type*) [CommRing K] :
    wtOneAlphaZeroSampleOp K (barX K 2 0) = -barX K 2 0 := by
  rw [← coe_barXBasis_apply, wtOneAlphaZeroSampleOp, wtOneOp_coe_linPart,
    wtOneSampleIdempotentEnd_barXBasis_zero, coe_barXBasis_apply]

/-- Action of `wtOneAlphaZeroSampleOp K` on `barX K 2 1`. -/
@[simp, grind =] theorem wtOneAlphaZeroSampleOp_barX_one (K : Type*) [CommRing K] :
    wtOneAlphaZeroSampleOp K (barX K 2 1) = 0 := by
  rw [← coe_barXBasis_apply, wtOneAlphaZeroSampleOp, wtOneOp_coe_linPart,
    wtOneSampleIdempotentEnd_barXBasis_one, Submodule.coe_zero, neg_zero]

/-- Action of `wtOneAlphaNegOneSampleOp K` on `1`. -/
@[simp, grind =] theorem wtOneAlphaNegOneSampleOp_one (K : Type*) [CommRing K] :
    wtOneAlphaNegOneSampleOp K 1 = -1 := by simp [wtOneAlphaNegOneSampleOp]

/-- Action of `wtOneAlphaNegOneSampleOp K` on `barX K 2 0`. -/
@[simp, grind =] theorem wtOneAlphaNegOneSampleOp_barX_zero (K : Type*) [CommRing K] :
    wtOneAlphaNegOneSampleOp K (barX K 2 0) = -barX K 2 0 := by
  rw [← coe_barXBasis_apply, wtOneAlphaNegOneSampleOp, wtOneOp_coe_linPart,
    wtOneSampleIdempotentEnd_barXBasis_zero, coe_barXBasis_apply]

/-- Action of `wtOneAlphaNegOneSampleOp K` on `barX K 2 1`. -/
@[simp, grind =] theorem wtOneAlphaNegOneSampleOp_barX_one (K : Type*) [CommRing K] :
    wtOneAlphaNegOneSampleOp K (barX K 2 1) = 0 := by
  rw [← coe_barXBasis_apply, wtOneAlphaNegOneSampleOp, wtOneOp_coe_linPart,
    wtOneSampleIdempotentEnd_barXBasis_one, Submodule.coe_zero, neg_zero]

/-- `wtOneAlphaZeroSampleOp K` is a weight-one Rota–Baxter operator on `TruncPolyAlg K 2`. -/
theorem isRotaBaxterOperator_one_wtOneAlphaZeroSampleOp (K : Type*) [CommRing K] :
    IsRotaBaxterOperator (1 : K) (wtOneAlphaZeroSampleOp K) :=
  isRotaBaxterOperator_one_wtOneOp (Or.inl rfl) (wtOneSampleIdempotentEnd_sq K)

/-- `wtOneAlphaNegOneSampleOp K` is a weight-one Rota–Baxter operator on `TruncPolyAlg K 2`. -/
theorem isRotaBaxterOperator_one_wtOneAlphaNegOneSampleOp (K : Type*) [CommRing K] :
    IsRotaBaxterOperator (1 : K) (wtOneAlphaNegOneSampleOp K) :=
  isRotaBaxterOperator_one_wtOneOp (Or.inr rfl) (wtOneSampleIdempotentEnd_sq K)

private theorem toCoord_mem_wtOneMatrixCoordSet {K : Type*} [CommRing K] {n : ℕ}
    {P : Module.End K (TruncPolyAlg K n)} (hP : IsRotaBaxterOperator (1 : K) P) :
    (fun ij ↦ LinearMap.toMatrix (stdBasis K n) (stdBasis K n) P ij.1 ij.2) ∈
      wtOneMatrixCoordSet K n := by
  rw [mem_wtOneMatrixCoordSet_iff]
  have hmat : (Matrix.of fun i j ↦ LinearMap.toMatrix (stdBasis K n) (stdBasis K n) P i j) =
      LinearMap.toMatrix (stdBasis K n) (stdBasis K n) P := rfl
  rwa [hmat, Matrix.toLin_toMatrix]

/-- Over a characteristic-zero field, `wtOneAlphaZeroSampleOp K` is distinct from $0$ and
$-\mathrm{id}$, and lies strictly in the $\alpha = 0$ component. -/
theorem wtOneAlphaZeroSampleOp_witness (K : Type*) [Field K] [CharZero K] :
    IsRotaBaxterOperator (1 : K) (wtOneAlphaZeroSampleOp K) ∧
      wtOneAlphaZeroSampleOp K ≠ 0 ∧ wtOneAlphaZeroSampleOp K ≠ -LinearMap.id ∧
      (fun ij ↦ LinearMap.toMatrix (stdBasis K 2) (stdBasis K 2)
        (wtOneAlphaZeroSampleOp K) ij.1 ij.2) ∈ wtOneZeroBranchCoordSet K 2 ∧
      (fun ij ↦ LinearMap.toMatrix (stdBasis K 2) (stdBasis K 2)
        (wtOneAlphaZeroSampleOp K) ij.1 ij.2) ∉ wtOneNegOneBranchCoordSet K 2 := by
  have hrb := isRotaBaxterOperator_one_wtOneAlphaZeroSampleOp K
  have hne0 : wtOneAlphaZeroSampleOp K ≠ 0 := fun h ↦ by
    have h0 := congr_arg (fun x ↦ linCoord x 0) (LinearMap.congr_fun h (barX K 2 0)); simp at h0
  have hne_id : wtOneAlphaZeroSampleOp K ≠ -LinearMap.id := fun h ↦ by
    have h1 := congr_arg scalarPart (LinearMap.congr_fun h 1)
    simp only [wtOneAlphaZeroSampleOp_one, scalarPart_zero, LinearMap.neg_apply,
      LinearMap.id_apply, map_neg, scalarPart_one] at h1
    exact one_ne_zero (neg_eq_zero.mp h1.symm)
  have hb0 : _ ∈ wtOneZeroBranchCoordSet K 2 :=
    ⟨toCoord_mem_wtOneMatrixCoordSet hrb, by simp [LinearMap.toMatrix_apply]⟩
  exact ⟨hrb, hne0, hne_id, hb0,
    Set.disjoint_left.mp (disjoint_wtOneZeroBranchCoordSet_wtOneNegOneBranchCoordSet K 2) hb0⟩

/-- Over a characteristic-zero field, `wtOneAlphaNegOneSampleOp K` is distinct from $0$ and
$-\mathrm{id}$, and lies strictly in the $\alpha = -1$ component. -/
theorem wtOneAlphaNegOneSampleOp_witness (K : Type*) [Field K] [CharZero K] :
    IsRotaBaxterOperator (1 : K) (wtOneAlphaNegOneSampleOp K) ∧
      wtOneAlphaNegOneSampleOp K ≠ 0 ∧ wtOneAlphaNegOneSampleOp K ≠ -LinearMap.id ∧
      (fun ij ↦ LinearMap.toMatrix (stdBasis K 2) (stdBasis K 2)
        (wtOneAlphaNegOneSampleOp K) ij.1 ij.2) ∈ wtOneNegOneBranchCoordSet K 2 ∧
      (fun ij ↦ LinearMap.toMatrix (stdBasis K 2) (stdBasis K 2)
        (wtOneAlphaNegOneSampleOp K) ij.1 ij.2) ∉ wtOneZeroBranchCoordSet K 2 := by
  have hrb := isRotaBaxterOperator_one_wtOneAlphaNegOneSampleOp K
  have hne0 : wtOneAlphaNegOneSampleOp K ≠ 0 := fun h ↦ by
    have h1 := congr_arg scalarPart (LinearMap.congr_fun h 1)
    simp only [wtOneAlphaNegOneSampleOp_one, map_neg, scalarPart_one, LinearMap.zero_apply,
      scalarPart_zero] at h1
    exact one_ne_zero (neg_eq_zero.mp h1)
  have hne_id : wtOneAlphaNegOneSampleOp K ≠ -LinearMap.id := fun h ↦ by
    have h2 := congr_arg (fun x ↦ linCoord x 1) (LinearMap.congr_fun h (barX K 2 1)); simp at h2
  have hb1 : _ ∈ wtOneNegOneBranchCoordSet K 2 :=
    ⟨toCoord_mem_wtOneMatrixCoordSet hrb, by simp [LinearMap.toMatrix_apply]⟩
  exact ⟨hrb, hne0, hne_id, hb1,
    Set.disjoint_right.mp (disjoint_wtOneZeroBranchCoordSet_wtOneNegOneBranchCoordSet K 2) hb1⟩
end WeightOneWitnesses

end
end Papers.arxiv_2605_15670
