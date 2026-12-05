module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Masaaki Homma and Seon Jeong Kim, "Rational points and inflexions on Hermitian-relative curves",
arXiv:2610.09672 (v1), https://arxiv.org/abs/2610.09672. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Data.List.TFAE
public import Papers.arxiv_2610_09672.FrobeniusLinearEq
public import Papers.arxiv_2610_09672.HermitianRelativeCurve

/-!
# Classification of One-Point Hermitian-Relative Curves

This module formalizes the existence, projective normal form, and projective uniqueness of
Hermitian-relative curves possessing a single `𝔽_q`-rational point over a finite field `F` of
square cardinality `q` (`IsSquare (Fintype.card F)`), following `arXiv:2610.09672v1` under
standard Lean axioms:

1. **Canonical one-point model `C_{A_η}`**:
   For `η : F`, `onePointMatrix η` represents `!![1, 0, 0; 0, η, 1; 0, 1, 0]`, defining
   `x ^ (√q + 1) + η y ^ (√q + 1) + y ^ √q z + y z ^ √q = 0`. When `η ∉ halfSubfield hq`, its
   unique `𝔽_q`-rational point is `[0 : 0 : 1]`, which is an `𝔽_q`-rational inflexion, giving
   `curveType (onePointMatrix η) = (1, 1)`.
2. **Vanishing-trace claim for quadratic Frobenius shifts**:
   If `Algebra.trace (halfSubfield hq) F (ρ ^ √q * (x₀ ^ (√q + 1) + b₂₁ * x₀ + b₂₂)) ≠ 0` for
   all `x₀ : F`, then `ρ + ρ ^ √q = 0`.
3. **Complete classification and projective uniqueness of one-point curves**:
   For `A : GL(3, F)`, the conditions `ratPointCount A = 1`, `curveType A = (1, 1)`, and
   `∃ η ∉ halfSubfield hq, AreProjectivelyEquivalentCurve A (onePointMatrix η)` are equivalent,
   and any two curves satisfying them are projectively equivalent over `F`.

## Main declarations

* `onePointRawMatrix`, `det_onePointRawMatrix`, `onePointMatrix`, `val_onePointMatrix`,
  `aeval_curvePoly_onePointMatrix`, `curveRatPoints_onePointMatrix_eq_singleton`,
  `ratPointCount_onePointMatrix`, `isRatInflexion_mk_coord2_onePointMatrix`,
  `ratInflexionCount_onePointMatrix`, `curveType_onePointMatrix`,
  `exists_onePointMatrix_curveType_eq_one_one`
* `mul_coe_trace_pow_sqrtCard_quadratic`, `rho_add_pow_sqrtCard_eq_zero`,
  `trace_eq_zero_of_forall_trace_mul_ne_zero`
* `ratPointCount_eq_one_iff_curveType_eq_one_one`,
  `curveType_eq_one_one_iff_areProjectivelyEquivalentCurve_onePointMatrix`,
  `ratPointCount_eq_one_iff_areProjectivelyEquivalentCurve_onePointMatrix`,
  `ratPointCount_eq_one_tfae`, `areProjectivelyEquivalentCurve_onePointMatrix`,
  `areProjectivelyEquivalentCurve_of_ratPointCount_eq_one`,
  `areProjectivelyEquivalentCurve_of_curveType_eq_one_one`

## Source correspondence

* `Hom-Kim-arXiv.tex` (`arXiv:2610.09672v1`, lines 221--325):
  * Theorem (`\label{1pt}`, `\eqref{eq1pt}`):
    `onePointMatrix`, `curveType_onePointMatrix`, `exists_onePointMatrix_curveType_eq_one_one`,
    `ratPointCount_eq_one_iff_curveType_eq_one_one`,
    `curveType_eq_one_one_iff_areProjectivelyEquivalentCurve_onePointMatrix`,
    `ratPointCount_eq_one_iff_areProjectivelyEquivalentCurve_onePointMatrix`,
    `ratPointCount_eq_one_tfae`, `areProjectivelyEquivalentCurve_onePointMatrix`,
    `areProjectivelyEquivalentCurve_of_ratPointCount_eq_one`.
  * Claim (`\label{trne0}`, `\eqref{rhoTr}`):
    `mul_coe_trace_pow_sqrtCard_quadratic`, `rho_add_pow_sqrtCard_eq_zero`,
    `trace_eq_zero_of_forall_trace_mul_ne_zero`.
-/

public section

open scoped Polynomial Matrix LinearAlgebra.Projectivization
open Matrix (GeneralLinearGroup)

namespace Papers.arxiv_2610_09672

/-! ### 1. Canonical One-Point Model `C_{A_η}` -/

section OnePointModel

variable {F : Type*} [Field F]

/-- The `3 × 3` matrix `!![1, 0, 0; 0, η, 1; 0, 1, 0]` defining the canonical one-point model. -/
def onePointRawMatrix (η : F) : Matrix (Fin 3) (Fin 3) F :=
  !![1, 0, 0; 0, η, 1; 0, 1, 0]

/-- Definitional unfolding of `onePointRawMatrix`. -/
theorem onePointRawMatrix_def (η : F) :
    onePointRawMatrix η = !![1, 0, 0; 0, η, 1; 0, 1, 0] := by rfl

/-- The determinant of `onePointRawMatrix η` is `-1`. -/
@[simp, grind =]
theorem det_onePointRawMatrix (η : F) : (onePointRawMatrix η).det = -1 := by
  rw [onePointRawMatrix_def, Matrix.det_fin_three]; simp

/-- The invertible matrix `A_η ∈ GL(3, F)` with underlying matrix `onePointRawMatrix η`. -/
noncomputable def onePointMatrix (η : F) : GeneralLinearGroup (Fin 3) F :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (onePointRawMatrix η)
    (by rw [det_onePointRawMatrix]; exact neg_ne_zero.mpr one_ne_zero)

/-- Definitional unfolding of `onePointMatrix`. -/
theorem onePointMatrix_def (η : F) :
    onePointMatrix η =
      Matrix.GeneralLinearGroup.mkOfDetNeZero (onePointRawMatrix η)
        (by rw [det_onePointRawMatrix]; exact neg_ne_zero.mpr one_ne_zero) := by rfl

/-- Underlying `3 × 3` matrix of `onePointMatrix η`. -/
@[simp, grind =]
theorem val_onePointMatrix (η : F) : (onePointMatrix η).1 = onePointRawMatrix η := by rfl

variable [Fintype F]

private lemma sqrtCard_ne_zero' (hq : IsSquare (Fintype.card F)) : sqrtCard F ≠ 0 := by
  have := two_le_sqrtCard hq; omega

/-- Evaluation of `curvePoly (onePointMatrix η).1` in any `F`-algebra `R`, yielding
`v₀ ^ (√q + 1) + η v₁ ^ (√q + 1) + v₁ ^ √q v₂ + v₂ ^ √q v₁`. -/
theorem aeval_curvePoly_onePointMatrix {R : Type*} [CommSemiring R] [Algebra F R]
    (η : F) (v : Fin 3 → R) :
    MvPolynomial.aeval v (curvePoly (onePointMatrix η).1) =
      v 0 ^ (sqrtCard F + 1) + algebraMap F R η * v 1 ^ (sqrtCard F + 1) +
        v 1 ^ sqrtCard F * v 2 + v 2 ^ sqrtCard F * v 1 := by
  rw [aeval_curvePoly, val_onePointMatrix, onePointRawMatrix_def,
    Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_fin_one, Matrix.empty_val',
    Matrix.head_cons, Matrix.tail_cons, pow_succ]
  dsimp only [Matrix.vecHead]
  simp only [map_one, map_zero]
  ring

/-- Evaluation of `curvePoly (onePointMatrix η).1` on `v : Fin 3 → F`. -/
theorem eval_curvePoly_onePointMatrix (η : F) (v : Fin 3 → F) :
    MvPolynomial.eval v (curvePoly (onePointMatrix η).1) =
      v 0 ^ (sqrtCard F + 1) + η * v 1 ^ (sqrtCard F + 1) +
        v 1 ^ sqrtCard F * v 2 + v 2 ^ sqrtCard F * v 1 := by
  simpa using aeval_curvePoly_onePointMatrix (R := F) η v

/-- The point `[0 : 0 : 1]` lies on `C_{A_η}(𝔽_q)` for every `η : F`. -/
theorem mk_coord2_mem_curveRatPoints_onePointMatrix (hq : IsSquare (Fintype.card F)) (η : F) :
    Projectivization.mk F ![0, 0, 1] (by simp) ∈ curveRatPoints (onePointMatrix η) := by
  rw [mem_curveRatPoints_mk_iff, eval_curvePoly_onePointMatrix]
  simp [zero_pow (sqrtCard_ne_zero' hq)]

/-- The point `[0 : 0 : 1]` is an `𝔽_q`-rational inflexion of `C_{A_η}` for every `η : F`. -/
theorem isRatInflexion_mk_coord2_onePointMatrix (hq : IsSquare (Fintype.card F)) (η : F) :
    IsRatInflexion (onePointMatrix η) (Projectivization.mk F ![0, 0, 1] (by simp)) := by
  have hu : (![0, 0, 1] : Fin 3 → F) ≠ 0 := by simp
  rw [isRatInflexion_iff, isInflexion_iff_forall_tangentCovec_dotProduct_eq_zero F hq
    (onePointMatrix η) hu, ← curveRatPoints_def]
  refine ⟨mk_coord2_mem_curveRatPoints_onePointMatrix hq η, fun w htan ↦ ?_⟩
  have hw1 : w 1 = 0 := by
    simpa [tangentCovec_apply, dotProduct, Fin.sum_univ_three, onePointRawMatrix_def,
      zero_pow (sqrtCard_ne_zero' hq)] using htan
  simp [tangentCovec_apply, dotProduct, Fin.sum_univ_three, onePointRawMatrix_def, hw1,
    zero_pow (sqrtCard_ne_zero' hq)]

/-- When `η ∉ halfSubfield hq`, the curve `C_{A_η}` has `[0 : 0 : 1]` as its unique
`𝔽_q`-rational point. -/
theorem curveRatPoints_onePointMatrix_eq_singleton (hq : IsSquare (Fintype.card F)) {η : F}
    (hη : η ∉ halfSubfield hq) :
    curveRatPoints (onePointMatrix η) = {Projectivization.mk F ![0, 0, 1] (by simp)} := by
  ext P
  refine ⟨fun hP ↦ ?_, fun hP ↦ by
    rw [Set.mem_singleton_iff.mp hP]; exact mk_coord2_mem_curveRatPoints_onePointMatrix hq η⟩
  induction P using Projectivization.ind with | h v hv =>
  rw [mem_curveRatPoints_mk_iff, eval_curvePoly_onePointMatrix] at hP
  let aVal : F := v 0 ^ (sqrtCard F + 1) + (v 1 ^ sqrtCard F * v 2 + v 2 ^ sqrtCard F * v 1)
  have ha_mem : aVal ∈ halfSubfield hq := by
    refine Subfield.add_mem _ (pow_sqrtCard_add_one_mem_halfSubfield hq (v 0)) ?_
    have htr : v 1 ^ sqrtCard F * v 2 + v 2 ^ sqrtCard F * v 1 =
        (v 1 ^ sqrtCard F * v 2) + (v 1 ^ sqrtCard F * v 2) ^ sqrtCard F := by
      rw [mul_pow, pow_sqrtCard_pow_sqrtCard hq]; ring
    rw [htr]; exact add_pow_sqrtCard_mem_halfSubfield hq (v 1 ^ sqrtCard F * v 2)
  have hb_mem : v 1 ^ (sqrtCard F + 1) ∈ halfSubfield hq :=
    pow_sqrtCard_add_one_mem_halfSubfield hq (v 1)
  have hlin : ((⟨aVal, ha_mem⟩ : halfSubfield hq) : F) +
      ((⟨v 1 ^ (sqrtCard F + 1), hb_mem⟩ : halfSubfield hq) : F) * η = 0 := by
    change aVal + v 1 ^ (sqrtCard F + 1) * η = 0; dsimp [aVal]; linear_combination hP
  obtain ⟨ha0, hb0⟩ := (add_mul_eq_zero_iff_of_notMem_halfSubfield hq hη _ _).mp hlin
  have hv1 : v 1 = 0 := (pow_eq_zero_iff (Nat.succ_ne_zero _)).mp (congrArg Subtype.val hb0)
  have hv0_pow : v 0 ^ (sqrtCard F + 1) = 0 := by
    have ha0' : aVal = 0 := congrArg Subtype.val ha0
    simpa [aVal, hv1, zero_pow (sqrtCard_ne_zero' hq)] using ha0'
  have hv0 : v 0 = 0 := (pow_eq_zero_iff (Nat.succ_ne_zero _)).mp hv0_pow
  rw [Set.mem_singleton_iff]
  refine (Projectivization.mk_eq_mk_iff' F v ![0, 0, 1] hv (by simp)).mpr ⟨v 2, ?_⟩
  ext i; fin_cases i <;> simp [hv0, hv1]

/-- When `η ∉ halfSubfield hq`, `C_{A_η}` has `1` `𝔽_q`-rational point. -/
theorem ratPointCount_onePointMatrix (hq : IsSquare (Fintype.card F)) {η : F}
    (hη : η ∉ halfSubfield hq) : ratPointCount (onePointMatrix η) = 1 := by
  rw [ratPointCount_def, curveRatPoints_onePointMatrix_eq_singleton hq hη, Set.ncard_singleton]

/-- When `η ∉ halfSubfield hq`, the set of `𝔽_q`-rational inflexions of `C_{A_η}` is
`{[0 : 0 : 1]}`. -/
theorem ratInflexionPoints_onePointMatrix_eq_singleton (hq : IsSquare (Fintype.card F)) {η : F}
    (hη : η ∉ halfSubfield hq) :
    ratInflexionPoints (onePointMatrix η) = {Projectivization.mk F ![0, 0, 1] (by simp)} := by
  apply Set.Subset.antisymm
  · rw [← curveRatPoints_onePointMatrix_eq_singleton hq hη]
    exact ratInflexionPoints_subset_curveRatPoints (onePointMatrix η)
  · rw [Set.singleton_subset_iff, mem_ratInflexionPoints_iff]
    exact isRatInflexion_mk_coord2_onePointMatrix hq η

/-- When `η ∉ halfSubfield hq`, `C_{A_η}` has `1` `𝔽_q`-rational inflexion. -/
theorem ratInflexionCount_onePointMatrix (hq : IsSquare (Fintype.card F)) {η : F}
    (hη : η ∉ halfSubfield hq) : ratInflexionCount (onePointMatrix η) = 1 := by
  rw [ratInflexionCount_def, ratInflexionPoints_onePointMatrix_eq_singleton hq hη,
    Set.ncard_singleton]

/-- When `η ∉ halfSubfield hq`, the curve `C_{A_η}` is of type `(1, 1)`. -/
theorem curveType_onePointMatrix (hq : IsSquare (Fintype.card F)) {η : F}
    (hη : η ∉ halfSubfield hq) : curveType (onePointMatrix η) = (1, 1) := by
  rw [curveType_def, ratPointCount_onePointMatrix hq hη, ratInflexionCount_onePointMatrix hq hη]

/-- Over every finite field `F` of square cardinality, there exists a Hermitian-relative curve
`A ∈ GL(3, F)` of type `(1, 1)`. -/
theorem exists_onePointMatrix_curveType_eq_one_one (hq : IsSquare (Fintype.card F)) :
    ∃ A : GeneralLinearGroup (Fin 3) F, curveType A = (1, 1) := by
  obtain ⟨η, hη⟩ := exists_notMem_halfSubfield hq
  exact ⟨onePointMatrix η, curveType_onePointMatrix hq hη⟩

/-- When `η ∉ halfSubfield hq`, `C_{A_η}` is not a Hermitian curve. -/
theorem not_isHermitianCurve_onePointMatrix (hq : IsSquare (Fintype.card F)) {η : F}
    (hη : η ∉ halfSubfield hq) : ¬ IsHermitianCurve hq (onePointMatrix η) := by
  rw [isHermitianCurve_iff]; rintro ⟨c, hc⟩
  rw [Matrix.isSigmaHermitian_iff] at hc
  have h00 : (c : F) ^ sqrtCard F = (c : F) := by
    simpa [Matrix.sigmaConjTranspose_apply, val_onePointMatrix, onePointRawMatrix_def] using
      congrFun (congrFun hc 0) 0
  have h11 : ((c : F) * η) ^ sqrtCard F = (c : F) * η := by
    simpa [Matrix.sigmaConjTranspose_apply, val_onePointMatrix, onePointRawMatrix_def] using
      congrFun (congrFun hc 1) 1
  rw [mul_pow, h00] at h11
  exact hη ((mem_halfSubfield_iff hq).mpr (mul_left_cancel₀ c.ne_zero h11))

end OnePointModel

/-! ### 2. Vanishing-Trace Claim for Quadratic Frobenius Shifts -/

section VanishingTraceClaim

variable {F : Type*} [Field F] [Fintype F]

/-- Characteristic-independent norm-completion identity for
`(ρ + ρ ^ √q) * Tr(ρ ^ √q * (x₀ ^ (√q + 1) + b₂₁ * x₀ + b₂₂))`. -/
theorem mul_coe_trace_pow_sqrtCard_quadratic (hq : IsSquare (Fintype.card F))
    (b₂₁ b₂₂ ρ x₀ : F) :
    (ρ + ρ ^ sqrtCard F) *
        (Algebra.trace (halfSubfield hq) F
          (ρ ^ sqrtCard F * (x₀ ^ (sqrtCard F + 1) + b₂₁ * x₀ + b₂₂)) : F) =
      ((ρ + ρ ^ sqrtCard F) * x₀ + ρ * b₂₁ ^ sqrtCard F) ^ (sqrtCard F + 1) -
        ((ρ * b₂₁ ^ sqrtCard F) ^ (sqrtCard F + 1) -
          (ρ + ρ ^ sqrtCard F) * (ρ * b₂₂ ^ sqrtCard F + ρ ^ sqrtCard F * b₂₂)) := by
  let t : F := ρ + ρ ^ sqrtCard F
  let u : F := ρ * b₂₁ ^ sqrtCard F
  have ht : t ^ sqrtCard F = t :=
    (mem_halfSubfield_iff hq).mp (add_pow_sqrtCard_mem_halfSubfield hq ρ)
  have hx₀ : (x₀ ^ (sqrtCard F + 1)) ^ sqrtCard F = x₀ ^ (sqrtCard F + 1) :=
    (mem_halfSubfield_iff hq).mp (pow_sqrtCard_add_one_mem_halfSubfield hq x₀)
  have hu : u ^ sqrtCard F = ρ ^ sqrtCard F * b₂₁ := by
    dsimp [u]; rw [mul_pow, pow_sqrtCard_pow_sqrtCard hq]
  have htr : (Algebra.trace (halfSubfield hq) F
      (ρ ^ sqrtCard F * (x₀ ^ (sqrtCard F + 1) + b₂₁ * x₀ + b₂₂)) : F) =
      t * x₀ ^ (sqrtCard F + 1) + u * x₀ ^ sqrtCard F + u ^ sqrtCard F * x₀ +
        (ρ * b₂₂ ^ sqrtCard F + ρ ^ sqrtCard F * b₂₂) := by
    rw [coe_trace_halfSubfield hq, mul_pow, pow_sqrtCard_pow_sqrtCard hq,
      add_pow_sqrtCard hq, add_pow_sqrtCard hq, hx₀, mul_pow, hu]
    dsimp [t, u]; ring
  have hnorm : (t * x₀ + u) ^ (sqrtCard F + 1) =
      t * (t * x₀ ^ (sqrtCard F + 1) + u * x₀ ^ sqrtCard F + u ^ sqrtCard F * x₀) +
        u ^ (sqrtCard F + 1) := by
    rw [pow_succ, add_pow_sqrtCard hq, mul_pow, ht, pow_succ, pow_succ]; ring
  change t * (Algebra.trace (halfSubfield hq) F
      (ρ ^ sqrtCard F * (x₀ ^ (sqrtCard F + 1) + b₂₁ * x₀ + b₂₂)) : F) =
    (t * x₀ + u) ^ (sqrtCard F + 1) -
      (u ^ (sqrtCard F + 1) - t * (ρ * b₂₂ ^ sqrtCard F + ρ ^ sqrtCard F * b₂₂))
  rw [htr, hnorm]; ring

/-- If `Algebra.trace (halfSubfield hq) F (ρ ^ √q * (x₀ ^ (√q + 1) + b₂₁ * x₀ + b₂₂)) ≠ 0`
for all `x₀ : F`, then `ρ + ρ ^ √q = 0`. -/
theorem rho_add_pow_sqrtCard_eq_zero (hq : IsSquare (Fintype.card F)) {b₂₁ b₂₂ ρ : F}
    (htr : ∀ x₀ : F,
      Algebra.trace (halfSubfield hq) F
        (ρ ^ sqrtCard F * (x₀ ^ (sqrtCard F + 1) + b₂₁ * x₀ + b₂₂)) ≠ 0) :
    ρ + ρ ^ sqrtCard F = 0 := by
  by_contra ht
  let t : F := ρ + ρ ^ sqrtCard F
  let u : F := ρ * b₂₁ ^ sqrtCard F
  let c : F := u ^ (sqrtCard F + 1) - t * (ρ * b₂₂ ^ sqrtCard F + ρ ^ sqrtCard F * b₂₂)
  have hc_mem : c ∈ halfSubfield hq := by
    refine Subfield.sub_mem _ (pow_sqrtCard_add_one_mem_halfSubfield hq u)
      (Subfield.mul_mem _ (add_pow_sqrtCard_mem_halfSubfield hq ρ) ?_)
    have htr_b : ρ * b₂₂ ^ sqrtCard F + ρ ^ sqrtCard F * b₂₂ =
        (ρ * b₂₂ ^ sqrtCard F) + (ρ * b₂₂ ^ sqrtCard F) ^ sqrtCard F := by
      rw [mul_pow, pow_sqrtCard_pow_sqrtCard hq]
    rw [htr_b]; exact add_pow_sqrtCard_mem_halfSubfield hq (ρ * b₂₂ ^ sqrtCard F)
  obtain ⟨ζ, hζ⟩ := exists_pow_sqrtCard_add_one_eq_of_mem_halfSubfield hq hc_mem
  let x₀ : F := (ζ - u) / t
  have hx₀ : t * x₀ + u = ζ := by
    dsimp [x₀]
    have hmul : t * ((ζ - u) / t) = ζ - u := mul_div_cancel₀ _ ht
    linear_combination hmul
  have hprod : t * (Algebra.trace (halfSubfield hq) F
      (ρ ^ sqrtCard F * (x₀ ^ (sqrtCard F + 1) + b₂₁ * x₀ + b₂₂)) : F) = 0 := by
    have hid := mul_coe_trace_pow_sqrtCard_quadratic hq b₂₁ b₂₂ ρ x₀
    change t * _ = (t * x₀ + u) ^ (sqrtCard F + 1) - c at hid
    rw [hid, hx₀, hζ, sub_self]
  exact htr x₀ (Subtype.ext ((mul_eq_zero.mp hprod).resolve_left ht))

/-- Trace formulation of `rho_add_pow_sqrtCard_eq_zero`: if
`Algebra.trace (halfSubfield hq) F (ρ ^ √q * (x₀ ^ (√q + 1) + b₂₁ * x₀ + b₂₂)) ≠ 0` for all
`x₀ : F`, then `Algebra.trace (halfSubfield hq) F ρ = 0`. -/
theorem trace_eq_zero_of_forall_trace_mul_ne_zero (hq : IsSquare (Fintype.card F))
    {b₂₁ b₂₂ ρ : F}
    (htr : ∀ x₀ : F,
      Algebra.trace (halfSubfield hq) F
        (ρ ^ sqrtCard F * (x₀ ^ (sqrtCard F + 1) + b₂₁ * x₀ + b₂₂)) ≠ 0) :
    Algebra.trace (halfSubfield hq) F ρ = 0 :=
  (trace_halfSubfield_eq_zero_iff hq).mpr (rho_add_pow_sqrtCard_eq_zero hq htr)

end VanishingTraceClaim

/-! ### 3. Classification and Projective Uniqueness of One-Point Curves -/

section Classification

variable {F : Type*} [Field F]

private lemma exists_gl_col2_and_ortho_col0 {u ℓ : Fin 3 → F} (hu : u ≠ 0) (hℓ : ℓ ≠ 0)
    (hℓu : ℓ ⬝ᵥ u = 0) :
    ∃ T : GeneralLinearGroup (Fin 3) F,
      T.1 *ᵥ ![0, 0, 1] = u ∧ ℓ ⬝ᵥ (T.1 *ᵥ ![1, 0, 0]) = 0 := by
  have hsum : ℓ 0 * u 0 + ℓ 1 * u 1 + ℓ 2 * u 2 = 0 := by
    simpa [dotProduct, Fin.sum_univ_three] using hℓu
  have hℓ_or : ℓ 0 ≠ 0 ∨ ℓ 1 ≠ 0 ∨ ℓ 2 ≠ 0 := by
    by_contra! hall; exact hℓ (funext fun i ↦ by fin_cases i <;> simp [hall])
  rcases hℓ_or with hℓ0 | hℓ1 | hℓ2
  · by_cases hu2 : u 2 ≠ 0
    · let M : Matrix (Fin 3) (Fin 3) F := !![-ℓ 1, 1, u 0; ℓ 0, 0, u 1; 0, 0, u 2]
      have hdet : M.det ≠ 0 := by
        have heq : M.det = -(ℓ 0 * u 2) := by simp [M, Matrix.det_fin_three]
        rw [heq]; exact neg_ne_zero.mpr (mul_ne_zero hℓ0 hu2)
      refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero M hdet, ?_, ?_⟩
      · ext i; fin_cases i <;> simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      · simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_three, mul_comm]
    · push Not at hu2
      have hu1 : u 1 ≠ 0 := fun hu1 ↦ hu <| funext fun i ↦ by
        have hu0 : u 0 = 0 := mul_left_cancel₀ hℓ0
          (by linear_combination hsum - ℓ 1 * hu1 - ℓ 2 * hu2)
        fin_cases i <;> simp [hu0, hu1, hu2]
      let M : Matrix (Fin 3) (Fin 3) F := !![-ℓ 2, 1, u 0; 0, 0, u 1; ℓ 0, 0, 0]
      have hdet : M.det ≠ 0 := by
        have heq : M.det = ℓ 0 * u 1 := by simp [M, Matrix.det_fin_three, mul_comm]
        rw [heq]; exact mul_ne_zero hℓ0 hu1
      refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero M hdet, ?_, ?_⟩
      · ext i; fin_cases i <;> simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_three, hu2]
      · simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_three, mul_comm]
  · by_cases hu2 : u 2 ≠ 0
    · let M : Matrix (Fin 3) (Fin 3) F := !![ℓ 1, 0, u 0; -ℓ 0, 1, u 1; 0, 0, u 2]
      have hdet : M.det ≠ 0 := by
        have heq : M.det = ℓ 1 * u 2 := by simp [M, Matrix.det_fin_three]
        rw [heq]; exact mul_ne_zero hℓ1 hu2
      refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero M hdet, ?_, ?_⟩
      · ext i; fin_cases i <;> simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      · simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_three, mul_comm]
    · push Not at hu2
      have hu0 : u 0 ≠ 0 := fun hu0 ↦ hu <| funext fun i ↦ by
        have hu1 : u 1 = 0 := mul_left_cancel₀ hℓ1
          (by linear_combination hsum - ℓ 0 * hu0 - ℓ 2 * hu2)
        fin_cases i <;> simp [hu0, hu1, hu2]
      let M : Matrix (Fin 3) (Fin 3) F := !![0, 0, u 0; -ℓ 2, 1, u 1; ℓ 1, 0, 0]
      have hdet : M.det ≠ 0 := by
        have heq : M.det = -(ℓ 1 * u 0) := by simp [M, Matrix.det_fin_three, mul_comm]
        rw [heq]; exact neg_ne_zero.mpr (mul_ne_zero hℓ1 hu0)
      refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero M hdet, ?_, ?_⟩
      · ext i; fin_cases i <;> simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_three, hu2]
      · simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_three, mul_comm]
  · by_cases hu1 : u 1 ≠ 0
    · let M : Matrix (Fin 3) (Fin 3) F := !![ℓ 2, 0, u 0; 0, 0, u 1; -ℓ 0, 1, u 2]
      have hdet : M.det ≠ 0 := by
        have heq : M.det = -(ℓ 2 * u 1) := by simp [M, Matrix.det_fin_three]
        rw [heq]; exact neg_ne_zero.mpr (mul_ne_zero hℓ2 hu1)
      refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero M hdet, ?_, ?_⟩
      · ext i; fin_cases i <;> simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      · simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_three, mul_comm]
    · push Not at hu1
      have hu0 : u 0 ≠ 0 := fun hu0 ↦ hu <| funext fun i ↦ by
        have hu2 : u 2 = 0 := mul_left_cancel₀ hℓ2
          (by linear_combination hsum - ℓ 0 * hu0 - ℓ 1 * hu1)
        fin_cases i <;> simp [hu0, hu1, hu2]
      let M : Matrix (Fin 3) (Fin 3) F := !![0, 0, u 0; ℓ 2, 0, 0; -ℓ 1, 1, u 2]
      have hdet : M.det ≠ 0 := by
        have heq : M.det = ℓ 2 * u 0 := by simp [M, Matrix.det_fin_three, mul_comm]
        rw [heq]; exact mul_ne_zero hℓ2 hu0
      refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero M hdet, ?_, ?_⟩
      · ext i; fin_cases i <;> simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_three, hu1]
      · simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_three, mul_comm]

variable [Fintype F]

private lemma exists_reduced_matrix_of_isRatInflexion (hq : IsSquare (Fintype.card F))
    (A : GeneralLinearGroup (Fin 3) F) {P : ℙ F (Fin 3 → F)} (hP : IsRatInflexion A P) :
    ∃ b₂₁ b₂₂ b₂₃ : F, b₂₃ ≠ 0 ∧
      let M : Matrix (Fin 3) (Fin 3) F := !![1, 0, 0; b₂₁, b₂₂, b₂₃; 0, 1, 0]
      ∃ hdet : M.det ≠ 0,
        AreProjectivelyEquivalentCurve A (Matrix.GeneralLinearGroup.mkOfDetNeZero M hdet) := by
  induction P using Projectivization.ind with | h u hu =>
  have hu_curve : Projectivization.mk F u hu ∈ curveRatPoints A :=
    ratInflexionPoints_subset_curveRatPoints A (mem_ratInflexionPoints_iff.mpr hP)
  have hu0 : MvPolynomial.eval u (curvePoly A.1) = 0 :=
    (mem_curveRatPoints_mk_iff A hu).mp hu_curve
  let ℓ : Fin 3 → F := tangentCovec F A u
  have hℓ : ℓ ≠ 0 := tangentCovec_ne_zero F hq A hu
  have hℓu : ℓ ⬝ᵥ u = 0 := by rw [tangentCovec_dotProduct_self]; exact hu0
  obtain ⟨T₀, hT₀_u, hT₀_w⟩ := exists_gl_col2_and_ortho_col0 hu hℓ hℓu
  let B₀ : GeneralLinearGroup (Fin 3) F := mirrorMatrix hq T₀ * A * T₀
  have hInd₀ : InducesCurveEquiv T₀ B₀ A := by
    rw [inducesCurveEquiv_iff_eq_smul_sigmaCongruence hq]
    exact ⟨1, by simp [B₀, Units.val_mul, Matrix.sigmaCongruence_def]⟩
  have hEq₀ : AreProjectivelyEquivalentCurve A B₀ :=
    areProjectivelyEquivalentCurve_iff.mpr ⟨T₀, hInd₀⟩
  let u₀ : Fin 3 → F := ![0, 0, 1]
  let w₀ : Fin 3 → F := ![1, 0, 0]
  have hu₀ : u₀ ≠ 0 := by simp [u₀]
  have hw₀ : w₀ ≠ 0 := by simp [w₀]
  let P₀ : ℙ F (Fin 3 → F) := Projectivization.mk F u₀ hu₀
  let Q₀ : ℙ F (Fin 3 → F) := Projectivization.mk F w₀ hw₀
  have heP₀ : MvPolynomial.generalLinearProjectivizationEquiv F T₀ P₀ =
      Projectivization.mk F u hu := by
    rw [MvPolynomial.generalLinearProjectivizationEquiv_mk]; congr 1
  have hP₀_inf : IsRatInflexion B₀ P₀ := by
    rw [isRatInflexion_iff, ← hInd₀.isInflexion_iff F hq P₀, heP₀]
    exact isRatInflexion_iff.mp hP
  have hQ₀_tan : Q₀ ∈ tangentLine F B₀ P₀ := by
    rw [← hInd₀.mem_tangentLine_iff F hq P₀ Q₀, heP₀,
      MvPolynomial.generalLinearProjectivizationEquiv_mk, mem_tangentLine_mk_iff]
    simpa [ℓ, w₀] using hT₀_w
  have hs0 : sqrtCard F ≠ 0 := by have := two_le_sqrtCard hq; omega
  have hb22 : B₀.1 2 2 = 0 := by
    have hP₀_curve : P₀ ∈ curveRatPoints B₀ :=
      ratInflexionPoints_subset_curveRatPoints B₀ (mem_ratInflexionPoints_iff.mpr hP₀_inf)
    have h0 := (mem_curveRatPoints_mk_iff B₀ hu₀).mp hP₀_curve
    simpa [eval_curvePoly, Fin.sum_univ_three, u₀, zero_pow hs0] using h0
  have hb20 : B₀.1 2 0 = 0 := by
    have h0 := (mem_tangentLine_mk_iff F B₀ hu₀ hw₀).mp hQ₀_tan
    simpa [tangentCovec_apply, dotProduct, Fin.sum_univ_three, u₀, w₀, zero_pow hs0] using h0
  have hb02 : B₀.1 0 2 = 0 := by
    have h0 := ((isInflexion_iff_forall_tangentCovec_dotProduct_eq_zero F hq B₀ hu₀).mp
      (isRatInflexion_iff.mp hP₀_inf)).2 w₀ ((mem_tangentLine_mk_iff F B₀ hu₀ hw₀).mp hQ₀_tan)
    simpa [tangentCovec_apply, dotProduct, Fin.sum_univ_three, u₀, w₀, zero_pow hs0] using h0
  have hdetB₀ : B₀.1.det = -(B₀.1 0 0 * B₀.1 1 2 * B₀.1 2 1) := by
    rw [Matrix.det_fin_three, hb22, hb20, hb02]; ring
  have hprod_ne : B₀.1 0 0 * B₀.1 1 2 * B₀.1 2 1 ≠ 0 := fun h0 ↦
    Matrix.GeneralLinearGroup.det_ne_zero B₀ (by rw [hdetB₀, h0, neg_zero])
  have ha11 : B₀.1 0 0 ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hprod_ne)
  have ha23 : B₀.1 1 2 ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hprod_ne)
  have ha32 : B₀.1 2 1 ≠ 0 := right_ne_zero_of_mul hprod_ne
  let a₁₂ : F := (B₀.1 0 0)⁻¹ * B₀.1 0 1
  let a₂₁ : F := (B₀.1 0 0)⁻¹ * B₀.1 1 0
  let a₂₂ : F := (B₀.1 0 0)⁻¹ * B₀.1 1 1
  let a₂₃ : F := (B₀.1 0 0)⁻¹ * B₀.1 1 2
  let a₃₂ : F := (B₀.1 0 0)⁻¹ * B₀.1 2 1
  have ha₂₃ : a₂₃ ≠ 0 := mul_ne_zero (inv_ne_zero ha11) ha23
  have ha₃₂ : a₃₂ ≠ 0 := mul_ne_zero (inv_ne_zero ha11) ha32
  have ha₃₂_pow : a₃₂ ^ sqrtCard F ≠ 0 := pow_ne_zero _ ha₃₂
  let b₂₁ : F := a₂₁ - a₁₂ ^ sqrtCard F
  let b₂₂ : F := a₂₂ - a₁₂ * a₂₁
  let b₂₃ : F := a₂₃ * (a₃₂ ^ sqrtCard F)⁻¹
  have hb₂₃ : b₂₃ ≠ 0 := mul_ne_zero ha₂₃ (inv_ne_zero ha₃₂_pow)
  let M : Matrix (Fin 3) (Fin 3) F := !![1, 0, 0; b₂₁, b₂₂, b₂₃; 0, 1, 0]
  have hdetM : M.det ≠ 0 := by
    have heq : M.det = -b₂₃ := by simp [M, Matrix.det_fin_three]
    rw [heq]; exact neg_ne_zero.mpr hb₂₃
  refine ⟨b₂₁, b₂₂, b₂₃, hb₂₃, hdetM, ?_⟩
  let T₁₂_raw : Matrix (Fin 3) (Fin 3) F := !![1, -a₁₂, 0; 0, 1, 0; 0, 0, (a₃₂ ^ sqrtCard F)⁻¹]
  have hdetT₁₂ : T₁₂_raw.det ≠ 0 := by
    have heq : T₁₂_raw.det = a₃₂⁻¹ ^ sqrtCard F := by simp [T₁₂_raw, Matrix.det_fin_three]
    rw [heq]; exact pow_ne_zero _ (inv_ne_zero ha₃₂)
  let T₁₂ : GeneralLinearGroup (Fin 3) F :=
    Matrix.GeneralLinearGroup.mkOfDetNeZero T₁₂_raw hdetT₁₂
  let c₀ : Fˣ := Units.mk0 (B₀.1 0 0)⁻¹ (inv_ne_zero ha11)
  refine hEq₀.trans (areProjectivelyEquivalentCurve_iff.mpr
    ⟨T₁₂, (inducesCurveEquiv_iff_eq_smul_sigmaCongruence hq T₁₂ _ B₀).mpr ⟨c₀, ?_⟩⟩)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      Matrix.GeneralLinearGroup.val_mkOfDetNeZero, M, T₁₂, T₁₂_raw, c₀, Units.val_mk0,
      Matrix.smul_apply, smul_eq_mul, Matrix.sigmaCongruence_def, Matrix.mul_apply,
      Matrix.sigmaConjTranspose_apply, halfFrobenius_apply, Fin.sum_univ_three,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_fin_one, Matrix.empty_val', Matrix.head_cons,
      Matrix.tail_cons] <;>
    dsimp only [Matrix.vecHead] <;>
    simp only [hb22, hb20, hb02, neg_pow_sqrtCard hq, inv_pow,
      pow_sqrtCard_pow_sqrtCard hq, one_pow, zero_pow hs0] <;>
    simp only [b₂₁, b₂₂, b₂₃, a₁₂, a₂₁, a₂₂, a₂₃, a₃₂, mul_pow, inv_eq_one_div] <;>
    field_simp [ha11, ha32] <;> ring

/-- **Equivalence of `N_q(C_A) = 1` and type `(1, 1)`**: a Hermitian-relative curve `C_A` has
exactly `1` `𝔽_q`-rational point if and only if `curveType A = (1, 1)`. -/
theorem ratPointCount_eq_one_iff_curveType_eq_one_one (hq : IsSquare (Fintype.card F))
    (A : GeneralLinearGroup (Fin 3) F) :
    ratPointCount A = 1 ↔ curveType A = (1, 1) := by
  refine ⟨fun hN ↦ ?_, fun htype ↦ by
    rw [curveType_def, Prod.mk.injEq] at htype; exact htype.1⟩
  obtain ⟨P, hset⟩ := Set.ncard_eq_one.mp (ratPointCount_def A ▸ hN)
  have hP : P ∈ curveRatPoints A := by simp [hset]
  have hP_pts : P ∈ curvePoints F A := curveRatPoints_def A ▸ hP
  have hres_mem : tangentResidualMap F hq A P ∈ curveRatPoints A := by
    rw [curveRatPoints_def]; exact tangentResidualMap_mem_curvePoints F hq A hP_pts
  have hres_eq : tangentResidualMap F hq A P = P := by
    rwa [hset, Set.mem_singleton_iff] at hres_mem
  have hP_inf : IsRatInflexion A P :=
    isRatInflexion_iff.mpr
      ((isInflexion_iff_tangentResidualMap_eq_self F hq A hP_pts).mpr hres_eq)
  have hinf_set : ratInflexionPoints A = {P} := Set.Subset.antisymm
    (hset ▸ ratInflexionPoints_subset_curveRatPoints A)
    (Set.singleton_subset_iff.mpr (mem_ratInflexionPoints_iff.mpr hP_inf))
  rw [curveType_def, hN, ratInflexionCount_def, hinf_set, Set.ncard_singleton]

/-- **Classification of type-`(1, 1)` curves**: `curveType A = (1, 1)` holds if and only if `C_A`
is projectively equivalent over `F` to `onePointMatrix η` for some `η ∉ halfSubfield hq`. -/
theorem curveType_eq_one_one_iff_areProjectivelyEquivalentCurve_onePointMatrix
    (hq : IsSquare (Fintype.card F)) (A : GeneralLinearGroup (Fin 3) F) :
    curveType A = (1, 1) ↔
      ∃ η ∉ halfSubfield hq, AreProjectivelyEquivalentCurve A (onePointMatrix η) := by
  refine ⟨fun htype ↦ ?_, ?_⟩
  · rw [curveType_def, Prod.mk.injEq] at htype
    rcases htype with ⟨hN, hI⟩
    obtain ⟨P, hIset⟩ := Set.ncard_eq_one.mp (ratInflexionCount_def A ▸ hI)
    have hP : IsRatInflexion A P := by
      rw [← mem_ratInflexionPoints_iff, hIset, Set.mem_singleton_iff]
    obtain ⟨b₂₁, b₂₂, b₂₃, hb₂₃, hdet, hEq⟩ := exists_reduced_matrix_of_isRatInflexion hq A hP
    let A₂ : GeneralLinearGroup (Fin 3) F :=
      Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, 0, 0; b₂₁, b₂₂, b₂₃; 0, 1, 0] hdet
    have hs0 : sqrtCard F ≠ 0 := by have := two_le_sqrtCard hq; omega
    have hP₀_mem : Projectivization.mk F ![0, 0, 1] (by simp) ∈ curveRatPoints A₂ := by
      rw [mem_curveRatPoints_mk_iff]; simp [A₂, eval_curvePoly, Fin.sum_univ_three, zero_pow hs0]
    have hN₂ : (curveRatPoints A₂).ncard = 1 := by
      rw [← ratPointCount_def, ← hEq.ratPointCount_eq hq, hN]
    obtain ⟨Q, hQset⟩ := Set.ncard_eq_one.mp hN₂
    have hQP₀ : Projectivization.mk F ![0, 0, 1] (by simp) = Q := by
      rwa [hQset, Set.mem_singleton_iff] at hP₀_mem
    have hset₂ : curveRatPoints A₂ = {Projectivization.mk F ![0, 0, 1] (by simp)} := by
      rwa [hQP₀]
    have hno_sol (x₀ z : F) :
        z ^ sqrtCard F + b₂₃ * z + (x₀ ^ (sqrtCard F + 1) + b₂₁ * x₀ + b₂₂) ≠ 0 := by
      intro hsol
      have hv : (![x₀, 1, z] : Fin 3 → F) ≠ 0 := fun h0 ↦ one_ne_zero (congrFun h0 1)
      have hmem : Projectivization.mk F ![x₀, 1, z] hv ∈ curveRatPoints A₂ := by
        rw [mem_curveRatPoints_mk_iff]
        have heval : MvPolynomial.eval ![x₀, 1, z] (curvePoly A₂.1) =
            z ^ sqrtCard F + b₂₃ * z + (x₀ ^ (sqrtCard F + 1) + b₂₁ * x₀ + b₂₂) := by
          rw [eval_curvePoly, Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three,
            Fin.sum_univ_three]
          simp only [Fin.isValue, A₂, Matrix.GeneralLinearGroup.val_mkOfDetNeZero,
            Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_two, Matrix.cons_val_fin_one, Matrix.empty_val', Matrix.head_cons,
            Matrix.tail_cons, pow_succ, one_pow]
          dsimp only [Matrix.vecHead]
          ring
        rwa [heval]
      rw [hset₂, Set.mem_singleton_iff] at hmem
      obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' F ![x₀, 1, z] ![0, 0, 1] hv (by simp)).mp
        hmem
      have h1 : (0 : F) = 1 := by simpa using congrFun hc 1
      exact zero_ne_one h1
    have hNm : Algebra.norm (halfSubfield hq) b₂₃ = 1 := by
      by_contra hne
      obtain ⟨z, hz, -⟩ := existsUnique_root_pow_sqrtCard_add_mul hq hb₂₃ hne
        ((0 : F) ^ (sqrtCard F + 1) + b₂₁ * 0 + b₂₂)
      exact hno_sol 0 z hz
    have hNm_neg : (-b₂₃) ∈ {x : F | Algebra.norm (halfSubfield hq) x = 1} := by
      change Algebra.norm (halfSubfield hq) (-b₂₃) = 1; rw [norm_halfSubfield_neg hq, hNm]
    rw [setOf_norm_halfSubfield_eq_one hq] at hNm_neg
    rcases hNm_neg with ⟨ρ, hρ0, hρ_eq⟩
    have hρs0 : ρ ^ sqrtCard F ≠ 0 := pow_ne_zero _ hρ0
    have htr_ne (x₀ : F) : Algebra.trace (halfSubfield hq) F
        (ρ ^ sqrtCard F * (x₀ ^ (sqrtCard F + 1) + b₂₁ * x₀ + b₂₂)) ≠ 0 := by
      intro htr0
      obtain ⟨w, hw⟩ := (exists_root_pow_sqrtCard_sub_iff hq _).mpr htr0
      let z : F := w / ρ
      have hwz : w = ρ * z := (mul_div_cancel₀ w hρ0).symm
      have hb₂₃_mul : b₂₃ * ρ ^ sqrtCard F = -ρ := by
        have hmul : (-b₂₃) * ρ ^ sqrtCard F = ρ := hρ_eq ▸ div_mul_cancel₀ ρ hρs0
        linear_combination -hmul
      have hprod : ρ ^ sqrtCard F *
          (z ^ sqrtCard F + b₂₃ * z + (x₀ ^ (sqrtCard F + 1) + b₂₁ * x₀ + b₂₂)) = 0 := by
        calc
          ρ ^ sqrtCard F *
              (z ^ sqrtCard F + b₂₃ * z + (x₀ ^ (sqrtCard F + 1) + b₂₁ * x₀ + b₂₂))
            = (ρ * z) ^ sqrtCard F + (b₂₃ * ρ ^ sqrtCard F) * z +
                ρ ^ sqrtCard F * (x₀ ^ (sqrtCard F + 1) + b₂₁ * x₀ + b₂₂) := by
              rw [mul_pow]; ring
          _ = w ^ sqrtCard F - w +
                ρ ^ sqrtCard F * (x₀ ^ (sqrtCard F + 1) + b₂₁ * x₀ + b₂₂) := by
              rw [hb₂₃_mul, hwz]; ring
          _ = 0 := hw
      exact hno_sol x₀ z ((mul_eq_zero.mp hprod).resolve_left hρs0)
    have hρ_sum : ρ + ρ ^ sqrtCard F = 0 := rho_add_pow_sqrtCard_eq_zero hq htr_ne
    have hb₂₃_one : b₂₃ = 1 := by
      have hρ_neg : ρ = -(ρ ^ sqrtCard F) := eq_neg_of_add_eq_zero_left hρ_sum
      have hdiv : -b₂₃ = -1 := by
        have hnum : ρ / ρ ^ sqrtCard F = -(ρ ^ sqrtCard F) / ρ ^ sqrtCard F := by congr 1
        rw [hρ_eq, hnum, neg_div, div_self hρs0]
      linear_combination -hdiv
    have hb₂₁_zero : b₂₁ = 0 := by
      by_contra hb₂₁_ne
      let x₀ : F := -b₂₂ / b₂₁
      have hx₀_lin : b₂₁ * x₀ + b₂₂ = 0 := by
        dsimp [x₀]
        have hmul : b₂₁ * (-b₂₂ / b₂₁) = -b₂₂ := mul_div_cancel₀ _ hb₂₁_ne
        linear_combination hmul
      obtain ⟨z, hz⟩ := exists_add_pow_sqrtCard_eq_of_mem_halfSubfield hq
        (Subfield.neg_mem _ (pow_sqrtCard_add_one_mem_halfSubfield hq x₀))
      refine hno_sol x₀ z ?_
      rw [hb₂₃_one]; linear_combination hz + hx₀_lin
    have hb₂₂_notMem : b₂₂ ∉ halfSubfield hq := by
      intro hb₂₂_mem
      obtain ⟨z, hz⟩ := exists_add_pow_sqrtCard_eq_of_mem_halfSubfield hq
        (Subfield.neg_mem _ hb₂₂_mem)
      refine hno_sol 0 z ?_
      rw [hb₂₃_one, hb₂₁_zero, zero_pow (Nat.succ_ne_zero _), zero_mul, zero_add, zero_add]
      linear_combination hz
    have hA₂_eq : A₂ = onePointMatrix b₂₂ := by
      ext i j; simp [A₂, onePointRawMatrix_def, hb₂₁_zero, hb₂₃_one]
    exact ⟨b₂₂, hb₂₂_notMem, hA₂_eq ▸ hEq⟩
  · rintro ⟨η, hη, hEq⟩
    rw [hEq.curveType_eq hq, curveType_onePointMatrix hq hη]

/-- **Classification of `N_q(C_A) = 1` curves**: `ratPointCount A = 1` holds if and only if `C_A`
is projectively equivalent over `F` to `onePointMatrix η` for some `η ∉ halfSubfield hq`. -/
theorem ratPointCount_eq_one_iff_areProjectivelyEquivalentCurve_onePointMatrix
    (hq : IsSquare (Fintype.card F)) (A : GeneralLinearGroup (Fin 3) F) :
    ratPointCount A = 1 ↔
      ∃ η ∉ halfSubfield hq, AreProjectivelyEquivalentCurve A (onePointMatrix η) := by
  rw [ratPointCount_eq_one_iff_curveType_eq_one_one hq,
    curveType_eq_one_one_iff_areProjectivelyEquivalentCurve_onePointMatrix hq]

/-- **Three-way equivalence for one-point Hermitian-relative curves**:
`ratPointCount A = 1`, `curveType A = (1, 1)`, and projective equivalence to `onePointMatrix η`
for some `η ∉ halfSubfield hq` are equivalent. -/
theorem ratPointCount_eq_one_tfae (hq : IsSquare (Fintype.card F))
    (A : GeneralLinearGroup (Fin 3) F) :
    List.TFAE [
      ratPointCount A = 1,
      curveType A = (1, 1),
      ∃ η ∉ halfSubfield hq, AreProjectivelyEquivalentCurve A (onePointMatrix η)] := by
  tfae_have 1 ↔ 2 := ratPointCount_eq_one_iff_curveType_eq_one_one hq A
  tfae_have 2 ↔ 3 := curveType_eq_one_one_iff_areProjectivelyEquivalentCurve_onePointMatrix hq A
  tfae_finish

/-- Any two canonical one-point matrices `onePointMatrix η` and `onePointMatrix η'` with
`η, η' ∉ halfSubfield hq` define projectively equivalent curves over `F`. -/
theorem areProjectivelyEquivalentCurve_onePointMatrix (hq : IsSquare (Fintype.card F)) {η η' : F}
    (hη : η ∉ halfSubfield hq) (hη' : η' ∉ halfSubfield hq) :
    AreProjectivelyEquivalentCurve (onePointMatrix η) (onePointMatrix η') := by
  obtain ⟨⟨β, α⟩, hη'_eq, -⟩ := existsUnique_add_mul_of_notMem_halfSubfield hq hη η'
  dsimp only at hη'_eq
  have hα0 : (α : F) ≠ 0 := fun h0 ↦ by
    rw [h0, zero_mul, add_zero] at hη'_eq; exact hη' (hη'_eq ▸ β.2)
  obtain ⟨ζ, hζ_pow⟩ := exists_pow_sqrtCard_add_one_eq_of_mem_halfSubfield hq α.2
  have hζ0 : ζ ≠ 0 := by
    rintro rfl; rw [zero_pow (Nat.succ_ne_zero _)] at hζ_pow; exact hα0 hζ_pow.symm
  have hζs0 : ζ ^ sqrtCard F ≠ 0 := pow_ne_zero _ hζ0
  obtain ⟨ξ, hξ_tr⟩ := exists_add_pow_sqrtCard_eq_of_mem_halfSubfield hq β.2
  let T_raw : Matrix (Fin 3) (Fin 3) F :=
    !![1, 0, 0; 0, ζ, 0; 0, (ζ ^ sqrtCard F)⁻¹ * ξ, (ζ ^ sqrtCard F)⁻¹]
  have hdet : T_raw.det ≠ 0 := by
    have heq : T_raw.det = ζ * ζ⁻¹ ^ sqrtCard F := by simp [T_raw, Matrix.det_fin_three]
    rw [heq]; exact mul_ne_zero hζ0 (pow_ne_zero _ (inv_ne_zero hζ0))
  let T : GeneralLinearGroup (Fin 3) F :=
    Matrix.GeneralLinearGroup.mkOfDetNeZero T_raw hdet
  refine areProjectivelyEquivalentCurve_iff.mpr
    ⟨T, (inducesCurveEquiv_iff_eq_smul_sigmaCongruence hq T (onePointMatrix η')
      (onePointMatrix η)).mpr ⟨1, ?_⟩⟩
  have hs0 : sqrtCard F ≠ 0 := by have := two_le_sqrtCard hq; omega
  have hcell : (ζ ^ sqrtCard F * η + ζ⁻¹ * ξ ^ sqrtCard F) * ζ +
      ζ ^ sqrtCard F * ((ζ ^ sqrtCard F)⁻¹ * ξ) = η' := by
    have hmul : (ζ ^ sqrtCard F * η + ζ⁻¹ * ξ ^ sqrtCard F) * ζ +
        ζ ^ sqrtCard F * ((ζ ^ sqrtCard F)⁻¹ * ξ) =
        ζ ^ (sqrtCard F + 1) * η + (ζ⁻¹ * ζ) * ξ ^ sqrtCard F +
          (ζ ^ sqrtCard F * (ζ ^ sqrtCard F)⁻¹) * ξ := by
      rw [pow_succ]; ring
    rw [hmul, hζ_pow, inv_mul_cancel₀ hζ0, mul_inv_cancel₀ hζs0, one_mul, one_mul, hη'_eq]
    linear_combination hξ_tr
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      val_onePointMatrix, onePointRawMatrix_def, T, T_raw,
      Matrix.GeneralLinearGroup.val_mkOfDetNeZero, Units.val_one, one_smul,
      Matrix.sigmaCongruence_def, Matrix.mul_apply, Matrix.sigmaConjTranspose_apply,
      halfFrobenius_apply, Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_fin_one,
      Matrix.empty_val', Matrix.head_cons, Matrix.tail_cons] <;>
    dsimp only [Matrix.vecHead] <;>
    simp only [mul_pow, inv_pow, pow_sqrtCard_pow_sqrtCard hq, one_pow, zero_pow hs0]
  · ring
  · ring
  · ring
  · ring
  · rw [← inv_pow]; linear_combination -hcell
  · rw [← inv_pow]; linear_combination -(mul_inv_cancel₀ hζs0)
  · ring
  · linear_combination -(inv_mul_cancel₀ hζ0)
  · ring

/-- **Projective uniqueness of one-point Hermitian-relative curves**: any two curves
`A, B ∈ GL(3, F)` satisfying `ratPointCount A = 1` and `ratPointCount B = 1` are projectively
equivalent over `F`. -/
theorem areProjectivelyEquivalentCurve_of_ratPointCount_eq_one (hq : IsSquare (Fintype.card F))
    {A B : GeneralLinearGroup (Fin 3) F} (hA : ratPointCount A = 1) (hB : ratPointCount B = 1) :
    AreProjectivelyEquivalentCurve A B := by
  obtain ⟨η, hη, hEqA⟩ :=
    (ratPointCount_eq_one_iff_areProjectivelyEquivalentCurve_onePointMatrix hq A).mp hA
  obtain ⟨η', hη', hEqB⟩ :=
    (ratPointCount_eq_one_iff_areProjectivelyEquivalentCurve_onePointMatrix hq B).mp hB
  exact (hEqA.trans (areProjectivelyEquivalentCurve_onePointMatrix hq hη hη')).trans hEqB.symm

/-- **Projective uniqueness of type-`(1, 1)` Hermitian-relative curves**: any two curves
`A, B ∈ GL(3, F)` of type `(1, 1)` are projectively equivalent over `F`. -/
theorem areProjectivelyEquivalentCurve_of_curveType_eq_one_one (hq : IsSquare (Fintype.card F))
    {A B : GeneralLinearGroup (Fin 3) F}
    (hA : curveType A = (1, 1)) (hB : curveType B = (1, 1)) :
    AreProjectivelyEquivalentCurve A B :=
  areProjectivelyEquivalentCurve_of_ratPointCount_eq_one hq
    ((ratPointCount_eq_one_iff_curveType_eq_one_one hq A).mpr hA)
    ((ratPointCount_eq_one_iff_curveType_eq_one_one hq B).mpr hB)

end Classification

end Papers.arxiv_2610_09672
