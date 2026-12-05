module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oscar Peralta, "Equivalence and Separation
   for Multivariate Matrix-Exponential and Phase-Type Distribution Classes", arXiv:2605.15395v1,
   https://arxiv.org/abs/2605.15395v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.MvPolynomial.SchmidtIrreducibility
public import PaperLib.LinearAlgebra.Matrix.MMatrix
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import TauCeti.MeasureTheory.Measure.MvPolynomialZeroLocus
public import TauCeti.MeasureTheory.Measure.SymmetricMatrix.Lebesgue

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import TauCeti.Algebra.MvPolynomial.Units

/-!
# Leading Homogeneous Factorization and Wishart Trace Algebra

This module develops the polynomial, M-matrix determinant factorization, Wishart matrix pencil, and
symmetric-to-trace coordinate algebra of Section 4 of Oscar Peralta, *Equivalence and Separation for
Multivariate Matrix-Exponential and Phase-Type Distribution Classes* (`arXiv:2605.15395`), under
standard Lean axioms:

1. **Leading homogeneous part and multiplicativity**:
   `Papers.«arxiv-2605.15395».leadingHomogeneousPart` retains the monomials of maximal total degree
   in `MvPolynomial (Fin n) ℝ`, bridged to `MvPolynomial.weightedLeadingPart 1` to obtain
   multiplicativity on nonzero products (`leadingHomogeneousPart_mul`), divisibility preservation
   (`leadingHomogeneousPart_dvd`), and open-set non-vanishing
   (`exists_eval_ne_zero_of_isOpen_nonempty`).
2. **M-matrix determinant leading-part factorization**:
   `Papers.«arxiv-2605.15395».HasNonnegLinearLeadingFactorization`, the Kulkarni resolvent
   determinant and adjugate numerator polynomials (`kulkarniDetPoly`, `kulkarniNumPoly`), the
   rational resolvent evaluation identity (`eval_kulkarniNumPoly_div_kulkarniDetPoly`), the
   principal-minor leading-part factorization
   (`hasNonnegLinearLeadingFactorization_kulkarniDetPoly`), and UFD divisor inheritance up to sign
   (`exists_sign_hasNonnegLinearLeadingFactorization_of_dvd`).
3. **Wishart trace matrices, positive-definite pencil, and quadratic non-factorization**:
   `wishartH1`, `wishartH2`, `wishartH3`, `wishartH`, and `wishartPencil`, positive definiteness and
   positive eigenvalue determinant splitting of `wishartPencil`, the explicit trivariate determinant
   polynomial `wishartDetPoly` and its leading quadratic form `wishartLeadingQuad`, and the
   impossibility of linear factorization of `wishartLeadingQuad` and of
   `HasNonnegLinearLeadingFactorization (C c * wishartDetPoly)` for `c ≠ 0`.
4. **Symmetric-to-trace coordinate linear equivalence and cone geometry**:
   `wishartTraceMap`, `wishartQuadDisc`, the continuous linear equivalence
   `wishartTraceCoordEquiv`, trace and determinant identities, positive-definite and
   positive-semidefinite cone characterizations, orthant inclusion, and the exact Jacobian
   determinants `1 / 4` and `4` against `TauCeti.symmetricCoordinates 2`.

## Main declarations

* `Papers.«arxiv-2605.15395».leadingHomogeneousPart`,
  `Papers.«arxiv-2605.15395».leadingHomogeneousPart_mul`,
  `Papers.«arxiv-2605.15395».leadingHomogeneousPart_dvd`,
  `Papers.«arxiv-2605.15395».exists_eval_ne_zero_of_isOpen_nonempty`.
* `Papers.«arxiv-2605.15395».HasNonnegLinearLeadingFactorization`,
  `Papers.«arxiv-2605.15395».kulkarniDetPoly`,
  `Papers.«arxiv-2605.15395».kulkarniNumPoly`,
  `Papers.«arxiv-2605.15395».eval_kulkarniDetPoly`,
  `Papers.«arxiv-2605.15395».eval_kulkarniNumPoly_div_kulkarniDetPoly`,
  `Papers.«arxiv-2605.15395».hasNonnegLinearLeadingFactorization_kulkarniDetPoly`,
  `Papers.«arxiv-2605.15395».hasNonnegLinearLeadingFactorization_kulkarniDetPoly_mMatrix`,
  `Papers.«arxiv-2605.15395».exists_sign_hasNonnegLinearLeadingFactorization_of_dvd`.
* `Papers.«arxiv-2605.15395».wishartH1`, `Papers.«arxiv-2605.15395».wishartH2`,
  `Papers.«arxiv-2605.15395».wishartH3`, `Papers.«arxiv-2605.15395».wishartH`,
  `Papers.«arxiv-2605.15395».wishartPencil`,
  `Papers.«arxiv-2605.15395».posDef_wishartPencil`,
  `Papers.«arxiv-2605.15395».exists_pos_eigenvalues_det_one_add_smul_wishartPencil`,
  `Papers.«arxiv-2605.15395».wishartDetPoly`,
  `Papers.«arxiv-2605.15395».wishartLeadingQuad`,
  `Papers.«arxiv-2605.15395».leadingHomogeneousPart_wishartDetPoly`,
  `Papers.«arxiv-2605.15395».not_exists_mul_totalDegree_one_eq_wishartLeadingQuad`,
  `Papers.«arxiv-2605.15395».not_hasNonnegLinearLeadingFactorization_C_mul_wishartDetPoly`.
* `Papers.«arxiv-2605.15395».wishartTraceMap`,
  `Papers.«arxiv-2605.15395».wishartQuadDisc`,
  `Papers.«arxiv-2605.15395».wishartTraceCoordEquiv`,
  `Papers.«arxiv-2605.15395».posDef_iff_wishartTraceCoordEquiv`,
  `Papers.«arxiv-2605.15395».posSemidef_iff_wishartTraceCoordEquiv`,
  `Papers.«arxiv-2605.15395».nonneg_of_wishartQuadDisc_nonneg`,
  `Papers.«arxiv-2605.15395».abs_det_wishartTraceCoordEquiv_symm_trans_symmetricCoordinates`,
  `Papers.«arxiv-2605.15395».abs_det_symmetricCoordinates_symm_trans_wishartTraceCoordEquiv`,
  `Papers.«arxiv-2605.15395».map_wishartTraceCoordEquiv_symmetricLebesgue`.

## Source correspondence

* Section 4 (`\label{sec-separation}`), `MVME_MVPH_Final.tex`:
  * Lemma 4.1 (`\label{lem-leading}`): `leadingHomogeneousPart`, `leadingHomogeneousPart_mul`,
    `leadingHomogeneousPart_dvd`.
  * Theorem 4.2 (`\label{thm-invariant}`), polynomial and M-matrix determinant core:
    `HasNonnegLinearLeadingFactorization`, `kulkarniDetPoly`, `kulkarniNumPoly`,
    `eval_kulkarniNumPoly_div_kulkarniDetPoly`,
    `hasNonnegLinearLeadingFactorization_kulkarniDetPoly`,
    `exists_sign_hasNonnegLinearLeadingFactorization_of_dvd`.
  * Lemma 4.3 (`\label{lem-density}`) and Remark 4.4 (`\label{rem-support-obstruction}`), algebraic
    coordinate equivalence, cone inequalities, and Jacobian determinant:
    `wishartTraceMap`, `wishartQuadDisc`, `wishartTraceCoordEquiv`,
    `trace_eq_wishartTraceCoordEquiv_zero`, `four_mul_det_eq_wishartQuadDisc`,
    `wishartQuadDisc_eq_sq_sub`, `posDef_iff_wishartTraceCoordEquiv`,
    `nonneg_of_wishartQuadDisc_nonneg`,
    `abs_det_wishartTraceCoordEquiv_symm_trans_symmetricCoordinates`,
    `abs_det_symmetricCoordinates_symm_trans_wishartTraceCoordEquiv`,
    `map_wishartTraceCoordEquiv_symmetricLebesgue`.
  * Theorem 4.5 (`\label{thm-notmph}`) and Theorem 4.6 (`\label{thm-mvph}`), pencil positive
    definiteness, eigenvalue determinant factorization, and quadratic non-factorization:
    `wishartH1`, `wishartH2`, `wishartH3`, `wishartH`, `wishartPencil`, `posDef_wishartPencil`,
    `exists_pos_eigenvalues_det_one_add_smul_wishartPencil`, `wishartDetPoly`, `wishartLeadingQuad`,
    `leadingHomogeneousPart_wishartDetPoly`, `not_exists_mul_totalDegree_one_eq_wishartLeadingQuad`,
    `not_hasNonnegLinearLeadingFactorization_C_mul_wishartDetPoly`.
-/

@[expose] public section

open scoped Matrix
open MeasureTheory

namespace Papers.arxiv_2605_15395

/-! ### 1. Leading homogeneous part and multiplicativity -/

/-- The leading homogeneous part of a multivariate polynomial `F : MvPolynomial (Fin n) ℝ`,
obtained by retaining only the monomials of maximal total degree `F.totalDegree`. -/
noncomputable def leadingHomogeneousPart {n : ℕ} (F : MvPolynomial (Fin n) ℝ) :
    MvPolynomial (Fin n) ℝ :=
  MvPolynomial.homogeneousComponent F.totalDegree F

/-- Definitional expansion of `leadingHomogeneousPart`. -/
theorem leadingHomogeneousPart_def {n : ℕ} (F : MvPolynomial (Fin n) ℝ) :
    leadingHomogeneousPart F = MvPolynomial.homogeneousComponent F.totalDegree F :=
  rfl

/-- `leadingHomogeneousPart F` coincides with `MvPolynomial.weightedLeadingPart 1 F`. -/
theorem leadingHomogeneousPart_eq_weightedLeadingPart {n : ℕ} (F : MvPolynomial (Fin n) ℝ) :
    leadingHomogeneousPart F = MvPolynomial.weightedLeadingPart (1 : Fin n → ℕ) F := by
  rw [leadingHomogeneousPart_def, MvPolynomial.weightedLeadingPart_def,
    MvPolynomial.weightedTotalDegree_one, MvPolynomial.homogeneousComponent]

/-- Monomial coefficients of `leadingHomogeneousPart F`. -/
@[simp, grind =]
theorem coeff_leadingHomogeneousPart {n : ℕ} (F : MvPolynomial (Fin n) ℝ) (d : Fin n →₀ ℕ) :
    (leadingHomogeneousPart F).coeff d = if d.degree = F.totalDegree then F.coeff d else 0 :=
  MvPolynomial.coeff_homogeneousComponent F.totalDegree F d

/-- The leading homogeneous part of `0` is `0`. -/
@[simp, grind =]
theorem leadingHomogeneousPart_zero {n : ℕ} :
    leadingHomogeneousPart (0 : MvPolynomial (Fin n) ℝ) = 0 := by
  rw [leadingHomogeneousPart_eq_weightedLeadingPart, MvPolynomial.weightedLeadingPart_zero]

/-- The leading homogeneous part of `F` vanishes if and only if `F = 0`. -/
@[simp, grind =]
theorem leadingHomogeneousPart_eq_zero_iff {n : ℕ} (F : MvPolynomial (Fin n) ℝ) :
    leadingHomogeneousPart F = 0 ↔ F = 0 := by
  rw [leadingHomogeneousPart_eq_weightedLeadingPart, MvPolynomial.weightedLeadingPart_eq_zero_iff]

/-- `leadingHomogeneousPart F` is homogeneous of degree `F.totalDegree`. -/
theorem isHomogeneous_leadingHomogeneousPart {n : ℕ} (F : MvPolynomial (Fin n) ℝ) :
    (leadingHomogeneousPart F).IsHomogeneous F.totalDegree :=
  MvPolynomial.homogeneousComponent_isHomogeneous F.totalDegree F

/-- A homogeneous polynomial equals its own leading homogeneous part. -/
theorem leadingHomogeneousPart_eq_self_of_isHomogeneous {n d : ℕ} {F : MvPolynomial (Fin n) ℝ}
    (hF : F.IsHomogeneous d) : leadingHomogeneousPart F = F := by
  by_cases h0 : F = 0
  · subst h0; exact leadingHomogeneousPart_zero
  · rw [leadingHomogeneousPart_def, hF.totalDegree h0, MvPolynomial.homogeneousComponent_eq_self hF]

/-- The leading homogeneous part of a constant `C c` is `C c`. -/
@[simp, grind =]
theorem leadingHomogeneousPart_C {n : ℕ} (c : ℝ) :
    leadingHomogeneousPart (MvPolynomial.C c : MvPolynomial (Fin n) ℝ) = MvPolynomial.C c :=
  leadingHomogeneousPart_eq_self_of_isHomogeneous (MvPolynomial.isHomogeneous_C (Fin n) c)

/-- Multiplicativity of the leading homogeneous part on products of real multivariate
polynomials. -/
@[simp, grind =]
theorem leadingHomogeneousPart_mul {n : ℕ} (G H : MvPolynomial (Fin n) ℝ) :
    leadingHomogeneousPart (G * H) = leadingHomogeneousPart G * leadingHomogeneousPart H := by
  simp only [leadingHomogeneousPart_eq_weightedLeadingPart, MvPolynomial.weightedLeadingPart_mul]

/-- If `G` divides `F`, then `leadingHomogeneousPart G` divides `leadingHomogeneousPart F`. -/
theorem leadingHomogeneousPart_dvd {n : ℕ} {F G : MvPolynomial (Fin n) ℝ} (hdvd : G ∣ F) :
    leadingHomogeneousPart G ∣ leadingHomogeneousPart F := by
  rcases hdvd with ⟨H, rfl⟩
  rw [leadingHomogeneousPart_mul]
  exact dvd_mul_right _ _

/-- Every nonzero real multivariate polynomial takes a nonzero value at some point of every
nonempty open subset of `ℝ^n`. -/
theorem exists_eval_ne_zero_of_isOpen_nonempty {n : ℕ} {F : MvPolynomial (Fin n) ℝ} (hF : F ≠ 0)
    {U : Set (Fin n → ℝ)} (hUopen : IsOpen U) (hUne : U.Nonempty) :
    ∃ x ∈ U, MvPolynomial.eval x F ≠ 0 := by
  by_contra hall
  push Not at hall
  have hsub : U ⊆ {x : Fin n → ℝ | MvPolynomial.eval x F = 0} := fun x hx ↦ hall x hx
  exact (hUopen.measure_pos volume hUne).ne'
    (measure_mono_null hsub (MvPolynomial.volume_setOfPred_eval_eq_zero F hF))

/-! ### 2. M-matrix determinant leading-part factorization -/

/-- A real multivariate polynomial `Q : MvPolynomial (Fin n) ℝ` has a nonnegative linear leading
factorization if `leadingHomogeneousPart Q` equals a strictly positive scalar times a finite
product of linear forms with nonnegative coefficients. -/
def HasNonnegLinearLeadingFactorization {n : ℕ} (Q : MvPolynomial (Fin n) ℝ) : Prop :=
  ∃ (c₀ : ℝ) (ν : ℕ) (lam : Fin ν → Fin n → ℝ),
    0 < c₀ ∧ (∀ i j, 0 ≤ lam i j) ∧
      leadingHomogeneousPart Q =
        MvPolynomial.C c₀ * ∏ i : Fin ν, ∑ j : Fin n, MvPolynomial.C (lam i j) * MvPolynomial.X j

/-- Definitional expansion of `HasNonnegLinearLeadingFactorization`. -/
theorem hasNonnegLinearLeadingFactorization_def {n : ℕ} (Q : MvPolynomial (Fin n) ℝ) :
    HasNonnegLinearLeadingFactorization Q ↔
      ∃ (c₀ : ℝ) (ν : ℕ) (lam : Fin ν → Fin n → ℝ),
        0 < c₀ ∧ (∀ i j, 0 ≤ lam i j) ∧
          leadingHomogeneousPart Q =
            MvPolynomial.C c₀ *
              ∏ i : Fin ν, ∑ j : Fin n, MvPolynomial.C (lam i j) * MvPolynomial.X j :=
  Iff.rfl

/-- Equivalence form of `HasNonnegLinearLeadingFactorization`. -/
@[simp, grind =]
theorem hasNonnegLinearLeadingFactorization_iff {n : ℕ} {Q : MvPolynomial (Fin n) ℝ} :
    HasNonnegLinearLeadingFactorization Q ↔
      ∃ (c₀ : ℝ) (ν : ℕ) (lam : Fin ν → Fin n → ℝ),
        0 < c₀ ∧ (∀ i j, 0 ≤ lam i j) ∧
          leadingHomogeneousPart Q =
            MvPolynomial.C c₀ *
              ∏ i : Fin ν, ∑ j : Fin n, MvPolynomial.C (lam i j) * MvPolynomial.X j :=
  Iff.rfl

private noncomputable def linearForm {n : ℕ} (v : Fin n → ℝ) : MvPolynomial (Fin n) ℝ :=
  ∑ j : Fin n, MvPolynomial.C (v j) * MvPolynomial.X j

private lemma isHomogeneous_linearForm {n : ℕ} (v : Fin n → ℝ) :
    (linearForm v).IsHomogeneous 1 :=
  MvPolynomial.IsHomogeneous.sum _ _ 1 fun j _ ↦ MvPolynomial.isHomogeneous_C_mul_X (v j) j

private lemma coeff_linearForm_single {n : ℕ} (v : Fin n → ℝ) (j : Fin n) :
    (linearForm v).coeff (Finsupp.single j 1) = v j := by
  rw [linearForm, MvPolynomial.coeff_sum, Finset.sum_eq_single j]
  · simp [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
  · intro k _ hk
    rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, ite_eq_right]
    · exact mul_zero _
    · exact (Finsupp.single_left_injective one_ne_zero).ne hk
  · intro hj; exact absurd (Finset.mem_univ j) hj

private lemma linearForm_eq_zero_iff {n : ℕ} (v : Fin n → ℝ) :
    linearForm v = 0 ↔ ∀ j, v j = 0 :=
  ⟨fun h j ↦ by simpa [coeff_linearForm_single] using congrArg (·.coeff (Finsupp.single j 1)) h,
    fun h ↦ by simp [linearForm, h]⟩

private lemma prime_linearForm_of_ne_zero {n : ℕ} {v : Fin n → ℝ} (hv : linearForm v ≠ 0) :
    Prime (linearForm v) := by
  rw [← UniqueFactorizationMonoid.irreducible_iff_prime]
  refine MvPolynomial.irreducible_of_totalDegree_eq_one
    ((isHomogeneous_linearForm v).totalDegree hv) fun r hr ↦ isUnit_iff_ne_zero.mpr ?_
  rintro rfl
  exact hv (MvPolynomial.ext _ _ fun d ↦ by simpa using zero_dvd_iff.mp (hr d))

private lemma exists_C_eq_of_isUnit {n : ℕ} {u : MvPolynomial (Fin n) ℝ} (hu : IsUnit u) :
    ∃ c : ℝ, c ≠ 0 ∧ u = MvPolynomial.C c := by
  have hu0 : u ≠ 0 := hu.ne_zero
  have hC : u = MvPolynomial.C (u.coeff 0) :=
    MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp
      ((MvPolynomial.isUnit_iff_totalDegree_eq_zero hu0).mp hu)
  exact ⟨u.coeff 0, fun hc0 ↦ hu0 (by rw [hC, hc0, map_zero]), hC⟩

private lemma associated_subprod_of_dvd_prod_primes {R : Type*} [CommRing R] [IsDomain R] :
    ∀ {m : ℕ} {f : Fin m → R}, (∀ i, Prime (f i)) → ∀ {q : R},
      q ∣ ∏ i : Fin m, f i → ∃ S : Finset (Fin m), Associated q (∏ i ∈ S, f i)
  | 0, _, _, q, hq => by
    rw [Finset.univ_eq_empty, Finset.prod_empty] at hq
    exact ⟨∅, (associated_one_iff_isUnit.mpr (isUnit_of_dvd_one hq)).symm.symm⟩
  | m + 1, f, hf, q, hq => by
    rw [Fin.prod_univ_succ] at hq
    by_cases hdvd0 : f 0 ∣ q
    · rcases hdvd0 with ⟨q', rfl⟩
      have hq' : q' ∣ ∏ i : Fin m, f i.succ := (mul_dvd_mul_iff_left (hf 0).ne_zero).mp hq
      obtain ⟨S', hS'⟩ := associated_subprod_of_dvd_prod_primes (fun i ↦ hf i.succ) hq'
      refine ⟨insert 0 (S'.map ⟨Fin.succ, Fin.succ_injective m⟩), ?_⟩
      rw [Finset.prod_insert (by simp), Finset.prod_map]
      exact Associated.mul_left (f 0) hS'
    · have hq_rest : q ∣ ∏ i : Fin m, f i.succ := by
        rcases hq with ⟨w, hw⟩
        have hdvd_mul : f 0 ∣ q * w := ⟨∏ i : Fin m, f i.succ, hw.symm⟩
        rcases ((hf 0).dvd_or_dvd hdvd_mul).resolve_left hdvd0 with ⟨w', rfl⟩
        refine ⟨w', mul_left_cancel₀ (hf 0).ne_zero ?_⟩
        calc f 0 * ∏ i : Fin m, f i.succ = q * (f 0 * w') := hw
          _ = f 0 * (q * w') := by ring
      obtain ⟨S', hS'⟩ := associated_subprod_of_dvd_prod_primes (fun i ↦ hf i.succ) hq_rest
      exact ⟨S'.map ⟨Fin.succ, Fin.succ_injective m⟩, by rwa [Finset.prod_map]⟩

/-- Divisor inheritance for `HasNonnegLinearLeadingFactorization`: if `F ≠ 0` satisfies
`HasNonnegLinearLeadingFactorization F` and `Q ∣ F` in `MvPolynomial (Fin n) ℝ`, then for some sign
`ε ∈ {1, -1}` the scaled divisor `C ε * Q` satisfies `HasNonnegLinearLeadingFactorization`. -/
theorem exists_sign_hasNonnegLinearLeadingFactorization_of_dvd {n : ℕ}
    {F Q : MvPolynomial (Fin n) ℝ} (hF : F ≠ 0)
    (hF_fac : HasNonnegLinearLeadingFactorization F) (hdvd : Q ∣ F) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ HasNonnegLinearLeadingFactorization (MvPolynomial.C ε * Q) := by
  classical
  have htop_dvd : leadingHomogeneousPart Q ∣ leadingHomogeneousPart F :=
    leadingHomogeneousPart_dvd hdvd
  rcases hF_fac with ⟨c₀, ν, lam, hc₀, hlam, hFtop⟩
  have hFtop' : leadingHomogeneousPart F =
      MvPolynomial.C c₀ * ∏ i : Fin ν, linearForm (lam i) := hFtop
  have hFtop0 : leadingHomogeneousPart F ≠ 0 := mt (leadingHomogeneousPart_eq_zero_iff F).mp hF
  have hlin_ne : ∀ i : Fin ν, linearForm (lam i) ≠ 0 := fun i hi ↦ hFtop0 <| by
    rw [hFtop', Finset.prod_eq_zero (Finset.mem_univ i) hi, mul_zero]
  have hdvd_prod : leadingHomogeneousPart Q ∣ ∏ i : Fin ν, linearForm (lam i) := by
    rcases htop_dvd with ⟨R, hR⟩
    rw [hFtop'] at hR
    refine ⟨MvPolynomial.C c₀⁻¹ * R, ?_⟩
    have hc₀_inv : MvPolynomial.C c₀⁻¹ * MvPolynomial.C c₀ = (1 : MvPolynomial (Fin n) ℝ) := by
      rw [← map_mul, inv_mul_cancel₀ hc₀.ne', map_one]
    calc ∏ i : Fin ν, linearForm (lam i)
        = MvPolynomial.C c₀⁻¹ * (MvPolynomial.C c₀ * ∏ i : Fin ν, linearForm (lam i)) := by
          rw [← mul_assoc, hc₀_inv, one_mul]
      _ = MvPolynomial.C c₀⁻¹ * (leadingHomogeneousPart Q * R) := by rw [hR]
      _ = leadingHomogeneousPart Q * (MvPolynomial.C c₀⁻¹ * R) := by ring
  obtain ⟨S, hAssoc⟩ :=
    associated_subprod_of_dvd_prod_primes (fun i ↦ prime_linearForm_of_ne_zero (hlin_ne i))
      hdvd_prod
  rcases hAssoc.symm with ⟨u, hu⟩
  obtain ⟨c, hc0, hcu⟩ := exists_C_eq_of_isUnit u.isUnit
  have hQtop : leadingHomogeneousPart Q = MvPolynomial.C c * ∏ i ∈ S, linearForm (lam i) := by
    rw [← hu, hcu, mul_comm]
  let e : Fin S.card ≃ S :=
    Fintype.equivOfCardEq ((Fintype.card_fin S.card).trans (Fintype.card_coe S).symm)
  have hprod_equiv : (∏ i ∈ S, linearForm (lam i)) =
      ∏ k : Fin S.card, linearForm (lam (e k).1) := by
    rw [← Finset.prod_coe_sort S]
    exact (Equiv.prod_comp e fun x : S ↦ linearForm (lam x.1)).symm
  rcases lt_or_gt_of_ne hc0 with hneg | hpos
  · refine ⟨-1, Or.inr rfl, -c, S.card, fun k ↦ lam (e k).1, neg_pos.mpr hneg,
      fun k j ↦ hlam (e k).1 j, ?_⟩
    rw [leadingHomogeneousPart_mul, leadingHomogeneousPart_C, hQtop, hprod_equiv, ← mul_assoc,
      ← map_mul]
    simp [linearForm]
  · refine ⟨1, Or.inl rfl, c, S.card, fun k ↦ lam (e k).1, hpos,
      fun k j ↦ hlam (e k).1 j, ?_⟩
    rw [leadingHomogeneousPart_mul, leadingHomogeneousPart_C, hQtop, hprod_equiv, ← mul_assoc,
      ← map_mul]
    simp [linearForm]

/-- The Kulkarni denominator determinant polynomial
`det((-T).map C + diagonal (fun i ↦ ∑ j, C (K i j) * X j))` in `MvPolynomial (Fin n) ℝ`. -/
noncomputable def kulkarniDetPoly {m n : ℕ} (T : Matrix (Fin m) (Fin m) ℝ)
    (K : Matrix (Fin m) (Fin n) ℝ) : MvPolynomial (Fin n) ℝ :=
  ((-T).map MvPolynomial.C +
    Matrix.diagonal (fun i ↦ ∑ j, MvPolynomial.C (K i j) * MvPolynomial.X j)).det

/-- Definitional expansion of `kulkarniDetPoly`. -/
theorem kulkarniDetPoly_def {m n : ℕ} (T : Matrix (Fin m) (Fin m) ℝ)
    (K : Matrix (Fin m) (Fin n) ℝ) :
    kulkarniDetPoly T K =
      ((-T).map MvPolynomial.C +
        Matrix.diagonal (fun i ↦ ∑ j, MvPolynomial.C (K i j) * MvPolynomial.X j)).det :=
  rfl

/-- The Kulkarni numerator polynomial
`C p₀ * kulkarniDetPoly T K + (α.map C) ⬝ᵥ (adjugate((-T).map C + Δ(K s)) *ᵥ (t.map C))`
obtained from the adjugate formula for `(-T + Δ(K s))⁻¹`. -/
noncomputable def kulkarniNumPoly {m n : ℕ} (p₀ : ℝ) (α : Fin m → ℝ)
    (T : Matrix (Fin m) (Fin m) ℝ) (K : Matrix (Fin m) (Fin n) ℝ) (t : Fin m → ℝ) :
    MvPolynomial (Fin n) ℝ :=
  MvPolynomial.C p₀ * kulkarniDetPoly T K +
    (fun i ↦ MvPolynomial.C (α i)) ⬝ᵥ
      (((-T).map MvPolynomial.C +
        Matrix.diagonal (fun i ↦ ∑ j, MvPolynomial.C (K i j) * MvPolynomial.X j)).adjugate *ᵥ
          fun i ↦ MvPolynomial.C (t i))

/-- Definitional expansion of `kulkarniNumPoly`. -/
theorem kulkarniNumPoly_def {m n : ℕ} (p₀ : ℝ) (α : Fin m → ℝ)
    (T : Matrix (Fin m) (Fin m) ℝ) (K : Matrix (Fin m) (Fin n) ℝ) (t : Fin m → ℝ) :
    kulkarniNumPoly p₀ α T K t =
      MvPolynomial.C p₀ * kulkarniDetPoly T K +
        (fun i ↦ MvPolynomial.C (α i)) ⬝ᵥ
          (((-T).map MvPolynomial.C +
            Matrix.diagonal (fun i ↦ ∑ j, MvPolynomial.C (K i j) * MvPolynomial.X j)).adjugate *ᵥ
              fun i ↦ MvPolynomial.C (t i)) :=
  rfl

private lemma mapMatrix_eval_kulkarniMatrix {m n : ℕ} (T : Matrix (Fin m) (Fin m) ℝ)
    (K : Matrix (Fin m) (Fin n) ℝ) (s : Fin n → ℝ) :
    (MvPolynomial.eval s).mapMatrix
        ((-T).map MvPolynomial.C +
          Matrix.diagonal (fun i ↦ ∑ j, MvPolynomial.C (K i j) * MvPolynomial.X j)) =
      -T + Matrix.diagonal (K *ᵥ s) := by
  ext i k
  by_cases hik : i = k
  · subst hik; simp [Matrix.mulVec, dotProduct]
  · simp [hik]

/-- Evaluating `kulkarniDetPoly T K` at `s : Fin n → ℝ` yields
`(-T + Matrix.diagonal (K *ᵥ s)).det`. -/
@[simp, grind =]
theorem eval_kulkarniDetPoly {m n : ℕ} (T : Matrix (Fin m) (Fin m) ℝ)
    (K : Matrix (Fin m) (Fin n) ℝ) (s : Fin n → ℝ) :
    MvPolynomial.eval s (kulkarniDetPoly T K) = (-T + Matrix.diagonal (K *ᵥ s)).det := by
  have hd := (MvPolynomial.eval s).map_det
    ((-T).map MvPolynomial.C +
      Matrix.diagonal (fun i ↦ ∑ j, MvPolynomial.C (K i j) * MvPolynomial.X j))
  rw [kulkarniDetPoly_def, hd, mapMatrix_eval_kulkarniMatrix]

/-- Evaluating `kulkarniNumPoly p₀ α T K t` at `s : Fin n → ℝ` yields
`p₀ * det(-T + Δ(K s)) + α ⬝ᵥ ((-T + Δ(K s)).adjugate *ᵥ t)`. -/
@[simp, grind =]
theorem eval_kulkarniNumPoly {m n : ℕ} (p₀ : ℝ) (α : Fin m → ℝ)
    (T : Matrix (Fin m) (Fin m) ℝ) (K : Matrix (Fin m) (Fin n) ℝ) (t : Fin m → ℝ)
    (s : Fin n → ℝ) :
    MvPolynomial.eval s (kulkarniNumPoly p₀ α T K t) =
      p₀ * (-T + Matrix.diagonal (K *ᵥ s)).det +
        α ⬝ᵥ ((-T + Matrix.diagonal (K *ᵥ s)).adjugate *ᵥ t) := by
  rw [kulkarniNumPoly_def, map_add, map_mul, MvPolynomial.eval_C, eval_kulkarniDetPoly]
  congr 1
  have hadj := (MvPolynomial.eval s).map_adjugate
    ((-T).map MvPolynomial.C +
      Matrix.diagonal (fun i ↦ ∑ j, MvPolynomial.C (K i j) * MvPolynomial.X j))
  rw [mapMatrix_eval_kulkarniMatrix] at hadj
  simp only [dotProduct, Matrix.mulVec, map_sum, map_mul, MvPolynomial.eval_C]
  refine Finset.sum_congr rfl fun i _ ↦ congrArg (α i * ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
  have hij := congr_fun₂ hadj i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply] at hij
  rw [hij]

/-- Whenever `-T + Matrix.diagonal (K *ᵥ s)` is invertible, the rational quotient
`eval s (kulkarniNumPoly p₀ α T K t) / eval s (kulkarniDetPoly T K)` equals Kulkarni's resolvent
formula `p₀ + α ⬝ᵥ ((-T + Matrix.diagonal (K *ᵥ s))⁻¹ *ᵥ t)`. -/
theorem eval_kulkarniNumPoly_div_kulkarniDetPoly {m n : ℕ} (p₀ : ℝ) (α : Fin m → ℝ)
    (T : Matrix (Fin m) (Fin m) ℝ) (K : Matrix (Fin m) (Fin n) ℝ) (t : Fin m → ℝ)
    {s : Fin n → ℝ} (hU : IsUnit (-T + Matrix.diagonal (K *ᵥ s))) :
    MvPolynomial.eval s (kulkarniNumPoly p₀ α T K t) /
        MvPolynomial.eval s (kulkarniDetPoly T K) =
      p₀ + α ⬝ᵥ ((-T + Matrix.diagonal (K *ᵥ s))⁻¹ *ᵥ t) := by
  set M := -T + Matrix.diagonal (K *ᵥ s)
  have hdet : M.det ≠ 0 := isUnit_iff_ne_zero.mp (M.isUnit_iff_isUnit_det.mp hU)
  rw [eval_kulkarniNumPoly, eval_kulkarniDetPoly, add_div, mul_div_cancel_right₀ p₀ hdet]
  congr 1
  rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    div_eq_inv_mul]

/-- Principal-minor expansion of `kulkarniDetPoly T K` as a sum over index subsets
`s : Finset (Fin m)`. -/
theorem kulkarniDetPoly_eq_sum_principalMinor {m n : ℕ} (T : Matrix (Fin m) (Fin m) ℝ)
    (K : Matrix (Fin m) (Fin n) ℝ) :
    kulkarniDetPoly T K =
      ∑ s : Finset (Fin m),
        MvPolynomial.C ((-T).principalMinor sᶜ) *
          ∏ i ∈ s, ∑ j : Fin n, MvPolynomial.C (K i j) * MvPolynomial.X j := by
  rw [kulkarniDetPoly_def, Matrix.det_add_diagonal]
  exact Finset.sum_congr rfl fun s _ ↦ by rw [Matrix.principalMinor_map, mul_comm]

private lemma leadingHomogeneousPart_add_of_totalDegree_lt {n d : ℕ}
    {A B : MvPolynomial (Fin n) ℝ} (hA : A ≠ 0) (hAhom : A.IsHomogeneous d)
    (hB : B.totalDegree < d) :
    (A + B).totalDegree = d ∧ leadingHomogeneousPart (A + B) = A := by
  have hdeg : (A + B).totalDegree = d := by
    apply le_antisymm
    · exact (MvPolynomial.totalDegree_add A B).trans (max_le hAhom.totalDegree_le hB.le)
    · obtain ⟨m, hm⟩ := MvPolynomial.exists_coeff_ne_zero hA
      have hm_supp : m ∈ A.support := MvPolynomial.mem_support_iff.mpr hm
      have hmd : ∑ x ∈ m.support, m x = d := (hAhom.degree_eq_sum_deg_support hm_supp).symm
      have hB0 : B.coeff m = 0 := MvPolynomial.coeff_eq_zero_of_totalDegree_lt (hmd.symm ▸ hB)
      have hABm : (A + B).coeff m ≠ 0 := by
        rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hB0, add_zero]; exact hm
      have hle := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hABm)
      simpa [Finsupp.sum, hmd] using hle
  refine ⟨hdeg, ?_⟩
  rw [leadingHomogeneousPart_def, hdeg, map_add, MvPolynomial.homogeneousComponent_eq_self hAhom,
    MvPolynomial.homogeneousComponent_eq_zero d B hB, add_zero]

/-- For any `T : Matrix (Fin m) (Fin m) ℝ` with `(-T).IsPMatrix` and entrywise nonnegative
`K : Matrix (Fin m) (Fin n) ℝ`, `kulkarniDetPoly T K` is nonzero, strictly positive at `0`, and
satisfies `HasNonnegLinearLeadingFactorization (kulkarniDetPoly T K)`. -/
theorem hasNonnegLinearLeadingFactorization_kulkarniDetPoly {m n : ℕ}
    {T : Matrix (Fin m) (Fin m) ℝ} {K : Matrix (Fin m) (Fin n) ℝ}
    (hT : (-T).IsPMatrix) (hK : K.IsEntrywiseNonneg) :
    kulkarniDetPoly T K ≠ 0 ∧
      0 < MvPolynomial.eval 0 (kulkarniDetPoly T K) ∧
      HasNonnegLinearLeadingFactorization (kulkarniDetPoly T K) := by
  classical
  have heval0 : 0 < MvPolynomial.eval 0 (kulkarniDetPoly T K) := by
    have hd0 : Matrix.diagonal ((0 : Fin m → ℝ)) = 0 := by ext i j; by_cases h : i = j <;> simp [h]
    rw [eval_kulkarniDetPoly, Matrix.mulVec_zero, hd0, add_zero]
    exact hT.det_pos
  have hne0 : kulkarniDetPoly T K ≠ 0 := fun h0 ↦ by simp [h0] at heval0
  refine ⟨hne0, heval0, ?_⟩
  let I : Finset (Fin m) := Finset.univ.filter fun i ↦ ∃ j, K i j ≠ 0
  let term : Finset (Fin m) → MvPolynomial (Fin n) ℝ := fun s ↦
    MvPolynomial.C ((-T).principalMinor sᶜ) * ∏ i ∈ s, linearForm (K i)
  have hdet_sum : kulkarniDetPoly T K = ∑ s ∈ I.powerset, term s := by
    rw [kulkarniDetPoly_eq_sum_principalMinor]; symm
    refine Finset.sum_subset (Finset.subset_univ _) fun s _ hsI ↦ ?_
    rw [Finset.mem_powerset] at hsI
    obtain ⟨i, his, hiI⟩ : ∃ i ∈ s, i ∉ I := Finset.not_subset.mp hsI
    have hi0 : linearForm (K i) = 0 := (linearForm_eq_zero_iff (K i)).mpr fun j ↦
      by_contra fun hne ↦ hiI (Finset.mem_filter.mpr ⟨Finset.mem_univ i, ⟨j, hne⟩⟩)
    change MvPolynomial.C ((-T).principalMinor sᶜ) * ∏ k ∈ s, linearForm (K k) = 0
    rw [Finset.prod_eq_zero his hi0, mul_zero]
  have hterm_homog : ∀ s : Finset (Fin m), (term s).IsHomogeneous s.card := fun s ↦ by
    have hp := MvPolynomial.IsHomogeneous.prod s (fun i ↦ linearForm (K i)) (fun _ ↦ 1)
      fun i _ ↦ isHomogeneous_linearForm (K i)
    rw [Finset.sum_const, smul_eq_mul, mul_one] at hp
    exact hp.C_mul _
  have hcI_pos : 0 < (-T).principalMinor Iᶜ := by
    rcases Iᶜ.eq_empty_or_nonempty with hempty | hnonempty
    · rw [hempty, Matrix.principalMinor_empty]; exact zero_lt_one
    · exact hT.principalMinor_pos hnonempty
  have htermI_ne : term I ≠ 0 := by
    refine mul_ne_zero (by simpa using hcI_pos.ne') (Finset.prod_ne_zero_iff.mpr fun i hi ↦ ?_)
    obtain ⟨j, hij⟩ := (Finset.mem_filter.mp hi).2
    exact mt (linearForm_eq_zero_iff (K i)).mp fun hall ↦ hij (hall j)
  have hsplit : kulkarniDetPoly T K = term I + ∑ s ∈ I.powerset.erase I, term s := by
    rw [hdet_sum, ← Finset.add_sum_erase _ _ (Finset.mem_powerset_self I)]
  have htop_eq : leadingHomogeneousPart (kulkarniDetPoly T K) = term I := by
    rcases Nat.eq_zero_or_pos I.card with hcard0 | hcard_pos
    · have hI0 : I = ∅ := Finset.card_eq_zero.mp hcard0
      rw [hI0] at hsplit ⊢
      simp only [Finset.powerset_empty, Finset.erase_singleton, Finset.sum_empty, add_zero]
        at hsplit
      rw [hsplit, leadingHomogeneousPart_eq_self_of_isHomogeneous (hterm_homog ∅)]
    · have hrest : (∑ s ∈ I.powerset.erase I, term s).totalDegree < I.card := by
        refine (MvPolynomial.totalDegree_finsetSum_le fun s hs ↦ ?_).trans_lt
          (Nat.sub_lt hcard_pos Nat.one_pos)
        have hlt : s.card < I.card := Finset.card_lt_card
          (lt_of_le_of_ne (Finset.mem_powerset.mp (Finset.mem_of_mem_erase hs))
            (Finset.ne_of_mem_erase hs))
        exact (hterm_homog s).totalDegree_le.trans (by omega)
      rw [hsplit]
      exact (leadingHomogeneousPart_add_of_totalDegree_lt htermI_ne (hterm_homog I) hrest).2
  let e : Fin I.card ≃ I :=
    Fintype.equivOfCardEq ((Fintype.card_fin I.card).trans (Fintype.card_coe I).symm)
  refine ⟨(-T).principalMinor Iᶜ, I.card, fun k ↦ K (e k).1, hcI_pos,
    fun k j ↦ hK.apply (e k).1 j, ?_⟩
  rw [htop_eq]
  dsimp only [term]
  rw [← Finset.prod_coe_sort I, ← Equiv.prod_comp e fun x : I ↦ linearForm (K x.1)]
  rfl

/-- Specialization of `hasNonnegLinearLeadingFactorization_kulkarniDetPoly` to nonsingular
M-matrices `(-T).IsNonsingularMMatrix`. -/
theorem hasNonnegLinearLeadingFactorization_kulkarniDetPoly_mMatrix {m n : ℕ}
    {T : Matrix (Fin m) (Fin m) ℝ} {K : Matrix (Fin m) (Fin n) ℝ}
    (hT : (-T).IsNonsingularMMatrix) (hK : K.IsEntrywiseNonneg) :
    kulkarniDetPoly T K ≠ 0 ∧
      0 < MvPolynomial.eval 0 (kulkarniDetPoly T K) ∧
      HasNonnegLinearLeadingFactorization (kulkarniDetPoly T K) :=
  hasNonnegLinearLeadingFactorization_kulkarniDetPoly hT.isPMatrix hK

/-! ### 3. Wishart trace matrices, positive-definite pencil, and quadratic non-factorization -/

/-- First `2 × 2` symmetric positive-definite Wishart trace matrix `H₁ = I₂`. -/
def wishartH1 : Matrix (Fin 2) (Fin 2) ℝ := 1

/-- Definitional expansion of `wishartH1`. -/
theorem wishartH1_def : wishartH1 = (1 : Matrix (Fin 2) (Fin 2) ℝ) := rfl

/-- Second `2 × 2` symmetric positive-definite Wishart trace matrix `H₂ = [[2, 1], [1, 2]]`. -/
def wishartH2 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 1], ![1, 2]]

/-- Definitional expansion of `wishartH2`. -/
theorem wishartH2_def : wishartH2 = Matrix.of ![![2, 1], ![1, 2]] := rfl

/-- Third `2 × 2` symmetric positive-definite Wishart trace matrix `H₃ = [[3, 0], [0, 1]]`. -/
def wishartH3 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![3, 0], ![0, 1]]

/-- Definitional expansion of `wishartH3`. -/
theorem wishartH3_def : wishartH3 = Matrix.of ![![3, 0], ![0, 1]] := rfl

/-- The triple `H = (H₁, H₂, H₃)` of `2 × 2` symmetric positive-definite Wishart trace matrices. -/
def wishartH : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ := ![wishartH1, wishartH2, wishartH3]

/-- Definitional expansion of `wishartH`. -/
theorem wishartH_def : wishartH = ![wishartH1, wishartH2, wishartH3] := rfl

@[simp, grind =] theorem wishartH_zero : wishartH 0 = wishartH1 := rfl
@[simp, grind =] theorem wishartH_one : wishartH 1 = wishartH2 := rfl
@[simp, grind =] theorem wishartH_two : wishartH 2 = wishartH3 := rfl

/-- The linear matrix pencil `H(a) = ∑ j : Fin 3, a j • H_j`. -/
def wishartPencil (a : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  ∑ j : Fin 3, a j • wishartH j

/-- Definitional expansion of `wishartPencil`. -/
theorem wishartPencil_def (a : Fin 3 → ℝ) :
    wishartPencil a = ∑ j : Fin 3, a j • wishartH j :=
  rfl

/-- Explicit entry formula for `wishartPencil a`. -/
theorem wishartPencil_eq (a : Fin 3 → ℝ) :
    wishartPencil a =
      Matrix.of ![![a 0 + 2 * a 1 + 3 * a 2, a 1], ![a 1, a 0 + 2 * a 1 + a 2]] := by
  ext i j
  rw [wishartPencil_def, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> simp [wishartH1, wishartH2, wishartH3] <;> ring

/-- Each Wishart trace matrix `wishartH j` is symmetric. -/
theorem isSymm_wishartH (j : Fin 3) : (wishartH j).IsSymm := by
  fin_cases j
  · exact Matrix.isSymm_one
  · ext r c; fin_cases r <;> fin_cases c <;> simp [wishartH, wishartH2]
  · ext r c; fin_cases r <;> fin_cases c <;> simp [wishartH, wishartH3]

/-- The matrix pencil `wishartPencil a` is symmetric for every `a : Fin 3 → ℝ`. -/
theorem isSymm_wishartPencil (a : Fin 3 → ℝ) : (wishartPencil a).IsSymm := by
  rw [Matrix.IsSymm, wishartPencil_def, Matrix.transpose_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [Matrix.transpose_smul, (isSymm_wishartH j).eq]

/-- Each Wishart trace matrix `wishartH j` is positive definite. -/
theorem posDef_wishartH (j : Fin 3) : (wishartH j).PosDef := by
  fin_cases j
  · exact Matrix.PosDef.one
  · change (wishartH 1).PosDef
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (Matrix.isHermitian_iff_isSymm.mpr (isSymm_wishartH 1)) fun x hx ↦ ?_
    have hxne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra h; push Not at h
      exact hx (funext fun i ↦ by fin_cases i <;> simp [h])
    have hquad : star x ⬝ᵥ (wishartH 1 *ᵥ x) = x 0 ^ 2 + x 1 ^ 2 + (x 0 + x 1) ^ 2 := by
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, wishartH, wishartH2]; ring
    rw [hquad]
    rcases hxne with h0 | h1
    · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (x 1), sq_nonneg (x 0 + x 1)]
    · nlinarith [sq_pos_of_ne_zero h1, sq_nonneg (x 0), sq_nonneg (x 0 + x 1)]
  · change (wishartH 2).PosDef
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (Matrix.isHermitian_iff_isSymm.mpr (isSymm_wishartH 2)) fun x hx ↦ ?_
    have hxne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra h; push Not at h
      exact hx (funext fun i ↦ by fin_cases i <;> simp [h])
    have hquad : star x ⬝ᵥ (wishartH 2 *ᵥ x) = 3 * x 0 ^ 2 + x 1 ^ 2 := by
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, wishartH, wishartH3]; ring
    rw [hquad]
    rcases hxne with h0 | h1
    · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (x 1)]
    · nlinarith [sq_pos_of_ne_zero h1, sq_nonneg (x 0)]

/-- Every nonzero nonnegative linear combination `wishartPencil a` (`a ≥ 0`, `a ≠ 0`) is positive
definite. -/
theorem posDef_wishartPencil {a : Fin 3 → ℝ} (ha : ∀ j, 0 ≤ a j) (hne : a ≠ 0) :
    (wishartPencil a).PosDef := by
  obtain ⟨j₀, hj₀_ne⟩ := Function.ne_iff.mp hne
  rw [wishartPencil_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
  exact ((posDef_wishartH j₀).smul (lt_of_le_of_ne (ha j₀) (Ne.symm hj₀_ne))).add_posSemidef
    (Matrix.posSemidef_sum _ fun j _ ↦ (posDef_wishartH j).posSemidef.smul (ha j))

/-- For every `a : Fin 3 → ℝ` with `∀ j, 0 ≤ a j` and `a ≠ 0`, `wishartPencil a` has strictly
positive real eigenvalues `λ₁, λ₂ > 0` such that
`(1 + u • wishartPencil a).det = (1 + u * λ₁) * (1 + u * λ₂)` for every `u : ℝ`. -/
theorem exists_pos_eigenvalues_det_one_add_smul_wishartPencil {a : Fin 3 → ℝ}
    (ha : ∀ j, 0 ≤ a j) (hne : a ≠ 0) :
    ∃ lam₁ lam₂ : ℝ, 0 < lam₁ ∧ 0 < lam₂ ∧
      ∀ u : ℝ, (1 + u • wishartPencil a).det = (1 + u * lam₁) * (1 + u * lam₂) := by
  have hPD : (wishartPencil a).PosDef := posDef_wishartPencil ha hne
  have hH : (wishartPencil a).IsHermitian := hPD.isHermitian
  refine ⟨hH.eigenvalues 0, hH.eigenvalues 1, hPD.eigenvalues_pos 0, hPD.eigenvalues_pos 1,
    fun u ↦ ?_⟩
  let U : Matrix (Fin 2) (Fin 2) ℝ := hH.eigenvectorUnitary
  have hUUstar : U * star U = 1 := Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hspec : wishartPencil a = U * Matrix.diagonal hH.eigenvalues * star U := by
    simpa [U, Unitary.conjStarAlgAut_apply] using hH.spectral_theorem
  have h1 : (1 : Matrix (Fin 2) (Fin 2) ℝ) = U * 1 * star U := by
    rw [Matrix.mul_one, hUUstar]
  have hmat : 1 + u • wishartPencil a =
      U * (1 + u • Matrix.diagonal hH.eigenvalues) * star U := by
    conv_lhs => rw [h1, hspec]
    ext i j
    simp [Matrix.mul_apply, Matrix.add_apply, Fin.sum_univ_two]
    ring
  have hdiag : (1 : Matrix (Fin 2) (Fin 2) ℝ) + u • Matrix.diagonal hH.eigenvalues =
      Matrix.diagonal (fun i : Fin 2 ↦ 1 + u * hH.eigenvalues i) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  rw [hmat, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul U (star U),
    hUUstar, Matrix.det_one, one_mul, hdiag, Matrix.det_diagonal, Fin.prod_univ_two]

/-- The trivariate Wishart determinant polynomial
`det(I₂ + ∑ j : Fin 3, X j • (wishartH j).map C)` in `MvPolynomial (Fin 3) ℝ`. -/
noncomputable def wishartDetPoly : MvPolynomial (Fin 3) ℝ :=
  (1 + ∑ j : Fin 3, (MvPolynomial.X j : MvPolynomial (Fin 3) ℝ) •
    (wishartH j).map MvPolynomial.C).det

/-- Definitional expansion of `wishartDetPoly`. -/
theorem wishartDetPoly_def :
    wishartDetPoly =
      (1 + ∑ j : Fin 3, (MvPolynomial.X j : MvPolynomial (Fin 3) ℝ) •
        (wishartH j).map MvPolynomial.C).det :=
  rfl

/-- The leading quadratic homogeneous form of `wishartDetPoly`:
`X₀² + 4 X₀ X₁ + 4 X₀ X₂ + 3 X₁² + 8 X₁ X₂ + 3 X₂²`. -/
noncomputable def wishartLeadingQuad : MvPolynomial (Fin 3) ℝ :=
  MvPolynomial.X 0 ^ 2 + 4 * MvPolynomial.X 0 * MvPolynomial.X 1 +
    4 * MvPolynomial.X 0 * MvPolynomial.X 2 + 3 * MvPolynomial.X 1 ^ 2 +
    8 * MvPolynomial.X 1 * MvPolynomial.X 2 + 3 * MvPolynomial.X 2 ^ 2

/-- Definitional expansion of `wishartLeadingQuad`. -/
theorem wishartLeadingQuad_def :
    wishartLeadingQuad =
      MvPolynomial.X 0 ^ 2 + 4 * MvPolynomial.X 0 * MvPolynomial.X 1 +
        4 * MvPolynomial.X 0 * MvPolynomial.X 2 + 3 * MvPolynomial.X 1 ^ 2 +
        8 * MvPolynomial.X 1 * MvPolynomial.X 2 + 3 * MvPolynomial.X 2 ^ 2 :=
  rfl

/-- Evaluating `wishartDetPoly` at `s : Fin 3 → ℝ` yields `(1 + wishartPencil s).det`. -/
@[simp, grind =]
theorem eval_wishartDetPoly (s : Fin 3 → ℝ) :
    MvPolynomial.eval s wishartDetPoly = (1 + wishartPencil s).det := by
  have hd := (MvPolynomial.eval s).map_det
    (1 + ∑ j : Fin 3, (MvPolynomial.X j : MvPolynomial (Fin 3) ℝ) •
      (wishartH j).map MvPolynomial.C)
  rw [wishartDetPoly_def, hd]
  congr 1; ext i k
  by_cases hik : i = k <;> simp [hik, wishartPencil_def, Fin.sum_univ_three]

/-- Expanded polynomial form of `wishartDetPoly`:
`1 + 2 X₀ + 4 X₁ + 4 X₂ + wishartLeadingQuad`. -/
theorem wishartDetPoly_eq_expanded :
    wishartDetPoly =
      1 + 2 * MvPolynomial.X 0 + 4 * MvPolynomial.X 1 + 4 * MvPolynomial.X 2 +
        wishartLeadingQuad := by
  apply MvPolynomial.funext; intro s
  rw [eval_wishartDetPoly, wishartPencil_eq, wishartLeadingQuad_def, Matrix.det_fin_two]
  simp [Matrix.add_apply]; ring

private lemma natLit_eq_C_ofNat (k : ℕ) [k.AtLeastTwo] :
    (ofNat(k) : MvPolynomial (Fin 3) ℝ) = MvPolynomial.C (ofNat(k) : ℝ) :=
  (Nat.cast_ofNat (R := MvPolynomial (Fin 3) ℝ)).symm.trans <|
    (MvPolynomial.C_eq_natCast k).symm.trans (congrArg MvPolynomial.C Nat.cast_ofNat)

/-- `wishartLeadingQuad` is homogeneous of degree `2`. -/
theorem isHomogeneous_wishartLeadingQuad : wishartLeadingQuad.IsHomogeneous 2 := by
  rw [wishartLeadingQuad_def]
  have hX (i : Fin 3) : (MvPolynomial.X i : MvPolynomial (Fin 3) ℝ).IsHomogeneous 1 :=
    MvPolynomial.isHomogeneous_X ℝ i
  have hsq (i : Fin 3) : (MvPolynomial.X i ^ 2 : MvPolynomial (Fin 3) ℝ).IsHomogeneous 2 :=
    MvPolynomial.isHomogeneous_X_pow (R := ℝ) i 2
  have h401 :
      (4 * MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 3) ℝ).IsHomogeneous 2 := by
    rw [natLit_eq_C_ofNat 4, mul_assoc]; exact ((hX 0).mul (hX 1)).C_mul 4
  have h402 :
      (4 * MvPolynomial.X 0 * MvPolynomial.X 2 : MvPolynomial (Fin 3) ℝ).IsHomogeneous 2 := by
    rw [natLit_eq_C_ofNat 4, mul_assoc]; exact ((hX 0).mul (hX 2)).C_mul 4
  have h31 : (3 * MvPolynomial.X 1 ^ 2 : MvPolynomial (Fin 3) ℝ).IsHomogeneous 2 := by
    rw [natLit_eq_C_ofNat 3]; exact (hsq 1).C_mul 3
  have h812 :
      (8 * MvPolynomial.X 1 * MvPolynomial.X 2 : MvPolynomial (Fin 3) ℝ).IsHomogeneous 2 := by
    rw [natLit_eq_C_ofNat 8, mul_assoc]; exact ((hX 1).mul (hX 2)).C_mul 8
  have h32 : (3 * MvPolynomial.X 2 ^ 2 : MvPolynomial (Fin 3) ℝ).IsHomogeneous 2 := by
    rw [natLit_eq_C_ofNat 3]; exact (hsq 2).C_mul 3
  exact (((((hsq 0).add h401).add h402).add h31).add h812).add h32

/-- `wishartLeadingQuad` is nonzero. -/
theorem wishartLeadingQuad_ne_zero : wishartLeadingQuad ≠ 0 := fun h0 ↦ by
  have hval : MvPolynomial.eval ![1, 0, 0] wishartLeadingQuad = 0 := by rw [h0, map_zero]
  rw [wishartLeadingQuad_def] at hval
  norm_num [MvPolynomial.eval_X] at hval

private lemma wishartDetPoly_low_totalDegree_lt :
    (1 + 2 * MvPolynomial.X 0 + 4 * MvPolynomial.X 1 + 4 * MvPolynomial.X 2 :
      MvPolynomial (Fin 3) ℝ).totalDegree < 2 := by
  have h20 : (2 * MvPolynomial.X 0 : MvPolynomial (Fin 3) ℝ).totalDegree ≤ 1 := by
    rw [natLit_eq_C_ofNat 2]; exact (MvPolynomial.isHomogeneous_C_mul_X (2 : ℝ) 0).totalDegree_le
  have h41 : (4 * MvPolynomial.X 1 : MvPolynomial (Fin 3) ℝ).totalDegree ≤ 1 := by
    rw [natLit_eq_C_ofNat 4]; exact (MvPolynomial.isHomogeneous_C_mul_X (4 : ℝ) 1).totalDegree_le
  have h42 : (4 * MvPolynomial.X 2 : MvPolynomial (Fin 3) ℝ).totalDegree ≤ 1 := by
    rw [natLit_eq_C_ofNat 4]; exact (MvPolynomial.isHomogeneous_C_mul_X (4 : ℝ) 2).totalDegree_le
  have hle : (1 + 2 * MvPolynomial.X 0 + 4 * MvPolynomial.X 1 + 4 * MvPolynomial.X 2 :
      MvPolynomial (Fin 3) ℝ).totalDegree ≤ 1 :=
    (MvPolynomial.totalDegree_add _ _).trans (max_le
      ((MvPolynomial.totalDegree_add _ _).trans (max_le
        ((MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) h20)) h41)) h42)
  omega

/-- `wishartDetPoly` has total degree `2`. -/
theorem totalDegree_wishartDetPoly : wishartDetPoly.totalDegree = 2 := by
  rw [wishartDetPoly_eq_expanded, add_comm]
  exact (leadingHomogeneousPart_add_of_totalDegree_lt wishartLeadingQuad_ne_zero
    isHomogeneous_wishartLeadingQuad wishartDetPoly_low_totalDegree_lt).1

/-- The leading homogeneous part of `wishartDetPoly` equals `wishartLeadingQuad`. -/
@[simp, grind =]
theorem leadingHomogeneousPart_wishartDetPoly :
    leadingHomogeneousPart wishartDetPoly = wishartLeadingQuad := by
  rw [wishartDetPoly_eq_expanded, add_comm]
  exact (leadingHomogeneousPart_add_of_totalDegree_lt wishartLeadingQuad_ne_zero
    isHomogeneous_wishartLeadingQuad wishartDetPoly_low_totalDegree_lt).2

/-- `wishartDetPoly` is nonzero. -/
theorem wishartDetPoly_ne_zero : wishartDetPoly ≠ 0 := fun h0 ↦ by
  have := totalDegree_wishartDetPoly; rw [h0, MvPolynomial.totalDegree_zero] at this; omega

private lemma eq_of_isHomogeneous_one {p : MvPolynomial (Fin 3) ℝ} (hp : p.IsHomogeneous 1) :
    p = MvPolynomial.C (p.coeff (Finsupp.single 0 1)) * MvPolynomial.X 0 +
      MvPolynomial.C (p.coeff (Finsupp.single 1 1)) * MvPolynomial.X 1 +
      MvPolynomial.C (p.coeff (Finsupp.single 2 1)) * MvPolynomial.X 2 := by
  ext d
  by_cases hd : d.degree = 1
  · have hex : ∃ i : Fin 3, d = Finsupp.single i 1 := by
      rw [Finsupp.degree_apply] at hd
      have hne : d.support.Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        simp [hempty] at hd
      obtain ⟨i, hi⟩ := hne
      refine ⟨i, ?_⟩
      have hpos : 0 < d i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
      have hle : d i ≤ 1 := hd ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi
      have hdi : d i = 1 := by omega
      ext j
      by_cases hji : j = i
      · subst hji; simp [hdi]
      · rw [Finsupp.single_eq_of_ne hji]
        by_contra hj0
        have hjmem : j ∈ d.support := Finsupp.mem_support_iff.mpr hj0
        have hjpos : 0 < d j := Nat.pos_of_ne_zero hj0
        have hsum2 : d i + d j ≤ ∑ k ∈ d.support, d k := by
          rw [← Finset.sum_pair (Ne.symm hji)]
          refine Finset.sum_le_sum_of_subset fun k hk ↦ ?_
          simp only [Finset.mem_insert, Finset.mem_singleton] at hk
          rcases hk with rfl | rfl <;> assumption
        omega
    obtain ⟨i, rfl⟩ := hex
    fin_cases i <;>
      simp [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, Finsupp.single_left_inj one_ne_zero]
  · rw [hp.coeff_eq_zero hd]
    have hd_ne (i : Fin 3) : Finsupp.single i 1 ≠ d := by rintro rfl; simp at hd
    simp [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, hd_ne 0, hd_ne 1, hd_ne 2]

/-- `wishartLeadingQuad` cannot be written as the product of two degree-`1` polynomials in
`MvPolynomial (Fin 3) ℝ`. -/
theorem not_exists_mul_totalDegree_one_eq_wishartLeadingQuad :
    ¬ ∃ L₁ L₂ : MvPolynomial (Fin 3) ℝ,
      L₁.totalDegree = 1 ∧ L₂.totalDegree = 1 ∧ L₁ * L₂ = wishartLeadingQuad := by
  rintro ⟨L₁, L₂, hdeg1, hdeg2, hmul⟩
  have htop := leadingHomogeneousPart_mul L₁ L₂
  rw [hmul, leadingHomogeneousPart_eq_self_of_isHomogeneous isHomogeneous_wishartLeadingQuad]
    at htop
  set M₁ := leadingHomogeneousPart L₁
  set M₂ := leadingHomogeneousPart L₂
  have hM1_eq : M₁ =
      MvPolynomial.C (M₁.coeff (Finsupp.single 0 1)) * MvPolynomial.X 0 +
      MvPolynomial.C (M₁.coeff (Finsupp.single 1 1)) * MvPolynomial.X 1 +
      MvPolynomial.C (M₁.coeff (Finsupp.single 2 1)) * MvPolynomial.X 2 :=
    eq_of_isHomogeneous_one (hdeg1 ▸ isHomogeneous_leadingHomogeneousPart L₁)
  have hM2_eq : M₂ =
      MvPolynomial.C (M₂.coeff (Finsupp.single 0 1)) * MvPolynomial.X 0 +
      MvPolynomial.C (M₂.coeff (Finsupp.single 1 1)) * MvPolynomial.X 1 +
      MvPolynomial.C (M₂.coeff (Finsupp.single 2 1)) * MvPolynomial.X 2 :=
    eq_of_isHomogeneous_one (hdeg2 ▸ isHomogeneous_leadingHomogeneousPart L₂)
  set a₀ := M₁.coeff (Finsupp.single 0 1)
  set a₁ := M₁.coeff (Finsupp.single 1 1)
  set a₂ := M₁.coeff (Finsupp.single 2 1)
  set b₀ := M₂.coeff (Finsupp.single 0 1)
  set b₁ := M₂.coeff (Finsupp.single 1 1)
  set b₂ := M₂.coeff (Finsupp.single 2 1)
  have heval : ∀ x y z : ℝ,
      (a₀ * x + a₁ * y + a₂ * z) * (b₀ * x + b₁ * y + b₂ * z) =
        x ^ 2 + 4 * x * y + 4 * x * z + 3 * y ^ 2 + 8 * y * z + 3 * z ^ 2 := fun x y z ↦ by
    have h := congrArg (MvPolynomial.eval ![x, y, z]) htop.symm
    rw [map_mul, hM1_eq, hM2_eq, wishartLeadingQuad_def] at h
    simp only [map_add, map_mul, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one] at h
    norm_num at h
    exact h
  have hab0 : a₀ * b₀ = 1 := by simpa using heval 1 0 0
  have ha0 : a₀ ≠ 0 := left_ne_zero_of_mul (by linarith [hab0])
  let u : ℝ := a₁ / a₀
  let v : ℝ := a₂ / a₀
  let r : ℝ := b₁ * a₀
  let t : ℝ := b₂ * a₀
  have hur_eq : ∀ x y z : ℝ,
      (x + u * y + v * z) * (x + r * y + t * z) =
        x ^ 2 + 4 * x * y + 4 * x * z + 3 * y ^ 2 + 8 * y * z + 3 * z ^ 2 := fun x y z ↦ by
    have h1 : a₀ * (x + u * y + v * z) = a₀ * x + a₁ * y + a₂ * z := by
      dsimp [u, v]; field_simp [ha0]
    have h2 : x + r * y + t * z = a₀ * (b₀ * x + b₁ * y + b₂ * z) := by
      dsimp [r, t]
      calc x + b₁ * a₀ * y + b₂ * a₀ * z
          = (a₀ * b₀) * x + a₀ * b₁ * y + a₀ * b₂ * z := by rw [hab0]; ring
        _ = a₀ * (b₀ * x + b₁ * y + b₂ * z) := by ring
    exact mul_left_cancel₀ ha0 <| by
      calc a₀ * ((x + u * y + v * z) * (x + r * y + t * z))
          = (a₀ * (x + u * y + v * z)) * (x + r * y + t * z) := by ring
        _ = (a₀ * x + a₁ * y + a₂ * z) * (a₀ * (b₀ * x + b₁ * y + b₂ * z)) := by rw [h1, h2]
        _ = a₀ * ((a₀ * x + a₁ * y + a₂ * z) * (b₀ * x + b₁ * y + b₂ * z)) := by ring
        _ = a₀ * (x ^ 2 + 4 * x * y + 4 * x * z + 3 * y ^ 2 + 8 * y * z + 3 * z ^ 2) := by
            rw [heval]
  have hur_prod : u * r = 3 := by simpa using hur_eq 0 1 0
  have hvt_prod : v * t = 3 := by simpa using hur_eq 0 0 1
  have hur_sum : u + r = 4 := by linarith [hur_eq 1 1 0, hur_prod]
  have hvt_sum : v + t = 4 := by linarith [hur_eq 1 0 1, hvt_prod]
  have hutvr : u * t + v * r = 8 := by linarith [hur_eq 0 1 1, hur_prod, hvt_prod]
  have hu_cases : u = 1 ∧ r = 3 ∨ u = 3 ∧ r = 1 := by
    have hr_eq : r = 4 - u := by linarith [hur_sum]
    have hfac : (u - 1) * (u - 3) = 0 := by
      have hp : u * (4 - u) = 3 := by rwa [hr_eq] at hur_prod
      linarith [hp]
    rcases mul_eq_zero.mp hfac with hu1 | hu3
    · exact Or.inl ⟨by linarith, by linarith⟩
    · exact Or.inr ⟨by linarith, by linarith⟩
  have hv_cases : v = 1 ∧ t = 3 ∨ v = 3 ∧ t = 1 := by
    have ht_eq : t = 4 - v := by linarith [hvt_sum]
    have hfac : (v - 1) * (v - 3) = 0 := by
      have hp : v * (4 - v) = 3 := by rwa [ht_eq] at hvt_prod
      linarith [hp]
    rcases mul_eq_zero.mp hfac with hv1 | hv3
    · exact Or.inl ⟨by linarith, by linarith⟩
    · exact Or.inr ⟨by linarith, by linarith⟩
  rcases hu_cases with ⟨hu, hr⟩ | ⟨hu, hr⟩ <;>
    rcases hv_cases with ⟨hv, ht⟩ <;>
    nlinarith

/-- No nonzero scalar multiple `C c * wishartDetPoly` (`c ≠ 0`) admits a nonnegative linear
leading factorization. -/
theorem not_hasNonnegLinearLeadingFactorization_C_mul_wishartDetPoly (c : ℝ) (hc : c ≠ 0) :
    ¬ HasNonnegLinearLeadingFactorization (MvPolynomial.C c * wishartDetPoly) := by
  rintro ⟨c₀, ν, lam, hc₀, _, htop⟩
  rw [leadingHomogeneousPart_mul, leadingHomogeneousPart_C,
    leadingHomogeneousPart_wishartDetPoly] at htop
  have htop' : MvPolynomial.C c * wishartLeadingQuad =
      MvPolynomial.C c₀ * ∏ i : Fin ν, linearForm (lam i) := htop
  have hquad_ne : MvPolynomial.C c * wishartLeadingQuad ≠ 0 :=
    mul_ne_zero (by simpa using hc) wishartLeadingQuad_ne_zero
  have hlin_ne : ∀ i : Fin ν, linearForm (lam i) ≠ 0 := fun i hi ↦ hquad_ne <| by
    rw [htop', Finset.prod_eq_zero (Finset.mem_univ i) hi, mul_zero]
  have hrhs_hom :
      (MvPolynomial.C c₀ * ∏ i : Fin ν, linearForm (lam i)).IsHomogeneous ν := by
    have hp := MvPolynomial.IsHomogeneous.prod Finset.univ (fun i ↦ linearForm (lam i))
      (fun _ ↦ 1) fun i _ ↦ isHomogeneous_linearForm (lam i)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hp
    exact hp.C_mul c₀
  have hlhs_hom : (MvPolynomial.C c * wishartLeadingQuad).IsHomogeneous 2 :=
    isHomogeneous_wishartLeadingQuad.C_mul c
  have hν : ν = 2 := by
    have hrhs_hom' : (MvPolynomial.C c * wishartLeadingQuad).IsHomogeneous ν :=
      htop'.symm ▸ hrhs_hom
    exact (hlhs_hom.inj_right hrhs_hom' hquad_ne).symm
  subst hν
  apply not_exists_mul_totalDegree_one_eq_wishartLeadingQuad
  let L₁ : MvPolynomial (Fin 3) ℝ := MvPolynomial.C (c⁻¹ * c₀) * linearForm (lam 0)
  let L₂ : MvPolynomial (Fin 3) ℝ := linearForm (lam 1)
  have hL1_ne : L₁ ≠ 0 :=
    mul_ne_zero (by simpa using mul_ne_zero (inv_ne_zero hc) hc₀.ne') (hlin_ne 0)
  refine ⟨L₁, L₂, ((isHomogeneous_linearForm (lam 0)).C_mul (c⁻¹ * c₀)).totalDegree hL1_ne,
    (isHomogeneous_linearForm (lam 1)).totalDegree (hlin_ne 1), ?_⟩
  rw [Fin.prod_univ_two] at htop'
  have hcinv : MvPolynomial.C c⁻¹ * MvPolynomial.C c = (1 : MvPolynomial (Fin 3) ℝ) := by
    rw [← map_mul, inv_mul_cancel₀ hc, map_one]
  calc L₁ * L₂
      = MvPolynomial.C c⁻¹ * (MvPolynomial.C c₀ * (linearForm (lam 0) * linearForm (lam 1))) := by
        dsimp [L₁, L₂]; rw [← mul_assoc, ← mul_assoc, ← map_mul]
    _ = MvPolynomial.C c⁻¹ * (MvPolynomial.C c * wishartLeadingQuad) := by rw [← htop']
    _ = wishartLeadingQuad := by rw [← mul_assoc, hcinv, one_mul]

/-! ### 4. Symmetric-to-trace coordinate linear equivalence and cone geometry -/

/-- The Wishart trace coordinate map `z ↦ (Tr(H₁ z), Tr(H₂ z), Tr(H₃ z))` on the `3`-dimensional
subspace of `2 × 2` real symmetric matrices. -/
def wishartTraceMap
    (z : selfAdjoint.submodule ℝ (Matrix (Fin 2) (Fin 2) ℝ)) : Fin 3 → ℝ :=
  fun j ↦ (wishartH j * (z : Matrix (Fin 2) (Fin 2) ℝ)).trace

/-- Definitional expansion of `wishartTraceMap`. -/
theorem wishartTraceMap_def (z : selfAdjoint.submodule ℝ (Matrix (Fin 2) (Fin 2) ℝ)) :
    wishartTraceMap z = fun j ↦ (wishartH j * (z : Matrix (Fin 2) (Fin 2) ℝ)).trace :=
  rfl

/-- Coordinate evaluation of `wishartTraceMap`. -/
@[simp, grind =]
theorem wishartTraceMap_apply (z : selfAdjoint.submodule ℝ (Matrix (Fin 2) (Fin 2) ℝ))
    (j : Fin 3) :
    wishartTraceMap z j = (wishartH j * (z : Matrix (Fin 2) (Fin 2) ℝ)).trace :=
  rfl

/-- Explicit entrywise formulas for `wishartTraceMap z` in terms of `z₀₀, z₀₁, z₁₁`. -/
theorem wishartTraceMap_zero_eq (z : selfAdjoint.submodule ℝ (Matrix (Fin 2) (Fin 2) ℝ)) :
    wishartTraceMap z 0 =
      (z : Matrix (Fin 2) (Fin 2) ℝ) 0 0 + (z : Matrix (Fin 2) (Fin 2) ℝ) 1 1 := by
  simp [wishartTraceMap, wishartH, wishartH1, Matrix.trace, Fin.sum_univ_two]

theorem wishartTraceMap_one_eq (z : selfAdjoint.submodule ℝ (Matrix (Fin 2) (Fin 2) ℝ)) :
    wishartTraceMap z 1 =
      2 * (z : Matrix (Fin 2) (Fin 2) ℝ) 0 0 + 2 * (z : Matrix (Fin 2) (Fin 2) ℝ) 1 1 +
        2 * (z : Matrix (Fin 2) (Fin 2) ℝ) 0 1 := by
  have hsymm : (z : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = (z : Matrix (Fin 2) (Fin 2) ℝ) 0 1 :=
    selfAdjoint.coe_apply_comm z 1 0
  simp only [wishartTraceMap_apply, wishartH_one, wishartH2, Matrix.trace, Matrix.diag_apply,
    Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [hsymm]; ring

theorem wishartTraceMap_two_eq (z : selfAdjoint.submodule ℝ (Matrix (Fin 2) (Fin 2) ℝ)) :
    wishartTraceMap z 2 =
      3 * (z : Matrix (Fin 2) (Fin 2) ℝ) 0 0 + (z : Matrix (Fin 2) (Fin 2) ℝ) 1 1 := by
  simp only [wishartTraceMap_apply, wishartH_two, wishartH3, Matrix.trace, Matrix.diag_apply,
    Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- Projection pairing identity `a ⬝ᵥ wishartTraceMap z = (wishartPencil a * z).trace`. -/
theorem dotProduct_wishartTraceMap (a : Fin 3 → ℝ)
    (z : selfAdjoint.submodule ℝ (Matrix (Fin 2) (Fin 2) ℝ)) :
    a ⬝ᵥ wishartTraceMap z = (wishartPencil a * (z : Matrix (Fin 2) (Fin 2) ℝ)).trace := by
  rw [dotProduct, wishartPencil_def, Matrix.sum_mul, Matrix.trace_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, wishartTraceMap_apply]

/-- The quadratic discriminant form
`-7 x₀² - x₁² - x₂² + 4 x₀ x₁ + 4 x₀ x₂` describing `4 * det(z(x))` on `ℝ^3`. -/
def wishartQuadDisc (x : Fin 3 → ℝ) : ℝ :=
  -7 * x 0 ^ 2 - x 1 ^ 2 - x 2 ^ 2 + 4 * x 0 * x 1 + 4 * x 0 * x 2

/-- Definitional expansion of `wishartQuadDisc`. -/
theorem wishartQuadDisc_def (x : Fin 3 → ℝ) :
    wishartQuadDisc x = -7 * x 0 ^ 2 - x 1 ^ 2 - x 2 ^ 2 + 4 * x 0 * x 1 + 4 * x 0 * x 2 :=
  rfl

/-- Sum-of-squares completion of `wishartQuadDisc`:
`wishartQuadDisc x = x₀² - (x₁ - 2 x₀)² - (x₂ - 2 x₀)²`. -/
theorem wishartQuadDisc_eq_sq_sub (x : Fin 3 → ℝ) :
    wishartQuadDisc x = x 0 ^ 2 - (x 1 - 2 * x 0) ^ 2 - (x 2 - 2 * x 0) ^ 2 := by
  rw [wishartQuadDisc_def]; ring

/-- Continuous linear equivalence between the `2 × 2` symmetric-matrix subspace and `Fin 3 → ℝ`
given by `wishartTraceMap` in the forward direction and the explicit symmetric reconstruction
`((x₂ - x₀)/2, (x₁ - 2 x₀)/2; (x₁ - 2 x₀)/2, (3 x₀ - x₂)/2)` in the inverse direction. -/
noncomputable def wishartTraceCoordEquiv :
    selfAdjoint.submodule ℝ (Matrix (Fin 2) (Fin 2) ℝ) ≃L[ℝ] (Fin 3 → ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := wishartTraceMap
      map_add' := fun z₁ z₂ ↦ by funext j; simp [wishartTraceMap, Matrix.mul_add, Matrix.trace_add]
      map_smul' := fun c z ↦ by funext j; simp [wishartTraceMap, Matrix.trace_smul]
      invFun := fun x ↦
        ⟨Matrix.of ![![(x 2 - x 0) / 2, (x 1 - 2 * x 0) / 2],
            ![(x 1 - 2 * x 0) / 2, (3 * x 0 - x 2) / 2]],
          Matrix.isHermitian_iff_isSelfAdjoint.mp <| by
            rw [Matrix.isHermitian_iff_isSymm]
            ext i j; fin_cases i <;> fin_cases j <;> simp⟩
      left_inv := fun z ↦ by
        apply Subtype.ext
        have hsymm : (z : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = (z : Matrix (Fin 2) (Fin 2) ℝ) 0 1 :=
          selfAdjoint.coe_apply_comm z 1 0
        have hx0 := wishartTraceMap_zero_eq z
        have hx1 := wishartTraceMap_one_eq z
        have hx2 := wishartTraceMap_two_eq z
        ext i j
        fin_cases i <;> fin_cases j
        · change (wishartTraceMap z 2 - wishartTraceMap z 0) / 2 =
            (z : Matrix (Fin 2) (Fin 2) ℝ) 0 0
          linarith
        · change (wishartTraceMap z 1 - 2 * wishartTraceMap z 0) / 2 =
            (z : Matrix (Fin 2) (Fin 2) ℝ) 0 1
          linarith
        · change (wishartTraceMap z 1 - 2 * wishartTraceMap z 0) / 2 =
            (z : Matrix (Fin 2) (Fin 2) ℝ) 1 0
          linarith
        · change (3 * wishartTraceMap z 0 - wishartTraceMap z 2) / 2 =
            (z : Matrix (Fin 2) (Fin 2) ℝ) 1 1
          linarith
      right_inv := fun x ↦ by
        let z : selfAdjoint.submodule ℝ (Matrix (Fin 2) (Fin 2) ℝ) :=
          ⟨Matrix.of ![![(x 2 - x 0) / 2, (x 1 - 2 * x 0) / 2],
              ![(x 1 - 2 * x 0) / 2, (3 * x 0 - x 2) / 2]],
            Matrix.isHermitian_iff_isSelfAdjoint.mp <| by
              rw [Matrix.isHermitian_iff_isSymm]
              ext i j; fin_cases i <;> fin_cases j <;> simp⟩
        change wishartTraceMap z = x
        funext j
        fin_cases j
        · change wishartTraceMap z 0 = x 0
          rw [wishartTraceMap_zero_eq]; simp [z]; ring
        · change wishartTraceMap z 1 = x 1
          rw [wishartTraceMap_one_eq]; simp [z]; ring
        · change wishartTraceMap z 2 = x 2
          rw [wishartTraceMap_two_eq]; simp [z]; ring }

/-- Forward application of `wishartTraceCoordEquiv` equals `wishartTraceMap`. -/
@[simp, grind =]
theorem wishartTraceCoordEquiv_apply (z : selfAdjoint.submodule ℝ (Matrix (Fin 2) (Fin 2) ℝ)) :
    wishartTraceCoordEquiv z = wishartTraceMap z :=
  rfl

/-- Underlying matrix of `wishartTraceCoordEquiv.symm x`. -/
@[simp, grind =]
theorem coe_wishartTraceCoordEquiv_symm_apply (x : Fin 3 → ℝ) :
    (wishartTraceCoordEquiv.symm x : Matrix (Fin 2) (Fin 2) ℝ) =
      Matrix.of ![![(x 2 - x 0) / 2, (x 1 - 2 * x 0) / 2],
        ![(x 1 - 2 * x 0) / 2, (3 * x 0 - x 2) / 2]] := by
  ext i j; rfl

/-- The trace of `z` equals the first coordinate `wishartTraceCoordEquiv z 0`. -/
theorem trace_eq_wishartTraceCoordEquiv_zero
    (z : selfAdjoint.submodule ℝ (Matrix (Fin 2) (Fin 2) ℝ)) :
    (z : Matrix (Fin 2) (Fin 2) ℝ).trace = wishartTraceCoordEquiv z 0 := by
  rw [wishartTraceCoordEquiv_apply, wishartTraceMap_zero_eq, Matrix.trace, Fin.sum_univ_two]
  rfl

/-- Trace formula for the inverse coordinate map `wishartTraceCoordEquiv.symm x`. -/
theorem trace_wishartTraceCoordEquiv_symm (x : Fin 3 → ℝ) :
    (wishartTraceCoordEquiv.symm x : Matrix (Fin 2) (Fin 2) ℝ).trace = x 0 := by
  rw [trace_eq_wishartTraceCoordEquiv_zero, wishartTraceCoordEquiv.apply_symm_apply]

/-- Four times the determinant of `z` equals `wishartQuadDisc (wishartTraceCoordEquiv z)`. -/
theorem four_mul_det_eq_wishartQuadDisc
    (z : selfAdjoint.submodule ℝ (Matrix (Fin 2) (Fin 2) ℝ)) :
    4 * (z : Matrix (Fin 2) (Fin 2) ℝ).det = wishartQuadDisc (wishartTraceCoordEquiv z) := by
  have hsymm : (z : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = (z : Matrix (Fin 2) (Fin 2) ℝ) 0 1 :=
    selfAdjoint.coe_apply_comm z 1 0
  rw [Matrix.det_fin_two, hsymm, wishartQuadDisc_def, wishartTraceCoordEquiv_apply,
    wishartTraceMap_zero_eq, wishartTraceMap_one_eq, wishartTraceMap_two_eq]
  ring

/-- Determinant formula for the inverse coordinate map `wishartTraceCoordEquiv.symm x`. -/
theorem four_mul_det_wishartTraceCoordEquiv_symm (x : Fin 3 → ℝ) :
    4 * (wishartTraceCoordEquiv.symm x : Matrix (Fin 2) (Fin 2) ℝ).det = wishartQuadDisc x := by
  rw [four_mul_det_eq_wishartQuadDisc, wishartTraceCoordEquiv.apply_symm_apply]

/-- A `2 × 2` symmetric matrix `z` is positive definite if and only if
`0 < wishartTraceCoordEquiv z 0` and `0 < wishartQuadDisc (wishartTraceCoordEquiv z)`. -/
theorem posDef_iff_wishartTraceCoordEquiv
    (z : selfAdjoint.submodule ℝ (Matrix (Fin 2) (Fin 2) ℝ)) :
    (z : Matrix (Fin 2) (Fin 2) ℝ).PosDef ↔
      0 < wishartTraceCoordEquiv z 0 ∧ 0 < wishartQuadDisc (wishartTraceCoordEquiv z) := by
  rw [← trace_eq_wishartTraceCoordEquiv_zero, ← four_mul_det_eq_wishartQuadDisc]
  constructor
  · intro hz; exact ⟨hz.trace_pos, by linarith [hz.det_pos]⟩
  · rintro ⟨htr, hdet4⟩
    set A : Matrix (Fin 2) (Fin 2) ℝ := (z : Matrix (Fin 2) (Fin 2) ℝ)
    have hdet : 0 < A.det := by linarith
    have hsymm : A 1 0 = A 0 1 := selfAdjoint.coe_apply_comm z 1 0
    have hdet_eq : A 0 0 * A 1 1 - A 0 1 ^ 2 = A.det := by rw [Matrix.det_fin_two, hsymm]; ring
    have htr_eq : A 0 0 + A 1 1 = A.trace := by rw [Matrix.trace, Fin.sum_univ_two]; rfl
    have ha00 : 0 < A 0 0 := by
      have hmul : 0 < A 0 0 * A 1 1 := by nlinarith [sq_nonneg (A 0 1), hdet_eq, hdet]
      by_contra hle; push Not at hle
      have ha11 : A 1 1 < 0 := by
        rcases eq_or_lt_of_le hle with h0 | hneg
        · rw [h0, zero_mul] at hmul; exact absurd hmul (lt_irrefl 0)
        · exact neg_of_mul_pos_right hmul hle
      linarith [htr_eq, htr]
    refine Matrix.PosDef.of_dotProduct_mulVec_pos (selfAdjoint.isHermitian_coe z) fun v hv ↦ ?_
    have hvne : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
      by_contra h; push Not at h
      exact hv (funext fun i ↦ by fin_cases i <;> simp [h])
    have hquad : A 0 0 * (star v ⬝ᵥ (A *ᵥ v)) =
        (A 0 0 * v 0 + A 0 1 * v 1) ^ 2 + A.det * v 1 ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, star_trivial, hsymm, ← hdet_eq]
      ring
    have hpos_mul : 0 < A 0 0 * (star v ⬝ᵥ (A *ᵥ v)) := by
      rw [hquad]
      rcases eq_or_ne (v 1) 0 with hv10 | hv1ne
      · have hv0ne : v 0 ≠ 0 := hvne.resolve_right (not_not.mpr hv10)
        rw [hv10, mul_zero, add_zero, zero_pow two_ne_zero, mul_zero, add_zero]
        exact sq_pos_of_ne_zero (mul_ne_zero ha00.ne' hv0ne)
      · nlinarith [sq_nonneg (A 0 0 * v 0 + A 0 1 * v 1), mul_pos hdet (sq_pos_of_ne_zero hv1ne)]
    exact pos_of_mul_pos_right hpos_mul ha00.le

/-- Positive-definiteness characterization for `wishartTraceCoordEquiv.symm x`. -/
theorem posDef_wishartTraceCoordEquiv_symm_iff (x : Fin 3 → ℝ) :
    (wishartTraceCoordEquiv.symm x : Matrix (Fin 2) (Fin 2) ℝ).PosDef ↔
      0 < x 0 ∧ 0 < wishartQuadDisc x := by
  rw [posDef_iff_wishartTraceCoordEquiv, wishartTraceCoordEquiv.apply_symm_apply]

/-- A `2 × 2` symmetric matrix `z` is positive semidefinite if and only if
`0 ≤ wishartTraceCoordEquiv z 0` and `0 ≤ wishartQuadDisc (wishartTraceCoordEquiv z)`. -/
theorem posSemidef_iff_wishartTraceCoordEquiv
    (z : selfAdjoint.submodule ℝ (Matrix (Fin 2) (Fin 2) ℝ)) :
    (z : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef ↔
      0 ≤ wishartTraceCoordEquiv z 0 ∧ 0 ≤ wishartQuadDisc (wishartTraceCoordEquiv z) := by
  rw [← trace_eq_wishartTraceCoordEquiv_zero, ← four_mul_det_eq_wishartQuadDisc]
  constructor
  · intro hz; exact ⟨hz.trace_nonneg, by linarith [hz.det_nonneg]⟩
  · rintro ⟨htr, hdet4⟩
    set A : Matrix (Fin 2) (Fin 2) ℝ := (z : Matrix (Fin 2) (Fin 2) ℝ)
    have hdet : 0 ≤ A.det := by linarith
    have hsymm : A 1 0 = A 0 1 := selfAdjoint.coe_apply_comm z 1 0
    have hdet_eq : A 0 0 * A 1 1 - A 0 1 ^ 2 = A.det := by rw [Matrix.det_fin_two, hsymm]; ring
    have htr_eq : A 0 0 + A 1 1 = A.trace := by rw [Matrix.trace, Fin.sum_univ_two]; rfl
    have ha00 : 0 ≤ A 0 0 := by
      by_contra hneg; push Not at hneg
      have hmul : 0 ≤ A 0 0 * A 1 1 := by nlinarith [sq_nonneg (A 0 1), hdet_eq, hdet]
      linarith [nonpos_of_mul_nonneg_right hmul hneg, htr_eq, htr]
    have ha11 : 0 ≤ A 1 1 := by
      by_contra hneg; push Not at hneg
      have hmul : 0 ≤ A 0 0 * A 1 1 := by nlinarith [sq_nonneg (A 0 1), hdet_eq, hdet]
      linarith [nonpos_of_mul_nonneg_left hmul hneg, htr_eq, htr]
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (selfAdjoint.isHermitian_coe z) fun v ↦ ?_
    rcases eq_or_lt_of_le ha00 with ha00_zero | ha00_pos
    · have ha01_zero : A 0 1 = 0 :=
        sq_eq_zero_iff.mp (le_antisymm (by nlinarith [ha00_zero, hdet_eq, hdet]) (sq_nonneg _))
      have hquad0 : star v ⬝ᵥ (A *ᵥ v) = A 1 1 * v 1 ^ 2 := by
        simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, star_trivial, hsymm, ← ha00_zero,
          ha01_zero]; ring
      rw [hquad0]; exact mul_nonneg ha11 (sq_nonneg _)
    · have hquad : A 0 0 * (star v ⬝ᵥ (A *ᵥ v)) =
          (A 0 0 * v 0 + A 0 1 * v 1) ^ 2 + A.det * v 1 ^ 2 := by
        simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, star_trivial, hsymm, ← hdet_eq]
        ring
      exact nonneg_of_mul_nonneg_right
        (hquad ▸ add_nonneg (sq_nonneg _) (mul_nonneg hdet (sq_nonneg _))) ha00_pos

/-- Cone bounds: whenever `0 ≤ x 0` and `0 ≤ wishartQuadDisc x`, one has `x 0 ≤ x 1 ≤ 3 * x 0` and
`x 0 ≤ x 2 ≤ 3 * x 0`. -/
theorem bounds_of_wishartQuadDisc_nonneg {x : Fin 3 → ℝ} (hx0 : 0 ≤ x 0)
    (hdisc : 0 ≤ wishartQuadDisc x) :
    (x 0 ≤ x 1 ∧ x 1 ≤ 3 * x 0) ∧ (x 0 ≤ x 2 ∧ x 2 ≤ 3 * x 0) := by
  rw [wishartQuadDisc_eq_sq_sub] at hdisc
  have h1sq : (x 1 - 2 * x 0) ^ 2 ≤ x 0 ^ 2 := by nlinarith [sq_nonneg (x 2 - 2 * x 0)]
  have h2sq : (x 2 - 2 * x 0) ^ 2 ≤ x 0 ^ 2 := by nlinarith [sq_nonneg (x 1 - 2 * x 0)]
  have h1 := abs_le_of_sq_le_sq' h1sq hx0
  have h2 := abs_le_of_sq_le_sq' h2sq hx0
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- Nonnegative-orthant inclusion of the Wishart trace cone: if `0 ≤ x 0` and
`0 ≤ wishartQuadDisc x`, then `0 ≤ x j` for every `j : Fin 3`. -/
theorem nonneg_of_wishartQuadDisc_nonneg {x : Fin 3 → ℝ} (hx0 : 0 ≤ x 0)
    (hdisc : 0 ≤ wishartQuadDisc x) (j : Fin 3) : 0 ≤ x j := by
  have hb := bounds_of_wishartQuadDisc_nonneg hx0 hdisc
  fin_cases j
  · exact hx0
  · change 0 ≤ x 1; linarith [hb.1.1]
  · change 0 ≤ x 2; linarith [hb.2.1]

/-- Canonical coordinate index equivalence `TauCeti.upperTriangle 2 ≃ Fin 3` enumerating the three
on-or-above-diagonal positions `(0, 0)`, `(0, 1)`, `(1, 1)` of a `2 × 2` symmetric matrix. -/
def upperTriangleTwoEquivFin3 : TauCeti.upperTriangle 2 ≃ Fin 3 where
  toFun ij := if ij.1.1 = 0 then (if ij.1.2 = 0 then 0 else 1) else 2
  invFun
    | 0 => ⟨(0, 0), le_rfl⟩
    | 1 => ⟨(0, 1), by decide⟩
    | 2 => ⟨(1, 1), le_rfl⟩
  left_inv := by
    rintro ⟨⟨i, j⟩, hij⟩
    fin_cases i <;> fin_cases j
    · rfl
    · rfl
    · exact absurd hij (by decide)
    · rfl
  right_inv k := by fin_cases k <;> rfl

/-- Continuous linear coordinate equivalence identifying `TauCeti.upperTriangle 2 → ℝ` with
`Fin 3 → ℝ` via `upperTriangleTwoEquivFin3`. -/
noncomputable def upperTriangleTwoCoordEquiv :
    (TauCeti.upperTriangle 2 → ℝ) ≃L[ℝ] (Fin 3 → ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun y k ↦ y (upperTriangleTwoEquivFin3.symm k)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun x ij ↦ x (upperTriangleTwoEquivFin3 ij)
      left_inv := fun y ↦ funext fun ij ↦ by simp
      right_inv := fun x ↦ funext fun k ↦ by simp }

@[simp, grind =]
theorem upperTriangleTwoCoordEquiv_apply (y : TauCeti.upperTriangle 2 → ℝ) (k : Fin 3) :
    upperTriangleTwoCoordEquiv y k = y (upperTriangleTwoEquivFin3.symm k) :=
  rfl

@[simp, grind =]
theorem upperTriangleTwoCoordEquiv_symm_apply (x : Fin 3 → ℝ) (ij : TauCeti.upperTriangle 2) :
    upperTriangleTwoCoordEquiv.symm x ij = x (upperTriangleTwoEquivFin3 ij) :=
  rfl

/-- `upperTriangleTwoCoordEquiv` preserves `volume` between `TauCeti.upperTriangle 2 → ℝ` and
`Fin 3 → ℝ`. -/
theorem measurePreserving_upperTriangleTwoCoordEquiv :
    MeasurePreserving upperTriangleTwoCoordEquiv
      (volume : Measure (TauCeti.upperTriangle 2 → ℝ))
      (volume : Measure (Fin 3 → ℝ)) := by
  have hfn : (upperTriangleTwoCoordEquiv : (TauCeti.upperTriangle 2 → ℝ) → (Fin 3 → ℝ)) =
      MeasurableEquiv.piCongrLeft (fun _ : Fin 3 ↦ ℝ) upperTriangleTwoEquivFin3 := by
    funext y k
    simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]
  rw [hfn]
  exact volume_measurePreserving_piCongrLeft (fun _ : Fin 3 ↦ ℝ) upperTriangleTwoEquivFin3

/-- Exact Jacobian determinant of the inverse trace-to-upper-triangular coordinate map on `ℝ^3`:
its determinant is `-1 / 4` and its absolute value is `1 / 4`. -/
theorem det_wishartTraceInvUpperLinearEquiv :
    LinearMap.det
      (((wishartTraceCoordEquiv.symm.trans (TauCeti.symmetricCoordinates 2)).trans
        upperTriangleTwoCoordEquiv).toLinearMap) = -1 / 4 := by
  set L : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) :=
    ((wishartTraceCoordEquiv.symm.trans (TauCeti.symmetricCoordinates 2)).trans
      upperTriangleTwoCoordEquiv).toLinearMap
  rw [← LinearMap.det_toMatrix', Matrix.det_fin_three]
  have heval (i j : Fin 3) :
      LinearMap.toMatrix' L i j =
        (wishartTraceCoordEquiv.symm (Pi.single j 1) : Matrix (Fin 2) (Fin 2) ℝ)
          (upperTriangleTwoEquivFin3.symm i).1.1 (upperTriangleTwoEquivFin3.symm i).1.2 := by
    change upperTriangleTwoCoordEquiv
      (TauCeti.symmetricCoordinates 2 (wishartTraceCoordEquiv.symm (Pi.single j 1))) i = _
    rw [upperTriangleTwoCoordEquiv_apply, TauCeti.symmetricCoordinates_apply]
  simp only [heval, coe_wishartTraceCoordEquiv_symm_apply, upperTriangleTwoEquivFin3,
    Equiv.coe_fn_symm_mk]
  norm_num [Pi.single_apply]

/-- Absolute Jacobian determinant `1 / 4` of the inverse trace-to-upper-triangular coordinate map
on `ℝ^3`. -/
@[grind =]
theorem abs_det_wishartTraceCoordEquiv_symm_trans_symmetricCoordinates :
    |LinearMap.det
      (((wishartTraceCoordEquiv.symm.trans (TauCeti.symmetricCoordinates 2)).trans
        upperTriangleTwoCoordEquiv).toLinearMap)| = 1 / 4 := by
  rw [det_wishartTraceInvUpperLinearEquiv]; norm_num

/-- Exact Jacobian determinant of the forward upper-triangular-to-trace coordinate map on `ℝ^3`:
its determinant is `-4` and its absolute value is `4`. -/
theorem det_symmetricCoordinates_symm_trans_wishartTraceCoordEquiv :
    LinearMap.det
      (((upperTriangleTwoCoordEquiv.symm.trans (TauCeti.symmetricCoordinates 2).symm).trans
        wishartTraceCoordEquiv).toLinearMap) = -4 := by
  let E : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ) :=
    (wishartTraceCoordEquiv.symm.trans (TauCeti.symmetricCoordinates 2)).trans
      upperTriangleTwoCoordEquiv
  have hsymm : E.symm =
      (upperTriangleTwoCoordEquiv.symm.trans (TauCeti.symmetricCoordinates 2).symm).trans
        wishartTraceCoordEquiv := by ext x i; rfl
  have hmul : LinearMap.det (E.symm.toLinearMap.comp E.toLinearMap) = 1 := by
    have hcomp : E.symm.toLinearMap.comp E.toLinearMap = LinearMap.id := by ext x i; simp
    rw [hcomp, LinearMap.det_id]
  rw [LinearMap.det_comp, show LinearMap.det E.toLinearMap = -1 / 4 from
    det_wishartTraceInvUpperLinearEquiv] at hmul
  rw [← hsymm]; linarith

/-- Absolute Jacobian determinant `4` of the forward upper-triangular-to-trace coordinate map on
`ℝ^3`. -/
@[grind =]
theorem abs_det_symmetricCoordinates_symm_trans_wishartTraceCoordEquiv :
    |LinearMap.det
      (((upperTriangleTwoCoordEquiv.symm.trans (TauCeti.symmetricCoordinates 2).symm).trans
        wishartTraceCoordEquiv).toLinearMap)| = 4 := by
  rw [det_symmetricCoordinates_symm_trans_wishartTraceCoordEquiv]; norm_num

/-- Pushforward of `TauCeti.symmetricLebesgue 2` along `wishartTraceCoordEquiv`:
`(TauCeti.symmetricLebesgue 2).map wishartTraceCoordEquiv = ENNReal.ofReal (1 / 4) • volume`. -/
theorem map_wishartTraceCoordEquiv_symmetricLebesgue :
    (TauCeti.symmetricLebesgue 2).map wishartTraceCoordEquiv =
      ENNReal.ofReal (1 / 4 : ℝ) • (volume : Measure (Fin 3 → ℝ)) := by
  let F : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ) :=
    (upperTriangleTwoCoordEquiv.symm.trans (TauCeti.symmetricCoordinates 2).symm).trans
      wishartTraceCoordEquiv
  have hmp2 : (TauCeti.symmetricLebesgue 2).map
      ((TauCeti.symmetricCoordinates 2).trans upperTriangleTwoCoordEquiv) =
      (volume : Measure (Fin 3 → ℝ)) := by
    have hcomp : ((TauCeti.symmetricCoordinates 2).trans upperTriangleTwoCoordEquiv :
        selfAdjoint.submodule ℝ (Matrix (Fin 2) (Fin 2) ℝ) → (Fin 3 → ℝ)) =
        upperTriangleTwoCoordEquiv ∘ TauCeti.symmetricCoordinates 2 := rfl
    rw [hcomp, ← Measure.map_map upperTriangleTwoCoordEquiv.continuous.measurable
      (TauCeti.symmetricCoordinates 2).continuous.measurable,
      (TauCeti.measurePreserving_symmetricCoordinates 2).map_eq,
      measurePreserving_upperTriangleTwoCoordEquiv.map_eq]
  have hrel : (wishartTraceCoordEquiv :
      selfAdjoint.submodule ℝ (Matrix (Fin 2) (Fin 2) ℝ) → (Fin 3 → ℝ)) =
      F ∘ ((TauCeti.symmetricCoordinates 2).trans upperTriangleTwoCoordEquiv) := by
    funext z; simp [F]
  have hdetF : LinearMap.det F.toLinearMap = -4 :=
    det_symmetricCoordinates_symm_trans_wishartTraceCoordEquiv
  have hdet_ne : LinearMap.det F.toLinearMap ≠ 0 := by rw [hdetF]; norm_num
  rw [hrel, ← Measure.map_map F.continuous.measurable
    ((TauCeti.symmetricCoordinates 2).trans upperTriangleTwoCoordEquiv).continuous.measurable,
    hmp2]
  have hhaar := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure (Fin 3 → ℝ))
    (f := F.toLinearMap) hdet_ne
  change Measure.map F.toLinearMap (volume : Measure (Fin 3 → ℝ)) = _
  rw [hhaar, hdetF]; norm_num

end Papers.arxiv_2605_15395
