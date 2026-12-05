module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bartolomeo Fanizza, Florent Renac,
   "Invariant domain preserving limiting of time explicit and time implicit discretizations for
   systems of conservation laws", arXiv:2605.08038, https://arxiv.org/abs/2605.08038. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Basic.Real.Basic

import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Generic Conservative Discretizations and Invariant Domain Preserving Limiter

Core algebraic and convex-analytic framework for the invariant domain preserving (IDP) flux
limiter introduced by Fanizza and Renac (`arXiv:2605.08038`).

## Main declarations

* `hoEulerStep`, `loEulerStep`, `IsAntidiffusiveDecomp`: generic first-order-in-time high-order
  (HO) and low-order (LO) discretizations with diagonal mass entries and skew-symmetric
  antidiffusive fluxes.
* `limitedUpdate`, `tentativeContribution`: convex-limiting update formula and tentative local
  contributions.
* `optimalAlpha`, `symmetricCoeff`, `harmonicProd`, `safeSymmetricCoeff`, `accSymmetricCoeff`:
  optimal balancing weights, symmetric edge limiting coefficients, and accelerated `β ≥ 1` variant.
* `sum_mass_smul_limitedUpdate_eq`, `limitedUpdate_mem_domain`,
  `limitedUpdate_symmetricCoeff_mem_domain`, `limitedUpdate_safeSymmetricCoeff_mem_domain`,
  `limitedUpdate_accSymmetricCoeff_mem_domain`: global conservation, local HO/LO convex
  combination, and invariant domain preservation theorems.
* `maximalLimitCoeff`: supremum admissible step-fraction on a convex domain.

## Source correspondence

* `article_FCT_limiter_for_systems.tex` (`arXiv:2605.08038`):
  - Section 2.1 (`sec:generic_discr_meth`, `\label{eq:HO-generic-scheme}`,
    `\label{eq:LO-generic-scheme}`): `hoEulerStep`, `loEulerStep`.
  - Section 2.2 (`sec:IDP_limiter_details`, `\label{eq:HO-LO-generic-scheme}`,
    `\label{eq:HO-LO-generic-limited-scheme}`): `IsAntidiffusiveDecomp`, `limitedUpdate`,
    `sum_mass_smul_limitedUpdate_eq`.
  - Section 2.2.2 (`sec:limiting-coeffs`, `\label{eq:generic-limited-scheme-cv-comb}`,
    `\label{eq:tentative_limited_DOF_contrib}`, `\label{eq:choice-for-lkappa-coeffs}`,
    `\label{eq:optimal-choice-for-alpha}`): `tentativeContribution`, `optimalAlpha`,
    `symmetricCoeff`, `limitedUpdate_mem_domain`, `limitedUpdate_symmetricCoeff_mem_domain`,
    `limitedUpdate_eq_convex_comb_lo_ho`.
  - Section 2.4 (`sec:acc_iterative_limiter`): `accSymmetricCoeff`,
    `limitedUpdate_accSymmetricCoeff_mem_domain`.
-/

@[expose] public section

namespace Papers.arxiv_2605_08038

section GenericDiscretization

variable {ι E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Residual-form first-order-in-time high-order (HO) scheme with diagonal mass weights
`mass i` and time step `dt`: `(mass i / dt) • (uHO i - uPrev i) + resHO i = 0`. -/
def hoEulerStep (mass : ι → ℝ) (dt : ℝ) (uPrev uHO resHO : ι → E) : Prop :=
  ∀ i : ι, (mass i / dt) • (uHO i - uPrev i) + resHO i = 0

/-- Definitional equality unfolding `hoEulerStep`. -/
lemma hoEulerStep_def (mass : ι → ℝ) (dt : ℝ) (uPrev uHO resHO : ι → E) :
    hoEulerStep mass dt uPrev uHO resHO =
      (∀ i : ι, (mass i / dt) • (uHO i - uPrev i) + resHO i = 0) := rfl

/-- Characterization of `hoEulerStep`. -/
@[simp, grind =]
lemma hoEulerStep_iff {mass : ι → ℝ} {dt : ℝ} {uPrev uHO resHO : ι → E} :
    hoEulerStep mass dt uPrev uHO resHO ↔
      ∀ i : ι, (mass i / dt) • (uHO i - uPrev i) + resHO i = 0 := Iff.rfl

/-- Residual-form first-order-in-time low-order (LO) scheme with diagonal mass weights
`mass i` and time step `dt`: `(mass i / dt) • (uLO i - uPrev i) + resLO i = 0`. -/
def loEulerStep (mass : ι → ℝ) (dt : ℝ) (uPrev uLO resLO : ι → E) : Prop :=
  ∀ i : ι, (mass i / dt) • (uLO i - uPrev i) + resLO i = 0

/-- Definitional equality unfolding `loEulerStep`. -/
lemma loEulerStep_def (mass : ι → ℝ) (dt : ℝ) (uPrev uLO resLO : ι → E) :
    loEulerStep mass dt uPrev uLO resLO =
      (∀ i : ι, (mass i / dt) • (uLO i - uPrev i) + resLO i = 0) := rfl

/-- Characterization of `loEulerStep`. -/
@[simp, grind =]
lemma loEulerStep_iff {mass : ι → ℝ} {dt : ℝ} {uPrev uLO resLO : ι → E} :
    loEulerStep mass dt uPrev uLO resLO ↔
      ∀ i : ι, (mass i / dt) • (uLO i - uPrev i) + resLO i = 0 := Iff.rfl

/-- Antidiffusive flux decomposition between an LO update `uLO` and an HO update `uHO` over
stencils `stencil`: at each DOF `i`, `(mass i / dt) • (uHO i - uLO i) = ∑ j ∈ stencil i, A i j`,
and `A` is skew-symmetric (`A i j = -A j i`). -/
def IsAntidiffusiveDecomp (mass : ι → ℝ) (dt : ℝ) (stencil : ι → Finset ι)
    (uLO uHO : ι → E) (A : ι → ι → E) : Prop :=
  (∀ i : ι, (mass i / dt) • (uHO i - uLO i) = ∑ j ∈ stencil i, A i j) ∧
    (∀ i j : ι, A i j = -A j i)

/-- Definitional equality unfolding `IsAntidiffusiveDecomp`. -/
lemma isAntidiffusiveDecomp_def (mass : ι → ℝ) (dt : ℝ) (stencil : ι → Finset ι)
    (uLO uHO : ι → E) (A : ι → ι → E) :
    IsAntidiffusiveDecomp mass dt stencil uLO uHO A =
      ((∀ i : ι, (mass i / dt) • (uHO i - uLO i) = ∑ j ∈ stencil i, A i j) ∧
        (∀ i j : ι, A i j = -A j i)) := rfl

/-- Characterization of `IsAntidiffusiveDecomp`. -/
@[simp, grind =]
lemma isAntidiffusiveDecomp_iff {mass : ι → ℝ} {dt : ℝ} {stencil : ι → Finset ι}
    {uLO uHO : ι → E} {A : ι → ι → E} :
    IsAntidiffusiveDecomp mass dt stencil uLO uHO A ↔
      (∀ i : ι, (mass i / dt) • (uHO i - uLO i) = ∑ j ∈ stencil i, A i j) ∧
        (∀ i j : ι, A i j = -A j i) := Iff.rfl

/-- Skew-symmetry of antidiffusive fluxes implies vanishing diagonal entries `A i i = 0`. -/
theorem antidiffusive_self_eq_zero {A : ι → ι → E} (hsymm : ∀ i j : ι, A i j = -A j i)
    (i : ι) : A i i = 0 := by
  have h := hsymm i i
  have h2 : (2 : ℝ) • A i i = 0 := by
    rw [two_smul]
    exact add_eq_zero_iff_eq_neg.mpr h
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

/-- Subtracting the LO residual equation from the HO residual equation expresses
`(mass i / dt) • (uHO i - uLO i)` as the residual difference `resLO i - resHO i`. -/
theorem ho_sub_lo_eq_residual_diff {mass : ι → ℝ} {dt : ℝ} {uPrev uLO uHO resLO resHO : ι → E}
    (hHO : hoEulerStep mass dt uPrev uHO resHO) (hLO : loEulerStep mass dt uPrev uLO resLO)
    (i : ι) :
    (mass i / dt) • (uHO i - uLO i) = resLO i - resHO i := by
  have h1 : (mass i / dt) • (uHO i - uPrev i) = -resHO i := eq_neg_of_add_eq_zero_left (hHO i)
  have h2 : (mass i / dt) • (uLO i - uPrev i) = -resLO i := eq_neg_of_add_eq_zero_left (hLO i)
  calc
    (mass i / dt) • (uHO i - uLO i)
        = (mass i / dt) • ((uHO i - uPrev i) - (uLO i - uPrev i)) := by abel_nf
    _ = (mass i / dt) • (uHO i - uPrev i) - (mass i / dt) • (uLO i - uPrev i) := smul_sub _ _ _
    _ = -resHO i - (-resLO i) := by rw [h1, h2]
    _ = resLO i - resHO i := by abel

/-- Constructing an `IsAntidiffusiveDecomp` from conservative HO/LO scheme residuals once
`resLO i - resHO i = ∑ j ∈ stencil i, A i j` with skew-symmetric `A`. -/
theorem isAntidiffusiveDecomp_of_residuals {mass : ι → ℝ} {dt : ℝ} {stencil : ι → Finset ι}
    {uPrev uLO uHO resLO resHO : ι → E} {A : ι → ι → E}
    (hHO : hoEulerStep mass dt uPrev uHO resHO) (hLO : loEulerStep mass dt uPrev uLO resLO)
    (hflux : ∀ i : ι, resLO i - resHO i = ∑ j ∈ stencil i, A i j)
    (hsymm : ∀ i j : ι, A i j = -A j i) :
    IsAntidiffusiveDecomp mass dt stencil uLO uHO A :=
  ⟨fun i ↦ (ho_sub_lo_eq_residual_diff hHO hLO i).trans (hflux i), hsymm⟩

end GenericDiscretization

section LimiterDefinitions

variable {ι E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Limited update at DOF `i` obtained by adding limited antidiffusive fluxes
`l i j • A i j` over `j ∈ stencil i` to the LO solution `uLO i`. -/
noncomputable def limitedUpdate (mass : ι → ℝ) (dt : ℝ) (stencil : ι → Finset ι)
    (uLO : ι → E) (A : ι → ι → E) (l : ι → ι → ℝ) (i : ι) : E :=
  uLO i + (dt / mass i) • ∑ j ∈ stencil i, l i j • A i j

/-- Definitional unfolding of `limitedUpdate`. -/
lemma limitedUpdate_def (mass : ι → ℝ) (dt : ℝ) (stencil : ι → Finset ι)
    (uLO : ι → E) (A : ι → ι → E) (l : ι → ι → ℝ) :
    limitedUpdate mass dt stencil uLO A l =
      fun i ↦ uLO i + (dt / mass i) • ∑ j ∈ stencil i, l i j • A i j := rfl

/-- Evaluation formula for `limitedUpdate` at DOF `i`. -/
@[simp, grind =]
lemma limitedUpdate_apply (mass : ι → ℝ) (dt : ℝ) (stencil : ι → Finset ι)
    (uLO : ι → E) (A : ι → ι → E) (l : ι → ι → ℝ) (i : ι) :
    limitedUpdate mass dt stencil uLO A l i =
      uLO i + (dt / mass i) • ∑ j ∈ stencil i, l i j • A i j := rfl

/-- Equivalent residual form of `limitedUpdate`:
`(mass i / dt) • (u_lim i - uLO i) = ∑ j ∈ stencil i, l i j • A i j`. -/
theorem mass_div_dt_smul_limitedUpdate_sub {mass : ι → ℝ} {dt : ℝ} (stencil : ι → Finset ι)
    (uLO : ι → E) (A : ι → ι → E) (l : ι → ι → ℝ) {i : ι} (hm : mass i ≠ 0) (hdt : dt ≠ 0) :
    (mass i / dt) • (limitedUpdate mass dt stencil uLO A l i - uLO i) =
      ∑ j ∈ stencil i, l i j • A i j := by
  have h1 : (mass i / dt) * (dt / mass i) = 1 := by field_simp [hm, hdt]
  rw [limitedUpdate_apply, add_sub_cancel_left, smul_smul, h1, one_smul]

/-- Setting all limiting coefficients to `0` recovers the LO solution `uLO`. -/
@[simp]
theorem limitedUpdate_zero (mass : ι → ℝ) (dt : ℝ) (stencil : ι → Finset ι)
    (uLO : ι → E) (A : ι → ι → E) :
    limitedUpdate mass dt stencil uLO A (fun _ _ ↦ 0) = uLO := by
  ext i
  simp [limitedUpdate_apply]

/-- Setting all limiting coefficients to `1` recovers the HO solution `uHO` whenever `mass i ≠ 0`,
`dt ≠ 0`, and `IsAntidiffusiveDecomp` holds. -/
theorem limitedUpdate_one {mass : ι → ℝ} {dt : ℝ} {stencil : ι → Finset ι}
    {uLO uHO : ι → E} {A : ι → ι → E}
    (hdecomp : IsAntidiffusiveDecomp mass dt stencil uLO uHO A)
    (hm : ∀ i : ι, mass i ≠ 0) (hdt : dt ≠ 0) :
    limitedUpdate mass dt stencil uLO A (fun _ _ ↦ 1) = uHO := by
  ext i
  rw [limitedUpdate_apply]
  have hsum : ∑ j ∈ stencil i, (1 : ℝ) • A i j = (mass i / dt) • (uHO i - uLO i) := by
    simpa [one_smul] using (hdecomp.1 i).symm
  have h1 : (dt / mass i) * (mass i / dt) = 1 := by field_simp [hm i, hdt]
  rw [hsum, smul_smul, h1, one_smul]
  abel

/-- Local tentative limited contribution for DOF `i` from stencil neighbor `j` with scaling
parameter `k i j`: `uLO i + k i j • (dt / mass i) • A i j`. -/
noncomputable def tentativeContribution (mass : ι → ℝ) (dt : ℝ) (uLO : ι → E) (A : ι → ι → E)
    (k : ι → ι → ℝ) (i j : ι) : E :=
  uLO i + k i j • (dt / mass i) • A i j

/-- Definitional unfolding of `tentativeContribution`. -/
lemma tentativeContribution_def (mass : ι → ℝ) (dt : ℝ) (uLO : ι → E) (A : ι → ι → E)
    (k : ι → ι → ℝ) :
    tentativeContribution mass dt uLO A k =
      fun i j ↦ uLO i + k i j • (dt / mass i) • A i j := rfl

/-- Evaluation formula for `tentativeContribution`. -/
@[simp, grind =]
lemma tentativeContribution_apply (mass : ι → ℝ) (dt : ℝ) (uLO : ι → E) (A : ι → ι → E)
    (k : ι → ι → ℝ) (i j : ι) :
    tentativeContribution mass dt uLO A k i j =
      uLO i + k i j • (dt / mass i) • A i j := rfl

/-- Optimal convex combination weight `α_{j}` balancing every stencil contribution at DOF `i`:
`α i j = (k i j)⁻¹ / ∑ m ∈ stencil i, (k i m)⁻¹`. -/
noncomputable def optimalAlpha (stencil : ι → Finset ι) (k : ι → ι → ℝ) (i j : ι) : ℝ :=
  (k i j)⁻¹ / ∑ m ∈ stencil i, (k i m)⁻¹

/-- Definitional unfolding of `optimalAlpha`. -/
lemma optimalAlpha_def (stencil : ι → Finset ι) (k : ι → ι → ℝ) :
    optimalAlpha stencil k = fun i j ↦ (k i j)⁻¹ / ∑ m ∈ stencil i, (k i m)⁻¹ := rfl

/-- Evaluation formula for `optimalAlpha`. -/
@[simp, grind =]
lemma optimalAlpha_apply (stencil : ι → Finset ι) (k : ι → ι → ℝ) (i j : ι) :
    optimalAlpha stencil k i j = (k i j)⁻¹ / ∑ m ∈ stencil i, (k i m)⁻¹ := rfl

/-- Symmetric limiting coefficient `l_{i,j} = l_{j,i} = min (α i j * k i j) (α j i * k j i)`. -/
def symmetricCoeff (α k : ι → ι → ℝ) (i j : ι) : ℝ :=
  min (α i j * k i j) (α j i * k j i)

/-- Definitional unfolding of `symmetricCoeff`. -/
lemma symmetricCoeff_def (α k : ι → ι → ℝ) :
    symmetricCoeff α k = fun i j ↦ min (α i j * k i j) (α j i * k j i) := rfl

/-- Evaluation formula for `symmetricCoeff`. -/
@[simp, grind =]
lemma symmetricCoeff_apply (α k : ι → ι → ℝ) (i j : ι) :
    symmetricCoeff α k i j = min (α i j * k i j) (α j i * k j i) := rfl

/-- Safe harmonic-mean product `α_{i,j} * k_{i,j}` returning `0` whenever any stencil entry in
`stencil i` vanishes (preventing division-by-zero artifacts under `0⁻¹ = 0`). -/
noncomputable def harmonicProd (stencil : ι → Finset ι) (k : ι → ι → ℝ) (i : ι) : ℝ :=
  if ∀ m ∈ stencil i, 0 < k i m then (∑ m ∈ stencil i, (k i m)⁻¹)⁻¹ else 0

/-- Definitional unfolding of `harmonicProd`. -/
lemma harmonicProd_def (stencil : ι → Finset ι) (k : ι → ι → ℝ) (i : ι) :
    harmonicProd stencil k i =
      if ∀ m ∈ stencil i, 0 < k i m then (∑ m ∈ stencil i, (k i m)⁻¹)⁻¹ else 0 := rfl

/-- Symmetric harmonic limiting coefficient `min (harmonicProd i) (harmonicProd j)`, matching
`symmetricCoeff (optimalAlpha stencil k) k i j` when all stencil coefficients are positive and
vanishing safely when any stencil entry is nonpositive. -/
noncomputable def safeSymmetricCoeff (stencil : ι → Finset ι) (k : ι → ι → ℝ) (i j : ι) : ℝ :=
  min (harmonicProd stencil k i) (harmonicProd stencil k j)

/-- Definitional unfolding of `safeSymmetricCoeff`. -/
lemma safeSymmetricCoeff_def (stencil : ι → Finset ι) (k : ι → ι → ℝ) (i j : ι) :
    safeSymmetricCoeff stencil k i j =
      min (harmonicProd stencil k i) (harmonicProd stencil k j) := rfl

/-- Accelerated symmetric limiting coefficient `β * min (α i j * k i j) (α j i * k j i)`
for `β ≥ 1`. -/
def accSymmetricCoeff (β : ℝ) (α k : ι → ι → ℝ) (i j : ι) : ℝ :=
  β * min (α i j * k i j) (α j i * k j i)

/-- Definitional unfolding of `accSymmetricCoeff`. -/
lemma accSymmetricCoeff_def (β : ℝ) (α k : ι → ι → ℝ) :
    accSymmetricCoeff β α k = fun i j ↦ β * min (α i j * k i j) (α j i * k j i) := rfl

/-- Evaluation formula for `accSymmetricCoeff`. -/
@[simp, grind =]
lemma accSymmetricCoeff_apply (β : ℝ) (α k : ι → ι → ℝ) (i j : ι) :
    accSymmetricCoeff β α k i j = β * min (α i j * k i j) (α j i * k j i) := rfl

/-- Symmetry of `symmetricCoeff`: `symmetricCoeff α k i j = symmetricCoeff α k j i`. -/
theorem symmetricCoeff_symm (α k : ι → ι → ℝ) (i j : ι) :
    symmetricCoeff α k i j = symmetricCoeff α k j i :=
  min_comm _ _

/-- Symmetry of `safeSymmetricCoeff`:
`safeSymmetricCoeff stencil k i j = safeSymmetricCoeff stencil k j i`. -/
theorem safeSymmetricCoeff_symm (stencil : ι → Finset ι) (k : ι → ι → ℝ) (i j : ι) :
    safeSymmetricCoeff stencil k i j = safeSymmetricCoeff stencil k j i :=
  min_comm _ _

/-- Symmetry of `accSymmetricCoeff`:
`accSymmetricCoeff β α k i j = accSymmetricCoeff β α k j i`. -/
theorem accSymmetricCoeff_symm (β : ℝ) (α k : ι → ι → ℝ) (i j : ι) :
    accSymmetricCoeff β α k i j = accSymmetricCoeff β α k j i := by
  simp [accSymmetricCoeff_apply, min_comm]

end LimiterDefinitions

section OptimalAlphaAndBounds

variable {ι : Type*}

/-- Positivity of the denominator `∑ m ∈ stencil i, (k i m)⁻¹` when `stencil i` is nonempty
and all `k i m > 0`. -/
private lemma sum_inv_pos {stencil : ι → Finset ι} {k : ι → ι → ℝ} {i : ι}
    (hne : (stencil i).Nonempty) (hk : ∀ m ∈ stencil i, 0 < k i m) :
    0 < ∑ m ∈ stencil i, (k i m)⁻¹ :=
  Finset.sum_pos (fun m hm ↦ inv_pos.mpr (hk m hm)) hne

/-- Each `optimalAlpha` weight is strictly positive when `stencil i` is nonempty and all
stencil `k` coefficients are strictly positive. -/
theorem optimalAlpha_pos {stencil : ι → Finset ι} {k : ι → ι → ℝ} {i j : ι}
    (hne : (stencil i).Nonempty) (hk : ∀ m ∈ stencil i, 0 < k i m) (hj : j ∈ stencil i) :
    0 < optimalAlpha stencil k i j :=
  div_pos (inv_pos.mpr (hk j hj)) (sum_inv_pos hne hk)

/-- The optimal weights `optimalAlpha` sum to `1` over `stencil i`. -/
theorem sum_optimalAlpha_eq_one {stencil : ι → Finset ι} {k : ι → ι → ℝ} {i : ι}
    (hne : (stencil i).Nonempty) (hk : ∀ m ∈ stencil i, 0 < k i m) :
    ∑ j ∈ stencil i, optimalAlpha stencil k i j = 1 := by
  have hsum_pos : 0 < ∑ m ∈ stencil i, (k i m)⁻¹ := sum_inv_pos hne hk
  calc
    ∑ j ∈ stencil i, optimalAlpha stencil k i j
        = ∑ j ∈ stencil i, (k i j)⁻¹ * (∑ m ∈ stencil i, (k i m)⁻¹)⁻¹ := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [optimalAlpha_apply, div_eq_mul_inv]
    _ = (∑ j ∈ stencil i, (k i j)⁻¹) * (∑ m ∈ stencil i, (k i m)⁻¹)⁻¹ :=
          (Finset.sum_mul _ _ _).symm
    _ = 1 := mul_inv_cancel₀ hsum_pos.ne'

/-- Balancing property: `optimalAlpha stencil k i j * k i j` equals the harmonic sum reciprocal
`(∑ m ∈ stencil i, (k i m)⁻¹)⁻¹` independently of the neighbor `j ∈ stencil i`. -/
theorem optimalAlpha_mul_eq {stencil : ι → Finset ι} {k : ι → ι → ℝ} {i j : ι}
    (hk : ∀ m ∈ stencil i, 0 < k i m) (hj : j ∈ stencil i) :
    optimalAlpha stencil k i j * k i j = (∑ m ∈ stencil i, (k i m)⁻¹)⁻¹ := by
  have hkj : k i j ≠ 0 := (hk j hj).ne'
  rw [optimalAlpha_apply, div_eq_mul_inv, mul_comm ((k i j)⁻¹) _, mul_assoc,
    inv_mul_cancel₀ hkj, mul_one]

/-- When `j ∈ stencil i`, `i ∈ stencil j`, and all stencil entries at `i` and `j` are positive,
`safeSymmetricCoeff` coincides with `symmetricCoeff (optimalAlpha stencil k) k`. -/
theorem safeSymmetricCoeff_eq_symmetricCoeff {stencil : ι → Finset ι} {k : ι → ι → ℝ} {i j : ι}
    (hij : j ∈ stencil i) (hji : i ∈ stencil j)
    (hi : ∀ m ∈ stencil i, 0 < k i m) (hj : ∀ m ∈ stencil j, 0 < k j m) :
    safeSymmetricCoeff stencil k i j =
      symmetricCoeff (optimalAlpha stencil k) k i j := by
  rw [safeSymmetricCoeff_def, symmetricCoeff_apply, harmonicProd_def, harmonicProd_def,
    ite_eq_left_iff.mpr fun h ↦ absurd hi h, ite_eq_left_iff.mpr fun h ↦ absurd hj h,
    optimalAlpha_mul_eq hi hij, optimalAlpha_mul_eq hj hji]

/-- Nonnegativity of `harmonicProd`. -/
theorem harmonicProd_nonneg (stencil : ι → Finset ι) (k : ι → ι → ℝ) (i : ι) :
    0 ≤ harmonicProd stencil k i := by
  rw [harmonicProd_def]
  split_ifs with h
  · exact inv_nonneg.mpr (Finset.sum_nonneg fun m hm ↦ inv_nonneg.mpr (h m hm).le)
  · exact le_rfl

/-- Positivity of `harmonicProd` when `stencil i` is nonempty and all entries are positive. -/
theorem harmonicProd_pos {stencil : ι → Finset ι} {k : ι → ι → ℝ} {i : ι}
    (hne : (stencil i).Nonempty) (hi : ∀ m ∈ stencil i, 0 < k i m) :
    0 < harmonicProd stencil k i := by
  rw [harmonicProd_def, ite_eq_left_iff.mpr fun h ↦ absurd hi h]
  exact inv_pos.mpr (sum_inv_pos hne hi)

/-- For `k ≤ 1` on `stencil i` with `stencil i` nonempty, `harmonicProd` is bounded above
by `1 / (stencil i).card` and hence by `1`. -/
theorem harmonicProd_le_inv_card {stencil : ι → Finset ι} {k : ι → ι → ℝ} {i : ι}
    (hne : (stencil i).Nonempty) (hk_le : ∀ m ∈ stencil i, k i m ≤ 1) :
    harmonicProd stencil k i ≤ ((stencil i).card : ℝ)⁻¹ := by
  rw [harmonicProd_def]
  split_ifs with hk_pos
  · have hsum_ge : ((stencil i).card : ℝ) ≤ ∑ m ∈ stencil i, (k i m)⁻¹ := by
      have h1 : ∑ _m ∈ stencil i, (1 : ℝ) ≤ ∑ m ∈ stencil i, (k i m)⁻¹ :=
        Finset.sum_le_sum fun m hm ↦ one_le_inv₀ (hk_pos m hm) |>.mpr (hk_le m hm)
      simpa using h1
    have hcard_pos : (0 : ℝ) < (stencil i).card := Nat.cast_pos.mpr hne.card_pos
    exact inv_anti₀ hcard_pos hsum_ge
  · positivity

/-- For `0 < ε ≤ k i m` on `stencil i` with `stencil i` nonempty,
`ε / (stencil i).card ≤ harmonicProd stencil k i`. -/
theorem div_card_le_harmonicProd {stencil : ι → Finset ι} {k : ι → ι → ℝ} {i : ι} {ε : ℝ}
    (hne : (stencil i).Nonempty) (hε : 0 < ε) (hk : ∀ m ∈ stencil i, ε ≤ k i m) :
    ε / (stencil i).card ≤ harmonicProd stencil k i := by
  have hk_pos : ∀ m ∈ stencil i, 0 < k i m := fun m hm ↦ hε.trans_le (hk m hm)
  rw [harmonicProd_def, ite_eq_left_iff.mpr fun h ↦ absurd hk_pos h]
  have hsum_le : ∑ m ∈ stencil i, (k i m)⁻¹ ≤ (stencil i).card / ε := by
    calc
      ∑ m ∈ stencil i, (k i m)⁻¹
          ≤ ∑ _m ∈ stencil i, ε⁻¹ :=
            Finset.sum_le_sum fun m hm ↦ inv_anti₀ hε (hk m hm)
      _ = (stencil i).card * ε⁻¹ := by simp
      _ = (stencil i).card / ε := (div_eq_mul_inv _ _).symm
  have hsum_pos : 0 < ∑ m ∈ stencil i, (k i m)⁻¹ := sum_inv_pos hne hk_pos
  have hinv := inv_anti₀ hsum_pos hsum_le
  rwa [inv_div] at hinv

/-- `harmonicProd` is bounded above by every positive bound `k i j` on `stencil i`. -/
theorem harmonicProd_le_coeff {stencil : ι → Finset ι} {k : ι → ι → ℝ} {i j : ι}
    (hj : j ∈ stencil i) (hk_nonneg : 0 ≤ k i j) :
    harmonicProd stencil k i ≤ k i j := by
  rw [harmonicProd_def]
  split_ifs with h
  · have hle : (k i j)⁻¹ ≤ ∑ m ∈ stencil i, (k i m)⁻¹ :=
      Finset.single_le_sum (fun m hm ↦ inv_nonneg.mpr (h m hm).le) hj
    have hinv_pos : 0 < (k i j)⁻¹ := inv_pos.mpr (h j hj)
    simpa [inv_inv] using inv_anti₀ hinv_pos hle
  · exact hk_nonneg

/-- `safeSymmetricCoeff` stays in `[0, 1]` whenever `stencil` entries are bounded by `1`. -/
theorem safeSymmetricCoeff_mem_Icc {stencil : ι → Finset ι} {k : ι → ι → ℝ} {i j : ι}
    (hne : (stencil i).Nonempty) (hk_le : ∀ m ∈ stencil i, k i m ≤ 1) :
    safeSymmetricCoeff stencil k i j ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨le_min (harmonicProd_nonneg _ _ _) (harmonicProd_nonneg _ _ _), ?_⟩
  refine (min_le_left _ _).trans ((harmonicProd_le_inv_card hne hk_le).trans ?_)
  have h1 : (1 : ℝ) ≤ (stencil i).card := by
    exact_mod_cast Nat.succ_le_of_lt hne.card_pos
  exact inv_le_one_of_one_le₀ h1

end OptimalAlphaAndBounds

section GlobalConservation

variable {ι E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Global conservation of the limited update when `[Fintype ι]`, the stencil relation is
symmetric (`j ∈ stencil i ↔ i ∈ stencil j`), `A` is skew-symmetric (`A i j = -A j i`), and
`l` is symmetric (`l i j = l j i`):
`∑ i, mass i • limitedUpdate ... i = ∑ i, mass i • uLO i`. -/
theorem sum_mass_smul_limitedUpdate_eq [Fintype ι] {mass : ι → ℝ} {dt : ℝ}
    {stencil : ι → Finset ι} (uLO : ι → E) {A : ι → ι → E} {l : ι → ι → ℝ}
    (hm : ∀ i : ι, mass i ≠ 0) (hstencil : ∀ i j : ι, j ∈ stencil i ↔ i ∈ stencil j)
    (hA : ∀ i j : ι, A i j = -A j i) (hl : ∀ i j : ι, l i j = l j i) :
    ∑ i : ι, mass i • limitedUpdate mass dt stencil uLO A l i =
      ∑ i : ι, mass i • uLO i := by
  classical
  have hterm : ∀ i : ι, mass i • limitedUpdate mass dt stencil uLO A l i =
      mass i • uLO i + dt • ∑ j ∈ stencil i, l i j • A i j := by
    intro i
    rw [limitedUpdate_apply, smul_add, smul_smul, mul_div_cancel₀ _ (hm i)]
  simp_rw [hterm, Finset.sum_add_distrib]
  have hrewrite :
      ∑ i : ι, ∑ j ∈ stencil i, l i j • A i j =
        ∑ i : ι, ∑ j : ι, if j ∈ stencil i then l i j • A i j else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext j
    simp
  have hswap :
      (∑ i : ι, ∑ j : ι, if j ∈ stencil i then l i j • A i j else 0) =
        -∑ i : ι, ∑ j : ι, if j ∈ stencil i then l i j • A i j else 0 := by
    calc
      (∑ i : ι, ∑ j : ι, if j ∈ stencil i then l i j • A i j else 0)
          = ∑ j : ι, ∑ i : ι, if j ∈ stencil i then l i j • A i j else 0 :=
            Finset.sum_comm
      _ = ∑ j : ι, ∑ i : ι, -(if i ∈ stencil j then l j i • A j i else 0) := by
            refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
            by_cases hij : j ∈ stencil i
            · have hji : i ∈ stencil j := (hstencil i j).mp hij
              simp [hij, hji, hl i j, hA i j, smul_neg]
            · have hji : i ∉ stencil j := fun h ↦ hij ((hstencil i j).mpr h)
              simp [hij, hji]
      _ = -∑ j : ι, ∑ i : ι, if i ∈ stencil j then l j i • A j i else 0 := by
            simp [Finset.sum_neg_distrib]
  have hite_zero : (∑ i : ι, ∑ j : ι, if j ∈ stencil i then l i j • A i j else 0) = 0 := by
    have h2 : (2 : ℝ) • ∑ i : ι, ∑ j : ι, (if j ∈ stencil i then l i j • A i j else 0) = 0 := by
      rw [two_smul]
      exact add_eq_zero_iff_eq_neg.mpr hswap
    exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
  have hsum_zero : ∑ i : ι, ∑ j ∈ stencil i, l i j • A i j = 0 := hrewrite.trans hite_zero
  rw [← Finset.smul_sum, hsum_zero, smul_zero, add_zero]

/-- If the LO scheme is globally conservative (`∑ i, mass i • uLO i = ∑ i, mass i • uPrev i`),
so is the symmetric limited update. -/
theorem sum_mass_smul_limitedUpdate_eq_prev [Fintype ι] {mass : ι → ℝ} {dt : ℝ}
    {stencil : ι → Finset ι} {uPrev uLO : ι → E} {A : ι → ι → E} {l : ι → ι → ℝ}
    (hm : ∀ i : ι, mass i ≠ 0) (hstencil : ∀ i j : ι, j ∈ stencil i ↔ i ∈ stencil j)
    (hA : ∀ i j : ι, A i j = -A j i) (hl : ∀ i j : ι, l i j = l j i)
    (hconsLO : ∑ i : ι, mass i • uLO i = ∑ i : ι, mass i • uPrev i) :
    ∑ i : ι, mass i • limitedUpdate mass dt stencil uLO A l i =
      ∑ i : ι, mass i • uPrev i :=
  (sum_mass_smul_limitedUpdate_eq uLO hm hstencil hA hl).trans hconsLO

end GlobalConservation

section ConvexCombinationAndIDP

variable {ι E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Convex-combination rewrite of `limitedUpdate`: for any positive weights `α i j ≠ 0`
summing to `1` over `stencil i`,
`limitedUpdate ... i = ∑ j ∈ stencil i, α i j • (uLO i + (l i j / α i j) • (dt / mass i) • A i j)`.
-/
theorem limitedUpdate_eq_convex_comb {mass : ι → ℝ} {dt : ℝ} {stencil : ι → Finset ι}
    {uLO : ι → E} {A : ι → ι → E} {l α : ι → ι → ℝ} {i : ι}
    (hα_ne : ∀ j ∈ stencil i, α i j ≠ 0) (hα_sum : ∑ j ∈ stencil i, α i j = 1) :
    limitedUpdate mass dt stencil uLO A l i =
      ∑ j ∈ stencil i, α i j • (uLO i + (l i j / α i j) • (dt / mass i) • A i j) := by
  have hterm :
      ∑ j ∈ stencil i, α i j • (uLO i + (l i j / α i j) • (dt / mass i) • A i j) =
        ∑ j ∈ stencil i, (α i j • uLO i + l i j • (dt / mass i) • A i j) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [smul_add, smul_smul, mul_div_cancel₀ _ (hα_ne j hj)]
  rw [hterm, Finset.sum_add_distrib, ← Finset.sum_smul, hα_sum, one_smul]
  rw [limitedUpdate_apply, Finset.smul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [smul_smul, smul_smul, mul_comm]

/-- Interpretation of the optimal limiter when no symmetry reduction occurs
(`∀ j ∈ stencil i, l i j = (∑ m ∈ stencil i, (k i m)⁻¹)⁻¹`): the limited solution is a convex
combination of `uLO i` and `uHO i` with weight `λ = (∑ m ∈ stencil i, (k i m)⁻¹)⁻¹`. -/
theorem limitedUpdate_eq_convex_comb_lo_ho {mass : ι → ℝ} {dt : ℝ} {stencil : ι → Finset ι}
    {uLO uHO : ι → E} {A : ι → ι → E} {k l : ι → ι → ℝ} {i : ι}
    (hdecomp : IsAntidiffusiveDecomp mass dt stencil uLO uHO A)
    (hm : mass i ≠ 0) (hdt : dt ≠ 0)
    (hl : ∀ j ∈ stencil i, l i j = (∑ m ∈ stencil i, (k i m)⁻¹)⁻¹) :
    let lam := (∑ m ∈ stencil i, (k i m)⁻¹)⁻¹
    limitedUpdate mass dt stencil uLO A l i = (1 - lam) • uLO i + lam • uHO i := by
  intro lam
  rw [limitedUpdate_apply]
  have hsum_l : ∑ j ∈ stencil i, l i j • A i j = lam • ∑ j ∈ stencil i, A i j := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun j hj ↦ by rw [hl j hj]
  have hcoef : (dt / mass i * lam) * (mass i / dt) = lam := by field_simp [hm, hdt]
  rw [hsum_l, ← hdecomp.1 i, smul_smul, smul_smul, hcoef, smul_sub, sub_smul, one_smul]
  abel

/-- **Main Invariant Domain Preservation Theorem**:
If `D : Set E` is convex, `uLO i ∈ D`, positive weights `α i j > 0` sum to `1` over `stencil i`,
`k i j ≥ 0` keeps `tentativeContribution mass dt uLO A k i j ∈ D`, and `0 ≤ l i j ≤ α i j * k i j`
for every `j ∈ stencil i`, then `limitedUpdate mass dt stencil uLO A l i ∈ D`.
(Allows arbitrary nonnegative factor `k`, including `β * k` from Section 2.4.) -/
theorem limitedUpdate_mem_domain {D : Set E} (hD : Convex ℝ D)
    {mass : ι → ℝ} {dt : ℝ} {stencil : ι → Finset ι}
    {uLO : ι → E} {A : ι → ι → E} {k l α : ι → ι → ℝ} {i : ι}
    (huLO : uLO i ∈ D)
    (hα_pos : ∀ j ∈ stencil i, 0 < α i j) (hα_sum : ∑ j ∈ stencil i, α i j = 1)
    (hk_nonneg : ∀ j ∈ stencil i, 0 ≤ k i j)
    (htent : ∀ j ∈ stencil i, tentativeContribution mass dt uLO A k i j ∈ D)
    (hl_bounds : ∀ j ∈ stencil i, 0 ≤ l i j ∧ l i j ≤ α i j * k i j) :
    limitedUpdate mass dt stencil uLO A l i ∈ D := by
  have hα_ne : ∀ j ∈ stencil i, α i j ≠ 0 := fun j hj ↦ (hα_pos j hj).ne'
  rw [limitedUpdate_eq_convex_comb hα_ne hα_sum]
  refine hD.sum_mem (fun j hj ↦ (hα_pos j hj).le) hα_sum fun j hj ↦ ?_
  by_cases hkj : k i j = 0
  · have hl0 : l i j = 0 := by
      have h1 := (hl_bounds j hj).1
      have h2 := (hl_bounds j hj).2
      rw [hkj, mul_zero] at h2
      exact le_antisymm h2 h1
    simpa [hl0] using huLO
  · have hkj_pos : 0 < k i j := lt_of_le_of_ne (hk_nonneg j hj) (Ne.symm hkj)
    have hdenom_pos : 0 < α i j * k i j := mul_pos (hα_pos j hj) hkj_pos
    set t := l i j / (α i j * k i j)
    have ht0 : 0 ≤ t := div_nonneg (hl_bounds j hj).1 hdenom_pos.le
    have ht1 : t ≤ 1 := (div_le_one hdenom_pos).mpr (hl_bounds j hj).2
    have hrew :
        uLO i + (l i j / α i j) • (dt / mass i) • A i j =
          (1 - t) • uLO i + t • tentativeContribution mass dt uLO A k i j := by
      rw [tentativeContribution_apply, smul_add, smul_smul, ← add_assoc, ← add_smul,
        sub_add_cancel, one_smul]
      congr 1
      have htk : t * k i j = l i j / α i j := by
        simp only [t]
        field_simp [(hα_pos j hj).ne', hkj_pos.ne']
      rw [smul_smul, smul_smul, htk]
    rw [hrew]
    exact hD huLO (htent j hj) (sub_nonneg.mpr ht1) ht0 (sub_add_cancel 1 t)

/-- Invariant domain preservation for the optimal balancing weights `optimalAlpha` and symmetric
limiting coefficients `symmetricCoeff (optimalAlpha stencil k) k`. -/
theorem limitedUpdate_symmetricCoeff_mem_domain {D : Set E} (hD : Convex ℝ D)
    {mass : ι → ℝ} {dt : ℝ} {stencil : ι → Finset ι}
    {uLO : ι → E} {A : ι → ι → E} {k : ι → ι → ℝ} {i : ι}
    (hne : (stencil i).Nonempty) (huLO : uLO i ∈ D)
    (hk_pos : ∀ j ∈ stencil i, 0 < k i j)
    (hk_opp : ∀ j ∈ stencil i, 0 ≤ k j i)
    (hα_opp_nonneg : ∀ j ∈ stencil i, 0 ≤ optimalAlpha stencil k j i)
    (htent : ∀ j ∈ stencil i, tentativeContribution mass dt uLO A k i j ∈ D) :
    limitedUpdate mass dt stencil uLO A (symmetricCoeff (optimalAlpha stencil k) k) i ∈ D := by
  refine limitedUpdate_mem_domain hD huLO
    (fun j hj ↦ optimalAlpha_pos hne hk_pos hj) (sum_optimalAlpha_eq_one hne hk_pos)
    (fun j hj ↦ (hk_pos j hj).le) htent fun j hj ↦ ?_
  rw [symmetricCoeff_apply]
  refine ⟨le_min (mul_nonneg (optimalAlpha_pos hne hk_pos hj).le (hk_pos j hj).le)
    (mul_nonneg (hα_opp_nonneg j hj) (hk_opp j hj)), min_le_left _ _⟩

/-- Invariant domain preservation for `safeSymmetricCoeff`, requiring no sign condition on `k`
(returning `uLO i` whenever any `k i m ≤ 0`, and using tentative admissibility otherwise). -/
theorem limitedUpdate_safeSymmetricCoeff_mem_domain {D : Set E} (hD : Convex ℝ D)
    {mass : ι → ℝ} {dt : ℝ} {stencil : ι → Finset ι}
    {uLO : ι → E} {A : ι → ι → E} {k : ι → ι → ℝ} {i : ι}
    (hne : (stencil i).Nonempty) (huLO : uLO i ∈ D)
    (htent : ∀ j ∈ stencil i, tentativeContribution mass dt uLO A k i j ∈ D) :
    limitedUpdate mass dt stencil uLO A (safeSymmetricCoeff stencil k) i ∈ D := by
  by_cases hpos : ∀ m ∈ stencil i, 0 < k i m
  · have hα_pos : ∀ j ∈ stencil i, 0 < optimalAlpha stencil k i j :=
      fun j hj ↦ optimalAlpha_pos hne hpos hj
    have hα_sum : ∑ j ∈ stencil i, optimalAlpha stencil k i j = 1 :=
      sum_optimalAlpha_eq_one hne hpos
    refine limitedUpdate_mem_domain hD huLO hα_pos hα_sum (fun j hj ↦ (hpos j hj).le) htent ?_
    intro j hj
    rw [safeSymmetricCoeff_def]
    refine ⟨le_min (harmonicProd_nonneg _ _ _) (harmonicProd_nonneg _ _ _), ?_⟩
    refine (min_le_left _ _).trans_eq ?_
    rw [harmonicProd_def, ite_eq_left_iff.mpr fun h ↦ absurd hpos h,
      optimalAlpha_mul_eq hpos hj]
  · have hhp0 : harmonicProd stencil k i = 0 := by
      rw [harmonicProd_def, ite_eq_right_iff.mpr fun h ↦ absurd h hpos]
    have hl0 : ∀ j ∈ stencil i, safeSymmetricCoeff stencil k i j = 0 := fun j _ ↦ by
      rw [safeSymmetricCoeff_def, hhp0]
      exact min_eq_left (harmonicProd_nonneg _ _ _)
    have hupd :
        limitedUpdate mass dt stencil uLO A (safeSymmetricCoeff stencil k) i = uLO i := by
      rw [limitedUpdate_apply]
      have hz : ∑ j ∈ stencil i, safeSymmetricCoeff stencil k i j • A i j = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by rw [hl0 j hj, zero_smul]
      rw [hz, smul_zero, add_zero]
    rwa [hupd]

/-- Invariant domain preservation for the accelerated limiter (`Section 2.4`) with `β ≥ 0`
(typically `β ≥ 1`), where tentative contributions use scaled steps `β * k i j`. -/
theorem limitedUpdate_accSymmetricCoeff_mem_domain {D : Set E} (hD : Convex ℝ D)
    {β : ℝ} (hβ : 0 ≤ β) {mass : ι → ℝ} {dt : ℝ} {stencil : ι → Finset ι}
    {uLO : ι → E} {A : ι → ι → E} {k : ι → ι → ℝ} {i : ι}
    (hne : (stencil i).Nonempty) (huLO : uLO i ∈ D)
    (hk_pos : ∀ j ∈ stencil i, 0 < k i j)
    (hk_opp : ∀ j ∈ stencil i, 0 ≤ k j i)
    (hα_opp_nonneg : ∀ j ∈ stencil i, 0 ≤ optimalAlpha stencil k j i)
    (htent : ∀ j ∈ stencil i,
      tentativeContribution mass dt uLO A (fun a b ↦ β * k a b) i j ∈ D) :
    limitedUpdate mass dt stencil uLO A
      (accSymmetricCoeff β (optimalAlpha stencil k) k) i ∈ D := by
  refine limitedUpdate_mem_domain hD huLO
    (fun j hj ↦ optimalAlpha_pos hne hk_pos hj) (sum_optimalAlpha_eq_one hne hk_pos)
    (fun j hj ↦ mul_nonneg hβ (hk_pos j hj).le) htent fun j hj ↦ ?_
  rw [accSymmetricCoeff_apply]
  refine ⟨mul_nonneg hβ (le_min (mul_nonneg (optimalAlpha_pos hne hk_pos hj).le (hk_pos j hj).le)
    (mul_nonneg (hα_opp_nonneg j hj) (hk_opp j hj))), ?_⟩
  rw [← mul_assoc, mul_comm (optimalAlpha stencil k i j) β, mul_assoc]
  exact mul_le_mul_of_nonneg_left (min_le_left _ _) hβ

end ConvexCombinationAndIDP

section MaximalCoefficient

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Supremum step fraction `k ∈ [0, 1]` keeping `u + k • v ∈ D`. -/
noncomputable def maximalLimitCoeff (D : Set E) (u v : E) : ℝ :=
  sSup {k ∈ Set.Icc (0 : ℝ) 1 | u + k • v ∈ D}

/-- Definitional unfolding of `maximalLimitCoeff`. -/
lemma maximalLimitCoeff_def (D : Set E) (u v : E) :
    maximalLimitCoeff D u v = sSup {k ∈ Set.Icc (0 : ℝ) 1 | u + k • v ∈ D} := rfl

/-- When `u ∈ D`, `0` belongs to the admissible step-fraction set, so `0 ≤ maximalLimitCoeff D u v`
and `maximalLimitCoeff D u v ≤ 1`. -/
theorem maximalLimitCoeff_mem_Icc {D : Set E} (u v : E) (hu : u ∈ D) :
    maximalLimitCoeff D u v ∈ Set.Icc (0 : ℝ) 1 := by
  set S : Set ℝ := {k ∈ Set.Icc (0 : ℝ) 1 | u + k • v ∈ D}
  have h0 : (0 : ℝ) ∈ S := ⟨⟨le_rfl, zero_le_one⟩, by simpa using hu⟩
  have hbd : BddAbove S := ⟨1, fun _ hx ↦ hx.1.2⟩
  refine ⟨le_csSup hbd h0, csSup_le ⟨0, h0⟩ fun _ hx ↦ hx.1.2⟩

/-- If `u + v ∈ D`, then `maximalLimitCoeff D u v = 1`. -/
theorem maximalLimitCoeff_eq_one_of_mem {D : Set E} (u v : E) (huv : u + v ∈ D) :
    maximalLimitCoeff D u v = 1 := by
  set S : Set ℝ := {k ∈ Set.Icc (0 : ℝ) 1 | u + k • v ∈ D}
  have h1 : (1 : ℝ) ∈ S := ⟨⟨zero_le_one, le_rfl⟩, by simpa using huv⟩
  have hbd : BddAbove S := ⟨1, fun _ hx ↦ hx.1.2⟩
  exact le_antisymm (csSup_le ⟨1, h1⟩ fun _ hx ↦ hx.1.2) (le_csSup hbd h1)

/-- If `D` is closed and `u ∈ D`, the supremum `k = maximalLimitCoeff D u v` keeps
`u + k • v ∈ D`. -/
theorem add_maximalLimitCoeff_smul_mem_of_isClosed {D : Set E} (hD : IsClosed D)
    {u v : E} (hu : u ∈ D) :
    u + maximalLimitCoeff D u v • v ∈ D := by
  set S : Set ℝ := {k ∈ Set.Icc (0 : ℝ) 1 | u + k • v ∈ D}
  have h0 : (0 : ℝ) ∈ S := ⟨⟨le_rfl, zero_le_one⟩, by simpa using hu⟩
  have hcont : Continuous fun k : ℝ ↦ u + k • v :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hS_closed : IsClosed S := isClosed_Icc.inter (hD.preimage hcont)
  have hbd : BddAbove S := ⟨1, fun _ hx ↦ hx.1.2⟩
  have hmem : sSup S ∈ S := hS_closed.csSup_mem ⟨0, h0⟩ hbd
  exact hmem.2

/-- If `D` contains the closed ball `Metric.closedBall u r` with `0 < r`, then
`min 1 (r / (‖v‖ + 1)) ≤ maximalLimitCoeff D u v` (and in particular
`0 < maximalLimitCoeff D u v`). -/
theorem min_one_div_le_maximalLimitCoeff {D : Set E} {u v : E} {r : ℝ}
    (hr : 0 < r) (hball : Metric.closedBall u r ⊆ D) :
    min 1 (r / (‖v‖ + 1)) ≤ maximalLimitCoeff D u v := by
  set k₀ := min 1 (r / (‖v‖ + 1))
  have hk0_nonneg : 0 ≤ k₀ := le_min zero_le_one (by positivity)
  have hk0_le_one : k₀ ≤ 1 := min_le_left _ _
  have hmem_ball : u + k₀ • v ∈ Metric.closedBall u r := by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hk0_nonneg]
    calc
      k₀ * ‖v‖ ≤ (r / (‖v‖ + 1)) * ‖v‖ :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)
      _ ≤ (r / (‖v‖ + 1)) * (‖v‖ + 1) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (by positivity)
      _ = r := div_mul_cancel₀ r (by positivity)
  have hmem : k₀ ∈ {k ∈ Set.Icc (0 : ℝ) 1 | u + k • v ∈ D} :=
    ⟨⟨hk0_nonneg, hk0_le_one⟩, hball hmem_ball⟩
  exact le_csSup ⟨1, fun _ hx ↦ hx.1.2⟩ hmem

end MaximalCoefficient

end Papers.arxiv_2605_08038
