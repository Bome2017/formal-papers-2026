module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ján Mináč, Tung T. Nguyen, Nguyen Duy
   Tân, "Sums of units in finite rings and applications to Cayley graphs", arXiv:2607.00404,
   https://arxiv.org/abs/2607.00404v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.QuantumStateTransfer
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.RingTheory.Trace.Defs
public import Papers.arxiv_2607_00404.FiniteFieldNormCubic
public import Papers.arxiv_2607_00404.MatrixTwoSum
public import TauCeti.Algebra.Algebra.Frobenius.Basic

import PaperLib.FieldTheory.Finite.SubfieldLattice
import Mathlib.Algebra.Algebra.ZMod
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.Trace.Basic
import Papers.arxiv_2607_00404.FiniteFieldNormClassification
import TauCeti.Algebra.Algebra.Frobenius.Matrix

/-!
# Sums of Units and Non-Existence of Perfect State Transfer on Cayley Graphs

This module formalizes Section 4 (`\label{sec:pst}`, lines 1473–1536) of
`arxiv.tex` under standard Lean axioms.

## Main declarations

* `isSymmetricFrobeniusFunctional_iff_no_nonzero_leftIdeal`: equivalence between
  `LinearMap.IsSymmetricFrobeniusFunctional` for `ψ : R →ₗ[ZMod m] ZMod m` and the symmetric,
  left-ideal non-degenerate condition (`ψ (a * b) = ψ (b * a)` and `LinearMap.ker ψ` contains no
  nonzero left ideal of `R`).
* `zmodSymmetricFrobeniusForm`, `finiteFieldSymmetricFrobeniusForm`,
  `matrixFrobeniusForm`, `matrixSymmetricFrobeniusForm`, `monoidAlgebraFrobeniusForm`,
  `monoidAlgebraSymmetricFrobeniusForm`: concrete symmetric Frobenius functionals on cyclic rings
  `ZMod m`, finite fields, matrix rings `Matrix (Fin n) (Fin n) F`, and group algebras
  `MonoidAlgebra F G`.
* `frobeniusChar`, `sum_frobeniusChar_eq_ite`, `cayleyEigenvalueC`, `cayleyEigenvalue`:
  additive characters `a ↦ ζ ^ (ψ (r * a)).val`, character orthogonality, and Cayley graph
  eigenvalues `λ_r = ∑_{s ∈ S} ζ ^ (ψ (r * s)).val`.
* `quantumWalk_addCayley_zero_apply`, `hasPerfectStateTransferAt_addCayley_iff`,
  `hasPerfectStateTransfer_addCayley_iff`, `hasPerfectStateTransferAt_zero_iff`: spectral
  expansion of the continuous-time quantum walk on `SimpleGraph.addCayley S`, translation
  invariance, and Proposition `\label{prop:orthogonal}`.
* `eigenvalueEqSubgroup`, `IsUUnitarySet`, `cayleyEigenvalue_mul_eq`, `unitDiffSubgroup`,
  `unitDiffSubgroup_eq_top_of_hasNSumProperty`,
  `not_hasPerfectStateTransfer_of_hasNSumProperty`: the equal-eigenvalue difference subgroup `Δ`,
  `U`-unitary Cayley graphs, `Δ_U`, and Theorem `\label{thm:pst-and-n-sum}`.
* `not_hasPerfectStateTransfer_gcd_of_hasTwoSumProperty`,
  `not_hasPerfectStateTransfer_gcd_zmod`, `not_hasPerfectStateTransfer_gcd_matrix`,
  `not_hasPerfectStateTransfer_gcd_matrix_of_two_le`,
  `not_hasPerfectStateTransfer_gcd_monoidAlgebra`: absence of PST on gcd-graphs over rings with
  the `2`-sum property and concrete `ψ`-free specializations.
* `sameNormDiffSubgroup`, `sameNormDiffIdeal`, `sameNormDiffSubgroup_eq_top`,
  `not_hasPerfectStateTransfer_addCayley_pmNormOneSet`, `hasFourSumProperty_pmNormOneSet`,
  `not_hasPerfectStateTransfer_addCayley_pmNormOneSet_via_fourSum`: absence of PST on
  `Γ(L, U_{L/F}^±)` for every nontrivial finite field extension `L / F`, established via both the
  equal-norm difference ideal `Δ₂` and the `4`-sum classification of Section 3.3.
* `hasPerfectStateTransferAt_addCayley_isUnit_zmod_two`,
  `hasPerfectStateTransferAt_addCayley_pmNormOneSet_zmod_two`,
  `not_hasPerfectStateTransfer_addCayley_isUnit_zmod_three`,
  `not_hasPerfectStateTransfer_addCayley_pmNormOneSet_galoisField_two_two`: concrete positive and
  negative witnesses establishing non-vacuity and hypothesis sharpness.

## Source correspondence

Corresponds to Section 4 (`\label{sec:pst}`, lines 1473–1536) of
`arxiv.tex`:
* Lines 1474–1486: `isSymmetricFrobeniusFunctional_iff_no_nonzero_leftIdeal`, concrete ring
  instances, `frobeniusChar`, `sum_frobeniusChar_eq_ite`, `cayleyEigenvalueC`, `cayleyEigenvalue`.
* Proposition `\label{prop:orthogonal}` (lines 1489–1493): `hasPerfectStateTransferAt_zero_iff`.
* Lines 1495–1500 and Theorem `\label{thm:pst-and-n-sum}` (lines 1501–1520):
  `eigenvalueEqSubgroup`, `IsUUnitarySet`, `cayleyEigenvalue_mul_eq`, `unitDiffSubgroup`,
  `unitDiffSubgroup_eq_top_of_hasNSumProperty`,
  `not_hasPerfectStateTransfer_of_hasNSumProperty`.
* Corollary (lines 1522–1524): `not_hasPerfectStateTransfer_gcd_of_hasTwoSumProperty` and
  specializations.
* Proposition (lines 1527–1536): `hasFourSumProperty_pmNormOneSet`,
  `not_hasPerfectStateTransfer_addCayley_pmNormOneSet_via_fourSum` (first proof, lines 1532–1533),
  and `sameNormDiffSubgroup`, `sameNormDiffIdeal`, `sameNormDiffSubgroup_eq_top`,
  `not_hasPerfectStateTransfer_addCayley_pmNormOneSet` (second proof, lines 1535–1536).
-/

public section

namespace Papers.arxiv_2607_00404

open scoped Matrix

/-! ### 1. `ℤ/m`-Symmetric Frobenius Functionals and Concrete Ring Families -/

section SymmetricFrobenius

section General

variable {m : ℕ} {R : Type*} [Ring R] [Algebra (ZMod m) R]

private lemma isSymmetricFrobeniusFunctional_of_forall_mul_right {ψ : R →ₗ[ZMod m] ZMod m}
    (hcomm : ∀ a b : R, ψ (a * b) = ψ (b * a))
    (hsep : ∀ s : R, (∀ r : R, ψ (r * s) = 0) → s = 0) :
    ψ.IsSymmetricFrobeniusFunctional where
  isFrobeniusFunctional := LinearMap.isFrobeniusFunctional_iff.mpr
    ⟨fun a ha ↦ hsep a fun b ↦ by rw [hcomm, ha], hsep⟩
  apply_mul_comm := hcomm

/-- A `ZMod m`-linear functional `ψ : R →ₗ[ZMod m] ZMod m` is a symmetric Frobenius functional
if and only if `ψ (a * b) = ψ (b * a)` for all `a, b : R` and `LinearMap.ker ψ` contains no
nonzero left ideal of `R`. -/
theorem isSymmetricFrobeniusFunctional_iff_no_nonzero_leftIdeal (ψ : R →ₗ[ZMod m] ZMod m) :
    ψ.IsSymmetricFrobeniusFunctional ↔
      (∀ a b : R, ψ (a * b) = ψ (b * a)) ∧
        ∀ I : Ideal R, (I : Set R) ⊆ LinearMap.ker ψ → I = ⊥ := by
  constructor
  · intro hψ
    refine ⟨hψ.apply_mul_comm, fun I hI ↦ (Submodule.eq_bot_iff I).mpr fun s hsI ↦ ?_⟩
    exact hψ.isFrobeniusFunctional.eq_zero_of_forall_right fun r ↦
      LinearMap.mem_ker.mp (hI (I.mul_mem_left r hsI))
  · rintro ⟨hcomm, hI⟩
    refine isSymmetricFrobeniusFunctional_of_forall_mul_right hcomm fun s hs ↦ ?_
    have hsub : ((Ideal.span ({s} : Set R) : Ideal R) : Set R) ⊆ LinearMap.ker ψ := by
      intro x hx
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp (SetLike.mem_coe.mp hx)
      exact LinearMap.mem_ker.mpr (hs r)
    have hbot := hI (Ideal.span ({s} : Set R)) hsub
    exact (Submodule.mem_bot R).mp (hbot ▸ Ideal.subset_span (Set.mem_singleton s))

end General

/-- On `ZMod m`, the identity linear map is a symmetric Frobenius functional. -/
theorem zmodSymmetricFrobeniusForm (m : ℕ) :
    (LinearMap.id : ZMod m →ₗ[ZMod m] ZMod m).IsSymmetricFrobeniusFunctional :=
  isSymmetricFrobeniusFunctional_of_forall_mul_right
    (fun a b ↦ mul_comm a b) (fun s hs ↦ by simpa using hs 1)

/-- Over a finite field `L` of prime characteristic `p`, `Algebra.trace (ZMod p) L` is a
symmetric Frobenius functional. -/
theorem finiteFieldSymmetricFrobeniusForm {p : ℕ} {L : Type*} [Fact p.Prime] [Field L] [Finite L]
    [Algebra (ZMod p) L] :
    (Algebra.trace (ZMod p) L).IsSymmetricFrobeniusFunctional := by
  refine isSymmetricFrobeniusFunctional_of_forall_mul_right
    (fun a b ↦ by rw [mul_comm]) (fun s hs ↦ ?_)
  by_contra hs0
  obtain ⟨c, hc⟩ := FiniteField.trace_surjective (K := ZMod p) (L := L) 1
  have h1 : Algebra.trace (ZMod p) L ((c * s⁻¹) * s) = 1 := by
    rw [mul_assoc, inv_mul_cancel₀ hs0, mul_one, hc]
  exact zero_ne_one (hs (c * s⁻¹) ▸ h1)

/-- The `ZMod p`-linear functional `A ↦ Algebra.trace (ZMod p) F (Matrix.trace A)` on
`Matrix (Fin n) (Fin n) F`. -/
noncomputable def matrixFrobeniusForm (p n : ℕ) (F : Type*) [Field F] [Algebra (ZMod p) F] :
    Matrix (Fin n) (Fin n) F →ₗ[ZMod p] ZMod p :=
  (Algebra.trace (ZMod p) F).comp (Matrix.traceLinearMap (Fin n) (ZMod p) F)

/-- Definitional unfolding of `matrixFrobeniusForm`. -/
theorem matrixFrobeniusForm_def (p n : ℕ) (F : Type*) [Field F] [Algebra (ZMod p) F] :
    matrixFrobeniusForm p n F =
      (Algebra.trace (ZMod p) F).comp (Matrix.traceLinearMap (Fin n) (ZMod p) F) := by rfl

/-- Evaluation formula for `matrixFrobeniusForm`. -/
@[simp, grind =]
theorem matrixFrobeniusForm_apply {p n : ℕ} {F : Type*} [Field F] [Algebra (ZMod p) F]
    (A : Matrix (Fin n) (Fin n) F) :
    matrixFrobeniusForm p n F A = Algebra.trace (ZMod p) F (Matrix.trace A) := by rfl

/-- Over a finite field `F` of prime characteristic `p`, `matrixFrobeniusForm p n F` is a
symmetric Frobenius functional on `Matrix (Fin n) (Fin n) F`. -/
theorem matrixSymmetricFrobeniusForm {p n : ℕ} {F : Type*} [Fact p.Prime] [Field F] [Finite F]
    [Algebra (ZMod p) F] :
    (matrixFrobeniusForm p n F).IsSymmetricFrobeniusFunctional := by
  refine isSymmetricFrobeniusFunctional_of_forall_mul_right
    (fun A B ↦ by simp [Matrix.trace_mul_comm A B]) (fun B hB ↦ ?_)
  refine (Matrix.isSymmetricFrobeniusFunctional_traceLinearMap (k := F)
    (Fin n)).isFrobeniusFunctional.eq_zero_of_forall_right fun A ↦ ?_
  refine (finiteFieldSymmetricFrobeniusForm (p := p)
    (L := F)).isFrobeniusFunctional.eq_zero_of_forall_right fun c ↦ ?_
  simpa [matrixFrobeniusForm_apply, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul] using
    hB (c • A)

/-- The `ZMod p`-linear functional `α ↦ Algebra.trace (ZMod p) F (α.coeff 1)` on the group
algebra `MonoidAlgebra F G`. -/
noncomputable def monoidAlgebraFrobeniusForm (p : ℕ) (F G : Type*) [Field F] [Algebra (ZMod p) F]
    [Monoid G] : MonoidAlgebra F G →ₗ[ZMod p] ZMod p :=
  ((Algebra.trace (ZMod p) F).comp (Finsupp.lapply (1 : G))).comp
    (MonoidAlgebra.coeffLinearEquiv (ZMod p)).toLinearMap

/-- Definitional unfolding of `monoidAlgebraFrobeniusForm`. -/
theorem monoidAlgebraFrobeniusForm_def (p : ℕ) (F G : Type*) [Field F] [Algebra (ZMod p) F]
    [Monoid G] :
    monoidAlgebraFrobeniusForm p F G =
      ((Algebra.trace (ZMod p) F).comp (Finsupp.lapply (1 : G))).comp
        (MonoidAlgebra.coeffLinearEquiv (ZMod p)).toLinearMap := by rfl

/-- Evaluation formula for `monoidAlgebraFrobeniusForm`. -/
@[simp, grind =]
theorem monoidAlgebraFrobeniusForm_apply {p : ℕ} {F G : Type*} [Field F] [Algebra (ZMod p) F]
    [Monoid G] (α : MonoidAlgebra F G) :
    monoidAlgebraFrobeniusForm p F G α = Algebra.trace (ZMod p) F (α.coeff 1) := by rfl

private lemma monoidAlgebra_coeff_mul_one_eq_sum {F G : Type*} [Semiring F] [Group G]
    [Fintype G] (α β : MonoidAlgebra F G) :
    (α * β).coeff 1 = ∑ g : G, α.coeff g * β.coeff g⁻¹ := by
  classical
  rw [MonoidAlgebra.coeff_mul, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp), Finset.sum_eq_single g⁻¹]
  · simp
  · intro h _ hne; simp [show g * h ≠ 1 from fun heq ↦ hne (eq_inv_of_mul_eq_one_right heq)]
  · intro hmem; exact absurd (Finset.mem_univ g⁻¹) hmem

/-- Over a finite field `F` of prime characteristic `p` and a finite group `G`,
`monoidAlgebraFrobeniusForm p F G` is a symmetric Frobenius functional on `MonoidAlgebra F G`. -/
theorem monoidAlgebraSymmetricFrobeniusForm {p : ℕ} {F G : Type*} [Fact p.Prime] [Field F]
    [Finite F] [Algebra (ZMod p) F] [Group G] [Finite G] :
    (monoidAlgebraFrobeniusForm p F G).IsSymmetricFrobeniusFunctional := by
  cases nonempty_fintype G
  refine isSymmetricFrobeniusFunctional_of_forall_mul_right (fun α β ↦ ?_) (fun β hβ ↦ ?_)
  · simp only [monoidAlgebraFrobeniusForm_apply, monoidAlgebra_coeff_mul_one_eq_sum]
    exact congrArg _ (Fintype.sum_equiv (Equiv.inv G) (fun g ↦ α.coeff g * β.coeff g⁻¹)
      (fun g ↦ β.coeff g * α.coeff g⁻¹) fun g ↦ by simp [mul_comm])
  · refine MonoidAlgebra.ext (Finsupp.ext fun g ↦ ?_)
    refine (finiteFieldSymmetricFrobeniusForm (p := p)
      (L := F)).isFrobeniusFunctional.eq_zero_of_forall_right fun c ↦ ?_
    have h1 : (MonoidAlgebra.single g⁻¹ c * β).coeff 1 = c * β.coeff g := by
      classical
      rw [monoidAlgebra_coeff_mul_one_eq_sum, Finset.sum_eq_single g⁻¹]
      · simp [MonoidAlgebra.coeff_single]
      · intro x _ hx; simp [MonoidAlgebra.coeff_single, hx.symm]
      · intro hmem; exact absurd (Finset.mem_univ g⁻¹) hmem
    simpa [monoidAlgebraFrobeniusForm_apply, h1] using hβ (MonoidAlgebra.single g⁻¹ c)

end SymmetricFrobenius

/-! ### 2. Frobenius Characters, Orthogonality, and Cayley Eigenvalues -/

section CharactersAndEigenvalues

variable {m : ℕ} {R : Type*} [Ring R] [Algebra (ZMod m) R]

/-- The additive character `a ↦ ζ ^ (ψ (r * a)).val` associated with `ψ` and `ζ : ℂ`. -/
def frobeniusChar (ψ : R →ₗ[ZMod m] ZMod m) (ζ : ℂ) (r a : R) : ℂ :=
  ζ ^ (ψ (r * a)).val

/-- Definitional unfolding of `frobeniusChar`. -/
theorem frobeniusChar_def (ψ : R →ₗ[ZMod m] ZMod m) (ζ : ℂ) :
    frobeniusChar ψ ζ = fun r a ↦ ζ ^ (ψ (r * a)).val := by rfl

/-- Evaluation formula for `frobeniusChar`. -/
@[simp, grind =]
theorem frobeniusChar_apply (ψ : R →ₗ[ZMod m] ZMod m) (ζ : ℂ) (r a : R) :
    frobeniusChar ψ ζ r a = ζ ^ (ψ (r * a)).val := by rfl

/-- At `r = 0`, `frobeniusChar ψ ζ 0 a = 1`. -/
theorem frobeniusChar_zero_left (ψ : R →ₗ[ZMod m] ZMod m) (ζ : ℂ) (a : R) :
    frobeniusChar ψ ζ 0 a = 1 := by simp [frobeniusChar]

/-- At `a = 0`, `frobeniusChar ψ ζ r 0 = 1`. -/
theorem frobeniusChar_zero_right (ψ : R →ₗ[ZMod m] ZMod m) (ζ : ℂ) (r : R) :
    frobeniusChar ψ ζ r 0 = 1 := by simp [frobeniusChar]

/-- Symmetry `frobeniusChar ψ ζ r a = frobeniusChar ψ ζ a r` when `ψ` is symmetric. -/
theorem frobeniusChar_comm {ψ : R →ₗ[ZMod m] ZMod m} (hψ : ψ.IsSymmetricFrobeniusFunctional)
    (ζ : ℂ) (r a : R) : frobeniusChar ψ ζ r a = frobeniusChar ψ ζ a r := by
  simp only [frobeniusChar_apply, hψ.apply_mul_comm r a]

private lemma zpow_zmod_val_add [NeZero m] {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m) (x y : ZMod m) :
    ζ ^ (x + y).val = ζ ^ x.val * ζ ^ y.val := by
  rw [← pow_add, ZMod.val_add]
  conv_rhs => rw [← Nat.div_add_mod (x.val + y.val) m]
  rw [pow_add, pow_mul, hζ.pow_eq_one, one_pow, one_mul]

/-- Right additivity `χ_r(a + b) = χ_r(a) * χ_r(b)` when `ζ ^ m = 1`. -/
theorem frobeniusChar_add_right [NeZero m] (ψ : R →ₗ[ZMod m] ZMod m) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ m) (r a b : R) :
    frobeniusChar ψ ζ r (a + b) = frobeniusChar ψ ζ r a * frobeniusChar ψ ζ r b := by
  simp only [frobeniusChar_apply, mul_add, map_add]
  exact zpow_zmod_val_add hζ (ψ (r * a)) (ψ (r * b))

/-- Left additivity `χ_{r₁ + r₂}(a) = χ_{r₁}(a) * χ_{r₂}(a)` when `ζ ^ m = 1`. -/
theorem frobeniusChar_add_left [NeZero m] (ψ : R →ₗ[ZMod m] ZMod m) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ m) (r₁ r₂ a : R) :
    frobeniusChar ψ ζ (r₁ + r₂) a = frobeniusChar ψ ζ r₁ a * frobeniusChar ψ ζ r₂ a := by
  simp only [frobeniusChar_apply, add_mul, map_add]
  exact zpow_zmod_val_add hζ (ψ (r₁ * a)) (ψ (r₂ * a))

/-- Negating the left argument equals negating the right argument. -/
theorem frobeniusChar_neg_left_eq_neg_right (ψ : R →ₗ[ZMod m] ZMod m) (ζ : ℂ) (r a : R) :
    frobeniusChar ψ ζ (-r) a = frobeniusChar ψ ζ r (-a) := by
  simp only [frobeniusChar_apply, neg_mul, mul_neg]

/-- Unit modulus `‖frobeniusChar ψ ζ r a‖ = 1` for a primitive `m`-th root of unity `ζ`. -/
theorem norm_frobeniusChar_eq_one [NeZero m] (ψ : R →ₗ[ZMod m] ZMod m) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ m) (r a : R) : ‖frobeniusChar ψ ζ r a‖ = 1 := by
  rw [frobeniusChar_apply, norm_pow, hζ.norm'_eq_one (NeZero.ne m), one_pow]

/-- Complex conjugation of `frobeniusChar ψ ζ r a` negates the argument. -/
theorem star_frobeniusChar [NeZero m] (ψ : R →ₗ[ZMod m] ZMod m) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ m) (r a : R) :
    star (frobeniusChar ψ ζ r a) = frobeniusChar ψ ζ r (-a) := by
  have hnorm := norm_frobeniusChar_eq_one ψ hζ r a
  have hne : frobeniusChar ψ ζ r a ≠ 0 := fun h0 ↦
    zero_ne_one (by rwa [h0, norm_zero] at hnorm)
  apply mul_left_cancel₀ hne
  have h1 : frobeniusChar ψ ζ r a * star (frobeniusChar ψ ζ r a) = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm, one_pow,
      Complex.ofReal_one]
  have h2 : frobeniusChar ψ ζ r a * frobeniusChar ψ ζ r (-a) = 1 := by
    rw [← frobeniusChar_add_right ψ hζ r a (-a), add_neg_cancel, frobeniusChar_zero_right]
  exact h1.trans h2.symm

/-- Character orthogonality on a finite `ℤ/m`-symmetric Frobenius ring `R`:
`∑ x : R, frobeniusChar ψ ζ d x = if d = 0 then |R| else 0`. -/
theorem sum_frobeniusChar_eq_ite [NeZero m] [Fintype R] [DecidableEq R]
    {ψ : R →ₗ[ZMod m] ZMod m} (hψ : ψ.IsSymmetricFrobeniusFunctional) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ m) (d : R) :
    ∑ x : R, frobeniusChar ψ ζ d x = if d = 0 then (Fintype.card R : ℂ) else 0 := by
  split_ifs with hd
  · subst hd; simp
  · have hex : ∃ x₀ : R, ψ (d * x₀) ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hd (hψ.isFrobeniusFunctional.eq_zero_of_forall_left hall)
    obtain ⟨x₀, hx₀⟩ := hex
    have hc_ne : frobeniusChar ψ ζ d x₀ ≠ 1 := fun h1 ↦ by
      rw [frobeniusChar_apply] at h1
      have hval0 := Nat.eq_zero_of_dvd_of_lt (hζ.dvd_of_pow_eq_one _ h1) (ZMod.val_lt _)
      exact hx₀ ((ZMod.val_eq_zero _).mp hval0)
    set S := ∑ x : R, frobeniusChar ψ ζ d x
    have hshift : frobeniusChar ψ ζ d x₀ * S = S := by
      rw [Finset.mul_sum]
      simp_rw [← frobeniusChar_add_right ψ hζ d x₀]
      exact Fintype.sum_equiv (Equiv.addLeft x₀)
        (fun x ↦ frobeniusChar ψ ζ d (x₀ + x)) (fun x ↦ frobeniusChar ψ ζ d x) fun _ ↦ rfl
    exact (mul_eq_zero.mp (by linear_combination hshift : (frobeniusChar ψ ζ d x₀ - 1) * S = 0))
      |>.resolve_left (sub_ne_zero.mpr hc_ne)

/-- Dual character orthogonality summing over the left index `r : R`. -/
theorem sum_frobeniusChar_left_eq_ite [NeZero m] [Fintype R] [DecidableEq R]
    {ψ : R →ₗ[ZMod m] ZMod m} (hψ : ψ.IsSymmetricFrobeniusFunctional) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ m) (d : R) :
    ∑ r : R, frobeniusChar ψ ζ r d = if d = 0 then (Fintype.card R : ℂ) else 0 := by
  simp_rw [frobeniusChar_comm hψ ζ _ d]
  exact sum_frobeniusChar_eq_ite hψ hζ d

/-- Complex Cayley eigenvalue sum `λ_r = ∑_{s ∈ S} ζ ^ (ψ (r * s)).val` over `S : Set R`. -/
noncomputable def cayleyEigenvalueC [Fintype R] (ψ : R →ₗ[ZMod m] ZMod m) (ζ : ℂ) (S : Set R)
    (r : R) : ℂ :=
  ∑ s ∈ @Finset.filter R (· ∈ S) (Classical.decPred (· ∈ S)) Finset.univ, frobeniusChar ψ ζ r s

/-- Definitional unfolding of `cayleyEigenvalueC`. -/
theorem cayleyEigenvalueC_def [Fintype R] (ψ : R →ₗ[ZMod m] ZMod m) (ζ : ℂ) (S : Set R)
    (r : R) :
    cayleyEigenvalueC ψ ζ S r =
      ∑ s ∈ @Finset.filter R (· ∈ S) (Classical.decPred (· ∈ S)) Finset.univ,
        frobeniusChar ψ ζ r s := by rfl

/-- Filter-sum expression for `cayleyEigenvalueC` with respect to any `DecidablePred (· ∈ S)`. -/
theorem cayleyEigenvalueC_eq_sum_filter [Fintype R] (ψ : R →ₗ[ZMod m] ZMod m) (ζ : ℂ)
    (S : Set R) [DecidablePred (· ∈ S)] (r : R) :
    cayleyEigenvalueC ψ ζ S r = ∑ s ∈ Finset.univ.filter (· ∈ S), frobeniusChar ψ ζ r s := by
  rw [cayleyEigenvalueC_def]; congr

/-- Real Cayley eigenvalue `λ_r = (cayleyEigenvalueC ψ ζ S r).re` of `Γ(R, S)`. -/
noncomputable def cayleyEigenvalue [Fintype R] (ψ : R →ₗ[ZMod m] ZMod m) (ζ : ℂ) (S : Set R)
    (r : R) : ℝ :=
  (cayleyEigenvalueC ψ ζ S r).re

/-- Definitional unfolding of `cayleyEigenvalue`. -/
theorem cayleyEigenvalue_def [Fintype R] (ψ : R →ₗ[ZMod m] ZMod m) (ζ : ℂ) (S : Set R) (r : R) :
    cayleyEigenvalue ψ ζ S r = (cayleyEigenvalueC ψ ζ S r).re := by rfl

/-- Negation symmetry `cayleyEigenvalueC ψ ζ S (-r) = cayleyEigenvalueC ψ ζ S r` when `S` is
closed under negation. -/
theorem cayleyEigenvalueC_neg [Fintype R] (ψ : R →ₗ[ZMod m] ZMod m) (ζ : ℂ) {S : Set R}
    (hsym : ∀ s ∈ S, -s ∈ S) (r : R) :
    cayleyEigenvalueC ψ ζ S (-r) = cayleyEigenvalueC ψ ζ S r := by
  classical
  rw [cayleyEigenvalueC_eq_sum_filter, cayleyEigenvalueC_eq_sum_filter]
  refine Finset.sum_bij (fun s _ ↦ -s) ?_ ?_ ?_ ?_
  · intro s hs
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsym s (Finset.mem_filter.mp hs).2⟩
  · intro s₁ _ s₂ _ h; exact neg_inj.mp h
  · intro s hs
    exact ⟨-s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsym s (Finset.mem_filter.mp hs).2⟩,
      neg_neg s⟩
  · intro s _; exact frobeniusChar_neg_left_eq_neg_right ψ ζ r s

/-- When `S` is negation-symmetric and `ζ` is a primitive `m`-th root of unity,
`(cayleyEigenvalue ψ ζ S r : ℂ) = cayleyEigenvalueC ψ ζ S r`. -/
theorem coe_cayleyEigenvalue [NeZero m] [Fintype R] (ψ : R →ₗ[ZMod m] ZMod m) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ m) {S : Set R} (hsym : ∀ s ∈ S, -s ∈ S) (r : R) :
    (cayleyEigenvalue ψ ζ S r : ℂ) = cayleyEigenvalueC ψ ζ S r := by
  classical
  have hstar : star (cayleyEigenvalueC ψ ζ S r) = cayleyEigenvalueC ψ ζ S r := by
    rw [cayleyEigenvalueC_eq_sum_filter, star_sum]
    simp_rw [star_frobeniusChar ψ hζ, ← frobeniusChar_neg_left_eq_neg_right]
    rw [← cayleyEigenvalueC_eq_sum_filter]
    exact cayleyEigenvalueC_neg ψ ζ hsym r
  exact Complex.conj_eq_iff_re.mp hstar

/-- Negation symmetry `cayleyEigenvalue ψ ζ S (-r) = cayleyEigenvalue ψ ζ S r` when `S` is
closed under negation. -/
theorem cayleyEigenvalue_neg [Fintype R] (ψ : R →ₗ[ZMod m] ZMod m) (ζ : ℂ) {S : Set R}
    (hsym : ∀ s ∈ S, -s ∈ S) (r : R) :
    cayleyEigenvalue ψ ζ S (-r) = cayleyEigenvalue ψ ζ S r := by
  rw [cayleyEigenvalue_def, cayleyEigenvalueC_neg ψ ζ hsym r, ← cayleyEigenvalue_def]

end CharactersAndEigenvalues

/-! ### 3. Spectral Expansion of `quantumWalk` and the Orthogonality Criterion -/

section SpectralAndOrthogonal

/-- Right-subtraction graph automorphism `x ↦ x - u` of `SimpleGraph.addCayley S` on an
additive commutative group. -/
def addCayleySubRightIso {G : Type*} [AddCommGroup G] (S : Set G) (u : G) :
    SimpleGraph.addCayley S ≃g SimpleGraph.addCayley S where
  toEquiv := Equiv.subRight u
  map_rel_iff' {x y} := by
    simp only [Equiv.subRight_apply, SimpleGraph.addCayley_adj, ne_eq, sub_left_inj]
    rw [show -(x - u) + (y - u) = -x + y by abel, show -(y - u) + (x - u) = -y + x by abel]

/-- Evaluation formula for `addCayleySubRightIso`. -/
@[simp, grind =]
theorem addCayleySubRightIso_apply {G : Type*} [AddCommGroup G] (S : Set G) (u x : G) :
    addCayleySubRightIso S u x = x - u := by rfl

/-- Translation invariance of the continuous-time quantum walk on `SimpleGraph.addCayley S`. -/
theorem quantumWalk_addCayley_apply {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]
    (S : Set G) [DecidableRel (SimpleGraph.addCayley S).Adj] (t : ℝ) (u v : G) :
    (SimpleGraph.addCayley S).quantumWalk t u v =
      (SimpleGraph.addCayley S).quantumWalk t 0 (v - u) := by
  rw [← (addCayleySubRightIso S u).quantumWalk_apply t u v, addCayleySubRightIso_apply,
    addCayleySubRightIso_apply, sub_self]

/-- Translation invariance of `HasPerfectStateTransferAt` on `SimpleGraph.addCayley S`. -/
theorem hasPerfectStateTransferAt_addCayley_iff {G : Type*} [Fintype G] [DecidableEq G]
    [AddCommGroup G] (S : Set G) [DecidableRel (SimpleGraph.addCayley S).Adj] (u v : G) (τ : ℝ) :
    (SimpleGraph.addCayley S).HasPerfectStateTransferAt u v τ ↔
      (SimpleGraph.addCayley S).HasPerfectStateTransferAt 0 (v - u) τ := by
  rw [← (addCayleySubRightIso S u).hasPerfectStateTransferAt_iff u v τ,
    addCayleySubRightIso_apply, addCayleySubRightIso_apply, sub_self]

/-- Translation invariance of `HasPerfectStateTransfer` on `SimpleGraph.addCayley S`. -/
theorem hasPerfectStateTransfer_addCayley_iff {G : Type*} [Fintype G] [DecidableEq G]
    [AddCommGroup G] (S : Set G) [DecidableRel (SimpleGraph.addCayley S).Adj] (u v : G) :
    (SimpleGraph.addCayley S).HasPerfectStateTransfer u v ↔
      (SimpleGraph.addCayley S).HasPerfectStateTransfer 0 (v - u) := by
  rw [← (addCayleySubRightIso S u).hasPerfectStateTransfer_iff u v,
    addCayleySubRightIso_apply, addCayleySubRightIso_apply, sub_self]

private lemma addCayley_adj_iff_sub_mem {G : Type*} [AddCommGroup G] {S : Set G}
    (hsym : ∀ s ∈ S, -s ∈ S) (x y : G) :
    (SimpleGraph.addCayley S).Adj x y ↔ x ≠ y ∧ y - x ∈ S := by
  rw [SimpleGraph.addCayley_adj]
  refine and_congr_right fun _ ↦ ?_
  rw [show -x + y = y - x by abel, show -y + x = -(y - x) by abel]
  exact ⟨fun h ↦ h.elim id fun hn ↦ neg_neg (y - x) ▸ hsym _ hn, Or.inl⟩

private lemma neg_mem_sdiff_zero {R : Type*} [AddGroup R] {S : Set R} (hsym : ∀ s ∈ S, -s ∈ S) :
    ∀ s ∈ S \ {(0 : R)}, -s ∈ S \ {(0 : R)} :=
  fun s hs ↦ ⟨hsym s hs.1, fun h0 ↦ hs.2 (neg_eq_zero.mp h0)⟩

private lemma cayleyEigenvalue_sub_eq_sdiff_zero {m : ℕ} {R : Type*} [Fintype R] [Ring R]
    [Algebra (ZMod m) R] (ψ : R →ₗ[ZMod m] ZMod m) (ζ : ℂ) (S : Set R) (r₁ r₂ : R) :
    cayleyEigenvalue ψ ζ S r₁ - cayleyEigenvalue ψ ζ S r₂ =
      cayleyEigenvalue ψ ζ (S \ {0}) r₁ - cayleyEigenvalue ψ ζ (S \ {0}) r₂ := by
  classical
  have hsplit (r : R) : cayleyEigenvalueC ψ ζ S r =
      cayleyEigenvalueC ψ ζ (S \ {0}) r + if (0 : R) ∈ S then 1 else 0 := by
    rw [cayleyEigenvalueC_eq_sum_filter, cayleyEigenvalueC_eq_sum_filter]
    split_ifs with h0
    · have hf : Finset.univ.filter (· ∈ S) =
          insert (0 : R) (Finset.univ.filter (· ∈ S \ {(0 : R)})) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_sdiff,
          Set.mem_singleton_iff, Finset.mem_insert]
        exact ⟨fun hx ↦ by by_cases hx0 : x = 0 <;> [exact Or.inl hx0; exact Or.inr ⟨hx, hx0⟩],
          fun hx ↦ hx.elim (fun hx0 ↦ hx0.symm ▸ h0) And.left⟩
      rw [hf, Finset.sum_insert (by simp), frobeniusChar_zero_right, add_comm]
    · have hf : Finset.univ.filter (· ∈ S) = Finset.univ.filter (· ∈ S \ {(0 : R)}) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_sdiff,
          Set.mem_singleton_iff]
        exact ⟨fun hx ↦ ⟨hx, fun hx0 ↦ h0 (hx0 ▸ hx)⟩, And.left⟩
      rw [hf, add_zero]
  simp only [cayleyEigenvalue_def, hsplit, Complex.add_re]; ring

private lemma adjMatrix_mul_charMatrix {m : ℕ} [NeZero m] {R : Type*} [Fintype R]
    [DecidableEq R] [Ring R] [Algebra (ZMod m) R] (ψ : R →ₗ[ZMod m] ZMod m) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ m) {S : Set R} (hsym : ∀ s ∈ S, -s ∈ S)
    [DecidableRel (SimpleGraph.addCayley S).Adj] :
    (SimpleGraph.addCayley S).adjMatrix ℂ * Matrix.of (fun x r ↦ frobeniusChar ψ ζ r x) =
      Matrix.of (fun x r ↦ frobeniusChar ψ ζ r x) *
        Matrix.diagonal (fun r ↦ cayleyEigenvalueC ψ ζ (S \ {0}) r) := by
  classical
  ext x r
  rw [Matrix.mul_apply, Matrix.mul_diagonal, Matrix.of_apply]
  simp only [SimpleGraph.adjMatrix_apply, Matrix.of_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite, Finset.sum_const_zero, add_zero]
  have hsum :
      (∑ y ∈ Finset.univ.filter ((SimpleGraph.addCayley S).Adj x), frobeniusChar ψ ζ r y) =
        ∑ u ∈ Finset.univ.filter (· ∈ S \ {(0 : R)}), frobeniusChar ψ ζ r (x + u) := by
    refine Finset.sum_bij (fun y _ ↦ y - x) ?_ ?_ ?_ ?_
    · intro y hy
      have hadj := (addCayley_adj_iff_sub_mem hsym x y).mp (Finset.mem_filter.mp hy).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj.2, sub_ne_zero.mpr hadj.1.symm⟩
    · intro y₁ _ y₂ _ h; exact sub_left_inj.mp h
    · intro u hu
      obtain ⟨huS, hu0⟩ := (Finset.mem_filter.mp hu).2
      refine ⟨x + u, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (addCayley_adj_iff_sub_mem hsym x (x + u)).mpr ⟨?_, by simpa using huS⟩⟩, by abel⟩
      exact fun heq ↦ hu0 (by simpa using heq.symm)
    · intro y _; simp
  rw [hsum, cayleyEigenvalueC_eq_sum_filter, Finset.mul_sum]
  exact Finset.sum_congr rfl fun u _ ↦ frobeniusChar_add_right ψ hζ r x u

/-- Spectral expansion of `quantumWalk` on `SimpleGraph.addCayley S`: for a negation-symmetric
connection set `S`, the `(0, s)` transition amplitude equals
`|R|⁻¹ * ∑ r, exp(i t λ'_{r}) * χ_r(s)` where `λ'_r` is the loop-free Cayley eigenvalue over
`S \ {0}`. -/
theorem quantumWalk_addCayley_zero_apply_sdiff_zero {m : ℕ} [NeZero m] {R : Type*} [Fintype R]
    [DecidableEq R] [Ring R] [Algebra (ZMod m) R] {ψ : R →ₗ[ZMod m] ZMod m}
    (hψ : ψ.IsSymmetricFrobeniusFunctional) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m) {S : Set R}
    (hsym : ∀ x ∈ S, -x ∈ S) [DecidableRel (SimpleGraph.addCayley S).Adj] (t : ℝ) (s : R) :
    (SimpleGraph.addCayley S).quantumWalk t 0 s =
      (Fintype.card R : ℂ)⁻¹ * ∑ r : R,
        Complex.exp (Complex.I * (t : ℂ) * (cayleyEigenvalue ψ ζ (S \ {0}) r : ℂ)) *
          frobeniusChar ψ ζ r s := by
  have hcard_ne : (Fintype.card R : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let M : Matrix R R ℂ := Matrix.of (fun x r ↦ frobeniusChar ψ ζ r x)
  let M_inv : Matrix R R ℂ := (Fintype.card R : ℂ)⁻¹ • Mᴴ
  have hMM_inv : M * M_inv = 1 := by
    ext x y; dsimp only [M_inv]
    rw [Matrix.mul_smul, Matrix.smul_apply, Matrix.mul_apply, Matrix.one_apply, smul_eq_mul]
    simp_rw [Matrix.conjTranspose_apply, M, Matrix.of_apply, star_frobeniusChar ψ hζ,
      ← frobeniusChar_add_right ψ hζ, ← sub_eq_add_neg]
    rw [sum_frobeniusChar_left_eq_ite hψ hζ (x - y), if_congr sub_eq_zero rfl rfl]
    split_ifs <;> [exact inv_mul_cancel₀ hcard_ne; exact mul_zero _]
  have hM_invM : M_inv * M = 1 := by
    ext r₁ r₂; dsimp only [M_inv]
    rw [Matrix.smul_mul, Matrix.smul_apply, Matrix.mul_apply, Matrix.one_apply, smul_eq_mul]
    simp_rw [Matrix.conjTranspose_apply, M, Matrix.of_apply, star_frobeniusChar ψ hζ,
      ← frobeniusChar_neg_left_eq_neg_right, ← frobeniusChar_add_left ψ hζ]
    rw [sum_frobeniusChar_eq_ite hψ hζ (-r₁ + r₂),
      if_congr ⟨fun h ↦ neg_add_eq_zero.mp h, fun h ↦ by simp [h]⟩ rfl rfl]
    split_ifs <;> [exact inv_mul_cancel₀ hcard_ne; exact mul_zero _]
  let U_M : (Matrix R R ℂ)ˣ := ⟨M, M_inv, hMM_inv, hM_invM⟩
  let d : R → ℂ := fun r ↦ Complex.I * (t : ℂ) * cayleyEigenvalueC ψ ζ (S \ {0}) r
  have hadj : ((Complex.I * (t : ℂ)) • (SimpleGraph.addCayley S).adjMatrix ℂ) * M =
      M * Matrix.diagonal d := by
    dsimp only [M]
    rw [Matrix.smul_mul, adjMatrix_mul_charMatrix ψ hζ hsym, ← Matrix.mul_smul,
      ← Matrix.diagonal_smul]
    rfl
  have hconj : (Complex.I * (t : ℂ)) • (SimpleGraph.addCayley S).adjMatrix ℂ =
      (U_M : Matrix R R ℂ) * Matrix.diagonal d * ((U_M⁻¹ : (Matrix R R ℂ)ˣ) : Matrix R R ℂ) := by
    change _ = M * Matrix.diagonal d * M_inv
    rw [← hadj, Matrix.mul_assoc, hMM_inv, Matrix.mul_one]
  have hexp := congrArg (fun X : Matrix R R ℂ ↦ X 0 s)
    ((SimpleGraph.addCayley S).quantumWalk_def t ▸ hconj ▸ Matrix.exp_units_conj U_M
      (Matrix.diagonal d))
  rw [Matrix.exp_diagonal, Pi.exp_def] at hexp
  simp only [← Complex.exp_eq_exp_ℂ] at hexp
  change (SimpleGraph.addCayley S).quantumWalk t 0 s =
    (M * Matrix.diagonal (fun r ↦ Complex.exp (d r)) * M_inv) 0 s at hexp
  rw [hexp]; dsimp only [M_inv]
  rw [Matrix.mul_smul, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul]
  congr 1
  simp_rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply, M, Matrix.of_apply,
    frobeniusChar_zero_right, one_mul, star_frobeniusChar ψ hζ,
    ← frobeniusChar_neg_left_eq_neg_right]
  have hsym₀ := neg_mem_sdiff_zero hsym
  refine Fintype.sum_equiv (Equiv.neg R)
    (fun r ↦ Complex.exp (d r) * frobeniusChar ψ ζ (-r) s)
    (fun r ↦ Complex.exp (Complex.I * (t : ℂ) * (cayleyEigenvalue ψ ζ (S \ {0}) r : ℂ)) *
      frobeniusChar ψ ζ r s) fun r ↦ ?_
  simp only [Equiv.neg_apply, d, ← coe_cayleyEigenvalue ψ hζ hsym₀,
    cayleyEigenvalue_neg ψ ζ hsym₀]

/-- Spectral expansion of `quantumWalk` on `SimpleGraph.addCayley S` when `0 ∉ S`. -/
theorem quantumWalk_addCayley_zero_apply {m : ℕ} [NeZero m] {R : Type*} [Fintype R]
    [DecidableEq R] [Ring R] [Algebra (ZMod m) R] {ψ : R →ₗ[ZMod m] ZMod m}
    (hψ : ψ.IsSymmetricFrobeniusFunctional) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m) {S : Set R}
    (hsym : ∀ x ∈ S, -x ∈ S) (h0 : (0 : R) ∉ S) [DecidableRel (SimpleGraph.addCayley S).Adj]
    (t : ℝ) (s : R) :
    (SimpleGraph.addCayley S).quantumWalk t 0 s =
      (Fintype.card R : ℂ)⁻¹ * ∑ r : R,
        Complex.exp (Complex.I * (t : ℂ) * (cayleyEigenvalue ψ ζ S r : ℂ)) *
          frobeniusChar ψ ζ r s := by
  have hsdiff : S \ {(0 : R)} = S := sdiff_eq_left.mpr (Set.disjoint_singleton_right.mpr h0)
  simpa only [hsdiff] using quantumWalk_addCayley_zero_apply_sdiff_zero hψ hζ hsym t s

/-- Equality condition in the triangle inequality for an average of unit-modulus complex
numbers: `‖|ι|⁻¹ * ∑ i, z i‖ = 1 ↔ ∀ i j, z i = z j`. -/
theorem norm_inv_card_mul_sum_eq_one_iff {ι : Type*} [Fintype ι] [Nonempty ι] {z : ι → ℂ}
    (hz : ∀ i, ‖z i‖ = 1) :
    ‖(Fintype.card ι : ℂ)⁻¹ * ∑ i : ι, z i‖ = 1 ↔ ∀ i j : ι, z i = z j := by
  have hcard_ne : (Fintype.card ι : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  constructor
  · intro hnorm
    set γ : ℂ := (Fintype.card ι : ℂ)⁻¹ * ∑ i : ι, z i
    have hγ_sum : ∑ i : ι, z i = (Fintype.card ι : ℂ) * γ := by
      dsimp only [γ]
      rw [← mul_assoc, mul_inv_cancel₀ hcard_ne, one_mul]
    have hγ_conj : γ * star γ = 1 := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm, one_pow,
        Complex.ofReal_one]
    let u : ι → ℂ := fun i ↦ z i * star γ
    have hu_norm (i : ι) : ‖u i‖ = 1 := by
      simp [u, hz i, hnorm]
    have hu_sum : ∑ i : ι, u i = (Fintype.card ι : ℂ) := by
      simp only [u, ← Finset.sum_mul, hγ_sum, mul_assoc, hγ_conj, mul_one]
    have hre_sum : ∑ i : ι, (1 - (u i).re) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      have hre := congrArg Complex.re hu_sum
      rw [Complex.re_sum, Complex.natCast_re] at hre
      linarith
    have hu_eq (i : ι) : z i = γ := by
      have hnonneg : ∀ k ∈ (Finset.univ : Finset ι), 0 ≤ 1 - (u k).re := fun k _ ↦ by
        linarith [Complex.re_le_norm (u k), hu_norm k]
      have hre1 : (u i).re = 1 := by
        linarith [(Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hre_sum i (Finset.mem_univ i)]
      have him0 : (u i).im = 0 := by
        have hsq := Complex.normSq_eq_norm_sq (u i)
        rw [Complex.normSq_apply, hre1, hu_norm i, one_pow] at hsq
        nlinarith
      have hu1 : z i * star γ = 1 := Complex.ext hre1 him0
      calc
        z i = z i * (star γ * γ) := by rw [mul_comm (star γ) γ, hγ_conj, mul_one]
        _ = (z i * star γ) * γ := (mul_assoc _ _ _).symm
        _ = γ := by rw [hu1, one_mul]
    exact fun i j ↦ (hu_eq i).trans (hu_eq j).symm
  · intro hall
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    have hsum : ∑ i : ι, z i = (Fintype.card ι : ℂ) * z i₀ := by
      rw [Finset.sum_congr rfl fun i _ ↦ hall i i₀, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul]
    rw [hsum, ← mul_assoc, inv_mul_cancel₀ hcard_ne, one_mul, hz i₀]

private lemma zmod_eq_zero_of_coprime_mul_val_div_eq_int {m c : ℕ} [NeZero m] (hc : c.Coprime m)
    {x : ZMod m} {z : ℤ} (hz : (c : ℝ) * (x.val : ℝ) / (m : ℝ) = (z : ℝ)) : x = 0 := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  have hcast : ((c * x.val : ℕ) : ℝ) = ((z * (m : ℤ) : ℤ) : ℝ) := by
    push_cast; field_simp [hm0] at hz; linarith
  have hint : ((c * x.val : ℕ) : ℤ) = z * (m : ℤ) :=
    Int.cast_injective (α := ℝ) (by simpa using hcast)
  have hdvd : m ∣ x.val :=
    hc.symm.dvd_of_dvd_mul_left (Int.natCast_dvd_natCast.mp ⟨z, by linear_combination hint⟩)
  exact (ZMod.val_eq_zero x).mp (Nat.eq_zero_of_dvd_of_lt hdvd (ZMod.val_lt x))

private lemma mod_one_congr_of_coprime {m : ℕ} [NeZero m] {R : Type*} [Fintype R] [Ring R]
    [Algebra (ZMod m) R] {ψ : R →ₗ[ZMod m] ZMod m} (hψ : ψ.IsSymmetricFrobeniusFunctional)
    {ζ : ℂ} {S : Set R} (hsym : ∀ x ∈ S, -x ∈ S) (s : R) (t : ℝ) {c d : ℕ}
    (hc : c.Coprime m) (hd : d.Coprime m)
    (hP : ∀ r₁ r₂ : R, ∃ z : ℤ,
      (cayleyEigenvalue ψ ζ S r₁ - cayleyEigenvalue ψ ζ S r₂) * (t / (2 * Real.pi)) +
        (c : ℝ) * ((ψ ((r₁ - r₂) * s)).val : ℝ) / (m : ℝ) = z) :
    ∀ r₁ r₂ : R, ∃ z : ℤ,
      (cayleyEigenvalue ψ ζ S r₁ - cayleyEigenvalue ψ ζ S r₂) * (t / (2 * Real.pi)) +
        (d : ℝ) * ((ψ ((r₁ - r₂) * s)).val : ℝ) / (m : ℝ) = z := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  have h2s : s + s = 0 := by
    refine hψ.isFrobeniusFunctional.eq_zero_of_forall_right fun r ↦ ?_
    obtain ⟨z, hz⟩ := hP r (-r)
    rw [cayleyEigenvalue_neg ψ ζ hsym r, sub_self, zero_mul, zero_add,
      show (r - -r) * s = r * (s + s) by noncomm_ring] at hz
    exact zmod_eq_zero_of_coprime_mul_val_div_eq_int hc hz
  intro r₁ r₂
  obtain ⟨z, hz⟩ := hP r₁ r₂
  set x : ZMod m := ψ ((r₁ - r₂) * s)
  have hx2 : x + x = 0 := by simp only [x, ← map_add, ← mul_add, h2s, mul_zero, map_zero]
  obtain ⟨q, hq⟩ : m ∣ 2 * x.val := by
    rw [two_mul]
    exact Nat.dvd_of_mod_eq_zero (by simpa [ZMod.val_add] using congrArg ZMod.val hx2)
  have hlt : x.val < m := ZMod.val_lt x
  have hq_cases : q = 0 ∨ q = 1 := by
    have hm_pos : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
    have hq_lt : q < 2 := by nlinarith
    omega
  rcases hq_cases with rfl | rfl
  · exact ⟨z, by simpa [x, show x.val = 0 by omega] using hz⟩
  · have hm_even : 2 * x.val = m := by omega
    have h2m : 2 ∣ m := ⟨x.val, hm_even.symm⟩
    have hc_odd : ¬ (2 ∣ c) := fun h2c ↦ by
      have := Nat.le_of_dvd Nat.one_pos (hc.gcd_eq_one ▸ Nat.dvd_gcd h2c h2m); omega
    have hd_odd : ¬ (2 ∣ d) := fun h2d ↦ by
      have := Nat.le_of_dvd Nat.one_pos (hd.gcd_eq_one ▸ Nat.dvd_gcd h2d h2m); omega
    obtain ⟨u, hu⟩ : ∃ u : ℤ, (d : ℤ) - (c : ℤ) = 2 * u := ⟨((d : ℤ) - (c : ℤ)) / 2, by omega⟩
    have hdiff_int : ((d : ℤ) - (c : ℤ)) * (x.val : ℤ) = u * (m : ℤ) := by
      have hm_int : (2 : ℤ) * (x.val : ℤ) = (m : ℤ) := by exact_mod_cast hm_even
      linear_combination (x.val : ℤ) * hu + u * hm_int
    have hdiff_real :
        (d : ℝ) * (x.val : ℝ) / (m : ℝ) = (c : ℝ) * (x.val : ℝ) / (m : ℝ) + (u : ℝ) := by
      have hreal : ((d : ℝ) - (c : ℝ)) * (x.val : ℝ) = (u : ℝ) * (m : ℝ) := by
        exact_mod_cast hdiff_int
      field_simp [hm0]; linarith
    exact ⟨z + u, by rw [hdiff_real]; push_cast; linarith⟩

/-- Modulus-one characterization of `(SimpleGraph.addCayley S).quantumWalk t 0 s` at arbitrary
real time `t : ℝ`. -/
theorem norm_quantumWalk_addCayley_zero_eq_one_iff {m : ℕ} [NeZero m] {R : Type*} [Fintype R]
    [DecidableEq R] [Ring R] [Algebra (ZMod m) R] {ψ : R →ₗ[ZMod m] ZMod m}
    (hψ : ψ.IsSymmetricFrobeniusFunctional) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m) {S : Set R}
    (hsym : ∀ x ∈ S, -x ∈ S) [DecidableRel (SimpleGraph.addCayley S).Adj] (t : ℝ) (s : R) :
    ‖(SimpleGraph.addCayley S).quantumWalk t 0 s‖ = 1 ↔
      ∀ r₁ r₂ : R, ∃ z : ℤ,
        (cayleyEigenvalue ψ ζ S r₁ - cayleyEigenvalue ψ ζ S r₂) * (t / (2 * Real.pi)) +
          ((ψ ((r₁ - r₂) * s)).val : ℝ) / (m : ℝ) = z := by
  rw [quantumWalk_addCayley_zero_apply_sdiff_zero hψ hζ hsym t s]
  let z : R → ℂ := fun r ↦
    Complex.exp (Complex.I * (t : ℂ) * (cayleyEigenvalue ψ ζ (S \ {0}) r : ℂ)) *
      frobeniusChar ψ ζ r s
  have hz_norm (r : R) : ‖z r‖ = 1 := by
    dsimp only [z]
    rw [norm_mul, show Complex.I * (t : ℂ) * (cayleyEigenvalue ψ ζ (S \ {0}) r : ℂ) =
      Complex.I * ((t * cayleyEigenvalue ψ ζ (S \ {0}) r : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_exp_I_mul_ofReal, norm_frobeniusChar_eq_one ψ hζ, one_mul]
  rw [norm_inv_card_mul_sum_eq_one_iff hz_norm]
  obtain ⟨k, _, hk, hζk⟩ := (Complex.isPrimitiveRoot_iff ζ m (NeZero.ne m)).mp hζ
  have hm0_c : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  have hpi_ne : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have hterm (r₁ r₂ : R) : z r₁ = z r₂ ↔ ∃ n : ℤ,
      (cayleyEigenvalue ψ ζ S r₁ - cayleyEigenvalue ψ ζ S r₂) * (t / (2 * Real.pi)) +
        (k : ℝ) * ((ψ ((r₁ - r₂) * s)).val : ℝ) / (m : ℝ) = n := by
    have hconj2 : z r₂ * star (z r₂) = 1 := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz_norm r₂, one_pow,
        Complex.ofReal_one]
    have hmul_iff : z r₁ = z r₂ ↔ z r₁ * star (z r₂) = 1 := ⟨fun h ↦ h ▸ hconj2, fun h ↦ by
      rw [show z r₁ = (z r₁ * star (z r₂)) * z r₂ by
        rw [mul_assoc, mul_comm (star _) _, hconj2, mul_one], h, one_mul]⟩
    have hstar_exp (θ : ℝ) : star (Complex.exp (Complex.I * (t : ℂ) * (θ : ℂ))) =
        Complex.exp (-(Complex.I * (t : ℂ) * (θ : ℂ))) := by
      rw [Complex.star_def, ← Complex.exp_conj]; congr 1; simp [mul_assoc]
    have hprod : z r₁ * star (z r₂) = Complex.exp ((2 * (Real.pi : ℂ) * Complex.I) *
        (((cayleyEigenvalue ψ ζ S r₁ - cayleyEigenvalue ψ ζ S r₂) * (t / (2 * Real.pi)) +
          (k : ℝ) * ((ψ ((r₁ - r₂) * s)).val : ℝ) / (m : ℝ) : ℝ) : ℂ)) := by
      dsimp only [z]
      rw [star_mul', hstar_exp, star_frobeniusChar ψ hζ, ← frobeniusChar_neg_left_eq_neg_right]
      calc
        _ = (Complex.exp (Complex.I * (t : ℂ) * (cayleyEigenvalue ψ ζ (S \ {0}) r₁ : ℂ)) *
              Complex.exp (-(Complex.I * (t : ℂ) * (cayleyEigenvalue ψ ζ (S \ {0}) r₂ : ℂ)))) *
              (frobeniusChar ψ ζ r₁ s * frobeniusChar ψ ζ (-r₂) s) := by ring
        _ = Complex.exp (Complex.I * (t : ℂ) *
              ((cayleyEigenvalue ψ ζ S r₁ - cayleyEigenvalue ψ ζ S r₂ : ℝ) : ℂ)) *
              frobeniusChar ψ ζ (r₁ - r₂) s := by
            rw [← Complex.exp_add, ← frobeniusChar_add_left ψ hζ, ← sub_eq_add_neg r₁ r₂,
              cayleyEigenvalue_sub_eq_sdiff_zero ψ ζ S r₁ r₂]
            congr 2; push_cast; ring
        _ = _ := by
            rw [frobeniusChar_apply, ← hζk, ← Complex.exp_nat_mul, ← Complex.exp_add]
            congr 1
            have hpi_r : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
            push_cast; field_simp [hm0_c, hpi_r]
    rw [hmul_iff, hprod, Complex.exp_eq_one_iff]
    refine exists_congr fun n ↦ ⟨fun hn ↦ ?_, fun hn ↦ ?_⟩
    · have hn' : (((cayleyEigenvalue ψ ζ S r₁ - cayleyEigenvalue ψ ζ S r₂) * (t / (2 * Real.pi)) +
          (k : ℝ) * ((ψ ((r₁ - r₂) * s)).val : ℝ) / (m : ℝ) : ℝ) : ℂ) = (n : ℂ) :=
        mul_left_cancel₀ hpi_ne (by linear_combination hn)
      exact_mod_cast hn'
    · rw [show (((cayleyEigenvalue ψ ζ S r₁ - cayleyEigenvalue ψ ζ S r₂) * (t / (2 * Real.pi)) +
          (k : ℝ) * ((ψ ((r₁ - r₂) * s)).val : ℝ) / (m : ℝ) : ℝ) : ℂ) = (n : ℂ) by
        exact_mod_cast hn]; ring
  simp_rw [hterm]
  exact ⟨fun h ↦ by simpa only [Nat.cast_one, one_mul] using
      mod_one_congr_of_coprime hψ hsym s t hk (Nat.coprime_one_left m) h,
    fun h ↦ mod_one_congr_of_coprime hψ hsym s t (Nat.coprime_one_left m) hk
      (by simpa only [Nat.cast_one, one_mul] using h)⟩

/-- Orthogonality criterion for perfect state transfer from `0` to `s ≠ 0` at time `t > 0` on
`Γ(R, S)` over a finite `ℤ/m`-symmetric Frobenius ring `R`: PST occurs if and only if
`(λ_{r₁} - λ_{r₂}) * (t / (2π)) + ψ((r₁ - r₂) s) / m ≡ 0 (mod 1)` for all `r₁, r₂ ∈ R`. -/
theorem hasPerfectStateTransferAt_zero_iff {m : ℕ} [NeZero m] {R : Type*} [Fintype R]
    [DecidableEq R] [Ring R] [Algebra (ZMod m) R] {ψ : R →ₗ[ZMod m] ZMod m}
    (hψ : ψ.IsSymmetricFrobeniusFunctional) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m) {S : Set R}
    (hsym : ∀ x ∈ S, -x ∈ S) [DecidableRel (SimpleGraph.addCayley S).Adj] {s : R} (hs : s ≠ 0)
    {t : ℝ} (ht : 0 < t) :
    (SimpleGraph.addCayley S).HasPerfectStateTransferAt 0 s t ↔
      ∀ r₁ r₂ : R, ∃ z : ℤ,
        (cayleyEigenvalue ψ ζ S r₁ - cayleyEigenvalue ψ ζ S r₂) * (t / (2 * Real.pi)) +
          ((ψ ((r₁ - r₂) * s)).val : ℝ) / (m : ℝ) = z := by
  rw [(SimpleGraph.addCayley S).hasPerfectStateTransferAt_iff_norm_eq_one,
    norm_quantumWalk_addCayley_zero_eq_one_iff hψ hζ hsym t s]
  exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨hs.symm, ht, h⟩⟩

end SpectralAndOrthogonal

/-! ### 4. `U`-Unitary Cayley Graphs, `Δ`, `Δ_U`, and `n`-Sum Obstruction to PST -/

section UUnitaryAndNSum

/-- The additive subgroup `Δ ≤ R` generated by differences `r₁ - r₂` of elements with equal
Cayley eigenvalues `λ_{r₁} = λ_{r₂}`. -/
noncomputable def eigenvalueEqSubgroup {m : ℕ} {R : Type*} [Fintype R] [Ring R]
    [Algebra (ZMod m) R] (ψ : R →ₗ[ZMod m] ZMod m) (ζ : ℂ) (S : Set R) : AddSubgroup R :=
  AddSubgroup.closure
    {d : R | ∃ r₁ r₂ : R, cayleyEigenvalue ψ ζ S r₁ = cayleyEigenvalue ψ ζ S r₂ ∧ r₁ - r₂ = d}

/-- Definitional unfolding of `eigenvalueEqSubgroup`. -/
theorem eigenvalueEqSubgroup_def {m : ℕ} {R : Type*} [Fintype R] [Ring R] [Algebra (ZMod m) R]
    (ψ : R →ₗ[ZMod m] ZMod m) (ζ : ℂ) (S : Set R) :
    eigenvalueEqSubgroup ψ ζ S = AddSubgroup.closure
      {d : R | ∃ r₁ r₂ : R,
        cayleyEigenvalue ψ ζ S r₁ = cayleyEigenvalue ψ ζ S r₂ ∧ r₁ - r₂ = d} := by rfl

/-- Any difference `r₁ - r₂` with `cayleyEigenvalue ψ ζ S r₁ = cayleyEigenvalue ψ ζ S r₂`
belongs to `eigenvalueEqSubgroup ψ ζ S`. -/
theorem sub_mem_eigenvalueEqSubgroup {m : ℕ} {R : Type*} [Fintype R] [Ring R]
    [Algebra (ZMod m) R] (ψ : R →ₗ[ZMod m] ZMod m) (ζ : ℂ) (S : Set R) {r₁ r₂ : R}
    (h : cayleyEigenvalue ψ ζ S r₁ = cayleyEigenvalue ψ ζ S r₂) :
    r₁ - r₂ ∈ eigenvalueEqSubgroup ψ ζ S :=
  AddSubgroup.subset_closure ⟨r₁, r₂, h, rfl⟩

/-- If `Γ(R, S)` exhibits PST from `0` to `s` at time `t`, then `ψ (d * s) = 0` for every
`d ∈ eigenvalueEqSubgroup ψ ζ S`. -/
theorem apply_mul_eq_zero_of_mem_eigenvalueEqSubgroup {m : ℕ} [NeZero m] {R : Type*} [Fintype R]
    [DecidableEq R] [Ring R] [Algebra (ZMod m) R] {ψ : R →ₗ[ZMod m] ZMod m}
    (hψ : ψ.IsSymmetricFrobeniusFunctional) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m) {S : Set R}
    (hsym : ∀ x ∈ S, -x ∈ S) [DecidableRel (SimpleGraph.addCayley S).Adj] {s : R} {t : ℝ}
    (hpst : (SimpleGraph.addCayley S).HasPerfectStateTransferAt 0 s t) {d : R}
    (hd : d ∈ eigenvalueEqSubgroup ψ ζ S) :
    ψ (d * s) = 0 := by
  obtain ⟨hs0, ht0, _⟩ := ((SimpleGraph.addCayley S).hasPerfectStateTransferAt_def 0 s t).mp hpst
  have horth := (hasPerfectStateTransferAt_zero_iff hψ hζ hsym hs0.symm ht0).mp hpst
  rw [eigenvalueEqSubgroup_def] at hd
  refine AddSubgroup.closure_induction (p := fun x _ ↦ ψ (x * s) = 0) ?_ ?_ ?_ ?_ hd
  · rintro _ ⟨r₁, r₂, heig, rfl⟩
    obtain ⟨z, hz⟩ := horth r₁ r₂
    rw [heig, sub_self, zero_mul, zero_add] at hz
    exact zmod_eq_zero_of_coprime_mul_val_div_eq_int (Nat.coprime_one_left m) (by simpa using hz)
  · simp
  · intro x y _ _ hx hy; rw [add_mul, map_add, hx, hy, add_zero]
  · intro x _ hx; rw [neg_mul, map_neg, hx, neg_zero]

/-- If `eigenvalueEqSubgroup ψ ζ S = ⊤`, then `Γ(R, S)` admits no perfect state transfer between
any pair of vertices. -/
theorem not_hasPerfectStateTransfer_of_eigenvalueEqSubgroup_eq_top {m : ℕ} [NeZero m]
    {R : Type*} [Fintype R] [DecidableEq R] [Ring R] [Algebra (ZMod m) R]
    {ψ : R →ₗ[ZMod m] ZMod m} (hψ : ψ.IsSymmetricFrobeniusFunctional) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ m) {S : Set R} (hsym : ∀ x ∈ S, -x ∈ S)
    [DecidableRel (SimpleGraph.addCayley S).Adj] (htop : eigenvalueEqSubgroup ψ ζ S = ⊤)
    (u v : R) :
    ¬ (SimpleGraph.addCayley S).HasPerfectStateTransfer u v := by
  rw [hasPerfectStateTransfer_addCayley_iff,
    (SimpleGraph.addCayley S).hasPerfectStateTransfer_def]
  rintro ⟨t, hpst⟩
  have hne : v - u ≠ 0 :=
    (((SimpleGraph.addCayley S).hasPerfectStateTransferAt_def 0 (v - u) t).mp hpst).1.symm
  exact hne (hψ.isFrobeniusFunctional.eq_zero_of_forall_right fun d ↦
    apply_mul_eq_zero_of_mem_eigenvalueEqSubgroup hψ hζ hsym hpst (htop ▸ AddSubgroup.mem_top d))

/-- A subset `S ⊆ R` is `U`-unitary (for a subgroup `U ≤ Rˣ`) if `S` is stable under left and
right multiplication by elements of `U`. -/
def IsUUnitarySet {R : Type*} [Ring R] (U : Subgroup Rˣ) (S : Set R) : Prop :=
  ∀ u₁ ∈ U, ∀ u₂ ∈ U, ∀ s ∈ S, (u₁ : R) * s * (u₂ : R) ∈ S

/-- Definitional unfolding of `IsUUnitarySet`. -/
theorem isUUnitarySet_def {R : Type*} [Ring R] (U : Subgroup Rˣ) (S : Set R) :
    IsUUnitarySet U S ↔ ∀ u₁ ∈ U, ∀ u₂ ∈ U, ∀ s ∈ S, (u₁ : R) * s * (u₂ : R) ∈ S := Iff.rfl

/-- Logical characterization of `IsUUnitarySet`. -/
@[simp, grind =]
theorem isUUnitarySet_iff {R : Type*} [Ring R] {U : Subgroup Rˣ} {S : Set R} :
    IsUUnitarySet U S ↔ ∀ u₁ ∈ U, ∀ u₂ ∈ U, ∀ s ∈ S, (u₁ : R) * s * (u₂ : R) ∈ S := Iff.rfl

/-- When `-1 ∈ U`, every `U`-unitary subset `S` is closed under negation. -/
theorem IsUUnitarySet.neg_mem {R : Type*} [Ring R] {U : Subgroup Rˣ} {S : Set R}
    (hS : IsUUnitarySet U S) (hneg : (-1 : Rˣ) ∈ U) {s : R} (hs : s ∈ S) : -s ∈ S := by
  simpa using hS (-1) hneg 1 U.one_mem s hs

/-- For `U = ⊤`, `IsUUnitarySet` recovers `IsGcdSet`. -/
theorem isUUnitarySet_top_iff {R : Type*} [Ring R] (S : Set R) :
    IsUUnitarySet (⊤ : Subgroup Rˣ) S ↔ IsGcdSet R S := by simp [isUUnitarySet_def]

/-- Bi-invariance of `cayleyEigenvalueC` under `r ↦ u₁ * r * u₂` for `u₁, u₂ ∈ U` when `S` is
`U`-unitary and `ψ` is symmetric. -/
theorem cayleyEigenvalueC_mul_eq {m : ℕ} {R : Type*} [Fintype R] [Ring R] [Algebra (ZMod m) R]
    {ψ : R →ₗ[ZMod m] ZMod m} (hψ : ψ.IsSymmetricFrobeniusFunctional) (ζ : ℂ)
    {U : Subgroup Rˣ} {S : Set R} (hS : IsUUnitarySet U S) {u₁ u₂ : Rˣ} (hu₁ : u₁ ∈ U)
    (hu₂ : u₂ ∈ U) (r : R) :
    cayleyEigenvalueC ψ ζ S ((u₁ : R) * r * (u₂ : R)) = cayleyEigenvalueC ψ ζ S r := by
  classical
  rw [cayleyEigenvalueC_eq_sum_filter, cayleyEigenvalueC_eq_sum_filter]
  refine Finset.sum_bij (fun s _ ↦ (u₂ : R) * s * (u₁ : R)) ?_ ?_ ?_ ?_
  · intro s hs
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hS u₂ hu₂ u₁ hu₁ s (Finset.mem_filter.mp hs).2⟩
  · intro s₁ _ s₂ _ h
    calc
      s₁ = ((u₂⁻¹ : Rˣ) : R) * ((u₂ : R) * s₁ * (u₁ : R)) * ((u₁⁻¹ : Rˣ) : R) := by
        simp [mul_assoc]
      _ = ((u₂⁻¹ : Rˣ) : R) * ((u₂ : R) * s₂ * (u₁ : R)) * ((u₁⁻¹ : Rˣ) : R) := by rw [h]
      _ = s₂ := by simp [mul_assoc]
  · intro s hs
    refine ⟨((u₂⁻¹ : Rˣ) : R) * s * ((u₁⁻¹ : Rˣ) : R),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        hS u₂⁻¹ (U.inv_mem hu₂) u₁⁻¹ (U.inv_mem hu₁) s (Finset.mem_filter.mp hs).2⟩, ?_⟩
    simp [mul_assoc]
  · intro s _
    simp only [frobeniusChar_apply]
    have hmul : ψ (((u₁ : R) * r * (u₂ : R)) * s) = ψ (r * ((u₂ : R) * s * (u₁ : R))) := by
      calc
        ψ (((u₁ : R) * r * (u₂ : R)) * s) = ψ ((u₁ : R) * (r * (u₂ : R) * s)) := by
          simp [mul_assoc]
        _ = ψ ((r * (u₂ : R) * s) * (u₁ : R)) := hψ.apply_mul_comm _ _
        _ = ψ (r * ((u₂ : R) * s * (u₁ : R))) := by simp [mul_assoc]
    rw [hmul]

/-- Bi-invariance of `cayleyEigenvalue` under `r ↦ u₁ * r * u₂` for `u₁, u₂ ∈ U` when `S` is
`U`-unitary and `ψ` is symmetric. -/
theorem cayleyEigenvalue_mul_eq {m : ℕ} {R : Type*} [Fintype R] [Ring R] [Algebra (ZMod m) R]
    {ψ : R →ₗ[ZMod m] ZMod m} (hψ : ψ.IsSymmetricFrobeniusFunctional) (ζ : ℂ)
    {U : Subgroup Rˣ} {S : Set R} (hS : IsUUnitarySet U S) {u₁ u₂ : Rˣ} (hu₁ : u₁ ∈ U)
    (hu₂ : u₂ ∈ U) (r : R) :
    cayleyEigenvalue ψ ζ S ((u₁ : R) * r * (u₂ : R)) = cayleyEigenvalue ψ ζ S r := by
  rw [cayleyEigenvalue_def, cayleyEigenvalueC_mul_eq hψ ζ hS hu₁ hu₂ r, ← cayleyEigenvalue_def]

/-- The additive subgroup `Δ_U ≤ R` generated by differences `(u₁ : R) - (u₂ : R)` for
`u₁, u₂ ∈ U`. -/
def unitDiffSubgroup {R : Type*} [Ring R] (U : Subgroup Rˣ) : AddSubgroup R :=
  AddSubgroup.closure {d : R | ∃ u₁ ∈ U, ∃ u₂ ∈ U, (u₁ : R) - (u₂ : R) = d}

/-- Definitional unfolding of `unitDiffSubgroup`. -/
theorem unitDiffSubgroup_def {R : Type*} [Ring R] (U : Subgroup Rˣ) :
    unitDiffSubgroup U =
      AddSubgroup.closure {d : R | ∃ u₁ ∈ U, ∃ u₂ ∈ U, (u₁ : R) - (u₂ : R) = d} := by rfl

/-- Every difference `(u₁ : R) - (u₂ : R)` with `u₁, u₂ ∈ U` belongs to `unitDiffSubgroup U`. -/
theorem sub_mem_unitDiffSubgroup {R : Type*} [Ring R] {U : Subgroup Rˣ} {u₁ u₂ : Rˣ}
    (hu₁ : u₁ ∈ U) (hu₂ : u₂ ∈ U) : (u₁ : R) - (u₂ : R) ∈ unitDiffSubgroup U :=
  AddSubgroup.subset_closure ⟨u₁, hu₁, u₂, hu₂, rfl⟩

/-- Inclusion `Δ_U ≤ Δ` (`unitDiffSubgroup U ≤ eigenvalueEqSubgroup ψ ζ S`) when `S` is
`U`-unitary. -/
theorem unitDiffSubgroup_le_eigenvalueEqSubgroup {m : ℕ} {R : Type*} [Fintype R] [Ring R]
    [Algebra (ZMod m) R] {ψ : R →ₗ[ZMod m] ZMod m} (hψ : ψ.IsSymmetricFrobeniusFunctional)
    (ζ : ℂ) {U : Subgroup Rˣ} {S : Set R} (hS : IsUUnitarySet U S) :
    unitDiffSubgroup U ≤ eigenvalueEqSubgroup ψ ζ S := by
  rw [unitDiffSubgroup_def, AddSubgroup.closure_le]
  rintro _ ⟨u₁, hu₁, u₂, hu₂, rfl⟩
  refine sub_mem_eigenvalueEqSubgroup ψ ζ S ?_
  rw [show (u₁ : R) = ((u₁ * u₂⁻¹ : Rˣ) : R) * (u₂ : R) * ((1 : Rˣ) : R) by simp [mul_assoc]]
  exact cayleyEigenvalue_mul_eq hψ ζ hS (U.mul_mem hu₁ (U.inv_mem hu₂)) U.one_mem (u₂ : R)

private lemma sum_two_mul_mem_unitDiffSubgroup {R : Type*} [Ring R] {U : Subgroup Rˣ}
    (hneg : (-1 : Rˣ) ∈ U) :
    ∀ (k : ℕ) (f : Fin (2 * k) → R),
      (∀ i, f i ∈ Units.val '' (U : Set Rˣ)) → ∑ i, f i ∈ unitDiffSubgroup U
  | 0, _, _ => by simp
  | k + 1, f, hf => by
      change ∑ i : Fin ((2 * k + 1) + 1), f i ∈ unitDiffSubgroup U
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, add_assoc]
      refine AddSubgroup.add_mem _
        (sum_two_mul_mem_unitDiffSubgroup hneg k (fun i ↦ f i.castSucc.castSucc)
          fun i ↦ hf i.castSucc.castSucc) ?_
      obtain ⟨u₁, hu₁, hfu₁⟩ := hf (Fin.last (2 * k)).castSucc
      obtain ⟨u₂, hu₂, hfu₂⟩ := hf (Fin.last (2 * k + 1))
      rw [← hfu₁, ← hfu₂, show (u₁ : R) + (u₂ : R) = (u₁ : R) - (((-1 : Rˣ) * u₂ : Rˣ) : R) by
        simp]
      exact sub_mem_unitDiffSubgroup hu₁ (U.mul_mem hneg hu₂)

/-- If `-1 ∈ U` and `R` has the `n`-sum property with respect to `U`, then
`unitDiffSubgroup U = ⊤`. -/
theorem unitDiffSubgroup_eq_top_of_hasNSumProperty {R : Type*} [Ring R] {U : Subgroup Rˣ}
    (hneg : (-1 : Rˣ) ∈ U) {n : ℕ} (hsum : HasNSumProperty n (Units.val '' (U : Set Rˣ))) :
    unitDiffSubgroup U = ⊤ := by
  have h1 : (1 : R) ∈ Units.val '' (U : Set Rˣ) := ⟨1, U.one_mem, Units.val_one⟩
  have hsum2 : HasNSumProperty (2 * n) (Units.val '' (U : Set Rˣ)) :=
    hsum.of_le_of_one_mem (by omega) h1
  rw [AddSubgroup.eq_top_iff']
  intro a
  obtain ⟨f, hfU, hfa⟩ := hsum2 a
  exact hfa ▸ sum_two_mul_mem_unitDiffSubgroup hneg n f hfU

/-- If `-1 ∈ U ≤ Rˣ`, `R` has the `n`-sum property with respect to `U`, and `Γ(R, S)` is a
`U`-unitary Cayley graph over a finite `ℤ/m`-symmetric Frobenius ring `R`, then `Γ(R, S)` has no
perfect state transfer. -/
theorem not_hasPerfectStateTransfer_of_hasNSumProperty {m : ℕ} [NeZero m] {R : Type*}
    [Fintype R] [DecidableEq R] [Ring R] [Algebra (ZMod m) R] {ψ : R →ₗ[ZMod m] ZMod m}
    (hψ : ψ.IsSymmetricFrobeniusFunctional) {U : Subgroup Rˣ} (hneg : (-1 : Rˣ) ∈ U) {n : ℕ}
    (hsum : HasNSumProperty n (Units.val '' (U : Set Rˣ))) {S : Set R}
    (hS : IsUUnitarySet U S) [DecidableRel (SimpleGraph.addCayley S).Adj] (u v : R) :
    ¬ (SimpleGraph.addCayley S).HasPerfectStateTransfer u v := by
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (m : ℂ))
  have hζ : IsPrimitiveRoot ζ m := Complex.isPrimitiveRoot_exp m (NeZero.ne m)
  have htop : eigenvalueEqSubgroup ψ ζ S = ⊤ :=
    top_unique (unitDiffSubgroup_eq_top_of_hasNSumProperty hneg hsum ▸
      unitDiffSubgroup_le_eigenvalueEqSubgroup hψ ζ hS)
  exact not_hasPerfectStateTransfer_of_eigenvalueEqSubgroup_eq_top hψ hζ
    (fun s hs ↦ hS.neg_mem hneg hs) htop u v

/-- Every gcd-graph over a finite `ℤ/m`-symmetric Frobenius ring with the `2`-sum property has
no perfect state transfer. -/
theorem not_hasPerfectStateTransfer_gcd_of_hasTwoSumProperty {m : ℕ} [NeZero m] {R : Type*}
    [Fintype R] [DecidableEq R] [Ring R] [Algebra (ZMod m) R] {ψ : R →ₗ[ZMod m] ZMod m}
    (hψ : ψ.IsSymmetricFrobeniusFunctional) (hR : HasTwoSumProperty R) {S : Set R}
    (hS : IsGcdSet R S) [DecidableRel (SimpleGraph.addCayley S).Adj] (u v : R) :
    ¬ (SimpleGraph.addCayley S).HasPerfectStateTransfer u v := by
  have himg : Units.val '' ((⊤ : Subgroup Rˣ) : Set Rˣ) = {x : R | IsUnit x} := by
    ext x; simp [IsUnit]
  have hsum : HasNSumProperty 2 (Units.val '' ((⊤ : Subgroup Rˣ) : Set Rˣ)) := by
    rw [himg]; exact (hasTwoSumProperty_def R).mp hR
  exact not_hasPerfectStateTransfer_of_hasNSumProperty hψ (U := ⊤) (Subgroup.mem_top _)
    hsum ((isUUnitarySet_top_iff S).mpr hS) u v

/-- Specialization to `ZMod m`: if `ZMod m` has the `2`-sum property and `S` is a gcd-set, then
`Γ(ZMod m, S)` has no perfect state transfer. -/
theorem not_hasPerfectStateTransfer_gcd_zmod {m : ℕ} [NeZero m]
    (hm : HasTwoSumProperty (ZMod m)) {S : Set (ZMod m)} (hS : IsGcdSet (ZMod m) S)
    [DecidableRel (SimpleGraph.addCayley S).Adj] (u v : ZMod m) :
    ¬ (SimpleGraph.addCayley S).HasPerfectStateTransfer u v :=
  not_hasPerfectStateTransfer_gcd_of_hasTwoSumProperty (zmodSymmetricFrobeniusForm m) hm hS u v

/-- Specialization to `Matrix (Fin n) (Fin n) F` over a finite field `F` (with no `ψ` binder):
if `Mₙ(F)` has the `2`-sum property and `S` is a gcd-set, then `Γ(Mₙ(F), S)` has no PST. -/
theorem not_hasPerfectStateTransfer_gcd_matrix {n : ℕ} {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (hM : HasTwoSumProperty (Matrix (Fin n) (Fin n) F))
    {S : Set (Matrix (Fin n) (Fin n) F)} (hS : IsGcdSet (Matrix (Fin n) (Fin n) F) S)
    [DecidableRel (SimpleGraph.addCayley S).Adj] (A B : Matrix (Fin n) (Fin n) F) :
    ¬ (SimpleGraph.addCayley S).HasPerfectStateTransfer A B := by
  let p := ringChar F
  have hp : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
  have _ : NeZero p := ⟨hp.out.ne_zero⟩
  let _ : Algebra (ZMod p) F := ZMod.algebra F p
  exact not_hasPerfectStateTransfer_gcd_of_hasTwoSumProperty
    (matrixSymmetricFrobeniusForm (p := p) (n := n) (F := F)) hM hS A B

/-- Unconditional specialization to `Matrix (Fin n) (Fin n) F` for `2 ≤ n` over any finite field
`F`: every gcd-graph over `Mₙ(F)` has no perfect state transfer. -/
theorem not_hasPerfectStateTransfer_gcd_matrix_of_two_le {n : ℕ} {F : Type*} [Field F]
    [Fintype F] [DecidableEq F] (hn : 2 ≤ n) {S : Set (Matrix (Fin n) (Fin n) F)}
    (hS : IsGcdSet (Matrix (Fin n) (Fin n) F) S)
    [DecidableRel (SimpleGraph.addCayley S).Adj] (A B : Matrix (Fin n) (Fin n) F) :
    ¬ (SimpleGraph.addCayley S).HasPerfectStateTransfer A B :=
  not_hasPerfectStateTransfer_gcd_matrix (matrix_hasTwoSumProperty hn) hS A B

/-- Specialization to the group algebra `MonoidAlgebra F G` of a finite group `G` over a finite
field `F` (with no `ψ` binder): if `F[G]` has the `2`-sum property and `S` is a gcd-set, then
`Γ(F[G], S)` has no perfect state transfer. -/
theorem not_hasPerfectStateTransfer_gcd_monoidAlgebra {F G : Type*} [Field F] [Finite F]
    [Group G] [Finite G] [Fintype (MonoidAlgebra F G)] [DecidableEq (MonoidAlgebra F G)]
    (hFG : HasTwoSumProperty (MonoidAlgebra F G)) {S : Set (MonoidAlgebra F G)}
    (hS : IsGcdSet (MonoidAlgebra F G) S) [DecidableRel (SimpleGraph.addCayley S).Adj]
    (α β : MonoidAlgebra F G) :
    ¬ (SimpleGraph.addCayley S).HasPerfectStateTransfer α β := by
  let p := ringChar F
  have hp : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
  have _ : NeZero p := ⟨hp.out.ne_zero⟩
  let _ : Algebra (ZMod p) F := ZMod.algebra F p
  exact not_hasPerfectStateTransfer_gcd_of_hasTwoSumProperty
    (monoidAlgebraSymmetricFrobeniusForm (p := p) (F := F) (G := G)) hFG hS α β

end UUnitaryAndNSum

/-! ### 5. Non-Existence of PST on `Γ(L, U_{L/F}^±)` via the Equal-Norm Difference Ideal `Δ₂` -/

section NormalizedUnitsPST

/-- The additive subgroup `Δ₂ ≤ L` generated by differences `r₁ - r₂` of nonzero elements
`r₁, r₂ ∈ Lˣ` with `Algebra.norm F r₁ = Algebra.norm F r₂`. -/
def sameNormDiffSubgroup (F L : Type*) [Field F] [Field L] [Algebra F L] : AddSubgroup L :=
  AddSubgroup.closure
    {d : L | ∃ r₁ r₂ : L, r₁ ≠ 0 ∧ r₂ ≠ 0 ∧ Algebra.norm F r₁ = Algebra.norm F r₂ ∧ r₁ - r₂ = d}

/-- Definitional unfolding of `sameNormDiffSubgroup`. -/
theorem sameNormDiffSubgroup_def (F L : Type*) [Field F] [Field L] [Algebra F L] :
    sameNormDiffSubgroup F L =
      AddSubgroup.closure {d : L | ∃ r₁ r₂ : L,
        r₁ ≠ 0 ∧ r₂ ≠ 0 ∧ Algebra.norm F r₁ = Algebra.norm F r₂ ∧ r₁ - r₂ = d} := by rfl

/-- Any difference `r₁ - r₂` of nonzero elements with equal `F`-norm lies in
`sameNormDiffSubgroup F L`. -/
theorem sub_mem_sameNormDiffSubgroup {F L : Type*} [Field F] [Field L] [Algebra F L]
    {r₁ r₂ : L} (hr₁ : r₁ ≠ 0) (hr₂ : r₂ ≠ 0) (hnorm : Algebra.norm F r₁ = Algebra.norm F r₂) :
    r₁ - r₂ ∈ sameNormDiffSubgroup F L :=
  AddSubgroup.subset_closure ⟨r₁, r₂, hr₁, hr₂, hnorm, rfl⟩

/-- `pmNormOneSet F L` is `pmNormOneSubgroup F L`-unitary. -/
theorem isUUnitarySet_pmNormOneSet (F L : Type*) [Field F] [Field L] [Algebra F L] :
    IsUUnitarySet (pmNormOneSubgroup F L) (pmNormOneSet F L) := by
  have hmul : ∀ {x y : L}, x ∈ pmNormOneSet F L → y ∈ pmNormOneSet F L →
      x * y ∈ pmNormOneSet F L := by
    intro x y hx hy
    rw [mem_pmNormOneSet] at hx hy ⊢
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact Or.inl (by rw [map_mul, hx, hy, mul_one])
    · exact Or.inr (by rw [show -(x * y) = x * -y by ring, map_mul, hx, hy, mul_one])
    · exact Or.inr (by rw [show -(x * y) = -x * y by ring, map_mul, hx, hy, mul_one])
    · exact Or.inl (by rw [show x * y = -x * -y by ring, map_mul, hx, hy, mul_one])
  intro u₁ hu₁ u₂ hu₂ s hs
  exact hmul (hmul (mem_pmNormOneSet.mpr (mem_pmNormOneSubgroup.mp hu₁)) hs)
    (mem_pmNormOneSet.mpr (mem_pmNormOneSubgroup.mp hu₂))

/-- Inclusion `Δ₂ ≤ Δ` (`sameNormDiffSubgroup F L ≤ eigenvalueEqSubgroup ψ ζ (pmNormOneSet F L)`)
for any symmetric Frobenius functional `ψ` on `L`. -/
theorem sameNormDiffSubgroup_le_eigenvalueEqSubgroup {m : ℕ} {F L : Type*} [Field F] [Field L]
    [Fintype L] [Algebra F L] [Algebra (ZMod m) L] {ψ : L →ₗ[ZMod m] ZMod m}
    (hψ : ψ.IsSymmetricFrobeniusFunctional) (ζ : ℂ) :
    sameNormDiffSubgroup F L ≤ eigenvalueEqSubgroup ψ ζ (pmNormOneSet F L) := by
  rw [sameNormDiffSubgroup_def, AddSubgroup.closure_le]
  rintro _ ⟨r₁, r₂, hr₁, hr₂, hnorm, rfl⟩
  refine sub_mem_eigenvalueEqSubgroup ψ ζ (pmNormOneSet F L) ?_
  let u : Lˣ := Units.mk0 (r₁ * r₂⁻¹) (mul_ne_zero hr₁ (inv_ne_zero hr₂))
  have hnr₂ : Algebra.norm F r₂ ≠ 0 := fun h0 ↦ by
    have h1 : Algebra.norm F r₂ * Algebra.norm F r₂⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ hr₂, map_one]
    rw [h0, zero_mul] at h1; exact zero_ne_one h1
  have hu_mem : u ∈ pmNormOneSubgroup F L := by
    rw [mem_pmNormOneSubgroup]; left; apply mul_right_cancel₀ hnr₂
    rw [← map_mul, Units.val_mk0, mul_assoc, inv_mul_cancel₀ hr₂, mul_one, one_mul, hnorm]
  rw [show r₁ = (u : L) * r₂ * ((1 : Lˣ) : L) by simp [u, mul_assoc, inv_mul_cancel₀ hr₂]]
  exact cayleyEigenvalue_mul_eq hψ ζ (isUUnitarySet_pmNormOneSet F L) hu_mem
    (pmNormOneSubgroup F L).one_mem r₂

/-- Multiplicative absorption `a * d ∈ sameNormDiffSubgroup F L` for all `a : L` and
`d ∈ sameNormDiffSubgroup F L`, showing that `Δ₂` is an ideal of `L`. -/
theorem mul_mem_sameNormDiffSubgroup {F L : Type*} [Field F] [Field L] [Algebra F L] (a : L)
    {d : L} (hd : d ∈ sameNormDiffSubgroup F L) :
    a * d ∈ sameNormDiffSubgroup F L := by
  by_cases ha : a = 0
  · subst ha; simp
  · rw [sameNormDiffSubgroup_def] at hd
    refine AddSubgroup.closure_induction (p := fun x _ ↦ a * x ∈ sameNormDiffSubgroup F L)
      ?_ ?_ ?_ ?_ hd
    · rintro _ ⟨r₁, r₂, hr₁, hr₂, hnorm, rfl⟩
      rw [mul_sub]
      refine sub_mem_sameNormDiffSubgroup (mul_ne_zero ha hr₁) (mul_ne_zero ha hr₂) ?_
      rw [map_mul, map_mul, hnorm]
    · simp
    · intro x y _ _ hx hy; rw [mul_add]; exact (sameNormDiffSubgroup F L).add_mem hx hy
    · intro x _ hx; rw [mul_neg]; exact (sameNormDiffSubgroup F L).neg_mem hx

/-- `sameNormDiffSubgroup F L` packaged as an ideal of `L`. -/
def sameNormDiffIdeal (F L : Type*) [Field F] [Field L] [Algebra F L] : Ideal L where
  carrier := sameNormDiffSubgroup F L
  add_mem' ha hb := (sameNormDiffSubgroup F L).add_mem ha hb
  zero_mem' := (sameNormDiffSubgroup F L).zero_mem
  smul_mem' a _ hx := mul_mem_sameNormDiffSubgroup a hx

/-- Definitional carrier characterization of `sameNormDiffIdeal`. -/
@[simp, grind =]
theorem mem_sameNormDiffIdeal {F L : Type*} [Field F] [Field L] [Algebra F L] {x : L} :
    x ∈ sameNormDiffIdeal F L ↔ x ∈ sameNormDiffSubgroup F L := by
  rfl

/-- For a nontrivial finite field extension `L / F` (`1 < Module.finrank F L`), `normOneSet F L`
contains an element `u ≠ 1`, so `sameNormDiffSubgroup F L = ⊤`. -/
theorem sameNormDiffSubgroup_eq_top {F L : Type*} [Field F] [Field L] [Finite L] [Algebra F L]
    (hLF : 1 < Module.finrank F L) :
    sameNormDiffSubgroup F L = ⊤ := by
  have _ : Finite F := Finite.of_injective (algebraMap F L) (algebraMap F L).injective
  have hq : 2 ≤ Nat.card F := Finite.one_lt_card
  have hcardL : Nat.card L = Nat.card F ^ Module.finrank F L := Module.natCard_eq_pow_finrank
  have hsq_le : Nat.card F ^ 2 ≤ Nat.card L := hcardL ▸ Nat.pow_le_pow_right (by omega) hLF
  have hdiv : 1 < (Nat.card L - 1) / (Nat.card F - 1) := by
    have h1 : (Nat.card F - 1) * (Nat.card F + 1) = Nat.card F ^ 2 - 1 := by
      zify [show 1 ≤ Nat.card F by omega, show 1 ≤ Nat.card F ^ 2 by nlinarith]; ring
    have hle : Nat.card F + 1 ≤ (Nat.card L - 1) / (Nat.card F - 1) :=
      (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; omega)
    omega
  have hcard_norm1 : 1 < Nat.card {x : L // Algebra.norm F x = 1} := by
    rwa [FiniteField.natCard_norm_fiber_of_ne_zero (K := F) (L := L) one_ne_zero]
  have _ : Nontrivial {x : L // Algebra.norm F x = 1} :=
    Finite.one_lt_card_iff_nontrivial.mp hcard_norm1
  obtain ⟨⟨u, hu_norm⟩, hu_ne⟩ := exists_ne (⟨1, map_one _⟩ : {x : L // Algebra.norm F x = 1})
  have hu1 : u ≠ 1 := fun h ↦ hu_ne (Subtype.ext h)
  have hu0 : u ≠ 0 := fun h0 ↦ zero_ne_one (by rwa [h0, Algebra.norm_zero] at hu_norm)
  have hmem : u - 1 ∈ sameNormDiffIdeal F L :=
    sub_mem_sameNormDiffSubgroup hu0 one_ne_zero (hu_norm.trans (map_one _).symm)
  have hne_bot : sameNormDiffIdeal F L ≠ ⊥ := fun hbot ↦
    sub_ne_zero.mpr hu1 ((Submodule.mem_bot L).mp (hbot ▸ hmem))
  have htop_ideal : sameNormDiffIdeal F L = ⊤ :=
    (Ideal.eq_bot_or_top (sameNormDiffIdeal F L)).resolve_left hne_bot
  rw [AddSubgroup.eq_top_iff']
  exact fun x ↦ mem_sameNormDiffIdeal.mp (htop_ideal ▸ Submodule.mem_top)

/-- Every nontrivial finite field extension `L / F` (`1 < Module.finrank F L`) has the `4`-sum
property with respect to `pmNormOneSet F L`, by the classification `thm_normalized_units_fields`
and monotonicity `hasNSumProperty_pmNormOneSet_iff_le`. -/
theorem hasFourSumProperty_pmNormOneSet {F L : Type*} [Field F] [Field L] [Finite L]
    [Algebra F L] (hLF : 1 < Module.finrank F L) :
    HasNSumProperty 4 (pmNormOneSet F L) := by
  have _ : Finite F := Finite.of_injective (algebraMap F L) (algebraMap F L).injective
  have hmem := (thm_normalized_units_fields (F := F) (L := L) hLF).2.1
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
  exact (hasNSumProperty_pmNormOneSet_iff_le hLF (by decide)).mpr (by omega)

/-- First proof route for the absence of perfect state transfer on `Γ(L, U_{L/F}^±)`: since
`L / F` (`1 < Module.finrank F L`) has the `4`-sum property with respect to `pmNormOneSet F L`
and `-1 ∈ pmNormOneSubgroup F L`, `not_hasPerfectStateTransfer_of_hasNSumProperty` rules out PST
between any vertices `u, v : L`. -/
theorem not_hasPerfectStateTransfer_addCayley_pmNormOneSet_via_fourSum {F L : Type*} [Field F]
    [Field L] [Fintype L] [DecidableEq L] [Algebra F L] (hLF : 1 < Module.finrank F L)
    [DecidableRel (SimpleGraph.addCayley (pmNormOneSet F L)).Adj] (u v : L) :
    ¬ (SimpleGraph.addCayley (pmNormOneSet F L)).HasPerfectStateTransfer u v := by
  let p := ringChar L
  have hp : Fact p.Prime := ⟨CharP.char_is_prime L p⟩
  have _ : NeZero p := ⟨hp.out.ne_zero⟩
  let _ : Algebra (ZMod p) L := ZMod.algebra L p
  have hsum : HasNSumProperty 4 (Units.val '' ((pmNormOneSubgroup F L) : Set Lˣ)) := by
    rw [coe_pmNormOneSubgroup]
    exact hasFourSumProperty_pmNormOneSet hLF
  have hneg : (-1 : Lˣ) ∈ pmNormOneSubgroup F L :=
    (mem_pmNormOneSubgroup (u := -1)).mpr (Or.inr (by simp))
  exact not_hasPerfectStateTransfer_of_hasNSumProperty
    (finiteFieldSymmetricFrobeniusForm (p := p) (L := L)) hneg hsum
    (isUUnitarySet_pmNormOneSet F L) u v

/-- For every nontrivial finite field extension `L / F` (`1 < Module.finrank F L`), the
normalized-unit Cayley graph `Γ(L, U_{L/F}^±)` has no perfect state transfer. -/
theorem not_hasPerfectStateTransfer_addCayley_pmNormOneSet {F L : Type*} [Field F] [Field L]
    [Fintype L] [DecidableEq L] [Algebra F L] (hLF : 1 < Module.finrank F L)
    [DecidableRel (SimpleGraph.addCayley (pmNormOneSet F L)).Adj] (u v : L) :
    ¬ (SimpleGraph.addCayley (pmNormOneSet F L)).HasPerfectStateTransfer u v := by
  let p := ringChar L
  have hp : Fact p.Prime := ⟨CharP.char_is_prime L p⟩
  have _ : NeZero p := ⟨hp.out.ne_zero⟩
  let _ : Algebra (ZMod p) L := ZMod.algebra L p
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (p : ℂ))
  have hζ : IsPrimitiveRoot ζ p := Complex.isPrimitiveRoot_exp p (NeZero.ne p)
  have hψ : (Algebra.trace (ZMod p) L).IsSymmetricFrobeniusFunctional :=
    finiteFieldSymmetricFrobeniusForm (p := p) (L := L)
  have htop : eigenvalueEqSubgroup (Algebra.trace (ZMod p) L) ζ (pmNormOneSet F L) = ⊤ :=
    top_unique (sameNormDiffSubgroup_eq_top hLF ▸
      sameNormDiffSubgroup_le_eigenvalueEqSubgroup hψ ζ)
  exact not_hasPerfectStateTransfer_of_eigenvalueEqSubgroup_eq_top hψ hζ
    (fun _ hs ↦ neg_mem_pmNormOneSet hs) htop u v

end NormalizedUnitsPST

/-! ### 6. Concrete Positive and Negative Witnesses -/

section Witnesses

/-- Classical adjacency decidability on `Γ(ZMod 2, (ZMod 2)ˣ)`. -/
noncomputable local instance instDecidableRelZModTwoUnit :
    DecidableRel (SimpleGraph.addCayley {u : ZMod 2 | IsUnit u}).Adj := Classical.decRel _

/-- Classical adjacency decidability on `Γ(ZMod 2, U_{ZMod 2 / ZMod 2}^±)`. -/
noncomputable local instance instDecidableRelZModTwoPmNorm :
    DecidableRel (SimpleGraph.addCayley (pmNormOneSet (ZMod 2) (ZMod 2))).Adj :=
  Classical.decRel _

/-- Classical adjacency decidability on `Γ(ZMod 3, (ZMod 3)ˣ)`. -/
noncomputable local instance instDecidableRelZModThreeUnit :
    DecidableRel (SimpleGraph.addCayley {u : ZMod 3 | IsUnit u}).Adj := Classical.decRel _

/-- Classical adjacency decidability on `Γ(M₂(ZMod 2), GL₂(ZMod 2))`. -/
noncomputable local instance instDecidableRelMatrixTwoZModTwoUnit :
    DecidableRel (SimpleGraph.addCayley {X : Matrix (Fin 2) (Fin 2) (ZMod 2) | IsUnit X}).Adj :=
  Classical.decRel _

/-- Local `Fintype` instance on `GaloisField 2 2`. -/
noncomputable local instance instFintypeGaloisFieldTwoTwo : Fintype (GaloisField 2 2) :=
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  Fintype.ofFinite (GaloisField 2 2)

/-- Classical equality decidability on `GaloisField 2 2`. -/
noncomputable local instance instDecidableEqGaloisFieldTwoTwo : DecidableEq (GaloisField 2 2) :=
  Classical.decEq _

/-- Classical adjacency decidability on `Γ(𝔽₄, U_{𝔽₄/𝔽₂}^±)`. -/
noncomputable local instance instDecidableRelGaloisFieldTwoTwoPmNorm :
    DecidableRel (SimpleGraph.addCayley (pmNormOneSet (ZMod 2) (GaloisField 2 2))).Adj :=
  Classical.decRel _

private def pathGraphTwoIsoZModTwoAddCayley :
    SimpleGraph.pathGraph 2 ≃g SimpleGraph.addCayley {u : ZMod 2 | IsUnit u} where
  toEquiv :=
    { toFun := fun i ↦ (i.val : ZMod 2)
      invFun := fun x ↦ ⟨x.val, x.val_lt⟩
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun x ↦ by fin_cases x <;> rfl }
  map_rel_iff' {i j} := by
    fin_cases i <;> fin_cases j <;> simp [SimpleGraph.pathGraph_adj, SimpleGraph.addCayley_adj]

/-- Positive witness (sharpness of `HasTwoSumProperty`): the unitary Cayley graph
`Γ(ZMod 2, (ZMod 2)ˣ)` is a gcd-graph over `ZMod 2` (which fails `HasTwoSumProperty`) and
exhibits perfect state transfer from `0` to `1` at time `π / 2`. -/
theorem hasPerfectStateTransferAt_addCayley_isUnit_zmod_two :
    IsGcdSet (ZMod 2) {u : ZMod 2 | IsUnit u} ∧
      ¬ HasTwoSumProperty (ZMod 2) ∧
        (SimpleGraph.addCayley {u : ZMod 2 | IsUnit u}).HasPerfectStateTransferAt
          0 1 (Real.pi / 2) := by
  refine ⟨fun u v s hs ↦ (u.isUnit.mul hs).mul v.isUnit, not_hasTwoSumProperty_zmod_two, ?_⟩
  have h := (pathGraphTwoIsoZModTwoAddCayley.hasPerfectStateTransferAt_iff
    0 1 (Real.pi / 2)).mpr SimpleGraph.hasPerfectStateTransferAt_pathGraph_two
  simpa [pathGraphTwoIsoZModTwoAddCayley] using h

/-- Positive witness: `Γ(ZMod 2, (ZMod 2)ˣ)` exhibits perfect state transfer from `0` to `1`. -/
theorem hasPerfectStateTransfer_addCayley_isUnit_zmod_two :
    (SimpleGraph.addCayley {u : ZMod 2 | IsUnit u}).HasPerfectStateTransfer 0 1 :=
  ((SimpleGraph.addCayley {u : ZMod 2 | IsUnit u}).hasPerfectStateTransfer_def 0 1).mpr
    ⟨Real.pi / 2, hasPerfectStateTransferAt_addCayley_isUnit_zmod_two.2.2⟩

/-- Positive witness (sharpness of `1 < Module.finrank F L`): for the trivial extension
`ZMod 2 / ZMod 2` of degree `1`, `Γ(ZMod 2, U_{ZMod 2 / ZMod 2}^±)` exhibits PST at `π / 2`. -/
theorem hasPerfectStateTransferAt_addCayley_pmNormOneSet_zmod_two :
    (SimpleGraph.addCayley (pmNormOneSet (ZMod 2) (ZMod 2))).HasPerfectStateTransferAt
      0 1 (Real.pi / 2) := by
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hset : pmNormOneSet (ZMod 2) (ZMod 2) = {u : ZMod 2 | IsUnit u} := by
    ext x; fin_cases x <;> simp [pmNormOneSet_def]
  have heq : SimpleGraph.addCayley (pmNormOneSet (ZMod 2) (ZMod 2)) =
      SimpleGraph.addCayley {u : ZMod 2 | IsUnit u} := congrArg (SimpleGraph.addCayley ·) hset
  let e : SimpleGraph.addCayley {u : ZMod 2 | IsUnit u} ≃g
      SimpleGraph.addCayley (pmNormOneSet (ZMod 2) (ZMod 2)) :=
    { toEquiv := Equiv.refl (ZMod 2)
      map_rel_iff' := by simp [heq] }
  exact (e.hasPerfectStateTransferAt_iff 0 1 (Real.pi / 2)).mpr
    hasPerfectStateTransferAt_addCayley_isUnit_zmod_two.2.2

/-- Negative witness on `ZMod 3`: `Γ(ZMod 3, (ZMod 3)ˣ)` has no perfect state transfer. -/
theorem not_hasPerfectStateTransfer_addCayley_isUnit_zmod_three (u v : ZMod 3) :
    ¬ (SimpleGraph.addCayley {u : ZMod 3 | IsUnit u}).HasPerfectStateTransfer u v := by
  have _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h2 : HasTwoSumProperty (ZMod 3) := hasTwoSumProperty_of_field (by simp)
  have hgcd : IsGcdSet (ZMod 3) {x : ZMod 3 | IsUnit x} :=
    fun a b s hs ↦ (a.isUnit.mul hs).mul b.isUnit
  exact not_hasPerfectStateTransfer_gcd_zmod h2 hgcd u v

/-- Negative witness on `Matrix (Fin 2) (Fin 2) (ZMod 2)`: its unitary Cayley graph has no
perfect state transfer even though `ZMod 2` fails `HasTwoSumProperty`. -/
theorem not_hasPerfectStateTransfer_addCayley_isUnit_matrix_two_zmod_two
    (A B : Matrix (Fin 2) (Fin 2) (ZMod 2)) :
    ¬ (SimpleGraph.addCayley
        {X : Matrix (Fin 2) (Fin 2) (ZMod 2) | IsUnit X}).HasPerfectStateTransfer A B := by
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hgcd : IsGcdSet (Matrix (Fin 2) (Fin 2) (ZMod 2))
      {X : Matrix (Fin 2) (Fin 2) (ZMod 2) | IsUnit X} :=
    fun u v s hs ↦ (u.isUnit.mul hs).mul v.isUnit
  exact not_hasPerfectStateTransfer_gcd_matrix_of_two_le (le_refl 2) hgcd A B

/-- Negative witness on `GaloisField 2 2` over `ZMod 2`: `Γ(𝔽₄, U_{𝔽₄/𝔽₂}^±)` has no perfect
state transfer. -/
theorem not_hasPerfectStateTransfer_addCayley_pmNormOneSet_galoisField_two_two
    (u v : GaloisField 2 2) :
    ¬ (SimpleGraph.addCayley (pmNormOneSet (ZMod 2) (GaloisField 2 2))).HasPerfectStateTransfer
        u v := by
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hfinrank : 1 < Module.finrank (ZMod 2) (GaloisField 2 2) := by
    rw [GaloisField.finrank 2 (by decide : (2 : ℕ) ≠ 0)]; omega
  exact not_hasPerfectStateTransfer_addCayley_pmNormOneSet hfinrank u v

end Witnesses

end Papers.arxiv_2607_00404
