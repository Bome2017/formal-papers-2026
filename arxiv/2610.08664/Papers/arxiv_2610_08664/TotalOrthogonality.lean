module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin R. Albrecht, Benjamin Benčina,
   Russell W. F. Lai, "Algorithms for Sampling Self-Orthogonal and Totally Self-Orthogonal Codes
   in Odd Characteristic", arXiv:2610.08664 (v1), https://arxiv.org/abs/2610.08664. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Ring.Aut
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.RingTheory.PowerBasis
public import TauCeti.FieldTheory.Finite.Frobenius
public import TauCeti.InformationTheory.Coding.GaloisDual.Basic
public import TauCeti.InformationTheory.Coding.GeneratorParityCheck
public import PaperLib.InformationTheory.Coding.LCD
public import PaperLib.RingTheory.Invariant.MooreDeterminant

import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Total Orthogonality over Finite Extension Fields

For a finite field extension $K / F$ of degree $d = \dim_F K$, each automorphism
$\phi_i : x \mapsto x^{|F|^i}$ ($i \in \mathbb{Z}_d$) induces a right $\phi_i$-sesquilinear Galois
inner product $\langle x, y \rangle_{\phi_i} = \sum_{j=0}^{n-1} x_j \phi_i(y_j)$ on $K^n$, with its
own Galois dual $C^{\perp, \phi_i}$ and Galois hull $\mathrm{Hull}_{\phi_i}(C) = C \cap
C^{\perp, \phi_i}$. Two vectors or codes are *totally orthogonal* when they are orthogonal with
respect to all $d$ Galois inner products simultaneously, and the *total hull*
$\mathrm{Hull}^\star(C)$ is the intersection of all $d$ Galois hulls.

Fixing a power basis $\mathcal{B}_z = \{1, z, \dots, z^{d-1}\}$ of $K / F$, every vector
$x \in K^n$ projects to a $d \times n$ coefficient matrix over $F$ whose row space is the
generator-independent *coefficient code* $\Pi(x) \le F^n$, while its Galois orbit spans the *Moore
code* $\Phi(x) \le K^n$. Using E. H. Moore's determinant factorization and nonsingularity criterion
for $F$-linearly independent elements, this module proves under standard Lean axioms that total
orthogonality of vectors $x, y \in K^n$ over $K$ is equivalent both to Euclidean orthogonality of
their coefficient codes $\Pi(x), \Pi(y)$ over $F$ and to Euclidean (or total) orthogonality of
their Moore codes $\Phi(x), \Phi(y)$ over $K$.

## Main declarations

* `Papers.«arxiv-2610.08664».frobEquiv`, `Papers.«arxiv-2610.08664».galoisAut`,
  `Papers.«arxiv-2610.08664».orderOf_frobEquiv`, `Papers.«arxiv-2610.08664».galoisInner`,
  `Papers.«arxiv-2610.08664».galoisInner_hermitian_iff`: $F$-Frobenius iterates, group laws, Galois
  inner products, sesquilinearity, conjugate symmetry, and the Hermitian characterization.
* `Papers.«arxiv-2610.08664».mooreMatrix`, `Papers.«arxiv-2610.08664».mooreMatrix_det_eq_prod`,
  `Papers.«arxiv-2610.08664».mooreMatrix_det_ne_zero_iff_linearIndependent`: Moore matrices,
  hyperplane-product determinant formula, and $F$-linear independence criterion.
* `Papers.«arxiv-2610.08664».coefProj`, `Papers.«arxiv-2610.08664».vecCoefProj`,
  `Papers.«arxiv-2610.08664».coefEmbed`, `Papers.«arxiv-2610.08664».vecCoefEmbed`,
  `Papers.«arxiv-2610.08664».vecCoefLift`, `Papers.«arxiv-2610.08664».galoisDualCode`,
  `Papers.«arxiv-2610.08664».galoisHullCode`, `Papers.«arxiv-2610.08664».dualGaloisMatrix`,
  `Papers.«arxiv-2610.08664».hullGaloisMatrix`, `Papers.«arxiv-2610.08664».totalHull`: power-basis
  projections/lifts, Galois duals/hulls, kernel-basis generator matrices, and the total hull.
* `Papers.«arxiv-2610.08664».coefCode`, `Papers.«arxiv-2610.08664».coefCode_eq_of_powerBasis`,
  `Papers.«arxiv-2610.08664».mooreCode`, `Papers.«arxiv-2610.08664».mooreCode_finrank_tfae`,
  `Papers.«arxiv-2610.08664».totalOrthSystemMatrix`,
  `Papers.«arxiv-2610.08664».isUnit_totalOrthSystemMatrix`,
  `Papers.«arxiv-2610.08664».isTotallyOrthogonalVec_iff_coefCode_le_euclideanDual`,
  `Papers.«arxiv-2610.08664».isTotallySelfOrthogonalVec_iff_coefCode_isSelfOrthogonal`,
  `Papers.«arxiv-2610.08664».isTotallyOrthogonalVec_mooreCode_tfae`: coefficient codes, Moore
  codes, full-rank TFAE, $d^2 \times d^2$ system nonsingularity, and total-orthogonality
  characterizations.

## Source correspondence

* `self-orthogonal.tex`:
  * `\label{sec:prelim:fields}`, `\label{def:galois:inner}`, `\label{prop:galois:properties}`:
    `frobEquiv`, `galoisAut`, `orderOf_frobEquiv`, `galoisAut_add`, `galoisAut_neg`, `galoisInner`,
    `galoisInner_smul`, `galoisInner_conj_symm`, `galoisInner_hermitian_iff`.
  * `\label{def:moore}` & `\label{def:coefproj}`: `mooreMatrix`, `mooreMatrix_det_eq_prod`,
    `mooreMatrix_det_ne_zero_iff_linearIndependent`, `coefProj`, `vecCoefProj`, `coefEmbed`,
    `vecCoefEmbed`, `vecCoefLift`.
  * `\label{def:torthogonality:vectors}`, `\label{prop:torthogonality:bases}`,
    `\label{def:galois:hull}`, `\label{fig:galois:hull}`, `\label{def:totalort}`,
    `\label{def:totalhull}`: `IsGaloisOrthogonalVec`, `IsTotallyOrthogonalVec`,
    `IsTotallySelfOrthogonalVec`, `galoisInner_eq_zero_span_iff`, `galoisDualCode`,
    `galoisHullCode`, `dualGaloisMatrix`, `hullGaloisMatrix`, `IsTotallyOrthogonalCode`,
    `IsTotallySelfOrthogonalCode`, `totalHull`, `isTotallySelfOrthogonalCode_iff_totalHull_eq`.
  * `\label{def:coefcode}`, `\label{def:moorecode}`, `\label{prop:orthogonal}`,
    `\label{lem:orthogonal}`, `\label{thm:orthogonal}`, `\label{sec:total:char}`: `coefCode`,
    `coefCode_eq_of_powerBasis`, `mooreCode`, `mooreCode_finrank_tfae`, `totalOrthSystemMatrix`,
    `isUnit_totalOrthSystemMatrix`, `isTotallyOrthogonalVec_iff_coefCode_le_euclideanDual`,
    `isTotallySelfOrthogonalVec_iff_coefCode_isSelfOrthogonal`,
    `isTotallyOrthogonalVec_mooreCode_tfae`,
    `coefCode_le_euclideanDual_iff_isTotallyOrthogonalCode_mooreCode`.
-/

public section

noncomputable section

namespace Papers.arxiv_2610_08664

open Matrix Submodule
open scoped Matrix
open TauCeti (LinearCode)

/-! ### 1. Galois Automorphisms and Galois Inner Products -/

private theorem neZero_finrank (F K : Type*) [Field F] [Field K] [Finite K] [Algebra F K] :
    NeZero (Module.finrank F K) :=
  ⟨Module.finrank_pos.ne'⟩

section GaloisInner

variable (F K : Type*) [Field F] [Fintype F] [Field K] [Fintype K] [Algebra F K]

/-- The `F`-Frobenius ring automorphism `x ↦ x ^ |F|` of a finite field extension `K / F`. -/
def frobEquiv : K ≃+* K :=
  RingEquiv.ofBijective (FiniteField.frobeniusAlgHom F K : K →+* K)
    (Finite.injective_iff_bijective.mp (RingHom.injective _))

/-- Explicit unfolding of `frobEquiv` via `FiniteField.frobeniusAlgHom`. -/
theorem frobEquiv_def :
    frobEquiv F K =
      RingEquiv.ofBijective (FiniteField.frobeniusAlgHom F K : K →+* K)
        (Finite.injective_iff_bijective.mp (RingHom.injective _)) := by rfl

/-- Evaluation of `frobEquiv F K` raises an element of `K` to the `|F|`-th power. -/
@[simp, grind =] theorem frobEquiv_apply (x : K) : frobEquiv F K x = x ^ Fintype.card F := by
  simp [frobEquiv]

/-- The `F`-Frobenius automorphism fixes elements in the image of `algebraMap F K`. -/
@[grind =] theorem frobEquiv_algebraMap (c : F) :
    frobEquiv F K (algebraMap F K c) = algebraMap F K c :=
  (FiniteField.frobeniusAlgHom F K).commutes c

/-- Iterating `frobEquiv F K` `m` times raises every element of `K` to the `|F| ^ m`-th power. -/
@[simp, grind =] theorem frobEquiv_pow_apply (m : ℕ) (x : K) :
    ((frobEquiv F K) ^ m) x = x ^ (Fintype.card F ^ m) := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ', RingAut.mul_apply, frobEquiv_apply, ih, ← pow_mul, pow_succ]

/-- Iterating `frobEquiv F K` `dim_F K` times yields the identity automorphism of `K`. -/
theorem frobEquiv_pow_finrank : (frobEquiv F K) ^ Module.finrank F K = RingEquiv.refl K := by
  ext x
  rw [frobEquiv_pow_apply, ← Module.card_eq_pow_finrank (K := F) (V := K), FiniteField.pow_card,
    RingEquiv.refl_apply]

private theorem frobEquiv_pow_ne_refl_of_lt {r : ℕ} (hr0 : 0 < r)
    (hr : r < Module.finrank F K) : (frobEquiv F K) ^ r ≠ RingEquiv.refl K := by
  classical
  intro heq
  have h1lt : 1 < Fintype.card F ^ r := Nat.one_lt_pow hr0.ne' Fintype.one_lt_card
  let P : Polynomial K := Polynomial.X ^ (Fintype.card F ^ r) - Polynomial.X
  have hPne : P ≠ 0 := Polynomial.X_pow_sub_X_ne_zero h1lt
  have hsub : (Finset.univ : Finset K) ⊆ P.roots.toFinset := fun x _ ↦ by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hPne, Polynomial.IsRoot.def,
      Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X]
    have hx := DFunLike.congr_fun heq x
    rw [frobEquiv_pow_apply, RingEquiv.refl_apply] at hx
    exact sub_eq_zero.mpr hx
  have hcard1 : Fintype.card K ≤ P.natDegree :=
    (Finset.card_le_card hsub).trans
      ((Multiset.toFinset_card_le P.roots).trans (Polynomial.card_roots' P))
  have hcard2 : P.natDegree ≤ Fintype.card F ^ r := by
    rw [Polynomial.natDegree_X_pow_sub_X h1lt]
  have hlt : Fintype.card F ^ r < Fintype.card K := by
    rw [Module.card_eq_pow_finrank (K := F) (V := K)]
    exact Nat.pow_lt_pow_right Fintype.one_lt_card hr
  exact (hlt.trans_le (hcard1.trans hcard2)).false

/-- The multiplicative order of `frobEquiv F K` in `K ≃+* K` equals `Module.finrank F K`. -/
theorem orderOf_frobEquiv : orderOf (frobEquiv F K) = Module.finrank F K :=
  (orderOf_eq_iff Module.finrank_pos).mpr
    ⟨frobEquiv_pow_finrank F K, fun _ hm hm0 ↦ frobEquiv_pow_ne_refl_of_lt F K hm0 hm⟩

/-- The `i`-th Galois automorphism `ϕ_i : x ↦ x ^ (|F| ^ i.val)` of `K / F` for
`i ∈ ZMod (Module.finrank F K)`. -/
def galoisAut (i : ZMod (Module.finrank F K)) : K ≃+* K :=
  (frobEquiv F K) ^ i.val

/-- Explicit unfolding of `galoisAut` as an iterate of `frobEquiv`. -/
theorem galoisAut_def (i : ZMod (Module.finrank F K)) :
    galoisAut F K i = (frobEquiv F K) ^ i.val := by rfl

/-- Evaluation of `galoisAut F K i` on `x : K`. -/
@[simp, grind =] theorem galoisAut_apply (i : ZMod (Module.finrank F K)) (x : K) :
    galoisAut F K i x = x ^ (Fintype.card F ^ i.val) :=
  frobEquiv_pow_apply F K i.val x

/-- Casting any `m : ℕ` into `ZMod (Module.finrank F K)` yields `(frobEquiv F K) ^ m`. -/
theorem galoisAut_natCast (m : ℕ) :
    galoisAut F K (m : ZMod (Module.finrank F K)) = (frobEquiv F K) ^ m := by
  have := neZero_finrank F K
  rw [galoisAut_def, ZMod.val_natCast]
  conv_rhs => rw [← Nat.div_add_mod m (Module.finrank F K)]
  rw [pow_add, pow_mul, frobEquiv_pow_finrank, RingAut.one_eq_refl.symm, one_pow, one_mul]

/-- The `0`-th Galois automorphism is `RingEquiv.refl K`. -/
@[simp] theorem galoisAut_zero : galoisAut F K 0 = RingEquiv.refl K := by
  simpa [RingAut.one_eq_refl] using galoisAut_natCast F K 0

/-- The `1`-st Galois automorphism is `frobEquiv F K`. -/
@[simp] theorem galoisAut_one : galoisAut F K 1 = frobEquiv F K := by
  simpa using galoisAut_natCast F K 1

/-- Addition of indices in `ZMod (Module.finrank F K)` multiplies Galois automorphisms. -/
theorem galoisAut_add (i j : ZMod (Module.finrank F K)) :
    galoisAut F K (i + j) = galoisAut F K i * galoisAut F K j := by
  have := neZero_finrank F K
  conv_lhs => rw [← ZMod.natCast_zmod_val i, ← ZMod.natCast_zmod_val j, ← Nat.cast_add]
  rw [galoisAut_natCast, pow_add, ← galoisAut_def, ← galoisAut_def]

/-- Composing `galoisAut F K i` with `galoisAut F K j` evaluates `galoisAut F K (i + j)`. -/
@[grind =] theorem galoisAut_comp_apply (i j : ZMod (Module.finrank F K)) (x : K) :
    galoisAut F K i (galoisAut F K j x) = galoisAut F K (i + j) x := by
  rw [galoisAut_add, RingAut.mul_apply]

/-- `RingEquiv.trans` of Galois automorphisms adds their indices. -/
theorem galoisAut_trans (i j : ZMod (Module.finrank F K)) :
    (galoisAut F K i).trans (galoisAut F K j) = galoisAut F K (i + j) := by
  rw [add_comm, galoisAut_add]; rfl

/-- Negating the index inverts the Galois automorphism. -/
@[simp] theorem galoisAut_neg (i : ZMod (Module.finrank F K)) :
    galoisAut F K (-i) = (galoisAut F K i).symm := by
  change galoisAut F K (-i) = (galoisAut F K i)⁻¹
  exact eq_inv_iff_mul_eq_one.mpr (by
    rw [← galoisAut_add, neg_add_cancel, galoisAut_zero, RingAut.one_eq_refl])

/-- Evaluating `(galoisAut F K i).symm` applies `galoisAut F K (-i)`. -/
@[simp] theorem galoisAut_symm_apply (i : ZMod (Module.finrank F K)) (x : K) :
    (galoisAut F K i).symm x = galoisAut F K (-i) x := by rw [galoisAut_neg]

/-- Every Galois automorphism fixes the base field `F`. -/
@[grind =] theorem galoisAut_algebraMap (i : ZMod (Module.finrank F K)) (c : F) :
    galoisAut F K i (algebraMap F K c) = algebraMap F K c := by
  rw [galoisAut_def]
  induction i.val with
  | zero => simp
  | succ m ih => rw [pow_succ', RingAut.mul_apply, ih, frobEquiv_algebraMap]

/-- A Galois automorphism `galoisAut F K i` is the identity if and only if `i = 0`. -/
@[simp] theorem galoisAut_eq_refl_iff (i : ZMod (Module.finrank F K)) :
    galoisAut F K i = RingEquiv.refl K ↔ i = 0 := by
  have := neZero_finrank F K
  rw [galoisAut_def, ← RingAut.one_eq_refl, ← orderOf_dvd_iff_pow_eq_one, orderOf_frobEquiv,
    Nat.dvd_iff_mod_eq_zero, Nat.mod_eq_of_lt (ZMod.val_lt i), ZMod.val_eq_zero]

/-- Distinct indices in `ZMod (Module.finrank F K)` define distinct automorphisms of `K`. -/
theorem galoisAut_injective : Function.Injective (galoisAut F K) := fun i j hij ↦ by
  have h0 : galoisAut F K (i - j) = RingEquiv.refl K := by
    rw [sub_eq_add_neg, galoisAut_add, galoisAut_neg, hij]; exact mul_inv_cancel (galoisAut F K j)
  exact sub_eq_zero.mp ((galoisAut_eq_refl_iff F K (i - j)).mp h0)

/-- The `i`-th right Galois inner product `⟨x, y⟩_{ϕ_i} = ∑_j x_j ϕ_i(y_j)` on `Fin n → K`. -/
def galoisInner {n : ℕ} (i : ZMod (Module.finrank F K)) (x y : Fin n → K) : K :=
  ∑ j : Fin n, x j * galoisAut F K i (y j)

/-- Explicit coordinate sum formula for `galoisInner`. -/
theorem galoisInner_def {n : ℕ} (i : ZMod (Module.finrank F K)) (x y : Fin n → K) :
    galoisInner F K i x y = ∑ j : Fin n, x j * galoisAut F K i (y j) := by rfl

/-- `galoisInner` agrees with `RingHom.sesquilinearForm` for `(galoisAut F K i : K →+* K)`. -/
theorem galoisInner_eq_sesquilinearForm {n : ℕ} (i : ZMod (Module.finrank F K))
    (x y : Fin n → K) :
    galoisInner F K i x y = (galoisAut F K i : K →+* K).sesquilinearForm x y := by
  rw [galoisInner_def, RingHom.sesquilinearForm_apply]; rfl

/-- `galoisInner` is the Euclidean dot product of `x` with `galoisAut F K i ∘ y`. -/
theorem galoisInner_eq_dotProduct_comp {n : ℕ} (i : ZMod (Module.finrank F K))
    (x y : Fin n → K) :
    galoisInner F K i x y = x ⬝ᵥ (galoisAut F K i ∘ y) := by rfl

/-- At `i = 0`, the Galois inner product reduces to the Euclidean dot product `x ⬝ᵥ y`. -/
@[simp] theorem galoisInner_zero {n : ℕ} (x y : Fin n → K) :
    galoisInner F K 0 x y = x ⬝ᵥ y := by simp [galoisInner, dotProduct]

@[simp] theorem galoisInner_zero_left {n : ℕ} (i : ZMod (Module.finrank F K)) (y : Fin n → K) :
    galoisInner F K i 0 y = 0 := by simp [galoisInner]

@[simp] theorem galoisInner_zero_right {n : ℕ} (i : ZMod (Module.finrank F K)) (x : Fin n → K) :
    galoisInner F K i x 0 = 0 := by simp [galoisInner]

/-- Additivity of `galoisInner` in the first argument. -/
theorem galoisInner_add_left {n : ℕ} (i : ZMod (Module.finrank F K)) (x₁ x₂ y : Fin n → K) :
    galoisInner F K i (x₁ + x₂) y = galoisInner F K i x₁ y + galoisInner F K i x₂ y := by
  simp only [galoisInner_def, Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- Additivity of `galoisInner` in the second argument. -/
theorem galoisInner_add_right {n : ℕ} (i : ZMod (Module.finrank F K)) (x y₁ y₂ : Fin n → K) :
    galoisInner F K i x (y₁ + y₂) = galoisInner F K i x y₁ + galoisInner F K i x y₂ := by
  simp only [galoisInner_def, Pi.add_apply, map_add, mul_add, Finset.sum_add_distrib]

/-- `K`-linearity of `galoisInner` in the first argument. -/
theorem galoisInner_smul_left {n : ℕ} (i : ZMod (Module.finrank F K)) (a : K)
    (x y : Fin n → K) :
    galoisInner F K i (a • x) y = a * galoisInner F K i x y := by
  simp only [galoisInner_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

/-- `ϕ_i`-semilinearity of `galoisInner` in the second argument. -/
theorem galoisInner_smul_right {n : ℕ} (i : ZMod (Module.finrank F K)) (b : K)
    (x y : Fin n → K) :
    galoisInner F K i x (b • y) = galoisAut F K i b * galoisInner F K i x y := by
  simp only [galoisInner_def, Pi.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Full `ϕ_i`-sesquilinearity: `⟨a • x, b • y⟩_{ϕ_i} = a ϕ_i(b) ⟨x, y⟩_{ϕ_i}`. -/
theorem galoisInner_smul {n : ℕ} (i : ZMod (Module.finrank F K)) (a b : K) (x y : Fin n → K) :
    galoisInner F K i (a • x) (b • y) = a * galoisAut F K i b * galoisInner F K i x y := by
  rw [galoisInner_smul_left, galoisInner_smul_right, mul_assoc]

/-- `F`-linearity of `galoisInner` in the second argument. -/
theorem galoisInner_smul_right_base {n : ℕ} (i : ZMod (Module.finrank F K)) (c : F)
    (x y : Fin n → K) :
    galoisInner F K i x (c • y) = c • galoisInner F K i x y := by
  have hsmul : c • y = algebraMap F K c • y := funext fun j ↦ Algebra.smul_def c (y j)
  rw [hsmul, galoisInner_smul_right, galoisAut_algebraMap, ← Algebra.smul_def]

/-- Conjugate symmetry: `⟨x, y⟩_{ϕ_i} = ϕ_i(⟨y, x⟩_{ϕ_{-i}})`. -/
theorem galoisInner_conj_symm {n : ℕ} (i : ZMod (Module.finrank F K)) (x y : Fin n → K) :
    galoisInner F K i x y = galoisAut F K i (galoisInner F K (-i) y x) := by
  simp only [galoisInner_def, map_sum, map_mul, galoisAut_comp_apply, add_neg_cancel,
    galoisAut_zero, RingEquiv.refl_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Equivalence between left- and right-twisted Galois inner products:
`⟨ϕ_i(x), y⟩ = ϕ_i(⟨x, y⟩_{ϕ_{-i}})`. -/
theorem dotProduct_galoisAut_left {n : ℕ} (i : ZMod (Module.finrank F K)) (x y : Fin n → K) :
    (galoisAut F K i ∘ x) ⬝ᵥ y = galoisAut F K i (galoisInner F K (-i) x y) := by
  simp only [dotProduct, Function.comp_apply, galoisInner_def, map_sum, map_mul,
    galoisAut_comp_apply, add_neg_cancel, galoisAut_zero, RingEquiv.refl_apply]

/-- For `n > 0`, the `i`-th Galois inner product is Hermitian (`⟨x, y⟩_{ϕ_i} = ϕ_i(⟨y, x⟩_{ϕ_i})`
for all `x, y`) if and only if `i = 0` or `Module.finrank F K` is even and
`i.val = Module.finrank F K / 2`. -/
theorem galoisInner_hermitian_iff {n : ℕ} (hn : 0 < n) (i : ZMod (Module.finrank F K)) :
    (∀ x y : Fin n → K, galoisInner F K i x y = galoisAut F K i (galoisInner F K i y x)) ↔
      i = 0 ∨ (Even (Module.finrank F K) ∧ i.val = Module.finrank F K / 2) := by
  have := neZero_finrank F K
  have hsingle : ∀ (j₀ : Fin n) (u v : K),
      galoisInner F K i (Pi.single j₀ u) (Pi.single j₀ v) = u * galoisAut F K i v :=
    fun j₀ u v ↦ by
      rw [galoisInner_def, Finset.sum_eq_single j₀]
      · simp
      · intro j _ hj; simp [Pi.single_eq_of_ne hj]
      · exact fun hm ↦ False.elim (hm (Finset.mem_univ j₀))
  constructor
  · intro h
    have h2i : i + i = 0 := by
      apply (galoisAut_eq_refl_iff F K (i + i)).mp; ext b
      have hb := h (Pi.single ⟨0, hn⟩ b) (Pi.single ⟨0, hn⟩ 1)
      rw [hsingle, hsingle, map_one, mul_one, one_mul, galoisAut_comp_apply] at hb
      exact hb.symm
    obtain ⟨q, hq⟩ : Module.finrank F K ∣ i.val + i.val := by
      rwa [← ZMod.natCast_eq_zero_iff, Nat.cast_add, ZMod.natCast_zmod_val]
    have hq2 : q < 2 := Nat.lt_of_mul_lt_mul_left (a := Module.finrank F K)
      (by have := ZMod.val_lt i; omega)
    interval_cases q
    · exact Or.inl ((ZMod.val_eq_zero i).mp (by omega))
    · exact Or.inr ⟨⟨i.val, by omega⟩, by omega⟩
  · intro hor x y
    have hneg : -i = i := neg_eq_iff_add_eq_zero.mpr <| by
      rcases hor with rfl | ⟨⟨k, hk⟩, hval⟩
      · exact add_zero (0 : ZMod (Module.finrank F K))
      · rw [← ZMod.natCast_zmod_val i, ← Nat.cast_add,
          show i.val + i.val = Module.finrank F K by omega, ZMod.natCast_self]
    rw [galoisInner_conj_symm, hneg]

end GaloisInner

/-! ### 2. The Moore Matrix and Moore Determinant -/

section MooreMatrix

/-- The `n × m` Moore matrix `M_m(a_1, ..., a_n)` over a finite base field `F`, with `(r, c)`-entry
`a r ^ (|F| ^ c)`. -/
def mooreMatrix (F : Type*) [Fintype F] {K : Type*} [Semiring K] {n : ℕ}
    (m : ℕ) (a : Fin n → K) : Matrix (Fin n) (Fin m) K :=
  Matrix.of fun (r : Fin n) (c : Fin m) ↦ a r ^ (Fintype.card F ^ (c : ℕ))

/-- Explicit unfolding of `mooreMatrix`. -/
theorem mooreMatrix_def (F : Type*) [Fintype F] {K : Type*} [Semiring K] {n : ℕ}
    (m : ℕ) (a : Fin n → K) :
    mooreMatrix F m a =
      Matrix.of fun (r : Fin n) (c : Fin m) ↦ a r ^ (Fintype.card F ^ (c : ℕ)) := by rfl

/-- Entry formula `(mooreMatrix F m a) r c = a r ^ (|F| ^ c)`. -/
@[simp, grind =] theorem mooreMatrix_apply (F : Type*) [Fintype F] {K : Type*}
    [Semiring K] {n : ℕ} (m : ℕ) (a : Fin n → K) (r : Fin n) (c : Fin m) :
    mooreMatrix F m a r c = a r ^ (Fintype.card F ^ (c : ℕ)) := by rfl

/-- Over a finite extension `K / F`, `(mooreMatrix F m a) r c = galoisAut F K c (a r)`. -/
theorem mooreMatrix_apply_eq_galoisAut (F K : Type*) [Field F] [Fintype F] [Field K] [Fintype K]
    [Algebra F K] {n : ℕ} (m : ℕ) (a : Fin n → K) (r : Fin n) (c : Fin m) :
    mooreMatrix F m a r c = galoisAut F K (c : ZMod (Module.finrank F K)) (a r) := by
  rw [galoisAut_natCast, frobEquiv_pow_apply, mooreMatrix_apply]

/-- The transpose of `mooreMatrix F n a` is `Matrix.frobeniusMooreMatrix (Fintype.card F) a`. -/
@[simp] theorem mooreMatrix_transpose (F : Type*) [Fintype F] {K : Type*} [Semiring K]
    {n : ℕ} (a : Fin n → K) :
    (mooreMatrix F n a)ᵀ = Matrix.frobeniusMooreMatrix (Fintype.card F) a := by
  ext r c; simp [mooreMatrix_apply, Matrix.frobeniusMooreMatrix_apply]

/-- `(mooreMatrix F n a).det` equals `Matrix.frobeniusMooreDet (Fintype.card F) a`. -/
theorem mooreMatrix_det_eq_frobeniusMooreDet (F : Type*) [Fintype F] {K : Type*}
    [CommRing K] {n : ℕ} (a : Fin n → K) :
    (mooreMatrix F n a).det = Matrix.frobeniusMooreDet (Fintype.card F) a := by
  rw [← Matrix.det_transpose, mooreMatrix_transpose, Matrix.frobeniusMooreDet_def]

/-- Hyperplane-product formula for the square Moore determinant over any commutative `F`-algebra:
`det(M_n(a)) = ∏_{i < n} ∏_{c ∈ F^i} ((∑_{j < i} c_j • a_j) + a_i)`. -/
theorem mooreMatrix_det_eq_prod (F : Type*) [Field F] [Fintype F] {K : Type*} [CommRing K]
    [Algebra F K] {n : ℕ} (a : Fin n → K) :
    (mooreMatrix F n a).det =
      ∏ i : Fin n, ∏ c : Fin i.val → F,
        ((∑ j : Fin i.val, c j • a ⟨j.val, j.isLt.trans i.isLt⟩) + a i) := by
  have heval : MvPolynomial.aeval a (MvPolynomial.mooreDetPoly F n) =
      (mooreMatrix F n a).det := by
    rw [mooreMatrix_det_eq_frobeniusMooreDet, MvPolynomial.mooreDetPoly_def,
      Matrix.frobeniusMooreDet_def, Matrix.frobeniusMooreDet_def]
    have hmap := RingHom.map_det (MvPolynomial.aeval a : MvPolynomial (Fin n) F →ₐ[F] K).toRingHom
      (Matrix.frobeniusMooreMatrix (Fintype.card F) MvPolynomial.X)
    refine hmap.trans (congrArg Matrix.det ?_)
    ext r c; simp [Matrix.frobeniusMooreMatrix_apply]
  rw [← heval, MvPolynomial.mooreDetPoly_eq_prod, map_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [map_prod]
  refine Finset.prod_congr rfl fun c _ ↦ ?_
  rw [map_add, MvPolynomial.aeval_X, map_sum, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, MvPolynomial.aeval_X]; rfl

private theorem sum_fin_split_at {M : Type*} [AddCommMonoid M] {n : ℕ} (f : Fin n → M)
    (i : Fin n) (hgt : ∀ k : Fin n, i < k → f k = 0) :
    ∑ k : Fin n, f k =
      (∑ j : Fin i.val, f ⟨j.val, j.isLt.trans i.isLt⟩) + f i := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin n ↦ k ≤ i)]
  have hzero : ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ ¬k ≤ i), f k = 0 :=
    Finset.sum_eq_zero fun k hk ↦ hgt k (not_le.mp (Finset.mem_filter.mp hk).2)
  rw [hzero, add_zero]
  have hins : Finset.univ.filter (fun k : Fin n ↦ k ≤ i) =
      insert i (Finset.univ.filter (fun k : Fin n ↦ k < i)) := by
    ext k; simp [le_iff_eq_or_lt]
  rw [hins, Finset.sum_insert (by simp), add_comm]; congr 1; symm
  refine Finset.sum_bij (fun (j : Fin i.val) _ ↦ (⟨j.val, j.isLt.trans i.isLt⟩ : Fin n))
    (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩)
    (fun j₁ _ j₂ _ h ↦ Fin.ext (congrArg (Fin.val : Fin n → ℕ) h))
    (fun k hk ↦ ⟨⟨k.val, (Finset.mem_filter.mp hk).2⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ ↦ rfl)

/-- Over an extension field `K / F`, the square Moore determinant `(mooreMatrix F n a).det` is
nonzero if and only if `a` is `F`-linearly independent. -/
theorem mooreMatrix_det_ne_zero_iff_linearIndependent (F : Type*) [Field F] [Fintype F]
    {K : Type*} [Field K] [Algebra F K] {n : ℕ} (a : Fin n → K) :
    (mooreMatrix F n a).det ≠ 0 ↔ LinearIndependent F a := by
  classical
  rw [mooreMatrix_det_eq_prod]
  simp_rw [Finset.prod_ne_zero_iff, Finset.mem_univ, forall_true_left]
  rw [Fintype.linearIndependent_iff]
  constructor
  · intro hprod g hg
    by_contra hnot; push Not at hnot
    let S := Finset.univ.filter (fun k : Fin n ↦ g k ≠ 0)
    have hS : S.Nonempty :=
      let ⟨k, hk⟩ := hnot; ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩
    let i : Fin n := S.max' hS
    have hi_ne : g i ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem S hS)).2
    have hgt : ∀ k : Fin n, i < k → g k • a k = 0 := fun k hik ↦ by
      have hgk : g k = 0 := by
        by_contra hgk
        exact (not_le_of_gt hik)
          (Finset.le_max' S k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hgk⟩))
      rw [hgk, zero_smul]
    rw [sum_fin_split_at (fun k ↦ g k • a k) i hgt] at hg
    have hscaled : (g i)⁻¹ •
        ((∑ j : Fin i.val, g ⟨j.val, j.isLt.trans i.isLt⟩ • a ⟨j.val, j.isLt.trans i.isLt⟩) +
          g i • a i) = 0 := by rw [hg, smul_zero]
    rw [smul_add, Finset.smul_sum, smul_smul, inv_mul_cancel₀ hi_ne, one_smul] at hscaled
    simp_rw [smul_smul] at hscaled
    exact hprod i (fun j ↦ (g i)⁻¹ * g ⟨j.val, j.isLt.trans i.isLt⟩) hscaled
  · intro hli i c hc
    let g : Fin n → F := fun k ↦
      if hk : k.val < i.val then c ⟨k.val, hk⟩ else if k = i then 1 else 0
    have hgt : ∀ k : Fin n, i < k → g k • a k = 0 := fun k hik ↦ by
      have hg0 : g k = 0 := by
        dsimp only [g]; split_ifs with hk1 hk2
        · exact False.elim ((not_lt_of_gt hik) hk1)
        · exact False.elim ((ne_of_gt hik) hk2)
        · rfl
      rw [hg0, zero_smul]
    have hgi : g i = 1 := by
      dsimp only [g]; split_ifs with hk1 hk2
      exacts [False.elim (lt_irrefl _ hk1), rfl, False.elim (hk2 rfl)]
    have hgj : ∀ j : Fin i.val, g ⟨j.val, j.isLt.trans i.isLt⟩ = c j := fun j ↦ by
      dsimp only [g]; split_ifs with hk1
      · rfl
      all_goals exact False.elim (hk1 j.isLt)
    have hgsum : ∑ k : Fin n, g k • a k = 0 := by
      rw [sum_fin_split_at (fun k ↦ g k • a k) i hgt]
      simp_rw [hgj, hgi, one_smul]; exact hc
    exact one_ne_zero (hgi.symm.trans (hli g hgsum i))

end MooreMatrix

/-! ### 3. Coefficient Projection, Lift, Galois Dual/Hull, and Total Hull -/

section CoefProj

variable {F K : Type*} [Field F] [Field K] [Algebra F K]

/-- The `i`-th coefficient projection `π_i : K →ₗ[F] F` relative to a power basis `pb` of `K / F`,
mapping `∑_{j=0}^{d-1} a_j z^j ↦ a_i`. -/
def coefProj (pb : PowerBasis F K) (i : Fin pb.dim) : K →ₗ[F] F :=
  pb.basis.coord i

/-- Explicit unfolding of `coefProj` as `pb.basis.coord i`. -/
theorem coefProj_def (pb : PowerBasis F K) (i : Fin pb.dim) :
    coefProj pb i = pb.basis.coord i := by rfl

/-- Evaluation of `coefProj` via `pb.basis.repr`. -/
@[simp, grind =] theorem coefProj_apply (pb : PowerBasis F K) (i : Fin pb.dim) (x : K) :
    coefProj pb i x = pb.basis.repr x i := by rfl

/-- Every element `x : K` expands as `∑ i, coefProj pb i x • pb.gen ^ i`. -/
theorem sum_coefProj_smul_pow (pb : PowerBasis F K) (x : K) :
    ∑ i : Fin pb.dim, coefProj pb i x • pb.gen ^ (i : ℕ) = x := by
  simpa [coefProj, pb.basis_eq_pow] using pb.basis.sum_repr x

/-- Action of `coefProj pb i` on basis powers `pb.gen ^ j`. -/
@[grind =] theorem coefProj_gen_pow (pb : PowerBasis F K) (i j : Fin pb.dim) :
    coefProj pb i (pb.gen ^ (j : ℕ)) = if i = j then 1 else 0 := by
  rw [← pb.basis_eq_pow j, coefProj_def, Module.Basis.coord_apply, Module.Basis.repr_self,
    Finsupp.single_apply]
  simp [eq_comm]

/-- Coordinatewise `i`-th coefficient projection `π_i : (Fin n → K) →ₗ[F] (Fin n → F)` on
vectors. -/
def vecCoefProj (pb : PowerBasis F K) {n : ℕ} (i : Fin pb.dim) :
    (Fin n → K) →ₗ[F] (Fin n → F) :=
  LinearMap.pi fun j ↦ (coefProj pb i).comp (LinearMap.proj j)

/-- Explicit coordinate formula `(vecCoefProj pb i x) j = coefProj pb i (x j)`. -/
@[simp, grind =] theorem vecCoefProj_apply (pb : PowerBasis F K) {n : ℕ} (i : Fin pb.dim)
    (x : Fin n → K) (j : Fin n) :
    vecCoefProj pb i x j = coefProj pb i (x j) := by rfl

/-- Scalar coefficient embedding `π = (π_0, ..., π_{d-1}) : K ≃ₗ[F] (Fin pb.dim → F)`. -/
def coefEmbed (pb : PowerBasis F K) : K ≃ₗ[F] (Fin pb.dim → F) :=
  pb.basis.equivFun

/-- Explicit unfolding of `coefEmbed` as `pb.basis.equivFun`. -/
theorem coefEmbed_def (pb : PowerBasis F K) : coefEmbed pb = pb.basis.equivFun := by rfl

/-- Coordinate formula `(coefEmbed pb x) i = coefProj pb i x`. -/
@[simp, grind =] theorem coefEmbed_apply (pb : PowerBasis F K) (x : K) (i : Fin pb.dim) :
    coefEmbed pb x i = coefProj pb i x := by rfl

/-- Scalar coefficient lift `π⁻¹ : (Fin pb.dim → F) ≃ₗ[F] K`. -/
def coefLift (pb : PowerBasis F K) : (Fin pb.dim → F) ≃ₗ[F] K :=
  (coefEmbed pb).symm

/-- Explicit formula `coefLift pb a = ∑ i, a i • pb.gen ^ i`. -/
@[simp, grind =] theorem coefLift_apply (pb : PowerBasis F K) (a : Fin pb.dim → F) :
    coefLift pb a = ∑ i : Fin pb.dim, a i • pb.gen ^ (i : ℕ) := by
  simp [coefLift, coefEmbed, Module.Basis.equivFun_symm_apply, pb.basis_eq_pow]

/-- Vector coefficient embedding `π : (Fin n → K) ≃ₗ[F] Matrix (Fin pb.dim) (Fin n) F` sending a
vector `x` to the `d × n` matrix whose `i`-th row is `vecCoefProj pb i x`. -/
def vecCoefEmbed (pb : PowerBasis F K) {n : ℕ} :
    (Fin n → K) ≃ₗ[F] Matrix (Fin pb.dim) (Fin n) F where
  toFun x := Matrix.of fun i j ↦ coefProj pb i (x j)
  map_add' x y := by ext i j; simp [map_add]
  map_smul' c x := by ext i j; simp [map_smul]
  invFun M j := ∑ i : Fin pb.dim, M i j • pb.gen ^ (i : ℕ)
  left_inv x := funext fun j ↦ sum_coefProj_smul_pow pb (x j)
  right_inv M := by
    ext i j
    simp only [Matrix.of_apply, map_sum, map_smul, coefProj_gen_pow, smul_eq_mul, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- Entry formula `(vecCoefEmbed pb x) i j = coefProj pb i (x j)`. -/
@[simp, grind =] theorem vecCoefEmbed_apply (pb : PowerBasis F K) {n : ℕ} (x : Fin n → K)
    (i : Fin pb.dim) (j : Fin n) :
    vecCoefEmbed pb x i j = coefProj pb i (x j) := by rfl

/-- The `i`-th row of `vecCoefEmbed pb x` is `vecCoefProj pb i x`. -/
@[simp] theorem vecCoefEmbed_row (pb : PowerBasis F K) {n : ℕ} (x : Fin n → K)
    (i : Fin pb.dim) :
    (vecCoefEmbed pb x).row i = vecCoefProj pb i x := by rfl

/-- Vector coefficient lift `π⁻¹ : Matrix (Fin pb.dim) (Fin n) F ≃ₗ[F] (Fin n → K)` inverse to
`vecCoefEmbed pb`. -/
def vecCoefLift (pb : PowerBasis F K) {n : ℕ} :
    Matrix (Fin pb.dim) (Fin n) F ≃ₗ[F] (Fin n → K) :=
  (vecCoefEmbed pb).symm

/-- Explicit unfolding of `vecCoefLift` as `(vecCoefEmbed pb).symm`. -/
theorem vecCoefLift_def (pb : PowerBasis F K) {n : ℕ} :
    (vecCoefLift pb : Matrix (Fin pb.dim) (Fin n) F ≃ₗ[F] (Fin n → K)) =
      (vecCoefEmbed pb).symm := by rfl

/-- Coordinate formula `(vecCoefLift pb M) j = ∑ i, M i j • pb.gen ^ i`. -/
@[simp, grind =] theorem vecCoefLift_apply (pb : PowerBasis F K) {n : ℕ}
    (M : Matrix (Fin pb.dim) (Fin n) F) (j : Fin n) :
    vecCoefLift pb M j = ∑ i : Fin pb.dim, M i j • pb.gen ^ (i : ℕ) := by rfl

@[simp] theorem vecCoefEmbed_vecCoefLift (pb : PowerBasis F K) {n : ℕ}
    (M : Matrix (Fin pb.dim) (Fin n) F) :
    vecCoefEmbed pb (vecCoefLift pb M) = M :=
  (vecCoefEmbed pb).apply_symm_apply M

@[simp] theorem vecCoefLift_vecCoefEmbed (pb : PowerBasis F K) {n : ℕ} (x : Fin n → K) :
    vecCoefLift pb (vecCoefEmbed pb x) = x :=
  (vecCoefEmbed pb).symm_apply_apply x

end CoefProj

section GaloisHullAndTotalHull

variable (F K : Type*) [Field F] [Fintype F] [Field K] [Fintype K] [Algebra F K]

/-- Two vectors `x, y ∈ K^n` are `ϕ_i`-orthogonal (`x ⊥_{ϕ_i} y`) when `⟨x, y⟩_{ϕ_i} = 0`. -/
def IsGaloisOrthogonalVec {n : ℕ} (i : ZMod (Module.finrank F K)) (x y : Fin n → K) : Prop :=
  galoisInner F K i x y = 0

@[simp, grind =] theorem isGaloisOrthogonalVec_iff {n : ℕ} (i : ZMod (Module.finrank F K))
    (x y : Fin n → K) :
    IsGaloisOrthogonalVec F K i x y ↔ galoisInner F K i x y = 0 := by rfl

/-- Two vectors `x, y ∈ K^n` are *totally orthogonal* when they are `ϕ_i`-orthogonal for every
`i ∈ ZMod (Module.finrank F K)`. -/
def IsTotallyOrthogonalVec {n : ℕ} (x y : Fin n → K) : Prop :=
  ∀ i : ZMod (Module.finrank F K), IsGaloisOrthogonalVec F K i x y

@[simp, grind =] theorem isTotallyOrthogonalVec_iff {n : ℕ} (x y : Fin n → K) :
    IsTotallyOrthogonalVec F K x y ↔
      ∀ i : ZMod (Module.finrank F K), galoisInner F K i x y = 0 := by rfl

/-- A vector `x ∈ K^n` is `ϕ_i`-self-orthogonal when `⟨x, x⟩_{ϕ_i} = 0`. -/
def IsGaloisSelfOrthogonalVec {n : ℕ} (i : ZMod (Module.finrank F K)) (x : Fin n → K) : Prop :=
  IsGaloisOrthogonalVec F K i x x

@[simp, grind =] theorem isGaloisSelfOrthogonalVec_iff {n : ℕ} (i : ZMod (Module.finrank F K))
    (x : Fin n → K) :
    IsGaloisSelfOrthogonalVec F K i x ↔ galoisInner F K i x x = 0 := by rfl

/-- A vector `x ∈ K^n` is *totally self-orthogonal* when `⟨x, x⟩_{ϕ_i} = 0` for every
`i ∈ ZMod (Module.finrank F K)`. -/
def IsTotallySelfOrthogonalVec {n : ℕ} (x : Fin n → K) : Prop :=
  IsTotallyOrthogonalVec F K x x

@[simp, grind =] theorem isTotallySelfOrthogonalVec_iff {n : ℕ} (x : Fin n → K) :
    IsTotallySelfOrthogonalVec F K x ↔
      ∀ i : ZMod (Module.finrank F K), galoisInner F K i x x = 0 := by rfl

/-- Conjugate-index symmetry of `ϕ_i`-orthogonality of vectors: `x ⊥_{ϕ_i} y ↔ y ⊥_{ϕ_{-i}} x`. -/
theorem isGaloisOrthogonalVec_comm_neg {n : ℕ} (i : ZMod (Module.finrank F K))
    (x y : Fin n → K) :
    IsGaloisOrthogonalVec F K i x y ↔ IsGaloisOrthogonalVec F K (-i) y x := by
  rw [isGaloisOrthogonalVec_iff, isGaloisOrthogonalVec_iff, galoisInner_conj_symm,
    RingEquiv.map_eq_zero_iff]

/-- Total orthogonality of vectors is symmetric. -/
theorem isTotallyOrthogonalVec_comm {n : ℕ} (x y : Fin n → K) :
    IsTotallyOrthogonalVec F K x y ↔ IsTotallyOrthogonalVec F K y x := by
  constructor
  · intro h i
    simpa only [neg_neg] using (isGaloisOrthogonalVec_comm_neg F K (-i) x y).mp (h (-i))
  · intro h i
    exact (isGaloisOrthogonalVec_comm_neg F K i x y).mpr (h (-i))

/-- `ϕ_r`-orthogonality between spanning families `xs` and `ys` is equivalent to `ϕ_r`-orthogonality
between all vectors in their `K`-linear spans, despite `galoisInner` being only `ϕ_r`-semilinear in
its second argument. -/
theorem galoisInner_eq_zero_span_iff {ι₁ ι₂ : Type*} {n : ℕ} (xs : ι₁ → Fin n → K)
    (ys : ι₂ → Fin n → K) (r : ZMod (Module.finrank F K)) :
    (∀ i j, galoisInner F K r (xs i) (ys j) = 0) ↔
      ∀ x ∈ Submodule.span K (Set.range xs),
        ∀ y ∈ Submodule.span K (Set.range ys), galoisInner F K r x y = 0 := by
  constructor
  · intro h x hx y hy
    have hx_orth : ∀ j, galoisInner F K r x (ys j) = 0 := fun j ↦ by
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
      · rintro _ ⟨i, rfl⟩; exact h i j
      · exact galoisInner_zero_left F K r (ys j)
      · intro u v _ _ hu hv; rw [galoisInner_add_left, hu, hv, add_zero]
      · intro a u _ hu; rw [galoisInner_smul_left, hu, mul_zero]
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨j, rfl⟩; exact hx_orth j
    · exact galoisInner_zero_right F K r x
    · intro u v _ _ hu hv; rw [galoisInner_add_right, hu, hv, add_zero]
    · intro α u _ hu; rw [galoisInner_smul_right, hu, mul_zero]
  · intro h i j
    exact h (xs i) (Submodule.subset_span ⟨i, rfl⟩) (ys j) (Submodule.subset_span ⟨j, rfl⟩)

/-- The `i`-th Galois dual `C^{⊥, ϕ_i} = {y ∈ K^n | ∀ x ∈ C, ⟨x, y⟩_{ϕ_i} = 0}` of a linear code. -/
def galoisDualCode {n : ℕ} (i : ZMod (Module.finrank F K)) (C : LinearCode K (Fin n)) :
    LinearCode K (Fin n) :=
  (galoisAut F K i).galoisDual C

/-- Explicit unfolding of `galoisDualCode` via `RingEquiv.galoisDual`. -/
theorem galoisDualCode_def {n : ℕ} (i : ZMod (Module.finrank F K)) (C : LinearCode K (Fin n)) :
    galoisDualCode F K i C = (galoisAut F K i).galoisDual C := by rfl

/-- Membership characterization for `galoisDualCode`. -/
@[simp, grind =] theorem mem_galoisDualCode_iff {n : ℕ} (i : ZMod (Module.finrank F K))
    (C : LinearCode K (Fin n)) (y : Fin n → K) :
    y ∈ galoisDualCode F K i C ↔ ∀ x ∈ C, galoisInner F K i x y = 0 := by
  simp [galoisDualCode, RingEquiv.mem_galoisDual, galoisInner_def]

/-- At `i = 0`, `galoisDualCode` coincides with `Submodule.euclideanDual`. -/
@[simp] theorem galoisDualCode_zero {n : ℕ} (C : LinearCode K (Fin n)) :
    galoisDualCode F K 0 C = C.euclideanDual := by
  ext y; simp [mem_galoisDualCode_iff, Submodule.mem_euclideanDual]

/-- Double Galois duality with opposite indices `-i` and `i` recovers `C`. -/
@[simp] theorem galoisDualCode_neg_galoisDualCode {n : ℕ} (i : ZMod (Module.finrank F K))
    (C : LinearCode K (Fin n)) : galoisDualCode F K (-i) (galoisDualCode F K i C) = C := by
  simp [galoisDualCode_def, galoisAut_neg]

/-- Dimension formula `dim C + dim C^{⊥, ϕ_i} = n`. -/
theorem finrank_add_finrank_galoisDualCode {n : ℕ} (i : ZMod (Module.finrank F K))
    (C : LinearCode K (Fin n)) :
    Module.finrank K C + Module.finrank K (galoisDualCode F K i C) = n := by
  rw [galoisDualCode_def, RingEquiv.finrank_add_finrank_galoisDual, Fintype.card_fin]

/-- The `i`-th Galois dual of `A.generatedBy` is checked by `A.map (galoisAut F K (-i))`. -/
theorem galoisDualCode_generatedBy_eq_checkedBy {ρ : Type*} [Fintype ρ] {n : ℕ}
    (A : Matrix ρ (Fin n) K) (i : ZMod (Module.finrank F K)) :
    galoisDualCode F K i A.generatedBy = (A.map (galoisAut F K (-i))).checkedBy := by
  rw [galoisDualCode_def, Matrix.generatedBy_def, RingEquiv.galoisDual_range_vecMulLinear,
    ← galoisAut_neg, Matrix.checkedBy_def]

/-- The `i`-th Galois hull `Hull_{ϕ_i}(C) = C ⊓ C^{⊥, ϕ_i}` of a linear code. -/
def galoisHullCode {n : ℕ} (i : ZMod (Module.finrank F K)) (C : LinearCode K (Fin n)) :
    LinearCode K (Fin n) := C ⊓ galoisDualCode F K i C

/-- Explicit unfolding of `galoisHullCode`. -/
theorem galoisHullCode_def {n : ℕ} (i : ZMod (Module.finrank F K)) (C : LinearCode K (Fin n)) :
    galoisHullCode F K i C = C ⊓ galoisDualCode F K i C := by rfl

/-- Membership characterization for `galoisHullCode`: `y ∈ C` and `∀ x ∈ C, ⟨x, y⟩_{ϕ_i} = 0`. -/
@[simp, grind =] theorem mem_galoisHullCode_iff {n : ℕ} (i : ZMod (Module.finrank F K))
    (C : LinearCode K (Fin n)) (y : Fin n → K) :
    y ∈ galoisHullCode F K i C ↔ y ∈ C ∧ ∀ x ∈ C, galoisInner F K i x y = 0 := by
  rw [galoisHullCode_def, Submodule.mem_inf, mem_galoisDualCode_iff]

/-- At `i = 0`, `galoisHullCode` is the Euclidean hull `C ⊓ C.euclideanDual`. -/
@[simp] theorem galoisHullCode_zero {n : ℕ} (C : LinearCode K (Fin n)) :
    galoisHullCode F K 0 C = C ⊓ C.euclideanDual := by
  rw [galoisHullCode_def, galoisDualCode_zero]

/-- Right-kernel basis matrix of `A` (`Dual(A)`), whose rows form a basis of `A.checkedBy`. -/
def dualMatrix {L ρ : Type*} [Field L] {n : ℕ} (A : Matrix ρ (Fin n) L) :
    Matrix (Fin (Module.finrank L A.checkedBy)) (Fin n) L :=
  Matrix.of fun r ↦ (Module.finBasis L A.checkedBy r : Fin n → L)

/-- `dualMatrix A` generates `A.checkedBy`. -/
@[simp] theorem dualMatrix_generatedBy_eq_checkedBy {L ρ : Type*} [Field L] {n : ℕ}
    (A : Matrix ρ (Fin n) L) : (dualMatrix A).generatedBy = A.checkedBy :=
  (TauCeti.LinearCode.isGeneratorMatrix_def _ _).mp
    (TauCeti.LinearCode.isGeneratorMatrix_of_basis (Module.finBasis L A.checkedBy))

/-- For a finite row type `ρ`, `dualMatrix A` generates the Euclidean dual of `A.generatedBy`. -/
theorem dualMatrix_generatedBy {L ρ : Type*} [Field L] [Fintype ρ] {n : ℕ}
    (A : Matrix ρ (Fin n) L) : (dualMatrix A).generatedBy = A.generatedBy.euclideanDual := by
  rw [dualMatrix_generatedBy_eq_checkedBy, Matrix.checkedBy_eq_euclideanDual_generatedBy]

/-- The rows of `dualMatrix A` are linearly independent over `L`. -/
theorem linearIndependent_dualMatrix_row {L ρ : Type*} [Field L] {n : ℕ}
    (A : Matrix ρ (Fin n) L) : LinearIndependent L (dualMatrix A).row :=
  TauCeti.LinearCode.linearIndependent_row_of_basis (Module.finBasis L A.checkedBy)

/-- Explicit generator-matrix procedure `DualGalois(A, i)` via the right kernel of `ϕ_{-i}(A)`. -/
def dualGaloisMatrix {k n : ℕ} (A : Matrix (Fin k) (Fin n) K)
    (i : ZMod (Module.finrank F K)) :
    Matrix (Fin (Module.finrank K (A.map (galoisAut F K (-i))).checkedBy)) (Fin n) K :=
  dualMatrix (A.map (galoisAut F K (-i)))

/-- `dualGaloisMatrix F K A i` generates `galoisDualCode F K i A.generatedBy`. -/
theorem dualGaloisMatrix_generatedBy {k n : ℕ} (A : Matrix (Fin k) (Fin n) K)
    (i : ZMod (Module.finrank F K)) :
    (dualGaloisMatrix F K A i).generatedBy = galoisDualCode F K i A.generatedBy := by
  rw [dualGaloisMatrix, dualMatrix_generatedBy_eq_checkedBy,
    galoisDualCode_generatedBy_eq_checkedBy]

/-- The rows of `dualGaloisMatrix F K A i` are linearly independent over `K`. -/
theorem linearIndependent_dualGaloisMatrix_row {k n : ℕ} (A : Matrix (Fin k) (Fin n) K)
    (i : ZMod (Module.finrank F K)) : LinearIndependent K (dualGaloisMatrix F K A i).row :=
  linearIndependent_dualMatrix_row _

/-- Explicit generator-matrix procedure `HullGalois(A, i)` via the right kernel of
`[Dual(A) | ϕ_{-i}(A)]`. -/
def hullGaloisMatrix {k n : ℕ} (A : Matrix (Fin k) (Fin n) K)
    (i : ZMod (Module.finrank F K)) :
    Matrix (Fin (Module.finrank K
      (Matrix.fromRows (dualMatrix A) (A.map (galoisAut F K (-i)))).checkedBy)) (Fin n) K :=
  dualMatrix (Matrix.fromRows (dualMatrix A) (A.map (galoisAut F K (-i))))

/-- `hullGaloisMatrix F K A i` generates `galoisHullCode F K i A.generatedBy`. -/
theorem hullGaloisMatrix_generatedBy {k n : ℕ} (A : Matrix (Fin k) (Fin n) K)
    (i : ZMod (Module.finrank F K)) :
    (hullGaloisMatrix F K A i).generatedBy = galoisHullCode F K i A.generatedBy := by
  rw [hullGaloisMatrix, dualMatrix_generatedBy_eq_checkedBy, Matrix.checkedBy_fromRows,
    Matrix.checkedBy_eq_euclideanDual_generatedBy, dualMatrix_generatedBy,
    Submodule.euclideanDual_euclideanDual, ← galoisDualCode_generatedBy_eq_checkedBy,
    galoisHullCode_def]

/-- The rows of `hullGaloisMatrix F K A i` are linearly independent over `K`. -/
theorem linearIndependent_hullGaloisMatrix_row {k n : ℕ} (A : Matrix (Fin k) (Fin n) K)
    (i : ZMod (Module.finrank F K)) : LinearIndependent K (hullGaloisMatrix F K A i).row :=
  linearIndependent_dualMatrix_row _

/-- Two linear codes `C₁, C₂ ≤ K^n` are `ϕ_i`-orthogonal when `C₁ ≤ C₂^{⊥, ϕ_i}`. -/
def IsGaloisOrthogonalCode {n : ℕ} (i : ZMod (Module.finrank F K))
    (C₁ C₂ : LinearCode K (Fin n)) : Prop := C₁ ≤ galoisDualCode F K i C₂

@[simp, grind =] theorem isGaloisOrthogonalCode_iff {n : ℕ} (i : ZMod (Module.finrank F K))
    (C₁ C₂ : LinearCode K (Fin n)) :
    IsGaloisOrthogonalCode F K i C₁ C₂ ↔ C₁ ≤ galoisDualCode F K i C₂ := by rfl

/-- Conjugate-index symmetry: `C₁ ≤ C₂^{⊥, ϕ_i} ↔ C₂ ≤ C₁^{⊥, ϕ_{-i}}`. -/
theorem isGaloisOrthogonalCode_comm_neg {n : ℕ} (i : ZMod (Module.finrank F K))
    (C₁ C₂ : LinearCode K (Fin n)) :
    IsGaloisOrthogonalCode F K i C₁ C₂ ↔ IsGaloisOrthogonalCode F K (-i) C₂ C₁ := by
  rw [isGaloisOrthogonalCode_iff, isGaloisOrthogonalCode_iff]
  refine ⟨fun h x hx ↦ (mem_galoisDualCode_iff F K (-i) C₁ x).mpr fun y hy ↦ ?_,
    fun h y hy ↦ (mem_galoisDualCode_iff F K i C₂ y).mpr fun x hx ↦ ?_⟩
  · exact (isGaloisOrthogonalVec_comm_neg F K i x y).mp
      ((mem_galoisDualCode_iff F K i C₂ y).mp (h hy) x hx)
  · exact (isGaloisOrthogonalVec_comm_neg F K i x y).mpr
      ((mem_galoisDualCode_iff F K (-i) C₁ x).mp (h hx) y hy)

/-- Two linear codes `C₁, C₂ ≤ K^n` are *totally orthogonal* (`C₁ ⊥_⋆ C₂`) when they are
`ϕ_i`-orthogonal for every `i ∈ ZMod (Module.finrank F K)`. -/
def IsTotallyOrthogonalCode {n : ℕ} (C₁ C₂ : LinearCode K (Fin n)) : Prop :=
  ∀ i : ZMod (Module.finrank F K), IsGaloisOrthogonalCode F K i C₁ C₂

@[simp, grind =] theorem isTotallyOrthogonalCode_iff {n : ℕ} (C₁ C₂ : LinearCode K (Fin n)) :
    IsTotallyOrthogonalCode F K C₁ C₂ ↔
      ∀ i : ZMod (Module.finrank F K), C₁ ≤ galoisDualCode F K i C₂ := by rfl

/-- Total orthogonality of codes is symmetric. -/
theorem isTotallyOrthogonalCode_comm {n : ℕ} (C₁ C₂ : LinearCode K (Fin n)) :
    IsTotallyOrthogonalCode F K C₁ C₂ ↔ IsTotallyOrthogonalCode F K C₂ C₁ :=
  ⟨fun h i ↦ (isGaloisOrthogonalCode_comm_neg F K i C₂ C₁).mpr (h (-i)),
    fun h i ↦ (isGaloisOrthogonalCode_comm_neg F K i C₁ C₂).mpr (h (-i))⟩

/-- Spans are totally orthogonal codes if and only if their generators are pairwise totally
orthogonal. -/
theorem isTotallyOrthogonalCode_span_iff {ι₁ ι₂ : Type*} {n : ℕ} (xs : ι₁ → Fin n → K)
    (ys : ι₂ → Fin n → K) :
    IsTotallyOrthogonalCode F K (Submodule.span K (Set.range xs))
        (Submodule.span K (Set.range ys)) ↔
      ∀ i j, IsTotallyOrthogonalVec F K (xs i) (ys j) := by
  rw [isTotallyOrthogonalCode_comm, isTotallyOrthogonalCode_iff]
  refine ⟨fun h i j r ↦ (mem_galoisDualCode_iff F K r _ (ys j)).mp
      (h r (Submodule.subset_span ⟨j, rfl⟩)) (xs i) (Submodule.subset_span ⟨i, rfl⟩),
    fun h r y hy ↦ (mem_galoisDualCode_iff F K r _ y).mpr fun x hx ↦
      (galoisInner_eq_zero_span_iff F K xs ys r).mp (fun i j ↦ h i j r) x hx y hy⟩

/-- A linear code `C ≤ K^n` is `ϕ_i`-self-orthogonal when `C ≤ C^{⊥, ϕ_i}`. -/
def IsGaloisSelfOrthogonalCode {n : ℕ} (i : ZMod (Module.finrank F K))
    (C : LinearCode K (Fin n)) : Prop := C ≤ galoisDualCode F K i C

@[simp, grind =] theorem isGaloisSelfOrthogonalCode_iff {n : ℕ} (i : ZMod (Module.finrank F K))
    (C : LinearCode K (Fin n)) :
    IsGaloisSelfOrthogonalCode F K i C ↔ C ≤ galoisDualCode F K i C := by rfl

/-- A linear code `C ≤ K^n` is *totally self-orthogonal* when `C ≤ C^{⊥, ϕ_i}` for every
`i ∈ ZMod (Module.finrank F K)`. -/
def IsTotallySelfOrthogonalCode {n : ℕ} (C : LinearCode K (Fin n)) : Prop :=
  ∀ i : ZMod (Module.finrank F K), IsGaloisSelfOrthogonalCode F K i C

@[simp, grind =] theorem isTotallySelfOrthogonalCode_iff {n : ℕ} (C : LinearCode K (Fin n)) :
    IsTotallySelfOrthogonalCode F K C ↔
      ∀ i : ZMod (Module.finrank F K), C ≤ galoisDualCode F K i C := by rfl

/-- The *total hull* `Hull⋆(C) = ⨅_i Hull_{ϕ_i}(C)` of a linear code `C ≤ K^n`. -/
def totalHull {n : ℕ} (C : LinearCode K (Fin n)) : LinearCode K (Fin n) :=
  ⨅ i : ZMod (Module.finrank F K), galoisHullCode F K i C

/-- Explicit unfolding of `totalHull`. -/
theorem totalHull_def {n : ℕ} (C : LinearCode K (Fin n)) :
    totalHull F K C = ⨅ i : ZMod (Module.finrank F K), galoisHullCode F K i C := by rfl

/-- Membership characterization for `totalHull F K C`. -/
@[simp, grind =] theorem mem_totalHull_iff {n : ℕ} (C : LinearCode K (Fin n)) (y : Fin n → K) :
    y ∈ totalHull F K C ↔
      y ∈ C ∧ ∀ i : ZMod (Module.finrank F K), ∀ x ∈ C, galoisInner F K i x y = 0 := by
  simp only [totalHull_def, Submodule.mem_iInf, mem_galoisHullCode_iff]
  exact ⟨fun h ↦ ⟨(h 0).1, fun i ↦ (h i).2⟩, fun h i ↦ ⟨h.1, h.2 i⟩⟩

/-- `totalHull F K C` is a subcode of `C`. -/
theorem totalHull_le {n : ℕ} (C : LinearCode K (Fin n)) : totalHull F K C ≤ C :=
  (iInf_le _ 0).trans inf_le_left

/-- `totalHull F K C` is contained in every Galois hull `galoisHullCode F K i C`. -/
theorem totalHull_le_galoisHullCode {n : ℕ} (i : ZMod (Module.finrank F K))
    (C : LinearCode K (Fin n)) : totalHull F K C ≤ galoisHullCode F K i C := iInf_le _ i

/-- `totalHull F K C` is contained in the Euclidean hull `C ⊓ C.euclideanDual`. -/
theorem totalHull_le_euclideanHull {n : ℕ} (C : LinearCode K (Fin n)) :
    totalHull F K C ≤ C ⊓ C.euclideanDual := by
  simpa only [galoisHullCode_zero] using totalHull_le_galoisHullCode F K 0 C

/-- When `dim_F K = 1`, `totalHull F K C` coincides with the Euclidean hull
`C ⊓ C.euclideanDual`. -/
theorem totalHull_eq_euclideanHull_of_finrank_one {n : ℕ} (hd : Module.finrank F K = 1)
    (C : LinearCode K (Fin n)) : totalHull F K C = C ⊓ C.euclideanDual := by
  refine le_antisymm (totalHull_le_euclideanHull F K C) (le_iInf fun i ↦ ?_)
  have hsub : Subsingleton (ZMod (Module.finrank F K)) := hd ▸ inferInstance
  rw [Subsingleton.elim i 0, galoisHullCode_zero]

/-- A code `C` is totally self-orthogonal if and only if `totalHull F K C = C`. -/
theorem isTotallySelfOrthogonalCode_iff_totalHull_eq {n : ℕ} (C : LinearCode K (Fin n)) :
    IsTotallySelfOrthogonalCode F K C ↔ totalHull F K C = C :=
  ⟨fun h ↦ le_antisymm (totalHull_le F K C) (le_iInf fun i ↦ le_inf le_rfl (h i)),
   fun h i ↦ h.symm.le.trans ((totalHull_le_galoisHullCode F K i C).trans inf_le_right)⟩

end GaloisHullAndTotalHull

/-! ### 4. The Coefficient Code and the Moore Code -/

section CoefAndMooreCode

section CoefCode

variable {F K : Type*} [Field F] [Field K] [Algebra F K]

/-- The *coefficient code* `Π(x) ≤ F^n` generated by the rows of `vecCoefEmbed pb x`. -/
def coefCode (pb : PowerBasis F K) {n : ℕ} (x : Fin n → K) : LinearCode F (Fin n) :=
  (vecCoefEmbed pb x).generatedBy

/-- Explicit unfolding of `coefCode`. -/
theorem coefCode_def (pb : PowerBasis F K) {n : ℕ} (x : Fin n → K) :
    coefCode pb x = (vecCoefEmbed pb x).generatedBy := by rfl

/-- `coefCode pb x` is the `F`-span of the coordinate projections `vecCoefProj pb i x`. -/
theorem coefCode_eq_span_vecCoefProj (pb : PowerBasis F K) {n : ℕ} (x : Fin n → K) :
    coefCode pb x = Submodule.span F (Set.range fun i : Fin pb.dim ↦ vecCoefProj pb i x) := by
  rw [coefCode_def, Matrix.generatedBy_eq_span_rows]; rfl

/-- Every coordinate projection `vecCoefProj pb i x` belongs to `coefCode pb x`. -/
theorem vecCoefProj_mem_coefCode (pb : PowerBasis F K) {n : ℕ} (x : Fin n → K)
    (i : Fin pb.dim) :
    vecCoefProj pb i x ∈ coefCode pb x :=
  (vecCoefEmbed pb x).row_mem_generatedBy i

/-- Lifting a `d × n` matrix `M` over `F` via `vecCoefLift pb` has coefficient code
`M.generatedBy`. -/
@[simp] theorem coefCode_vecCoefLift (pb : PowerBasis F K) {n : ℕ}
    (M : Matrix (Fin pb.dim) (Fin n) F) :
    coefCode pb (vecCoefLift pb M) = M.generatedBy := by
  rw [coefCode_def, vecCoefEmbed_vecCoefLift]

/-- The `F`-dimension of `coefCode pb x` is at most `pb.dim`. -/
theorem finrank_coefCode_le (pb : PowerBasis F K) {n : ℕ} (x : Fin n → K) :
    Module.finrank F (coefCode pb x) ≤ pb.dim := by
  rw [coefCode_def, Matrix.finrank_generatedBy]
  simpa using Matrix.rank_le_card_height (vecCoefEmbed pb x)

/-- Basis-free characterization of `coefCode`: `v ∈ coefCode pb x` if and only if `v = φ ∘ x` for
some `F`-linear functional `φ : K →ₗ[F] F`. -/
theorem mem_coefCode_iff_exists_linearMap (pb : PowerBasis F K) {n : ℕ} (x : Fin n → K)
    (v : Fin n → F) :
    v ∈ coefCode pb x ↔ ∃ φ : K →ₗ[F] F, v = φ ∘ x := by
  rw [coefCode_def, Matrix.mem_generatedBy_iff]
  constructor
  · rintro ⟨a, rfl⟩
    refine ⟨∑ i : Fin pb.dim, a i • coefProj pb i, ?_⟩
    ext j; simp [Matrix.vecMul, dotProduct]
  · rintro ⟨φ, rfl⟩
    refine ⟨fun i ↦ φ (pb.gen ^ (i : ℕ)), ?_⟩
    ext j
    simp only [Matrix.vecMul, dotProduct, vecCoefEmbed_apply, Function.comp_apply]
    conv_rhs => rw [← sum_coefProj_smul_pow pb (x j), map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, smul_eq_mul, mul_comm]

/-- Generator-independence of `coefCode`: any two power bases `pb₁, pb₂` of `K / F` define the
same coefficient code `coefCode pb₁ x = coefCode pb₂ x`. -/
theorem coefCode_eq_of_powerBasis (pb₁ pb₂ : PowerBasis F K) {n : ℕ} (x : Fin n → K) :
    coefCode pb₁ x = coefCode pb₂ x := by
  ext v; rw [mem_coefCode_iff_exists_linearMap, mem_coefCode_iff_exists_linearMap]

/-- The `F`-dimension of `coefCode pb x` equals the `F`-dimension of `span F (range x)`. -/
theorem finrank_coefCode_eq_finrank_span (pb : PowerBasis F K) {n : ℕ} (x : Fin n → K) :
    Module.finrank F (coefCode pb x) = Module.finrank F (Submodule.span F (Set.range x)) := by
  have : Module.Finite F K := pb.finite
  rw [coefCode_def, Matrix.finrank_generatedBy, ← Matrix.rank_transpose,
    ← Matrix.finrank_generatedBy, Matrix.generatedBy_eq_span_rows]
  have hrows : Set.range (vecCoefEmbed pb x)ᵀ.row = (coefEmbed pb).toLinearMap '' Set.range x := by
    ext v
    simp only [Set.mem_range, Set.mem_image, LinearEquiv.coe_coe]
    exact ⟨fun ⟨j, hj⟩ ↦ ⟨x j, ⟨j, rfl⟩, hj⟩, fun ⟨_, ⟨j, rfl⟩, hj⟩ ↦ ⟨j, hj⟩⟩
  rw [hrows, ← Submodule.map_span (coefEmbed pb).toLinearMap]
  exact LinearEquiv.finrank_map_eq (coefEmbed pb) (Submodule.span F (Set.range x))

end CoefCode

section MooreCode

variable (F K : Type*) [Field F] [Fintype F] [Field K] [Fintype K] [Algebra F K]

/-- The *Moore code* `Φ(x) = span_K {ϕ_i(x) | i ∈ ZMod (Module.finrank F K)} ≤ K^n` of `x ∈ K^n`. -/
def mooreCode {n : ℕ} (x : Fin n → K) : LinearCode K (Fin n) :=
  Submodule.span K (Set.range fun i : ZMod (Module.finrank F K) ↦ galoisAut F K i ∘ x)

/-- Explicit unfolding of `mooreCode`. -/
theorem mooreCode_def {n : ℕ} (x : Fin n → K) :
    mooreCode F K x =
      Submodule.span K
        (Set.range fun i : ZMod (Module.finrank F K) ↦ galoisAut F K i ∘ x) := by rfl

/-- Every vector `x` belongs to its own Moore code `mooreCode F K x`. -/
theorem self_mem_mooreCode {n : ℕ} (x : Fin n → K) : x ∈ mooreCode F K x :=
  Submodule.subset_span ⟨0, by ext j; simp⟩

/-- Every Galois conjugate `galoisAut F K i ∘ x` belongs to `mooreCode F K x`. -/
theorem galoisAut_comp_self_mem_mooreCode {n : ℕ} (x : Fin n → K)
    (i : ZMod (Module.finrank F K)) :
    (galoisAut F K i ∘ x) ∈ mooreCode F K x :=
  Submodule.subset_span ⟨i, rfl⟩

/-- `mooreCode F K x` is closed under coordinatewise action of every Galois automorphism. -/
theorem galoisAut_comp_mem_mooreCode {n : ℕ} {x y : Fin n → K} (hy : y ∈ mooreCode F K x)
    (r : ZMod (Module.finrank F K)) :
    (galoisAut F K r ∘ y) ∈ mooreCode F K x := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
  · rintro _ ⟨i, rfl⟩
    have hcomp : galoisAut F K r ∘ (galoisAut F K i ∘ x) = galoisAut F K (r + i) ∘ x := by
      ext j; simp only [Function.comp_apply, galoisAut_comp_apply]
    rw [hcomp]; exact galoisAut_comp_self_mem_mooreCode F K x (r + i)
  · have h0 : galoisAut F K r ∘ (0 : Fin n → K) = 0 := by ext j; simp
    rw [h0]; exact Submodule.zero_mem _
  · intro u v _ _ hu hv
    have hadd : galoisAut F K r ∘ (u + v) = (galoisAut F K r ∘ u) + (galoisAut F K r ∘ v) := by
      ext j; simp only [Function.comp_apply, Pi.add_apply, map_add]
    rw [hadd]; exact Submodule.add_mem _ hu hv
  · intro c u _ hu
    have hsmul : galoisAut F K r ∘ (c • u) = galoisAut F K r c • (galoisAut F K r ∘ u) := by
      ext j; simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, map_mul]
    rw [hsmul]; exact Submodule.smul_mem _ _ hu

/-- The transpose `(mooreMatrix F (Module.finrank F K) x)ᵀ` generates `mooreCode F K x`. -/
theorem mooreMatrix_transpose_generatedBy {n : ℕ} (x : Fin n → K) :
    (mooreMatrix F (Module.finrank F K) x)ᵀ.generatedBy = mooreCode F K x := by
  have := neZero_finrank F K
  rw [Matrix.generatedBy_eq_span_rows, mooreCode_def]
  congr 1; ext v; simp only [Set.mem_range]
  constructor
  · rintro ⟨r, rfl⟩
    refine ⟨(r : ZMod (Module.finrank F K)), funext fun j ↦ ?_⟩
    rw [Matrix.row_apply, Matrix.transpose_apply, mooreMatrix_apply_eq_galoisAut F K]; rfl
  · rintro ⟨i, rfl⟩
    refine ⟨⟨i.val, ZMod.val_lt i⟩, funext fun j ↦ ?_⟩
    rw [Function.comp_apply, Matrix.row_apply, Matrix.transpose_apply,
      mooreMatrix_apply_eq_galoisAut F K]
    simp only [ZMod.natCast_zmod_val]

/-- The `K`-dimension of `mooreCode F K x` is at most `Module.finrank F K`. -/
theorem finrank_mooreCode_le {n : ℕ} (x : Fin n → K) :
    Module.finrank K (mooreCode F K x) ≤ Module.finrank F K := by
  rw [← mooreMatrix_transpose_generatedBy, Matrix.finrank_generatedBy]
  simpa using Matrix.rank_le_card_height (mooreMatrix F (Module.finrank F K) x)ᵀ

/-- Equivalence of full-rank conditions for the Moore code and the coefficient code:
(1) `dim_K Φ(x) = d`, (2) `dim_F Π(x) = d`, and (3) the entries of `x` span `K` over `F`. -/
theorem mooreCode_finrank_tfae (pb : PowerBasis F K) {n : ℕ} (x : Fin n → K) :
    List.TFAE [
      Module.finrank K (mooreCode F K x) = Module.finrank F K,
      Module.finrank F (coefCode pb x) = Module.finrank F K,
      Submodule.span F (Set.range x) = ⊤] := by
  classical
  let d := Module.finrank F K
  tfae_have 2 ↔ 3 := by
    rw [finrank_coefCode_eq_finrank_span]
    exact ⟨Submodule.eq_top_of_finrank_eq, fun h ↦ by rw [h, finrank_top]⟩
  tfae_have 1 → 3 := by
    intro hmoore
    have hrank : (mooreMatrix F d x).rank = d := by
      rw [← Matrix.rank_transpose, ← Matrix.finrank_generatedBy,
        mooreMatrix_transpose_generatedBy]
      exact hmoore
    obtain ⟨s, hli_s, hgen_s⟩ :=
      Matrix.exists_linearIndependent_generatedBy_submatrix (mooreMatrix F d x)
    have hcard_s : Fintype.card s = d := by
      have h1 := TauCeti.LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent
        (TauCeti.LinearCode.isGeneratorMatrix_def _ _ |>.mpr hgen_s) hli_s
      rwa [Matrix.finrank_generatedBy, hrank] at h1
    let e : Fin d ≃ s := (Fintype.equivFinOfCardEq hcard_s).symm
    let ι : Fin d → Fin n := Subtype.val ∘ e
    have hli_sub : LinearIndependent K (mooreMatrix F d (x ∘ ι)).row := by
      have hsub : mooreMatrix F d (x ∘ ι) = (mooreMatrix F d x).submatrix ι id := rfl
      rw [hsub]; exact hli_s.comp e e.injective
    have hdet : (mooreMatrix F d (x ∘ ι)).det ≠ 0 := by
      rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,
        ← Matrix.vecMul_injective_iff_isUnit, Matrix.vecMul_injective_iff]
      exact hli_sub
    have hli_x : LinearIndependent F (x ∘ ι) :=
      (mooreMatrix_det_ne_zero_iff_linearIndependent F (x ∘ ι)).mp hdet
    have htop_sub : Submodule.span F (Set.range (x ∘ ι)) = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [finrank_span_eq_card hli_x, Fintype.card_fin]
    exact top_unique (htop_sub ▸ Submodule.span_mono (Set.range_comp_subset_range ι x))
  tfae_have 3 → 1 := by
    intro hspan
    obtain ⟨b, -, -, hspan_b, hli_b⟩ :=
      exists_linearIndepOn_extension (linearIndepOn_empty F x) (Set.empty_subset Set.univ)
    let s : Finset (Fin n) := b.toFinset
    have hli_s : LinearIndependent F (fun j : s ↦ x j) := by
      change LinearIndepOn F x (s : Set (Fin n)); rwa [Set.coe_toFinset]
    have hspan_s : Submodule.span F (Set.range fun j : s ↦ x j) = ⊤ := by
      rw [← hspan]
      refine le_antisymm (Submodule.span_mono (by rintro _ ⟨j, rfl⟩; exact ⟨j, rfl⟩)) ?_
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      have hi := hspan_b ⟨i, Set.mem_univ i, rfl⟩
      refine Submodule.span_mono ?_ hi
      rintro _ ⟨j, hj, rfl⟩
      exact ⟨⟨j, Set.mem_toFinset.mpr hj⟩, rfl⟩
    have hcard_s : Fintype.card s = d := by
      have h1 := finrank_span_eq_card hli_s
      rwa [hspan_s, finrank_top, eq_comm] at h1
    let e : Fin d ≃ s := (Fintype.equivFinOfCardEq hcard_s).symm
    let ι : Fin d → Fin n := Subtype.val ∘ e
    have hdet : (mooreMatrix F d (x ∘ ι)).det ≠ 0 :=
      (mooreMatrix_det_ne_zero_iff_linearIndependent F (x ∘ ι)).mpr (hli_s.comp e e.injective)
    have hunit : IsUnit (mooreMatrix F d (x ∘ ι)) :=
      (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet)
    have hli_rows : LinearIndependent K (mooreMatrix F d (x ∘ ι)).row :=
      Matrix.vecMul_injective_iff.mp (Matrix.vecMul_injective_iff_isUnit.mpr hunit)
    have hge : d ≤ Module.finrank K (mooreCode F K x) := by
      rw [← mooreMatrix_transpose_generatedBy, Matrix.finrank_generatedBy,
        ← Matrix.rank_transpose, ← Matrix.finrank_generatedBy]
      calc d = Fintype.card (Fin d) := (Fintype.card_fin d).symm
        _ = Module.finrank K (mooreMatrix F d (x ∘ ι)).generatedBy := by
          rw [Matrix.generatedBy_eq_span_rows, finrank_span_eq_card hli_rows]
        _ ≤ Module.finrank K (mooreMatrix F d x).generatedBy :=
          Submodule.finrank_mono (Matrix.generatedBy_submatrix_rows_le (mooreMatrix F d x) ι)
    exact le_antisymm (finrank_mooreCode_le F K x) hge
  tfae_finish

end MooreCode

end CoefAndMooreCode

/-! ### 5. Characterizations of Total (Self-)Orthogonality -/

section Characterizations

/-- The `(d × d) × (d × d)` coefficient-projected system matrix
`A_{(r, m), (i, j)} = π_m(z^{i + j |F|^r})` over `F` governing total orthogonality. -/
def totalOrthSystemMatrix {F K : Type*} [Field F] [Fintype F] [Field K] [Algebra F K]
    (pb : PowerBasis F K) :
    Matrix (Fin pb.dim × Fin pb.dim) (Fin pb.dim × Fin pb.dim) F :=
  Matrix.of fun rm ij ↦
    coefProj pb rm.2 (pb.gen ^ ((ij.1 : ℕ) + (ij.2 : ℕ) * Fintype.card F ^ (rm.1 : ℕ)))

/-- Entry formula for `totalOrthSystemMatrix pb`. -/
@[simp, grind =] theorem totalOrthSystemMatrix_apply {F K : Type*} [Field F] [Fintype F]
    [Field K] [Algebra F K] (pb : PowerBasis F K) (rm ij : Fin pb.dim × Fin pb.dim) :
    totalOrthSystemMatrix pb rm ij =
      coefProj pb rm.2
        (pb.gen ^ ((ij.1 : ℕ) + (ij.2 : ℕ) * Fintype.card F ^ (rm.1 : ℕ))) := by rfl

/-- Evaluating `totalOrthSystemMatrix pb *ᵥ c` at `(r, m)` projects the `r`-th twisted bilinear
combination onto degree `m`. -/
theorem totalOrthSystemMatrix_mulVec_apply {F K : Type*} [Field F] [Fintype F] [Field K]
    [Algebra F K] (pb : PowerBasis F K) (c : Fin pb.dim × Fin pb.dim → F) (r m : Fin pb.dim) :
    (totalOrthSystemMatrix pb *ᵥ c) (r, m) =
      coefProj pb m (∑ i : Fin pb.dim, ∑ j : Fin pb.dim,
        algebraMap F K (c (i, j)) * pb.gen ^ ((i : ℕ) + (j : ℕ) * Fintype.card F ^ (r : ℕ))) := by
  simp only [Matrix.mulVec, dotProduct, totalOrthSystemMatrix_apply]
  rw [Fintype.sum_prod_type, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]

/-- The `d² × d²` matrix `totalOrthSystemMatrix pb` is invertible over `F`, proved by factoring its
unprojected counterpart through the transpose Moore matrix `M_d(1, z, ..., z^{d-1})ᵀ`. -/
theorem isUnit_totalOrthSystemMatrix {F K : Type*} [Field F] [Fintype F] [Field K] [Algebra F K]
    (pb : PowerBasis F K) : IsUnit (totalOrthSystemMatrix pb) := by
  classical
  rw [← Matrix.mulVec_injective_iff_isUnit, ← Matrix.coe_mulVecLin, injective_iff_map_eq_zero]
  intro c hc; rw [Matrix.mulVecLin_apply] at hc
  let u : Fin pb.dim → K := fun j ↦
    ∑ i : Fin pb.dim, algebraMap F K (c (i, j)) * pb.gen ^ (i : ℕ)
  have hmoore_u : (mooreMatrix F pb.dim pb.basis)ᵀ *ᵥ u = 0 := by
    ext r; simp only [Pi.zero_apply]; apply (coefEmbed pb).injective; ext m
    rw [map_zero, Pi.zero_apply, coefEmbed_apply]
    have hrm := congrFun hc (r, m)
    rw [Pi.zero_apply, totalOrthSystemMatrix_mulVec_apply] at hrm
    refine Eq.trans ?_ hrm; congr 1
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, mooreMatrix_apply,
      pb.basis_eq_pow, u, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← pow_mul, pow_add]; ring
  have hdet : (mooreMatrix F pb.dim pb.basis).det ≠ 0 :=
    (mooreMatrix_det_ne_zero_iff_linearIndependent F pb.basis).mpr pb.basis.linearIndependent
  have hunit_tr : IsUnit (mooreMatrix F pb.dim pb.basis)ᵀ := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose, isUnit_iff_ne_zero]; exact hdet
  have hu0 : u = 0 := Matrix.mulVec_injective_iff_isUnit.mpr hunit_tr
    (hmoore_u.trans (Matrix.mulVec_zero _).symm)
  ext ⟨i, j⟩
  have huj : ∑ k : Fin pb.dim, c (k, j) • pb.basis k = 0 := by
    simpa only [u, Pi.zero_apply, pb.basis_eq_pow, Algebra.smul_def] using congrFun hu0 j
  exact Fintype.linearIndependent_iff.mp pb.basis.linearIndependent (fun k ↦ c (k, j)) huj i

/-- The determinant of `totalOrthSystemMatrix pb` is nonzero. -/
theorem det_totalOrthSystemMatrix_ne_zero {F K : Type*} [Field F] [Fintype F] [Field K]
    [Algebra F K] (pb : PowerBasis F K) : (totalOrthSystemMatrix pb).det ≠ 0 :=
  isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_totalOrthSystemMatrix pb))

/-- The `F`-rank of `totalOrthSystemMatrix pb` equals `pb.dim ^ 2`. -/
theorem rank_totalOrthSystemMatrix {F K : Type*} [Field F] [Fintype F] [Field K] [Algebra F K]
    (pb : PowerBasis F K) : (totalOrthSystemMatrix pb).rank = pb.dim ^ 2 := by
  classical
  rw [Matrix.rank_of_isUnit _ (isUnit_totalOrthSystemMatrix pb), Fintype.card_prod,
    Fintype.card_fin, sq]

variable (F K : Type*) [Field F] [Fintype F] [Field K] [Fintype K] [Algebra F K]

/-- Expansion of the `r`-th Galois inner product in terms of Euclidean dot products of power-basis
coefficient projections: `⟨x, y⟩_{ϕ_r} = ∑_{i, j} ⟨π_i(x), π_j(y)⟩ z^{i + j |F|^r}`. -/
theorem galoisInner_eq_sum_coefProj (pb : PowerBasis F K) {n : ℕ}
    (r : ZMod (Module.finrank F K)) (x y : Fin n → K) :
    galoisInner F K r x y =
      ∑ i : Fin pb.dim, ∑ j : Fin pb.dim,
        algebraMap F K (vecCoefProj pb i x ⬝ᵥ vecCoefProj pb j y) *
          pb.gen ^ ((i : ℕ) + (j : ℕ) * Fintype.card F ^ r.val) := by
  rw [galoisInner_def]
  have hterm : ∀ t : Fin n, x t * galoisAut F K r (y t) =
      ∑ i : Fin pb.dim, ∑ j : Fin pb.dim,
        algebraMap F K (coefProj pb i (x t) * coefProj pb j (y t)) *
          pb.gen ^ ((i : ℕ) + (j : ℕ) * Fintype.card F ^ r.val) := fun t ↦ by
    conv_lhs => rw [← sum_coefProj_smul_pow pb (x t), ← sum_coefProj_smul_pow pb (y t)]
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, galoisAut_algebraMap, galoisAut_apply,
      ← pow_mul, map_mul, pow_add]; ring
  simp_rw [hterm]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_mul, ← map_sum]; rfl

/-- Sufficient condition for total orthogonality: if `coefCode pb x ≤ (coefCode pb y).euclideanDual`
over `F`, then `x` and `y` are totally orthogonal over `K`. -/
theorem isTotallyOrthogonalVec_of_coefCode_le_euclideanDual (pb : PowerBasis F K) {n : ℕ}
    {x y : Fin n → K} (h : coefCode pb x ≤ (coefCode pb y).euclideanDual) :
    IsTotallyOrthogonalVec F K x y := fun r ↦ by
  rw [isGaloisOrthogonalVec_iff, galoisInner_eq_sum_coefProj F K pb]
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
  have horth : vecCoefProj pb i x ⬝ᵥ vecCoefProj pb j y = 0 := by
    rw [dotProduct_comm]
    exact Submodule.mem_euclideanDual.mp (h (vecCoefProj_mem_coefCode pb x i))
      (vecCoefProj pb j y) (vecCoefProj_mem_coefCode pb y j)
  rw [horth, map_zero, zero_mul]

/-- Sufficient condition for total self-orthogonality: if `coefCode pb x` is Euclidean
self-orthogonal over `F`, then `x` is totally self-orthogonal over `K`. -/
theorem isTotallySelfOrthogonalVec_of_coefCode_isSelfOrthogonal (pb : PowerBasis F K) {n : ℕ}
    {x : Fin n → K} (h : (coefCode pb x).IsSelfOrthogonal) : IsTotallySelfOrthogonalVec F K x :=
  isTotallyOrthogonalVec_of_coefCode_le_euclideanDual F K pb h.le_euclideanDual

/-- **Characterization of total orthogonality via coefficient codes**: two vectors `x, y ∈ K^n`
are totally orthogonal over `K` if and only if `coefCode pb x ≤ (coefCode pb y).euclideanDual`
over `F`. -/
theorem isTotallyOrthogonalVec_iff_coefCode_le_euclideanDual (pb : PowerBasis F K) {n : ℕ}
    (x y : Fin n → K) :
    IsTotallyOrthogonalVec F K x y ↔ coefCode pb x ≤ (coefCode pb y).euclideanDual := by
  classical
  refine ⟨fun htot ↦ ?_, isTotallyOrthogonalVec_of_coefCode_le_euclideanDual F K pb⟩
  have := neZero_finrank F K
  let c : Fin pb.dim × Fin pb.dim → F := fun ij ↦
    vecCoefProj pb ij.1 x ⬝ᵥ vecCoefProj pb ij.2 y
  have hsys : totalOrthSystemMatrix pb *ᵥ c = 0 := by
    ext ⟨r, m⟩; rw [Pi.zero_apply, totalOrthSystemMatrix_mulVec_apply]
    let r' : ZMod (Module.finrank F K) := (r.val : ZMod (Module.finrank F K))
    have hr'_val : r'.val = r.val := ZMod.val_natCast_of_lt (pb.finrank.symm ▸ r.isLt)
    have h0 : galoisInner F K r' x y = 0 := htot r'
    rw [galoisInner_eq_sum_coefProj F K pb, hr'_val] at h0
    simpa only [c] using congrArg (coefProj pb m) h0 |>.trans (map_zero _)
  have hc0 : c = 0 := Matrix.mulVec_injective_iff_isUnit.mpr (isUnit_totalOrthSystemMatrix pb)
    (hsys.trans (Matrix.mulVec_zero _).symm)
  rw [coefCode_eq_span_vecCoefProj, coefCode_eq_span_vecCoefProj, Submodule.span_le]
  rintro _ ⟨i, rfl⟩; rw [SetLike.mem_coe, Submodule.mem_euclideanDual_span]; rintro _ ⟨j, rfl⟩
  rw [dotProduct_comm]; exact congrFun hc0 (i, j)

/-- **Characterization of total self-orthogonality via coefficient codes**: `x ∈ K^n` is totally
self-orthogonal over `K` if and only if `coefCode pb x` is Euclidean self-orthogonal over `F`. -/
theorem isTotallySelfOrthogonalVec_iff_coefCode_isSelfOrthogonal (pb : PowerBasis F K) {n : ℕ}
    (x : Fin n → K) :
    IsTotallySelfOrthogonalVec F K x ↔ (coefCode pb x).IsSelfOrthogonal := by
  rw [IsTotallySelfOrthogonalVec, isTotallyOrthogonalVec_iff_coefCode_le_euclideanDual F K pb,
    Submodule.isSelfOrthogonal_iff_le]

/-- **Characterization of total orthogonality via Moore codes**: the following are equivalent for
`x, y ∈ K^n`:
(1) `x` and `y` are totally orthogonal vectors,
(2) `mooreCode F K x` and `mooreCode F K y` are totally orthogonal codes,
(3) `mooreCode F K x` and `mooreCode F K y` are Euclidean orthogonal codes. -/
theorem isTotallyOrthogonalVec_mooreCode_tfae {n : ℕ} (x y : Fin n → K) :
    List.TFAE [
      IsTotallyOrthogonalVec F K x y,
      IsTotallyOrthogonalCode F K (mooreCode F K x) (mooreCode F K y),
      mooreCode F K x ≤ (mooreCode F K y).euclideanDual] := by
  tfae_have 1 → 2 := by
    intro htot r
    have hyx : IsTotallyOrthogonalVec F K y x := (isTotallyOrthogonalVec_comm F K x y).mp htot
    rw [isGaloisOrthogonalCode_iff, mooreCode_def, mooreCode_def]
    intro u hu
    rw [mem_galoisDualCode_iff]
    intro v hv
    refine (galoisInner_eq_zero_span_iff F K
      (fun i : ZMod (Module.finrank F K) ↦ galoisAut F K i ∘ y)
      (fun j : ZMod (Module.finrank F K) ↦ galoisAut F K j ∘ x) r).mp ?_ v hv u hu
    intro i j
    have hconj : galoisInner F K r (galoisAut F K i ∘ y) (galoisAut F K j ∘ x) =
        galoisAut F K i (galoisInner F K (r + j - i) y x) := by
      simp only [galoisInner_def, Function.comp_apply, map_sum, map_mul, galoisAut_comp_apply]
      exact Finset.sum_congr rfl fun _ _ ↦ by congr 2; rw [add_sub_cancel]
    rw [hconj, hyx (r + j - i), map_zero]
  tfae_have 2 → 3 := fun hcode ↦ by
    simpa only [isGaloisOrthogonalCode_iff, galoisDualCode_zero] using hcode 0
  tfae_have 3 → 1 := fun heucl r ↦ by
    rw [isGaloisOrthogonalVec_iff, galoisInner_eq_dotProduct_comp, dotProduct_comm]
    exact Submodule.mem_euclideanDual.mp (heucl (self_mem_mooreCode F K x))
      (galoisAut F K r ∘ y) (galoisAut_comp_mem_mooreCode F K (self_mem_mooreCode F K y) r)
  tfae_finish

/-- A vector `x ∈ K^n` is totally self-orthogonal if and only if `mooreCode F K x` is a totally
self-orthogonal code. -/
theorem isTotallySelfOrthogonalVec_iff_mooreCode_isTotallySelfOrthogonal {n : ℕ}
    (x : Fin n → K) :
    IsTotallySelfOrthogonalVec F K x ↔ IsTotallySelfOrthogonalCode F K (mooreCode F K x) := by
  change IsTotallyOrthogonalVec F K x x ↔
    IsTotallyOrthogonalCode F K (mooreCode F K x) (mooreCode F K x)
  exact (isTotallyOrthogonalVec_mooreCode_tfae F K x x).out 1 2

/-- A vector `x ∈ K^n` is totally self-orthogonal if and only if `mooreCode F K x` is Euclidean
self-orthogonal. -/
theorem isTotallySelfOrthogonalVec_iff_mooreCode_isSelfOrthogonal {n : ℕ} (x : Fin n → K) :
    IsTotallySelfOrthogonalVec F K x ↔ (mooreCode F K x).IsSelfOrthogonal := by
  rw [IsTotallySelfOrthogonalVec, Submodule.isSelfOrthogonal_iff_le]
  exact (isTotallyOrthogonalVec_mooreCode_tfae F K x x).out 1 3

/-- Equivalence between Euclidean orthogonality of coefficient codes `Π(x) ⊥ Π(y)` over `F` and
total orthogonality of Moore codes `Φ(x) ⊥_⋆ Φ(y)` over `K`. -/
theorem coefCode_le_euclideanDual_iff_isTotallyOrthogonalCode_mooreCode (pb : PowerBasis F K)
    {n : ℕ} (x y : Fin n → K) :
    coefCode pb x ≤ (coefCode pb y).euclideanDual ↔
      IsTotallyOrthogonalCode F K (mooreCode F K x) (mooreCode F K y) := by
  exact (isTotallyOrthogonalVec_iff_coefCode_le_euclideanDual F K pb x y).symm.trans
    ((isTotallyOrthogonalVec_mooreCode_tfae F K x y).out 1 2)

end Characterizations

/-! ### 6. Concrete Non-Vacuity Witnesses in Odd Characteristic (`𝔽₉ / 𝔽₃`) -/

section NonVacuity

/-- Over the quadratic extension `𝔽₉ / 𝔽₃` of odd characteristic `3` and degree `d = 2`:
(1) there exists a nonzero full-rank vector `y ∈ 𝔽₉^6` whose Moore code has dimension `2` and which
    is totally self-orthogonal;
(2) there exists a vector `x ∈ 𝔽₉^2` that is Euclidean self-orthogonal (`i = 0`) yet *not* totally
    self-orthogonal, witnessing that total orthogonality is strictly stronger than Euclidean
    orthogonality over non-prime finite fields. -/
theorem f9_total_orthogonality_witnesses :
    let _ : Fintype (GaloisField 3 2) := Fintype.ofFinite (GaloisField 3 2)
    (∃ y : Fin 6 → GaloisField 3 2,
      y ≠ 0 ∧
      Module.finrank (GaloisField 3 2) (mooreCode (ZMod 3) (GaloisField 3 2) y) = 2 ∧
      IsTotallySelfOrthogonalVec (ZMod 3) (GaloisField 3 2) y) ∧
    (∃ x : Fin 2 → GaloisField 3 2,
      IsGaloisSelfOrthogonalVec (ZMod 3) (GaloisField 3 2) 0 x ∧
      ¬ IsTotallySelfOrthogonalVec (ZMod 3) (GaloisField 3 2) x) := by
  let _ : Fintype (GaloisField 3 2) := Fintype.ofFinite (GaloisField 3 2)
  let pb : PowerBasis (ZMod 3) (GaloisField 3 2) :=
    Field.powerBasisOfFiniteOfSeparable (ZMod 3) (GaloisField 3 2)
  have hdim : Module.finrank (ZMod 3) (GaloisField 3 2) = 2 := GaloisField.finrank 3 (by decide)
  have hpb_dim : pb.dim = 2 := pb.finrank.symm.trans hdim
  have hval : ∀ k : Fin pb.dim, (k : ℕ) = 0 ∨ (k : ℕ) = 1 := fun k ↦ by
    have hk := k.isLt; omega
  constructor
  · let y : Fin 6 → GaloisField 3 2 := ![1, 1, 1, pb.gen, pb.gen, pb.gen]
    refine ⟨y, fun hy ↦ one_ne_zero (congrFun hy 0), ?_, ?_⟩
    · have hspan : Submodule.span (ZMod 3) (Set.range y) = ⊤ := by
        rw [eq_top_iff]; intro w _; rw [← sum_coefProj_smul_pow pb w]
        refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ ?_
        rcases hval i with hi0 | hi1
        · rw [hi0, pow_zero]; exact Submodule.subset_span ⟨0, rfl⟩
        · rw [hi1, pow_one]; exact Submodule.subset_span ⟨3, rfl⟩
      have hfin : Module.finrank (GaloisField 3 2) (mooreCode (ZMod 3) (GaloisField 3 2) y) =
          Module.finrank (ZMod 3) (GaloisField 3 2) :=
        ((mooreCode_finrank_tfae (ZMod 3) (GaloisField 3 2) pb y).out 3 1).mp hspan
      exact hfin.trans hdim
    · rw [isTotallySelfOrthogonalVec_iff_coefCode_isSelfOrthogonal (ZMod 3) (GaloisField 3 2) pb,
        coefCode_eq_span_vecCoefProj, Submodule.isSelfOrthogonal_iff_le, Submodule.span_le]
      rintro _ ⟨i, rfl⟩; rw [SetLike.mem_coe, Submodule.mem_euclideanDual_span]; rintro _ ⟨j, rfl⟩
      have hproj0 : ∀ k : Fin pb.dim, coefProj pb k 1 = if (k : ℕ) = 0 then 1 else 0 := fun k ↦ by
        simpa [Fin.ext_iff] using coefProj_gen_pow pb k ⟨0, by omega⟩
      have hproj1 : ∀ k : Fin pb.dim,
          coefProj pb k pb.gen = if (k : ℕ) = 1 then 1 else 0 := fun k ↦ by
        simpa [Fin.ext_iff] using coefProj_gen_pow pb k ⟨1, by omega⟩
      have hd : vecCoefProj pb j y ⬝ᵥ vecCoefProj pb i y =
          (if (j : ℕ) = 0 then (1 : ZMod 3) else 0) * (if (i : ℕ) = 0 then 1 else 0) * (1 + 1 + 1) +
          (if (j : ℕ) = 1 then (1 : ZMod 3) else 0) * (if (i : ℕ) = 1 then 1 else 0) *
            (1 + 1 + 1) := by
        simp only [dotProduct, Fin.sum_univ_six, vecCoefProj_apply, y, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four]
        change coefProj pb j 1 * coefProj pb i 1 + coefProj pb j 1 * coefProj pb i 1 +
            coefProj pb j 1 * coefProj pb i 1 + coefProj pb j pb.gen * coefProj pb i pb.gen +
            coefProj pb j pb.gen * coefProj pb i pb.gen +
            coefProj pb j pb.gen * coefProj pb i pb.gen = _
        rw [hproj0 j, hproj0 i, hproj1 j, hproj1 i]; ring
      rw [hd, show (1 + 1 + 1 : ZMod 3) = 0 from by decide]; ring
  · obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (GaloisField 3 2)ˣ)
    have hcard_u : Nat.card (GaloisField 3 2)ˣ = 8 := by
      have hc := GaloisField.card 3 2 (by decide); rw [Nat.card_units]; omega
    have hord : orderOf g = 8 := by rw [orderOf_eq_card_of_forall_mem_zpowers hg, hcard_u]
    let u : (GaloisField 3 2)ˣ := g ^ 2
    have hu4 : u ^ 4 = 1 := by
      change (g ^ 2) ^ 4 = 1; rw [← pow_mul, show 2 * 4 = 8 from rfl, ← hord, pow_orderOf_eq_one]
    have hu2_ne : u ^ 2 ≠ 1 := fun h1 ↦ by
      have hdvd : 8 ∣ 4 := hord ▸ orderOf_dvd_iff_pow_eq_one.mpr (by simpa [u, ← pow_mul] using h1)
      omega
    have hα2 : ((u : GaloisField 3 2) ^ 2) = -1 := by
      have hu4' : (u : GaloisField 3 2) ^ 4 = 1 := by
        rw [← Units.val_pow_eq_pow_val, hu4, Units.val_one]
      have hsq : ((u : GaloisField 3 2) ^ 2) ^ 2 = 1 := by rw [← pow_mul]; exact hu4'
      exact (sq_eq_one_iff.mp hsq).resolve_left fun h1 ↦ hu2_ne (Units.ext (by simpa using h1))
    let α : GaloisField 3 2 := u
    let x : Fin 2 → GaloisField 3 2 := ![1, α]
    refine ⟨x, ?_, ?_⟩
    · rw [isGaloisSelfOrthogonalVec_iff, galoisInner_zero, dotProduct, Fin.sum_univ_two]
      simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one, ← sq]
      rw [one_pow, hα2, add_neg_cancel]
    · rw [isTotallySelfOrthogonalVec_iff_coefCode_isSelfOrthogonal (ZMod 3) (GaloisField 3 2) pb]
      intro hso
      have hli : LinearIndependent (ZMod 3) x := by
        rw [Fintype.linearIndependent_iff]; intro c hc
        rw [Fin.sum_univ_two] at hc
        simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one] at hc
        by_cases hc1 : c 1 = 0
        · intro idx; fin_cases idx
          · rw [hc1, zero_smul, add_zero, Algebra.smul_def, mul_one, map_eq_zero] at hc; exact hc
          · exact hc1
        · exfalso
          have hα_eq : α = algebraMap (ZMod 3) (GaloisField 3 2) (-(c 1)⁻¹ * c 0) := by
            have hc1' : algebraMap (ZMod 3) (GaloisField 3 2) (c 1) ≠ 0 := (map_ne_zero _).mpr hc1
            have hcancel : c 1 * (-(c 1)⁻¹ * c 0) = -c 0 := by
              rw [← mul_assoc, mul_neg, mul_inv_cancel₀ hc1, neg_one_mul]
            rw [Algebra.smul_def, Algebra.smul_def, mul_one] at hc
            apply mul_left_cancel₀ hc1'
            rw [← map_mul, hcancel, map_neg]
            exact eq_neg_of_add_eq_zero_right hc
          have hnsq : ∀ r : ZMod 3, r ^ 2 ≠ -1 := by decide
          refine hnsq (-(c 1)⁻¹ * c 0) ((algebraMap (ZMod 3) (GaloisField 3 2)).injective ?_)
          rw [map_pow, ← hα_eq, hα2, map_neg, map_one]
      have hspan_top : Submodule.span (ZMod 3) (Set.range x) = ⊤ := by
        apply Submodule.eq_top_of_finrank_eq
        rw [finrank_span_eq_card hli, Fintype.card_fin, hdim]
      have hfin_coef : Module.finrank (ZMod 3) (coefCode pb x) =
          Module.finrank (ZMod 3) (GaloisField 3 2) :=
        ((mooreCode_finrank_tfae (ZMod 3) (GaloisField 3 2) pb x).out 3 2).mp hspan_top
      have hle := hso.two_mul_finrank_le_card
      rw [hfin_coef, hdim, Fintype.card_fin] at hle; omega

end NonVacuity

end Papers.arxiv_2610_08664
