module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ayon Roy, Anupam Singh, "Surjectivity of
   Engel Maps over trace zero matrices in $\mathrm{M}_2(\mathcal{O})$", arXiv:2607.21171,
   https://arxiv.org/abs/2607.21171. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.End.Cyclic
public import Mathlib.Algebra.Lie.Classical
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.RingTheory.PrincipalIdealDomain
public import TauCeti.Algebra.Lie.Sl2.Basic

import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Algebra.CharP.Invertible
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic

/-!
# Core Definitions for Engel Maps on Trace-Zero $2 \times 2$ Matrices

This module introduces the paper-level definitions and foundational algebraic identities for
Engel word maps, their first-order derivative maps, regular semisimple and cyclic matrices over
local rings, and the quotient tower
$\mathcal{O}_\ell = \mathcal{O} / \mathfrak{m}^\ell$.

## Main declarations

- `Papers.arxiv_2607_21171.engelMap`: the $m$-th Engel map
  $e_m^{\mathcal{R}} \colon \mathrm{M}_n(\mathcal{R}) \times \mathrm{M}_n(\mathcal{R}) \to
  \mathrm{M}_n(\mathcal{R})$.
- `Papers.arxiv_2607_21171.slEngelMap`: the $(m+1)$-th Engel map restricted to
  $\mathfrak{sl}_n^\circ(\mathcal{R})$.
- `Papers.arxiv_2607_21171.engelDeriv`: the $m$-th derivative map $De_m$ at $(g_1, g_2)$,
  together with the first-order expansion `engelMap_add_sq_zero` and scalar-annihilation
  `engelDeriv_scalar`.
- `Papers.arxiv_2607_21171.IsRegularSemisimple`, `Papers.arxiv_2607_21171.IsCyclicMatrix`:
  regular semisimple and cyclic elements of $\mathrm{M}_n(\mathcal{A})$ over a local ring.
- `Papers.arxiv_2607_21171.modMaximalSl2`: the $\mathcal{O}_\ell$-module
  $\mathfrak{sl}_2(\mathcal{O}_\ell) = \{P \in \mathrm{M}_2(\mathcal{O}_\ell) \mid
  \mathrm{tr}(P) \in \mathfrak{m}_\ell\}$.
- `Papers.arxiv_2607_21171.levelRing`, `Papers.arxiv_2607_21171.levelProj`:
  the quotient rings $\mathcal{O}_j = \mathcal{O}/\mathfrak{m}^j$ and canonical transitions
  $\theta_j \colon \mathcal{O}_{j+1} \to \mathcal{O}_j$.

## Source correspondence

- Section 1 (`intro.tex`, `arXiv:2607.21171`):
  definitions of $e_m^{\mathcal{R}}$, $\mathcal{O}_\ell$, $\theta_\ell$.
- Section 2 (`Lie-Engel-maps.tex`, `arXiv:2607.21171`):
  - Definition (regular semisimple, lines 8–10): `IsRegularSemisimple`.
  - Definition (cyclic, lines 11–13): `IsCyclicMatrix`.
  - Equations , , : `engelDeriv`,
    `engelDeriv_one`, `engelDeriv_two`, `engelDeriv_succ`, `engelMap_add_sq_zero`.
  - Remark : `engelDeriv_scalar`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_21171

open Matrix Polynomial LieAlgebra.SpecialLinear

/-! ### Engel word maps -/

section EngelMap

variable {R : Type*} [CommRing R] {n : Type*} [Fintype n]

/-- The $m$-th Engel map $e_m^{\mathcal{R}}(X, Y)$ on $\mathrm{M}_n(\mathcal{R})$, defined
recursively by $e_0(X, Y) = X$ and $e_{m+1}(X, Y) = [e_m(X, Y), Y] = e_m(X, Y) Y - Y e_m(X, Y)$. -/
def engelMap : ℕ → Matrix n n R → Matrix n n R → Matrix n n R
  | 0, X, _ => X
  | m + 1, X, Y => engelMap m X Y * Y - Y * engelMap m X Y

@[simp]
theorem engelMap_zero (X Y : Matrix n n R) : engelMap 0 X Y = X := by
  rfl

@[simp]
theorem engelMap_succ (m : ℕ) (X Y : Matrix n n R) :
    engelMap (m + 1) X Y = engelMap m X Y * Y - Y * engelMap m X Y := by
  rfl

theorem engelMap_one (X Y : Matrix n n R) : engelMap 1 X Y = X * Y - Y * X := by
  rfl

/-- The $(m+1)$-th Engel map restricted to trace-zero matrices $\mathfrak{sl}_n^\circ(\mathcal{R})$,
landing in $\mathfrak{sl}_n^\circ(\mathcal{R})$. -/
def slEngelMap [DecidableEq n] (m : ℕ) (X Y : sl n R) : sl n R :=
  ⟨engelMap (m + 1) X.1 Y.1, by
    rw [engelMap_succ]
    change Matrix.trace (engelMap m X.1 Y.1 * Y.1 - Y.1 * engelMap m X.1 Y.1) = 0
    rw [Matrix.trace_sub, Matrix.trace_mul_comm]
    exact sub_self _⟩

@[simp]
theorem val_slEngelMap [DecidableEq n] (m : ℕ) (X Y : sl n R) :
    (slEngelMap m X Y : Matrix n n R) = engelMap (m + 1) X.1 Y.1 := by
  rfl

theorem trace_engelMap_succ (m : ℕ) (X Y : Matrix n n R) :
    Matrix.trace (engelMap (m + 1) X Y) = 0 := by
  rw [engelMap_succ, Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]

theorem engelMap_succ_mem_sl [DecidableEq n] (m : ℕ) (X Y : Matrix n n R) :
    engelMap (m + 1) X Y ∈ sl n R :=
  trace_engelMap_succ m X Y

theorem engelMap_add_left (m : ℕ) (X₁ X₂ Y : Matrix n n R) :
    engelMap m (X₁ + X₂) Y = engelMap m X₁ Y + engelMap m X₂ Y := by
  induction m with
  | zero => simp
  | succ m ih =>
    simp only [engelMap_succ, ih, add_mul, mul_add]
    abel

theorem engelMap_smul_left (m : ℕ) (c : R) (X Y : Matrix n n R) :
    engelMap m (c • X) Y = c • engelMap m X Y := by
  induction m with
  | zero => simp
  | succ m ih =>
    simp only [engelMap_succ, ih, Matrix.smul_mul, Matrix.mul_smul, smul_sub]

@[simp]
theorem engelMap_zero_left (m : ℕ) (Y : Matrix n n R) :
    engelMap m 0 Y = 0 := by
  induction m with
  | zero => simp
  | succ m ih => simp [engelMap_succ, ih]

theorem engelMap_zero_right (m : ℕ) (X : Matrix n n R) :
    engelMap (m + 1) X 0 = 0 := by
  simp [engelMap_succ]

theorem engelMap_add_scalar_left [DecidableEq n] (m : ℕ) (c : R) (X Y : Matrix n n R) :
    engelMap (m + 1) (X + c • (1 : Matrix n n R)) Y = engelMap (m + 1) X Y := by
  induction m with
  | zero =>
    simp only [engelMap_succ, engelMap_zero, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul,
      one_mul, mul_one]
    abel
  | succ m ih =>
    have h1 := engelMap_succ (m + 1) (X + c • (1 : Matrix n n R)) Y
    have h2 := engelMap_succ (m + 1) X Y
    rw [h1, h2, ih]

theorem engelMap_add_scalar_right [DecidableEq n] (m : ℕ) (c : R) (X Y : Matrix n n R) :
    engelMap (m + 1) X (Y + c • (1 : Matrix n n R)) = engelMap (m + 1) X Y := by
  induction m with
  | zero =>
    simp only [engelMap_succ, engelMap_zero, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul,
      one_mul, mul_one]
    abel
  | succ m ih =>
    have h1 := engelMap_succ (m + 1) X (Y + c • (1 : Matrix n n R))
    have h2 := engelMap_succ (m + 1) X Y
    rw [h1, h2, ih]
    simp only [mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, mul_one, one_mul]
    abel

theorem engelMap_scalar_left [DecidableEq n] (m : ℕ) (c : R) (Y : Matrix n n R) :
    engelMap (m + 1) (c • (1 : Matrix n n R)) Y = 0 := by
  have h := engelMap_add_scalar_left m c 0 Y
  simpa using h

theorem engelMap_scalar_right [DecidableEq n] (m : ℕ) (c : R) (X : Matrix n n R) :
    engelMap (m + 1) X (c • (1 : Matrix n n R)) = 0 := by
  have h := engelMap_add_scalar_right m c X 0
  rw [zero_add, engelMap_zero_right] at h
  exact h

theorem engelMap_map {S : Type*} [CommRing S] (f : R →+* S)
    (m : ℕ) (X Y : Matrix n n R) :
    (engelMap m X Y).map f = engelMap m (X.map f) (Y.map f) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [engelMap_succ, engelMap_succ]
    ext i j
    have h1 : (engelMap m X Y * Y).map f = (engelMap m X Y).map f * Y.map f := Matrix.map_mul
    have h2 : (Y * engelMap m X Y).map f = Y.map f * (engelMap m X Y).map f := Matrix.map_mul
    simp only [Matrix.map_apply, Matrix.sub_apply, map_sub]
    rw [← Matrix.map_apply (f := f), h1, ← Matrix.map_apply (f := f), h2, ih]

theorem engelMap_conj [DecidableEq n] (m : ℕ) (P : Matrix.GeneralLinearGroup n R)
    (X Y : Matrix n n R) :
    engelMap m (P.1 * X * (P⁻¹ : Matrix.GeneralLinearGroup n R).1)
      (P.1 * Y * (P⁻¹ : Matrix.GeneralLinearGroup n R).1) =
    P.1 * engelMap m X Y * (P⁻¹ : Matrix.GeneralLinearGroup n R).1 := by
  have hPinv : (P⁻¹ : Matrix.GeneralLinearGroup n R).1 * P.1 = 1 := by
    change (P⁻¹ * P : Matrix.GeneralLinearGroup n R).1 = 1
    simp
  induction m with
  | zero => simp
  | succ m ih =>
    rw [engelMap_succ, engelMap_succ, ih]
    have h1 :
        (P.1 * engelMap m X Y * (P⁻¹ : Matrix.GeneralLinearGroup n R).1) *
          (P.1 * Y * (P⁻¹ : Matrix.GeneralLinearGroup n R).1) =
        P.1 * (engelMap m X Y * Y) * (P⁻¹ : Matrix.GeneralLinearGroup n R).1 := by
      calc (P.1 * engelMap m X Y * (P⁻¹ : Matrix.GeneralLinearGroup n R).1) *
            (P.1 * Y * (P⁻¹ : Matrix.GeneralLinearGroup n R).1)
          = P.1 * engelMap m X Y * ((P⁻¹ : Matrix.GeneralLinearGroup n R).1 * P.1) *
            Y * (P⁻¹ : Matrix.GeneralLinearGroup n R).1 := by
              simp only [Matrix.mul_assoc]
        _ = P.1 * (engelMap m X Y * Y) * (P⁻¹ : Matrix.GeneralLinearGroup n R).1 := by
              rw [hPinv, Matrix.mul_one]
              simp only [Matrix.mul_assoc]
    have h2 :
        (P.1 * Y * (P⁻¹ : Matrix.GeneralLinearGroup n R).1) *
          (P.1 * engelMap m X Y * (P⁻¹ : Matrix.GeneralLinearGroup n R).1) =
        P.1 * (Y * engelMap m X Y) * (P⁻¹ : Matrix.GeneralLinearGroup n R).1 := by
      calc (P.1 * Y * (P⁻¹ : Matrix.GeneralLinearGroup n R).1) *
            (P.1 * engelMap m X Y * (P⁻¹ : Matrix.GeneralLinearGroup n R).1)
          = P.1 * Y * ((P⁻¹ : Matrix.GeneralLinearGroup n R).1 * P.1) *
            engelMap m X Y * (P⁻¹ : Matrix.GeneralLinearGroup n R).1 := by
              simp only [Matrix.mul_assoc]
        _ = P.1 * (Y * engelMap m X Y) * (P⁻¹ : Matrix.GeneralLinearGroup n R).1 := by
              rw [hPinv, Matrix.mul_one]
              simp only [Matrix.mul_assoc]
    rw [h1, h2, ← Matrix.sub_mul, ← Matrix.mul_sub]

end EngelMap

/-! ### Derivative map $De_m$ -/

section EngelDeriv

variable {R : Type*} [CommRing R] {n : Type*} [Fintype n]

/-- The $m$-th derivative map $De_m(X, Y)$ of the Engel map at $(g_1, g_2)$, defined recursively
by $De_0(X, Y) = X$ and $De_{m+1}(X, Y) = [De_m(X, Y), g_2] - [Y, e_m(g_1, g_2)]$. -/
def engelDeriv : ℕ → Matrix n n R → Matrix n n R → Matrix n n R → Matrix n n R → Matrix n n R
  | 0, _, _, X, _ => X
  | m + 1, g₁, g₂, X, Y =>
      engelMap 1 (engelDeriv m g₁ g₂ X Y) g₂ - engelMap 1 Y (engelMap m g₁ g₂)

@[simp]
theorem engelDeriv_zero (g₁ g₂ X Y : Matrix n n R) :
    engelDeriv 0 g₁ g₂ X Y = X := by
  rfl

@[simp]
theorem engelDeriv_succ (m : ℕ) (g₁ g₂ X Y : Matrix n n R) :
    engelDeriv (m + 1) g₁ g₂ X Y =
      engelMap 1 (engelDeriv m g₁ g₂ X Y) g₂ - engelMap 1 Y (engelMap m g₁ g₂) := by
  rfl

theorem engelDeriv_one (g₁ g₂ X Y : Matrix n n R) :
    engelDeriv 1 g₁ g₂ X Y = engelMap 1 X g₂ - engelMap 1 Y g₁ := by
  rfl

theorem engelDeriv_two (g₁ g₂ X Y : Matrix n n R) :
    engelDeriv 2 g₁ g₂ X Y =
      engelMap 1 (engelDeriv 1 g₁ g₂ X Y) g₂ - engelMap 1 Y (engelMap 1 g₁ g₂) := by
  rfl

theorem trace_engelDeriv_succ (m : ℕ) (g₁ g₂ X Y : Matrix n n R) :
    Matrix.trace (engelDeriv (m + 1) g₁ g₂ X Y) = 0 := by
  rw [engelDeriv_succ, Matrix.trace_sub, trace_engelMap_succ, trace_engelMap_succ, sub_self]

theorem engelDeriv_add (m : ℕ) (g₁ g₂ X₁ X₂ Y₁ Y₂ : Matrix n n R) :
    engelDeriv m g₁ g₂ (X₁ + X₂) (Y₁ + Y₂) =
      engelDeriv m g₁ g₂ X₁ Y₁ + engelDeriv m g₁ g₂ X₂ Y₂ := by
  induction m with
  | zero => simp
  | succ m ih =>
    simp only [engelDeriv_succ, ih, engelMap_add_left]
    abel

theorem engelDeriv_smul (m : ℕ) (g₁ g₂ : Matrix n n R) (c : R) (X Y : Matrix n n R) :
    engelDeriv m g₁ g₂ (c • X) (c • Y) = c • engelDeriv m g₁ g₂ X Y := by
  induction m with
  | zero => simp
  | succ m ih =>
    simp only [engelDeriv_succ, ih, engelMap_smul_left, smul_sub]

theorem engelDeriv_map {S : Type*} [CommRing S] (f : R →+* S)
    (m : ℕ) (g₁ g₂ X Y : Matrix n n R) :
    (engelDeriv m g₁ g₂ X Y).map f =
      engelDeriv m (g₁.map f) (g₂.map f) (X.map f) (Y.map f) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [engelDeriv_succ, engelDeriv_succ]
    ext i j
    simp only [Matrix.map_apply, Matrix.sub_apply, map_sub]
    rw [← Matrix.map_apply (f := f), ← Matrix.map_apply (f := f),
      engelMap_map, engelMap_map, ih, engelMap_map]

/-- First-order Taylor expansion of the Engel map for a square-zero scalar $\delta$:
$e_m(g_1 + \delta X, g_2 + \delta Y) = e_m(g_1, g_2) + \delta \cdot De_m(X, Y)$. -/
theorem engelMap_add_sq_zero {δ : R} (hδ : δ * δ = 0)
    (m : ℕ) (g₁ g₂ X Y : Matrix n n R) :
    engelMap m (g₁ + δ • X) (g₂ + δ • Y) =
      engelMap m g₁ g₂ + δ • engelDeriv m g₁ g₂ X Y := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [engelMap_succ, ih, engelDeriv_succ]
    set A := engelMap m g₁ g₂
    set D := engelDeriv m g₁ g₂ X Y
    have hmul : (A + δ • D) * (g₂ + δ • Y) =
        A * g₂ + δ • (A * Y + D * g₂) := by
      simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hδ, zero_smul,
        add_zero, smul_add]
      abel
    have hmul' : (g₂ + δ • Y) * (A + δ • D) =
        g₂ * A + δ • (g₂ * D + Y * A) := by
      simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hδ, zero_smul,
        add_zero, smul_add]
      abel
    rw [hmul, hmul', engelMap_succ, engelMap_one, engelMap_one]
    simp only [smul_sub, smul_add]
    abel

/-- Remark `scalarmatrixderivativemap`: if $X$ and $Y$ are scalar matrices, then
$De_{m+1}(X, Y) = 0$ at any $(g_1, g_2)$. -/
theorem engelDeriv_scalar [DecidableEq n] (m : ℕ) (g₁ g₂ : Matrix n n R) (c₁ c₂ : R) :
    engelDeriv (m + 1) g₁ g₂ (c₁ • (1 : Matrix n n R)) (c₂ • (1 : Matrix n n R)) = 0 := by
  induction m with
  | zero =>
    rw [engelDeriv_one, engelMap_scalar_left, engelMap_scalar_left, sub_self]
  | succ m ih =>
    rw [engelDeriv_succ, ih, engelMap_zero_left, engelMap_scalar_left, sub_self]

/-- The $R$-linear map $(X, Y) \mapsto De_{m+1}(X, Y)$ from
$\mathfrak{sl}_n^\circ(R) \times \mathfrak{sl}_n^\circ(R)$ to $\mathfrak{sl}_n^\circ(R)$. -/
def slEngelDerivLin [DecidableEq n] (m : ℕ) (g₁ g₂ : Matrix n n R) :
    sl n R × sl n R →ₗ[R] sl n R where
  toFun p := ⟨engelDeriv (m + 1) g₁ g₂ p.1.1 p.2.1, trace_engelDeriv_succ m g₁ g₂ p.1.1 p.2.1⟩
  map_add' p q := by
    ext : 1
    exact engelDeriv_add (m + 1) g₁ g₂ p.1.1 q.1.1 p.2.1 q.2.1
  map_smul' c p := by
    ext : 1
    exact engelDeriv_smul (m + 1) g₁ g₂ c p.1.1 p.2.1

@[simp]
theorem val_slEngelDerivLin [DecidableEq n] (m : ℕ) (g₁ g₂ : Matrix n n R)
    (p : sl n R × sl n R) :
    (slEngelDerivLin m g₁ g₂ p : Matrix n n R) = engelDeriv (m + 1) g₁ g₂ p.1.1 p.2.1 := by
  rfl

end EngelDeriv

/-! ### Regular semisimple and cyclic matrices -/

section RegularAndCyclic

variable {A : Type*} [CommRing A] [IsLocalRing A]

/-- An element $g \in \mathrm{M}_n(\mathcal{A})$ over a local ring $\mathcal{A}$ with residue
field $k$ is regular semisimple if the characteristic polynomial of its reduction
$\bar g \in \mathrm{M}_n(k)$ has distinct roots in $\bar k$, i.e., is separable over $k$. -/
def IsRegularSemisimple {n : Type*} [Fintype n] [DecidableEq n] (g : Matrix n n A) : Prop :=
  (g.map (IsLocalRing.residue A)).charpoly.Separable

theorem isRegularSemisimple_def {n : Type*} [Fintype n] [DecidableEq n] (g : Matrix n n A) :
    IsRegularSemisimple g ↔ (g.map (IsLocalRing.residue A)).charpoly.Separable := by
  rfl

/-- Over a field $k$, a matrix $g \in \mathrm{M}_n(k)$ is regular semisimple iff its
characteristic polynomial is separable (equivalently, has distinct roots in $\bar k$). -/
def IsRegularSemisimpleField {k : Type*} [Field k] {n : Type*} [Fintype n] [DecidableEq n]
    (g : Matrix n n k) : Prop :=
  g.charpoly.Separable

theorem isRegularSemisimpleField_def {k : Type*} [Field k] {n : Type*} [Fintype n] [DecidableEq n]
    (g : Matrix n n k) : IsRegularSemisimpleField g ↔ g.charpoly.Separable := by
  rfl

theorem isRegularSemisimple_iff_field {k : Type*} [Field k] {n : Type*} [Fintype n] [DecidableEq n]
    (g : Matrix n n k) : IsRegularSemisimple g ↔ IsRegularSemisimpleField g := by
  rw [isRegularSemisimple_def, isRegularSemisimpleField_def]
  have hchar : (g.map (IsLocalRing.residue k)).charpoly =
      g.charpoly.map (IsLocalRing.residue k) :=
    Matrix.charpoly_map g (IsLocalRing.residue k)
  rw [hchar]
  exact Polynomial.separable_map (IsLocalRing.residue k)

/-- An element $g \in \mathrm{M}_n(\mathcal{A})$ over a local ring $\mathcal{A}$ with residue
field $k$ is cyclic if $k^n$ is a cyclic $k[t]$-module under the action of $\bar g$. -/
def IsCyclicMatrix {n : Type*} [Fintype n] [DecidableEq n] (g : Matrix n n A) : Prop :=
  Module.End.IsCyclicEnd (Matrix.toLin' (g.map (IsLocalRing.residue A)))

theorem isCyclicMatrix_def {n : Type*} [Fintype n] [DecidableEq n] (g : Matrix n n A) :
    IsCyclicMatrix g ↔
      Module.End.IsCyclicEnd (Matrix.toLin' (g.map (IsLocalRing.residue A))) := by
  rfl

/-- Over a field $k$, a matrix $g \in \mathrm{M}_n(k)$ is cyclic iff $k^n$ is a cyclic
$k[t]$-module under the action of $g$. -/
def IsCyclicMatrixField {k : Type*} [Field k] {n : Type*} [Fintype n] [DecidableEq n]
    (g : Matrix n n k) : Prop :=
  Module.End.IsCyclicEnd (Matrix.toLin' g)

theorem isCyclicMatrixField_def {k : Type*} [Field k] {n : Type*} [Fintype n] [DecidableEq n]
    (g : Matrix n n k) : IsCyclicMatrixField g ↔ Module.End.IsCyclicEnd (Matrix.toLin' g) := by
  rfl

/-- For a $2 \times 2$ matrix $g \in \mathrm{M}_2(R)$, its characteristic polynomial is
$X^2 - \mathrm{tr}(g) X + \det(g)$. -/
theorem charpoly_fin_two {R : Type*} [CommRing R] (g : Matrix (Fin 2) (Fin 2) R) :
    g.charpoly = X ^ 2 - C (Matrix.trace g) * X + C g.det := by
  rw [Matrix.charpoly, Matrix.charmatrix, Matrix.det_fin_two]
  simp only [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply,
    RingHom.mapMatrix_apply, Matrix.map_apply, ite_true, zero_ne_one, ite_false, one_ne_zero,
    zero_sub, Matrix.trace, Matrix.diag, Fin.sum_univ_two, Matrix.det_fin_two, map_add, map_sub,
    map_mul]
  ring

/-- A $2 \times 2$ matrix over a field of characteristic $\neq 2$ is regular semisimple iff its
discriminant $\mathrm{tr}(g)^2 - 4 \det(g)$ is nonzero. -/
theorem isRegularSemisimpleField_fin_two_iff {k : Type*} [Field k] [NeZero (2 : k)]
    (g : Matrix (Fin 2) (Fin 2) k) :
    IsRegularSemisimpleField g ↔ Matrix.trace g ^ 2 - 4 * g.det ≠ 0 := by
  rw [isRegularSemisimpleField_def, charpoly_fin_two]
  have h2 : (2 : k) ≠ 0 := NeZero.ne 2
  set t := Matrix.trace g
  set d := g.det
  set p : k[X] := X ^ 2 - C t * X + C d
  have hp_deriv : Polynomial.derivative p = C 2 * X - C t := by
    simp only [p, map_add, map_sub, Polynomial.derivative_X_pow, Polynomial.derivative_C,
      add_zero]
    simp only [Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul,
      Polynomial.derivative_X, mul_one, zero_add]
    norm_num
  constructor
  · intro hsep hdisc
    have hroot : p = (X - C (t * (2 : k)⁻¹)) ^ 2 := by
      have hd : d = t ^ 2 * (2 : k)⁻¹ ^ 2 := by
        have h4 : (4 : k) * d = t ^ 2 := (sub_eq_zero.mp hdisc).symm
        field_simp [h2]
        linear_combination h4
      have h2C : (2 : k[X]) * C (2 : k)⁻¹ = 1 := by
        rw [show (2 : k[X]) = C (2 : k) from (map_ofNat C 2).symm, ← map_mul, mul_inv_cancel₀ h2,
          map_one]
      calc p = X ^ 2 - C t * X + C d := rfl
        _ = X ^ 2 - C t * X + C (t ^ 2 * (2 : k)⁻¹ ^ 2) := by rw [hd]
        _ = X ^ 2 - C t * ((2 : k[X]) * C (2 : k)⁻¹) * X +
            (C t * C (2 : k)⁻¹) ^ 2 := by
              rw [h2C, mul_one, map_mul, map_pow, map_pow, mul_pow]
        _ = (X - C (t * (2 : k)⁻¹)) ^ 2 := by
              rw [map_mul]
              ring
    rw [hroot] at hsep
    have hns : ¬ IsUnit (X - C (t * (2 : k)⁻¹)) := by
      intro hu
      have hdeg0 := Polynomial.natDegree_eq_zero_of_isUnit hu
      rw [Polynomial.natDegree_X_sub_C] at hdeg0
      omega
    exact hns (hsep.squarefree (X - C (t * (2 : k)⁻¹)) (by rw [sq]))
  · intro hdisc
    rw [Polynomial.separable_def, hp_deriv]
    set Δ := t ^ 2 - 4 * d
    have hinv : Δ * Δ⁻¹ = 1 := mul_inv_cancel₀ hdisc
    refine ⟨C (-(4 : k) * Δ⁻¹), C ((2 : k) * Δ⁻¹) * X - C (t * Δ⁻¹), ?_⟩
    have hC4 : C (-(4 : k) * Δ⁻¹) * p +
        (C ((2 : k) * Δ⁻¹) * X - C (t * Δ⁻¹)) * (C 2 * X - C t) = C (Δ * Δ⁻¹) := by
      simp only [p, Δ, map_mul, map_sub, map_neg, map_pow, map_ofNat]
      ring
    rw [hC4, hinv, map_one]

/-- A $2 \times 2$ matrix over a field is cyclic iff it is not a scalar matrix. -/
theorem isCyclicMatrixField_fin_two_iff_not_scalar {k : Type*} [Field k]
    (g : Matrix (Fin 2) (Fin 2) k) :
    IsCyclicMatrixField g ↔ ∀ c : k, g ≠ c • (1 : Matrix (Fin 2) (Fin 2) k) := by
  rw [isCyclicMatrixField_def, Module.End.isCyclicEnd_iff_minpoly_eq_charpoly]
  have hchar : (Matrix.toLin' g).charpoly = g.charpoly := Matrix.charpoly_toLin' g
  have hdeg_char : (Matrix.toLin' g).charpoly.natDegree = 2 := by
    rw [hchar, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hdvd : minpoly k (Matrix.toLin' g) ∣ (Matrix.toLin' g).charpoly :=
    LinearMap.minpoly_dvd_charpoly _
  have hmon_m : (minpoly k (Matrix.toLin' g)).Monic :=
    minpoly.monic (LinearMap.isIntegral (Matrix.toLin' g))
  have hmon_c : (Matrix.toLin' g).charpoly.Monic := LinearMap.charpoly_monic _
  have hpos : 0 < (minpoly k (Matrix.toLin' g)).natDegree :=
    minpoly.natDegree_pos (LinearMap.isIntegral (Matrix.toLin' g))
  have hle : (minpoly k (Matrix.toLin' g)).natDegree ≤ 2 := by
    have hle' := Polynomial.natDegree_le_of_dvd hdvd hmon_c.ne_zero
    omega
  constructor
  · intro heq c hgc
    have hdeg1 : (minpoly k (Matrix.toLin' g)).natDegree ≤ 1 := by
      have haev : Polynomial.aeval (Matrix.toLin' g) (X - C c) = 0 := by
        simp only [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one]
        ext v i
        simp [hgc]
      have hd : minpoly k (Matrix.toLin' g) ∣ X - C c := minpoly.dvd k _ haev
      exact le_trans (Polynomial.natDegree_le_of_dvd hd (Polynomial.X_sub_C_ne_zero c)) (by simp)
    rw [heq, hdeg_char] at hdeg1
    omega
  · intro hns
    by_contra hne
    have hlt : (minpoly k (Matrix.toLin' g)).natDegree < 2 := by
      rcases lt_or_eq_of_le hle with h | h
      · exact h
      · exfalso
        have heq : minpoly k (Matrix.toLin' g) = (Matrix.toLin' g).charpoly := by
          obtain ⟨q, hq⟩ := hdvd
          have hq_ne : q ≠ 0 := fun hq0 => hmon_c.ne_zero (by simp [hq, hq0])
          have hq_deg : q.natDegree = 0 := by
            have := Polynomial.natDegree_mul hmon_m.ne_zero hq_ne
            rw [← hq, hdeg_char, h] at this
            omega
          have hq_mon : q.Monic := hmon_m.of_mul_monic_left (hq ▸ hmon_c)
          have hq1 : q = 1 := Polynomial.eq_one_of_monic_natDegree_zero hq_mon hq_deg
          simpa [hq1] using hq.symm
        exact hne heq
    have hdeg1 : (minpoly k (Matrix.toLin' g)).natDegree = 1 := by omega
    set c := -((minpoly k (Matrix.toLin' g)).coeff 0)
    have hmin_eq : minpoly k (Matrix.toLin' g) = X - C c := by
      ext d
      match d with
      | 0 => simp [c]
      | 1 =>
        have hlc : (minpoly k (Matrix.toLin' g)).coeff 1 = 1 := by
          rw [← hdeg1]
          exact hmon_m.leadingCoeff
        simp [hlc]
      | d + 2 =>
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
        simp [Polynomial.coeff_X]
    have haev := minpoly.aeval k (Matrix.toLin' g)
    rw [hmin_eq, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
      Algebra.algebraMap_eq_smul_one, sub_eq_zero] at haev
    apply hns c
    ext i j
    have hv := LinearMap.congr_fun haev (Pi.single (M := fun _ => k) j 1)
    have hvi := congr_fun hv i
    change (g *ᵥ Pi.single (M := fun _ => k) j 1) i = c * Pi.single (M := fun _ => k) j 1 i at hvi
    rw [Matrix.mulVec_single] at hvi
    simp only [Pi.smul_apply, MulOpposite.op_one, one_smul, Matrix.col_apply,
      Pi.single_apply] at hvi
    simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    rw [hvi]
    split_ifs <;> simp

/-- Over a field $k$ of characteristic $\neq 2$, any nonzero element of $\mathfrak{sl}_2(k)$
is cyclic. -/
theorem isCyclicMatrixField_of_sl_ne_zero {k : Type*} [Field k] [NeZero (2 : k)]
    {g : sl (Fin 2) k} (hg : g ≠ 0) : IsCyclicMatrixField g.1 := by
  rw [isCyclicMatrixField_fin_two_iff_not_scalar]
  intro c hgc
  have htr : Matrix.trace g.1 = 0 := g.2
  rw [hgc, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin] at htr
  have hc : c = 0 := by
    have hmul : (2 : k) * c = 0 := by simpa [nsmul_eq_mul, mul_comm] using htr
    exact (mul_eq_zero.mp hmul).resolve_left (NeZero.ne 2)
  apply hg
  ext : 1
  simp [hgc, hc]

/-- Over a field $k$ of characteristic $\neq 2$, any regular semisimple element of
$\mathrm{M}_2(k)$ is cyclic. -/
theorem isCyclicMatrixField_of_isRegularSemisimple {k : Type*} [Field k] [NeZero (2 : k)]
    {g : Matrix (Fin 2) (Fin 2) k} (hg : IsRegularSemisimpleField g) :
    IsCyclicMatrixField g := by
  rw [isCyclicMatrixField_fin_two_iff_not_scalar]
  intro c hgc
  rw [isRegularSemisimpleField_fin_two_iff] at hg
  apply hg
  rw [hgc, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, Matrix.det_smul,
    Matrix.det_one, Fintype.card_fin]
  simp only [smul_eq_mul, mul_one, Nat.cast_ofNat]
  ring

theorem isRegularSemisimpleField_conj {k : Type*} [Field k] {n : Type*} [Fintype n]
    [DecidableEq n] (P : Matrix.GeneralLinearGroup n k) (g : Matrix n n k) :
    IsRegularSemisimpleField (P.1 * g * (P⁻¹ : Matrix.GeneralLinearGroup n k).1) ↔
      IsRegularSemisimpleField g := by
  rw [isRegularSemisimpleField_def, isRegularSemisimpleField_def]
  have hchar : (P.1 * g * (P⁻¹ : Matrix.GeneralLinearGroup n k).1).charpoly = g.charpoly := by
    have hinv : (P⁻¹ : Matrix.GeneralLinearGroup n k).1 * P.1 = 1 := by
      change (P⁻¹ * P : Matrix.GeneralLinearGroup n k).1 = 1
      simp
    rw [Matrix.charpoly_mul_comm]
    have hmul : (P⁻¹ : Matrix.GeneralLinearGroup n k).1 * (P.1 * g) = g := by
      rw [← Matrix.mul_assoc, hinv, Matrix.one_mul]
    rw [hmul]
  rw [hchar]

/-- Over any commutative ring $R$, an element $g \in \mathfrak{sl}_2^\circ(R)$ satisfies
$g^2 = -\det(g) I$. -/
theorem sl_sq_eq_neg_det_smul_one {R : Type*} [CommRing R] (g : sl (Fin 2) R) :
    g.1 * g.1 = (-g.1.det) • (1 : Matrix (Fin 2) (Fin 2) R) := by
  have hch := Matrix.aeval_self_charpoly g.1
  rw [charpoly_fin_two, show Matrix.trace g.1 = 0 from g.2] at hch
  simp only [map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C, map_zero, zero_mul,
    sub_zero, Algebra.algebraMap_eq_smul_one, sq] at hch
  have hneg := eq_neg_of_add_eq_zero_left hch
  simpa [neg_smul] using hneg

theorem isRegularSemisimpleField_sl_iff_det_ne_zero {k : Type*} [Field k] [NeZero (2 : k)]
    (g : sl (Fin 2) k) : IsRegularSemisimpleField g.1 ↔ g.1.det ≠ 0 := by
  rw [isRegularSemisimpleField_fin_two_iff, show Matrix.trace g.1 = 0 from g.2]
  have h4 : (4 : k) ≠ 0 := by
    have h2 : (2 : k) ≠ 0 := NeZero.ne 2
    have h4eq : (4 : k) = 2 * 2 := by norm_num
    rw [h4eq]
    exact mul_ne_zero h2 h2
  simp [h4]

end RegularAndCyclic

/-! ### Quotient rings $\mathcal{O}_j$ and $\mathfrak{sl}_2(\mathcal{O}_j)$ -/

section LevelTower

variable (O : Type*) [CommRing O] [IsLocalRing O]

/-- The $j$-th level quotient ring $\mathcal{O}_j = \mathcal{O} / \mathfrak{m}^j$. -/
abbrev levelRing (j : ℕ) : Type _ :=
  O ⧸ (IsLocalRing.maximalIdeal O ^ j)

/-- The canonical projection $\mathcal{O} \to \mathcal{O}_j$. -/
def levelMk (j : ℕ) : O →+* levelRing O j :=
  Ideal.Quotient.mk (IsLocalRing.maximalIdeal O ^ j)

theorem levelMk_eq (j : ℕ) : levelMk O j = Ideal.Quotient.mk (IsLocalRing.maximalIdeal O ^ j) := by
  rfl

/-- The canonical transition homomorphism $\theta_j \colon \mathcal{O}_{j+1} \to \mathcal{O}_j$. -/
def levelProj (j : ℕ) : levelRing O (j + 1) →+* levelRing O j :=
  Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.le_succ j))

@[simp]
theorem levelProj_comp_levelMk (j : ℕ) (x : O) :
    levelProj O j (levelMk O (j + 1) x) = levelMk O j x := by
  rfl

theorem levelProj_surjective (j : ℕ) : Function.Surjective (levelProj O j) :=
  Ideal.Quotient.factor_surjective _

/-- The reduction homomorphism $\mathcal{O}_j \to k = \mathcal{O}/\mathfrak{m}$ for $j \ge 1$. -/
def levelToResidue (j : ℕ) (hj : 1 ≤ j) : levelRing O j →+* IsLocalRing.ResidueField O :=
  Ideal.Quotient.factor (by
    have hle : IsLocalRing.maximalIdeal O ^ j ≤ IsLocalRing.maximalIdeal O ^ 1 :=
      Ideal.pow_le_pow_right hj
    simpa only [pow_one] using hle)

@[simp]
theorem levelToResidue_comp_levelMk (j : ℕ) (hj : 1 ≤ j) (x : O) :
    levelToResidue O j hj (levelMk O j x) = IsLocalRing.residue O x := by
  rfl

theorem levelToResidue_comp_levelProj (j : ℕ) (hj : 1 ≤ j) (x : levelRing O (j + 1)) :
    levelToResidue O j hj (levelProj O j x) =
      levelToResidue O (j + 1) (Nat.le_succ_of_le hj) x := by
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  change levelToResidue O j hj (levelProj O j (levelMk O (j + 1) y)) =
    levelToResidue O (j + 1) (Nat.le_succ_of_le hj) (levelMk O (j + 1) y)
  rw [levelProj_comp_levelMk, levelToResidue_comp_levelMk, levelToResidue_comp_levelMk]

/-- The $\mathcal{O}_j$-module $\mathfrak{sl}_2(\mathcal{O}_j) =
\{P \in \mathrm{M}_2(\mathcal{O}_j) \mid \mathrm{tr}(P) \in \mathfrak{m}_j\}$
of matrices whose trace vanishes modulo the maximal ideal. -/
def modMaximalSl2 (A : Type*) [CommRing A] [IsLocalRing A] :
    Submodule A (Matrix (Fin 2) (Fin 2) A) where
  carrier := {P : Matrix (Fin 2) (Fin 2) A | Matrix.trace P ∈ IsLocalRing.maximalIdeal A}
  add_mem' {P Q} hP hQ := by
    change Matrix.trace (P + Q) ∈ IsLocalRing.maximalIdeal A
    rw [Matrix.trace_add]
    exact Ideal.add_mem _ hP hQ
  zero_mem' := by
    change Matrix.trace (0 : Matrix (Fin 2) (Fin 2) A) ∈ IsLocalRing.maximalIdeal A
    rw [Matrix.trace_zero]
    exact Ideal.zero_mem _
  smul_mem' c {P} hP := by
    change Matrix.trace (c • P) ∈ IsLocalRing.maximalIdeal A
    rw [Matrix.trace_smul]
    exact Ideal.mul_mem_left _ c hP

@[simp]
theorem mem_modMaximalSl2_iff {A : Type*} [CommRing A] [IsLocalRing A]
    (P : Matrix (Fin 2) (Fin 2) A) :
    P ∈ modMaximalSl2 A ↔ Matrix.trace P ∈ IsLocalRing.maximalIdeal A := by
  rfl

theorem isUnit_two_of_residue_char_ne_two {A : Type*} [CommRing A] [IsLocalRing A]
    [NeZero (2 : IsLocalRing.ResidueField A)] : IsUnit (2 : A) := by
  rw [← IsLocalRing.notMem_maximalIdeal]
  intro hmem
  have hzero : IsLocalRing.residue A 2 = 0 :=
    (IsLocalRing.residue_eq_zero_iff 2).mpr hmem
  rw [map_ofNat] at hzero
  exact NeZero.ne (2 : IsLocalRing.ResidueField A) hzero

/-- Every $2 \times 2$ matrix over a local ring with residue characteristic $\neq 2$ splits
uniquely into a scalar matrix and a trace-zero matrix. -/
theorem split_scalar_add_sl {A : Type*} [CommRing A] [IsLocalRing A]
    [NeZero (2 : IsLocalRing.ResidueField A)] (g : Matrix (Fin 2) (Fin 2) A) :
    ∃ (c : A) (β : sl (Fin 2) A), g = c • (1 : Matrix (Fin 2) (Fin 2) A) + β.1 := by
  obtain ⟨u, hu⟩ := isUnit_two_of_residue_char_ne_two (A := A)
  have h2u : (2 : A) * (u⁻¹ : Aˣ) = 1 := by
    rw [← hu]
    exact u.mul_inv
  let c : A := (u⁻¹ : Aˣ) * Matrix.trace g
  let βm : Matrix (Fin 2) (Fin 2) A := g - c • (1 : Matrix (Fin 2) (Fin 2) A)
  have hβ : Matrix.trace βm = 0 := by
    simp only [βm, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
      Nat.cast_ofNat, smul_eq_mul, c]
    have hmul : (2 : A) * ((u⁻¹ : Aˣ) * Matrix.trace g) = Matrix.trace g := by
      rw [← mul_assoc, h2u, one_mul]
    rw [mul_comm _ (2 : A), hmul, sub_self]
  exact ⟨c, ⟨βm, hβ⟩, by simp [βm]⟩

/-- The quotient ring $\mathcal{O}_j = \mathcal{O} / \mathfrak{m}^j$ is a local ring for
$j \ge 1$. -/
theorem isLocalRing_levelRing {j : ℕ} (hj : 1 ≤ j) : IsLocalRing (levelRing O j) := by
  have hne_top : IsLocalRing.maximalIdeal O ^ j ≠ ⊤ := by
    intro htop
    have hle : IsLocalRing.maximalIdeal O ^ j ≤ IsLocalRing.maximalIdeal O ^ 1 :=
      Ideal.pow_le_pow_right hj
    rw [pow_one, htop] at hle
    exact (IsLocalRing.maximalIdeal.isMaximal O).ne_top (top_le_iff.mp hle)
  have : Nontrivial (levelRing O j) := Ideal.Quotient.nontrivial_iff.mpr hne_top
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun x => ?_
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  rcases IsLocalRing.isUnit_or_isUnit_one_sub_self a with ha | ha
  · exact Or.inl (ha.map (Ideal.Quotient.mk (IsLocalRing.maximalIdeal O ^ j)))
  · exact Or.inr (by
      simpa [map_sub, map_one] using ha.map (Ideal.Quotient.mk (IsLocalRing.maximalIdeal O ^ j)))

theorem maximalIdeal_levelRing_eq {j : ℕ} (hj : 1 ≤ j) :
    let _ : IsLocalRing (levelRing O j) := isLocalRing_levelRing O hj
    IsLocalRing.maximalIdeal (levelRing O j) =
      (IsLocalRing.maximalIdeal O).map (levelMk O j) := by
  let _ : IsLocalRing (levelRing O j) := isLocalRing_levelRing O hj
  ext x
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, levelMk_eq]
  constructor
  · intro hnu
    have hanu : ¬ IsUnit a :=
      fun hu => hnu (hu.map (Ideal.Quotient.mk (IsLocalRing.maximalIdeal O ^ j)))
    exact Ideal.mem_map_of_mem _ ((IsLocalRing.mem_maximalIdeal a).mpr hanu)
  · intro hmem hu
    have hmem' : ∃ b ∈ IsLocalRing.maximalIdeal O,
        Ideal.Quotient.mk (IsLocalRing.maximalIdeal O ^ j) b =
          Ideal.Quotient.mk (IsLocalRing.maximalIdeal O ^ j) a :=
      (Ideal.mem_map_iff_of_surjective
        (Ideal.Quotient.mk (IsLocalRing.maximalIdeal O ^ j))
        Ideal.Quotient.mk_surjective).mp hmem
    obtain ⟨b, hb, hba⟩ := hmem'
    have hsub : b - a ∈ IsLocalRing.maximalIdeal O ^ j := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
      exact hba
    have ha_mem : a ∈ IsLocalRing.maximalIdeal O := by
      have hle : IsLocalRing.maximalIdeal O ^ j ≤ IsLocalRing.maximalIdeal O ^ 1 :=
        Ideal.pow_le_pow_right hj
      rw [pow_one] at hle
      have hba' : b - a ∈ IsLocalRing.maximalIdeal O := hle hsub
      simpa using Ideal.sub_mem _ hb hba'
    have hres_zero : levelToResidue O j hj (levelMk O j a) = 0 := by
      rw [levelToResidue_comp_levelMk]
      exact (IsLocalRing.residue_eq_zero_iff a).mpr ha_mem
    have hres_unit : IsUnit (levelToResidue O j hj (levelMk O j a)) := hu.map _
    rw [hres_zero] at hres_unit
    exact not_isUnit_zero hres_unit

/-- In a local principal ideal ring, the maximal ideal is generated by a single element $\pi$. -/
theorem exists_generator_maximalIdeal [IsPrincipalIdealRing O] :
    ∃ π : O, IsLocalRing.maximalIdeal O = Ideal.span {π} :=
  ⟨Submodule.IsPrincipal.generator (IsLocalRing.maximalIdeal O),
    (Submodule.IsPrincipal.span_singleton_generator (IsLocalRing.maximalIdeal O)).symm⟩

end LevelTower

end Papers.arxiv_2607_21171
