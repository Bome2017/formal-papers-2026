module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gleb Koshevoy, Vadim Schechtman, Alexander
   Varchenko, "Quaternities, correspondences, and tetrahedron equations (Summa tetralogiae)",
   arXiv:2601.18039, https://arxiv.org/abs/2601.18039. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.FlagVarieties.CompleteFlag
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.RingTheory.Polynomial.DegreeLT
public import Papers.arxiv_2601_18039.Combinatorics
public import Papers.arxiv_2601_18039.MatrixEmbed
public import Papers.arxiv_2601_18039.Quaternity

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

/-!
# Berenstein--Zelevinsky Transitions and Admissible Flags

This module formalizes Section 2 of the paper: admissible flags in $K[x]_{\le r}$ (`PolyDegLE`),
existence and uniqueness of $c$-normalized and distinguished bases, identification of the space $U$
of normalized polynomial collections with the upper Borel subgroup `TauCeti.upperTriangularGroup`,
the Berenstein--Zelevinsky transitions $A_i(a)$, and their braid relations over arbitrary fields of
characteristic zero and commutative rings, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2601_18039.PolyDegLE`, `PolyDegLE.taylorCoeff`, `vanishingOrderSubmodule`,
  `IsAdmissibleFlag`, `isAdmissibleFlag_iff_disjoint_vanishingOrder`: polynomial space
  $K[x]_{\le r}$ and admissible flags $U \subset \mathrm{Fl}_r$.
* `Papers.arxiv_2601_18039.IsFlagNormalizedBasis`, `existsUnique_flagNormalizedBasis`,
  `IsDistinguishedBasis`, `existsUnique_distinguishedBasis`: existence and uniqueness of
  $c$-normalized and distinguished bases of admissible flags.
* `Papers.arxiv_2601_18039.IsNormalizedCollection`, `NormalizedCollectionSet`,
  `taylorMatrix`, `normalizedCollectionEquivUpperBorel`: identification of normalized polynomial
  collections with the upper Borel subgroup `TauCeti.upperTriangularGroup`.
* `Papers.arxiv_2601_18039.bzMat`, `bzMatGL`, `bzOp`, `bzOpVec`,
  `bzOpVec_mem_normalizedCollectionSet`, `bz_braid_relation`, `bz_braid_relation_vec`:
  Berenstein--Zelevinsky transitions $A_i(a)$ and their braid relation.

## Source correspondence

* Section 2.1--2.2 (`bz-wronskians6.tex:503-556`): `PolyDegLE`, `IsAdmissibleFlag`,
  `existsUnique_distinguishedBasis`, `existsUnique_flagNormalizedBasis`.
* Section 2.3--2.4 (`bz-wronskians6.tex:557-612`): `IsNormalizedCollection`,
  `normalizedCollectionEquivUpperBorel`, `bzOp`, `bzOpVec`, `bz_braid_relation`.

## Formalization Notes

* Section 2.2 (`bz-wronskians6.tex:555`) prints $u_{r+1} = c_r x^r / r!$; the intended scalar is
  $c_{r+1}$ (formalized in `IsFlagNormalizedBasis.apply_last`).
-/

@[expose] public section

namespace Papers.arxiv_2601_18039

open Matrix Polynomial TauCeti

/-! ### 1. Polynomial Space, Taylor Coefficients, and Matrix-Vector Action -/

section PolySpace

/-- The $(r + 1)$-dimensional vector space $K[x]_{\le r}$ of polynomials of degree at most $r$. -/
abbrev PolyDegLE (K : Type*) [Semiring K] (r : ℕ) : Type _ :=
  Polynomial.degreeLT K (r + 1)

/-- The vector space `PolyDegLE K r` has dimension `r + 1` over a field `K`. -/
theorem PolyDegLE.finrank (K : Type*) [Field K] (r : ℕ) :
    Module.finrank K (PolyDegLE K r) = r + 1 := by
  rw [Module.finrank_eq_card_basis (Polynomial.degreeLT.basis K (r + 1)), Fintype.card_fin]

/-- The $k$-th Taylor coefficient $p^{(k)}(0)$ of a polynomial $p \in K[x]_{\le r}$ at $0$. -/
noncomputable def PolyDegLE.taylorCoeff {K : Type*} [CommRing K] {r : ℕ}
    (p : PolyDegLE K r) (k : ℕ) : K :=
  (Polynomial.derivative^[k] (p : K[X])).eval 0

/-- Definitional formula for `PolyDegLE.taylorCoeff`. -/
theorem PolyDegLE.taylorCoeff_def {K : Type*} [CommRing K] {r : ℕ}
    (p : PolyDegLE K r) (k : ℕ) :
    p.taylorCoeff k = (Polynomial.derivative^[k] (p : K[X])).eval 0 :=
  rfl

/-- The $k$-th Taylor coefficient at $0$ equals `k !` times the $k$-th polynomial coefficient. -/
theorem PolyDegLE.taylorCoeff_eq_coeff_mul_factorial {K : Type*} [CommRing K] {r : ℕ}
    (p : PolyDegLE K r) (k : ℕ) :
    p.taylorCoeff k = (p : K[X]).coeff k * (k.factorial : K) := by
  rw [PolyDegLE.taylorCoeff_def, ← Polynomial.coeff_zero_eq_eval_zero,
    Polynomial.coeff_iterate_derivative, zero_add, Nat.descFactorial_self, nsmul_eq_mul, mul_comm]

/-- The $k$-th Taylor coefficient of $0$ vanishes. -/
@[simp]
theorem PolyDegLE.taylorCoeff_zero {K : Type*} [CommRing K] {r : ℕ} (k : ℕ) :
    (0 : PolyDegLE K r).taylorCoeff k = 0 := by
  simp [PolyDegLE.taylorCoeff_eq_coeff_mul_factorial]

/-- `PolyDegLE.taylorCoeff` is additive. -/
@[simp]
theorem PolyDegLE.taylorCoeff_add {K : Type*} [CommRing K] {r : ℕ}
    (p q : PolyDegLE K r) (k : ℕ) :
    (p + q).taylorCoeff k = p.taylorCoeff k + q.taylorCoeff k := by
  simp [PolyDegLE.taylorCoeff_eq_coeff_mul_factorial, add_mul]

/-- `PolyDegLE.taylorCoeff` respects negation. -/
@[simp]
theorem PolyDegLE.taylorCoeff_neg {K : Type*} [CommRing K] {r : ℕ}
    (p : PolyDegLE K r) (k : ℕ) :
    (-p).taylorCoeff k = -p.taylorCoeff k := by
  simp [PolyDegLE.taylorCoeff_eq_coeff_mul_factorial]

/-- `PolyDegLE.taylorCoeff` respects subtraction. -/
@[simp]
theorem PolyDegLE.taylorCoeff_sub {K : Type*} [CommRing K] {r : ℕ}
    (p q : PolyDegLE K r) (k : ℕ) :
    (p - q).taylorCoeff k = p.taylorCoeff k - q.taylorCoeff k := by
  simp [PolyDegLE.taylorCoeff_eq_coeff_mul_factorial, sub_mul]

/-- `PolyDegLE.taylorCoeff` respects scalar multiplication. -/
@[simp]
theorem PolyDegLE.taylorCoeff_smul {K : Type*} [CommRing K] {r : ℕ}
    (a : K) (p : PolyDegLE K r) (k : ℕ) :
    (a • p).taylorCoeff k = a * p.taylorCoeff k := by
  simp [PolyDegLE.taylorCoeff_eq_coeff_mul_factorial, mul_assoc]

/-- `PolyDegLE.taylorCoeff` distributes over finite sums. -/
theorem PolyDegLE.taylorCoeff_sum {K ι : Type*} [CommRing K] {r : ℕ}
    (s : Finset ι) (f : ι → PolyDegLE K r) (k : ℕ) :
    (∑ i ∈ s, f i).taylorCoeff k = ∑ i ∈ s, (f i).taylorCoeff k := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => simp [Finset.sum_cons, ih]

/-- Over a characteristic-zero field, the $k$-th Taylor coefficient vanishes iff the $k$-th
polynomial coefficient vanishes. -/
theorem PolyDegLE.taylorCoeff_eq_zero_iff {K : Type*} [Field K] [CharZero K] {r : ℕ}
    (p : PolyDegLE K r) (k : ℕ) :
    p.taylorCoeff k = 0 ↔ (p : K[X]).coeff k = 0 := by
  rw [PolyDegLE.taylorCoeff_eq_coeff_mul_factorial, mul_eq_zero]
  have hfac : (k.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  simp [hfac]

/-- Over a characteristic-zero field, a polynomial in `PolyDegLE K r` is determined by its first
`r + 1` Taylor coefficients at `0`. -/
theorem PolyDegLE.ext_taylorCoeff {K : Type*} [Field K] [CharZero K] {r : ℕ}
    {p q : PolyDegLE K r}
    (h : ∀ k : Fin (r + 1), p.taylorCoeff k.val = q.taylorCoeff k.val) :
    p = q := by
  apply (Polynomial.degreeLTEquiv K (r + 1)).injective
  ext k
  have hk := h k
  simp only [PolyDegLE.taylorCoeff_eq_coeff_mul_factorial] at hk
  have hfac : (k.val.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k.val)
  have hcoeff := mul_right_cancel₀ hfac hk
  simpa [Polynomial.degreeLTEquiv] using hcoeff

/-- The $k$-th Taylor coefficient at $0$ as a $K$-linear functional on `PolyDegLE K r`. -/
noncomputable def PolyDegLE.taylorCoeffLM (K : Type*) [CommRing K] (r k : ℕ) :
    PolyDegLE K r →ₗ[K] K where
  toFun p := p.taylorCoeff k
  map_add' p q := PolyDegLE.taylorCoeff_add p q k
  map_smul' a p := by simp

/-- The first $k$ Taylor coefficients at $0$ packaged as a $K$-linear map
`PolyDegLE K r →ₗ[K] (Fin k → K)`. -/
noncomputable def PolyDegLE.taylorJetLM (K : Type*) [CommRing K] (r k : ℕ) :
    PolyDegLE K r →ₗ[K] (Fin k → K) where
  toFun p m := p.taylorCoeff m.val
  map_add' p q := by ext m; simp
  map_smul' a p := by ext m; simp

/-- The normalized Taylor monomial $x^j / j! \in K[x]_{\le r}$ for `j : Fin (r + 1)`. -/
noncomputable def PolyDegLE.taylorMonomial (K : Type*) [Field K] (r : ℕ)
    (j : Fin (r + 1)) : PolyDegLE K r :=
  (j.val.factorial : K)⁻¹ • Polynomial.degreeLT.basis K (r + 1) j

/-- Definitional formula for `PolyDegLE.taylorMonomial`. -/
theorem PolyDegLE.taylorMonomial_def (K : Type*) [Field K] (r : ℕ) (j : Fin (r + 1)) :
    PolyDegLE.taylorMonomial K r j =
      (j.val.factorial : K)⁻¹ • Polynomial.degreeLT.basis K (r + 1) j :=
  rfl

/-- The $k$-th Taylor coefficient of `taylorMonomial K r j` is $1$ for $k = j$ and $0$ otherwise. -/
@[simp]
theorem PolyDegLE.taylorCoeff_taylorMonomial {K : Type*} [Field K] [CharZero K]
    (r : ℕ) (j : Fin (r + 1)) (k : ℕ) :
    (PolyDegLE.taylorMonomial K r j).taylorCoeff k = if k = j.val then 1 else 0 := by
  rw [PolyDegLE.taylorMonomial, PolyDegLE.taylorCoeff_smul,
    PolyDegLE.taylorCoeff_eq_coeff_mul_factorial, Polynomial.degreeLT.basis_val,
    Polynomial.coeff_X_pow]
  have hfac : (j.val.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j.val)
  by_cases hkj : k = j.val
  · subst hkj
    simp [hfac]
  · simp [hkj]

/-- The Taylor jet map `taylorJetLM K r k` is surjective whenever `k ≤ r + 1`. -/
theorem PolyDegLE.taylorJetLM_surjective {K : Type*} [Field K] [CharZero K]
    (r k : ℕ) (hk : k ≤ r + 1) :
    Function.Surjective (PolyDegLE.taylorJetLM K r k) := by
  intro v
  refine ⟨∑ m : Fin k, v m • PolyDegLE.taylorMonomial K r ⟨m.val, lt_of_lt_of_le m.isLt hk⟩, ?_⟩
  ext m
  simp only [PolyDegLE.taylorJetLM, LinearMap.coe_mk, AddHom.coe_mk,
    PolyDegLE.taylorCoeff_sum, PolyDegLE.taylorCoeff_smul, PolyDegLE.taylorCoeff_taylorMonomial]
  rw [Finset.sum_eq_single m]
  · simp
  · intro b _ hbm
    have hne : m.val ≠ b.val := fun h ↦ hbm (Fin.ext h).symm
    simp [hne]
  · intro hm
    exact absurd (Finset.mem_univ m) hm

/-- Left action of an $n \times n$ matrix over $R$ on a column vector of elements in an
$R$-module $V$. -/
def matMulVec {R V : Type*} [Semiring R] [AddCommMonoid V] [Module R V] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) (u : Fin n → V) : Fin n → V :=
  fun i ↦ ∑ j : Fin n, M i j • u j

/-- Evaluation of `matMulVec M u` at index `i`. -/
@[simp]
theorem matMulVec_apply {R V : Type*} [Semiring R] [AddCommMonoid V] [Module R V] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) (u : Fin n → V) (i : Fin n) :
    matMulVec M u i = ∑ j : Fin n, M i j • u j :=
  rfl

/-- The identity matrix acts trivially via `matMulVec`. -/
@[simp]
theorem matMulVec_one {R V : Type*} [Semiring R] [AddCommMonoid V] [Module R V] {n : ℕ}
    (u : Fin n → V) :
    matMulVec (1 : Matrix (Fin n) (Fin n) R) u = u := by
  ext i
  rw [matMulVec_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [Matrix.one_apply_ne hji.symm]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- Associativity of `matMulVec` with matrix multiplication. -/
theorem matMulVec_mul {R V : Type*} [Semiring R] [AddCommMonoid V] [Module R V] {n : ℕ}
    (M N : Matrix (Fin n) (Fin n) R) (u : Fin n → V) :
    matMulVec (M * N) u = matMulVec M (matMulVec N u) := by
  ext i
  simp only [matMulVec_apply, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, mul_smul]
  rw [Finset.sum_comm]

/-- Left action of `GL (Fin n) R` on a column vector `u : Fin n → V` in an $R$-module $V$. -/
def glMulVec {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V] {n : ℕ}
    (g : GL (Fin n) R) (u : Fin n → V) : Fin n → V :=
  matMulVec (g : Matrix (Fin n) (Fin n) R) u

/-- Definitional unfolding of `glMulVec`. -/
theorem glMulVec_def {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V] {n : ℕ}
    (g : GL (Fin n) R) (u : Fin n → V) :
    glMulVec g u = matMulVec (g : Matrix (Fin n) (Fin n) R) u :=
  rfl

/-- The identity matrix in `GL (Fin n) R` acts trivially via `glMulVec`. -/
@[simp]
theorem glMulVec_one {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V] {n : ℕ}
    (u : Fin n → V) :
    glMulVec (1 : GL (Fin n) R) u = u := by
  simp [glMulVec_def]

/-- Multiplicative associativity of `glMulVec`. -/
theorem glMulVec_mul {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V] {n : ℕ}
    (g h : GL (Fin n) R) (u : Fin n → V) :
    glMulVec (g * h) u = glMulVec g (glMulVec h u) := by
  simp [glMulVec_def, matMulVec_mul]

/-- Left multiplication by `antiDiagPermGL n R` reverses a module-valued vector. -/
@[simp]
theorem glMulVec_antiDiagPermGL_apply {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    {n : ℕ} (u : Fin n → V) (i : Fin n) :
    glMulVec (antiDiagPermGL n R) u i = u i.rev := by
  rw [glMulVec_def, matMulVec_apply, Finset.sum_eq_single i.rev]
  · simp
  · intro j _ hj
    have hne : i ≠ j.rev := fun h ↦ hj (Fin.rev_eq_iff.mpr h).symm
    simp [hne]
  · intro hi
    exact absurd (Finset.mem_univ i.rev) hi

end PolySpace

/-! ### 2. Admissible Flags, Normalized Bases, and Distinguished Bases (§2.1--§2.2) -/

section AdmissibleFlags

/-- The subspace of polynomials in `PolyDegLE K r` vanishing to order at least `k` at `0`. -/
def vanishingOrderSubmodule (K : Type*) [CommRing K] (r k : ℕ) :
    Submodule K (PolyDegLE K r) where
  carrier := {p | ∀ m : ℕ, m < k → p.taylorCoeff m = 0}
  zero_mem' m _ := by simp
  add_mem' {p q} hp hq m hm := by simp [hp m hm, hq m hm]
  smul_mem' a {p} hp m hm := by simp [hp m hm]

/-- Membership characterization for `vanishingOrderSubmodule`. -/
@[simp]
theorem mem_vanishingOrderSubmodule_iff {K : Type*} [CommRing K] {r k : ℕ}
    {p : PolyDegLE K r} :
    p ∈ vanishingOrderSubmodule K r k ↔ ∀ m : ℕ, m < k → p.taylorCoeff m = 0 :=
  Iff.rfl

/-- `vanishingOrderSubmodule K r k` is the kernel of the $k$-th Taylor jet map. -/
theorem vanishingOrderSubmodule_eq_ker_taylorJetLM (K : Type*) [CommRing K] (r k : ℕ) :
    vanishingOrderSubmodule K r k = LinearMap.ker (PolyDegLE.taylorJetLM K r k) := by
  ext p
  simp only [mem_vanishingOrderSubmodule_iff, LinearMap.mem_ker, funext_iff,
    PolyDegLE.taylorJetLM, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
  exact ⟨fun h m ↦ h m.val m.isLt, fun h m hm ↦ h ⟨m, hm⟩⟩

/-- Dimension formula for `vanishingOrderSubmodule K r k` when `k ≤ r + 1`. -/
theorem finrank_vanishingOrderSubmodule {K : Type*} [Field K] [CharZero K]
    (r k : ℕ) (hk : k ≤ r + 1) :
    Module.finrank K (vanishingOrderSubmodule K r k) + k = r + 1 := by
  rw [vanishingOrderSubmodule_eq_ker_taylorJetLM]
  have hnull := LinearMap.finrank_range_add_finrank_ker (PolyDegLE.taylorJetLM K r k)
  have hrange : LinearMap.range (PolyDegLE.taylorJetLM K r k) = ⊤ :=
    LinearMap.range_eq_top.mpr (PolyDegLE.taylorJetLM_surjective r k hk)
  rw [hrange, finrank_top, Module.finrank_fin_fun, PolyDegLE.finrank] at hnull
  omega

/-- Over a characteristic-zero field, `vanishingOrderSubmodule K r (r + 1)` is trivial. -/
theorem vanishingOrderSubmodule_succ_eq_bot {K : Type*} [Field K] [CharZero K] (r : ℕ) :
    vanishingOrderSubmodule K r (r + 1) = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro p hp
  exact PolyDegLE.ext_taylorCoeff fun k ↦
    (hp k.val k.isLt).trans (PolyDegLE.taylorCoeff_zero _).symm

/-- A complete flag $L_\bullet$ in `PolyDegLE K r` over a characteristic-zero field `K` is
**admissible** (in general position) if there exist $u_i \in L_{i+1}$ vanishing to order $i$ at
$0$ with $u_i^{(i)}(0) \ne 0$. -/
structure IsAdmissibleFlag {K : Type*} [Field K] [CharZero K] {r : ℕ}
    (L : Module.CompleteFlag K (r + 1) (PolyDegLE K r)) : Prop where
  /-- Witness tuple in `L.subspace (i + 1)` with exact Taylor vanishing order `i`. -/
  exists_tuple : ∃ u : Fin (r + 1) → PolyDegLE K r, ∀ i : Fin (r + 1),
    u i ∈ L.subspace i.succ ∧
    (∀ k : ℕ, k < i.val → (u i).taylorCoeff k = 0) ∧
    (u i).taylorCoeff i.val ≠ 0

/-- Any family in `PolyDegLE K r` that is lower-vanishing in Taylor order at `0` with nonzero
diagonal Taylor coefficients is linearly independent. -/
theorem linearIndependent_of_taylor_vanishing {K : Type*} [CommRing K] [IsDomain K] {r : ℕ}
    {u : Fin (r + 1) → PolyDegLE K r}
    (hvan : ∀ i : Fin (r + 1), ∀ k : ℕ, k < i.val → (u i).taylorCoeff k = 0)
    (hdiag : ∀ i : Fin (r + 1), (u i).taylorCoeff i.val ≠ 0) :
    LinearIndependent K u := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hstrong : ∀ m : ℕ, ∀ hm : m < r + 1, g ⟨m, hm⟩ = 0 := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm
      have hcoeff : (∑ i : Fin (r + 1), g i • u i).taylorCoeff m = 0 := by
        rw [hg, PolyDegLE.taylorCoeff_zero]
      simp only [PolyDegLE.taylorCoeff_sum, PolyDegLE.taylorCoeff_smul] at hcoeff
      have hsingle : ∑ i : Fin (r + 1), g i * (u i).taylorCoeff m =
          g ⟨m, hm⟩ * (u ⟨m, hm⟩).taylorCoeff m := by
        rw [Finset.sum_eq_single ⟨m, hm⟩]
        · intro i _ him
          rcases lt_trichotomy i.val m with hlt | heq | hgt
          · rw [ih i.val hlt i.isLt, zero_mul]
          · exact absurd (Fin.ext heq) him
          · rw [hvan i m hgt, mul_zero]
        · intro hmem
          exact absurd (Finset.mem_univ _) hmem
      rw [hsingle, mul_eq_zero] at hcoeff
      exact hcoeff.resolve_right (hdiag ⟨m, hm⟩)
  intro i
  exact hstrong i.val i.isLt

/-- Any lower-vanishing sequence `u` with `u i ∈ L.subspace i.succ` and `(u i).taylorCoeff i ≠ 0`
spans `L.subspace i.succ` on each prefix `0, ..., i`. -/
theorem span_eq_subspace_of_taylor_vanishing {K : Type*} [Field K] {r : ℕ}
    (L : Module.CompleteFlag K (r + 1) (PolyDegLE K r))
    {u : Fin (r + 1) → PolyDegLE K r}
    (hmem : ∀ i : Fin (r + 1), u i ∈ L.subspace i.succ)
    (hvan : ∀ i : Fin (r + 1), ∀ k : ℕ, k < i.val → (u i).taylorCoeff k = 0)
    (hdiag : ∀ i : Fin (r + 1), (u i).taylorCoeff i.val ≠ 0) :
    ∀ i : Fin (r + 1), Submodule.span K (u '' {j : Fin (r + 1) | j ≤ i}) = L.subspace i.succ := by
  have hli := linearIndependent_of_taylor_vanishing hvan hdiag
  intro i
  let v : {j : Fin (r + 1) // j ≤ i} → L.subspace i.succ :=
    fun j ↦ ⟨u j.1, L.mono (Fin.succ_le_succ_iff.mpr j.2) (hmem j.1)⟩
  have hvli : LinearIndependent K v := by
    have hcomp : LinearIndependent K (fun j : {j : Fin (r + 1) // j ≤ i} ↦ u j.1) :=
      hli.comp _ Subtype.val_injective
    refine hcomp.of_comp (L.subspace i.succ).subtype
  have hcard : Fintype.card {j : Fin (r + 1) // j ≤ i} =
      Module.finrank K (L.subspace i.succ) := by
    rw [L.finrank_subspace i.succ, Fin.val_succ]
    let e : {j : Fin (r + 1) // j ≤ i} ≃ Fin (i.val + 1) :=
      { toFun := fun j ↦ ⟨j.1.val, Nat.lt_succ_of_le j.2⟩
        invFun := fun k ↦
          ⟨⟨k.val, lt_of_lt_of_le k.isLt (Nat.succ_le_of_lt i.isLt)⟩, Nat.le_of_lt_succ k.isLt⟩
        left_inv := fun j ↦ Subtype.ext (Fin.ext rfl)
        right_inv := fun k ↦ Fin.ext rfl }
    simpa using Fintype.card_congr e
  have htop : Submodule.span K (Set.range v) = ⊤ :=
    have : Nonempty {j : Fin (r + 1) // j ≤ i} := ⟨⟨i, le_rfl⟩⟩
    hvli.span_eq_top_of_card_eq_finrank hcard
  have hmap := congrArg (Submodule.map (L.subspace i.succ).subtype) htop
  rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype] at hmap
  have himg : (L.subspace i.succ).subtype '' Set.range v =
      u '' {j : Fin (r + 1) | j ≤ i} := by
    ext x
    constructor
    · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
      exact ⟨j.1, j.2, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨⟨u j, L.mono (Fin.succ_le_succ_iff.mpr hj) (hmem j)⟩, ⟨⟨j, hj⟩, rfl⟩, rfl⟩
  rw [himg] at hmap
  exact hmap

/-- Basis-span characterization of admissible flags: an admissible flag admits a basis `b` of
`PolyDegLE K r` whose prefixes span `L.subspace i.succ` and whose flag equals `L`. -/
theorem IsAdmissibleFlag.exists_basis {K : Type*} [Field K] [CharZero K] {r : ℕ}
    {L : Module.CompleteFlag K (r + 1) (PolyDegLE K r)} (hL : IsAdmissibleFlag L) :
    ∃ b : Module.Basis (Fin (r + 1)) K (PolyDegLE K r),
      (∀ i : Fin (r + 1), (∀ k : ℕ, k < i.val → (b i).taylorCoeff k = 0) ∧
        (b i).taylorCoeff i.val ≠ 0) ∧
      (∀ i : Fin (r + 1),
        Submodule.span K (b '' {j : Fin (r + 1) | j ≤ i}) = L.subspace i.succ) ∧
      Module.CompleteFlag.ofBasis b = L := by
  obtain ⟨u, hu⟩ := hL.exists_tuple
  have hmem : ∀ i, u i ∈ L.subspace i.succ := fun i ↦ (hu i).1
  have hvan : ∀ i k, k < i.val → (u i).taylorCoeff k = 0 := fun i ↦ (hu i).2.1
  have hdiag : ∀ i, (u i).taylorCoeff i.val ≠ 0 := fun i ↦ (hu i).2.2
  have hli := linearIndependent_of_taylor_vanishing hvan hdiag
  have hspan := span_eq_subspace_of_taylor_vanishing L hmem hvan hdiag
  have htop : ⊤ ≤ Submodule.span K (Set.range u) := by
    have hlast := hspan (Fin.last r)
    rw [Fin.succ_last, L.subspace_last] at hlast
    have hset : u '' {j : Fin (r + 1) | j ≤ Fin.last r} = Set.range u := by
      ext x; simp [Fin.le_last]
    rw [hset] at hlast
    exact hlast.ge
  let b : Module.Basis (Fin (r + 1)) K (PolyDegLE K r) := Module.Basis.mk hli htop
  have hcoe : ∀ i, b i = u i := fun i ↦ by simp [b]
  refine ⟨b, fun i ↦ ?_, fun i ↦ ?_, ?_⟩
  · simpa [hcoe] using ⟨hvan i, hdiag i⟩
  · simpa [hcoe] using hspan i
  · ext k x
    induction k using Fin.cases with
    | zero => simp [L.subspace_zero]
    | succ i =>
      rw [Module.CompleteFlag.ofBasis_subspace, Module.Basis.flag]
      have hset : b '' {j : Fin (r + 1) | j.castSucc < i.succ} =
          u '' {j : Fin (r + 1) | j ≤ i} := by
        ext y
        simp [hcoe, Fin.castSucc_lt_succ_iff]
      rw [hset, hspan i]

/-- Subspace-intersection characterization of admissible flags: `L` is admissible iff
`L.subspace k` is disjoint from `vanishingOrderSubmodule K r k.val` for every `k`. -/
theorem isAdmissibleFlag_iff_disjoint_vanishingOrder {K : Type*} [Field K] [CharZero K] {r : ℕ}
    (L : Module.CompleteFlag K (r + 1) (PolyDegLE K r)) :
    IsAdmissibleFlag L ↔
      ∀ k : Fin (r + 2), Disjoint (L.subspace k) (vanishingOrderSubmodule K r k.val) := by
  constructor
  · rintro hL k
    obtain ⟨b, hb, hspan, _⟩ := hL.exists_basis
    rw [disjoint_iff, Submodule.eq_bot_iff]
    intro x hx
    rw [Submodule.mem_inf, mem_vanishingOrderSubmodule_iff] at hx
    rcases hx with ⟨hxL, hxvan⟩
    induction k using Fin.cases with
    | zero =>
      rw [L.subspace_zero] at hxL
      exact hxL
    | succ i =>
      rw [← hspan i, Fintype.mem_span_image_iff_exists_fun] at hxL
      rcases hxL with ⟨c, hc⟩
      have hzero : ∀ m : ℕ, ∀ hm : m ≤ i.val,
          c ⟨⟨m, lt_of_le_of_lt hm i.isLt⟩, hm⟩ = 0 := by
        intro m
        induction m using Nat.strong_induction_on with
        | ind m ih =>
          intro hm
          have hxm : x.taylorCoeff m = 0 := hxvan m (Nat.lt_succ_of_le hm)
          rw [← hc, PolyDegLE.taylorCoeff_sum] at hxm
          simp only [PolyDegLE.taylorCoeff_smul] at hxm
          let mIdx : {j : Fin (r + 1) // j ≤ i} := ⟨⟨m, lt_of_le_of_lt hm i.isLt⟩, hm⟩
          have hxm' : ∑ j : {j : Fin (r + 1) // j ≤ i}, c j * (b j.1).taylorCoeff m = 0 := by
            convert hxm
          rw [Finset.sum_eq_single mIdx] at hxm'
          · rw [mul_eq_zero] at hxm'
            exact hxm'.resolve_right (hb mIdx.1).2
          · intro j _ hjm
            rcases lt_trichotomy j.1.val m with hlt | heq | hgt
            · have hjle : j.1.val ≤ i.val := le_trans hlt.le hm
              have hj_eq : j = ⟨⟨j.1.val, lt_of_le_of_lt hjle i.isLt⟩, hjle⟩ :=
                Subtype.ext (Fin.ext rfl)
              rw [hj_eq, ih j.1.val hlt hjle, zero_mul]
            · exact absurd (Subtype.ext (Fin.ext heq)) hjm
            · rw [(hb j.1).1 m hgt, mul_zero]
          · intro hnot
            exact absurd (Finset.mem_univ mIdx) hnot
      rw [← hc]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hj_eq : j = ⟨⟨j.1.val, lt_of_le_of_lt j.2 i.isLt⟩, j.2⟩ :=
        Subtype.ext (Fin.ext rfl)
      rw [hj_eq, hzero j.1.val j.2, zero_smul]
  · intro hdisj
    have hex : ∀ i : Fin (r + 1), ∃ v : PolyDegLE K r,
        v ∈ L.subspace i.succ ∧
        (∀ k : ℕ, k < i.val → v.taylorCoeff k = 0) ∧
        v.taylorCoeff i.val ≠ 0 := by
      intro i
      let A : Submodule K (PolyDegLE K r) := L.subspace i.succ
      let B : Submodule K (PolyDegLE K r) := vanishingOrderSubmodule K r i.val
      have hsum := Submodule.finrank_sup_add_finrank_inf_eq A B
      have hA : Module.finrank K A = i.val + 1 := L.finrank_subspace i.succ
      have hB : Module.finrank K B + i.val = r + 1 :=
        finrank_vanishingOrderSubmodule r i.val (Nat.le_of_lt i.isLt)
      have hsup : Module.finrank K ↥(A ⊔ B) ≤ r + 1 :=
        (Submodule.finrank_le (A ⊔ B)).trans_eq (PolyDegLE.finrank K r)
      have hinf_pos : 0 < Module.finrank K ↥(A ⊓ B) := by omega
      have hne : A ⊓ B ≠ ⊥ := by
        intro hbot
        rw [hbot, finrank_bot] at hinf_pos
        omega
      obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
      rw [Submodule.mem_inf, mem_vanishingOrderSubmodule_iff] at hv
      refine ⟨v, hv.1, hv.2, fun hvi ↦ hv0 ?_⟩
      have hv_succ : v ∈ vanishingOrderSubmodule K r i.succ.val := by
        intro m hm
        rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | rfl
        · exact hv.2 m hlt
        · exact hvi
      have hmem_inf : v ∈ L.subspace i.succ ⊓ vanishingOrderSubmodule K r i.succ.val :=
        ⟨hv.1, hv_succ⟩
      have hbot := disjoint_iff.mp (hdisj i.succ)
      rw [hbot] at hmem_inf
      exact hmem_inf
    choose u hu using hex
    exact ⟨⟨u, hu⟩⟩

/-- Explicit intersection (`⊓`) formulation of `isAdmissibleFlag_iff_disjoint_vanishingOrder`. -/
theorem isAdmissibleFlag_iff_inf_vanishingOrder_eq_bot {K : Type*} [Field K] [CharZero K] {r : ℕ}
    (L : Module.CompleteFlag K (r + 1) (PolyDegLE K r)) :
    IsAdmissibleFlag L ↔
      ∀ k : Fin (r + 2), L.subspace k ⊓ vanishingOrderSubmodule K r k.val = ⊥ := by
  simp only [isAdmissibleFlag_iff_disjoint_vanishingOrder, disjoint_iff]

/-- Every nonzero element of the $1$-dimensional subspace `L.subspace 1` of an admissible flag
does not vanish at $0$. -/
theorem IsAdmissibleFlag.eval_zero_ne_zero_of_mem_one {K : Type*} [Field K] [CharZero K] {r : ℕ}
    {L : Module.CompleteFlag K (r + 1) (PolyDegLE K r)} (hL : IsAdmissibleFlag L)
    {u : PolyDegLE K r} (hu : u ∈ L.subspace 1) (hu0 : u ≠ 0) :
    (u : K[X]).eval 0 ≠ 0 := by
  intro heval
  have hvan : u ∈ vanishingOrderSubmodule K r 1 := by
    intro m hm
    obtain rfl : m = 0 := Nat.lt_one_iff.mp hm
    simpa [PolyDegLE.taylorCoeff_def] using heval
  have hbot := (isAdmissibleFlag_iff_inf_vanishingOrder_eq_bot L).mp hL 1
  have h1 : (1 : Fin (r + 2)).val = 1 := Fin.val_one _
  rw [h1] at hbot
  have hmem : u ∈ L.subspace 1 ⊓ vanishingOrderSubmodule K r 1 := ⟨hu, hvan⟩
  rw [hbot] at hmem
  exact hu0 hmem

/-- A flag `L` over a characteristic-zero field `K` is **$c$-normalized** on a family
`u : Fin (r + 1) → PolyDegLE K r` when `u i ∈ L.subspace i.succ`, `(u i).taylorCoeff k = 0`
for `k < i`, and `(u i).taylorCoeff i = c i`. -/
structure IsFlagNormalizedBasis {K : Type*} [Field K] [CharZero K] {r : ℕ}
    (L : Module.CompleteFlag K (r + 1) (PolyDegLE K r))
    (c : Fin (r + 1) → Kˣ) (u : Fin (r + 1) → PolyDegLE K r) : Prop where
  /-- Every element `u i` lies in `L.subspace (i + 1)` with exact Taylor normalization `c i`. -/
  normalized : ∀ i : Fin (r + 1),
    u i ∈ L.subspace i.succ ∧
    (∀ k : ℕ, k < i.val → (u i).taylorCoeff k = 0) ∧
    (u i).taylorCoeff i.val = (c i : K)

/-- Any $c$-normalized basis of a flag is linearly independent. -/
theorem IsFlagNormalizedBasis.linearIndependent {K : Type*} [Field K] [CharZero K] {r : ℕ}
    {L : Module.CompleteFlag K (r + 1) (PolyDegLE K r)}
    {c : Fin (r + 1) → Kˣ} {u : Fin (r + 1) → PolyDegLE K r}
    (hu : IsFlagNormalizedBasis L c u) :
    LinearIndependent K u :=
  linearIndependent_of_taylor_vanishing (fun i ↦ (hu.normalized i).2.1)
    (fun i ↦ (hu.normalized i).2.2.symm ▸ (c i).ne_zero)

/-- Any $c$-normalized basis of a flag spans `L.subspace i.succ` on each prefix `0, ..., i`. -/
theorem IsFlagNormalizedBasis.span_eq {K : Type*} [Field K] [CharZero K] {r : ℕ}
    {L : Module.CompleteFlag K (r + 1) (PolyDegLE K r)}
    {c : Fin (r + 1) → Kˣ} {u : Fin (r + 1) → PolyDegLE K r}
    (hu : IsFlagNormalizedBasis L c u) :
    ∀ i : Fin (r + 1), Submodule.span K (u '' {j : Fin (r + 1) | j ≤ i}) = L.subspace i.succ :=
  span_eq_subspace_of_taylor_vanishing L (fun i ↦ (hu.normalized i).1)
    (fun i ↦ (hu.normalized i).2.1) (fun i ↦ (hu.normalized i).2.2.symm ▸ (c i).ne_zero)

/-- The last element of a $c$-normalized basis equals `(c (Fin.last r) / r!) * X^r`. -/
theorem IsFlagNormalizedBasis.apply_last {K : Type*} [Field K] [CharZero K] {r : ℕ}
    {L : Module.CompleteFlag K (r + 1) (PolyDegLE K r)}
    {c : Fin (r + 1) → Kˣ} {u : Fin (r + 1) → PolyDegLE K r}
    (hu : IsFlagNormalizedBasis L c u) :
    (u (Fin.last r) : K[X]) =
      Polynomial.C (((c (Fin.last r) : Kˣ) : K) / (r.factorial : K)) * Polynomial.X ^ r := by
  have hfac : (r.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
  have hdeg : (u (Fin.last r) : K[X]) ∈ Polynomial.degreeLT K (r + 1) := (u (Fin.last r)).2
  rw [Polynomial.mem_degreeLT] at hdeg
  ext k
  rw [Polynomial.coeff_C_mul_X_pow]
  rcases lt_trichotomy k r with hlt | heq | hgt
  · have hvan : (u (Fin.last r)).taylorCoeff k = 0 :=
      (hu.normalized (Fin.last r)).2.1 k (by simpa [Fin.val_last] using hlt)
    rw [PolyDegLE.taylorCoeff_eq_zero_iff] at hvan
    simp [hlt.ne, hvan]
  · rw [heq]
    have hlast := (hu.normalized (Fin.last r)).2.2
    rw [Fin.val_last, PolyDegLE.taylorCoeff_eq_coeff_mul_factorial] at hlast
    simp [eq_div_iff hfac, hlast]
  · have hdeg_lt : (u (Fin.last r) : K[X]).degree < k :=
      lt_of_lt_of_le hdeg (WithBot.coe_le_coe.mpr hgt)
    rw [Polynomial.coeff_eq_zero_of_degree_lt hdeg_lt]
    simp [hgt.ne']

/-- Existence and uniqueness of the $c$-normalized basis of an admissible flag. -/
theorem existsUnique_flagNormalizedBasis {K : Type*} [Field K] [CharZero K] {r : ℕ}
    (L : Module.CompleteFlag K (r + 1) (PolyDegLE K r)) (hL : IsAdmissibleFlag L)
    (c : Fin (r + 1) → Kˣ) :
    ∃! u : Fin (r + 1) → PolyDegLE K r, IsFlagNormalizedBasis L c u := by
  obtain ⟨v, hv⟩ := hL.exists_tuple
  refine ⟨fun i ↦ ((c i : K) / (v i).taylorCoeff i.val) • v i, ⟨fun i ↦ ?_⟩, fun w hw ↦ ?_⟩
  · refine ⟨Submodule.smul_mem _ _ (hv i).1, fun k hk ↦ ?_, ?_⟩
    · simp [(hv i).2.1 k hk]
    · simp only [PolyDegLE.taylorCoeff_smul]
      exact div_mul_cancel₀ _ (hv i).2.2
  · funext i
    have hbot := (isAdmissibleFlag_iff_inf_vanishingOrder_eq_bot L).mp hL i.succ
    have hdiff_sub : w i - ((c i : K) / (v i).taylorCoeff i.val) • v i ∈ L.subspace i.succ :=
      Submodule.sub_mem _ (hw.normalized i).1 (Submodule.smul_mem _ _ (hv i).1)
    have hdiff_van : w i - ((c i : K) / (v i).taylorCoeff i.val) • v i ∈
        vanishingOrderSubmodule K r i.succ.val := by
      intro m hm
      rw [PolyDegLE.taylorCoeff_sub, PolyDegLE.taylorCoeff_smul]
      rcases Nat.lt_succ_iff_lt_or_eq.mp (by simpa [Fin.val_succ] using hm) with hlt | rfl
      · rw [(hw.normalized i).2.1 m hlt, (hv i).2.1 m hlt, mul_zero, sub_self]
      · rw [(hw.normalized i).2.2, div_mul_cancel₀ _ (hv i).2.2, sub_self]
    have hmem_inf : w i - ((c i : K) / (v i).taylorCoeff i.val) • v i ∈
        L.subspace i.succ ⊓ vanishingOrderSubmodule K r i.succ.val :=
      ⟨hdiff_sub, hdiff_van⟩
    rw [hbot, Submodule.mem_bot, sub_eq_zero] at hmem_inf
    exact hmem_inf

/-- A **distinguished basis** of a flag is a $c$-normalized basis with $c_i = 1$ for all `i`. -/
def IsDistinguishedBasis {K : Type*} [Field K] [CharZero K] {r : ℕ}
    (L : Module.CompleteFlag K (r + 1) (PolyDegLE K r))
    (u : Fin (r + 1) → PolyDegLE K r) : Prop :=
  IsFlagNormalizedBasis L (fun _ ↦ 1) u

/-- Existence and uniqueness of the distinguished basis of an admissible flag. -/
theorem existsUnique_distinguishedBasis {K : Type*} [Field K] [CharZero K] {r : ℕ}
    (L : Module.CompleteFlag K (r + 1) (PolyDegLE K r)) (hL : IsAdmissibleFlag L) :
    ∃! u : Fin (r + 1) → PolyDegLE K r, IsDistinguishedBasis L u :=
  existsUnique_flagNormalizedBasis L hL (fun _ ↦ 1)

end AdmissibleFlags

/-! ### 3. Normalized Collections and Upper Borel Identification (§2.3) -/

section NormalizedCollections

/-- A tuple `u : Fin (r + 1) → PolyDegLE K r` over a characteristic-zero ring `K` is a
**normalized collection** with parameters `c : Fin (r + 1) → Kˣ` if `(u i).taylorCoeff k = 0` for
`k < i` and `(u i).taylorCoeff i = c i`. -/
structure IsNormalizedCollection {K : Type*} [CommRing K] [CharZero K] {r : ℕ}
    (u : Fin (r + 1) → PolyDegLE K r) (c : Fin (r + 1) → Kˣ) : Prop where
  /-- Every component `u i` vanishes to Taylor order `< i` with `i`-th Taylor coefficient `c i`. -/
  normalized : ∀ i : Fin (r + 1),
    (∀ k : ℕ, k < i.val → (u i).taylorCoeff k = 0) ∧
    (u i).taylorCoeff i.val = (c i : K)

/-- Polynomial-coefficient characterization of `IsNormalizedCollection` over a characteristic-zero
field. -/
theorem isNormalizedCollection_iff_coeff {K : Type*} [Field K] [CharZero K] {r : ℕ}
    {u : Fin (r + 1) → PolyDegLE K r} {c : Fin (r + 1) → Kˣ} :
    IsNormalizedCollection u c ↔
      ∀ i : Fin (r + 1),
        (∀ k : ℕ, k < i.val → (u i : K[X]).coeff k = 0) ∧
        (u i : K[X]).coeff i.val * (i.val.factorial : K) = (c i : K) := by
  refine ⟨fun h i ↦ ⟨fun k hk ↦ ?_, ?_⟩, fun h ↦ ⟨fun i ↦ ⟨fun k hk ↦ ?_, ?_⟩⟩⟩
  · exact (PolyDegLE.taylorCoeff_eq_zero_iff (u i) k).mp ((h.normalized i).1 k hk)
  · rw [← PolyDegLE.taylorCoeff_eq_coeff_mul_factorial]; exact (h.normalized i).2
  · exact (PolyDegLE.taylorCoeff_eq_zero_iff (u i) k).mpr ((h i).1 k hk)
  · rw [PolyDegLE.taylorCoeff_eq_coeff_mul_factorial]; exact (h i).2

/-- The set $U \subset V^{r+1}$ of all normalized collections of polynomials in `PolyDegLE K r`. -/
def NormalizedCollectionSet (K : Type*) [Field K] [CharZero K] (r : ℕ) :
    Set (Fin (r + 1) → PolyDegLE K r) :=
  {u | ∃ c : Fin (r + 1) → Kˣ, IsNormalizedCollection u c}

/-- Membership characterization for `NormalizedCollectionSet`. -/
@[simp]
theorem mem_normalizedCollectionSet_iff {K : Type*} [Field K] [CharZero K] {r : ℕ}
    {u : Fin (r + 1) → PolyDegLE K r} :
    u ∈ NormalizedCollectionSet K r ↔ ∃ c : Fin (r + 1) → Kˣ, IsNormalizedCollection u c :=
  Iff.rfl

/-- The standard normalized collection `(1, x, x^2 / 2!, ..., x^r / r!)` with parameters `1`. -/
noncomputable def stdNormalizedCollection (K : Type*) [Field K] (r : ℕ) :
    Fin (r + 1) → PolyDegLE K r :=
  PolyDegLE.taylorMonomial K r

/-- Definitional formula for `stdNormalizedCollection`. -/
theorem stdNormalizedCollection_def (K : Type*) [Field K] (r : ℕ) :
    stdNormalizedCollection K r = PolyDegLE.taylorMonomial K r :=
  rfl

/-- `stdNormalizedCollection` is normalized with parameters `fun _ ↦ 1`. -/
theorem isNormalizedCollection_std (K : Type*) [Field K] [CharZero K] (r : ℕ) :
    IsNormalizedCollection (stdNormalizedCollection K r) (fun _ ↦ 1) := by
  refine ⟨fun i ↦ ?_⟩
  refine ⟨fun k hk ↦ ?_, ?_⟩
  · simp [stdNormalizedCollection, Nat.ne_of_lt hk]
  · simp [stdNormalizedCollection]

/-- `stdNormalizedCollection` lies in `NormalizedCollectionSet K r`. -/
theorem stdNormalizedCollection_mem (K : Type*) [Field K] [CharZero K] (r : ℕ) :
    stdNormalizedCollection K r ∈ NormalizedCollectionSet K r :=
  ⟨fun _ ↦ 1, isNormalizedCollection_std K r⟩

/-- The flag induced by `stdNormalizedCollection` is admissible (positive non-vacuity of
`IsAdmissibleFlag`). -/
theorem stdTaylorFlag_isAdmissible (K : Type*) [Field K] [CharZero K] (r : ℕ) :
    IsAdmissibleFlag
      (Module.CompleteFlag.ofBasis
        ((Polynomial.degreeLT.basis K (r + 1)).unitsSMul
          (fun j ↦ Units.mk0 (j.val.factorial : K)⁻¹
            (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j.val)))))) := by
  let b := (Polynomial.degreeLT.basis K (r + 1)).unitsSMul
    (fun j ↦ Units.mk0 (j.val.factorial : K)⁻¹
      (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j.val))))
  refine ⟨⟨b, fun i ↦ ?_⟩⟩
  have hbi : b i = stdNormalizedCollection K r i := by
    simp [b, stdNormalizedCollection, PolyDegLE.taylorMonomial, Module.Basis.unitsSMul_apply]
  refine ⟨?_, ?_, ?_⟩
  · rw [Module.CompleteFlag.ofBasis_subspace]
    exact b.self_mem_flag (Fin.castSucc_lt_succ)
  · simpa [hbi] using ((isNormalizedCollection_std K r).normalized i).1
  · rw [hbi, ((isNormalizedCollection_std K r).normalized i).2]
    exact one_ne_zero

/-- Matrix of Taylor coefficients at $0$: `(taylorMatrix u) i j = (u i).taylorCoeff j.val`. -/
noncomputable def taylorMatrix {K : Type*} [CommRing K] {r : ℕ}
    (u : Fin (r + 1) → PolyDegLE K r) : Matrix (Fin (r + 1)) (Fin (r + 1)) K :=
  Matrix.of fun i j ↦ (u i).taylorCoeff j.val

/-- Entrywise formula for `taylorMatrix`. -/
@[simp]
theorem taylorMatrix_apply {K : Type*} [CommRing K] {r : ℕ}
    (u : Fin (r + 1) → PolyDegLE K r) (i j : Fin (r + 1)) :
    taylorMatrix u i j = (u i).taylorCoeff j.val :=
  rfl

/-- Over a characteristic-zero field, `taylorMatrix` is injective. -/
theorem taylorMatrix_injective {K : Type*} [Field K] [CharZero K] {r : ℕ} :
    Function.Injective (taylorMatrix (K := K) (r := r)) := by
  intro u v huv
  ext1 i
  exact PolyDegLE.ext_taylorCoeff fun j ↦ congrFun (congrFun huv i) j

/-- Compatibility of `taylorMatrix` with left matrix multiplication on polynomial tuples. -/
theorem taylorMatrix_matMulVec {K : Type*} [CommRing K] {r : ℕ}
    (M : Matrix (Fin (r + 1)) (Fin (r + 1)) K) (u : Fin (r + 1) → PolyDegLE K r) :
    taylorMatrix (matMulVec M u) = M * taylorMatrix u := by
  ext i j
  simp [taylorMatrix_apply, matMulVec_apply, PolyDegLE.taylorCoeff_sum, Matrix.mul_apply]

/-- Compatibility of `taylorMatrix` with left `GL` multiplication on polynomial tuples. -/
theorem taylorMatrix_glMulVec {K : Type*} [CommRing K] {r : ℕ}
    (g : GL (Fin (r + 1)) K) (u : Fin (r + 1) → PolyDegLE K r) :
    taylorMatrix (glMulVec g u) = (g : Matrix (Fin (r + 1)) (Fin (r + 1)) K) * taylorMatrix u :=
  taylorMatrix_matMulVec (g : Matrix (Fin (r + 1)) (Fin (r + 1)) K) u

/-- The Taylor matrix of a normalized collection is upper triangular. -/
theorem taylorMatrix_isUpperTriangular {K : Type*} [CommRing K] [CharZero K] {r : ℕ}
    {u : Fin (r + 1) → PolyDegLE K r} {c : Fin (r + 1) → Kˣ}
    (hu : IsNormalizedCollection u c) :
    (taylorMatrix u).IsUpperTriangular := by
  intro i j hij
  exact (hu.normalized i).1 j.val hij

/-- The Taylor matrix of a normalized collection has unit determinant. -/
theorem isUnit_det_taylorMatrix {K : Type*} [CommRing K] [CharZero K] {r : ℕ}
    {u : Fin (r + 1) → PolyDegLE K r} {c : Fin (r + 1) → Kˣ}
    (hu : IsNormalizedCollection u c) :
    IsUnit (taylorMatrix u).det := by
  rw [Matrix.det_of_isUpperTriangular (taylorMatrix_isUpperTriangular hu)]
  refine Finset.prod_induction (f := fun i : Fin (r + 1) ↦ (taylorMatrix u) i i)
    (p := fun x : K ↦ IsUnit x) (fun _ _ ha hb ↦ ha.mul hb) isUnit_one fun i _ ↦ ?_
  rw [taylorMatrix_apply, (hu.normalized i).2]
  exact (c i).isUnit

/-- Explicit bijection between normalized polynomial collections and the upper Borel subgroup
`TauCeti.upperTriangularGroup (Fin (r + 1)) K`. -/
noncomputable def normalizedCollectionEquivUpperBorel (K : Type*) [Field K] [CharZero K] (r : ℕ) :
    {u // u ∈ NormalizedCollectionSet K r} ≃ TauCeti.upperTriangularGroup (Fin (r + 1)) K where
  toFun u :=
    ⟨Matrix.GeneralLinearGroup.mk'' (taylorMatrix u.1)
        (isUnit_det_taylorMatrix (mem_normalizedCollectionSet_iff.mp u.2).choose_spec),
      by
        rw [TauCeti.UpperTriangularGroup.mem_iff, Matrix.GeneralLinearGroup.val_mk'']
        exact taylorMatrix_isUpperTriangular (mem_normalizedCollectionSet_iff.mp u.2).choose_spec⟩
  invFun B :=
    ⟨fun i ↦ (Polynomial.degreeLTEquiv K (r + 1)).symm
        (fun j ↦ ((B : GL (Fin (r + 1)) K) : Matrix (Fin (r + 1)) (Fin (r + 1)) K) i j /
          (j.val.factorial : K)),
      ⟨TauCeti.UpperTriangularGroup.diag B, ⟨fun i ↦ by
        have hcoeff : ∀ j : Fin (r + 1),
            ((Polynomial.degreeLTEquiv K (r + 1)).symm
              (fun j ↦ ((B : GL (Fin (r + 1)) K) : Matrix (Fin (r + 1)) (Fin (r + 1)) K) i j /
                (j.val.factorial : K)) : K[X]).coeff j.val =
              ((B : GL (Fin (r + 1)) K) : Matrix (Fin (r + 1)) (Fin (r + 1)) K) i j /
                (j.val.factorial : K) := by
          intro j
          have hrepr := congrFun
            ((Polynomial.degreeLTEquiv K (r + 1)).apply_symm_apply
              (fun j ↦ ((B : GL (Fin (r + 1)) K) : Matrix (Fin (r + 1)) (Fin (r + 1)) K) i j /
                (j.val.factorial : K))) j
          simpa [Polynomial.degreeLTEquiv] using hrepr
        refine ⟨fun k hk ↦ ?_, ?_⟩
        · have hklt : k < r + 1 := lt_trans hk i.isLt
          rw [PolyDegLE.taylorCoeff_eq_coeff_mul_factorial, hcoeff ⟨k, hklt⟩]
          have hzero : ((B : GL (Fin (r + 1)) K) :
              Matrix (Fin (r + 1)) (Fin (r + 1)) K) i ⟨k, hklt⟩ = 0 :=
            (TauCeti.UpperTriangularGroup.isUpperTriangular B) hk
          simp [hzero]
        · have hfac : (i.val.factorial : K) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i.val)
          rw [PolyDegLE.taylorCoeff_eq_coeff_mul_factorial, hcoeff i,
            div_mul_cancel₀ _ hfac, TauCeti.UpperTriangularGroup.diag_apply_val]⟩⟩⟩
  left_inv u := by
    apply Subtype.ext
    apply taylorMatrix_injective
    ext i j
    simp only [Matrix.GeneralLinearGroup.val_mk'', taylorMatrix_apply]
    have hcoeff : ((Polynomial.degreeLTEquiv K (r + 1)).symm
        (fun j ↦ (u.1 i).taylorCoeff j.val / (j.val.factorial : K)) : K[X]).coeff j.val =
        (u.1 i).taylorCoeff j.val / (j.val.factorial : K) := by
      have hrepr := congrFun
        ((Polynomial.degreeLTEquiv K (r + 1)).apply_symm_apply
          (fun j ↦ (u.1 i).taylorCoeff j.val / (j.val.factorial : K))) j
      simpa [Polynomial.degreeLTEquiv] using hrepr
    have hfac : (j.val.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j.val)
    rw [PolyDegLE.taylorCoeff_eq_coeff_mul_factorial, hcoeff, div_mul_cancel₀ _ hfac]
  right_inv B := by
    apply Subtype.ext
    apply Units.ext
    ext i j
    simp only [Matrix.GeneralLinearGroup.val_mk'', taylorMatrix_apply]
    have hcoeff : ((Polynomial.degreeLTEquiv K (r + 1)).symm
        (fun j ↦ ((B : GL (Fin (r + 1)) K) : Matrix (Fin (r + 1)) (Fin (r + 1)) K) i j /
          (j.val.factorial : K)) : K[X]).coeff j.val =
        ((B : GL (Fin (r + 1)) K) : Matrix (Fin (r + 1)) (Fin (r + 1)) K) i j /
          (j.val.factorial : K) := by
      have hrepr := congrFun
        ((Polynomial.degreeLTEquiv K (r + 1)).apply_symm_apply
          (fun j ↦ ((B : GL (Fin (r + 1)) K) : Matrix (Fin (r + 1)) (Fin (r + 1)) K) i j /
            (j.val.factorial : K))) j
      simpa [Polynomial.degreeLTEquiv] using hrepr
    have hfac : (j.val.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j.val)
    rw [PolyDegLE.taylorCoeff_eq_coeff_mul_factorial, hcoeff, div_mul_cancel₀ _ hfac]

/-- The matrix underlying `normalizedCollectionEquivUpperBorel K r u` is `taylorMatrix u.1`. -/
@[simp]
theorem coe_normalizedCollectionEquivUpperBorel {K : Type*} [Field K] [CharZero K] {r : ℕ}
    (u : {u // u ∈ NormalizedCollectionSet K r}) :
    ((normalizedCollectionEquivUpperBorel K r u : GL (Fin (r + 1)) K) :
        Matrix (Fin (r + 1)) (Fin (r + 1)) K) =
      taylorMatrix u.1 :=
  rfl

/-- Left multiplication by `upperTriangularGroup` preserves `NormalizedCollectionSet K r`. -/
theorem glMulVec_mem_normalizedCollectionSet {K : Type*} [Field K] [CharZero K] {r : ℕ}
    (b : TauCeti.upperTriangularGroup (Fin (r + 1)) K) {u : Fin (r + 1) → PolyDegLE K r}
    (hu : u ∈ NormalizedCollectionSet K r) :
    glMulVec (b : GL (Fin (r + 1)) K) u ∈ NormalizedCollectionSet K r := by
  rcases hu with ⟨c, hc⟩
  refine ⟨fun i ↦ TauCeti.UpperTriangularGroup.diag b i * c i, ⟨fun i ↦ ?_⟩⟩
  have hmat := congrFun (congrFun (taylorMatrix_glMulVec (b : GL (Fin (r + 1)) K) u) i)
  refine ⟨fun k hk ↦ ?_, ?_⟩
  · have hklt : k < r + 1 := lt_trans hk i.isLt
    have hrow := hmat ⟨k, hklt⟩
    rw [taylorMatrix_apply, Matrix.mul_apply] at hrow
    rw [hrow]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rcases lt_or_ge j i with hji | hij
    · rw [(TauCeti.UpperTriangularGroup.isUpperTriangular b) hji, zero_mul]
    · have hk_lt_j : k < j.val := lt_of_lt_of_le hk hij
      rw [taylorMatrix_apply, (hc.normalized j).1 k hk_lt_j, mul_zero]
  · have hrow := hmat i
    rw [taylorMatrix_apply, Matrix.mul_apply] at hrow
    rw [hrow, Finset.sum_eq_single i]
    · simp [TauCeti.UpperTriangularGroup.diag_apply_val, (hc.normalized i).2]
    · intro j _ hji
      rcases lt_trichotomy j i with hlt | rfl | hgt
      · rw [(TauCeti.UpperTriangularGroup.isUpperTriangular b) hlt, zero_mul]
      · exact absurd rfl hji
      · rw [taylorMatrix_apply, (hc.normalized j).1 i.val hgt, mul_zero]
    · intro hi
      exact absurd (Finset.mem_univ i) hi

/-- `normalizedCollectionEquivUpperBorel` is left `upperTriangularGroup`-equivariant. -/
theorem normalizedCollectionEquivUpperBorel_glMulVec {K : Type*} [Field K] [CharZero K] {r : ℕ}
    (b : TauCeti.upperTriangularGroup (Fin (r + 1)) K)
    (u : {u // u ∈ NormalizedCollectionSet K r}) :
    normalizedCollectionEquivUpperBorel K r
        ⟨glMulVec (b : GL (Fin (r + 1)) K) u.1, glMulVec_mem_normalizedCollectionSet b u.2⟩ =
      b * normalizedCollectionEquivUpperBorel K r u := by
  apply Subtype.ext
  apply Units.ext
  simpa using taylorMatrix_glMulVec (b : GL (Fin (r + 1)) K) u.1

end NormalizedCollections

/-! ### 4. Berenstein--Zelevinsky Transformations $A_i(a)$ and Braid Relation (§2.3--§2.4) -/

section BerensteinZelevinskyOps

private lemma phiEmbed_isUpperTriangular {R : Type*} [CommRing R] {n : ℕ}
    (i : Fin (n - 1)) {A : Matrix (Fin 2) (Fin 2) R} (hA : A.IsUpperTriangular) :
    (phiEmbed n i A).IsUpperTriangular := by
  intro r c hcr
  have hcr' : c.val < r.val := hcr
  rw [phiEmbed_def, Matrix.of_apply]
  split_ifs with hr0 hc0 hc1 hr1 hc0' hc1' hrc
  · exfalso; simp only [Fin.ext_iff] at hr0 hc0; omega
  · exfalso; simp only [Fin.ext_iff] at hr0 hc1; omega
  · rfl
  · exact hA (by decide : (0 : Fin 2) < 1)
  · exfalso; simp only [Fin.ext_iff] at hr1 hc1'; omega
  · rfl
  · exfalso; subst hrc; omega
  · rfl

private lemma phiEmbed_matMulVec {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (n : ℕ) (i : Fin (n - 1)) (A : Matrix (Fin 2) (Fin 2) R) (u : Fin n → V) (k : Fin n) :
    let s0 : Fin n := ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le n 1)⟩
    let s1 : Fin n := ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩
    matMulVec (phiEmbed n i A) u k =
      if k = s0 then A 0 0 • u s0 + A 0 1 • u s1
      else if k = s1 then A 1 0 • u s0 + A 1 1 • u s1
      else u k := by
  intro s0 s1
  have hne : s0 ≠ s1 := Fin.ne_of_val_ne (Nat.ne_of_lt (Nat.lt_succ_self i.val))
  rw [matMulVec_apply]
  split_ifs with hk0 hk1
  · subst hk0
    have hs1 : s1 ∈ Finset.univ.erase s0 := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ s0),
      ← Finset.add_sum_erase (Finset.univ.erase s0) _ hs1]
    have hrest : ∑ j ∈ (Finset.univ.erase s0).erase s1,
        phiEmbed n i A s0 j • u j = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hj0 : j ≠ s0 := fun h ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1 h
      have hj1 : j ≠ s1 := fun h ↦ (Finset.mem_erase.mp hj).1 h
      dsimp only [s0, s1] at hj0 hj1 ⊢
      simp [phiEmbed_def, hj0, hj1]
    rw [hrest, add_zero, phiEmbed_apply_fst_fst, phiEmbed_apply_fst_snd]
  · subst hk1
    have hs1 : s1 ∈ Finset.univ.erase s0 := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ s0),
      ← Finset.add_sum_erase (Finset.univ.erase s0) _ hs1]
    have hrest : ∑ j ∈ (Finset.univ.erase s0).erase s1,
        phiEmbed n i A s1 j • u j = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hj0 : j ≠ s0 := fun h ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1 h
      have hj1 : j ≠ s1 := fun h ↦ (Finset.mem_erase.mp hj).1 h
      dsimp only [s0, s1] at hj0 hj1 hne ⊢
      simp [phiEmbed_def, hne.symm, hj0, hj1]
    rw [hrest, add_zero, phiEmbed_apply_snd_fst, phiEmbed_apply_snd_snd]
  · rw [Finset.sum_eq_single k]
    · dsimp only [s0, s1] at hk0 hk1 ⊢
      simp [phiEmbed_def, hk0, hk1]
    · intro j _ hjk
      dsimp only [s0, s1] at hk0 hk1 ⊢
      simp [phiEmbed_def, hk0, hk1, hjk.symm]
    · intro hk
      exact absurd (Finset.mem_univ k) hk

/-- The $2 \times 2$ Berenstein--Zelevinsky matrix with entries `a⁻¹, 1; 0, a`. -/
def bzMat {R : Type*} [CommRing R] (a : Rˣ) : Matrix (Fin 2) (Fin 2) R :=
  !![((a⁻¹ : Rˣ) : R), 1; 0, (a : R)]

/-- Definitional formula for `bzMat`. -/
theorem bzMat_def {R : Type*} [CommRing R] (a : Rˣ) :
    bzMat a = !![((a⁻¹ : Rˣ) : R), 1; 0, (a : R)] :=
  rfl

/-- Entry `(0, 0)` of `bzMat a`. -/
@[simp]
theorem bzMat_apply_00 {R : Type*} [CommRing R] (a : Rˣ) :
    bzMat a 0 0 = ((a⁻¹ : Rˣ) : R) := rfl

/-- Entry `(0, 1)` of `bzMat a`. -/
@[simp]
theorem bzMat_apply_01 {R : Type*} [CommRing R] (a : Rˣ) : bzMat a 0 1 = 1 := rfl

/-- Entry `(1, 0)` of `bzMat a`. -/
@[simp]
theorem bzMat_apply_10 {R : Type*} [CommRing R] (a : Rˣ) : bzMat a 1 0 = 0 := rfl

/-- Entry `(1, 1)` of `bzMat a`. -/
@[simp]
theorem bzMat_apply_11 {R : Type*} [CommRing R] (a : Rˣ) : bzMat a 1 1 = (a : R) := rfl

/-- The Berenstein--Zelevinsky $2 \times 2$ matrix as an element of $GL_2(R)$. -/
def bzMatGL {R : Type*} [CommRing R] (a : Rˣ) : GL (Fin 2) R where
  val := bzMat a
  inv := !![(a : R), -1; 0, ((a⁻¹ : Rˣ) : R)]
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [bzMat_def, Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [bzMat_def, Matrix.mul_apply, Fin.sum_univ_two]

/-- The matrix underlying `bzMatGL a` is `bzMat a`. -/
@[simp]
theorem coe_bzMatGL {R : Type*} [CommRing R] (a : Rˣ) :
    (bzMatGL a : Matrix (Fin 2) (Fin 2) R) = bzMat a :=
  rfl

/-- `bzMatGL a` lies in `TauCeti.upperTriangularGroup (Fin 2) R`. -/
theorem bzMatGL_mem_upperTriangular {R : Type*} [CommRing R] (a : Rˣ) :
    bzMatGL a ∈ TauCeti.upperTriangularGroup (Fin 2) R := by
  rw [TauCeti.UpperTriangularGroup.mem_iff]
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp at hij ⊢

/-- The Berenstein--Zelevinsky transition $A_i(a) \in GL_{r+1}(R)$ embedded via `phiEmbedGL`. -/
def bzOp {R : Type*} [CommRing R] {r : ℕ} (i : Fin r) (a : Rˣ) : GL (Fin (r + 1)) R :=
  phiEmbedGL (r + 1) i (bzMatGL a)

/-- `bzOp i a` lies in `TauCeti.upperTriangularGroup (Fin (r + 1)) R`. -/
theorem bzOp_mem_upperTriangular {R : Type*} [CommRing R] {r : ℕ} (i : Fin r) (a : Rˣ) :
    bzOp i a ∈ TauCeti.upperTriangularGroup (Fin (r + 1)) R := by
  rw [TauCeti.UpperTriangularGroup.mem_iff, bzOp, coe_phiEmbedGL]
  exact phiEmbed_isUpperTriangular (n := r + 1) i
    (TauCeti.UpperTriangularGroup.isUpperTriangular ⟨bzMatGL a, bzMatGL_mem_upperTriangular a⟩)

/-- Action of $A_i(a)$ on a tuple `u : Fin (r + 1) → PolyDegLE K r`. -/
noncomputable def bzOpVec {K : Type*} [CommRing K] {r : ℕ} (i : Fin r) (a : Kˣ)
    (u : Fin (r + 1) → PolyDegLE K r) : Fin (r + 1) → PolyDegLE K r :=
  glMulVec (bzOp i a) u

/-- Explicit coordinate formula for `bzOpVec i a u`. -/
theorem bzOpVec_apply {K : Type*} [CommRing K] {r : ℕ} (i : Fin r) (a : Kˣ)
    (u : Fin (r + 1) → PolyDegLE K r) (k : Fin (r + 1)) :
    bzOpVec i a u k =
      if k = i.castSucc then ((a⁻¹ : Kˣ) : K) • u i.castSucc + u i.succ
      else if k = i.succ then (a : K) • u i.succ
      else u k := by
  rw [bzOpVec, glMulVec_def, bzOp, coe_phiEmbedGL, coe_bzMatGL, phiEmbed_matMulVec]
  have hs0 : (⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le (r + 1) 1)⟩ : Fin (r + 1)) =
      i.castSucc := rfl
  have hs1 : (⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ : Fin (r + 1)) = i.succ := rfl
  simp only [hs0, hs1, bzMat_apply_00, bzMat_apply_01, bzMat_apply_10, bzMat_apply_11,
    one_smul, zero_smul, zero_add]

/-- Value of `bzOpVec i a u` at `i.castSucc`. -/
@[simp]
theorem bzOpVec_apply_castSucc {K : Type*} [CommRing K] {r : ℕ} (i : Fin r) (a : Kˣ)
    (u : Fin (r + 1) → PolyDegLE K r) :
    bzOpVec i a u i.castSucc = ((a⁻¹ : Kˣ) : K) • u i.castSucc + u i.succ := by
  simp [bzOpVec_apply]

/-- Value of `bzOpVec i a u` at `i.succ`. -/
@[simp]
theorem bzOpVec_apply_succ {K : Type*} [CommRing K] {r : ℕ} (i : Fin r) (a : Kˣ)
    (u : Fin (r + 1) → PolyDegLE K r) :
    bzOpVec i a u i.succ = (a : K) • u i.succ := by
  have hne : i.succ ≠ i.castSucc := Fin.ne_of_val_ne (by simp)
  simp [bzOpVec_apply, hne]

/-- Value of `bzOpVec i a u` away from `i.castSucc` and `i.succ`. -/
@[simp]
theorem bzOpVec_apply_of_ne {K : Type*} [CommRing K] {r : ℕ} (i : Fin r) (a : Kˣ)
    (u : Fin (r + 1) → PolyDegLE K r) {k : Fin (r + 1)}
    (hk0 : k ≠ i.castSucc) (hk1 : k ≠ i.succ) :
    bzOpVec i a u k = u k := by
  simp [bzOpVec_apply, hk0, hk1]

/-- `bzOpVec i a` maps `NormalizedCollectionSet K r` into itself. -/
theorem bzOpVec_mem_normalizedCollectionSet {K : Type*} [Field K] [CharZero K] {r : ℕ}
    (i : Fin r) (a : Kˣ) {u : Fin (r + 1) → PolyDegLE K r}
    (hu : u ∈ NormalizedCollectionSet K r) :
    bzOpVec i a u ∈ NormalizedCollectionSet K r :=
  glMulVec_mem_normalizedCollectionSet ⟨bzOp i a, bzOp_mem_upperTriangular i a⟩ hu

private def embed3 {R : Type*} [Zero R] [One R] (n : ℕ) (i : Fin (n - 2))
    (M : Matrix (Fin 3) (Fin 3) R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun r c ↦
    if hr : i.val ≤ r.val ∧ r.val < i.val + 3 then
      if hc : i.val ≤ c.val ∧ c.val < i.val + 3 then
        M ⟨r.val - i.val, by omega⟩ ⟨c.val - i.val, by omega⟩
      else 0
    else if r = c then 1 else 0

private lemma embed3_one {R : Type*} [Semiring R] (n : ℕ) (i : Fin (n - 2)) :
    embed3 n i (1 : Matrix (Fin 3) (Fin 3) R) = 1 := by
  ext r c
  by_cases hr : i.val ≤ r.val ∧ r.val < i.val + 3
  · by_cases hc : i.val ≤ c.val ∧ c.val < i.val + 3
    · simp only [embed3, Matrix.of_apply, Matrix.one_apply, Fin.ext_iff]
      split_ifs <;> first | rfl | omega
    · by_cases hrc : r = c
      · subst hrc; exact absurd hr hc
      · simp [embed3, hr, hc, hrc, Matrix.one_apply]
  · simp [embed3, hr, Matrix.one_apply]

private lemma embed3_mul {R : Type*} [CommRing R] (n : ℕ) (i : Fin (n - 2))
    (M N : Matrix (Fin 3) (Fin 3) R) :
    embed3 n i (M * N) = embed3 n i M * embed3 n i N := by
  ext r c
  rw [embed3, Matrix.of_apply, Matrix.mul_apply]
  by_cases hr : i.val ≤ r.val ∧ r.val < i.val + 3
  · by_cases hc : i.val ≤ c.val ∧ c.val < i.val + 3
    · have hlhs : (if _ : i.val ≤ r.val ∧ r.val < i.val + 3 then
          if _ : i.val ≤ c.val ∧ c.val < i.val + 3 then
            (M * N) ⟨r.val - i.val, by omega⟩ ⟨c.val - i.val, by omega⟩
          else 0 else if r = c then 1 else 0) =
          (M * N) ⟨r.val - i.val, by omega⟩ ⟨c.val - i.val, by omega⟩ := by
        split_ifs
        rfl
      rw [hlhs]
      have hsum : ∑ k : Fin n, embed3 n i M r k * embed3 n i N k c =
          ∑ m : Fin 3, M ⟨r.val - i.val, by omega⟩ m * N m ⟨c.val - i.val, by omega⟩ := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun k : Fin n ↦ i.val ≤ k.val ∧ k.val < i.val + 3)]
        have hzero : ∑ k ∈ Finset.univ.filter
            (fun k : Fin n ↦ ¬(i.val ≤ k.val ∧ k.val < i.val + 3)),
            embed3 n i M r k * embed3 n i N k c = 0 := by
          refine Finset.sum_eq_zero fun k hk ↦ ?_
          have hnk := (Finset.mem_filter.mp hk).2
          simp [embed3, hr, hnk]
        rw [hzero, add_zero]
        have hi := i.isLt
        refine Finset.sum_bij (fun k hk ↦ ⟨k.val - i.val, by
            have hk' := (Finset.mem_filter.mp hk).2; omega⟩)
          (fun k _ ↦ Finset.mem_univ _)
          (fun k₁ hk₁ k₂ hk₂ heq ↦ by
            have h1 := (Finset.mem_filter.mp hk₁).2
            have h2 := (Finset.mem_filter.mp hk₂).2
            ext; have hv := congrArg Fin.val heq; dsimp only at hv; omega)
          (fun m _ ↦ ⟨⟨i.val + m.val, by have hm := m.isLt; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have hm := m.isLt; dsimp only; omega⟩,
            by ext; simp⟩)
          (fun k hk ↦ by
            have hk' := (Finset.mem_filter.mp hk).2
            simp [embed3, hr, hc, hk'])
      rw [hsum, Matrix.mul_apply]
    · have hlhs : (if _ : i.val ≤ r.val ∧ r.val < i.val + 3 then
          if _ : i.val ≤ c.val ∧ c.val < i.val + 3 then
            (M * N) ⟨r.val - i.val, by omega⟩ ⟨c.val - i.val, by omega⟩
          else 0 else if r = c then 1 else 0) = 0 := by
        split_ifs
        rfl
      rw [hlhs]
      refine Eq.symm (Finset.sum_eq_zero fun k _ ↦ ?_)
      by_cases hk : i.val ≤ k.val ∧ k.val < i.val + 3
      · simp [embed3, hk, hc]
      · simp [embed3, hr, hk]
  · by_cases hrc : r = c
    · subst hrc
      have hlhs : (if _ : i.val ≤ r.val ∧ r.val < i.val + 3 then
          if _ : i.val ≤ r.val ∧ r.val < i.val + 3 then
            (M * N) ⟨r.val - i.val, by omega⟩ ⟨r.val - i.val, by omega⟩
          else 0 else if r = r then 1 else 0) = 1 := by
        split_ifs <;> first | rfl | exact absurd rfl ‹_›
      rw [hlhs, Finset.sum_eq_single r]
      · simp [embed3, hr]
      · intro k _ hkr
        simp [embed3, hr, hkr.symm]
      · intro hmem
        exact absurd (Finset.mem_univ r) hmem
    · have hlhs : (if _ : i.val ≤ r.val ∧ r.val < i.val + 3 then
          if _ : i.val ≤ c.val ∧ c.val < i.val + 3 then
            (M * N) ⟨r.val - i.val, by omega⟩ ⟨c.val - i.val, by omega⟩
          else 0 else if r = c then 1 else 0) = 0 := by
        split_ifs
        rfl
      rw [hlhs]
      refine Eq.symm (Finset.sum_eq_zero fun k _ ↦ ?_)
      by_cases hkr : r = k
      · subst hkr
        simp [embed3, hr, hrc]
      · simp [embed3, hr, hkr]

private def embed3Hom {R : Type*} [CommRing R] (n : ℕ) (i : Fin (n - 2)) :
    Matrix (Fin 3) (Fin 3) R →* Matrix (Fin n) (Fin n) R where
  toFun := embed3 n i
  map_one' := embed3_one n i
  map_mul' := embed3_mul n i

private def embed3GL {R : Type*} [CommRing R] (n : ℕ) (i : Fin (n - 2)) :
    GL (Fin 3) R →* GL (Fin n) R :=
  Units.map (embed3Hom n i)

private lemma embed3_phiEmbed_zero {R : Type*} [CommRing R] {r : ℕ}
    (i : Fin r) (hi : i.val + 1 < r) (A : Matrix (Fin 2) (Fin 2) R) :
    embed3 (r + 1) ⟨i.val, by omega⟩ (phiEmbed 3 0 A) = phiEmbed (r + 1) i A := by
  ext a b
  have ha : a.val < r + 1 := a.isLt
  have hb : b.val < r + 1 := b.isLt
  simp only [embed3, phiEmbed_def, Matrix.of_apply]
  split_ifs <;>
    simp only [Fin.ext_iff, Fin.val_zero] at * <;>
    omega

private lemma embed3_phiEmbed_one {R : Type*} [CommRing R] {r : ℕ}
    (i : Fin r) (hi : i.val + 1 < r) (A : Matrix (Fin 2) (Fin 2) R) :
    embed3 (r + 1) ⟨i.val, by omega⟩ (phiEmbed 3 1 A) =
      phiEmbed (r + 1) ⟨i.val + 1, hi⟩ A := by
  ext a b
  have ha : a.val < r + 1 := a.isLt
  have hb : b.val < r + 1 := b.isLt
  simp only [embed3, phiEmbed_def, Matrix.of_apply]
  split_ifs <;>
    simp only [Fin.ext_iff, Fin.val_one] at * <;>
    omega

private lemma embed3GL_bzOp_zero {R : Type*} [CommRing R] {r : ℕ}
    (i : Fin r) (hi : i.val + 1 < r) (a : Rˣ) :
    embed3GL (r + 1) ⟨i.val, by omega⟩ (bzOp (r := 2) 0 a) = bzOp i a := by
  apply Units.ext
  exact embed3_phiEmbed_zero i hi (bzMat a)

private lemma embed3GL_bzOp_one {R : Type*} [CommRing R] {r : ℕ}
    (i : Fin r) (hi : i.val + 1 < r) (a : Rˣ) :
    embed3GL (r + 1) ⟨i.val, by omega⟩ (bzOp (r := 2) 1 a) = bzOp ⟨i.val + 1, hi⟩ a := by
  apply Units.ext
  exact embed3_phiEmbed_one i hi (bzMat a)

/-- The $3 \times 3$ Berenstein--Zelevinsky braid relation $A_1(c) A_2(b) A_1(a) =
A_2(c') A_1(b') A_2(a')$ over any commutative ring `R`. -/
theorem bz_braid_relation_three {R : Type*} [CommRing R] (a b c : Rˣ)
    (h : IsUnit ((a : R) * c + b)) :
    bzOp (r := 2) 0 c * bzOp (r := 2) 1 b * bzOp (r := 2) 0 a =
      bzOp (r := 2) 1 (h.unit * c⁻¹) * bzOp (r := 2) 0 (a * c) *
        bzOp (r := 2) 1 (b * c * h.unit⁻¹) := by
  let s : Rˣ := h.unit
  have hs : (s : R) = (a : R) * c + b := h.unit_spec
  have hLHS : ((bzOp (r := 2) 0 c * bzOp (r := 2) 1 b * bzOp (r := 2) 0 a : GL (Fin 3) R) :
      Matrix (Fin 3) (Fin 3) R) =
      !![((c⁻¹ : Rˣ) : R) * ((a⁻¹ : Rˣ) : R), ((c⁻¹ : Rˣ) : R) + ((b⁻¹ : Rˣ) : R) * (a : R), 1;
         0, (c : R) * ((b⁻¹ : Rˣ) : R) * (a : R), (c : R);
         0, 0, (b : R)] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [bzOp, Matrix.mul_apply, Fin.sum_univ_three, phiEmbed_def, mul_assoc]
  have hRHS : ((bzOp (r := 2) 1 (s * c⁻¹) * bzOp (r := 2) 0 (a * c) *
      bzOp (r := 2) 1 (b * c * s⁻¹) : GL (Fin 3) R) : Matrix (Fin 3) (Fin 3) R) =
      !![(((a * c : Rˣ)⁻¹ : Rˣ) : R), (((b * c * s⁻¹ : Rˣ)⁻¹ : Rˣ) : R), 1;
         0, (((s * c⁻¹ : Rˣ)⁻¹ : Rˣ) : R) * ((a * c : Rˣ) : R) * (((b * c * s⁻¹ : Rˣ)⁻¹ : Rˣ) : R),
           (((s * c⁻¹ : Rˣ)⁻¹ : Rˣ) : R) * ((a * c : Rˣ) : R) + ((b * c * s⁻¹ : Rˣ) : R);
         0, 0, ((s * c⁻¹ : Rˣ) : R) * ((b * c * s⁻¹ : Rˣ) : R)] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [bzOp, Matrix.mul_apply, Fin.sum_univ_three, phiEmbed_def, mul_assoc]
  apply Units.ext
  rw [hLHS, hRHS]
  have hs_inv : (((s * c⁻¹ : Rˣ)⁻¹ : Rˣ) : R) = (c : R) * ((s⁻¹ : Rˣ) : R) := by
    simp [_root_.mul_inv_rev, mul_comm]
  have ha'_inv : (((b * c * s⁻¹ : Rˣ)⁻¹ : Rˣ) : R) =
      (s : R) * ((b⁻¹ : Rˣ) : R) * ((c⁻¹ : Rˣ) : R) := by
    simp [_root_.mul_inv_rev]; ring
  have hs1 : (s : R) * ((s⁻¹ : Rˣ) : R) = 1 := Units.mul_inv s
  have hs2 : ((s⁻¹ : Rˣ) : R) * (s : R) = 1 := Units.inv_mul s
  have hc1 : (c : R) * ((c⁻¹ : Rˣ) : R) = 1 := Units.mul_inv c
  have hc2 : ((c⁻¹ : Rˣ) : R) * (c : R) = 1 := Units.inv_mul c
  ext i j
  fin_cases i <;> fin_cases j
  · simp [_root_.mul_inv_rev, mul_comm]
  · rw [ha'_inv, hs]
    calc ((c⁻¹ : Rˣ) : R) + ((b⁻¹ : Rˣ) : R) * (a : R)
      _ = ((c⁻¹ : Rˣ) : R) * 1 + (a : R) * ((b⁻¹ : Rˣ) : R) * 1 := by ring
      _ = ((c⁻¹ : Rˣ) : R) * ((b : R) * ((b⁻¹ : Rˣ) : R)) +
            (a : R) * ((b⁻¹ : Rˣ) : R) * ((c : R) * ((c⁻¹ : Rˣ) : R)) := by
          rw [Units.mul_inv b, hc1]
      _ = ((a : R) * (c : R) + (b : R)) * ((b⁻¹ : Rˣ) : R) * ((c⁻¹ : Rˣ) : R) := by ring
  · rfl
  · rfl
  · rw [hs_inv, ha'_inv]
    simp only [Units.val_mul]
    calc (c : R) * ((b⁻¹ : Rˣ) : R) * (a : R)
      _ = (c : R) * 1 * ((a : R) * 1 * ((b⁻¹ : Rˣ) : R)) := by ring
      _ = (c : R) * (((s⁻¹ : Rˣ) : R) * (s : R)) *
            ((a : R) * ((c : R) * ((c⁻¹ : Rˣ) : R)) * ((b⁻¹ : Rˣ) : R)) := by rw [hs2, hc1]
      _ = (c : R) * ((s⁻¹ : Rˣ) : R) * ((a : R) * (c : R)) *
            ((s : R) * ((b⁻¹ : Rˣ) : R) * ((c⁻¹ : Rˣ) : R)) := by ring
  · rw [hs_inv]
    simp only [Units.val_mul]
    calc (c : R)
      _ = (c : R) * (((a : R) * (c : R) + (b : R)) * ((s⁻¹ : Rˣ) : R)) := by
          rw [← hs, hs1, mul_one]
      _ = (c : R) * ((s⁻¹ : Rˣ) : R) * ((a : R) * (c : R)) +
            (b : R) * (c : R) * ((s⁻¹ : Rˣ) : R) := by ring
  · rfl
  · rfl
  · simp only [Units.val_mul]
    calc (b : R)
      _ = ((s : R) * ((s⁻¹ : Rˣ) : R)) * (b : R) := by rw [hs1, one_mul]
      _ = ((s : R) * (((c⁻¹ : Rˣ) : R) * (c : R)) * ((s⁻¹ : Rˣ) : R)) * (b : R) := by
          rw [hc2, mul_one]
      _ = (s : R) * ((c⁻¹ : Rˣ) : R) * ((b : R) * (c : R) * ((s⁻¹ : Rˣ) : R)) := by ring

/-- General Berenstein--Zelevinsky braid relation in `GL (Fin (r + 1)) R` at adjacent positions
`i` and `i + 1`. -/
theorem bz_braid_relation {R : Type*} [CommRing R] {r : ℕ} (i : Fin r) (hi : i.val + 1 < r)
    (a b c : Rˣ) (h : IsUnit ((a : R) * c + b)) :
    bzOp i c * bzOp ⟨i.val + 1, hi⟩ b * bzOp i a =
      bzOp ⟨i.val + 1, hi⟩ (h.unit * c⁻¹) * bzOp i (a * c) *
        bzOp ⟨i.val + 1, hi⟩ (b * c * h.unit⁻¹) := by
  have hthree := congrArg (embed3GL (r + 1) ⟨i.val, by omega⟩) (bz_braid_relation_three a b c h)
  simpa only [map_mul, embed3GL_bzOp_zero i hi, embed3GL_bzOp_one i hi] using hthree

/-- Field version of `bz_braid_relation` with nonvanishing hypothesis `(a : K) * c + b ≠ 0`. -/
theorem bz_braid_relation_field {K : Type*} [Field K] {r : ℕ} (i : Fin r) (hi : i.val + 1 < r)
    (a b c : Kˣ) (h : (a : K) * c + b ≠ 0) :
    bzOp i c * bzOp ⟨i.val + 1, hi⟩ b * bzOp i a =
      bzOp ⟨i.val + 1, hi⟩ (Units.mk0 ((a : K) * c + b) h * c⁻¹) * bzOp i (a * c) *
        bzOp ⟨i.val + 1, hi⟩ (b * c * (Units.mk0 ((a : K) * c + b) h)⁻¹) := by
  have hunit : (Ne.isUnit h).unit = Units.mk0 ((a : K) * c + b) h :=
    Units.ext (Ne.isUnit h).unit_spec
  simpa only [hunit] using bz_braid_relation i hi a b c (Ne.isUnit h)

/-- Berenstein--Zelevinsky braid relation for the action `bzOpVec` on polynomial vectors
`Fin (r + 1) → PolyDegLE K r`. -/
theorem bz_braid_relation_vec {K : Type*} [Field K] {r : ℕ} (i : Fin r) (hi : i.val + 1 < r)
    (a b c : Kˣ) (h : (a : K) * c + b ≠ 0) (u : Fin (r + 1) → PolyDegLE K r) :
    bzOpVec i c (bzOpVec ⟨i.val + 1, hi⟩ b (bzOpVec i a u)) =
      bzOpVec ⟨i.val + 1, hi⟩ (Units.mk0 ((a : K) * c + b) h * c⁻¹)
        (bzOpVec i (a * c)
          (bzOpVec ⟨i.val + 1, hi⟩ (b * c * (Units.mk0 ((a : K) * c + b) h)⁻¹) u)) := by
  simp only [bzOpVec, ← glMulVec_mul]
  rw [← mul_assoc (bzOp i c), ← mul_assoc (bzOp ⟨i.val + 1, hi⟩ _),
    bz_braid_relation_field i hi a b c h]

end BerensteinZelevinskyOps

end Papers.arxiv_2601_18039
