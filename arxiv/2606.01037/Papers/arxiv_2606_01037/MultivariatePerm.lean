module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Neranga Fernando, Bhitali Kousik, "A
   further study of polynomial $g_{n,q}$ over finite fields", arXiv:2606.01037 (v1),
   https://arxiv.org/abs/2606.01037. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.FieldTheory.Finite.AdmissibleDiagonal
public import PaperLib.FieldTheory.Finite.AdmissibleGaussSum
public import PaperLib.FieldTheory.Finite.DiagonalPowerSum
public import PaperLib.FieldTheory.Finite.LocalPermDegree
public import PaperLib.FieldTheory.Finite.MultivariatePerm
public import Papers.arxiv_2606_01037.Multivariate

import Mathlib.Data.List.TFAE

/-!
# Permutation and Local Permutation Behaviour of Multivariate $g_{n,q}$ and $g_{n,q}^{(\ell)}$

This module formalizes Section 5 (lines 625–888) of Neranga Fernando and Bhitali Kousik, *A
further study of polynomial $g_{n,q}$ over finite fields* (`arXiv:2606.01037v1`), under standard
Lean axioms, using canonical shared carriers from `Mathlib`, `TauCeti`, and
`PaperLib.FieldTheory.Finite`:

1. **Multivariate PP and LPP background (Theorems 5.1–5.3, Lemma 5.4)**: direct-sum criteria for
   PPs (Lidl–Niederreiter 1972) and LPPs (Gutierrez–Jiménez Urroz 2023), degree bounds for reduced
   LPPs, and outer/inner composition invariance under univariate PPs.
2. **Permutation and local permutation equivalences for $g_{n,q}$ and $f \circ h$ (Propositions
   5.5–5.6, Corollary 5.7, Theorem 5.8)**: proves that $g_{n,q}(X, Y)$ (and general $k$-variate
   $g_{n,q}(X_1, \dots, X_k)$) is an LPP iff it is a PP iff univariate $g_{n,q}(X)$ is a PP, and
   generalizes this `List.TFAE` to any $f(h(X_1, \dots, X_k))$ with $h$ an LPP.
3. **Diagonal-power compositions $g_{n,q}^{(\ell)} = g_{n,q} \circ \sigma_\ell$ (Theorems 5.9,
   5.11; Remark 5.10)**: defines `diagHouPoly`, shows that when $\gcd(\ell, Q - 1) = 1$ the PP and
   LPP properties of $g_{n,q}^{(\ell)}$ are equivalent to $g_{n,q}$ being a PP, and proves that
   $g_{n,q}^{(\ell)}$ is never an LPP when $\gcd(\ell, Q - 1) \neq 1$.
4. **Diagonal equations, $(p, r)$-admissibility, and non-permutation results (Lemmas 5.12, 5.16,
   5.17; Remarks 5.13, 5.19; Propositions 5.14, 5.18, 5.20; Theorem 5.21; Remark 5.22)**:
   formalizes the Jacobi-sum fiber count (with concrete `ZMod 3` disproof of the `J_0` /
   `gcd(k, Q-1)` misprints in Lemma 5.12), exponent GCD reduction, quadratic ($d = 2$) and
   bivariate ($k = 2$) non-permutation results, Oliveira's maximal Weil bound characterization
   (with `ZMod 5` disproof of the unguarded $k = 2$ zero-fiber clause in Lemma 5.16), Coelho's
   unit zero-locus count, $M_k(d)$ parity formulas, the $(p, r)$-admissible non-permutation
   theorem (with `GaloisField 2 2` disproof of the omitted $d > 1$ hypothesis in Proposition
   5.20), Theorem 5.21, and Remark 5.22.
5. **Conjecture 5.23 and Remark 5.24**: proves that the paper's conjecture on $g_{n,q}^{(\ell)}$
   is equivalent to `FiniteField.DiagonalPowerSumPermConjecture` (and follows pointwise whenever
   $\sigma_\ell$ being a PP forces $\gcd(\ell, Q - 1) = 1$).

## Main declarations

- `Papers.arxiv_2606_01037.diagHouPoly`, `Papers.arxiv_2606_01037.eval_diagHouPoly`
- `Papers.arxiv_2606_01037.isLocalPermutation_mvHouPoly_fin_two_iff`,
  `Papers.arxiv_2606_01037.isPermutation_mvHouPoly_fin_two_iff`,
  `Papers.arxiv_2606_01037.isLocalPermutation_mvHouPoly_fin_two_iff_isPermutation`,
  `Papers.arxiv_2606_01037.tfae_isPermutation_comp_isLocalPermutation`
- `Papers.arxiv_2606_01037.tfae_isPermutation_diagHouPoly_of_gcd_eq_one`,
  `Papers.arxiv_2606_01037.not_isLocalPermutation_diagHouPoly_of_gcd_ne_one`
- `Papers.arxiv_2606_01037.not_isPermutation_diagHouPoly_fin_two`,
  `Papers.arxiv_2606_01037.not_isPermutation_diagHouPoly_of_gcd_eq_two`,
  `Papers.arxiv_2606_01037.not_isPermutation_diagHouPoly_of_isPAdmissible`,
  `Papers.arxiv_2606_01037.not_isPermutation_diagHouPoly_of_not_isPermutation_houPoly`
- `Papers.arxiv_2606_01037.lem_5_12_literal_counterexample_zmod_three`,
  `Papers.arxiv_2606_01037.lem_5_16_fin_two_counterexample_zmod_five`,
  `Papers.arxiv_2606_01037.prop_5_20_omitted_d_gt_one_counterexample_galoisField_four`
- `Papers.arxiv_2606_01037.isPermutation_diagHouPoly_iff_of_diagPowerSum_imp`,
  `Papers.arxiv_2606_01037.diagonalPowerSumPermConjecture_iff_diagHouPoly`

## Source correspondence

- `draftMay31.tex` (`arXiv:2606.01037v1`):
  - Section 5, Theorem 5.1 (`\label{T2.2}`, lines 631–636): `isPermutation_directSum_of_or`,
    `isPermutation_directSum_iff_of_prime`.
  - Section 5, Theorem 5.2 (`\label{GJ}`, lines 638–642):
    `isLocalPermutation_directSum_iff`.
  - Section 5, Theorem 5.3 (lines 644–646):
    `totalDegree_le_one_of_isLocalPermutation_card_two_or_three`,
    `totalDegree_le_of_isLocalPermutation_card_ge_three`.
  - Section 5, Lemma 5.4 (`\label{lem 7.6}`, lines 651–659): `isPermutation_comp_outer_iff`,
    `isLocalPermutation_comp_outer_iff`, `isPermutation_comp_inner_iff`,
    `isLocalPermutation_comp_inner_iff`.
  - Section 5, Proposition 5.5 (`\label{prop 7.7}`, lines 663–670):
    `isLocalPermutation_mvHouPoly_iff`, `isLocalPermutation_mvHouPoly_fin_two_iff`.
  - Section 5, Proposition 5.6 (`\label{prop 7.8}`, lines 674–681):
    `isPermutation_mvHouPoly_iff`, `isPermutation_mvHouPoly_fin_two_iff`.
  - Section 5, Corollary 5.7 (`\label{cor 7.9}`, lines 685–687):
    `isLocalPermutation_mvHouPoly_iff_isPermutation`,
    `isLocalPermutation_mvHouPoly_fin_two_iff_isPermutation`.
  - Section 5, Theorem 5.8 (`\label{thm 7.10}`, lines 692–702):
    `tfae_isPermutation_comp_isLocalPermutation`,
    `tfae_isPermutation_comp_isLocalPermutation_fin_two`.
  - Section 5, Definition of $g_{n,q}^{(\ell)}$ (lines 705–706): `diagHouPoly`,
    `diagHouPoly_def`, `eval_diagHouPoly`, `diagHouPoly_one`.
  - Section 5, Theorem 5.9 (`\label{thm 7.11}`, lines 708–713) & Remark 5.10 (lines 716–718):
    `tfae_isPermutation_diagHouPoly_of_gcd_eq_one`,
    `isLocalPermutation_diagHouPoly_iff_of_gcd_eq_one`,
    `isPermutation_diagHouPoly_iff_of_gcd_eq_one`.
  - Section 5, Theorem 5.11 (lines 720–725): `not_isLocalPermutation_diagHouPoly_of_gcd_ne_one`.
  - Section 5, Lemma 5.12 (lines 734–739) & Remark 5.13 (`\label{rmk 7.14}`, lines 741–743):
    `diagonalPointCount_diagPowerSum_eq_jacobiSum`, `lem_5_12_literal_counterexample_zmod_three`,
    `diagonalPointCount_diagPowerSum_eq_gcd_paper`, `isPermutation_diagPowerSum_iff_gcd`.
  - Section 5, Proposition 5.14 (`\label{prop 7.15}`, lines 745–760):
    `diagonalPointCount_diagPowerSum_two_even_paper`,
    `diagonalPointCount_diagPowerSum_two_odd_paper`,
    `not_isPermutation_diagPowerSum_of_gcd_eq_two_paper`.
  - Section 5, Lemma 5.16 (`\label{lem 7.17}`, lines 767–776):
    `abs_diagonalPointCount_sub_eq_iff_isPAdmissible_paper`,
    `diagonalPointCount_fin_two_zero_repaired`, `lem_5_16_fin_two_counterexample_zmod_five`.
  - Section 5, Lemma 5.17 (`\label{lem 7.18}`, lines 778–790):
    `card_units_diagPowerSum_eq_zero_of_isPAdmissible_paper`.
  - Section 5, Proposition 5.18 (`\label{prop 7.19}`, lines 791–799):
    `isPermutation_diagPowerSum_fin_two_iff_paper`.
  - Section 5, Remark 5.19 (`\label{rmk 7.20}`, lines 800–813):
    `balancedZeroSumCount_even_paper`, `balancedZeroSumCount_odd_paper`,
    `balancedZeroSumCount_eq_zero_iff_paper`.
  - Section 5, Proposition 5.20 (`\label{prop 7.21}`, lines 817–859):
    `diagonalPointCount_fin_four_three_zero_paper`,
    `not_isPermutation_diagPowerSum_of_isPAdmissible_paper`,
    `prop_5_20_omitted_d_gt_one_counterexample_galoisField_four`.
  - Section 5, Theorem 5.21 (lines 862–873): `not_isPermutation_diagHouPoly_fin_two`,
    `not_isPermutation_diagHouPoly_of_gcd_eq_two`, `not_isPermutation_diagHouPoly_of_isPAdmissible`.
  - Section 5, Remark 5.22 (lines 876–880):
    `not_isPermutation_diagHouPoly_of_not_isPermutation_houPoly`.
  - Section 5, Conjecture 5.23 (lines 882–884) & Remark 5.24 (lines 886–887):
    `isPermutation_diagHouPoly_iff_of_diagPowerSum_imp`,
    `isPermutation_diagHouPoly_iff_of_conjecture`,
    `diagonalPowerSumPermConjecture_iff_diagHouPoly`.

## Formalization notes

See `Papers/arxiv_2606_01037/README.md` (`## Formalization Notes`) for verified
counterexamples and repairs to Lemma 5.12 (lines 736–738), Lemma 5.16 (line 775), and
Proposition 5.20 (lines 817–819).
-/

public section

namespace Papers.arxiv_2606_01037

open Finset
open scoped Polynomial

/-! ### 1. Multivariate PP and LPP Background (Theorems 5.1–5.3, Lemma 5.4) -/

section Background

/-- Direct-sum sufficiency (Lidl–Niederreiter): if at least one of $g(X_0, \dots, X_{m-1})$ or
$h(X_m, \dots, X_{m+n-1})$ is a permutation polynomial over a finite field $F$, then their direct
sum $g + h$ is a permutation polynomial over $F$. -/
theorem isPermutation_directSum_of_or {F : Type*} [Field F] [Finite F]
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    {g : MvPolynomial (Fin m) F} {h : MvPolynomial (Fin n) F}
    (hgh : g.IsPermutation ∨ h.IsPermutation) :
    (MvPolynomial.rename (Fin.castAdd n) g +
      MvPolynomial.rename (Fin.natAdd m) h).IsPermutation :=
  MvPolynomial.isPermutation_rename_castAdd_add_rename_natAdd_of_or hm hn hgh

/-- Prime-field direct-sum characterization (Lidl–Niederreiter): when $|F|$ is prime, the direct
sum $g(X_0, \dots, X_{m-1}) + h(X_m, \dots, X_{m+n-1})$ is a permutation polynomial over $F$ if and
only if at least one of $g$ or $h$ is a permutation polynomial over $F$. -/
theorem isPermutation_directSum_iff_of_prime {F : Type*} [Field F] [Fintype F]
    (hp : Nat.Prime (Fintype.card F)) {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (g : MvPolynomial (Fin m) F) (h : MvPolynomial (Fin n) F) :
    (MvPolynomial.rename (Fin.castAdd n) g +
      MvPolynomial.rename (Fin.natAdd m) h).IsPermutation ↔
      g.IsPermutation ∨ h.IsPermutation :=
  MvPolynomial.isPermutation_rename_castAdd_add_rename_natAdd_iff_of_prime hp hm hn g h

/-- Direct-sum characterization for local permutation polynomials (Gutierrez–Jiménez Urroz): the
direct sum $g(X_0, \dots, X_{m-1}) + h(X_m, \dots, X_{m+n-1})$ is a local permutation polynomial
over $F$ if and only if both $g$ and $h$ are local permutation polynomials. -/
theorem isLocalPermutation_directSum_iff {F : Type*} [Field F] {m n : ℕ}
    (g : MvPolynomial (Fin m) F) (h : MvPolynomial (Fin n) F) :
    (MvPolynomial.rename (Fin.castAdd n) g +
      MvPolynomial.rename (Fin.natAdd m) h).IsLocalPermutation ↔
      g.IsLocalPermutation ∧ h.IsLocalPermutation :=
  MvPolynomial.isLocalPermutation_rename_castAdd_add_rename_natAdd_iff g h

/-- Linear total-degree bound for small fields (Gutierrez–Jiménez Urroz): over a finite field $F$
with $|F| = 2$ or $|F| = 3$, every reduced local permutation polynomial $f \in F[\sigma]$
($\forall i, \deg_i(f) < |F|$) has total degree at most $1$. -/
theorem totalDegree_le_one_of_isLocalPermutation_card_two_or_three {σ F : Type*}
    [Field F] [Fintype F] (hq : Fintype.card F = 2 ∨ Fintype.card F = 3)
    {f : MvPolynomial σ F} (hred : ∀ i, f.degreeOf i < Fintype.card F)
    (hf : f.IsLocalPermutation) : f.totalDegree ≤ 1 :=
  MvPolynomial.totalDegree_le_one_of_isLocalPermutation hq hred hf

/-- General total-degree bound for local permutation polynomials (Gutierrez–Jiménez Urroz): over a
finite field $F$ with $|F| \ge 3$, every reduced local permutation polynomial
$f \in F[X_0, \dots, X_{k-1}]$ ($\forall i, \deg_i(f) < |F|$) has total degree at most
$k (|F| - 2)$. -/
theorem totalDegree_le_of_isLocalPermutation_card_ge_three {σ F : Type*}
    [Field F] [Fintype F] [Fintype σ] (hq : 3 ≤ Fintype.card F)
    {f : MvPolynomial σ F} (hred : ∀ i, f.degreeOf i < Fintype.card F)
    (hf : f.IsLocalPermutation) :
    f.totalDegree ≤ Fintype.card σ * (Fintype.card F - 2) :=
  MvPolynomial.totalDegree_le_of_isLocalPermutation hq hred hf

private lemma isPermutation_iff_card_mul {σ F : Type*} [Field F] [Finite F]
    [Nonempty σ] [Finite σ] (f : MvPolynomial σ F) :
    f.IsPermutation ↔
      ∀ α : F, Nat.card {x : σ → F // MvPolynomial.eval x f = α} * Nat.card F =
        Nat.card (σ → F) := by
  rw [MvPolynomial.isPermutation_iff]
  let _ : Fintype F := Fintype.ofFinite F
  let _ : Fintype σ := Fintype.ofFinite σ
  have hσ_pos : 0 < Nat.card σ := by
    rw [Nat.card_eq_fintype_card]; exact Fintype.card_pos
  have hF_pos : 0 < Nat.card F := by
    rw [Nat.card_eq_fintype_card]; exact Fintype.card_pos
  have hpow : Nat.card F ^ (Nat.card σ - 1) * Nat.card F = Nat.card (σ → F) := by
    rw [Nat.card_fun, ← pow_succ, Nat.sub_add_cancel hσ_pos]
  refine forall_congr' fun α ↦ ?_
  rw [← hpow]
  exact ⟨fun h ↦ by rw [h], fun h ↦ Nat.mul_right_cancel hF_pos h⟩

/-- Outer composition with a univariate permutation polynomial $h$ preserves and reflects
`MvPolynomial.IsPermutation`. -/
theorem isPermutation_comp_outer_iff {σ F : Type*} [Field F] [Finite F]
    [Nonempty σ] [Finite σ] {g : MvPolynomial σ F} {h : F[X]} (hh : h.IsPermutation) :
    (Polynomial.eval₂ MvPolynomial.C g h).IsPermutation ↔ g.IsPermutation := by
  rw [isPermutation_iff_card_mul, isPermutation_iff_card_mul]
  have hcard : ∀ α : F,
      Nat.card {x : σ → F // MvPolynomial.eval x (Polynomial.eval₂ MvPolynomial.C g h) = α} =
        Nat.card {x : σ → F // MvPolynomial.eval x g = hh.toEquiv.symm α} := fun α ↦ by
    refine Nat.card_congr
      { toFun := fun ⟨x, hx⟩ ↦ ⟨x, by
          rw [MvPolynomial.eval_eval₂_C] at hx
          exact ((hh.toEquiv.symm_apply_eq).mpr hx.symm).symm⟩
        invFun := fun ⟨x, hx⟩ ↦ ⟨x, by
          rw [MvPolynomial.eval_eval₂_C, hx, hh.eval_toEquiv_symm]⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
  simp_rw [hcard]
  exact ⟨fun H β ↦ by simpa using H (hh.toEquiv β), fun H α ↦ H (hh.toEquiv.symm α)⟩

/-- Outer composition with a univariate permutation polynomial $h$ preserves and reflects
`MvPolynomial.IsLocalPermutation`. -/
theorem isLocalPermutation_comp_outer_iff {σ F : Type*} [Field F]
    {g : MvPolynomial σ F} {h : F[X]} (hh : h.IsPermutation) :
    (Polynomial.eval₂ MvPolynomial.C g h).IsLocalPermutation ↔ g.IsLocalPermutation :=
  MvPolynomial.isLocalPermutation_eval₂_C_iff hh

/-- Coordinatewise inner composition with univariate permutation polynomials $h_i$ preserves and
reflects `MvPolynomial.IsPermutation`. -/
theorem isPermutation_comp_inner_iff {σ F : Type*} [Field F] [Finite F]
    [Nonempty σ] [Finite σ] (g : MvPolynomial σ F) (h : σ → F[X])
    (hh : ∀ i, (h i).IsPermutation) :
    (g.bind₁ fun i ↦ Polynomial.aeval (MvPolynomial.X i) (h i)).IsPermutation ↔
      g.IsPermutation := by
  rw [isPermutation_iff_card_mul, isPermutation_iff_card_mul]
  refine forall_congr' fun α ↦ ?_
  have heq :
      Nat.card {x : σ → F //
          MvPolynomial.eval x (g.bind₁ fun i ↦ Polynomial.aeval (MvPolynomial.X i) (h i)) = α} =
        Nat.card {y : σ → F // MvPolynomial.eval y g = α} := by
    refine Nat.card_congr
      { toFun := fun ⟨x, hx⟩ ↦ ⟨fun i ↦ (h i).eval (x i), by
          simpa [MvPolynomial.eval_bind₁_aeval] using hx⟩
        invFun := fun ⟨y, hy⟩ ↦ ⟨fun i ↦ (hh i).toEquiv.symm (y i), by
          simpa [MvPolynomial.eval_bind₁_aeval, Polynomial.IsPermutation.eval_toEquiv_symm]
            using hy⟩
        left_inv := fun ⟨x, _⟩ ↦ Subtype.ext <| funext fun i ↦ (hh i).toEquiv_symm_eval (x i)
        right_inv := fun ⟨y, _⟩ ↦ Subtype.ext <| funext fun i ↦ (hh i).eval_toEquiv_symm (y i) }
  rw [heq]

/-- Coordinatewise inner composition with univariate permutation polynomials $h_i$ preserves and
reflects `MvPolynomial.IsLocalPermutation`. -/
theorem isLocalPermutation_comp_inner_iff {σ F : Type*} [Field F]
    (g : MvPolynomial σ F) (h : σ → F[X]) (hh : ∀ i, (h i).IsPermutation) :
    (g.bind₁ fun i ↦ Polynomial.aeval (MvPolynomial.X i) (h i)).IsLocalPermutation ↔
      g.IsLocalPermutation :=
  MvPolynomial.isLocalPermutation_bind₁_aeval_iff g h hh

end Background

/-! ### 2. Permutation and Local Permutation Equivalences for $g_{n,q}$ (Props 5.5–5.8) -/

section MultivariateHouEquiv

private lemma isLocalPermutation_sum_X {σ F : Type*} [Field F] [Finite F]
    [Nonempty σ] [Fintype σ] :
    (∑ i : σ, MvPolynomial.X i : MvPolynomial σ F).IsLocalPermutation := by
  let _ : Fintype F := Fintype.ofFinite F
  have h1 : (∑ i : σ, MvPolynomial.X i : MvPolynomial σ F) =
      MvPolynomial.diagPowerSum σ F 1 := by
    rw [MvPolynomial.diagPowerSum_one]
  rw [h1, MvPolynomial.isLocalPermutation_diagPowerSum_iff one_pos]
  exact Nat.gcd_one_left _

/-- For any univariate polynomial $f \in F[X]$ and any local permutation polynomial
$h \in F[\sigma]$ ($\sigma$ nonempty and finite) over a finite field $F$, the following are
equivalent: (1) $f$ is a permutation polynomial over $F$, (2) $f(h(X_1, \dots, X_k))$ is a local
permutation polynomial over $F$, and (3) $f(h(X_1, \dots, X_k))$ is a permutation polynomial over
$F$. -/
theorem tfae_isPermutation_comp_isLocalPermutation {σ F : Type*} [Field F] [Finite F]
    [Nonempty σ] [Finite σ] {f : F[X]} {h : MvPolynomial σ F}
    (hh : h.IsLocalPermutation) :
    List.TFAE
      [ f.IsPermutation,
        (Polynomial.eval₂ MvPolynomial.C h f).IsLocalPermutation,
        (Polynomial.eval₂ MvPolynomial.C h f).IsPermutation ] := by
  tfae_have 1 → 2 := fun hf ↦ (MvPolynomial.isLocalPermutation_eval₂_C_iff hf).mpr hh
  tfae_have 2 → 3 := fun hlpp ↦ hlpp.isPermutation
  tfae_have 3 → 1 := fun hpp ↦
    (MvPolynomial.isPermutation_eval₂_C_of_isLocalPermutation hh).mp hpp
  tfae_finish

/-- Bivariate specialization of the outer-composition equivalence: for any $f \in F[X]$ and
bivariate local permutation polynomial $h \in F[X_0, X_1]$, $f$ is a permutation polynomial iff
$f(h(X_0, X_1))$ is a local permutation polynomial iff $f(h(X_0, X_1))$ is a permutation
polynomial. -/
theorem tfae_isPermutation_comp_isLocalPermutation_fin_two {F : Type*} [Field F] [Finite F]
    {f : F[X]} {h : MvPolynomial (Fin 2) F} (hh : h.IsLocalPermutation) :
    List.TFAE
      [ f.IsPermutation,
        (Polynomial.eval₂ MvPolynomial.C h f).IsLocalPermutation,
        (Polynomial.eval₂ MvPolynomial.C h f).IsPermutation ] :=
  tfae_isPermutation_comp_isLocalPermutation hh

/-- For any nonempty finite variable type $\sigma$, the multivariate Hou polynomial
`mvHouPoly σ F q n` is a local permutation polynomial over $F$ if and only if univariate
`houPoly F q n` is a permutation polynomial over $F$. -/
theorem isLocalPermutation_mvHouPoly_iff {σ F : Type*} [Field F] [Finite F]
    [Nonempty σ] [Fintype σ] (q n : ℕ) :
    (mvHouPoly σ F q n).IsLocalPermutation ↔ (houPoly F q n).IsPermutation := by
  rw [mvHouPoly_eq_eval₂_sum_X]
  exact MvPolynomial.isLocalPermutation_eval₂_C_of_isLocalPermutation
    (isLocalPermutation_sum_X (σ := σ) (F := F))

/-- The bivariate Hou polynomial $g_{n,q}(X, Y)$ is a local permutation polynomial over $F$ if and
only if $g_{n,q}(X)$ is a permutation polynomial over $F$. -/
theorem isLocalPermutation_mvHouPoly_fin_two_iff {F : Type*} [Field F] [Finite F] (q n : ℕ) :
    (mvHouPoly (Fin 2) F q n).IsLocalPermutation ↔ (houPoly F q n).IsPermutation :=
  isLocalPermutation_mvHouPoly_iff q n

/-- For any nonempty finite variable type $\sigma$, the multivariate Hou polynomial
`mvHouPoly σ F q n` is a permutation polynomial over $F$ if and only if univariate `houPoly F q n`
is a permutation polynomial over $F$. -/
theorem isPermutation_mvHouPoly_iff {σ F : Type*} [Field F] [Finite F]
    [Nonempty σ] [Fintype σ] (q n : ℕ) :
    (mvHouPoly σ F q n).IsPermutation ↔ (houPoly F q n).IsPermutation := by
  rw [mvHouPoly_eq_eval₂_sum_X]
  exact MvPolynomial.isPermutation_eval₂_C_of_isLocalPermutation
    (isLocalPermutation_sum_X (σ := σ) (F := F))

/-- The bivariate Hou polynomial $g_{n,q}(X, Y)$ is a permutation polynomial over $F$ if and only
if $g_{n,q}(X)$ is a permutation polynomial over $F$. -/
theorem isPermutation_mvHouPoly_fin_two_iff {F : Type*} [Field F] [Finite F] (q n : ℕ) :
    (mvHouPoly (Fin 2) F q n).IsPermutation ↔ (houPoly F q n).IsPermutation :=
  isPermutation_mvHouPoly_iff q n

/-- For any nonempty finite variable type $\sigma$, `mvHouPoly σ F q n` is a local permutation
polynomial over $F$ if and only if it is a permutation polynomial over $F$. -/
theorem isLocalPermutation_mvHouPoly_iff_isPermutation {σ F : Type*} [Field F] [Finite F]
    [Nonempty σ] [Fintype σ] (q n : ℕ) :
    (mvHouPoly σ F q n).IsLocalPermutation ↔ (mvHouPoly σ F q n).IsPermutation :=
  (isLocalPermutation_mvHouPoly_iff q n).trans (isPermutation_mvHouPoly_iff q n).symm

/-- The bivariate Hou polynomial $g_{n,q}(X, Y)$ is a local permutation polynomial over $F$ if and
only if it is a permutation polynomial over $F$. -/
theorem isLocalPermutation_mvHouPoly_fin_two_iff_isPermutation {F : Type*} [Field F] [Finite F]
    (q n : ℕ) :
    (mvHouPoly (Fin 2) F q n).IsLocalPermutation ↔ (mvHouPoly (Fin 2) F q n).IsPermutation :=
  isLocalPermutation_mvHouPoly_iff_isPermutation q n

end MultivariateHouEquiv

/-! ### 3. Diagonal-Power Compositions $g_{n,q}^{(\ell)}$ (Theorems 5.9, 5.11; Remark 5.10) -/

section DiagHouPoly

/-- The diagonal-power Hou polynomial
$g_{n,q}^{(\ell)}(X_1, \dots, X_k) = g_{n,q}\bigl(\sum_{i \in \sigma} X_i^\ell\bigr) \in
R[\sigma]$. -/
@[expose] noncomputable def diagHouPoly (σ R : Type*) [Fintype σ] [CommRing R] (q n ℓ : ℕ) :
    MvPolynomial σ R :=
  Polynomial.eval₂ MvPolynomial.C (MvPolynomial.diagPowerSum σ R ℓ) (houPoly R q n)

/-- Definitional unfolding of `diagHouPoly`. -/
theorem diagHouPoly_def (σ R : Type*) [Fintype σ] [CommRing R] (q n ℓ : ℕ) :
    diagHouPoly σ R q n ℓ =
      Polynomial.eval₂ MvPolynomial.C (MvPolynomial.diagPowerSum σ R ℓ) (houPoly R q n) := rfl

/-- Evaluation of `diagHouPoly` at $x : \sigma \to R$ equals
`(houPoly R q n).eval (∑ i, x i ^ ℓ)`. -/
@[simp]
theorem eval_diagHouPoly {σ R : Type*} [Fintype σ] [CommRing R] (q n ℓ : ℕ) (x : σ → R) :
    MvPolynomial.eval x (diagHouPoly σ R q n ℓ) =
      (houPoly R q n).eval (∑ i : σ, x i ^ ℓ) := by
  rw [diagHouPoly_def, MvPolynomial.eval_eval₂_C, MvPolynomial.eval_diagPowerSum]

/-- At exponent $\ell = 1$, `diagHouPoly σ R q n 1` coincides with `mvHouPoly σ R q n`. -/
@[simp]
theorem diagHouPoly_one (σ R : Type*) [Fintype σ] [CommRing R] (q n : ℕ) :
    diagHouPoly σ R q n 1 = mvHouPoly σ R q n := by
  rw [diagHouPoly_def, MvPolynomial.diagPowerSum_one, mvHouPoly_eq_eval₂_sum_X]

/-- When $0 < \ell$ and $\gcd(\ell, |F| - 1) = 1$, the following are equivalent for nonempty finite
$\sigma$: (1) $g_{n,q}$ is a permutation polynomial over $F$, (2) $g_{n,q}^{(\ell)}$ is a local
permutation polynomial over $F$, and (3) $g_{n,q}^{(\ell)}$ is a permutation polynomial over $F$. -/
theorem tfae_isPermutation_diagHouPoly_of_gcd_eq_one {σ F : Type*} [Field F] [Fintype F]
    [Nonempty σ] [Fintype σ] {q n ℓ : ℕ} (hℓ : 0 < ℓ)
    (hgcd : Nat.gcd ℓ (Fintype.card F - 1) = 1) :
    List.TFAE
      [ (houPoly F q n).IsPermutation,
        (diagHouPoly σ F q n ℓ).IsLocalPermutation,
        (diagHouPoly σ F q n ℓ).IsPermutation ] := by
  have hσ : (MvPolynomial.diagPowerSum σ F ℓ).IsLocalPermutation :=
    (MvPolynomial.isLocalPermutation_diagPowerSum_iff hℓ).mpr hgcd
  rw [diagHouPoly_def]
  exact tfae_isPermutation_comp_isLocalPermutation hσ

/-- If $0 < \ell$ and $\gcd(\ell, |F| - 1) = 1$, then $g_{n,q}^{(\ell)}$ is a local permutation
polynomial over $F$ iff $g_{n,q}$ is a permutation polynomial over $F$. -/
theorem isLocalPermutation_diagHouPoly_iff_of_gcd_eq_one {σ F : Type*} [Field F] [Fintype F]
    [Nonempty σ] [Fintype σ] {q n ℓ : ℕ} (hℓ : 0 < ℓ)
    (hgcd : Nat.gcd ℓ (Fintype.card F - 1) = 1) :
    (diagHouPoly σ F q n ℓ).IsLocalPermutation ↔ (houPoly F q n).IsPermutation :=
  (tfae_isPermutation_diagHouPoly_of_gcd_eq_one hℓ hgcd).out 2 1

/-- If $0 < \ell$ and $\gcd(\ell, |F| - 1) = 1$, then $g_{n,q}^{(\ell)}$ is a permutation
polynomial over $F$ iff $g_{n,q}$ is a permutation polynomial over $F$. -/
theorem isPermutation_diagHouPoly_iff_of_gcd_eq_one {σ F : Type*} [Field F] [Fintype F]
    [Nonempty σ] [Fintype σ] {q n ℓ : ℕ} (hℓ : 0 < ℓ)
    (hgcd : Nat.gcd ℓ (Fintype.card F - 1) = 1) :
    (diagHouPoly σ F q n ℓ).IsPermutation ↔ (houPoly F q n).IsPermutation :=
  (tfae_isPermutation_diagHouPoly_of_gcd_eq_one hℓ hgcd).out 3 1

/-- If $\gcd(\ell, |F| - 1) \neq 1$ and $\sigma$ is nonempty and finite, then $g_{n,q}^{(\ell)}$
is never a local permutation polynomial over $F$. -/
theorem not_isLocalPermutation_diagHouPoly_of_gcd_ne_one {σ F : Type*} [Field F] [Fintype F]
    [Nonempty σ] [Fintype σ] {q n ℓ : ℕ} (hgcd : Nat.gcd ℓ (Fintype.card F - 1) ≠ 1) :
    ¬ (diagHouPoly σ F q n ℓ).IsLocalPermutation := by
  classical
  intro hlpp
  obtain ⟨i₀⟩ := ‹Nonempty σ›
  have hslice := hlpp i₀ (fun _ ↦ 0)
  rw [diagHouPoly_def, MvPolynomial.slicePoly_eval₂_C, MvPolynomial.slicePoly_diagPowerSum]
    at hslice
  set c : F := ∑ _j ∈ Finset.univ.erase i₀, (0 : F) ^ ℓ
  rw [Polynomial.isPermutation_iff] at hslice
  have hfn : (fun x : F ↦ ((houPoly F q n).comp (Polynomial.X ^ ℓ + Polynomial.C c)).eval x) =
      (fun y : F ↦ (houPoly F q n).eval y) ∘ (fun x : F ↦ x ^ ℓ + c) := by
    ext x; simp [Polynomial.eval_comp]
  rw [hfn] at hslice
  have hinj_add : Function.Injective (fun x : F ↦ x ^ ℓ + c) :=
    Function.Injective.of_comp hslice.1
  have hinj_pow : Function.Injective (fun x : F ↦ x ^ ℓ) := fun x y hxy ↦
    hinj_add (by simp [hxy])
  have hbij_pow : Function.Bijective (fun x : F ↦ x ^ ℓ) :=
    Finite.injective_iff_bijective.mp hinj_pow
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
  · have h01 : (0 : F) = 1 := hinj_pow (by simp)
    exact zero_ne_one h01
  · have hXpow : (Polynomial.X ^ ℓ : F[X]).IsPermutation := by
      rw [Polynomial.isPermutation_iff]
      simpa [Polynomial.eval_pow, Polynomial.eval_X] using hbij_pow
    have hcop := (FiniteField.isPermutation_X_pow_iff hℓ).mp hXpow
    rw [Nat.card_eq_fintype_card, Nat.coprime_iff_gcd_eq_one] at hcop
    exact hgcd hcop

/-- Fiber-count reduction: when univariate $g_{n,q}$ is a permutation polynomial over $F$,
$g_{n,q}^{(\ell)}$ is a permutation polynomial over $F$ if and only if $\sigma_\ell$ is a
permutation polynomial over $F$. -/
theorem isPermutation_diagHouPoly_iff_diagPowerSum {σ F : Type*} [Field F] [Finite F]
    [Nonempty σ] [Fintype σ] {q n ℓ : ℕ} (hg : (houPoly F q n).IsPermutation) :
    (diagHouPoly σ F q n ℓ).IsPermutation ↔ (MvPolynomial.diagPowerSum σ F ℓ).IsPermutation := by
  rw [diagHouPoly_def]
  exact isPermutation_comp_outer_iff hg

end DiagHouPoly

/-! ### 4. Diagonal Equations, $(p, r)$-Admissibility, and Theorem 5.21 -/

section DiagonalPermResults

/-- Jacobi-sum expansion for diagonal power sums (Lidl–Niederreiter): for $b \in F$, $0 < k$,
$0 < \ell$, $d = \gcd(\ell, |F| - 1)$, and a multiplicative character $\lambda : F \to \mathbb{C}$
of order $d$, the number of solutions $N$ of $\sigma_\ell(X_0, \dots, X_{k-1}) = b$ in $F^k$ equals
$|F|^{k-1} + \sum_{u \in \{1, \dots, d-1\}^k} J_b(\lambda^{u_0}, \dots, \lambda^{u_{k-1}})$. -/
theorem diagonalPointCount_diagPowerSum_eq_jacobiSum {F : Type*} [Field F] [Fintype F]
    {k ℓ : ℕ} (hk : 0 < k) (hℓ : 0 < ℓ) (b : F)
    {χ₀ : MulChar F ℂ} (hord : orderOf χ₀ = Nat.gcd ℓ (Fintype.card F - 1)) :
    (MulChar.diagonalPointCount (fun _ : Fin k ↦ (1 : F)) (fun _ ↦ ℓ) b : ℂ) =
      (Fintype.card F : ℂ) ^ (k - 1) +
        ∑ u ∈ Fintype.piFinset
            (fun _ : Fin k ↦ Finset.Ico 1 (Nat.gcd ℓ (Fintype.card F - 1))),
          MulChar.multiJacobiFiber b (fun m ↦ χ₀ ^ u m) :=
  FiniteField.diagonalPointCount_diagPowerSum_eq_sum_multiJacobiFiber hk hℓ b hord

local instance instFactPrimeThreeSec5 : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
local instance instFactPrimeTwoSec5 : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
local instance instFactPrimeFiveSec5 : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- Concrete counterexample over `ZMod 3` showing that in the Jacobi-sum fiber count for
$\sigma_\ell = b$:
1. using $\gcd(k, Q - 1)$ instead of $\gcd(\ell, Q - 1)$ at $k = 1, \ell = 2, b = 1$ gives
   $3^0 = 1$, whereas $x_0^2 = 1$ has $2$ solutions in $\mathbb{F}_3$;
2. replacing $J_b$ by $J_0$ at $k = 2, \ell = 2, b = 1$ yields the $b = 0$ count $1$, whereas
   $x_0^2 + x_1^2 = 1$ has $4$ solutions in $\mathbb{F}_3^2$. -/
theorem lem_5_12_literal_counterexample_zmod_three :
    MulChar.diagonalPointCount (fun _ : Fin 1 ↦ (1 : ZMod 3)) (fun _ ↦ 2) 1 = 2 ∧
      MulChar.diagonalPointCount (fun _ : Fin 1 ↦ (1 : ZMod 3)) (fun _ ↦ 2) 1 ≠
        Fintype.card (ZMod 3) ^ (1 - 1) ∧
      MulChar.diagonalPointCount (fun _ : Fin 2 ↦ (1 : ZMod 3)) (fun _ ↦ 2) 1 = 4 ∧
      MulChar.diagonalPointCount (fun _ : Fin 2 ↦ (1 : ZMod 3)) (fun _ ↦ 2) 0 = 1 ∧
      MulChar.diagonalPointCount (fun _ : Fin 2 ↦ (1 : ZMod 3)) (fun _ ↦ 2) 1 ≠
        MulChar.diagonalPointCount (fun _ : Fin 2 ↦ (1 : ZMod 3)) (fun _ ↦ 2) 0 := by
  have h1 : MulChar.diagonalPointCount (fun _ : Fin 1 ↦ (1 : ZMod 3)) (fun _ ↦ 2) 1 = 2 := by
    rw [MulChar.diagonalPointCount_def]; decide
  have h2 : MulChar.diagonalPointCount (fun _ : Fin 2 ↦ (1 : ZMod 3)) (fun _ ↦ 2) 1 = 4 := by
    rw [MulChar.diagonalPointCount_def]; decide
  have h0 : MulChar.diagonalPointCount (fun _ : Fin 2 ↦ (1 : ZMod 3)) (fun _ ↦ 2) 0 = 1 := by
    rw [MulChar.diagonalPointCount_def]; decide
  refine ⟨h1, ?_, h2, h0, ?_⟩
  · rw [h1, ZMod.card]; decide
  · omega

/-- The solution count of $\sigma_\ell = b$ over a finite field $F$ depends on $\ell > 0$ only
through $d = \gcd(\ell, |F| - 1)$. -/
theorem diagonalPointCount_diagPowerSum_eq_gcd_paper {F : Type*} [Field F] [Fintype F]
    (k : ℕ) {ℓ : ℕ} (hℓ : 0 < ℓ) (b : F) :
    MulChar.diagonalPointCount (fun _ : Fin k ↦ (1 : F)) (fun _ ↦ ℓ) b =
      MulChar.diagonalPointCount (fun _ : Fin k ↦ (1 : F))
        (fun _ ↦ Nat.gcd ℓ (Fintype.card F - 1)) b :=
  FiniteField.diagonalPointCount_diagPowerSum_eq_gcd k hℓ b

/-- For $0 < \ell$, $\sigma_\ell$ is a permutation polynomial over $F$ if and only if
$\sigma_{\gcd(\ell, |F| - 1)}$ is a permutation polynomial over $F$. -/
theorem isPermutation_diagPowerSum_iff_gcd {F : Type*} [Field F] [Fintype F]
    {k ℓ : ℕ} (hℓ : 0 < ℓ) :
    (MvPolynomial.diagPowerSum (Fin k) F ℓ).IsPermutation ↔
      (MvPolynomial.diagPowerSum (Fin k) F (Nat.gcd ℓ (Fintype.card F - 1))).IsPermutation := by
  rw [MvPolynomial.isPermutation_diagPowerSum_iff_diagonalPointCount,
    MvPolynomial.isPermutation_diagPowerSum_iff_diagonalPointCount]
  refine forall_congr' fun b ↦ ?_
  rw [FiniteField.diagonalPointCount_diagPowerSum_eq_gcd k hℓ b]

/-- Quadratic even-$k$ fiber count: for even $k > 0$, $2 \mid |F| - 1$, $b \neq 0$, and quadratic
character $\eta$, $N(\sigma_2 = b) = |F|^{k-1} - |F|^{(k-2)/2} \eta((-1)^{k/2})$. -/
theorem diagonalPointCount_diagPowerSum_two_even_paper {F : Type*} [Field F] [Fintype F]
    {k : ℕ} (hk : 0 < k) (hk_even : Even k) (h2 : 2 ∣ Fintype.card F - 1)
    {b : F} (hb : b ≠ 0) {η : MulChar F ℂ} (hord : orderOf η = 2) :
    (MulChar.diagonalPointCount (fun _ : Fin k ↦ (1 : F)) (fun _ ↦ 2) b : ℂ) =
      (Fintype.card F : ℂ) ^ (k - 1) -
        (Fintype.card F : ℂ) ^ ((k - 2) / 2) * η ((-1 : F) ^ (k / 2)) :=
  FiniteField.diagonalPointCount_diagPowerSum_two_of_even hk hk_even h2 hb hord

/-- Quadratic odd-$k$ fiber count: for odd $k$, $2 \mid |F| - 1$, $b \neq 0$, and quadratic
character $\eta$, $N(\sigma_2 = b) = |F|^{k-1} + |F|^{(k-1)/2} \eta((-1)^{(k-1)/2} b)$. -/
theorem diagonalPointCount_diagPowerSum_two_odd_paper {F : Type*} [Field F] [Fintype F]
    {k : ℕ} (hk_odd : Odd k) (h2 : 2 ∣ Fintype.card F - 1)
    {b : F} (hb : b ≠ 0) {η : MulChar F ℂ} (hord : orderOf η = 2) :
    (MulChar.diagonalPointCount (fun _ : Fin k ↦ (1 : F)) (fun _ ↦ 2) b : ℂ) =
      (Fintype.card F : ℂ) ^ (k - 1) +
        (Fintype.card F : ℂ) ^ ((k - 1) / 2) * η ((-1 : F) ^ ((k - 1) / 2) * b) :=
  FiniteField.diagonalPointCount_diagPowerSum_two_of_odd hk_odd h2 hb hord

/-- If $\gcd(\ell, |F| - 1) = 2$ with $0 < k$ and $0 < \ell$, then $\sigma_\ell$ is not a
permutation polynomial over $F$. -/
theorem not_isPermutation_diagPowerSum_of_gcd_eq_two_paper {F : Type*} [Field F] [Fintype F]
    {k ℓ : ℕ} (hk : 0 < k) (hℓ : 0 < ℓ) (hgcd : Nat.gcd ℓ (Fintype.card F - 1) = 2) :
    ¬ (MvPolynomial.diagPowerSum (Fin k) F ℓ).IsPermutation :=
  FiniteField.not_isPermutation_diagPowerSum_of_gcd_eq_two hk hℓ hgcd

/-- Maximal Weil bound characterization (Oliveira): for $|F| = p^s$ (`[CharP F p]`), $d > 2$,
$d \mid |F| - 1$, $k > 2$, and $(k, d) \neq (4, 3)$,
$|N(\sigma_d = 0) - |F|^{k-1}| = M_k(d) (|F| - 1) |F|^{(k-2)/2}$ holds if and only if $s$ is even
and $d$ is $(p, r)$-admissible for some $r > 0$. -/
theorem abs_diagonalPointCount_sub_eq_iff_isPAdmissible_paper {F : Type*} [Field F] [Fintype F]
    {p s d k : ℕ} [CharP F p] (hcard : Fintype.card F = p ^ s)
    (hd : 2 < d) (hdQ : d ∣ Fintype.card F - 1) (hk : 2 < k) (hkd : ¬ (k = 4 ∧ d = 3)) :
    |(MulChar.diagonalPointCount (fun _ : Fin k ↦ (1 : F)) (fun _ ↦ d) 0 : ℝ) -
        (Fintype.card F : ℝ) ^ (k - 1)| =
      (Nat.balancedZeroSumCount d k : ℝ) * ((Fintype.card F : ℝ) - 1) *
        (Fintype.card F : ℝ) ^ (((k : ℝ) - 2) / 2) ↔
      Even s ∧ ∃ r : ℕ, Nat.IsPAdmissible p r d :=
  FiniteField.abs_diagonalPointCount_sub_eq_iff_isPAdmissible hcard hd hdQ hk hkd

/-- Exact bivariate zero-fiber dichotomy: for $0 < d$ and $d \mid |F| - 1$,
$N(x_0^d + x_1^d = 0) = |F| + (|F| - 1)(d - 1)$ when $(-1)^{(|F| - 1)/d} = 1$, and $1$ otherwise. -/
theorem diagonalPointCount_fin_two_zero_repaired {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {d : ℕ} (hd : 0 < d) (hdQ : d ∣ Fintype.card F - 1) :
    MulChar.diagonalPointCount (fun _ : Fin 2 ↦ (1 : F)) (fun _ ↦ d) 0 =
      if (-1 : F) ^ ((Fintype.card F - 1) / d) = 1 then
        Fintype.card F + (Fintype.card F - 1) * (d - 1)
      else 1 :=
  FiniteField.diagonalPointCount_diagPowerSum_fin_two_zero hd hdQ

/-- Concrete counterexample over `ZMod 5` with $d = 4$: $4 \mid 5 - 1$, yet
$N(x_0^4 + x_1^4 = 0) = 1 \neq 5 + 4 \cdot 3$, showing the sign condition $(-1)^{(Q - 1)/d} = 1$
is necessary in the bivariate zero-fiber formula. -/
theorem lem_5_16_fin_two_counterexample_zmod_five :
    MulChar.diagonalPointCount (fun _ : Fin 2 ↦ (1 : ZMod 5)) (fun _ ↦ 4) 0 = 1 ∧
      MulChar.diagonalPointCount (fun _ : Fin 2 ↦ (1 : ZMod 5)) (fun _ ↦ 4) 0 ≠
        Fintype.card (ZMod 5) + (Fintype.card (ZMod 5) - 1) * (4 - 1) :=
  FiniteField.diagonalPointCount_diagPowerSum_fin_two_zero_zmod_five

/-- Unit diagonal zero-locus formula (Coelho): for $|F| = p^s$ (`[CharP F p]`), $d \ge 3$,
$d \mid |F| - 1$, and `Nat.IsPAdmissible p r d`, the number $N^*$ of nonzero-coordinate solutions
of $\sigma_d = 0$ in $(F^\times)^k$ satisfies
$|F| \cdot N^* = (|F| - 1)^k + \frac{|F| - 1}{d} A(d)^k + \frac{(|F| - 1)(d - 1)}{d} B(d)^k$. -/
theorem card_units_diagPowerSum_eq_zero_of_isPAdmissible_paper {F : Type*} [Field F] [Fintype F]
    {p s r d : ℕ} [CharP F p] (hcard : Fintype.card F = p ^ s) (hd : 3 ≤ d)
    (hdQ : d ∣ Fintype.card F - 1) (hadm : Nat.IsPAdmissible p r d) (k : ℕ) :
    (Fintype.card F : ℤ) *
      (Nat.card {x : Fin k → F // (∀ i, x i ≠ 0) ∧ ∑ i, x i ^ d = 0} : ℤ) =
      ((Fintype.card F : ℤ) - 1) ^ k +
        (((Fintype.card F : ℤ) - 1) / (d : ℤ)) *
          (-1 - (-1 : ℤ) ^ (s / (2 * r)) * ((d : ℤ) - 1) * (p : ℤ) ^ (s / 2)) ^ k +
        (((Fintype.card F : ℤ) - 1) * ((d : ℤ) - 1) / (d : ℤ)) *
          (-1 + (-1 : ℤ) ^ (s / (2 * r)) * (p : ℤ) ^ (s / 2)) ^ k :=
  FiniteField.card_units_diagPowerSum_eq_zero_of_isPAdmissible hcard hd hdQ hadm k

/-- Bivariate diagonal power-sum criterion: for $0 < \ell$, $\sigma_\ell(X_0, X_1)$ is a
permutation polynomial over $F$ if and only if $\gcd(\ell, |F| - 1) = 1$. -/
theorem isPermutation_diagPowerSum_fin_two_iff_paper {F : Type*} [Field F] [Fintype F]
    {ℓ : ℕ} (hℓ : 0 < ℓ) :
    (MvPolynomial.diagPowerSum (Fin 2) F ℓ).IsPermutation ↔
      Nat.gcd ℓ (Fintype.card F - 1) = 1 :=
  FiniteField.isPermutation_diagPowerSum_fin_two_iff hℓ

/-- Even-$k$ closed formula for the balanced zero-sum count:
$M_k(d) = 1 + ((d - 1)^k - 1) / d$ for $d \ge 2$ and even $k \ge 1$. -/
theorem balancedZeroSumCount_even_paper {d k : ℕ} (hd : 2 ≤ d) (hk : 1 ≤ k) (heven : Even k) :
    Nat.balancedZeroSumCount d k = 1 + ((d - 1) ^ k - 1) / d :=
  Nat.balancedZeroSumCount_of_even hd hk heven

/-- Odd-$k$ closed formula for the balanced zero-sum count:
$M_k(d) = ((d - 1)^k + 1) / d - 1$ for $d \ge 1$ and odd $k$. -/
theorem balancedZeroSumCount_odd_paper {d k : ℕ} (hd : 1 ≤ d) (hodd : Odd k) :
    Nat.balancedZeroSumCount d k = ((d - 1) ^ k + 1) / d - 1 :=
  Nat.balancedZeroSumCount_of_odd hd hodd

/-- Vanishing characterization for the balanced zero-sum count: for $d \ge 2$ and $k \ge 2$,
$M_k(d) = 0$ if and only if $k$ is odd and $d = 2$. -/
theorem balancedZeroSumCount_eq_zero_iff_paper {d k : ℕ} (hd : 2 ≤ d) (hk : 2 ≤ k) :
    Nat.balancedZeroSumCount d k = 0 ↔ Odd k ∧ d = 2 :=
  Nat.balancedZeroSumCount_eq_zero_iff hd hk

/-- Exact zero-fiber formula for the four-variable cubic case $(k, d) = (4, 3)$:
$N(\sigma_3 = 0) = |F|^3 + 6 |F| (|F| - 1)$ whenever $3 \mid |F| - 1$ and $3$ is
$(p, r)$-admissible. -/
theorem diagonalPointCount_fin_four_three_zero_paper {F : Type*} [Field F] [Fintype F]
    {p s r : ℕ} [CharP F p] (hcard : Fintype.card F = p ^ s)
    (hdQ : 3 ∣ Fintype.card F - 1) (hadm : Nat.IsPAdmissible p r 3) :
    MulChar.diagonalPointCount (fun _ : Fin 4 ↦ (1 : F)) (fun _ ↦ 3) 0 =
      Fintype.card F ^ 3 + 6 * Fintype.card F * (Fintype.card F - 1) :=
  FiniteField.diagonalPointCount_fin_four_three_zero_of_isPAdmissible hcard hdQ hadm

/-- Non-permutation of $(p, r)$-admissible diagonal power sums: if $|F| = p^s$ (`[CharP F p]`),
$k > 2$, $\ell > 0$, and $d = \gcd(\ell, |F| - 1) > 1$ is $(p, r)$-admissible, then
$\sigma_\ell \in F[X_0, \dots, X_{k-1}]$ is never a permutation polynomial over $F$. -/
theorem not_isPermutation_diagPowerSum_of_isPAdmissible_paper {F : Type*} [Field F] [Fintype F]
    {p s r k ℓ : ℕ} [CharP F p] (hcard : Fintype.card F = p ^ s)
    (hk : 2 < k) (hℓ : 0 < ℓ) (hd : 1 < Nat.gcd ℓ (Fintype.card F - 1))
    (hadm : Nat.IsPAdmissible p r (Nat.gcd ℓ (Fintype.card F - 1))) :
    ¬ (MvPolynomial.diagPowerSum (Fin k) F ℓ).IsPermutation :=
  FiniteField.not_isPermutation_diagPowerSum_of_one_lt_gcd_of_isPAdmissible hcard hk hℓ hd hadm

/-- Sharpness witness for the $d > 1$ hypothesis in the $(p, r)$-admissible non-permutation
criterion: over `GaloisField 2 2` ($\mathbb{F}_{2^2}$, even exponent $s = 2$) with $k = 3$ and
$\ell = 1$, $d = \gcd(1, 3) = 1$ is $(2, 1)$-admissible, yet $\sigma_1 = X_0 + X_1 + X_2$ is a
permutation polynomial over $\mathbb{F}_4$. -/
theorem prop_5_20_omitted_d_gt_one_counterexample_galoisField_four :
    Nat.IsPAdmissible 2 1 1 ∧
      (MvPolynomial.diagPowerSum (Fin 3) (GaloisField 2 2) 1).IsPermutation :=
  FiniteField.isPermutation_diagPowerSum_galoisField_four_one

/-- If $g_{n,q}$ is a permutation polynomial over $F$ and $\gcd(\ell, |F| - 1) > 1$ ($0 < \ell$),
then bivariate $g_{n,q}^{(\ell)}(X_0, X_1)$ is not a permutation polynomial over $F$. -/
theorem not_isPermutation_diagHouPoly_fin_two {F : Type*} [Field F] [Fintype F]
    {q n ℓ : ℕ} (hℓ : 0 < ℓ) (hd : 1 < Nat.gcd ℓ (Fintype.card F - 1))
    (hg : (houPoly F q n).IsPermutation) :
    ¬ (diagHouPoly (Fin 2) F q n ℓ).IsPermutation := by
  rw [isPermutation_diagHouPoly_iff_diagPowerSum hg,
    FiniteField.isPermutation_diagPowerSum_fin_two_iff hℓ]
  omega

/-- If $g_{n,q}$ is a permutation polynomial over $F$ and $\gcd(\ell, |F| - 1) = 2$ ($0 < k$,
$0 < \ell$), then $g_{n,q}^{(\ell)}(X_0, \dots, X_{k-1})$ is not a permutation polynomial over
$F$. -/
theorem not_isPermutation_diagHouPoly_of_gcd_eq_two {F : Type*} [Field F] [Fintype F]
    {q n k ℓ : ℕ} (hk : 0 < k) (hℓ : 0 < ℓ) (hd : Nat.gcd ℓ (Fintype.card F - 1) = 2)
    (hg : (houPoly F q n).IsPermutation) :
    ¬ (diagHouPoly (Fin k) F q n ℓ).IsPermutation := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  rw [isPermutation_diagHouPoly_iff_diagPowerSum hg]
  exact FiniteField.not_isPermutation_diagPowerSum_of_gcd_eq_two hk hℓ hd

/-- If $|F| = p^s$ (`[CharP F p]`), $g_{n,q}$ is a permutation polynomial over $F$, $0 < k$,
$0 < \ell$, and $d = \gcd(\ell, |F| - 1) > 2$ is $(p, r)$-admissible (which forces $s$ to be even),
then $g_{n,q}^{(\ell)}(X_0, \dots, X_{k-1})$ is not a permutation polynomial over $F$. -/
theorem not_isPermutation_diagHouPoly_of_isPAdmissible {F : Type*} [Field F] [Fintype F]
    {p s r q n k ℓ : ℕ} [CharP F p] (hcard : Fintype.card F = p ^ s)
    (hk : 0 < k) (hℓ : 0 < ℓ) (hd : 2 < Nat.gcd ℓ (Fintype.card F - 1))
    (hadm : Nat.IsPAdmissible p r (Nat.gcd ℓ (Fintype.card F - 1)))
    (hg : (houPoly F q n).IsPermutation) :
    ¬ (diagHouPoly (Fin k) F q n ℓ).IsPermutation := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  rw [isPermutation_diagHouPoly_iff_diagPowerSum hg]
  rcases Nat.lt_trichotomy k 2 with hk1 | rfl | hk2
  · obtain rfl : k = 1 := by omega
    rw [← MvPolynomial.isPermutation_fin_one_iff]
    have heq : MvPolynomial.uniqueAlgEquiv F (Fin 1) (MvPolynomial.diagPowerSum (Fin 1) F ℓ) =
        Polynomial.X ^ ℓ := by
      simp [MvPolynomial.diagPowerSum_def]
    rw [heq, FiniteField.isPermutation_X_pow_iff hℓ, Nat.card_eq_fintype_card,
      Nat.coprime_iff_gcd_eq_one]
    omega
  · rw [FiniteField.isPermutation_diagPowerSum_fin_two_iff hℓ]
    omega
  · exact FiniteField.not_isPermutation_diagPowerSum_of_isPAdmissible hcard hk2 hℓ hd hadm

/-- If univariate $g_{n,q}$ is not a permutation polynomial over $F$, then for every finite
variable set $\sigma$ and every $\ell \in \mathbb{N}$, $g_{n,q}^{(\ell)}$ is not a permutation
polynomial over $F$ (irrespective of $\gcd(\ell, |F| - 1)$). -/
theorem not_isPermutation_diagHouPoly_of_not_isPermutation_houPoly {σ F : Type*}
    [Field F] [Finite F] [Fintype σ] {q n ℓ : ℕ}
    (hg : ¬ (houPoly F q n).IsPermutation) :
    ¬ (diagHouPoly σ F q n ℓ).IsPermutation := by
  intro hperm
  apply hg
  rw [Polynomial.isPermutation_iff_surjective]
  intro a
  have hfib := MvPolynomial.isPermutation_iff.mp hperm a
  have hpos : 0 < Nat.card {x : σ → F // MvPolynomial.eval x (diagHouPoly σ F q n ℓ) = a} := by
    rw [hfib]
    exact pow_pos (Nat.card_pos (α := F)) _
  obtain ⟨⟨x, hx⟩⟩ := Nat.card_pos_iff.mp hpos
  rw [eval_diagHouPoly] at hx
  exact ⟨∑ i : σ, x i ^ ℓ, hx⟩

end DiagonalPermResults

/-! ### 5. Conjecture 5.23 and Remark 5.24 -/

section ConjectureReduction

/-- Pointwise conjecture reduction: for a given finite field $F$ and $k, \ell > 0$, if
$\sigma_\ell$ being a permutation polynomial over $F$ implies $\gcd(\ell, |F| - 1) = 1$, then
$g_{n,q}^{(\ell)}$ is a permutation polynomial over $F$ iff $\gcd(\ell, |F| - 1) = 1$ and
$g_{n,q}$ is a permutation polynomial over $F$. -/
theorem isPermutation_diagHouPoly_iff_of_diagPowerSum_imp {F : Type*} [Field F] [Fintype F]
    {q n k ℓ : ℕ} (hk : 0 < k) (hℓ : 0 < ℓ)
    (himp : (MvPolynomial.diagPowerSum (Fin k) F ℓ).IsPermutation →
      Nat.gcd ℓ (Fintype.card F - 1) = 1) :
    (diagHouPoly (Fin k) F q n ℓ).IsPermutation ↔
      Nat.gcd ℓ (Fintype.card F - 1) = 1 ∧ (houPoly F q n).IsPermutation := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  constructor
  · intro hperm
    have hg : (houPoly F q n).IsPermutation := by
      by_contra hng
      exact not_isPermutation_diagHouPoly_of_not_isPermutation_houPoly hng hperm
    have hσ : (MvPolynomial.diagPowerSum (Fin k) F ℓ).IsPermutation :=
      (isPermutation_diagHouPoly_iff_diagPowerSum hg).mp hperm
    exact ⟨himp hσ, hg⟩
  · rintro ⟨hgcd, hg⟩
    exact (isPermutation_diagHouPoly_iff_of_gcd_eq_one hℓ hgcd).mpr hg

/-- Conditional characterization of $g_{n,q}^{(\ell)}$ under
`FiniteField.DiagonalPowerSumPermConjecture`: for any finite field $F$ and $k, \ell > 0$,
$g_{n,q}^{(\ell)}$ is a permutation polynomial over $F$ iff $\gcd(\ell, |F| - 1) = 1$ and
$g_{n,q}$ is a permutation polynomial over $F$. -/
theorem isPermutation_diagHouPoly_iff_of_conjecture
    (hconj : FiniteField.DiagonalPowerSumPermConjecture)
    {F : Type*} [Field F] [Fintype F] {q n k ℓ : ℕ} (hk : 0 < k) (hℓ : 0 < ℓ) :
    (diagHouPoly (Fin k) F q n ℓ).IsPermutation ↔
      Nat.gcd ℓ (Fintype.card F - 1) = 1 ∧ (houPoly F q n).IsPermutation :=
  isPermutation_diagHouPoly_iff_of_diagPowerSum_imp hk hℓ
    (hconj.isPermutation_iff hk hℓ).mp

private lemma isPermutation_houPoly_two_three (F : Type*) [Field F] :
    (houPoly F 2 3).IsPermutation := by
  have h1 : houPoly F 2 1 = -1 := by simpa using houPoly_pred (R := F) (q := 2) (by decide)
  have h2 : houPoly F 2 2 = -1 := by
    rw [houPoly_of_ge (by decide) (le_refl 2), show 2 - 2 = 0 by rfl, houPoly_zero F (by decide),
      mul_zero, zero_add, h1]
  have h3 : houPoly F 2 3 = Polynomial.C (-1 : F) * Polynomial.X + Polynomial.C (-1 : F) := by
    rw [houPoly_of_ge (by decide) (by decide), show 3 - 2 = 1 by rfl, h1, h2]
    simp
  rw [h3]
  exact isUnit_one.neg.isPermutation_C_mul_X_add_C (-1 : F)

/-- Exact logical equivalence between `FiniteField.DiagonalPowerSumPermConjecture` and the
conjectured permutation characterization for diagonal-power Hou polynomials $g_{n,q}^{(\ell)}$. -/
theorem diagonalPowerSumPermConjecture_iff_diagHouPoly :
    FiniteField.DiagonalPowerSumPermConjecture ↔
      ∀ (F : Type) [Field F] [Fintype F] (q n k ℓ : ℕ), 0 < k → 0 < ℓ →
        ((diagHouPoly (Fin k) F q n ℓ).IsPermutation ↔
          Nat.gcd ℓ (Fintype.card F - 1) = 1 ∧ (houPoly F q n).IsPermutation) := by
  constructor
  · intro hconj F _ _ q n k ℓ hk hℓ
    exact isPermutation_diagHouPoly_iff_of_conjecture hconj hk hℓ
  · intro hhou
    rw [FiniteField.diagonalPowerSumPermConjecture_iff]
    intro F _ _ k ℓ hk hℓ
    have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
    have hg : (houPoly F 2 3).IsPermutation := isPermutation_houPoly_two_three F
    have hspec := hhou F 2 3 k ℓ hk hℓ
    rw [isPermutation_diagHouPoly_iff_diagPowerSum hg] at hspec
    simpa only [hg, and_true] using hspec

end ConjectureReduction

end Papers.arxiv_2606_01037
