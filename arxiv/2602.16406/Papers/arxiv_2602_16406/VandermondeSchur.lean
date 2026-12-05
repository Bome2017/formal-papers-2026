module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zuo Ye, Yuling Li, Zhaojun Lan, Gennian Ge,
   "Bounds and Constructions of Codes for Ordered Composite DNA Sequences", arXiv:2602.16406
   (v1), https://arxiv.org/abs/2602.16406. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SymmetricFunction.HookContent
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Vandermonde
public import Papers.arxiv_2602_16406.Defs
public import TauCeti.Combinatorics.Young.OfRowLens

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Rev
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.MvPolynomial.Symmetric.Alternant
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Bialternant

/-!
# Schur Polynomials and Vandermonde Submatrix Invertibility

Formalization of Section 5.2 of *Bounds and Constructions of Codes for Ordered Composite DNA
Sequences* (`arXiv:2602.16406v1`): semistandard Young tableaux (`TauCeti.BoundedSSYT`), Schur
polynomials (`TauCeti.diagramSchurPoly`), generalized Vandermonde matrices `genVandermondeMatrix`,
Jacobi's bialternant division identity, the Weyl dimension bound on bounded tableaux, the prime
threshold function `subvanBound`, and invertibility over `ZMod p` of every square submatrix of the
$t \times k$ Vandermonde-type matrix $((c + 1)^r)_{0 \le r < t,\, 0 \le c < k}$ when
$p > f(k, t)$.

## Main declarations

* `shapeDiagram`: Young diagram associated to an antitone tuple `lam : Fin s → ℕ`.
* `card_boundedSSYT_shapeDiagram_zero`, `diagramSchurPoly_shapeDiagram_eq_sum`,
  `eval_diagramSchurPoly_shapeDiagram`, `diagramSchurPoly_shapeDiagram_zero`,
  `card_boundedSSYT_hook_two_one_zero`, `diagramSchurPoly_hook_two_one_zero`: connections between
  bounded semistandard tableaux, Schur polynomials, and the `(2, 1, 0)` hook example.
* `genVandermondeMatrix`, `det_genVandermondeMatrix`, `det_genVandermondeMatrix_eq_mul_vandermonde`:
  generalized Vandermonde determinant factorization $\det V_{\bm{\lambda}} = s_{\bm{\lambda}} \cdot
  \det V_0$.
* `card_boundedSSYT_mul_prod_sub_eq_prod_betaNumber_sub`, `card_boundedSSYT_le_pow_choose_two`,
  `eval_diagramSchurPoly_pos_and_le`: Weyl dimension formula over $\mathbb{N}$ and upper bound
  $|\mathcal{T}(s, \bm{\lambda})| \le t^{\binom{s}{2}}$ yielding
  $0 < s_{\bm{\lambda}}(x) \le t^{\binom{s}{2}} k^{s(t - s)}$.
* `subvanOptIndex`, `subvanStepBound`, `subvanBound`, `subvanStepBound_le_subvanBound`,
  `le_subvanBound_self`: threshold function $f(k, t)$ and unimodal maximization over
  $0 \le s < t$.
* `vandermondeRectMatrix`, `subVandermondeMatrix`, `det_subVandermondeMatrix_ne_zero`,
  `isUnit_det_subVandermondeMatrix`, `isUnit_subVandermondeMatrix`,
  `det_transpose_subVandermondeMatrix_ne_zero`, `isUnit_det_transpose_subVandermondeMatrix`,
  `isUnit_submatrix_vandermondeRectMatrix_of_injective`,
  `det_subVandermondeMatrix_bertrandPrime_ne_zero`: invertibility of all $s \times s$
  Vandermonde-type submatrices over $\mathbb{F}_p$ for primes $p > f(k, t)$.

## Source correspondence

* `main.tex`, Section 5.2 (lines 974–1124):
  * `\label{def_sst}` (lines 974–986): `shapeDiagram`, `TauCeti.BoundedSSYT`,
    `TauCeti.BoundedSSYT.weight`, `card_boundedSSYT_shapeDiagram_zero`.
  * `\label{example_sst}` (lines 988–1028): `card_boundedSSYT_hook_two_one_zero`.
  * `\label{def_schur}` (lines 1030–1036) & Example (lines 1038–1043):
    `diagramSchurPoly_shapeDiagram_eq_sum`, `eval_diagramSchurPoly_shapeDiagram`,
    `diagramSchurPoly_shapeDiagram_zero`, `diagramSchurPoly_hook_two_one_zero`.
  * `\label{lem_schurdivision}` (lines 1046–1060): `genVandermondeMatrix`,
    `det_genVandermondeMatrix`, `det_genVandermondeMatrix_eq_mul_vandermonde`.
  * `\label{lem_subvanmatrix}` (lines 1062–1124): `subvanOptIndex`, `subvanBound`,
    `det_subVandermondeMatrix_ne_zero`, `isUnit_subVandermondeMatrix`,
    `det_transpose_subVandermondeMatrix_ne_zero`.

## Formalization notes

None for Section 5.2.
-/

@[expose] public section

namespace Papers.arxiv_2602_16406

open Finset MvPolynomial

/-! ### 1. Semistandard Young tableaux and Schur polynomials -/

section TableauxAndSchur

/-- Young diagram attached to a weakly decreasing tuple of row lengths `lam : Fin s → ℕ`. -/
def shapeDiagram {s : ℕ} (lam : Fin s → ℕ) (hlam : Antitone lam) : YoungDiagram :=
  YoungDiagram.ofRowLensFin lam hlam

theorem shapeDiagram_def {s : ℕ} (lam : Fin s → ℕ) (hlam : Antitone lam) :
    shapeDiagram lam hlam = YoungDiagram.ofRowLensFin lam hlam :=
  rfl

@[simp]
theorem shapeDiagram_rowLen {s : ℕ} (lam : Fin s → ℕ) (hlam : Antitone lam) (i : Fin s) :
    (shapeDiagram lam hlam).rowLen i = lam i :=
  YoungDiagram.rowLen_ofRowLensFin lam hlam i

@[simp]
theorem shapeDiagram_rowLen_eq_zero_of_le {s : ℕ} (lam : Fin s → ℕ) (hlam : Antitone lam)
    {i : ℕ} (hi : s ≤ i) : (shapeDiagram lam hlam).rowLen i = 0 :=
  YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le lam hlam hi

/-- A Young diagram built from `Fin s` row lengths has at most `s` nonempty rows. -/
theorem shapeDiagram_colLen_zero_le {s : ℕ} (lam : Fin s → ℕ) (hlam : Antitone lam) :
    (shapeDiagram lam hlam).colLen 0 ≤ s :=
  YoungDiagram.colLen_zero_ofRowLensFin_le lam hlam

@[simp]
theorem shapeDiagram_card {s : ℕ} (lam : Fin s → ℕ) (hlam : Antitone lam) :
    (shapeDiagram lam hlam).card = ∑ i : Fin s, lam i :=
  YoungDiagram.card_ofRowLensFin lam hlam

@[simp]
theorem shapeDiagram_zero (s : ℕ) :
    shapeDiagram (0 : Fin s → ℕ) antitone_const = ⊥ := by
  refine YoungDiagram.rowLen_injective (funext fun i ↦ ?_)
  by_cases hi : i < s
  · simpa using shapeDiagram_rowLen (0 : Fin s → ℕ) antitone_const ⟨i, hi⟩
  · rw [shapeDiagram_rowLen_eq_zero_of_le _ _ (not_lt.mp hi), YoungDiagram.rowLen_bot]

/-- The highest-weight tableau witnesses nonemptiness of `TauCeti.BoundedSSYT s μ` whenever
`μ.colLen 0 ≤ s`. -/
theorem nonempty_boundedSSYT_of_colLen_le {s : ℕ} {μ : YoungDiagram} (hμ : μ.colLen 0 ≤ s) :
    Nonempty (TauCeti.BoundedSSYT s μ) := by
  refine ⟨⟨SemistandardYoungTableau.highestWeight μ, fun i j hij ↦ ?_⟩⟩
  rw [SemistandardYoungTableau.highestWeight_apply, ite_eq_left hij]
  exact lt_of_lt_of_le (YoungDiagram.lt_colLen_zero_of_mem hij) hμ

/-- Bounded semistandard tableaux of shape `shapeDiagram lam hlam` are always nonempty. -/
theorem nonempty_boundedSSYT_shapeDiagram {s : ℕ} (lam : Fin s → ℕ) (hlam : Antitone lam) :
    Nonempty (TauCeti.BoundedSSYT s (shapeDiagram lam hlam)) :=
  nonempty_boundedSSYT_of_colLen_le (shapeDiagram_colLen_zero_le lam hlam)

/-- For the zero shape `(0, ..., 0)`, there is a unique bounded semistandard tableau. -/
theorem card_boundedSSYT_shapeDiagram_zero (s : ℕ) :
    Nat.card (TauCeti.BoundedSSYT s (shapeDiagram (0 : Fin s → ℕ) antitone_const)) = 1 := by
  rw [shapeDiagram_zero, Nat.card_eq_one_iff_unique]
  exact ⟨inferInstance, ⟨default⟩⟩

/-- Schur polynomial expansion as a sum of weight monomials over `TauCeti.BoundedSSYT`. -/
theorem diagramSchurPoly_shapeDiagram_eq_sum {s : ℕ} (R : Type*) [CommSemiring R]
    (lam : Fin s → ℕ) (hlam : Antitone lam) :
    TauCeti.diagramSchurPoly s R (shapeDiagram lam hlam) =
      ∑ T : TauCeti.BoundedSSYT s (shapeDiagram lam hlam),
        MvPolynomial.monomial (TauCeti.BoundedSSYT.weight T) 1 :=
  TauCeti.diagramSchurPoly_eq_sum s R (shapeDiagram lam hlam)

/-- Evaluation of the Schur polynomial of shape `shapeDiagram lam hlam` as the tableau sum
$\sum_T \prod_i x_i^{\mu_T(i)}$. -/
theorem eval_diagramSchurPoly_shapeDiagram {s : ℕ} {R : Type*} [CommSemiring R]
    (lam : Fin s → ℕ) (hlam : Antitone lam) (x : Fin s → R) :
    MvPolynomial.eval x (TauCeti.diagramSchurPoly s R (shapeDiagram lam hlam)) =
      ∑ T : TauCeti.BoundedSSYT s (shapeDiagram lam hlam),
        ∏ i : Fin s, x i ^ TauCeti.BoundedSSYT.weight T i :=
  TauCeti.eval_diagramSchurPoly x

/-- The Schur polynomial of the zero shape `(0, ..., 0)` is `1`. -/
theorem diagramSchurPoly_shapeDiagram_zero (s : ℕ) (R : Type*) [CommSemiring R] :
    TauCeti.diagramSchurPoly s R (shapeDiagram (0 : Fin s → ℕ) antitone_const) = 1 := by
  rw [shapeDiagram_zero, TauCeti.diagramSchurPoly_bot]

end TableauxAndSchur

/-! ### 2. Generalized Vandermonde matrices and division by Vandermonde -/

section SchurDivision

/-- Generalized Vandermonde matrix $V_{\bm{\lambda}}(x_0, \dots, x_{s-1})$ whose $(r, c)$ entry is
$x_c^{\lambda_{s - 1 - r} + r}$. -/
def genVandermondeMatrix {s : ℕ} {R : Type*} [CommRing R]
    (lam : Fin s → ℕ) (x : Fin s → R) : Matrix (Fin s) (Fin s) R :=
  Matrix.of fun r c ↦ x c ^ (lam r.rev + r.val)

@[simp]
theorem genVandermondeMatrix_apply {s : ℕ} {R : Type*} [CommRing R]
    (lam : Fin s → ℕ) (x : Fin s → R) (r c : Fin s) :
    genVandermondeMatrix lam x r c = x c ^ (lam r.rev + r.val) :=
  rfl

/-- At `lam = 0`, `genVandermondeMatrix` is the transpose of `Matrix.vandermonde x`. -/
theorem genVandermondeMatrix_zero_eq_transpose_vandermonde {s : ℕ} {R : Type*} [CommRing R]
    (x : Fin s → R) :
    genVandermondeMatrix (0 : Fin s → ℕ) x = Matrix.transpose (Matrix.vandermonde x) := by
  ext r c
  simp [Matrix.vandermonde]

/-- The determinant of $V_{(0, \dots, 0)}(x)$ equals $\det(\mathrm{vandermonde}\, x)$. -/
theorem det_genVandermondeMatrix_zero {s : ℕ} {R : Type*} [CommRing R] (x : Fin s → R) :
    (genVandermondeMatrix (0 : Fin s → ℕ) x).det = (Matrix.vandermonde x).det := by
  rw [genVandermondeMatrix_zero_eq_transpose_vandermonde, Matrix.det_transpose]

private lemma eval_alternant_eq_det {s : ℕ} {R : Type*} [CommRing R]
    (α : Fin s → ℕ) (x : Fin s → R) :
    MvPolynomial.eval x (TauCeti.alternant (Fin s) R α) =
      (Matrix.of fun r c : Fin s ↦ x c ^ α r).det := by
  rw [TauCeti.alternant_def, RingHom.map_det, ← Matrix.det_transpose]
  congr 1
  ext r c
  simp

/-- **Generalized Vandermonde division identity**:
$\det V_{\bm{\lambda}}(x) = s_{\bm{\lambda}}(x) \cdot \det V_0(x)$ over any commutative ring `R`. -/
theorem det_genVandermondeMatrix {s : ℕ} {R : Type*} [CommRing R]
    (lam : Fin s → ℕ) (hlam : Antitone lam) (x : Fin s → R) :
    (genVandermondeMatrix lam x).det =
      MvPolynomial.eval x (TauCeti.diagramSchurPoly s R (shapeDiagram lam hlam)) *
        (genVandermondeMatrix (0 : Fin s → ℕ) x).det := by
  set μ := shapeDiagram lam hlam
  have hbialt := TauCeti.diagramSchurPoly_mul_alternant (R := R) s μ
    (shapeDiagram_colLen_zero_le lam hlam)
  have hsign := congrArg (Equiv.Perm.sign (Fin.revPerm (n := s)) • ·) hbialt
  rw [← mul_smul_comm, ← TauCeti.alternant_comp_perm, ← TauCeti.alternant_comp_perm] at hsign
  have hα0 : ((fun j : Fin s ↦ s - 1 - (j : ℕ)) ∘ Fin.revPerm) = fun j : Fin s ↦ j.val := by
    funext j
    simp only [Function.comp_apply, Fin.revPerm_apply, Fin.val_rev]
    have hj := j.isLt
    omega
  have hα1 : ((fun j : Fin s ↦ μ.betaNumber s (j : ℕ)) ∘ Fin.revPerm) =
      fun j : Fin s ↦ lam j.rev + j.val := by
    funext j
    simp only [Function.comp_apply, Fin.revPerm_apply, YoungDiagram.betaNumber_def, μ]
    rw [shapeDiagram_rowLen]
    have hrev : (j.rev : ℕ) = s - (j.val + 1) := Fin.val_rev j
    have hj := j.isLt
    omega
  rw [hα0, hα1] at hsign
  have hev := congrArg (MvPolynomial.eval x) hsign
  rw [map_mul, eval_alternant_eq_det, eval_alternant_eq_det] at hev
  simpa [genVandermondeMatrix] using hev.symm

/-- Generalized Vandermonde determinant as Schur evaluation times the standard Vandermonde
determinant. -/
theorem det_genVandermondeMatrix_eq_mul_vandermonde {s : ℕ} {R : Type*} [CommRing R]
    (lam : Fin s → ℕ) (hlam : Antitone lam) (x : Fin s → R) :
    (genVandermondeMatrix lam x).det =
      MvPolynomial.eval x (TauCeti.diagramSchurPoly s R (shapeDiagram lam hlam)) *
        (Matrix.vandermonde x).det := by
  rw [det_genVandermondeMatrix lam hlam x, det_genVandermondeMatrix_zero]

end SchurDivision

/-! ### 3. Weyl dimension product and upper bound on bounded tableaux -/

section TableauBounds

private lemma prod_content_mul_prod_sub_eq_prod_factorial {s : ℕ} {μ : YoungDiagram}
    (hμ : μ.colLen 0 ≤ s) :
    (∏ c ∈ μ.cells, (s + c.2 - c.1)) *
        (∏ i ∈ Finset.range s, ∏ j ∈ Finset.Ico (i + 1) s, (j - i)) =
      ∏ i ∈ Finset.range s, Nat.factorial (μ.betaNumber s i) := by
  rw [YoungDiagram.prod_cells_eq_prod_range μ hμ, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  have hi' : i < s := Finset.mem_range.mp hi
  have hIco : ∏ j ∈ Finset.Ico (i + 1) s, (j - i) = Nat.factorial (s - 1 - i) := by
    rw [Finset.prod_Ico_eq_prod_range]
    have hlen : s - (i + 1) = s - 1 - i := by omega
    rw [hlen, ← Finset.prod_range_add_one_eq_factorial]
    exact Finset.prod_congr rfl fun m _ ↦ by omega
  have hrow : ∏ j ∈ Finset.range (μ.rowLen i), (s + j - i) =
      ∏ j ∈ Finset.range (μ.rowLen i), ((s - 1 - i) + j + 1) := by
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    omega
  rw [hIco, hrow, ← Finset.prod_range_add_one_eq_factorial (s - 1 - i), mul_comm,
    ← Finset.prod_range_add (fun m ↦ m + 1) (s - 1 - i) (μ.rowLen i),
    Finset.prod_range_add_one_eq_factorial]
  congr 1
  rw [YoungDiagram.betaNumber_def]
  omega

/-- **Weyl dimension product formula in $\mathbb{N}$**: for any Young diagram `μ` with at most `s`
rows (`μ.colLen 0 ≤ s`),
$\mathrm{Nat.card}(\mathrm{BoundedSSYT}\, s\, \mu) \cdot \prod_{0 \le i < j < s} (j - i) =
\prod_{0 \le i < j < s} (\beta_i - \beta_j)$. -/
theorem card_boundedSSYT_mul_prod_sub_eq_prod_betaNumber_sub {s : ℕ} {μ : YoungDiagram}
    (hμ : μ.colLen 0 ≤ s) :
    Nat.card (TauCeti.BoundedSSYT s μ) *
        (∏ i ∈ Finset.range s, ∏ j ∈ Finset.Ico (i + 1) s, (j - i)) =
      ∏ i ∈ Finset.range s, ∏ j ∈ Finset.Ico (i + 1) s,
        (μ.betaNumber s i - μ.betaNumber s j) := by
  have hhook_pos : 0 < ∏ c ∈ μ.cells, μ.hookLength c := YoungDiagram.prod_hookLength_pos μ
  refine Nat.eq_of_mul_eq_mul_right hhook_pos ?_
  calc (Nat.card (TauCeti.BoundedSSYT s μ) *
          ∏ i ∈ Finset.range s, ∏ j ∈ Finset.Ico (i + 1) s, (j - i)) *
          ∏ c ∈ μ.cells, μ.hookLength c
      = (Nat.card (TauCeti.BoundedSSYT s μ) * ∏ c ∈ μ.cells, μ.hookLength c) *
          ∏ i ∈ Finset.range s, ∏ j ∈ Finset.Ico (i + 1) s, (j - i) := by ring
    _ = (∏ c ∈ μ.cells, (s + c.2 - c.1)) *
          ∏ i ∈ Finset.range s, ∏ j ∈ Finset.Ico (i + 1) s, (j - i) := by
        rw [TauCeti.card_boundedSSYT_mul_prod_hookLength hμ]
    _ = ∏ i ∈ Finset.range s, Nat.factorial (μ.betaNumber s i) :=
        prod_content_mul_prod_sub_eq_prod_factorial hμ
    _ = (∏ c ∈ μ.cells, μ.hookLength c) *
          ∏ i ∈ Finset.range s, ∏ j ∈ Finset.Ico (i + 1) s,
            (μ.betaNumber s i - μ.betaNumber s j) :=
        (YoungDiagram.prod_hookLength_mul_prod_betaNumber_sub_eq_prod_factorial μ hμ).symm
    _ = (∏ i ∈ Finset.range s, ∏ j ∈ Finset.Ico (i + 1) s,
            (μ.betaNumber s i - μ.betaNumber s j)) *
          ∏ c ∈ μ.cells, μ.hookLength c := by ring

/-- Antitone verification for the hook shape `(2, 1, 0)`. -/
theorem hookTwoOneZero_antitone : Antitone (![2, 1, 0] : Fin 3 → ℕ) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all

/-- Example: the hook shape `(2, 1, 0)` has `8` semistandard Young tableaux over `{0, 1, 2}`. -/
theorem card_boundedSSYT_hook_two_one_zero :
    Nat.card (TauCeti.BoundedSSYT 3 (shapeDiagram ![2, 1, 0] hookTwoOneZero_antitone)) = 8 := by
  set μ := shapeDiagram (s := 3) ![2, 1, 0] hookTwoOneZero_antitone
  have hweyl := card_boundedSSYT_mul_prod_sub_eq_prod_betaNumber_sub (s := 3) (μ := μ)
    (shapeDiagram_colLen_zero_le (s := 3) ![2, 1, 0] hookTwoOneZero_antitone)
  have hr0 : μ.rowLen 0 = 2 :=
    shapeDiagram_rowLen (s := 3) ![2, 1, 0] hookTwoOneZero_antitone 0
  have hr1 : μ.rowLen 1 = 1 :=
    shapeDiagram_rowLen (s := 3) ![2, 1, 0] hookTwoOneZero_antitone 1
  have hr2 : μ.rowLen 2 = 0 :=
    shapeDiagram_rowLen (s := 3) ![2, 1, 0] hookTwoOneZero_antitone 2
  have hb0 : μ.betaNumber 3 0 = 4 := by rw [YoungDiagram.betaNumber_def, hr0]
  have hb1 : μ.betaNumber 3 1 = 2 := by rw [YoungDiagram.betaNumber_def, hr1]
  have hb2 : μ.betaNumber 3 2 = 0 := by rw [YoungDiagram.betaNumber_def, hr2]
  have hIco1 : Finset.Ico 1 3 = {1, 2} := by decide
  have hIco2 : Finset.Ico 2 3 = {2} := by decide
  have hIco3 : Finset.Ico 3 3 = ∅ := by decide
  have hden : (∏ i ∈ Finset.range 3, ∏ j ∈ Finset.Ico (i + 1) 3, (j - i)) = 2 := by decide
  have hnum : (∏ i ∈ Finset.range 3, ∏ j ∈ Finset.Ico (i + 1) 3,
      (μ.betaNumber 3 i - μ.betaNumber 3 j)) = 16 := by
    rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ,
      Finset.prod_range_zero, one_mul]
    norm_num [hIco1, hIco2, hIco3, hb0, hb1, hb2]
  rw [hden, hnum] at hweyl
  change Nat.card (TauCeti.BoundedSSYT 3 μ) * 2 = 16 at hweyl
  omega

/-- Example: $s_{(2, 1, 0)}(x_0, x_1, x_2) = x_0^2 x_1 + x_0^2 x_2 + x_0 x_1^2 + 2 x_0 x_1 x_2 +
x_0 x_2^2 + x_1^2 x_2 + x_1 x_2^2$. -/
theorem diagramSchurPoly_hook_two_one_zero (R : Type*) [CommSemiring R] :
    TauCeti.diagramSchurPoly 3 R (shapeDiagram ![2, 1, 0] hookTwoOneZero_antitone) =
      X 0 ^ 2 * X 1 + X 0 ^ 2 * X 2 + X 0 * X 1 ^ 2 + 2 * (X 0 * X 1 * X 2) +
        X 0 * X 2 ^ 2 + X 1 ^ 2 * X 2 + X 1 * X 2 ^ 2 := by
  set μ := shapeDiagram ![2, 1, 0] hookTwoOneZero_antitone
  have hZ : TauCeti.diagramSchurPoly 3 ℤ μ =
      X 0 ^ 2 * X 1 + X 0 ^ 2 * X 2 + X 0 * X 1 ^ 2 + 2 * (X 0 * X 1 * X 2) +
        X 0 * X 2 ^ 2 + X 1 ^ 2 * X 2 + X 1 * X 2 ^ 2 := by
    have hbialt := TauCeti.diagramSchurPoly_mul_alternant (R := ℤ) 3 μ
      (shapeDiagram_colLen_zero_le _ _)
    have hne : TauCeti.alternant (Fin 3) ℤ (fun j : Fin 3 ↦ 3 - 1 - (j : ℕ)) ≠ 0 :=
      TauCeti.alternant_ne_zero_of_injective (TauCeti.injective_staircase 3)
    refine mul_right_cancel₀ hne ?_
    rw [hbialt]
    have hr0 : μ.rowLen 0 = 2 := shapeDiagram_rowLen ![2, 1, 0] hookTwoOneZero_antitone 0
    have hr1 : μ.rowLen 1 = 1 := shapeDiagram_rowLen ![2, 1, 0] hookTwoOneZero_antitone 1
    have hr2 : μ.rowLen 2 = 0 := shapeDiagram_rowLen ![2, 1, 0] hookTwoOneZero_antitone 2
    simp only [TauCeti.alternant_def, Matrix.det_fin_three, Matrix.of_apply,
      YoungDiagram.betaNumber_def, Fin.val_zero, Fin.val_one, Fin.val_two]
    rw [hr0, hr1, hr2]
    ring
  have hN : TauCeti.diagramSchurPoly 3 ℕ μ =
      X 0 ^ 2 * X 1 + X 0 ^ 2 * X 2 + X 0 * X 1 ^ 2 + 2 * (X 0 * X 1 * X 2) +
        X 0 * X 2 ^ 2 + X 1 ^ 2 * X 2 + X 1 * X 2 ^ 2 := by
    refine MvPolynomial.map_injective (Nat.castRingHom ℤ) Nat.cast_injective ?_
    rw [TauCeti.map_diagramSchurPoly]
    simpa [map_add, map_mul, map_pow] using hZ
  have hR := congrArg (MvPolynomial.map (Nat.castRingHom R)) hN
  rw [TauCeti.map_diagramSchurPoly] at hR
  simpa [map_add, map_mul, map_pow] using hR

private lemma prod_const_Ico_eq_pow_choose_two (s t : ℕ) :
    (∏ i ∈ Finset.range s, ∏ _j ∈ Finset.Ico (i + 1) s, t) = t ^ s.choose 2 := by
  simp only [Finset.prod_const, Nat.card_Ico, Finset.prod_pow_eq_pow_sum]
  congr 1
  have href : ∑ i ∈ Finset.range s, (s - (i + 1)) = ∑ i ∈ Finset.range s, (s - 1 - i) :=
    Finset.sum_congr rfl fun i _ ↦ by omega
  rw [href, Finset.sum_range_reflect (fun i ↦ i) s, Finset.sum_range_id, Nat.choose_two_right]

/-- Upper bound $|\mathcal{T}(s, \bm{\lambda})| \le t^{\binom{s}{2}}$ whenever `1 ≤ s ≤ t`,
`μ.colLen 0 ≤ s`, and `μ.rowLen 0 ≤ t - s`. -/
theorem card_boundedSSYT_le_pow_choose_two {s t : ℕ} {μ : YoungDiagram}
    (hs : 1 ≤ s) (hst : s ≤ t) (hμ_col : μ.colLen 0 ≤ s) (hμ_row : μ.rowLen 0 ≤ t - s) :
    Nat.card (TauCeti.BoundedSSYT s μ) ≤ t ^ s.choose 2 := by
  have hpos_den : 0 < ∏ i ∈ Finset.range s, ∏ j ∈ Finset.Ico (i + 1) s, (j - i) := by
    refine Finset.prod_pos fun i _ ↦ Finset.prod_pos fun j hj ↦ ?_
    have hj' := (Finset.mem_Ico.mp hj).1
    omega
  refine Nat.le_of_mul_le_mul_right ?_ hpos_den
  rw [card_boundedSSYT_mul_prod_sub_eq_prod_betaNumber_sub hμ_col,
    ← prod_const_Ico_eq_pow_choose_two s t]
  have hmul : (∏ i ∈ Finset.range s, ∏ _j ∈ Finset.Ico (i + 1) s, t) *
        (∏ i ∈ Finset.range s, ∏ j ∈ Finset.Ico (i + 1) s, (j - i)) =
      ∏ i ∈ Finset.range s, ∏ j ∈ Finset.Ico (i + 1) s, t * (j - i) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ (Finset.prod_mul_distrib).symm
  rw [hmul]
  refine Finset.prod_le_prod fun i hi ↦ Finset.prod_le_prod fun j hj ↦ ?_
  have hi_lt : i < s := Finset.mem_range.mp hi
  obtain ⟨hij, hj_lt⟩ := Finset.mem_Ico.mp hj
  have hrow_anti : μ.rowLen j ≤ μ.rowLen i := μ.rowLen_anti i j (by omega)
  have hrow_top : μ.rowLen i ≤ t - s := (μ.rowLen_anti 0 i (Nat.zero_le i)).trans hμ_row
  have hbeta_eq : μ.betaNumber s i - μ.betaNumber s j = μ.rowLen i - μ.rowLen j + (j - i) := by
    rw [YoungDiagram.betaNumber_def, YoungDiagram.betaNumber_def]
    omega
  rw [hbeta_eq]
  have hdiff_pos : 1 ≤ j - i := by omega
  calc μ.rowLen i - μ.rowLen j + (j - i)
      ≤ (t - s) + (j - i) := by omega
    _ ≤ (t - s) * (j - i) + (j - i) := Nat.add_le_add_right (Nat.le_mul_of_pos_right _ hdiff_pos) _
    _ = (t - s + 1) * (j - i) := by ring
    _ ≤ t * (j - i) := Nat.mul_le_mul_right _ (by omega)

/-- For `1 ≤ s ≤ t`, shape `lam` bounded by `t - s`, and `1 ≤ x r ≤ k`, the Schur polynomial
evaluation $s_{\bm{\lambda}}(x)$ satisfies $0 < s_{\bm{\lambda}}(x) \le t^{\binom{s}{2}}
k^{s(t - s)}$ in $\mathbb{N}$. -/
theorem eval_diagramSchurPoly_pos_and_le {s t k : ℕ} (hs : 1 ≤ s) (hst : s ≤ t)
    (hk : 1 ≤ k) (lam : Fin s → ℕ) (hlam : Antitone lam) (hlam_top : ∀ r : Fin s, lam r ≤ t - s)
    (x : Fin s → ℕ) (hx_pos : ∀ r : Fin s, 1 ≤ x r) (hx_le : ∀ r : Fin s, x r ≤ k) :
    0 < MvPolynomial.eval x (TauCeti.diagramSchurPoly s ℕ (shapeDiagram lam hlam)) ∧
      MvPolynomial.eval x (TauCeti.diagramSchurPoly s ℕ (shapeDiagram lam hlam)) ≤
        t ^ s.choose 2 * k ^ (s * (t - s)) := by
  set μ := shapeDiagram lam hlam
  rw [eval_diagramSchurPoly_shapeDiagram]
  have hterm_pos : ∀ T : TauCeti.BoundedSSYT s μ,
      1 ≤ ∏ r : Fin s, x r ^ TauCeti.BoundedSSYT.weight T r := fun T ↦
    Finset.prod_pos fun r _ ↦ Nat.pow_pos (hx_pos r)
  have hsum_card : (shapeDiagram lam hlam).card ≤ s * (t - s) := by
    rw [shapeDiagram_card]
    calc ∑ r : Fin s, lam r
        ≤ ∑ _r : Fin s, (t - s) := Finset.sum_le_sum fun r _ ↦ hlam_top r
      _ = s * (t - s) := by simp
  have hterm_le : ∀ T : TauCeti.BoundedSSYT s μ,
      ∏ r : Fin s, x r ^ TauCeti.BoundedSSYT.weight T r ≤ k ^ (s * (t - s)) := by
    intro T
    calc ∏ r : Fin s, x r ^ TauCeti.BoundedSSYT.weight T r
        ≤ ∏ r : Fin s, k ^ TauCeti.BoundedSSYT.weight T r :=
          Finset.prod_le_prod fun r _ ↦ Nat.pow_le_pow_left (hx_le r) _
      _ = k ^ (∑ r : Fin s, TauCeti.BoundedSSYT.weight T r) := by
          rw [Finset.prod_pow_eq_pow_sum]
      _ = k ^ μ.card := by rw [TauCeti.BoundedSSYT.sum_weight]
      _ ≤ k ^ (s * (t - s)) := Nat.pow_le_pow_right hk hsum_card
  constructor
  · obtain ⟨T₀⟩ := nonempty_boundedSSYT_shapeDiagram lam hlam
    refine lt_of_lt_of_le (hterm_pos T₀) ?_
    exact Finset.single_le_sum
      (f := fun T : TauCeti.BoundedSSYT s μ ↦ ∏ r : Fin s, x r ^ TauCeti.BoundedSSYT.weight T r)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ T₀)
  · have hrow_le : μ.rowLen 0 ≤ t - s := by
      have h0 : (⟨0, hs⟩ : Fin s).val = 0 := rfl
      rw [← h0, shapeDiagram_rowLen]
      exact hlam_top ⟨0, hs⟩
    have hcard_le : Fintype.card (TauCeti.BoundedSSYT s μ) ≤ t ^ s.choose 2 := by
      rw [← Nat.card_eq_fintype_card]
      exact card_boundedSSYT_le_pow_choose_two hs hst (shapeDiagram_colLen_zero_le lam hlam) hrow_le
    calc ∑ T : TauCeti.BoundedSSYT s μ, ∏ r : Fin s, x r ^ TauCeti.BoundedSSYT.weight T r
        ≤ ∑ _T : TauCeti.BoundedSSYT s μ, k ^ (s * (t - s)) :=
          Finset.sum_le_sum fun T _ ↦ hterm_le T
      _ = Fintype.card (TauCeti.BoundedSSYT s μ) * k ^ (s * (t - s)) := by simp
      _ ≤ t ^ s.choose 2 * k ^ (s * (t - s)) := Nat.mul_le_mul_right _ hcard_le

end TableauBounds

/-! ### 4. Threshold function $f(k, t)$ and unimodal maximization -/

section PrimeThreshold

/-- Optimal index $s_0 = \min\{\lfloor (t - 1)\ln k / (2\ln k - \ln t) \rfloor + 1, t - 1\}$ in
the definition of `subvanBound`. -/
noncomputable def subvanOptIndex (k t : ℕ) : ℕ :=
  min (Nat.floor (((t : ℝ) - 1) * Real.log k / (2 * Real.log k - Real.log t)) + 1) (t - 1)

/-- Coarse Schur bound $F(s) = t^{\binom{s}{2}} k^{s(t - s)}$. -/
def subvanStepBound (k t s : ℕ) : ℕ :=
  t ^ s.choose 2 * k ^ (s * (t - s))

/-- Threshold function $f(k, t)$ for primes guaranteeing invertibility of all $s \times s$
submatrices ($1 \le s \le t$) of the $t \times k$ Vandermonde-type matrix. -/
noncomputable def subvanBound (k t : ℕ) : ℕ :=
  if t = 2 then k
  else if t = 3 then 2 * k
  else subvanStepBound k t (subvanOptIndex k t)

theorem subvanOptIndex_def (k t : ℕ) :
    subvanOptIndex k t =
      min (Nat.floor (((t : ℝ) - 1) * Real.log k / (2 * Real.log k - Real.log t)) + 1)
        (t - 1) :=
  rfl

theorem subvanStepBound_def (k t s : ℕ) :
    subvanStepBound k t s = t ^ s.choose 2 * k ^ (s * (t - s)) :=
  rfl

@[simp]
theorem subvanBound_two (k : ℕ) : subvanBound k 2 = k := by
  simp [subvanBound]

@[simp]
theorem subvanBound_three (k : ℕ) : subvanBound k 3 = 2 * k := by
  simp [subvanBound]

theorem subvanBound_of_four_le {k t : ℕ} (ht : 4 ≤ t) :
    subvanBound k t = subvanStepBound k t (subvanOptIndex k t) := by
  have ht2 : t ≠ 2 := by omega
  have ht3 : t ≠ 3 := by omega
  simp [subvanBound, ht2, ht3]

theorem one_le_subvanOptIndex {k t : ℕ} (ht : 4 ≤ t) : 1 ≤ subvanOptIndex k t := by
  rw [subvanOptIndex_def]
  exact le_min (Nat.succ_le_succ (Nat.zero_le _)) (by omega)

theorem subvanOptIndex_le {k t : ℕ} : subvanOptIndex k t ≤ t - 1 :=
  min_le_right _ _

private lemma log_subvan_denom_pos {k t : ℕ} (ht : 4 ≤ t) (hkt : t ≤ k) :
    0 < Real.log (t : ℝ) ∧ 0 < Real.log (k : ℝ) ∧
      0 < 2 * Real.log (k : ℝ) - Real.log (t : ℝ) := by
  have ht1 : (1 : ℝ) < t := by exact_mod_cast (by omega : 1 < t)
  have hk1 : (1 : ℝ) < k := by exact_mod_cast (by omega : 1 < k)
  have ht_pos : 0 < Real.log (t : ℝ) := Real.log_pos ht1
  have hk_pos : 0 < Real.log (k : ℝ) := Real.log_pos hk1
  have hle : Real.log (t : ℝ) ≤ Real.log (k : ℝ) :=
    Real.log_le_log (by exact_mod_cast (by omega : 0 < t)) (by exact_mod_cast hkt)
  exact ⟨ht_pos, hk_pos, by linarith⟩

private lemma subvanStepBound_step_le {k t s : ℕ} (ht : 4 ≤ t) (hkt : t ≤ k) (hs : s + 1 < t)
    (hsr : (s : ℝ) ≤ ((t : ℝ) - 1) * Real.log k / (2 * Real.log k - Real.log t)) :
    subvanStepBound k t s ≤ subvanStepBound k t (s + 1) := by
  rw [subvanStepBound_def, subvanStepBound_def]
  have hch : (s + 1).choose 2 = s.choose 2 + s := by
    rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
  rw [hch, pow_add]
  by_cases hmid : 2 * s + 1 ≤ t
  · have hexp : (s + 1) * (t - (s + 1)) = s * (t - s) + (t - (2 * s + 1)) := by
      zify [show s ≤ t by omega, show s + 1 ≤ t by omega, hmid]
      ring
    rw [hexp, pow_add]
    calc t ^ s.choose 2 * k ^ (s * (t - s))
        = (t ^ s.choose 2 * k ^ (s * (t - s))) * (1 * 1) := by ring
      _ ≤ (t ^ s.choose 2 * k ^ (s * (t - s))) * (t ^ s * k ^ (t - (2 * s + 1))) := by
          refine Nat.mul_le_mul_left _ (Nat.mul_le_mul ?_ ?_)
          · exact Nat.one_le_pow _ _ (by omega)
          · exact Nat.one_le_pow _ _ (by omega)
      _ = t ^ s.choose 2 * t ^ s * (k ^ (s * (t - s)) * k ^ (t - (2 * s + 1))) := by ring
  · have hmid' : t < 2 * s + 1 := not_le.mp hmid
    have hexp : s * (t - s) = (s + 1) * (t - (s + 1)) + (2 * s + 1 - t) := by
      zify [show s ≤ t by omega, show s + 1 ≤ t by omega, hmid'.le]
      ring
    rw [hexp, pow_add]
    obtain ⟨ht_log, hk_log, hden⟩ := log_subvan_denom_pos ht hkt
    have hmul_le : (s : ℝ) * (2 * Real.log k - Real.log t) ≤ ((t : ℝ) - 1) * Real.log k :=
      (le_div_iff₀ hden).mp hsr
    have hlog_ineq : ((2 * s + 1 - t : ℕ) : ℝ) * Real.log k ≤ (s : ℝ) * Real.log t := by
      have hcast : ((2 * s + 1 - t : ℕ) : ℝ) = 2 * (s : ℝ) + 1 - (t : ℝ) := by
        rw [Nat.cast_sub hmid'.le]
        push_cast
        ring
      rw [hcast]
      linarith
    have hpow_le : k ^ (2 * s + 1 - t) ≤ t ^ s := by
      have hreal : ((k ^ (2 * s + 1 - t) : ℕ) : ℝ) ≤ ((t ^ s : ℕ) : ℝ) := by
        rw [Nat.cast_pow, Nat.cast_pow,
          ← Real.log_le_log_iff (pow_pos (by exact_mod_cast (by omega : 0 < k)) _)
            (pow_pos (by exact_mod_cast (by omega : 0 < t)) _),
          Real.log_pow, Real.log_pow]
        exact hlog_ineq
      exact_mod_cast hreal
    calc t ^ s.choose 2 * (k ^ ((s + 1) * (t - (s + 1))) * k ^ (2 * s + 1 - t))
        = (t ^ s.choose 2 * k ^ ((s + 1) * (t - (s + 1)))) * k ^ (2 * s + 1 - t) := by ring
      _ ≤ (t ^ s.choose 2 * k ^ ((s + 1) * (t - (s + 1)))) * t ^ s :=
          Nat.mul_le_mul_left _ hpow_le
      _ = t ^ s.choose 2 * t ^ s * k ^ ((s + 1) * (t - (s + 1))) := by ring

private lemma subvanStepBound_succ_step_le {k t s : ℕ} (ht : 4 ≤ t) (hkt : t ≤ k) (hs : s + 1 < t)
    (hsr : ((t : ℝ) - 1) * Real.log k / (2 * Real.log k - Real.log t) < s) :
    subvanStepBound k t (s + 1) ≤ subvanStepBound k t s := by
  rw [subvanStepBound_def, subvanStepBound_def]
  have hch : (s + 1).choose 2 = s.choose 2 + s := by
    rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
  rw [hch, pow_add]
  obtain ⟨ht_log, hk_log, hden⟩ := log_subvan_denom_pos ht hkt
  have hmul_lt : ((t : ℝ) - 1) * Real.log k < (s : ℝ) * (2 * Real.log k - Real.log t) :=
    (div_lt_iff₀ hden).mp hsr
  have hmid : t < 2 * s + 1 := by
    by_contra hle
    have hle' : (2 * (s : ℝ) + 1) ≤ t := by exact_mod_cast not_lt.mp hle
    have hcontr : (s : ℝ) * (2 * Real.log k - Real.log t) ≤ ((t : ℝ) - 1) * Real.log k := by
      have h1 : 2 * (s : ℝ) ≤ (t : ℝ) - 1 := by linarith
      nlinarith
    linarith
  have hexp : s * (t - s) = (s + 1) * (t - (s + 1)) + (2 * s + 1 - t) := by
    zify [show s ≤ t by omega, show s + 1 ≤ t by omega, hmid.le]
    ring
  rw [hexp, pow_add]
  have hlog_ineq : (s : ℝ) * Real.log t ≤ ((2 * s + 1 - t : ℕ) : ℝ) * Real.log k := by
    have hcast : ((2 * s + 1 - t : ℕ) : ℝ) = 2 * (s : ℝ) + 1 - (t : ℝ) := by
      rw [Nat.cast_sub hmid.le]
      push_cast
      ring
    rw [hcast]
    linarith
  have hpow_le : t ^ s ≤ k ^ (2 * s + 1 - t) := by
    have hreal : ((t ^ s : ℕ) : ℝ) ≤ ((k ^ (2 * s + 1 - t) : ℕ) : ℝ) := by
      rw [Nat.cast_pow, Nat.cast_pow,
        ← Real.log_le_log_iff (pow_pos (by exact_mod_cast (by omega : 0 < t)) _)
          (pow_pos (by exact_mod_cast (by omega : 0 < k)) _),
        Real.log_pow, Real.log_pow]
      exact hlog_ineq
    exact_mod_cast hreal
  calc t ^ s.choose 2 * t ^ s * k ^ ((s + 1) * (t - (s + 1)))
      = (t ^ s.choose 2 * k ^ ((s + 1) * (t - (s + 1)))) * t ^ s := by ring
    _ ≤ (t ^ s.choose 2 * k ^ ((s + 1) * (t - (s + 1)))) * k ^ (2 * s + 1 - t) :=
        Nat.mul_le_mul_left _ hpow_le
    _ = t ^ s.choose 2 * (k ^ ((s + 1) * (t - (s + 1))) * k ^ (2 * s + 1 - t)) := by ring

/-- For `t ≥ 4` and `t ≤ k`, the coarse bound $F(s) = t^{\binom{s}{2}} k^{s(t - s)}$ is
maximized over $0 \le s < t$ at $s = s_0$. -/
theorem subvanStepBound_le_subvanBound {k t s : ℕ} (ht : 4 ≤ t) (hkt : t ≤ k) (hst : s < t) :
    subvanStepBound k t s ≤ subvanBound k t := by
  rw [subvanBound_of_four_le ht]
  set r0 : ℝ := ((t : ℝ) - 1) * Real.log k / (2 * Real.log k - Real.log t)
  set s0 := subvanOptIndex k t
  have hs0_le_t1 : s0 ≤ t - 1 := subvanOptIndex_le
  have hs0_lt : s0 < t := lt_of_le_of_lt hs0_le_t1 (by omega)
  have hr0_nonneg : 0 ≤ r0 := by
    obtain ⟨_, hk_log, hden⟩ := log_subvan_denom_pos ht hkt
    have ht1 : (0 : ℝ) ≤ (t : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast (by omega : 1 ≤ t))
    exact div_nonneg (mul_nonneg ht1 hk_log.le) hden.le
  rcases le_total s s0 with hle | hge
  · suffices ∀ d : ℕ, ∀ u : ℕ, s0 - u = d → u ≤ s0 →
        subvanStepBound k t u ≤ subvanStepBound k t s0 from
      this (s0 - s) s rfl hle
    intro d
    induction d with
    | zero =>
      intro u hd hu
      have heq : u = s0 := by omega
      rw [heq]
    | succ d ih =>
      intro u hd hu
      have hu_lt : u < s0 := by omega
      have hu1_le : u + 1 ≤ s0 := hu_lt
      have hu1_lt_t : u + 1 < t := lt_of_le_of_lt hu1_le hs0_lt
      have hu_floor : u ≤ Nat.floor r0 := by
        have hlt_min : u < Nat.floor r0 + 1 := lt_of_lt_of_le hu_lt (min_le_left _ _)
        omega
      have hu_real : (u : ℝ) ≤ r0 :=
        le_trans (Nat.cast_le.mpr hu_floor) (Nat.floor_le hr0_nonneg)
      exact (subvanStepBound_step_le ht hkt hu1_lt_t hu_real).trans
        (ih (u + 1) (by omega) hu1_le)
  · induction s, hge using Nat.le_induction with
    | base => exact le_rfl
    | succ u hu ih =>
      have hu1_lt_t : u + 1 < t := by omega
      have hs0_lt_t1 : s0 < t - 1 := by omega
      have hs0_eq : s0 = Nat.floor r0 + 1 := by
        dsimp only [s0, subvanOptIndex] at hs0_lt_t1 ⊢
        rcases min_lt_iff.mp hs0_lt_t1 with h | h
        · exact min_eq_left h.le
        · exact (lt_irrefl _ h).elim
      have hr0_lt : r0 < (u : ℝ) := by
        have h1 : r0 < (Nat.floor r0 : ℝ) + 1 := Nat.lt_floor_add_one r0
        have h2 : (Nat.floor r0 : ℝ) + 1 = (s0 : ℝ) := by
          rw [hs0_eq]
          push_cast
          ring
        have h3 : (s0 : ℝ) ≤ (u : ℝ) := Nat.cast_le.mpr hu
        linarith
      exact (subvanStepBound_succ_step_le ht hkt hu1_lt_t hr0_lt).trans (ih (by omega))

/-- The threshold `subvanBound k t` always satisfies `k ≤ subvanBound k t` for `2 ≤ t ≤ k`. -/
theorem le_subvanBound_self {k t : ℕ} (ht : 2 ≤ t) (hkt : t ≤ k) : k ≤ subvanBound k t := by
  by_cases ht2 : t = 2
  · subst ht2; simp
  · by_cases ht3 : t = 3
    · subst ht3; simp; omega
    · have ht4 : 4 ≤ t := by omega
      have h1 : subvanStepBound k t 1 ≤ subvanBound k t :=
        subvanStepBound_le_subvanBound ht4 hkt (by omega)
      have hk1 : k ≤ subvanStepBound k t 1 := by
        rw [subvanStepBound_def]
        have hc12 : (1 : ℕ).choose 2 = 0 := by decide
        rw [hc12, pow_zero, one_mul, Nat.one_mul]
        exact Nat.le_self_pow (by omega) k
      exact hk1.trans h1

end PrimeThreshold

/-! ### 5. Invertibility of Vandermonde submatrices over $\mathbb{F}_p$ -/

section SubmatrixInvertibility

/-- Full $t \times k$ Vandermonde-type matrix over `R` with `(r, c)` entry `(c + 1 : R) ^ r`. -/
def vandermondeRectMatrix (t k : ℕ) (R : Type*) [CommRing R] : Matrix (Fin t) (Fin k) R :=
  Matrix.of fun r c ↦ ((c.val + 1 : ℕ) : R) ^ r.val

@[simp]
theorem vandermondeRectMatrix_apply (t k : ℕ) (R : Type*) [CommRing R] (r : Fin t) (c : Fin k) :
    vandermondeRectMatrix t k R r c = ((c.val + 1 : ℕ) : R) ^ r.val :=
  rfl

/-- Selected $s \times s$ submatrix $V_{J, I}$ with rows `j : Fin s ↪o Fin t` and columns
`i : Fin s ↪o Fin k`, having `(r, c)` entry `((i c).val + 1 : R) ^ (j r).val`. -/
def subVandermondeMatrix {s t k : ℕ} (R : Type*) [CommRing R]
    (j : Fin s ↪o Fin t) (i : Fin s ↪o Fin k) : Matrix (Fin s) (Fin s) R :=
  Matrix.of fun r c ↦ (((i c).val + 1 : ℕ) : R) ^ (j r).val

@[simp]
theorem subVandermondeMatrix_apply {s t k : ℕ} (R : Type*) [CommRing R]
    (j : Fin s ↪o Fin t) (i : Fin s ↪o Fin k) (r c : Fin s) :
    subVandermondeMatrix R j i r c = (((i c).val + 1 : ℕ) : R) ^ (j r).val :=
  rfl

theorem submatrix_vandermondeRectMatrix {s t k : ℕ} (R : Type*) [CommRing R]
    (j : Fin s ↪o Fin t) (i : Fin s ↪o Fin k) :
    (vandermondeRectMatrix t k R).submatrix j i = subVandermondeMatrix R j i :=
  rfl

private lemma orderEmbedding_val_ge {s t : ℕ} (j : Fin s ↪o Fin t) (r : Fin s) :
    r.val ≤ (j r).val := by
  induction hn : r.val generalizing r with
  | zero => exact Nat.zero_le _
  | succ m ih =>
    let r' : Fin s := ⟨m, by omega⟩
    have hr' : r' < r := Fin.lt_def.mpr (by simp [r', hn])
    have h1 := ih r' rfl
    have h2 : (j r').val < (j r).val := j.strictMono hr'
    omega

private lemma orderEmbedding_val_le_top {s t : ℕ} (j : Fin s ↪o Fin t) (r : Fin s) :
    (j r).val - r.val ≤ t - s := by
  suffices ∀ d : ℕ, ∀ r : Fin s, s - 1 - r.val = d → (j r).val - r.val ≤ t - s from
    this (s - 1 - r.val) r rfl
  intro d
  induction d with
  | zero =>
    intro r hr
    have hr_last : r.val = s - 1 := by omega
    have hj_lt : (j r).val < t := (j r).isLt
    have hr_le : r.val ≤ (j r).val := orderEmbedding_val_ge j r
    omega
  | succ d ih =>
    intro r hr
    let r' : Fin s := ⟨r.val + 1, by omega⟩
    have hr'_eq : r'.val = r.val + 1 := rfl
    have hrr' : r < r' := Fin.lt_def.mpr (by simp [r'])
    have h1 := ih r' (by simp [r']; omega)
    have h2 : (j r).val < (j r').val := j.strictMono hrr'
    omega

private lemma orderEmbedding_fin_eq_val {s : ℕ} (j : Fin s ↪o Fin s) (r : Fin s) :
    (j r).val = r.val := by
  suffices ∀ d : ℕ, ∀ r : Fin s, s - 1 - r.val = d → (j r).val = r.val from
    this (s - 1 - r.val) r rfl
  intro d
  induction d with
  | zero =>
    intro r hr
    have hj_lt : (j r).val < s := (j r).isLt
    have hr_le : r.val ≤ (j r).val := orderEmbedding_val_ge j r
    omega
  | succ d ih =>
    intro r hr
    let r' : Fin s := ⟨r.val + 1, by omega⟩
    have hr'_val : r'.val = r.val + 1 := rfl
    have hr'_lt : r < r' := Fin.lt_def.mpr (by simp [r'])
    have h1 := ih r' (by simp [r']; omega)
    rw [hr'_val] at h1
    have h2 : (j r).val < (j r').val := j.strictMono hr'_lt
    have h3 : r.val ≤ (j r).val := orderEmbedding_val_ge j r
    omega

private lemma subVandermonde_lam_antitone {s t : ℕ} (j : Fin s ↪o Fin t) :
    Antitone (fun l : Fin s ↦ (j l.rev).val - l.rev.val) := by
  intro a b hab
  have hrev : b.rev ≤ a.rev := Fin.rev_le_rev.mpr hab
  rcases eq_or_lt_of_le hrev with heq | hlt
  · have hab_eq : a = b := Fin.rev_injective heq.symm
    subst hab_eq
    exact le_rfl
  · have hj : (j b.rev).val < (j a.rev).val := j.strictMono hlt
    have hdiff : a.rev.val - b.rev.val ≤ (j a.rev).val - (j b.rev).val := by
      clear hj
      set d := a.rev.val - b.rev.val
      have hd : a.rev.val = b.rev.val + d := by
        have : b.rev.val ≤ a.rev.val := hrev
        omega
      suffices ∀ k : ℕ, ∀ u v : Fin s, u.val = v.val + k → k ≤ (j u).val - (j v).val from
        this d a.rev b.rev hd
      intro k
      induction k with
      | zero => intros; omega
      | succ k ih =>
        intro u v huv
        let w : Fin s := ⟨v.val + k, by omega⟩
        have hwu : w < u := Fin.lt_def.mpr (by simp [w, huv])
        have hwv : v ≤ w := Fin.le_def.mpr (by simp [w])
        have h1 := ih w v rfl
        have h2 : (j w).val < (j u).val := j.strictMono hwu
        have h3 : (j v).val ≤ (j w).val := j.monotone hwv
        omega
    have hle_b : b.rev.val ≤ (j b.rev).val := orderEmbedding_val_ge j b.rev
    have hle_a : a.rev.val ≤ (j a.rev).val := orderEmbedding_val_ge j a.rev
    have hle_ab : b.rev.val ≤ a.rev.val := hrev
    dsimp only
    omega

private lemma natCast_zmod_ne_zero_of_pos_of_lt {p a : ℕ}
    (ha0 : 0 < a) (hap : a < p) : (a : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact Nat.not_dvd_of_pos_of_lt ha0 hap

private lemma det_subVandermonde_three_two {k p : ℕ} (hp : p.Prime) (hpf : 2 * k < p)
    (j : Fin 2 ↪o Fin 3) (i : Fin 2 ↪o Fin k) :
    (subVandermondeMatrix (ZMod p) j i).det ≠ 0 := by
  have hp_fact : Fact p.Prime := ⟨hp⟩
  set a := (i 0).val + 1
  set b := (i 1).val + 1
  have hab_lt : a < b := Nat.add_lt_add_right (i.strictMono (by decide : (0 : Fin 2) < 1)) 1
  have hb_le : b ≤ k := (i 1).isLt
  have h1a : 1 ≤ a := Nat.succ_le_succ (Nat.zero_le _)
  have ha_ne : (a : ZMod p) ≠ 0 := natCast_zmod_ne_zero_of_pos_of_lt h1a (by omega)
  have hb_ne : (b : ZMod p) ≠ 0 := natCast_zmod_ne_zero_of_pos_of_lt (by omega) (by omega)
  have hba_ne : (b : ZMod p) - (a : ZMod p) ≠ 0 := by
    have hsub : (b : ZMod p) - (a : ZMod p) = ((b - a : ℕ) : ZMod p) := by
      rw [Nat.cast_sub hab_lt.le]
    rw [hsub]
    exact natCast_zmod_ne_zero_of_pos_of_lt (by omega) (by omega)
  have hadd_ne : (b : ZMod p) + (a : ZMod p) ≠ 0 := by
    have hadd : (b : ZMod p) + (a : ZMod p) = ((b + a : ℕ) : ZMod p) := (Nat.cast_add b a).symm
    rw [hadd]
    exact natCast_zmod_ne_zero_of_pos_of_lt (by omega) (by omega)
  rw [Matrix.det_fin_two]
  simp only [subVandermondeMatrix_apply]
  change (a : ZMod p) ^ (j 0).val * (b : ZMod p) ^ (j 1).val -
      (b : ZMod p) ^ (j 0).val * (a : ZMod p) ^ (j 1).val ≠ 0
  have hj01 : (j 0).val < (j 1).val := j.strictMono (by decide : (0 : Fin 2) < 1)
  have hj1_lt : (j 1).val < 3 := (j 1).isLt
  rcases Nat.lt_trichotomy (j 0).val 0 with hlt | hj0_eq | hj0_pos
  · omega
  · simp only [hj0_eq, pow_zero, one_mul]
    have hj1_cases : (j 1).val = 1 ∨ (j 1).val = 2 := by omega
    rcases hj1_cases with hj1_eq | hj1_eq
    · rw [hj1_eq, pow_one, pow_one]
      exact hba_ne
    · rw [hj1_eq]
      have hfac : (b : ZMod p) ^ 2 - (a : ZMod p) ^ 2 =
          ((b : ZMod p) + (a : ZMod p)) * ((b : ZMod p) - (a : ZMod p)) := by ring
      rw [hfac]
      exact mul_ne_zero hadd_ne hba_ne
  · have hj0_eq : (j 0).val = 1 := by omega
    have hj1_eq : (j 1).val = 2 := by omega
    rw [hj0_eq, hj1_eq, pow_one, pow_one]
    have hfac : (a : ZMod p) * (b : ZMod p) ^ 2 - (b : ZMod p) * (a : ZMod p) ^ 2 =
        (a : ZMod p) * (b : ZMod p) * ((b : ZMod p) - (a : ZMod p)) := by ring
    rw [hfac]
    exact mul_ne_zero (mul_ne_zero ha_ne hb_ne) hba_ne

/-- **Vandermonde submatrix invertibility (determinant nonzero over $\mathbb{F}_p$)**:
for integers `2 ≤ t ≤ k`, any prime `p > subvanBound k t`, `1 ≤ s ≤ t`, and any strictly increasing
selections `j : Fin s ↪o Fin t` and `i : Fin s ↪o Fin k`, the $s \times s$ submatrix
`subVandermondeMatrix (ZMod p) j i` has nonzero determinant. -/
theorem det_subVandermondeMatrix_ne_zero {k t p s : ℕ} (ht : 2 ≤ t) (hkt : t ≤ k)
    (hp : p.Prime) (hpf : subvanBound k t < p) (hs1 : 1 ≤ s) (hst : s ≤ t)
    (j : Fin s ↪o Fin t) (i : Fin s ↪o Fin k) :
    (subVandermondeMatrix (ZMod p) j i).det ≠ 0 := by
  have hp_fact : Fact p.Prime := ⟨hp⟩
  have hpk : k < p := lt_of_le_of_lt (le_subvanBound_self ht hkt) hpf
  by_cases hs_one : s = 1
  · subst hs_one
    rw [Matrix.det_unique]
    simp only [subVandermondeMatrix_apply]
    have hbase : (((i 0).val + 1 : ℕ) : ZMod p) ≠ 0 :=
      natCast_zmod_ne_zero_of_pos_of_lt (Nat.succ_pos _) (by have := (i 0).isLt; omega)
    exact pow_ne_zero _ hbase
  have hs2 : 2 ≤ s := by omega
  have hinj_base : Function.Injective (fun c : Fin s ↦ (((i c).val + 1 : ℕ) : ZMod p)) := by
    intro c₁ c₂ hceq
    have h1 : (i c₁).val + 1 < p := lt_of_le_of_lt (i c₁).isLt hpk
    have h2 : (i c₂).val + 1 < p := lt_of_le_of_lt (i c₂).isLt hpk
    have hval := congrArg ZMod.val hceq
    rw [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at hval
    exact i.injective (Fin.ext (by omega))
  have hvan_ne : (Matrix.vandermonde fun c : Fin s ↦ (((i c).val + 1 : ℕ) : ZMod p)).det ≠ 0 :=
    Matrix.det_vandermonde_ne_zero_iff.mpr hinj_base
  by_cases hst_eq : s = t
  · subst hst_eq
    have hmat : subVandermondeMatrix (ZMod p) j i =
        Matrix.transpose (Matrix.vandermonde fun c : Fin s ↦ (((i c).val + 1 : ℕ) : ZMod p)) := by
      ext r c
      simp [Matrix.vandermonde, orderEmbedding_fin_eq_val j r]
    rw [hmat, Matrix.det_transpose]
    exact hvan_ne
  have hst_lt : s < t := lt_of_le_of_ne hst hst_eq
  by_cases ht3 : t = 3
  · subst ht3
    have hs_eq2 : s = 2 := by omega
    subst hs_eq2
    rw [subvanBound_three] at hpf
    exact det_subVandermonde_three_two hp hpf j i
  have ht4 : 4 ≤ t := by omega
  let lam : Fin s → ℕ := fun l ↦ (j l.rev).val - l.rev.val
  have hlam : Antitone lam := subVandermonde_lam_antitone j
  have hmat : subVandermondeMatrix (ZMod p) j i =
      genVandermondeMatrix lam (fun c ↦ (((i c).val + 1 : ℕ) : ZMod p)) := by
    ext r c
    simp only [subVandermondeMatrix_apply, genVandermondeMatrix_apply, lam, Fin.rev_rev]
    rw [Nat.sub_add_cancel (orderEmbedding_val_ge j r)]
  rw [hmat, det_genVandermondeMatrix_eq_mul_vandermonde lam hlam]
  refine mul_ne_zero ?_ hvan_ne
  set μ := shapeDiagram lam hlam
  set S : ℕ := MvPolynomial.eval (fun c : Fin s ↦ (i c).val + 1)
    (TauCeti.diagramSchurPoly s ℕ μ)
  have hev_cast : MvPolynomial.eval (fun c : Fin s ↦ (((i c).val + 1 : ℕ) : ZMod p))
      (TauCeti.diagramSchurPoly s (ZMod p) μ) = (S : ZMod p) := by
    dsimp only [S]
    rw [eval_diagramSchurPoly_shapeDiagram, eval_diagramSchurPoly_shapeDiagram, Nat.cast_sum]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    rw [Nat.cast_prod]
    exact Finset.prod_congr rfl fun c _ ↦ by rw [Nat.cast_pow]
  rw [hev_cast]
  have hlam_top : ∀ r : Fin s, lam r ≤ t - s := fun r ↦ orderEmbedding_val_le_top j r.rev
  have hx_pos : ∀ r : Fin s, 1 ≤ (i r).val + 1 := fun _ ↦ Nat.succ_pos _
  have hx_le : ∀ r : Fin s, (i r).val + 1 ≤ k := fun r ↦ (i r).isLt
  obtain ⟨hS_pos, hS_le⟩ := eval_diagramSchurPoly_pos_and_le hs1 hst (by omega : 1 ≤ k)
    lam hlam hlam_top (fun r ↦ (i r).val + 1) hx_pos hx_le
  have hS_lt_p : S < p :=
    lt_of_le_of_lt (hS_le.trans (subvanStepBound_le_subvanBound ht4 hkt hst_lt)) hpf
  exact natCast_zmod_ne_zero_of_pos_of_lt hS_pos hS_lt_p

/-- The determinant of `subVandermondeMatrix (ZMod p) j i` is a unit in `ZMod p`. -/
theorem isUnit_det_subVandermondeMatrix {k t p s : ℕ} (ht : 2 ≤ t) (hkt : t ≤ k)
    (hp : p.Prime) (hpf : subvanBound k t < p) (hs1 : 1 ≤ s) (hst : s ≤ t)
    (j : Fin s ↪o Fin t) (i : Fin s ↪o Fin k) :
    IsUnit (subVandermondeMatrix (ZMod p) j i).det := by
  have hp_fact : Fact p.Prime := ⟨hp⟩
  exact (det_subVandermondeMatrix_ne_zero ht hkt hp hpf hs1 hst j i).isUnit

/-- **Vandermonde submatrix invertibility**: `subVandermondeMatrix (ZMod p) j i` is invertible
over `ZMod p` whenever `p > subvanBound k t` is prime. -/
theorem isUnit_subVandermondeMatrix {k t p s : ℕ} (ht : 2 ≤ t) (hkt : t ≤ k)
    (hp : p.Prime) (hpf : subvanBound k t < p) (hs1 : 1 ≤ s) (hst : s ≤ t)
    (j : Fin s ↪o Fin t) (i : Fin s ↪o Fin k) :
    IsUnit (subVandermondeMatrix (ZMod p) j i) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr
    (isUnit_det_subVandermondeMatrix ht hkt hp hpf hs1 hst j i)

/-- Transpose form of Vandermonde submatrix invertibility:
`Matrix.of fun r c ↦ ((i r).val + 1 : ZMod p) ^ (j c).val` has nonzero determinant. -/
theorem det_transpose_subVandermondeMatrix_ne_zero {k t p s : ℕ} (ht : 2 ≤ t) (hkt : t ≤ k)
    (hp : p.Prime) (hpf : subvanBound k t < p) (hs1 : 1 ≤ s) (hst : s ≤ t)
    (i : Fin s ↪o Fin k) (j : Fin s ↪o Fin t) :
    (Matrix.of fun r c : Fin s ↦ ((i r).val + 1 : ZMod p) ^ (j c).val).det ≠ 0 := by
  have htr : (Matrix.of fun r c : Fin s ↦ ((i r).val + 1 : ZMod p) ^ (j c).val) =
      Matrix.transpose (subVandermondeMatrix (ZMod p) j i) := by
    ext r c
    simp [Nat.cast_add, Nat.cast_one]
  rw [htr, Matrix.det_transpose]
  exact det_subVandermondeMatrix_ne_zero ht hkt hp hpf hs1 hst j i

/-- The transpose submatrix `Matrix.of fun r c ↦ ((i r).val + 1 : ZMod p) ^ (j c).val` has
a unit determinant in `ZMod p`. -/
theorem isUnit_det_transpose_subVandermondeMatrix {k t p s : ℕ} (ht : 2 ≤ t) (hkt : t ≤ k)
    (hp : p.Prime) (hpf : subvanBound k t < p) (hs1 : 1 ≤ s) (hst : s ≤ t)
    (i : Fin s ↪o Fin k) (j : Fin s ↪o Fin t) :
    IsUnit (Matrix.of fun r c : Fin s ↦ ((i r).val + 1 : ZMod p) ^ (j c).val).det := by
  have hp_fact : Fact p.Prime := ⟨hp⟩
  exact (det_transpose_subVandermondeMatrix_ne_zero ht hkt hp hpf hs1 hst i j).isUnit

/-- Arbitrary (unordered) injective row and column selections also yield an invertible $s \times s$
submatrix of `vandermondeRectMatrix t k (ZMod p)`. -/
theorem isUnit_submatrix_vandermondeRectMatrix_of_injective {k t p s : ℕ} (ht : 2 ≤ t)
    (hkt : t ≤ k) (hp : p.Prime) (hpf : subvanBound k t < p) (hs1 : 1 ≤ s) (hst : s ≤ t)
    {j : Fin s → Fin t} (hj : Function.Injective j)
    {i : Fin s → Fin k} (hi : Function.Injective i) :
    IsUnit ((vandermondeRectMatrix t k (ZMod p)).submatrix j i) := by
  classical
  have hp_fact : Fact p.Prime := ⟨hp⟩
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  let J : Finset (Fin t) := Finset.univ.image j
  let I : Finset (Fin k) := Finset.univ.image i
  have hJ_card : J.card = s := by
    rw [Finset.card_image_of_injective _ hj, Finset.card_univ, Fintype.card_fin]
  have hI_card : I.card = s := by
    rw [Finset.card_image_of_injective _ hi, Finset.card_univ, Fintype.card_fin]
  let jOrd : Fin s ↪o Fin t := J.orderEmbOfFin hJ_card
  let iOrd : Fin s ↪o Fin k := I.orderEmbOfFin hI_card
  let toJ : Fin s → Fin s := fun r ↦
    (J.orderIsoOfFin hJ_card).symm ⟨j r, Finset.mem_image_of_mem j (Finset.mem_univ r)⟩
  let toI : Fin s → Fin s := fun c ↦
    (I.orderIsoOfFin hI_card).symm ⟨i c, Finset.mem_image_of_mem i (Finset.mem_univ c)⟩
  have htoJ_inj : Function.Injective toJ := fun r₁ r₂ h ↦ by
    have h1 := (J.orderIsoOfFin hJ_card).symm.injective h
    exact hj (congrArg Subtype.val h1)
  have htoI_inj : Function.Injective toI := fun c₁ c₂ h ↦ by
    have h1 := (I.orderIsoOfFin hI_card).symm.injective h
    exact hi (congrArg Subtype.val h1)
  let eqJ : Fin s ≃ Fin s :=
    Equiv.ofBijective toJ ((Fintype.bijective_iff_injective_and_card toJ).mpr ⟨htoJ_inj, rfl⟩)
  let eqI : Fin s ≃ Fin s :=
    Equiv.ofBijective toI ((Fintype.bijective_iff_injective_and_card toI).mpr ⟨htoI_inj, rfl⟩)
  have hj_comp : ∀ r : Fin s, jOrd (eqJ r) = j r := fun r ↦ by
    change ((J.orderIsoOfFin hJ_card (toJ r) : Fin t)) = j r
    simp [toJ]
  have hi_comp : ∀ c : Fin s, iOrd (eqI c) = i c := fun c ↦ by
    change ((I.orderIsoOfFin hI_card (toI c) : Fin k)) = i c
    simp [toI]
  let M := subVandermondeMatrix (ZMod p) jOrd iOrd
  have hsub : (vandermondeRectMatrix t k (ZMod p)).submatrix j i =
      (M.submatrix id (eqJ.symm.trans eqI)).submatrix eqJ eqJ := by
    ext r c
    rw [Matrix.submatrix_apply, Matrix.submatrix_apply, Matrix.submatrix_apply,
      vandermondeRectMatrix_apply, id_eq]
    change (((i c).val + 1 : ℕ) : ZMod p) ^ (j r).val =
      subVandermondeMatrix (ZMod p) jOrd iOrd (eqJ r) ((eqJ.symm.trans eqI) (eqJ c))
    rw [subVandermondeMatrix_apply, Equiv.trans_apply, eqJ.symm_apply_apply,
      hj_comp r, hi_comp c]
  rw [hsub, Matrix.det_submatrix_equiv_self, Matrix.det_permute']
  refine mul_ne_zero ?_ (det_subVandermondeMatrix_ne_zero ht hkt hp hpf hs1 hst jOrd iOrd)
  rcases Int.units_eq_one_or (Equiv.Perm.sign (eqJ.symm.trans eqI)) with h1 | h1
  · simp [h1]
  · simp [h1]

/-- Existence of a prime `p = bertrandPrime (subvanBound k t) > subvanBound k t` making every
$s \times s$ Vandermonde submatrix invertible over `ZMod p`. -/
theorem det_subVandermondeMatrix_bertrandPrime_ne_zero {k t s : ℕ} (ht : 2 ≤ t) (hkt : t ≤ k)
    (hs1 : 1 ≤ s) (hst : s ≤ t) (j : Fin s ↪o Fin t) (i : Fin s ↪o Fin k) :
    (subVandermondeMatrix (ZMod (bertrandPrime (subvanBound k t))) j i).det ≠ 0 :=
  det_subVandermondeMatrix_ne_zero ht hkt (bertrandPrime_prime (subvanBound k t))
    (lt_bertrandPrime (subvanBound k t)) hs1 hst j i

end SubmatrixInvertibility

end Papers.arxiv_2602_16406
