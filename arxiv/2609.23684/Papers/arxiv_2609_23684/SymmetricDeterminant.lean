module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hang Liu, "Two Legendre-symbol determinants
   of Sun and Bernoulli numbers", arXiv:2609.23684, https://arxiv.org/abs/2609.23684. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.Rat
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.LinearAlgebra.Vandermonde
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Elementary

import PaperLib.Combinatorics.SymmetricFunction.PartialSchur
import PaperLib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.GroupTheory.Perm.Inversion
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.DualJacobiTrudi

/-!
# Symmetric Determinant Reduction for $\det[(x_i + y_j)^{n+1}]$

This module formalizes, under standard Lean axioms, the algebraic reduction of the $n \times n$
determinant $\det[(x_i + y_j)^{n+1}]_{0 \le i, j < n}$ to a $2 \times 2$ determinant $\det C(x, y)$
whose entries are binomial-weighted convolutions of elementary symmetric polynomials, together with
its specializations to the arithmetic progressions $(1, 2, \dots, n)$ and $(-1, -2, \dots, -n)$ in
terms of factorials and unsigned Stirling numbers of the first kind.

The proof factors $[(x_i + y_j)^{n+1}]$ via the binomial theorem as the product of an
$n \times (n + 2)$ matrix and an $(n + 2) \times n$ matrix, expands the determinant by the
Cauchy--Binet formula over strictly increasing index maps $\mathrm{Fin}\, n \hookrightarrow_o
\mathrm{Fin}\, (n + 2)$, evaluates each generalized Vandermonde minor via Jacobi's bialternant
identity and the dual Jacobi--Trudi identity on a two-column Young diagram, and reassembles the
resulting sum of $2 \times 2$ minor products by a second application of the Cauchy--Binet formula.

## Main declarations

* `Papers.arxiv_2609_23684.evalEsymmInt`: evaluation of the integer-indexed elementary symmetric
  polynomial $e_k(z_0, \dots, z_{n-1})$, vanishing for $k < 0$ and $k > n$, with companion API
  `evalEsymmInt_def`, `evalEsymmInt_zero`, `evalEsymmInt_of_neg`, `evalEsymmInt_of_gt`,
  `evalEsymmInt_natCast`, `map_evalEsymmInt`, `evalEsymmInt_neg`, `evalEsymmInt_neg_units`, and
  `evalEsymmInt_neg_zpow`.
* `Papers.arxiv_2609_23684.vandermondeProd`: the Vandermonde difference product
  $\Delta(z) = \prod_{0 \le i < j < n} (z_j - z_i)$, with `vandermondeProd_def`,
  `vandermondeProd_eq_det_vandermonde`, `map_vandermondeProd`, and `vandermondeProd_neg`.
* `Papers.arxiv_2609_23684.cMatrix`: the $2 \times 2$ reduction matrix $C(x, y)$ over any
  $\mathbb{Q}$-algebra, with `cMatrix_def`, `cMatrix_apply`, and `map_cMatrix`.
* `Papers.arxiv_2609_23684.det_add_pow`, `Papers.arxiv_2609_23684.det_add_pow_mvPolynomial`:
  the general $\mathbb{Q}$-algebra determinantal reduction of $\det[(x_i + y_j)^{n+1}]$ and its
  universal indeterminate specialization in $\mathbb{Q}[x_0, \dots, x_{n-1}, y_0, \dots, y_{n-1}]$.
* `Papers.arxiv_2609_23684.vandermondeProd_succ`,
  `Papers.arxiv_2609_23684.vandermondeProd_succ_nat`,
  `Papers.arxiv_2609_23684.vandermondeProd_succ_rat`,
  `Papers.arxiv_2609_23684.vandermondeProd_neg_succ`: evaluation of $\Delta(1, \dots, n)$ and
  $\Delta(-1, \dots, -n)$ as products of factorials.
* `Papers.arxiv_2609_23684.evalEsymmInt_succ_sub_eq_stirlingFirst`,
  `Papers.arxiv_2609_23684.evalEsymmInt_succ_eq_stirlingFirst`,
  `Papers.arxiv_2609_23684.evalEsymmInt_neg_succ_eq_stirlingFirst`,
  `Papers.arxiv_2609_23684.cMatrix_succ_apply`,
  `Papers.arxiv_2609_23684.cMatrix_neg_succ_apply`,
  `Papers.arxiv_2609_23684.cMatrix_neg_succ_apply_field`,
  `Papers.arxiv_2609_23684.det_add_pow_succ`,
  `Papers.arxiv_2609_23684.det_add_pow_sub_succ`: unsigned Stirling number evaluations of
  $e_k(1, \dots, n)$, $e_k(-1, \dots, -n)$, $C((1, \dots, n), (\pm 1, \dots, \pm n))$, and the
  specialized determinants $\det[(i + 1 \pm (j + 1))^{n+1}]_{0 \le i, j < n}$.
* `Papers.arxiv_2609_23684.det_add_pow_two_example`: concrete $n = 2$ non-vacuity check on
  $x = (1, 2)$ and $y = (3, 5)$.

## Source correspondence

* `article.tex`, Section 2 (lines 120--328 and 412--508):
  - Elementary symmetric and Vandermonde notation (lines 132--150) -> `evalEsymmInt`,
    `vandermondeProd`.
  - `\label{thm:xy-det}` and `\label{eq:xy-det}` (lines 151--327) -> `cMatrix`, `det_add_pow`,
    `det_add_pow_mvPolynomial`.
  - Unsigned Stirling and Vandermonde specializations at $(1, \dots, n)$ and $(-1, \dots, -n)$
    (lines 412--423 and 477--507) -> `vandermondeProd_succ_nat`, `vandermondeProd_succ_rat`,
    `evalEsymmInt_succ_sub_eq_stirlingFirst`, `evalEsymmInt_succ_eq_stirlingFirst`,
    `evalEsymmInt_neg_succ_eq_stirlingFirst`, `cMatrix_succ_apply`, `cMatrix_neg_succ_apply`,
    `cMatrix_neg_succ_apply_field`, `det_add_pow_succ`, `det_add_pow_sub_succ`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_23684

open Finset

/-! ### Elementary symmetric evaluations and Vandermonde products -/

/-- Evaluation of the integer-indexed elementary symmetric polynomial $e_k(z_0, \dots, z_{n-1})$
on a tuple `z : Fin n → R`, equal to `1` at `k = 0` and `0` for `k < 0` or `k > n`. -/
noncomputable def evalEsymmInt {R : Type*} [CommRing R] {n : ℕ} (z : Fin n → R) (k : ℤ) : R :=
  MvPolynomial.eval z (TauCeti.esymmInt (Fin n) R k)

/-- Definitional unfolding of `evalEsymmInt` in terms of `TauCeti.esymmInt`. -/
theorem evalEsymmInt_def {R : Type*} [CommRing R] {n : ℕ} (z : Fin n → R) (k : ℤ) :
    evalEsymmInt z k = MvPolynomial.eval z (TauCeti.esymmInt (Fin n) R k) := by
  rfl

/-- At degree `0`, the elementary symmetric evaluation equals `1`. -/
@[simp, grind =]
theorem evalEsymmInt_zero {R : Type*} [CommRing R] {n : ℕ} (z : Fin n → R) :
    evalEsymmInt z 0 = 1 := by
  rw [evalEsymmInt_def, TauCeti.esymmInt_zero, map_one]

/-- At negative integer degrees, `evalEsymmInt` vanishes. -/
@[simp, grind =]
theorem evalEsymmInt_of_neg {R : Type*} [CommRing R] {n : ℕ} (z : Fin n → R) {k : ℤ}
    (hk : k < 0) : evalEsymmInt z k = 0 := by
  rw [evalEsymmInt_def, TauCeti.esymmInt_of_neg hk, map_zero]

/-- On a natural-number degree `k`, `evalEsymmInt` evaluates `MvPolynomial.esymm (Fin n) R k`. -/
theorem evalEsymmInt_natCast {R : Type*} [CommRing R] {n : ℕ} (z : Fin n → R) (k : ℕ) :
    evalEsymmInt z (k : ℤ) = MvPolynomial.eval z (MvPolynomial.esymm (Fin n) R k) := by
  rw [evalEsymmInt_def, TauCeti.esymmInt_natCast]

/-- Above the number of variables `n`, `evalEsymmInt z (k : ℤ)` vanishes. -/
@[simp, grind =]
theorem evalEsymmInt_of_gt {R : Type*} [CommRing R] {n : ℕ} (z : Fin n → R) {k : ℕ}
    (hk : n < k) : evalEsymmInt z (k : ℤ) = 0 := by
  rw [evalEsymmInt_natCast, MvPolynomial.esymm]
  have hempty : powersetCard k (univ : Finset (Fin n)) = ∅ :=
    powersetCard_eq_empty.mpr (by simpa using hk)
  rw [hempty, sum_empty, map_zero]

/-- Ring homomorphisms commute with `evalEsymmInt`. -/
theorem map_evalEsymmInt {R S : Type*} [CommRing R] [CommRing S] {n : ℕ} (f : R →+* S)
    (z : Fin n → R) (k : ℤ) :
    f (evalEsymmInt z k) = evalEsymmInt (f ∘ z) k := by
  rw [evalEsymmInt_def, evalEsymmInt_def, ← TauCeti.map_esymmInt (σ := Fin n) (R := R) k f,
    MvPolynomial.eval_map, MvPolynomial.eval, MvPolynomial.coe_eval₂Hom, MvPolynomial.hom_eval₂,
    RingHom.comp_id]
  rfl

/-- Negating every entry of `z` scales `evalEsymmInt z k` by `(-1) ^ k.toNat` for `0 ≤ k` and
vanishes for `k < 0`. -/
theorem evalEsymmInt_neg {R : Type*} [CommRing R] {n : ℕ} (z : Fin n → R) (k : ℤ) :
    evalEsymmInt (fun i ↦ -z i) k =
      (if 0 ≤ k then (-1 : R) ^ k.toNat else 0) * evalEsymmInt z k := by
  split_ifs with hk
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hk
    simp only [Int.toNat_natCast, evalEsymmInt_natCast, MvPolynomial.esymm, map_sum, map_prod,
      MvPolynomial.eval_X, mul_sum]
    refine sum_congr rfl fun s hs ↦ ?_
    have hcard : s.card = m := (mem_powersetCard.mp hs).2
    have hneg : (∏ i ∈ s, -z i) = (∏ _i ∈ s, (-1 : R)) * ∏ i ∈ s, z i := by
      rw [← prod_mul_distrib]
      exact prod_congr rfl fun i _ ↦ by ring
    rw [hneg, prod_const, hcard]
  · rw [evalEsymmInt_of_neg _ (not_le.mp hk), zero_mul]

/-- Uniform `Units` formulation of `evalEsymmInt_neg` across all integer degrees `k : ℤ`. -/
theorem evalEsymmInt_neg_units {R : Type*} [CommRing R] {n : ℕ} (z : Fin n → R) (k : ℤ) :
    evalEsymmInt (fun i ↦ -z i) k = (((-1 : Rˣ) ^ k : Rˣ) : R) * evalEsymmInt z k := by
  rw [evalEsymmInt_neg]
  split_ifs with hk
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hk
    simp
  · rw [evalEsymmInt_of_neg z (not_le.mp hk), mul_zero, mul_zero]

/-- Field `zpow` formulation of `evalEsymmInt_neg` across all integer degrees `k : ℤ`. -/
theorem evalEsymmInt_neg_zpow {K : Type*} [Field K] {n : ℕ} (z : Fin n → K) (k : ℤ) :
    evalEsymmInt (fun i ↦ -z i) k = (-1 : K) ^ k * evalEsymmInt z k := by
  rw [evalEsymmInt_neg]
  split_ifs with hk
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hk
    simp
  · rw [evalEsymmInt_of_neg z (not_le.mp hk), mul_zero, mul_zero]

/-- The Vandermonde difference product $\Delta(z) = \prod_{0 \le i < j < n} (z_j - z_i)$. -/
def vandermondeProd {R : Type*} [CommRing R] {n : ℕ} (z : Fin n → R) : R :=
  ∏ i : Fin n, ∏ j ∈ Ioi i, (z j - z i)

/-- Definitional unfolding of `vandermondeProd`. -/
theorem vandermondeProd_def {R : Type*} [CommRing R] {n : ℕ} (z : Fin n → R) :
    vandermondeProd z = ∏ i : Fin n, ∏ j ∈ Ioi i, (z j - z i) := by
  rfl

/-- `vandermondeProd z` agrees with the determinant of `Matrix.vandermonde z`. -/
theorem vandermondeProd_eq_det_vandermonde {R : Type*} [CommRing R] {n : ℕ} (z : Fin n → R) :
    vandermondeProd z = (Matrix.vandermonde z).det := by
  rw [vandermondeProd_def, Matrix.det_vandermonde]

/-- Ring homomorphisms commute with `vandermondeProd`. -/
theorem map_vandermondeProd {R S : Type*} [CommRing R] [CommRing S] {n : ℕ} (f : R →+* S)
    (z : Fin n → R) :
    f (vandermondeProd z) = vandermondeProd (f ∘ z) := by
  simp [vandermondeProd_def, map_prod]

/-- Negating every entry of `z` multiplies `vandermondeProd z` by `(-1) ^ (n * (n - 1) / 2)`. -/
theorem vandermondeProd_neg {R : Type*} [CommRing R] {n : ℕ} (z : Fin n → R) :
    vandermondeProd (fun i ↦ -z i) = (-1) ^ (n * (n - 1) / 2) * vandermondeProd z := by
  rw [vandermondeProd_def, vandermondeProd_def]
  have hterm :
      (∏ i : Fin n, ∏ j ∈ Ioi i, (-z j - -z i)) =
        (∏ i : Fin n, ∏ _j ∈ Ioi i, (-1 : R)) * ∏ i : Fin n, ∏ j ∈ Ioi i, (z j - z i) := by
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun i _ ↦ ?_
    rw [← prod_mul_distrib]
    exact prod_congr rfl fun j _ ↦ by ring
  rw [hterm]
  congr 1
  simp_rw [prod_const]
  rw [prod_pow_eq_pow_sum]
  congr 1
  have hcard :
      (∑ i : Fin n, (Ioi i).card) =
        (univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2).card := by
    rw [card_filter, Fintype.sum_prod_type]
    refine Fintype.sum_congr _ _ fun i ↦ ?_
    rw [← card_filter]
    congr 1
    ext j
    simp
  rw [hcard, Fintype.card_product_filter_lt, Fintype.card_fin, Nat.choose_two_right]

/-! ### The $2 \times 2$ matrix $C(x, y)$ -/

/-- The $2 \times 2$ matrix $C(x, y)$ over a $\mathbb{Q}$-algebra `R` with entries
$\sum_{r=0}^{n+1} \binom{n+1}{r}^{-1} e_{r - i}(y)\, e_{n - r + j}(x)$ for `i, j : Fin 2`
(corresponding in $1$-indexed notation $1 \le i', j' \le 2$ to $e_{r + 1 - i'}(y)$ and
$e_{n - r + j' - 1}(x)$). -/
noncomputable def cMatrix {R : Type*} [CommRing R] [Algebra ℚ R] {n : ℕ} (x y : Fin n → R) :
    Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j ↦
    ∑ r ∈ range (n + 2),
      algebraMap ℚ R (((n + 1).choose r : ℚ)⁻¹) *
        (evalEsymmInt y ((r : ℤ) - (i : ℤ)) * evalEsymmInt x ((n : ℤ) - (r : ℤ) + (j : ℤ)))

/-- Definitional unfolding of `cMatrix`. -/
theorem cMatrix_def {R : Type*} [CommRing R] [Algebra ℚ R] {n : ℕ} (x y : Fin n → R) :
    cMatrix x y =
      Matrix.of fun i j : Fin 2 ↦
        ∑ r ∈ range (n + 2),
          algebraMap ℚ R (((n + 1).choose r : ℚ)⁻¹) *
            (evalEsymmInt y ((r : ℤ) - (i : ℤ)) *
              evalEsymmInt x ((n : ℤ) - (r : ℤ) + (j : ℤ))) := by
  rfl

/-- Entry formula for `cMatrix x y`. -/
@[simp, grind =]
theorem cMatrix_apply {R : Type*} [CommRing R] [Algebra ℚ R] {n : ℕ} (x y : Fin n → R)
    (i j : Fin 2) :
    cMatrix x y i j =
      ∑ r ∈ range (n + 2),
        algebraMap ℚ R (((n + 1).choose r : ℚ)⁻¹) *
          (evalEsymmInt y ((r : ℤ) - (i : ℤ)) *
            evalEsymmInt x ((n : ℤ) - (r : ℤ) + (j : ℤ))) := by
  rfl

/-- $\mathbb{Q}$-algebra homomorphisms commute entrywise with `cMatrix`. -/
theorem map_cMatrix {R S : Type*} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S] {n : ℕ}
    (f : R →ₐ[ℚ] S) (x y : Fin n → R) :
    (cMatrix x y).map f = cMatrix (f ∘ x) (f ∘ y) := by
  ext i j
  simp only [Matrix.map_apply, cMatrix_apply, map_sum, map_mul, AlgHom.commutes]
  refine sum_congr rfl fun r _ ↦ ?_
  rw [← RingHom.coe_coe f, map_evalEsymmInt, map_evalEsymmInt]

/-! ### Complementary order embeddings and two-column Schur evaluation -/

private lemma eq_zero_or_eq_one_fin_two (q : Fin 2) : q = 0 ∨ q = 1 := by
  fin_cases q <;> simp

/-- Auxiliary numerical value of the complementary order embedding `Fin n ↪o Fin (n + 2)` omitting
the two strictly ordered values `g 0 < g 1` of `g : Fin 2 ↪o Fin (n + 2)`. -/
private def complOrderEmbVal {n : ℕ} (g : Fin 2 ↪o Fin (n + 2)) (k : Fin n) : ℕ :=
  if (k : ℕ) < (g 0 : ℕ) then (k : ℕ)
  else if (k : ℕ) + 1 < (g 1 : ℕ) then (k : ℕ) + 1
  else (k : ℕ) + 2

private lemma complOrderEmbVal_lt {n : ℕ} (g : Fin 2 ↪o Fin (n + 2)) (k : Fin n) :
    complOrderEmbVal g k < n + 2 := by
  unfold complOrderEmbVal
  have hg0 := (g 0).isLt
  have hg1 := (g 1).isLt
  have hk := k.isLt
  split_ifs <;> omega

private lemma complOrderEmbVal_strictMono {n : ℕ} (g : Fin 2 ↪o Fin (n + 2)) :
    StrictMono (complOrderEmbVal g) := by
  intro k₁ k₂ hk
  have hk' : (k₁ : ℕ) < (k₂ : ℕ) := hk
  unfold complOrderEmbVal
  split_ifs <;> omega

/-- The strictly increasing map `Fin n ↪o Fin (n + 2)` enumerating the complement of
`{g 0, g 1}` for `g : Fin 2 ↪o Fin (n + 2)`. -/
private def complOrderEmb {n : ℕ} (g : Fin 2 ↪o Fin (n + 2)) : Fin n ↪o Fin (n + 2) :=
  OrderEmbedding.ofStrictMono
    (fun k ↦ ⟨complOrderEmbVal g k, complOrderEmbVal_lt g k⟩)
    (fun _ _ hk ↦ complOrderEmbVal_strictMono g hk)

@[simp]
private lemma complOrderEmb_val {n : ℕ} (g : Fin 2 ↪o Fin (n + 2)) (k : Fin n) :
    (complOrderEmb g k : ℕ) = complOrderEmbVal g k :=
  rfl

private lemma complOrderEmb_ne_apply {n : ℕ} (g : Fin 2 ↪o Fin (n + 2)) (q : Fin 2) (k : Fin n) :
    complOrderEmb g k ≠ g q := by
  intro h
  have hval : complOrderEmbVal g k = (g q : ℕ) := congrArg Fin.val h
  have h01 : (g 0 : ℕ) < (g 1 : ℕ) := g.strictMono Fin.zero_lt_one
  rcases eq_zero_or_eq_one_fin_two q with rfl | rfl <;>
    · unfold complOrderEmbVal at hval
      split_ifs at hval <;> omega

private lemma complOrderEmb_injective (n : ℕ) :
    Function.Injective (@complOrderEmb n) := by
  intro g₁ g₂ h
  have hval : ∀ k : Fin n, complOrderEmbVal g₁ k = complOrderEmbVal g₂ k :=
    fun k ↦ congrArg Fin.val (congrFun (congrArg DFunLike.coe h) k)
  have hg₁ : (g₁ 0 : ℕ) < (g₁ 1 : ℕ) := g₁.strictMono Fin.zero_lt_one
  have hg₂ : (g₂ 0 : ℕ) < (g₂ 1 : ℕ) := g₂.strictMono Fin.zero_lt_one
  have hg₁1 := (g₁ 1).isLt
  have hg₂1 := (g₂ 1).isLt
  have ha : (g₁ 0 : ℕ) = (g₂ 0 : ℕ) := by
    rcases lt_trichotomy (g₁ 0 : ℕ) (g₂ 0 : ℕ) with hlt | heq | hgt
    · have hk := hval ⟨g₁ 0, by omega⟩
      unfold complOrderEmbVal at hk
      dsimp only at hk
      split_ifs at hk <;> omega
    · exact heq
    · have hk := hval ⟨g₂ 0, by omega⟩
      unfold complOrderEmbVal at hk
      dsimp only at hk
      split_ifs at hk <;> omega
  have hb : (g₁ 1 : ℕ) = (g₂ 1 : ℕ) := by
    rcases lt_trichotomy (g₁ 1 : ℕ) (g₂ 1 : ℕ) with hlt | heq | hgt
    · have hk := hval ⟨(g₁ 1 : ℕ) - 1, by omega⟩
      unfold complOrderEmbVal at hk
      dsimp only at hk
      split_ifs at hk <;> omega
    · exact heq
    · have hk := hval ⟨(g₂ 1 : ℕ) - 1, by omega⟩
      unfold complOrderEmbVal at hk
      dsimp only at hk
      split_ifs at hk <;> omega
  ext q
  rcases eq_zero_or_eq_one_fin_two q with rfl | rfl
  · exact ha
  · exact hb

/-- Bijection between `2`-element and `n`-element strictly increasing subsets of `Fin (n + 2)` via
`complOrderEmb`. -/
private noncomputable def complOrderEmbEquiv (n : ℕ) :
    (Fin 2 ↪o Fin (n + 2)) ≃ (Fin n ↪o Fin (n + 2)) := by
  classical
  refine Equiv.ofBijective complOrderEmb ⟨complOrderEmb_injective n, ?_⟩
  by_contra hns
  have hlt := Fintype.card_lt_of_injective_not_surjective complOrderEmb (complOrderEmb_injective n)
    hns
  have hcard : Fintype.card (Fin 2 ↪o Fin (n + 2)) = Fintype.card (Fin n ↪o Fin (n + 2)) := by
    let e2 := Set.powersetCard.ofFinEmbEquiv.trans (Set.powersetCard.finChooseEquiv (n + 2) 2)
    let en := Set.powersetCard.ofFinEmbEquiv.trans (Set.powersetCard.finChooseEquiv (n + 2) n)
    rw [Fintype.card_congr e2, Fintype.card_congr en, Fintype.card_fin, Fintype.card_fin]
    exact (Nat.choose_symm (by omega : 2 ≤ n + 2)).symm
  exact hlt.ne hcard

/-- Reindexing a product over `Fin (n + 2)` into the two omitted indices `g 0, g 1` and the `n`
retained indices `complOrderEmb g k`. -/
private lemma prod_fin_add_two_eq_mul_complOrderEmb {M : Type*} [CommMonoid M] {n : ℕ}
    (g : Fin 2 ↪o Fin (n + 2)) (F : Fin (n + 2) → M) :
    (∏ r : Fin (n + 2), F r) =
      (F (g 0) * F (g 1)) * ∏ k : Fin n, F (complOrderEmb g k) := by
  let φ : Fin 2 ⊕ Fin n → Fin (n + 2) := Sum.elim g (complOrderEmb g)
  have hφ_inj : Function.Injective φ := by
    rintro (q₁ | k₁) (q₂ | k₂) h
    · exact congrArg Sum.inl (g.injective h)
    · exact False.elim (complOrderEmb_ne_apply g q₁ k₂ h.symm)
    · exact False.elim (complOrderEmb_ne_apply g q₂ k₁ h)
    · exact congrArg Sum.inr ((complOrderEmb g).injective h)
  have hφ_bij : Function.Bijective φ :=
    ⟨hφ_inj, by_contra fun hns ↦
      (Fintype.card_lt_of_injective_not_surjective φ hφ_inj hns).ne (by simp [add_comm])⟩
  let e : Fin 2 ⊕ Fin n ≃ Fin (n + 2) := Equiv.ofBijective φ hφ_bij
  rw [← e.prod_comp F, Fintype.prod_sum_type, Fin.prod_univ_two]
  rfl

/-- Helper characterization of column lengths from cell membership bounds. -/
private lemma colLen_eq_of_mem_iff {μ : YoungDiagram} {j L : ℕ}
    (h : ∀ i : ℕ, (i, j) ∈ μ ↔ i < L) : μ.colLen j = L := by
  have hle : L ≤ μ.colLen j := by
    by_contra hlt
    have hmem : (μ.colLen j, j) ∈ μ := (h (μ.colLen j)).mpr (Nat.lt_of_not_le hlt)
    exact lt_irrefl _ (YoungDiagram.mem_iff_lt_colLen.mp hmem)
  rcases Nat.eq_zero_or_pos (μ.colLen j) with hzero | hpos
  · omega
  · have hmem : (μ.colLen j - 1, j) ∈ μ :=
      YoungDiagram.mem_iff_lt_colLen.mpr (by omega)
    have hlt : μ.colLen j - 1 < L := (h _).mp hmem
    omega

/-- The first column of `YoungDiagram.ofOrderEmb (complOrderEmb g)` has length `n - g 0`. -/
private lemma colLen_zero_ofOrderEmb_complOrderEmb {n : ℕ} (g : Fin 2 ↪o Fin (n + 2)) :
    (YoungDiagram.ofOrderEmb (complOrderEmb g)).colLen 0 = n - (g 0 : ℕ) := by
  have h01 : (g 0 : ℕ) < (g 1 : ℕ) := g.strictMono Fin.zero_lt_one
  have hg1 := (g 1).isLt
  refine colLen_eq_of_mem_iff fun i ↦ ?_
  rw [YoungDiagram.mem_iff_lt_rowLen]
  by_cases hi : i < n
  · have hrow := YoungDiagram.rowLen_ofOrderEmb (complOrderEmb g) ⟨i, hi⟩
    simp only [complOrderEmb_val, complOrderEmbVal, Fin.val_rev] at hrow
    rw [hrow]
    split_ifs <;> omega
  · rw [YoungDiagram.rowLen_ofOrderEmb_eq_zero _ (Nat.le_of_not_lt hi)]
    omega

/-- The second column of `YoungDiagram.ofOrderEmb (complOrderEmb g)` has length `n + 1 - g 1`. -/
private lemma colLen_one_ofOrderEmb_complOrderEmb {n : ℕ} (g : Fin 2 ↪o Fin (n + 2)) :
    (YoungDiagram.ofOrderEmb (complOrderEmb g)).colLen 1 = n + 1 - (g 1 : ℕ) := by
  have h01 : (g 0 : ℕ) < (g 1 : ℕ) := g.strictMono Fin.zero_lt_one
  have hg1 := (g 1).isLt
  refine colLen_eq_of_mem_iff fun i ↦ ?_
  rw [YoungDiagram.mem_iff_lt_rowLen]
  by_cases hi : i < n
  · have hrow := YoungDiagram.rowLen_ofOrderEmb (complOrderEmb g) ⟨i, hi⟩
    simp only [complOrderEmb_val, complOrderEmbVal, Fin.val_rev] at hrow
    rw [hrow]
    split_ifs <;> omega
  · rw [YoungDiagram.rowLen_ofOrderEmb_eq_zero _ (Nat.le_of_not_lt hi)]
    omega

/-- Evaluation of the generalized Vandermonde minor along `complOrderEmb g` as `vandermondeProd z`
times a $2 \times 2$ elementary-symmetric determinant via Jacobi's bialternant identity and the dual
Jacobi--Trudi identity. -/
private lemma det_pow_complOrderEmb {R : Type*} [CommRing R] {n : ℕ} (z : Fin n → R)
    (g : Fin 2 ↪o Fin (n + 2)) :
    (Matrix.of fun i k : Fin n ↦ z i ^ (complOrderEmb g k : ℕ)).det =
      vandermondeProd z *
        (Matrix.of fun p q : Fin 2 ↦
          evalEsymmInt z ((n : ℤ) - ((g p : ℕ) : ℤ) + (q : ℕ))).det := by
  rw [TauCeti.det_pow_orderEmb_eq_det_vandermonde_mul_eval_diagramSchurPoly,
    ← vandermondeProd_eq_det_vandermonde]
  congr 1
  have hbox : (YoungDiagram.ofOrderEmb (complOrderEmb g)).rowLen 0 ≤ 2 := by
    have h := YoungDiagram.rowLen_ofOrderEmb_le (complOrderEmb g)
    omega
  rw [TauCeti.diagramSchurPoly_eq_det_esymmInt n _ hbox, RingHom.map_det]
  congr 1
  ext p q
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, ← evalEsymmInt_def]
  have h01 : (g 0 : ℕ) < (g 1 : ℕ) := g.strictMono Fin.zero_lt_one
  have hg1 := (g 1).isLt
  rcases eq_zero_or_eq_one_fin_two p with rfl | rfl
  · rw [Fin.val_zero, colLen_zero_ofOrderEmb_complOrderEmb]
    congr 1
    omega
  · rw [Fin.val_one, colLen_one_ofOrderEmb_complOrderEmb]
    congr 1
    omega

/-- Reversed pair embedding sending `0 ↦ (g 1).rev` and `1 ↦ (g 0).rev` in `Fin (n + 2)`. -/
private def revPairOrderEmb {n : ℕ} (g : Fin 2 ↪o Fin (n + 2)) : Fin 2 ↪o Fin (n + 2) :=
  OrderEmbedding.ofStrictMono
    (fun q ↦ if q = 0 then (g 1).rev else (g 0).rev)
    (by
      intro q₁ q₂ hq
      rcases eq_zero_or_eq_one_fin_two q₁ with rfl | rfl <;>
        rcases eq_zero_or_eq_one_fin_two q₂ with rfl | rfl
      · exact False.elim (lt_irrefl _ hq)
      · exact Fin.rev_lt_rev.mpr (g.strictMono Fin.zero_lt_one)
      · exact False.elim (Nat.not_lt_zero _ hq)
      · exact False.elim (lt_irrefl _ hq))

@[simp]
private lemma revPairOrderEmb_zero {n : ℕ} (g : Fin 2 ↪o Fin (n + 2)) :
    revPairOrderEmb g 0 = (g 1).rev :=
  rfl

@[simp]
private lemma revPairOrderEmb_one {n : ℕ} (g : Fin 2 ↪o Fin (n + 2)) :
    revPairOrderEmb g 1 = (g 0).rev :=
  rfl

private lemma sub_complOrderEmb_rev_eq {n : ℕ} (g : Fin 2 ↪o Fin (n + 2)) (k : Fin n) :
    n + 1 - (complOrderEmb g k.rev : ℕ) = (complOrderEmb (revPairOrderEmb g) k : ℕ) := by
  have h01 : (g 0 : ℕ) < (g 1 : ℕ) := g.strictMono Fin.zero_lt_one
  have hg0 := (g 0).isLt
  have hg1 := (g 1).isLt
  have hk := k.isLt
  by_cases h1 : (k.rev : ℕ) < (g 0 : ℕ) <;>
    by_cases h2 : (k.rev : ℕ) + 1 < (g 1 : ℕ) <;>
    by_cases h3 : (k : ℕ) < ((g 1).rev : ℕ) <;>
    by_cases h4 : (k : ℕ) + 1 < ((g 0).rev : ℕ) <;>
    simp only [complOrderEmb_val, complOrderEmbVal, revPairOrderEmb_zero, revPairOrderEmb_one,
      h1, h2, h3, h4, ↓reduceIte] <;>
    simp only [Fin.val_rev] at h1 h2 h3 h4 ⊢ <;>
    omega

/-! ### Reduction of $\det[(x_i + y_j)^{n+1}]$ to a $2 \times 2$ determinant -/

/-- For any $\mathbb{Q}$-algebra `R`, `n : ℕ`, and tuples `x y : Fin n → R`, the determinant of
`[(x i + y j) ^ (n + 1)]` factors as `(-1) ^ (n * (n - 1) / 2)` times the Vandermonde products of
`x` and `y`, the product of all binomial coefficients $\binom{n+1}{r}$ for $0 \le r \le n + 1$, and
the $2 \times 2$ determinant `(cMatrix x y).det`. -/
theorem det_add_pow {R : Type*} [CommRing R] [Algebra ℚ R] {n : ℕ} (x y : Fin n → R) :
    (Matrix.of fun i j : Fin n ↦ (x i + y j) ^ (n + 1)).det =
      (-1) ^ (n * (n - 1) / 2) * vandermondeProd x * vandermondeProd y *
        (∏ r ∈ range (n + 2), ((n + 1).choose r : R)) *
        (cMatrix x y).det := by
  let U : Matrix (Fin n) (Fin (n + 2)) R :=
    Matrix.of fun i r ↦ ((n + 1).choose (r : ℕ) : R) * x i ^ (r : ℕ)
  let V : Matrix (Fin (n + 2)) (Fin n) R :=
    Matrix.of fun r j ↦ y j ^ (n + 1 - (r : ℕ))
  have hUV : (Matrix.of fun i j : Fin n ↦ (x i + y j) ^ (n + 1)) = U * V := by
    ext i j
    rw [Matrix.of_apply, Matrix.mul_apply, add_pow]
    simp only [U, V, Matrix.of_apply]
    rw [Fin.sum_univ_eq_sum_range (fun r ↦ ((n + 1).choose r : R) * x i ^ r * y j ^ (n + 1 - r))]
    exact sum_congr rfl fun r _ ↦ by ring
  let invBinom : ℕ → R := fun r ↦ algebraMap ℚ R (((n + 1).choose r : ℚ)⁻¹)
  have hmul_inv : ∀ r : Fin (n + 2), ((n + 1).choose (r : ℕ) : R) * invBinom (r : ℕ) = 1 := by
    intro r
    have hpos : 0 < (n + 1).choose (r : ℕ) := Nat.choose_pos (by omega)
    have hne : ((n + 1).choose (r : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
    calc
      ((n + 1).choose (r : ℕ) : R) * invBinom (r : ℕ)
          = algebraMap ℚ R ((n + 1).choose (r : ℕ) : ℚ) *
              algebraMap ℚ R (((n + 1).choose (r : ℕ) : ℚ)⁻¹) := by
            rw [map_natCast]
      _ = algebraMap ℚ R (((n + 1).choose (r : ℕ) : ℚ) * ((n + 1).choose (r : ℕ) : ℚ)⁻¹) :=
            (map_mul _ _ _).symm
      _ = 1 := by rw [mul_inv_cancel₀ hne, map_one]
  let P : R := ∏ r ∈ range (n + 2), ((n + 1).choose r : R)
  have hP_fin : P = ∏ r : Fin (n + 2), ((n + 1).choose (r : ℕ) : R) :=
    (Fin.prod_univ_eq_prod_range (fun r ↦ ((n + 1).choose r : R)) (n + 2)).symm
  let A : Matrix (Fin 2) (Fin (n + 2)) R :=
    Matrix.of fun i r ↦ invBinom (r : ℕ) * evalEsymmInt y ((r : ℤ) - (i : ℤ))
  let B : Matrix (Fin (n + 2)) (Fin 2) R :=
    Matrix.of fun r j ↦ evalEsymmInt x ((n : ℤ) - (r : ℤ) + (j : ℤ))
  have hAB : A * B = cMatrix x y := by
    ext i j
    rw [Matrix.mul_apply, cMatrix_apply]
    simp only [A, B, Matrix.of_apply]
    rw [Fin.sum_univ_eq_sum_range
      (fun r ↦ invBinom r * evalEsymmInt y ((r : ℤ) - (i : ℤ)) *
        evalEsymmInt x ((n : ℤ) - (r : ℤ) + (j : ℤ)))]
    exact sum_congr rfl fun r _ ↦ mul_assoc _ _ _
  rw [hUV, Matrix.det_mul_eq_sum_fin_orderEmb, ← (complOrderEmbEquiv n).sum_comp, ← hAB,
    Matrix.det_mul_eq_sum_fin_orderEmb, mul_sum]
  refine sum_congr rfl fun g _ ↦ ?_
  change (U.submatrix id (complOrderEmb g)).det * (V.submatrix (complOrderEmb g) id).det = _
  have hU_sub : U.submatrix id (complOrderEmb g) =
      (Matrix.of fun i k : Fin n ↦ x i ^ (complOrderEmb g k : ℕ)) *
        Matrix.diagonal (fun k : Fin n ↦ ((n + 1).choose (complOrderEmb g k : ℕ) : R)) := by
    ext i k
    simp [U, Matrix.mul_diagonal, mul_comm]
  have hB_sub : B.submatrix g id =
      Matrix.of fun p q : Fin 2 ↦ evalEsymmInt x ((n : ℤ) - ((g p : ℕ) : ℤ) + (q : ℕ)) := by
    ext p q
    rfl
  have hprod_compl :
      (∏ k : Fin n, ((n + 1).choose (complOrderEmb g k : ℕ) : R)) =
        P * (invBinom (g 0 : ℕ) * invBinom (g 1 : ℕ)) := by
    have hsplit :=
      prod_fin_add_two_eq_mul_complOrderEmb g (fun r ↦ ((n + 1).choose (r : ℕ) : R))
    rw [← hP_fin] at hsplit
    calc
      (∏ k : Fin n, ((n + 1).choose (complOrderEmb g k : ℕ) : R))
          = (((n + 1).choose (g 0 : ℕ) : R) * invBinom (g 0 : ℕ)) *
              (((n + 1).choose (g 1 : ℕ) : R) * invBinom (g 1 : ℕ)) *
              ∏ k : Fin n, ((n + 1).choose (complOrderEmb g k : ℕ) : R) := by
            rw [hmul_inv (g 0), hmul_inv (g 1), one_mul, one_mul]
      _ = (((n + 1).choose (g 0 : ℕ) : R) * ((n + 1).choose (g 1 : ℕ) : R) *
              ∏ k : Fin n, ((n + 1).choose (complOrderEmb g k : ℕ) : R)) *
            (invBinom (g 0 : ℕ) * invBinom (g 1 : ℕ)) := by ring
      _ = P * (invBinom (g 0 : ℕ) * invBinom (g 1 : ℕ)) := by rw [← hsplit]
  have hU_det :
      (U.submatrix id (complOrderEmb g)).det =
        vandermondeProd x * (B.submatrix g id).det *
          P * (invBinom (g 0 : ℕ) * invBinom (g 1 : ℕ)) := by
    rw [hU_sub, Matrix.det_mul, Matrix.det_diagonal, det_pow_complOrderEmb x g, ← hB_sub,
      hprod_compl]
    ring
  have hV_tr : (V.submatrix (complOrderEmb g) id).transpose =
      (Matrix.of fun i k : Fin n ↦
        y i ^ (complOrderEmb (revPairOrderEmb g) k : ℕ)).submatrix id Fin.revPerm := by
    ext i k
    simp only [V, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq, Matrix.of_apply,
      Fin.revPerm_apply]
    have hsub := sub_complOrderEmb_rev_eq g k.rev
    rw [Fin.rev_rev] at hsub
    rw [hsub]
  have hsign : ((Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin n)) : ℤ) : R) =
      (-1 : R) ^ (n * (n - 1) / 2) := by
    rw [Fin.sign_revPerm, Nat.choose_two_right]
    simp
  let My : Matrix (Fin 2) (Fin 2) R :=
    Matrix.of fun p q : Fin 2 ↦
      evalEsymmInt y ((n : ℤ) - ((revPairOrderEmb g p : ℕ) : ℤ) + (q : ℕ))
  have hMy_swap : (My.submatrix Fin.revPerm Fin.revPerm).transpose =
      Matrix.of fun i r : Fin 2 ↦ evalEsymmInt y (((g r : ℕ) : ℤ) - (i : ℕ)) := by
    have hrev_idx : ∀ r : Fin 2,
        ((revPairOrderEmb g r.rev : ℕ) : ℤ) = (n : ℤ) + 1 - ((g r : ℕ) : ℤ) := by
      intro r
      rcases eq_zero_or_eq_one_fin_two r with rfl | rfl
      · have h0 : (0 : Fin 2).rev = 1 := rfl
        have hg0 := (g 0).isLt
        rw [h0, revPairOrderEmb_one, Fin.val_rev]
        omega
      · have h1 : (1 : Fin 2).rev = 0 := rfl
        have hg1 := (g 1).isLt
        rw [h1, revPairOrderEmb_zero, Fin.val_rev]
        omega
    have hrev_two : ∀ i : Fin 2, ((i.rev : ℕ) : ℤ) = 1 - (i : ℕ) := by
      intro i
      rcases eq_zero_or_eq_one_fin_two i with rfl | rfl <;> rfl
    ext i r
    simp only [My, Matrix.transpose_apply, Matrix.submatrix_apply, Matrix.of_apply,
      Fin.revPerm_apply, hrev_idx, hrev_two]
    congr 1
    ring
  have hA_sub : A.submatrix id g =
      (My.submatrix Fin.revPerm Fin.revPerm).transpose *
        Matrix.diagonal (fun r : Fin 2 ↦ invBinom (g r : ℕ)) := by
    ext i r
    rw [hMy_swap]
    simp [A, Matrix.mul_diagonal, mul_comm]
  have hA_det : (A.submatrix id g).det =
      My.det * (invBinom (g 0 : ℕ) * invBinom (g 1 : ℕ)) := by
    rw [hA_sub, Matrix.det_mul, Matrix.det_transpose, Matrix.det_submatrix_equiv_self,
      Matrix.det_diagonal, Fin.prod_univ_two]
  have hV_det :
      (V.submatrix (complOrderEmb g) id).det =
        (-1 : R) ^ (n * (n - 1) / 2) * vandermondeProd y * My.det := by
    rw [← Matrix.det_transpose, hV_tr, Matrix.det_permute', hsign,
      det_pow_complOrderEmb y (revPairOrderEmb g)]
    ring
  rw [hU_det, hV_det, hA_det]
  ring

/-- Universal indeterminate specialization of `det_add_pow` in the polynomial ring
`MvPolynomial (Fin n ⊕ Fin n) ℚ` generated by `x_0, …, x_{n-1}` and `y_0, …, y_{n-1}`. -/
theorem det_add_pow_mvPolynomial (n : ℕ) :
    let x : Fin n → MvPolynomial (Fin n ⊕ Fin n) ℚ := fun i ↦ MvPolynomial.X (Sum.inl i)
    let y : Fin n → MvPolynomial (Fin n ⊕ Fin n) ℚ := fun j ↦ MvPolynomial.X (Sum.inr j)
    (Matrix.of fun i j : Fin n ↦ (x i + y j) ^ (n + 1)).det =
      (-1) ^ (n * (n - 1) / 2) * vandermondeProd x * vandermondeProd y *
        (∏ r ∈ range (n + 2),
          ((n + 1).choose r : MvPolynomial (Fin n ⊕ Fin n) ℚ)) *
        (cMatrix x y).det :=
  det_add_pow _ _

/-! ### Vandermonde and Stirling specializations on $(1, 2, \dots, n)$ and $(-1, -2, \dots, -n)$ -/

/-- Over `ℤ`, the Vandermonde difference product on $(1, 2, \dots, n)$ equals the superfactorial
$\prod_{j=1}^{n-1} j!$. -/
theorem vandermondeProd_succ_nat (n : ℕ) :
    vandermondeProd (fun i : Fin n ↦ ((i : ℕ) + 1 : ℤ)) =
      ∏ j ∈ Icc 1 (n - 1), (j.factorial : ℤ) := by
  induction n with
  | zero => simp [vandermondeProd_def]
  | succ m ih =>
    rcases m with _ | m
    · simp [vandermondeProd_def]
    · rw [vandermondeProd_def, Fin.prod_univ_castSucc]
      have hlast : Ioi (Fin.last (m + 1)) = ∅ := by
        ext j
        simp [Fin.le_last]
      have hIoi : ∀ k : Fin (m + 1),
          Ioi k.castSucc = insert (Fin.last (m + 1)) ((Ioi k).map Fin.castSuccEmb) := by
        intro k
        ext j
        simp only [mem_Ioi, mem_insert, mem_map, Fin.castSuccEmb_apply]
        refine Fin.lastCases ?_ (fun l ↦ ?_) j
        · simp [Fin.castSucc_lt_last]
        · simp [Fin.castSucc_lt_castSucc_iff, (Fin.castSucc_lt_last l).ne]
      have hstep :
          (∏ k : Fin (m + 1),
            ∏ j ∈ Ioi k.castSucc, (((j : ℕ) + 1 : ℤ) - ((k.castSucc : ℕ) + 1 : ℤ))) =
            (∏ k : Fin (m + 1), (((m + 1 : ℤ) + 1) - ((k : ℕ) + 1 : ℤ))) *
              vandermondeProd (fun k : Fin (m + 1) ↦ ((k : ℕ) + 1 : ℤ)) := by
        rw [vandermondeProd_def, ← prod_mul_distrib]
        refine prod_congr rfl fun k _ ↦ ?_
        have hnotmem : Fin.last (m + 1) ∉ (Ioi k).map Fin.castSuccEmb := by simp
        rw [hIoi k, prod_insert hnotmem, prod_map]
        simp [Fin.val_castSucc]
      have hfac :
          (∏ k : Fin (m + 1), (((m + 1 : ℤ) + 1) - ((k : ℕ) + 1 : ℤ))) =
            ((m + 1).factorial : ℤ) := by
        rw [← Equiv.prod_comp Fin.revPerm
          (fun k : Fin (m + 1) ↦ (((m + 1 : ℤ) + 1) - ((k : ℕ) + 1 : ℤ)))]
        have hrev :
            (∏ k : Fin (m + 1), (((m + 1 : ℤ) + 1) - ((Fin.revPerm k : ℕ) + 1 : ℤ))) =
              ∏ k : Fin (m + 1), (((k : ℕ) + 1 : ℕ) : ℤ) := by
          refine prod_congr rfl fun k _ ↦ ?_
          simp only [Fin.revPerm_apply, Fin.val_rev, Nat.cast_add, Nat.cast_one]
          have hk := k.isLt
          omega
        rw [hrev, Fin.prod_univ_eq_prod_range (fun k : ℕ ↦ ((k + 1 : ℕ) : ℤ)) (m + 1),
          ← Nat.cast_prod, prod_range_add_one_eq_factorial]
      rw [hlast, prod_empty, mul_one, hstep, hfac, ih]
      change ((m + 1).factorial : ℤ) * ∏ j ∈ Icc 1 m, (j.factorial : ℤ) =
        ∏ j ∈ Icc 1 (m + 1), (j.factorial : ℤ)
      rw [mul_comm, ← prod_Icc_succ_top (by omega : 1 ≤ m + 1)]

/-- Over any commutative ring `R`, the Vandermonde difference product on $(1, 2, \dots, n)$ equals
$\prod_{j=1}^{n-1} j!$. -/
theorem vandermondeProd_succ {R : Type*} [CommRing R] (n : ℕ) :
    vandermondeProd (fun i : Fin n ↦ ((i : ℕ) + 1 : R)) =
      ∏ j ∈ Icc 1 (n - 1), (j.factorial : R) := by
  have h := congrArg (Int.castRingHom R) (vandermondeProd_succ_nat n)
  rw [map_vandermondeProd, map_prod] at h
  simpa [Function.comp_def] using h

/-- Over `ℚ`, the Vandermonde difference product on $(1, 2, \dots, n)$ equals
$\prod_{j=1}^{n-1} j!$. -/
theorem vandermondeProd_succ_rat (n : ℕ) :
    vandermondeProd (fun i : Fin n ↦ ((i : ℕ) + 1 : ℚ)) =
      ∏ j ∈ Icc 1 (n - 1), (j.factorial : ℚ) :=
  vandermondeProd_succ n

/-- Over any commutative ring `R`, the Vandermonde difference product on $(-1, -2, \dots, -n)$
equals $(-1)^{n(n-1)/2} \prod_{j=1}^{n-1} j!$. -/
theorem vandermondeProd_neg_succ {R : Type*} [CommRing R] (n : ℕ) :
    vandermondeProd (fun i : Fin n ↦ -((i : ℕ) + 1 : R)) =
      (-1) ^ (n * (n - 1) / 2) * ∏ j ∈ Icc 1 (n - 1), (j.factorial : R) := by
  rw [vandermondeProd_neg, vandermondeProd_succ]

/-- Step recurrence for `evalEsymmInt` on `Fin (n + 1)` across all integer degrees `m : ℤ`. -/
private lemma evalEsymmInt_fin_succ {R : Type*} [CommRing R] {n : ℕ} (z : Fin (n + 1) → R)
    (m : ℤ) :
    evalEsymmInt z m =
      evalEsymmInt (z ∘ Fin.castSucc) m +
        z (Fin.last n) * evalEsymmInt (z ∘ Fin.castSucc) (m - 1) := by
  rcases lt_trichotomy m 0 with hneg | rfl | hpos
  · rw [evalEsymmInt_of_neg _ hneg, evalEsymmInt_of_neg _ hneg,
      evalEsymmInt_of_neg _ (by omega : m - 1 < 0), mul_zero, add_zero]
  · rw [evalEsymmInt_zero, evalEsymmInt_zero, evalEsymmInt_of_neg _ (by omega : (0 : ℤ) - 1 < 0),
      mul_zero, add_zero]
  · obtain ⟨d, rfl⟩ : ∃ d : ℕ, m = (d + 1 : ℕ) := ⟨(m - 1).toNat, by omega⟩
    have hsub : (((d + 1 : ℕ) : ℤ) - 1) = (d : ℤ) := by omega
    have heval : ∀ {k : ℕ} (w : Fin k → R) (q : ℕ),
        MvPolynomial.eval w (MvPolynomial.esymm (Fin k) R q) =
          ((univ : Finset (Fin k)).val.map w).esymm q := fun w q ↦ by
      simp_rw [MvPolynomial.esymm, map_sum, map_prod, MvPolynomial.eval_X, Finset.esymm_map_val]
    rw [hsub, evalEsymmInt_natCast, evalEsymmInt_natCast, evalEsymmInt_natCast,
      heval, heval, heval]
    have huniv : (univ : Finset (Fin (n + 1))) =
        insert (Fin.last n) ((univ : Finset (Fin n)).map Fin.castSuccEmb) := by
      ext j
      simp only [mem_univ, mem_insert, mem_map, Fin.castSuccEmb_apply, true_iff]
      exact Fin.lastCases (Or.inl rfl) (fun i ↦ Or.inr ⟨i, trivial, rfl⟩) j
    have hnotmem : Fin.last n ∉ (univ : Finset (Fin n)).map Fin.castSuccEmb := by
      rw [mem_map]
      rintro ⟨i, -, hi⟩
      exact (Fin.castSucc_lt_last i).ne hi
    have hval : ((univ : Finset (Fin (n + 1))).val.map z) =
        z (Fin.last n) ::ₘ ((univ : Finset (Fin n)).val.map (z ∘ Fin.castSucc)) := by
      rw [huniv, insert_val_of_notMem hnotmem, Multiset.map_cons, map_val, Multiset.map_map]
      rfl
    rw [hval, Multiset.esymm_cons]

/-- Vieta--Stirling identity $e_{n + 1 - k}(1, 2, \dots, n) = \genfrac{[}{]}{0pt}{}{n + 1}{k}$ over
any commutative ring `R`, valid uniformly for all `n k : ℕ` (including `k = 0` and `k > n + 1`,
where both sides vanish). -/
theorem evalEsymmInt_succ_sub_eq_stirlingFirst {R : Type*} [CommRing R] (n k : ℕ) :
    evalEsymmInt (fun i : Fin n ↦ ((i : ℕ) + 1 : R)) ((n : ℤ) + 1 - (k : ℤ)) =
      ((n + 1).stirlingFirst k : R) := by
  induction n generalizing k with
  | zero =>
    rcases k with _ | _ | k
    · simpa using evalEsymmInt_of_gt (fun i : Fin 0 ↦ ((i : ℕ) + 1 : R)) (k := 1) (by omega)
    · simp [Nat.stirlingFirst_self]
    · rw [evalEsymmInt_of_neg _ (by omega), Nat.stirlingFirst_eq_zero_of_lt (by omega),
        Nat.cast_zero]
  | succ n ih =>
    rcases k with _ | j
    · have hcast : (((n + 1 : ℕ) : ℤ) + 1 - ((0 : ℕ) : ℤ)) = ((n + 2 : ℕ) : ℤ) := by
        push_cast
        ring
      rw [hcast, evalEsymmInt_of_gt _ (by omega), Nat.stirlingFirst_succ_zero, Nat.cast_zero]
    · have hidx : (((n + 1 : ℕ) : ℤ) + 1 - ((j + 1 : ℕ) : ℤ)) = (n : ℤ) + 1 - (j : ℤ) := by
        omega
      have hidx' : (n : ℤ) + 1 - (j : ℤ) - 1 = (n : ℤ) + 1 - ((j + 1 : ℕ) : ℤ) := by omega
      rw [hidx, evalEsymmInt_fin_succ, hidx']
      have hinit : ((fun i : Fin (n + 1) ↦ ((i : ℕ) + 1 : R)) ∘ Fin.castSucc) =
          fun i : Fin n ↦ ((i : ℕ) + 1 : R) := by
        ext i
        simp [Fin.val_castSucc]
      rw [hinit, ih j, ih (j + 1), Nat.stirlingFirst_succ_succ (n + 1) j]
      simp only [Fin.val_last, Nat.cast_add, Nat.cast_mul, Nat.cast_one]
      ring

/-- Evaluation of $e_k(1, 2, \dots, n)$ at an arbitrary integer degree `k : ℤ` in terms of unsigned
Stirling numbers of the first kind: equal to $\genfrac{[}{]}{0pt}{}{n + 1}{n + 1 - k}$ for
$0 \le k \le n + 1$ and `0` otherwise. -/
theorem evalEsymmInt_succ_eq_stirlingFirst {R : Type*} [CommRing R] (n : ℕ) (k : ℤ) :
    evalEsymmInt (fun i : Fin n ↦ ((i : ℕ) + 1 : R)) k =
      if 0 ≤ k ∧ k ≤ (n : ℤ) + 1 then ((n + 1).stirlingFirst (n + 1 - k.toNat) : R) else 0 := by
  split_ifs with hk
  · have hrewrite : k = (n : ℤ) + 1 - ((n + 1 - k.toNat : ℕ) : ℤ) := by omega
    conv_lhs => rw [hrewrite]
    exact evalEsymmInt_succ_sub_eq_stirlingFirst n (n + 1 - k.toNat)
  · rcases lt_or_ge k 0 with hneg | hnonneg
    · exact evalEsymmInt_of_neg _ hneg
    · have hgt : n + 1 < k.toNat := by omega
      have hk_eq : k = (k.toNat : ℤ) := (Int.toNat_of_nonneg hnonneg).symm
      rw [hk_eq]
      exact evalEsymmInt_of_gt _ (by omega)

/-- Evaluation of $e_k(-1, -2, \dots, -n)$ at an arbitrary integer degree `k : ℤ` in terms of
unsigned Stirling numbers of the first kind. -/
theorem evalEsymmInt_neg_succ_eq_stirlingFirst {R : Type*} [CommRing R] (n : ℕ) (k : ℤ) :
    evalEsymmInt (fun i : Fin n ↦ -((i : ℕ) + 1 : R)) k =
      if 0 ≤ k ∧ k ≤ (n : ℤ) + 1 then
        (-1 : R) ^ k.toNat * ((n + 1).stirlingFirst (n + 1 - k.toNat) : R)
      else 0 := by
  rw [evalEsymmInt_neg, evalEsymmInt_succ_eq_stirlingFirst]
  split_ifs with h1 h2
  · rfl
  · simp
  · omega
  · simp

private lemma evalEsymmInt_succ_row_idx {R : Type*} [CommRing R] (n : ℕ) {r : ℕ}
    (hr : r < n + 2) (i : Fin 2) :
    evalEsymmInt (fun k : Fin n ↦ ((k : ℕ) + 1 : R)) ((r : ℤ) - (i : ℤ)) =
      ((n + 1).stirlingFirst (n + 1 + (i : ℕ) - r) : R) := by
  have hi := i.isLt
  have h : ((r : ℤ) - (i : ℤ)) = (n : ℤ) + 1 - ((n + 1 + (i : ℕ) - r : ℕ) : ℤ) := by omega
  rw [h, evalEsymmInt_succ_sub_eq_stirlingFirst]

private lemma evalEsymmInt_succ_col_idx {R : Type*} [CommRing R] (n r : ℕ) (j : Fin 2) :
    evalEsymmInt (fun k : Fin n ↦ ((k : ℕ) + 1 : R)) ((n : ℤ) - (r : ℤ) + (j : ℤ)) =
      ((n + 1).stirlingFirst (r + 1 - (j : ℕ)) : R) := by
  have hj := j.isLt
  have h : ((n : ℤ) - (r : ℤ) + (j : ℤ)) = (n : ℤ) + 1 - ((r + 1 - (j : ℕ) : ℕ) : ℤ) := by omega
  rw [h, evalEsymmInt_succ_sub_eq_stirlingFirst]

/-- Entries of `cMatrix` specialized to $x_k = k + 1$ and $y_k = k + 1$, expressed directly in
unsigned Stirling numbers of the first kind. -/
theorem cMatrix_succ_apply {R : Type*} [CommRing R] [Algebra ℚ R] (n : ℕ) (i j : Fin 2) :
    cMatrix (fun k : Fin n ↦ ((k : ℕ) + 1 : R)) (fun k : Fin n ↦ ((k : ℕ) + 1 : R)) i j =
      ∑ r ∈ range (n + 2),
        algebraMap ℚ R (((n + 1).choose r : ℚ)⁻¹) *
          (((n + 1).stirlingFirst (n + 1 + (i : ℕ) - r) : R) *
            ((n + 1).stirlingFirst (r + 1 - (j : ℕ)) : R)) := by
  rw [cMatrix_apply]
  refine sum_congr rfl fun r hr ↦ ?_
  rw [evalEsymmInt_succ_row_idx n (mem_range.mp hr) i, evalEsymmInt_succ_col_idx n r j]

/-- Entries of `cMatrix` specialized to $x_k = k + 1$ and $y_k = -(k + 1)$ over any
$\mathbb{Q}$-algebra `R`, expressed in unsigned Stirling numbers of the first kind. -/
theorem cMatrix_neg_succ_apply {R : Type*} [CommRing R] [Algebra ℚ R] (n : ℕ) (i j : Fin 2) :
    cMatrix (fun k : Fin n ↦ ((k : ℕ) + 1 : R)) (fun k : Fin n ↦ -((k : ℕ) + 1 : R)) i j =
      ∑ r ∈ range (n + 2),
        algebraMap ℚ R (((n + 1).choose r : ℚ)⁻¹) *
          (((((-1 : Rˣ) ^ ((r : ℤ) - (i : ℤ)) : Rˣ) : R) *
              ((n + 1).stirlingFirst (n + 1 + (i : ℕ) - r) : R)) *
            ((n + 1).stirlingFirst (r + 1 - (j : ℕ)) : R)) := by
  rw [cMatrix_apply]
  refine sum_congr rfl fun r hr ↦ ?_
  rw [evalEsymmInt_neg_units, evalEsymmInt_succ_row_idx n (mem_range.mp hr) i,
    evalEsymmInt_succ_col_idx n r j]

/-- Field `zpow` version of `cMatrix_neg_succ_apply` over any $\mathbb{Q}$-algebra field `K` (such
as `ℚ`). -/
theorem cMatrix_neg_succ_apply_field {K : Type*} [Field K] [Algebra ℚ K] (n : ℕ) (i j : Fin 2) :
    cMatrix (fun k : Fin n ↦ ((k : ℕ) + 1 : K)) (fun k : Fin n ↦ -((k : ℕ) + 1 : K)) i j =
      ∑ r ∈ range (n + 2),
        algebraMap ℚ K (((n + 1).choose r : ℚ)⁻¹) *
          (((-1 : K) ^ ((r : ℤ) - (i : ℤ)) *
              ((n + 1).stirlingFirst (n + 1 + (i : ℕ) - r) : K)) *
            ((n + 1).stirlingFirst (r + 1 - (j : ℕ)) : K)) := by
  rw [cMatrix_neg_succ_apply]
  refine sum_congr rfl fun r _ ↦ ?_
  simp only [Units.val_zpow_eq_zpow_val, Units.val_neg, Units.val_one]

/-- Specialization of `det_add_pow` to $x_i = i + 1$ and $y_j = j + 1$ over any
$\mathbb{Q}$-algebra `R`. -/
theorem det_add_pow_succ {R : Type*} [CommRing R] [Algebra ℚ R] (n : ℕ) :
    (Matrix.of fun i j : Fin n ↦ (((i : ℕ) + 1 : R) + ((j : ℕ) + 1 : R)) ^ (n + 1)).det =
      (-1) ^ (n * (n - 1) / 2) *
        ((∏ j ∈ Icc 1 (n - 1), (j.factorial : R)) ^ 2 *
          ∏ r ∈ range (n + 2), ((n + 1).choose r : R)) *
        (cMatrix (fun i : Fin n ↦ ((i : ℕ) + 1 : R))
          (fun j : Fin n ↦ ((j : ℕ) + 1 : R))).det := by
  rw [det_add_pow, vandermondeProd_succ]
  ring

/-- Specialization of `det_add_pow` to $x_i = i + 1$ and $y_j = -(j + 1)$ over any
$\mathbb{Q}$-algebra `R`, cancelling the two reversal signs $(-1)^{n(n-1)/2}$. -/
theorem det_add_pow_sub_succ {R : Type*} [CommRing R] [Algebra ℚ R] (n : ℕ) :
    (Matrix.of fun i j : Fin n ↦ (((i : ℕ) + 1 : R) - ((j : ℕ) + 1 : R)) ^ (n + 1)).det =
      ((∏ j ∈ Icc 1 (n - 1), (j.factorial : R)) ^ 2 *
        ∏ r ∈ range (n + 2), ((n + 1).choose r : R)) *
        (cMatrix (fun i : Fin n ↦ ((i : ℕ) + 1 : R))
          (fun j : Fin n ↦ -((j : ℕ) + 1 : R))).det := by
  have hmat :
      (Matrix.of fun i j : Fin n ↦ (((i : ℕ) + 1 : R) - ((j : ℕ) + 1 : R)) ^ (n + 1)) =
        Matrix.of fun i j : Fin n ↦ (((i : ℕ) + 1 : R) + -((j : ℕ) + 1 : R)) ^ (n + 1) := by
    ext i j
    simp [sub_eq_add_neg]
  have hsign : (-1 : R) ^ (n * (n - 1) / 2) * (-1 : R) ^ (n * (n - 1) / 2) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  rw [hmat, det_add_pow, vandermondeProd_succ, vandermondeProd_neg_succ]
  calc
    (-1 : R) ^ (n * (n - 1) / 2) * (∏ j ∈ Icc 1 (n - 1), (j.factorial : R)) *
          ((-1 : R) ^ (n * (n - 1) / 2) * ∏ j ∈ Icc 1 (n - 1), (j.factorial : R)) *
          (∏ r ∈ range (n + 2), ((n + 1).choose r : R)) *
          (cMatrix (fun i : Fin n ↦ ((i : ℕ) + 1 : R))
            (fun j : Fin n ↦ -((j : ℕ) + 1 : R))).det
        = ((-1 : R) ^ (n * (n - 1) / 2) * (-1 : R) ^ (n * (n - 1) / 2)) *
            ((∏ j ∈ Icc 1 (n - 1), (j.factorial : R)) ^ 2 *
              ∏ r ∈ range (n + 2), ((n + 1).choose r : R)) *
            (cMatrix (fun i : Fin n ↦ ((i : ℕ) + 1 : R))
              (fun j : Fin n ↦ -((j : ℕ) + 1 : R))).det := by ring
    _ = ((∏ j ∈ Icc 1 (n - 1), (j.factorial : R)) ^ 2 *
          ∏ r ∈ range (n + 2), ((n + 1).choose r : R)) *
          (cMatrix (fun i : Fin n ↦ ((i : ℕ) + 1 : R))
            (fun j : Fin n ↦ -((j : ℕ) + 1 : R))).det := by rw [hsign, one_mul]

/-! ### Concrete non-vacuity sanity check -/

/-- Concrete $n = 2$ non-vacuity witness on distinct rational vectors `x = ![1, 2]` and
`y = ![3, 5]`, verifying that both sides of `det_add_pow` evaluate to the nonzero rational `-5048`
with nonzero Vandermonde factors and `(cMatrix x y).det = 2524 / 9`. -/
theorem det_add_pow_two_example :
    let x : Fin 2 → ℚ := ![1, 2]
    let y : Fin 2 → ℚ := ![3, 5]
    (Matrix.of fun i j : Fin 2 ↦ (x i + y j) ^ 3).det = -5048 ∧
      vandermondeProd x = 1 ∧
      vandermondeProd y = 2 ∧
      (cMatrix x y).det = 2524 / 9 ∧
      (Matrix.of fun i j : Fin 2 ↦ (x i + y j) ^ 3).det =
        (-1) ^ (2 * (2 - 1) / 2) * vandermondeProd x * vandermondeProd y *
          (∏ r ∈ range 4, (Nat.choose 3 r : ℚ)) * (cMatrix x y).det := by
  dsimp only
  have hdet : (Matrix.of fun i j : Fin 2 ↦ ((![1, 2] : Fin 2 → ℚ) i + ![3, 5] j) ^ 3).det =
      -5048 := by
    rw [Matrix.det_fin_two]
    norm_num
  have hvx : vandermondeProd (![1, 2] : Fin 2 → ℚ) = 1 := by
    rw [vandermondeProd_eq_det_vandermonde, Matrix.det_fin_two]
    norm_num [Matrix.vandermonde]
  have hvy : vandermondeProd (![3, 5] : Fin 2 → ℚ) = 2 := by
    rw [vandermondeProd_eq_det_vandermonde, Matrix.det_fin_two]
    norm_num [Matrix.vandermonde]
  have hid := det_add_pow (![1, 2] : Fin 2 → ℚ) (![3, 5] : Fin 2 → ℚ)
  have hprod : (∏ r ∈ range 4, (Nat.choose 3 r : ℚ)) = 9 := by
    simp [prod_range_succ]
    norm_num
  have hc : (cMatrix (![1, 2] : Fin 2 → ℚ) (![3, 5] : Fin 2 → ℚ)).det = 2524 / 9 := by
    have h1 := hid
    rw [hdet, hvx, hvy, hprod] at h1
    linarith
  exact ⟨hdet, hvx, hvy, hc, hid⟩

end Papers.arxiv_2609_23684
