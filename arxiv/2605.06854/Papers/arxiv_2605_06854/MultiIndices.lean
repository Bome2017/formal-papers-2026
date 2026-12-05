module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shucheng Kang, Heng Yang, "Simplicial
   Regularizability of the Pseudo-Moment Cone and Carathéodory-Type Atomic Decomposition of
   Moment Matrices", arXiv:2605.06854, https://arxiv.org/abs/2605.06854. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.SumOfSquares.MomentCone
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Order.PiLex
public import Mathlib.Order.Prod.Lex.Basic

/-!
# Multi-Indices, Homogenization, and Monomial Vectors

This module formalizes the multi-index spaces, graded-lexicographic orders, homogenization
bijection, multinomial coefficients, monomial vectors, and binomial rank-one factorization lemma of
Kang and Yang (`arXiv:2605.06854v1`, Section 3) under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2605.06854».HomogeneousIndex`, `Papers.«arxiv-2605.06854».BoundedMultiIndex`,
  `Papers.«arxiv-2605.06854».homogenizeIndex`: multi-index types $\mathbb{N}_d^n$ and
  $\mathbb{N}_{\le d}^n$, graded-lexicographic `LinearOrder` instances, homogenization bijection,
  and exact cardinalities `card_boundedMultiIndex` and `card_homogeneousIndex`.
- `Papers.«arxiv-2605.06854».multiPower`, `Papers.«arxiv-2605.06854».multinomialCoeff`,
  `Papers.«arxiv-2605.06854».homogMonomialVec`, `Papers.«arxiv-2605.06854».homogMonomialVecLp`,
  `Papers.«arxiv-2605.06854».inhomogMonomialVec`, `Papers.«arxiv-2605.06854».inhomogMonomialVecLp`,
  `Papers.«arxiv-2605.06854».prependOne`, `Papers.«arxiv-2605.06854».homogMonomialVec_prependOne`:
  multi-index powers, multinomial coefficients, homogeneous and inhomogeneous monomial vectors, and
  the homogenization identity $v_d([1; z]) = m_d(z)$.
- `Papers.«arxiv-2605.06854».eq_smul_homogMonomialVec_of_hankel_mul`: binomial rank-one
  factorization of nonzero vectors indexed by $\mathbb{N}_d^n$ satisfying
  $u_\alpha u_\beta = u_{\alpha'} u_{\beta'}$ whenever $\alpha + \beta = \alpha' + \beta'$.

## Source correspondence

Corresponds to `sections/preliminary.tex` (`\label{sec:pre}`).

-/

@[expose] public section

open MvPolynomial

namespace Papers.arxiv_2605_06854

/-- The finite set $\mathbb{N}_d^n$ of multi-indices $\alpha \in \mathbb{N}^n$ of total degree
$\sum_{i=1}^n \alpha_i = d$. -/
def HomogeneousIndex (n d : ℕ) : Type :=
  {α : Fin n → ℕ // ∑ i, α i = d}

/-- Definitional unfolding of `HomogeneousIndex`. -/
theorem homogeneousIndex_def (n d : ℕ) :
    HomogeneousIndex n d = {α : Fin n → ℕ // ∑ i, α i = d} := rfl

@[ext]
theorem HomogeneousIndex.ext {n d : ℕ} {α β : HomogeneousIndex n d} (h : α.1 = β.1) : α = β :=
  Subtype.ext h

/-- Decidable equality on `HomogeneousIndex n d`. -/
instance instDecidableEqHomogeneousIndex (n d : ℕ) : DecidableEq (HomogeneousIndex n d) :=
  fun α β ↦ decidable_of_iff (α.1 = β.1) Subtype.ext_iff.symm

/-- Equivalence between `HomogeneousIndex n d` and `{s : Fin n →₀ ℕ // s.degree = d}`. -/
noncomputable def homogeneousIndexEquivFinsupp (n d : ℕ) :
    HomogeneousIndex n d ≃ {s : Fin n →₀ ℕ // s.degree = d} where
  toFun α := ⟨Finsupp.equivFunOnFinite.symm α.1, by
    rw [Finsupp.degree_eq_sum]
    simpa using α.2⟩
  invFun s := ⟨Finsupp.equivFunOnFinite s.1, by
    have hs := s.2
    rw [Finsupp.degree_eq_sum] at hs
    simpa using hs⟩
  left_inv α := HomogeneousIndex.ext (Finsupp.equivFunOnFinite.right_inv α.1)
  right_inv s := Subtype.ext (Finsupp.equivFunOnFinite.left_inv s.1)

@[simp, grind =]
theorem homogeneousIndexEquivFinsupp_apply (n d : ℕ) (α : HomogeneousIndex n d) (i : Fin n) :
    (homogeneousIndexEquivFinsupp n d α).1 i = α.1 i := rfl

@[simp, grind =]
theorem homogeneousIndexEquivFinsupp_symm_apply (n d : ℕ)
    (s : {s : Fin n →₀ ℕ // s.degree = d}) (i : Fin n) :
    ((homogeneousIndexEquivFinsupp n d).symm s).1 i = s.1 i := rfl

/-- Finite-type instance on `HomogeneousIndex n d`. -/
noncomputable instance instFintypeHomogeneousIndex (n d : ℕ) : Fintype (HomogeneousIndex n d) :=
  let emb : HomogeneousIndex n d → (Fin n → Fin (d + 1)) :=
    fun α i ↦ ⟨α.1 i, Nat.lt_succ_of_le (by
      have hle : α.1 i ≤ ∑ j : Fin n, α.1 j :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      have hsum := α.2
      omega)⟩
  Fintype.ofInjective emb (fun α β h ↦ HomogeneousIndex.ext (funext fun i ↦
    congrArg Fin.val (congrFun h i)))

/-- Graded lexicographic `LinearOrder` on `HomogeneousIndex n d` (coinciding with `Pi.Lex` since
every element has constant total degree `d`). -/
instance instLinearOrderHomogeneousIndex (n d : ℕ) : LinearOrder (HomogeneousIndex n d) where
  le α β := toLex α.1 ≤ toLex β.1
  lt α β := toLex α.1 < toLex β.1
  le_refl α := le_refl (toLex α.1)
  le_trans _ _ _ := le_trans
  lt_iff_le_not_ge α β := lt_iff_le_not_ge (a := toLex α.1) (b := toLex β.1)
  le_antisymm _ _ h₁ h₂ := HomogeneousIndex.ext (ofLex_inj.mp (congrArg ofLex (le_antisymm h₁ h₂)))
  le_total α β := le_total (toLex α.1) (toLex β.1)
  toDecidableLT α β :=
    decidable_of_iff (∃ i : Fin n, (∀ j : Fin n, j < i → α.1 j = β.1 j) ∧ α.1 i < β.1 i) Iff.rfl
  toDecidableEq := instDecidableEqHomogeneousIndex n d
  toDecidableLE α β :=
    decidable_of_iff
      ((∃ i : Fin n, (∀ j : Fin n, j < i → α.1 j = β.1 j) ∧ α.1 i < β.1 i) ∨ α.1 = β.1)
      (by
        change (toLex α.1 < toLex β.1 ∨ α.1 = β.1) ↔ toLex α.1 ≤ toLex β.1
        rw [le_iff_lt_or_eq]
        exact or_congr_right ⟨fun h ↦ by rw [h], fun h ↦ ofLex_inj.mp (congrArg ofLex h)⟩)

@[simp, grind =]
theorem HomogeneousIndex.lt_iff {n d : ℕ} {α β : HomogeneousIndex n d} :
    α < β ↔ Pi.Lex (· < ·) (· < ·) α.1 β.1 := Iff.rfl

@[simp, grind =]
theorem HomogeneousIndex.le_iff {n d : ℕ} {α β : HomogeneousIndex n d} :
    α ≤ β ↔ Pi.Lex (· < ·) (· < ·) α.1 β.1 ∨ α = β := by
  change toLex α.1 ≤ toLex β.1 ↔ toLex α.1 < toLex β.1 ∨ α = β
  rw [le_iff_lt_or_eq]
  exact or_congr_right ⟨fun h ↦ HomogeneousIndex.ext (ofLex_inj.mp (congrArg ofLex h)),
    fun h ↦ by rw [h]⟩

/-- The finite set $\mathbb{N}_{\le d}^n$ of multi-indices $\alpha \in \mathbb{N}^n$ of total
degree $\sum_{i=1}^n \alpha_i \le d$. -/
def BoundedMultiIndex (n d : ℕ) : Type :=
  {α : Fin n → ℕ // ∑ i, α i ≤ d}

/-- Definitional unfolding of `BoundedMultiIndex`. -/
theorem boundedMultiIndex_def (n d : ℕ) :
    BoundedMultiIndex n d = {α : Fin n → ℕ // ∑ i, α i ≤ d} := rfl

@[ext]
theorem BoundedMultiIndex.ext {n d : ℕ} {α β : BoundedMultiIndex n d} (h : α.1 = β.1) : α = β :=
  Subtype.ext h

/-- Decidable equality on `BoundedMultiIndex n d`. -/
instance instDecidableEqBoundedMultiIndex (n d : ℕ) : DecidableEq (BoundedMultiIndex n d) :=
  fun α β ↦ decidable_of_iff (α.1 = β.1) Subtype.ext_iff.symm

/-- Equivalence between `BoundedMultiIndex n d` and
`Optimization.SumOfSquares.BoundedDegreeIndex (Fin n) d`. -/
noncomputable def boundedMultiIndexEquivBoundedDegreeIndex (n d : ℕ) :
    BoundedMultiIndex n d ≃ Optimization.SumOfSquares.BoundedDegreeIndex (Fin n) d where
  toFun α := ⟨Finsupp.equivFunOnFinite.symm α.1, by
    rw [Finsupp.degree_eq_sum]
    simpa using α.2⟩
  invFun s := ⟨Finsupp.equivFunOnFinite s.1, by
    have hs := s.2
    rw [Finsupp.degree_eq_sum] at hs
    simpa using hs⟩
  left_inv α := BoundedMultiIndex.ext (Finsupp.equivFunOnFinite.right_inv α.1)
  right_inv s := Subtype.ext (Finsupp.equivFunOnFinite.left_inv s.1)

@[simp, grind =]
theorem boundedMultiIndexEquivBoundedDegreeIndex_apply (n d : ℕ) (α : BoundedMultiIndex n d)
    (i : Fin n) : (boundedMultiIndexEquivBoundedDegreeIndex n d α).1 i = α.1 i := rfl

@[simp, grind =]
theorem boundedMultiIndexEquivBoundedDegreeIndex_symm_apply (n d : ℕ)
    (s : Optimization.SumOfSquares.BoundedDegreeIndex (Fin n) d) (i : Fin n) :
    ((boundedMultiIndexEquivBoundedDegreeIndex n d).symm s).1 i = s.1 i := rfl

/-- Finite-type instance on `BoundedMultiIndex n d`. -/
noncomputable instance instFintypeBoundedMultiIndex (n d : ℕ) : Fintype (BoundedMultiIndex n d) :=
  Fintype.ofEquiv (Optimization.SumOfSquares.BoundedDegreeIndex (Fin n) d)
    (boundedMultiIndexEquivBoundedDegreeIndex n d).symm

/-- Graded lexicographic `LinearOrder` on `BoundedMultiIndex n d`, comparing total degree first and
breaking ties via `Pi.Lex`. -/
instance instLinearOrderBoundedMultiIndex (n d : ℕ) : LinearOrder (BoundedMultiIndex n d) where
  le α β := toLex (∑ i, α.1 i, toLex α.1) ≤ toLex (∑ i, β.1 i, toLex β.1)
  lt α β := toLex (∑ i, α.1 i, toLex α.1) < toLex (∑ i, β.1 i, toLex β.1)
  le_refl α := le_refl (toLex (∑ i, α.1 i, toLex α.1))
  le_trans _ _ _ := le_trans
  lt_iff_le_not_ge α β :=
    lt_iff_le_not_ge (a := toLex (∑ i, α.1 i, toLex α.1)) (b := toLex (∑ i, β.1 i, toLex β.1))
  le_antisymm _ _ h₁ h₂ := by
    have heq := le_antisymm h₁ h₂
    have h2 := (Prod.ext_iff.mp (ofLex_inj.mp (congrArg ofLex heq))).2
    exact BoundedMultiIndex.ext (ofLex_inj.mp (congrArg ofLex h2))
  le_total α β := le_total (toLex (∑ i, α.1 i, toLex α.1)) (toLex (∑ i, β.1 i, toLex β.1))
  toDecidableLT α β := by
    have : Decidable (toLex α.1 < toLex β.1) :=
      decidable_of_iff (∃ i : Fin n, (∀ j : Fin n, j < i → α.1 j = β.1 j) ∧ α.1 i < β.1 i) Iff.rfl
    exact decidable_of_iff
      ((∑ i, α.1 i < ∑ i, β.1 i) ∨ (∑ i, α.1 i = ∑ i, β.1 i ∧ toLex α.1 < toLex β.1))
      (@Prod.Lex.toLex_lt_toLex ℕ (Lex (Fin n → ℕ)) _ _
        (∑ i, α.1 i, toLex α.1) (∑ i, β.1 i, toLex β.1)).symm
  toDecidableEq := instDecidableEqBoundedMultiIndex n d
  toDecidableLE α β := by
    have : Decidable (toLex α.1 < toLex β.1) :=
      decidable_of_iff (∃ i : Fin n, (∀ j : Fin n, j < i → α.1 j = β.1 j) ∧ α.1 i < β.1 i) Iff.rfl
    exact decidable_of_iff
      (((∑ i, α.1 i < ∑ i, β.1 i) ∨ (∑ i, α.1 i = ∑ i, β.1 i ∧ toLex α.1 < toLex β.1)) ∨
        α.1 = β.1)
      (by
        change (_ ∨ α.1 = β.1) ↔ toLex (∑ i, α.1 i, toLex α.1) ≤ toLex (∑ i, β.1 i, toLex β.1)
        rw [le_iff_lt_or_eq]
        refine or_congr
          (@Prod.Lex.toLex_lt_toLex ℕ (Lex (Fin n → ℕ)) _ _
            (∑ i, α.1 i, toLex α.1) (∑ i, β.1 i, toLex β.1)).symm
          ⟨fun h ↦ by rw [h], fun h ↦ ?_⟩
        have h2 := (Prod.ext_iff.mp (ofLex_inj.mp (congrArg ofLex h))).2
        exact ofLex_inj.mp (congrArg ofLex h2))

@[simp, grind =]
theorem BoundedMultiIndex.lt_iff {n d : ℕ} {α β : BoundedMultiIndex n d} :
    α < β ↔ (∑ i, α.1 i < ∑ i, β.1 i) ∨
      (∑ i, α.1 i = ∑ i, β.1 i ∧ Pi.Lex (· < ·) (· < ·) α.1 β.1) :=
  @Prod.Lex.toLex_lt_toLex ℕ (Lex (Fin n → ℕ)) _ _
    (∑ i, α.1 i, toLex α.1) (∑ i, β.1 i, toLex β.1)

/-- Homogenization bijection $\mathbb{N}_{\le d}^n \simeq \mathbb{N}_d^{n+1}$ prepending
$d - \sum_{i=1}^n \alpha_i$ as the initial coordinate. -/
def homogenizeIndex {n d : ℕ} : BoundedMultiIndex n d ≃ HomogeneousIndex (n + 1) d where
  toFun α := ⟨Fin.cons (d - ∑ i, α.1 i) α.1, by
    rw [Fin.sum_univ_succ, Fin.cons_zero]
    have htail : (∑ i : Fin n, Fin.cons (α := fun _ ↦ ℕ) (d - ∑ j, α.1 j) α.1 i.succ) =
        ∑ i, α.1 i :=
      Finset.sum_congr rfl fun i _ ↦ Fin.cons_succ (α := fun _ ↦ ℕ) (d - ∑ j, α.1 j) α.1 i
    rw [htail]
    exact Nat.sub_add_cancel α.2⟩
  invFun β := ⟨Fin.tail β.1, by
    have hβ := β.2
    rw [Fin.sum_univ_succ] at hβ
    change β.1 0 + ∑ i : Fin n, Fin.tail β.1 i = d at hβ
    omega⟩
  left_inv α := BoundedMultiIndex.ext (funext fun i ↦ by simp [Fin.tail])
  right_inv β := HomogeneousIndex.ext (funext fun i ↦ by
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · have hβ := β.2
      rw [Fin.sum_univ_succ] at hβ
      change β.1 0 + ∑ j : Fin n, Fin.tail β.1 j = d at hβ
      change d - ∑ j : Fin n, Fin.tail β.1 j = β.1 0
      omega
    · rfl)

@[simp, grind =]
theorem homogenizeIndex_apply_zero {n d : ℕ} (α : BoundedMultiIndex n d) :
    (homogenizeIndex α).1 0 = d - ∑ i, α.1 i := rfl

@[simp, grind =]
theorem homogenizeIndex_apply_succ {n d : ℕ} (α : BoundedMultiIndex n d) (i : Fin n) :
    (homogenizeIndex α).1 i.succ = α.1 i := rfl

@[simp, grind =]
theorem homogenizeIndex_apply {n d : ℕ} (α : BoundedMultiIndex n d) :
    (homogenizeIndex α).1 = Fin.cons (d - ∑ i, α.1 i) α.1 := rfl

@[simp, grind =]
theorem homogenizeIndex_symm_apply {n d : ℕ} (β : HomogeneousIndex (n + 1) d) :
    (homogenizeIndex.symm β).1 = Fin.tail β.1 := rfl

/-- Exact cardinality $|\mathbb{N}_{\le d}^n| = \binom{n + d}{d}$. -/
theorem card_boundedMultiIndex (n d : ℕ) :
    Fintype.card (BoundedMultiIndex n d) = Nat.choose (n + d) d := by
  rw [Fintype.card_congr (boundedMultiIndexEquivBoundedDegreeIndex n d),
    Optimization.SumOfSquares.card_boundedDegreeIndex, Fintype.card_fin, add_comm d n]
  exact Nat.choose_symm_add

/-- Exact cardinality $|\mathbb{N}_d^{n+1}| = \binom{n + d}{d}$. -/
theorem card_homogeneousIndex_succ (n d : ℕ) :
    Fintype.card (HomogeneousIndex (n + 1) d) = Nat.choose (n + d) d := by
  rw [← Fintype.card_congr (homogenizeIndex (n := n) (d := d)), card_boundedMultiIndex]

/-- Exact cardinality $|\mathbb{N}_d^n| = \binom{n + d - 1}{d}$ for `1 ≤ n`. -/
theorem card_homogeneousIndex {n : ℕ} (hn : 1 ≤ n) (d : ℕ) :
    Fintype.card (HomogeneousIndex n d) = Nat.choose (n + d - 1) d := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [add_comm 1 m, card_homogeneousIndex_succ]
  congr 1
  omega

/-- Multi-index power $u^\alpha = \prod_{i=1}^n u_i^{\alpha_i}$ for $u \in \mathbb{R}^n$ and
$\alpha \in \mathbb{N}^n$. -/
def multiPower {n : ℕ} (u : Fin n → ℝ) (α : Fin n → ℕ) : ℝ :=
  ∏ i, u i ^ α i

/-- Definitional formula for `multiPower`. -/
theorem multiPower_def {n : ℕ} (u : Fin n → ℝ) (α : Fin n → ℕ) :
    multiPower u α = ∏ i, u i ^ α i := rfl

@[simp, grind =]
theorem multiPower_zero {n : ℕ} (u : Fin n → ℝ) : multiPower u 0 = 1 := by
  simp [multiPower]

@[simp, grind =]
theorem multiPower_add {n : ℕ} (u : Fin n → ℝ) (α β : Fin n → ℕ) :
    multiPower u (α + β) = multiPower u α * multiPower u β := by
  rw [multiPower, multiPower, multiPower, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ pow_add (u i) (α i) (β i)

@[simp, grind =]
theorem multiPower_smul {n : ℕ} (c : ℝ) (u : Fin n → ℝ) (α : Fin n → ℕ) :
    multiPower (c • u) α = c ^ (∑ i, α i) * multiPower u α := by
  simp only [multiPower, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib]
  rw [Finset.prod_pow_eq_pow_sum]

@[simp, grind =]
theorem multiPower_single {n : ℕ} (u : Fin n → ℝ) (i : Fin n) (k : ℕ) :
    multiPower u (Pi.single i k) = u i ^ k := by
  rw [multiPower, Finset.prod_eq_single i]
  · simp
  · intro j _ hji
    simp [Pi.single_eq_of_ne hji]
  · intro hi
    exact False.elim (hi (Finset.mem_univ i))

theorem eval_monomial_eq_multiPower {n : ℕ} (u : Fin n → ℝ) (α : Fin n → ℕ) :
    eval u (monomial (Finsupp.equivFunOnFinite.symm α) (1 : ℝ)) = multiPower u α := by
  rw [eval_monomial, one_mul, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
  rfl

/-- Multinomial coefficient $\binom{|\alpha|}{\alpha} = (\sum_i \alpha_i)! / \prod_i \alpha_i!$
associated with $\alpha \in \mathbb{N}^n$. -/
def multinomialCoeff {n : ℕ} (α : Fin n → ℕ) : ℕ :=
  (∑ i, α i).factorial / ∏ i, (α i).factorial

/-- Definitional formula for `multinomialCoeff`. -/
theorem multinomialCoeff_def {n : ℕ} (α : Fin n → ℕ) :
    multinomialCoeff α = (∑ i, α i).factorial / ∏ i, (α i).factorial := rfl

/-- `multinomialCoeff α` coincides with `Nat.multinomial Finset.univ α`. -/
@[simp, grind =]
theorem multinomialCoeff_eq_natMultinomial {n : ℕ} (α : Fin n → ℕ) :
    multinomialCoeff α = Nat.multinomial Finset.univ α := rfl

theorem multinomialCoeff_pos {n : ℕ} (α : Fin n → ℕ) : 0 < multinomialCoeff α :=
  Nat.multinomial_pos Finset.univ α

theorem prod_factorial_mul_multinomialCoeff {n : ℕ} (α : Fin n → ℕ) :
    (∏ i, (α i).factorial) * multinomialCoeff α = (∑ i, α i).factorial :=
  Nat.multinomial_spec Finset.univ α

/-- Homogeneous degree-`d` monomial vector $v_d(z) = (z^\alpha)_{\alpha \in \mathbb{N}_d^n}$. -/
def homogMonomialVec {n : ℕ} (d : ℕ) (z : Fin n → ℝ) : HomogeneousIndex n d → ℝ :=
  fun α ↦ multiPower z α.1

/-- Definitional formula for `homogMonomialVec`. -/
theorem homogMonomialVec_def {n : ℕ} (d : ℕ) (z : Fin n → ℝ) :
    homogMonomialVec d z = fun α ↦ multiPower z α.1 := rfl

@[simp, grind =]
theorem homogMonomialVec_apply {n : ℕ} (d : ℕ) (z : Fin n → ℝ) (α : HomogeneousIndex n d) :
    homogMonomialVec d z α = multiPower z α.1 := rfl

@[simp, grind =]
theorem homogMonomialVec_smul {n : ℕ} (d : ℕ) (c : ℝ) (z : Fin n → ℝ) :
    homogMonomialVec d (c • z) = (c ^ d) • homogMonomialVec d z := by
  ext α
  rw [homogMonomialVec_apply, Pi.smul_apply, smul_eq_mul, homogMonomialVec_apply, multiPower_smul,
    α.2]

/-- Euclidean-space wrapper for `homogMonomialVec d z`. -/
noncomputable def homogMonomialVecLp {n : ℕ} (d : ℕ) (z : Fin n → ℝ) :
    EuclideanSpace ℝ (HomogeneousIndex n d) :=
  WithLp.toLp 2 (homogMonomialVec d z)

/-- Definitional formula for `homogMonomialVecLp`. -/
theorem homogMonomialVecLp_def {n : ℕ} (d : ℕ) (z : Fin n → ℝ) :
    homogMonomialVecLp d z = WithLp.toLp 2 (homogMonomialVec d z) := rfl

@[simp, grind =]
theorem homogMonomialVecLp_apply {n : ℕ} (d : ℕ) (z : Fin n → ℝ) (α : HomogeneousIndex n d) :
    (homogMonomialVecLp d z).ofLp α = multiPower z α.1 := rfl

@[simp]
theorem homogMonomialVecLp_smul {n : ℕ} (d : ℕ) (c : ℝ) (z : Fin n → ℝ) :
    homogMonomialVecLp d (c • z) = (c ^ d) • homogMonomialVecLp d z := by
  ext α
  simp [α.2]

/-- Inhomogeneous bounded-degree monomial vector
$m_d(z) = (z^\alpha)_{\alpha \in \mathbb{N}_{\le d}^n}$. -/
def inhomogMonomialVec {n : ℕ} (d : ℕ) (z : Fin n → ℝ) : BoundedMultiIndex n d → ℝ :=
  fun α ↦ multiPower z α.1

/-- Definitional formula for `inhomogMonomialVec`. -/
theorem inhomogMonomialVec_def {n : ℕ} (d : ℕ) (z : Fin n → ℝ) :
    inhomogMonomialVec d z = fun α ↦ multiPower z α.1 := rfl

@[simp, grind =]
theorem inhomogMonomialVec_apply {n : ℕ} (d : ℕ) (z : Fin n → ℝ) (α : BoundedMultiIndex n d) :
    inhomogMonomialVec d z α = multiPower z α.1 := rfl

/-- Euclidean-space wrapper for `inhomogMonomialVec d z`. -/
noncomputable def inhomogMonomialVecLp {n : ℕ} (d : ℕ) (z : Fin n → ℝ) :
    EuclideanSpace ℝ (BoundedMultiIndex n d) :=
  WithLp.toLp 2 (inhomogMonomialVec d z)

/-- Definitional formula for `inhomogMonomialVecLp`. -/
theorem inhomogMonomialVecLp_def {n : ℕ} (d : ℕ) (z : Fin n → ℝ) :
    inhomogMonomialVecLp d z = WithLp.toLp 2 (inhomogMonomialVec d z) := rfl

@[simp, grind =]
theorem inhomogMonomialVecLp_apply {n : ℕ} (d : ℕ) (z : Fin n → ℝ) (α : BoundedMultiIndex n d) :
    (inhomogMonomialVecLp d z).ofLp α = multiPower z α.1 := rfl

/-- Homogenized coordinate vector $\tilde{z} = [1; z] \in \mathbb{R}^{n+1}$ associated to
$z \in \mathbb{R}^n$. -/
def prependOne {n : ℕ} (z : Fin n → ℝ) : Fin (n + 1) → ℝ :=
  Fin.cons 1 z

/-- Definitional formula for `prependOne`. -/
theorem prependOne_def {n : ℕ} (z : Fin n → ℝ) : prependOne z = Fin.cons 1 z := rfl

@[simp, grind =]
theorem prependOne_zero {n : ℕ} (z : Fin n → ℝ) : prependOne z 0 = 1 := rfl

@[simp, grind =]
theorem prependOne_succ {n : ℕ} (z : Fin n → ℝ) (i : Fin n) : prependOne z i.succ = z i := rfl

/-- Homogenization identity $v_d([1; z])_{\mathrm{homogenize}(\alpha)} = m_d(z)_\alpha$. -/
@[grind =]
theorem homogMonomialVec_prependOne {n : ℕ} (d : ℕ) (z : Fin n → ℝ)
    (α : BoundedMultiIndex n d) :
    homogMonomialVec d (prependOne z) (homogenizeIndex α) = inhomogMonomialVec d z α := by
  rw [homogMonomialVec_apply, inhomogMonomialVec_apply, multiPower, multiPower, Fin.prod_univ_succ,
    homogenizeIndex_apply_zero, prependOne_zero, one_pow, one_mul]
  exact Finset.prod_congr rfl fun i _ ↦ by rw [homogenizeIndex_apply_succ, prependOne_succ]

/-- The zero multi-index $0 \in \mathbb{N}_{\le d}^n$. -/
def zeroBoundedMultiIndex (n d : ℕ) : BoundedMultiIndex n d :=
  ⟨0, by simp⟩

/-- Definitional formula for `zeroBoundedMultiIndex`. -/
theorem zeroBoundedMultiIndex_def (n d : ℕ) :
    zeroBoundedMultiIndex n d = ⟨0, by simp⟩ := rfl

@[simp, grind =]
theorem zeroBoundedMultiIndex_val (n d : ℕ) : (zeroBoundedMultiIndex n d).1 = 0 := rfl

/-- The `i`-th standard unit multi-index $e_i \in \mathbb{N}_{\le d}^n$ for `1 ≤ d`. -/
def unitBoundedMultiIndex {n d : ℕ} (hd : 1 ≤ d) (i : Fin n) : BoundedMultiIndex n d :=
  ⟨Pi.single i 1, by simpa using hd⟩

/-- Definitional formula for `unitBoundedMultiIndex`. -/
theorem unitBoundedMultiIndex_def {n d : ℕ} (hd : 1 ≤ d) (i : Fin n) :
    unitBoundedMultiIndex hd i = ⟨Pi.single i 1, by simpa using hd⟩ := rfl

@[simp, grind =]
theorem unitBoundedMultiIndex_val {n d : ℕ} (hd : 1 ≤ d) (i : Fin n) :
    (unitBoundedMultiIndex hd i).1 = Pi.single i 1 := rfl

/-- Evaluating $m_d(z)$ at the zero multi-index yields $1$. -/
@[grind =]
theorem inhomogMonomialVec_zeroBoundedMultiIndex {n : ℕ} (d : ℕ) (z : Fin n → ℝ) :
    inhomogMonomialVec d z (zeroBoundedMultiIndex n d) = 1 := by
  simp [inhomogMonomialVec_apply]

/-- Evaluating $m_d(z)$ at the `i`-th unit multi-index yields $z_i$. -/
@[grind =]
theorem inhomogMonomialVec_unitBoundedMultiIndex {n d : ℕ} (hd : 1 ≤ d) (z : Fin n → ℝ)
    (i : Fin n) :
    inhomogMonomialVec d z (unitBoundedMultiIndex hd i) = z i := by
  simp [inhomogMonomialVec_apply]

/-- Every inhomogeneous monomial vector $m_d(z)$ is nonzero. -/
theorem inhomogMonomialVecLp_ne_zero {n : ℕ} (d : ℕ) (z : Fin n → ℝ) :
    inhomogMonomialVecLp d z ≠ 0 := by
  intro h
  have h0 : (inhomogMonomialVecLp d z).ofLp (zeroBoundedMultiIndex n d) = 0 := by
    rw [h]; rfl
  simp at h0


/-- Core algebraic binomial/Hankel rank-one factorization lemma: if `1 ≤ d`, and a nonzero vector
`u : HomogeneousIndex n d → ℝ` satisfies `u α * u β = u α' * u β'` whenever
`α.1 + β.1 = α'.1 + β'.1`, then there exist `a ≠ 0` and `z : Fin n → ℝ` such that
`u = a • homogMonomialVec d z`. -/
theorem eq_smul_homogMonomialVec_of_hankel_mul {n d : ℕ} (hd : 1 ≤ d)
    {u : HomogeneousIndex n d → ℝ} (hu_ne : u ≠ 0)
    (hhankel : ∀ α β α' β' : HomogeneousIndex n d,
      α.1 + β.1 = α'.1 + β'.1 → u α * u β = u α' * u β') :
    ∃ (a : ℝ) (z : Fin n → ℝ), a ≠ 0 ∧ u = a • homogMonomialVec d z := by
  have hex_pure : ∃ i₀ : Fin n, u ⟨Pi.single i₀ d, by simp⟩ ≠ 0 := by
    by_contra! hpure
    apply hu_ne
    funext α
    suffices hrec : ∀ k : ℕ, ∀ β : HomogeneousIndex n d,
        d ^ 2 - ∑ i, β.1 i ^ 2 = k → u β = 0 from
      hrec _ α rfl
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro β hk
      by_cases hsingle : ∃ i : Fin n, β.1 i = d
      · obtain ⟨i₀, hi₀⟩ := hsingle
        have hβ_eq : β = ⟨Pi.single i₀ d, by simp⟩ := by
          apply HomogeneousIndex.ext
          funext j
          by_cases hji : j = i₀
          · subst hji; simp [hi₀]
          · simp only [Pi.single_eq_of_ne hji]
            have hsum := β.2
            have hsplit := Finset.add_sum_erase Finset.univ β.1 (Finset.mem_univ i₀)
            rw [hi₀, hsum] at hsplit
            have hj_mem : j ∈ Finset.univ.erase i₀ := Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩
            have hj_le : β.1 j ≤ ∑ m ∈ Finset.univ.erase i₀, β.1 m :=
              Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hj_mem
            omega
        rw [hβ_eq]
        exact hpure i₀
      · push Not at hsingle
        have hex_pos : ∃ i : Fin n, 1 ≤ β.1 i := by
          by_contra! hall0
          have h0 : ∑ i : Fin n, β.1 i = 0 :=
            Finset.sum_eq_zero fun i _ ↦ by have := hall0 i; omega
          have := β.2; omega
        obtain ⟨i, hi_pos⟩ := hex_pos
        have hi_lt : β.1 i < d := lt_of_le_of_ne
          (by
            have := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i) (f := β.1)
            have := β.2; omega)
          (hsingle i)
        have hex_other : ∃ j : Fin n, j ≠ i ∧ 1 ≤ β.1 j := by
          by_contra! hallj
          have hsum_eq : ∑ m : Fin n, β.1 m = β.1 i := by
            rw [← Finset.add_sum_erase Finset.univ β.1 (Finset.mem_univ i)]
            have hrest : ∑ m ∈ Finset.univ.erase i, β.1 m = 0 :=
              Finset.sum_eq_zero fun m hm ↦ by
                have := hallj m (Finset.mem_erase.mp hm).1
                omega
            omega
          have := β.2; omega
        obtain ⟨j, hji, hj_pos⟩ := hex_other
        wlog hij_le : β.1 j ≤ β.1 i generalizing i j
        · exact this j hj_pos (lt_of_le_of_ne
            (by
              have := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j) (f := β.1)
              have := β.2; omega)
            (hsingle j)) i hji.symm hi_pos (le_of_not_ge hij_le)
        let f_plus : Fin n → ℕ := fun m ↦
          if m = i then β.1 i + 1 else if m = j then β.1 j - 1 else β.1 m
        let f_minus : Fin n → ℕ := fun m ↦
          if m = i then β.1 i - 1 else if m = j then β.1 j + 1 else β.1 m
        have hsum_plus : ∑ m : Fin n, f_plus m = d := by
          have h1 := Finset.add_sum_erase Finset.univ f_plus (Finset.mem_univ i)
          have hj_er : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩
          have h2 := Finset.add_sum_erase (Finset.univ.erase i) f_plus hj_er
          have h3 := Finset.add_sum_erase Finset.univ β.1 (Finset.mem_univ i)
          have h4 := Finset.add_sum_erase (Finset.univ.erase i) β.1 hj_er
          have hrest : ∑ m ∈ (Finset.univ.erase i).erase j, f_plus m =
              ∑ m ∈ (Finset.univ.erase i).erase j, β.1 m := by
            refine Finset.sum_congr rfl fun m hm ↦ ?_
            have hmj : m ≠ j := (Finset.mem_erase.mp hm).1
            have hmi : m ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1
            simp [f_plus, hmi, hmj]
          have hfi : f_plus i = β.1 i + 1 := by simp [f_plus]
          have hfj : f_plus j = β.1 j - 1 := by simp [f_plus, hji]
          have hβd := β.2
          omega
        have hsum_minus : ∑ m : Fin n, f_minus m = d := by
          have h1 := Finset.add_sum_erase Finset.univ f_minus (Finset.mem_univ i)
          have hj_er : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩
          have h2 := Finset.add_sum_erase (Finset.univ.erase i) f_minus hj_er
          have h3 := Finset.add_sum_erase Finset.univ β.1 (Finset.mem_univ i)
          have h4 := Finset.add_sum_erase (Finset.univ.erase i) β.1 hj_er
          have hrest : ∑ m ∈ (Finset.univ.erase i).erase j, f_minus m =
              ∑ m ∈ (Finset.univ.erase i).erase j, β.1 m := by
            refine Finset.sum_congr rfl fun m hm ↦ ?_
            have hmj : m ≠ j := (Finset.mem_erase.mp hm).1
            have hmi : m ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1
            simp [f_minus, hmi, hmj]
          have hfi : f_minus i = β.1 i - 1 := by simp [f_minus]
          have hfj : f_minus j = β.1 j + 1 := by simp [f_minus, hji]
          have hβd := β.2
          omega
        let β_plus : HomogeneousIndex n d := ⟨f_plus, hsum_plus⟩
        let β_minus : HomogeneousIndex n d := ⟨f_minus, hsum_minus⟩
        have hadd_eq : β.1 + β.1 = β_plus.1 + β_minus.1 := by
          funext m
          dsimp [β_plus, β_minus, f_plus, f_minus]
          by_cases hmi : m = i
          · subst hmi; simp; omega
          · by_cases hmj : m = j
            · subst hmj; simp [hmi]; omega
            · simp [hmi, hmj]
        have hsq_lt : ∑ m : Fin n, β.1 m ^ 2 < ∑ m : Fin n, f_plus m ^ 2 := by
          have hj_er : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩
          have h1 := Finset.add_sum_erase Finset.univ (fun m ↦ f_plus m ^ 2) (Finset.mem_univ i)
          have h2 := Finset.add_sum_erase (Finset.univ.erase i) (fun m ↦ f_plus m ^ 2) hj_er
          have h3 := Finset.add_sum_erase Finset.univ (fun m ↦ β.1 m ^ 2) (Finset.mem_univ i)
          have h4 := Finset.add_sum_erase (Finset.univ.erase i) (fun m ↦ β.1 m ^ 2) hj_er
          have hrest : ∑ m ∈ (Finset.univ.erase i).erase j, f_plus m ^ 2 =
              ∑ m ∈ (Finset.univ.erase i).erase j, β.1 m ^ 2 := by
            refine Finset.sum_congr rfl fun m hm ↦ ?_
            have hmj : m ≠ j := (Finset.mem_erase.mp hm).1
            have hmi : m ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1
            simp [f_plus, hmi, hmj]
          have hfi : f_plus i = β.1 i + 1 := by simp [f_plus]
          have hfj : f_plus j = β.1 j - 1 := by simp [f_plus, hji]
          obtain ⟨bj, hbj⟩ := Nat.exists_eq_add_of_le hj_pos
          have hbi_ge : 1 + bj ≤ β.1 i := hbj ▸ hij_le
          have hfj' : f_plus j = bj := by omega
          nlinarith
        have hsq_le_d2 : ∑ m : Fin n, f_plus m ^ 2 ≤ d ^ 2 := by
          rw [← hsum_plus]
          have hle : ∀ s : Finset (Fin n), ∑ m ∈ s, f_plus m ^ 2 ≤ (∑ m ∈ s, f_plus m) ^ 2 := by
            intro s
            induction s using Finset.induction_on with
            | empty => simp
            | insert a s ha ihs =>
              rw [Finset.sum_insert ha, Finset.sum_insert ha]
              calc f_plus a ^ 2 + ∑ m ∈ s, f_plus m ^ 2
                  ≤ f_plus a ^ 2 + (∑ m ∈ s, f_plus m) ^ 2 := Nat.add_le_add_left ihs _
                _ ≤ f_plus a ^ 2 + (∑ m ∈ s, f_plus m) ^ 2 +
                      2 * f_plus a * ∑ m ∈ s, f_plus m := Nat.le_add_right _ _
                _ = (f_plus a + ∑ m ∈ s, f_plus m) ^ 2 := by ring
          exact hle Finset.univ
        have hk_lt : d ^ 2 - ∑ m : Fin n, f_plus m ^ 2 < k := by omega
        have hu_plus0 : u β_plus = 0 := ih _ hk_lt β_plus rfl
        have hmul_eq := hhankel β β β_plus β_minus hadd_eq
        rw [hu_plus0, zero_mul] at hmul_eq
        exact mul_self_eq_zero.mp hmul_eq
  obtain ⟨i₀, hi₀⟩ := hex_pure
  let ε₀ : HomogeneousIndex n d := ⟨Pi.single i₀ d, by simp⟩
  let a : ℝ := u ε₀
  have ha_ne : a ≠ 0 := hi₀
  let eIdx : Fin n → HomogeneousIndex n d := fun j ↦
    ⟨fun m ↦ (if m = i₀ then d - 1 else 0) + (if m = j then 1 else 0), by
      simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      omega⟩
  have heIdx_self : eIdx i₀ = ε₀ := by
    apply HomogeneousIndex.ext
    funext m
    dsimp [eIdx, ε₀]
    by_cases hm : m = i₀
    · subst hm; simp; omega
    · simp [hm]
  let z : Fin n → ℝ := fun j ↦ a⁻¹ * u (eIdx j)
  have hz_i₀ : z i₀ = 1 := by
    dsimp [z]
    rw [heIdx_self]
    exact inv_mul_cancel₀ ha_ne
  refine ⟨a, z, ha_ne, ?_⟩
  funext α
  rw [Pi.smul_apply, smul_eq_mul, homogMonomialVec_apply]
  suffices hind : ∀ k : ℕ, ∀ β : HomogeneousIndex n d,
      d - β.1 i₀ = k → u β = a * multiPower z β.1 from
    hind _ α rfl
  intro k
  induction k with
  | zero =>
    intro β hk
    have hβ_i₀ : β.1 i₀ = d := by
      have hle : β.1 i₀ ≤ d := by
        have := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i₀) (f := β.1)
        have := β.2; omega
      omega
    have hβ_eq : β = ε₀ := by
      apply HomogeneousIndex.ext
      funext j
      by_cases hji : j = i₀
      · subst hji; simp [ε₀, hβ_i₀]
      · simp only [ε₀, Pi.single_eq_of_ne hji]
        have hsplit := Finset.add_sum_erase Finset.univ β.1 (Finset.mem_univ i₀)
        rw [hβ_i₀, β.2] at hsplit
        have hj_mem : j ∈ Finset.univ.erase i₀ := Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩
        have hj_le := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hj_mem (f := β.1)
        omega
    rw [hβ_eq, show ε₀.1 = Pi.single i₀ d from rfl, multiPower_single, hz_i₀, one_pow, mul_one]
  | succ k ih =>
    intro β hk
    have hβ_lt : β.1 i₀ < d := by omega
    have hex_j : ∃ j : Fin n, j ≠ i₀ ∧ 1 ≤ β.1 j := by
      by_contra! hallj
      have hsum_eq : ∑ m : Fin n, β.1 m = β.1 i₀ := by
        rw [← Finset.add_sum_erase Finset.univ β.1 (Finset.mem_univ i₀)]
        have hrest : ∑ m ∈ Finset.univ.erase i₀, β.1 m = 0 :=
          Finset.sum_eq_zero fun m hm ↦ by
            have := hallj m (Finset.mem_erase.mp hm).1
            omega
        omega
      have := β.2; omega
    obtain ⟨j, hji₀, hj_pos⟩ := hex_j
    let f' : Fin n → ℕ := fun m ↦
      if m = i₀ then β.1 i₀ + 1 else if m = j then β.1 j - 1 else β.1 m
    have hf'_sum : ∑ m : Fin n, f' m = d := by
      have hj_er : j ∈ Finset.univ.erase i₀ := Finset.mem_erase.mpr ⟨hji₀, Finset.mem_univ j⟩
      have h1 := Finset.add_sum_erase Finset.univ f' (Finset.mem_univ i₀)
      have h2 := Finset.add_sum_erase (Finset.univ.erase i₀) f' hj_er
      have h3 := Finset.add_sum_erase Finset.univ β.1 (Finset.mem_univ i₀)
      have h4 := Finset.add_sum_erase (Finset.univ.erase i₀) β.1 hj_er
      have hrest : ∑ m ∈ (Finset.univ.erase i₀).erase j, f' m =
          ∑ m ∈ (Finset.univ.erase i₀).erase j, β.1 m := by
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        have hmj : m ≠ j := (Finset.mem_erase.mp hm).1
        have hmi : m ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1
        simp [f', hmi, hmj]
      have hfi : f' i₀ = β.1 i₀ + 1 := by simp [f']
      have hfj : f' j = β.1 j - 1 := by simp [f', hji₀]
      have hβd := β.2
      omega
    let β' : HomogeneousIndex n d := ⟨f', hf'_sum⟩
    have hadd_eq : β.1 + ε₀.1 = β'.1 + (eIdx j).1 := by
      funext m
      dsimp [β', f', ε₀, eIdx]
      by_cases hmi : m = i₀
      · subst hmi; simp [Ne.symm hji₀]; omega
      · by_cases hmj : m = j
        · subst hmj; simp [hmi]; omega
        · simp [hmi, hmj]
    have hmul_eq := hhankel β ε₀ β' (eIdx j) hadd_eq
    have hk' : d - β'.1 i₀ = k := by
      change d - (if i₀ = i₀ then β.1 i₀ + 1 else _) = k
      simp only [↓reduceIte]; omega
    have hu_β' := ih β' hk'
    have hmp_eq : multiPower z β'.1 * z j = multiPower z β.1 := by
      have hadd_z : β'.1 + Pi.single j 1 = β.1 + Pi.single i₀ 1 := by
        funext m
        dsimp [β', f']
        by_cases hmi : m = i₀
        · subst hmi; simp [Pi.single_eq_of_ne hji₀.symm]
        · by_cases hmj : m = j
          · subst hmj; simp [hmi]; omega
          · simp [hmi, hmj]
      have hprod := congrArg (multiPower z) hadd_z
      rw [multiPower_add, multiPower_add, multiPower_single, pow_one, multiPower_single, pow_one,
        hz_i₀, mul_one] at hprod
      exact hprod
    have hcalc : u β * a = (a * multiPower z β.1) * a := by
      calc u β * a = u β * u ε₀ := rfl
        _ = u β' * u (eIdx j) := hmul_eq
        _ = (a * multiPower z β'.1) * (a * z j) := by
            rw [hu_β']
            have hzj : a * z j = u (eIdx j) := mul_inv_cancel_left₀ ha_ne (u (eIdx j))
            rw [hzj]
        _ = (a * (multiPower z β'.1 * z j)) * a := by ring
        _ = (a * multiPower z β.1) * a := by rw [hmp_eq]
    exact mul_right_cancel₀ ha_ne hcalc

end Papers.arxiv_2605_06854
