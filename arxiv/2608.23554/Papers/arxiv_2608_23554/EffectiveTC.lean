module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniil Dmitriev, Zhihan Huang, Yuting Wei,
   "Provably adaptive sampling with uniform and remasking discrete diffusion models",
   arXiv:2608.23554 (v1), https://arxiv.org/abs/2608.23554. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_23554.DiscretizationDTC

import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Connection to the Effective Total Correlation for the Masking Process

This module formalizes Appendix D (`appendix/etc.tex`, lines 1–52)
of `arXiv:2608.23554v1`:

1. **Pairwise coordinate erasure, conditional pairwise mutual information, and dual total
   correlation nonnegativity** (`erasePairCoord`, `insertPairCoord`, `erasePairMarginal`,
   `condPairMutualInfo`, `condPairMutualInfo_nonneg`, `dualTotalCorrelation_nonneg`):
   defines $\mathrm{I}(X^i \,;\, X^j \mid X^{-i, j})$ for $i \neq j$, proves its nonnegativity via
   KL divergence, and deduces unconditional nonnegativity $\mathrm{DTC}(p) \ge 0$ for every
   probability distribution $p$ on $\mathcal{V}^d$ by coordinate induction.
2. **Effective total correlation and exact masking identities** (`effectiveTotalCorrelation`,
   `optMask_miMixedPartialDeriv_eq_neg_miPartialDerivV`,
   `neg_integral_min_one_mul_deriv_eq_integral_sub`,
   `masking_dtc_deriv_eq_neg_sum_condPairMutualInfo`,
   `integral_dualTotalCorrelation_mask_eq_effectiveTotalCorrelation`):
   proves the stronger masking second-derivative identity on `Option (Fin S)`
   $\frac{\partial^2}{\partial t \partial v} \mathrm{I}(X_t^i \,;\, X_v^{-i}) =
   -\frac{\partial}{\partial v} \mathrm{I}(X_t^i \,;\, X_v^{-i})$, the exact derivative identity
   $\frac{\mathrm{d}}{\mathrm{d}t} \mathrm{DTC}(X_t) =
   -\sum_{i \neq j} \mathrm{I}(X_t^i \,;\, X_t^j \mid X_t^{-i, j})$, and the Proposition of
   Appendix D:
   $$\int_0^1 \mathrm{DTC}(X_t) \, \mathrm{d}t = \mathcal{D}(q_{\mathrm{data}}) :=
     \int_0^\infty \min(1, t) \sum_{i \neq j}
       \mathrm{I}(X_t^i \,;\, X_t^j \mid X_t^{-i, j}) \, \mathrm{d}t.$$

## Main declarations

- `Papers.arxiv_2608_23554.erasePairCoord`, `Papers.arxiv_2608_23554.insertPairCoord`,
  `Papers.arxiv_2608_23554.erasePairMarginal`, `Papers.arxiv_2608_23554.condPairMutualInfo`.
- `Papers.arxiv_2608_23554.condPairMutualInfo_nonneg`,
  `Papers.arxiv_2608_23554.dualTotalCorrelation_nonneg`.
- `Papers.arxiv_2608_23554.effectiveTotalCorrelation`,
  `Papers.arxiv_2608_23554.optMask_miMixedPartialDeriv_eq_neg_miPartialDerivV`,
  `Papers.arxiv_2608_23554.neg_integral_min_one_mul_deriv_eq_integral_sub`,
  `Papers.arxiv_2608_23554.masking_dtc_deriv_eq_neg_sum_condPairMutualInfo`,
  `Papers.arxiv_2608_23554.integral_dualTotalCorrelation_mask_eq_effectiveTotalCorrelation`.

## Source correspondence

- `appendix/etc.tex`:
  - Line 5: `erasePairCoord`, `erasePairMarginal`, `condPairMutualInfo`,
    `effectiveTotalCorrelation`.
  - Lines 8–42 (Proposition and proof): `neg_integral_min_one_mul_deriv_eq_integral_sub`,
    `masking_dtc_deriv_eq_neg_sum_condPairMutualInfo`,
    `integral_dualTotalCorrelation_mask_eq_effectiveTotalCorrelation`.
  - Lines 43–51: `optMask_miMixedPartialDeriv_eq_neg_miPartialDerivV`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Finset MeasureTheory Real
open scoped BigOperators Matrix Topology

namespace Papers.arxiv_2608_23554

/-! ### 1. Pairwise Coordinate Erasure, Conditional Mutual Information, and DTC Nonnegativity -/

section PairwiseConditionalMI

variable {d : ℕ} {V : Type*}

/-- Leave-two-out coordinate tuple $x^{-i, j} \in \mathcal{V}^{d-2}$ (for $i \neq j$), represented
as the restriction of $x : \mathrm{Fin}\, d \to V$ to `{k : Fin d // k ≠ i ∧ k ≠ j}`. -/
def erasePairCoord (x : Fin d → V) (i j : Fin d) : {k : Fin d // k ≠ i ∧ k ≠ j} → V :=
  fun k ↦ x k.1

/-- Definitional unfolding of `erasePairCoord`. -/
lemma erasePairCoord_def (x : Fin d → V) (i j : Fin d) :
    erasePairCoord x i j = fun k ↦ x k.1 := by
  unfold erasePairCoord; rfl

@[simp, grind =]
lemma erasePairCoord_apply (x : Fin d → V) (i j : Fin d)
    (k : {k : Fin d // k ≠ i ∧ k ≠ j}) :
    erasePairCoord x i j k = x k.1 := by
  unfold erasePairCoord; rfl

/-- Reconstructs a full vector in $\mathcal{V}^d$ from a pair-erased context
$z : \{k : \mathrm{Fin}\, d // k \neq i \wedge k \neq j\} \to V$ and coordinate values $a, b \in V$
at indices $i$ and $j$. -/
def insertPairCoord (i j : Fin d) (z : {k : Fin d // k ≠ i ∧ k ≠ j} → V) (a b : V) :
    Fin d → V :=
  fun k ↦ if hki : k = i then a else if hkj : k = j then b else z ⟨k, hki, hkj⟩

/-- Definitional unfolding of `insertPairCoord`. -/
lemma insertPairCoord_def (i j : Fin d) (z : {k : Fin d // k ≠ i ∧ k ≠ j} → V) (a b : V) :
    insertPairCoord i j z a b =
      fun k ↦ if hki : k = i then a else if hkj : k = j then b else z ⟨k, hki, hkj⟩ := by
  unfold insertPairCoord; rfl

@[simp, grind =]
lemma insertPairCoord_apply_first (i j : Fin d)
    (z : {k : Fin d // k ≠ i ∧ k ≠ j} → V) (a b : V) :
    insertPairCoord i j z a b i = a := by
  simp [insertPairCoord]

@[simp, grind =]
lemma insertPairCoord_apply_second {i j : Fin d} (hij : i ≠ j)
    (z : {k : Fin d // k ≠ i ∧ k ≠ j} → V) (a b : V) :
    insertPairCoord i j z a b j = b := by
  simp [insertPairCoord, hij.symm]

@[simp, grind =]
lemma insertPairCoord_apply_other (i j : Fin d)
    (z : {k : Fin d // k ≠ i ∧ k ≠ j} → V) (a b : V)
    {k : Fin d} (hki : k ≠ i) (hkj : k ≠ j) :
    insertPairCoord i j z a b k = z ⟨k, hki, hkj⟩ := by
  simp [insertPairCoord, hki, hkj]

@[simp, grind =]
lemma erasePairCoord_insertPairCoord (i j : Fin d)
    (z : {k : Fin d // k ≠ i ∧ k ≠ j} → V) (a b : V) :
    erasePairCoord (insertPairCoord i j z a b) i j = z := by
  ext ⟨k, hki, hkj⟩
  simp [erasePairCoord, insertPairCoord, hki, hkj]

lemma insertPairCoord_erasePairCoord_self (x : Fin d → V) (i j : Fin d) :
    insertPairCoord i j (erasePairCoord x i j) (x i) (x j) = x := by
  ext k
  by_cases hki : k = i
  · subst hki; simp
  · by_cases hkj : k = j
    · subst hkj; simp [insertPairCoord, hki]
    · simp [insertPairCoord, erasePairCoord, hki, hkj]

private def equivPairCoordSplit {i j : Fin d} (hij : i ≠ j) :
    (Fin d → V) ≃ V × V × ({k : Fin d // k ≠ i ∧ k ≠ j} → V) where
  toFun x := (x i, x j, erasePairCoord x i j)
  invFun p := insertPairCoord i j p.2.2 p.1 p.2.1
  left_inv x := insertPairCoord_erasePairCoord_self x i j
  right_inv p := by
    rcases p with ⟨a, b, z⟩
    simp [hij]

private lemma sum_equivPairCoordSplit [Fintype V] {M : Type*} [AddCommMonoid M]
    {i j : Fin d} (hij : i ≠ j) (f : (Fin d → V) → M) :
    ∑ x : Fin d → V, f x =
      ∑ z : {k : Fin d // k ≠ i ∧ k ≠ j} → V,
        ∑ a : V, ∑ b : V, f (insertPairCoord i j z a b) := by
  rw [← (equivPairCoordSplit hij).symm.sum_comp f, Fintype.sum_prod_type]
  have hswap : ∀ a : V,
      (∑ p : V × ({k : Fin d // k ≠ i ∧ k ≠ j} → V),
        f ((equivPairCoordSplit hij).symm (a, p))) =
      ∑ z : {k : Fin d // k ≠ i ∧ k ≠ j} → V,
        ∑ b : V, f (insertPairCoord i j z a b) := fun a ↦ by
    rw [Fintype.sum_prod_type, sum_comm]
    rfl
  simp_rw [hswap]
  exact sum_comm

/-- Marginal distribution of $X^{-i, j}$ on `{k : Fin d // k ≠ i ∧ k ≠ j} → V`. -/
def erasePairMarginal [Fintype V] (p : (Fin d → V) → ℝ) (i j : Fin d)
    (z : {k : Fin d // k ≠ i ∧ k ≠ j} → V) : ℝ :=
  if i = j then
    ∑ a : V, p (insertPairCoord i j z a a)
  else
    ∑ a : V, ∑ b : V, p (insertPairCoord i j z a b)

/-- Definitional unfolding of `erasePairMarginal`. -/
lemma erasePairMarginal_def [Fintype V] (p : (Fin d → V) → ℝ) (i j : Fin d)
    (z : {k : Fin d // k ≠ i ∧ k ≠ j} → V) :
    erasePairMarginal p i j z =
      if i = j then
        ∑ a : V, p (insertPairCoord i j z a a)
      else
        ∑ a : V, ∑ b : V, p (insertPairCoord i j z a b) := by
  unfold erasePairMarginal; rfl

@[simp, grind =]
lemma erasePairMarginal_of_ne [Fintype V] (p : (Fin d → V) → ℝ) {i j : Fin d} (hij : i ≠ j)
    (z : {k : Fin d // k ≠ i ∧ k ≠ j} → V) :
    erasePairMarginal p i j z = ∑ a : V, ∑ b : V, p (insertPairCoord i j z a b) := by
  simp [erasePairMarginal, hij]

theorem erasePairMarginal_nonneg [Fintype V] {p : (Fin d → V) → ℝ} (hp : ∀ x, 0 ≤ p x)
    (i j : Fin d) (z : {k : Fin d // k ≠ i ∧ k ≠ j} → V) :
    0 ≤ erasePairMarginal p i j z := by
  rw [erasePairMarginal_def]
  split_ifs
  · exact sum_nonneg fun a _ ↦ hp _
  · exact sum_nonneg fun a _ ↦ sum_nonneg fun b _ ↦ hp _

private lemma looMarginal_le_erasePairMarginal [Fintype V] {p : (Fin d → V) → ℝ}
    (hp : ∀ x, 0 ≤ p x) {i j : Fin d} (hij : i ≠ j) (x : Fin d → V) :
    looMarginal p i (eraseCoord x i) ≤ erasePairMarginal p i j (erasePairCoord x i j) ∧
      looMarginal p j (eraseCoord x j) ≤ erasePairMarginal p i j (erasePairCoord x i j) := by
  rw [erasePairMarginal_of_ne p hij]
  have h_i : looMarginal p i (eraseCoord x i) =
      ∑ a : V, p (insertPairCoord i j (erasePairCoord x i j) a (x j)) := by
    rw [looMarginal_def]
    refine sum_congr rfl fun a _ ↦ congrArg p ?_
    ext k
    by_cases hki : k = i
    · subst hki; simp
    · by_cases hkj : k = j
      · subst hkj; simp [insertPairCoord, hki]
      · simp [insertPairCoord, erasePairCoord, hki, hkj]
  have h_j : looMarginal p j (eraseCoord x j) =
      ∑ b : V, p (insertPairCoord i j (erasePairCoord x i j) (x i) b) := by
    rw [looMarginal_def]
    refine sum_congr rfl fun b _ ↦ congrArg p ?_
    ext k
    by_cases hki : k = i
    · subst hki; simp [hij]
    · by_cases hkj : k = j
      · subst hkj; simp [insertPairCoord, hki]
      · simp [insertPairCoord, erasePairCoord, hki, hkj]
  refine ⟨?_, ?_⟩
  · rw [h_i]
    exact sum_le_sum fun a _ ↦
      single_le_sum (fun b _ ↦ hp (insertPairCoord i j (erasePairCoord x i j) a b)) (mem_univ (x j))
  · rw [h_j, sum_comm]
    exact sum_le_sum fun b _ ↦
      single_le_sum (fun a _ ↦ hp (insertPairCoord i j (erasePairCoord x i j) a b)) (mem_univ (x i))

/-- Conditional pairwise mutual information
$\mathrm{I}(X^i \,;\, X^j \mid X^{-i, j}) =
\mathrm{H}(X^{-j}) + \mathrm{H}(X^{-i}) - \mathrm{H}(X^{-i, j}) - \mathrm{H}(X)$ for $i \neq j$
(and $0$ when $i = j$) (`appendix/etc.tex`, line 5). -/
def condPairMutualInfo [Fintype V] (p : (Fin d → V) → ℝ) (i j : Fin d) : ℝ :=
  if i = j then 0
  else looEntropy p j + looEntropy p i - shannonEntropy (erasePairMarginal p i j) -
    shannonEntropy p

/-- Definitional unfolding of `condPairMutualInfo`. -/
lemma condPairMutualInfo_def [Fintype V] (p : (Fin d → V) → ℝ) (i j : Fin d) :
    condPairMutualInfo p i j =
      if i = j then 0
      else looEntropy p j + looEntropy p i - shannonEntropy (erasePairMarginal p i j) -
        shannonEntropy p := by
  unfold condPairMutualInfo; rfl

@[simp, grind =]
lemma condPairMutualInfo_self [Fintype V] (p : (Fin d → V) → ℝ) (i : Fin d) :
    condPairMutualInfo p i i = 0 := by
  simp [condPairMutualInfo]

lemma condPairMutualInfo_of_ne [Fintype V] (p : (Fin d → V) → ℝ) {i j : Fin d} (hij : i ≠ j) :
    condPairMutualInfo p i j =
      looEntropy p j + looEntropy p i - shannonEntropy (erasePairMarginal p i j) -
        shannonEntropy p := by
  simp [condPairMutualInfo, hij]

/-- **Nonnegativity of conditional pairwise mutual information**:
$0 \le \mathrm{I}(X^i \,;\, X^j \mid X^{-i, j})$ for every probability distribution $p$ on
$\mathcal{V}^d$. -/
theorem condPairMutualInfo_nonneg [Fintype V] {p : (Fin d → V) → ℝ}
    (hp : ∀ x, 0 ≤ p x) (hsum : ∑ x : Fin d → V, p x = 1) (i j : Fin d) :
    0 ≤ condPairMutualInfo p i j := by
  by_cases hij : i = j
  · subst hij; simp
  rw [condPairMutualInfo_of_ne p hij]
  let q : (Fin d → V) → ℝ := fun x ↦
    looMarginal p j (eraseCoord x j) * looMarginal p i (eraseCoord x i) /
      erasePairMarginal p i j (erasePairCoord x i j)
  have h_ins_i : ∀ (z : {k : Fin d // k ≠ i ∧ k ≠ j} → V) (a b : V),
      looMarginal p i (eraseCoord (insertPairCoord i j z a b) i) =
        ∑ a' : V, p (insertPairCoord i j z a' b) := by
    intro z a b
    rw [looMarginal_def]
    refine sum_congr rfl fun a' _ ↦ congrArg p ?_
    ext k
    by_cases hki : k = i
    · subst hki; simp
    · by_cases hkj : k = j
      · subst hkj; simp [insertPairCoord, hki]
      · simp [insertPairCoord, hki, hkj]
  have h_ins_j : ∀ (z : {k : Fin d // k ≠ i ∧ k ≠ j} → V) (a b : V),
      looMarginal p j (eraseCoord (insertPairCoord i j z a b) j) =
        ∑ b' : V, p (insertPairCoord i j z a b') := by
    intro z a b
    rw [looMarginal_def]
    refine sum_congr rfl fun b' _ ↦ congrArg p ?_
    ext k
    by_cases hki : k = i
    · subst hki; simp [hij]
    · by_cases hkj : k = j
      · subst hkj; simp [insertPairCoord, hki]
      · simp [insertPairCoord, hki, hkj]
  have hq_sum : ∑ x : Fin d → V, q x = 1 := by
    rw [sum_equivPairCoordSplit hij]
    have hinner : ∀ z : {k : Fin d // k ≠ i ∧ k ≠ j} → V,
        ∑ a : V, ∑ b : V, q (insertPairCoord i j z a b) = erasePairMarginal p i j z := by
      intro z
      simp only [q, erasePairCoord_insertPairCoord, h_ins_i, h_ins_j]
      simp_rw [← sum_div]
      have hprod :
          (∑ a : V, ∑ b : V,
            (∑ b' : V, p (insertPairCoord i j z a b')) *
              (∑ a' : V, p (insertPairCoord i j z a' b))) =
          erasePairMarginal p i j z * erasePairMarginal p i j z := by
        simp_rw [← mul_sum, ← sum_mul]
        rw [erasePairMarginal_of_ne p hij, sum_comm (s := univ) (t := univ)
          (f := fun b a' ↦ p (insertPairCoord i j z a' b))]
      rw [hprod]
      by_cases hz : erasePairMarginal p i j z = 0
      · simp [hz]
      · exact mul_div_cancel_right₀ _ hz
    simp_rw [hinner, erasePairMarginal_of_ne p hij, ← sum_equivPairCoordSplit hij, hsum]
  have hkl_sum : ∑ x : Fin d → V, klTerm (p x) (q x) =
      looEntropy p j + looEntropy p i - shannonEntropy (erasePairMarginal p i j) -
        shannonEntropy p := by
    have hpt : ∀ x : Fin d → V, klTerm (p x) (q x) =
        p x * Real.log (p x) +
          p x * Real.log (erasePairMarginal p i j (erasePairCoord x i j)) -
          p x * Real.log (looMarginal p j (eraseCoord x j)) -
          p x * Real.log (looMarginal p i (eraseCoord x i)) - p x + q x := by
      intro x
      rcases eq_or_lt_of_le (hp x) with hx0 | hx_pos
      · by_cases hq0 : q x = 0
        · rw [klTerm_def]; simp [← hx0, hq0]
        · rw [klTerm_eq_of_ne_zero _ hq0, ← hx0]; ring
      · have hlj_pos : 0 < looMarginal p j (eraseCoord x j) :=
          lt_of_lt_of_le hx_pos (le_looMarginal hp x j)
        have hli_pos : 0 < looMarginal p i (eraseCoord x i) :=
          lt_of_lt_of_le hx_pos (le_looMarginal hp x i)
        have hep_pos : 0 < erasePairMarginal p i j (erasePairCoord x i j) :=
          lt_of_lt_of_le hli_pos (looMarginal_le_erasePairMarginal hp hij x).1
        have hq_pos : 0 < q x := div_pos (mul_pos hlj_pos hli_pos) hep_pos
        rw [klTerm_eq_of_ne_zero _ hq_pos.ne', Real.log_div hx_pos.ne' hq_pos.ne']
        dsimp [q]
        rw [Real.log_div (mul_pos hlj_pos hli_pos).ne' hep_pos.ne',
          Real.log_mul hlj_pos.ne' hli_pos.ne']
        ring
    simp_rw [hpt, sum_add_distrib, sum_sub_distrib, sum_add_distrib, hsum, hq_sum]
    have hloo_eq : ∀ r : Fin d,
        ∑ x : Fin d → V, p x * Real.log (looMarginal p r (eraseCoord x r)) = -looEntropy p r := by
      intro r
      rw [looEntropy_def, shannonEntropy_def, neg_neg, sum_equivCoordSplit r]
      refine sum_congr rfl fun xM _ ↦ ?_
      simp only [eraseCoord_insertCoord, ← sum_mul, ← looMarginal_def]
    have hep_eq :
        ∑ x : Fin d → V, p x * Real.log (erasePairMarginal p i j (erasePairCoord x i j)) =
          -shannonEntropy (erasePairMarginal p i j) := by
      rw [shannonEntropy_def, neg_neg, sum_equivPairCoordSplit hij]
      refine sum_congr rfl fun z _ ↦ ?_
      simp only [erasePairCoord_insertPairCoord, ← sum_mul, ← erasePairMarginal_of_ne p hij]
    rw [hloo_eq j, hloo_eq i, hep_eq, shannonEntropy_def p]
    ring
  rw [← hkl_sum]
  refine sum_nonneg fun x _ ↦ ?_
  have hq_nn : 0 ≤ q x := div_nonneg
    (mul_nonneg (looMarginal_nonneg hp j _) (looMarginal_nonneg hp i _))
    (erasePairMarginal_nonneg hp i j _)
  rcases eq_or_lt_of_le hq_nn with hq0 | hq_pos
  · have hpx0 : p x = 0 := by
      by_contra hne
      have hx_pos : 0 < p x := lt_of_le_of_ne (hp x) (Ne.symm hne)
      have hlj_pos : 0 < looMarginal p j (eraseCoord x j) :=
        lt_of_lt_of_le hx_pos (le_looMarginal hp x j)
      have hli_pos : 0 < looMarginal p i (eraseCoord x i) :=
        lt_of_lt_of_le hx_pos (le_looMarginal hp x i)
      have hep_pos : 0 < erasePairMarginal p i j (erasePairCoord x i j) :=
        lt_of_lt_of_le hli_pos (looMarginal_le_erasePairMarginal hp hij x).1
      linarith [div_pos (mul_pos hlj_pos hli_pos) hep_pos]
    rw [klTerm_def]; simp [hpx0, ← hq0]
  · exact klTerm_nonneg (hp x) hq_pos

private lemma shannonEntropy_comp_equiv {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (p : β → ℝ) :
    shannonEntropy (p ∘ e) = shannonEntropy p := by
  rw [shannonEntropy_def, shannonEntropy_def]
  simp only [Function.comp_apply]
  rw [e.sum_comp (fun y ↦ p y * Real.log (p y))]

private def equivEraseLast (n : ℕ) : {j : Fin (n + 1) // j ≠ Fin.last n} ≃ Fin n where
  toFun j := j.1.castPred j.2
  invFun k := ⟨k.castSucc, Fin.castSucc_ne_last k⟩
  left_inv j := Subtype.ext (Fin.castSucc_castPred j.1 j.2)
  right_inv k := Fin.castPred_castSucc (i := k)

/-- Inductive decomposition of dual total correlation:
$\mathrm{DTC}(X_0, \dots, X_n) = \mathrm{DTC}(X_0, \dots, X_{n-1}) +
\sum_{i < n} \mathrm{I}(X_i \,;\, X_n \mid X^{-i, n})$. -/
private theorem dualTotalCorrelation_succ {n : ℕ} [Fintype V]
    (p : (Fin (n + 1) → V) → ℝ) :
    let pInit : (Fin n → V) → ℝ := fun y ↦ looMarginal p (Fin.last n) (y ∘ equivEraseLast n)
    dualTotalCorrelation p =
      dualTotalCorrelation pInit +
        ∑ i : Fin n, condPairMutualInfo p i.castSucc (Fin.last n) := by
  intro pInit
  let eLast : ({j : Fin (n + 1) // j ≠ Fin.last n} → V) ≃ (Fin n → V) :=
    Equiv.arrowCongr (equivEraseLast n) (Equiv.refl V)
  have hpInit_eq : pInit = looMarginal p (Fin.last n) ∘ eLast.symm := by
    ext y; rfl
  have hH_init : shannonEntropy pInit = looEntropy p (Fin.last n) := by
    rw [hpInit_eq, looEntropy_def, shannonEntropy_comp_equiv]
  have hloo_init : ∀ i : Fin n,
      looEntropy pInit i =
        shannonEntropy (erasePairMarginal p i.castSucc (Fin.last n)) := by
    intro i
    have hij : i.castSucc ≠ Fin.last n := Fin.castSucc_ne_last i
    let subEquiv : {k : Fin (n + 1) // k ≠ i.castSucc ∧ k ≠ Fin.last n} ≃
        {k : Fin n // k ≠ i} :=
      { toFun := fun k ↦
          ⟨k.1.castPred k.2.2, fun h ↦ k.2.1 (by
            have h1 := congrArg Fin.castSucc h
            rwa [Fin.castSucc_castPred k.1 k.2.2] at h1)⟩
        invFun := fun k ↦
          ⟨k.1.castSucc,
            fun h ↦ k.2 (Fin.castSucc_inj.mp h),
            Fin.castSucc_ne_last k.1⟩
        left_inv := fun k ↦ Subtype.ext (Fin.castSucc_castPred k.1 k.2.2)
        right_inv := fun k ↦ Subtype.ext (Fin.castPred_castSucc (i := k.1)) }
    let domEquiv : ({k : Fin n // k ≠ i} → V) ≃
        ({k : Fin (n + 1) // k ≠ i.castSucc ∧ k ≠ Fin.last n} → V) :=
      Equiv.arrowCongr subEquiv.symm (Equiv.refl V)
    have hmarg : looMarginal pInit i =
        erasePairMarginal p i.castSucc (Fin.last n) ∘ domEquiv := by
      ext yM
      rw [looMarginal_def, Function.comp_apply, erasePairMarginal_of_ne p hij]
      refine sum_congr rfl fun a _ ↦ ?_
      dsimp [pInit]
      rw [looMarginal_def]
      refine sum_congr rfl fun b _ ↦ congrArg p ?_
      ext k
      by_cases hkl : k = Fin.last n
      · subst hkl
        rw [insertCoord_same, insertPairCoord_apply_second hij]
      · rw [insertCoord_other (Fin.last n) _ b hkl]
        by_cases hki : k = i.castSucc
        · subst hki
          have heq : equivEraseLast n ⟨i.castSucc, hkl⟩ = i := Fin.castPred_castSucc (i := i)
          simp [heq]
        · have heq : equivEraseLast n ⟨k, hkl⟩ ≠ i := fun h ↦ hki (by
            have h1 := congrArg Fin.castSucc h
            simpa [equivEraseLast, Fin.castSucc_castPred k hkl] using h1)
          simp only [Function.comp_apply, insertCoord_other i yM a heq,
            insertPairCoord_apply_other _ _ _ a b hki hkl]
          rfl
    rw [looEntropy_def, hmarg, shannonEntropy_comp_equiv]
  rw [dualTotalCorrelation_def, Fin.sum_univ_castSucc, condCoordEntropy_def,
    dualTotalCorrelation_def]
  simp only [condCoordEntropy_def, hH_init, hloo_init]
  have hpair : ∀ i : Fin n,
      condPairMutualInfo p i.castSucc (Fin.last n) =
        looEntropy p (Fin.last n) + looEntropy p i.castSucc -
          shannonEntropy (erasePairMarginal p i.castSucc (Fin.last n)) - shannonEntropy p :=
    fun i ↦ condPairMutualInfo_of_ne p (Fin.castSucc_ne_last i)
  simp_rw [hpair, sum_sub_distrib, sum_add_distrib]
  ring

/-- **Unconditional nonnegativity of dual total correlation**:
$0 \le \mathrm{DTC}(p)$ for any probability distribution $p$ on $\mathcal{V}^d$. -/
theorem dualTotalCorrelation_nonneg {d : ℕ} [Fintype V] {p : (Fin d → V) → ℝ}
    (hp : ∀ x, 0 ≤ p x) (hsum : ∑ x : Fin d → V, p x = 1) :
    0 ≤ dualTotalCorrelation p := by
  induction d with
  | zero =>
    rw [dualTotalCorrelation_def, shannonEntropy_def]
    have huniq : ∀ x : Fin 0 → V, x = Fin.elim0 := fun x ↦ funext fun i ↦ Fin.elim0 i
    have huniv : (univ : Finset (Fin 0 → V)) = {Fin.elim0} := by
      ext x
      simp only [mem_univ, mem_singleton, true_iff]
      exact huniq x
    rw [huniv, sum_singleton] at hsum ⊢
    simp [hsum]
  | succ n ih =>
    rw [dualTotalCorrelation_succ p]
    let eLast : ({j : Fin (n + 1) // j ≠ Fin.last n} → V) ≃ (Fin n → V) :=
      Equiv.arrowCongr (equivEraseLast n) (Equiv.refl V)
    let pInit : (Fin n → V) → ℝ := fun y ↦ looMarginal p (Fin.last n) (y ∘ equivEraseLast n)
    have hpInit_nn : ∀ y : Fin n → V, 0 ≤ pInit y :=
      fun y ↦ looMarginal_nonneg hp (Fin.last n) _
    have hpInit_sum : ∑ y : Fin n → V, pInit y = 1 := by
      have heq : ∑ y : Fin n → V, pInit y =
          ∑ xM : {j : Fin (n + 1) // j ≠ Fin.last n} → V, looMarginal p (Fin.last n) xM :=
        eLast.symm.sum_comp (looMarginal p (Fin.last n))
      rw [heq, sum_looMarginal, hsum]
    exact add_nonneg (ih hpInit_nn hpInit_sum)
      (sum_nonneg fun i _ ↦ condPairMutualInfo_nonneg hp hsum i.castSucc (Fin.last n))

end PairwiseConditionalMI

/-! ### 2. Effective Total Correlation and Masking Process Identities -/

section EffectiveTotalCorrelation

/-- **Effective total correlation $\mathcal{D}(q_{\mathrm{data}})$ for the masking process
(`appendix/etc.tex`, line 5)**:
$$\mathcal{D}(q_0) := \int_0^\infty \min(1, t) \sum_{i \neq j}
  \mathrm{I}(X_t^i \,;\, X_t^j \mid X_t^{-i, j}) \, \mathrm{d}t$$
where $X_t \sim \mathrm{forwardMarginal}(\mathrm{remaskLiftDist}\, q_0,
\mathrm{remaskTransition}\, S\, 1\, t)$. -/
def effectiveTotalCorrelation (S : ℕ) {d : ℕ} (q0 : (Fin d → Fin S) → ℝ) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ),
    min 1 t * ∑ i : Fin d, ∑ j ∈ univ.erase i,
      condPairMutualInfo
        (forwardMarginal (remaskLiftDist q0) (fun _ ↦ remaskTransition S 1 t)) i j

/-- Definitional unfolding of `effectiveTotalCorrelation`. -/
lemma effectiveTotalCorrelation_def (S : ℕ) {d : ℕ} (q0 : (Fin d → Fin S) → ℝ) :
    effectiveTotalCorrelation S q0 =
      ∫ t in Set.Ioi (0 : ℝ),
        min 1 t * ∑ i : Fin d, ∑ j ∈ univ.erase i,
          condPairMutualInfo
            (forwardMarginal (remaskLiftDist q0) (fun _ ↦ remaskTransition S 1 t)) i j := by
  unfold effectiveTotalCorrelation; rfl

/-- **Integration-by-parts identity (`appendix/etc.tex`, lines 22–24)**:
for any $T \ge 1$ and continuously differentiable $f : [0, T] \to \mathbb{R}$,
$$-\int_0^T \min(1, t) \, f'(t) \, \mathrm{d}t = \int_0^1 f(t) \, \mathrm{d}t - f(T).$$ -/
theorem neg_integral_min_one_mul_deriv_eq_integral_sub {T : ℝ} (hT : 1 ≤ T)
    {f f' : ℝ → ℝ} (hf_cont : ContinuousOn f (Set.Icc 0 T))
    (hf'_cont : ContinuousOn f' (Set.Icc 0 T))
    (hderiv : ∀ t ∈ Set.Ioo 0 T, HasDerivAt f (f' t) t) :
    -(∫ t in (0 : ℝ)..T, min 1 t * f' t) = (∫ t in (0 : ℝ)..1, f t) - f T := by
  have h01 : (0 : ℝ) ≤ 1 := zero_le_one
  have hint_all : IntervalIntegrable (fun t ↦ min 1 t * f' t) MeasureTheory.volume 0 T :=
    ((continuous_const.min continuous_id').continuousOn.mul hf'_cont).intervalIntegrable_of_Icc
      (by linarith)
  have h01_sub : Set.uIcc 0 1 ⊆ Set.uIcc 0 T := by
    rw [Set.uIcc_of_le h01, Set.uIcc_of_le (by linarith)]
    exact Set.Icc_subset_Icc_right hT
  have h1T_sub : Set.uIcc 1 T ⊆ Set.uIcc 0 T := by
    rw [Set.uIcc_of_le hT, Set.uIcc_of_le (by linarith)]
    exact Set.Icc_subset_Icc_left h01
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hint_all.mono_set h01_sub) (hint_all.mono_set h1T_sub)
  have hleft : (∫ t in (0 : ℝ)..1, min 1 t * f' t) = ∫ t in (0 : ℝ)..1, t * f' t := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le h01] at ht
    rw [min_eq_right ht.2]
  have hright : (∫ t in (1 : ℝ)..T, min 1 t * f' t) = ∫ t in (1 : ℝ)..T, f' t := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hT] at ht
    rw [min_eq_left ht.1, one_mul]
  have hf01 : ContinuousOn f (Set.Icc 0 1) := hf_cont.mono (Set.Icc_subset_Icc_right hT)
  have hf'01 : ContinuousOn f' (Set.Icc 0 1) := hf'_cont.mono (Set.Icc_subset_Icc_right hT)
  have hprod_ftc :
      (∫ t in (0 : ℝ)..1, (f t + t * f' t)) = 1 * f 1 - 0 * f 0 := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h01
      (continuousOn_id.mul hf01)
      (fun t ht ↦ ?_)
      ((hf01.add (continuous_id'.continuousOn.mul hf'01)).intervalIntegrable_of_Icc h01)
    have hd := (hasDerivAt_id t).mul (hderiv t ⟨ht.1, lt_of_lt_of_le ht.2 hT⟩)
    rwa [one_mul] at hd
  have hibp : (∫ t in (0 : ℝ)..1, t * f' t) = f 1 - ∫ t in (0 : ℝ)..1, f t := by
    have hi1 : IntervalIntegrable f MeasureTheory.volume 0 1 :=
      hf01.intervalIntegrable_of_Icc h01
    have hi2 : IntervalIntegrable (fun t ↦ t * f' t) MeasureTheory.volume 0 1 :=
      (continuous_id'.continuousOn.mul hf'01).intervalIntegrable_of_Icc h01
    rw [intervalIntegral.integral_add hi1 hi2] at hprod_ftc
    linarith
  have hftc2 : (∫ t in (1 : ℝ)..T, f' t) = f T - f 1 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT
      (hf_cont.mono (Set.Icc_subset_Icc_left h01))
      (fun t ht ↦ hderiv t ⟨lt_trans zero_lt_one ht.1, ht.2⟩)
      (hf'_cont.mono (Set.Icc_subset_Icc_left h01) |>.intervalIntegrable_of_Icc hT)
  rw [← hsplit, hleft, hright, hibp, hftc2]
  ring

/-! #### $(S + 1)$-state masking representation on `Option (Fin S)` -/

/-- Canonical injection embedding `Option (Fin S)` into `RemaskState S` (`some c ↦ .token c`,
`none ↦ .mask`) for the $(S + 1)$-state masking subspace. -/
def optEmb {S : ℕ} : Option (Fin S) → RemaskState S
  | some c => .token c
  | none => .mask

@[simp, grind =]
lemma optEmb_some {S : ℕ} (c : Fin S) : optEmb (some c) = .token c := by unfold optEmb; rfl

@[simp, grind =]
lemma optEmb_none {S : ℕ} : optEmb (none : Option (Fin S)) = .mask := by unfold optEmb; rfl

@[simp]
lemma optEmb_ne_remask {S : ℕ} (a : Option (Fin S)) : optEmb a ≠ .remask := by cases a <;> simp

/-- `optEmb` is injective. -/
lemma optEmb_injective {S : ℕ} : Function.Injective (@optEmb S) := by
  intro a b h
  cases a <;> cases b <;> simp only [optEmb_some, optEmb_none] at h
  · rfl
  · cases h
  · cases h
  · cases h; rfl

/-- Single-coordinate masking jump matrix on `Option (Fin S)`, sending every state to `none`
(`MASK`) at unit rate. -/
def optMaskQtok (S : ℕ) : Matrix (Option (Fin S)) (Option (Fin S)) ℝ :=
  Matrix.of fun _ b ↦ match b with | some _ => 0 | none => 1

/-- Definitional unfolding of `optMaskQtok`. -/
lemma optMaskQtok_def (S : ℕ) :
    optMaskQtok S = Matrix.of fun _ b ↦ match b with | some _ => 0 | none => 1 := by
  unfold optMaskQtok; rfl

@[simp, grind =]
lemma optMaskQtok_apply_some (S : ℕ) (a : Option (Fin S)) (c : Fin S) :
    optMaskQtok S a (some c) = 0 := by unfold optMaskQtok; rfl

@[simp, grind =]
lemma optMaskQtok_apply_none (S : ℕ) (a : Option (Fin S)) :
    optMaskQtok S a none = 1 := by unfold optMaskQtok; rfl

/-- **Stronger masking second-derivative identity (`appendix/etc.tex`, line 45)** on `Option
(Fin S)`: because every coordinate jumps only into `none` (`MASK`) with constant conditional
probability `pCond _ none`,
$$\frac{\partial^2}{\partial t \partial v} \mathrm{I}(X_t^i \,;\, X_v^{-i}) =
  -\frac{\partial}{\partial v} \mathrm{I}(X_t^i \,;\, X_v^{-i}).$$ -/
theorem optMask_miMixedPartialDeriv_eq_neg_miPartialDerivV (S : ℕ) {d : ℕ} {i : Fin d}
    (pV : ({j : Fin d // j ≠ i} → Option (Fin S)) → ℝ)
    {pCond : ({j : Fin d // j ≠ i} → Option (Fin S)) → Option (Fin S) → ℝ}
    (hpCond_pos : ∀ zM a, 0 < pCond zM a)
    (hpCond_sum : ∀ zM, ∑ a : Option (Fin S), pCond zM a = 1)
    (hnone_const : ∀ zM₁ zM₂, pCond zM₁ none = pCond zM₂ none) :
    miMixedPartialDeriv (optMaskQtok S) (optMaskQtok S) pV pCond =
      -miPartialDerivV (optMaskQtok S) pV pCond := by
  have hq_row : ∀ a : Option (Fin S), ∑ c : Option (Fin S), optMaskQtok S a c = 1 := by
    intro a; rw [Fintype.sum_option]
    simp [optMaskQtok_apply_none, optMaskQtok_apply_some]
  have hin : ∀ zM (b : Option (Fin S)),
      ∑ a : Option (Fin S), optMaskQtok S a b * pCond zM a =
        match b with | some _ => 0 | none => 1 := fun zM b ↦ by
    cases b with
    | some c => simp [optMaskQtok_apply_some]
    | none => simp [optMaskQtok_apply_none, hpCond_sum zM]
  have hid := miMixedPartialDeriv_add_miPartialDerivV_eq_sum_inflow (optMaskQtok S) (optMaskQtok S)
    pV hpCond_pos hpCond_sum hq_row (fun b ↦ match b with | some _ => 0 | none => 1) hin
  have hzero : ∑ zM : {j : Fin d // j ≠ i} → Option (Fin S), pV zM *
      ∑ j : {j : Fin d // j ≠ i}, ∑ a : Option (Fin S), ∑ b : Option (Fin S),
        optMaskQtok S (zM j) b * (match a with | some _ => 0 | none => 1) *
          (let rA := pCond zM a / pCond (updateEraseCoord zM j b) a
           rA - 1 - Real.log rA) = 0 := by
    refine sum_eq_zero fun zM _ ↦ mul_eq_zero.mpr (Or.inr ?_)
    refine sum_eq_zero fun j _ ↦ sum_eq_zero fun a _ ↦ sum_eq_zero fun b _ ↦ ?_
    cases a with
    | some c => simp
    | none =>
      have heq := hnone_const zM (updateEraseCoord zM j b)
      have hdiv : pCond zM none / pCond (updateEraseCoord zM j b) none = 1 := by
        rw [heq, div_self (hpCond_pos _ none).ne']
      simp [hdiv]
  linarith

/-- Single-coordinate masking transition matrix on `Option (Fin S)` at time $t$. -/
def optMaskTransition (S : ℕ) (t : ℝ) : Matrix (Option (Fin S)) (Option (Fin S)) ℝ :=
  Matrix.of fun a b ↦ match a, b with
    | some c, some c' => if c = c' then Real.exp (-t) else 0
    | some _, none => 1 - Real.exp (-t) | none, some _ => 0 | none, none => 1

/-- Definitional unfolding of `optMaskTransition`. -/
lemma optMaskTransition_def (S : ℕ) (t : ℝ) :
    optMaskTransition S t = Matrix.of fun a b ↦ match a, b with
      | some c, some c' => if c = c' then Real.exp (-t) else 0
      | some _, none => 1 - Real.exp (-t) | none, some _ => 0 | none, none => 1 := by
  unfold optMaskTransition; rfl

@[simp, grind =]
lemma optMaskTransition_some_some (S : ℕ) (t : ℝ) (c c' : Fin S) :
    optMaskTransition S t (some c) (some c') =
      if c = c' then Real.exp (-t) else 0 := by unfold optMaskTransition; rfl

@[simp, grind =]
lemma optMaskTransition_some_none (S : ℕ) (t : ℝ) (c : Fin S) :
    optMaskTransition S t (some c) none = 1 - Real.exp (-t) := by unfold optMaskTransition; rfl

@[simp, grind =]
lemma optMaskTransition_none_some (S : ℕ) (t : ℝ) (c' : Fin S) :
    optMaskTransition S t none (some c') = 0 := by unfold optMaskTransition; rfl

@[simp, grind =]
lemma optMaskTransition_none_none (S : ℕ) (t : ℝ) :
    optMaskTransition S t none none = 1 := by unfold optMaskTransition; rfl

/-- Embedding of a data distribution $q_0$ on $[S]^d$ into `(Fin d → Option (Fin S)) → ℝ`
supported on `some`-configurations. -/
def optLiftDist {d S : ℕ} (q0 : (Fin d → Fin S) → ℝ) (z : Fin d → Option (Fin S)) : ℝ :=
  ∑ x0 : Fin d → Fin S, if z = (fun k ↦ some (x0 k)) then q0 x0 else 0

/-- Definitional unfolding of `optLiftDist`. -/
lemma optLiftDist_def {d S : ℕ} (q0 : (Fin d → Fin S) → ℝ) (z : Fin d → Option (Fin S)) :
    optLiftDist q0 z =
      ∑ x0 : Fin d → Fin S, if z = (fun k ↦ some (x0 k)) then q0 x0 else 0 := by
  unfold optLiftDist; rfl

/-- Forward marginal of `optLiftDist q0` reduces to summing over $x_0 \in [S]^d$. -/
lemma forwardMarginal_optLiftDist {d S : ℕ} (q0 : (Fin d → Fin S) → ℝ)
    (P : Fin d → Matrix (Option (Fin S)) (Option (Fin S)) ℝ)
    (z : Fin d → Option (Fin S)) :
    forwardMarginal (optLiftDist q0) P z =
      ∑ x0 : Fin d → Fin S, q0 x0 * ∏ k : Fin d, P k (some (x0 k)) (z k) := by
  rw [forwardMarginal_def]
  simp_rw [optLiftDist, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun x0 _ ↦ ?_
  rw [sum_eq_single (fun k ↦ some (x0 k))]
  · simp [productTransition_apply]
  · intro y _ hne; simp [hne]
  · simp

/-- At $p_M = 1$, `remaskTransition` from `.token c` to `optEmb b` matches
`optMaskTransition`. -/
lemma remaskTransition_one_optEmb (S : ℕ) (t : ℝ) (c : Fin S) (b : Option (Fin S)) :
    remaskTransition S 1 t (.token c) (optEmb b) = optMaskTransition S t (some c) b := by
  cases b with
  | some c' =>
    simp only [optEmb, remaskTransition_token_token, optMaskTransition, Matrix.of_apply, sub_self,
      Real.sqrt_zero, mul_zero, Real.cosh_zero]
    split_ifs <;> ring
  | none =>
    simp [optEmb, remaskTransition_token_mask, optMaskTransition]

/-- At $p_M = 1$, transitions from `.token c` to `.remask` have zero probability. -/
lemma remaskTransition_one_remask (S : ℕ) (t : ℝ) (c : Fin S) :
    remaskTransition S 1 t (.token c) .remask = 0 := by
  simp [remaskTransition_token_remask]

/-- Every row of `optMaskTransition S t` sums to $1$. -/
lemma sum_optMaskTransition_row (S : ℕ) (t : ℝ) (a : Option (Fin S)) :
    ∑ b : Option (Fin S), optMaskTransition S t a b = 1 := by
  rw [Fintype.sum_option]
  cases a with
  | some c =>
    simp only [optMaskTransition, Matrix.of_apply, sum_ite_eq, mem_univ, ↓reduceIte]; ring
  | none => simp [optMaskTransition]

/-- Kolmogorov forward ODE for `optMaskTransition`. -/
lemma hasDerivAt_optMaskTransition (S : ℕ) (t : ℝ) (a b : Option (Fin S)) :
    HasDerivAt (fun s ↦ optMaskTransition S s a b)
      ((optMaskTransition S t * coordRateMatrix (optMaskQtok S)) a b) t := by
  have hrow : ∀ x : Option (Fin S), ∑ y : Option (Fin S), optMaskQtok S x y = 1 := by
    intro x; rw [Fintype.sum_option]; simp [optMaskQtok]
  rw [coordRateMatrix_eq_sub_one hrow, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_apply,
    Matrix.mul_apply, Fintype.sum_option]
  have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
    simpa using (hasDerivAt_neg t).exp
  cases a with
  | some c =>
    cases b with
    | some c' =>
      simp only [optMaskTransition, optMaskQtok, Matrix.of_apply, mul_zero, sum_const_zero,
        add_zero, zero_sub]
      by_cases hcc : c = c'
      · subst hcc; simpa using hexp
      · simp [hcc, hasDerivAt_const]
    | none =>
      simp only [optMaskTransition, optMaskQtok, Matrix.of_apply, mul_one, sum_ite_eq, mem_univ,
        ↓reduceIte]
      refine (hexp.const_sub 1).congr_deriv (by ring)
  | none =>
    cases b <;> simp [optMaskTransition, optMaskQtok, hasDerivAt_const]

private lemma shannonEntropy_of_injective_zero {α β : Type*} [Fintype α] [Fintype β]
    {f : α → β} (hf : Function.Injective f) {pA : α → ℝ} {pB : β → ℝ}
    (hcomp : ∀ x : α, pB (f x) = pA x)
    (hzero : ∀ y : β, (∀ x : α, f x ≠ y) → pB y = 0) :
    shannonEntropy pB = shannonEntropy pA := by
  classical
  rw [shannonEntropy_def, shannonEntropy_def]
  congr 1
  have himg : (∑ x : α, pA x * Real.log (pA x)) =
      ∑ y ∈ univ.image f, pB y * Real.log (pB y) := by
    rw [sum_image fun x₁ _ x₂ _ h ↦ hf h]
    exact sum_congr rfl fun x _ ↦ by rw [hcomp x]
  rw [himg]
  refine (sum_subset (subset_univ _) fun y _ hnot ↦ ?_).symm
  have hall : ∀ x : α, f x ≠ y := fun x hx ↦ hnot (mem_image.mpr ⟨x, mem_univ x, hx⟩)
  rw [hzero y hall, zero_mul]

private lemma exists_remask_of_not_optEmb {ι : Type*} {S : ℕ} (y : ι → RemaskState S)
    (hnot : ∀ z : ι → Option (Fin S), (fun k ↦ optEmb (z k)) ≠ y) :
    ∃ k : ι, y k = .remask := by
  by_contra! hall
  let z : ι → Option (Fin S) := fun k ↦
    match y k with | .token c => some c | .mask => none | .remask => none
  refine hnot z (funext fun k ↦ ?_)
  have hk := hall k
  cases hyk : y k <;> simp [z, hyk, optEmb] at hk ⊢

/-- Exact identification of the $p_M = 1$ masking marginals, $\mathrm{DTC}$, and pairwise
conditional mutual informations with the $(S + 1)$-state `Option (Fin S)` representation. -/
lemma mask_marginals_eq_opt (S : ℕ) {d : ℕ} (q0 : (Fin d → Fin S) → ℝ) (t : ℝ) :
    let pRem := forwardMarginal (remaskLiftDist q0) (fun _ ↦ remaskTransition S 1 t)
    let pOpt := forwardMarginal (optLiftDist q0) (fun _ ↦ optMaskTransition S t)
    (∀ z : Fin d → Option (Fin S), pRem (optEmb ∘ z) = pOpt z) ∧
    (∀ x : Fin d → RemaskState S, (∀ z : Fin d → Option (Fin S), optEmb ∘ z ≠ x) → pRem x = 0) ∧
    dualTotalCorrelation pRem = dualTotalCorrelation pOpt ∧
    ∀ i j : Fin d, condPairMutualInfo pRem i j = condPairMutualInfo pOpt i j := by
  intro pRem pOpt
  have hcomp : ∀ z : Fin d → Option (Fin S), pRem (optEmb ∘ z) = pOpt z := by
    intro z; dsimp [pRem, pOpt]
    rw [forwardMarginal_remaskLiftDist, forwardMarginal_optLiftDist]
    refine sum_congr rfl fun x0 _ ↦ congrArg _ ?_
    exact prod_congr rfl fun k _ ↦ remaskTransition_one_optEmb S t (x0 k) (z k)
  have hzero : ∀ x : Fin d → RemaskState S,
      (∀ z : Fin d → Option (Fin S), optEmb ∘ z ≠ x) → pRem x = 0 := by
    intro x hnot
    obtain ⟨k, hk⟩ := exists_remask_of_not_optEmb x hnot
    dsimp [pRem]; rw [forwardMarginal_remaskLiftDist]
    refine sum_eq_zero fun x0 _ ↦ mul_eq_zero.mpr (Or.inr ?_)
    exact prod_eq_zero (mem_univ k) (by rw [hk, remaskTransition_one_remask])
  have hemb_vec_inj : Function.Injective (fun z : Fin d → Option (Fin S) ↦ optEmb ∘ z) :=
    fun z₁ z₂ h ↦ funext fun k ↦ optEmb_injective (congrFun h k)
  have hH : shannonEntropy pRem = shannonEntropy pOpt :=
    shannonEntropy_of_injective_zero hemb_vec_inj hcomp hzero
  have hloo_eq : ∀ i : Fin d, looEntropy pRem i = looEntropy pOpt i := by
    intro i
    rw [looEntropy_def, looEntropy_def]
    let fM : ({k : Fin d // k ≠ i} → Option (Fin S)) → ({k : Fin d // k ≠ i} → RemaskState S) :=
      fun zM k ↦ optEmb (zM k)
    have hfM_inj : Function.Injective fM :=
      fun z₁ z₂ h ↦ funext fun k ↦ optEmb_injective (congrFun h k)
    refine shannonEntropy_of_injective_zero hfM_inj (fun zM ↦ ?_) (fun yM hnot ↦ ?_)
    · rw [looMarginal_def, looMarginal_def, sum_remaskState, Fintype.sum_option]
      have hrem : pRem (insertCoord i (fM zM) .remask) = 0 :=
        hzero _ fun z hz ↦ by
          have hval := congrFun hz i
          rw [Function.comp_apply, insertCoord_same] at hval
          exact absurd hval (optEmb_ne_remask _)
      have hopt_ins : ∀ b : Option (Fin S),
          pRem (insertCoord i (fM zM) (optEmb b)) = pOpt (insertCoord i zM b) := by
        intro b
        rw [← hcomp (insertCoord i zM b)]
        congr 1; ext k
        by_cases hk : k = i <;> simp [fM, hk]
      have htok : ∀ c : Fin S,
          pRem (insertCoord i (fM zM) (.token c)) = pOpt (insertCoord i zM (some c)) :=
        fun c ↦ hopt_ins (some c)
      rw [hrem, add_zero, ← optEmb_none, hopt_ins none]
      simp_rw [htok]
      exact add_comm _ _
    · obtain ⟨k, hk⟩ := exists_remask_of_not_optEmb yM hnot
      rw [looMarginal_def]
      refine sum_eq_zero fun b _ ↦ hzero _ fun z hz ↦ ?_
      have hval := congrFun hz k.1
      rw [Function.comp_apply, insertCoord_other i yM b k.2, hk] at hval
      exact absurd hval (optEmb_ne_remask _)
  have hdtc : dualTotalCorrelation pRem = dualTotalCorrelation pOpt := by
    simp only [dualTotalCorrelation_def, condCoordEntropy_def, hH, hloo_eq]
  have hpair : ∀ i j : Fin d, condPairMutualInfo pRem i j = condPairMutualInfo pOpt i j := by
    intro i j
    by_cases hij : i = j
    · subst hij; simp
    rw [condPairMutualInfo_of_ne pRem hij, condPairMutualInfo_of_ne pOpt hij,
      hloo_eq j, hloo_eq i, hH]
    congr 1; congr 1
    let fP : ({k : Fin d // k ≠ i ∧ k ≠ j} → Option (Fin S)) →
        ({k : Fin d // k ≠ i ∧ k ≠ j} → RemaskState S) := fun zP k ↦ optEmb (zP k)
    have hfP_inj : Function.Injective fP :=
      fun z₁ z₂ h ↦ funext fun k ↦ optEmb_injective (congrFun h k)
    refine shannonEntropy_of_injective_zero hfP_inj (fun zP ↦ ?_) (fun yP hnot ↦ ?_)
    · rw [erasePairMarginal_of_ne pRem hij, erasePairMarginal_of_ne pOpt hij]
      have hrow_a : ∀ a : Option (Fin S),
          (∑ b : RemaskState S, pRem (insertPairCoord i j (fP zP) (optEmb a) b)) =
            ∑ b : Option (Fin S), pOpt (insertPairCoord i j zP a b) := by
        intro a
        rw [sum_remaskState, Fintype.sum_option]
        have hrem : pRem (insertPairCoord i j (fP zP) (optEmb a) .remask) = 0 :=
          hzero _ fun z hz ↦ by
            have hval := congrFun hz j
            rw [Function.comp_apply, insertPairCoord_apply_second hij] at hval
            exact absurd hval (optEmb_ne_remask _)
        have hconv : ∀ b : Option (Fin S),
            pRem (insertPairCoord i j (fP zP) (optEmb a) (optEmb b)) =
              pOpt (insertPairCoord i j zP a b) := by
          intro b
          rw [← hcomp (insertPairCoord i j zP a b)]
          congr 1; ext k
          by_cases hki : k = i
          · subst hki; simp
          · by_cases hkj : k = j
            · subst hkj; simp [insertPairCoord, hki]
            · simp [insertPairCoord, fP, hki, hkj]
        rw [hrem, add_zero]
        simp_rw [← optEmb_some, ← optEmb_none, hconv]
        exact add_comm _ _
      rw [sum_remaskState, Fintype.sum_option]
      have hrem_row : (∑ b : RemaskState S, pRem (insertPairCoord i j (fP zP) .remask b)) = 0 :=
        sum_eq_zero fun b _ ↦ hzero _ fun z hz ↦ by
          have hval := congrFun hz i
          rw [Function.comp_apply, insertPairCoord_apply_first] at hval
          exact absurd hval (optEmb_ne_remask _)
      rw [hrem_row, add_zero]
      simp_rw [← optEmb_some, ← optEmb_none, hrow_a]
      exact add_comm _ _
    · obtain ⟨k, hk⟩ := exists_remask_of_not_optEmb yP hnot
      rw [erasePairMarginal_of_ne pRem hij]
      refine sum_eq_zero fun a _ ↦ sum_eq_zero fun b _ ↦ hzero _ fun z hz ↦ ?_
      have hval := congrFun hz k.1
      rw [Function.comp_apply, insertPairCoord_apply_other i j yP a b k.2.1 k.2.2, hk] at hval
      exact absurd hval (optEmb_ne_remask _)
  exact ⟨hcomp, hzero, hdtc, hpair⟩

/-- Strict positivity of `Option (Fin S)` masking marginals for $q_0 > 0$ and $t > 0$. -/
lemma optMask_marginal_pos (S : ℕ) [NeZero S] {d : ℕ}
    {q0 : (Fin d → Fin S) → ℝ} (hq0_pos : ∀ x0, 0 < q0 x0)
    {t : ℝ} (ht : 0 < t) (z : Fin d → Option (Fin S)) :
    0 < forwardMarginal (optLiftDist q0) (fun _ ↦ optMaskTransition S t) z := by
  rw [forwardMarginal_optLiftDist]
  let x0Star : Fin d → Fin S := fun k ↦
    match z k with
    | some c => c
    | none => ⟨0, NeZero.pos S⟩
  have hexp_lt : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hstar_pos :
      0 < q0 x0Star * ∏ k : Fin d, optMaskTransition S t (some (x0Star k)) (z k) := by
    refine mul_pos (hq0_pos x0Star) (prod_pos fun k _ ↦ ?_)
    cases hzk : z k with
    | some c =>
      simp [x0Star, hzk, optMaskTransition, Real.exp_pos]
    | none =>
      simp only [x0Star, hzk, optMaskTransition, Matrix.of_apply]
      linarith
  refine lt_of_lt_of_le hstar_pos
    (single_le_sum
      (f := fun x0 ↦ q0 x0 * ∏ k : Fin d, optMaskTransition S t (some (x0 k)) (z k))
      (fun x0 _ ↦ mul_nonneg (hq0_pos x0).le ?_) (mem_univ x0Star))
  refine prod_nonneg fun k _ ↦ ?_
  cases z k with
  | some c =>
    simp only [optMaskTransition, Matrix.of_apply]
    split_ifs <;> positivity
  | none =>
    simp only [optMaskTransition, Matrix.of_apply]
    linarith

/-- Key masking conditional probability identity on `Option (Fin S)`:
conditioning on $X_t^{-i} \odot_j \mathrm{none}$ erases coordinate $j$'s information, yielding
$\Pr(X_t^i = a \mid X_t^{-i} = x^{-i} \odot_j \mathrm{none}) =
\frac{p_t^{-j}(a, x^{-i, j})}{p_t^{-i, j}(x^{-i, j})}$. -/
private lemma optMask_miPartialDerivV_eq_neg_sum_condPairMutualInfo
    (S : ℕ) [NeZero S] {d : ℕ}
    {q0 : (Fin d → Fin S) → ℝ} (hq0_pos : ∀ x0, 0 < q0 x0) (hq0_sum : ∑ x0, q0 x0 = 1)
    {t : ℝ} (ht : 0 < t) (i : Fin d) :
    let pOpt := forwardMarginal (optLiftDist q0) (fun _ ↦ optMaskTransition S t)
    miPartialDerivV (optMaskQtok S) (looMarginal pOpt i) (looCondProb pOpt i) =
      -∑ j ∈ univ.erase i, condPairMutualInfo pOpt i j := by
  intro pOpt
  have hp_pos : ∀ z : Fin d → Option (Fin S), 0 < pOpt z := optMask_marginal_pos S hq0_pos ht
  have hp_nn : ∀ z : Fin d → Option (Fin S), 0 ≤ pOpt z := fun z ↦ (hp_pos z).le
  have hp_sum : ∑ z : Fin d → Option (Fin S), pOpt z = 1 := by
    have hqLift_sum : ∑ z : Fin d → Option (Fin S), optLiftDist q0 z = 1 := by
      simp_rw [optLiftDist]
      rw [sum_comm]
      have h1 : ∀ x0 : Fin d → Fin S,
          (∑ z : Fin d → Option (Fin S), if z = (fun k ↦ some (x0 k)) then q0 x0 else 0) =
            q0 x0 := fun x0 ↦ by simp
      simp_rw [h1, hq0_sum]
    exact sum_forwardMarginal hqLift_sum fun _ ↦ sum_optMaskTransition_row S t
  have hexp_ne : 1 - Real.exp (-t) ≠ 0 := by
    have : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    linarith
  have hmask_factor : ∀ (j : {j : Fin d // j ≠ i}) (z : Fin d → Option (Fin S)),
      pOpt (insertCoord i (updateEraseCoord (eraseCoord z i) j none) (z i)) =
        (1 - Real.exp (-t)) * looMarginal pOpt j.1 (eraseCoord z j.1) := by
    intro j z
    have hvec : insertCoord i (updateEraseCoord (eraseCoord z i) j none) (z i) =
        updateCoord z j.1 none := by
      ext k
      by_cases hki : k = i
      · subst hki
        rw [insertCoord_same, updateCoord_other z none j.2.symm]
      · rw [insertCoord_other i _ (z i) hki]
        by_cases hkj : k = j.1
        · have hsub : (⟨k, hki⟩ : {k : Fin d // k ≠ i}) = j := Subtype.ext hkj
          rw [hsub, updateEraseCoord_same, hkj, updateCoord_same]
        · have hsub : (⟨k, hki⟩ : {k : Fin d // k ≠ i}) ≠ j :=
            fun h ↦ hkj (congrArg Subtype.val h)
          rw [updateEraseCoord_other _ none hsub, eraseCoord_apply,
            updateCoord_other z none hkj]
    rw [hvec]
    dsimp [pOpt]
    rw [forwardMarginal_optLiftDist, looMarginal_def]
    simp_rw [forwardMarginal_optLiftDist, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun x0 _ ↦ ?_
    have hlhs : (∏ k : Fin d, optMaskTransition S t (some (x0 k)) (updateCoord z j.1 none k)) =
        (1 - Real.exp (-t)) *
          ∏ k : {k : Fin d // k ≠ j.1}, optMaskTransition S t (some (x0 k.1)) (z k.1) := by
      have hsplit := productTransition_updateCoord (fun _ ↦ optMaskTransition S t)
        (fun k ↦ some (x0 k)) z j.1 none
      simp only [productTransition_apply] at hsplit
      rw [hsplit]
      rfl
    have hrhs : ∀ b : Option (Fin S),
        (∏ k : Fin d,
          optMaskTransition S t (some (x0 k)) (insertCoord j.1 (eraseCoord z j.1) b k)) =
          optMaskTransition S t (some (x0 j.1)) b *
            ∏ k : {k : Fin d // k ≠ j.1}, optMaskTransition S t (some (x0 k.1)) (z k.1) := by
      intro b
      rw [insertCoord_eraseCoord]
      have hsplit := productTransition_updateCoord (fun _ ↦ optMaskTransition S t)
        (fun k ↦ some (x0 k)) z j.1 b
      simp only [productTransition_apply] at hsplit
      exact hsplit
    simp_rw [hlhs, hrhs, ← mul_sum, ← sum_mul]
    rw [sum_optMaskTransition_row, one_mul]
    ring
  have hmask_loo : ∀ (j : {j : Fin d // j ≠ i}) (z : Fin d → Option (Fin S)),
      looMarginal pOpt i (updateEraseCoord (eraseCoord z i) j none) =
        (1 - Real.exp (-t)) * erasePairMarginal pOpt i j.1 (erasePairCoord z i j.1) := by
    intro j z
    have hij : i ≠ j.1 := j.2.symm
    rw [looMarginal_def, erasePairMarginal_of_ne pOpt hij, mul_sum]
    refine sum_congr rfl fun a _ ↦ ?_
    have hz_a : updateEraseCoord (eraseCoord z i) j none =
        updateEraseCoord (eraseCoord (updateCoord z i a) i) j none := by
      rw [eraseCoord_updateCoord_same]
    have hfac := hmask_factor j (updateCoord z i a)
    rw [updateCoord_same, ← hz_a] at hfac
    rw [hfac]
    congr 1
    rw [looMarginal_def]
    refine sum_congr rfl fun b _ ↦ congrArg pOpt ?_
    ext k
    by_cases hki : k = i
    · subst hki
      rw [insertCoord_other j.1 _ b hij, eraseCoord_apply, updateCoord_same,
        insertPairCoord_apply_first]
    · by_cases hkj : k = j.1
      · subst hkj
        rw [insertCoord_same, insertPairCoord_apply_second hij]
      · rw [insertCoord_other j.1 _ b hkj, eraseCoord_apply, updateCoord_other z a hki,
          insertPairCoord_apply_other i j.1 _ a b hki hkj, erasePairCoord_apply]
  have hcoord_j : ∀ j : {j : Fin d // j ≠ i},
      (∑ xMinus : {k : Fin d // k ≠ i} → Option (Fin S), looMarginal pOpt i xMinus *
        ∑ a : Option (Fin S), ∑ b : Option (Fin S),
          optMaskQtok S (xMinus j) b * looCondProb pOpt i xMinus a *
            Real.log (looCondProb pOpt i (updateEraseCoord xMinus j b) a /
              looCondProb pOpt i xMinus a)) =
      -condPairMutualInfo pOpt i j.1 := by
    intro j
    have hij : i ≠ j.1 := j.2.symm
    have hcollapse_b : ∀ (xMinus : {k : Fin d // k ≠ i} → Option (Fin S)) (a : Option (Fin S)),
        (∑ b : Option (Fin S), optMaskQtok S (xMinus j) b * looCondProb pOpt i xMinus a *
          Real.log (looCondProb pOpt i (updateEraseCoord xMinus j b) a /
            looCondProb pOpt i xMinus a)) =
        looCondProb pOpt i xMinus a *
          Real.log (looCondProb pOpt i (updateEraseCoord xMinus j none) a /
            looCondProb pOpt i xMinus a) := by
      intro xMinus a
      rw [Fintype.sum_option]
      simp [optMaskQtok]
    simp_rw [hcollapse_b, mul_sum, ← mul_assoc]
    have hmul_cond : ∀ (xMinus : {k : Fin d // k ≠ i} → Option (Fin S)) (a : Option (Fin S)),
        looMarginal pOpt i xMinus * looCondProb pOpt i xMinus a =
          pOpt (insertCoord i xMinus a) := by
      intro xMinus a
      have hloo_pos : 0 < looMarginal pOpt i xMinus :=
        lt_of_lt_of_le (hp_pos (insertCoord i xMinus none))
          (by
            have hle := le_looMarginal hp_nn (insertCoord i xMinus none) i
            rwa [eraseCoord_insertCoord] at hle)
      rw [looCondProb_def, mul_div_cancel₀ _ hloo_pos.ne']
    simp_rw [hmul_cond]
    have hrew :
        (∑ xMinus : {k : Fin d // k ≠ i} → Option (Fin S), ∑ a : Option (Fin S),
          pOpt (insertCoord i xMinus a) *
            Real.log (looCondProb pOpt i (updateEraseCoord xMinus j none) a /
              looCondProb pOpt i xMinus a)) =
        ∑ z : Fin d → Option (Fin S),
          pOpt z * Real.log
            (looCondProb pOpt i (updateEraseCoord (eraseCoord z i) j none) (z i) /
              looCondProb pOpt i (eraseCoord z i) (z i)) := by
      rw [sum_equivCoordSplit i]
      refine sum_congr rfl fun xMinus _ ↦ sum_congr rfl fun a _ ↦ ?_
      rw [eraseCoord_insertCoord, insertCoord_same]
    rw [hrew]
    have hpt : ∀ z : Fin d → Option (Fin S),
        pOpt z * Real.log
          (looCondProb pOpt i (updateEraseCoord (eraseCoord z i) j none) (z i) /
            looCondProb pOpt i (eraseCoord z i) (z i)) =
        pOpt z * Real.log (looMarginal pOpt j.1 (eraseCoord z j.1)) +
          pOpt z * Real.log (looMarginal pOpt i (eraseCoord z i)) -
          pOpt z * Real.log (erasePairMarginal pOpt i j.1 (erasePairCoord z i j.1)) -
          pOpt z * Real.log (pOpt z) := by
      intro z
      have hlj_pos : 0 < looMarginal pOpt j.1 (eraseCoord z j.1) :=
        lt_of_lt_of_le (hp_pos z) (le_looMarginal hp_nn z j.1)
      have hli_pos : 0 < looMarginal pOpt i (eraseCoord z i) :=
        lt_of_lt_of_le (hp_pos z) (le_looMarginal hp_nn z i)
      have hep_pos : 0 < erasePairMarginal pOpt i j.1 (erasePairCoord z i j.1) :=
        lt_of_lt_of_le hli_pos (looMarginal_le_erasePairMarginal hp_nn hij z).1
      have hcond_upd :
          looCondProb pOpt i (updateEraseCoord (eraseCoord z i) j none) (z i) =
            looMarginal pOpt j.1 (eraseCoord z j.1) /
              erasePairMarginal pOpt i j.1 (erasePairCoord z i j.1) := by
        rw [looCondProb_def, hmask_factor j z, hmask_loo j z, mul_div_mul_left _ _ hexp_ne]
      have hcond_z :
          looCondProb pOpt i (eraseCoord z i) (z i) =
            pOpt z / looMarginal pOpt i (eraseCoord z i) := by
        rw [looCondProb_def, insertCoord_eraseCoord_self]
      rw [hcond_upd, hcond_z,
        Real.log_div (div_pos hlj_pos hep_pos).ne' (div_pos (hp_pos z) hli_pos).ne',
        Real.log_div hlj_pos.ne' hep_pos.ne',
        Real.log_div (hp_pos z).ne' hli_pos.ne']
      ring
    simp_rw [hpt, sum_sub_distrib, sum_add_distrib]
    have hloo_eq : ∀ r : Fin d,
        ∑ z : Fin d → Option (Fin S), pOpt z * Real.log (looMarginal pOpt r (eraseCoord z r)) =
          -looEntropy pOpt r := by
      intro r
      rw [looEntropy_def, shannonEntropy_def, neg_neg, sum_equivCoordSplit r]
      refine sum_congr rfl fun zM _ ↦ ?_
      simp only [eraseCoord_insertCoord, ← sum_mul, ← looMarginal_def]
    have hep_eq :
        ∑ z : Fin d → Option (Fin S),
          pOpt z * Real.log (erasePairMarginal pOpt i j.1 (erasePairCoord z i j.1)) =
        -shannonEntropy (erasePairMarginal pOpt i j.1) := by
      rw [shannonEntropy_def, neg_neg, sum_equivPairCoordSplit hij]
      refine sum_congr rfl fun zP _ ↦ ?_
      simp only [erasePairCoord_insertPairCoord, ← sum_mul, ← erasePairMarginal_of_ne pOpt hij]
    rw [hloo_eq j.1, hloo_eq i, hep_eq, condPairMutualInfo_of_ne pOpt hij, shannonEntropy_def pOpt]
    ring
  rw [miPartialDerivV_def]
  conv_lhs => enter [2, xMinus]; rw [mul_sum]
  rw [sum_comm]
  simp_rw [hcoord_j, sum_neg_distrib]
  congr 1
  refine Finset.sum_bij (fun (j : {j : Fin d // j ≠ i}) _ ↦ j.1)
    (fun j _ ↦ mem_erase.mpr ⟨j.2, mem_univ j.1⟩)
    (fun j₁ _ j₂ _ h ↦ Subtype.ext h)
    (fun k hk ↦ ⟨⟨k, (mem_erase.mp hk).1⟩, mem_univ _, rfl⟩)
    (fun _ _ ↦ rfl)

/-- **Masking dual total correlation derivative identity (`appendix/etc.tex`, lines 28–40)**:
for the masking noising process (`remaskTransition S 1 t`) starting from a positive data
distribution $q_0$ on $[S]^d$ ($\sum q_0 = 1$), at every $t > 0$,
$$\frac{\mathrm{d}}{\mathrm{d}t} \mathrm{DTC}(X_t) =
  -\sum_{i \in [d]} \sum_{j \neq i} \mathrm{I}(X_t^i \,;\, X_t^j \mid X_t^{-i, j}).$$ -/
theorem masking_dtc_deriv_eq_neg_sum_condPairMutualInfo (S : ℕ) [NeZero S] {d : ℕ}
    {q0 : (Fin d → Fin S) → ℝ} (hq0_pos : ∀ x0, 0 < q0 x0) (hq0_sum : ∑ x0, q0 x0 = 1)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt
      (fun s ↦ dualTotalCorrelation
        (forwardMarginal (remaskLiftDist q0) (fun _ ↦ remaskTransition S 1 s)))
      (-∑ i : Fin d, ∑ j ∈ univ.erase i,
        condPairMutualInfo
          (forwardMarginal (remaskLiftDist q0) (fun _ ↦ remaskTransition S 1 t)) i j) t := by
  let pOpt : ℝ → (Fin d → Option (Fin S)) → ℝ :=
    fun s ↦ forwardMarginal (optLiftDist q0) (fun _ ↦ optMaskTransition S s)
  have hkolm_opt : ∀ z : Fin d → Option (Fin S),
      HasDerivAt (fun s ↦ pOpt s z)
        (∑ y : Fin d → Option (Fin S),
          pOpt t y * productRateMatrix d (optMaskQtok S) y z) t := by
    intro z
    have hfun2 : (fun s ↦ pOpt s z) =
        fun s ↦ ∑ w : Fin d → Option (Fin S),
          optLiftDist q0 w * ∏ k : Fin d, optMaskTransition S s (w k) (z k) := by
      ext s; dsimp [pOpt]; rw [forwardMarginal_def]; simp only [productTransition_apply]
    rw [hfun2]
    have hterm : ∀ w ∈ (univ : Finset (Fin d → Option (Fin S))),
        HasDerivAt
          (fun s ↦ optLiftDist q0 w * ∏ k : Fin d, optMaskTransition S s (w k) (z k))
          (optLiftDist q0 w * ∑ y : Fin d → Option (Fin S),
            (∏ k : Fin d, optMaskTransition S t (w k) (y k)) *
              productRateMatrix d (optMaskQtok S) y z) t := by
      intro w _
      have hprod := hasDerivAt_product_kolmogorov
        (fun s k b ↦ optMaskTransition S s (w k) b)
        (fun _ _ ↦ coordRateMatrix (optMaskQtok S)) t
        (fun k b ↦ by
          have hd := hasDerivAt_optMaskTransition S t (w k) b
          rwa [Matrix.mul_apply] at hd) z
      rw [indepRateMatrix_const] at hprod
      exact hprod.const_mul (optLiftDist q0 w)
    refine (HasDerivAt.fun_sum hterm).congr_deriv ?_
    simp_rw [pOpt, forwardMarginal_def, productTransition_apply, sum_mul, mul_sum, mul_assoc]
    exact sum_comm
  have hd_opt := hasDerivAt_dualTotalCorrelation (optMaskQtok S)
    (optMask_marginal_pos S hq0_pos ht) hkolm_opt
  have hfeq :
      (fun s ↦ dualTotalCorrelation
        (forwardMarginal (remaskLiftDist q0) (fun _ ↦ remaskTransition S 1 s))) =
      fun s ↦ dualTotalCorrelation (pOpt s) :=
    funext fun s ↦ (mask_marginals_eq_opt S q0 s).2.2.1
  rw [hfeq]
  refine hd_opt.congr_deriv ?_
  have hsum_eq :
      (∑ i : Fin d, miPartialDerivV (optMaskQtok S)
        (looMarginal (pOpt t) i) (looCondProb (pOpt t) i)) =
      -∑ i : Fin d, ∑ j ∈ univ.erase i,
        condPairMutualInfo
          (forwardMarginal (remaskLiftDist q0) (fun _ ↦ remaskTransition S 1 t)) i j := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [optMask_miPartialDerivV_eq_neg_sum_condPairMutualInfo S hq0_pos hq0_sum ht i]
    congr 1
    exact sum_congr rfl fun j _ ↦ ((mask_marginals_eq_opt S q0 t).2.2.2 i j).symm
  exact hsum_eq

private lemma continuous_shannonEntropy_etc {α : Type*} [Fintype α] (m : ℝ → α → ℝ)
    (hm : ∀ a : α, Continuous (fun t ↦ m t a)) :
    Continuous (fun t ↦ shannonEntropy (m t)) := by
  have hfun : (fun t ↦ shannonEntropy (m t)) =
      fun t ↦ -∑ a : α, (fun z : ℝ ↦ z * Real.log z) (m t a) :=
    funext fun t ↦ shannonEntropy_def (m t)
  rw [hfun]
  have hterm : ∀ a : α, Continuous (fun t ↦ (fun z : ℝ ↦ z * Real.log z) (m t a)) :=
    fun a ↦ Real.continuous_mul_log.comp (hm a)
  fun_prop

/-- **Proposition of Appendix D (`appendix/etc.tex`, lines 8–13)**:
for the masking noising process starting from any positive data distribution $q_0$ on $[S]^d$
($\sum q_0 = 1$), the integral of the dual total correlation over $[0, 1]$ equals the effective
total correlation:
$$\int_0^1 \mathrm{DTC}(X_t) \, \mathrm{d}t = \mathcal{D}(q_0).$$ -/
theorem integral_dualTotalCorrelation_mask_eq_effectiveTotalCorrelation (S : ℕ) [NeZero S] {d : ℕ}
    {q0 : (Fin d → Fin S) → ℝ} (hq0_pos : ∀ x0, 0 < q0 x0) (hq0_sum : ∑ x0, q0 x0 = 1) :
    (∫ t in (0 : ℝ)..1,
      dualTotalCorrelation
        (forwardMarginal (remaskLiftDist q0) (fun _ ↦ remaskTransition S 1 t))) =
      effectiveTotalCorrelation S q0 := by
  let pRem : ℝ → (Fin d → RemaskState S) → ℝ :=
    fun t ↦ forwardMarginal (remaskLiftDist q0) (fun _ ↦ remaskTransition S 1 t)
  let dtc : ℝ → ℝ := fun t ↦ dualTotalCorrelation (pRem t)
  let gSum : ℝ → ℝ := fun t ↦
    ∑ i : Fin d, ∑ j ∈ univ.erase i, condPairMutualInfo (pRem t) i j
  let g : ℝ → ℝ := fun t ↦ min 1 t * gSum t
  have hpRem_cont : ∀ x : Fin d → RemaskState S, Continuous (fun t ↦ pRem t x) := by
    intro x
    have htr_cont : ∀ (c : Fin S) (b : RemaskState S),
        Continuous (fun t ↦ remaskTransition S 1 t (.token c) b) :=
      fun c b ↦ continuous_iff_continuousAt.mpr fun t ↦
        (hasDerivAt_remaskTransition S le_rfl t (.token c) b).continuousAt
    have hfun : (fun t ↦ pRem t x) =
        fun t ↦ ∑ x0 : Fin d → Fin S,
          q0 x0 * ∏ k : Fin d, remaskTransition S 1 t (.token (x0 k)) (x k) :=
      funext fun t ↦ forwardMarginal_remaskLiftDist q0 _ x
    rw [hfun]; fun_prop
  have hloo_cont : ∀ i : Fin d, Continuous (fun t ↦ looEntropy (pRem t) i) := fun i ↦
    continuous_shannonEntropy_etc (fun t ↦ looMarginal (pRem t) i) fun xM ↦ by
      have hm : (fun t ↦ looMarginal (pRem t) i xM) =
          fun t ↦ ∑ b : RemaskState S, pRem t (insertCoord i xM b) :=
        funext fun t ↦ looMarginal_def (pRem t) i xM
      rw [hm]; fun_prop
  have hdtc_cont : Continuous dtc := by
    have hfun : dtc = fun t ↦ shannonEntropy (pRem t) -
        ∑ i : Fin d, (shannonEntropy (pRem t) - looEntropy (pRem t) i) :=
      funext fun t ↦ by simp only [dtc, dualTotalCorrelation_def, condCoordEntropy_def]
    have h1 := continuous_shannonEntropy_etc pRem hpRem_cont
    rw [hfun]; fun_prop
  have hgSum_cont : Continuous gSum := by
    have hpair_cont : ∀ i j : Fin d, Continuous (fun t ↦ condPairMutualInfo (pRem t) i j) := by
      intro i j
      by_cases hij : i = j
      · subst hij; simp [continuous_const]
      have hfun : (fun t ↦ condPairMutualInfo (pRem t) i j) =
          fun t ↦ looEntropy (pRem t) j + looEntropy (pRem t) i -
            shannonEntropy (erasePairMarginal (pRem t) i j) - shannonEntropy (pRem t) :=
        funext fun t ↦ condPairMutualInfo_of_ne (pRem t) hij
      have h1 := continuous_shannonEntropy_etc pRem hpRem_cont
      have h2 := continuous_shannonEntropy_etc (fun t ↦ erasePairMarginal (pRem t) i j) fun zP ↦ by
        have hm : (fun t ↦ erasePairMarginal (pRem t) i j zP) =
            fun t ↦ ∑ a : RemaskState S, ∑ b : RemaskState S,
              pRem t (insertPairCoord i j zP a b) :=
          funext fun t ↦ erasePairMarginal_of_ne (pRem t) hij zP
        rw [hm]; fun_prop
      rw [hfun]; fun_prop
    dsimp [gSum]; fun_prop
  have hg_cont : Continuous g := (continuous_const.min continuous_id').mul hgSum_cont
  have hg_nonneg : ∀ {t : ℝ}, 0 ≤ t → 0 ≤ g t := by
    intro t ht
    refine mul_nonneg (le_min zero_le_one ht) (sum_nonneg fun i _ ↦ sum_nonneg fun j _ ↦ ?_)
    have hp_nn : ∀ x : Fin d → RemaskState S, 0 ≤ pRem t x := by
      intro x
      dsimp [pRem]
      rw [forwardMarginal_remaskLiftDist]
      refine sum_nonneg fun x0 _ ↦ mul_nonneg (hq0_pos x0).le (prod_nonneg fun k _ ↦ ?_)
      have hexp_le : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      cases x k with
      | token c =>
        simp only [remaskTransition_token_token, sub_self, Real.sqrt_zero, mul_zero,
          Real.cosh_zero, mul_zero, add_zero]
        split_ifs <;> positivity
      | remask => simp [remaskTransition_token_remask]
      | mask =>
        simp only [remaskTransition_token_mask, sub_self, Real.sqrt_zero, mul_zero, zero_mul,
          Real.cosh_zero, add_zero, mul_one]
        linarith
    have hlift_sum : ∑ x, remaskLiftDist q0 x = 1 := (sum_remaskLiftDist q0).trans hq0_sum
    have hp_sum : ∑ x : Fin d → RemaskState S, pRem t x = 1 :=
      sum_forwardMarginal hlift_sum fun _ ↦ sum_remaskTransition_row S 1 t
    exact condPairMutualInfo_nonneg hp_nn hp_sum i j
  have hibp_T : ∀ {T : ℝ}, 1 ≤ T →
      (∫ t in (0 : ℝ)..T, g t) = (∫ t in (0 : ℝ)..1, dtc t) - dtc T := by
    intro T hT
    have h := neg_integral_min_one_mul_deriv_eq_integral_sub hT
      hdtc_cont.continuousOn hgSum_cont.continuousOn.neg
      (fun t ht ↦ masking_dtc_deriv_eq_neg_sum_condPairMutualInfo S hq0_pos hq0_sum ht.1)
    have heq : (∫ t in (0 : ℝ)..T, min 1 t * (-gSum) t) = -∫ t in (0 : ℝ)..T, g t := by
      simp_rw [Pi.neg_apply, mul_neg]
      exact intervalIntegral.integral_neg
    rw [heq, neg_neg] at h
    exact h
  -- Show `dtc T → 0` as `T → ∞` via convergence of `pRem T` to the all-MASK Dirac mass.
  let allMask : Fin d → RemaskState S := fun _ ↦ .mask
  let diracMask : (Fin d → RemaskState S) → ℝ := fun x ↦ if x = allMask then 1 else 0
  have hpRem_tendsto : ∀ x : Fin d → RemaskState S,
      Tendsto (fun T ↦ pRem T x) atTop (𝓝 (diracMask x)) := by
    intro x
    have htr_tendsto : ∀ (c : Fin S) (b : RemaskState S),
        Tendsto (fun T ↦ remaskTransition S 1 T (.token c) b) atTop
          (𝓝 (if b = .mask then 1 else 0)) := by
      intro c b
      cases b with
      | token c' =>
        simp only [remaskTransition_token_token, sub_self, Real.sqrt_zero, mul_zero,
          Real.cosh_zero, add_zero, reduceCtorEq, ↓reduceIte]
        by_cases hcc : c = c'
        · subst hcc; simp only [↓reduceIte, mul_one]; exact tendsto_exp_neg_atTop_nhds_zero
        · simp only [ite_eq_right_iff.mpr fun h ↦ absurd h hcc, mul_zero]
          exact tendsto_const_nhds
      | remask => simp [remaskTransition_token_remask]
      | mask =>
        simp only [remaskTransition_token_mask, sub_self, Real.sqrt_zero, mul_zero, zero_mul,
          Real.cosh_zero, add_zero, mul_one, ↓reduceIte]
        simpa using tendsto_const_nhds.sub tendsto_exp_neg_atTop_nhds_zero
    have hfun : (fun T ↦ pRem T x) =
        fun T ↦ ∑ x0 : Fin d → Fin S,
          q0 x0 * ∏ k : Fin d, remaskTransition S 1 T (.token (x0 k)) (x k) :=
      funext fun T ↦ forwardMarginal_remaskLiftDist q0 _ x
    rw [hfun]
    have hlim_eq : diracMask x =
        ∑ x0 : Fin d → Fin S, q0 x0 * ∏ k : Fin d, (if x k = .mask then (1 : ℝ) else 0) := by
      by_cases hx : x = allMask
      · subst hx; simp [diracMask, allMask, hq0_sum]
      · have hex : ∃ k : Fin d, x k ≠ .mask := by by_contra! hall; exact hx (funext hall)
        obtain ⟨k, hk⟩ := hex
        have hprod0 : (∏ j : Fin d, (if x j = .mask then (1 : ℝ) else 0)) = 0 :=
          prod_eq_zero (mem_univ k) (by simp [hk])
        simp [diracMask, hx, hprod0]
    rw [hlim_eq]
    exact tendsto_finsetSum univ fun x0 _ ↦
      tendsto_const_nhds.mul
        (tendsto_finsetProd univ fun k _ ↦ htr_tendsto (x0 k) (x k))
  have hdtc_dirac : dualTotalCorrelation diracMask = 0 := by
    have hH0 : shannonEntropy diracMask = 0 := by
      rw [shannonEntropy_def, neg_eq_zero]
      refine sum_eq_zero fun x _ ↦ ?_
      dsimp [diracMask]; split_ifs <;> simp
    have hloo0 : ∀ i : Fin d, looEntropy diracMask i = 0 := by
      intro i
      rw [looEntropy_def, shannonEntropy_def, neg_eq_zero]
      refine sum_eq_zero fun xM _ ↦ ?_
      have hmarg : looMarginal diracMask i xM =
          if xM = eraseCoord allMask i then 1 else 0 := by
        rw [looMarginal_def]
        by_cases hxM : xM = eraseCoord allMask i
        · subst hxM
          simp only [↓reduceIte]
          rw [sum_eq_single .mask]
          · simp [diracMask, allMask]
          · intro b _ hb
            have hne : insertCoord i (eraseCoord allMask i) b ≠ allMask := fun h ↦
              hb (by simpa [allMask] using congrFun h i)
            dsimp [diracMask]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne]
          · simp
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hxM]
          refine sum_eq_zero fun b _ ↦ ?_
          have hne : insertCoord i xM b ≠ allMask := fun h ↦
            hxM (by rw [← eraseCoord_insertCoord i xM b, h])
          dsimp [diracMask]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne]
      rw [hmarg]; split_ifs <;> simp
    simp [dualTotalCorrelation_def, condCoordEntropy_def, hH0, hloo0]
  have hdtc_tendsto : Tendsto dtc atTop (𝓝 0) := by
    have hsh_lim : Tendsto (fun T ↦ shannonEntropy (pRem T)) atTop
        (𝓝 (shannonEntropy diracMask)) := by
      simp_rw [shannonEntropy_def]
      exact (tendsto_finsetSum univ fun x _ ↦
        (Real.continuous_mul_log.tendsto _).comp (hpRem_tendsto x)).neg
    have hloo_lim : ∀ i : Fin d,
        Tendsto (fun T ↦ looEntropy (pRem T) i) atTop (𝓝 (looEntropy diracMask i)) := by
      intro i
      simp_rw [looEntropy_def, shannonEntropy_def]
      refine (tendsto_finsetSum univ fun xM _ ↦ ?_).neg
      have hm : Tendsto (fun T ↦ looMarginal (pRem T) i xM) atTop
          (𝓝 (looMarginal diracMask i xM)) := by
        simp_rw [looMarginal_def]
        exact tendsto_finsetSum univ fun b _ ↦ hpRem_tendsto (insertCoord i xM b)
      exact (Real.continuous_mul_log.tendsto _).comp hm
    have hcomb : Tendsto dtc atTop (𝓝 (dualTotalCorrelation diracMask)) := by
      have hfun : dtc = fun T ↦ shannonEntropy (pRem T) -
          ∑ i : Fin d, (shannonEntropy (pRem T) - looEntropy (pRem T) i) :=
        funext fun T ↦ by simp only [dtc, dualTotalCorrelation_def, condCoordEntropy_def]
      rw [hfun]
      exact hsh_lim.sub (tendsto_finsetSum univ fun i _ ↦ hsh_lim.sub (hloo_lim i))
    rwa [hdtc_dirac] at hcomb
  -- Pass `n + 1 → ∞` via improper integral theorems on `Ioi 0`.
  let bSeq : ℕ → ℝ := fun n ↦ (n : ℝ) + 1
  have hb_top : Tendsto bSeq atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hint_seq_eq : ∀ n : ℕ,
      (∫ t in (0 : ℝ)..bSeq n, g t) = (∫ t in (0 : ℝ)..1, dtc t) - dtc (bSeq n) :=
    fun n ↦ hibp_T (by dsimp [bSeq]; linarith [Nat.cast_nonneg (α := ℝ) n])
  have hnorm_eq : ∀ n : ℕ, (∫ t in (0 : ℝ)..bSeq n, ‖g t‖) = ∫ t in (0 : ℝ)..bSeq n, g t := by
    intro n
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    have hb0 : (0 : ℝ) ≤ bSeq n := by dsimp [bSeq]; positivity
    rw [Set.uIcc_of_le hb0] at ht
    exact Real.norm_of_nonneg (hg_nonneg ht.1)
  have hint_tendsto :
      Tendsto (fun n : ℕ ↦ ∫ t in (0 : ℝ)..bSeq n, g t) atTop (𝓝 (∫ t in (0 : ℝ)..1, dtc t)) := by
    simp_rw [hint_seq_eq]
    simpa only [sub_zero, Function.comp_apply] using
      tendsto_const_nhds.sub (hdtc_tendsto.comp hb_top)
  have hnorm_tendsto :
      Tendsto (fun n : ℕ ↦ ∫ t in (0 : ℝ)..bSeq n, ‖g t‖) atTop
        (𝓝 (∫ t in (0 : ℝ)..1, dtc t)) := by
    simpa only [hnorm_eq] using hint_tendsto
  have hg_int_Ioi : IntegrableOn g (Set.Ioi 0) MeasureTheory.volume :=
    MeasureTheory.integrableOn_Ioi_of_intervalIntegral_norm_tendsto
      (∫ t in (0 : ℝ)..1, dtc t) 0
      (fun n ↦ hg_cont.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
      hb_top hnorm_tendsto
  have himproper :=
    MeasureTheory.intervalIntegral_tendsto_integral_Ioi 0 hg_int_Ioi hb_top
  exact tendsto_nhds_unique hint_tendsto himproper

end EffectiveTotalCorrelation

end Papers.arxiv_2608_23554
