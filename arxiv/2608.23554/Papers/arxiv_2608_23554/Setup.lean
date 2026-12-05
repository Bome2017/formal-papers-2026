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

public import PaperLib.Probability.MarkovProcess.MatrixUniformization
public import Mathlib.InformationTheory.Hamming
public import Mathlib.InformationTheory.KullbackLeibler.KLFun

import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Problem Setup: CTMCs, Uniform and Remasking Forward Processes, and Score Entropy

This module formalizes the foundational objects and preliminary lemmas of `arXiv:2608.23554v1`
(Sections 1.4, 2.1, 2.2, and Lemma 5 of Appendix B):

1. **Coordinate manipulation and Hamming geometry** on $\mathcal{V}^d$ (`Fin d → V`):
   coordinate replacement $x \odot_i b$ (`updateCoord`), leave-one-out projection $x^{-i}$
   (`eraseCoord`), leave-one-out coordinate replacement $x^{-i} \odot_j b$ (`updateEraseCoord`),
   coordinate reconstruction (`insertCoord`, `equivCoordSplit`), and single-coordinate Hamming
   characterization.
2. **Scalar Itakura–Saito Bregman divergence** $D(a, b) = \frac{a}{b} - 1 - \log\frac{a}{b}$
   (`bregmanIS`), the three-point identity $\gamma D(\alpha, \gamma) = \beta D(\alpha, \beta) +
   \gamma D(\beta, \gamma) + (\beta - \gamma)\log(\alpha / \beta)$, and the Itakura–Saito to
   Kullback–Leibler comparison ratio bound (`bregmanIS_le_inv_min_mul_klTerm`,
   `bregmanIS_div_klTerm_le_inv_min`, `bregmanIS_div_klTerm_le_inv`).
3. **Continuous-time Markov chains and product forward generators**:
   rate matrix condition (`IsRateMatrix`, bridged to `Matrix.IsMarkovGenerator`), single-coordinate
   generator (`coordRateMatrix`), $d$-dimensional independent-coordinate forward rate matrix
   (`productRateMatrix`), and concrete uniform (`uniformQtok`), remasking (`RemaskState`,
   `remaskQtok`), and masking (`maskQtok`) transition/rate matrices.
4. **Reverse rate matrices, concrete score function, score entropy loss, and leave-one-out
   bijection**: `concreteScore`, `reverseRateMatrix`, `scoreEntropyLoss`, `ScoreEntropyBound`,
   `looMarginal`, `looCondProb`, and the bijection between concrete scores and leave-one-out
   conditional probabilities.

## Main declarations

- `Papers.arxiv_2608_23554.updateCoord`, `Papers.arxiv_2608_23554.eraseCoord`,
  `Papers.arxiv_2608_23554.updateEraseCoord`, `Papers.arxiv_2608_23554.insertCoord`,
  `Papers.arxiv_2608_23554.equivCoordSplit`.
- `Papers.arxiv_2608_23554.bregmanIS`, `Papers.arxiv_2608_23554.klTerm`,
  `Papers.arxiv_2608_23554.mul_bregmanIS_three_point`,
  `Papers.arxiv_2608_23554.bregmanIS_le_inv_min_mul_klTerm`,
  `Papers.arxiv_2608_23554.bregmanIS_div_klTerm_le_inv_min`,
  `Papers.arxiv_2608_23554.bregmanIS_div_klTerm_le_inv`.
- `Papers.arxiv_2608_23554.IsRateMatrix`, `Papers.arxiv_2608_23554.coordRateMatrix`,
  `Papers.arxiv_2608_23554.productRateMatrix`, `Papers.arxiv_2608_23554.uniformQtok`,
  `Papers.arxiv_2608_23554.RemaskState`, `Papers.arxiv_2608_23554.remaskQtok`,
  `Papers.arxiv_2608_23554.maskQtok`.
- `Papers.arxiv_2608_23554.concreteScore`, `Papers.arxiv_2608_23554.reverseRateMatrix`,
  `Papers.arxiv_2608_23554.scoreEntropyLoss`, `Papers.arxiv_2608_23554.ScoreEntropyBound`,
  `Papers.arxiv_2608_23554.looMarginal`, `Papers.arxiv_2608_23554.looCondProb`,
  `Papers.arxiv_2608_23554.concreteScore_updateCoord_eq_div_looCondProb`,
  `Papers.arxiv_2608_23554.sum_ne_concreteScore_updateCoord`,
  `Papers.arxiv_2608_23554.looCondProb_eq_concreteScore_div_sum`.

## Source correspondence

- `introduction.tex` (§1.4, line 88): coordinate notation
  $x^{-i}$, $x \odot_i b$, and scalar Bregman divergence $D(a, b)$.
- `setting.tex`:
  - `\label{def:ctmc}` (lines 10–23): `IsRateMatrix`, `isRateMatrix_iff_isMarkovGenerator`.
  - Lines 31–55: `coordRateMatrix`, `productRateMatrix`, `uniformQtok`, `RemaskState`,
    `remaskQtok`, `maskQtok`.
  - `\label{eq:score}` (lines 56–70): `concreteScore`, `reverseRateMatrix`.
  - `\label{eq:se-loss}` (lines 77–82): `scoreEntropyLoss`.
  - `\label{asm:se-loss}` (lines 84–90): `ScoreEntropyBound`.
  - `\label{eq:score-func}` (lines 99–114): `looMarginal`, `looCondProb`,
    `concreteScore_updateCoord_eq_div_looCondProb`, `sum_ne_concreteScore_updateCoord`,
    `looCondProb_eq_concreteScore_div_sum`.
- `appendix/technical.tex`:
  - `\label{lem:ratio-ub}` (lines 38–45): `bregmanIS_le_inv_min_mul_klTerm`,
    `bregmanIS_div_klTerm_le_inv_min`, `bregmanIS_div_klTerm_le_inv`.
- `appendix/proofs_main.tex` (lines 148–151):
  `mul_bregmanIS_three_point`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Finset InformationTheory Real Set
open scoped BigOperators Matrix

namespace Papers.arxiv_2608_23554

/-! ### 1. Coordinate Operations and Hamming Distance on $\mathcal{V}^d$ -/

section Coordinates

variable {d : ℕ} {V : Type*}

/-- Coordinate update $x \odot_i b \in \mathcal{V}^d$: replaces the $i$-th coordinate of $x$ with
$b$ and leaves all other coordinates unchanged. -/
def updateCoord (x : Fin d → V) (i : Fin d) (b : V) : Fin d → V :=
  Function.update x i b

/-- Definitional unfolding of `updateCoord`. -/
lemma updateCoord_def (x : Fin d → V) (i : Fin d) (b : V) :
    updateCoord x i b = Function.update x i b := rfl

@[simp, grind =]
lemma updateCoord_same (x : Fin d → V) (i : Fin d) (b : V) :
    updateCoord x i b i = b := by
  simp [updateCoord]

@[simp, grind =]
lemma updateCoord_other (x : Fin d → V) {i j : Fin d} (b : V) (h : j ≠ i) :
    updateCoord x i b j = x j := by
  simp [updateCoord, h]

@[simp, grind =]
lemma updateCoord_self (x : Fin d → V) (i : Fin d) :
    updateCoord x i (x i) = x := by
  simp [updateCoord]

@[simp, grind =]
lemma updateCoord_idem (x : Fin d → V) (i : Fin d) (b c : V) :
    updateCoord (updateCoord x i b) i c = updateCoord x i c := by
  simp [updateCoord]

/-- Leave-one-out coordinate tuple $x^{-i} \in \mathcal{V}^{d-1}$, represented as the restriction
of $x : \mathrm{Fin}\, d \to V$ to `{j : Fin d // j ≠ i}`. -/
def eraseCoord (x : Fin d → V) (i : Fin d) : {j : Fin d // j ≠ i} → V :=
  fun j ↦ x j.1

/-- Definitional unfolding of `eraseCoord`. -/
lemma eraseCoord_def (x : Fin d → V) (i : Fin d) :
    eraseCoord x i = fun j ↦ x j.1 := rfl

@[simp, grind =]
lemma eraseCoord_apply (x : Fin d → V) (i : Fin d) (j : {j : Fin d // j ≠ i}) :
    eraseCoord x i j = x j.1 := rfl

@[simp, grind =]
lemma eraseCoord_updateCoord_same (x : Fin d → V) (i : Fin d) (b : V) :
    eraseCoord (updateCoord x i b) i = eraseCoord x i := by
  ext ⟨j, hj⟩
  simp [eraseCoord, hj]

/-- Coordinate update $x^{-i} \odot_j b$ on a leave-one-out tuple
$y : \{j : \mathrm{Fin}\, d // j \neq i\} \to V$. -/
def updateEraseCoord {i : Fin d} (y : {j : Fin d // j ≠ i} → V)
    (j : {j : Fin d // j ≠ i}) (b : V) : {j : Fin d // j ≠ i} → V :=
  Function.update y j b

/-- Definitional unfolding of `updateEraseCoord`. -/
lemma updateEraseCoord_def {i : Fin d} (y : {j : Fin d // j ≠ i} → V)
    (j : {j : Fin d // j ≠ i}) (b : V) :
    updateEraseCoord y j b = Function.update y j b := rfl

@[simp, grind =]
lemma updateEraseCoord_same {i : Fin d} (y : {j : Fin d // j ≠ i} → V)
    (j : {j : Fin d // j ≠ i}) (b : V) :
    updateEraseCoord y j b j = b := by
  simp [updateEraseCoord]

@[simp, grind =]
lemma updateEraseCoord_other {i : Fin d} (y : {j : Fin d // j ≠ i} → V)
    {j k : {j : Fin d // j ≠ i}} (b : V) (h : k ≠ j) :
    updateEraseCoord y j b k = y k := by
  simp [updateEraseCoord, h]

@[simp, grind =]
lemma updateEraseCoord_self {i : Fin d} (y : {j : Fin d // j ≠ i} → V)
    (j : {j : Fin d // j ≠ i}) :
    updateEraseCoord y j (y j) = y := by
  simp [updateEraseCoord]

lemma eraseCoord_updateCoord_other (x : Fin d → V) (i : Fin d)
    (j : {j : Fin d // j ≠ i}) (b : V) :
    eraseCoord (updateCoord x j.1 b) i = updateEraseCoord (eraseCoord x i) j b := by
  ext ⟨k, hk⟩
  by_cases hkj : k = j.1
  · have hsub : (⟨k, hk⟩ : {j : Fin d // j ≠ i}) = j := Subtype.ext hkj
    rw [hsub, updateEraseCoord_same, eraseCoord_apply, updateCoord_same]
  · have hsub : (⟨k, hk⟩ : {j : Fin d // j ≠ i}) ≠ j := fun h ↦ hkj (congrArg Subtype.val h)
    rw [updateEraseCoord_other _ _ hsub, eraseCoord_apply, updateCoord_other _ _ hkj,
      eraseCoord_apply]

/-- Reconstructs a full vector in $\mathcal{V}^d$ from its leave-one-out context
$y : \{j : \mathrm{Fin}\, d // j \neq i\} \to V$ and its $i$-th coordinate $b \in V$. -/
def insertCoord (i : Fin d) (y : {j : Fin d // j ≠ i} → V) (b : V) : Fin d → V :=
  fun k ↦ if h : k = i then b else y ⟨k, h⟩

/-- Definitional unfolding of `insertCoord`. -/
lemma insertCoord_def (i : Fin d) (y : {j : Fin d // j ≠ i} → V) (b : V) :
    insertCoord i y b = fun k ↦ if h : k = i then b else y ⟨k, h⟩ := rfl

@[simp, grind =]
lemma insertCoord_same (i : Fin d) (y : {j : Fin d // j ≠ i} → V) (b : V) :
    insertCoord i y b i = b := by
  simp [insertCoord]

@[simp, grind =]
lemma insertCoord_other (i : Fin d) (y : {j : Fin d // j ≠ i} → V) (b : V)
    {k : Fin d} (hk : k ≠ i) :
    insertCoord i y b k = y ⟨k, hk⟩ := by
  simp [insertCoord, hk]

@[simp, grind =]
lemma eraseCoord_insertCoord (i : Fin d) (y : {j : Fin d // j ≠ i} → V) (b : V) :
    eraseCoord (insertCoord i y b) i = y := by
  ext ⟨k, hk⟩
  simp [eraseCoord, insertCoord, hk]

@[simp, grind =]
lemma insertCoord_eraseCoord (x : Fin d → V) (i : Fin d) (b : V) :
    insertCoord i (eraseCoord x i) b = updateCoord x i b := by
  ext k
  by_cases hk : k = i
  · subst hk
    simp
  · simp [hk]

@[grind =]
lemma insertCoord_eraseCoord_self (x : Fin d → V) (i : Fin d) :
    insertCoord i (eraseCoord x i) (x i) = x := by
  rw [insertCoord_eraseCoord, updateCoord_self]

@[simp, grind =]
lemma updateCoord_insertCoord (i : Fin d) (y : {j : Fin d // j ≠ i} → V) (b c : V) :
    updateCoord (insertCoord i y b) i c = insertCoord i y c := by
  rw [← insertCoord_eraseCoord, eraseCoord_insertCoord]

/-- Canonical equivalence splitting $\mathcal{V}^d$ into its $i$-th coordinate and the remaining
$d - 1$ coordinates $\mathcal{V}^{d-1}$. -/
def equivCoordSplit (i : Fin d) :
    (Fin d → V) ≃ V × ({j : Fin d // j ≠ i} → V) where
  toFun x := (x i, eraseCoord x i)
  invFun p := insertCoord i p.2 p.1
  left_inv x := insertCoord_eraseCoord_self x i
  right_inv p := Prod.ext (insertCoord_same i p.2 p.1) (eraseCoord_insertCoord i p.2 p.1)

@[simp, grind =]
lemma equivCoordSplit_apply (i : Fin d) (x : Fin d → V) :
    equivCoordSplit i x = (x i, eraseCoord x i) := rfl

@[simp, grind =]
lemma equivCoordSplit_symm_apply (i : Fin d) (p : V × ({j : Fin d // j ≠ i} → V)) :
    (equivCoordSplit i).symm p = insertCoord i p.2 p.1 := rfl

/-- Summing a function over $x \in \mathcal{V}^d$ decomposes into summing over the leave-one-out
context $x^{-i} \in \mathcal{V}^{d-1}$ and the $i$-th coordinate $b \in \mathcal{V}$. -/
theorem sum_equivCoordSplit [Fintype V] {M : Type*} [AddCommMonoid M] (i : Fin d)
    (f : (Fin d → V) → M) :
    ∑ x : Fin d → V, f x =
      ∑ y : {j : Fin d // j ≠ i} → V, ∑ b : V, f (insertCoord i y b) := by
  rw [← (equivCoordSplit i).symm.sum_comp f, Fintype.sum_prod_type_right]
  rfl

variable [DecidableEq V]

/-- Updating coordinate $i$ to $b \neq x_i$ produces a configuration at Hamming distance $1$. -/
theorem hammingDist_updateCoord {x : Fin d → V} {i : Fin d} {b : V} (hb : b ≠ x i) :
    hammingDist x (updateCoord x i b) = 1 := by
  have hfilter : (univ.filter fun j : Fin d ↦ x j ≠ updateCoord x i b j) = {i} := by
    ext j
    simp only [mem_filter, Finset.mem_singleton]
    by_cases hji : j = i
    · subst hji
      simp [hb.symm]
    · simp [hji]
  rw [hammingDist, hfilter, Finset.card_singleton]

/-- Two configurations $x, y \in \mathcal{V}^d$ have Hamming distance $1$ if and only if
$y = x \odot_i (y_i)$ for a unique coordinate $i$ with $y_i \neq x_i$. -/
theorem hammingDist_eq_one_iff {x y : Fin d → V} :
    hammingDist x y = 1 ↔ ∃ i : Fin d, y i ≠ x i ∧ y = updateCoord x i (y i) := by
  rw [hammingDist, card_eq_one]
  constructor
  · rintro ⟨i, hi⟩
    have hmem : i ∈ univ.filter (fun j : Fin d ↦ x j ≠ y j) := by
      rw [hi]; exact mem_singleton_self i
    rw [mem_filter] at hmem
    refine ⟨i, hmem.2.symm, ?_⟩
    ext j
    by_cases hji : j = i
    · subst hji; simp
    · have hjnot : j ∉ univ.filter (fun k : Fin d ↦ x k ≠ y k) := by
        rw [hi, Finset.mem_singleton]; exact hji
      rw [mem_filter, not_and, not_not] at hjnot
      rw [updateCoord_other _ _ hji, hjnot (mem_univ j)]
  · rintro ⟨i, hne, hy⟩
    refine ⟨i, ?_⟩
    ext j
    simp only [mem_filter, Finset.mem_singleton]
    by_cases hji : j = i
    · subst hji; simp [hne.symm]
    · rw [hy, updateCoord_other _ _ hji]
      simp [hji]

end Coordinates

/-! ### 2. Scalar Itakura–Saito Bregman Divergence and Lemma 5 -/

section BregmanDivergence

/-- The scalar Itakura–Saito Bregman divergence $D(a, b) = \frac{a}{b} - 1 - \log\frac{a}{b}$
associated with the generator $\phi(u) = -\log u$. -/
def bregmanIS (a b : ℝ) : ℝ :=
  a / b - 1 - Real.log (a / b)

/-- Definitional unfolding of `bregmanIS`. -/
lemma bregmanIS_def (a b : ℝ) :
    bregmanIS a b = a / b - 1 - Real.log (a / b) := rfl

@[simp, grind =]
lemma bregmanIS_self {a : ℝ} (ha : a ≠ 0) :
    bregmanIS a a = 0 := by
  simp [bregmanIS, ha]

/-- Scale invariance $D(c a, c b) = D(a, b)$ for $c \neq 0$. -/
@[simp]
lemma bregmanIS_mul_left {c : ℝ} (hc : c ≠ 0) (a b : ℝ) :
    bregmanIS (c * a) (c * b) = bregmanIS a b := by
  simp [bregmanIS, mul_div_mul_left a b hc]

/-- Right-scale invariance $D(a c, b c) = D(a, b)$ for $c \neq 0$. -/
@[simp]
lemma bregmanIS_mul_right {c : ℝ} (hc : c ≠ 0) (a b : ℝ) :
    bregmanIS (a * c) (b * c) = bregmanIS a b := by
  simp [bregmanIS, mul_div_mul_right a b hc]

/-- Nonnegativity of `bregmanIS` on the positive orthant $a, b > 0$. -/
theorem bregmanIS_nonneg {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 ≤ bregmanIS a b := by
  have hlog := Real.log_le_sub_one_of_pos (div_pos ha hb)
  rw [bregmanIS]
  linarith

/-- Three-point identity for the scalar Itakura–Saito Bregman divergence: for all
$\alpha, \beta, \gamma > 0$,
$\gamma D(\alpha, \gamma) = \beta D(\alpha, \beta) + \gamma D(\beta, \gamma) +
(\beta - \gamma) \log(\alpha / \beta)$. -/
theorem mul_bregmanIS_three_point {α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) :
    γ * bregmanIS α γ =
      β * bregmanIS α β + γ * bregmanIS β γ + (β - γ) * Real.log (α / β) := by
  have hα0 := hα.ne'
  have hβ0 := hβ.ne'
  have hγ0 := hγ.ne'
  simp only [bregmanIS]
  rw [Real.log_div hα0 hγ0, Real.log_div hα0 hβ0, Real.log_div hβ0 hγ0]
  field_simp
  ring

/-- The unnormalized scalar KL term $q \left(\frac{p}{q}\log\frac{p}{q} - \frac{p}{q} + 1\right)
= p \log\frac{p}{q} - p + q$. -/
def klTerm (p q : ℝ) : ℝ :=
  q * ((p / q) * Real.log (p / q) - p / q + 1)

/-- Definitional unfolding of `klTerm`. -/
lemma klTerm_def (p q : ℝ) :
    klTerm p q = q * ((p / q) * Real.log (p / q) - p / q + 1) := rfl

lemma klTerm_eq_mul_klFun (p q : ℝ) :
    klTerm p q = q * klFun (p / q) := by
  rw [klTerm, klFun_apply]
  ring

lemma klTerm_eq_of_ne_zero (p : ℝ) {q : ℝ} (hq : q ≠ 0) :
    klTerm p q = p * Real.log (p / q) - p + q := by
  rw [klTerm]
  field_simp [hq]

@[simp, grind =]
lemma klTerm_self (p : ℝ) : klTerm p p = 0 := by
  by_cases hp : p = 0
  · subst hp; simp [klTerm]
  · simp [klTerm, hp]

theorem klTerm_nonneg {p q : ℝ} (hp : 0 ≤ p) (hq : 0 < q) :
    0 ≤ klTerm p q := by
  rw [klTerm_eq_mul_klFun]
  exact mul_nonneg hq.le (klFun_nonneg (div_nonneg hp hq.le))

theorem klTerm_pos_of_ne {p q : ℝ} (hp : 0 ≤ p) (hq : 0 < q) (hne : p ≠ q) :
    0 < klTerm p q := by
  rw [klTerm_eq_mul_klFun]
  refine mul_pos hq ?_
  have hnn : 0 ≤ klFun (p / q) := klFun_nonneg (div_nonneg hp hq.le)
  refine lt_of_le_of_ne hnn fun h0 ↦ hne ?_
  have h1 : p / q = 1 := (klFun_eq_zero_iff (div_nonneg hp hq.le)).mp h0.symm
  exact (div_eq_one_iff_eq hq.ne').mp h1

/-- Pointwise CTMC KL dissipation identity: for any $u, v > 0$,
$u - v - v \log(u / v) = u \, \mathrm{klFun}(v / u) \ge 0$. -/
theorem sub_sub_mul_log_eq_mul_klFun {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    u - v - v * Real.log (u / v) = u * klFun (v / u) := by
  have hu0 := hu.ne'
  have hv0 := hv.ne'
  rw [klFun_apply, Real.log_div hu0 hv0, Real.log_div hv0 hu0]
  field_simp
  ring

private lemma sub_one_sub_log_le_klFun_of_one_le {x : ℝ} (hx : 1 ≤ x) :
    x - 1 - Real.log x ≤ x * Real.log x - x + 1 := by
  let g : ℝ → ℝ := fun u ↦ (u + 1) * Real.log u - 2 * u + 2
  have hcont : ContinuousOn g (Set.Ici 1) := by
    dsimp [g]
    fun_prop (disch := intros; linarith [Set.mem_Ici.mp ‹_›])
  have hderiv : ∀ u ∈ interior (Set.Ici (1 : ℝ)),
      HasDerivAt g (Real.log u - (1 - u⁻¹)) u := by
    intro u hu
    rw [interior_Ici, Set.mem_Ioi] at hu
    have hu0 : u ≠ 0 := by linarith
    have h1 : HasDerivAt (fun z : ℝ ↦ z + 1) 1 u := (hasDerivAt_id u).add_const 1
    have h2 : HasDerivAt Real.log u⁻¹ u := Real.hasDerivAt_log hu0
    have h3 : HasDerivAt (fun z : ℝ ↦ 2 * z - 2) 2 u := by
      simpa using ((hasDerivAt_id u).const_mul 2).sub_const 2
    have h4 := (h1.mul h2).sub h3
    convert h4 using 1
    · ext z; dsimp [g]; ring
    · field_simp [hu0]; ring
  have hdiff : DifferentiableOn ℝ g (interior (Set.Ici 1)) :=
    fun u hu ↦ (hderiv u hu).differentiableAt.differentiableWithinAt
  have hnonneg : ∀ u ∈ interior (Set.Ici (1 : ℝ)), 0 ≤ deriv g u := by
    intro u hu
    rw [(hderiv u hu).deriv]
    rw [interior_Ici, Set.mem_Ioi] at hu
    have hu_pos : 0 < u := by linarith
    have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr hu_pos)
    rw [Real.log_inv] at hlog
    linarith
  have hmono := monotoneOn_of_deriv_nonneg (convex_Ici 1) hcont hdiff hnonneg
  have hle : g 1 ≤ g x := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
  dsimp [g] at hle
  rw [Real.log_one] at hle
  linarith

private lemma mul_sub_one_sub_log_le_klFun_of_le_one {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    x * (x - 1 - Real.log x) ≤ x * Real.log x - x + 1 := by
  let g : ℝ → ℝ := fun u ↦ 2 * u * Real.log u - u ^ 2 + 1
  have hcont : ContinuousOn g (Set.Ioc 0 1) := by
    dsimp [g]
    fun_prop (disch := intros; exact (Set.mem_Ioc.mp ‹_›).1.ne')
  have hderiv : ∀ u ∈ interior (Set.Ioc (0 : ℝ) 1),
      HasDerivAt g (2 * (Real.log u - (u - 1))) u := by
    intro u hu
    have hu_pos : 0 < u := (interior_subset hu).1
    have hu0 : u ≠ 0 := hu_pos.ne'
    have h1 : HasDerivAt (fun z : ℝ ↦ 2 * z) 2 u := by
      simpa using (hasDerivAt_id u).const_mul 2
    have h2 : HasDerivAt Real.log u⁻¹ u := Real.hasDerivAt_log hu0
    have h3 : HasDerivAt (fun z : ℝ ↦ z ^ 2 - 1) (2 * u) u := by
      simpa using (hasDerivAt_pow 2 u).sub_const 1
    have h4 := (h1.mul h2).sub h3
    convert h4 using 1
    · ext z; dsimp [g]; ring
    · field_simp [hu0]; ring
  have hdiff : DifferentiableOn ℝ g (interior (Set.Ioc 0 1)) :=
    fun u hu ↦ (hderiv u hu).differentiableAt.differentiableWithinAt
  have hnonpos : ∀ u ∈ interior (Set.Ioc (0 : ℝ) 1), deriv g u ≤ 0 := by
    intro u hu
    rw [(hderiv u hu).deriv]
    have hu_pos : 0 < u := (interior_subset hu).1
    linarith [Real.log_le_sub_one_of_pos hu_pos]
  have hanti := antitoneOn_of_deriv_nonpos (convex_Ioc 0 1) hcont hdiff hnonpos
  have hge : g 1 ≤ g x := hanti ⟨hx0, hx1⟩ ⟨zero_lt_one, le_rfl⟩ hx1
  dsimp [g] at hge
  rw [Real.log_one] at hge
  linarith

/-- **Multiplicative form of Lemma 5**: for any $p, q > 0$,
$D(p, q) \le \frac{1}{\min(p, q)} \, q \left(\frac{p}{q} \log \frac{p}{q} - \frac{p}{q} + 1\right)$.
-/
theorem bregmanIS_le_inv_min_mul_klTerm {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    bregmanIS p q ≤ (min p q)⁻¹ * klTerm p q := by
  rw [bregmanIS, klTerm]
  rcases le_total q p with hqp | hpq
  · have hmin : min p q = q := min_eq_right hqp
    have hx : 1 ≤ p / q := (one_le_div hq).mpr hqp
    rw [hmin, inv_mul_cancel_left₀ hq.ne']
    exact sub_one_sub_log_le_klFun_of_one_le hx
  · have hmin : min p q = p := min_eq_left hpq
    have hx0 : 0 < p / q := div_pos hp hq
    have hx1 : p / q ≤ 1 := (div_le_one hq).mpr hpq
    rw [hmin, le_inv_mul_iff₀ hp]
    have hmul := mul_le_mul_of_nonneg_left
      (mul_sub_one_sub_log_le_klFun_of_le_one hx0 hx1) hq.le
    calc p * (p / q - 1 - Real.log (p / q))
        = q * ((p / q) * (p / q - 1 - Real.log (p / q))) := by field_simp [hq.ne']
      _ ≤ q * (p / q * Real.log (p / q) - p / q + 1) := hmul

/-- For $p, q \ge \alpha > 0$, $D(p, q) \le \alpha⁻¹ \cdot \mathrm{klTerm}(p, q)$. -/
theorem bregmanIS_le_inv_mul_klTerm {p q α : ℝ} (hα : 0 < α) (hp : α ≤ p) (hq : α ≤ q) :
    bregmanIS p q ≤ α⁻¹ * klTerm p q := by
  have hp_pos : 0 < p := lt_of_lt_of_le hα hp
  have hq_pos : 0 < q := lt_of_lt_of_le hα hq
  refine (bregmanIS_le_inv_min_mul_klTerm hp_pos hq_pos).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (klTerm_nonneg hp_pos.le hq_pos)
  exact inv_anti₀ hα (le_min hp hq)

/-- **First inequality of Lemma 5**: for $p, q \in [\alpha, 1]$ with
$\alpha > 0$, the ratio of the Itakura–Saito divergence to the KL divergence term is bounded by
$1 / \min(p, q)$. -/
theorem bregmanIS_div_klTerm_le_inv_min {p q α : ℝ} (hα : 0 < α) (hp : p ∈ Set.Icc α 1)
    (hq : q ∈ Set.Icc α 1) :
    bregmanIS p q / klTerm p q ≤ (min p q)⁻¹ := by
  have hp_pos : 0 < p := lt_of_lt_of_le hα hp.1
  have hq_pos : 0 < q := lt_of_lt_of_le hα hq.1
  by_cases hne : p = q
  · subst hne
    rw [bregmanIS_self hp_pos.ne', zero_div]
    exact inv_nonneg.mpr (le_min hp_pos.le hp_pos.le)
  · have hkl_pos : 0 < klTerm p q := klTerm_pos_of_ne hp_pos.le hq_pos hne
    rw [div_le_iff₀ hkl_pos]
    exact bregmanIS_le_inv_min_mul_klTerm hp_pos hq_pos

/-- **Second inequality of Lemma 5**: for $p, q \in [\alpha, 1]$ with
$\alpha > 0$, $\frac{D(p, q)}{\mathrm{klTerm}(p, q)} \le \frac{1}{\min(p, q)} \le \frac{1}{\alpha}$.
-/
theorem bregmanIS_div_klTerm_le_inv {p q α : ℝ} (hα : 0 < α) (hp : p ∈ Set.Icc α 1)
    (hq : q ∈ Set.Icc α 1) :
    bregmanIS p q / klTerm p q ≤ α⁻¹ :=
  (bregmanIS_div_klTerm_le_inv_min hα hp hq).trans (inv_anti₀ hα (le_min hp.1 hq.1))

end BregmanDivergence

/-! ### 3. CTMCs and Independent-Coordinate Forward Processes -/

section ForwardProcess

variable {α V : Type*}

/-- Rate matrix condition of Definition 1: off-diagonal entries are
nonnegative and each diagonal entry equals minus the sum of the off-diagonal entries in its row. -/
def IsRateMatrix [Fintype α] [DecidableEq α] (Q : Matrix α α ℝ) : Prop :=
  (∀ x y : α, x ≠ y → 0 ≤ Q x y) ∧ ∀ x : α, Q x x = -∑ y ∈ univ.erase x, Q x y

/-- Definitional unfolding of `IsRateMatrix`. -/
lemma isRateMatrix_def [Fintype α] [DecidableEq α] (Q : Matrix α α ℝ) :
    IsRateMatrix Q ↔
      (∀ x y : α, x ≠ y → 0 ≤ Q x y) ∧ ∀ x : α, Q x x = -∑ y ∈ univ.erase x, Q x y :=
  Iff.rfl

/-- `IsRateMatrix Q` is equivalent to `Matrix.IsMarkovGenerator Q`. -/
@[simp, grind =]
theorem isRateMatrix_iff_isMarkovGenerator [Fintype α] [DecidableEq α] {Q : Matrix α α ℝ} :
    IsRateMatrix Q ↔ Q.IsMarkovGenerator := by
  rw [IsRateMatrix, Matrix.isMarkovGenerator_iff, Matrix.isMetzler_iff]
  refine and_congr Iff.rfl (forall_congr' fun x ↦ ?_)
  rw [← add_sum_erase univ (fun y ↦ Q x y) (mem_univ x)]
  constructor <;> intro h <;> linarith

/-- Single-coordinate CTMC rate matrix induced by a transition/rate table $\mathcal{Q}$:
off-diagonal entries are $\mathcal{Q}(a, b)$ and diagonal entries are
$-\sum_{b \neq a} \mathcal{Q}(a, b)$. -/
def coordRateMatrix [Fintype V] [DecidableEq V] (qtok : Matrix V V ℝ) : Matrix V V ℝ :=
  Matrix.of fun a b ↦ if a = b then -∑ c ∈ univ.erase a, qtok a c else qtok a b

/-- Definitional unfolding of `coordRateMatrix`. -/
lemma coordRateMatrix_def [Fintype V] [DecidableEq V] (qtok : Matrix V V ℝ) :
    coordRateMatrix qtok =
      Matrix.of fun a b ↦ if a = b then -∑ c ∈ univ.erase a, qtok a c else qtok a b := rfl

@[simp, grind =]
lemma coordRateMatrix_offDiag [Fintype V] [DecidableEq V] (qtok : Matrix V V ℝ) {a b : V}
    (hab : a ≠ b) :
    coordRateMatrix qtok a b = qtok a b := by
  simp [coordRateMatrix, hab]

@[simp, grind =]
lemma coordRateMatrix_diag [Fintype V] [DecidableEq V] (qtok : Matrix V V ℝ) (a : V) :
    coordRateMatrix qtok a a = -∑ c ∈ univ.erase a, qtok a c := by
  simp [coordRateMatrix]

/-- When every row of $\mathcal{Q}$ sums to $1$ (the self-loop convention of Section 2.1),
the single-coordinate CTMC rate matrix equals $\mathcal{Q} - I$. -/
theorem coordRateMatrix_eq_sub_one [Fintype V] [DecidableEq V] {qtok : Matrix V V ℝ}
    (hrow : ∀ a : V, ∑ b : V, qtok a b = 1) :
    coordRateMatrix qtok = qtok - 1 := by
  ext a b
  by_cases hab : a = b
  · subst hab
    have hsum := hrow a
    rw [← add_sum_erase univ (fun c ↦ qtok a c) (mem_univ a)] at hsum
    simp only [coordRateMatrix_diag, Matrix.sub_apply, Matrix.one_apply_eq]
    linarith
  · simp [coordRateMatrix, hab, Matrix.one_apply_ne hab]

theorem isRateMatrix_coordRateMatrix [Fintype V] [DecidableEq V] {qtok : Matrix V V ℝ}
    (hnn : ∀ a b : V, a ≠ b → 0 ≤ qtok a b) :
    IsRateMatrix (coordRateMatrix qtok) := by
  refine ⟨fun a b hab ↦ ?_, fun a ↦ ?_⟩
  · rw [coordRateMatrix_offDiag qtok hab]
    exact hnn a b hab
  · rw [coordRateMatrix_diag]
    congr 1
    refine sum_congr rfl fun b hb ↦ ?_
    exact (coordRateMatrix_offDiag qtok (ne_of_mem_erase hb).symm).symm

/-- The $d$-dimensional product forward rate matrix $Q_t$ on $\mathcal{V}^d$ acting independently
on each coordinate with single-coordinate rate matrix $\mathcal{Q}_t$. -/
def productRateMatrix (d : ℕ) [Fintype V] [DecidableEq V] (qtok : Matrix V V ℝ) :
    Matrix (Fin d → V) (Fin d → V) ℝ :=
  Matrix.of fun x y ↦ ∑ i : Fin d,
    if eraseCoord x i = eraseCoord y i then coordRateMatrix qtok (x i) (y i) else 0

/-- Definitional unfolding of `productRateMatrix`. -/
lemma productRateMatrix_def (d : ℕ) [Fintype V] [DecidableEq V] (qtok : Matrix V V ℝ) :
    productRateMatrix d qtok = Matrix.of fun x y ↦ ∑ i : Fin d,
      if eraseCoord x i = eraseCoord y i then coordRateMatrix qtok (x i) (y i) else 0 := rfl

@[simp, grind =]
lemma productRateMatrix_diag (d : ℕ) [Fintype V] [DecidableEq V] (qtok : Matrix V V ℝ)
    (x : Fin d → V) :
    productRateMatrix d qtok x x =
      -∑ i : Fin d, ∑ b ∈ univ.erase (x i), qtok (x i) b := by
  simp [productRateMatrix]

/-- For $b \neq x^i$, the transition rate from $x$ to $x \odot_i b$ is $\mathcal{Q}(x^i, b)$. -/
@[simp, grind =]
theorem productRateMatrix_updateCoord (d : ℕ) [Fintype V] [DecidableEq V] (qtok : Matrix V V ℝ)
    (x : Fin d → V) (i : Fin d) {b : V} (hb : b ≠ x i) :
    productRateMatrix d qtok x (updateCoord x i b) = qtok (x i) b := by
  rw [productRateMatrix, Matrix.of_apply, sum_eq_single i]
  · simp [hb.symm]
  · intro j _ hji
    have hne : eraseCoord x j ≠ eraseCoord (updateCoord x i b) j := by
      intro heq
      have hval := congrFun heq ⟨i, hji.symm⟩
      simp [eraseCoord] at hval
      exact hb hval.symm
    simp [hne]
  · simp

/-- If $d_H(x, y) = 1$ with $x^i \neq y^i$, then $Q(x, y) = \mathcal{Q}(x^i, y^i)$. -/
theorem productRateMatrix_of_hammingDist_eq_one {d : ℕ} [Fintype V] [DecidableEq V]
    (qtok : Matrix V V ℝ) {x y : Fin d → V} {i : Fin d}
    (hham : hammingDist x y = 1) (hi : x i ≠ y i) :
    productRateMatrix d qtok x y = qtok (x i) (y i) := by
  obtain ⟨j, hjne, hy⟩ := hammingDist_eq_one_iff.mp hham
  have hij : i = j := by
    by_contra hne
    have hxi : y i = x i := by
      conv_lhs => rw [hy]
      exact updateCoord_other x (y j) hne
    exact hi hxi.symm
  subst hij
  conv_lhs => rw [hy]
  exact productRateMatrix_updateCoord d qtok x i hjne

/-- If $d_H(x, y) \ge 2$, then $Q(x, y) = 0$. -/
theorem productRateMatrix_of_two_le_hammingDist {d : ℕ} [Fintype V] [DecidableEq V]
    (qtok : Matrix V V ℝ) {x y : Fin d → V} (hham : 2 ≤ hammingDist x y) :
    productRateMatrix d qtok x y = 0 := by
  rw [productRateMatrix, Matrix.of_apply]
  refine sum_eq_zero fun i _ ↦ ?_
  split_ifs with herase
  · exfalso
    have hsub : univ.filter (fun j : Fin d ↦ x j ≠ y j) ⊆ {i} := by
      intro j hj
      rw [mem_filter] at hj
      rw [Finset.mem_singleton]
      by_contra hji
      have hval := congrFun herase ⟨j, hji⟩
      exact hj.2 hval
    have hle : hammingDist x y ≤ 1 :=
      (Finset.card_le_card hsub).trans (by simp)
    omega
  · rfl

/-- Sum of a function $f(y)$ over all $y \neq x$ in $\mathcal{V}^d$ weighted by
`productRateMatrix d qtok x y` reduces to the single-coordinate sum
$\sum_{i \in [d]} \sum_{b \neq x^i} \mathcal{Q}(x^i, b) f(x \odot_i b)$. -/
theorem sum_ne_productRateMatrix_mul {d : ℕ} [Fintype V] [DecidableEq V]
    (qtok : Matrix V V ℝ) (x : Fin d → V) (f : (Fin d → V) → ℝ) :
    ∑ y ∈ univ.erase x, productRateMatrix d qtok x y * f y =
      ∑ i : Fin d, ∑ b ∈ univ.erase (x i), qtok (x i) b * f (updateCoord x i b) := by
  have hlhs : ∑ y ∈ univ.erase x, productRateMatrix d qtok x y * f y =
      ∑ i : Fin d, ∑ y ∈ univ.erase x,
        (if eraseCoord x i = eraseCoord y i then coordRateMatrix qtok (x i) (y i) else 0) *
          f y := by
    simp_rw [productRateMatrix, Matrix.of_apply, sum_mul]
    rw [sum_comm]
  rw [hlhs]
  refine sum_congr rfl fun i _ ↦ ?_
  have hbij : ∑ b ∈ univ.erase (x i), qtok (x i) b * f (updateCoord x i b) =
      ∑ y ∈ (univ.erase (x i)).image (updateCoord x i),
        (if eraseCoord x i = eraseCoord y i then coordRateMatrix qtok (x i) (y i) else 0) *
          f y := by
    rw [sum_image]
    · refine sum_congr rfl fun b hb ↦ ?_
      have hne : b ≠ x i := ne_of_mem_erase hb
      simp [hne.symm]
    · intro b₁ _ b₂ _ heq
      have h := congrFun heq i
      simpa using h
  rw [hbij]
  refine (sum_subset (fun y hy ↦ ?_) (fun y hy hnot ↦ ?_)).symm
  · rcases Finset.mem_image.mp hy with ⟨b, hb, rfl⟩
    rw [mem_erase]
    refine ⟨fun heq ↦ ne_of_mem_erase hb ?_, mem_univ _⟩
    have h := congrFun heq i
    simpa using h
  · split_ifs with herase
    · exfalso
      apply hnot
      rw [Finset.mem_image]
      refine ⟨y i, ?_, ?_⟩
      · rw [mem_erase]
        refine ⟨fun hyi ↦ (ne_of_mem_erase hy) ?_, mem_univ _⟩
        ext j
        by_cases hji : j = i
        · subst hji; exact hyi
        · exact (congrFun herase ⟨j, hji⟩).symm
      · ext j
        by_cases hji : j = i
        · subst hji; simp
        · rw [updateCoord_other _ _ hji]
          exact congrFun herase ⟨j, hji⟩
    · simp

/-- Sum of a function $f(y)$ over all $y \neq x$ weighted by the incoming rate
`productRateMatrix d qtok y x` reduces to
$\sum_{i \in [d]} \sum_{b \neq x^i} \mathcal{Q}(b, x^i) f(x \odot_i b)$. -/
theorem sum_ne_productRateMatrix_incoming_mul {d : ℕ} [Fintype V] [DecidableEq V]
    (qtok : Matrix V V ℝ) (x : Fin d → V) (f : (Fin d → V) → ℝ) :
    ∑ y ∈ univ.erase x, productRateMatrix d qtok y x * f y =
      ∑ i : Fin d, ∑ b ∈ univ.erase (x i), qtok b (x i) * f (updateCoord x i b) := by
  have htr : ∀ y ∈ univ.erase x,
      productRateMatrix d qtok y x = productRateMatrix d qtokᵀ x y := by
    intro y hy
    simp only [productRateMatrix, Matrix.of_apply]
    refine sum_congr rfl fun i _ ↦ ?_
    by_cases herase : eraseCoord x i = eraseCoord y i
    · rw [ite_eq_left herase.symm, ite_eq_left herase]
      have hxi : x i ≠ y i := by
        intro h
        apply ne_of_mem_erase hy
        ext j
        by_cases hji : j = i
        · subst hji; exact h.symm
        · exact (congrFun herase ⟨j, hji⟩).symm
      simp [coordRateMatrix_offDiag, hxi, hxi.symm]
    · have hsymm : eraseCoord y i ≠ eraseCoord x i := fun h ↦ herase h.symm
      rw [ite_eq_right hsymm, ite_eq_right herase]
  calc ∑ y ∈ univ.erase x, productRateMatrix d qtok y x * f y
      = ∑ y ∈ univ.erase x, productRateMatrix d qtokᵀ x y * f y :=
        sum_congr rfl fun y hy ↦ by rw [htr y hy]
    _ = ∑ i : Fin d, ∑ b ∈ univ.erase (x i), qtok b (x i) * f (updateCoord x i b) :=
        sum_ne_productRateMatrix_mul qtokᵀ x f

/-- When $\mathcal{Q}$ has nonnegative off-diagonal entries, `productRateMatrix d qtok` is a
valid CTMC rate matrix on $\mathcal{V}^d$. -/
theorem isRateMatrix_productRateMatrix (d : ℕ) [Fintype V] [DecidableEq V] {qtok : Matrix V V ℝ}
    (hnn : ∀ a b : V, a ≠ b → 0 ≤ qtok a b) :
    IsRateMatrix (productRateMatrix d qtok) := by
  refine ⟨fun x y hxy ↦ ?_, fun x ↦ ?_⟩
  · rw [productRateMatrix, Matrix.of_apply]
    refine sum_nonneg fun i _ ↦ ?_
    split_ifs with herase
    · have hne : x i ≠ y i := by
        intro hxi
        apply hxy
        ext j
        by_cases hji : j = i
        · subst hji; exact hxi
        · exact congrFun herase ⟨j, hji⟩
      rw [coordRateMatrix_offDiag qtok hne]
      exact hnn (x i) (y i) hne
    · exact le_rfl
  · have hsum := sum_ne_productRateMatrix_mul qtok x (fun _ ↦ 1)
    simp only [mul_one] at hsum
    rw [hsum, productRateMatrix_diag]

/-! ### 4. Concrete Uniform, Remasking, and Masking Rate Matrices -/

/-- Single-coordinate transition matrix $\mathcal{Q}(a, b) = 1 / S$ of the uniform forward process
on $[S]$ (`Fin S`). -/
def uniformQtok (S : ℕ) : Matrix (Fin S) (Fin S) ℝ :=
  Matrix.of fun _ _ ↦ (S : ℝ)⁻¹

/-- Definitional unfolding of `uniformQtok`. -/
lemma uniformQtok_def (S : ℕ) :
    uniformQtok S = Matrix.of fun _ _ ↦ (S : ℝ)⁻¹ := rfl

@[simp, grind =]
lemma uniformQtok_apply (S : ℕ) (a b : Fin S) :
    uniformQtok S a b = (S : ℝ)⁻¹ := rfl

theorem uniformQtok_nonneg (S : ℕ) (a b : Fin S) :
    0 ≤ uniformQtok S a b := by
  simp [uniformQtok]

theorem sum_uniformQtok_row (S : ℕ) [NeZero S] (a : Fin S) :
    ∑ b : Fin S, uniformQtok S a b = 1 := by
  have hS : (S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne S)
  simp [uniformQtok, hS]

theorem isRateMatrix_uniformProduct (d S : ℕ) :
    IsRateMatrix (productRateMatrix d (uniformQtok S)) :=
  isRateMatrix_productRateMatrix d fun a b _ ↦ uniformQtok_nonneg S a b

/-- Extended vocabulary $\mathcal{V} = [S] \cup \{\mathrm{REMASK}, \mathrm{MASK}\}$ of the
remasking forward process. -/
inductive RemaskState (S : ℕ) : Type
  | token (a : Fin S)
  | remask
  | mask
  deriving DecidableEq

/-- Canonical equivalence `RemaskState S ≃ Fin S ⊕ Bool` mapping `token a` to `inl a`, `remask` to
`inr false`, and `mask` to `inr true`. -/
def remaskStateEquiv (S : ℕ) : RemaskState S ≃ Fin S ⊕ Bool where
  toFun
    | .token a => Sum.inl a
    | .remask => Sum.inr false
    | .mask => Sum.inr true
  invFun
    | Sum.inl a => .token a
    | Sum.inr false => .remask
    | Sum.inr true => .mask
  left_inv x := by cases x <;> rfl
  right_inv y := by rcases y with a | (_ | _) <;> rfl

instance instFintypeRemaskState (S : ℕ) : Fintype (RemaskState S) :=
  Fintype.ofEquiv (Fin S ⊕ Bool) (remaskStateEquiv S).symm

instance instMeasurableSpaceRemaskState (S : ℕ) : MeasurableSpace (RemaskState S) := ⊤

instance instDiscreteMeasurableSpaceRemaskState (S : ℕ) :
    DiscreteMeasurableSpace (RemaskState S) := ⟨fun _ ↦ trivial⟩

@[simp]
theorem card_remaskState (S : ℕ) : Fintype.card (RemaskState S) = S + 2 := by
  rw [Fintype.card_congr (remaskStateEquiv S), Fintype.card_sum, Fintype.card_fin,
    Fintype.card_bool]

/-- Summing a function over `RemaskState S` decomposes into summing over `token a` ($a \in [S]$)
plus the `remask` and `mask` states. -/
theorem sum_remaskState {S : ℕ} {M : Type*} [AddCommMonoid M] (f : RemaskState S → M) :
    ∑ b : RemaskState S, f b =
      (∑ a : Fin S, f (.token a)) + f .remask + f .mask := by
  rw [← (remaskStateEquiv S).symm.sum_comp f, Fintype.sum_sum_type, Fintype.sum_bool]
  change (∑ a : Fin S, f (.token a)) + (f .mask + f .remask) =
    (∑ a : Fin S, f (.token a)) + f .remask + f .mask
  rw [add_comm (f .mask) (f .remask), ← add_assoc]

/-- Single-coordinate transition/rate matrix $\mathcal{Q}$ of the remasking process with parameter
$p_M \in (0, 1]$ (`setting.tex`, lines 42–54). -/
def remaskQtok (S : ℕ) (pM : ℝ) : Matrix (RemaskState S) (RemaskState S) ℝ :=
  Matrix.of fun a b ↦
    match a, b with
    | .token _, .mask => pM
    | .token _, .remask => 1 - pM
    | .remask, .token _ => (S : ℝ)⁻¹
    | .mask, .mask => 1
    | _, _ => 0

/-- Definitional unfolding of `remaskQtok`. -/
lemma remaskQtok_def (S : ℕ) (pM : ℝ) :
    remaskQtok S pM = Matrix.of fun a b ↦
      match a, b with
      | .token _, .mask => pM
      | .token _, .remask => 1 - pM
      | .remask, .token _ => (S : ℝ)⁻¹
      | .mask, .mask => 1
      | _, _ => 0 := rfl

@[simp, grind =]
lemma remaskQtok_token_token (S : ℕ) (pM : ℝ) (a b : Fin S) :
    remaskQtok S pM (.token a) (.token b) = 0 := rfl

@[simp, grind =]
lemma remaskQtok_token_remask (S : ℕ) (pM : ℝ) (a : Fin S) :
    remaskQtok S pM (.token a) .remask = 1 - pM := rfl

@[simp, grind =]
lemma remaskQtok_token_mask (S : ℕ) (pM : ℝ) (a : Fin S) :
    remaskQtok S pM (.token a) .mask = pM := rfl

@[simp, grind =]
lemma remaskQtok_remask_token (S : ℕ) (pM : ℝ) (a : Fin S) :
    remaskQtok S pM .remask (.token a) = (S : ℝ)⁻¹ := rfl

@[simp, grind =]
lemma remaskQtok_remask_remask (S : ℕ) (pM : ℝ) :
    remaskQtok S pM .remask .remask = 0 := rfl

@[simp, grind =]
lemma remaskQtok_remask_mask (S : ℕ) (pM : ℝ) :
    remaskQtok S pM .remask .mask = 0 := rfl

@[simp, grind =]
lemma remaskQtok_mask_token (S : ℕ) (pM : ℝ) (a : Fin S) :
    remaskQtok S pM .mask (.token a) = 0 := rfl

@[simp, grind =]
lemma remaskQtok_mask_remask (S : ℕ) (pM : ℝ) :
    remaskQtok S pM .mask .remask = 0 := rfl

@[simp, grind =]
lemma remaskQtok_mask_mask (S : ℕ) (pM : ℝ) :
    remaskQtok S pM .mask .mask = 1 := rfl

theorem remaskQtok_nonneg (S : ℕ) {pM : ℝ} (hp0 : 0 ≤ pM) (hp1 : pM ≤ 1)
    (a b : RemaskState S) :
    0 ≤ remaskQtok S pM a b := by
  cases a <;> cases b <;> simp [remaskQtok] <;> linarith

theorem sum_remaskQtok_row (S : ℕ) [NeZero S] (pM : ℝ) (a : RemaskState S) :
    ∑ b : RemaskState S, remaskQtok S pM a b = 1 := by
  have hS : (S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne S)
  rw [sum_remaskState]
  cases a <;> simp [hS]

theorem isRateMatrix_remaskProduct (d S : ℕ) {pM : ℝ} (hp0 : 0 ≤ pM) (hp1 : pM ≤ 1) :
    IsRateMatrix (productRateMatrix d (remaskQtok S pM)) :=
  isRateMatrix_productRateMatrix d fun a b _ ↦ remaskQtok_nonneg S hp0 hp1 a b

/-- The masking forward process corresponds to the special case $p_M = 1$ of the remasking process
(`setting.tex`, line 46). -/
def maskQtok (S : ℕ) : Matrix (RemaskState S) (RemaskState S) ℝ :=
  remaskQtok S 1

/-- Definitional unfolding of `maskQtok`. -/
lemma maskQtok_def (S : ℕ) : maskQtok S = remaskQtok S 1 := rfl

end ForwardProcess

/-! ### 5. Concrete Score, Reverse Process, Score Entropy Loss, and Leave-One-Out Bijection -/

section ScoreAndLOO

variable {α V : Type*} {d : ℕ}

/-- The concrete score function $s_t(y, x) = \frac{\Pr(X_t = y)}{\Pr(X_t = x)}$. -/
def concreteScore (q : α → ℝ) (y x : α) : ℝ :=
  q y / q x

/-- Definitional unfolding of `concreteScore`. -/
lemma concreteScore_def (q : α → ℝ) (y x : α) :
    concreteScore q y x = q y / q x := rfl

@[simp, grind =]
lemma concreteScore_self {q : α → ℝ} {x : α} (hx : q x ≠ 0) :
    concreteScore q x x = 1 :=
  div_self hx

@[simp, grind =]
lemma concreteScore_updateCoord (q : (Fin d → V) → ℝ) (x : Fin d → V) (i : Fin d) (b : V) :
    concreteScore q (updateCoord x i b) x = q (updateCoord x i b) / q x := rfl

/-- Time-reversed CTMC rate matrix $\overleftarrow{Q}_t(x, y) = Q_{T-t}(y, x) s_{T-t}(y, x)$ for
$x \neq y$, and diagonal $-\sum_{y \neq x} \overleftarrow{Q}_t(x, y)$ (`setting.tex`, line 60). -/
def reverseRateMatrix [Fintype α] [DecidableEq α] (Q : Matrix α α ℝ) (s : α → α → ℝ) :
    Matrix α α ℝ :=
  Matrix.of fun x y ↦
    if x = y then -∑ z ∈ univ.erase x, Q z x * s z x else Q y x * s y x

/-- Definitional unfolding of `reverseRateMatrix`. -/
lemma reverseRateMatrix_def [Fintype α] [DecidableEq α] (Q : Matrix α α ℝ) (s : α → α → ℝ) :
    reverseRateMatrix Q s = Matrix.of fun x y ↦
      if x = y then -∑ z ∈ univ.erase x, Q z x * s z x else Q y x * s y x := rfl

@[simp, grind =]
lemma reverseRateMatrix_offDiag [Fintype α] [DecidableEq α] (Q : Matrix α α ℝ) (s : α → α → ℝ)
    {x y : α} (hxy : x ≠ y) :
    reverseRateMatrix Q s x y = Q y x * s y x := by
  simp [reverseRateMatrix, hxy]

@[simp, grind =]
lemma reverseRateMatrix_diag [Fintype α] [DecidableEq α] (Q : Matrix α α ℝ) (s : α → α → ℝ)
    (x : α) :
    reverseRateMatrix Q s x x = -∑ z ∈ univ.erase x, Q z x * s z x := by
  simp [reverseRateMatrix]

/-- Score entropy loss $\mathcal{L}_{\mathrm{SE}}(t, \widehat{s}, s) =
\mathbb{E}_{x_t \sim q_t}\left[\sum_{y \neq x_t} Q_t(y, x_t) s(y, x_t)
D(\widehat{s}(y, x_t), s(y, x_t))\right]$. -/
def scoreEntropyLoss [Fintype α] [DecidableEq α] (Q : Matrix α α ℝ) (q : α → ℝ)
    (sHat s : α → α → ℝ) : ℝ :=
  ∑ x : α, q x * ∑ y ∈ univ.erase x, Q y x * s y x * bregmanIS (sHat y x) (s y x)

/-- Definitional unfolding of `scoreEntropyLoss`. -/
lemma scoreEntropyLoss_def [Fintype α] [DecidableEq α] (Q : Matrix α α ℝ) (q : α → ℝ)
    (sHat s : α → α → ℝ) :
    scoreEntropyLoss Q q sHat s =
      ∑ x : α, q x * ∑ y ∈ univ.erase x, Q y x * s y x * bregmanIS (sHat y x) (s y x) := rfl

/-- Assumption 1: cumulative discretized score entropy loss across the time
grid $0 = t_0 < t_1 < \dots < t_N \le T$ is bounded by $\varepsilon_{\mathrm{score}}$. -/
def ScoreEntropyBound [Fintype α] [DecidableEq α] (N : ℕ) (T : ℝ) (t : Fin (N + 1) → ℝ)
    (Q : ℝ → Matrix α α ℝ) (q : ℝ → α → ℝ) (sHat s : ℝ → α → α → ℝ) (escore : ℝ) : Prop :=
  ∑ k : Fin N, (t k.succ - t k.castSucc) *
    scoreEntropyLoss (Q (T - t k.castSucc)) (q (T - t k.castSucc))
      (sHat (T - t k.castSucc)) (s (T - t k.castSucc)) ≤ escore

/-- Definitional unfolding of `ScoreEntropyBound`. -/
lemma scoreEntropyBound_def [Fintype α] [DecidableEq α] (N : ℕ) (T : ℝ) (t : Fin (N + 1) → ℝ)
    (Q : ℝ → Matrix α α ℝ) (q : ℝ → α → ℝ) (sHat s : ℝ → α → α → ℝ) (escore : ℝ) :
    ScoreEntropyBound N T t Q q sHat s escore ↔
      ∑ k : Fin N, (t k.succ - t k.castSucc) *
        scoreEntropyLoss (Q (T - t k.castSucc)) (q (T - t k.castSucc))
          (sHat (T - t k.castSucc)) (s (T - t k.castSucc)) ≤ escore := Iff.rfl

/-- Leave-one-out marginal probability $\Pr(X_t^{-i} = x^{-i}) = \sum_{c \in \mathcal{V}}
\Pr(X_t = x \odot_i c)$. -/
def looMarginal [Fintype V] (q : (Fin d → V) → ℝ) (i : Fin d)
    (xMinus : {j : Fin d // j ≠ i} → V) : ℝ :=
  ∑ c : V, q (insertCoord i xMinus c)

/-- Definitional unfolding of `looMarginal`. -/
lemma looMarginal_def [Fintype V] (q : (Fin d → V) → ℝ) (i : Fin d)
    (xMinus : {j : Fin d // j ≠ i} → V) :
    looMarginal q i xMinus = ∑ c : V, q (insertCoord i xMinus c) := rfl

/-- Leave-one-out conditional probability $\Pr(X_t^i = b \mid X_t^{-i} = x^{-i}) =
\frac{\Pr(X_t = x \odot_i b)}{\Pr(X_t^{-i} = x^{-i})}$. -/
def looCondProb [Fintype V] (q : (Fin d → V) → ℝ) (i : Fin d)
    (xMinus : {j : Fin d // j ≠ i} → V) (b : V) : ℝ :=
  q (insertCoord i xMinus b) / looMarginal q i xMinus

/-- Definitional unfolding of `looCondProb`. -/
lemma looCondProb_def [Fintype V] (q : (Fin d → V) → ℝ) (i : Fin d)
    (xMinus : {j : Fin d // j ≠ i} → V) (b : V) :
    looCondProb q i xMinus b = q (insertCoord i xMinus b) / looMarginal q i xMinus := rfl

/-- The leave-one-out conditional probabilities $\Pr(X_t^i = b \mid X_t^{-i} = x^{-i})$ sum to $1$
over $b \in \mathcal{V}$ whenever $\Pr(X_t^{-i} = x^{-i}) \neq 0$. -/
theorem sum_looCondProb [Fintype V] {q : (Fin d → V) → ℝ} {i : Fin d}
    {xMinus : {j : Fin d // j ≠ i} → V} (hm : looMarginal q i xMinus ≠ 0) :
    ∑ b : V, looCondProb q i xMinus b = 1 := by
  simp only [looCondProb, ← sum_div]
  exact div_self hm

/-- **Leave-one-out score representation**:
$s_t(x \odot_i b, x) = \frac{\Pr(X_t^i = b \mid X_t^{-i} = x^{-i})}
{\Pr(X_t^i = x^i \mid X_t^{-i} = x^{-i})}$ whenever $\Pr(X_t^{-i} = x^{-i}) \neq 0$. -/
theorem concreteScore_updateCoord_eq_div_looCondProb [Fintype V] {q : (Fin d → V) → ℝ}
    (x : Fin d → V) (i : Fin d) (b : V) (hm : looMarginal q i (eraseCoord x i) ≠ 0) :
    concreteScore q (updateCoord x i b) x =
      looCondProb q i (eraseCoord x i) b / looCondProb q i (eraseCoord x i) (x i) := by
  rw [concreteScore, looCondProb, looCondProb, insertCoord_eraseCoord,
    insertCoord_eraseCoord_self, div_div_div_cancel_right₀ hm]

/-- **Bijection identity 1 (`setting.tex`, line 108)**:
$\sum_{b \neq x^i} s_t(x \odot_i b, x) = \frac{1}{\Pr(X_t^i = x^i \mid X_t^{-i} = x^{-i})} - 1$. -/
theorem sum_ne_concreteScore_updateCoord [Fintype V] [DecidableEq V] {q : (Fin d → V) → ℝ}
    (x : Fin d → V) (i : Fin d) (hx : q x ≠ 0) :
    ∑ b ∈ univ.erase (x i), concreteScore q (updateCoord x i b) x =
      (looCondProb q i (eraseCoord x i) (x i))⁻¹ - 1 := by
  have hsum : q x + ∑ b ∈ univ.erase (x i), q (updateCoord x i b) =
      looMarginal q i (eraseCoord x i) := by
    rw [looMarginal]
    simp_rw [insertCoord_eraseCoord]
    have h1 := add_sum_erase univ (fun b : V ↦ q (updateCoord x i b)) (mem_univ (x i))
    rwa [updateCoord_self] at h1
  simp only [concreteScore, looCondProb, insertCoord_eraseCoord_self, ← sum_div, inv_div]
  rw [← hsum, add_div, div_self hx, add_sub_cancel_left]

/-- **Bijection identity 2 (`setting.tex`, line 112)**:
$\Pr(X_t^i = b \mid X_t^{-i} = x^{-i}) = \frac{s_t(x \odot_i b, x)}{\sum_{c \in \mathcal{V}}
s_t(x \odot_i c, x)}$. -/
theorem looCondProb_eq_concreteScore_div_sum [Fintype V] {q : (Fin d → V) → ℝ}
    (x : Fin d → V) (i : Fin d) (b : V) (hx : q x ≠ 0) :
    looCondProb q i (eraseCoord x i) b =
      concreteScore q (updateCoord x i b) x /
        ∑ c : V, concreteScore q (updateCoord x i c) x := by
  simp only [concreteScore, looCondProb, insertCoord_eraseCoord, ← sum_div, looMarginal]
  rw [div_div_div_cancel_right₀ hx]

end ScoreAndLOO

end Papers.arxiv_2608_23554
