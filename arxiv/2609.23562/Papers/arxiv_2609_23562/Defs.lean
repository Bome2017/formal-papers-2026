module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhenlu Wang, "Refined sum formulas for
   finite multiple zeta values of level two", arXiv:2609.23562,
   https://arxiv.org/abs/2609.23562. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.MultipleZeta.KanekoZagierRing
public import PaperLib.NumberTheory.MultipleZeta.FiniteMultipleZeta
public import PaperLib.RingTheory.MvPowerSeries.ExpLog
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.RingTheory.PowerSeries.Basic

import Mathlib.Tactic.Ring

/-!
# Core Definitions and Generating Series for Level-Two Finite Multiple Zeta Sum Formulas

This module defines the index combinatorics, level-two finite multiple zeta sums, recursive and
closed-form rational parity coefficients, two-variable Newton power sums, and formal generating
series for Zhenlu Wang's *"Refined sum formulas for finite multiple zeta values of level two"*
(`arXiv:2609.23562`).

## Main declarations

- `indexWeight`, `indexHeight`, `weightIndexSet`, `heightIndexSet`, `parityIndexSet`: weight,
  height, and finite index sets (in `Papers.arxiv_2609_23562`).
- `paritySum`, `parityCoeffRec`, `parityCoeffClosed`: positional parity-restricted sums
  $P_{k,r}^{(i)}$ and recursive/closed rational coefficients $C_{k,r,i}$.
- `heightSum`, `heightSumPrime`, `heightSumRat`, `fixedWeightDepthSum`, `maxHeightSum`: fixed
  weight/depth/height sums $S(k,r,h)$, their primewise/rational truncations, $S(k,r)$, and
  maximal-height sums $M(k,r)$.
- `twoVarPowerSum`: universal two-variable Newton power sums $p_n(e_1, e_2)$.
- `ozPolyTerm`, `ozSeries`, `ozSeriesPrime`, `ozSeriesRat`, `ozLogExponent`,
  `fixedWeightDepthSeries`, `fixedWeightDepthLogExponent`, `heightZeroSeries`,
  `heightZeroLogExponent`, `maxHeightPolyTerm`, `maxHeightSeries`, `maxHeightLogExponent`: formal
  generating series and logarithm exponents.

## Source correspondence

Corresponds to `Sum_FMZVLevTwo.tex` (`arXiv:2609.23562`):
Section 1,
Section `\label{sec:parity-sum}`, and Section `\label{sec:oz-sum}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_23562

open MultipleZeta

/-! ### 1. Weight, Height, and Index Sets -/

section IndexSets

/-- The weight $\mathrm{wt}(k) = \sum_{j=0}^{r-1} k_j$ of a depth-$r$ multi-index. -/
def indexWeight {r : ℕ} (k : Fin r → ℕ) : ℕ := ∑ j : Fin r, k j

lemma indexWeight_def {r : ℕ} (k : Fin r → ℕ) : indexWeight k = ∑ j : Fin r, k j := (rfl)

/-- The height $\mathrm{ht}(k) = \#\{j \in \mathrm{Fin}\, r \mid k_j \ge 2\}$ of a multi-index. -/
def indexHeight {r : ℕ} (k : Fin r → ℕ) : ℕ := (Finset.univ.filter fun j : Fin r ↦ 2 ≤ k j).card

lemma indexHeight_def {r : ℕ} (k : Fin r → ℕ) :
    indexHeight k = (Finset.univ.filter fun j : Fin r ↦ 2 ≤ k j).card := (rfl)

/-- The height of a depth-$r$ multi-index never exceeds its depth $r$. -/
theorem indexHeight_le_depth {r : ℕ} (k : Fin r → ℕ) : indexHeight k ≤ r :=
  (Finset.card_filter_le _ _).trans_eq (Finset.card_fin r)

/-- A multi-index has height $0$ if and only if every component is at most $1$. -/
theorem indexHeight_eq_zero_iff {r : ℕ} {k : Fin r → ℕ} :
    indexHeight k = 0 ↔ ∀ j : Fin r, k j ≤ 1 := by
  rw [indexHeight_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact forall_congr' fun j ↦ by simp only [Finset.mem_univ, forall_const, not_le]; omega

/-- A multi-index of depth $r$ has height $r$ if and only if every component is at least $2$. -/
theorem indexHeight_eq_depth_iff {r : ℕ} {k : Fin r → ℕ} :
    indexHeight k = r ↔ ∀ j : Fin r, 2 ≤ k j := by
  rw [indexHeight_def]
  simpa only [Finset.card_fin, Finset.mem_univ, forall_const] using
    (Finset.card_filter_eq_iff (s := (Finset.univ : Finset (Fin r))) (p := fun j ↦ 2 ≤ k j))

/-- A multi-index has height $1$ if and only if there is a unique coordinate at least $2$. -/
theorem indexHeight_eq_one_iff {r : ℕ} {k : Fin r → ℕ} :
    indexHeight k = 1 ↔ ∃! j : Fin r, 2 ≤ k j := by
  rw [indexHeight_def, Finset.card_eq_one]
  refine exists_congr fun j ↦ ?_
  rw [Finset.ext_iff]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  exact ⟨fun h ↦ ⟨(h j).mpr rfl, fun i hi ↦ (h i).mp hi⟩,
    fun ⟨hj, hu⟩ i ↦ ⟨fun hi ↦ hu i hi, fun hi ↦ hi ▸ hj⟩⟩

/-- Finite set of positive-integer multi-indices of weight $k$ and depth $r$. -/
def weightIndexSet (k r : ℕ) : Finset (Fin r → ℕ) :=
  (Fintype.piFinset fun _ : Fin r ↦ Finset.Icc 1 k).filter fun v ↦ indexWeight v = k

lemma weightIndexSet_def (k r : ℕ) :
    weightIndexSet k r =
      (Fintype.piFinset fun _ : Fin r ↦ Finset.Icc 1 k).filter fun v ↦ indexWeight v = k := (rfl)

@[simp] theorem mem_weightIndexSet_iff {k r : ℕ} {v : Fin r → ℕ} :
    v ∈ weightIndexSet k r ↔ (∀ j : Fin r, 1 ≤ v j) ∧ ∑ j : Fin r, v j = k := by
  rw [weightIndexSet_def, Finset.mem_filter, Fintype.mem_piFinset, indexWeight_def]
  refine ⟨fun ⟨hm, hs⟩ ↦ ⟨fun j ↦ (Finset.mem_Icc.mp (hm j)).1, hs⟩,
    fun ⟨hg, hs⟩ ↦ ⟨fun j ↦ Finset.mem_Icc.mpr ⟨hg j, ?_⟩, hs⟩⟩
  rw [← hs]
  exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)

/-- When $k < r$, there are no positive-integer indices of weight $k$ and depth $r$. -/
theorem weightIndexSet_eq_empty_of_lt {k r : ℕ} (h : k < r) : weightIndexSet k r = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro v hv
  rcases mem_weightIndexSet_iff.mp hv with ⟨hge, hsum⟩
  have hle := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hge j
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one,
    hsum] at hle
  omega

/-- Finite set $I(k, r, h)$ of positive-integer indices of weight $k$, depth $r$, and height $h$. -/
def heightIndexSet (k r h : ℕ) : Finset (Fin r → ℕ) :=
  (weightIndexSet k r).filter fun v ↦ indexHeight v = h

lemma heightIndexSet_def (k r h : ℕ) :
    heightIndexSet k r h = (weightIndexSet k r).filter fun v ↦ indexHeight v = h := (rfl)

@[simp] theorem mem_heightIndexSet_iff {k r h : ℕ} {v : Fin r → ℕ} :
    v ∈ heightIndexSet k r h ↔
      (∀ j : Fin r, 1 ≤ v j) ∧ (∑ j : Fin r, v j = k) ∧ indexHeight v = h := by
  rw [heightIndexSet_def, Finset.mem_filter, mem_weightIndexSet_iff, and_assoc]

/-- When $r < h$, `heightIndexSet k r h` is empty because height cannot exceed depth. -/
theorem heightIndexSet_eq_empty_of_gt {k r h : ℕ} (hgt : r < h) : heightIndexSet k r h = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro v hv
  have := indexHeight_le_depth v; have := (mem_heightIndexSet_iff.mp hv).2.2; omega

/-- When $k < r + h$, `heightIndexSet k r h` is empty because weight is at least $r + h$. -/
theorem heightIndexSet_eq_empty_of_lt_add {k r h : ℕ} (hlt : k < r + h) :
    heightIndexSet k r h = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro v hv
  rcases mem_heightIndexSet_iff.mp hv with ⟨hge, hsum, hht⟩
  have hle : r + h ≤ k := calc
    r + h = (∑ _ : Fin r, 1) + ∑ j : Fin r, (if 2 ≤ v j then 1 else 0) := by
      rw [← hht, indexHeight_def, Finset.card_filter]; simp
    _ = ∑ j : Fin r, (1 + if 2 ≤ v j then 1 else 0) := by rw [Finset.sum_add_distrib]
    _ ≤ ∑ j : Fin r, v j := Finset.sum_le_sum fun j _ ↦ by have := hge j; split_ifs <;> omega
    _ = k := hsum
  omega

/-- For any depth $r$, `heightIndexSet r r 0` is the singleton containing the all-ones index. -/
theorem heightIndexSet_zero_eq_singleton (r : ℕ) :
    heightIndexSet r r 0 = {fun _ : Fin r ↦ 1} := by
  ext v
  simp only [mem_heightIndexSet_iff, indexHeight_eq_zero_iff, Finset.mem_singleton]
  refine ⟨fun ⟨hg, _, hl⟩ ↦ funext fun j ↦ by have := hg j; have := hl j; omega, ?_⟩
  rintro rfl
  exact ⟨fun _ ↦ le_rfl, by simp, fun _ ↦ le_rfl⟩

/-- When $k \ne r$, there are no height-$0$ positive-integer indices of weight $k$ and depth $r$. -/
theorem heightIndexSet_zero_eq_empty_of_ne {k r : ℕ} (hne : k ≠ r) :
    heightIndexSet k r 0 = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro v hv
  rcases mem_heightIndexSet_iff.mp hv with ⟨hge, hsum, hht⟩
  rw [indexHeight_eq_zero_iff] at hht
  have hv1 : ∀ j : Fin r, v j = 1 := fun j ↦ by have := hge j; have := hht j; omega
  exact hne (by rw [← hsum]; simp [hv1])

/-- Positive-integer indices of weight $k$ and depth $r$ whose $i$-th component (1-indexed) is
odd and whose remaining components are even. -/
def parityIndexSet (k r i : ℕ) : Finset (Fin r → ℕ) :=
  (weightIndexSet k r).filter fun v ↦
    ∀ j : Fin r, if j.1 + 1 = i then Odd (v j) else Even (v j)

lemma parityIndexSet_def (k r i : ℕ) :
    parityIndexSet k r i =
      (weightIndexSet k r).filter fun v ↦
        ∀ j : Fin r, if j.1 + 1 = i then Odd (v j) else Even (v j) := (rfl)

@[simp] theorem mem_parityIndexSet_iff {k r i : ℕ} {v : Fin r → ℕ} :
    v ∈ parityIndexSet k r i ↔
      (∀ j : Fin r, 1 ≤ v j) ∧ (∑ j : Fin r, v j = k) ∧
        (∀ j : Fin r, if j.1 + 1 = i then Odd (v j) else Even (v j)) := by
  rw [parityIndexSet_def, Finset.mem_filter, mem_weightIndexSet_iff, and_assoc]

/-- For $1 \le i \le r$ and $k < 2r - 1$, `parityIndexSet k r i` is empty. -/
theorem parityIndexSet_eq_empty_of_lt {k r i : ℕ} (hi1 : 1 ≤ i) (hir : i ≤ r)
    (hk : k < 2 * r - 1) : parityIndexSet k r i = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro v hv
  rcases mem_parityIndexSet_iff.mp hv with ⟨hge, hsum, hpar⟩
  let j₀ : Fin r := ⟨i - 1, by omega⟩
  have hrest : ∀ j ∈ Finset.univ.erase j₀, 2 ≤ v j := by
    intro j hj
    have hne : j.1 + 1 ≠ i := fun heq ↦
      (Finset.mem_erase.mp hj).1 (Fin.ext (by dsimp [j₀]; omega))
    rcases (by simpa only [hne, ↓reduceIte] using hpar j : Even (v j)) with ⟨m, hm⟩
    have := hge j; omega
  have hsplit : v j₀ + ∑ j ∈ Finset.univ.erase j₀, v j = k := by
    rw [Finset.add_sum_erase Finset.univ v (Finset.mem_univ j₀), hsum]
  have hsum_ge : 2 * (r - 1) ≤ ∑ j ∈ Finset.univ.erase j₀, v j := calc
    2 * (r - 1) = ∑ _ ∈ Finset.univ.erase j₀, 2 := by
      rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_fin,
        smul_eq_mul, mul_comm]
    _ ≤ ∑ j ∈ Finset.univ.erase j₀, v j := Finset.sum_le_sum hrest
  have := hge j₀; omega

end IndexSets

/-! ### 2. Level-Two Sums and Rational Parity Coefficients -/

section LevelTwoSums

/-- Positional parity-restricted sum $P_{k,r}^{(i)} \in \mathcal{A}$ over `parityIndexSet k r i`. -/
def paritySum (k r i : ℕ) : KanekoZagierRing :=
  ∑ v ∈ parityIndexSet k r i, finiteMultipleZetaLevelTwo v

lemma paritySum_def (k r i : ℕ) :
    paritySum k r i = ∑ v ∈ parityIndexSet k r i, finiteMultipleZetaLevelTwo v := (rfl)

private def parityCoeffDown (k : ℕ) : ℕ → ℕ → ℚ
  | 0, i =>
      ((-1 : ℚ) ^ ((k + 1) / 2 - 1) / (4 : ℚ) ^ ((k + 1) / 2 - 1)) * (k.choose (2 * i - 1) : ℚ)
  | d + 1, i =>
      let r := (k + 1) / 2 - (d + 1);
      -((2 : ℚ) / ((k : ℚ) - 2 * (r : ℚ) + 1)) *
        (((r : ℚ) + 1 - (i : ℚ)) * parityCoeffDown k d i +
          (i : ℚ) * parityCoeffDown k d (i + 1))

/-- Rational coefficient $C_{k,r,i} \in \mathbb{Q}$ defined by downward recursion from
$R = (k + 1) / 2$. -/
def parityCoeffRec (k r i : ℕ) : ℚ := parityCoeffDown k ((k + 1) / 2 - r) i

/-- Terminal value of `parityCoeffRec` at maximal depth $R = (k + 1) / 2$. -/
theorem parityCoeffRec_max_depth {k i : ℕ} :
    parityCoeffRec k ((k + 1) / 2) i =
      ((-1 : ℚ) ^ ((k + 1) / 2 - 1) / (4 : ℚ) ^ ((k + 1) / 2 - 1)) *
        (k.choose (2 * i - 1) : ℚ) := by
  simp [parityCoeffRec, parityCoeffDown]

/-- Downward recurrence step for `parityCoeffRec` at depth $r < (k + 1) / 2$. -/
theorem parityCoeffRec_step {k r i : ℕ} (hr : r < (k + 1) / 2) :
    parityCoeffRec k r i =
      -((2 : ℚ) / ((k : ℚ) - 2 * (r : ℚ) + 1)) *
        (((r : ℚ) + 1 - (i : ℚ)) * parityCoeffRec k (r + 1) i +
          (i : ℚ) * parityCoeffRec k (r + 1) (i + 1)) := by
  have hd : (k + 1) / 2 - r = ((k + 1) / 2 - (r + 1)) + 1 := by omega
  have hr_eq : (k + 1) / 2 - (((k + 1) / 2 - (r + 1)) + 1) = r := by omega
  unfold parityCoeffRec
  rw [hd]; dsimp only [parityCoeffDown]; rw [hr_eq]

/-- Closed-form rational coefficient
$\frac{(-1)^{r-1}}{4^{r-1}} \binom{k-r}{r-1} \binom{r-1}{i-1}
  \prod_{j=0}^{\min(i, r-i)-1} \frac{k - 2j}{k - 2r + 2 + 2j}$. -/
def parityCoeffClosed (k r i : ℕ) : ℚ :=
  ((-1 : ℚ) ^ (r - 1) / (4 : ℚ) ^ (r - 1)) *
    ((k - r).choose (r - 1) : ℚ) * ((r - 1).choose (i - 1) : ℚ) *
    ∏ j ∈ Finset.range (min i (r - i)),
      ((k : ℚ) - 2 * (j : ℚ)) / ((k : ℚ) - 2 * (r : ℚ) + 2 + 2 * (j : ℚ))

lemma parityCoeffClosed_def (k r i : ℕ) :
    parityCoeffClosed k r i =
      ((-1 : ℚ) ^ (r - 1) / (4 : ℚ) ^ (r - 1)) *
        ((k - r).choose (r - 1) : ℚ) * ((r - 1).choose (i - 1) : ℚ) *
        ∏ j ∈ Finset.range (min i (r - i)),
          ((k : ℚ) - 2 * (j : ℚ)) / ((k : ℚ) - 2 * (r : ℚ) + 2 + 2 * (j : ℚ)) := (rfl)

/-- Sum $S(k, r, h) \in \mathcal{A}$ of level-two FMZVs of weight $k$, depth $r$, height $h$. -/
def heightSum (k r h : ℕ) : KanekoZagierRing :=
  ∑ v ∈ heightIndexSet k r h, finiteMultipleZetaLevelTwo v
lemma heightSum_def (k r h : ℕ) :
    heightSum k r h = ∑ v ∈ heightIndexSet k r h, finiteMultipleZetaLevelTwo v := (rfl)

/-- At height $0$ and $k = r$, `heightSum r r 0` equals $\zeta_{\mathcal{A}}^{(2)}(\{1\}^r)$. -/
theorem heightSum_zero_self (r : ℕ) :
    heightSum r r 0 = finiteMultipleZetaLevelTwo (fun _ : Fin r ↦ 1) := by
  rw [heightSum_def, heightIndexSet_zero_eq_singleton, Finset.sum_singleton]

/-- At height $0$, `heightSum k r 0` vanishes whenever $k \ne r$. -/
theorem heightSum_zero_of_ne {k r : ℕ} (hne : k ≠ r) : heightSum k r 0 = 0 := by
  rw [heightSum_def, heightIndexSet_zero_eq_empty_of_ne hne, Finset.sum_empty]

/-- Primewise sum $S_p(k, r, h) \in \mathbb{Z}/p\mathbb{Z}$ over `heightIndexSet k r h`. -/
def heightSumPrime (p : ℕ) [Fact p.Prime] (k r h : ℕ) : ZMod p :=
  ∑ v ∈ heightIndexSet k r h, truncatedMultipleHarmonicSum (ZMod p) ((p - 1) / 2) v
lemma heightSumPrime_def (p : ℕ) [Fact p.Prime] (k r h : ℕ) :
    heightSumPrime p k r h =
      ∑ v ∈ heightIndexSet k r h, truncatedMultipleHarmonicSum (ZMod p) ((p - 1) / 2) v := (rfl)

/-- The primewise family $(S_p(k, r, h))_p$ represents $S(k, r, h)$ in $\mathcal{A}$. -/
theorem mkKanekoZagier_heightSumPrime (k r h : ℕ) :
    mkKanekoZagier (fun p ↦ let : Fact p.1.Prime := ⟨p.2⟩; heightSumPrime p.1 k r h) =
      heightSum k r h := by
  have hfun :
      (fun p : Nat.Primes ↦ let : Fact p.1.Prime := ⟨p.2⟩; heightSumPrime p.1 k r h) =
        ∑ v ∈ heightIndexSet k r h, fun p : Nat.Primes ↦
          let : Fact p.1.Prime := ⟨p.2⟩
          truncatedMultipleHarmonicSum (ZMod p.1) ((p.1 - 1) / 2) v := by
    ext p; simp only [heightSumPrime_def, Finset.sum_apply]
  rw [hfun, map_sum, heightSum_def]
  exact Finset.sum_congr rfl fun v _ ↦ (finiteMultipleZetaLevelTwo_def v).symm

/-- Rational truncated sum $\sum_{v \in I(k,r,h)} H_N^{(\mathbb{Q})}(v) \in \mathbb{Q}$. -/
def heightSumRat (N : ℕ) (k r h : ℕ) : ℚ :=
  ∑ v ∈ heightIndexSet k r h, truncatedMultipleHarmonicSum ℚ N v
lemma heightSumRat_def (N : ℕ) (k r h : ℕ) :
    heightSumRat N k r h = ∑ v ∈ heightIndexSet k r h, truncatedMultipleHarmonicSum ℚ N v := (rfl)

/-- Sum $S(k, r) \in \mathcal{A}$ of level-two FMZVs of fixed weight $k$ and depth $r$. -/
def fixedWeightDepthSum (k r : ℕ) : KanekoZagierRing :=
  ∑ v ∈ weightIndexSet k r, finiteMultipleZetaLevelTwo v
lemma fixedWeightDepthSum_def (k r : ℕ) :
    fixedWeightDepthSum k r = ∑ v ∈ weightIndexSet k r, finiteMultipleZetaLevelTwo v := (rfl)

/-- Summing $S(k, r, h)$ over all heights $0 \le h \le r$ recovers $S(k, r)$. -/
theorem sum_heightSum_eq_fixedWeightDepthSum (k r : ℕ) :
    ∑ h ∈ Finset.range (r + 1), heightSum k r h = fixedWeightDepthSum k r := by
  simp only [heightSum_def, heightIndexSet_def, fixedWeightDepthSum_def]
  exact Finset.sum_fiberwise_of_maps_to
    (fun v _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (indexHeight_le_depth v))) _

/-- Maximal-height sum $M(k, r) = S(k, r, r) \in \mathcal{A}$. -/
def maxHeightSum (k r : ℕ) : KanekoZagierRing := heightSum k r r
lemma maxHeightSum_def (k r : ℕ) : maxHeightSum k r = heightSum k r r := (rfl)

/-- Explicit index-sum formula for `maxHeightSum k r` over indices with every entry at least $2$. -/
theorem maxHeightSum_eq_sum (k r : ℕ) :
    maxHeightSum k r =
      ∑ v ∈ (weightIndexSet k r).filter (fun v ↦ ∀ j : Fin r, 2 ≤ v j),
        finiteMultipleZetaLevelTwo v := by
  rw [maxHeightSum_def, heightSum_def, heightIndexSet_def]
  exact Finset.sum_congr (Finset.filter_congr fun _ _ ↦ indexHeight_eq_depth_iff) fun _ _ ↦ rfl

/-- When $k < 2r$, the maximal-height sum `maxHeightSum k r` vanishes. -/
theorem maxHeightSum_eq_zero_of_lt {k r : ℕ} (h : k < 2 * r) : maxHeightSum k r = 0 := by
  rw [maxHeightSum_def, heightSum_def, heightIndexSet_eq_empty_of_lt_add (by omega),
    Finset.sum_empty]

end LevelTwoSums

/-! ### 3. Two-Variable Newton Power Sums -/

section NewtonPowerSums

/-- Universal two-variable Newton power sums $p_n(e_1, e_2)$ over any commutative ring $R$,
defined by $p_0 = 2$, $p_1 = e_1$, and $p_{n+2} = e_1 p_{n+1} - e_2 p_n$. -/
def twoVarPowerSum {R : Type*} [CommRing R] (e₁ e₂ : R) : ℕ → R
  | 0 => 2
  | 1 => e₁
  | n + 2 => e₁ * twoVarPowerSum e₁ e₂ (n + 1) - e₂ * twoVarPowerSum e₁ e₂ n

@[simp] theorem twoVarPowerSum_zero {R : Type*} [CommRing R] (e₁ e₂ : R) :
    twoVarPowerSum e₁ e₂ 0 = 2 := (rfl)

@[simp] theorem twoVarPowerSum_one {R : Type*} [CommRing R] (e₁ e₂ : R) :
    twoVarPowerSum e₁ e₂ 1 = e₁ := (rfl)

/-- Two-term recurrence $p_{n+2}(e_1, e_2) = e_1 p_{n+1}(e_1, e_2) - e_2 p_n(e_1, e_2)$. -/
theorem twoVarPowerSum_add_two {R : Type*} [CommRing R] (e₁ e₂ : R) (n : ℕ) :
    twoVarPowerSum e₁ e₂ (n + 2) =
      e₁ * twoVarPowerSum e₁ e₂ (n + 1) - e₂ * twoVarPowerSum e₁ e₂ n := (rfl)

/-- Every ring homomorphism commutes with `twoVarPowerSum`. -/
theorem map_twoVarPowerSum {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (e₁ e₂ : R) (n : ℕ) :
    φ (twoVarPowerSum e₁ e₂ n) = twoVarPowerSum (φ e₁) (φ e₂) n := by
  suffices h : ∀ m : ℕ,
      φ (twoVarPowerSum e₁ e₂ m) = twoVarPowerSum (φ e₁) (φ e₂) m ∧
        φ (twoVarPowerSum e₁ e₂ (m + 1)) = twoVarPowerSum (φ e₁) (φ e₂) (m + 1) from (h n).1
  intro m; induction m with
  | zero => exact ⟨by rw [twoVarPowerSum_zero, twoVarPowerSum_zero, map_ofNat], rfl⟩
  | succ m ih =>
    exact ⟨ih.2, by
      rw [twoVarPowerSum_add_two, twoVarPowerSum_add_two, map_sub, map_mul, map_mul, ih.1, ih.2]⟩

/-- Newton's identity: $p_n(\alpha + \beta, \alpha\beta) = \alpha^n + \beta^n$ in any commutative
ring. -/
theorem twoVarPowerSum_eq_pow_add_pow {R : Type*} [CommRing R] (α β : R) (n : ℕ) :
    twoVarPowerSum (α + β) (α * β) n = α ^ n + β ^ n := by
  suffices h : ∀ m : ℕ,
      twoVarPowerSum (α + β) (α * β) m = α ^ m + β ^ m ∧
        twoVarPowerSum (α + β) (α * β) (m + 1) = α ^ (m + 1) + β ^ (m + 1) from (h n).1
  intro m; induction m with
  | zero =>
    exact ⟨by rw [twoVarPowerSum_zero, pow_zero, pow_zero, one_add_one_eq_two],
      by rw [twoVarPowerSum_one, pow_one, pow_one]⟩
  | succ m ih => exact ⟨ih.2, by rw [twoVarPowerSum_add_two, ih.1, ih.2]; ring⟩

/-- Degenerate specialization $e_2 = 0$: for $n \ge 1$, $p_n(e_1, 0) = e_1^n$. -/
theorem twoVarPowerSum_zero_right {R : Type*} [CommRing R] (e₁ : R) {n : ℕ} (hn : 1 ≤ n) :
    twoVarPowerSum e₁ 0 n = e₁ ^ n := by
  have h := twoVarPowerSum_eq_pow_add_pow e₁ 0 n
  rwa [add_zero, mul_zero, zero_pow (by omega), add_zero] at h

/-- Specialization at $(\alpha, \beta) = (x, -y)$: $p_n(x - y, -xy) = x^n + (-y)^n$. -/
theorem twoVarPowerSum_add_neg_mul {R : Type*} [CommRing R] (x y : R) (n : ℕ) :
    twoVarPowerSum (x - y) (-(x * y)) n = x ^ n + (-y) ^ n := by
  simpa only [sub_eq_add_neg, mul_neg] using twoVarPowerSum_eq_pow_add_pow x (-y) n

end NewtonPowerSums

/-! ### 4. Formal Generating Series and Coefficient APIs -/

section GeneratingSeries

open MvPowerSeries (X C coeff constantCoeff)

noncomputable section

private lemma coeff_X_eq_zero_of_homog {σ R : Type*} [CommRing R] (deg : (σ →₀ ℕ) →+ ℕ) (i : σ)
    {w : ℕ} (hi : deg (Finsupp.single i 1) = w) {d : σ →₀ ℕ} (hd : deg d ≠ w) :
    coeff d (X i : MvPowerSeries σ R) = 0 := by
  classical
  rw [MvPowerSeries.coeff_X, ite_eq_right]
  exact fun heq ↦ hd (heq ▸ hi)

private lemma coeff_mul_eq_zero_of_homog {σ R : Type*} [CommRing R] (deg : (σ →₀ ℕ) →+ ℕ)
    {f g : MvPowerSeries σ R} {a b : ℕ}
    (hf : ∀ d, deg d ≠ a → coeff d f = 0) (hg : ∀ d, deg d ≠ b → coeff d g = 0)
    {d : σ →₀ ℕ} (hd : deg d ≠ a + b) : coeff d (f * g) = 0 := by
  classical
  rw [MvPowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  rw [Finset.mem_antidiagonal] at hp
  by_cases h1 : deg p.1 = a
  · rw [hg p.2 (fun h2 ↦ hd (by rw [← hp, map_add, h1, h2])), mul_zero]
  · rw [hf p.1 h1, zero_mul]

private lemma coeff_twoVarPowerSum_eq_zero_of_homog {σ R : Type*} [CommRing R]
    (deg : (σ →₀ ℕ) →+ ℕ) {e₁ e₂ : MvPowerSeries σ R}
    (he₁ : ∀ d, deg d ≠ 1 → coeff d e₁ = 0) (he₂ : ∀ d, deg d ≠ 2 → coeff d e₂ = 0) :
    ∀ n : ℕ, ∀ d : σ →₀ ℕ, deg d ≠ n → coeff d (twoVarPowerSum e₁ e₂ n) = 0 := by
  have hpair : ∀ m : ℕ,
      (∀ d, deg d ≠ m → coeff d (twoVarPowerSum e₁ e₂ m) = 0) ∧
      (∀ d, deg d ≠ m + 1 → coeff d (twoVarPowerSum e₁ e₂ (m + 1)) = 0) := fun m ↦ by
    induction m with
    | zero =>
      refine ⟨fun d hd ↦ ?_, he₁⟩
      rw [twoVarPowerSum_zero, ← map_ofNat C 2,
        MvPowerSeries.coeff_C_of_ne_zero (fun h0 ↦ hd (by rw [h0, map_zero]))]
    | succ m ih =>
      exact ⟨ih.2, fun d hd ↦ by
        rw [twoVarPowerSum_add_two, map_sub,
          coeff_mul_eq_zero_of_homog deg he₁ ih.2 (by omega),
          coeff_mul_eq_zero_of_homog deg he₂ ih.1 (by omega), sub_zero]⟩
  exact fun n ↦ (hpair n).1

private lemma coeff_pow_eq_zero_of_homog {σ R : Type*} [CommRing R] (deg : (σ →₀ ℕ) →+ ℕ)
    {f : MvPowerSeries σ R} (hf : ∀ d, deg d ≠ 1 → coeff d f = 0) :
    ∀ n : ℕ, ∀ d : σ →₀ ℕ, deg d ≠ n → coeff d (f ^ n) = 0 := fun n ↦ by
  induction n with
  | zero =>
    intro d hd; classical
    rw [pow_zero, MvPowerSeries.coeff_one, ite_eq_right (fun h0 ↦ hd (by rw [h0, map_zero]))]
  | succ n ih => exact fun d hd ↦ by rw [pow_succ]; exact coeff_mul_eq_zero_of_homog deg ih hf hd

private lemma coeff_homog_sum_eq_single {σ R : Type*} [CommRing R] (c : ℕ → R)
    (p : ℕ → MvPowerSeries σ R) {d : σ →₀ ℕ} {k M : ℕ} (hkM : k ≤ M)
    (hp : ∀ n, k ≠ n → coeff d (p n) = 0) :
    (if k = 0 then 0 else c k * coeff d (p k)) =
      coeff d (∑ n ∈ Finset.Icc 1 M, C (c n) * p n) := by
  rw [map_sum]
  split_ifs with h0
  · exact (Finset.sum_eq_zero fun n hn ↦ by
      have := (Finset.mem_Icc.mp hn).1
      rw [MvPowerSeries.coeff_C_mul, hp n (by omega), mul_zero]).symm
  · rw [Finset.sum_eq_single k]
    · rw [MvPowerSeries.coeff_C_mul]
    · intro n _ hne; rw [MvPowerSeries.coeff_C_mul, hp n hne.symm, mul_zero]
    · intro hnot; exact absurd (Finset.mem_Icc.mpr ⟨by omega, hkM⟩) hnot

private def ozDeg : (Fin 3 →₀ ℕ) →+ ℕ :=
  ⟨⟨fun d ↦ d 0 + d 1, by simp⟩, fun _ _ ↦ by simp only [Finsupp.add_apply]; omega⟩

private def fwdDeg : (Fin 2 →₀ ℕ) →+ ℕ :=
  ⟨⟨fun d ↦ d 0 + d 1, by simp⟩, fun _ _ ↦ by simp only [Finsupp.add_apply]; omega⟩

private def maxHeightDeg : (Fin 2 →₀ ℕ) →+ ℕ :=
  ⟨⟨fun d ↦ d 0 + 2 * d 1, by simp⟩, fun _ _ ↦ by simp only [Finsupp.add_apply]; omega⟩

/-- The $n$-th polynomial summand $x^n - \alpha^n - \beta^n \in R[[x, y, u]]$ with
$\alpha + \beta = x - y$ and $\alpha\beta = -xy(1 - u)$. -/
def ozPolyTerm {R : Type*} [CommRing R] (n : ℕ) : MvPowerSeries (Fin 3) R :=
  (X 0) ^ n - twoVarPowerSum (X 0 - X 1) (-(X 0 * X 1 * (1 - X 2))) n

lemma ozPolyTerm_def {R : Type*} [CommRing R] (n : ℕ) :
    ozPolyTerm (R := R) n =
      (X 0) ^ n - twoVarPowerSum (X 0 - X 1) (-(X 0 * X 1 * (1 - X 2))) n := (rfl)

/-- Applying a coefficient ring homomorphism commutes with `ozPolyTerm`. -/
theorem map_ozPolyTerm {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (n : ℕ) :
    MvPowerSeries.map φ (ozPolyTerm (R := R) n) = ozPolyTerm (R := S) n := by
  simp only [ozPolyTerm_def, map_sub, map_pow, MvPowerSeries.map_X, map_twoVarPowerSum, map_neg,
    map_mul, map_one]

/-- Homogeneity of `ozPolyTerm n` in $(x, y)$: every monomial with $d(0) + d(1) \ne n$ vanishes. -/
theorem coeff_ozPolyTerm_eq_zero_of_ne {R : Type*} [CommRing R] {n : ℕ} {d : Fin 3 →₀ ℕ}
    (h : d 0 + d 1 ≠ n) : coeff d (ozPolyTerm (R := R) n) = 0 := by
  have hX0 : ∀ m, ozDeg m ≠ 1 → coeff m (X 0 : MvPowerSeries (Fin 3) R) = 0 :=
    fun _ ↦ coeff_X_eq_zero_of_homog ozDeg 0 (by simp [ozDeg])
  have hX1 : ∀ m, ozDeg m ≠ 1 → coeff m (X 1 : MvPowerSeries (Fin 3) R) = 0 :=
    fun _ ↦ coeff_X_eq_zero_of_homog ozDeg 1 (by simp [ozDeg])
  have h1mX2 : ∀ m, ozDeg m ≠ 0 → coeff m (1 - X 2 : MvPowerSeries (Fin 3) R) = 0 := fun m hm ↦ by
    rw [map_sub, MvPowerSeries.coeff_one, ite_eq_right (fun h0 ↦ hm (by rw [h0, map_zero])),
      coeff_X_eq_zero_of_homog ozDeg 2 (by simp [ozDeg]) hm, sub_zero]
  have he₁ : ∀ m, ozDeg m ≠ 1 → coeff m (X 0 - X 1 : MvPowerSeries (Fin 3) R) = 0 := fun m hm ↦ by
    rw [map_sub, hX0 m hm, hX1 m hm, sub_zero]
  have he₂ : ∀ m, ozDeg m ≠ 2 →
      coeff m (-(X 0 * X 1 * (1 - X 2)) : MvPowerSeries (Fin 3) R) = 0 := fun m hm ↦ by
    rw [map_neg, neg_eq_zero]
    exact coeff_mul_eq_zero_of_homog ozDeg
      (fun _ ↦ coeff_mul_eq_zero_of_homog ozDeg hX0 hX1) h1mX2 hm
  rw [ozPolyTerm_def, map_sub, coeff_pow_eq_zero_of_homog ozDeg hX0 n d h,
    coeff_twoVarPowerSum_eq_zero_of_homog ozDeg he₁ he₂ n d h, sub_zero]

/-- Ohno--Zagier generating series $F(x, y, u) \in \mathcal{A}[[x, y, u]]$. -/
def ozSeries : MvPowerSeries (Fin 3) KanekoZagierRing :=
  fun d ↦ heightSum (d 0 + d 1) (d 1) (d 2)
@[simp] theorem coeff_ozSeries (d : Fin 3 →₀ ℕ) :
    coeff d ozSeries = heightSum (d 0 + d 1) (d 1) (d 2) := (rfl)
@[simp] theorem constantCoeff_ozSeries : constantCoeff ozSeries = 1 := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_ozSeries]
  simp only [Finsupp.coe_zero, Pi.zero_apply, add_zero, heightSum_zero_self,
    finiteMultipleZetaLevelTwo_depth_zero]
/-- The zero-degree coefficient `MvPowerSeries.coeff 0 ozSeries` equals $1$. -/
theorem coeff_ozSeries_zero : coeff 0 ozSeries = 1 := constantCoeff_ozSeries

/-- Primewise Ohno--Zagier series $F_p(x, y, u) \in (\mathbb{Z}/p\mathbb{Z})[[x, y, u]]$. -/
def ozSeriesPrime (p : ℕ) [Fact p.Prime] : MvPowerSeries (Fin 3) (ZMod p) :=
  fun d ↦ heightSumPrime p (d 0 + d 1) (d 1) (d 2)
@[simp] theorem coeff_ozSeriesPrime (p : ℕ) [Fact p.Prime] (d : Fin 3 →₀ ℕ) :
    coeff d (ozSeriesPrime p) = heightSumPrime p (d 0 + d 1) (d 1) (d 2) := (rfl)
@[simp] theorem constantCoeff_ozSeriesPrime (p : ℕ) [Fact p.Prime] :
    constantCoeff (ozSeriesPrime p) = 1 := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_ozSeriesPrime]
  simp only [Finsupp.coe_zero, Pi.zero_apply, add_zero, heightSumPrime_def,
    heightIndexSet_zero_eq_singleton, Finset.sum_singleton, truncatedMultipleHarmonicSum_depth_zero]

/-- Each coefficient of `ozSeries` is represented primewise by `ozSeriesPrime`. -/
theorem coeff_ozSeries_eq_mkKanekoZagier (d : Fin 3 →₀ ℕ) :
    coeff d ozSeries =
      mkKanekoZagier (fun p ↦ let : Fact p.1.Prime := ⟨p.2⟩; coeff d (ozSeriesPrime p.1)) := by
  rw [coeff_ozSeries, ← mkKanekoZagier_heightSumPrime]; rfl

/-- Rational truncated Ohno--Zagier generating series in $\mathbb{Q}[[x, y, u]]$. -/
def ozSeriesRat (N : ℕ) : MvPowerSeries (Fin 3) ℚ := fun d ↦ heightSumRat N (d 0 + d 1) (d 1) (d 2)
@[simp] theorem coeff_ozSeriesRat (N : ℕ) (d : Fin 3 →₀ ℕ) :
    coeff d (ozSeriesRat N) = heightSumRat N (d 0 + d 1) (d 1) (d 2) := (rfl)
@[simp] theorem constantCoeff_ozSeriesRat (N : ℕ) : constantCoeff (ozSeriesRat N) = 1 := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_ozSeriesRat]
  simp only [Finsupp.coe_zero, Pi.zero_apply, add_zero, heightSumRat_def,
    heightIndexSet_zero_eq_singleton, Finset.sum_singleton, truncatedMultipleHarmonicSum_depth_zero]

/-- Formal logarithm exponent $\sum_{n \ge 1} \frac{\zeta_{\mathcal{A}}^{(2)}(n)}{n}
(x^n - \alpha^n - \beta^n) \in \mathcal{A}[[x, y, u]]$. -/
def ozLogExponent : MvPowerSeries (Fin 3) KanekoZagierRing :=
  fun d ↦
    if d 0 + d 1 = 0 then 0
    else algebraMap ℚ KanekoZagierRing ((d 0 + d 1 : ℕ) : ℚ)⁻¹ *
      finiteMultipleZetaLevelTwo ![d 0 + d 1] *
      coeff d (ozPolyTerm (R := KanekoZagierRing) (d 0 + d 1))
@[simp] theorem coeff_ozLogExponent (d : Fin 3 →₀ ℕ) :
    coeff d ozLogExponent =
      if d 0 + d 1 = 0 then 0
      else algebraMap ℚ KanekoZagierRing ((d 0 + d 1 : ℕ) : ℚ)⁻¹ *
        finiteMultipleZetaLevelTwo ![d 0 + d 1] *
        coeff d (ozPolyTerm (R := KanekoZagierRing) (d 0 + d 1)) := (rfl)
@[simp] theorem constantCoeff_ozLogExponent : constantCoeff ozLogExponent = 0 := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_ozLogExponent]; simp

/-- Finite-sum truncation for `ozLogExponent` at any cutoff $M \ge d(0) + d(1)$. -/
theorem coeff_ozLogExponent_eq_sum {d : Fin 3 →₀ ℕ} {M : ℕ} (hM : d 0 + d 1 ≤ M) :
    coeff d ozLogExponent =
      coeff d (∑ n ∈ Finset.Icc 1 M,
        C (algebraMap ℚ KanekoZagierRing (n : ℚ)⁻¹ * finiteMultipleZetaLevelTwo ![n]) *
          ozPolyTerm n) := by
  rw [coeff_ozLogExponent]
  exact coeff_homog_sum_eq_single
    (fun n ↦ algebraMap ℚ KanekoZagierRing (n : ℚ)⁻¹ * finiteMultipleZetaLevelTwo ![n])
    (ozPolyTerm (R := KanekoZagierRing)) hM (fun _ ↦ coeff_ozPolyTerm_eq_zero_of_ne)

/-- Generating series $1 + \sum_{k \ge r \ge 1} S(k, r) x^{k-r} y^r \in \mathcal{A}[[x, y]]$. -/
def fixedWeightDepthSeries : MvPowerSeries (Fin 2) KanekoZagierRing :=
  fun d ↦ fixedWeightDepthSum (d 0 + d 1) (d 1)
@[simp] theorem coeff_fixedWeightDepthSeries (d : Fin 2 →₀ ℕ) :
    coeff d fixedWeightDepthSeries = fixedWeightDepthSum (d 0 + d 1) (d 1) := (rfl)
@[simp] theorem constantCoeff_fixedWeightDepthSeries :
    constantCoeff fixedWeightDepthSeries = 1 := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_fixedWeightDepthSeries]
  simp only [Finsupp.coe_zero, Pi.zero_apply, add_zero]
  rw [← sum_heightSum_eq_fixedWeightDepthSum 0 0, zero_add, Finset.sum_range_one,
    heightSum_zero_self, finiteMultipleZetaLevelTwo_depth_zero]

/-- Formal logarithm exponent $\sum_{n \ge 1} \frac{\zeta_{\mathcal{A}}^{(2)}(n)}{n}
(x^n - (x - y)^n) \in \mathcal{A}[[x, y]]$. -/
def fixedWeightDepthLogExponent : MvPowerSeries (Fin 2) KanekoZagierRing :=
  fun d ↦
    if d 0 + d 1 = 0 then 0
    else algebraMap ℚ KanekoZagierRing ((d 0 + d 1 : ℕ) : ℚ)⁻¹ *
      finiteMultipleZetaLevelTwo ![d 0 + d 1] *
      coeff d ((X 0 : MvPowerSeries (Fin 2) KanekoZagierRing) ^ (d 0 + d 1) -
        (X 0 - X 1) ^ (d 0 + d 1))
@[simp] theorem coeff_fixedWeightDepthLogExponent (d : Fin 2 →₀ ℕ) :
    coeff d fixedWeightDepthLogExponent =
      if d 0 + d 1 = 0 then 0
      else algebraMap ℚ KanekoZagierRing ((d 0 + d 1 : ℕ) : ℚ)⁻¹ *
        finiteMultipleZetaLevelTwo ![d 0 + d 1] *
        coeff d ((X 0 : MvPowerSeries (Fin 2) KanekoZagierRing) ^ (d 0 + d 1) -
          (X 0 - X 1) ^ (d 0 + d 1)) := (rfl)
@[simp] theorem constantCoeff_fixedWeightDepthLogExponent :
    constantCoeff fixedWeightDepthLogExponent = 0 := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_fixedWeightDepthLogExponent]; simp

/-- Finite-sum truncation for `fixedWeightDepthLogExponent` at any cutoff $M \ge d(0) + d(1)$. -/
theorem coeff_fixedWeightDepthLogExponent_eq_sum {d : Fin 2 →₀ ℕ} {M : ℕ} (hM : d 0 + d 1 ≤ M) :
    coeff d fixedWeightDepthLogExponent =
      coeff d (∑ n ∈ Finset.Icc 1 M,
        C (algebraMap ℚ KanekoZagierRing (n : ℚ)⁻¹ * finiteMultipleZetaLevelTwo ![n]) *
          ((X 0 : MvPowerSeries (Fin 2) KanekoZagierRing) ^ n - (X 0 - X 1) ^ n)) := by
  have hX0 : ∀ m, fwdDeg m ≠ 1 → coeff m (X 0 : MvPowerSeries (Fin 2) KanekoZagierRing) = 0 :=
    fun _ ↦ coeff_X_eq_zero_of_homog fwdDeg 0 (by simp [fwdDeg])
  have hdiff : ∀ m, fwdDeg m ≠ 1 →
      coeff m (X 0 - X 1 : MvPowerSeries (Fin 2) KanekoZagierRing) = 0 := fun m hm ↦ by
    rw [map_sub, hX0 m hm, coeff_X_eq_zero_of_homog fwdDeg 1 (by simp [fwdDeg]) hm, sub_zero]
  rw [coeff_fixedWeightDepthLogExponent]
  refine coeff_homog_sum_eq_single
    (fun n ↦ algebraMap ℚ KanekoZagierRing (n : ℚ)⁻¹ * finiteMultipleZetaLevelTwo ![n])
    (fun n ↦ (X 0 : MvPowerSeries (Fin 2) KanekoZagierRing) ^ n - (X 0 - X 1) ^ n) hM
    fun n hn ↦ by
      rw [map_sub, coeff_pow_eq_zero_of_homog fwdDeg hX0 n d hn,
        coeff_pow_eq_zero_of_homog fwdDeg hdiff n d hn, sub_zero]

/-- Univariate generating series $\sum_{r \ge 0} \zeta_{\mathcal{A}}^{(2)}(\{1\}^r) y^r$. -/
def heightZeroSeries : PowerSeries KanekoZagierRing :=
  PowerSeries.mk fun r ↦ finiteMultipleZetaLevelTwo (fun _ : Fin r ↦ 1)
@[simp] theorem coeff_heightZeroSeries (r : ℕ) :
    PowerSeries.coeff r heightZeroSeries = finiteMultipleZetaLevelTwo (fun _ : Fin r ↦ 1) :=
  PowerSeries.coeff_mk r _
@[simp] theorem constantCoeff_heightZeroSeries :
    PowerSeries.constantCoeff heightZeroSeries = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_heightZeroSeries,
    finiteMultipleZetaLevelTwo_depth_zero]

/-- Univariate logarithm exponent
$\sum_{n \ge 1,\; n\text{ odd}} \frac{\zeta_{\mathcal{A}}^{(2)}(n)}{n} y^n$. -/
def heightZeroLogExponent : PowerSeries KanekoZagierRing :=
  PowerSeries.mk fun n ↦
    if Odd n then algebraMap ℚ KanekoZagierRing (n : ℚ)⁻¹ * finiteMultipleZetaLevelTwo ![n] else 0
@[simp] theorem coeff_heightZeroLogExponent (n : ℕ) :
    PowerSeries.coeff n heightZeroLogExponent =
      if Odd n then algebraMap ℚ KanekoZagierRing (n : ℚ)⁻¹ * finiteMultipleZetaLevelTwo ![n]
      else 0 := PowerSeries.coeff_mk n _
@[simp] theorem constantCoeff_heightZeroLogExponent :
    PowerSeries.constantCoeff heightZeroLogExponent = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_heightZeroLogExponent]; simp

/-- The $n$-th polynomial summand $x^n - \gamma^n - \delta^n \in R[[x, y]]$ with
$\gamma + \delta = x$ and $\gamma\delta = y$. -/
def maxHeightPolyTerm {R : Type*} [CommRing R] (n : ℕ) : MvPowerSeries (Fin 2) R :=
  (X 0) ^ n - twoVarPowerSum (X 0) (X 1) n
lemma maxHeightPolyTerm_def {R : Type*} [CommRing R] (n : ℕ) :
    maxHeightPolyTerm (R := R) n = (X 0) ^ n - twoVarPowerSum (X 0) (X 1) n := (rfl)

/-- Applying a coefficient ring homomorphism commutes with `maxHeightPolyTerm`. -/
theorem map_maxHeightPolyTerm {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (n : ℕ) :
    MvPowerSeries.map φ (maxHeightPolyTerm (R := R) n) = maxHeightPolyTerm (R := S) n := by
  simp only [maxHeightPolyTerm_def, map_sub, map_pow, MvPowerSeries.map_X, map_twoVarPowerSum]

/-- Weighted homogeneity of `maxHeightPolyTerm n`: every monomial with $d(0) + 2 d(1) \ne n$
vanishes. -/
theorem coeff_maxHeightPolyTerm_eq_zero_of_ne {R : Type*} [CommRing R] {n : ℕ} {d : Fin 2 →₀ ℕ}
    (h : d 0 + 2 * d 1 ≠ n) : coeff d (maxHeightPolyTerm (R := R) n) = 0 := by
  have hX0 : ∀ m, maxHeightDeg m ≠ 1 → coeff m (X 0 : MvPowerSeries (Fin 2) R) = 0 :=
    fun _ ↦ coeff_X_eq_zero_of_homog maxHeightDeg 0 (by simp [maxHeightDeg])
  have hX1 : ∀ m, maxHeightDeg m ≠ 2 → coeff m (X 1 : MvPowerSeries (Fin 2) R) = 0 :=
    fun _ ↦ coeff_X_eq_zero_of_homog maxHeightDeg 1 (by simp [maxHeightDeg])
  rw [maxHeightPolyTerm_def, map_sub, coeff_pow_eq_zero_of_homog maxHeightDeg hX0 n d h,
    coeff_twoVarPowerSum_eq_zero_of_homog maxHeightDeg hX0 hX1 n d h, sub_zero]

/-- Maximal-height series $G(x, y) = 1 + \sum_{r \ge 1} \sum_{k \ge 2r} M(k, r) x^{k-2r} y^r$. -/
def maxHeightSeries : MvPowerSeries (Fin 2) KanekoZagierRing :=
  fun d ↦ maxHeightSum (d 0 + 2 * d 1) (d 1)
@[simp] theorem coeff_maxHeightSeries (d : Fin 2 →₀ ℕ) :
    coeff d maxHeightSeries = maxHeightSum (d 0 + 2 * d 1) (d 1) := (rfl)
@[simp] theorem constantCoeff_maxHeightSeries : constantCoeff maxHeightSeries = 1 := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_maxHeightSeries]
  simp only [Finsupp.coe_zero, Pi.zero_apply, mul_zero, add_zero, maxHeightSum_def,
    heightSum_zero_self, finiteMultipleZetaLevelTwo_depth_zero]

/-- Formal logarithm exponent $\sum_{n \ge 1} \frac{\zeta_{\mathcal{A}}^{(2)}(n)}{n}
(x^n - \gamma^n - \delta^n) \in \mathcal{A}[[x, y]]$. -/
def maxHeightLogExponent : MvPowerSeries (Fin 2) KanekoZagierRing :=
  fun d ↦
    if d 0 + 2 * d 1 = 0 then 0
    else algebraMap ℚ KanekoZagierRing ((d 0 + 2 * d 1 : ℕ) : ℚ)⁻¹ *
      finiteMultipleZetaLevelTwo ![d 0 + 2 * d 1] *
      coeff d (maxHeightPolyTerm (R := KanekoZagierRing) (d 0 + 2 * d 1))
@[simp] theorem coeff_maxHeightLogExponent (d : Fin 2 →₀ ℕ) :
    coeff d maxHeightLogExponent =
      if d 0 + 2 * d 1 = 0 then 0
      else algebraMap ℚ KanekoZagierRing ((d 0 + 2 * d 1 : ℕ) : ℚ)⁻¹ *
        finiteMultipleZetaLevelTwo ![d 0 + 2 * d 1] *
        coeff d (maxHeightPolyTerm (R := KanekoZagierRing) (d 0 + 2 * d 1)) := (rfl)
@[simp] theorem constantCoeff_maxHeightLogExponent : constantCoeff maxHeightLogExponent = 0 := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_maxHeightLogExponent]; simp

/-- Finite-sum truncation for `maxHeightLogExponent` at any cutoff $M \ge d(0) + 2 d(1)$. -/
theorem coeff_maxHeightLogExponent_eq_sum {d : Fin 2 →₀ ℕ} {M : ℕ} (hM : d 0 + 2 * d 1 ≤ M) :
    coeff d maxHeightLogExponent =
      coeff d (∑ n ∈ Finset.Icc 1 M,
        C (algebraMap ℚ KanekoZagierRing (n : ℚ)⁻¹ * finiteMultipleZetaLevelTwo ![n]) *
          maxHeightPolyTerm n) := by
  rw [coeff_maxHeightLogExponent]
  exact coeff_homog_sum_eq_single
    (fun n ↦ algebraMap ℚ KanekoZagierRing (n : ℚ)⁻¹ * finiteMultipleZetaLevelTwo ![n])
    (maxHeightPolyTerm (R := KanekoZagierRing)) hM
    (fun _ ↦ coeff_maxHeightPolyTerm_eq_zero_of_ne)

end

end GeneratingSeries

end Papers.arxiv_2609_23562
