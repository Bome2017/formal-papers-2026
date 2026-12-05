module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiqin Tang, Qing-Long Zhou, "Weak
   Inhomogeneous Poissonian Pair Correlation and Equidistribution", arXiv:2607.10773,
   https://arxiv.org/abs/2607.10773. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_10773.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Block Construction and Step 1 for Parameter Independence of Weak Inhomogeneous PPC

This module develops the prefix-compatible dyadic block construction and deterministic Step 1
needed for Section 4 (Theorem 1.3) of Tang and Zhou (`arXiv:2607.10773`):

1. **Prefix-compatible dyadic block construction (`blockSeq`)**: along stages $j = 0, 1, 2, \dots$,
   stage $j$ appends $K_j = \lfloor (2^j)^{\delta / (1 - \delta)} \rfloor$ sub-blocks, each of
   length $2 \cdot 2^j$ consisting of $2^j$ copies of $x_b$ followed by $2^j$ copies of
   $x_b + \gamma_2$ in `UnitAddCircle`.
2. **Quantitative block-length bounds**: bounds on sub-block half-sizes (`blockHalfSize_le_cumLen`),
   sum of squared half-sizes (`sum_blockHalfSize_sq_le`), and cumulative sub-block count
   (`subBlockCount_le_cumLen_rpow`) used by Step 2 in `ParameterIndependenceMain`.
3. **Deterministic failure for $\gamma_2$ (`not_circleHasWeakInhomPPC_blockSeq`)**: at stage
   boundaries $N^{(m)}$, stage $m - 1$ contributes at least $K_{m-1} (2^{m-1})^2 \asymp
   (N^{(m)})^{2 - \delta}$ ordered pairs with difference $\gamma_2$, bounding
   $\liminf_{N \to \infty} R_N(\gamma_2, s, \delta)$ away from $0$ uniformly in $s > 0$.

## Main declarations

- `Papers.«arxiv-2607.10773».stageCount`, `Papers.«arxiv-2607.10773».cumStages`
- `Papers.«arxiv-2607.10773».stageOfBlock`, `Papers.«arxiv-2607.10773».blockHalfSize`
- `Papers.«arxiv-2607.10773».cumLen`, `Papers.«arxiv-2607.10773».blockOfIdx`
- `Papers.«arxiv-2607.10773».blockSeq`
- `Papers.«arxiv-2607.10773».not_circleHasWeakInhomPPC_blockSeq`

## Source correspondence

- Section 4, Step 1: `blockSeq`, `not_circleHasWeakInhomPPC_blockSeq`.
-/

public section

open Filter Finset
open scoped Topology

namespace Papers.arxiv_2607_10773

/-! ### Dyadic Stage Counts, Sub-Block Lengths, and Growth Estimates -/

/-- Number of sub-blocks $K_j = \lfloor (2^j)^{\delta / (1 - \delta)} \rfloor$ in stage $j$. -/
noncomputable def stageCount (δ : ℝ) (j : ℕ) : ℕ :=
  ⌊((2 : ℝ) ^ j) ^ (δ / (1 - δ))⌋₊

/-- Cumulative number of sub-blocks $T_m = \sum_{j < m} K_j$ before stage $m$. -/
noncomputable def cumStages (δ : ℝ) (m : ℕ) : ℕ :=
  ∑ j ∈ Finset.range m, stageCount δ j

private lemma one_le_stageCount {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (j : ℕ) :
    1 ≤ stageCount δ j := by
  have hexp : 0 ≤ δ / (1 - δ) := div_nonneg hδ0.le (sub_nonneg.mpr hδ1.le)
  have hbase : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
  have hrpow : (1 : ℝ) ≤ ((2 : ℝ) ^ j) ^ (δ / (1 - δ)) := Real.one_le_rpow hbase hexp
  exact Nat.le_floor (by simpa using hrpow)

private lemma stageCount_le_rpow (δ : ℝ) (j : ℕ) :
    (stageCount δ j : ℝ) ≤ ((2 : ℝ) ^ j) ^ (δ / (1 - δ)) :=
  Nat.floor_le (by positivity)

private lemma half_rpow_le_stageCount {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (j : ℕ) :
    ((2 : ℝ) ^ j) ^ (δ / (1 - δ)) / 2 ≤ (stageCount δ j : ℝ) := by
  have h1 : (1 : ℝ) ≤ (stageCount δ j : ℝ) := Nat.one_le_cast.mpr (one_le_stageCount hδ0 hδ1 j)
  have hlt : ((2 : ℝ) ^ j) ^ (δ / (1 - δ)) < (stageCount δ j : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  linarith

private lemma cumStages_zero (δ : ℝ) : cumStages δ 0 = 0 := by
  simp [cumStages]

private lemma cumStages_succ (δ : ℝ) (m : ℕ) :
    cumStages δ (m + 1) = cumStages δ m + stageCount δ m := by
  simp [cumStages, Finset.sum_range_succ]

private lemma strictMono_cumStages {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    StrictMono (cumStages δ) := by
  refine strictMono_nat_of_lt_succ fun m ↦ ?_
  rw [cumStages_succ]
  have hpos : 0 < stageCount δ m := one_le_stageCount hδ0 hδ1 m
  omega

private lemma le_cumStages {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (m : ℕ) :
    m ≤ cumStages δ m := by
  induction m with
  | zero => simp [cumStages_zero]
  | succ m ih =>
    rw [cumStages_succ]
    have hpos := one_le_stageCount hδ0 hδ1 m
    omega

private lemma exists_stage_gt {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (b : ℕ) :
    ∃ m : ℕ, b < cumStages δ (m + 1) := by
  refine ⟨b, ?_⟩
  have h := le_cumStages hδ0 hδ1 (b + 1)
  omega

/-- Stage index $m$ to which sub-block $b$ belongs, characterized by $T_m \le b < T_{m+1}$. -/
noncomputable def stageOfBlock (δ : ℝ) (b : ℕ) : ℕ := by
  classical
  exact if h : 0 < δ ∧ δ < 1 then Nat.find (exists_stage_gt h.1 h.2 b) else 0

private lemma lt_cumStages_stageOfBlock_succ {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (b : ℕ) :
    b < cumStages δ (stageOfBlock δ b + 1) := by
  unfold stageOfBlock
  split_ifs with h
  · exact Nat.find_spec (exists_stage_gt h.1 h.2 b)
  · exact False.elim (h ⟨hδ0, hδ1⟩)

private lemma cumStages_stageOfBlock_le {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (b : ℕ) :
    cumStages δ (stageOfBlock δ b) ≤ b := by
  unfold stageOfBlock
  split_ifs with h
  · cases hfind : Nat.find (exists_stage_gt h.1 h.2 b) with
    | zero => simp [cumStages_zero]
    | succ m =>
      have hnot : ¬ (b < cumStages δ (m + 1)) := by
        have hm : m < Nat.find (exists_stage_gt h.1 h.2 b) := by omega
        exact Nat.find_min (exists_stage_gt h.1 h.2 b) hm
      omega
  · exact False.elim (h ⟨hδ0, hδ1⟩)

private lemma stageOfBlock_eq_of_mem_Ico {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) {b m : ℕ}
    (hlo : cumStages δ m ≤ b) (hhi : b < cumStages δ (m + 1)) :
    stageOfBlock δ b = m := by
  have hsm := strictMono_cumStages hδ0 hδ1
  have h1 : cumStages δ (stageOfBlock δ b) < cumStages δ (m + 1) :=
    lt_of_le_of_lt (cumStages_stageOfBlock_le hδ0 hδ1 b) hhi
  have h2 : cumStages δ m < cumStages δ (stageOfBlock δ b + 1) :=
    lt_of_le_of_lt hlo (lt_cumStages_stageOfBlock_succ hδ0 hδ1 b)
  have hlt1 : stageOfBlock δ b < m + 1 := hsm.lt_iff_lt.mp h1
  have hlt2 : m < stageOfBlock δ b + 1 := hsm.lt_iff_lt.mp h2
  omega

private lemma monotone_stageOfBlock {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    Monotone (stageOfBlock δ) := by
  intro b₁ b₂ hb
  have hsm := strictMono_cumStages hδ0 hδ1
  have h1 : cumStages δ (stageOfBlock δ b₁) < cumStages δ (stageOfBlock δ b₂ + 1) :=
    lt_of_le_of_lt ((cumStages_stageOfBlock_le hδ0 hδ1 b₁).trans hb)
      (lt_cumStages_stageOfBlock_succ hδ0 hδ1 b₂)
  have hlt : stageOfBlock δ b₁ < stageOfBlock δ b₂ + 1 := hsm.lt_iff_lt.mp h1
  omega

/-- Half-length $h_b = 2^{\text{stageOfBlock}(\delta, b)}$ of sub-block $b$. -/
noncomputable def blockHalfSize (δ : ℝ) (b : ℕ) : ℕ :=
  2 ^ stageOfBlock δ b

/-- Cumulative sequence length $N_t = \sum_{b < t} 2 h_b$ after the first $t$ sub-blocks. -/
noncomputable def cumLen (δ : ℝ) (t : ℕ) : ℕ :=
  ∑ b ∈ Finset.range t, 2 * blockHalfSize δ b

/-- Each sub-block has half-length at least $1$. -/
theorem one_le_blockHalfSize (δ : ℝ) (b : ℕ) : 1 ≤ blockHalfSize δ b :=
  Nat.one_le_two_pow

private lemma monotone_blockHalfSize {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    Monotone (blockHalfSize δ) := by
  intro b₁ b₂ hb
  exact Nat.pow_le_pow_right (by norm_num) (monotone_stageOfBlock hδ0 hδ1 hb)

/-- Cumulative length after zero sub-blocks is $0$. -/
theorem cumLen_zero (δ : ℝ) : cumLen δ 0 = 0 := by
  simp [cumLen]

/-- Cumulative length recursion $N_{t+1} = N_t + 2 h_t$. -/
theorem cumLen_succ (δ : ℝ) (t : ℕ) :
    cumLen δ (t + 1) = cumLen δ t + 2 * blockHalfSize δ t := by
  simp [cumLen, Finset.sum_range_succ]

/-- Cumulative length $t \mapsto N_t$ is strictly increasing. -/
theorem strictMono_cumLen (δ : ℝ) : StrictMono (cumLen δ) := by
  refine strictMono_nat_of_lt_succ fun t ↦ ?_
  rw [cumLen_succ]
  have h1 := one_le_blockHalfSize δ t
  omega

/-- Linear lower bound $2 t \le N_t$ on cumulative block length. -/
theorem two_mul_le_cumLen (δ : ℝ) (t : ℕ) : 2 * t ≤ cumLen δ t := by
  induction t with
  | zero => simp [cumLen_zero]
  | succ t ih =>
    rw [cumLen_succ]
    have h1 := one_le_blockHalfSize δ t
    omega

private lemma exists_block_gt (δ : ℝ) (k : ℕ) : ∃ t : ℕ, k < cumLen δ (t + 1) := by
  refine ⟨k, ?_⟩
  have h := two_mul_le_cumLen δ (k + 1)
  omega

private lemma cumLen_cumStages_eq {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (m : ℕ) :
    cumLen δ (cumStages δ m) = ∑ j ∈ Finset.range m, stageCount δ j * (2 * 2 ^ j) := by
  induction m with
  | zero => simp [cumLen_zero, cumStages_zero]
  | succ m ih =>
    rw [cumStages_succ, Finset.sum_range_succ, ← ih]
    have hsplit : Finset.range (cumStages δ m + stageCount δ m) =
        Finset.range (cumStages δ m) ∪
          Finset.Ico (cumStages δ m) (cumStages δ m + stageCount δ m) := by
      ext b
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
      omega
    have hdisj : Disjoint (Finset.range (cumStages δ m))
        (Finset.Ico (cumStages δ m) (cumStages δ m + stageCount δ m)) := by
      rw [Finset.disjoint_left]
      intro b hb1 hb2
      simp only [Finset.mem_range, Finset.mem_Ico] at hb1 hb2
      omega
    rw [cumLen, hsplit, Finset.sum_union hdisj, ← cumLen]
    congr 1
    have hconst : ∀ b ∈ Finset.Ico (cumStages δ m) (cumStages δ m + stageCount δ m),
        2 * blockHalfSize δ b = 2 * 2 ^ m := by
      intro b hb
      simp only [Finset.mem_Ico] at hb
      have hst : stageOfBlock δ b = m := by
        refine stageOfBlock_eq_of_mem_Ico hδ0 hδ1 hb.1 ?_
        rw [cumStages_succ]
        exact hb.2
      simp [blockHalfSize, hst]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Nat.card_Ico,
      Nat.add_sub_cancel_left, smul_eq_mul]

/-- Base $\rho = 2^{1 / (1 - \delta)} > 2$ governing the geometric growth of stage lengths. -/
noncomputable def stageBase (δ : ℝ) : ℝ :=
  (2 : ℝ) ^ (1 / (1 - δ))

private lemma two_lt_stageBase {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) : 2 < stageBase δ := by
  have h1 : 1 < 1 / (1 - δ) := by
    rw [one_lt_div (sub_pos.mpr hδ1)]
    linarith
  calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
    _ < (2 : ℝ) ^ (1 / (1 - δ)) := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) h1

private lemma stage_term_eq_rpow {δ : ℝ} (hδ1 : δ < 1) (j : ℕ) :
    (((2 : ℝ) ^ j) ^ (δ / (1 - δ))) * (2 * (2 : ℝ) ^ j) = 2 * (stageBase δ) ^ j := by
  have h1 : 1 - δ ≠ 0 := (sub_pos.mpr hδ1).ne'
  have hexp : δ / (1 - δ) + 1 = 1 / (1 - δ) := by
    field_simp [h1]
    ring
  calc (((2 : ℝ) ^ j) ^ (δ / (1 - δ))) * (2 * (2 : ℝ) ^ j)
      = 2 * ((((2 : ℝ) ^ j) ^ (δ / (1 - δ))) * ((2 : ℝ) ^ j) ^ (1 : ℝ)) := by
        rw [Real.rpow_one]; ring
    _ = 2 * ((2 : ℝ) ^ j) ^ (δ / (1 - δ) + 1) := by
        rw [← Real.rpow_add (by positivity)]
    _ = 2 * ((2 : ℝ) ^ j) ^ (1 / (1 - δ)) := by rw [hexp]
    _ = 2 * ((2 : ℝ) ^ (1 / (1 - δ))) ^ j := by
        rw [← Real.rpow_natCast ((2 : ℝ) ^ (1 / (1 - δ))) j,
          ← Real.rpow_natCast (2 : ℝ) j, ← Real.rpow_mul (by positivity),
          ← Real.rpow_mul (by positivity), mul_comm (j : ℝ)]
    _ = 2 * (stageBase δ) ^ j := rfl

private lemma stage_term_bounds {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (j : ℕ) :
    (stageBase δ) ^ j ≤ (stageCount δ j : ℝ) * (2 * (2 : ℝ) ^ j) ∧
      (stageCount δ j : ℝ) * (2 * (2 : ℝ) ^ j) ≤ 2 * (stageBase δ) ^ j := by
  have heq := stage_term_eq_rpow hδ1 j
  have h2pow : 0 < 2 * (2 : ℝ) ^ j := by positivity
  constructor
  · have hlo := half_rpow_le_stageCount hδ0 hδ1 j
    have hmul := mul_le_mul_of_nonneg_right hlo h2pow.le
    linarith
  · have hhi := stageCount_le_rpow δ j
    have hmul := mul_le_mul_of_nonneg_right hhi h2pow.le
    linarith

private lemma cumLen_cumStages_le {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (m : ℕ) :
    (cumLen δ (cumStages δ m) : ℝ) ≤ (2 / (stageBase δ - 1)) * (stageBase δ) ^ m := by
  rw [cumLen_cumStages_eq hδ0 hδ1 m, Nat.cast_sum]
  have hrho : 2 < stageBase δ := two_lt_stageBase hδ0 hδ1
  have hsum_le : ∑ j ∈ Finset.range m, ((stageCount δ j * (2 * 2 ^ j) : ℕ) : ℝ) ≤
      ∑ j ∈ Finset.range m, 2 * (stageBase δ) ^ j := by
    refine Finset.sum_le_sum fun j _ ↦ ?_
    push_cast
    exact (stage_term_bounds hδ0 hδ1 j).2
  have hgeom : ∑ j ∈ Finset.range m, 2 * (stageBase δ) ^ j =
      2 * (((stageBase δ) ^ m - 1) / (stageBase δ - 1)) := by
    rw [← Finset.mul_sum, geom_sum_eq (by linarith)]
  have hbound : 2 * (((stageBase δ) ^ m - 1) / (stageBase δ - 1)) ≤
      (2 / (stageBase δ - 1)) * (stageBase δ) ^ m := by
    have hden : 0 < stageBase δ - 1 := by linarith
    have heq : (2 / (stageBase δ - 1)) * (stageBase δ) ^ m =
        2 * ((stageBase δ) ^ m / (stageBase δ - 1)) := by ring
    rw [heq]
    gcongr
    linarith
  exact hsum_le.trans (hgeom ▸ hbound)

/-- Positive asymptotic lower constant for $R_{N^{(m)}}(\gamma_2, s, \delta)$ along stage
boundaries $N^{(m)}$. -/
noncomputable def step1LowerConst (δ : ℝ) : ℝ :=
  (1 / 2) * ((2 * stageBase δ / (stageBase δ - 1)) ^ (2 - δ))⁻¹

private lemma step1LowerConst_pos {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    0 < step1LowerConst δ := by
  have hrho := two_lt_stageBase hδ0 hδ1
  have hpos : 0 < 2 * stageBase δ / (stageBase δ - 1) := by
    refine div_pos (by linarith) (by linarith)
  unfold step1LowerConst
  positivity

private lemma stage_block_ratio_ge {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) {m : ℕ} (hm : 1 ≤ m) :
    step1LowerConst δ ≤
      ((stageCount δ (m - 1) : ℝ) * (((2 : ℝ) ^ (m - 1)) ^ 2)) /
        (cumLen δ (cumStages δ m) : ℝ) ^ (2 - δ) := by
  have hrho : 2 < stageBase δ := two_lt_stageBase hδ0 hδ1
  have h1δ : 0 < 1 - δ := sub_pos.mpr hδ1
  have h2δ : 0 < 2 - δ := by linarith
  let j := m - 1
  have hj_succ : j + 1 = m := Nat.sub_add_cancel hm
  have hN_pos : 0 < (cumLen δ (cumStages δ m) : ℝ) := by
    have hlt : 0 < cumLen δ (cumStages δ m) := by
      have : 0 < cumStages δ m := lt_of_lt_of_le (by omega) (le_cumStages hδ0 hδ1 m)
      have := two_mul_le_cumLen δ (cumStages δ m)
      omega
    exact Nat.cast_pos.mpr hlt
  have hN_le : (cumLen δ (cumStages δ m) : ℝ) ≤
      (2 * stageBase δ / (stageBase δ - 1)) * (stageBase δ) ^ j := by
    calc (cumLen δ (cumStages δ m) : ℝ)
        ≤ (2 / (stageBase δ - 1)) * (stageBase δ) ^ m := cumLen_cumStages_le hδ0 hδ1 m
      _ = (2 / (stageBase δ - 1)) * ((stageBase δ) ^ j * stageBase δ) := by
          rw [← hj_succ, pow_succ]
      _ = (2 * stageBase δ / (stageBase δ - 1)) * (stageBase δ) ^ j := by ring
  let C : ℝ := 2 * stageBase δ / (stageBase δ - 1)
  have hC_pos : 0 < C := div_pos (by linarith) (by linarith)
  have hN_rpow : (cumLen δ (cumStages δ m) : ℝ) ^ (2 - δ) ≤
      C ^ (2 - δ) * ((stageBase δ) ^ j) ^ (2 - δ) := by
    calc (cumLen δ (cumStages δ m) : ℝ) ^ (2 - δ)
        ≤ (C * (stageBase δ) ^ j) ^ (2 - δ) :=
          Real.rpow_le_rpow hN_pos.le hN_le h2δ.le
      _ = C ^ (2 - δ) * ((stageBase δ) ^ j) ^ (2 - δ) :=
          Real.mul_rpow hC_pos.le (by positivity)
  have hbase_id : ((stageBase δ) ^ j) ^ (2 - δ) =
      ((2 : ℝ) ^ j) ^ (δ / (1 - δ)) * ((2 : ℝ) ^ j) ^ 2 := by
    have hne : 1 - δ ≠ 0 := h1δ.ne'
    have hexp : (1 / (1 - δ)) * (2 - δ) = δ / (1 - δ) + 2 := by
      field_simp [hne]
      ring
    calc ((stageBase δ) ^ j) ^ (2 - δ)
        = (((2 : ℝ) ^ (1 / (1 - δ))) ^ (j : ℝ)) ^ (2 - δ) := by
          simp [stageBase, Real.rpow_natCast]
      _ = (2 : ℝ) ^ ((1 / (1 - δ)) * (j : ℝ) * (2 - δ)) := by
          rw [← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity), mul_assoc]
      _ = (2 : ℝ) ^ ((j : ℝ) * ((1 / (1 - δ)) * (2 - δ))) := by congr 1; ring
      _ = (2 : ℝ) ^ ((j : ℝ) * (δ / (1 - δ) + 2)) := by rw [hexp]
      _ = (2 : ℝ) ^ ((j : ℝ) * (δ / (1 - δ)) + (j : ℝ) * 2) := by congr 1; ring
      _ = (2 : ℝ) ^ ((j : ℝ) * (δ / (1 - δ))) * (2 : ℝ) ^ ((j : ℝ) * 2) := by
          rw [Real.rpow_add (by positivity)]
      _ = ((2 : ℝ) ^ (j : ℝ)) ^ (δ / (1 - δ)) * ((2 : ℝ) ^ (j : ℝ)) ^ (2 : ℝ) := by
          rw [← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity)]
      _ = ((2 : ℝ) ^ j) ^ (δ / (1 - δ)) * ((2 : ℝ) ^ j) ^ 2 := by
          simp [Real.rpow_natCast]
  have hnum_ge : (1 / 2) * ((stageBase δ) ^ j) ^ (2 - δ) ≤
      (stageCount δ j : ℝ) * (((2 : ℝ) ^ j) ^ 2) := by
    rw [hbase_id]
    have hlo := half_rpow_le_stageCount hδ0 hδ1 j
    have hsq : 0 ≤ ((2 : ℝ) ^ j) ^ 2 := by positivity
    calc (1 / 2) * (((2 : ℝ) ^ j) ^ (δ / (1 - δ)) * ((2 : ℝ) ^ j) ^ 2)
        = (((2 : ℝ) ^ j) ^ (δ / (1 - δ)) / 2) * ((2 : ℝ) ^ j) ^ 2 := by ring
      _ ≤ (stageCount δ j : ℝ) * ((2 : ℝ) ^ j) ^ 2 :=
          mul_le_mul_of_nonneg_right hlo hsq
  have hden_pos : 0 < C ^ (2 - δ) * ((stageBase δ) ^ j) ^ (2 - δ) := by positivity
  have hNrpow_pos : 0 < (cumLen δ (cumStages δ m) : ℝ) ^ (2 - δ) :=
    Real.rpow_pos_of_pos hN_pos _
  have hstep1 : ((1 / 2) * ((stageBase δ) ^ j) ^ (2 - δ)) /
      (C ^ (2 - δ) * ((stageBase δ) ^ j) ^ (2 - δ)) ≤
      ((stageCount δ j : ℝ) * (((2 : ℝ) ^ j) ^ 2)) /
        (cumLen δ (cumStages δ m) : ℝ) ^ (2 - δ) :=
    div_le_div₀ (by positivity) hnum_ge hNrpow_pos hN_rpow
  have hcancel : ((1 / 2) * ((stageBase δ) ^ j) ^ (2 - δ)) /
      (C ^ (2 - δ) * ((stageBase δ) ^ j) ^ (2 - δ)) = step1LowerConst δ := by
    have hne : ((stageBase δ) ^ j) ^ (2 - δ) ≠ 0 := by positivity
    simp only [step1LowerConst, C]
    field_simp [hne]
  exact hcancel ▸ hstep1

private lemma two_pow_stageOfBlock_le {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) {t : ℕ} (ht : 1 ≤ t) :
    (2 : ℝ) ^ stageOfBlock δ (t - 1) ≤ 2 * (cumLen δ t : ℝ) ^ (1 - δ) := by
  have hrho : 2 < stageBase δ := two_lt_stageBase hδ0 hδ1
  have h1δ : 0 < 1 - δ := sub_pos.mpr hδ1
  let m := stageOfBlock δ (t - 1)
  have hTm_le : cumStages δ m ≤ t - 1 := cumStages_stageOfBlock_le hδ0 hδ1 (t - 1)
  have hTm_lt : cumStages δ m < t := by omega
  have hN_ge : (stageBase δ)⁻¹ * (stageBase δ) ^ m ≤ (cumLen δ t : ℝ) := by
    cases hm : m with
    | zero =>
      have hN1 : 2 ≤ cumLen δ t := by
        have := two_mul_le_cumLen δ t
        omega
      have hN1R : (2 : ℝ) ≤ (cumLen δ t : ℝ) := Nat.cast_le.mpr hN1
      have hinv_le : (stageBase δ)⁻¹ ≤ 1 := by
        rw [inv_le_one_iff₀]
        exact Or.inr (by linarith)
      simp only [pow_zero, mul_one]
      linarith
    | succ m' =>
      have hTm_le' : cumStages δ (m' + 1) ≤ t := by rw [← hm]; omega
      have hmono : cumLen δ (cumStages δ (m' + 1)) ≤ cumLen δ t :=
        (strictMono_cumLen δ).monotone hTm_le'
      have hcast : (cumLen δ (cumStages δ (m' + 1)) : ℝ) ≤ (cumLen δ t : ℝ) :=
        Nat.cast_le.mpr hmono
      rw [cumLen_cumStages_eq hδ0 hδ1 (m' + 1), Nat.cast_sum] at hcast
      have hmem : m' ∈ Finset.range (m' + 1) := Finset.mem_range.mpr (Nat.lt_succ_self m')
      have hsingle : ((stageCount δ m' * (2 * 2 ^ m') : ℕ) : ℝ) ≤
          ∑ j ∈ Finset.range (m' + 1), ((stageCount δ j * (2 * 2 ^ j) : ℕ) : ℝ) :=
        Finset.single_le_sum (f := fun j ↦ ((stageCount δ j * (2 * 2 ^ j) : ℕ) : ℝ))
          (fun j _ ↦ Nat.cast_nonneg _) hmem
      have hterm : (stageBase δ) ^ m' ≤ ((stageCount δ m' * (2 * 2 ^ m') : ℕ) : ℝ) := by
        push_cast
        exact (stage_term_bounds hδ0 hδ1 m').1
      have hpow_eq : (stageBase δ)⁻¹ * (stageBase δ) ^ (m' + 1) = (stageBase δ) ^ m' := by
        rw [pow_succ', ← mul_assoc, inv_mul_cancel₀ (by linarith), one_mul]
      linarith
  have hlow_pos : 0 < (stageBase δ)⁻¹ * (stageBase δ) ^ m := by positivity
  have hrpow_ge : ((stageBase δ)⁻¹ * (stageBase δ) ^ m) ^ (1 - δ) ≤ (cumLen δ t : ℝ) ^ (1 - δ) :=
    Real.rpow_le_rpow hlow_pos.le hN_ge h1δ.le
  have hbase_pow : (stageBase δ) ^ (1 - δ) = 2 := by
    simp only [stageBase]
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel h1δ.ne', Real.rpow_one]
  have hlhs : ((stageBase δ)⁻¹ * (stageBase δ) ^ m) ^ (1 - δ) = (1 / 2) * (2 : ℝ) ^ m := by
    rw [Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow (by positivity),
      hbase_pow, ← Real.rpow_natCast (stageBase δ) m, ← Real.rpow_mul (by positivity),
      mul_comm (m : ℝ), Real.rpow_mul (by positivity), hbase_pow, Real.rpow_natCast]
    ring
  linarith

/-- Upper bound $h_b \le 2 N_t^{1 - \delta}$ for every sub-block $b < t$. -/
theorem blockHalfSize_le_cumLen {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) {t b : ℕ}
    (ht : 1 ≤ t) (hb : b < t) :
    (blockHalfSize δ b : ℝ) ≤ 2 * (cumLen δ t : ℝ) ^ (1 - δ) := by
  have hle : b ≤ t - 1 := by omega
  have hmono : blockHalfSize δ b ≤ blockHalfSize δ (t - 1) :=
    monotone_blockHalfSize hδ0 hδ1 hle
  have hcast : (blockHalfSize δ b : ℝ) ≤ (2 : ℝ) ^ stageOfBlock δ (t - 1) := by
    simpa [blockHalfSize] using (Nat.cast_le (α := ℝ)).mpr hmono
  exact hcast.trans (two_pow_stageOfBlock_le hδ0 hδ1 ht)

/-- Upper bound $\sum_{b < t} h_b^2 \le N_t^{2 - \delta}$ on squared half-lengths. -/
theorem sum_blockHalfSize_sq_le {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) {t : ℕ} (ht : 1 ≤ t) :
    ∑ b ∈ Finset.range t, (blockHalfSize δ b : ℝ) ^ 2 ≤ (cumLen δ t : ℝ) ^ (2 - δ) := by
  have hsum_half : ∑ b ∈ Finset.range t, (blockHalfSize δ b : ℝ) = (cumLen δ t : ℝ) / 2 := by
    have h2 : 2 * ∑ b ∈ Finset.range t, (blockHalfSize δ b : ℝ) = (cumLen δ t : ℝ) := by
      simp only [cumLen, Nat.cast_sum, Nat.cast_mul, Nat.cast_ofNat, Finset.mul_sum]
    linarith
  have hN_pos : 0 < (cumLen δ t : ℝ) := by
    have := two_mul_le_cumLen δ t
    exact Nat.cast_pos.mpr (by omega)
  calc ∑ b ∈ Finset.range t, (blockHalfSize δ b : ℝ) ^ 2
      = ∑ b ∈ Finset.range t, (blockHalfSize δ b : ℝ) * (blockHalfSize δ b : ℝ) := by
        refine Finset.sum_congr rfl fun b _ ↦ sq _
    _ ≤ ∑ b ∈ Finset.range t, (2 * (cumLen δ t : ℝ) ^ (1 - δ)) * (blockHalfSize δ b : ℝ) := by
        refine Finset.sum_le_sum fun b hb ↦ ?_
        have hlt := Finset.mem_range.mp hb
        exact mul_le_mul_of_nonneg_right (blockHalfSize_le_cumLen hδ0 hδ1 ht hlt)
          (Nat.cast_nonneg _)
    _ = (2 * (cumLen δ t : ℝ) ^ (1 - δ)) * ∑ b ∈ Finset.range t, (blockHalfSize δ b : ℝ) := by
        rw [← Finset.mul_sum]
    _ = (cumLen δ t : ℝ) ^ (1 - δ) * (cumLen δ t : ℝ) ^ (1 : ℝ) := by
        rw [hsum_half, Real.rpow_one]; ring
    _ = (cumLen δ t : ℝ) ^ (1 - δ + 1) := by rw [← Real.rpow_add hN_pos]
    _ = (cumLen δ t : ℝ) ^ (2 - δ) := by ring_nf

/-- Explicit constant bounding $t \le C_1 N_t^\delta$. -/
noncomputable def subBlockCountConst (δ : ℝ) : ℝ :=
  (((2 : ℝ) ^ (δ / (1 - δ))) ^ 2) / ((2 : ℝ) ^ (δ / (1 - δ)) - 1)

/-- Positivity of `subBlockCountConst δ` for $0 < \delta < 1$. -/
theorem subBlockCountConst_pos {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    0 < subBlockCountConst δ := by
  have hexp : 0 < δ / (1 - δ) := div_pos hδ0 (sub_pos.mpr hδ1)
  have hsig : 1 < (2 : ℝ) ^ (δ / (1 - δ)) := Real.one_lt_rpow (by norm_num) hexp
  unfold subBlockCountConst
  positivity

/-- Upper bound $t \le C_1 N_t^\delta$ relating the sub-block count $t$ to the cumulative
sequence length $N_t$. -/
theorem subBlockCount_le_cumLen_rpow {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) {t : ℕ}
    (ht : 1 ≤ t) :
    (t : ℝ) ≤ subBlockCountConst δ * (cumLen δ t : ℝ) ^ δ := by
  have hexp : 0 < δ / (1 - δ) := div_pos hδ0 (sub_pos.mpr hδ1)
  let σ : ℝ := (2 : ℝ) ^ (δ / (1 - δ))
  have hσ : 1 < σ := Real.one_lt_rpow (by norm_num) hexp
  let m := stageOfBlock δ (t - 1)
  have ht_lt : t - 1 < cumStages δ (m + 1) := lt_cumStages_stageOfBlock_succ hδ0 hδ1 (t - 1)
  have ht_le : t ≤ cumStages δ (m + 1) := by omega
  have ht_le_sum : (t : ℝ) ≤ ∑ j ∈ Finset.range (m + 1), σ ^ j := by
    have hcast : (t : ℝ) ≤ (cumStages δ (m + 1) : ℝ) := Nat.cast_le.mpr ht_le
    rw [cumStages, Nat.cast_sum] at hcast
    refine hcast.trans (Finset.sum_le_sum fun j _ ↦ ?_)
    have hle := stageCount_le_rpow δ j
    have hpow_eq : ((2 : ℝ) ^ j) ^ (δ / (1 - δ)) = σ ^ j := by
      simp only [σ]
      rw [← Real.rpow_natCast (2 : ℝ) j, ← Real.rpow_mul (by positivity),
        mul_comm (j : ℝ), Real.rpow_mul (by positivity), Real.rpow_natCast]
    exact hpow_eq ▸ hle
  have hgeom : ∑ j ∈ Finset.range (m + 1), σ ^ j ≤ (σ / (σ - 1)) * σ ^ m := by
    rw [geom_sum_eq (by linarith), div_mul_eq_mul_div]
    have hden : 0 < σ - 1 := by linarith
    exact div_le_div_of_nonneg_right (by rw [pow_succ]; linarith) hden.le
  have h2m := two_pow_stageOfBlock_le hδ0 hδ1 ht
  have hN_pos : 0 < (cumLen δ t : ℝ) := by
    have := two_mul_le_cumLen δ t
    exact Nat.cast_pos.mpr (by omega)
  have hσm : σ ^ m ≤ σ * (cumLen δ t : ℝ) ^ δ := by
    have hpow_eq : σ ^ m = ((2 : ℝ) ^ m) ^ (δ / (1 - δ)) := by
      simp only [σ]
      rw [← Real.rpow_natCast (2 : ℝ) m, ← Real.rpow_mul (by positivity),
        mul_comm (m : ℝ), Real.rpow_mul (by positivity), Real.rpow_natCast]
    have h1δ : 0 < 1 - δ := sub_pos.mpr hδ1
    rw [hpow_eq]
    calc ((2 : ℝ) ^ m) ^ (δ / (1 - δ))
        ≤ (2 * (cumLen δ t : ℝ) ^ (1 - δ)) ^ (δ / (1 - δ)) :=
          Real.rpow_le_rpow (by positivity) h2m hexp.le
      _ = σ * ((cumLen δ t : ℝ) ^ (1 - δ)) ^ (δ / (1 - δ)) := by
          rw [Real.mul_rpow zero_le_two (by positivity)]
      _ = σ * (cumLen δ t : ℝ) ^ ((1 - δ) * (δ / (1 - δ))) := by
          rw [← Real.rpow_mul hN_pos.le]
      _ = σ * (cumLen δ t : ℝ) ^ δ := by
          rw [mul_div_cancel₀ _ h1δ.ne']
  calc (t : ℝ)
      ≤ (σ / (σ - 1)) * σ ^ m := ht_le_sum.trans hgeom
    _ ≤ (σ / (σ - 1)) * (σ * (cumLen δ t : ℝ) ^ δ) :=
        mul_le_mul_of_nonneg_left hσm (div_nonneg (by positivity) (by linarith))
    _ = subBlockCountConst δ * (cumLen δ t : ℝ) ^ δ := by
        simp only [subBlockCountConst, σ]
        ring

/-! ### Prefix-Compatible Block Sequence Construction and Deterministic Step 1 -/

/-- Unique sub-block index $b$ covering 0-based position $k$, i.e., $N_b \le k < N_{b+1}$. -/
noncomputable def blockOfIdx (δ : ℝ) (k : ℕ) : ℕ :=
  Nat.find (exists_block_gt δ k)

/-- Every 0-based position $k$ lies strictly below $N_{\text{blockOfIdx}(\delta, k) + 1}$. -/
theorem lt_cumLen_blockOfIdx_succ (δ : ℝ) (k : ℕ) :
    k < cumLen δ (blockOfIdx δ k + 1) :=
  Nat.find_spec (exists_block_gt δ k)

/-- Every 0-based position $k$ satisfies $N_{\text{blockOfIdx}(\delta, k)} \le k$. -/
theorem cumLen_blockOfIdx_le (δ : ℝ) (k : ℕ) :
    cumLen δ (blockOfIdx δ k) ≤ k := by
  cases hfind : blockOfIdx δ k with
  | zero => simp [cumLen_zero]
  | succ b =>
    have hnot : ¬ (k < cumLen δ (b + 1)) := by
      have hb : b < blockOfIdx δ k := by omega
      exact Nat.find_min (exists_block_gt δ k) hb
    omega

/-- Uniqueness of the sub-block covering 0-based position $k$. -/
theorem blockOfIdx_eq_of_mem_Ico {δ : ℝ} {k b : ℕ}
    (hlo : cumLen δ b ≤ k) (hhi : k < cumLen δ (b + 1)) :
    blockOfIdx δ k = b := by
  have hsm := strictMono_cumLen δ
  have h1 : cumLen δ (blockOfIdx δ k) < cumLen δ (b + 1) :=
    lt_of_le_of_lt (cumLen_blockOfIdx_le δ k) hhi
  have h2 : cumLen δ b < cumLen δ (blockOfIdx δ k + 1) :=
    lt_of_le_of_lt hlo (lt_cumLen_blockOfIdx_succ δ k)
  have hlt1 : blockOfIdx δ k < b + 1 := hsm.lt_iff_lt.mp h1
  have hlt2 : b < blockOfIdx δ k + 1 := hsm.lt_iff_lt.mp h2
  omega

/-- Inductive block sequence on `UnitAddCircle`: sub-block $b$ places $h_b$ copies of $x_b$
followed by $h_b$ copies of $x_b + \gamma_2$ at 1-based indices $[N_b + 1, N_{b+1}]$. -/
noncomputable def blockSeq (δ : ℝ) (γ₂ : UnitAddCircle) (x : ℕ → UnitAddCircle) (n : ℕ) :
    UnitAddCircle :=
  if n = 0 then 0
  else
    let k := n - 1
    let b := blockOfIdx δ k
    if k < cumLen δ b + blockHalfSize δ b then x b else x b + γ₂

/-- On the first half of sub-block $b$, `blockSeq` evaluates to $x_b$. -/
theorem blockSeq_firstHalf {δ : ℝ} {γ₂ : UnitAddCircle} {x : ℕ → UnitAddCircle} {b k : ℕ}
    (hlo : cumLen δ b ≤ k) (hhi : k < cumLen δ b + blockHalfSize δ b) :
    blockSeq δ γ₂ x (k + 1) = x b := by
  have hhi' : k < cumLen δ (b + 1) := by
    rw [cumLen_succ]; omega
  have hb : blockOfIdx δ k = b := blockOfIdx_eq_of_mem_Ico hlo hhi'
  simp [blockSeq, hb, hhi]

/-- On the second half of sub-block $b$, `blockSeq` evaluates to $x_b + \gamma_2$. -/
theorem blockSeq_secondHalf {δ : ℝ} {γ₂ : UnitAddCircle} {x : ℕ → UnitAddCircle} {b k : ℕ}
    (hlo : cumLen δ b + blockHalfSize δ b ≤ k) (hhi : k < cumLen δ (b + 1)) :
    blockSeq δ γ₂ x (k + 1) = x b + γ₂ := by
  have hlo' : cumLen δ b ≤ k := by omega
  have hb : blockOfIdx δ k = b := blockOfIdx_eq_of_mem_Ico hlo' hhi
  have hnot : ¬ (k < cumLen δ b + blockHalfSize δ b) := by omega
  simp [blockSeq, hb, hnot]

/-- **Step 1**: For every choice of centers $x : \mathbb{N} \to \mathrm{UnitAddCircle}$,
`blockSeq δ γ₂ x` fails weak $\gamma_2$-PPC with exponent $\delta$. -/
theorem not_circleHasWeakInhomPPC_blockSeq {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (γ₂ : UnitAddCircle) (x : ℕ → UnitAddCircle) :
    ¬ CircleHasWeakInhomPPC (blockSeq δ γ₂ x) γ₂ δ := by
  intro hppc
  rw [circleHasWeakInhomPPC_def] at hppc
  let c₀ := step1LowerConst δ
  have hc₀ : 0 < c₀ := step1LowerConst_pos hδ0 hδ1
  let s := c₀ / 4
  have hs : 0 < s := by positivity
  have htend := hppc s hs
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨N₀, hN₀⟩ := htend (c₀ / 2) (by positivity)
  let m := N₀ + 1
  let N := cumLen δ (cumStages δ m)
  have hN_ge : N₀ ≤ N := by
    have hm_le : m ≤ cumStages δ m := le_cumStages hδ0 hδ1 m
    have h2N : 2 * cumStages δ m ≤ N := two_mul_le_cumLen δ (cumStages δ m)
    omega
  have hclose := hN₀ N hN_ge
  rw [Real.dist_eq, abs_lt] at hclose
  have hcard_ge : stageCount δ (m - 1) * (2 ^ (m - 1)) ^ 2 ≤
      ((Finset.Icc 1 N).offDiag.filter fun p ↦
        ‖blockSeq δ γ₂ x p.1 - blockSeq δ γ₂ x p.2 - γ₂‖ ≤ s / (N : ℝ) ^ δ).card := by
    let B := Finset.Ico (cumStages δ (m - 1)) (cumStages δ m)
    let f : ℕ × (ℕ × ℕ) → ℕ × ℕ := fun q ↦
      (cumLen δ q.1 + blockHalfSize δ q.1 + q.2.1 + 1, cumLen δ q.1 + q.2.2 + 1)
    let dom := B ×ˢ (Finset.range (2 ^ (m - 1)) ×ˢ Finset.range (2 ^ (m - 1)))
    have hcard_dom : dom.card = stageCount δ (m - 1) * (2 ^ (m - 1)) ^ 2 := by
      have hcs : cumStages δ m = cumStages δ (m - 1) + stageCount δ (m - 1) := by
        simpa [m] using cumStages_succ δ N₀
      have hB_card : B.card = stageCount δ (m - 1) := by
        simp only [B, Nat.card_Ico, hcs, Nat.add_sub_cancel_left]
      simp [dom, Finset.card_product, hB_card, sq]
    rw [← hcard_dom]
    refine Finset.card_le_card_of_injOn f ?_ ?_
    · intro q hq
      simp only [dom, B, Finset.mem_coe, Finset.mem_product, Finset.mem_Ico,
        Finset.mem_range] at hq
      rcases hq with ⟨⟨hb_lo, hb_hi⟩, hp1, hp2⟩
      have hm1 : (m - 1) + 1 = m := Nat.sub_add_cancel (by omega)
      have hst : stageOfBlock δ q.1 = m - 1 :=
        stageOfBlock_eq_of_mem_Ico hδ0 hδ1 hb_lo (hm1.symm ▸ hb_hi)
      have hh : blockHalfSize δ q.1 = 2 ^ (m - 1) := by simp [blockHalfSize, hst]
      have hN_hi : cumLen δ (q.1 + 1) ≤ N :=
        (strictMono_cumLen δ).monotone (by omega)
      have h1_lo : cumLen δ q.1 + blockHalfSize δ q.1 ≤
          cumLen δ q.1 + blockHalfSize δ q.1 + q.2.1 := by omega
      have h1_hi : cumLen δ q.1 + blockHalfSize δ q.1 + q.2.1 < cumLen δ (q.1 + 1) := by
        rw [cumLen_succ]; omega
      have h2_lo : cumLen δ q.1 ≤ cumLen δ q.1 + q.2.2 := by omega
      have h2_hi : cumLen δ q.1 + q.2.2 < cumLen δ q.1 + blockHalfSize δ q.1 := by omega
      have hy1 : blockSeq δ γ₂ x (f q).1 = x q.1 + γ₂ := blockSeq_secondHalf h1_lo h1_hi
      have hy2 : blockSeq δ γ₂ x (f q).2 = x q.1 := blockSeq_firstHalf h2_lo h2_hi
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_offDiag, Finset.mem_Icc, f]
      refine ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, by omega⟩, ?_⟩
      rw [hy1, hy2]
      have hzero : (x q.1 + γ₂) - x q.1 - γ₂ = 0 := by abel
      rw [hzero, norm_zero]
      exact div_nonneg hs.le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    · intro q₁ hq₁ q₂ hq₂ heq
      simp only [dom, B, Finset.mem_coe, Finset.mem_product, Finset.mem_Ico,
        Finset.mem_range] at hq₁ hq₂
      rcases hq₁ with ⟨⟨hb1_lo, hb1_hi⟩, hp1a, hp1b⟩
      rcases hq₂ with ⟨⟨hb2_lo, hb2_hi⟩, hp2a, hp2b⟩
      have hm1 : (m - 1) + 1 = m := Nat.sub_add_cancel (by omega)
      have hh1 : blockHalfSize δ q₁.1 = 2 ^ (m - 1) := by
        simp [blockHalfSize, stageOfBlock_eq_of_mem_Ico hδ0 hδ1 hb1_lo (hm1.symm ▸ hb1_hi)]
      have hh2 : blockHalfSize δ q₂.1 = 2 ^ (m - 1) := by
        simp [blockHalfSize, stageOfBlock_eq_of_mem_Ico hδ0 hδ1 hb2_lo (hm1.symm ▸ hb2_hi)]
      have heq1 : cumLen δ q₁.1 + blockHalfSize δ q₁.1 + q₁.2.1 =
          cumLen δ q₂.1 + blockHalfSize δ q₂.1 + q₂.2.1 := by
        have := congr_arg Prod.fst heq; dsimp [f] at this; omega
      have heq2 : cumLen δ q₁.1 + q₁.2.2 = cumLen δ q₂.1 + q₂.2.2 := by
        have := congr_arg Prod.snd heq; dsimp [f] at this; omega
      have hb_eq : q₁.1 = q₂.1 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hle : cumLen δ (q₁.1 + 1) ≤ cumLen δ q₂.1 :=
            (strictMono_cumLen δ).monotone (Nat.succ_le_of_lt hlt)
          rw [cumLen_succ] at hle; omega
        · have hle : cumLen δ (q₂.1 + 1) ≤ cumLen δ q₁.1 :=
            (strictMono_cumLen δ).monotone (Nat.succ_le_of_lt hgt)
          rw [cumLen_succ] at hle; omega
      have hp_a : q₁.2.1 = q₂.2.1 := by rw [hb_eq] at heq1; omega
      have hp_b : q₁.2.2 = q₂.2.2 := by rw [hb_eq] at heq2; omega
      ext
      · exact hb_eq
      · exact hp_a
      · exact hp_b
  have hR_ge : c₀ ≤ circleWeakPairCorrFn (blockSeq δ γ₂ x) γ₂ s δ N := by
    rw [circleWeakPairCorrFn_def]
    have hcast : ((stageCount δ (m - 1) : ℝ) * (((2 : ℝ) ^ (m - 1)) ^ 2)) ≤
        (((Finset.Icc 1 N).offDiag.filter fun p ↦
          ‖blockSeq δ γ₂ x p.1 - blockSeq δ γ₂ x p.2 - γ₂‖ ≤ s / (N : ℝ) ^ δ).card : ℝ) := by
      exact_mod_cast hcard_ge
    have hdiv := div_le_div_of_nonneg_right hcast
      (Real.rpow_nonneg (Nat.cast_nonneg N) ((2 : ℝ) - δ))
    exact (stage_block_ratio_ge hδ0 hδ1 (by omega)).trans hdiv
  dsimp only [s] at hclose
  linarith [hclose.1]

end Papers.arxiv_2607_10773
