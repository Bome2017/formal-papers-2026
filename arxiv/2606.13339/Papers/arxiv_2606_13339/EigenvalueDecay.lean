module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zirong Liu, Heping Wang, "A Note About
   Algebraic $(s, t)$-Weak Tractability Of Linear Tensor Product Problems In The Worst-Case
   Setting", arXiv:2606.13339, https://arxiv.org/abs/2606.13339. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.Analysis.SpecialFunctions.Log.PosLog
public import Mathlib.Data.Set.Card

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fintype.CardEmbedding

/-!
# Eigenvalue Decay Conditions and Multi-Index Superlevel Bounds

This module develops, under standard Lean axioms, the univariate counting function, extended-real
and polylogarithmic eigenvalue decay conditions, normalized logarithmic ratios, and multivariate
product superlevel counting bounds for non-increasing null sequences `lam : ℕ+ → ℝ`.

## Main declarations

- `Papers.«arxiv-2606.13339».jCount`: univariate superlevel counting function
  `j(ε) = |{j ∈ ℕ+ : λ_j > ε² λ_1}|` on `(0, 1)` and `0` outside `(0, 1)`.
- `Papers.«arxiv-2606.13339».lam_nonneg_of_antitone_tendsto_zero` and
  `Papers.«arxiv-2606.13339».finite_superlevel_lam`: nonnegativity and finiteness of univariate
  superlevel sets for antitone null sequences.
- `Papers.«arxiv-2606.13339».jCount_eq_sSup` and
  `Papers.«arxiv-2606.13339».tendsto_jCount_atTop_iff_forall_pos`: maximum-index characterization
  and divergence criterion `j(ε) → ∞ ↔ ∀ j, 0 < λ_j`.
- `Papers.«arxiv-2606.13339».logDecayRatio` and `Papers.«arxiv-2606.13339».HasLogDecay`:
  extended-real logarithmic decay condition `((ln(1 / λ_j))^+)^t / ln j → ∞`, handling both
  strictly positive and finite-rank sequences without division-by-zero degeneracy.
- `Papers.«arxiv-2606.13339».hasLogDecay_iff_tendsto_jCount`: equivalence between `HasLogDecay` and
  `ln j(ε) / (ln ε⁻¹)^t → 0` as `ε → 0⁺`.
- `Papers.«arxiv-2606.13339».bRatio` and `Papers.«arxiv-2606.13339».exists_bdd_bRatio_on_Ioc`:
  normalized ratio `b(x) = log⁺ j(x) / (ln x⁻¹)^t` and uniform boundedness on `(0, r]` for every
  `r ∈ (0, 1)`.
- `Papers.«arxiv-2606.13339».seqTruncIndex`, `Papers.«arxiv-2606.13339».one_le_ceil_log_ratio`,
  `Papers.«arxiv-2606.13339».ncard_superlevel_prod_le`, and
  `Papers.«arxiv-2606.13339».ncard_superlevel_prod_le_factorial`: multi-index product superlevel
  upper bounds via descending tuple rearrangement and falling factorials.
- `Papers.«arxiv-2606.13339».exists_exp_lower_bound_superlevel_prod`: exponential-in-dimension
  combinatorial lower bound when `λ_1 > 1` and `λ_2 > 0`.
- `Papers.«arxiv-2606.13339».HasPolyLogDecay` and
  `Papers.«arxiv-2606.13339».hasPolyLogDecay_iff_tendsto_jCount`: polylogarithmic decay condition
  `λ_n / (ln n)^{-2/s} → 0` and its counting-function characterization.

## Source correspondence

- Source: Zirong Liu, Heping Wang, `arXiv:2606.13339` (`wt8.tex`, Sections 1.2, 2, and 3).
- Equation `(1.2)`: `HasPolyLogDecay`, `hasPolyLogDecay_iff_tendsto_jCount`.
- Equation `(1.3)`: `logDecayRatio`, `HasLogDecay`, `hasLogDecay_iff_tendsto_real`.
- Equation `(2.1)` and lines 554–561: `jCount`, `jCount_eq_sSup`,
  `tendsto_jCount_atTop_iff_forall_pos`.
- `\label{lem1}` (equation `(2.2)`): `hasLogDecay_iff_tendsto_jCount`,
  `hasLogDecay_iff_tendsto_jCount_Ioo`.
- `\label{lem2}` (equations `(2.3)` and `(3.1)`): `seqTruncIndex`, `ncard_superlevel_prod_le`,
  `ncard_superlevel_prod_le_factorial`.
- Section 3 curse-of-dimensionality lower bound (lines 736–738) and ratio `b(x)` (lines 776–779):
  `exists_exp_lower_bound_superlevel_prod`, `bRatio`, `exists_bdd_bRatio_on_Ioc`.
-/

public section

open Filter Topology
open scoped ENNReal

namespace Papers.arxiv_2606_13339

/-! ### Univariate Superlevel Counting Function -/

/-- Univariate superlevel counting function `j(ε)`, equal to the number of positive integers `j`
with `ε ^ 2 * lam 1 < lam j` for `ε ∈ (0, 1)` and `0` outside `(0, 1)`. -/
noncomputable def jCount (lam : ℕ+ → ℝ) (ε : ℝ) : ℕ :=
  if ε ∈ Set.Ioo 0 1 then Set.ncard {j : ℕ+ | ε ^ 2 * lam 1 < lam j} else 0

lemma jCount_def (lam : ℕ+ → ℝ) (ε : ℝ) :
    jCount lam ε = if ε ∈ Set.Ioo 0 1 then Set.ncard {j : ℕ+ | ε ^ 2 * lam 1 < lam j} else 0 := by
  rfl

lemma jCount_of_mem_Ioo {lam : ℕ+ → ℝ} {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1) :
    jCount lam ε = Set.ncard {j : ℕ+ | ε ^ 2 * lam 1 < lam j} := by
  rw [jCount_def, ite_eq_left hε]

lemma jCount_eq_zero_of_one_le {lam : ℕ+ → ℝ} {ε : ℝ} (hε : 1 ≤ ε) :
    jCount lam ε = 0 := by
  rw [jCount_def, ite_eq_right fun h ↦ (not_lt_of_ge hε h.2).elim]

lemma jCount_eq_zero_of_nonpos {lam : ℕ+ → ℝ} {ε : ℝ} (hε : ε ≤ 0) :
    jCount lam ε = 0 := by
  rw [jCount_def, ite_eq_right fun h ↦ (not_lt_of_ge hε h.1).elim]

/-- Every term of a non-increasing sequence tending to `0` is nonnegative. -/
theorem lam_nonneg_of_antitone_tendsto_zero {lam : ℕ+ → ℝ} (hanti : Antitone lam)
    (htend : Tendsto lam atTop (𝓝 0)) (j : ℕ+) : 0 ≤ lam j :=
  le_of_tendsto htend (eventually_atTop.mpr ⟨j, fun _ hk ↦ hanti hk⟩)

/-- For a non-increasing sequence `lam` tending to `0` and any `ε ∈ (0, 1)`, the superlevel set
`{j : ℕ+ | ε ^ 2 * lam 1 < lam j}` is finite. -/
theorem finite_superlevel_lam {lam : ℕ+ → ℝ} (hanti : Antitone lam)
    (htend : Tendsto lam atTop (𝓝 0)) {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1) :
    {j : ℕ+ | ε ^ 2 * lam 1 < lam j}.Finite := by
  have hlam1 : 0 ≤ lam 1 := lam_nonneg_of_antitone_tendsto_zero hanti htend 1
  rcases hlam1.eq_or_lt with hzero | hpos
  · have hemp : {j : ℕ+ | ε ^ 2 * lam 1 < lam j} = ∅ := by
      ext j
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt, ← hzero]
      linarith [hanti (one_le : (1 : ℕ+) ≤ j)]
    exact hemp ▸ Set.finite_empty
  · obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.mp htend).2 _
      (mul_pos (sq_pos_of_pos hε.1) hpos))
    refine ((Set.finite_le_nat (N : ℕ)).preimage PNat.coe_injective.injOn).subset fun j hj ↦ ?_
    by_contra hlt
    exact not_lt_of_ge hj.le (hN j ((PNat.coe_le_coe N j).mp (Nat.le_of_not_le hlt)))

/-- When `0 < lam 1` and `ε ∈ (0, 1)`, at least the index `1` lies in the superlevel set, so
`1 ≤ jCount lam ε`. -/
theorem one_le_jCount {lam : ℕ+ → ℝ} (hanti : Antitone lam) (htend : Tendsto lam atTop (𝓝 0))
    (hpos : 0 < lam 1) {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1) :
    1 ≤ jCount lam ε := by
  rw [jCount_of_mem_Ioo hε]
  have h1 : (1 : ℕ+) ∈ {j : ℕ+ | ε ^ 2 * lam 1 < lam j} := by
    simp only [Set.mem_ofPred_eq]
    have hsq : ε ^ 2 < 1 := by nlinarith [hε.1, hε.2]
    nlinarith
  exact Nat.succ_le_of_lt ((Set.ncard_pos (finite_superlevel_lam hanti htend hε)).mpr ⟨1, h1⟩)

/-- The counting function `jCount lam` is non-increasing on `(0, 1)`. -/
theorem antitoneOn_jCount_Ioo {lam : ℕ+ → ℝ} (hanti : Antitone lam)
    (htend : Tendsto lam atTop (𝓝 0)) : AntitoneOn (jCount lam) (Set.Ioo 0 1) := by
  intro ε₁ hε₁ ε₂ hε₂ hle
  rw [jCount_of_mem_Ioo hε₁, jCount_of_mem_Ioo hε₂]
  have hlam1 : 0 ≤ lam 1 := lam_nonneg_of_antitone_tendsto_zero hanti htend 1
  have hsq : ε₁ ^ 2 * lam 1 ≤ ε₂ ^ 2 * lam 1 := by gcongr; exact hε₁.1.le
  exact Set.ncard_le_ncard (fun _ hj ↦ lt_of_le_of_lt hsq hj)
    (finite_superlevel_lam hanti htend hε₁)

/-- Scaling `lam` by a positive constant leaves `jCount` unchanged. -/
@[simp]
theorem jCount_smul {lam : ℕ+ → ℝ} {c : ℝ} (hc : 0 < c) (ε : ℝ) :
    jCount (fun j ↦ c * lam j) ε = jCount lam ε := by
  by_cases hε : ε ∈ Set.Ioo 0 1
  · rw [jCount_of_mem_Ioo hε, jCount_of_mem_Ioo hε]
    congr 1; ext j; simp only [Set.mem_ofPred_eq]
    exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩
  · simp only [jCount_def, ite_eq_right hε]

private lemma ncard_Iic_pnat (M : ℕ+) : Set.ncard (Set.Iic M) = (M : ℕ) := by
  have heq : PNat.val '' (Set.Iic M) = Set.Icc 1 (M : ℕ) := by
    ext k; simp only [Set.mem_image, Set.mem_Icc]
    exact ⟨fun ⟨j, hj, hk⟩ ↦ hk ▸ ⟨PNat.pos j, (PNat.coe_le_coe j M).mpr hj⟩,
      fun ⟨hk1, hkM⟩ ↦ ⟨⟨k, hk1⟩, (PNat.coe_le_coe ⟨k, hk1⟩ M).mp hkM, rfl⟩⟩
  rw [← Set.ncard_image_of_injective _ PNat.coe_injective, heq,
    show (Set.Icc 1 (M : ℕ) : Set ℕ) = ↑(Finset.Icc 1 (M : ℕ)) by simp,
    Set.ncard_coe_finset, Nat.card_Icc]
  omega

/-- For an antitone null sequence and `ε ∈ (0, 1)`, an index `j : ℕ+` satisfies
`(j : ℕ) ≤ jCount lam ε` if and only if `ε ^ 2 * lam 1 < lam j`. -/
theorem le_jCount_iff_lt_lam {lam : ℕ+ → ℝ} (hanti : Antitone lam)
    (htend : Tendsto lam atTop (𝓝 0)) {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1) (j : ℕ+) :
    (j : ℕ) ≤ jCount lam ε ↔ ε ^ 2 * lam 1 < lam j := by
  classical
  have hfin := finite_superlevel_lam hanti htend hε
  rw [jCount_of_mem_Ioo hε]
  rcases Set.eq_empty_or_nonempty {i : ℕ+ | ε ^ 2 * lam 1 < lam i} with hemp | hne
  · rw [hemp, Set.ncard_empty]
    have hjnot : j ∉ {i : ℕ+ | ε ^ 2 * lam 1 < lam i} := by simp [hemp]
    simp only [Set.mem_ofPred_eq] at hjnot
    exact ⟨fun h ↦ absurd h (not_le_of_gt j.pos), fun h ↦ absurd h hjnot⟩
  · have htf : hfin.toFinset.Nonempty := hfin.toFinset_nonempty.mpr hne
    let M : ℕ+ := hfin.toFinset.max' htf
    have hM_mem : ε ^ 2 * lam 1 < lam M := hfin.mem_toFinset.mp (Finset.max'_mem _ htf)
    have hset : {i : ℕ+ | ε ^ 2 * lam 1 < lam i} = Set.Iic M := by
      ext i; simp only [Set.mem_ofPred_eq, Set.mem_Iic]
      exact ⟨fun hi ↦ Finset.le_max' _ _ (hfin.mem_toFinset.mpr hi),
        fun hi ↦ lt_of_lt_of_le hM_mem (hanti hi)⟩
    rw [hset, ncard_Iic_pnat]
    exact (PNat.coe_le_coe j M).trans ⟨fun hi ↦ lt_of_lt_of_le hM_mem (hanti hi),
      fun hi ↦ Finset.le_max' _ _ (hfin.mem_toFinset.mpr hi)⟩

/-- Any index `j ≤ jCount lam ε` satisfies the strict superlevel bound `ε ^ 2 * lam 1 < lam j`. -/
theorem lt_lam_of_le_jCount {lam : ℕ+ → ℝ} (hanti : Antitone lam)
    (htend : Tendsto lam atTop (𝓝 0)) {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1) {j : ℕ+}
    (hj : (j : ℕ) ≤ jCount lam ε) : ε ^ 2 * lam 1 < lam j :=
  (le_jCount_iff_lt_lam hanti htend hε j).mp hj

/-- Any index `j > jCount lam ε` satisfies `lam j ≤ ε ^ 2 * lam 1`. -/
theorem lam_le_of_jCount_lt {lam : ℕ+ → ℝ} (hanti : Antitone lam)
    (htend : Tendsto lam atTop (𝓝 0)) {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1) {j : ℕ+}
    (hj : jCount lam ε < (j : ℕ)) : lam j ≤ ε ^ 2 * lam 1 :=
  le_of_not_gt fun h ↦ not_le_of_gt hj ((le_jCount_iff_lt_lam hanti htend hε j).mpr h)

/-- Representation of `jCount lam ε` as the maximum positive integer `j` satisfying
`ε ^ 2 * lam 1 < lam j`. -/
theorem jCount_eq_sSup {lam : ℕ+ → ℝ} (hanti : Antitone lam) (htend : Tendsto lam atTop (𝓝 0))
    (hpos : 0 < lam 1) {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1) :
    jCount lam ε = sSup {k : ℕ | ∃ j : ℕ+, (j : ℕ) = k ∧ ε ^ 2 * lam 1 < lam j} := by
  have h1 : 1 ≤ jCount lam ε := one_le_jCount hanti htend hpos hε
  have hgreat : IsGreatest {k : ℕ | ∃ j : ℕ+, (j : ℕ) = k ∧ ε ^ 2 * lam 1 < lam j}
      (jCount lam ε) :=
    ⟨⟨⟨jCount lam ε, h1⟩, rfl, lt_lam_of_le_jCount hanti htend hε le_rfl⟩,
      fun _ ⟨j, hj_eq, hj⟩ ↦ hj_eq ▸ (le_jCount_iff_lt_lam hanti htend hε j).mpr hj⟩
  exact hgreat.csSup_eq.symm

/-- For a non-increasing null sequence `lam`, the counting function `jCount lam ε` diverges to `∞`
as `ε → 0⁺` inside `(0, 1)` if and only if every `lam j` is strictly positive. -/
theorem tendsto_jCount_atTop_iff_forall_pos {lam : ℕ+ → ℝ} (hanti : Antitone lam)
    (htend : Tendsto lam atTop (𝓝 0)) :
    Tendsto (jCount lam) (𝓝[Set.Ioo 0 1] 0) atTop ↔ ∀ j : ℕ+, 0 < lam j := by
  refine ⟨fun hdiv j ↦ ?_, fun hpos ↦ tendsto_atTop.mpr fun B ↦ ?_⟩
  · have hne : (𝓝[Set.Ioo (0 : ℝ) 1] 0).NeBot := by
      rw [nhdsWithin_Ioo_eq_nhdsGT zero_lt_one]; infer_instance
    obtain ⟨ε, hεj, hε⟩ := (((tendsto_atTop.mp hdiv) (j : ℕ)).and self_mem_nhdsWithin).exists
    exact lt_of_le_of_lt
      (mul_nonneg (sq_nonneg ε) (lam_nonneg_of_antitone_tendsto_zero hanti htend 1))
      (lt_lam_of_le_jCount hanti htend hε hεj)
  · let j : ℕ+ := ⟨max B 1, by omega⟩
    let δ : ℝ := Real.sqrt (lam j / lam 1)
    have hδ : 0 < δ := Real.sqrt_pos.mpr (div_pos (hpos j) (hpos 1))
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hδ), self_mem_nhdsWithin] with ε hεδ hε
    have hsq : ε ^ 2 < lam j / lam 1 := by
      have hsq' : ε ^ 2 < δ ^ 2 := sq_lt_sq.mpr (by rw [abs_of_pos hε.1, abs_of_pos hδ]; exact hεδ)
      rwa [Real.sq_sqrt (div_nonneg (hpos j).le (hpos 1).le)] at hsq'
    exact le_trans (le_max_left B 1)
      ((le_jCount_iff_lt_lam hanti htend hε j).mpr ((lt_div_iff₀ (hpos 1)).mp hsq))

/-! ### Extended-Real Logarithmic Decay and Counting Characterization -/

/-- Extended-real logarithmic decay ratio `((log (ofReal (lam j))⁻¹).toENNReal)^t / ofReal (log j)`,
evaluating to `⊤` whenever `lam j ≤ 0` and `0 < t`. -/
noncomputable def logDecayRatio (lam : ℕ+ → ℝ) (t : ℝ) (j : ℕ+) : ℝ≥0∞ :=
  (ENNReal.log (ENNReal.ofReal (lam j))⁻¹).toENNReal ^ t / ENNReal.ofReal (Real.log (j : ℝ))

lemma logDecayRatio_def (lam : ℕ+ → ℝ) (t : ℝ) (j : ℕ+) :
    logDecayRatio lam t j =
      (ENNReal.log (ENNReal.ofReal (lam j))⁻¹).toENNReal ^ t /
        ENNReal.ofReal (Real.log (j : ℝ)) := by
  rfl

/-- Extended-real logarithmic decay condition requiring `logDecayRatio lam t j → ⊤` as `j → ∞`. -/
def HasLogDecay (lam : ℕ+ → ℝ) (t : ℝ) : Prop :=
  Tendsto (logDecayRatio lam t) atTop (𝓝 ⊤)

lemma hasLogDecay_def (lam : ℕ+ → ℝ) (t : ℝ) :
    HasLogDecay lam t = Tendsto (logDecayRatio lam t) atTop (𝓝 ⊤) := by
  rfl

@[simp, grind =]
lemma hasLogDecay_iff (lam : ℕ+ → ℝ) (t : ℝ) :
    HasLogDecay lam t ↔ Tendsto (logDecayRatio lam t) atTop (𝓝 ⊤) := by
  rfl

private lemma ofReal_le_logDecayRatio_iff {lam : ℕ+ → ℝ} {t : ℝ} (ht : 0 < t) {j : ℕ+}
    (hj : (2 : ℕ+) ≤ j) {M : ℝ} (hM : 0 < M) :
    ENNReal.ofReal M ≤ logDecayRatio lam t j ↔
      lam j ≤ Real.exp (-(M * Real.log (j : ℝ)) ^ (1 / t)) := by
  have hj1 : (1 : ℝ) < (j : ℝ) := by
    have : (2 : ℕ) ≤ (j : ℕ) := hj
    exact_mod_cast Nat.lt_of_lt_of_le one_lt_two this
  have hlogj : 0 < Real.log (j : ℝ) := Real.log_pos hj1
  set L : ℝ≥0∞ := ENNReal.ofReal (Real.log (j : ℝ))
  rcases le_or_gt (lam j) 0 with hle | hgt
  · have htop : logDecayRatio lam t j = ⊤ := by
      simp only [logDecayRatio_def, ENNReal.ofReal_of_nonpos hle, ENNReal.inv_zero,
        ENNReal.log_top, EReal.toENNReal_top, ENNReal.top_rpow_of_pos ht]
      exact ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top
    rw [htop]
    exact ⟨fun _ ↦ hle.trans (Real.exp_pos _).le, fun _ ↦ le_top⟩
  · have hto : (ENNReal.log (ENNReal.ofReal (lam j))⁻¹).toENNReal =
        ENNReal.ofReal (-Real.log (lam j)) := by
      rw [← ENNReal.ofReal_inv_of_pos hgt, ENNReal.log_ofReal_of_pos (inv_pos.mpr hgt),
        Real.log_inv, EReal.real_coe_toENNReal]
    rw [logDecayRatio_def, hto]
    rcases le_or_gt (-Real.log (lam j)) 0 with hneg | hpos_log
    · rw [ENNReal.ofReal_of_nonpos hneg, ENNReal.zero_rpow_of_pos ht, ENNReal.zero_div]
      have hlam_ge_one : 1 ≤ lam j := by
        have hexp0 := (Real.le_log_iff_exp_le hgt).mp (by linarith : 0 ≤ Real.log (lam j))
        rwa [Real.exp_zero] at hexp0
      have hexp_lt : Real.exp (-(M * Real.log (j : ℝ)) ^ (1 / t)) < 1 :=
        Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (Real.rpow_pos_of_pos (mul_pos hM hlogj) _))
      exact ⟨fun h ↦ absurd ((ENNReal.ofReal_pos.mpr hM).trans_le h) (lt_irrefl 0),
        fun h ↦ absurd (hlam_ge_one.trans h) (not_le_of_gt hexp_lt)⟩
    · rw [ENNReal.ofReal_rpow_of_pos hpos_log, ← ENNReal.ofReal_div_of_pos hlogj,
        ENNReal.ofReal_le_ofReal_iff (div_nonneg (Real.rpow_nonneg hpos_log.le t) hlogj.le),
        le_div_iff₀ hlogj]
      have hML : 0 < M * Real.log (j : ℝ) := mul_pos hM hlogj
      have hrpow_iff :
          M * Real.log (j : ℝ) ≤ (-Real.log (lam j)) ^ t ↔
            (M * Real.log (j : ℝ)) ^ (1 / t) ≤ -Real.log (lam j) := by
        refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
        · calc (M * Real.log (j : ℝ)) ^ (1 / t)
              ≤ ((-Real.log (lam j)) ^ t) ^ (1 / t) :=
                Real.rpow_le_rpow hML.le h (one_div_nonneg.mpr ht.le)
            _ = -Real.log (lam j) := by
                rw [← Real.rpow_mul hpos_log.le, mul_one_div_cancel ht.ne', Real.rpow_one]
        · calc M * Real.log (j : ℝ)
              = ((M * Real.log (j : ℝ)) ^ (1 / t)) ^ t := by
                rw [← Real.rpow_mul hML.le, one_div_mul_cancel ht.ne', Real.rpow_one]
            _ ≤ (-Real.log (lam j)) ^ t :=
                Real.rpow_le_rpow (Real.rpow_nonneg hML.le _) h ht.le
      rw [hrpow_iff]
      exact ⟨fun h ↦ (Real.log_le_iff_le_exp hgt).mp (by linarith),
        fun h ↦ by linarith [(Real.log_le_iff_le_exp hgt).mpr h]⟩

/-- Characterization of `HasLogDecay lam t` via stretched-exponential upper bounds
`lam j ≤ exp (-(M * log j)^(1/t))` eventually for every `M > 0`. -/
theorem hasLogDecay_iff_eventually_le_exp {lam : ℕ+ → ℝ} {t : ℝ} (ht : 0 < t) :
    HasLogDecay lam t ↔
      ∀ M : ℝ, 0 < M →
        ∀ᶠ j : ℕ+ in atTop, lam j ≤ Real.exp (-(M * Real.log (j : ℝ)) ^ (1 / t)) := by
  rw [hasLogDecay_iff, ENNReal.tendsto_nhds_top_iff_nat]
  refine ⟨fun h M hM ↦ ?_, fun h n ↦ ?_⟩
  · obtain ⟨N, hN⟩ := exists_nat_gt M
    filter_upwards [h N, eventually_ge_atTop (2 : ℕ+)] with j hjN hj2
    have hle : ENNReal.ofReal M ≤ logDecayRatio lam t j := by
      have : ENNReal.ofReal M ≤ (N : ℝ≥0∞) :=
        ENNReal.ofReal_natCast N ▸ ENNReal.ofReal_le_ofReal hN.le
      exact this.trans hjN.le
    exact (ofReal_le_logDecayRatio_iff ht hj2 hM).mp hle
  · have hM : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    filter_upwards [h ((n : ℝ) + 1) hM, eventually_ge_atTop (2 : ℕ+)] with j hj hj2
    have hlt : (n : ℝ≥0∞) < ENNReal.ofReal ((n : ℝ) + 1) :=
      ENNReal.ofReal_natCast n ▸ (ENNReal.ofReal_lt_ofReal_iff hM).mpr (by linarith)
    exact hlt.trans_le ((ofReal_le_logDecayRatio_iff ht hj2 hM).mpr hj)

/-- Every finite-rank antitone null sequence (where `lam j₀ = 0` for some `j₀`) satisfies
`HasLogDecay lam t` for all `t > 0`. -/
theorem hasLogDecay_of_exists_eq_zero {lam : ℕ+ → ℝ} (hanti : Antitone lam)
    (htend : Tendsto lam atTop (𝓝 0)) {t : ℝ} (ht : 0 < t) (hz : ∃ j₀ : ℕ+, lam j₀ = 0) :
    HasLogDecay lam t := by
  obtain ⟨j₀, hj₀⟩ := hz
  rw [hasLogDecay_iff_eventually_le_exp ht]
  intro M _
  filter_upwards [eventually_ge_atTop j₀] with j hj
  rw [le_antisymm ((hanti hj).trans_eq hj₀) (lam_nonneg_of_antitone_tendsto_zero hanti htend j)]
  exact (Real.exp_pos _).le

/-- When `lam` is a strictly positive sequence tending to `0` and `0 < t`, `HasLogDecay lam t` is
equivalent to the real-valued limit `(log (1 / lam j)) ^ t / log j → ∞`. -/
theorem hasLogDecay_iff_tendsto_real {lam : ℕ+ → ℝ} (hpos : ∀ j : ℕ+, 0 < lam j)
    (htend : Tendsto lam atTop (𝓝 0)) {t : ℝ} (ht : 0 < t) :
    HasLogDecay lam t ↔
      Tendsto (fun j : ℕ+ ↦ (Real.log (1 / lam j)) ^ t / Real.log (j : ℝ)) atTop atTop := by
  rw [hasLogDecay_iff_eventually_le_exp ht, tendsto_atTop]
  have hev_lt_one : ∀ᶠ j : ℕ+ in atTop, lam j < 1 := (tendsto_order.mp htend).2 1 zero_lt_one
  refine ⟨fun h B ↦ ?_, fun h M hM ↦ ?_⟩
  · let M : ℝ := max B 1
    have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right B 1)
    filter_upwards [h M hM, hev_lt_one, eventually_ge_atTop (2 : ℕ+)] with j hj _ hj2
    have hlogj : 0 < Real.log (j : ℝ) :=
      Real.log_pos (by exact_mod_cast Nat.lt_of_lt_of_le one_lt_two (show 2 ≤ (j : ℕ) from hj2))
    have hlog_lam : (M * Real.log (j : ℝ)) ^ (1 / t) ≤ Real.log (1 / lam j) := by
      rw [one_div (lam j), Real.log_inv]
      linarith [(Real.log_le_iff_le_exp (hpos j)).mpr hj]
    have hpow : M * Real.log (j : ℝ) ≤ (Real.log (1 / lam j)) ^ t := by
      calc M * Real.log (j : ℝ)
          = ((M * Real.log (j : ℝ)) ^ (1 / t)) ^ t := by
            rw [← Real.rpow_mul (mul_pos hM hlogj).le, one_div_mul_cancel ht.ne', Real.rpow_one]
        _ ≤ (Real.log (1 / lam j)) ^ t :=
            Real.rpow_le_rpow (Real.rpow_nonneg (mul_pos hM hlogj).le _) hlog_lam ht.le
    exact (le_max_left B 1).trans ((le_div_iff₀ hlogj).mpr hpow)
  · filter_upwards [h M, hev_lt_one, eventually_ge_atTop (2 : ℕ+)] with j hj hj1 hj2
    have hlogj : 0 < Real.log (j : ℝ) :=
      Real.log_pos (by exact_mod_cast Nat.lt_of_lt_of_le one_lt_two (show 2 ≤ (j : ℕ) from hj2))
    have hlog_pos : 0 < Real.log (1 / lam j) := by
      rw [one_div (lam j), Real.log_inv, neg_pos]; exact Real.log_neg (hpos j) hj1
    have hrpow : (M * Real.log (j : ℝ)) ^ (1 / t) ≤ Real.log (1 / lam j) := by
      calc (M * Real.log (j : ℝ)) ^ (1 / t)
          ≤ ((Real.log (1 / lam j)) ^ t) ^ (1 / t) :=
            Real.rpow_le_rpow (mul_pos hM hlogj).le ((le_div_iff₀ hlogj).mp hj)
              (one_div_nonneg.mpr ht.le)
        _ = Real.log (1 / lam j) := by
            rw [← Real.rpow_mul hlog_pos.le, mul_one_div_cancel ht.ne', Real.rpow_one]
    rw [one_div (lam j), Real.log_inv] at hrpow
    exact (Real.log_le_iff_le_exp (hpos j)).mp (by linarith)

private lemma tendsto_pnat_coe_atTop : Tendsto PNat.val atTop atTop :=
  tendsto_atTop.mpr fun b ↦
    eventually_atTop.mpr ⟨⟨max b 1, by omega⟩, fun k hk ↦
      le_trans (le_max_left b 1) ((PNat.coe_le_coe _ k).mpr hk)⟩

private lemma tendsto_pnat_coe_real_atTop : Tendsto (fun k : ℕ+ ↦ (k : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp tendsto_pnat_coe_atTop

private lemma tendsto_log_pnat_atTop : Tendsto (fun k : ℕ+ ↦ Real.log (k : ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_pnat_coe_real_atTop

private lemma tendsto_log_sub_half_div_log :
    Tendsto (fun k : ℕ+ ↦ Real.log ((k : ℝ) - 1 / 2) / Real.log (k : ℝ)) atTop (𝓝 1) := by
  have h0 : Tendsto (fun k : ℕ+ ↦ (1 : ℝ) / (2 * (k : ℝ))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) tendsto_pnat_coe_real_atTop)
  have h1 : Tendsto (fun k : ℕ+ ↦ (1 : ℝ) - 1 / (2 * (k : ℝ))) atTop (𝓝 1) := by
    convert tendsto_const_nhds.sub h0 using 2; norm_num
  have hlog : Tendsto (fun k : ℕ+ ↦ Real.log (1 - 1 / (2 * (k : ℝ)))) atTop (𝓝 0) := by
    have hcont := (Real.continuousAt_log one_ne_zero).tendsto.comp h1
    rwa [Real.log_one] at hcont
  have hdiv :
      Tendsto (fun k : ℕ+ ↦ 1 + Real.log (1 - 1 / (2 * (k : ℝ))) / Real.log (k : ℝ))
        atTop (𝓝 1) := by
    convert tendsto_const_nhds.add (hlog.div_atTop tendsto_log_pnat_atTop) using 2; norm_num
  refine hdiv.congr' ?_
  filter_upwards [eventually_ge_atTop (2 : ℕ+)] with k hk
  have hk_ge2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show (2 : ℕ) ≤ (k : ℕ) from hk)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hlogk_ne : Real.log (k : ℝ) ≠ 0 := (Real.log_pos (by linarith)).ne'
  have hfactor : (k : ℝ) - 1 / 2 = (k : ℝ) * (1 - 1 / (2 * (k : ℝ))) := by field_simp
  have hfac_pos : 0 < 1 - 1 / (2 * (k : ℝ)) := by
    have : 1 / (2 * (k : ℝ)) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  rw [hfactor, Real.log_mul hk_pos.ne' hfac_pos.ne', add_div, div_self hlogk_ne]

private lemma tendsto_log_inv_nhdsGT_zero :
    Tendsto (fun ε : ℝ ↦ Real.log ε⁻¹) (𝓝[>] 0) atTop :=
  Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero

private lemma tendsto_jCount_of_eventually_le_exp {lam : ℕ+ → ℝ} (hanti : Antitone lam)
    (htend : Tendsto lam atTop (𝓝 0)) {t : ℝ} (ht : 0 < t)
    (hdecay : ∀ M : ℝ, 0 < M →
      ∀ᶠ j : ℕ+ in atTop, lam j ≤ Real.exp (-(M * Real.log (j : ℝ)) ^ (1 / t))) :
    Tendsto (fun ε : ℝ ↦ Real.log (jCount lam ε : ℝ) / (Real.log ε⁻¹) ^ t) (𝓝[>] 0) (𝓝 0) := by
  have hlam1_nn : 0 ≤ lam 1 := lam_nonneg_of_antitone_tendsto_zero hanti htend 1
  rcases hlam1_nn.eq_or_lt with hzero | hpos1
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
    have hj0 : jCount lam ε = 0 := by
      rw [jCount_of_mem_Ioo hε]
      have hemp : {j : ℕ+ | ε ^ 2 * lam 1 < lam j} = ∅ := by
        ext j
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt, ← hzero]
        linarith [hanti (one_le : (1 : ℕ+) ≤ j)]
      rw [hemp, Set.ncard_empty]
    simp [hj0]
  · rw [Metric.tendsto_nhds]
    intro δ hδ
    let M : ℝ := 2 ^ (t + 1) / δ
    have hM : 0 < M := div_pos (Real.rpow_pos_of_pos zero_lt_two _) hδ
    obtain ⟨J, hJ⟩ := eventually_atTop.mp (hdecay M hM)
    let J₂ : ℕ+ := max J 2
    have hlog_inv : Tendsto (fun ε : ℝ ↦ Real.log ε⁻¹) (𝓝[>] 0) atTop := tendsto_log_inv_nhdsGT_zero
    have hterm1 : Tendsto (fun ε : ℝ ↦ Real.log (J₂ : ℝ) / (Real.log ε⁻¹) ^ t) (𝓝[>] 0) (𝓝 0) :=
      tendsto_const_nhds.div_atTop ((tendsto_rpow_atTop ht).comp hlog_inv)
    have hbase : Tendsto (fun ε : ℝ ↦ 2 - Real.log (lam 1) / Real.log ε⁻¹) (𝓝[>] 0) (𝓝 2) := by
      simpa using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hlog_inv)
    have hterm2 :
        Tendsto (fun ε : ℝ ↦ (2 - Real.log (lam 1) / Real.log ε⁻¹) ^ t / M)
          (𝓝[>] 0) (𝓝 (δ / 2)) := by
      have hlim_val : 2 ^ t / M = δ / 2 := by
        simp only [M]; rw [div_div_eq_mul_div, Real.rpow_add zero_lt_two, Real.rpow_one]; field_simp
      rw [← hlim_val]
      exact ((Real.continuousAt_rpow_const 2 t (Or.inl two_ne_zero)).tendsto.comp hbase).div_const M
    have hev3 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < 2 * Real.log ε⁻¹ - Real.log (lam 1) :=
      ((tendsto_atTop.mp hlog_inv) (Real.log (lam 1) / 2 + 1)).mono fun _ h ↦ by linarith
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one, (tendsto_order.mp hterm1).2 δ hδ,
      (tendsto_order.mp hterm2).2 δ (half_lt_self hδ), hev3] with ε hε h1 h2 h3
    have hj1 : 1 ≤ jCount lam ε := one_le_jCount hanti htend hpos1 hε
    have hloginv_pos : 0 < Real.log ε⁻¹ := Real.log_pos ((one_lt_inv₀ hε.1).mpr hε.2)
    have hdenom_pos : 0 < (Real.log ε⁻¹) ^ t := Real.rpow_pos_of_pos hloginv_pos t
    have hratio_nn : 0 ≤ Real.log (jCount lam ε : ℝ) / (Real.log ε⁻¹) ^ t :=
      div_nonneg (Real.log_nonneg (by exact_mod_cast hj1)) hdenom_pos.le
    let K : ℝ := max (J₂ : ℝ) (Real.exp ((2 * Real.log ε⁻¹ - Real.log (lam 1)) ^ t / M))
    have hj_le_K : (jCount lam ε : ℝ) ≤ K := by
      by_contra hgt; push Not at hgt
      let j : ℕ+ := ⟨jCount lam ε, hj1⟩
      have hlt_lam : ε ^ 2 * lam 1 < lam j := lt_lam_of_le_jCount hanti htend hε le_rfl
      have hJ₂_lt : (J₂ : ℝ) < (j : ℝ) := lt_of_le_of_lt (le_max_left _ _) hgt
      have hJj : J ≤ j := le_trans (le_max_left J 2)
        ((PNat.coe_le_coe J₂ j).mp (Nat.le_of_lt (by exact_mod_cast hJ₂_lt)))
      have hexp_lt : Real.exp ((2 * Real.log ε⁻¹ - Real.log (lam 1)) ^ t / M) < (j : ℝ) :=
        lt_of_le_of_lt (le_max_right _ _) hgt
      have hlog_gt : (2 * Real.log ε⁻¹ - Real.log (lam 1)) ^ t / M < Real.log (j : ℝ) := by
        have := Real.log_lt_log (Real.exp_pos _) hexp_lt
        rwa [Real.log_exp] at this
      have hmul_gt : (2 * Real.log ε⁻¹ - Real.log (lam 1)) ^ t < M * Real.log (j : ℝ) := by
        linarith [(div_lt_iff₀ hM).mp hlog_gt]
      have hrpow_gt : 2 * Real.log ε⁻¹ - Real.log (lam 1) < (M * Real.log (j : ℝ)) ^ (1 / t) := by
        calc 2 * Real.log ε⁻¹ - Real.log (lam 1)
            = ((2 * Real.log ε⁻¹ - Real.log (lam 1)) ^ t) ^ (1 / t) := by
              rw [← Real.rpow_mul h3.le, mul_one_div_cancel ht.ne', Real.rpow_one]
          _ < (M * Real.log (j : ℝ)) ^ (1 / t) :=
              Real.rpow_lt_rpow (Real.rpow_nonneg h3.le t) hmul_gt (one_div_pos.mpr ht)
      have hexp_eq : Real.exp (Real.log (lam 1) - 2 * Real.log ε⁻¹) = ε ^ 2 * lam 1 := by
        have : Real.log (lam 1) - 2 * Real.log ε⁻¹ = Real.log (ε ^ 2 * lam 1) := by
          rw [Real.log_mul (sq_pos_of_pos hε.1).ne' hpos1.ne', Real.log_pow, Real.log_inv]; ring
        rw [this, Real.exp_log (mul_pos (sq_pos_of_pos hε.1) hpos1)]
      have hcontra : lam j < ε ^ 2 * lam 1 :=
        (hJ j hJj).trans_lt ((Real.exp_lt_exp.mpr (by linarith)).trans_eq hexp_eq)
      exact not_lt_of_ge hcontra.le hlt_lam
    have hlog_ub :
        Real.log (jCount lam ε : ℝ) ≤
          max (Real.log (J₂ : ℝ)) ((2 * Real.log ε⁻¹ - Real.log (lam 1)) ^ t / M) := by
      have hlogK := Real.log_le_log (by positivity) hj_le_K
      rcases le_total (J₂ : ℝ)
        (Real.exp ((2 * Real.log ε⁻¹ - Real.log (lam 1)) ^ t / M)) with hle | hle
      · have hlog_le := Real.log_le_log (by positivity) hle
        rw [Real.log_exp] at hlog_le
        simpa only [K, max_eq_right hle, Real.log_exp, max_eq_right hlog_le] using hlogK
      · have hlog_ge := Real.log_le_log (Real.exp_pos _) hle
        rw [Real.log_exp] at hlog_ge
        simpa only [K, max_eq_left hle, max_eq_left hlog_ge] using hlogK
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hratio_nn]
    have hdiv_le := div_le_div_of_nonneg_right hlog_ub hdenom_pos.le
    rcases le_total (Real.log (J₂ : ℝ))
      ((2 * Real.log ε⁻¹ - Real.log (lam 1)) ^ t / M) with hle | hle
    · rw [max_eq_right hle] at hdiv_le
      have hrew :
          ((2 * Real.log ε⁻¹ - Real.log (lam 1)) ^ t / M) / (Real.log ε⁻¹) ^ t =
            (2 - Real.log (lam 1) / Real.log ε⁻¹) ^ t / M := by
        rw [div_right_comm, ← Real.div_rpow h3.le hloginv_pos.le t]
        congr 2; rw [sub_div, mul_div_cancel_right₀ _ hloginv_pos.ne']
      exact (hdiv_le.trans_eq hrew).trans_lt h2
    · rw [max_eq_left hle] at hdiv_le
      exact hdiv_le.trans_lt h1

private lemma eventually_le_exp_of_tendsto_jCount {lam : ℕ+ → ℝ} (hanti : Antitone lam)
    (htend : Tendsto lam atTop (𝓝 0)) {t : ℝ} (ht : 0 < t)
    (hlim : Tendsto (fun ε : ℝ ↦ Real.log (jCount lam ε : ℝ) / (Real.log ε⁻¹) ^ t)
      (𝓝[>] 0) (𝓝 0)) {M : ℝ} (hM : 0 < M) :
    ∀ᶠ j : ℕ+ in atTop, lam j ≤ Real.exp (-(M * Real.log (j : ℝ)) ^ (1 / t)) := by
  have hlam1_nn : 0 ≤ lam 1 := lam_nonneg_of_antitone_tendsto_zero hanti htend 1
  rcases hlam1_nn.eq_or_lt with hzero | hpos1
  · filter_upwards with k
    exact ((hanti (one_le : (1 : ℕ+) ≤ k)).trans_eq hzero.symm).trans (Real.exp_pos _).le
  · let η : ℝ := 1 / M
    have hη : 0 < η := one_div_pos.mpr hM
    let u : ℕ+ → ℝ := fun k ↦ (Real.log ((k : ℝ) - 1 / 2) / η) ^ (1 / t)
    let εSeq : ℕ+ → ℝ := fun k ↦ Real.exp (-u k)
    have hu_atTop : Tendsto u atTop atTop :=
      (tendsto_rpow_atTop (one_div_pos.mpr ht)).comp
        (Tendsto.atTop_div_const hη
          (Real.tendsto_log_atTop.comp
            (tendsto_atTop_add_const_right atTop (-(1 / 2 : ℝ)) tendsto_pnat_coe_real_atTop)))
    have hε_nhdsGT : Tendsto εSeq atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within εSeq
        (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hu_atTop))
        (Eventually.of_forall fun _ ↦ Real.exp_pos _)
    have hev_η :
        ∀ᶠ k : ℕ+ in atTop,
          Real.log (jCount lam (εSeq k) : ℝ) / (Real.log (εSeq k)⁻¹) ^ t < η :=
      (tendsto_order.mp (hlim.comp hε_nhdsGT)).2 η hη
    have hM_pos_rpow : 0 < M ^ (1 / t) := Real.rpow_pos_of_pos hM _
    have hlhs :
        Tendsto (fun k : ℕ+ ↦ M ^ (1 / t) + Real.log (lam 1) / (Real.log (k : ℝ)) ^ (1 / t))
          atTop (𝓝 (M ^ (1 / t))) := by
      simpa using tendsto_const_nhds.add
        (tendsto_const_nhds.div_atTop
          ((tendsto_rpow_atTop (one_div_pos.mpr ht)).comp tendsto_log_pnat_atTop))
    have hrhs :
        Tendsto
          (fun k : ℕ+ ↦
            2 * M ^ (1 / t) * (Real.log ((k : ℝ) - 1 / 2) / Real.log (k : ℝ)) ^ (1 / t))
          atTop (𝓝 (2 * M ^ (1 / t))) := by
      have hrpow_one :=
        (Real.continuousAt_rpow_const 1 (1 / t) (Or.inl one_ne_zero)).tendsto.comp
          tendsto_log_sub_half_div_log
      rw [Real.one_rpow] at hrpow_one
      simpa using hrpow_one.const_mul (2 * M ^ (1 / t))
    have hev_cmp :
        ∀ᶠ k : ℕ+ in atTop,
          M ^ (1 / t) + Real.log (lam 1) / (Real.log (k : ℝ)) ^ (1 / t) <
            2 * M ^ (1 / t) * (Real.log ((k : ℝ) - 1 / 2) / Real.log (k : ℝ)) ^ (1 / t) :=
      (((tendsto_order.mp hlhs).2 _ (by linarith : M ^ (1 / t) < (3 / 2) * M ^ (1 / t))).and
        ((tendsto_order.mp hrhs).1 _
          (by linarith : (3 / 2) * M ^ (1 / t) < 2 * M ^ (1 / t)))).mono
        fun _ ⟨ha, hb⟩ ↦ ha.trans hb
    filter_upwards [hev_η, hev_cmp, eventually_ge_atTop (2 : ℕ+)] with k hk_η hk_cmp hk2
    have hk_ge2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show (2 : ℕ) ≤ (k : ℕ) from hk2)
    have hlog_sub_pos : 0 < Real.log ((k : ℝ) - 1 / 2) := Real.log_pos (by linarith)
    have hlog_k_pos : 0 < Real.log (k : ℝ) := Real.log_pos (by linarith)
    have hu_pos : 0 < u k := Real.rpow_pos_of_pos (div_pos hlog_sub_pos hη) _
    have hε_mem : εSeq k ∈ Set.Ioo 0 1 :=
      ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hu_pos)⟩
    have hloginv : Real.log (εSeq k)⁻¹ = u k := by
      simp only [εSeq, ← Real.exp_neg, neg_neg, Real.log_exp]
    have hut : (u k) ^ t = Real.log ((k : ℝ) - 1 / 2) / η := by
      simp only [u]
      rw [← Real.rpow_mul (div_pos hlog_sub_pos hη).le, one_div_mul_cancel ht.ne', Real.rpow_one]
    have hlog_lt : Real.log (jCount lam (εSeq k) : ℝ) < Real.log ((k : ℝ) - 1 / 2) := by
      rw [hloginv, hut] at hk_η
      have := (div_lt_iff₀ (div_pos hlog_sub_pos hη)).mp hk_η
      linarith [mul_div_cancel₀ (Real.log ((k : ℝ) - 1 / 2)) hη.ne']
    have hj1 : 1 ≤ jCount lam (εSeq k) := one_le_jCount hanti htend hpos1 hε_mem
    have hj_lt_sub : (jCount lam (εSeq k) : ℝ) < (k : ℝ) - 1 / 2 :=
      (Real.log_lt_log_iff (by positivity) (by linarith)).mp hlog_lt
    have hj_lt_k : jCount lam (εSeq k) < (k : ℕ) := by
      exact_mod_cast (by linarith : (jCount lam (εSeq k) : ℝ) < (k : ℝ))
    refine (lam_le_of_jCount_lt hanti htend hε_mem hj_lt_k).trans ?_
    have hrew_lhs : (εSeq k) ^ 2 * lam 1 = Real.exp (-2 * u k + Real.log (lam 1)) := by
      rw [Real.exp_add, Real.exp_log hpos1]; congr 1
      simp only [εSeq, sq, ← Real.exp_add]; ring_nf
    rw [hrew_lhs, Real.exp_le_exp]
    have hlogk_rpow_pos : 0 < (Real.log (k : ℝ)) ^ (1 / t) := Real.rpow_pos_of_pos hlog_k_pos _
    have hmul := mul_lt_mul_of_pos_right hk_cmp hlogk_rpow_pos
    have hlhs_eq :
        (M ^ (1 / t) + Real.log (lam 1) / (Real.log (k : ℝ)) ^ (1 / t)) *
          (Real.log (k : ℝ)) ^ (1 / t) =
          (M * Real.log (k : ℝ)) ^ (1 / t) + Real.log (lam 1) := by
      rw [add_mul, div_mul_cancel₀ _ hlogk_rpow_pos.ne', Real.mul_rpow hM.le hlog_k_pos.le]
    have hrhs_eq :
        2 * M ^ (1 / t) * (Real.log ((k : ℝ) - 1 / 2) / Real.log (k : ℝ)) ^ (1 / t) *
          (Real.log (k : ℝ)) ^ (1 / t) = 2 * u k := by
      rw [mul_assoc, ← Real.mul_rpow (div_pos hlog_sub_pos hlog_k_pos).le hlog_k_pos.le,
        div_mul_cancel₀ _ hlog_k_pos.ne', mul_assoc, ← Real.mul_rpow hM.le hlog_sub_pos.le]
      simp only [u, η]; congr 2; field_simp
    linarith

/-- For a non-increasing sequence `lam` tending to `0` and any `t > 0`, `HasLogDecay lam t` holds
if and only if `log (jCount lam ε) / (log ε⁻¹) ^ t → 0` as `ε → 0⁺`. -/
theorem hasLogDecay_iff_tendsto_jCount {lam : ℕ+ → ℝ} (hanti : Antitone lam)
    (htend : Tendsto lam atTop (𝓝 0)) {t : ℝ} (ht : 0 < t) :
    HasLogDecay lam t ↔
      Tendsto (fun ε : ℝ ↦ Real.log (jCount lam ε : ℝ) / (Real.log ε⁻¹) ^ t) (𝓝[>] 0) (𝓝 0) := by
  rw [hasLogDecay_iff_eventually_le_exp ht]
  exact ⟨tendsto_jCount_of_eventually_le_exp hanti htend ht,
    fun hlim _ hM ↦ eventually_le_exp_of_tendsto_jCount hanti htend ht hlim hM⟩

/-- Variant of `hasLogDecay_iff_tendsto_jCount` along the filter `𝓝[Set.Ioo 0 1] 0`. -/
theorem hasLogDecay_iff_tendsto_jCount_Ioo {lam : ℕ+ → ℝ} (hanti : Antitone lam)
    (htend : Tendsto lam atTop (𝓝 0)) {t : ℝ} (ht : 0 < t) :
    HasLogDecay lam t ↔
      Tendsto (fun ε : ℝ ↦ Real.log (jCount lam ε : ℝ) / (Real.log ε⁻¹) ^ t)
        (𝓝[Set.Ioo 0 1] 0) (𝓝 0) := by
  rw [nhdsWithin_Ioo_eq_nhdsGT zero_lt_one]
  exact hasLogDecay_iff_tendsto_jCount hanti htend ht

/-- Scaling `lam` by a positive constant preserves `HasLogDecay`. -/
theorem hasLogDecay_smul_iff {lam : ℕ+ → ℝ} (hanti : Antitone lam)
    (htend : Tendsto lam atTop (𝓝 0)) {c : ℝ} (hc : 0 < c) {t : ℝ} (ht : 0 < t) :
    HasLogDecay (fun j ↦ c * lam j) t ↔ HasLogDecay lam t := by
  have hanti' : Antitone (fun j ↦ c * lam j) :=
    fun _ _ h ↦ mul_le_mul_of_nonneg_left (hanti h) hc.le
  have htend' : Tendsto (fun j ↦ c * lam j) atTop (𝓝 0) := by simpa using htend.const_mul c
  rw [hasLogDecay_iff_tendsto_jCount hanti' htend' ht,
    hasLogDecay_iff_tendsto_jCount hanti htend ht]
  simp only [jCount_smul hc]

/-! ### Normalized Ratio `b(x)` and Sharp Uniform Boundedness on `(0, r]` -/

/-- Normalized logarithmic counting ratio `b(x) = log⁺ (jCount lam x) / (log x⁻¹) ^ t`. -/
noncomputable def bRatio (lam : ℕ+ → ℝ) (t : ℝ) (x : ℝ) : ℝ :=
  Real.posLog (jCount lam x : ℝ) / (Real.log x⁻¹) ^ t

lemma bRatio_def (lam : ℕ+ → ℝ) (t : ℝ) (x : ℝ) :
    bRatio lam t x = Real.posLog (jCount lam x : ℝ) / (Real.log x⁻¹) ^ t := by
  rfl

/-- Because `jCount lam x` is a natural number, `Real.posLog` agrees unconditionally with
`Real.log` in `bRatio`. -/
theorem bRatio_eq_log_div (lam : ℕ+ → ℝ) (t : ℝ) (x : ℝ) :
    bRatio lam t x = Real.log (jCount lam x : ℝ) / (Real.log x⁻¹) ^ t := by
  rw [bRatio_def, Real.log_of_nat_eq_posLog]

/-- For every `x ∈ (0, 1)`, `log (jCount lam x) = bRatio lam t x * (log x⁻¹) ^ t`. -/
theorem log_jCount_eq_bRatio_mul {lam : ℕ+ → ℝ} (t : ℝ) {x : ℝ} (hx : x ∈ Set.Ioo 0 1) :
    Real.log (jCount lam x : ℝ) = bRatio lam t x * (Real.log x⁻¹) ^ t := by
  have hpow : (Real.log x⁻¹) ^ t ≠ 0 :=
    (Real.rpow_pos_of_pos (Real.log_pos ((one_lt_inv₀ hx.1).mpr hx.2)) t).ne'
  rw [bRatio_eq_log_div, div_mul_cancel₀ _ hpow]

/-- Under `HasLogDecay lam t`, the ratio `bRatio lam t x` tends to `0` as `x → 0⁺`. -/
theorem tendsto_bRatio_nhdsGT_zero {lam : ℕ+ → ℝ} (hanti : Antitone lam)
    (htend : Tendsto lam atTop (𝓝 0)) {t : ℝ} (ht : 0 < t) (hdecay : HasLogDecay lam t) :
    Tendsto (bRatio lam t) (𝓝[>] 0) (𝓝 0) :=
  ((hasLogDecay_iff_tendsto_jCount hanti htend ht).mp hdecay).congr fun x ↦
    (bRatio_eq_log_div lam t x).symm

/-- Under `HasLogDecay lam t`, for every `r ∈ (0, 1)`, `bRatio lam t` is nonnegative and uniformly
bounded on `(0, r]`. -/
theorem exists_bdd_bRatio_on_Ioc {lam : ℕ+ → ℝ} (hanti : Antitone lam)
    (htend : Tendsto lam atTop (𝓝 0)) {t : ℝ} (ht : 0 < t) (hdecay : HasLogDecay lam t)
    {r : ℝ} (hr : r ∈ Set.Ioo 0 1) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ Set.Ioc 0 r, 0 ≤ bRatio lam t x ∧ bRatio lam t x ≤ M := by
  have hev := (tendsto_order.mp (tendsto_bRatio_nhdsGT_zero hanti htend ht hdecay)).2 1 zero_lt_one
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hev)
  let δ₀ : ℝ := min (δ / 2) r
  have hδ₀_mem : δ₀ ∈ Set.Ioo 0 1 :=
    ⟨lt_min (half_pos hδ_pos) hr.1, (min_le_right _ _).trans_lt hr.2⟩
  have hlog_r : 0 < Real.log r⁻¹ := Real.log_pos ((one_lt_inv₀ hr.1).mpr hr.2)
  have hpow_r : 0 < (Real.log r⁻¹) ^ t := Real.rpow_pos_of_pos hlog_r t
  let M : ℝ := max 1 (Real.posLog (jCount lam δ₀ : ℝ) / (Real.log r⁻¹) ^ t)
  refine ⟨M, zero_le_one.trans (le_max_left _ _), fun x hx ↦ ?_⟩
  have hx_mem : x ∈ Set.Ioo 0 1 := ⟨hx.1, hx.2.trans_lt hr.2⟩
  have hpow_x : 0 < (Real.log x⁻¹) ^ t :=
    Real.rpow_pos_of_pos (Real.log_pos ((one_lt_inv₀ hx_mem.1).mpr hx_mem.2)) t
  refine ⟨by rw [bRatio_def]; exact div_nonneg Real.posLog_nonneg hpow_x.le, ?_⟩
  rcases lt_or_ge x δ₀ with hlt | hge
  · have hdist : dist x 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hx.1]
      exact hlt.trans_le ((min_le_left _ _).trans (half_le_self hδ_pos.le))
    exact (hδ hdist hx.1).le.trans (le_max_left _ _)
  · have hj_le : jCount lam x ≤ jCount lam δ₀ :=
      antitoneOn_jCount_Ioo hanti htend hδ₀_mem hx_mem hge
    have hneg1 : (-1 : ℝ) ≤ (jCount lam x : ℝ) := by
      linarith [Nat.cast_nonneg (α := ℝ) (jCount lam x)]
    have hnum_le : Real.posLog (jCount lam x : ℝ) ≤ Real.posLog (jCount lam δ₀ : ℝ) :=
      Real.posLog_le_posLog hneg1 (by exact_mod_cast hj_le)
    have hden_ge : (Real.log r⁻¹) ^ t ≤ (Real.log x⁻¹) ^ t :=
      Real.rpow_le_rpow hlog_r.le (Real.log_le_log (inv_pos.mpr hr.1) (inv_anti₀ hx.1 hx.2)) ht.le
    rw [bRatio_def]
    exact (div_le_div₀ Real.posLog_nonneg hnum_le hpow_r hden_ge).trans (le_max_right _ _)

/-! ### Multi-Index Product Superlevel Bound and Falling Factorials -/

/-- Truncation index `a_ε(d)` bounding the number of coordinates strictly exceeding the top
multiplicity `m` in any `d`-tuple belonging to the product superlevel set. -/
noncomputable def seqTruncIndex (lam : ℕ+ → ℝ) (m : ℕ+) (ε : ℝ) (d : ℕ+) : ℕ :=
  if lam (m + 1) ≤ 0 then 0
  else min (d : ℕ) (Nat.ceil (Real.log (ε ^ (-2 : ℝ)) / Real.log ((lam (m + 1) / lam 1)⁻¹)) - 1)

lemma seqTruncIndex_def (lam : ℕ+ → ℝ) (m : ℕ+) (ε : ℝ) (d : ℕ+) :
    seqTruncIndex lam m ε d =
      if lam (m + 1) ≤ 0 then 0
      else min (d : ℕ)
        (Nat.ceil (Real.log (ε ^ (-2 : ℝ)) / Real.log ((lam (m + 1) / lam 1)⁻¹)) - 1) := by
  rfl

/-- The truncation index `seqTruncIndex lam m ε d` never exceeds the dimension `d`. -/
theorem seqTruncIndex_le_dim (lam : ℕ+ → ℝ) (m : ℕ+) (ε : ℝ) (d : ℕ+) :
    seqTruncIndex lam m ε d ≤ (d : ℕ) := by
  rw [seqTruncIndex_def]; split_ifs
  · exact Nat.zero_le _
  · exact min_le_left _ _

lemma seqTruncIndex_eq_zero_of_nonpos {lam : ℕ+ → ℝ} {m : ℕ+} (h : lam (m + 1) ≤ 0) (ε : ℝ)
    (d : ℕ+) : seqTruncIndex lam m ε d = 0 := by
  rw [seqTruncIndex_def, ite_eq_left h]

lemma seqTruncIndex_eq_min_ceil_sub_one_of_pos {lam : ℕ+ → ℝ} {m : ℕ+} (h : 0 < lam (m + 1))
    (ε : ℝ) (d : ℕ+) :
    seqTruncIndex lam m ε d =
      min (d : ℕ)
        (Nat.ceil (Real.log (ε ^ (-2 : ℝ)) / Real.log ((lam (m + 1) / lam 1)⁻¹)) - 1) := by
  rw [seqTruncIndex_def, ite_eq_right h.not_ge]

/-- When `0 < lam (m + 1) < lam 1` and `ε ∈ (0, 1)`, the ceiling in `seqTruncIndex` is at least `1`,
preventing truncated-subtraction degeneracy at `Nat.ceil (...) - 1`. -/
theorem one_le_ceil_log_ratio {lam : ℕ+ → ℝ} {m : ℕ+} (hpos : 0 < lam (m + 1))
    (hlt : lam (m + 1) < lam 1) {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1) :
    1 ≤ Nat.ceil (Real.log (ε ^ (-2 : ℝ)) / Real.log ((lam (m + 1) / lam 1)⁻¹)) := by
  have h1pos : 0 < lam 1 := hpos.trans hlt
  have hden : 0 < Real.log ((lam (m + 1) / lam 1)⁻¹) :=
    Real.log_pos ((one_lt_inv₀ (div_pos hpos h1pos)).mpr ((div_lt_one h1pos).mpr hlt))
  have hnum : 0 < Real.log (ε ^ (-2 : ℝ)) :=
    Real.log_pos (Real.one_lt_rpow_of_pos_of_lt_one_of_neg hε.1 hε.2 (by norm_num))
  exact Nat.succ_le_of_lt (Nat.ceil_pos.mpr (div_pos hnum hden))

private lemma prod_le_pow_card_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℝ) (c : ℝ)
    (hf0 : ∀ i ∈ s, 0 ≤ f i) (hfc : ∀ i ∈ s, f i ≤ c) :
    ∏ i ∈ s, f i ≤ c ^ s.card :=
  (Finset.prod_le_prod₀ hf0 hfc).trans_eq (Finset.prod_const c)

private lemma descFactorial_le_factorial_of_le {n k : ℕ} (hk : k ≤ n) :
    n.descFactorial k ≤ n.factorial := by
  rw [← Nat.factorial_mul_descFactorial hk]
  exact Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)

private lemma ncard_superlevel_prod_eq_pow_of_nonpos {lam : ℕ+ → ℝ} (hanti : Antitone lam)
    (htend : Tendsto lam atTop (𝓝 0)) (hpos : 0 < lam 1) {m : ℕ+}
    (hm_eq : ∀ j ≤ m, lam j = lam 1) (hm_le : lam (m + 1) ≤ 0) (d : ℕ+)
    {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1) :
    Set.ncard {bsj : Fin d → ℕ+ | ε ^ 2 * (lam 1) ^ (d : ℕ) < ∏ k : Fin d, lam (bsj k)} =
      (m : ℕ) ^ (d : ℕ) := by
  have hset :
      {bsj : Fin d → ℕ+ | ε ^ 2 * (lam 1) ^ (d : ℕ) < ∏ k : Fin d, lam (bsj k)} =
        {bsj : Fin d → ℕ+ | ∀ k : Fin d, bsj k ≤ m} := by
    ext bsj; simp only [Set.mem_ofPred_eq]
    refine ⟨fun h k ↦ ?_, fun h ↦ ?_⟩
    · by_contra hgt; push Not at hgt
      have hzero : lam (bsj k) = 0 := le_antisymm ((hanti hgt).trans hm_le)
        (lam_nonneg_of_antitone_tendsto_zero hanti htend (bsj k))
      rw [Finset.prod_eq_zero (Finset.mem_univ k) hzero] at h
      exact not_lt_of_ge (mul_nonneg (sq_nonneg ε) (pow_nonneg hpos.le _)) h
    · have hprod : (∏ k : Fin d, lam (bsj k)) = (lam 1) ^ (d : ℕ) := by
        calc (∏ k : Fin d, lam (bsj k))
            = ∏ _k : Fin d, lam 1 := Finset.prod_congr rfl fun k _ ↦ hm_eq (bsj k) (h k)
          _ = (lam 1) ^ (d : ℕ) := by simp
      rw [hprod]
      have hsq : ε ^ 2 < 1 := by nlinarith [hε.1, hε.2]
      exact (mul_lt_of_lt_one_left (pow_pos hpos _) hsq)
  rw [hset, ← Nat.card_coe_set_eq]
  let equivFin : ↑{bsj : Fin d → ℕ+ | ∀ k : Fin d, bsj k ≤ m} ≃ (Fin d → Fin (m : ℕ)) :=
    { toFun := fun ⟨bsj, hbsj⟩ k ↦
        ⟨(bsj k : ℕ) - 1, by
          have hle := (PNat.coe_le_coe (bsj k) m).mpr (hbsj k)
          have hp := (bsj k).pos
          omega⟩
      invFun := fun f ↦
        ⟨fun k ↦ ⟨(f k : ℕ) + 1, Nat.succ_pos _⟩, fun k ↦ by
          apply (PNat.coe_le_coe _ m).mp
          exact Nat.succ_le_of_lt (f k).isLt⟩
      left_inv := fun ⟨bsj, _⟩ ↦ by
        apply Subtype.ext; funext k; apply PNat.coe_injective
        change ((bsj k : ℕ) - 1) + 1 = (bsj k : ℕ)
        have hp := (bsj k).pos; omega
      right_inv := fun f ↦ by ext k; simp }
  rw [Nat.card_congr equivFin, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin]

private lemma sortDesc_tail_le_of_superlevel {lam : ℕ+ → ℝ} (hanti : Antitone lam)
    (htend : Tendsto lam atTop (𝓝 0)) (hpos : 0 < lam 1) {m : ℕ+}
    (hm_pos : 0 < lam (m + 1)) (hm_lt : lam (m + 1) < lam 1) {d : ℕ+}
    {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1) {bsj : Fin d → ℕ+}
    (hbsj : ε ^ 2 * (lam 1) ^ (d : ℕ) < ∏ k : Fin d, lam (bsj k))
    {i : Fin d} (hi : seqTruncIndex lam m ε d ≤ (i : ℕ)) :
    bsj (Tuple.sortDesc bsj i) ≤ m := by
  by_contra hgt; push Not at hgt
  have hm1 : m + 1 ≤ bsj (Tuple.sortDesc bsj i) := hgt
  let a := seqTruncIndex lam m ε d
  let lam' : ℕ+ → ℝ := fun j ↦ lam j / lam 1
  have hlam'_nn : ∀ j, 0 ≤ lam' j := fun j ↦
    div_nonneg (lam_nonneg_of_antitone_tendsto_zero hanti htend j) hpos.le
  have hlam'_le1 : ∀ j, lam' j ≤ 1 := fun j ↦
    (div_le_one hpos).mpr (hanti (one_le : (1 : ℕ+) ≤ j))
  let π := Tuple.sortDesc bsj
  have hdesc : Antitone (bsj ∘ π) := Tuple.antitone_sortDesc bsj
  have hprod_gt : ε ^ 2 < ∏ r : Fin d, lam' (bsj (π r)) := by
    rw [Equiv.prod_comp π (fun k ↦ lam' (bsj k))]
    simp only [lam', Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact (lt_div_iff₀ (pow_pos hpos (d : ℕ))).mpr hbsj
  have hprod_S : ∏ r : Fin d, lam' (bsj (π r)) ≤ ∏ r ∈ Finset.Iic i, lam' (bsj (π r)) :=
    Finset.prod_le_prod_of_subset_of_le_one₀ (Finset.subset_univ _)
      (fun _ _ ↦ hlam'_nn _) (fun _ _ _ ↦ hlam'_le1 _)
  have hprod_pow : ∏ r ∈ Finset.Iic i, lam' (bsj (π r)) ≤ (lam' (m + 1)) ^ ((i : ℕ) + 1) := by
    rw [← Fin.card_Iic i]
    exact prod_le_pow_card_nonneg _ _ _ (fun _ _ ↦ hlam'_nn _) fun r hr ↦
      div_le_div_of_nonneg_right (hanti (hm1.trans (hdesc (Finset.mem_Iic.mp hr)))) hpos.le
  have hε_lt_pow : ε ^ 2 < (lam' (m + 1)) ^ ((i : ℕ) + 1) :=
    hprod_gt.trans_le (hprod_S.trans hprod_pow)
  have ha_lt_d : a < (d : ℕ) := lt_of_le_of_lt hi i.isLt
  have ha_eq :
      a = Nat.ceil (Real.log (ε ^ (-2 : ℝ)) / Real.log ((lam (m + 1) / lam 1)⁻¹)) - 1 := by
    have hdef := seqTruncIndex_eq_min_ceil_sub_one_of_pos hm_pos ε d
    change a = min (d : ℕ) _ at hdef; omega
  have hceil_ge1 := one_le_ceil_log_ratio hm_pos hm_lt hε
  set q : ℝ := Real.log (ε ^ (-2 : ℝ)) / Real.log ((lam (m + 1) / lam 1)⁻¹)
  have ha1_ge_q : q ≤ ((a + 1 : ℕ) : ℝ) := by
    rw [show a + 1 = Nat.ceil q by omega]; exact Nat.le_ceil q
  have hrat_pos : 0 < lam' (m + 1) := div_pos hm_pos hpos
  have hrat_lt1 : lam' (m + 1) < 1 := (div_lt_one hpos).mpr hm_lt
  have hε_lt_a : ε ^ 2 < (lam' (m + 1)) ^ (a + 1) :=
    hε_lt_pow.trans_le (pow_le_pow_of_le_one hrat_pos.le hrat_lt1.le (Nat.add_le_add_right hi 1))
  have hinv_gt : ((lam' (m + 1))⁻¹) ^ (a + 1) < (ε ^ 2)⁻¹ := by
    rw [inv_pow]; exact (inv_lt_inv₀ (pow_pos hrat_pos _) (sq_pos_of_pos hε.1)).mpr hε_lt_a
  have hlog_lt := Real.log_lt_log (pow_pos (inv_pos.mpr hrat_pos) _) hinv_gt
  rw [Real.log_pow, show Real.log ((ε ^ 2)⁻¹) = Real.log (ε ^ (-2 : ℝ)) by
    congr 1; rw [Real.rpow_neg hε.1.le, sq]; norm_num [← sq]] at hlog_lt
  exact not_lt_of_ge ha1_ge_q
    ((lt_div_iff₀ (Real.log_pos ((one_lt_inv₀ hrat_pos).mpr hrat_lt1))).mpr hlog_lt)

private lemma sortDesc_top_le_jCount_of_superlevel {lam : ℕ+ → ℝ} (hanti : Antitone lam)
    (htend : Tendsto lam atTop (𝓝 0)) (hpos : 0 < lam 1) {d : ℕ+} {a : ℕ} (ha : a ≤ (d : ℕ))
    {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1) {bsj : Fin d → ℕ+}
    (hbsj : ε ^ 2 * (lam 1) ^ (d : ℕ) < ∏ k : Fin d, lam (bsj k)) (s : Fin a) :
    (bsj (Tuple.sortDesc bsj (Fin.castLE ha s)) : ℕ) ≤
      jCount lam (ε ^ (1 / (((s : ℕ) + 1 : ℕ) : ℝ))) := by
  let lam' : ℕ+ → ℝ := fun j ↦ lam j / lam 1
  have hlam'_nn : ∀ j, 0 ≤ lam' j := fun j ↦
    div_nonneg (lam_nonneg_of_antitone_tendsto_zero hanti htend j) hpos.le
  have hlam'_le1 : ∀ j, lam' j ≤ 1 := fun j ↦
    (div_le_one hpos).mpr (hanti (one_le : (1 : ℕ+) ≤ j))
  let π := Tuple.sortDesc bsj
  have hdesc : Antitone (bsj ∘ π) := Tuple.antitone_sortDesc bsj
  let i : Fin d := Fin.castLE ha s
  have hprod_gt : ε ^ 2 < ∏ r : Fin d, lam' (bsj (π r)) := by
    rw [Equiv.prod_comp π (fun k ↦ lam' (bsj k))]
    simp only [lam', Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact (lt_div_iff₀ (pow_pos hpos (d : ℕ))).mpr hbsj
  have hprod_S : ∏ r : Fin d, lam' (bsj (π r)) ≤ ∏ r ∈ Finset.Iic i, lam' (bsj (π r)) :=
    Finset.prod_le_prod_of_subset_of_le_one₀ (Finset.subset_univ _)
      (fun _ _ ↦ hlam'_nn _) (fun _ _ _ ↦ hlam'_le1 _)
  have hprod_pow : ∏ r ∈ Finset.Iic i, lam' (bsj (π r)) ≤ (lam' (bsj (π i))) ^ ((s : ℕ) + 1) := by
    have hScard : (Finset.Iic i).card = (s : ℕ) + 1 := Fin.card_Iic i
    rw [← hScard]
    exact prod_le_pow_card_nonneg _ _ _ (fun _ _ ↦ hlam'_nn _) fun r hr ↦
      div_le_div_of_nonneg_right (hanti (hdesc (Finset.mem_Iic.mp hr))) hpos.le
  have hε_lt_pow : ε ^ 2 < (lam' (bsj (π i))) ^ ((s : ℕ) + 1) :=
    hprod_gt.trans_le (hprod_S.trans hprod_pow)
  set k : ℕ := (s : ℕ) + 1
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hεk_mem : ε ^ (1 / (k : ℝ)) ∈ Set.Ioo 0 1 :=
    ⟨Real.rpow_pos_of_pos hε.1 _, Real.rpow_lt_one hε.1.le hε.2 (one_div_pos.mpr hk_pos)⟩
  have hrpow_lt := Real.rpow_lt_rpow (sq_nonneg ε) hε_lt_pow (one_div_pos.mpr hk_pos)
  rw [show (ε ^ 2) ^ (1 / (k : ℝ)) = (ε ^ (1 / (k : ℝ))) ^ 2 by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hε.1.le, ← Real.rpow_natCast,
        ← Real.rpow_mul hε.1.le, mul_comm],
    show ((lam' (bsj (π i))) ^ k) ^ (1 / (k : ℝ)) = lam' (bsj (π i)) by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (hlam'_nn _), mul_one_div_cancel hk_pos.ne',
        Real.rpow_one]] at hrpow_lt
  exact (le_jCount_iff_lt_lam hanti htend hεk_mem _).mpr ((lt_div_iff₀ hpos).mp hrpow_lt)

/-- Combinatorial upper bound on the `d`-fold product superlevel set in terms of falling factorials,
powers of the top multiplicity `m`, and univariate counting values `jCount lam (ε ^ (1 / k))`. -/
theorem ncard_superlevel_prod_le {lam : ℕ+ → ℝ} (hanti : Antitone lam)
    (htend : Tendsto lam atTop (𝓝 0)) (hpos : 0 < lam 1) {m : ℕ+}
    (hm_eq : ∀ j ≤ m, lam j = lam 1) (hm_lt : lam (m + 1) < lam 1) (d : ℕ+)
    {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1) :
    Set.ncard {bsj : Fin d → ℕ+ | ε ^ 2 * (lam 1) ^ (d : ℕ) < ∏ k : Fin d, lam (bsj k)} ≤
      (d : ℕ).descFactorial (seqTruncIndex lam m ε d) *
        (m : ℕ) ^ ((d : ℕ) - seqTruncIndex lam m ε d) *
        ∏ k ∈ Finset.Icc 1 (seqTruncIndex lam m ε d), jCount lam (ε ^ (1 / (k : ℝ))) := by
  classical
  rcases le_or_gt (lam (m + 1)) 0 with hm_le | hm_pos
  · rw [ncard_superlevel_prod_eq_pow_of_nonpos hanti htend hpos hm_eq hm_le d hε,
      seqTruncIndex_eq_zero_of_nonpos hm_le]
    simp
  let A : Set (Fin d → ℕ+) :=
    {bsj : Fin d → ℕ+ | ε ^ 2 * (lam 1) ^ (d : ℕ) < ∏ k : Fin d, lam (bsj k)}
  let a : ℕ := seqTruncIndex lam m ε d
  have ha : a ≤ (d : ℕ) := seqTruncIndex_le_dim lam m ε d
  let TopVals : Type := ∀ s : Fin a, Fin (jCount lam (ε ^ (1 / (((s : ℕ) + 1 : ℕ) : ℝ))))
  let Target : Type := (Fin a ↪ Fin d) × TopVals × (Fin ((d : ℕ) - a) → Fin (m : ℕ))
  let complEquiv (emb : Fin a ↪ Fin d) :
      Fin ((d : ℕ) - a) ≃o ↑(Finset.univ \ Finset.univ.map emb) := by
    refine Finset.orderIsoOfFin _ ?_
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      Finset.card_map, Finset.card_univ, Fintype.card_fin]
  let encode : ↑A → Target := fun ⟨bsj, hbsj⟩ ↦
    let π := Tuple.sortDesc bsj
    let emb : Fin a ↪ Fin d := (Fin.castLEEmb ha).trans π.toEmbedding
    let topV : TopVals := fun s ↦
      ⟨(bsj (emb s) : ℕ) - 1, by
        have hle : (bsj (emb s) : ℕ) ≤ jCount lam (ε ^ (1 / (((s : ℕ) + 1 : ℕ) : ℝ))) :=
          sortDesc_top_le_jCount_of_superlevel hanti htend hpos ha hε hbsj s
        have hp : 0 < (bsj (emb s) : ℕ) := (bsj (emb s)).pos
        omega⟩
    let restV : Fin ((d : ℕ) - a) → Fin (m : ℕ) := fun r ↦
      let idx : Fin d := (complEquiv emb r).1
      ⟨(bsj idx : ℕ) - 1, by
        have hnot_mem : idx ∉ Finset.univ.map emb :=
          (Finset.mem_sdiff.mp (complEquiv emb r).2).2
        have hi_ge : a ≤ (π.symm idx : ℕ) := by
          by_contra hlt; push Not at hlt
          exact hnot_mem (Finset.mem_map.mpr ⟨⟨(π.symm idx : ℕ), hlt⟩, Finset.mem_univ _,
            by simp [emb]⟩)
        have hle_m : (bsj idx : ℕ) ≤ (m : ℕ) := by
          have := sortDesc_tail_le_of_superlevel hanti htend hpos hm_pos hm_lt hε hbsj hi_ge
          rw [show bsj (π (π.symm idx)) = bsj idx by simp] at this
          exact (PNat.coe_le_coe (bsj idx) m).mpr this
        have hp := (bsj idx).pos
        omega⟩
    (emb, topV, restV)
  have henc_inj : Function.Injective encode := by
    rintro ⟨bsj₁, h₁⟩ ⟨bsj₂, h₂⟩ heq
    have hemb : (encode ⟨bsj₁, h₁⟩).1 = (encode ⟨bsj₂, h₂⟩).1 := congrArg Prod.fst heq
    have htop : (encode ⟨bsj₁, h₁⟩).2.1 = (encode ⟨bsj₂, h₂⟩).2.1 := congrArg (fun p ↦ p.2.1) heq
    have hrest : (encode ⟨bsj₁, h₁⟩).2.2 = (encode ⟨bsj₂, h₂⟩).2.2 := congrArg (fun p ↦ p.2.2) heq
    apply Subtype.ext; funext k; apply PNat.coe_injective
    change (bsj₁ k : ℕ) = (bsj₂ k : ℕ)
    by_cases hk : k ∈ Finset.univ.map (encode ⟨bsj₁, h₁⟩).1
    · obtain ⟨s, _, hs⟩ := Finset.mem_map.mp hk
      have htop_val : ((encode ⟨bsj₁, h₁⟩).2.1 s : ℕ) = ((encode ⟨bsj₂, h₂⟩).2.1 s : ℕ) :=
        congrArg Fin.val (congr_fun htop s)
      have hv1 : ((encode ⟨bsj₁, h₁⟩).2.1 s : ℕ) = (bsj₁ k : ℕ) - 1 := by
        change (bsj₁ ((encode ⟨bsj₁, h₁⟩).1 s) : ℕ) - 1 = _; rw [hs]
      have hv2 : ((encode ⟨bsj₂, h₂⟩).2.1 s : ℕ) = (bsj₂ k : ℕ) - 1 := by
        change (bsj₂ ((encode ⟨bsj₂, h₂⟩).1 s) : ℕ) - 1 = _; rw [← hemb, hs]
      rw [hv1, hv2] at htop_val
      have hp1 := (bsj₁ k).pos; have hp2 := (bsj₂ k).pos; omega
    · have hk_mem1 : k ∈ Finset.univ \ Finset.univ.map (encode ⟨bsj₁, h₁⟩).1 :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ k, hk⟩
      let r : Fin ((d : ℕ) - a) := (complEquiv (encode ⟨bsj₁, h₁⟩).1).symm ⟨k, hk_mem1⟩
      have hr_val : ((encode ⟨bsj₁, h₁⟩).2.2 r : ℕ) = ((encode ⟨bsj₂, h₂⟩).2.2 r : ℕ) :=
        congrArg Fin.val (congr_fun hrest r)
      have hidx1 : (complEquiv (encode ⟨bsj₁, h₁⟩).1 r).1 = k := by simp [r]
      have hidx2 : (complEquiv (encode ⟨bsj₂, h₂⟩).1 r).1 = k := by rw [← hemb]; exact hidx1
      have hv1 : ((encode ⟨bsj₁, h₁⟩).2.2 r : ℕ) = (bsj₁ k : ℕ) - 1 := by
        change (bsj₁ (complEquiv (encode ⟨bsj₁, h₁⟩).1 r).1 : ℕ) - 1 = _; rw [hidx1]
      have hv2 : ((encode ⟨bsj₂, h₂⟩).2.2 r : ℕ) = (bsj₂ k : ℕ) - 1 := by
        change (bsj₂ (complEquiv (encode ⟨bsj₂, h₂⟩).1 r).1 : ℕ) - 1 = _; rw [hidx2]
      rw [hv1, hv2] at hr_val
      have hp1 := (bsj₁ k).pos; have hp2 := (bsj₂ k).pos; omega
  have hcard_le : Set.ncard A ≤ Fintype.card Target := by
    rw [Set.ncard_def, ← Nat.card_eq_fintype_card]
    exact Nat.card_le_card_of_injective encode henc_inj
  have hprod_reindex :
      (∏ s : Fin a, jCount lam (ε ^ (1 / (((s : ℕ) + 1 : ℕ) : ℝ)))) =
        ∏ k ∈ Finset.Icc 1 a, jCount lam (ε ^ (1 / (k : ℝ))) := by
    refine Finset.prod_bij (fun (s : Fin a) _ ↦ (s : ℕ) + 1)
      (fun _ _ ↦ Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      (fun _ _ _ _ h ↦ by ext; omega) ?_ (fun _ _ ↦ rfl)
    intro k hk
    obtain ⟨hk1, hka⟩ := Finset.mem_Icc.mp hk
    exact ⟨⟨k - 1, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩
  have hcard_target :
      Fintype.card Target =
        (d : ℕ).descFactorial a * (m : ℕ) ^ ((d : ℕ) - a) *
          ∏ k ∈ Finset.Icc 1 a, jCount lam (ε ^ (1 / (k : ℝ))) := by
    have hc1 : Fintype.card Target =
        Fintype.card (Fin a ↪ Fin d) *
          (Fintype.card TopVals * Fintype.card (Fin ((d : ℕ) - a) → Fin (m : ℕ))) := by
      simp only [Target, Fintype.card_prod]
    have hc2 : Fintype.card (Fin a ↪ Fin d) = (d : ℕ).descFactorial a := by
      simp only [Fintype.card_embedding_eq, Fintype.card_fin]
    have hc3 : Fintype.card TopVals = ∏ k ∈ Finset.Icc 1 a, jCount lam (ε ^ (1 / (k : ℝ))) := by
      rw [← hprod_reindex]; simp only [TopVals, Fintype.card_pi, Fintype.card_fin]
    have hc4 : Fintype.card (Fin ((d : ℕ) - a) → Fin (m : ℕ)) = (m : ℕ) ^ ((d : ℕ) - a) := by
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    rw [hc1, hc2, hc3, hc4]; ring
  exact hcard_le.trans_eq hcard_target

/-- Simplified factorial upper bound on the `d`-fold product superlevel set
(`≤ d! m^d ∏ j(ε^(1/k))`). -/
theorem ncard_superlevel_prod_le_factorial {lam : ℕ+ → ℝ} (hanti : Antitone lam)
    (htend : Tendsto lam atTop (𝓝 0)) (hpos : 0 < lam 1) {m : ℕ+}
    (hm_eq : ∀ j ≤ m, lam j = lam 1) (hm_lt : lam (m + 1) < lam 1) (d : ℕ+)
    {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1) :
    Set.ncard {bsj : Fin d → ℕ+ | ε ^ 2 * (lam 1) ^ (d : ℕ) < ∏ k : Fin d, lam (bsj k)} ≤
      (d : ℕ).factorial * (m : ℕ) ^ (d : ℕ) *
        ∏ k ∈ Finset.Icc 1 (d : ℕ), jCount lam (ε ^ (1 / (k : ℝ))) := by
  refine (ncard_superlevel_prod_le hanti htend hpos hm_eq hm_lt d hε).trans ?_
  let a := seqTruncIndex lam m ε d
  have ha : a ≤ (d : ℕ) := seqTruncIndex_le_dim lam m ε d
  have h1 : (d : ℕ).descFactorial a ≤ (d : ℕ).factorial := descFactorial_le_factorial_of_le ha
  have h2 : (m : ℕ) ^ ((d : ℕ) - a) ≤ (m : ℕ) ^ (d : ℕ) :=
    Nat.pow_le_pow_right m.pos (Nat.sub_le _ _)
  have h3 :
      (∏ k ∈ Finset.Icc 1 a, jCount lam (ε ^ (1 / (k : ℝ)))) ≤
        ∏ k ∈ Finset.Icc 1 (d : ℕ), jCount lam (ε ^ (1 / (k : ℝ))) := by
    refine Finset.prod_le_prod_of_subset_of_one_le (Finset.Icc_subset_Icc_right ha) fun k hk _ ↦ ?_
    have hk_pos : (0 : ℝ) < (k : ℝ) :=
      by exact_mod_cast Nat.succ_le_iff.mp (Finset.mem_Icc.mp hk).1
    exact one_le_jCount hanti htend hpos
      ⟨Real.rpow_pos_of_pos hε.1 _, Real.rpow_lt_one hε.1.le hε.2 (one_div_pos.mpr hk_pos)⟩
  exact Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3

/-! ### Exponential Lower Bound (Curse of Dimensionality) -/

private lemma finite_abs_superlevel_prod {lam : ℕ+ → ℝ} (hanti : Antitone lam)
    (htend : Tendsto lam atTop (𝓝 0)) (hlam1 : 0 < lam 1) (d : ℕ+) {ε : ℝ} (hε : 0 < ε) :
    {bsj : Fin d → ℕ+ | ε ^ 2 < ∏ k : Fin d, lam (bsj k)}.Finite := by
  have hδ : 0 < ε ^ 2 / (lam 1) ^ ((d : ℕ) - 1) :=
    div_pos (sq_pos_of_pos hε) (pow_pos hlam1 _)
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.mp htend).2 _ hδ)
  have hfin_N : {j : ℕ+ | (j : ℕ) ≤ (N : ℕ)}.Finite :=
    (Set.finite_le_nat (N : ℕ)).preimage PNat.coe_injective.injOn
  refine (Set.Finite.pi fun _ : Fin d ↦ hfin_N).subset fun bsj hbsj r _ ↦ ?_
  by_contra hgt
  have hr_lt : lam (bsj r) < ε ^ 2 / (lam 1) ^ ((d : ℕ) - 1) :=
    hN _ ((PNat.coe_le_coe N (bsj r)).mp (Nat.le_of_not_le hgt))
  have herase_le :
      (∏ k ∈ Finset.univ.erase r, lam (bsj k)) ≤ (lam 1) ^ ((d : ℕ) - 1) := by
    have hcard : (Finset.univ.erase r : Finset (Fin d)).card = (d : ℕ) - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ, Fintype.card_fin]
    rw [← hcard]
    exact prod_le_pow_card_nonneg _ _ _
      (fun k _ ↦ lam_nonneg_of_antitone_tendsto_zero hanti htend (bsj k))
      (fun k _ ↦ hanti (one_le : (1 : ℕ+) ≤ bsj k))
  have hnn_erase : 0 ≤ ∏ k ∈ Finset.univ.erase r, lam (bsj k) :=
    Finset.prod_nonneg fun k _ ↦ lam_nonneg_of_antitone_tendsto_zero hanti htend (bsj k)
  have hprod_le : (∏ k : Fin d, lam (bsj k)) ≤ ε ^ 2 := by
    rw [← Finset.mul_prod_erase Finset.univ (fun k ↦ lam (bsj k)) (Finset.mem_univ r)]
    exact (mul_le_mul hr_lt.le herase_le hnn_erase hδ.le).trans_eq
      (div_mul_cancel₀ _ (pow_pos hlam1 _).ne')
  exact not_lt_of_ge hprod_le hbsj

/-- When `1 < lam 1` and `0 < lam 2`, there exist constants `c > 0` and `a > 0` such that for all
`ε ∈ (0, 1)` and every dimension `d : ℕ+`, the cardinality of `{bsj : Fin d → ℕ+ | ε ^ 2 < ∏ lam}`
is at least `c * (1 + a) ^ d`. -/
theorem exists_exp_lower_bound_superlevel_prod {lam : ℕ+ → ℝ} (hanti : Antitone lam)
    (htend : Tendsto lam atTop (𝓝 0)) (hlam1 : 1 < lam 1) (hlam2 : 0 < lam 2) :
    ∃ c > 0, ∃ a > 0, ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∀ d : ℕ+,
      c * (1 + a) ^ (d : ℕ) ≤
        (Set.ncard {bsj : Fin d → ℕ+ | ε ^ 2 < ∏ k : Fin d, lam (bsj k)} : ℝ) := by
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp
    ((tendsto_atTop.mp (tendsto_pow_atTop_atTop_of_one_lt hlam1)) (1 / lam 2))
  have hblock_ge1 : 1 ≤ lam 2 * (lam 1) ^ K₀ := by
    linarith [(div_le_iff₀ hlam2).mp (hK₀ K₀ le_rfl)]
  let K : ℕ := K₀ + 1
  have hK_pos : 0 < K := Nat.succ_pos K₀
  have hK_real_pos : (0 : ℝ) < (K : ℝ) := by positivity
  let a : ℝ := (2 : ℝ) ^ (1 / (K : ℝ)) - 1
  have ha_pos : 0 < a := sub_pos.mpr (Real.one_lt_rpow one_lt_two (one_div_pos.mpr hK_real_pos))
  refine ⟨1 / 2, by norm_num, a, ha_pos, fun ε hε d ↦ ?_⟩
  let S : Set (Fin d → ℕ+) := {bsj : Fin d → ℕ+ | ε ^ 2 < ∏ k : Fin d, lam (bsj k)}
  have hfin : S.Finite :=
    finite_abs_superlevel_prod hanti htend (zero_lt_one.trans hlam1) d hε.1
  let B : ℕ := (d : ℕ) / K
  let idxNat (b : Fin B → Bool) (m : ℕ) : ℕ+ :=
    if hq : m / K < B then
      if b ⟨m / K, hq⟩ && decide (m % K = 0) then 2 else 1
    else 1
  let mkTuple (b : Fin B → Bool) : Fin d → ℕ+ := fun r ↦ idxNat b r.1
  have hmem_S : ∀ b : Fin B → Bool, mkTuple b ∈ S := by
    intro b
    simp only [S, Set.mem_ofPred_eq, mkTuple]
    rw [Fin.prod_univ_eq_prod_range (fun m ↦ lam (idxNat b m)) (d : ℕ)]
    have hdiv_mod : (d : ℕ) = B * K + (d : ℕ) % K := by
      have hdm := Nat.div_add_mod (d : ℕ) K
      have hcomm : K * B = B * K := mul_comm K B
      change K * B + (d : ℕ) % K = (d : ℕ) at hdm; omega
    have hblocks : ∀ n ≤ B, 1 ≤ ∏ m ∈ Finset.range (n * K), lam (idxNat b m) := by
      intro n hn
      induction n with
      | zero => simp
      | succ n ih =>
        have hn_lt : n < B := Nat.lt_of_succ_le hn
        rw [Nat.succ_mul, Finset.prod_range_add]
        refine one_le_mul_of_one_le_of_one_le (ih (Nat.le_of_lt hn_lt)) ?_
        have hcongr :
            (∏ t ∈ Finset.range K, lam (idxNat b (n * K + t))) =
              ∏ t ∈ Finset.range (K₀ + 1),
                lam (if b ⟨n, hn_lt⟩ && decide (t = 0) then 2 else 1) := by
          refine Finset.prod_congr rfl fun t ht ↦ ?_
          have htK : t < K := Finset.mem_range.mp ht
          have hdiv_eq : (n * K + t) / K = n := by
            rw [mul_comm n K, Nat.mul_add_div hK_pos, Nat.div_eq_of_lt htK, add_zero]
          have hmod_eq : (n * K + t) % K = t := by
            rw [mul_comm n K, Nat.mul_add_mod, Nat.mod_eq_of_lt htK]
          simp only [idxNat, hdiv_eq, hn_lt, dite_eq_left, hmod_eq]
        rw [hcongr, Finset.prod_range_succ',
          show (∏ x ∈ Finset.range K₀,
            lam (if b ⟨n, hn_lt⟩ && decide (x + 1 = 0) then 2 else 1)) = (lam 1) ^ K₀ by simp]
        cases b ⟨n, hn_lt⟩
        · simp only [Bool.false_and, Bool.false_eq_true, ite_false, ← pow_succ]
          exact one_le_pow₀ hlam1.le
        · simp only [Bool.true_and, decide_true, ite_true]; linarith
    have hrem : 1 ≤ ∏ t ∈ Finset.range ((d : ℕ) % K), lam (idxNat b (B * K + t)) := by
      refine Finset.one_le_prod₀ fun t ht ↦ ?_
      have htK : t < K := (Finset.mem_range.mp ht).trans (Nat.mod_lt _ hK_pos)
      have hnot : ¬ (B * K + t) / K < B := by
        rw [mul_comm B K, Nat.mul_add_div hK_pos, Nat.div_eq_of_lt htK, add_zero]
        exact lt_irrefl B
      simp only [idxNat, dite_eq_right hnot]; exact hlam1.le
    have htot : 1 ≤ ∏ m ∈ Finset.range (d : ℕ), lam (idxNat b m) := by
      rw [hdiv_mod, Finset.prod_range_add]
      exact one_le_mul_of_one_le_of_one_le (hblocks B le_rfl) hrem
    exact (by nlinarith [hε.1, hε.2] : ε ^ 2 < 1).trans_le htot
  have hinj : Function.Injective (fun b : Fin B → Bool ↦ (⟨mkTuple b, hmem_S b⟩ : ↑S)) := by
    intro b₁ b₂ heq
    have hfun : mkTuple b₁ = mkTuple b₂ := Subtype.mk.inj heq
    ext i
    have hi_lt_d : (i : ℕ) * K < (d : ℕ) := by
      have h1 : ((i : ℕ) + 1) * K ≤ B * K := Nat.mul_le_mul_right K (Nat.succ_le_of_lt i.isLt)
      exact (by nlinarith : (i : ℕ) * K < ((i : ℕ) + 1) * K).trans_le
        (h1.trans (Nat.div_mul_le_self (d : ℕ) K))
    have hval := congr_fun hfun ⟨(i : ℕ) * K, hi_lt_d⟩
    simp only [mkTuple, idxNat, Nat.mul_div_cancel (i : ℕ) hK_pos, i.isLt, dite_eq_left,
      Nat.mul_mod_left (i : ℕ) K, decide_true, Bool.and_true] at hval
    cases hb₁ : b₁ i <;> cases hb₂ : b₂ i
    · rfl
    · rw [hb₁, hb₂] at hval; norm_num at hval
    · rw [hb₁, hb₂] at hval; norm_num at hval
    · rfl
  have hcard_ge : 2 ^ B ≤ Set.ncard S := by
    have : Finite ↑S := hfin.to_subtype
    rw [Set.ncard_def]
    have hle := Nat.card_le_card_of_injective _ hinj
    rwa [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hle
  have hexp_le : (d : ℝ) / (K : ℝ) - 1 ≤ (B : ℝ) := by
    have hlt_nat : (d : ℕ) < (B + 1) * K := by
      have hdm := Nat.div_add_mod (d : ℕ) K
      have hmod := Nat.mod_lt (d : ℕ) hK_pos
      change K * B + (d : ℕ) % K = (d : ℕ) at hdm
      nlinarith [mul_comm K B]
    have hlt_real : ((d : ℕ) : ℝ) < ((B : ℝ) + 1) * (K : ℝ) := by exact_mod_cast hlt_nat
    linarith [(div_lt_iff₀ hK_real_pos).mpr hlt_real]
  have hrpow_le : (2 : ℝ) ^ (((d : ℕ) : ℝ) / (K : ℝ) - 1) ≤ (2 : ℝ) ^ B :=
    Real.rpow_natCast 2 B ▸ Real.rpow_le_rpow_of_exponent_le one_le_two hexp_le
  have hrpow_eq :
      (1 / 2 : ℝ) * (1 + a) ^ (d : ℕ) = (2 : ℝ) ^ (((d : ℕ) : ℝ) / (K : ℝ) - 1) := by
    rw [show 1 + a = (2 : ℝ) ^ (1 / (K : ℝ)) by simp [a], ← Real.rpow_natCast,
      ← Real.rpow_mul zero_le_two, show (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) by norm_num,
      ← Real.rpow_add zero_lt_two]
    congr 1; ring
  rw [hrpow_eq]
  exact hrpow_le.trans (by exact_mod_cast hcard_ge)

/-! ### Polylogarithmic Eigenvalue Decay `(1.2)` -/

/-- Polylogarithmic eigenvalue decay condition `lam n / (log n) ^ (-2 / s) → 0` as `n → ∞`. -/
def HasPolyLogDecay (lam : ℕ+ → ℝ) (s : ℝ) : Prop :=
  Tendsto (fun n : ℕ+ ↦ lam n / (Real.log (n : ℝ)) ^ (-(2 : ℝ) / s)) atTop (𝓝 0)

lemma hasPolyLogDecay_def (lam : ℕ+ → ℝ) (s : ℝ) :
    HasPolyLogDecay lam s =
      Tendsto (fun n : ℕ+ ↦ lam n / (Real.log (n : ℝ)) ^ (-(2 : ℝ) / s)) atTop (𝓝 0) := by
  rfl

@[simp, grind =]
lemma hasPolyLogDecay_iff (lam : ℕ+ → ℝ) (s : ℝ) :
    HasPolyLogDecay lam s ↔
      Tendsto (fun n : ℕ+ ↦ lam n / (Real.log (n : ℝ)) ^ (-(2 : ℝ) / s)) atTop (𝓝 0) := by
  rfl

/-- For a non-increasing sequence `lam` tending to `0` with `0 < lam 1` and any `0 < s`,
`HasPolyLogDecay lam s` holds if and only if `ε ^ s * log (jCount lam ε) → 0` as `ε → 0⁺`. -/
theorem hasPolyLogDecay_iff_tendsto_jCount {lam : ℕ+ → ℝ} (hanti : Antitone lam)
    (htend : Tendsto lam atTop (𝓝 0)) (hpos : 0 < lam 1) {s : ℝ} (hs : 0 < s) :
    HasPolyLogDecay lam s ↔
      Tendsto (fun ε : ℝ ↦ ε ^ s * Real.log (jCount lam ε : ℝ)) (𝓝[>] 0) (𝓝 0) := by
  have hcongr :
      (fun n : ℕ+ ↦ lam n / (Real.log (n : ℝ)) ^ (-(2 : ℝ) / s)) =ᶠ[atTop]
        fun n : ℕ+ ↦ lam n * (Real.log (n : ℝ)) ^ ((2 : ℝ) / s) := by
    filter_upwards [eventually_ge_atTop (2 : ℕ+)] with n hn
    have hlog : 0 < Real.log (n : ℝ) :=
      Real.log_pos (by exact_mod_cast Nat.lt_of_lt_of_le one_lt_two (show 2 ≤ (n : ℕ) from hn))
    rw [neg_div, Real.rpow_neg hlog.le, div_inv_eq_mul]
  rw [hasPolyLogDecay_iff, tendsto_congr' hcongr]
  refine ⟨fun hdec ↦ ?_, fun hlim ↦ ?_⟩
  · rw [Metric.tendsto_nhds]
    intro η hη
    let δ : ℝ := lam 1 * (η / 2) ^ ((2 : ℝ) / s)
    have hδ : 0 < δ := mul_pos hpos (Real.rpow_pos_of_pos (half_pos hη) _)
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.mp hdec).2 δ hδ)
    let N₂ : ℕ+ := max N 2
    have hεs_zero : Tendsto (fun ε : ℝ ↦ ε ^ s * Real.log (N₂ : ℝ)) (𝓝[>] 0) (𝓝 0) := by
      have h0 : Tendsto (fun ε : ℝ ↦ ε ^ s) (𝓝[>] 0) (𝓝 0) := by
        have hc : Tendsto (fun ε : ℝ ↦ ε ^ s) (𝓝[>] 0) (𝓝 ((0 : ℝ) ^ s)) :=
          (Real.continuousAt_rpow_const 0 s (Or.inr hs.le)).tendsto.mono_left nhdsWithin_le_nhds
        rwa [Real.zero_rpow hs.ne'] at hc
      simpa using h0.mul_const (Real.log (N₂ : ℝ))
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one, (tendsto_order.mp hεs_zero).2 η hη] with ε hε hεN
    have hj1 : 1 ≤ jCount lam ε := one_le_jCount hanti htend hpos hε
    have hprod_nn : 0 ≤ ε ^ s * Real.log (jCount lam ε : ℝ) :=
      mul_nonneg (Real.rpow_nonneg hε.1.le s) (Real.log_nonneg (by exact_mod_cast hj1))
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hprod_nn]
    let j : ℕ+ := ⟨jCount lam ε, hj1⟩
    rcases lt_or_ge j N₂ with hlt | hge
    · have hj_le : (jCount lam ε : ℝ) ≤ (N₂ : ℝ) :=
        by exact_mod_cast ((PNat.coe_le_coe j N₂).mpr hlt.le)
      exact (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) hj_le)
        (Real.rpow_nonneg hε.1.le s)).trans_lt hεN
    · have hjN : N ≤ j := le_trans (le_max_left N 2) hge
      have hj2 : (2 : ℕ+) ≤ j := le_trans (le_max_right N 2) hge
      have hlogj_pos : 0 < Real.log (j : ℝ) :=
        Real.log_pos (by exact_mod_cast Nat.lt_of_lt_of_le one_lt_two (show 2 ≤ (j : ℕ) from hj2))
      have hlt_lam : ε ^ 2 * lam 1 < lam j := lt_lam_of_le_jCount hanti htend hε le_rfl
      have hmul_lt :=
        (mul_lt_mul_of_pos_right hlt_lam (Real.rpow_pos_of_pos hlogj_pos _)).trans (hN j hjN)
      have hpow_lt :
          ε ^ 2 * (Real.log (j : ℝ)) ^ ((2 : ℝ) / s) < (η / 2) ^ ((2 : ℝ) / s) :=
        lt_of_mul_lt_mul_left (by linarith) hpos.le
      have hj_eq : (j : ℝ) = (jCount lam ε : ℝ) := rfl
      rw [hj_eq] at hpow_lt hlogj_pos
      have hlhs_rpow :
          (ε ^ s * Real.log (jCount lam ε : ℝ)) ^ ((2 : ℝ) / s) =
            ε ^ 2 * (Real.log (jCount lam ε : ℝ)) ^ ((2 : ℝ) / s) := by
        rw [Real.mul_rpow (Real.rpow_nonneg hε.1.le s) hlogj_pos.le, ← Real.rpow_mul hε.1.le,
          mul_div_cancel₀ _ hs.ne', Real.rpow_two]
      rw [← hlhs_rpow] at hpow_lt
      have hrpow_lt :=
        Real.rpow_lt_rpow (Real.rpow_nonneg hprod_nn _) hpow_lt (div_pos hs zero_lt_two)
      have hlhs_cancel :
          ((ε ^ s * Real.log (jCount lam ε : ℝ)) ^ ((2 : ℝ) / s)) ^ (s / 2) =
            ε ^ s * Real.log (jCount lam ε : ℝ) := by
        rw [← Real.rpow_mul hprod_nn, div_mul_div_cancel₀ hs.ne', div_self two_ne_zero,
          Real.rpow_one]
      have hrhs_cancel : ((η / 2) ^ ((2 : ℝ) / s)) ^ (s / 2) = η / 2 := by
        rw [← Real.rpow_mul (half_pos hη).le, div_mul_div_cancel₀ hs.ne', div_self two_ne_zero,
          Real.rpow_one]
      rw [hlhs_cancel, hrhs_cancel] at hrpow_lt
      exact hrpow_lt.trans (half_lt_self hη)
  · rw [Metric.tendsto_nhds]
    intro δ hδ
    let η : ℝ := (δ / (2 * lam 1)) ^ (s / 2)
    have hη : 0 < η := Real.rpow_pos_of_pos (div_pos hδ (mul_pos zero_lt_two hpos)) _
    let εSeq : ℕ+ → ℝ := fun k ↦ (η / Real.log ((k : ℝ) - 1 / 2)) ^ (1 / s)
    have hquot_zero : Tendsto (fun k : ℕ+ ↦ η / Real.log ((k : ℝ) - 1 / 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (Real.tendsto_log_atTop.comp
          (tendsto_atTop_add_const_right atTop (-(1 / 2 : ℝ)) tendsto_pnat_coe_real_atTop))
    have hε_zero : Tendsto εSeq atTop (𝓝 0) := by
      have hs_inv : 0 < 1 / s := one_div_pos.mpr hs
      have hc := (Real.continuousAt_rpow_const 0 (1 / s) (Or.inr hs_inv.le)).tendsto.comp hquot_zero
      rwa [Real.zero_rpow hs_inv.ne'] at hc
    have hev_pos : ∀ᶠ k : ℕ+ in atTop, εSeq k ∈ Set.Ioi (0 : ℝ) := by
      filter_upwards [eventually_ge_atTop (2 : ℕ+)] with k hk
      have hk_ge2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show (2 : ℕ) ≤ (k : ℕ) from hk)
      exact Real.rpow_pos_of_pos (div_pos hη (Real.log_pos (by linarith))) _
    have hε_nhdsGT : Tendsto εSeq atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within εSeq hε_zero hev_pos
    have hev_η : ∀ᶠ k : ℕ+ in atTop, (εSeq k) ^ s * Real.log (jCount lam (εSeq k) : ℝ) < η :=
      (tendsto_order.mp (hlim.comp hε_nhdsGT)).2 η hη
    have hev_lt1 : ∀ᶠ k : ℕ+ in atTop, εSeq k < 1 := (tendsto_order.mp hε_zero).2 1 zero_lt_one
    have hratio_lim :
        Tendsto
          (fun k : ℕ+ ↦
            lam 1 * η ^ ((2 : ℝ) / s) *
              (Real.log (k : ℝ) / Real.log ((k : ℝ) - 1 / 2)) ^ ((2 : ℝ) / s))
          atTop (𝓝 (δ / 2)) := by
      have hinv_lim :
          Tendsto (fun k : ℕ+ ↦ Real.log (k : ℝ) / Real.log ((k : ℝ) - 1 / 2)) atTop (𝓝 1) := by
        simpa [inv_div] using tendsto_log_sub_half_div_log.inv₀ one_ne_zero
      have hrpow_lim :=
        (Real.continuousAt_rpow_const 1 ((2 : ℝ) / s) (Or.inl one_ne_zero)).tendsto.comp hinv_lim
      rw [Real.one_rpow] at hrpow_lim
      have hconst_eq : lam 1 * η ^ ((2 : ℝ) / s) * 1 = δ / 2 := by
        simp only [η, mul_one]
        have hexp_one : (s / 2) * ((2 : ℝ) / s) = 1 := by field_simp
        rw [← Real.rpow_mul (div_pos hδ (mul_pos zero_lt_two hpos)).le, hexp_one, Real.rpow_one]
        field_simp
      simpa [hconst_eq] using hrpow_lim.const_mul (lam 1 * η ^ ((2 : ℝ) / s))
    have hev_δ := (tendsto_order.mp hratio_lim).2 δ (half_lt_self hδ)
    filter_upwards [hev_η, hev_lt1, hev_δ, eventually_ge_atTop (2 : ℕ+)] with k hk_η hk_lt1 hk_δ hk2
    have hk_ge2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show (2 : ℕ) ≤ (k : ℕ) from hk2)
    have hlog_sub_pos : 0 < Real.log ((k : ℝ) - 1 / 2) := Real.log_pos (by linarith)
    have hlog_k_pos : 0 < Real.log (k : ℝ) := Real.log_pos (by linarith)
    have hε_mem : εSeq k ∈ Set.Ioo 0 1 :=
      ⟨Real.rpow_pos_of_pos (div_pos hη hlog_sub_pos) _, hk_lt1⟩
    have hεs_eq : (εSeq k) ^ s = η / Real.log ((k : ℝ) - 1 / 2) := by
      simp only [εSeq]
      rw [← Real.rpow_mul (div_pos hη hlog_sub_pos).le, one_div_mul_cancel hs.ne', Real.rpow_one]
    have hlog_lt : Real.log (jCount lam (εSeq k) : ℝ) < Real.log ((k : ℝ) - 1 / 2) := by
      rw [hεs_eq, div_mul_eq_mul_div] at hk_η
      exact lt_of_mul_lt_mul_left (by linarith [(div_lt_iff₀ hlog_sub_pos).mp hk_η]) hη.le
    have hj1 : 1 ≤ jCount lam (εSeq k) := one_le_jCount hanti htend hpos hε_mem
    have hj_lt_sub : (jCount lam (εSeq k) : ℝ) < (k : ℝ) - 1 / 2 :=
      (Real.log_lt_log_iff (by positivity) (by linarith)).mp hlog_lt
    have hj_lt_k : jCount lam (εSeq k) < (k : ℕ) := by
      exact_mod_cast (by linarith : (jCount lam (εSeq k) : ℝ) < (k : ℝ))
    have hlam_le : lam k ≤ (εSeq k) ^ 2 * lam 1 := lam_le_of_jCount_lt hanti htend hε_mem hj_lt_k
    have hprod_nn : 0 ≤ lam k * (Real.log (k : ℝ)) ^ ((2 : ℝ) / s) :=
      mul_nonneg (lam_nonneg_of_antitone_tendsto_zero hanti htend k)
        (Real.rpow_nonneg hlog_k_pos.le _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hprod_nn]
    have hε2_eq : (εSeq k) ^ 2 = (η / Real.log ((k : ℝ) - 1 / 2)) ^ ((2 : ℝ) / s) := by
      simp only [εSeq, ← Real.rpow_natCast, ← Real.rpow_mul (div_pos hη hlog_sub_pos).le]
      congr 1; ring
    have hmul_ub :
        lam k * (Real.log (k : ℝ)) ^ ((2 : ℝ) / s) ≤
          lam 1 * η ^ ((2 : ℝ) / s) *
            (Real.log (k : ℝ) / Real.log ((k : ℝ) - 1 / 2)) ^ ((2 : ℝ) / s) := by
      calc lam k * (Real.log (k : ℝ)) ^ ((2 : ℝ) / s)
          ≤ (εSeq k) ^ 2 * lam 1 * (Real.log (k : ℝ)) ^ ((2 : ℝ) / s) :=
            mul_le_mul_of_nonneg_right hlam_le (Real.rpow_nonneg hlog_k_pos.le _)
        _ = lam 1 * ((η / Real.log ((k : ℝ) - 1 / 2)) ^ ((2 : ℝ) / s) *
              (Real.log (k : ℝ)) ^ ((2 : ℝ) / s)) := by rw [hε2_eq]; ring
        _ = lam 1 * η ^ ((2 : ℝ) / s) *
              (Real.log (k : ℝ) / Real.log ((k : ℝ) - 1 / 2)) ^ ((2 : ℝ) / s) := by
            rw [← Real.mul_rpow (div_pos hη hlog_sub_pos).le hlog_k_pos.le,
              div_mul_eq_mul_div, mul_div_assoc, Real.mul_rpow hη.le
                (div_pos hlog_k_pos hlog_sub_pos).le, mul_assoc]
    exact hmul_ub.trans_lt hk_δ

end Papers.arxiv_2606_13339
