module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gleb Smirnov, Roman Vershynin, "Random sets
   are close to low-discrepancy sets", arXiv:2607.12263v1, https://arxiv.org/abs/2607.12263v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2607_12263.DyadicSlices
public import Papers.arxiv_2607_12263.SparseFamilies
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Anchored-Box Subsample Discrepancy, Algebraic Bounds, and Fubini Kernel Setup

Supporting definitions, measurability/integrability lemmas, algebraic constant bounds, and
augmented Fubini kernel integration identities for Proposition 3 of
Smirnov–Vershynin (`arXiv:2607.12263v1`).

## Main declarations

* `Papers.arxiv_2607_12263.anchoredBoxSubsampleDiscrepancy`,
  `Papers.arxiv_2607_12263.supAnchoredBoxSubsampleDiscrepancy`: anchored-box discrepancy between
  an `n`-element subsample `Q` and the full `N`-element sample `Z`, and its supremum over all
  anchored boxes.
* `Papers.arxiv_2607_12263.sparseApproxConst`: universal constant for the anchored-box
  subsample discrepancy bound.
* `Papers.arxiv_2607_12263.sparse_approx_algebraic_bound`,
  `Papers.arxiv_2607_12263.supAnchoredBoxSubsampleDiscrepancy_le_of_dyadic`,
  `Papers.arxiv_2607_12263.kernel_fubini_aux`: algebraic and pointwise discrepancy bounds
  and product-kernel Fubini identity used in `SparseApproximation`.

## Source correspondence

* `main.tex`:
  Proposition 3, equations `\eqref{eq: L}`, `\eqref{eq:dyadic-disc}`,
  `\eqref{eq: discrepancy def}`, `\eqref{eq: discrepancy lattice box}`, and
  `\eqref{eq: discrepancy decomposed}`.
-/

public section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2607_12263

section SparseApproximationSetup

/-- Anchored-box discrepancy `|(1/n) ∑_{i ∈ Q} 1_{Z_i ∈ B_t} - (1/N) ∑_{i=1}^N 1_{Z_i ∈ B_t}|`
between a subsample `Q ⊆ Fin N` of target size `n` and the full sample `Z : Fin N → Fin d → ℝ`
on `B_t = anchoredBox t`. -/
@[expose]
noncomputable def anchoredBoxSubsampleDiscrepancy {d N : ℕ} (n : ℕ) (Z : Fin N → Fin d → ℝ)
    (Q : Finset (Fin N)) (t : Fin d → ℝ) : ℝ :=
  |(1 / (n : ℝ)) * ∑ i ∈ Q, (anchoredBox t).indicator (1 : (Fin d → ℝ) → ℝ) (Z i) -
    (1 / (N : ℝ)) * ∑ i : Fin N, (anchoredBox t).indicator (1 : (Fin d → ℝ) → ℝ) (Z i)|

/-- Definitional expansion of `anchoredBoxSubsampleDiscrepancy`. -/
lemma anchoredBoxSubsampleDiscrepancy_def {d N : ℕ} (n : ℕ) (Z : Fin N → Fin d → ℝ)
    (Q : Finset (Fin N)) (t : Fin d → ℝ) :
    anchoredBoxSubsampleDiscrepancy n Z Q t =
      |(1 / (n : ℝ)) * ∑ i ∈ Q, (anchoredBox t).indicator (1 : (Fin d → ℝ) → ℝ) (Z i) -
        (1 / (N : ℝ)) * ∑ i : Fin N, (anchoredBox t).indicator (1 : (Fin d → ℝ) → ℝ) (Z i)| := rfl

/-- Uniform discrepancy `sup_{t : Fin d → ℝ} anchoredBoxSubsampleDiscrepancy n Z Q t` over all
anchored boxes `[0, t_0] × ⋯ × [0, t_{d-1}]`. -/
@[expose]
noncomputable def supAnchoredBoxSubsampleDiscrepancy {d N : ℕ} (n : ℕ) (Z : Fin N → Fin d → ℝ)
    (Q : Finset (Fin N)) : ℝ :=
  ⨆ t : Fin d → ℝ, anchoredBoxSubsampleDiscrepancy n Z Q t

/-- Definitional expansion of `supAnchoredBoxSubsampleDiscrepancy`. -/
lemma supAnchoredBoxSubsampleDiscrepancy_def {d N : ℕ} (n : ℕ) (Z : Fin N → Fin d → ℝ)
    (Q : Finset (Fin N)) :
    supAnchoredBoxSubsampleDiscrepancy n Z Q =
      ⨆ t : Fin d → ℝ, anchoredBoxSubsampleDiscrepancy n Z Q t := rfl

/-- Universal constant `≥ 1` appearing in the `C ^ d` factor of Proposition 3. -/
@[expose]
noncomputable def sparseApproxConst : ℝ := max 1 (2048 * max 1 sparseFamilyConst)

/-- The universal constant `sparseApproxConst` is at least `1`. -/
lemma one_le_sparseApproxConst : (1 : ℝ) ≤ sparseApproxConst := le_max_left _ _

/-- The universal constant `sparseApproxConst` is strictly positive. -/
lemma sparseApproxConst_pos : (0 : ℝ) < sparseApproxConst :=
  lt_of_lt_of_le zero_lt_one one_le_sparseApproxConst

/-- The anchored-box subsample discrepancy is nonnegative. -/
theorem anchoredBoxSubsampleDiscrepancy_nonneg {d N : ℕ} (n : ℕ) (Z : Fin N → Fin d → ℝ)
    (Q : Finset (Fin N)) (t : Fin d → ℝ) : 0 ≤ anchoredBoxSubsampleDiscrepancy n Z Q t :=
  abs_nonneg _

/-- For `1 ≤ n`, `1 ≤ N`, and `Q.card ≤ n`, the pointwise subsample discrepancy
`anchoredBoxSubsampleDiscrepancy n Z Q t` is at most `2`. -/
theorem anchoredBoxSubsampleDiscrepancy_le_two {d N : ℕ} {n : ℕ} (hn : 1 ≤ n) (hN : 1 ≤ N)
    {Q : Finset (Fin N)} (hQ : Q.card ≤ n) (Z : Fin N → Fin d → ℝ) (t : Fin d → ℝ) :
    anchoredBoxSubsampleDiscrepancy n Z Q t ≤ 2 := by
  rw [anchoredBoxSubsampleDiscrepancy_def]
  let ind := (anchoredBox t).indicator (1 : (Fin d → ℝ) → ℝ)
  have h1 : 0 ≤ (1 / (n : ℝ)) * ∑ i ∈ Q, ind (Z i) := mul_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
  have h2 : (1 / (n : ℝ)) * ∑ i ∈ Q, ind (Z i) ≤ 1 := by
    have hsum : ∑ i ∈ Q, ind (Z i) ≤ (Q.card : ℝ) := by
      calc ∑ i ∈ Q, ind (Z i) ≤ ∑ _i ∈ Q, (1 : ℝ) :=
            Finset.sum_le_sum fun _ _ ↦ Set.indicator_apply_le' (fun _ ↦ le_rfl)
              (fun _ ↦ zero_le_one)
        _ = (Q.card : ℝ) := by simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [one_div_mul_eq_div, div_le_one (by positivity)]; exact hsum.trans (Nat.cast_le.mpr hQ)
  have h3 : 0 ≤ (1 / (N : ℝ)) * ∑ i : Fin N, ind (Z i) := mul_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
  have h4 : (1 / (N : ℝ)) * ∑ i : Fin N, ind (Z i) ≤ 1 := by
    have hsum : ∑ i : Fin N, ind (Z i) ≤ (N : ℝ) := by
      calc ∑ i : Fin N, ind (Z i) ≤ ∑ _i : Fin N, (1 : ℝ) :=
            Finset.sum_le_sum fun _ _ ↦ Set.indicator_apply_le' (fun _ ↦ le_rfl)
              (fun _ ↦ zero_le_one)
        _ = (N : ℝ) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul, mul_one]
    rw [one_div_mul_eq_div, div_le_one (by positivity)]; exact hsum
  rw [abs_le]; constructor <;> linarith

/-- For `1 ≤ n`, `1 ≤ N`, and `Q.card ≤ n`, the range of
`anchoredBoxSubsampleDiscrepancy n Z Q` over corners `t : Fin d → ℝ` is bounded above. -/
theorem bddAbove_range_anchoredBoxSubsampleDiscrepancy {d N : ℕ} {n : ℕ} (hn : 1 ≤ n) (hN : 1 ≤ N)
    {Q : Finset (Fin N)} (hQ : Q.card ≤ n) (Z : Fin N → Fin d → ℝ) :
    BddAbove (Set.range (anchoredBoxSubsampleDiscrepancy n Z Q)) :=
  ⟨2, by rintro _ ⟨t, rfl⟩; exact anchoredBoxSubsampleDiscrepancy_le_two hn hN hQ Z t⟩

/-- For `1 ≤ n`, `1 ≤ N`, and `Q.card ≤ n`, the uniform subsample discrepancy
`supAnchoredBoxSubsampleDiscrepancy n Z Q` is nonnegative. -/
theorem supAnchoredBoxSubsampleDiscrepancy_nonneg {d N : ℕ} {n : ℕ} (hn : 1 ≤ n) (hN : 1 ≤ N)
    {Q : Finset (Fin N)} (hQ : Q.card ≤ n) (Z : Fin N → Fin d → ℝ) :
    0 ≤ supAnchoredBoxSubsampleDiscrepancy n Z Q := by
  rw [supAnchoredBoxSubsampleDiscrepancy_def]
  exact (anchoredBoxSubsampleDiscrepancy_nonneg n Z Q 0).trans
    (le_ciSup (bddAbove_range_anchoredBoxSubsampleDiscrepancy hn hN hQ Z) 0)

/-- For `1 ≤ n`, `1 ≤ N`, and `Q.card ≤ n`, the uniform subsample discrepancy
`supAnchoredBoxSubsampleDiscrepancy n Z Q` is at most `2`. -/
theorem supAnchoredBoxSubsampleDiscrepancy_le_two {d N : ℕ} {n : ℕ} (hn : 1 ≤ n) (hN : 1 ≤ N)
    {Q : Finset (Fin N)} (hQ : Q.card ≤ n) (Z : Fin N → Fin d → ℝ) :
    supAnchoredBoxSubsampleDiscrepancy n Z Q ≤ 2 :=
  ciSup_le fun t ↦ anchoredBoxSubsampleDiscrepancy_le_two hn hN hQ Z t

/-- Countable rational reduction for `supAnchoredBoxSubsampleDiscrepancy`: by right-continuity of
closed intervals `[0, t_k]`, the supremum over all `t : Fin d → ℝ` equals the supremum over
rational corners `q : Fin d → ℚ`. -/
theorem supAnchoredBoxSubsampleDiscrepancy_eq_rat {d N : ℕ} {n : ℕ} (hn : 1 ≤ n) (hN : 1 ≤ N)
    {Q : Finset (Fin N)} (hQ : Q.card ≤ n) (Z : Fin N → Fin d → ℝ) :
    supAnchoredBoxSubsampleDiscrepancy n Z Q =
      ⨆ q : Fin d → ℚ, anchoredBoxSubsampleDiscrepancy n Z Q (fun k ↦ (q k : ℝ)) := by
  classical
  refine le_antisymm ?_ ?_
  · refine ciSup_le fun t ↦ ?_
    have hex_q : ∀ k : Fin d, ∃ qk : ℚ, t k ≤ (qk : ℝ) ∧
        ∀ i : Fin N, Z i k ≤ (qk : ℝ) → Z i k ≤ t k := by
      intro k
      let S_gt : Finset (Fin N) := Finset.univ.filter fun i : Fin N ↦ t k < Z i k
      by_cases hemp : S_gt.Nonempty
      · let m : ℝ := S_gt.inf' hemp fun i ↦ Z i k
        have ht_lt_m : t k < m :=
          (Finset.lt_inf'_iff hemp).mpr fun i hi ↦ (Finset.mem_filter.mp hi).2
        obtain ⟨qk, hq1, hq2⟩ := exists_rat_btwn ht_lt_m
        refine ⟨qk, hq1.le, fun i hZiq ↦ ?_⟩
        by_contra hnot; push Not at hnot
        have hm_le : m ≤ Z i k :=
          Finset.inf'_le (fun i ↦ Z i k) (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hnot⟩)
        linarith
      · rw [Finset.not_nonempty_iff_eq_empty] at hemp
        obtain ⟨qk, hq1⟩ := exists_rat_gt (t k)
        refine ⟨qk, hq1.le, fun i _ ↦ ?_⟩
        by_contra hnot; push Not at hnot
        have hiS : i ∈ S_gt := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hnot⟩
        rw [hemp] at hiS; exact Finset.notMem_empty i hiS
    choose q hq_ge hq_tight using hex_q
    have heq_disc : anchoredBoxSubsampleDiscrepancy n Z Q t =
        anchoredBoxSubsampleDiscrepancy n Z Q (fun k ↦ (q k : ℝ)) := by
      have hind_eq : ∀ i : Fin N,
          (anchoredBox t).indicator (1 : (Fin d → ℝ) → ℝ) (Z i) =
            (anchoredBox (fun k ↦ (q k : ℝ))).indicator (1 : (Fin d → ℝ) → ℝ) (Z i) := by
        intro i; simp only [Set.indicator_apply, Pi.one_apply]
        refine if_congr ?_ rfl rfl; simp only [mem_anchoredBox_iff]
        exact ⟨fun h k ↦ ⟨(h k).1, (h k).2.trans (hq_ge k)⟩,
          fun h k ↦ ⟨(h k).1, hq_tight k i (h k).2⟩⟩
      simp only [anchoredBoxSubsampleDiscrepancy_def, hind_eq]
    rw [heq_disc]
    have hbdd_q : BddAbove (Set.range fun q : Fin d → ℚ ↦
        anchoredBoxSubsampleDiscrepancy n Z Q (fun k ↦ (q k : ℝ))) :=
      ⟨2, by rintro _ ⟨q, rfl⟩; exact anchoredBoxSubsampleDiscrepancy_le_two hn hN hQ Z _⟩
    exact le_ciSup hbdd_q q
  · exact ciSup_le fun q ↦
      le_ciSup (bddAbove_range_anchoredBoxSubsampleDiscrepancy hn hN hQ Z) (fun k ↦ (q k : ℝ))

/-- Joint measurability of `supAnchoredBoxSubsampleDiscrepancy n` on
`(Fin N → Fin d → ℝ) × Finset (Fin N)`. -/
theorem measurable_supAnchoredBoxSubsampleDiscrepancy {d N : ℕ} {n : ℕ} (hn : 1 ≤ n) (hN : 1 ≤ N) :
    Measurable fun p : (Fin N → Fin d → ℝ) × Finset (Fin N) ↦
      if p.2.card ≤ n then supAnchoredBoxSubsampleDiscrepancy n p.1 p.2 else 0 := by
  have hterm : ∀ t : Fin d → ℝ,
      Measurable fun p : (Fin N → Fin d → ℝ) × Finset (Fin N) ↦
        anchoredBoxSubsampleDiscrepancy n p.1 p.2 t := by
    intro t
    let ind := (anchoredBox t).indicator (1 : (Fin d → ℝ) → ℝ)
    have hmeas_ind : ∀ i : Fin N,
        Measurable fun p : (Fin N → Fin d → ℝ) × Finset (Fin N) ↦ ind (p.1 i) := fun i ↦
      (measurable_one.indicator (measurableSet_anchoredBox t)).comp
        ((measurable_pi_apply i).comp measurable_fst)
    have hmeas_sumQ :
        Measurable fun p : (Fin N → Fin d → ℝ) × Finset (Fin N) ↦ ∑ i ∈ p.2, ind (p.1 i) := by
      have hrewrite :
          (fun p : (Fin N → Fin d → ℝ) × Finset (Fin N) ↦ ∑ i ∈ p.2, ind (p.1 i)) =
          fun p ↦ ∑ i : Fin N, if i ∈ p.2 then ind (p.1 i) else 0 := by
        ext p; rw [← Finset.sum_filter]
        exact Finset.sum_congr (by ext i; simp) fun _ _ ↦ rfl
      rw [hrewrite]; refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
      have hset_i : MeasurableSet {p : (Fin N → Fin d → ℝ) × Finset (Fin N) | i ∈ p.2} :=
        (MeasurableSet.of_discrete (s := {Q : Finset (Fin N) | i ∈ Q})).preimage measurable_snd
      exact Measurable.ite hset_i (hmeas_ind i) measurable_const
    have hmeas_sumN :
        Measurable fun p : (Fin N → Fin d → ℝ) × Finset (Fin N) ↦ ∑ i : Fin N, ind (p.1 i) :=
      Finset.measurable_sum Finset.univ fun i _ ↦ hmeas_ind i
    have hsub : Measurable fun p : (Fin N → Fin d → ℝ) × Finset (Fin N) ↦
        (1 / (n : ℝ)) * ∑ i ∈ p.2, ind (p.1 i) - (1 / (N : ℝ)) * ∑ i : Fin N, ind (p.1 i) :=
      (measurable_const.mul hmeas_sumQ).sub (measurable_const.mul hmeas_sumN)
    simpa [anchoredBoxSubsampleDiscrepancy_def, ind, Real.norm_eq_abs] using hsub.norm
  have hrewrite_sup :
      (fun p : (Fin N → Fin d → ℝ) × Finset (Fin N) ↦
        if p.2.card ≤ n then supAnchoredBoxSubsampleDiscrepancy n p.1 p.2 else 0) =
      fun p ↦ if p.2.card ≤ n then
        ⨆ q : Fin d → ℚ, anchoredBoxSubsampleDiscrepancy n p.1 p.2 (fun k ↦ (q k : ℝ)) else 0 := by
    ext p; split_ifs with hp
    · rw [supAnchoredBoxSubsampleDiscrepancy_eq_rat hn hN hp]
    · rfl
  rw [hrewrite_sup]
  have hset_card : MeasurableSet {p : (Fin N → Fin d → ℝ) × Finset (Fin N) | p.2.card ≤ n} :=
    (MeasurableSet.of_discrete (s := {Q : Finset (Fin N) | Q.card ≤ n})).preimage measurable_snd
  exact Measurable.ite hset_card (Measurable.iSup fun q ↦ hterm _) measurable_const

/-- **Deterministic Steps 2 and 4**: if `Z : Fin N → Fin d → ℝ` lies in `unitCube d`, avoids dyadic
grid points, and `Q` (`Q.card = n`) has discrepancy `≤ ε` on every box in `dyadicBoxes d L`, then
`supAnchoredBoxSubsampleDiscrepancy n Z Q` is at most
`((L ^ d : ℝ) + d) * ε + 2 * d * (maxSliceCount L Z / N)`. -/
theorem supAnchoredBoxSubsampleDiscrepancy_le_of_dyadic {d L n N : ℕ} (hL : 1 ≤ L)
    (hn : 1 ≤ n) (hN : 1 ≤ N) {Q : Finset (Fin N)} (_hQ : Q.card = n)
    {Z : Fin N → Fin d → ℝ} (hZ_cube : ∀ i : Fin N, Z i ∈ unitCube d)
    (hZ_grid : ∀ (i : Fin N) (k : Fin d) (l a : ℕ), Z i k ≠ (a : ℝ) * (1 / 2 : ℝ) ^ l)
    {ε : ℝ} (hε0 : 0 ≤ ε)
    (hdyadic : ∀ B ∈ dyadicBoxes d L,
      |(1 / (n : ℝ)) * ∑ i ∈ Q, B.indicator (1 : (Fin d → ℝ) → ℝ) (Z i) -
        (1 / (N : ℝ)) * ∑ i : Fin N, B.indicator (1 : (Fin d → ℝ) → ℝ) (Z i)| ≤ ε) :
    supAnchoredBoxSubsampleDiscrepancy n Z Q ≤
      ((L ^ d : ℝ) + (d : ℝ)) * ε + 2 * (d : ℝ) * ((maxSliceCount L Z : ℝ) / (N : ℝ)) := by
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  rw [supAnchoredBoxSubsampleDiscrepancy_def]
  refine ciSup_le fun t ↦ ?_
  by_cases ht_neg : ∃ k : Fin d, t k < 0
  · obtain ⟨k₀, hk₀⟩ := ht_neg
    have hemp : anchoredBox t = ∅ := by
      ext x; simp only [mem_anchoredBox_iff, Set.mem_empty_iff_false, iff_false, not_forall]
      exact ⟨k₀, fun ⟨h0, hle⟩ ↦ not_le_of_gt hk₀ (h0.trans hle)⟩
    rw [anchoredBoxSubsampleDiscrepancy_def, hemp]
    simp only [Set.indicator_empty, Finset.sum_const_zero, mul_zero, sub_self, abs_zero]
    positivity
  · push Not at ht_neg
    let t' : Fin d → ℝ := fun k ↦ min (t k) 1
    have ht'_Icc : ∀ k : Fin d, t' k ∈ Set.Icc (0 : ℝ) 1 := fun k ↦
      ⟨le_min (ht_neg k) zero_le_one, min_le_right _ _⟩
    have hclamp_eq : ∀ i : Fin N,
        (anchoredBox t).indicator (1 : (Fin d → ℝ) → ℝ) (Z i) =
          (anchoredBox t').indicator (1 : (Fin d → ℝ) → ℝ) (Z i) := fun i ↦ by
      simp only [Set.indicator_apply, Pi.one_apply]
      exact if_congr (mem_anchoredBox_iff_mem_anchoredBox_min_one (hZ_cube i) t) rfl rfl
    rw [anchoredBoxSubsampleDiscrepancy_def]; simp_rw [hclamp_eq]
    obtain ⟨j, s, hj, hs, hlat_sub, hslice_cov⟩ := anchoredBox_approx_latticeBox_slices hL ht'_Icc
    let B' := latticeBox L j; let R := anchoredBox t' \ B'
    have hsplit_ind : ∀ i : Fin N,
        (anchoredBox t').indicator (1 : (Fin d → ℝ) → ℝ) (Z i) =
          B'.indicator (1 : (Fin d → ℝ) → ℝ) (Z i) +
            R.indicator (1 : (Fin d → ℝ) → ℝ) (Z i) := fun i ↦ by
      rw [(Set.union_sdiff_cancel hlat_sub).symm]
      exact congrFun (Set.indicator_union_of_disjoint disjoint_sdiff_self_right _) (Z i)
    simp_rw [hsplit_ind, Finset.sum_add_distrib, mul_add]
    have htri :
        |((1 / (n : ℝ)) * ∑ i ∈ Q, B'.indicator (1 : (Fin d → ℝ) → ℝ) (Z i) +
            (1 / (n : ℝ)) * ∑ i ∈ Q, R.indicator (1 : (Fin d → ℝ) → ℝ) (Z i)) -
          ((1 / (N : ℝ)) * ∑ i : Fin N, B'.indicator (1 : (Fin d → ℝ) → ℝ) (Z i) +
            (1 / (N : ℝ)) * ∑ i : Fin N, R.indicator (1 : (Fin d → ℝ) → ℝ) (Z i))| ≤
        |(1 / (n : ℝ)) * ∑ i ∈ Q, B'.indicator (1 : (Fin d → ℝ) → ℝ) (Z i) -
            (1 / (N : ℝ)) * ∑ i : Fin N, B'.indicator (1 : (Fin d → ℝ) → ℝ) (Z i)| +
          |(1 / (n : ℝ)) * ∑ i ∈ Q, R.indicator (1 : (Fin d → ℝ) → ℝ) (Z i) -
            (1 / (N : ℝ)) * ∑ i : Fin N, R.indicator (1 : (Fin d → ℝ) → ℝ) (Z i)| := by
      rw [show ((1 / (n : ℝ)) * ∑ i ∈ Q, B'.indicator (1 : (Fin d → ℝ) → ℝ) (Z i) +
            (1 / (n : ℝ)) * ∑ i ∈ Q, R.indicator (1 : (Fin d → ℝ) → ℝ) (Z i)) -
          ((1 / (N : ℝ)) * ∑ i : Fin N, B'.indicator (1 : (Fin d → ℝ) → ℝ) (Z i) +
            (1 / (N : ℝ)) * ∑ i : Fin N, R.indicator (1 : (Fin d → ℝ) → ℝ) (Z i)) =
          ((1 / (n : ℝ)) * ∑ i ∈ Q, B'.indicator (1 : (Fin d → ℝ) → ℝ) (Z i) -
            (1 / (N : ℝ)) * ∑ i : Fin N, B'.indicator (1 : (Fin d → ℝ) → ℝ) (Z i)) +
          ((1 / (n : ℝ)) * ∑ i ∈ Q, R.indicator (1 : (Fin d → ℝ) → ℝ) (Z i) -
            (1 / (N : ℝ)) * ∑ i : Fin N, R.indicator (1 : (Fin d → ℝ) → ℝ) (Z i)) by ring]
      exact abs_add_le _ _
    obtain ⟨ℱ, hℱ_sub, hℱ_card, hℱ_eq⟩ := exists_dyadicBoxes_latticeBox_indicator_eq hL hj hZ_grid
    have hlat_disc :
        |(1 / (n : ℝ)) * ∑ i ∈ Q, B'.indicator (1 : (Fin d → ℝ) → ℝ) (Z i) -
          (1 / (N : ℝ)) * ∑ i : Fin N, B'.indicator (1 : (Fin d → ℝ) → ℝ) (Z i)| ≤
          (L ^ d : ℝ) * ε := by
      dsimp [B']
      simp_rw [hℱ_eq, Finset.sum_comm (s := Q) (t := ℱ),
        Finset.sum_comm (s := Finset.univ) (t := ℱ), Finset.mul_sum, ← Finset.sum_sub_distrib]
      calc |∑ B ∈ ℱ, (∑ i ∈ Q, (1 / (n : ℝ)) * B.indicator (1 : (Fin d → ℝ) → ℝ) (Z i) -
              ∑ i : Fin N, (1 / (N : ℝ)) * B.indicator (1 : (Fin d → ℝ) → ℝ) (Z i))|
          ≤ ∑ B ∈ ℱ, |∑ i ∈ Q, (1 / (n : ℝ)) * B.indicator (1 : (Fin d → ℝ) → ℝ) (Z i) -
              ∑ i : Fin N, (1 / (N : ℝ)) * B.indicator (1 : (Fin d → ℝ) → ℝ) (Z i)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ ∈ ℱ, ε := by
            refine Finset.sum_le_sum fun B hB ↦ ?_
            simp_rw [← Finset.mul_sum]
            exact hdyadic B (hℱ_sub hB)
        _ = (ℱ.card : ℝ) * ε := by simp
        _ ≤ (L ^ d : ℝ) * ε := by
            have hcast : (ℱ.card : ℝ) ≤ (L ^ d : ℝ) := by exact_mod_cast hℱ_card
            gcongr
    have hR_le_slices : ∀ i : Fin N,
        R.indicator (1 : (Fin d → ℝ) → ℝ) (Z i) ≤
          ∑ k : Fin d, (sliceBox L k (s k)).indicator (1 : (Fin d → ℝ) → ℝ) (Z i) := by
      intro i
      by_cases hiR : Z i ∈ R
      · rw [Set.indicator_of_mem hiR, Pi.one_apply]
        obtain ⟨k₀, hk₀⟩ := Set.mem_iUnion.mp (hslice_cov hiR)
        calc (1 : ℝ) = (sliceBox L k₀ (s k₀)).indicator (1 : (Fin d → ℝ) → ℝ) (Z i) :=
              (Set.indicator_of_mem hk₀ (1 : (Fin d → ℝ) → ℝ)).symm
          _ ≤ ∑ k : Fin d, (sliceBox L k (s k)).indicator (1 : (Fin d → ℝ) → ℝ) (Z i) :=
              Finset.single_le_sum
                (f := fun k : Fin d ↦ (sliceBox L k (s k)).indicator (1 : (Fin d → ℝ) → ℝ) (Z i))
                (fun k _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
                (Finset.mem_univ k₀)
      · rw [Set.indicator_of_notMem hiR]
        exact Finset.sum_nonneg fun k _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
    have hslice_N_bound : ∀ k : Fin d,
        (1 / (N : ℝ)) * ∑ i : Fin N, (sliceBox L k (s k)).indicator (1 : (Fin d → ℝ) → ℝ) (Z i) ≤
          (maxSliceCount L Z : ℝ) / (N : ℝ) := by
      intro k
      have hsum_card :
          (∑ i : Fin N, (sliceBox L k (s k)).indicator (1 : (Fin d → ℝ) → ℝ) (Z i)) =
            ((Finset.univ.filter fun i : Fin N ↦ Z i ∈ sliceBox L k (s k)).card : ℝ) := by
        simp [Set.indicator_apply]
      rw [one_div_mul_eq_div, hsum_card]
      exact div_le_div_of_nonneg_right
        (Nat.cast_le.mpr (card_filter_mem_sliceBox_le_maxSliceCount L Z k (hs k))) hN_pos.le
    have hslice_Q_bound : ∀ k : Fin d,
        (1 / (n : ℝ)) * ∑ i ∈ Q, (sliceBox L k (s k)).indicator (1 : (Fin d → ℝ) → ℝ) (Z i) ≤
          (maxSliceCount L Z : ℝ) / (N : ℝ) + ε := by
      intro k
      have hd_slice := hdyadic (sliceBox L k (s k)) (sliceBox_mem_dyadicBoxes hL k (hs k))
      rw [abs_le] at hd_slice
      have hN_b := hslice_N_bound k
      linarith
    have hRQ_nonneg :
        0 ≤ (1 / (n : ℝ)) * ∑ i ∈ Q, R.indicator (1 : (Fin d → ℝ) → ℝ) (Z i) :=
      mul_nonneg (by positivity)
        (Finset.sum_nonneg fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
    have hRN_nonneg :
        0 ≤ (1 / (N : ℝ)) * ∑ i : Fin N, R.indicator (1 : (Fin d → ℝ) → ℝ) (Z i) :=
      mul_nonneg (by positivity)
        (Finset.sum_nonneg fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
    have hRQ_le :
        (1 / (n : ℝ)) * ∑ i ∈ Q, R.indicator (1 : (Fin d → ℝ) → ℝ) (Z i) ≤
          (d : ℝ) * ((maxSliceCount L Z : ℝ) / (N : ℝ)) + (d : ℝ) * ε := by
      calc (1 / (n : ℝ)) * ∑ i ∈ Q, R.indicator (1 : (Fin d → ℝ) → ℝ) (Z i)
          ≤ (1 / (n : ℝ)) * ∑ i ∈ Q, ∑ k : Fin d,
              (sliceBox L k (s k)).indicator (1 : (Fin d → ℝ) → ℝ) (Z i) := by
            gcongr with i _; exact hR_le_slices i
        _ = ∑ k : Fin d, (1 / (n : ℝ)) * ∑ i ∈ Q,
              (sliceBox L k (s k)).indicator (1 : (Fin d → ℝ) → ℝ) (Z i) := by
            rw [Finset.sum_comm, Finset.mul_sum]
        _ ≤ ∑ _ : Fin d, ((maxSliceCount L Z : ℝ) / (N : ℝ) + ε) :=
            Finset.sum_le_sum fun k _ ↦ hslice_Q_bound k
        _ = (d : ℝ) * ((maxSliceCount L Z : ℝ) / (N : ℝ)) + (d : ℝ) * ε := by simp
    have hRN_le :
        (1 / (N : ℝ)) * ∑ i : Fin N, R.indicator (1 : (Fin d → ℝ) → ℝ) (Z i) ≤
          (d : ℝ) * ((maxSliceCount L Z : ℝ) / (N : ℝ)) := by
      calc (1 / (N : ℝ)) * ∑ i : Fin N, R.indicator (1 : (Fin d → ℝ) → ℝ) (Z i)
          ≤ (1 / (N : ℝ)) * ∑ i : Fin N, ∑ k : Fin d,
              (sliceBox L k (s k)).indicator (1 : (Fin d → ℝ) → ℝ) (Z i) := by
            gcongr with i _; exact hR_le_slices i
        _ = ∑ k : Fin d, (1 / (N : ℝ)) * ∑ i : Fin N,
              (sliceBox L k (s k)).indicator (1 : (Fin d → ℝ) → ℝ) (Z i) := by
            rw [Finset.sum_comm, Finset.mul_sum]
        _ ≤ ∑ _ : Fin d, ((maxSliceCount L Z : ℝ) / (N : ℝ)) :=
            Finset.sum_le_sum fun k _ ↦ hslice_N_bound k
        _ = (d : ℝ) * ((maxSliceCount L Z : ℝ) / (N : ℝ)) := by simp
    have hR_disc :
        |(1 / (n : ℝ)) * ∑ i ∈ Q, R.indicator (1 : (Fin d → ℝ) → ℝ) (Z i) -
          (1 / (N : ℝ)) * ∑ i : Fin N, R.indicator (1 : (Fin d → ℝ) → ℝ) (Z i)| ≤
          (d : ℝ) * ε + 2 * (d : ℝ) * ((maxSliceCount L Z : ℝ) / (N : ℝ)) := by
      rw [abs_le]
      constructor <;> linarith
    linarith

private lemma one_le_two_mul_log_two_approx : (1 : ℝ) ≤ 2 * Real.log 2 := by
  have h1 : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by linarith [Real.add_one_le_exp (-1 / 2 : ℝ)]
  have h2 : (1 / 4 : ℝ) ≤ Real.exp (-1) := calc
    (1 / 4 : ℝ) = (1 / 2 : ℝ) * (1 / 2) := by norm_num
    _ ≤ Real.exp (-1 / 2) * Real.exp (-1 / 2) := mul_self_le_mul_self (by norm_num) h1
    _ = Real.exp (-1) := by rw [← Real.exp_add]; norm_num
  have hexp_le : Real.exp 1 ≤ (2 : ℝ) ^ 2 := by
    have hprod : Real.exp (-1) * Real.exp 1 = 1 := by rw [← Real.exp_add]; norm_num
    have hmul := mul_le_mul_of_nonneg_right h2 (Real.exp_pos 1).le
    rw [hprod] at hmul; linarith
  have hlog := Real.log_le_log (Real.exp_pos 1) hexp_le
  rwa [Real.log_exp, Real.log_pow, Nat.cast_ofNat] at hlog

private lemma resolution_level_bounds {n : ℕ} (hn : 1 ≤ n) :
    let L := max 1 ⌈Real.logb 2 (2 * (n : ℝ))⌉₊
    1 ≤ L ∧ 2 * (n : ℝ) ≤ (2 : ℝ) ^ L ∧ (L : ℝ) ≤ 4 * Real.log (2 * (n : ℝ)) := by
  intro L
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have h2n_ge2 : (2 : ℝ) ≤ 2 * (n : ℝ) := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hlog_ge_half : (1 / 2 : ℝ) ≤ Real.log (2 * (n : ℝ)) := by
    calc (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [one_le_two_mul_log_two_approx]
      _ ≤ Real.log (2 * (n : ℝ)) := Real.log_le_log (by norm_num) h2n_ge2
  have hlogb_ge1 : (1 : ℝ) ≤ Real.logb 2 (2 * (n : ℝ)) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity)]
    simpa using h2n_ge2
  have hL_ge1 : 1 ≤ L := le_max_left 1 _
  have hceil_ge1 : 1 ≤ ⌈Real.logb 2 (2 * (n : ℝ))⌉₊ := Nat.one_le_iff_ne_zero.mpr (by
    intro h0
    have : Real.logb 2 (2 * (n : ℝ)) ≤ 0 := Nat.ceil_eq_zero.mp h0
    linarith)
  have hL_eq : L = ⌈Real.logb 2 (2 * (n : ℝ))⌉₊ := max_eq_right hceil_ge1
  refine ⟨hL_ge1, ?_, ?_⟩
  · have hceil_le : Real.logb 2 (2 * (n : ℝ)) ≤ (L : ℝ) := by
      rw [hL_eq]; exact Nat.le_ceil _
    calc 2 * (n : ℝ) = (2 : ℝ) ^ Real.logb 2 (2 * (n : ℝ)) :=
          (Real.rpow_logb (by norm_num) (by norm_num) (by positivity)).symm
      _ ≤ (2 : ℝ) ^ (L : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hceil_le
      _ = (2 : ℝ) ^ L := Real.rpow_natCast 2 L
  · have hL_lt : (L : ℝ) ≤ Real.logb 2 (2 * (n : ℝ)) + 1 := by
      rw [hL_eq]; exact (Nat.ceil_lt_add_one (by positivity)).le
    have hlogb_le : Real.logb 2 (2 * (n : ℝ)) ≤ 2 * Real.log (2 * (n : ℝ)) := by
      rw [Real.logb, div_le_iff₀ (Real.log_pos (by norm_num))]
      have hpos_log : 0 ≤ Real.log (2 * (n : ℝ)) := by linarith
      nlinarith [one_le_two_mul_log_two_approx]
    linarith

/-- Algebraic bound combining the dyadic-box discrepancy term and the thin-slice term at
resolution `L = max 1 ⌈Real.logb 2 (2 * n)⌉₊` into `sparseApproxConst ^ d` times
`(Real.log (2 * n) ^ (3 * d / 2) / n) * (k / δ + Real.log (2 * n))`. -/
lemma sparse_approx_algebraic_bound {d n k : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    {δ : ℝ} (hδ₀ : 0 < δ) :
    let L := max 1 ⌈Real.logb 2 (2 * (n : ℝ))⌉₊
    let ε := sparseFamilyConst * (Real.sqrt ((L ^ d : ℕ) : ℝ) / (n : ℝ)) *
      ((k : ℝ) / δ + Real.log (2 * (n : ℝ)))
    ((L ^ d : ℝ) + (d : ℝ)) * ε +
        (2 * (d : ℝ) / ((n * 2 ^ k : ℕ) : ℝ)) *
          (4 * (((n * 2 ^ k : ℕ) : ℝ) * (1 / 2 : ℝ) ^ L + Real.log ((d : ℝ) * (2 : ℝ) ^ L))) ≤
      sparseApproxConst ^ d *
        (Real.log (2 * (n : ℝ)) ^ (3 * (d : ℝ) / 2) / (n : ℝ)) *
        ((k : ℝ) / δ + Real.log (2 * (n : ℝ))) := by
  intro L ε
  obtain ⟨hL_ge1, h2n_le_pow, hL_le_4log⟩ := resolution_level_bounds hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have h2n_ge2 : (2 : ℝ) ≤ 2 * (n : ℝ) := by
    have h1n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hlog2n_ge_half : (1 / 2 : ℝ) ≤ Real.log (2 * (n : ℝ)) :=
    (by linarith [one_le_two_mul_log_two_approx] : (1 / 2 : ℝ) ≤ Real.log 2).trans
      (Real.log_le_log (by norm_num) h2n_ge2)
  have hlog2n_pos : 0 < Real.log (2 * (n : ℝ)) := by linarith
  have hfac_ge_half : (1 / 2 : ℝ) ≤ (k : ℝ) / δ + Real.log (2 * (n : ℝ)) := by
    have hk_nonneg : 0 ≤ (k : ℝ) / δ := div_nonneg (Nat.cast_nonneg k) hδ₀.le; linarith
  have hL_pos : (0 : ℝ) < (L : ℝ) := by positivity
  have hL_ge1_r : (1 : ℝ) ≤ (L : ℝ) := Nat.one_le_cast.mpr hL_ge1
  have hd_ge1_r : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
  have h2_nonneg : (0 : ℝ) ≤ 2 := by norm_num
  have hL_pow_le : (L : ℝ) ^ (3 * (d : ℝ) / 2) ≤
      (8 : ℝ) ^ d * Real.log (2 * (n : ℝ)) ^ (3 * (d : ℝ) / 2) := by
    have h4_pow_le_8 : (4 : ℝ) ^ (3 * (d : ℝ) / 2) ≤ (8 : ℝ) ^ d := by
      calc (4 : ℝ) ^ (3 * (d : ℝ) / 2)
          = ((2 : ℝ) ^ (2 : ℝ)) ^ (3 * (d : ℝ) / 2) := by norm_num
        _ = (2 : ℝ) ^ ((3 : ℝ) * (d : ℝ)) := by
            rw [← Real.rpow_mul h2_nonneg]; congr 1; ring
        _ = ((2 : ℝ) ^ (3 : ℝ)) ^ (d : ℝ) := Real.rpow_mul h2_nonneg (3 : ℝ) (d : ℝ)
        _ = (8 : ℝ) ^ (d : ℝ) := by
            have h8 : (2 : ℝ) ^ (3 : ℝ) = 8 := by norm_num
            rw [h8]
        _ ≤ (8 : ℝ) ^ d := (Real.rpow_natCast 8 d).le
    calc (L : ℝ) ^ (3 * (d : ℝ) / 2)
        ≤ (4 * Real.log (2 * (n : ℝ))) ^ (3 * (d : ℝ) / 2) :=
          Real.rpow_le_rpow hL_pos.le hL_le_4log (by positivity)
      _ = (4 : ℝ) ^ (3 * (d : ℝ) / 2) * Real.log (2 * (n : ℝ)) ^ (3 * (d : ℝ) / 2) :=
          Real.mul_rpow (by norm_num) hlog2n_pos.le
      _ ≤ (8 : ℝ) ^ d * Real.log (2 * (n : ℝ)) ^ (3 * (d : ℝ) / 2) := by gcongr
  have hsqrt_Ld : Real.sqrt ((L ^ d : ℕ) : ℝ) = (L : ℝ) ^ ((d : ℝ) / 2) := by
    push_cast
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (L : ℝ) d, ← Real.rpow_mul hL_pos.le]
    ring_nf
  have hLd_mul_sqrt : (L : ℝ) ^ d * Real.sqrt ((L ^ d : ℕ) : ℝ) = (L : ℝ) ^ (3 * (d : ℝ) / 2) := by
    rw [hsqrt_Ld, ← Real.rpow_natCast (L : ℝ) d, ← Real.rpow_add hL_pos]; ring_nf
  have hd_le_2pow : (d : ℝ) ≤ (2 : ℝ) ^ d := by exact_mod_cast (Nat.lt_two_pow_self (n := d)).le
  have hsqrt_Ld_le : Real.sqrt ((L ^ d : ℕ) : ℝ) ≤ (L : ℝ) ^ (3 * (d : ℝ) / 2) := by
    rw [hsqrt_Ld]; exact Real.rpow_le_rpow_of_exponent_le hL_ge1_r (by linarith)
  let M : ℝ := max 1 sparseFamilyConst *
    (Real.log (2 * (n : ℝ)) ^ (3 * (d : ℝ) / 2) / (n : ℝ)) * ((k : ℝ) / δ + Real.log (2 * (n : ℝ)))
  have hM_nn : 0 ≤ M := by dsimp [M]; positivity
  have h2_le_2d : (2 : ℝ) ≤ (2 : ℝ) ^ d :=
    (by norm_num : (2 : ℝ) = (2 : ℝ) ^ (1 : ℕ)).trans_le (pow_le_pow_right₀ (by norm_num) hd)
  have hterm1 : ((L ^ d : ℝ) + (d : ℝ)) * ε ≤ (32 : ℝ) ^ d * M := by
    have hsf_pos : 0 ≤ max 1 sparseFamilyConst := by positivity
    have hfac_pos : 0 ≤ (k : ℝ) / δ + Real.log (2 * (n : ℝ)) := by linarith
    have hsum_le : ((L ^ d : ℝ) + (d : ℝ)) * Real.sqrt ((L ^ d : ℕ) : ℝ) ≤
        (32 : ℝ) ^ d * Real.log (2 * (n : ℝ)) ^ (3 * (d : ℝ) / 2) := by
      have hnonneg : 0 ≤ (L : ℝ) ^ (3 * (d : ℝ) / 2) := Real.rpow_nonneg hL_pos.le _
      have h32 : ((2 : ℝ) * 2 * 8) ^ d = (32 : ℝ) ^ d := by norm_num
      calc ((L ^ d : ℝ) + (d : ℝ)) * Real.sqrt ((L ^ d : ℕ) : ℝ)
          = (L : ℝ) ^ d * Real.sqrt ((L ^ d : ℕ) : ℝ) + (d : ℝ) * Real.sqrt ((L ^ d : ℕ) : ℝ) := by
            ring
        _ ≤ (L : ℝ) ^ (3 * (d : ℝ) / 2) + (2 : ℝ) ^ d * (L : ℝ) ^ (3 * (d : ℝ) / 2) := by
            rw [hLd_mul_sqrt]; gcongr
        _ ≤ (2 : ℝ) ^ d * (L : ℝ) ^ (3 * (d : ℝ) / 2) +
              (2 : ℝ) ^ d * (L : ℝ) ^ (3 * (d : ℝ) / 2) := by
            have h1_le_2d : (1 : ℝ) ≤ (2 : ℝ) ^ d := one_le_pow₀ (by norm_num); nlinarith
        _ = 2 * ((2 : ℝ) ^ d * (L : ℝ) ^ (3 * (d : ℝ) / 2)) := by ring
        _ ≤ (2 : ℝ) ^ d * ((2 : ℝ) ^ d * (L : ℝ) ^ (3 * (d : ℝ) / 2)) :=
            mul_le_mul_of_nonneg_right h2_le_2d (by positivity)
        _ ≤ (2 : ℝ) ^ d * ((2 : ℝ) ^ d *
              ((8 : ℝ) ^ d * Real.log (2 * (n : ℝ)) ^ (3 * (d : ℝ) / 2))) := by gcongr
        _ = ((2 : ℝ) * 2 * 8) ^ d * Real.log (2 * (n : ℝ)) ^ (3 * (d : ℝ) / 2) := by
            rw [mul_pow, mul_pow]; ring
        _ = (32 : ℝ) ^ d * Real.log (2 * (n : ℝ)) ^ (3 * (d : ℝ) / 2) := by rw [h32]
    dsimp [ε, M]
    have hsf_le : sparseFamilyConst ≤ max 1 sparseFamilyConst := le_max_right _ _
    calc ((L ^ d : ℝ) + (d : ℝ)) *
          (sparseFamilyConst * (Real.sqrt ((L ^ d : ℕ) : ℝ) / (n : ℝ)) *
            ((k : ℝ) / δ + Real.log (2 * (n : ℝ))))
        ≤ ((L ^ d : ℝ) + (d : ℝ)) *
          (max 1 sparseFamilyConst * (Real.sqrt ((L ^ d : ℕ) : ℝ) / (n : ℝ)) *
            ((k : ℝ) / δ + Real.log (2 * (n : ℝ)))) := by gcongr
      _ = max 1 sparseFamilyConst *
            (((L ^ d : ℝ) + (d : ℝ)) * Real.sqrt ((L ^ d : ℕ) : ℝ) / (n : ℝ)) *
            ((k : ℝ) / δ + Real.log (2 * (n : ℝ))) := by ring
      _ ≤ max 1 sparseFamilyConst *
            ((32 : ℝ) ^ d * Real.log (2 * (n : ℝ)) ^ (3 * (d : ℝ) / 2) / (n : ℝ)) *
            ((k : ℝ) / δ + Real.log (2 * (n : ℝ))) := by gcongr
      _ = (32 : ℝ) ^ d *
            (max 1 sparseFamilyConst *
              (Real.log (2 * (n : ℝ)) ^ (3 * (d : ℝ) / 2) / (n : ℝ)) *
              ((k : ℝ) / δ + Real.log (2 * (n : ℝ)))) := by ring
  let N := n * 2 ^ k
  have hN_ge_n : (n : ℝ) ≤ (N : ℝ) := by
    dsimp [N]; push_cast; have : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num); nlinarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hhalf_L : (1 / 2 : ℝ) ^ L ≤ 1 / (2 * (n : ℝ)) := by
    rw [one_div_pow, one_div_le_one_div (by positivity) (by positivity)]; exact h2n_le_pow
  have hlog_d2L : Real.log ((d : ℝ) * (2 : ℝ) ^ L) ≤ (d : ℝ) + 4 * Real.log (2 * (n : ℝ)) := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
    have hd_log : Real.log (d : ℝ) ≤ (d : ℝ) :=
      (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
    have hlog2_le1 : Real.log 2 ≤ 1 :=
      (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
    have hLlog2 : (L : ℝ) * Real.log 2 ≤ 4 * Real.log (2 * (n : ℝ)) :=
      ((mul_le_mul_of_nonneg_left hlog2_le1 hL_pos.le).trans_eq (mul_one _)).trans hL_le_4log
    linarith
  have hslice_num :
      4 * ((N : ℝ) * (1 / 2 : ℝ) ^ L + Real.log ((d : ℝ) * (2 : ℝ) ^ L)) ≤
        4 * (N : ℝ) * (1 / (2 * (n : ℝ))) + 4 * ((d : ℝ) + 4 * Real.log (2 * (n : ℝ))) := by
    rw [mul_add]; apply add_le_add
    · rw [mul_assoc 4 (N : ℝ) (1 / (2 * (n : ℝ)))]; gcongr
    · gcongr
  have hterm2 :
      (2 * (d : ℝ) / (N : ℝ)) *
        (4 * ((N : ℝ) * (1 / 2 : ℝ) ^ L + Real.log ((d : ℝ) * (2 : ℝ) ^ L))) ≤
        (1024 : ℝ) ^ d * M := by
    have h2 :
        (2 * (d : ℝ) / (N : ℝ)) *
          (4 * (N : ℝ) * (1 / (2 * (n : ℝ))) + 4 * ((d : ℝ) + 4 * Real.log (2 * (n : ℝ)))) ≤
        (2 * (d : ℝ) / (n : ℝ)) * (2 + 4 * (d : ℝ) + 16 * Real.log (2 * (n : ℝ))) := by
      have hsplit :
          (2 * (d : ℝ) / (N : ℝ)) *
            (4 * (N : ℝ) * (1 / (2 * (n : ℝ))) + 4 * ((d : ℝ) + 4 * Real.log (2 * (n : ℝ)))) =
          4 * (d : ℝ) / (n : ℝ) +
            (2 * (d : ℝ) / (N : ℝ)) * (4 * ((d : ℝ) + 4 * Real.log (2 * (n : ℝ)))) := by
        field_simp [hN_pos.ne', hn_pos.ne']
      have hdivN :
          (2 * (d : ℝ) / (N : ℝ)) * (4 * ((d : ℝ) + 4 * Real.log (2 * (n : ℝ)))) ≤
            (2 * (d : ℝ) / (n : ℝ)) * (4 * ((d : ℝ) + 4 * Real.log (2 * (n : ℝ)))) := by gcongr
      rw [hsplit]; linarith [show 4 * (d : ℝ) / (n : ℝ) +
        (2 * (d : ℝ) / (n : ℝ)) * (4 * ((d : ℝ) + 4 * Real.log (2 * (n : ℝ)))) =
        (2 * (d : ℝ) / (n : ℝ)) * (2 + 4 * (d : ℝ) + 16 * Real.log (2 * (n : ℝ))) by ring]
    have hlog_pow_ge :
        (1 / 2 : ℝ) ^ (3 * (d : ℝ) / 2) ≤ Real.log (2 * (n : ℝ)) ^ (3 * (d : ℝ) / 2) :=
      Real.rpow_le_rpow (by norm_num) hlog2n_ge_half (by positivity)
    have hhalf_pow_ge : (1 / (4 : ℝ)) ^ d ≤ (1 / 2 : ℝ) ^ (3 * (d : ℝ) / 2) := by
      have h4eq : (1 / (4 : ℝ)) = (1 / 2 : ℝ) ^ (2 : ℝ) := by norm_num
      have hhalf_nn : (0 : ℝ) ≤ 1 / 2 := by norm_num
      calc (1 / (4 : ℝ)) ^ d = (1 / (4 : ℝ)) ^ (d : ℝ) := (Real.rpow_natCast _ d).symm
        _ = ((1 / 2 : ℝ) ^ (2 : ℝ)) ^ (d : ℝ) := by rw [h4eq]
        _ = (1 / 2 : ℝ) ^ ((2 : ℝ) * (d : ℝ)) := (Real.rpow_mul hhalf_nn _ _).symm
        _ ≤ (1 / 2 : ℝ) ^ (3 * (d : ℝ) / 2) :=
            Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith)
    have hlog_ge_4d : 1 ≤ (4 : ℝ) ^ d * Real.log (2 * (n : ℝ)) ^ (3 * (d : ℝ) / 2) := by
      calc (1 : ℝ) = (4 : ℝ) ^ d * (1 / (4 : ℝ)) ^ d := by rw [← mul_pow]; norm_num
        _ ≤ (4 : ℝ) ^ d * Real.log (2 * (n : ℝ)) ^ (3 * (d : ℝ) / 2) := by
            gcongr; exact hhalf_pow_ge.trans hlog_pow_ge
    have h3 :
        (2 * (d : ℝ) / (n : ℝ)) * (2 + 4 * (d : ℝ) + 16 * Real.log (2 * (n : ℝ))) ≤
          (1024 : ℝ) ^ d * M := by
      have hbrac : 2 + 4 * (d : ℝ) + 16 * Real.log (2 * (n : ℝ)) ≤
          32 * (d : ℝ) * ((k : ℝ) / δ + Real.log (2 * (n : ℝ))) := by
        have hk_nn : 0 ≤ (k : ℝ) / δ := div_nonneg (Nat.cast_nonneg k) hδ₀.le
        have hlog_nn : 0 ≤ Real.log (2 * (n : ℝ)) := hlog2n_pos.le
        nlinarith
      have h64_d2 : 64 * (d : ℝ) ^ 2 ≤ (64 : ℝ) ^ d * (4 : ℝ) ^ d :=
        mul_le_mul ((by norm_num : (64 : ℝ) = (64 : ℝ) ^ (1 : ℕ)).trans_le
          (pow_le_pow_right₀ (by norm_num) hd))
          ((pow_le_pow_left₀ (by positivity) hd_le_2pow 2).trans_eq
            (by rw [← pow_mul, mul_comm, pow_mul]; norm_num)) (by positivity) (by positivity)
      have hfac_nn : 0 ≤ (k : ℝ) / δ + Real.log (2 * (n : ℝ)) := by linarith
      have hsf_ge1 : (1 : ℝ) ≤ max 1 sparseFamilyConst := le_max_left _ _
      have h1024 : ((64 : ℝ) * 4 * 4) ^ d = (1024 : ℝ) ^ d := by norm_num
      dsimp [M]
      calc (2 * (d : ℝ) / (n : ℝ)) * (2 + 4 * (d : ℝ) + 16 * Real.log (2 * (n : ℝ)))
          ≤ (2 * (d : ℝ) / (n : ℝ)) *
              (32 * (d : ℝ) * ((k : ℝ) / δ + Real.log (2 * (n : ℝ)))) := by gcongr
        _ = (64 * (d : ℝ) ^ 2 / (n : ℝ)) * ((k : ℝ) / δ + Real.log (2 * (n : ℝ))) := by ring
        _ ≤ ((64 : ℝ) ^ d * (4 : ℝ) ^ d / (n : ℝ)) * ((k : ℝ) / δ + Real.log (2 * (n : ℝ))) := by
            gcongr
        _ ≤ ((64 : ℝ) ^ d * (4 : ℝ) ^ d *
              ((4 : ℝ) ^ d * Real.log (2 * (n : ℝ)) ^ (3 * (d : ℝ) / 2)) / (n : ℝ)) *
              ((k : ℝ) / δ + Real.log (2 * (n : ℝ))) := by
            have hstep : (64 : ℝ) ^ d * (4 : ℝ) ^ d ≤
                (64 : ℝ) ^ d * (4 : ℝ) ^ d *
                  ((4 : ℝ) ^ d * Real.log (2 * (n : ℝ)) ^ (3 * (d : ℝ) / 2)) := by
              simpa only [mul_one] using
                mul_le_mul_of_nonneg_left hlog_ge_4d
                  (by positivity : (0 : ℝ) ≤ (64 : ℝ) ^ d * (4 : ℝ) ^ d)
            exact mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_right hstep hn_pos.le) hfac_nn
        _ = ((64 : ℝ) * 4 * 4) ^ d * (Real.log (2 * (n : ℝ)) ^ (3 * (d : ℝ) / 2) / (n : ℝ)) *
              ((k : ℝ) / δ + Real.log (2 * (n : ℝ))) := by rw [mul_pow, mul_pow]; ring
        _ = (1024 : ℝ) ^ d * (Real.log (2 * (n : ℝ)) ^ (3 * (d : ℝ) / 2) / (n : ℝ)) *
              ((k : ℝ) / δ + Real.log (2 * (n : ℝ))) * 1 := by rw [h1024]; ring
        _ ≤ (1024 : ℝ) ^ d * (Real.log (2 * (n : ℝ)) ^ (3 * (d : ℝ) / 2) / (n : ℝ)) *
              ((k : ℝ) / δ + Real.log (2 * (n : ℝ))) * max 1 sparseFamilyConst := by gcongr
        _ = (1024 : ℝ) ^ d * (max 1 sparseFamilyConst *
              (Real.log (2 * (n : ℝ)) ^ (3 * (d : ℝ) / 2) / (n : ℝ)) *
              ((k : ℝ) / δ + Real.log (2 * (n : ℝ)))) := by ring
    exact (mul_le_mul_of_nonneg_left hslice_num (by positivity)).trans (h2.trans h3)
  have h32_le_1024 : (32 : ℝ) ^ d ≤ (1024 : ℝ) ^ d :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) d
  have hsum_12 :
      ((L ^ d : ℝ) + (d : ℝ)) * ε +
        (2 * (d : ℝ) / (N : ℝ)) *
          (4 * ((N : ℝ) * (1 / 2 : ℝ) ^ L + Real.log ((d : ℝ) * (2 : ℝ) ^ L))) ≤
      (2048 : ℝ) ^ d * M := by
    have h2048 : 2 * (1024 : ℝ) ^ d ≤ (2048 : ℝ) ^ d :=
      (mul_le_mul_of_nonneg_right h2_le_2d (by positivity)).trans_eq (by rw [← mul_pow]; norm_num)
    calc ((L ^ d : ℝ) + (d : ℝ)) * ε +
          (2 * (d : ℝ) / (N : ℝ)) *
            (4 * ((N : ℝ) * (1 / 2 : ℝ) ^ L + Real.log ((d : ℝ) * (2 : ℝ) ^ L)))
        ≤ (32 : ℝ) ^ d * M + (1024 : ℝ) ^ d * M := add_le_add hterm1 hterm2
      _ ≤ (1024 : ℝ) ^ d * M + (1024 : ℝ) ^ d * M := by gcongr
      _ = (2 * (1024 : ℝ) ^ d) * M := by ring
      _ ≤ (2048 : ℝ) ^ d * M := by gcongr
  have hconst_pow : (2048 : ℝ) ^ d * max 1 sparseFamilyConst ≤ sparseApproxConst ^ d := by
    have hsf_pow : max 1 sparseFamilyConst ≤ (max 1 sparseFamilyConst) ^ d :=
      (pow_one _).symm.trans_le (pow_le_pow_right₀ (le_max_left _ _) hd)
    calc (2048 : ℝ) ^ d * max 1 sparseFamilyConst
        ≤ (2048 : ℝ) ^ d * (max 1 sparseFamilyConst) ^ d := by gcongr
      _ = (2048 * max 1 sparseFamilyConst) ^ d := (mul_pow _ _ d).symm
      _ ≤ sparseApproxConst ^ d := pow_le_pow_left₀ (by positivity) (le_max_right _ _) d
  refine hsum_12.trans ?_; dsimp [M]
  calc (2048 : ℝ) ^ d * (max 1 sparseFamilyConst *
        (Real.log (2 * (n : ℝ)) ^ (3 * (d : ℝ) / 2) / (n : ℝ)) *
        ((k : ℝ) / δ + Real.log (2 * (n : ℝ))))
      = ((2048 : ℝ) ^ d * max 1 sparseFamilyConst) *
          (Real.log (2 * (n : ℝ)) ^ (3 * (d : ℝ) / 2) / (n : ℝ)) *
          ((k : ℝ) / δ + Real.log (2 * (n : ℝ))) := by ring
    _ ≤ sparseApproxConst ^ d *
          (Real.log (2 * (n : ℝ)) ^ (3 * (d : ℝ) / 2) / (n : ℝ)) *
          ((k : ℝ) / δ + Real.log (2 * (n : ℝ))) := by gcongr

private lemma integral_comp_general {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) [IsFiniteMeasure μ] (κ : ProbabilityTheory.Kernel α β)
    [ProbabilityTheory.IsMarkovKernel κ] {f : β → ℝ} (hf_meas : Measurable f)
    {C : ℝ} (hf_bdd : ∀ b, |f b| ≤ C) :
    ∫ b, f b ∂(κ ∘ₘ μ) = ∫ a, (∫ b, f b ∂(κ a)) ∂μ := by
  have hsnd : κ ∘ₘ μ = (μ ⊗ₘ κ).map Prod.snd := by
    ext s hs
    rw [MeasureTheory.Measure.bind_apply hs κ.aemeasurable, Measure.map_apply measurable_snd hs,
      Measure.compProd_apply (measurable_snd hs)]
    simp [Set.preimage]
  have hf_int : Integrable (fun p : α × β ↦ f p.2) (μ ⊗ₘ κ) :=
    Integrable.of_bound (hf_meas.comp measurable_snd).aestronglyMeasurable C
      (ae_of_all _ fun p ↦ by rw [Real.norm_eq_abs]; exact hf_bdd p.2)
  rw [hsnd, integral_map measurable_snd.aemeasurable hf_meas.aestronglyMeasurable,
    Measure.integral_compProd hf_int]

/-- Augmented Fubini kernel identity: lifting `(Z, S) ~ P_Z.prod μS` through an independent
auxiliary law `P_U` so that `κ = κ_det ∘ₖ (κ_ZU.prod κ_S)` equates the integral of a bounded
measurable `f` under `(P_Z.prod μS) ⊗ₘ κ` with that of `q ↦ f ((q.1.1.1, q.1.2), q.2)` under
`((P_Z.prod P_U).prod μS) ⊗ₘ κ_det`. -/
lemma kernel_fubini_aux {α β γ δ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ]
    [MeasurableSingletonClass α] [MeasurableSingletonClass γ]
    (P_Z : Measure α) (hP_Z : IsProbabilityMeasure P_Z)
    (P_U : Measure β) (hP_U : IsProbabilityMeasure P_U)
    (μS : Measure γ) (hμS : IsProbabilityMeasure μS)
    (κ_det : ProbabilityTheory.Kernel ((α × β) × γ) δ)
    (hκ_det : ProbabilityTheory.IsMarkovKernel κ_det)
    (κ_ZU : ProbabilityTheory.Kernel (α × γ) (α × β))
    (hκ_ZU_m : ProbabilityTheory.IsMarkovKernel κ_ZU)
    (hκ_ZU : ∀ zs : α × γ, κ_ZU zs = (Measure.dirac zs.1).prod P_U)
    (κ_S : ProbabilityTheory.Kernel (α × γ) γ) (hκ_S_m : ProbabilityTheory.IsMarkovKernel κ_S)
    (hκ_S : ∀ zs : α × γ, κ_S zs = Measure.dirac zs.2)
    (κ : ProbabilityTheory.Kernel (α × γ) δ) (hκ_m : ProbabilityTheory.IsMarkovKernel κ)
    (hκ_eq : κ = κ_det ∘ₖ (κ_ZU.prod κ_S))
    (f : (α × γ) × δ → ℝ) (hf_meas : Measurable f) {C : ℝ} (hf_bdd : ∀ x, |f x| ≤ C) :
    ∫ p, f p ∂((P_Z.prod μS) ⊗ₘ κ) =
      ∫ q, f ((q.1.1.1, q.1.2), q.2) ∂(((P_Z.prod P_U).prod μS) ⊗ₘ κ_det) := by
  classical
  have := hP_Z; have := hP_U; have := hμS; have := hκ_det
  have := hκ_ZU_m; have := hκ_S_m; have := hκ_m
  let κ_lift := κ_ZU.prod κ_S
  have hf_int1 : Integrable f ((P_Z.prod μS) ⊗ₘ κ) := Integrable.of_bound
    hf_meas.aestronglyMeasurable C (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hf_bdd x)
  have hf_int2 : Integrable (fun q : ((α × β) × γ) × δ ↦ f ((q.1.1.1, q.1.2), q.2))
      (((P_Z.prod P_U).prod μS) ⊗ₘ κ_det) := Integrable.of_bound
    (hf_meas.comp (((measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk
      (measurable_snd.comp measurable_fst)).prodMk measurable_snd)).aestronglyMeasurable
    C (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hf_bdd _)
  rw [Measure.integral_compProd hf_int1, Measure.integral_compProd hf_int2]
  have hbdd_inner : ∀ (zu : α × β) (S : γ),
      |∫ Q, f ((zu.1, S), Q) ∂(κ_det (zu, S))| ≤ C := fun zu S ↦ by
    have hf_slice_int : Integrable (fun Q : δ ↦ f ((zu.1, S), Q)) (κ_det (zu, S)) :=
      Integrable.of_bound
        (hf_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        C (ae_of_all _ fun Q ↦ by rw [Real.norm_eq_abs]; exact hf_bdd _)
    exact (abs_integral_le_integral_abs.trans
      (integral_mono hf_slice_int.norm (integrable_const C) (fun Q ↦ hf_bdd _))).trans_eq (by simp)
  have hinner1 : ∀ zs : α × γ,
      (∫ Q, f (zs, Q) ∂(κ zs)) = ∫ U, (∫ Q, f (zs, Q) ∂(κ_det ((zs.1, U), zs.2))) ∂P_U := by
    intro zs; rw [hκ_eq]
    change (∫ Q, f (zs, Q) ∂(κ_det ∘ₘ (κ_lift zs))) = _
    have hf_zs : Measurable fun Q : δ ↦ f (zs, Q) :=
      hf_meas.comp (measurable_const.prodMk measurable_id)
    rw [integral_comp_general (κ_lift zs) κ_det hf_zs (fun Q ↦ hf_bdd (zs, Q))]
    have hlift_eq : κ_lift zs = ((Measure.dirac zs.1).prod P_U).prod (Measure.dirac zs.2) := by
      ext s hs; simp [κ_lift, ProbabilityTheory.Kernel.prod_apply, hκ_ZU zs, hκ_S zs]
    have hbdd_zs : ∀ aug : (α × β) × γ, |∫ Q, f (zs, Q) ∂(κ_det aug)| ≤ C := fun aug ↦ by
      have hf_zs_int : Integrable (fun Q : δ ↦ f (zs, Q)) (κ_det aug) :=
        Integrable.of_bound hf_zs.aestronglyMeasurable C (ae_of_all _ fun Q ↦ by
          rw [Real.norm_eq_abs]; exact hf_bdd _)
      exact (abs_integral_le_integral_abs.trans
        (integral_mono hf_zs_int.norm (integrable_const C) (fun Q ↦ hf_bdd _))).trans_eq (by simp)
    have hsm_k : StronglyMeasurable fun aug : (α × β) × γ ↦ ∫ Q, f (zs, Q) ∂(κ_det aug) :=
      StronglyMeasurable.integral_kernel_prod_right (κ := κ_det)
        (f := fun (_ : (α × β) × γ) (Q : δ) ↦ f (zs, Q))
        (hf_meas.comp (measurable_const.prodMk measurable_snd)).stronglyMeasurable
    rw [hlift_eq, integral_prod
      (fun aug : (α × β) × γ ↦ ∫ Q, f (zs, Q) ∂(κ_det aug))
      (Integrable.of_bound hsm_k.aestronglyMeasurable
        C (ae_of_all _ fun aug ↦ by rw [Real.norm_eq_abs]; exact hbdd_zs aug))]
    have hdir2 : ∀ x : α × β,
        (∫ y : γ, ∫ Q, f (zs, Q) ∂(κ_det (x, y)) ∂Measure.dirac zs.2) =
          ∫ Q, f (zs, Q) ∂(κ_det (x, zs.2)) := fun _ ↦ integral_dirac _ _
    simp_rw [hdir2]
    rw [integral_prod
      (fun zu : α × β ↦ ∫ Q, f (zs, Q) ∂(κ_det (zu, zs.2)))
      (Integrable.of_bound
        (hsm_k.comp_measurable (measurable_id.prodMk measurable_const)).aestronglyMeasurable
        C (ae_of_all _ fun zu ↦ by rw [Real.norm_eq_abs]; exact hbdd_zs (zu, zs.2)))]
    exact integral_dirac _ _
  simp_rw [hinner1]
  have hm_aug : Measurable fun q : ((α × β) × γ) × δ ↦ f ((q.1.1.1, q.1.2), q.2) :=
    hf_meas.comp (((measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk
      (measurable_snd.comp measurable_fst)).prodMk measurable_snd)
  have hsm_kern : StronglyMeasurable fun aug : (α × β) × γ ↦
      ∫ Q, f ((aug.1.1, aug.2), Q) ∂(κ_det aug) :=
    StronglyMeasurable.integral_kernel_prod_right (κ := κ_det)
      (f := fun (aug : (α × β) × γ) (Q : δ) ↦ f ((aug.1.1, aug.2), Q))
      hm_aug.stronglyMeasurable
  have hsm_S : StronglyMeasurable fun zu : α × β ↦
      ∫ S, ∫ Q, f ((zu.1, S), Q) ∂(κ_det (zu, S)) ∂μS :=
    hsm_kern.integral_prod_right'
  have hsm_U : StronglyMeasurable fun zs : α × γ ↦
      ∫ U, ∫ Q, f (zs, Q) ∂(κ_det ((zs.1, U), zs.2)) ∂P_U :=
    (hsm_kern.comp_measurable (((measurable_fst.comp measurable_fst).prodMk measurable_snd).prodMk
      (measurable_snd.comp measurable_fst))).integral_prod_right'
  rw [integral_prod
      (fun zs : α × γ ↦ ∫ U, ∫ Q, f (zs, Q) ∂(κ_det ((zs.1, U), zs.2)) ∂P_U)
      (Integrable.of_bound hsm_U.aestronglyMeasurable C (ae_of_all _ fun zs ↦ by
        rw [Real.norm_eq_abs]
        have hsm_u1 : StronglyMeasurable fun U : β ↦ ∫ Q, f (zs, Q) ∂(κ_det ((zs.1, U), zs.2)) :=
          hsm_kern.comp_measurable ((measurable_const.prodMk measurable_id).prodMk measurable_const)
        exact (abs_integral_le_integral_abs.trans
          (integral_mono (Integrable.of_bound hsm_u1.aestronglyMeasurable C
            (ae_of_all _ fun U ↦ by rw [Real.norm_eq_abs]; exact hbdd_inner (zs.1, U) zs.2)).norm
            (integrable_const C) (fun U ↦ hbdd_inner (zs.1, U) zs.2))).trans_eq (by simp))),
    integral_prod
      (fun aug : (α × β) × γ ↦ ∫ Q, f ((aug.1.1, aug.2), Q) ∂(κ_det aug))
      (Integrable.of_bound hsm_kern.aestronglyMeasurable C (ae_of_all _ fun aug ↦ by
        rw [Real.norm_eq_abs]; exact hbdd_inner aug.1 aug.2)),
    integral_prod
      (fun zu : α × β ↦ ∫ S, ∫ Q, f ((zu.1, S), Q) ∂(κ_det (zu, S)) ∂μS)
      (Integrable.of_bound hsm_S.aestronglyMeasurable C (ae_of_all _ fun zu ↦ by
        rw [Real.norm_eq_abs]
        have hsm_s1 : StronglyMeasurable fun S : γ ↦ ∫ Q, f ((zu.1, S), Q) ∂(κ_det (zu, S)) :=
          hsm_kern.comp_measurable (measurable_const.prodMk measurable_id)
        exact (abs_integral_le_integral_abs.trans
          (integral_mono (Integrable.of_bound hsm_s1.aestronglyMeasurable C
            (ae_of_all _ fun S ↦ by rw [Real.norm_eq_abs]; exact hbdd_inner zu S)).norm
            (integrable_const C) (fun S ↦ hbdd_inner zu S))).trans_eq (by simp)))]
  refine integral_congr_ae (ae_of_all _ fun Z ↦ ?_)
  dsimp only
  rw [integral_integral_swap]
  have hsm_p : StronglyMeasurable fun p : γ × β ↦ ∫ Q, f ((Z, p.1), Q) ∂(κ_det ((Z, p.2), p.1)) :=
    hsm_kern.comp_measurable ((measurable_const.prodMk measurable_snd).prodMk measurable_fst)
  refine Integrable.of_bound hsm_p.aestronglyMeasurable C (ae_of_all _ fun p ↦ ?_)
  rw [Real.norm_eq_abs]; exact hbdd_inner (Z, p.2) p.1

end SparseApproximationSetup

end Papers.arxiv_2607_12263
