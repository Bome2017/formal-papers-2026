module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marek Gałązka and Hanna Wdowicka, "Total Path
   Length in Power-Weight Recursive Trees: Martingale Limits and Global Fluctuations",
   arXiv:2610.00614 (v1), https://arxiv.org/abs/2610.00614. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2610_00614.Model

import Mathlib.Data.Finset.Prod
import Mathlib.Probability.UniformOn
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Exact Linear-Time Rejection-Free Generator for the Young-Age Tree

This module formalizes the two-sample ordered-distinct-pair parent rule, the rejection-free
sampling bijection, the parent-array generator consuming $2(n - 1)$ independent uniform integer
draws, and the single-counter streaming state machine for the young-age preferential recursive tree
($\alpha = 1$) from Section 3 of Gałązka and Wdowicka, *Total Path Length in Power-Weight Recursive
Trees: Martingale Limits and Global Fluctuations* (`arXiv:2610.00614v1`), in Lean with standard
axioms.

## Main declarations

* `Papers.«arxiv-2610.00614».distinctPairFinset`, `Papers.«arxiv-2610.00614».distinctPairPMF`,
  `Papers.«arxiv-2610.00614».distinctPairPMF_map_apply`,
  `Papers.«arxiv-2610.00614».uniformOfFinset_distinctPairFinset_map_eq`,
  `Papers.«arxiv-2610.00614».distinctPairPMF_toMeasure_map_eq`:
  ordered distinct pairs $\{(u, v) : 1 \le u, v \le n,\ u \ne v\}$ and Proposition 3.1 proving
  that $\max(U, V) - 1$ has the exact young-age parent law $2 i / (n (n - 1))$.
* `Papers.«arxiv-2610.00614».rejectionFreePairEquiv`,
  `Papers.«arxiv-2610.00614».youngAgeStepSample`:
  explicit rejection-free bijection from $\{1, \ldots, n\} \times \{1, \ldots, n - 1\}$ onto
  `distinctPairFinset n` and single-step parent draw.
* `Papers.«arxiv-2610.00614».generateYoungAgeParents`,
  `Papers.«arxiv-2610.00614».youngAgeSampleMeasure`,
  `Papers.«arxiv-2610.00614».map_generateYoungAgeParents_eq`:
  rejection-free parent-array generator consuming $2(n - 1)$ independent uniform integer draws and
  producing $(K_2, \ldots, K_n)$ with its exact joint distribution under `powerTreeMeasure 1`.
* `Papers.«arxiv-2610.00614».YoungAgeStreamState`,
  `Papers.«arxiv-2610.00614».youngAgeStreamStep`,
  `Papers.«arxiv-2610.00614».runYoungAgeStream`,
  `Papers.«arxiv-2610.00614».runYoungAgeStream_snd_eq_generateYoungAgeParents`,
  `Papers.«arxiv-2610.00614».map_runYoungAgeStream_snd_eq`:
  single-counter streaming transition step, its full $n - 1$-step execution from initial state
  `⟨0⟩`, agreement with `generateYoungAgeParents`, and exact joint edge-stream law under
  `powerTreeMeasure 1`.

## Source correspondence

* Section 3, Proposition 3.1 (`sec:sampling`, `eq:young-parent`, `prop:sampler`, `eq:sampler`):
  `distinctPairFinset`, `card_distinctPairFinset`, `distinctPairPMF`, `distinctPairPMF_map_apply`,
  `uniformOfFinset_distinctPairFinset_map_eq`, `distinctPairPMF_toMeasure_map_eq`.
* Section 3, Implementation and Corollary 3.2 (`cor:generator`):
  `rejectionFreePairEquiv`, `youngAgeStepSample`, `generateYoungAgeParents`,
  `youngAgeSampleMeasure`, `map_generateYoungAgeParents_eq`, `YoungAgeStreamState`,
  `youngAgeStreamStep`, `runYoungAgeStream`, `runYoungAgeStream_snd_eq_generateYoungAgeParents`,
  `map_runYoungAgeStream_snd_eq`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace Papers.arxiv_2610_00614

/-- Finite set $\{(u, v) : 1 \le u, v \le n,\ u \ne v\}$ of ordered distinct pairs. -/
def distinctPairFinset (n : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter (fun p ↦ p.1 ≠ p.2)

/-- Unfolding identity for `distinctPairFinset`. -/
theorem distinctPairFinset_def (n : ℕ) :
    distinctPairFinset n = (Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter (fun p ↦ p.1 ≠ p.2) := by rfl

/-- Membership characterization for `distinctPairFinset`. -/
@[simp]
theorem mem_distinctPairFinset {n : ℕ} {p : ℕ × ℕ} :
    p ∈ distinctPairFinset n ↔ (1 ≤ p.1 ∧ p.1 ≤ n) ∧ (1 ≤ p.2 ∧ p.2 ≤ n) ∧ p.1 ≠ p.2 := by
  simp only [distinctPairFinset_def, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  tauto

/-- Cardinality of `distinctPairFinset n` is $n (n - 1)$. -/
theorem card_distinctPairFinset (n : ℕ) : (distinctPairFinset n).card = n * (n - 1) := by
  have hoff : distinctPairFinset n = (Finset.Icc 1 n).offDiag := by
    ext ⟨u, v⟩
    simp only [distinctPairFinset, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
      Finset.mem_offDiag]
    tauto
  rw [hoff, Finset.offDiag_card, Nat.card_Icc]
  rcases n with _ | m
  · simp
  · simp only [Nat.add_sub_cancel_right]; ring_nf; omega

private theorem card_distinctPairFinset_max_sub_one {n i : ℕ} (hi1 : 1 ≤ i) (hin : i < n) :
    ((distinctPairFinset n).filter (fun p ↦ max p.1 p.2 - 1 = i)).card = 2 * i := by
  let S₁ : Finset (ℕ × ℕ) := (Finset.Icc 1 i).image (fun v ↦ (i + 1, v))
  let S₂ : Finset (ℕ × ℕ) := (Finset.Icc 1 i).image (fun u ↦ (u, i + 1))
  have hfilter : (distinctPairFinset n).filter (fun p ↦ max p.1 p.2 - 1 = i) = S₁ ∪ S₂ := by
    ext ⟨u, v⟩
    simp only [Finset.mem_filter, distinctPairFinset_def, Finset.mem_product, Finset.mem_Icc,
      Finset.mem_union, S₁, S₂, Finset.mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨⟨⟨hu1, _⟩, ⟨hv1, _⟩⟩, huv⟩, hmax⟩
      have hm2 : 2 ≤ max u v := by omega
      have hm_eq : max u v = i + 1 := by omega
      rcases le_or_gt u v with hle | hgt
      · right; rw [max_eq_right hle] at hm_eq; exact ⟨u, ⟨hu1, by omega⟩, rfl, hm_eq.symm⟩
      · left; rw [max_eq_left hgt.le] at hm_eq; exact ⟨v, ⟨hv1, by omega⟩, hm_eq.symm, rfl⟩
    · rintro (⟨v', ⟨hv1, hvi⟩, rfl, rfl⟩ | ⟨u', ⟨hu1, hui⟩, rfl, rfl⟩)
      · exact ⟨⟨⟨⟨by omega, by omega⟩, ⟨hv1, by omega⟩⟩, by omega⟩,
          by rw [max_eq_left (by omega)]; omega⟩
      · exact ⟨⟨⟨⟨hu1, by omega⟩, ⟨by omega, by omega⟩⟩, by omega⟩,
          by rw [max_eq_right (by omega)]; omega⟩
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]; intro p hp1 hp2
    simp only [S₁, S₂, Finset.mem_image, Finset.mem_Icc] at hp1 hp2
    obtain ⟨v, ⟨_, hvi⟩, hv_eq⟩ := hp1; obtain ⟨u, ⟨_, _⟩, hu_eq⟩ := hp2
    rw [← hv_eq] at hu_eq; injection hu_eq with _ hv2; omega
  have hc1 : S₁.card = i := by
    rw [Finset.card_image_of_injective _ fun a b h ↦ by injection h, Nat.card_Icc]; omega
  have hc2 : S₂.card = i := by
    rw [Finset.card_image_of_injective _ fun a b h ↦ by injection h, Nat.card_Icc]; omega
  rw [hfilter, Finset.card_union_of_disjoint hdisj, hc1, hc2, two_mul]

/-- Uniform probability mass function over `distinctPairFinset n` for $n \ge 2$. -/
noncomputable def distinctPairPMF {n : ℕ} (hn : 2 ≤ n) : PMF (ℕ × ℕ) :=
  PMF.ofFinset
    (fun p ↦ if p ∈ distinctPairFinset n then ((distinctPairFinset n).card : ℝ≥0∞)⁻¹ else 0)
    (distinctPairFinset n)
    (by
      have hcard : (distinctPairFinset n).card ≠ 0 := by
        rw [card_distinctPairFinset]; exact Nat.mul_ne_zero (by omega) (by omega)
      rw [Finset.sum_congr rfl fun p hp ↦ ite_eq_left_iff.mpr fun hnot ↦ (hnot hp).elim,
        Finset.sum_const, nsmul_eq_mul,
        ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hcard) (ENNReal.natCast_ne_top _)])
    (fun p hp ↦ ite_eq_right_iff.mpr fun hmem ↦ (hp hmem).elim)

/-- Pointwise probability mass assigned by `distinctPairPMF` to an ordered pair `p : ℕ × ℕ`. -/
@[simp]
theorem distinctPairPMF_apply {n : ℕ} (hn : 2 ≤ n) (p : ℕ × ℕ) :
    distinctPairPMF hn p =
      if p ∈ distinctPairFinset n then ((distinctPairFinset n).card : ℝ≥0∞)⁻¹ else 0 := by
  simp [distinctPairPMF]

/-- `distinctPairPMF` induces Mathlib's `Measure.uniformOfFinset` on `distinctPairFinset n`. -/
theorem distinctPairPMF_toMeasure_eq {n : ℕ} (hn : 2 ≤ n) :
    (distinctPairPMF hn).toMeasure =
      MeasureTheory.Measure.uniformOfFinset (distinctPairFinset n) := by
  refine Measure.ext_of_singleton fun p ↦ ?_
  rw [PMF.toMeasure_apply_singleton _ p (measurableSet_singleton p), distinctPairPMF_apply,
    Measure.uniformOfFinset_apply_singleton]
  split_ifs <;> rfl

/-- Two-sample parent rule: for $n \ge 2$ and $1 \le i < n$, mapping the uniform `PMF` on ordered
distinct pairs by $(u, v) \mapsto \max(u, v) - 1$ assigns probability $2 i / (n (n - 1))$. -/
theorem distinctPairPMF_map_apply {n i : ℕ} (hn : 2 ≤ n) (hi1 : 1 ≤ i) (hin : i < n) :
    ((distinctPairPMF hn).map (fun p ↦ max p.1 p.2 - 1)) i =
      ENNReal.ofReal (2 * (i : ℝ) / ((n : ℝ) * (n - 1 : ℝ))) := by
  classical
  let f : ℕ × ℕ → ℕ := fun p ↦ max p.1 p.2 - 1
  have hm : Measurable f := Measurable.of_discrete
  rw [← PMF.toMeasure_apply_singleton _ i (measurableSet_singleton i),
    ← PMF.toMeasure_map f (distinctPairPMF hn) hm,
    distinctPairPMF_toMeasure_eq hn, Measure.map_apply hm (measurableSet_singleton i),
    Measure.uniformOfFinset_apply]
  have hfilt : {p ∈ distinctPairFinset n | p ∈ f ⁻¹' {i}} =
      (distinctPairFinset n).filter (fun p ↦ max p.1 p.2 - 1 = i) := by ext p; simp [f]
  rw [hfilt, card_distinctPairFinset_max_sub_one hi1 hin, card_distinctPairFinset]
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn_pos : 0 < (n : ℝ) * ((n : ℝ) - 1) := mul_pos (by positivity) (by linarith)
  rw [ENNReal.ofReal_div_of_pos hn_pos]
  congr 1
  · rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, ENNReal.ofReal_natCast]; norm_cast
  · have hcast : ((n * (n - 1) : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
      rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]
    rw [← hcast, ENNReal.ofReal_natCast]

/-- Two-sample parent rule at the measure level: pushing `Measure.uniformOfFinset` on
`distinctPairFinset n` forward by $(u, v) \mapsto \max(u, v) - 1$ yields the exact young-age parent
law `(powerTreeMeasure 1).map (parentChoice n)`. -/
theorem uniformOfFinset_distinctPairFinset_map_eq {n : ℕ} (hn : 2 ≤ n) :
    (MeasureTheory.Measure.uniformOfFinset (distinctPairFinset n)).map (fun p ↦ max p.1 p.2 - 1) =
      (powerTreeMeasure 1).map (parentChoice n) := by
  classical
  let f : ℕ × ℕ → ℕ := fun p ↦ max p.1 p.2 - 1
  have hm1 : Measurable f := Measurable.of_discrete
  have hm2 : Measurable (parentChoice n) := measurable_parentChoice n
  refine Measure.ext_of_singleton fun k ↦ ?_
  by_cases hk : 1 ≤ k ∧ k < n
  · have hlhs : ((Measure.uniformOfFinset (distinctPairFinset n)).map f) {k} =
        ENNReal.ofReal (2 * (k : ℝ) / ((n : ℝ) * (n - 1 : ℝ))) := by
      rw [← distinctPairPMF_toMeasure_eq hn, PMF.toMeasure_map f (distinctPairPMF hn) hm1,
        PMF.toMeasure_apply_singleton _ k (measurableSet_singleton k)]
      exact distinctPairPMF_map_apply hn hk.1 hk.2
    have hrhs : ((powerTreeMeasure 1).map (parentChoice n)) {k} =
        ENNReal.ofReal (2 * (k : ℝ) / ((n : ℝ) * (n - 1 : ℝ))) := by
      rw [Measure.map_apply hm2 (measurableSet_singleton k), ← measureReal_youngAge_parentChoice
        hn hk.1 hk.2, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
      rfl
    rw [hlhs, hrhs]
  · have hlhs : ((Measure.uniformOfFinset (distinctPairFinset n)).map f) {k} = 0 := by
      rw [Measure.map_apply hm1 (measurableSet_singleton k), Measure.uniformOfFinset_apply]
      have hemp : {p ∈ distinctPairFinset n | p ∈ f ⁻¹' {k}} = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro ⟨u, v⟩ hmem
        dsimp only [f] at hmem
        simp only [Finset.mem_filter, distinctPairFinset_def, Finset.mem_product, Finset.mem_Icc,
          Set.mem_preimage, Set.mem_singleton_iff] at hmem
        obtain ⟨⟨⟨⟨hu1, hun⟩, ⟨hv1, hvn⟩⟩, huv⟩, hkeq⟩ := hmem
        apply hk; omega
      rw [hemp]; simp
    have hrhs : ((powerTreeMeasure 1).map (parentChoice n)) {k} = 0 := by
      rw [Measure.map_apply hm2 (measurableSet_singleton k)]
      have hemp : parentChoice n ⁻¹' {k} = (∅ : Set TreeSampleSpace) := by
        ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false,
          iff_false]
        intro hkeq; have hmem := parentChoice_mem_Ico hn ω
        exact hk ⟨hkeq ▸ hmem.1, hkeq ▸ hmem.2⟩
      rw [hemp]; simp
    rw [hlhs, hrhs]

/-- The measure induced by mapping `distinctPairPMF` under $(u, v) \mapsto \max(u, v) - 1$ equals
the young-age parent law `(powerTreeMeasure 1).map (parentChoice n)`. -/
theorem distinctPairPMF_toMeasure_map_eq {n : ℕ} (hn : 2 ≤ n) :
    ((distinctPairPMF hn).map (fun p ↦ max p.1 p.2 - 1)).toMeasure =
      (powerTreeMeasure 1).map (parentChoice n) := by
  rw [← PMF.toMeasure_map (fun p ↦ max p.1 p.2 - 1) (distinctPairPMF hn) Measurable.of_discrete,
    distinctPairPMF_toMeasure_eq hn, uniformOfFinset_distinctPairFinset_map_eq hn]

/-- Rejection-free bijection between $\{1, \ldots, n\} \times \{1, \ldots, n - 1\}$ and
`distinctPairFinset n` sending $(u, r)$ to $(u, r)$ if $r < u$ and $(u, r + 1)$ if $r \ge u$. -/
def rejectionFreePairEquiv (n : ℕ) :
    ↥(Finset.Icc 1 n ×ˢ Finset.Icc 1 (n - 1)) ≃ ↥(distinctPairFinset n) where
  toFun x :=
    ⟨(x.1.1, if x.1.2 < x.1.1 then x.1.2 else x.1.2 + 1), by
      have hx := x.2; simp only [Finset.mem_product, Finset.mem_Icc] at hx
      simp only [distinctPairFinset_def, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      split_ifs with hlt <;> omega⟩
  invFun y :=
    ⟨(y.1.1, if y.1.2 < y.1.1 then y.1.2 else y.1.2 - 1), by
      have hy := y.2
      simp only [distinctPairFinset_def, Finset.mem_filter, Finset.mem_product,
        Finset.mem_Icc] at hy ⊢
      split_ifs with hlt <;> omega⟩
  left_inv x := by
    ext
    · rfl
    · dsimp
      by_cases hlt : x.1.2 < x.1.1
      · simp [hlt]
      · have hnot : ¬ x.1.2 + 1 < x.1.1 := by omega
        simp [hlt, hnot]
  right_inv y := by
    have hy := y.2
    simp only [distinctPairFinset_def, Finset.mem_filter, Finset.mem_product,
      Finset.mem_Icc] at hy
    ext
    · rfl
    · dsimp
      by_cases hlt : y.1.2 < y.1.1
      · simp [hlt]
      · have hnot : ¬ y.1.2 - 1 < y.1.1 := by omega
        simp only [hlt, ite_false, hnot]; omega

/-- Forward underlying-pair evaluation of `rejectionFreePairEquiv`. -/
@[simp]
theorem coe_rejectionFreePairEquiv_apply (n : ℕ)
    (x : ↥(Finset.Icc 1 n ×ˢ Finset.Icc 1 (n - 1))) :
    (rejectionFreePairEquiv n x : ℕ × ℕ) =
      (x.1.1, if x.1.2 < x.1.1 then x.1.2 else x.1.2 + 1) := by
  rfl

/-- Inverse underlying-pair evaluation of `rejectionFreePairEquiv`. -/
@[simp]
theorem coe_rejectionFreePairEquiv_symm_apply (n : ℕ) (y : ↥(distinctPairFinset n)) :
    ((rejectionFreePairEquiv n).symm y : ℕ × ℕ) =
      (y.1.1, if y.1.2 < y.1.1 then y.1.2 else y.1.2 - 1) := by
  rfl

/-- Single-step rejection-free parent draw for inserting vertex $m + 2$ from a pair of 0-indexed
uniform integer draws in $\mathrm{Fin}(m + 2) \times \mathrm{Fin}(m + 1)$. -/
def youngAgeStepSample (m : ℕ) (s : Fin (m + 2) × Fin (m + 1)) : ℕ :=
  let p := rejectionFreePairEquiv (m + 2)
    ⟨(s.1.val + 1, s.2.val + 1), by
      simp only [Finset.mem_product, Finset.mem_Icc]
      have h1 := s.1.isLt; have h2 := s.2.isLt; omega⟩
  max p.1.1 p.1.2 - 1

/-- Unfolding identity for `youngAgeStepSample`. -/
theorem youngAgeStepSample_def (m : ℕ) (s : Fin (m + 2) × Fin (m + 1)) :
    youngAgeStepSample m s =
      let p := rejectionFreePairEquiv (m + 2)
        ⟨(s.1.val + 1, s.2.val + 1), by
          simp only [Finset.mem_product, Finset.mem_Icc]
          have h1 := s.1.isLt; have h2 := s.2.isLt; omega⟩
      max p.1.1 p.1.2 - 1 := by
  rfl

/-- Explicit arithmetic formula for `youngAgeStepSample`: given 0-indexed draws `s.1 : Fin (m + 2)`
and `s.2 : Fin (m + 1)`, the selected 1-indexed parent is `s.1.val` if `s.2.val < s.1.val` and
`s.2.val + 1` otherwise. -/
@[simp]
theorem youngAgeStepSample_eq_ite (m : ℕ) (s : Fin (m + 2) × Fin (m + 1)) :
    youngAgeStepSample m s = if s.2.val < s.1.val then s.1.val else s.2.val + 1 := by
  dsimp [youngAgeStepSample, rejectionFreePairEquiv]
  split_ifs <;> omega

/-- Every `youngAgeStepSample m s` selects a valid 1-indexed parent in $\{1, \ldots, m + 1\}$. -/
theorem youngAgeStepSample_mem_Ico (m : ℕ) (s : Fin (m + 2) × Fin (m + 1)) :
    1 ≤ youngAgeStepSample m s ∧ youngAgeStepSample m s < m + 2 := by
  rw [youngAgeStepSample_eq_ite]
  have h1 := s.1.isLt
  have h2 := s.2.isLt
  split_ifs <;> omega

/-- Constant-space working state for streaming the edges of a young-age preferential tree. -/
@[ext]
structure YoungAgeStreamState where
  /-- Zero-based insertion step index $m$ (next inserted vertex is $m + 2$). -/
  step : ℕ
  deriving DecidableEq, Repr

/-- Constant-space streaming transition consuming one uniform sample pair and emitting the directed
edge `(step + 2, parent)` while incrementing `step`. -/
def youngAgeStreamStep (st : YoungAgeStreamState)
    (s : Fin (st.step + 2) × Fin (st.step + 1)) : YoungAgeStreamState × (ℕ × ℕ) :=
  (⟨st.step + 1⟩, (st.step + 2, youngAgeStepSample st.step s))

/-- Unfolding identity for `youngAgeStreamStep`. -/
theorem youngAgeStreamStep_def (st : YoungAgeStreamState)
    (s : Fin (st.step + 2) × Fin (st.step + 1)) :
    youngAgeStreamStep st s = (⟨st.step + 1⟩, (st.step + 2, youngAgeStepSample st.step s)) := by
  rfl

/-- Updated streaming state produced by `youngAgeStreamStep`. -/
@[simp]
theorem youngAgeStreamStep_fst (st : YoungAgeStreamState)
    (s : Fin (st.step + 2) × Fin (st.step + 1)) :
    (youngAgeStreamStep st s).1 = ⟨st.step + 1⟩ := by
  rfl

/-- Directed edge `(child, parent)` emitted by `youngAgeStreamStep`. -/
@[simp]
theorem youngAgeStreamStep_snd (st : YoungAgeStreamState)
    (s : Fin (st.step + 2) × Fin (st.step + 1)) :
    (youngAgeStreamStep st s).2 = (st.step + 2, youngAgeStepSample st.step s) := by
  rfl

/-- Exact linear-time, rejection-free parent-array generator consuming $2 (n - 1)$ uniform integer
draws and returning the parent vector $(K_2, \ldots, K_n)$ of length $n - 1$. -/
def generateYoungAgeParents (n : ℕ)
    (samples : ∀ k : Fin (n - 1), Fin (k.val + 2) × Fin (k.val + 1)) : Vector ℕ (n - 1) :=
  Vector.ofFn (fun k ↦ youngAgeStepSample k.val (samples k))

/-- Unfolding identity for `generateYoungAgeParents`. -/
theorem generateYoungAgeParents_def (n : ℕ)
    (samples : ∀ k : Fin (n - 1), Fin (k.val + 2) × Fin (k.val + 1)) :
    generateYoungAgeParents n samples =
      Vector.ofFn (fun k ↦ youngAgeStepSample k.val (samples k)) := by
  rfl

/-- Entrywise evaluation of `generateYoungAgeParents`. -/
@[simp]
theorem getElem_generateYoungAgeParents (n : ℕ)
    (samples : ∀ k : Fin (n - 1), Fin (k.val + 2) × Fin (k.val + 1))
    (i : ℕ) (hi : i < n - 1) :
    (generateYoungAgeParents n samples)[i] = youngAgeStepSample i (samples ⟨i, hi⟩) := by
  simp [generateYoungAgeParents]

private def runYoungAgeStreamAux :
    (m : ℕ) → (∀ k : Fin m, Fin (k.val + 2) × Fin (k.val + 1)) →
      { res : YoungAgeStreamState × Vector (ℕ × ℕ) m // res.1 = ⟨m⟩ }
  | 0, _ => ⟨(⟨0⟩, Vector.ofFn Fin.elim0), rfl⟩
  | m + 1, samples =>
    let prev := runYoungAgeStreamAux m (fun k ↦ samples k.castSucc)
    let s : Fin (prev.1.1.step + 2) × Fin (prev.1.1.step + 1) :=
      (congrArg YoungAgeStreamState.step prev.2).symm ▸ samples (Fin.last m)
    let next := youngAgeStreamStep prev.1.1 s
    ⟨(next.1, prev.1.2.push next.2), by
      rw [youngAgeStreamStep_fst, prev.2]⟩

private theorem runYoungAgeStreamAux_step_snd
    {m : ℕ} (samples : ∀ k : Fin (m + 1), Fin (k.val + 2) × Fin (k.val + 1))
    (prev : { res : YoungAgeStreamState × Vector (ℕ × ℕ) m // res.1 = ⟨m⟩ }) :
    prev.1.2.push
        (youngAgeStreamStep prev.1.1
          ((congrArg YoungAgeStreamState.step prev.2).symm ▸ samples (Fin.last m))).2 =
      prev.1.2.push (m + 2, youngAgeStepSample m (samples (Fin.last m))) := by
  rcases prev with ⟨⟨⟨step⟩, vec⟩, hst⟩
  have hstep : step = m := congrArg YoungAgeStreamState.step hst
  subst hstep
  rfl

private theorem runYoungAgeStreamAux_snd_eq_ofFn :
    ∀ (m : ℕ) (samples : ∀ k : Fin m, Fin (k.val + 2) × Fin (k.val + 1)),
      (runYoungAgeStreamAux m samples).1.2 =
        Vector.ofFn (fun k : Fin m ↦ (k.val + 2, youngAgeStepSample k.val (samples k)))
  | 0, _ => Vector.ext fun _ hi ↦ by omega
  | m + 1, samples => by
    dsimp only [runYoungAgeStreamAux]
    rw [runYoungAgeStreamAux_step_snd,
      runYoungAgeStreamAux_snd_eq_ofFn m (fun k ↦ samples k.castSucc)]
    refine Vector.ext fun i hi ↦ ?_
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hilt | rfl
    · rw [Vector.getElem_push_lt hilt, Vector.getElem_ofFn, Vector.getElem_ofFn]
      rfl
    · rw [Vector.getElem_push_eq, Vector.getElem_ofFn]
      rfl

/-- Full $n - 1$-step execution of `youngAgeStreamStep` starting from initial state `⟨0⟩` over a
sequence of $n - 1$ sample pairs, returning the terminal `YoungAgeStreamState` together with the
vector of $n - 1$ emitted directed edges `(child, parent)`. -/
def runYoungAgeStream (n : ℕ)
    (samples : ∀ k : Fin (n - 1), Fin (k.val + 2) × Fin (k.val + 1)) :
    YoungAgeStreamState × Vector (ℕ × ℕ) (n - 1) :=
  (runYoungAgeStreamAux (n - 1) samples).1

/-- Unfolding identity for `runYoungAgeStream` at $n \le 1$ (zero insertion steps). -/
theorem runYoungAgeStream_of_le_one {n : ℕ} (hn : n ≤ 1)
    (samples : ∀ k : Fin (n - 1), Fin (k.val + 2) × Fin (k.val + 1)) :
    runYoungAgeStream n samples =
      (⟨0⟩, Vector.ofFn fun k ↦ Fin.elim0 (by have := k.isLt; omega)) := by
  rcases n with _ | _ | n
  · rfl
  · rfl
  · omega

/-- Terminal counter state after running `runYoungAgeStream n` is `⟨n - 1⟩`. -/
@[simp]
theorem runYoungAgeStream_fst (n : ℕ)
    (samples : ∀ k : Fin (n - 1), Fin (k.val + 2) × Fin (k.val + 1)) :
    (runYoungAgeStream n samples).1 = ⟨n - 1⟩ :=
  (runYoungAgeStreamAux (n - 1) samples).2

/-- The edge sequence emitted by `runYoungAgeStream n` consists of `(k + 2, youngAgeStepSample k)`
for $0 \le k < n - 1$. -/
theorem runYoungAgeStream_snd_eq_ofFn (n : ℕ)
    (samples : ∀ k : Fin (n - 1), Fin (k.val + 2) × Fin (k.val + 1)) :
    (runYoungAgeStream n samples).2 =
      Vector.ofFn (fun k : Fin (n - 1) ↦ (k.val + 2, youngAgeStepSample k.val (samples k))) :=
  runYoungAgeStreamAux_snd_eq_ofFn (n - 1) samples

/-- Consistency between the streaming machine `runYoungAgeStream` and the array generator
`generateYoungAgeParents`: the streamed directed edges record the exact parent entries of
`generateYoungAgeParents n samples`. -/
theorem runYoungAgeStream_snd_eq_generateYoungAgeParents (n : ℕ)
    (samples : ∀ k : Fin (n - 1), Fin (k.val + 2) × Fin (k.val + 1)) :
    (runYoungAgeStream n samples).2 =
      Vector.ofFn (fun k : Fin (n - 1) ↦
        (k.val + 2, (generateYoungAgeParents n samples)[k.val])) := by
  rw [runYoungAgeStream_snd_eq_ofFn]
  refine Vector.ext fun i hi ↦ ?_
  simp

/-- Entrywise evaluation of the edge vector emitted by `runYoungAgeStream`. -/
@[simp]
theorem getElem_runYoungAgeStream_snd (n : ℕ)
    (samples : ∀ k : Fin (n - 1), Fin (k.val + 2) × Fin (k.val + 1))
    (i : ℕ) (hi : i < n - 1) :
    ((runYoungAgeStream n samples).2)[i] = (i + 2, youngAgeStepSample i (samples ⟨i, hi⟩)) := by
  rw [runYoungAgeStream_snd_eq_ofFn, Vector.getElem_ofFn]

/-- Discrete measurable space on `Vector ℕ m`, scoped to this paper's namespace. -/
scoped instance instMeasurableSpaceVectorNat (m : ℕ) : MeasurableSpace (Vector ℕ m) := ⊤

/-- Singleton sets are measurable in the discrete measurable space on `Vector ℕ m`. -/
scoped instance instMeasurableSingletonClassVectorNat (m : ℕ) :
    MeasurableSingletonClass (Vector ℕ m) := ⟨fun _ ↦ trivial⟩

/-- Discrete measurable space on `Vector (ℕ × ℕ) m`, scoped to this paper's namespace. -/
scoped instance instMeasurableSpaceVectorNatProd (m : ℕ) :
    MeasurableSpace (Vector (ℕ × ℕ) m) := ⊤

/-- Singleton sets are measurable in the discrete measurable space on `Vector (ℕ × ℕ) m`. -/
scoped instance instMeasurableSingletonClassVectorNatProd (m : ℕ) :
    MeasurableSingletonClass (Vector (ℕ × ℕ) m) := ⟨fun _ ↦ trivial⟩

/-- Uniform product measure on the space of $n - 1$ sample pairs
$\prod_{k : \mathrm{Fin}(n - 1)} (\mathrm{Fin}(k + 2) \times \mathrm{Fin}(k + 1))$. -/
noncomputable def youngAgeSampleMeasure (n : ℕ) :
    MeasureTheory.Measure (∀ k : Fin (n - 1), Fin (k.val + 2) × Fin (k.val + 1)) :=
  MeasureTheory.Measure.pi (fun _ ↦ MeasureTheory.Measure.uniformOfFinset Finset.univ)

/-- Unfolding identity for `youngAgeSampleMeasure`. -/
theorem youngAgeSampleMeasure_def (n : ℕ) :
    youngAgeSampleMeasure n =
      MeasureTheory.Measure.pi (fun _ ↦ MeasureTheory.Measure.uniformOfFinset Finset.univ) := by
  rfl

private instance instIsProbUniformUnivStep (m : ℕ) :
    IsProbabilityMeasure (MeasureTheory.Measure.uniformOfFinset
      (Finset.univ : Finset (Fin (m + 2) × Fin (m + 1)))) := by
  rw [← Finset.uniformOn_coe_finset_eq_uniformOfFinset, Finset.coe_univ]
  exact isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty

/-- `youngAgeSampleMeasure n` is a probability measure for every $n \in \mathbb{N}$. -/
instance instIsProbabilityMeasureYoungAgeSampleMeasure (n : ℕ) :
    MeasureTheory.IsProbabilityMeasure (youngAgeSampleMeasure n) := by
  rw [youngAgeSampleMeasure_def]; infer_instance

private theorem map_youngAgeStepSample_eq (m : ℕ) :
    (Measure.uniformOfFinset (Finset.univ : Finset (Fin (m + 2) × Fin (m + 1)))).map
        (youngAgeStepSample m) =
      ((stepPMF (powerWeight 1) (powerWeight_pos 1) m).toMeasure).map
        (fun c : Fin (m + 1) ↦ c.val + 1) := by
  let g : Fin (m + 2) × Fin (m + 1) → ℕ × ℕ := fun s ↦
    (rejectionFreePairEquiv (m + 2)
      ⟨(s.1.val + 1, s.2.val + 1), by
        simp only [Finset.mem_product, Finset.mem_Icc]
        have h1 := s.1.isLt; have h2 := s.2.isLt; omega⟩).1
  have hbij : Set.BijOn g (Set.univ : Set (Fin (m + 2) × Fin (m + 1)))
      (distinctPairFinset (m + 2) : Set (ℕ × ℕ)) := by
    refine ⟨fun s _ ↦ (rejectionFreePairEquiv (m + 2) _).2, fun s₁ _ s₂ _ h ↦ ?_, fun p hp ↦ ?_⟩
    · have hinj := (rejectionFreePairEquiv (m + 2)).injective (Subtype.ext h)
      injection hinj with hpair; injection hpair with h1 h2; ext <;> omega
    · obtain ⟨⟨⟨u, r⟩, hur⟩, heq⟩ := (rejectionFreePairEquiv (m + 2)).surjective ⟨p, hp⟩
      have hur' := hur; simp only [Finset.mem_product, Finset.mem_Icc] at hur'
      refine ⟨(⟨u - 1, by omega⟩, ⟨r - 1, by omega⟩), Set.mem_univ _, ?_⟩
      have hmem2 : (u - 1 + 1, r - 1 + 1) ∈ Finset.Icc 1 (m + 2) ×ˢ Finset.Icc 1 (m + 2 - 1) := by
        simp only [Finset.mem_product, Finset.mem_Icc]; omega
      have hsub : (⟨(u - 1 + 1, r - 1 + 1), hmem2⟩ :
          ↥(Finset.Icc 1 (m + 2) ×ˢ Finset.Icc 1 (m + 2 - 1))) = ⟨(u, r), hur⟩ := by
        ext <;> dsimp <;> omega
      change (rejectionFreePairEquiv (m + 2) ⟨(u - 1 + 1, r - 1 + 1), hmem2⟩).1 = p
      rw [hsub, heq]
  have hmap_g : (Measure.uniformOfFinset
      (Finset.univ : Finset (Fin (m + 2) × Fin (m + 1)))).map g =
      Measure.uniformOfFinset (distinctPairFinset (m + 2)) := by
    rw [← Finset.uniformOn_coe_finset_eq_uniformOfFinset, Finset.coe_univ,
      ← Finset.uniformOn_coe_finset_eq_uniformOfFinset]
    exact hbij.map_uniformOn
  have hpc : parentChoice (m + 2) = (fun c : Fin (m + 1) ↦ c.val + 1) ∘ fun ω ↦ ω m := by
    ext ω; rw [parentChoice_of_ge_two (Nat.le_add_left 2 m)]; rfl
  let maxSub : ℕ × ℕ → ℕ := fun p ↦ max p.1 p.2 - 1
  let addOne : Fin (m + 1) → ℕ := fun c ↦ c.val + 1
  calc
    (Measure.uniformOfFinset (Finset.univ : Finset (Fin (m + 2) × Fin (m + 1)))).map
        (youngAgeStepSample m)
      = ((Measure.uniformOfFinset (Finset.univ : Finset (Fin (m + 2) × Fin (m + 1)))).map g).map
          maxSub :=
        (Measure.map_map (Measurable.of_discrete (f := maxSub))
          (Measurable.of_discrete (f := g))).symm
    _ = (Measure.uniformOfFinset (distinctPairFinset (m + 2))).map maxSub := by rw [hmap_g]
    _ = (powerTreeMeasure 1).map (parentChoice (m + 2)) :=
        uniformOfFinset_distinctPairFinset_map_eq (Nat.le_add_left 2 m)
    _ = ((powerTreeMeasure 1).map (fun ω : TreeSampleSpace ↦ ω m)).map addOne := by
        rw [hpc]
        exact (Measure.map_map (Measurable.of_discrete (f := addOne))
          (measurable_pi_apply m)).symm
    _ = ((stepPMF (powerWeight 1) (powerWeight_pos 1) m).toMeasure).map addOne := by
        rw [powerTreeMeasure_def, treeMeasure_def, Measure.infinitePi_map_eval]

/-- Exact joint parent-array law: under the uniform product measure `youngAgeSampleMeasure n`,
`generateYoungAgeParents n` has the exact joint distribution of $(K_2, \ldots, K_n)$ under
`powerTreeMeasure 1`. -/
theorem map_generateYoungAgeParents_eq (n : ℕ) :
    MeasureTheory.Measure.map (generateYoungAgeParents n) (youngAgeSampleMeasure n) =
      MeasureTheory.Measure.map
        (fun ω ↦ Vector.ofFn (fun k : Fin (n - 1) ↦ parentChoice (k.val + 2) ω))
        (powerTreeMeasure 1) := by
  let ν : ∀ m : ℕ, Measure (Fin (m + 1)) :=
    fun m ↦ (stepPMF (powerWeight 1) (powerWeight_pos 1) m).toMeasure
  let fL : (∀ k : Fin (n - 1), Fin (k.val + 2) × Fin (k.val + 1)) → (Fin (n - 1) → ℕ) :=
    fun s k ↦ youngAgeStepSample k.val (s k)
  let fR : TreeSampleSpace → (Fin (n - 1) → ℕ) := fun ω k ↦ parentChoice (k.val + 2) ω
  have hmL : Measurable fL :=
    measurable_pi_iff.mpr fun k ↦
      (Measurable.of_discrete (f := youngAgeStepSample k.val)).comp (measurable_pi_apply k)
  have hmR : Measurable fR := measurable_pi_iff.mpr fun k ↦ measurable_parentChoice (k.val + 2)
  have hlhs_tuple : (youngAgeSampleMeasure n).map fL =
      Measure.pi (fun k : Fin (n - 1) ↦
        (ν k.val).map (fun c : Fin (k.val + 1) ↦ c.val + 1)) := by
    rw [youngAgeSampleMeasure_def]
    refine (Measure.pi_map_pi (μ := fun k : Fin (n - 1) ↦
      Measure.uniformOfFinset (Finset.univ : Finset (Fin (k.val + 2) × Fin (k.val + 1))))
      (f := fun k ↦ youngAgeStepSample k.val)
      (fun _ ↦ Measurable.of_discrete.aemeasurable)).trans ?_
    congr 1; funext k; exact map_youngAgeStepSample_eq k.val
  let I : Finset ℕ := Finset.range (n - 1)
  let e : I ≃ Fin (n - 1) :=
    { toFun := fun x ↦ ⟨x.1, Finset.mem_range.mp x.2⟩
      invFun := fun k ↦ ⟨k.val, Finset.mem_range.mpr k.isLt⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let proj : TreeSampleSpace → ∀ k : Fin (n - 1), Fin (k.val + 1) := fun ω k ↦ ω k.val
  have hm_proj : Measurable proj := measurable_pi_iff.mpr fun k ↦ measurable_pi_apply k.val
  have hrhs_eval : (powerTreeMeasure 1).map proj = Measure.pi (fun k : Fin (n - 1) ↦ ν k.val) := by
    let me := MeasurableEquiv.piCongrLeft (fun k : Fin (n - 1) ↦ Fin (k.val + 1)) e
    have hcomp : proj = me ∘ I.restrict := rfl
    calc
      (powerTreeMeasure 1).map proj
        = ((Measure.infinitePi ν).map I.restrict).map me := by
          rw [powerTreeMeasure_def, treeMeasure_def, hcomp]
          exact (Measure.map_map me.measurable (Finset.measurable_restrict I)).symm
      _ = (Measure.pi (fun x : I ↦ ν x.1)).map me := by rw [Measure.infinitePi_map_restrict]
      _ = Measure.pi (fun k : Fin (n - 1) ↦ ν k.val) :=
          Measure.pi_map_piCongrLeft e (fun k : Fin (n - 1) ↦ ν k.val)
  let shift : (∀ k : Fin (n - 1), Fin (k.val + 1)) → (Fin (n - 1) → ℕ) := fun g k ↦ (g k).val + 1
  have hm_shift : Measurable shift :=
    measurable_pi_iff.mpr fun k ↦
      (Measurable.of_discrete (f := fun c : Fin (k.val + 1) ↦ c.val + 1)).comp
        (measurable_pi_apply k)
  have hrhs_tuple : (powerTreeMeasure 1).map fR =
      Measure.pi (fun k : Fin (n - 1) ↦
        (ν k.val).map (fun c : Fin (k.val + 1) ↦ c.val + 1)) := by
    have hpc : fR = shift ∘ proj := by
      ext ω k; dsimp [fR, shift, proj]
      rw [parentChoice_of_ge_two (Nat.le_add_left 2 k.val)]; rfl
    calc
      (powerTreeMeasure 1).map fR
        = ((powerTreeMeasure 1).map proj).map shift := by
          rw [hpc]; exact (Measure.map_map hm_shift hm_proj).symm
      _ = (Measure.pi (fun k : Fin (n - 1) ↦ ν k.val)).map shift := by rw [hrhs_eval]
      _ = Measure.pi (fun k : Fin (n - 1) ↦
            (ν k.val).map (fun c : Fin (k.val + 1) ↦ c.val + 1)) :=
          Measure.pi_map_pi (μ := fun k : Fin (n - 1) ↦ ν k.val)
            (f := fun k (c : Fin (k.val + 1)) ↦ c.val + 1)
            fun _ ↦ Measurable.of_discrete.aemeasurable
  have hm_ofFn : Measurable (Vector.ofFn : (Fin (n - 1) → ℕ) → Vector ℕ (n - 1)) :=
    Measurable.of_discrete
  calc
    Measure.map (generateYoungAgeParents n) (youngAgeSampleMeasure n)
      = ((youngAgeSampleMeasure n).map fL).map Vector.ofFn :=
        (Measure.map_map hm_ofFn hmL).symm
    _ = ((powerTreeMeasure 1).map fR).map Vector.ofFn := by rw [hlhs_tuple, hrhs_tuple]
    _ = Measure.map (fun ω ↦ Vector.ofFn (fun k : Fin (n - 1) ↦ parentChoice (k.val + 2) ω))
          (powerTreeMeasure 1) :=
        Measure.map_map hm_ofFn hmR

/-- Exact joint edge-stream law: under `youngAgeSampleMeasure n`, the streamed directed edge list
`(runYoungAgeStream n s).2` generated by iterating `youngAgeStreamStep` has the exact joint
distribution of `((2, K_2), ..., (n, K_n))` under `powerTreeMeasure 1`. -/
theorem map_runYoungAgeStream_snd_eq (n : ℕ) :
    MeasureTheory.Measure.map (fun s ↦ (runYoungAgeStream n s).2) (youngAgeSampleMeasure n) =
      MeasureTheory.Measure.map
        (fun ω ↦ Vector.ofFn (fun k : Fin (n - 1) ↦ (k.val + 2, parentChoice (k.val + 2) ω)))
        (powerTreeMeasure 1) := by
  let attach : Vector ℕ (n - 1) → Vector (ℕ × ℕ) (n - 1) :=
    fun v ↦ Vector.ofFn (fun k : Fin (n - 1) ↦ (k.val + 2, v[k.val]))
  have hm_att : Measurable attach := Measurable.of_discrete
  have hm_gen : Measurable (generateYoungAgeParents n) := by
    have hcomp : generateYoungAgeParents n =
        (Vector.ofFn : (Fin (n - 1) → ℕ) → Vector ℕ (n - 1)) ∘
          fun s k ↦ youngAgeStepSample k.val (s k) := rfl
    rw [hcomp]
    exact Measurable.of_discrete.comp (measurable_pi_iff.mpr fun k ↦
      (Measurable.of_discrete (f := youngAgeStepSample k.val)).comp (measurable_pi_apply k))
  have hm_pc :
      Measurable (fun ω ↦ Vector.ofFn (fun k : Fin (n - 1) ↦ parentChoice (k.val + 2) ω)) := by
    have hcomp : (fun ω ↦ Vector.ofFn (fun k : Fin (n - 1) ↦ parentChoice (k.val + 2) ω)) =
        (Vector.ofFn : (Fin (n - 1) → ℕ) → Vector ℕ (n - 1)) ∘
          fun ω k ↦ parentChoice (k.val + 2) ω := rfl
    rw [hcomp]
    exact Measurable.of_discrete.comp
      (measurable_pi_iff.mpr fun k ↦ measurable_parentChoice (k.val + 2))
  have hL : (fun s ↦ (runYoungAgeStream n s).2) = attach ∘ generateYoungAgeParents n := by
    funext s; refine Vector.ext fun i hi ↦ ?_
    simp [attach, runYoungAgeStream_snd_eq_generateYoungAgeParents]
  have hR :
      (fun ω ↦ Vector.ofFn (fun k : Fin (n - 1) ↦ (k.val + 2, parentChoice (k.val + 2) ω))) =
        attach ∘ fun ω ↦ Vector.ofFn (fun k : Fin (n - 1) ↦ parentChoice (k.val + 2) ω) := by
    funext ω; refine Vector.ext fun i hi ↦ ?_
    simp [attach]
  rw [hL, hR, ← Measure.map_map hm_att hm_gen, map_generateYoungAgeParents_eq n,
    Measure.map_map hm_att hm_pc]

end Papers.arxiv_2610_00614
