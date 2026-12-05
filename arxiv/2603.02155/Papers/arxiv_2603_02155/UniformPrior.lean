module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaixuan Ji, Qingyue Zhao, Heyang Zhao,
   Qiwei Di, Quanquan Gu, "Near-Optimal Regret for KL-Regularized Multi-Armed Bandits",
   arXiv:2603.02155 (v1), https://arxiv.org/abs/2603.02155. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Shannon
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.ConditionalProbability
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Continuous Uniform Bayes Prior Decomposition for the Fast-Rate Lower Bound

This module formalizes the time-invariant continuous uniform Bayes prior on $[-\alpha, \alpha]^S$
and its step-dependent decomposition into an alternating union-of-intervals shift prior
$\mathcal{H}_t^S$ paired with a uniform hypercube perturbation $\{\pm 1\}^S$ from Section 6.2 and
Appendix B.2 (Step 2) of `arXiv:2603.02155v1`.

## Main declarations

- `Papers.arxiv_2603_02155.fastShiftSet`: alternating union of $N$ closed intervals
  $\mathcal{H} = \bigcup_{j=0}^{N-1} [-\alpha + (4j+1)\delta, -\alpha + (4j+3)\delta]$.
- `Papers.arxiv_2603_02155.fastShiftPrior`: product uniform prior on $\mathcal{H}^S$.
- `Papers.arxiv_2603_02155.fastCubePrior`: time-invariant product uniform prior on
  $[-\alpha, \alpha]^S$.
- `Papers.arxiv_2603_02155.isProbabilityMeasure_fastShiftPrior`,
  `Papers.arxiv_2603_02155.isProbabilityMeasure_fastCubePrior`,
  `Papers.arxiv_2603_02155.ae_fastShiftPrior_abs_le`,
  `Papers.arxiv_2603_02155.ae_fastCubePrior_mem_Icc`: probability-measure and almost-everywhere
  support bounds for the shift prior and cube prior.
- `Papers.arxiv_2603_02155.map_fastShiftPrior_prod_bool`: exact measure pushforward identity
  showing that $(x, \mu) \sim \mathrm{Unif}(\mathcal{H}^S) \otimes \mathrm{Unif}(\{\pm 1\}^S)$
  pushed forward along $x + \mu \delta$ has law $\mathrm{Unif}([-\alpha, \alpha]^S)$.
- `Papers.arxiv_2603_02155.integral_fastCubePrior_eq_avg_fastShiftPrior`,
  `Papers.arxiv_2603_02155.integral_fastCubePrior_eq_avg_fastShiftPrior_of_integrable`,
  `Papers.arxiv_2603_02155.le_integral_fastCubePrior_of_avg_shift_ge`: tower-property integral
  decomposition and lower-bound transfer from hypercube-averaged shift instances to the uniform
  cube prior.
- `Papers.arxiv_2603_02155.exists_mem_Icc_ge_integral_fastCubePrior`: existential extraction of
  a concrete parameter $u \in [-\alpha, \alpha]^S$ attaining at least the Bayes expectation.
- `Papers.arxiv_2603_02155.exists_fastShiftPrior_step`: dyadic step-size calibration finding
  $N \ge 1$ and $\delta \in [\delta_{\max}/2, \delta_{\max}]$ with $\alpha = 2 N \delta$.

## Source correspondence

- Summing over time steps via continuous prior (Section 6.2, `main.tex:608-622`, Figure 2
  `\label{fig:unif-prior}`): `fastShiftSet`, `fastShiftPrior`, `fastCubePrior`,
  `map_fastShiftPrior_prod_bool`.
- Step-size calibration and tower-property prior identity: `exists_fastShiftPrior_step`,
  `integral_fastCubePrior_eq_avg_fastShiftPrior`, `le_integral_fastCubePrior_of_avg_shift_ge`,
  `exists_mem_Icc_ge_integral_fastCubePrior`.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2603_02155

/-! ### Alternating shift set and continuous uniform product priors -/

/-- Alternating union of $N$ closed intervals of length $2\delta$,
$\mathcal{H}(\alpha, \delta, N) = \bigcup_{j=0}^{N-1}
[-\alpha + (4j+1)\delta, -\alpha + (4j+3)\delta]$, corresponding to
$\bigcup_{j=1}^{N} [-\alpha + (4j-3)\delta, -\alpha + (4j-1)\delta]$ after $0$-indexing. -/
def fastShiftSet (α δ : ℝ) (N : ℕ) : Set ℝ :=
  ⋃ j ∈ Finset.range N,
    Set.Icc (-α + (4 * (j : ℝ) + 1) * δ) (-α + (4 * (j : ℝ) + 3) * δ)

lemma fastShiftSet_def (α δ : ℝ) (N : ℕ) :
    fastShiftSet α δ N =
      ⋃ j ∈ Finset.range N,
        Set.Icc (-α + (4 * (j : ℝ) + 1) * δ) (-α + (4 * (j : ℝ) + 3) * δ) := by rfl

@[simp]
lemma mem_fastShiftSet_iff {α δ x : ℝ} {N : ℕ} :
    x ∈ fastShiftSet α δ N ↔
      ∃ j < N, -α + (4 * (j : ℝ) + 1) * δ ≤ x ∧ x ≤ -α + (4 * (j : ℝ) + 3) * δ := by
  simp only [fastShiftSet, Set.mem_iUnion, Finset.mem_range, exists_prop, Set.mem_Icc]

/-- Product continuous uniform prior on $\mathcal{H}(\alpha, \delta, N)^S$, constructed from
Lebesgue measure conditioned on `fastShiftSet α δ N` in each coordinate. -/
noncomputable def fastShiftPrior (S : Type*) [Fintype S] (α δ : ℝ) (N : ℕ) : Measure (S → ℝ) :=
  Measure.pi fun _ : S ↦ ProbabilityTheory.cond (volume : Measure ℝ) (fastShiftSet α δ N)

lemma fastShiftPrior_def (S : Type*) [Fintype S] (α δ : ℝ) (N : ℕ) :
    fastShiftPrior S α δ N =
      Measure.pi fun _ : S ↦
        ProbabilityTheory.cond (volume : Measure ℝ) (fastShiftSet α δ N) := by rfl

/-- Time-invariant product continuous uniform prior on $[-\alpha, \alpha]^S$, constructed from
Lebesgue measure conditioned on $[-\alpha, \alpha]$ in each coordinate. -/
noncomputable def fastCubePrior (S : Type*) [Fintype S] (α : ℝ) : Measure (S → ℝ) :=
  Measure.pi fun _ : S ↦ ProbabilityTheory.cond (volume : Measure ℝ) (Set.Icc (-α) α)

lemma fastCubePrior_def (S : Type*) [Fintype S] (α : ℝ) :
    fastCubePrior S α =
      Measure.pi fun _ : S ↦ ProbabilityTheory.cond (volume : Measure ℝ) (Set.Icc (-α) α) := by rfl

/-! ### Measurability, Lebesgue volume, and support bounds -/

private def fastShiftBlock (α δ : ℝ) (j : ℕ) : Set ℝ :=
  Set.Icc (-α + (4 * (j : ℝ) + 1) * δ) (-α + (4 * (j : ℝ) + 3) * δ)

private lemma fastShiftSet_eq_biUnion_block (α δ : ℝ) (N : ℕ) :
    fastShiftSet α δ N = ⋃ j ∈ Finset.range N, fastShiftBlock α δ j := by rfl

/-- The alternating union of intervals `fastShiftSet α δ N` is Borel measurable. -/
theorem measurableSet_fastShiftSet (α δ : ℝ) (N : ℕ) :
    MeasurableSet (fastShiftSet α δ N) := by
  rw [fastShiftSet_eq_biUnion_block]
  exact Finset.measurableSet_biUnion _ fun _ _ ↦ measurableSet_Icc

private lemma pairwiseDisjoint_fastShiftBlock {α δ : ℝ} (hδ : 0 < δ) (N : ℕ) :
    (Finset.range N : Set ℕ).PairwiseDisjoint (fastShiftBlock α δ) := by
  intro j _ k _ hjk
  rw [Function.onFun, Set.disjoint_iff]
  rintro x ⟨hxj, hxk⟩
  simp only [fastShiftBlock, Set.mem_Icc] at hxj hxk
  rcases lt_or_gt_of_ne hjk with hlt | hgt
  · have hnat : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
    linarith [mul_lt_mul_of_pos_right (show 4 * (j : ℝ) + 3 < 4 * (k : ℝ) + 1 by linarith) hδ]
  · have hnat : (k : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
    linarith [mul_lt_mul_of_pos_right (show 4 * (k : ℝ) + 3 < 4 * (j : ℝ) + 1 by linarith) hδ]

/-- Lebesgue volume of `fastShiftSet α δ N` equals $2 N \delta$ for $\delta > 0$. -/
theorem volume_fastShiftSet {α δ : ℝ} (hδ : 0 < δ) (N : ℕ) :
    (volume : Measure ℝ) (fastShiftSet α δ N) = ENNReal.ofReal (2 * (N : ℝ) * δ) := by
  rw [fastShiftSet_eq_biUnion_block,
    measure_biUnion_finset (pairwiseDisjoint_fastShiftBlock hδ N) fun _ _ ↦ measurableSet_Icc]
  have hterm : ∀ j : ℕ, (volume : Measure ℝ) (fastShiftBlock α δ j) = ENNReal.ofReal (2 * δ) := by
    intro j; rw [fastShiftBlock, Real.volume_Icc]; congr 1; ring
  simp_rw [hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg N)]
  congr 1; ring

/-- Every point $x \in \mathcal{H}(\alpha, \delta, N)$ satisfies $|x| \le \alpha - \delta$
whenever $\delta \ge 0$ and $\alpha = 2 N \delta$. -/
theorem abs_le_of_mem_fastShiftSet {α δ x : ℝ} {N : ℕ} (hδ : 0 ≤ δ)
    (hα : α = 2 * (N : ℝ) * δ) (hx : x ∈ fastShiftSet α δ N) :
    |x| ≤ α - δ := by
  rcases mem_fastShiftSet_iff.mp hx with ⟨j, hjN, hlo, hhi⟩
  have hj_nn : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
  have hj_le : (j : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hjN
  have h1 : 1 * δ ≤ (4 * (j : ℝ) + 1) * δ := mul_le_mul_of_nonneg_right (by linarith) hδ
  have h2 : (4 * (j : ℝ) + 3) * δ ≤ (4 * (N : ℝ) - 1) * δ :=
    mul_le_mul_of_nonneg_right (by linarith) hδ
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma isProbabilityMeasure_cond_fastShiftSet {α δ : ℝ} {N : ℕ}
    (hδ : 0 < δ) (hN : 1 ≤ N) (hα : α = 2 * (N : ℝ) * δ) :
    IsProbabilityMeasure (ProbabilityTheory.cond (volume : Measure ℝ) (fastShiftSet α δ N)) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
  have hα_pos : 0 < α := by rw [hα]; positivity
  have hvol : (volume : Measure ℝ) (fastShiftSet α δ N) = ENNReal.ofReal α := by
    rw [volume_fastShiftSet hδ N, ← hα]
  refine cond_isProbabilityMeasure_of_finite ?_ ?_ <;> rw [hvol]
  · exact (ENNReal.ofReal_pos.mpr hα_pos).ne'
  · exact ENNReal.ofReal_ne_top

private lemma isProbabilityMeasure_cond_Icc {α : ℝ} (hα : 0 < α) :
    IsProbabilityMeasure (ProbabilityTheory.cond (volume : Measure ℝ) (Set.Icc (-α) α)) := by
  have hvol : (volume : Measure ℝ) (Set.Icc (-α) α) = ENNReal.ofReal (2 * α) := by
    rw [Real.volume_Icc]; congr 1; ring
  refine cond_isProbabilityMeasure_of_finite ?_ ?_ <;> rw [hvol]
  · exact (ENNReal.ofReal_pos.mpr (by linarith)).ne'
  · exact ENNReal.ofReal_ne_top

/-- When $\delta > 0$, $N \ge 1$, and $\alpha = 2 N \delta$, `fastShiftPrior S α δ N` is a
probability measure on $S \to \mathbb{R}$. -/
theorem isProbabilityMeasure_fastShiftPrior (S : Type*) [Fintype S] {α δ : ℝ} {N : ℕ}
    (hδ : 0 < δ) (hN : 1 ≤ N) (hα : α = 2 * (N : ℝ) * δ) :
    IsProbabilityMeasure (fastShiftPrior S α δ N) := by
  have := isProbabilityMeasure_cond_fastShiftSet hδ hN hα
  rw [fastShiftPrior_def]; infer_instance

/-- When $\alpha > 0$, `fastCubePrior S α` is a probability measure on $S \to \mathbb{R}$. -/
theorem isProbabilityMeasure_fastCubePrior (S : Type*) [Fintype S] {α : ℝ} (hα : 0 < α) :
    IsProbabilityMeasure (fastCubePrior S α) := by
  have := isProbabilityMeasure_cond_Icc hα
  rw [fastCubePrior_def]; infer_instance

/-- Almost every sample $x \sim \mathrm{fastShiftPrior}(S, \alpha, \delta, N)$ satisfies
$|x_i| \le \alpha - \delta$ for all $i \in S$. -/
theorem ae_fastShiftPrior_abs_le (S : Type*) [Fintype S] {α δ : ℝ} {N : ℕ}
    (hδ : 0 < δ) (hN : 1 ≤ N) (hα : α = 2 * (N : ℝ) * δ) :
    ∀ᵐ x ∂(fastShiftPrior S α δ N), ∀ i : S, |x i| ≤ α - δ := by
  let η₁ := ProbabilityTheory.cond (volume : Measure ℝ) (fastShiftSet α δ N)
  have : IsProbabilityMeasure η₁ := isProbabilityMeasure_cond_fastShiftSet hδ hN hα
  rw [fastShiftPrior_def, ae_all_iff]
  intro i
  exact (Measure.quasiMeasurePreserving_eval (fun _ : S ↦ η₁) i).ae
    (ae_cond_of_forall_mem (measurableSet_fastShiftSet α δ N)
      fun _ ht ↦ abs_le_of_mem_fastShiftSet hδ.le hα ht)

/-- Almost every sample $u \sim \mathrm{fastCubePrior}(S, \alpha)$ satisfies
$u_i \in [-\alpha, \alpha]$ for all $i \in S$. -/
theorem ae_fastCubePrior_mem_Icc (S : Type*) [Fintype S] {α : ℝ} (hα : 0 < α) :
    ∀ᵐ u ∂(fastCubePrior S α), ∀ i : S, u i ∈ Set.Icc (-α) α := by
  let η₁ := ProbabilityTheory.cond (volume : Measure ℝ) (Set.Icc (-α) α)
  have : IsProbabilityMeasure η₁ := isProbabilityMeasure_cond_Icc hα
  rw [fastCubePrior_def, ae_all_iff]
  exact fun i ↦ (Measure.quasiMeasurePreserving_eval (fun _ : S ↦ η₁) i).ae
    (ae_cond_mem measurableSet_Icc)

/-! ### One-dimensional and $S$-dimensional uniform prior decomposition -/

private def shiftCoord (δ : ℝ) (p : ℝ × Bool) : ℝ :=
  p.1 + if p.2 then δ else -δ

private lemma measurable_shiftCoord (δ : ℝ) : Measurable (shiftCoord δ) :=
  measurable_fst.add
    ((Measurable.of_discrete (f := fun b : Bool ↦ if b then δ else -δ)).comp measurable_snd)

private lemma volume_Icc_inter_preimage_add_const (a b c : ℝ) (E : Set ℝ) :
    (volume : Measure ℝ) (Set.Icc a b ∩ ((fun x : ℝ ↦ x + c) ⁻¹' E)) =
      (volume : Measure ℝ) (Set.Icc (a + c) (b + c) ∩ E) := by
  have hpre : (fun y : ℝ ↦ y + (-c)) ⁻¹' (Set.Icc a b ∩ ((fun x : ℝ ↦ x + c) ⁻¹' E)) =
      Set.Icc (a + c) (b + c) ∩ E := by
    ext y
    simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_Icc]
    exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨⟨by linarith, by linarith⟩, by simpa [add_assoc] using h3⟩,
      fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨⟨by linarith, by linarith⟩, by simpa [add_assoc] using h3⟩⟩
  rw [← hpre, measure_preimage_add_right]

private lemma volume_Icc_inter_add_adj {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) {E : Set ℝ}
    (hE : MeasurableSet E) :
    (volume : Measure ℝ) (Set.Icc a b ∩ E) + (volume : Measure ℝ) (Set.Icc b c ∩ E) =
      (volume : Measure ℝ) (Set.Icc a c ∩ E) := by
  have hunion : (Set.Icc a b ∩ E) ∪ (Set.Icc b c ∩ E) = Set.Icc a c ∩ E := by
    rw [← Set.union_inter_distrib_right, Set.Icc_union_Icc_eq_Icc hab hbc]
  have haedisj : AEDisjoint (volume : Measure ℝ) (Set.Icc a b ∩ E) (Set.Icc b c ∩ E) := by
    change (volume : Measure ℝ) ((Set.Icc a b ∩ E) ∩ (Set.Icc b c ∩ E)) = 0
    refine measure_mono_null (t := {b}) (fun x hx ↦ ?_) Real.volume_singleton
    simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_singleton_iff] at hx ⊢
    linarith
  rw [← hunion, measure_union₀ (measurableSet_Icc.inter hE).nullMeasurableSet haedisj]

private lemma sum_volume_four_delta_blocks {α δ : ℝ} (hδ : 0 ≤ δ) {E : Set ℝ}
    (hE : MeasurableSet E) :
    ∀ m : ℕ, 1 ≤ m →
      (∑ j ∈ Finset.range m,
        (volume : Measure ℝ)
          (Set.Icc (-α + 4 * (j : ℝ) * δ) (-α + 4 * ((j + 1 : ℕ) : ℝ) * δ) ∩ E)) =
        (volume : Measure ℝ) (Set.Icc (-α) (-α + 4 * (m : ℝ) * δ) ∩ E)
  | 0, hm => by omega
  | 1, _ => by
      simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, mul_zero, zero_mul,
        add_zero, zero_add, Nat.cast_one]
  | m + 2, _ => by
      have hm1 : 1 ≤ m + 1 := Nat.succ_le_succ (Nat.zero_le m)
      rw [Finset.sum_range_succ, sum_volume_four_delta_blocks hδ hE (m + 1) hm1]
      refine volume_Icc_inter_add_adj ?_ ?_ hE
      · linarith [show (0 : ℝ) ≤ 4 * ((m + 1 : ℕ) : ℝ) * δ by positivity]
      · have hle : ((m + 1 : ℕ) : ℝ) ≤ ((m + 1 + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ _
        nlinarith

private lemma volume_fastShiftSet_shifts_eq {α δ : ℝ} {N : ℕ} (hδ : 0 < δ) (hN : 1 ≤ N)
    (hα : α = 2 * (N : ℝ) * δ) {E : Set ℝ} (hE : MeasurableSet E) :
    (volume : Measure ℝ) (fastShiftSet α δ N ∩ ((fun x : ℝ ↦ x + (-δ)) ⁻¹' E)) +
        (volume : Measure ℝ) (fastShiftSet α δ N ∩ ((fun x : ℝ ↦ x + δ) ⁻¹' E)) =
      (volume : Measure ℝ) (Set.Icc (-α) α ∩ E) := by
  have hsplit : ∀ c : ℝ,
      (volume : Measure ℝ) (fastShiftSet α δ N ∩ ((fun x : ℝ ↦ x + c) ⁻¹' E)) =
        ∑ j ∈ Finset.range N,
          (volume : Measure ℝ) (fastShiftBlock α δ j ∩ ((fun x : ℝ ↦ x + c) ⁻¹' E)) := by
    intro c
    have hset : fastShiftSet α δ N ∩ ((fun x : ℝ ↦ x + c) ⁻¹' E) =
        ⋃ j ∈ Finset.range N, (fastShiftBlock α δ j ∩ ((fun x : ℝ ↦ x + c) ⁻¹' E)) := by
      rw [fastShiftSet_eq_biUnion_block, Set.iUnion₂_inter]
    rw [hset, measure_biUnion_finset
      ((pairwiseDisjoint_fastShiftBlock hδ N).mono fun _ ↦ Set.inter_subset_left)
      fun _ _ ↦ measurableSet_Icc.inter (measurable_add_const c hE)]
  rw [hsplit (-δ), hsplit δ, ← Finset.sum_add_distrib]
  have hpair : ∀ j : ℕ,
      (volume : Measure ℝ) (fastShiftBlock α δ j ∩ ((fun x : ℝ ↦ x + (-δ)) ⁻¹' E)) +
          (volume : Measure ℝ) (fastShiftBlock α δ j ∩ ((fun x : ℝ ↦ x + δ) ⁻¹' E)) =
        (volume : Measure ℝ)
          (Set.Icc (-α + 4 * (j : ℝ) * δ) (-α + 4 * ((j + 1 : ℕ) : ℝ) * δ) ∩ E) := by
    intro j
    rw [fastShiftBlock, volume_Icc_inter_preimage_add_const, volume_Icc_inter_preimage_add_const]
    have ha1 : -α + (4 * (j : ℝ) + 1) * δ + -δ = -α + 4 * (j : ℝ) * δ := by ring
    have ha2 : -α + (4 * (j : ℝ) + 3) * δ + -δ = -α + (4 * (j : ℝ) + 2) * δ := by ring
    have ha3 : -α + (4 * (j : ℝ) + 1) * δ + δ = -α + (4 * (j : ℝ) + 2) * δ := by ring
    have ha4 : -α + (4 * (j : ℝ) + 3) * δ + δ = -α + 4 * ((j + 1 : ℕ) : ℝ) * δ := by
      push_cast; ring
    rw [ha1, ha2, ha3, ha4]
    exact volume_Icc_inter_add_adj (by linarith) (by push_cast; linarith) hE
  simp_rw [hpair]
  rw [sum_volume_four_delta_blocks hδ.le hE N hN, show -α + 4 * (N : ℝ) * δ = α by linarith]

private lemma map_cond_fastShiftSet_prod_bool {α δ : ℝ} {N : ℕ} (hδ : 0 < δ) (hN : 1 ≤ N)
    (hα : α = 2 * (N : ℝ) * δ) :
    ((ProbabilityTheory.cond (volume : Measure ℝ) (fastShiftSet α δ N)).prod
        (PMF.uniformFintype Bool).toMeasure).map (shiftCoord δ) =
      ProbabilityTheory.cond (volume : Measure ℝ) (Set.Icc (-α) α) := by
  let η₁ := ProbabilityTheory.cond (volume : Measure ℝ) (fastShiftSet α δ N)
  let β₁ := (PMF.uniformFintype Bool).toMeasure
  have : IsProbabilityMeasure η₁ := isProbabilityMeasure_cond_fastShiftSet hδ hN hα
  have : IsProbabilityMeasure β₁ := PMF.toMeasure.isProbabilityMeasure _
  ext E hE
  rw [Measure.map_apply (measurable_shiftCoord δ) hE,
    Measure.prod_apply_symm ((measurable_shiftCoord δ) hE), lintegral_fintype, Fintype.sum_bool]
  have hβ : ∀ b : Bool, β₁ {b} = (2 : ℝ≥0∞)⁻¹ := fun b ↦ by
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), PMF.uniformFintype_apply,
      Fintype.card_bool, Nat.cast_ofNat]
  have hpre_true : (fun x : ℝ ↦ (x, true)) ⁻¹' (shiftCoord δ ⁻¹' E) =
      (fun x : ℝ ↦ x + δ) ⁻¹' E := rfl
  have hpre_false : (fun x : ℝ ↦ (x, false)) ⁻¹' (shiftCoord δ ⁻¹' E) =
      (fun x : ℝ ↦ x + (-δ)) ⁻¹' E := rfl
  rw [hβ true, hβ false, hpre_true, hpre_false, ← add_mul]
  simp only [ProbabilityTheory.cond_apply (measurableSet_fastShiftSet α δ N)]
  rw [← mul_add, add_comm ((volume : Measure ℝ) (fastShiftSet α δ N ∩ ((fun x ↦ x + δ) ⁻¹' E))),
    volume_fastShiftSet_shifts_eq hδ hN hα hE, volume_fastShiftSet hδ N, ← hα,
    ProbabilityTheory.cond_apply measurableSet_Icc, Real.volume_Icc]
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
  have hα_pos : 0 < α := by rw [hα]; positivity
  rw [show α - -α = 2 * α by ring, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
    ENNReal.ofReal_ofNat]
  have hinv : (2 * ENNReal.ofReal α)⁻¹ = (ENNReal.ofReal α)⁻¹ * (2 : ℝ≥0∞)⁻¹ := by
    rw [mul_comm (2 : ℝ≥0∞), ENNReal.mul_inv (Or.inl (ENNReal.ofReal_pos.mpr hα_pos).ne')
      (Or.inl ENNReal.ofReal_ne_top)]
  rw [hinv, mul_right_comm]

private lemma toMeasure_uniformFintype_fun_bool (S : Type*) [Fintype S] [DecidableEq S] :
    (PMF.uniformFintype (S → Bool)).toMeasure =
      Measure.pi fun _ : S ↦ (PMF.uniformFintype Bool).toMeasure := by
  have : IsProbabilityMeasure (PMF.uniformFintype Bool).toMeasure :=
    PMF.toMeasure.isProbabilityMeasure _
  ext A hA
  classical
  have hdecomp :
      A = ⋃ f ∈ Finset.univ.filter (fun f : S → Bool ↦ f ∈ A), ({f} : Set (S → Bool)) := by
    ext f; simp
  have hdisj : (Finset.univ.filter (fun f : S → Bool ↦ f ∈ A) : Set (S → Bool)).PairwiseDisjoint
      (fun f ↦ ({f} : Set (S → Bool))) :=
    fun _ _ _ _ hfg ↦ Set.disjoint_singleton.mpr hfg
  have hmeas_sing : ∀ f ∈ Finset.univ.filter (fun f : S → Bool ↦ f ∈ A),
      MeasurableSet ({f} : Set (S → Bool)) := fun f _ ↦ measurableSet_singleton f
  rw [hdecomp, measure_biUnion_finset hdisj hmeas_sing, measure_biUnion_finset hdisj hmeas_sing]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton f), PMF.uniformFintype_apply,
    Measure.pi_singleton]
  have hβ : ∀ i : S, (PMF.uniformFintype Bool).toMeasure {f i} = (2 : ℝ≥0∞)⁻¹ := fun i ↦ by
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), PMF.uniformFintype_apply,
      Fintype.card_bool, Nat.cast_ofNat]
  simp_rw [hβ, Finset.prod_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Nat.cast_pow, Nat.cast_ofNat, ENNReal.inv_pow]

/-- Exact $S$-dimensional uniform Bayes prior decomposition: if
$x \sim \mathrm{fastShiftPrior}(S, \alpha, \delta, N)$ and $\mu \sim \mathrm{Unif}(\{\pm 1\}^S)$
independently, then $x + \mu \delta \sim \mathrm{fastCubePrior}(S, \alpha)$. -/
theorem map_fastShiftPrior_prod_bool (S : Type*) [Fintype S] [DecidableEq S] {α δ : ℝ} {N : ℕ}
    (hδ : 0 < δ) (hN : 1 ≤ N) (hα : α = 2 * (N : ℝ) * δ) :
    ((fastShiftPrior S α δ N).prod (PMF.uniformFintype (S → Bool)).toMeasure).map
        (fun p : (S → ℝ) × (S → Bool) ↦ fun i : S ↦ p.1 i + if p.2 i then δ else -δ) =
      fastCubePrior S α := by
  let η₁ : Measure ℝ := ProbabilityTheory.cond (volume : Measure ℝ) (fastShiftSet α δ N)
  let β₁ : Measure Bool := (PMF.uniformFintype Bool).toMeasure
  have : IsProbabilityMeasure η₁ := isProbabilityMeasure_cond_fastShiftSet hδ hN hα
  have : IsProbabilityMeasure β₁ := PMF.toMeasure.isProbabilityMeasure _
  let e := MeasurableEquiv.arrowProdEquivProdArrow ℝ Bool S
  have hmp := measurePreserving_arrowProdEquivProdArrow ℝ Bool S (fun _ ↦ η₁) (fun _ ↦ β₁)
  have hsymm : ((Measure.pi fun _ : S ↦ η₁).prod (Measure.pi fun _ : S ↦ β₁)).map e.symm =
      Measure.pi fun _ : S ↦ η₁.prod β₁ := by
    rw [← hmp.map_eq, Measure.map_map e.symm.measurable e.measurable]; simp [e]
  have hΦ_meas : Measurable (fun q : S → ℝ × Bool ↦ fun i : S ↦ shiftCoord δ (q i)) :=
    Measurable.of_eval fun i ↦ (measurable_shiftCoord δ).comp (measurable_pi_apply i)
  have hcomp : (fun p : (S → ℝ) × (S → Bool) ↦ fun i : S ↦ p.1 i + if p.2 i then δ else -δ) =
      (fun q : S → ℝ × Bool ↦ fun i : S ↦ shiftCoord δ (q i)) ∘ e.symm := rfl
  rw [fastShiftPrior_def, toMeasure_uniformFintype_fun_bool, hcomp,
    ← Measure.map_map hΦ_meas e.symm.measurable]
  change (((Measure.pi fun _ : S ↦ η₁).prod (Measure.pi fun _ : S ↦ β₁)).map e.symm).map
      (fun q : S → ℝ × Bool ↦ fun i : S ↦ shiftCoord δ (q i)) = fastCubePrior S α
  rw [hsymm]
  have hsigma : ∀ _ : S, SigmaFinite ((η₁.prod β₁).map (shiftCoord δ)) := fun _ ↦ by
    dsimp only [η₁, β₁]; rw [map_cond_fastShiftSet_prod_bool hδ hN hα]
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
    have := isProbabilityMeasure_cond_Icc (show 0 < α by rw [hα]; positivity)
    infer_instance
  rw [Measure.pi_map_pi fun _ ↦ (measurable_shiftCoord δ).aemeasurable]
  dsimp only [η₁, β₁]
  simp_rw [map_cond_fastShiftSet_prod_bool hδ hN hα, ← fastCubePrior_def]

/-! ### Tower-property expectation identities and concrete instance extraction -/

private lemma measurable_shiftVec {S : Type*} (δ : ℝ) :
    Measurable (fun p : (S → ℝ) × (S → Bool) ↦ fun i : S ↦ p.1 i + if p.2 i then δ else -δ) :=
  Measurable.of_eval fun i ↦
    ((measurable_pi_apply i).comp measurable_fst).add
      ((Measurable.of_discrete (f := fun b : Bool ↦ if b then δ else -δ)).comp
        ((measurable_pi_apply (X := fun _ : S ↦ Bool) i).comp measurable_snd))

/-- Every bounded measurable real function on $S \to \mathbb{R}$ is integrable under
`fastCubePrior S α` when $\alpha > 0$. -/
theorem integrable_fastCubePrior_of_bounded {S : Type*} [Fintype S] {α : ℝ} (hα : 0 < α)
    {g : (S → ℝ) → ℝ} (hg_meas : Measurable g) (hg_bdd : ∃ B : ℝ, ∀ u, |g u| ≤ B) :
    Integrable g (fastCubePrior S α) := by
  have := isProbabilityMeasure_fastCubePrior S hα
  rcases hg_bdd with ⟨B, hB⟩
  exact Integrable.of_bound hg_meas.aestronglyMeasurable B
    (Filter.Eventually.of_forall fun u ↦ by rw [Real.norm_eq_abs]; exact hB u)

/-- Tower-property expectation decomposition under `Integrable g (fastCubePrior S α)`:
integrating $g(u)$ over $u \sim \mathrm{fastCubePrior}(S, \alpha)$ equals averaging
$\int g(x + \mu \delta)\,d\mathrm{fastShiftPrior}(x)$ uniformly over $\mu \in \{\pm 1\}^S$. -/
theorem integral_fastCubePrior_eq_avg_fastShiftPrior_of_integrable {S : Type*} [Fintype S]
    [DecidableEq S] {α δ : ℝ} {N : ℕ} (hδ : 0 < δ) (hN : 1 ≤ N) (hα : α = 2 * (N : ℝ) * δ)
    {g : (S → ℝ) → ℝ} (hg : Integrable g (fastCubePrior S α)) :
    ∫ u, g u ∂(fastCubePrior S α) =
      (1 / (Fintype.card (S → Bool) : ℝ)) *
        ∑ μ : S → Bool,
          ∫ x, g (fun i ↦ x i + if μ i then δ else -δ) ∂(fastShiftPrior S α δ N) := by
  let νx := fastShiftPrior S α δ N
  let νb := (PMF.uniformFintype (S → Bool)).toMeasure
  let Φ : (S → ℝ) × (S → Bool) → (S → ℝ) := fun p i ↦ p.1 i + if p.2 i then δ else -δ
  have : IsProbabilityMeasure νx := isProbabilityMeasure_fastShiftPrior S hδ hN hα
  have : IsProbabilityMeasure νb := PMF.toMeasure.isProbabilityMeasure _
  have hmap : (νx.prod νb).map Φ = fastCubePrior S α := map_fastShiftPrior_prod_bool S hδ hN hα
  have hg_map : Integrable g ((νx.prod νb).map Φ) := by rwa [hmap]
  have hg_comp : Integrable (fun p ↦ g (Φ p)) (νx.prod νb) :=
    (integrable_map_measure hg_map.aestronglyMeasurable (measurable_shiftVec δ).aemeasurable).mp
      hg_map
  rw [← hmap, integral_map (measurable_shiftVec δ).aemeasurable hg_map.aestronglyMeasurable,
    integral_prod_symm _ hg_comp, integral_fintype Integrable.of_finite]
  have hwt : ∀ μ : S → Bool, νb.real {μ} = 1 / (Fintype.card (S → Bool) : ℝ) := fun μ ↦ by
    rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton μ),
      PMF.uniformFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, one_div]
  simp_rw [smul_eq_mul, hwt, ← Finset.mul_sum]; rfl

/-- Tower-property expectation decomposition for any bounded measurable function
$g : (S \to \mathbb{R}) \to \mathbb{R}$. -/
theorem integral_fastCubePrior_eq_avg_fastShiftPrior {S : Type*} [Fintype S] [DecidableEq S]
    {α δ : ℝ} {N : ℕ} (hδ : 0 < δ) (hN : 1 ≤ N) (hα : α = 2 * (N : ℝ) * δ)
    {g : (S → ℝ) → ℝ} (hg_meas : Measurable g) (hg_bdd : ∃ B : ℝ, ∀ u, |g u| ≤ B) :
    ∫ u, g u ∂(fastCubePrior S α) =
      (1 / (Fintype.card (S → Bool) : ℝ)) *
        ∑ μ : S → Bool,
          ∫ x, g (fun i ↦ x i + if μ i then δ else -δ) ∂(fastShiftPrior S α δ N) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
  exact integral_fastCubePrior_eq_avg_fastShiftPrior_of_integrable hδ hN hα
    (integrable_fastCubePrior_of_bounded (by rw [hα]; positivity) hg_meas hg_bdd)

/-- Direct lower-bound transfer: if a bounded measurable function
$g : (S \to \mathbb{R}) \to \mathbb{R}$ satisfies
$\frac{1}{|\{\pm 1\}^S|} \sum_{\mu} g(x + \mu \delta) \ge c$ for every $x \in [-\alpha + \delta,
\alpha - \delta]^S$, then $\int g(u)\,d\mathrm{fastCubePrior}(u) \ge c$. -/
theorem le_integral_fastCubePrior_of_avg_shift_ge {S : Type*} [Fintype S] [DecidableEq S]
    {α δ c : ℝ} {N : ℕ} (hδ : 0 < δ) (hN : 1 ≤ N) (hα : α = 2 * (N : ℝ) * δ)
    {g : (S → ℝ) → ℝ} (hg_meas : Measurable g) (hg_bdd : ∃ B : ℝ, ∀ u, |g u| ≤ B)
    (havg : ∀ x : S → ℝ, (∀ i : S, |x i| ≤ α - δ) →
      c ≤ (1 / (Fintype.card (S → Bool) : ℝ)) *
        ∑ μ : S → Bool, g (fun i ↦ x i + if μ i then δ else -δ)) :
    c ≤ ∫ u, g u ∂(fastCubePrior S α) := by
  let νx := fastShiftPrior S α δ N
  have : IsProbabilityMeasure νx := isProbabilityMeasure_fastShiftPrior S hδ hN hα
  rcases hg_bdd with ⟨B, hB⟩
  have hint_μ : ∀ μ : S → Bool,
      Integrable (fun x : S → ℝ ↦ g (fun i ↦ x i + if μ i then δ else -δ)) νx := fun μ ↦
    Integrable.of_bound
      (hg_meas.comp (Measurable.of_eval fun i ↦ (measurable_pi_apply i).add_const
        _)).aestronglyMeasurable B
      (Filter.Eventually.of_forall fun _ ↦ by rw [Real.norm_eq_abs]; exact hB _)
  rw [integral_fastCubePrior_eq_avg_fastShiftPrior hδ hN hα hg_meas ⟨B, hB⟩,
    ← integral_finsetSum Finset.univ (fun μ _ ↦ hint_μ μ), ← integral_const_mul]
  have hint_avg : Integrable
      (fun x : S → ℝ ↦ (1 / (Fintype.card (S → Bool) : ℝ)) *
        ∑ μ : S → Bool, g (fun i ↦ x i + if μ i then δ else -δ)) νx :=
    (integrable_finsetSum Finset.univ fun μ _ ↦ hint_μ μ).const_mul _
  rw [← show ∫ _ : S → ℝ, c ∂νx = c by simp]
  exact integral_mono_ae (integrable_const c) hint_avg
    ((ae_fastShiftPrior_abs_le S hδ hN hα).mono fun x hx ↦ havg x hx)

/-- Probabilistic method extraction on $[-\alpha, \alpha]^S$: for any $\alpha > 0$ and any
`fastCubePrior`-integrable $g : (S \to \mathbb{R}) \to \mathbb{R}$, there exists a concrete
parameter $u \in [-\alpha, \alpha]^S$ with $g(u) \ge \int g\,d\mathrm{fastCubePrior}$. -/
theorem exists_mem_Icc_ge_integral_fastCubePrior {S : Type*} [Fintype S] {α : ℝ} (hα : 0 < α)
    {g : (S → ℝ) → ℝ} (hg : Integrable g (fastCubePrior S α)) :
    ∃ u : S → ℝ, (∀ i : S, u i ∈ Set.Icc (-α) α) ∧ ∫ v, g v ∂(fastCubePrior S α) ≤ g u := by
  let μ := fastCubePrior S α
  have : IsProbabilityMeasure μ := isProbabilityMeasure_fastCubePrior S hα
  let c := ∫ v, g v ∂μ
  by_contra hno; push Not at hno
  have hae_pos : ∀ᵐ u ∂μ, 0 < c - g u :=
    (ae_fastCubePrior_mem_Icc S hα).mono fun u hu ↦ sub_pos.mpr (hno u hu)
  have hint_diff : Integrable (fun u ↦ c - g u) μ := (integrable_const c).sub hg
  have hint_zero : ∫ u, (c - g u) ∂μ = 0 := by
    rw [integral_sub (integrable_const c) hg, integral_const, probReal_univ, one_smul, sub_self]
  have hsupp_compl : μ (Function.support (fun u ↦ c - g u))ᶜ = 0 :=
    ae_iff.mp (hae_pos.mono fun _ hu ↦ hu.ne')
  have hsupp_pos : 0 < μ (Function.support (fun u ↦ c - g u)) := by
    have hle := measure_union_le (μ := μ)
      (Function.support (fun u ↦ c - g u)) (Function.support (fun u ↦ c - g u))ᶜ
    rw [Set.union_compl_self, measure_univ, hsupp_compl, add_zero] at hle
    exact zero_lt_one.trans_le hle
  linarith [(integral_pos_iff_support_of_nonneg_ae
    (hae_pos.mono fun _ h ↦ h.le) hint_diff).mpr hsupp_pos]

/-! ### Dyadic step-size calibration -/

/-- Dyadic step-size calibration: whenever $0 < \delta_{\max} \le \alpha$, there exist an integer
$N \ge 1$ and step size $\delta \in [\delta_{\max} / 2, \delta_{\max}]$ such that
$\alpha = 2 N \delta$. -/
theorem exists_fastShiftPrior_step {α δmax : ℝ} (hδ : 0 < δmax) (hα : δmax ≤ α) :
    ∃ (N : ℕ) (δ : ℝ),
      1 ≤ N ∧ 0 < δ ∧ α = 2 * (N : ℝ) * δ ∧ δmax / 2 ≤ δ ∧ δ ≤ δmax := by
  let x : ℝ := α / (2 * δmax)
  have hx_ge_half : 1 / 2 ≤ x := by dsimp [x]; rw [le_div_iff₀ (by positivity)]; linarith
  have hx_pos : 0 < x := by linarith
  let N : ℕ := Nat.ceil x
  have hN_ge_one : 1 ≤ N := Nat.succ_le_of_lt (Nat.ceil_pos.mpr hx_pos)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
  have hx_le_N : α / (2 * δmax) ≤ (N : ℝ) := Nat.le_ceil x
  have hN_le_two_x : (N : ℝ) ≤ 2 * x := by
    rcases le_or_gt x 1 with hx1 | hx1
    · have hN1 : N = 1 :=
        (Nat.ceil_eq_iff (by norm_num)).mpr ⟨by simp [hx_pos], by simpa using hx1⟩
      rw [hN1, Nat.cast_one]; linarith
    · linarith [Nat.ceil_lt_add_one hx_pos.le]
  let δ : ℝ := α / (2 * (N : ℝ))
  have hδ_pos : 0 < δ := div_pos (hδ.trans_le hα) (by positivity)
  have hα_eq : α = 2 * (N : ℝ) * δ := by dsimp [δ]; field_simp [hN_pos.ne']
  have hδ_hi : δ ≤ δmax := by
    dsimp [δ]; rw [div_le_iff₀ (by positivity)]
    linarith [(div_le_iff₀ (by positivity)).mp hx_le_N]
  have hδ_lo : δmax / 2 ≤ δ := by
    dsimp [δ]; rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    have h2 := mul_le_mul_of_nonneg_right (show (N : ℝ) ≤ 2 * (α / (2 * δmax)) from hN_le_two_x)
      (by positivity : 0 ≤ 2 * δmax)
    linarith [show 2 * (α / (2 * δmax)) * (2 * δmax) = 2 * α by field_simp [hδ.ne']]
  exact ⟨N, δ, hN_ge_one, hδ_pos, hα_eq, hδ_lo, hδ_hi⟩

end Papers.arxiv_2603_02155
