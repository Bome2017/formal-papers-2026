module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Torey Hilbert, "Predictive Inference via
   Kernel Density Estimates", arXiv:2605.14008 (v1), https://arxiv.org/abs/2605.14008. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Exchangeability.BinaryPolya
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2605_14008.CompactSupport
import Mathlib.MeasureTheory.Measure.Portmanteau
import TauCeti.Probability.Distributions.Beta.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Process.PathLaw.FiniteMarginals

/-!
# Pólya Urn Path Law, Non-Compact Support of the Recursive Limit, and Section 3.6 Errata

This module completes the formalization of Section 2 (lines 159–166) and logs the three Case-1
repairable source-discrepancy counterexamples from Section 3.6 (lines 274, 292, and 298) of
T. Hilbert, *Predictive Inference via Kernel Density Estimates* (`arXiv:2605.14008v1`). All
results are proved under standard Lean axioms.

## Main results

1. **Pólya urn path law and $\mathrm{Beta}(1, n - 1)$ descendant-ratio limit
   (Section 2, line 162)**:
   - `Papers.arxiv_2605_14008.descendantIndicator`: indicator sequence
     $t \mapsto \mathbf{1}\{\mathrm{ancestorAt}(M, n, n + 1 + t, \omega) = j\} \in \mathrm{Bool}$.
   - `Papers.arxiv_2605_14008.descendantRatio`: empirical descendant fraction
     $\tilde{p}_m(\omega) = (1 + L_{n, j}^{(m - n)}(\omega)) / m$.
   - `Papers.arxiv_2605_14008.measureReal_descendantIndicator_cylinder_eq` and
     `Papers.arxiv_2605_14008.map_descendantIndicator_eq_polyaUrnMeasure`: for $n \ge 2$ and
     $j \in \{1, \ldots, n\}$, the path law of `descendantIndicator M n j` equals
     `ProbabilityTheory.polyaUrnMeasure 1 (n - 1)`.
   - `Papers.arxiv_2605_14008.ae_tendsto_descendantRatio_hasLaw_betaMeasure`: for $n \ge 2$,
     $\tilde{p}_m \to \tilde{p}$ almost surely where $\tilde{p} \sim \mathrm{Beta}(1, n - 1)$
     satisfies $0 < \tilde{p} < 1$ almost surely.
   - `Papers.arxiv_2605_14008.ae_exists_pos_tendsto_descendantRatio`: for all $n \ge 1$ and
     $j \in \{1, \ldots, n\}$, almost surely $\tilde{p}_m$ converges to a strictly positive limit.
2. **Almost-sure non-compact support of the recursive limit measure $\tilde{P}$
   (Section 2, lines 159–166)**:
   - `Papers.arxiv_2605_14008.ae_not_compactSupport_recursiveLimitMeasure` and
     `Papers.arxiv_2605_14008.prob_not_compactSupport_recursiveLimitMeasure_eq_one`: whenever
     $K([0, \infty)) = 1$, $\int \|y\|\, dK(y) < \infty$, and $K((r, \infty)) > 0$ for all
     $r \in \mathbb{R}$, the weak limit $\tilde{P}(\omega)$ of the recursive predictive measures
     almost surely gives strictly positive mass to the complement of every compact set $V$.
3. **Concrete half-normal example $K = |N(0, 1)|$ with $h_n = n^{-\delta}$
   (Section 2, lines 160–166)**:
   - `Papers.arxiv_2605_14008.halfNormalMeasure` and its probability, support, integrability,
     and unbounded-tail properties.
   - `Papers.arxiv_2605_14008.halfNormal_recursive_not_compactSupport_canonical`: simultaneous
     weak convergence of $\tilde{P}_n$, almost-sure unboundedness of $(\tilde{X}_n)$, and
     almost-sure non-compact support of $\tilde{P}$ on `(CanonicalSpace ℝ, canonicalMeasure ...)`.
4. **Section 3.6 Case-1 source-discrepancy counterexamples (lines 274, 292, and 298)**:
   - `Papers.arxiv_2605_14008.errata_polya_product_ratio_counterexample`: refutes the literal
     equality $\mathbb{P}(L_{n, j} = k) = \mathrm{polyaProductRatio}(n, k)$ at $n = 2$, $k \in
     \{0, 1\}$ (missing factor $1 / (2n - 1 - k)$).
   - `Papers.arxiv_2605_14008.errata_dyadic_jensen_counterexample`: refutes the concave
     Jensen step $\mathbb{E}[(\sum_{j \in J_m} \|Y_j\|^{1/c})^c] \le
     (\mathbb{E}[\sum_{j \in J_m} \|Y_j\|^{1/c}])^c$ when $c > 1$ (permitted by $0 < c < \delta$
     for $\delta > 1$) using $K = \frac{1}{2}\delta_0 + \frac{1}{2}\delta_4$, $c = 2$,
     $\delta = 3$.
   - `Papers.arxiv_2605_14008.errata_dyadic_norm_bound_counterexample`: refutes the literal
     dyadic norm bound omitting step index $1$ from $\bigcup_{m \ge 0} J_m$ using
     $K = \frac{1}{2}\delta_0 + \frac{1}{2}\delta_1$ and $h_n = 10^{-n}$.

## Source correspondence

- `main.tex` (`arXiv:2605.14008v1`):
  - Section 2 (lines 159–166):
    `descendantIndicator`, `descendantRatio`, `measureReal_descendantIndicator_cylinder_eq`,
    `map_descendantIndicator_eq_polyaUrnMeasure`,
    `ae_tendsto_descendantRatio_hasLaw_betaMeasure`, `ae_exists_pos_tendsto_descendantRatio`,
    `ae_not_compactSupport_recursiveLimitMeasure`,
    `prob_not_compactSupport_recursiveLimitMeasure_eq_one`,
    `halfNormalMeasure`, `halfNormal_recursive_not_compactSupport_canonical`.
  - Section 3.6 (lines 274, 292, 298):
    `errata_polya_product_ratio_counterexample`, `errata_dyadic_jensen_counterexample`,
    `errata_dyadic_norm_bound_counterexample`.

## Formalization Notes

See `Papers/arxiv_2605_14008/README.md` (`## Formalization Notes`) for the three Case-1
discrepancies in Section 3.6 (equations on lines 274, 292, and 298) witnessed here and repaired in
`PolyaTree.lean`, `PolyaGenealogy.lean`, and `GenealogyNormBounds.lean`.
-/

public section

open MeasureTheory ProbabilityTheory PaperLib.ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal

namespace Papers.arxiv_2605_14008

variable {Ω : Type*}

/-! ## Section 1: Pólya Urn Path Law and $\mathrm{Beta}(1, n - 1)$ Limit Theorem -/

section PolyaPathLaw

/-- Boolean descendant-indicator sequence after horizon $n$ for initial vertex $j$:
at step $t \in \mathbb{N}$, records whether vertex $n + 1 + t$ has horizon-$n$ ancestor $j$
(Section 2, line 162). -/
def descendantIndicator (M : ℕ → Ω → ℕ) (n j : ℕ) (ω : Ω) (t : ℕ) : Bool :=
  decide (ancestorAt M n (n + 1 + t) ω = j)

/-- Definitional expansion of `descendantIndicator`. -/
theorem descendantIndicator_def (M : ℕ → Ω → ℕ) (n j : ℕ) :
    descendantIndicator M n j =
      fun ω t ↦ decide (ancestorAt M n (n + 1 + t) ω = j) := by
  rfl

/-- Pointwise evaluation of `descendantIndicator`. -/
@[simp]
theorem descendantIndicator_apply (M : ℕ → Ω → ℕ) (n j : ℕ) (ω : Ω) (t : ℕ) :
    descendantIndicator M n j ω t = decide (ancestorAt M n (n + 1 + t) ω = j) := by
  rfl

/-- Empirical fraction $\tilde{p}_m(\omega) = (1 + L_{n, j}^{(m - n)}(\omega)) / m$ of vertices
in $\{1, \ldots, m\}$ whose horizon-$n$ ancestor equals $j$ (Section 2, line 162). -/
noncomputable def descendantRatio (M : ℕ → Ω → ℕ) (n j m : ℕ) (ω : Ω) : ℝ :=
  ((1 + descendantCountPartial M n j (m - n) ω : ℕ) : ℝ) / (m : ℝ)

/-- Definitional expansion of `descendantRatio`. -/
theorem descendantRatio_def (M : ℕ → Ω → ℕ) (n j m : ℕ) :
    descendantRatio M n j m =
      fun ω ↦ ((1 + descendantCountPartial M n j (m - n) ω : ℕ) : ℝ) / (m : ℝ) := by
  rfl

/-- Pointwise evaluation of `descendantRatio`. -/
@[simp]
theorem descendantRatio_apply (M : ℕ → Ω → ℕ) (n j m : ℕ) (ω : Ω) :
    descendantRatio M n j m ω =
      ((1 + descendantCountPartial M n j (m - n) ω : ℕ) : ℝ) / (m : ℝ) := by
  rfl

/-- The descendant-indicator path `descendantIndicator M n j : Ω → ℕ → Bool` is measurable
whenever every selector `M k` is measurable. -/
theorem measurable_descendantIndicator [MeasurableSpace Ω]
    {M : ℕ → Ω → ℕ} (hM_meas : ∀ k, Measurable (M k)) (n j : ℕ) :
    Measurable (descendantIndicator M n j) := by
  refine Measurable.of_eval fun t ↦ ?_
  have hanc : Measurable (ancestorAt M n (n + 1 + t)) :=
    (measurable_ancestorAt_selectorSigma M n (m := n + 1 + t) le_rfl).mono
      (selectorSigma_le hM_meas (n + 1 + t)) le_rfl
  exact (measurable_of_countable (fun a : ℕ ↦ decide (a = j))).comp hanc

private lemma measurableSet_cylinder_descendantIndicator_selectorSigma
    (M : ℕ → Ω → ℕ) (n j k : ℕ) (w : Fin k → Bool) :
    MeasurableSet[selectorSigma M (n + k)]
      {ω : Ω | ∀ i : Fin k, descendantIndicator M n j ω i.val = w i} := by
  have heq : {ω : Ω | ∀ i : Fin k, descendantIndicator M n j ω i.val = w i} =
      ⋂ i : Fin k, {ω : Ω | descendantIndicator M n j ω i.val = w i} := by
    ext ω; simp
  rw [heq]
  refine MeasurableSet.iInter fun i ↦ ?_
  have hle : n + 1 + i.val ≤ n + k := by omega
  have hanc : Measurable[selectorSigma M (n + k)] (ancestorAt M n (n + 1 + i.val)) :=
    measurable_ancestorAt_selectorSigma M n hle
  have hcoord : Measurable[selectorSigma M (n + k)]
      (fun ω ↦ descendantIndicator M n j ω i.val) :=
    (measurable_of_countable (fun a : ℕ ↦ decide (a = j))).comp hanc
  exact hcoord (measurableSet_singleton (w i))

private lemma descendantCountPartial_eq_sum_boolIndicator
    (M : ℕ → Ω → ℕ) (n j t : ℕ) (ω : Ω) :
    ((descendantCountPartial M n j t ω : ℕ) : ℝ) =
      ∑ i ∈ range t, boolIndicator i (descendantIndicator M n j ω) := by
  rw [descendantCountPartial_def, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_bij (fun v _ ↦ v - (n + 1)) ?_ ?_ ?_ ?_
  · intro v hv
    rcases mem_Icc.mp hv with ⟨hv1, hv2⟩
    exact mem_range.mpr (by omega)
  · intro v₁ hv₁ v₂ hv₂ hEq
    rcases mem_Icc.mp hv₁ with ⟨h1, _⟩
    rcases mem_Icc.mp hv₂ with ⟨h2, _⟩
    omega
  · intro i hi
    have hit : i < t := mem_range.mp hi
    exact ⟨n + 1 + i, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro v hv
    rcases mem_Icc.mp hv with ⟨hv1, _⟩
    have hv_eq : n + 1 + (v - (n + 1)) = v := by omega
    simp [boolIndicator_apply, descendantIndicator_apply, hv_eq]

private lemma descendantCountPartial_eq_trueCount_of_cylinder
    (M : ℕ → Ω → ℕ) (n j k : ℕ) (w : Fin k → Bool) {ω : Ω}
    (hω : ∀ i : Fin k, descendantIndicator M n j ω i.val = w i) :
    descendantCountPartial M n j k ω = trueCount w := by
  rw [descendantCountPartial_def, trueCount_def]
  refine Finset.card_bij (fun v hv ↦ ⟨v - (n + 1), by
      have hb := mem_Icc.mp (mem_of_mem_filter v hv); omega⟩) ?_ ?_ ?_
  · intro v hv
    have hb := mem_Icc.mp (mem_of_mem_filter v hv)
    have hanc : ancestorAt M n v ω = j := (mem_filter.mp hv).2
    have hidx : n + 1 + (v - (n + 1)) = v := by omega
    have hwi := hω ⟨v - (n + 1), by omega⟩
    simp only [mem_filter, mem_univ, true_and]
    rw [← hwi, descendantIndicator_apply, hidx]
    exact decide_eq_true hanc
  · intro v₁ hv₁ v₂ hv₂ hEq
    have hb₁ := mem_Icc.mp (mem_of_mem_filter v₁ hv₁)
    have hb₂ := mem_Icc.mp (mem_of_mem_filter v₂ hv₂)
    have hval : v₁ - (n + 1) = v₂ - (n + 1) := congrArg Fin.val hEq
    omega
  · intro i hi
    have hwi : w i = true := (mem_filter.mp hi).2
    have hdec : descendantIndicator M n j ω i.val = true := by rw [hω i, hwi]
    have hanc : ancestorAt M n (n + 1 + i.val) ω = j := by
      simpa [descendantIndicator_apply] using hdec
    refine ⟨n + 1 + i.val, mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, hanc⟩, ?_⟩
    exact Fin.ext (by dsimp; omega)

private lemma measureReal_selectorSigma_hit
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {M : ℕ → Ω → ℕ} (hM_meas : ∀ k, Measurable (M k))
    (hM_indep : iIndepFun M P)
    (hM_law : ∀ k, 1 ≤ k → HasLaw (M k) (uniformOn (Icc 1 k : Set ℕ)) P)
    {n j : ℕ} (hn : 1 ≤ n) (hj : j ∈ Icc 1 n) (t b : ℕ)
    {S : Set Ω} (hS_sigma : MeasurableSet[selectorSigma M (n + t)] S)
    (hS_count : ∀ ω ∈ S, descendantCountPartial M n j t ω = b) :
    P.real (S ∩ {ω : Ω | ancestorAt M n (parentIdx (n + t) (M (n + t) ω)) ω = j}) =
      (((1 + b : ℕ) : ℝ) / ((n + t : ℕ) : ℝ)) * P.real S := by
  set E : ℕ → Set Ω := fun p ↦ S ∩ {ω : Ω | ancestorAt M n p ω = j}
  set F : ℕ → Set Ω := fun p ↦ {ω : Ω | parentIdx (n + t) (M (n + t) ω) = p}
  have hnt1 : 1 ≤ n + t := by omega
  have hE_sigma : ∀ p ∈ Icc 1 (n + t), MeasurableSet[selectorSigma M (n + t)] (E p) := by
    intro p hp
    have h2 : MeasurableSet[selectorSigma M (n + t)] {ω : Ω | ancestorAt M n p ω = j} :=
      (measurable_ancestorAt_selectorSigma M n (mem_Icc.mp hp).2) (measurableSet_singleton j)
    exact hS_sigma.inter h2
  have hE_meas : ∀ p ∈ Icc 1 (n + t), MeasurableSet (E p) := fun p hp ↦
    selectorSigma_le hM_meas (n + t) _ (hE_sigma p hp)
  have hF_comap :
      ∀ p, MeasurableSet[MeasurableSpace.comap (M (n + t)) inferInstance] (F p) := fun p ↦
    ⟨parentIdx (n + t) ⁻¹' {p}, trivial, rfl⟩
  have hF_meas : ∀ p, MeasurableSet (F p) := fun p ↦
    (hM_meas (n + t)).comap_le _ (hF_comap p)
  have hS_meas : MeasurableSet S := selectorSigma_le hM_meas (n + t) _ hS_sigma
  have htarget_eq :
      S ∩ {ω : Ω | ancestorAt M n (parentIdx (n + t) (M (n + t) ω)) ω = j} =
      ⋃ p ∈ Icc 1 (n + t), (E p ∩ F p) := by
    ext ω
    simp only [E, F, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · rintro ⟨hωS, hanc⟩
      exact ⟨parentIdx (n + t) (M (n + t) ω), parentIdx_mem_Icc hnt1 _, ⟨hωS, hanc⟩, rfl⟩
    · rintro ⟨p, _, ⟨hωS, hanc⟩, hparent⟩
      rw [hparent]
      exact ⟨hωS, hanc⟩
  have hdisj : Set.PairwiseDisjoint (Icc 1 (n + t) : Set ℕ) (fun p ↦ E p ∩ F p) := by
    intro p₁ _ p₂ _ hpne
    rw [Function.onFun, Set.disjoint_left]
    rintro ω ⟨_, hp₁⟩ ⟨_, hp₂⟩
    exact hpne (hp₁.symm.trans hp₂)
  rw [htarget_eq, measureReal_biUnion_finset hdisj (fun p hp ↦ (hE_meas p hp).inter (hF_meas p))]
  have hind := indep_M_selectorSigma hM_meas hM_indep (n + t)
  have hterm : ∀ p ∈ Icc 1 (n + t),
      P.real (E p ∩ F p) = P.real (E p) * (((n + t : ℕ) : ℝ)⁻¹) := by
    intro p hp
    have hmul : P (E p ∩ F p) = P (E p) * P (F p) := by
      rw [Set.inter_comm,
        (hind.indepSet_of_measurableSet (hF_comap p) (hE_sigma p hp)).measure_inter_eq_mul,
        mul_comm]
    rw [measureReal_def, hmul, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def,
      measureReal_parentIdx_eq hp (hM_law (n + t) hnt1)]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
  have hsum_E : ∑ p ∈ Icc 1 (n + t), P.real (E p) = ((1 + b : ℕ) : ℝ) * P.real S := by
    have hind_int : ∀ p ∈ Icc 1 (n + t),
        P.real (E p) = ∫ ω, (E p).indicator (fun _ ↦ (1 : ℝ)) ω ∂P := fun p hp ↦
      (integral_indicator_one (hE_meas p hp)).symm
    rw [Finset.sum_congr rfl hind_int,
      ← integral_finsetSum (Icc 1 (n + t))
        (fun p hp ↦ (integrable_const (1 : ℝ)).indicator (hE_meas p hp))]
    have hpoint :
        (fun ω ↦ ∑ p ∈ Icc 1 (n + t), (E p).indicator (fun _ ↦ (1 : ℝ)) ω) =
        S.indicator (fun _ ↦ ((1 + b : ℕ) : ℝ)) := by
      ext ω
      by_cases hω : ω ∈ S
      · rw [Set.indicator_of_mem hω]
        have hterm_ω : ∀ p ∈ Icc 1 (n + t),
            (E p).indicator (fun _ ↦ (1 : ℝ)) ω =
            if ancestorAt M n p ω = j then 1 else 0 := by
          intro p _
          dsimp only [E]
          by_cases hanc : ancestorAt M n p ω = j
          · have hmem : ω ∈ E p := ⟨hω, hanc⟩
            rw [Set.indicator_of_mem hmem]; simp [hanc]
          · have hnot : ω ∉ E p := fun h ↦ hanc h.2
            rw [Set.indicator_of_notMem hnot]; simp [hanc]
        rw [Finset.sum_congr rfl hterm_ω, Finset.sum_boole,
          card_filter_ancestorAt_Icc M hj t ω, hS_count ω hω]
      · rw [Set.indicator_of_notMem hω]
        refine Finset.sum_eq_zero fun p _ ↦ Set.indicator_of_notMem ?_ _
        rintro ⟨hω', _⟩
        exact hω hω'
    rw [hpoint, integral_indicator_const _ hS_meas, smul_eq_mul, mul_comm]
  rw [hsum_E]
  ring

private lemma measureReal_selectorSigma_miss
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {M : ℕ → Ω → ℕ} (hM_meas : ∀ k, Measurable (M k))
    (hM_indep : iIndepFun M P)
    (hM_law : ∀ k, 1 ≤ k → HasLaw (M k) (uniformOn (Icc 1 k : Set ℕ)) P)
    {n j : ℕ} (hn : 1 ≤ n) (hj : j ∈ Icc 1 n) {t b : ℕ} (hbt : b ≤ t)
    {S : Set Ω} (hS_sigma : MeasurableSet[selectorSigma M (n + t)] S)
    (hS_count : ∀ ω ∈ S, descendantCountPartial M n j t ω = b) :
    P.real (S ∩ {ω : Ω | ancestorAt M n (parentIdx (n + t) (M (n + t) ω)) ω ≠ j}) =
      (((n - 1 + (t - b) : ℕ) : ℝ) / ((n + t : ℕ) : ℝ)) * P.real S := by
  set A := S ∩ {ω : Ω | ancestorAt M n (parentIdx (n + t) (M (n + t) ω)) ω = j}
  set B := S ∩ {ω : Ω | ancestorAt M n (parentIdx (n + t) (M (n + t) ω)) ω ≠ j}
  have hS_eq : S = A ∪ B := by
    ext ω
    simp only [A, B, Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq]
    tauto
  have hdisj : Disjoint A B := by
    rw [Set.disjoint_left]
    rintro ω ⟨_, h1⟩ ⟨_, h2⟩
    exact h2 h1
  have hanc_meas :
      Measurable (fun ω ↦ ancestorAt M n (parentIdx (n + t) (M (n + t) ω)) ω) := by
    have hconv : (fun ω ↦ ancestorAt M n (parentIdx (n + t) (M (n + t) ω)) ω) =
        ancestorAt M n (n + t + 1) :=
      funext fun ω ↦ (ancestorAt_succ_of_le M hn (Nat.le_add_right n t) ω).symm
    rw [hconv]
    exact (measurable_ancestorAt_selectorSigma M n (m := n + t + 1) le_rfl).mono
      (selectorSigma_le hM_meas (n + t + 1)) le_rfl
  have hS_meas : MeasurableSet S := selectorSigma_le hM_meas (n + t) _ hS_sigma
  have hB_meas : MeasurableSet B :=
    hS_meas.inter (hanc_meas (measurableSet_singleton j)).compl
  have hunion : P.real S = P.real A + P.real B := by
    rw [hS_eq, measureReal_union hdisj hB_meas]
  have hhit := measureReal_selectorSigma_hit hM_meas hM_indep hM_law hn hj t b hS_sigma hS_count
  have hnt : ((n + t : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hnat_sum : ((1 + b : ℕ) : ℝ) + ((n - 1 + (t - b) : ℕ) : ℝ) = ((n + t : ℕ) : ℝ) := by
    exact_mod_cast (by omega : (1 + b) + (n - 1 + (t - b)) = n + t)
  have hcoeff : 1 - ((1 + b : ℕ) : ℝ) / ((n + t : ℕ) : ℝ) =
      ((n - 1 + (t - b) : ℕ) : ℝ) / ((n + t : ℕ) : ℝ) := by
    rw [sub_div' hnt, ← hnat_sum]
    ring
  calc P.real B
      = P.real S - P.real A := by linarith
    _ = (1 - ((1 + b : ℕ) : ℝ) / ((n + t : ℕ) : ℝ)) * P.real S := by
        rw [hhit]; ring
    _ = (((n - 1 + (t - b) : ℕ) : ℝ) / ((n + t : ℕ) : ℝ)) * P.real S := by
        rw [hcoeff]

private lemma polyaUrnMeasure_cylinder_snoc_eq
    {n k : ℕ} (hn : 2 ≤ n) (w₀ : Fin k → Bool) (b : Bool) :
    (polyaUrnMeasure 1 ((n - 1 : ℕ) : ℝ)).real
        {x : ℕ → Bool | ∀ i : Fin (k + 1), x i.val = Fin.snoc (α := fun _ ↦ Bool) w₀ b i} =
      (if b then (((1 + trueCount w₀ : ℕ) : ℝ) / ((n + k : ℕ) : ℝ))
       else (((n - 1 + (k - trueCount w₀) : ℕ) : ℝ) / ((n + k : ℕ) : ℝ))) *
      (polyaUrnMeasure 1 ((n - 1 : ℕ) : ℝ)).real
        {x : ℕ → Bool | ∀ i : Fin k, x i.val = w₀ i} := by
  have hb_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [polyaUrnMeasure_real_cylinder_eq_prod_div zero_lt_one hb_pos
        (Fin.snoc (α := fun _ ↦ Bool) w₀ b),
    polyaUrnMeasure_real_cylinder_eq_prod_div zero_lt_one hb_pos w₀]
  have h1n : (1 : ℝ) + ((n - 1 : ℕ) : ℝ) = (n : ℝ) := by
    exact_mod_cast (by omega : 1 + (n - 1) = n)
  have hden_ne : (∏ r ∈ range k, ((1 : ℝ) + ((n - 1 : ℕ) : ℝ) + (r : ℝ))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun r _ ↦ by positivity
  have hnk_ne : ((n + k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hlast_den : (1 : ℝ) + ((n - 1 : ℕ) : ℝ) + (k : ℝ) = ((n + k : ℕ) : ℝ) := by
    rw [h1n, Nat.cast_add]
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, trueCount_snoc, add_zero]
    have hsub : k + 1 - trueCount w₀ = (k - trueCount w₀) + 1 := by
      have hle := trueCount_le w₀; omega
    rw [hsub, Finset.prod_range_succ (fun j ↦ ((n - 1 : ℕ) : ℝ) + (j : ℝ)),
      Finset.prod_range_succ (fun r ↦ (1 : ℝ) + ((n - 1 : ℕ) : ℝ) + (r : ℝ)),
      hlast_den]
    have hnum_eq : ((n - 1 : ℕ) : ℝ) + ((k - trueCount w₀ : ℕ) : ℝ) =
        ((n - 1 + (k - trueCount w₀) : ℕ) : ℝ) := by
      rw [Nat.cast_add]
    rw [hnum_eq]
    field_simp [hden_ne, hnk_ne]
  · simp only [↓reduceIte, trueCount_snoc, Nat.succ_sub_succ_eq_sub]
    rw [Finset.prod_range_succ (fun i ↦ (1 : ℝ) + (i : ℝ)),
      Finset.prod_range_succ (fun r ↦ (1 : ℝ) + ((n - 1 : ℕ) : ℝ) + (r : ℝ)),
      hlast_den]
    have hnum_eq : (1 : ℝ) + (trueCount w₀ : ℝ) = ((1 + trueCount w₀ : ℕ) : ℝ) := by
      rw [Nat.cast_add, Nat.cast_one]
    rw [hnum_eq]
    field_simp [hden_ne, hnk_ne]

/-- For $n \ge 2$ and $j \in \{1, \ldots, n\}$, every finite prefix cylinder probability of
`descendantIndicator M n j` matches `polyaUrnMeasure 1 (n - 1)` (Section 2, line 162). -/
theorem measureReal_descendantIndicator_cylinder_eq
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {M : ℕ → Ω → ℕ} (hM_meas : ∀ k, Measurable (M k))
    (hM_indep : iIndepFun M P)
    (hM_law : ∀ k, 1 ≤ k → HasLaw (M k) (uniformOn (Icc 1 k : Set ℕ)) P)
    {n j : ℕ} (hn : 2 ≤ n) (hj : j ∈ Icc 1 n) (k : ℕ) (w : Fin k → Bool) :
    P.real {ω : Ω | ∀ i : Fin k, descendantIndicator M n j ω i.val = w i} =
      (polyaUrnMeasure 1 ((n - 1 : ℕ) : ℝ)).real
        {x : ℕ → Bool | ∀ i : Fin k, x i.val = w i} := by
  have hb_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have : IsProbabilityMeasure (polyaUrnMeasure 1 ((n - 1 : ℕ) : ℝ)) :=
    isProbabilityMeasure_polyaUrnMeasure zero_lt_one hb_pos
  induction k with
  | zero =>
    have hL : {ω : Ω | ∀ i : Fin 0, descendantIndicator M n j ω i.val = w i} = Set.univ := by
      ext ω; simp
    have hR : {x : ℕ → Bool | ∀ i : Fin 0, x i.val = w i} = Set.univ := by
      ext x; simp
    rw [hL, hR, probReal_univ, probReal_univ]
  | succ k ih =>
    set w₀ : Fin k → Bool := Fin.init w
    set b : Bool := w (Fin.last k)
    have hw_eq : w = Fin.snoc (α := fun _ ↦ Bool) w₀ b := (Fin.snoc_init_self w).symm
    rw [hw_eq]
    set S : Set Ω := {ω : Ω | ∀ i : Fin k, descendantIndicator M n j ω i.val = w₀ i}
    have hS_sigma : MeasurableSet[selectorSigma M (n + k)] S :=
      measurableSet_cylinder_descendantIndicator_selectorSigma M n j k w₀
    have hS_count : ∀ ω ∈ S, descendantCountPartial M n j k ω = trueCount w₀ := fun ω hω ↦
      descendantCountPartial_eq_trueCount_of_cylinder M n j k w₀ hω
    have hsplit :
        {ω : Ω | ∀ i : Fin (k + 1),
          descendantIndicator M n j ω i.val = Fin.snoc (α := fun _ ↦ Bool) w₀ b i} =
        S ∩ {ω : Ω | descendantIndicator M n j ω k = b} := by
      ext ω
      simp only [S, Set.mem_ofPred_eq, Set.mem_inter_iff, Fin.forall_fin_succ']
      simp [Fin.val_castSucc]
    have hstep_anc : ∀ ω : Ω,
        ancestorAt M n (n + 1 + k) ω =
          ancestorAt M n (parentIdx (n + k) (M (n + k) ω)) ω := fun ω ↦ by
      have hidx : n + 1 + k = (n + k) + 1 := by omega
      rw [hidx]
      exact ancestorAt_succ_of_le M (by omega) (Nat.le_add_right n k) ω
    rw [hsplit, polyaUrnMeasure_cylinder_snoc_eq hn w₀ b, ← ih w₀]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hmiss_eq :
          S ∩ {ω : Ω | descendantIndicator M n j ω k = false} =
          S ∩ {ω : Ω | ancestorAt M n (parentIdx (n + k) (M (n + k) ω)) ω ≠ j} := by
        ext ω
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, descendantIndicator_apply,
          decide_eq_false_iff_not, hstep_anc ω]
      rw [hmiss_eq]
      exact measureReal_selectorSigma_miss hM_meas hM_indep hM_law (by omega) hj
        (trueCount_le w₀) hS_sigma hS_count
    · simp only [↓reduceIte]
      have hhit_eq :
          S ∩ {ω : Ω | descendantIndicator M n j ω k = true} =
          S ∩ {ω : Ω | ancestorAt M n (parentIdx (n + k) (M (n + k) ω)) ω = j} := by
        ext ω
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, descendantIndicator_apply,
          decide_eq_true_eq, hstep_anc ω]
      rw [hhit_eq]
      exact measureReal_selectorSigma_hit hM_meas hM_indep hM_law (by omega) hj k
        (trueCount w₀) hS_sigma hS_count

/-- Path-space law equality: for $n \ge 2$ and $j \in \{1, \ldots, n\}$, the pushforward of $P$
under `descendantIndicator M n j` equals `polyaUrnMeasure 1 (n - 1)` (Section 2, line 162). -/
theorem map_descendantIndicator_eq_polyaUrnMeasure
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {M : ℕ → Ω → ℕ} (hM_meas : ∀ k, Measurable (M k))
    (hM_indep : iIndepFun M P)
    (hM_law : ∀ k, 1 ≤ k → HasLaw (M k) (uniformOn (Icc 1 k : Set ℕ)) P)
    {n j : ℕ} (hn : 2 ≤ n) (hj : j ∈ Icc 1 n) :
    P.map (descendantIndicator M n j) = polyaUrnMeasure 1 ((n - 1 : ℕ) : ℝ) := by
  have hb_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hD_meas : Measurable (descendantIndicator M n j) :=
    measurable_descendantIndicator hM_meas n j
  have : IsProbabilityMeasure (P.map (descendantIndicator M n j)) :=
    ⟨by rw [Measure.map_apply hD_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have : IsProbabilityMeasure (polyaUrnMeasure 1 ((n - 1 : ℕ) : ℝ)) :=
    isProbabilityMeasure_polyaUrnMeasure zero_lt_one hb_pos
  refine TauCeti.Probability.measure_eq_of_prefixProj_map_eq fun k ↦ ?_
  refine Measure.ext_of_singleton fun w ↦ ?_
  have hproj_meas : Measurable (TauCeti.Probability.prefixProj Bool k) :=
    TauCeti.Probability.measurable_prefixProj k
  have hpre : TauCeti.Probability.prefixProj Bool k ⁻¹' {w} =
      {x : ℕ → Bool | ∀ i : Fin k, x i.val = w i} := by
    ext x
    simp [Set.mem_preimage, Set.mem_singleton_iff, funext_iff,
      TauCeti.Probability.prefixProj_apply]
  have hpre_meas : MeasurableSet {x : ℕ → Bool | ∀ i : Fin k, x i.val = w i} := by
    rw [← hpre]
    exact hproj_meas (measurableSet_singleton w)
  rw [Measure.map_apply hproj_meas (measurableSet_singleton w),
    Measure.map_apply hproj_meas (measurableSet_singleton w), hpre,
    Measure.map_apply hD_meas hpre_meas]
  have hcomp_pre : descendantIndicator M n j ⁻¹' {x : ℕ → Bool | ∀ i : Fin k, x i.val = w i} =
      {ω : Ω | ∀ i : Fin k, descendantIndicator M n j ω i.val = w i} := rfl
  rw [hcomp_pre, ← ENNReal.ofReal_toReal (measure_ne_top P _),
    ← ENNReal.ofReal_toReal (measure_ne_top (polyaUrnMeasure 1 ((n - 1 : ℕ) : ℝ)) _),
    ← measureReal_def, ← measureReal_def,
    measureReal_descendantIndicator_cylinder_eq hM_meas hM_indep hM_law hn hj k w]

private lemma tendsto_descendantRatio_of_tendsto_empAvg
    (M : ℕ → Ω → ℕ) (n j : ℕ) (ω : Ω) {p : ℝ}
    (hlim : Tendsto
      (fun t : ℕ ↦ ((t + 1 : ℕ) : ℝ)⁻¹ *
        ∑ i ∈ range (t + 1), boolIndicator i (descendantIndicator M n j ω))
      atTop (𝓝 p)) :
    Tendsto (fun m : ℕ ↦ descendantRatio M n j m ω) atTop (𝓝 p) := by
  have hsub_atTop : Tendsto (fun m : ℕ ↦ m - n - 1) atTop atTop :=
    (tendsto_sub_atTop_nat 1).comp (tendsto_sub_atTop_nat n)
  have hemp : Tendsto
      (fun m : ℕ ↦ (((m - n - 1) + 1 : ℕ) : ℝ)⁻¹ *
        ∑ i ∈ range ((m - n - 1) + 1), boolIndicator i (descendantIndicator M n j ω))
      atTop (𝓝 p) :=
    hlim.comp hsub_atTop
  have hinv : Tendsto (fun m : ℕ ↦ (1 : ℝ) / (m : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have hratio : Tendsto (fun m : ℕ ↦ ((m - n : ℕ) : ℝ) / (m : ℝ)) atTop (𝓝 1) := by
    have hsub : Tendsto (fun m : ℕ ↦ (1 : ℝ) - (n : ℝ) / (m : ℝ)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (by
        simpa [div_eq_mul_inv] using (tendsto_one_div_atTop_nhds_zero_nat.const_mul (n : ℝ)))
    rw [sub_zero] at hsub
    refine hsub.congr' ?_
    filter_upwards [eventually_ge_atTop (max n 1)] with m hm
    have hnm : n ≤ m := (le_max_left n 1).trans hm
    have hm1 : 1 ≤ m := (le_max_right n 1).trans hm
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [Nat.cast_sub hnm, sub_div, div_self hm_ne]
  have hcomb :
      Tendsto (fun m : ℕ ↦ (1 : ℝ) / (m : ℝ) +
        (((m - n : ℕ) : ℝ) / (m : ℝ)) *
          ((((m - n - 1) + 1 : ℕ) : ℝ)⁻¹ *
            ∑ i ∈ range ((m - n - 1) + 1), boolIndicator i (descendantIndicator M n j ω)))
        atTop (𝓝 (0 + 1 * p)) :=
    hinv.add (hratio.mul hemp)
  rw [one_mul, zero_add] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [eventually_ge_atTop (n + 1)] with m hm
  have hsub_eq : (m - n - 1) + 1 = m - n := by omega
  have hmn_ne : ((m - n : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [hsub_eq, descendantRatio_apply, Nat.cast_add, Nat.cast_one,
    descendantCountPartial_eq_sum_boolIndicator]
  field_simp [hmn_ne, hm_ne]

/-- Almost-sure $\mathrm{Beta}(1, n - 1)$ limit theorem for the descendant ratio
$\tilde{p}_m = (1 + L_{n, j}^{(m - n)}) / m$ when $n \ge 2$ and $j \in \{1, \ldots, n\}$
(Section 2, line 162). -/
theorem ae_tendsto_descendantRatio_hasLaw_betaMeasure
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {M : ℕ → Ω → ℕ} (hM_meas : ∀ k, Measurable (M k))
    (hM_indep : iIndepFun M P)
    (hM_law : ∀ k, 1 ≤ k → HasLaw (M k) (uniformOn (Icc 1 k : Set ℕ)) P)
    {n j : ℕ} (hn : 2 ≤ n) (hj : j ∈ Icc 1 n) :
    ∃ p_tilde : Ω → ℝ,
      Measurable p_tilde ∧
      HasLaw p_tilde (ProbabilityTheory.betaMeasure 1 ((n - 1 : ℕ) : ℝ)) P ∧
      (∀ᵐ ω ∂P, 0 < p_tilde ω ∧ p_tilde ω < 1) ∧
      (∀ᵐ ω ∂P, Tendsto (fun m : ℕ ↦ descendantRatio M n j m ω) atTop (𝓝 (p_tilde ω))) := by
  have hb_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨L, hL_meas, hL_law, hL_lim⟩ :=
    exists_hasLaw_betaMeasure_tendsto_polyaUrnMeasure zero_lt_one hb_pos
  have hD_meas : Measurable (descendantIndicator M n j) :=
    measurable_descendantIndicator hM_meas n j
  have hmap := map_descendantIndicator_eq_polyaUrnMeasure hM_meas hM_indep hM_law hn hj
  refine ⟨L ∘ descendantIndicator M n j, hL_meas.comp hD_meas, ?_, ?_, ?_⟩
  · refine ⟨(hL_meas.comp hD_meas).aemeasurable, ?_⟩
    rw [← Measure.map_map hL_meas hD_meas, hmap, hL_law.map_eq]
  · have hbeta_ioo : ∀ᵐ x ∂(ProbabilityTheory.betaMeasure 1 ((n - 1 : ℕ) : ℝ)),
        0 < x ∧ x < 1 := by
      filter_upwards [TauCeti.Probability.ae_mem_Ioo_betaMeasure 1 ((n - 1 : ℕ) : ℝ)] with x hx
      exact hx
    have hlaw_eq : P.map (L ∘ descendantIndicator M n j) =
        ProbabilityTheory.betaMeasure 1 ((n - 1 : ℕ) : ℝ) := by
      rw [← Measure.map_map hL_meas hD_meas, hmap, hL_law.map_eq]
    rw [← hlaw_eq] at hbeta_ioo
    exact ae_of_ae_map (hL_meas.comp hD_meas).aemeasurable hbeta_ioo
  · rw [← hmap] at hL_lim
    have hpull := ae_of_ae_map hD_meas.aemeasurable hL_lim
    filter_upwards [hpull] with ω hω
    exact tendsto_descendantRatio_of_tendsto_empAvg M n j ω hω

/-- For every horizon $n \ge 1$ and initial vertex $j \in \{1, \ldots, n\}$, the descendant ratio
$\tilde{p}_m = (1 + L_{n, j}^{(m - n)}) / m$ almost surely converges to a strictly positive limit
(Section 2, line 162). -/
theorem ae_exists_pos_tendsto_descendantRatio
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {M : ℕ → Ω → ℕ} (hM_meas : ∀ k, Measurable (M k))
    (hM_indep : iIndepFun M P)
    (hM_law : ∀ k, 1 ≤ k → HasLaw (M k) (uniformOn (Icc 1 k : Set ℕ)) P)
    {n j : ℕ} (hn : 1 ≤ n) (hj : j ∈ Icc 1 n) :
    ∀ᵐ ω ∂P, ∃ p : ℝ, 0 < p ∧ Tendsto (fun m : ℕ ↦ descendantRatio M n j m ω) atTop (𝓝 p) := by
  by_cases hn2 : 2 ≤ n
  · obtain ⟨p_tilde, _, _, hp_ioo, hp_lim⟩ :=
      ae_tendsto_descendantRatio_hasLaw_betaMeasure hM_meas hM_indep hM_law hn2 hj
    filter_upwards [hp_ioo, hp_lim] with ω hioo hlim
    exact ⟨p_tilde ω, hioo.1, hlim⟩
  · have hn1 : n = 1 := by omega
    subst hn1
    have hj1 : j = 1 := by
      rcases mem_Icc.mp hj with ⟨h1, h2⟩; omega
    subst hj1
    refine Eventually.of_forall fun ω ↦ ⟨1, zero_lt_one, ?_⟩
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hcount : descendantCountPartial M 1 1 (m - 1) ω = m - 1 := by
      rw [descendantCountPartial_def]
      have hfilt : (Icc (1 + 1) (1 + (m - 1))).filter (fun v ↦ ancestorAt M 1 v ω = 1) =
          Icc (1 + 1) (1 + (m - 1)) := by
        refine Finset.filter_true_of_mem fun v hv ↦ ?_
        have hv1 : 1 ≤ v := by have := (mem_Icc.mp hv).1; omega
        have hmem := ancestorAt_mem_Icc M le_rfl hv1 ω
        rcases mem_Icc.mp hmem with ⟨h1, h2⟩
        omega
      rw [hfilt, Nat.card_Icc]
      omega
    rw [descendantRatio_apply, hcount]
    have hadd : 1 + (m - 1) = m := by omega
    rw [hadd]
    exact (div_self (Nat.cast_ne_zero.mpr (by omega))).symm

end PolyaPathLaw

/-! ## Section 2: Almost-Sure Non-Compact Support of the Recursive Limit Measure $\tilde{P}$ -/

section RecursiveNonCompactSupport

variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Almost-sure non-compact support of the recursive predictive limit measure $\tilde{P}$
(Section 2, lines 159–166): if $K$ is a probability measure supported on $[0, \infty)$ with finite
first moment and unbounded positive tail ($\forall r \in \mathbb{R}, K((r, \infty)) > 0$), and
$0 < h_n \le C n^{-\delta}$ with $\delta > 0$, then almost surely every compact set
$V \subseteq \mathbb{R}$ satisfies $\tilde{P}(\omega)(V^c) \ne 0$ and $\tilde{P}(\omega)(V) \ne 1$.
-/
theorem ae_not_compactSupport_recursiveLimitMeasure
    (K : Measure ℝ) [IsProbabilityMeasure K]
    (hK_supp : K (Set.Ici (0 : ℝ)) = 1)
    (hK_int : Integrable (fun y : ℝ ↦ ‖y‖) K)
    (hK_unbounded : ∀ r : ℝ, 0 < K {y : ℝ | r < y})
    {h : ℕ → ℝ} {C δ : ℝ} (hδ : 0 < δ)
    (hh_pos : ∀ n, 1 ≤ n → 0 < h n)
    (hh_le : ∀ n, 1 ≤ n → h n ≤ C * (n : ℝ) ^ (-δ))
    {Y : ℕ → Ω → ℝ} {M : ℕ → Ω → ℕ}
    (hY_meas : ∀ k, Measurable (Y k)) (hM_meas : ∀ k, Measurable (M k))
    (hY_indep : iIndepFun Y P) (hM_indep : iIndepFun M P)
    (hYM_indep : IndepFun (fun ω k ↦ Y k ω) (fun ω k ↦ M k ω) P)
    (hY_law : ∀ k, 1 ≤ k → HasLaw (Y k) K P)
    (hM_law : ∀ k, 1 ≤ k → HasLaw (M k) (uniformOn (Icc 1 k : Set ℕ)) P) :
    ∀ᵐ ω ∂P, ∀ V : Set ℝ, IsCompact V →
      (recursiveLimitMeasure K h Y M ω) Vᶜ ≠ 0 ∧ (recursiveLimitMeasure K h Y M ω) V ≠ 1 := by
  have hh_nonneg : ∀ n, 1 ≤ n → 0 ≤ h n := fun n hn ↦ (hh_pos n hn).le
  have hK_unb_norm : ∀ r : ℝ, 0 < K {y : ℝ | r < ‖y‖} := fun r ↦ by
    refine lt_of_lt_of_le (hK_unbounded r) (measure_mono fun y hy ↦ ?_)
    simp only [Set.mem_ofPred_eq, Real.norm_eq_abs] at hy ⊢
    exact hy.trans_le (le_abs_self y)
  have hconv := ae_tendsto_recursivePredProbMeasure K hδ hh_pos hh_le hK_int
    hY_meas hM_meas hY_indep hM_indep hYM_indep hY_law hM_law
  have hunb := ae_unbounded_recursiveProcess h hY_meas hM_meas hY_indep hM_indep hYM_indep
    hY_law hM_law (hh_pos 1 le_rfl) hK_unb_norm
  have hY_nonneg : ∀ᵐ ω ∂P, ∀ k : ℕ, 1 ≤ k → 0 ≤ Y k ω := by
    rw [ae_all_iff]
    intro k
    by_cases hk : 1 ≤ k
    · have hpre : P (Y k ⁻¹' Set.Ici (0 : ℝ)) = 1 := by
        rw [← Measure.map_apply (hY_meas k) measurableSet_Ici, (hY_law k hk).map_eq, hK_supp]
      have hae_mem : ∀ᵐ ω ∂P, Y k ω ∈ Set.Ici (0 : ℝ) := by
        rw [ae_iff]
        have hcompl_eq : {ω : Ω | ¬ Y k ω ∈ Set.Ici (0 : ℝ)} = (Y k ⁻¹' Set.Ici (0 : ℝ))ᶜ := rfl
        rw [hcompl_eq]
        exact (prob_compl_eq_zero_iff ((hY_meas k) measurableSet_Ici)).mpr hpre
      filter_upwards [hae_mem] with ω hω _
      exact hω
    · exact Eventually.of_forall fun _ hle ↦ (hk hle).elim
  have hratios : ∀ᵐ ω ∂P, ∀ n : ℕ, 1 ≤ n →
      ∃ p : ℝ, 0 < p ∧ Tendsto (fun m : ℕ ↦ descendantRatio M n n m ω) atTop (𝓝 p) := by
    rw [ae_all_iff]
    intro n
    by_cases hn : 1 ≤ n
    · filter_upwards [ae_exists_pos_tendsto_descendantRatio hM_meas hM_indep hM_law hn
        (mem_Icc.mpr ⟨hn, le_rfl⟩)] with ω hω _
      exact hω
    · exact Eventually.of_forall fun _ hle ↦ (hn hle).elim
  filter_upwards [hconv, hunb, hY_nonneg, hratios] with ω hconv_ω hunb_ω hY_ω hratios_ω
  intro V hV_compact
  obtain ⟨r, hr⟩ := hV_compact.isBounded.subset_closedBall (0 : ℝ)
  set R : ℝ := max r 0 + 1
  have hR_pos : 0 < R := by dsimp [R]; linarith [le_max_right r 0]
  have hV_lt : ∀ x ∈ V, |x| < R := by
    intro x hx
    have hmem := hr hx
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hmem
    dsimp [R]
    linarith [le_max_left r 0]
  have hX_nonneg : ∀ n : ℕ, 0 ≤ recursiveProcess h Y M n ω := fun n ↦ by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      rcases n with _ | n
      · simp
      rcases n with _ | n
      · simp
      have hn1 : 1 ≤ n + 1 := Nat.succ_le_succ (Nat.zero_le n)
      rw [recursiveProcess_succ h Y M hn1 ω]
      have hp1 : 1 ≤ parentIdx (n + 1) (M (n + 1) ω) := one_le_parentIdx _ _
      have hple : parentIdx (n + 1) (M (n + 1) ω) ≤ n + 1 := parentIdx_le hn1 _
      exact add_nonneg (ih _ (Nat.lt_succ_of_le hple))
        (mul_nonneg (hh_nonneg _ hp1) (hY_ω (n + 1) hn1))
  have hex_n : ∃ n : ℕ, 1 ≤ n ∧ R < recursiveProcess h Y M n ω := by
    by_contra hno
    push Not at hno
    refine hunb_ω ⟨R, ?_⟩
    rintro _ ⟨n, rfl⟩
    dsimp only
    rw [Real.norm_eq_abs, abs_of_nonneg (hX_nonneg n)]
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · rw [recursiveProcess_zero]; exact hR_pos.le
    · exact hno n hn_pos
  obtain ⟨n, hn1, hXn_gt⟩ := hex_n
  obtain ⟨p, hp_pos, hp_lim⟩ := hratios_ω n hn1
  set F : Set ℝ := {x : ℝ | R ≤ |x|}
  have hF_closed : IsClosed F := isClosed_le continuous_const continuous_abs
  have hF_sub : F ⊆ Vᶜ := by
    intro x hx hxV
    have hlt := hV_lt x hxV
    have hge : R ≤ |x| := hx
    linarith
  have hbound : ∀ᶠ m in atTop,
      ENNReal.ofReal (descendantRatio M n n m ω) ≤
        (recursivePredProbMeasure K h (recursiveProcess h Y M) m ω : Measure ℝ) F := by
    filter_upwards [eventually_ge_atTop n] with m hnm
    have hgt := (recursivePredMeasure_gt_ge_descendantRatio K hK_supp h Y M hn1 hnm hh_nonneg
      hY_ω hXn_gt).1
    have hsub_F : {x : ℝ | R < |x|} ⊆ F := by
      intro x hx
      simp only [Set.mem_ofPred_eq, F] at hx ⊢
      exact le_of_lt hx
    have hreal_le : descendantRatio M n n m ω ≤
        (recursivePredMeasure K h (recursiveProcess h Y M) m ω).real F := by
      rw [descendantRatio_apply]
      exact hgt.trans (measureReal_mono hsub_F (measure_ne_top _ _))
    rw [coe_recursivePredProbMeasure,
      ← ENNReal.ofReal_toReal (measure_ne_top (recursivePredMeasure K h
        (recursiveProcess h Y M) m ω) F), ← measureReal_def]
    exact ENNReal.ofReal_le_ofReal hreal_le
  have hlim_enn : Tendsto (fun m : ℕ ↦ ENNReal.ofReal (descendantRatio M n n m ω))
      atTop (𝓝 (ENNReal.ofReal p)) :=
    ENNReal.tendsto_ofReal hp_lim
  have hle_limsup : ENNReal.ofReal p ≤
      limsup (fun m : ℕ ↦
        (recursivePredProbMeasure K h (recursiveProcess h Y M) m ω : Measure ℝ) F) atTop := by
    rw [← hlim_enn.limsup_eq]
    exact limsup_le_limsup hbound
  have hport := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hconv_ω hF_closed
  have hpos_Vc : 0 < (recursiveLimitMeasure K h Y M ω) Vᶜ := by
    calc (0 : ℝ≥0∞) < ENNReal.ofReal p := ENNReal.ofReal_pos.mpr hp_pos
      _ ≤ (recursiveLimitProbMeasure K h Y M ω : Measure ℝ) F := hle_limsup.trans hport
      _ = (recursiveLimitMeasure K h Y M ω) F := rfl
      _ ≤ (recursiveLimitMeasure K h Y M ω) Vᶜ := measure_mono hF_sub
  refine ⟨hpos_Vc.ne', ?_⟩
  intro hV_one
  have hVc_zero : (recursiveLimitMeasure K h Y M ω) Vᶜ = 0 :=
    (prob_compl_eq_zero_iff hV_compact.isClosed.measurableSet).mpr hV_one
  exact hpos_Vc.ne' hVc_zero

/-- Probability-one form of `ae_not_compactSupport_recursiveLimitMeasure`: almost surely no
compact set carries full mass of the recursive limit measure $\tilde{P}$
(Section 2, lines 159–166). -/
theorem prob_not_compactSupport_recursiveLimitMeasure_eq_one
    (K : Measure ℝ) [IsProbabilityMeasure K]
    (hK_supp : K (Set.Ici (0 : ℝ)) = 1)
    (hK_int : Integrable (fun y : ℝ ↦ ‖y‖) K)
    (hK_unbounded : ∀ r : ℝ, 0 < K {y : ℝ | r < y})
    {h : ℕ → ℝ} {C δ : ℝ} (hδ : 0 < δ)
    (hh_pos : ∀ n, 1 ≤ n → 0 < h n)
    (hh_le : ∀ n, 1 ≤ n → h n ≤ C * (n : ℝ) ^ (-δ))
    {Y : ℕ → Ω → ℝ} {M : ℕ → Ω → ℕ}
    (hY_meas : ∀ k, Measurable (Y k)) (hM_meas : ∀ k, Measurable (M k))
    (hY_indep : iIndepFun Y P) (hM_indep : iIndepFun M P)
    (hYM_indep : IndepFun (fun ω k ↦ Y k ω) (fun ω k ↦ M k ω) P)
    (hY_law : ∀ k, 1 ≤ k → HasLaw (Y k) K P)
    (hM_law : ∀ k, 1 ≤ k → HasLaw (M k) (uniformOn (Icc 1 k : Set ℕ)) P) :
    P {ω : Ω | ¬ ∃ V : Set ℝ, IsCompact V ∧ recursiveLimitMeasure K h Y M ω V = 1} = 1 := by
  refine prob_eq_one_of_ae ?_
  filter_upwards [ae_not_compactSupport_recursiveLimitMeasure K hK_supp hK_int hK_unbounded
    hδ hh_pos hh_le hY_meas hM_meas hY_indep hM_indep hYM_indep hY_law hM_law] with ω hω
  rintro ⟨V, hVc, hV1⟩
  exact (hω V hVc).2 hV1

end RecursiveNonCompactSupport

/-! ## Section 3: Concrete Half-Normal Example $K = |N(0, 1)|$ and $h_n = n^{-\delta}$ -/

section HalfNormalExample

/-- The standard half-normal distribution $|N(0, 1)|$ on $\mathbb{R}$, defined as the pushforward
of `gaussianReal 0 1` under `abs` (Section 2, line 160). -/
noncomputable def halfNormalMeasure : Measure ℝ :=
  (ProbabilityTheory.gaussianReal 0 1).map abs

/-- Definitional expansion of `halfNormalMeasure`. -/
theorem halfNormalMeasure_def :
    halfNormalMeasure = (ProbabilityTheory.gaussianReal 0 1).map abs := by
  rfl

/-- `halfNormalMeasure` is a probability measure on $\mathbb{R}$. -/
instance instIsProbabilityMeasureHalfNormalMeasure : IsProbabilityMeasure halfNormalMeasure :=
  ⟨by rw [halfNormalMeasure_def, Measure.map_apply continuous_abs.measurable MeasurableSet.univ,
    Set.preimage_univ, measure_univ]⟩

/-- `halfNormalMeasure` is supported on $[0, \infty)$. -/
theorem halfNormalMeasure_Ici_zero : halfNormalMeasure (Set.Ici (0 : ℝ)) = 1 := by
  rw [halfNormalMeasure_def, Measure.map_apply continuous_abs.measurable measurableSet_Ici]
  have hpre : abs ⁻¹' Set.Ici (0 : ℝ) = Set.univ := by
    ext x
    simp [abs_nonneg]
  rw [hpre, measure_univ]

/-- The half-normal distribution $|N(0, 1)|$ has finite first moment. -/
theorem integrable_norm_halfNormalMeasure :
    Integrable (fun y : ℝ ↦ ‖y‖) halfNormalMeasure := by
  rw [halfNormalMeasure_def,
    integrable_map_measure continuous_norm.aestronglyMeasurable
      continuous_abs.measurable.aemeasurable]
  have hid : Integrable (id : ℝ → ℝ) (ProbabilityTheory.gaussianReal 0 1) :=
    (ProbabilityTheory.memLp_id_gaussianReal 1).integrable le_rfl
  simpa [Function.comp_def] using hid.norm

/-- The half-normal distribution $|N(0, 1)|$ assigns strictly positive probability to $(r, \infty)$
for every $r \in \mathbb{R}$. -/
theorem halfNormalMeasure_Ioi_pos (r : ℝ) :
    0 < halfNormalMeasure {y : ℝ | r < y} := by
  have hpos_nonneg : ∀ s : ℝ, 0 ≤ s → 0 < halfNormalMeasure {y : ℝ | s < y} := by
    intro s hs
    have hpdf_pos : 0 < gaussianPDFReal 0 1 (s + 1) :=
      gaussianPDFReal_pos 0 1 (s + 1) one_ne_zero
    have hle : gaussianPDFReal 0 1 (s + 1) ≤ halfNormalMeasure.real (Set.Ioi s) := by
      simpa [halfNormalMeasure_def] using
        TauCeti.Probability.gaussianPDFReal_add_one_le_measureReal_map_abs_Ioi hs
    have hreal_pos : 0 < halfNormalMeasure.real (Set.Ioi s) := hpdf_pos.trans_le hle
    have hne : halfNormalMeasure (Set.Ioi s) ≠ 0 := by
      intro hzero
      rw [measureReal_def, hzero, ENNReal.toReal_zero] at hreal_pos
      exact lt_irrefl 0 hreal_pos
    exact pos_iff_ne_zero.mpr hne
  by_cases hr : 0 ≤ r
  · exact hpos_nonneg r hr
  · refine lt_of_lt_of_le (hpos_nonneg 0 le_rfl) (measure_mono fun y hy ↦ ?_)
    simp only [Set.mem_ofPred_eq] at hy ⊢
    linarith

/-- Concrete canonical-space instantiation of the Section 2 counterexample (lines 160–166):
for $K = |N(0, 1)|$ and $h_n = n^{-\delta}$ ($\delta > 0$), on
`(CanonicalSpace ℝ, canonicalMeasure halfNormalMeasure)`:
1. $\tilde{P}_n \xrightarrow{\text{weak}} \tilde{P}$ almost surely,
2. $\mathbb{P}(\sup_{n \in \mathbb{N}} \|\tilde{X}_n\| = \infty) = 1$, and
3. $\mathbb{P}(\neg \exists V \text{ compact}, \tilde{P}(V) = 1) = 1$. -/
theorem halfNormal_recursive_not_compactSupport_canonical {δ : ℝ} (hδ : 0 < δ) :
    let h : ℕ → ℝ := fun n ↦ (n : ℝ) ^ (-δ)
    (∀ᵐ ω ∂(canonicalMeasure halfNormalMeasure),
      Tendsto
        (fun n ↦ recursivePredProbMeasure halfNormalMeasure h
          (recursiveProcess h canonicalY canonicalM) n ω)
        atTop (𝓝 (recursiveLimitProbMeasure halfNormalMeasure h canonicalY canonicalM ω))) ∧
    canonicalMeasure halfNormalMeasure
      {ω : CanonicalSpace ℝ |
        ¬ BddAbove (Set.range (fun n : ℕ ↦ ‖recursiveProcess h canonicalY canonicalM n ω‖))} = 1 ∧
    canonicalMeasure halfNormalMeasure
      {ω : CanonicalSpace ℝ |
        ¬ ∃ V : Set ℝ, IsCompact V ∧
          recursiveLimitMeasure halfNormalMeasure h canonicalY canonicalM ω V = 1} = 1 := by
  intro h
  have hh_pos : ∀ n, 1 ≤ n → 0 < h n := fun n hn ↦
    Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) (-δ)
  have hh_le : ∀ n, 1 ≤ n → h n ≤ (1 : ℝ) * (n : ℝ) ^ (-δ) := fun n _ ↦ by
    simp [h]
  have hK_unb_norm : ∀ r : ℝ, 0 < halfNormalMeasure {y : ℝ | r < ‖y‖} := fun r ↦ by
    refine lt_of_lt_of_le (halfNormalMeasure_Ioi_pos r) (measure_mono fun y hy ↦ ?_)
    simp only [Set.mem_ofPred_eq, Real.norm_eq_abs] at hy ⊢
    exact hy.trans_le (le_abs_self y)
  refine ⟨?_, ?_, ?_⟩
  · exact ae_tendsto_recursivePredProbMeasure halfNormalMeasure hδ hh_pos hh_le
      integrable_norm_halfNormalMeasure measurable_canonicalY measurable_canonicalM
      (iIndepFun_canonicalY halfNormalMeasure) (iIndepFun_canonicalM halfNormalMeasure)
      (indepFun_canonicalY_canonicalM halfNormalMeasure)
      (fun k _ ↦ hasLaw_canonicalY halfNormalMeasure k)
      (fun k hk ↦ hasLaw_canonicalM halfNormalMeasure hk)
  · exact prob_unbounded_recursiveProcess_eq_one (K := halfNormalMeasure) h
      measurable_canonicalY measurable_canonicalM
      (iIndepFun_canonicalY halfNormalMeasure) (iIndepFun_canonicalM halfNormalMeasure)
      (indepFun_canonicalY_canonicalM halfNormalMeasure)
      (fun k _ ↦ hasLaw_canonicalY halfNormalMeasure k)
      (fun k hk ↦ hasLaw_canonicalM halfNormalMeasure hk)
      (hh_pos 1 le_rfl) hK_unb_norm
  · exact prob_not_compactSupport_recursiveLimitMeasure_eq_one halfNormalMeasure
      halfNormalMeasure_Ici_zero integrable_norm_halfNormalMeasure halfNormalMeasure_Ioi_pos
      hδ hh_pos hh_le measurable_canonicalY measurable_canonicalM
      (iIndepFun_canonicalY halfNormalMeasure) (iIndepFun_canonicalM halfNormalMeasure)
      (indepFun_canonicalY_canonicalM halfNormalMeasure)
      (fun k _ ↦ hasLaw_canonicalY halfNormalMeasure k)
      (fun k hk ↦ hasLaw_canonicalM halfNormalMeasure hk)

end HalfNormalExample

/-! ## Section 4: Three Case-1 Repairable Source-Discrepancy Counterexamples (Section 3.6) -/

section Section36Errata

/-- Case-1 erratum counterexample (`main.tex` Section 3.6, line 274):
the literal product-ratio expression `polyaProductRatio n k` omits the factor $1 / (2n - 1 - k)$
and therefore disagrees with $\mathbb{P}(L_{n, j} = k)$ already at $n = 2$, $j = 1$ for both
$k = 0$ ($1 / 3 \ne 1$) and $k = 1$ ($1 / 3 \ne 2 / 3$) on `(CanonicalSpace ℝ, canonicalMeasure K)`
for every probability measure $K$ on $\mathbb{R}$. -/
theorem errata_polya_product_ratio_counterexample
    (K : Measure ℝ) [IsProbabilityMeasure K] :
    (canonicalMeasure K).real {ω : CanonicalSpace ℝ | descendantCount canonicalM 2 1 ω = 0} =
      1 / 3 ∧
    polyaProductRatio 2 0 = 1 ∧
    (canonicalMeasure K).real {ω : CanonicalSpace ℝ | descendantCount canonicalM 2 1 ω = 0} ≠
      polyaProductRatio 2 0 ∧
    (canonicalMeasure K).real {ω : CanonicalSpace ℝ | descendantCount canonicalM 2 1 ω = 1} =
      1 / 3 ∧
    polyaProductRatio 2 1 = 2 / 3 ∧
    (canonicalMeasure K).real {ω : CanonicalSpace ℝ | descendantCount canonicalM 2 1 ω = 1} ≠
      polyaProductRatio 2 1 := by
  have hj : (1 : ℕ) ∈ Icc 1 2 := by decide
  have h0 : (canonicalMeasure K).real
      {ω : CanonicalSpace ℝ | descendantCount canonicalM 2 1 ω = 0} = polyaProb 2 2 0 :=
    measureReal_descendantCount_eq measurable_canonicalM (iIndepFun_canonicalM K)
      (fun k hk ↦ hasLaw_canonicalM K hk) (by decide) hj 0
  have h1 : (canonicalMeasure K).real
      {ω : CanonicalSpace ℝ | descendantCount canonicalM 2 1 ω = 1} = polyaProb 2 2 1 :=
    measureReal_descendantCount_eq measurable_canonicalM (iIndepFun_canonicalM K)
      (fun k hk ↦ hasLaw_canonicalM K hk) (by decide) hj 1
  have hp00 : polyaProb 2 0 0 = 1 := polyaProb_zero_zero 2
  have hp10 : polyaProb 2 1 0 = 1 / 2 := by
    rw [polyaProb_succ_zero (by decide) 0, hp00]; norm_num
  have hp0 : polyaProb 2 2 0 = 1 / 3 := by
    rw [polyaProb_succ_zero (by decide) 1, hp10]; norm_num
  have hp01 : polyaProb 2 0 1 = 0 := polyaProb_of_gt 2 (by decide)
  have hp11 : polyaProb 2 1 1 = 1 / 2 := by
    rw [polyaProb_succ_succ (by decide) 0 0, hp00, hp01]; norm_num
  have hp1 : polyaProb 2 2 1 = 1 / 3 := by
    rw [polyaProb_succ_succ (by decide) 1 0, hp10, hp11]; norm_num
  have hr0 : polyaProductRatio 2 0 = 1 := by
    have hmul := mul_polyaProb_eq_polyaProductRatio (n := 2) (by decide) (k := 0) (by decide)
    rw [hp0] at hmul
    linarith
  have hr1 : polyaProductRatio 2 1 = 2 / 3 := by
    have hmul := mul_polyaProb_eq_polyaProductRatio (n := 2) (by decide) (k := 1) (by decide)
    rw [hp1] at hmul
    linarith
  rw [h0, h1, hp0, hp1, hr0, hr1]
  refine ⟨rfl, rfl, by norm_num, rfl, rfl, by norm_num⟩

private lemma dyadicMaxNorm_eq_sup' {E : Type*} [Norm E] (Y : ℕ → Ω → E) (m : ℕ) (ω : Ω) :
    dyadicMaxNorm Y m ω = (dyadicBlock m).sup' (dyadicBlock_nonempty m) (fun j ↦ ‖Y j ω‖) :=
  rfl

private lemma isProbabilityMeasure_twoPoint (a b : ℝ) :
    IsProbabilityMeasure
      (((2 : ℝ≥0∞)⁻¹ • Measure.dirac a) + ((2 : ℝ≥0∞)⁻¹ • Measure.dirac b)) := by
  constructor
  simp only [add_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
  rw [← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]

/-- Case-1 erratum counterexample (`main.tex` Section 3.6, line 292):
when $\delta > 1$, the source condition $0 < c < \delta$ allows $c > 1$, for which the map
$x \mapsto x^c$ is convex rather than concave and the claimed Jensen inequality reverses.
For $K = \frac{1}{2}\delta_0 + \frac{1}{2}\delta_4$, $c = 2$, $\delta = 3$, and $m = 0$,
$K$ is a probability measure with finite $1$st and $(1/2)$-th moments, yet
$(\mathbb{E}[\sum_{j \in J_0} \|Y_j\|^{1/2}])^2 = 1 < 2 = \mathbb{E}[\max_{j \in J_0} \|Y_j\|]$. -/
theorem errata_dyadic_jensen_counterexample :
    let K : Measure ℝ :=
      ((2 : ℝ≥0∞)⁻¹ • Measure.dirac (0 : ℝ)) + ((2 : ℝ≥0∞)⁻¹ • Measure.dirac (4 : ℝ))
    IsProbabilityMeasure K ∧
    Integrable (fun y : ℝ ↦ ‖y‖) K ∧
    Integrable (fun y : ℝ ↦ ‖y‖ ^ (1 / (2 : ℝ))) K ∧
    (0 : ℝ) < 2 ∧ (2 : ℝ) < 3 ∧
    (∫ ω, (∑ j ∈ dyadicBlock 0, ‖canonicalY j ω‖ ^ (1 / (2 : ℝ))) ∂(canonicalMeasure K)) ^
        (2 : ℝ) <
      ∫ ω, dyadicMaxNorm canonicalY 0 ω ∂(canonicalMeasure K) := by
  intro K
  have hprob : IsProbabilityMeasure K := isProbabilityMeasure_twoPoint 0 4
  have hint_fn : ∀ f : ℝ → ℝ, Integrable f K := fun f ↦ by
    have hsm1 : Integrable f ((2 : ℝ≥0∞)⁻¹ • Measure.dirac (0 : ℝ)) :=
      (integrable_dirac (by simp)).smul_measure (by norm_num)
    have hsm2 : Integrable f ((2 : ℝ≥0∞)⁻¹ • Measure.dirac (4 : ℝ)) :=
      (integrable_dirac (by simp)).smul_measure (by norm_num)
    exact hsm1.add_measure hsm2
  have hint_eval : ∀ f : ℝ → ℝ, ∫ y, f y ∂K = (f 0 + f 4) / 2 := fun f ↦ by
    have h1 : Integrable f ((2 : ℝ≥0∞)⁻¹ • Measure.dirac (0 : ℝ)) :=
      (integrable_dirac (by simp)).smul_measure (by norm_num)
    have h2 : Integrable f ((2 : ℝ≥0∞)⁻¹ • Measure.dirac (4 : ℝ)) :=
      (integrable_dirac (by simp)).smul_measure (by norm_num)
    rw [integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac]
    simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]
    ring
  have hblock0 : dyadicBlock 0 = {2} := by decide
  have hY2_law : HasLaw (canonicalY 2) K (canonicalMeasure K) := hasLaw_canonicalY K 2
  have hlhs_int :
      ∫ ω, (∑ j ∈ dyadicBlock 0, ‖canonicalY j ω‖ ^ (1 / (2 : ℝ))) ∂(canonicalMeasure K) = 1 := by
    have hfun : ∀ ω : CanonicalSpace ℝ,
        ∑ j ∈ dyadicBlock 0, ‖canonicalY j ω‖ ^ (1 / (2 : ℝ)) =
        ‖canonicalY 2 ω‖ ^ (1 / (2 : ℝ)) := fun ω ↦ by simp [hblock0]
    have hmeas_g : Measurable (fun y : ℝ ↦ ‖y‖ ^ (1 / (2 : ℝ))) :=
      continuous_norm.measurable.pow_const (1 / (2 : ℝ))
    simp_rw [hfun]
    rw [← integral_map (measurable_canonicalY 2).aemeasurable hmeas_g.aestronglyMeasurable,
      hY2_law.map_eq, hint_eval]
    have h4 : (4 : ℝ) ^ (1 / (2 : ℝ)) = 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [norm_zero, Real.zero_rpow (by norm_num), zero_add,
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 4), h4]
    norm_num
  have hrhs_int :
      ∫ ω, dyadicMaxNorm canonicalY 0 ω ∂(canonicalMeasure K) = 2 := by
    have hfun : ∀ ω : CanonicalSpace ℝ, dyadicMaxNorm canonicalY 0 ω = ‖canonicalY 2 ω‖ :=
      fun ω ↦ by rw [dyadicMaxNorm_eq_sup']; simp [hblock0]
    simp_rw [hfun]
    rw [← integral_map (measurable_canonicalY 2).aemeasurable
        continuous_norm.aestronglyMeasurable, hY2_law.map_eq, hint_eval]
    norm_num
  refine ⟨hprob, hint_fn _, hint_fn _, by norm_num, by norm_num, ?_⟩
  rw [hlhs_int, hrhs_int]
  norm_num

private lemma two_mul_le_two_pow {m : ℕ} (hm : 1 ≤ m) : 2 * m ≤ 2 ^ m := by
  induction m with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · norm_num
    · have ihk := ih hk
      have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      omega

/-- Case-1 erratum counterexample (`main.tex` Section 3.6, line 298):
the dyadic blocks $J_m = \{2^m + 1, \ldots, 2^{m+1}\}$ ($m \ge 0$) omit index $1$, which governs
the first increment $h_1 Y_1$ in $X_2 = h_1 Y_1$. For
$K = \frac{1}{2}\delta_0 + \frac{1}{2}\delta_1$ and $h_n = 10^{-n}$ (which satisfies
$0 < h_n \le n^{-1}$ and antitone decay on $[1, \infty)$), the event where $Y_1 = 1$, $Y_2 = 0$,
and $Y_k \in \{0, 1\}$ for all $k$ has probability $1 / 4 > 0$, and on every point of this event
the literal dyadic sum is at most $1 / 49 < 1 / 10 = \|X_2\|$. -/
theorem errata_dyadic_norm_bound_counterexample :
    let K : Measure ℝ :=
      ((2 : ℝ≥0∞)⁻¹ • Measure.dirac (0 : ℝ)) + ((2 : ℝ≥0∞)⁻¹ • Measure.dirac (1 : ℝ))
    let h : ℕ → ℝ := fun n ↦ (10 : ℝ) ^ (-(n : ℝ))
    IsProbabilityMeasure K ∧
    (∀ n, 1 ≤ n → 0 < h n) ∧
    (∀ n, 1 ≤ n → h n ≤ (1 : ℝ) * (n : ℝ) ^ (-(1 : ℝ))) ∧
    AntitoneOn h (Set.Ici 1) ∧
    0 < (canonicalMeasure K)
      {ω : CanonicalSpace ℝ |
        (∑' m : ℕ, (maxDescendantCount canonicalM (2 ^ m) ω : ℝ) * h (2 ^ m) *
          dyadicMaxNorm canonicalY m ω) <
        ‖kdeProcess h canonicalY canonicalM 2 ω‖} := by
  intro K h
  have hprob : IsProbabilityMeasure K := isProbabilityMeasure_twoPoint 0 1
  have hh_pos : ∀ n, 1 ≤ n → 0 < h n := fun n _ ↦
    Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 10) (-(n : ℝ))
  have hh_le : ∀ n, 1 ≤ n → h n ≤ (1 : ℝ) * (n : ℝ) ^ (-(1 : ℝ)) := by
    intro n hn
    simp only [h, one_mul, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 10),
      Real.rpow_neg (Nat.cast_nonneg n), Real.rpow_natCast, Real.rpow_one]
    have hnat : n ≤ 10 ^ n := by
      induction n with
      | zero => omega
      | succ k ih =>
        rcases Nat.eq_zero_or_pos k with rfl | hk
        · norm_num
        · have ihk := ih hk
          have h10 : 10 ^ (k + 1) = 10 * 10 ^ k := by ring
          omega
    have hreal : (n : ℝ) ≤ (10 : ℝ) ^ n := by exact_mod_cast hnat
    exact inv_anti₀ (Nat.cast_pos.mpr (by omega)) hreal
  have hh_anti : AntitoneOn h (Set.Ici 1) := by
    intro a _ b _ hab
    dsimp [h]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 10)
      (neg_le_neg (Nat.cast_le.mpr hab))
  refine ⟨hprob, hh_pos, hh_le, hh_anti, ?_⟩
  set A : Set (CanonicalSpace ℝ) :=
    {ω | canonicalY 1 ω = 1 ∧ canonicalY 2 ω = 0}
  set B : Set (CanonicalSpace ℝ) :=
    {ω | ∀ k : ℕ, canonicalY k ω = 0 ∨ canonicalY k ω = 1}
  have hK_pair : K ({(0 : ℝ), 1} : Set ℝ) = 1 := by
    have hmeas01 : MeasurableSet ({(0 : ℝ), 1} : Set ℝ) :=
      (measurableSet_singleton 0).union (measurableSet_singleton 1)
    simp only [K, add_apply, smul_apply, Measure.dirac_apply' _ hmeas01, smul_eq_mul]
    rw [Set.indicator_of_mem (by simp), Set.indicator_of_mem (by simp)]
    simp only [Pi.one_apply, mul_one]
    rw [← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
  have hB_ae : ∀ᵐ ω ∂(canonicalMeasure K), ω ∈ B := by
    change ∀ᵐ ω ∂(canonicalMeasure K), ∀ k : ℕ, canonicalY k ω = 0 ∨ canonicalY k ω = 1
    rw [ae_all_iff]
    intro k
    have hmeas01 : MeasurableSet ({(0 : ℝ), 1} : Set ℝ) :=
      (measurableSet_singleton 0).union (measurableSet_singleton 1)
    have hpre : canonicalMeasure K (canonicalY k ⁻¹' ({(0 : ℝ), 1} : Set ℝ)) = 1 := by
      rw [← Measure.map_apply (measurable_canonicalY k) hmeas01,
        (hasLaw_canonicalY K k).map_eq, hK_pair]
    have hcompl : canonicalMeasure K (canonicalY k ⁻¹' ({(0 : ℝ), 1} : Set ℝ))ᶜ = 0 :=
      (prob_compl_eq_zero_iff ((measurable_canonicalY k) hmeas01)).mpr hpre
    rw [ae_iff]
    convert hcompl using 2
    ext ω
    simp [Set.mem_preimage, Set.mem_insert_iff, Set.mem_singleton_iff]
  have hA_pos : 0 < canonicalMeasure K A := by
    have hind := (iIndepFun_canonicalY K).indepFun (by decide : (1 : ℕ) ≠ 2)
    have hA_eq : A = (canonicalY 1 ⁻¹' {1}) ∩ (canonicalY 2 ⁻¹' {0}) := rfl
    rw [hA_eq,
      hind.measure_inter_preimage_eq_mul {1} {0} (measurableSet_singleton 1)
        (measurableSet_singleton 0),
      ← Measure.map_apply (measurable_canonicalY 1) (measurableSet_singleton 1),
      ← Measure.map_apply (measurable_canonicalY 2) (measurableSet_singleton 0),
      (hasLaw_canonicalY K 1).map_eq, (hasLaw_canonicalY K 2).map_eq]
    have hK1 : K {(1 : ℝ)} = (2 : ℝ≥0∞)⁻¹ := by
      simp [K, Measure.dirac_apply' _ (measurableSet_singleton _)]
    have hK0 : K {(0 : ℝ)} = (2 : ℝ≥0∞)⁻¹ := by
      simp [K, Measure.dirac_apply' _ (measurableSet_singleton _)]
    rw [hK1, hK0]
    exact ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr (by norm_num))
      (ENNReal.inv_ne_zero.mpr (by norm_num))
  have hAB_pos : 0 < canonicalMeasure K (A ∩ B) := by
    have hB_compl_zero : canonicalMeasure K Bᶜ = 0 := ae_iff.mp hB_ae
    have hdiff_zero : canonicalMeasure K (A \ B) = 0 :=
      measure_mono_null (Set.sdiff_subset_compl A B) hB_compl_zero
    have hle : canonicalMeasure K A ≤ canonicalMeasure K (A ∩ B) + canonicalMeasure K (A \ B) := by
      calc canonicalMeasure K A
          = canonicalMeasure K ((A ∩ B) ∪ (A \ B)) := by rw [Set.inter_union_sdiff]
        _ ≤ canonicalMeasure K (A ∩ B) + canonicalMeasure K (A \ B) := measure_union_le _ _
    rw [hdiff_zero, add_zero] at hle
    exact hA_pos.trans_le hle
  refine lt_of_lt_of_le hAB_pos (measure_mono ?_)
  intro ω ⟨⟨hY1, hY2⟩, hY01⟩
  simp only [Set.mem_ofPred_eq]
  have hX2 : ‖kdeProcess h canonicalY canonicalM 2 ω‖ = 1 / 10 := by
    have hp1 : parentIdx 1 (canonicalM 1 ω) = 1 := by
      have h1 := one_le_parentIdx 1 (canonicalM 1 ω)
      have h2 := parentIdx_le le_rfl (canonicalM 1 ω)
      omega
    rw [kdeProcess_succ h canonicalY canonicalM le_rfl ω, hp1, kdeProcess_one, zero_add, hY1,
      smul_eq_mul, mul_one, Real.norm_eq_abs, abs_of_pos (hh_pos 1 le_rfl)]
    simp [h]
  rw [hX2]
  set f : ℕ → ℝ := fun m ↦
    (maxDescendantCount canonicalM (2 ^ m) ω : ℝ) * h (2 ^ m) * dyadicMaxNorm canonicalY m ω
  set g : ℕ → ℝ := fun m ↦ if m = 0 then 0 else (1 / 50 : ℝ) ^ m
  have hf_nonneg : ∀ m : ℕ, 0 ≤ f m := fun m ↦
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hh_pos (2 ^ m) Nat.one_le_two_pow).le)
      (dyadicMaxNorm_nonneg canonicalY m ω)
  have hf_le_g : ∀ m : ℕ, f m ≤ g m := by
    intro m
    rcases m with _ | k
    · have hblock0 : dyadicBlock 0 = {2} := by decide
      have hmax0 : dyadicMaxNorm canonicalY 0 ω = 0 := by
        rw [dyadicMaxNorm_eq_sup']
        simp [hblock0, hY2]
      simp [f, g, hmax0]
    · simp only [g, Nat.succ_ne_zero, ↓reduceIte]
      have hmaxL : (maxDescendantCount canonicalM (2 ^ (k + 1)) ω : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by
        exact_mod_cast maxDescendantCount_le canonicalM (2 ^ (k + 1)) ω
      have hmaxY : dyadicMaxNorm canonicalY (k + 1) ω ≤ 1 := by
        rw [dyadicMaxNorm_eq_sup']
        refine Finset.sup'_le _ _ fun j _ ↦ ?_
        rcases hY01 j with h0 | h1
        · simp [h0]
        · simp [h1]
      have hh_pow : h (2 ^ (k + 1)) ≤ (1 / 100 : ℝ) ^ (k + 1) := by
        dsimp [h]
        rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 10), Real.rpow_natCast, ← inv_pow]
        have h2k : 2 * (k + 1) ≤ 2 ^ (k + 1) :=
          two_mul_le_two_pow (Nat.succ_le_succ (Nat.zero_le k))
        calc ((10 : ℝ)⁻¹) ^ (2 ^ (k + 1))
            ≤ ((10 : ℝ)⁻¹) ^ (2 * (k + 1)) :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) h2k
          _ = (1 / 100 : ℝ) ^ (k + 1) := by
              rw [pow_mul]; norm_num
      have hprod_le : f (k + 1) ≤ (2 : ℝ) ^ (k + 1) * (1 / 100 : ℝ) ^ (k + 1) * 1 := by
        dsimp [f]
        gcongr
        exact dyadicMaxNorm_nonneg canonicalY (k + 1) ω
      calc f (k + 1)
          ≤ (2 : ℝ) ^ (k + 1) * (1 / 100 : ℝ) ^ (k + 1) * 1 := hprod_le
        _ = (1 / 50 : ℝ) ^ (k + 1) := by
            rw [mul_one, ← mul_pow]; norm_num
  have hg_sum : Summable g := by
    have hgeom : Summable (fun m : ℕ ↦ (1 / 50 : ℝ) ^ m) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    refine Summable.of_nonneg_of_le (fun m ↦ by dsimp [g]; split_ifs <;> positivity) (fun m ↦ ?_)
      hgeom
    dsimp [g]
    split_ifs
    · positivity
    · exact le_rfl
  have hf_sum : Summable f := Summable.of_nonneg_of_le hf_nonneg hf_le_g hg_sum
  have hg_tsum : (∑' m : ℕ, g m) = 1 / 49 := by
    have hgeom : HasSum (fun m : ℕ ↦ (1 / 50 : ℝ) ^ m) ((1 - (1 / 50 : ℝ))⁻¹) :=
      hasSum_geometric_of_lt_one (by norm_num) (by norm_num)
    have htsum_eq : (∑' m : ℕ, g m) = (∑' m : ℕ, (1 / 50 : ℝ) ^ m) - 1 := by
      rw [hg_sum.tsum_eq_zero_add, hgeom.summable.tsum_eq_zero_add]
      have htail : (∑' k : ℕ, g (k + 1)) = ∑' k : ℕ, (1 / 50 : ℝ) ^ (k + 1) := by
        refine tsum_congr fun k ↦ ?_
        simp [g]
      rw [htail]
      simp [g]
    rw [htsum_eq, hgeom.tsum_eq]
    norm_num
  calc (∑' m : ℕ, f m)
      ≤ ∑' m : ℕ, g m := hf_sum.tsum_le_tsum hf_le_g hg_sum
    _ = 1 / 49 := hg_tsum
    _ < 1 / 10 := by norm_num

end Section36Errata

end Papers.arxiv_2605_14008
