module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gregory Keslin,
   "A Proof of the Convergence a Lipschitz Upper Confidence Bound",
   arXiv:2608.03081 (V2.tex), https://arxiv.org/abs/2608.03081.
   Original paper copyright (c) 2026 Gregory Keslin, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author or
   copyright holder is implied. See README.md. -/

public import Papers.arxiv_2608_03081.DesignDiscrepancy

/-!
# Single-Covariate Discrepancy Divergence for Unbounded Replications

Formalizes Lemma 4 (`\label{lemma:infNProb}`, `V2.tex` lines 310–340) from Gregory Keslin,
*"A Proof of the Convergence a Lipschitz Upper Confidence Bound"* (`arXiv:2608.03081`, `V2.tex`).

When a uniformly Lipschitz integer replication schedule $n(k, x) > 3$ diverges at a single
covariate $x_0 \in X$ as $k \to \infty$, compactness of $X$ forces the spatial infimum
$n^0_k = \inf_{x' \in X} n(k, x') \to \infty$. Combining Chebyshev concentration for the Gaussian
sample mean and $\chi^2_{n-1}$ sample variance with the reverse triangle inequality shows that for
any $\delta \ne 0$ and $\varepsilon > 0$, the single-covariate studentized discrepancy increment
$$
  \frac{\sqrt{n(k, X_i)}(|\hat{\mu}_i - \mu(X_i) - \delta| - |\hat{\mu}_i - \mu(X_i)|)}
    {\hat{\sigma}_i}
$$
exceeds $\varepsilon$ with probability tending to $1$ as $k \to \infty$ (equivalently, the sublevel
event $\{\cdot \le \varepsilon\}$ has probability tending to $0$), both under the single-covariate
design-replication law `designRepLaw` and along any coordinate $i_k \in \mathrm{Fin}(k + 1)$ of the
i.i.d. random-design product law `randomDesignRepLaw`.

## Main declarations

* `Papers.arxiv_2608_03081.singleTermIncrement`,
  `Papers.arxiv_2608_03081.singleTermIncrement_eq_sub`,
  `Papers.arxiv_2608_03081.lt_singleTermIncrement_of_bounds`,
  `Papers.arxiv_2608_03081.measureReal_singleTermIncrement_le_bound`,
  `Papers.arxiv_2608_03081.measureReal_designRepLaw_singleTermIncrement_le`.
* `tendsto_prob_singleTerm_increment_le_zero`: Lemma 4 for a single design-replication pair `(X,
  Y) ~ designRepLaw π μ σ`.
* `Papers.arxiv_2608_03081.tendsto_prob_randomDesign_coord_increment_le_zero`: coordinate-indexed
  form of Lemma 4 under `randomDesignRepLaw (k + 1) π μ σ`.
* `Papers.arxiv_2608_03081.unit_linearSchedule_singleTerm_increment_witness`: concrete
  non-vacuity and finite-sample rate witness on `Unit`.

## Source correspondence

Corresponds to `V2.tex`:
* Section 2, Lemma `\label{lemma:infNProb}` (lines 310–340):
  `tendsto_prob_singleTerm_increment_le_zero`, `tendsto_prob_randomDesign_coord_increment_le_zero`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace Papers.arxiv_2608_03081

section SingleTermIncrement

/-- Single-covariate studentized discrepancy increment
`√m * (|repSampleMean m y - val - δ| - |repSampleMean m y - val|) / repSampleStd m y`
(`V2.tex` line 313). -/
def singleTermIncrement (m : ℕ) (val δ : ℝ) (y : ℕ → ℝ) : ℝ :=
  √(m : ℝ) * (|repSampleMean m y - val - δ| - |repSampleMean m y - val|) / repSampleStd m y

/-- Unfolding lemma for `singleTermIncrement`. -/
lemma singleTermIncrement_def (m : ℕ) (val δ : ℝ) :
    singleTermIncrement m val δ = fun y : ℕ → ℝ ↦
      √(m : ℝ) * (|repSampleMean m y - val - δ| - |repSampleMean m y - val|) / repSampleStd m y :=
  rfl

/-- Pointwise evaluation of `singleTermIncrement`. -/
@[simp, grind =]
lemma singleTermIncrement_apply (m : ℕ) (val δ : ℝ) (y : ℕ → ℝ) :
    singleTermIncrement m val δ y =
      √(m : ℝ) * (|repSampleMean m y - val - δ| - |repSampleMean m y - val|) / repSampleStd m y :=
  rfl

/-- Decomposition of `singleTermIncrement` as a difference of `singleTermDiscrepancy` values. -/
lemma singleTermIncrement_eq_sub (m : ℕ) (val δ : ℝ) (y : ℕ → ℝ) :
    singleTermIncrement m val δ y =
      singleTermDiscrepancy m (val + δ) y - singleTermDiscrepancy m val y := by
  rw [singleTermIncrement_apply, singleTermDiscrepancy_apply, singleTermDiscrepancy_apply,
    sub_add_eq_sub_sub, mul_sub, sub_div]

/-- Measurability of `singleTermIncrement m val δ` in the replication sequence `y`. -/
@[fun_prop]
lemma measurable_singleTermIncrement (m : ℕ) (val δ : ℝ) :
    Measurable (singleTermIncrement m val δ) := by
  rw [singleTermIncrement_def]
  exact (measurable_const.mul ((continuous_abs.measurable.comp
    (((measurable_repSampleMean m).sub_const val).sub_const δ)).sub
    (continuous_abs.measurable.comp ((measurable_repSampleMean m).sub_const val)))).div
    (measurable_repSampleStd m)

private lemma measurable_uncurry_singleTermIncrement (m : ℕ) (δ : ℝ) :
    Measurable fun q : ℝ × (ℕ → ℝ) ↦ singleTermIncrement m q.1 δ q.2 := by
  have heq : (fun q : ℝ × (ℕ → ℝ) ↦ singleTermIncrement m q.1 δ q.2) =
      fun q ↦ √(m : ℝ) * (|repSampleMean m q.2 - q.1 - δ| - |repSampleMean m q.2 - q.1|) /
        repSampleStd m q.2 := by
    funext q
    exact singleTermIncrement_apply m q.1 δ q.2
  rw [heq]
  exact (measurable_const.mul ((continuous_abs.measurable.comp
    ((((measurable_repSampleMean m).comp measurable_snd).sub measurable_fst).sub_const δ)).sub
    (continuous_abs.measurable.comp
      (((measurable_repSampleMean m).comp measurable_snd).sub measurable_fst)))).div
    ((measurable_repSampleStd m).comp measurable_snd)

private lemma measurable_prod_nat_increment {α : Type*} [MeasurableSpace α]
    {f : ℕ × α → ℝ} (hf : ∀ m : ℕ, Measurable fun a : α ↦ f (m, a)) : Measurable f := by
  intro s hs
  have heq : f ⁻¹' s = ⋃ m : ℕ, ({m} : Set ℕ) ×ˢ ((fun a : α ↦ f (m, a)) ⁻¹' s) := by
    ext ⟨m, a⟩
    simp
  rw [heq]
  exact MeasurableSet.iUnion fun m ↦ (measurableSet_singleton m).prod (hf m hs)

private lemma measurableSet_singleTermIncrement_le {X : Type*} [MeasurableSpace X]
    {m : X → ℕ} (hm : Measurable m) {μ : X → ℝ} (hμ : Measurable μ) (δ ε : ℝ) :
    MeasurableSet {p : X × (ℕ → ℝ) | singleTermIncrement (m p.1) (μ p.1) δ p.2 ≤ ε} := by
  have htriple : Measurable fun q : ℕ × (ℝ × (ℕ → ℝ)) ↦
      singleTermIncrement q.1 q.2.1 δ q.2.2 :=
    measurable_prod_nat_increment fun k ↦ measurable_uncurry_singleTermIncrement k δ
  have hcomp : Measurable fun p : X × (ℕ → ℝ) ↦
      singleTermIncrement (m p.1) (μ p.1) δ p.2 :=
    htriple.comp
      ((hm.comp measurable_fst).prodMk ((hμ.comp measurable_fst).prodMk measurable_snd))
  exact measurableSet_le hcomp measurable_const

/-- Deterministic lower bound on `singleTermIncrement`: on the good event where the sample mean
is within `|δ| / 4` of `mean` and `0 < repSampleStd m y ≤ 2 * σ_val`, we have
`|δ| * √m₀ / (4 * σ_max) ≤ singleTermIncrement m mean δ y`, so `ε < singleTermIncrement m mean δ y`
whenever `ε < |δ| * √m₀ / (4 * σ_max)`. -/
theorem lt_singleTermIncrement_of_bounds {m₀ m : ℕ} (hm₀ : m₀ ≤ m)
    {mean δ σ_val σ_max ε : ℝ} (hσ_val : 0 < σ_val) (hσ_max : σ_val ≤ σ_max)
    {y : ℕ → ℝ} (hmean : |repSampleMean m y - mean| < |δ| / 4)
    (hstd_pos : 0 < repSampleStd m y) (hstd_hi : repSampleStd m y ≤ 2 * σ_val)
    (hε : ε < |δ| * √(m₀ : ℝ) / (4 * σ_max)) :
    ε < singleTermIncrement m mean δ y := by
  have hσmax_pos : 0 < σ_max := lt_of_lt_of_le hσ_val hσ_max
  have htri : |δ| - |repSampleMean m y - mean| ≤ |repSampleMean m y - mean - δ| := by
    have h1 := abs_sub_abs_le_abs_sub δ (repSampleMean m y - mean)
    have heq : |δ - (repSampleMean m y - mean)| = |repSampleMean m y - mean - δ| := by
      rw [← abs_neg]
      congr 1
      ring
    rwa [heq] at h1
  have hdiff : |δ| / 2 ≤ |repSampleMean m y - mean - δ| - |repSampleMean m y - mean| := by
    linarith
  have hdiff_nonneg : 0 ≤ |δ| / 2 := div_nonneg (abs_nonneg δ) (by norm_num)
  have hsqrt : √(m₀ : ℝ) ≤ √(m : ℝ) := Real.sqrt_le_sqrt (Nat.cast_le.mpr hm₀)
  have hnum : √(m₀ : ℝ) * (|δ| / 2) ≤
      √(m : ℝ) * (|repSampleMean m y - mean - δ| - |repSampleMean m y - mean|) :=
    mul_le_mul hsqrt hdiff hdiff_nonneg (Real.sqrt_nonneg _)
  have hstd_le : repSampleStd m y ≤ 2 * σ_max := hstd_hi.trans (by linarith)
  have hdiv1 : √(m₀ : ℝ) * (|δ| / 2) / (2 * σ_max) ≤
      √(m₀ : ℝ) * (|δ| / 2) / repSampleStd m y :=
    div_le_div_of_nonneg_left (mul_nonneg (Real.sqrt_nonneg _) hdiff_nonneg) hstd_pos hstd_le
  have hdiv2 : √(m₀ : ℝ) * (|δ| / 2) / repSampleStd m y ≤
      √(m : ℝ) * (|repSampleMean m y - mean - δ| - |repSampleMean m y - mean|) /
        repSampleStd m y :=
    div_le_div_of_nonneg_right hnum hstd_pos.le
  have halg : |δ| * √(m₀ : ℝ) / (4 * σ_max) = √(m₀ : ℝ) * (|δ| / 2) / (2 * σ_max) := by
    ring
  rw [singleTermIncrement_apply]
  linarith

/-- Conditional probability bound under `gaussianRepMeasure μ σ x` for the sublevel event
`{y | singleTermIncrement m (μ x) δ y ≤ ε}` when `1 < m₀ ≤ m` and
`ε < |δ| * √m₀ / (4 * σ_max)`. -/
theorem measureReal_singleTermIncrement_le_bound {X : Type*} {μ σ : X → ℝ} {x : X}
    {m₀ m : ℕ} (hm₀ : 1 < m₀) (hm₀_le : m₀ ≤ m) {σ_max δ ε : ℝ}
    (hσ_pos : 0 < σ x) (hσ_max : σ x ≤ σ_max) (hδ : δ ≠ 0)
    (hε : ε < |δ| * √(m₀ : ℝ) / (4 * σ_max)) :
    (gaussianRepMeasure μ σ x).real {y | singleTermIncrement m (μ x) δ y ≤ ε} ≤
      σ_max ^ 2 / ((m₀ : ℝ) * (|δ| / 4) ^ 2) + 2 / (9 * ((m₀ : ℝ) - 1)) := by
  have hm : 1 < m := lt_of_lt_of_le hm₀ hm₀_le
  have hm_pos : 0 < m := lt_trans zero_lt_one hm
  have hm₀_pos : (0 : ℝ) < m₀ := Nat.cast_pos.mpr (lt_trans zero_lt_one hm₀)
  have hm₀_sub : (0 : ℝ) < (m₀ : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast hm₀)
  have hδ_pos : 0 < |δ| / 4 := div_pos (abs_pos.mpr hδ) (by norm_num)
  let A₁ : Set (ℕ → ℝ) := {y | |δ| / 4 ≤ |repSampleMean m y - μ x|}
  let A₂ : Set (ℕ → ℝ) := {y | repSampleStd m y ≤ 0}
  let A₃ : Set (ℕ → ℝ) := {y | 2 * σ x < repSampleStd m y}
  have hsub : {y | singleTermIncrement m (μ x) δ y ≤ ε} ⊆ (A₁ ∪ A₂) ∪ A₃ := by
    intro y hy
    simp only [Set.mem_ofPred_eq] at hy
    by_contra hnot
    simp only [A₁, A₂, A₃, Set.mem_union, Set.mem_ofPred_eq, not_or, not_le, not_lt] at hnot
    have hlt := lt_singleTermIncrement_of_bounds hm₀_le hσ_pos hσ_max
      hnot.1.1 hnot.1.2 hnot.2 hε
    linarith
  have hA₁ : (gaussianRepMeasure μ σ x).real A₁ ≤ σ_max ^ 2 / ((m₀ : ℝ) * (|δ| / 4) ^ 2) := by
    calc
      (gaussianRepMeasure μ σ x).real A₁
          ≤ σ x ^ 2 / ((m : ℝ) * (|δ| / 4) ^ 2) :=
            measureReal_abs_repSampleMean_sub_ge_le hm_pos hσ_pos hδ_pos
      _ ≤ σ_max ^ 2 / ((m : ℝ) * (|δ| / 4) ^ 2) :=
            div_le_div_of_nonneg_right (sq_le_sq.mpr (by
              rw [abs_of_pos hσ_pos, abs_of_pos (lt_of_lt_of_le hσ_pos hσ_max)]
              exact hσ_max)) (by positivity)
      _ ≤ σ_max ^ 2 / ((m₀ : ℝ) * (|δ| / 4) ^ 2) := by
            refine div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) ?_
            exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm₀_le) (sq_nonneg _)
  have hA₂ : (gaussianRepMeasure μ σ x).real A₂ = 0 := by
    have hae := ae_pos_repSampleStd_gaussianRepMeasure (μ := μ) (σ := σ) (x := x) hm hσ_pos
    rw [ae_iff] at hae
    have heq : A₂ = {y : ℕ → ℝ | ¬ 0 < repSampleStd m y} := by
      ext y
      simp only [A₂, Set.mem_ofPred_eq, not_lt]
    rw [measureReal_def, heq, hae, ENNReal.toReal_zero]
  have hA₃ : (gaussianRepMeasure μ σ x).real A₃ ≤ 2 / (9 * ((m₀ : ℝ) - 1)) := by
    calc
      (gaussianRepMeasure μ σ x).real A₃
          ≤ 2 / (9 * ((m : ℝ) - 1)) :=
            measureReal_two_mul_lt_repSampleStd_le hm hσ_pos
      _ ≤ 2 / (9 * ((m₀ : ℝ) - 1)) := by
            refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
            have hm_cast : (m₀ : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm₀_le
            linarith
  calc
    (gaussianRepMeasure μ σ x).real {y | singleTermIncrement m (μ x) δ y ≤ ε}
        ≤ (gaussianRepMeasure μ σ x).real ((A₁ ∪ A₂) ∪ A₃) := measureReal_mono hsub
    _ ≤ (gaussianRepMeasure μ σ x).real (A₁ ∪ A₂) + (gaussianRepMeasure μ σ x).real A₃ :=
          measureReal_union_le _ _
    _ ≤ (gaussianRepMeasure μ σ x).real A₁ + (gaussianRepMeasure μ σ x).real A₂ +
          (gaussianRepMeasure μ σ x).real A₃ :=
          add_le_add (measureReal_union_le _ _) le_rfl
    _ ≤ σ_max ^ 2 / ((m₀ : ℝ) * (|δ| / 4) ^ 2) + 0 + 2 / (9 * ((m₀ : ℝ) - 1)) := by
          rw [hA₂]
          exact add_le_add (add_le_add hA₁ le_rfl) hA₃
    _ = σ_max ^ 2 / ((m₀ : ℝ) * (|δ| / 4) ^ 2) + 2 / (9 * ((m₀ : ℝ) - 1)) := by ring

private lemma measureReal_designRepLaw_le_const {X : Type*} [MeasurableSpace X] (π : Measure X)
    [IsProbabilityMeasure π] {μ σ : X → ℝ} (hμ : Measurable μ) (hσ : Measurable σ)
    {s : Set (X × (ℕ → ℝ))} (hs : MeasurableSet s) {C : ℝ}
    (hbound : ∀ x : X, (gaussianRepMeasure μ σ x).real (Prod.mk x ⁻¹' s) ≤ C) :
    (designRepLaw π μ σ).real s ≤ C := by
  have hint : Integrable (s.indicator (1 : X × (ℕ → ℝ) → ℝ)) (designRepLaw π μ σ) :=
    (integrable_const (1 : ℝ)).indicator hs
  have hint_x := ((integrable_designRepLaw_iff hμ hσ hint.aestronglyMeasurable).1 hint).2
  have hint_real : Integrable (fun x ↦ (gaussianRepMeasure μ σ x).real (Prod.mk x ⁻¹' s)) π := by
    refine hint_x.congr (.of_forall fun x ↦ ?_)
    have hsx : MeasurableSet (Prod.mk x ⁻¹' s) := measurable_prodMk_left hs
    dsimp only
    have heq : (fun y : ℕ → ℝ ↦ ‖s.indicator (1 : X × (ℕ → ℝ) → ℝ) (x, y)‖) =
        (Prod.mk x ⁻¹' s).indicator 1 := by
      ext y
      by_cases hy : (x, y) ∈ s
      · simp only [Set.indicator_of_mem hy, Set.indicator_of_mem (Set.mem_preimage.2 hy),
          Pi.one_apply, norm_one]
      · simp only [Set.indicator_of_notMem hy, Set.indicator_of_notMem (Set.mem_preimage.not.2 hy),
          norm_zero]
    rw [heq, integral_indicator_one hsx]
  rw [measureReal_designRepLaw π hμ hσ hs]
  calc
    ∫ x, (gaussianRepMeasure μ σ x).real (Prod.mk x ⁻¹' s) ∂π
        ≤ ∫ _x : X, C ∂π := integral_mono hint_real (integrable_const C) hbound
    _ = C := by
          rw [integral_const, smul_eq_mul, Measure.real, measure_univ, ENNReal.toReal_one, one_mul]

/-- Disintegrated probability bound under `designRepLaw π μ σ` for `singleTermIncrement` at stage
`k` whenever `1 < m₀` and `m₀ ≤ n k x` uniformly in `x : X`. -/
theorem measureReal_designRepLaw_singleTermIncrement_le {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {π : Measure X} [IsProbabilityMeasure π]
    {n : ℕ → X → ℕ}
    (hn_lip : ∃ L_n : ℝ, ∀ k (x x' : X), (n k x : ℝ) - (n k x' : ℝ) ≤ L_n * dist x x')
    {μ σ : X → ℝ} (hμ_cont : Continuous μ) (hσ_cont : Continuous σ) {σ_min σ_max : ℝ}
    (hσ_min : 0 < σ_min) (hσ_lo : ∀ x, σ_min ≤ σ x) (hσ_hi : ∀ x, σ x ≤ σ_max)
    {k m₀ : ℕ} (hm₀ : 1 < m₀) (hm₀_le : ∀ x : X, m₀ ≤ n k x) {δ ε : ℝ} (hδ : δ ≠ 0)
    (hε : ε < |δ| * √(m₀ : ℝ) / (4 * σ_max)) :
    (designRepLaw π μ σ).real
      {p : X × (ℕ → ℝ) | singleTermIncrement (n k p.1) (μ p.1) δ p.2 ≤ ε} ≤
      σ_max ^ 2 / ((m₀ : ℝ) * (|δ| / 4) ^ 2) + 2 / (9 * ((m₀ : ℝ) - 1)) := by
  have hs : MeasurableSet
      {p : X × (ℕ → ℝ) | singleTermIncrement (n k p.1) (μ p.1) δ p.2 ≤ ε} :=
    measurableSet_singleTermIncrement_le (measurable_replicationSchedule hn_lip k)
      hμ_cont.measurable δ ε
  refine measureReal_designRepLaw_le_const π hμ_cont.measurable hσ_cont.measurable hs fun x ↦ ?_
  exact measureReal_singleTermIncrement_le_bound hm₀ (hm₀_le x)
    (lt_of_lt_of_le hσ_min (hσ_lo x)) (hσ_hi x) hδ hε

/-- **Lemma 4 (`\label{lemma:infNProb}`, `V2.tex` lines 310–340)**: on a compact pseudometric Borel
space with probability design distribution `π`, if a uniformly Lipschitz integer replication
schedule `n` satisfies `3 < n k x` everywhere and diverges at some covariate `x₀`, then for every
`δ ≠ 0` and `ε > 0`, the probability under `designRepLaw π μ σ` that the single-covariate
discrepancy increment is at most `ε` converges to `0` as `k → ∞`. -/
theorem tendsto_prob_singleTerm_increment_le_zero {X : Type*} [PseudoMetricSpace X]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X] {π : Measure X} [IsProbabilityMeasure π]
    {n : ℕ → X → ℕ}
    (hn_lip : ∃ L_n : ℝ, ∀ k (x x' : X), (n k x : ℝ) - (n k x' : ℝ) ≤ L_n * dist x x')
    (hn_gt3 : ∀ k x, 3 < n k x) {μ σ : X → ℝ} (hμ_cont : Continuous μ) (hσ_cont : Continuous σ)
    {σ_min σ_max : ℝ} (hσ_min : 0 < σ_min) (hσ_lo : ∀ x, σ_min ≤ σ x) (hσ_hi : ∀ x, σ x ≤ σ_max)
    (hx₀ : ∃ x₀ : X, Tendsto (fun k ↦ n k x₀) atTop atTop) {δ ε : ℝ} (hδ : δ ≠ 0)
    (hε : 0 < ε) :
    Tendsto (fun k ↦ (designRepLaw π μ σ).real
      {p : X × (ℕ → ℝ) |
        √(n k p.1 : ℝ) *
          (|repSampleMean (n k p.1) p.2 - μ p.1 - δ| - |repSampleMean (n k p.1) p.2 - μ p.1|) /
          repSampleStd (n k p.1) p.2 ≤ ε}) atTop (𝓝 0) := by
  obtain ⟨x₀, hx₀_lim⟩ := hx₀
  have _ : Nonempty X := ⟨x₀⟩
  have hσmax_pos : 0 < σ_max :=
    lt_of_lt_of_le (lt_of_lt_of_le hσ_min (hσ_lo x₀)) (hσ_hi x₀)
  have hδ_pos : 0 < |δ| := abs_pos.mpr hδ
  let m₀ : ℕ → ℕ := fun k ↦ sInf ((fun x' : X ↦ n k x') '' Set.univ)
  have hm₀_le : ∀ k (x : X), m₀ k ≤ n k x := fun k x ↦
    Nat.sInf_le ⟨x, Set.mem_univ x, rfl⟩
  have hm₀_gt3 : ∀ k : ℕ, 3 < m₀ k := by
    intro k
    obtain ⟨x_min, -, hx_min⟩ := Nat.sInf_mem (Set.univ_nonempty.image (fun x' : X ↦ n k x'))
    dsimp [m₀]
    rw [← hx_min]
    exact hn_gt3 k x_min
  have hm₀_lim : Tendsto m₀ atTop atTop :=
    tendsto_sInf_replicationSchedule_atTop hn_lip ⟨x₀, hx₀_lim⟩
  have hm₀_real : Tendsto (fun k ↦ (m₀ k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hm₀_lim
  obtain ⟨M, hM⟩ := exists_nat_ge ((4 * σ_max * ε / |δ|) ^ 2 + 1)
  have hev_eps : ∀ᶠ k in atTop, ε < |δ| * √(m₀ k : ℝ) / (4 * σ_max) := by
    filter_upwards [(tendsto_atTop.mp hm₀_lim) M] with k hk
    have hsq : (4 * σ_max * ε / |δ|) ^ 2 < (m₀ k : ℝ) := by
      have hM_le : (M : ℝ) ≤ (m₀ k : ℝ) := Nat.cast_le.mpr hk
      linarith
    have hsqrt : 4 * σ_max * ε / |δ| < √(m₀ k : ℝ) :=
      Real.lt_sqrt_of_sq_lt hsq
    have hmul : (|δ| / (4 * σ_max)) * (4 * σ_max * ε / |δ|) <
        (|δ| / (4 * σ_max)) * √(m₀ k : ℝ) :=
      mul_lt_mul_of_pos_left hsqrt (by positivity)
    have hsimp1 : (|δ| / (4 * σ_max)) * (4 * σ_max * ε / |δ|) = ε := by
      field_simp [hδ_pos.ne', hσmax_pos.ne']
    have hsimp2 : (|δ| / (4 * σ_max)) * √(m₀ k : ℝ) = |δ| * √(m₀ k : ℝ) / (4 * σ_max) := by
      ring
    linarith
  have hev_bound : ∀ᶠ k in atTop,
      (designRepLaw π μ σ).real
        {p : X × (ℕ → ℝ) |
          √(n k p.1 : ℝ) *
            (|repSampleMean (n k p.1) p.2 - μ p.1 - δ| - |repSampleMean (n k p.1) p.2 - μ p.1|) /
            repSampleStd (n k p.1) p.2 ≤ ε} ≤
        σ_max ^ 2 / ((m₀ k : ℝ) * (|δ| / 4) ^ 2) + 2 / (9 * ((m₀ k : ℝ) - 1)) := by
    filter_upwards [hev_eps] with k hk
    simp_rw [← singleTermIncrement_apply]
    exact measureReal_designRepLaw_singleTermIncrement_le hn_lip hμ_cont hσ_cont hσ_min hσ_lo
      hσ_hi (lt_trans (by decide : 1 < 3) (hm₀_gt3 k)) (hm₀_le k) hδ hk
  have hlim1 : Tendsto (fun k ↦ σ_max ^ 2 / ((m₀ k : ℝ) * (|δ| / 4) ^ 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (hm₀_real.atTop_mul_const (by positivity))
  have hlim2 : Tendsto (fun k ↦ 2 / (9 * ((m₀ k : ℝ) - 1))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_atTop_add_const_right atTop (-1) hm₀_real).const_mul_atTop (by positivity))
  have hlim_sum : Tendsto
      (fun k ↦ σ_max ^ 2 / ((m₀ k : ℝ) * (|δ| / 4) ^ 2) + 2 / (9 * ((m₀ k : ℝ) - 1)))
      atTop (𝓝 0) := by
    simpa only [add_zero] using hlim1.add hlim2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_sum
    (.of_forall fun _ ↦ measureReal_nonneg) hev_bound

/-- **Lemma 4 (random-design coordinate form, `V2.tex` lines 310–340)**: under the i.i.d.
`(k + 1)`-point random-design law `randomDesignRepLaw (k + 1) π μ σ`, the sublevel probability of
the single-covariate discrepancy increment at any coordinate sequence `i : ∀ k, Fin (k + 1)`
converges to `0` as `k → ∞`. -/
theorem tendsto_prob_randomDesign_coord_increment_le_zero {X : Type*} [PseudoMetricSpace X]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X] {π : Measure X} [IsProbabilityMeasure π]
    {n : ℕ → X → ℕ}
    (hn_lip : ∃ L_n : ℝ, ∀ k (x x' : X), (n k x : ℝ) - (n k x' : ℝ) ≤ L_n * dist x x')
    (hn_gt3 : ∀ k x, 3 < n k x) {μ σ : X → ℝ} (hμ_cont : Continuous μ) (hσ_cont : Continuous σ)
    {σ_min σ_max : ℝ} (hσ_min : 0 < σ_min) (hσ_lo : ∀ x, σ_min ≤ σ x) (hσ_hi : ∀ x, σ x ≤ σ_max)
    (hx₀ : ∃ x₀ : X, Tendsto (fun k ↦ n k x₀) atTop atTop) {δ ε : ℝ} (hδ : δ ≠ 0)
    (hε : 0 < ε) (i : ∀ k : ℕ, Fin (k + 1)) :
    Tendsto (fun k ↦ (randomDesignRepLaw (k + 1) π μ σ).real
      {ω : Fin (k + 1) → X × (ℕ → ℝ) |
        √(n (k + 1) (ω (i k)).1 : ℝ) *
          (|repSampleMean (n (k + 1) (ω (i k)).1) (ω (i k)).2 - μ (ω (i k)).1 - δ| -
            |repSampleMean (n (k + 1) (ω (i k)).1) (ω (i k)).2 - μ (ω (i k)).1|) /
          repSampleStd (n (k + 1) (ω (i k)).1) (ω (i k)).2 ≤ ε}) atTop (𝓝 0) := by
  have hsingle := (tendsto_prob_singleTerm_increment_le_zero (π := π) hn_lip hn_gt3 hμ_cont
    hσ_cont hσ_min hσ_lo hσ_hi hx₀ hδ hε).comp (tendsto_add_atTop_nat 1)
  have heq : (fun k ↦ (randomDesignRepLaw (k + 1) π μ σ).real
      {ω : Fin (k + 1) → X × (ℕ → ℝ) |
        √(n (k + 1) (ω (i k)).1 : ℝ) *
          (|repSampleMean (n (k + 1) (ω (i k)).1) (ω (i k)).2 - μ (ω (i k)).1 - δ| -
            |repSampleMean (n (k + 1) (ω (i k)).1) (ω (i k)).2 - μ (ω (i k)).1|) /
          repSampleStd (n (k + 1) (ω (i k)).1) (ω (i k)).2 ≤ ε}) =
      (fun k ↦ (designRepLaw π μ σ).real
        {p : X × (ℕ → ℝ) |
          √(n (k + 1) p.1 : ℝ) *
            (|repSampleMean (n (k + 1) p.1) p.2 - μ p.1 - δ| -
              |repSampleMean (n (k + 1) p.1) p.2 - μ p.1|) /
            repSampleStd (n (k + 1) p.1) p.2 ≤ ε}) := by
    funext k
    have hlaw := (iIndepFun_randomDesignRepLaw (k + 1) π μ σ).2 (i k)
    let S : Set (X × (ℕ → ℝ)) :=
      {p : X × (ℕ → ℝ) |
        √(n (k + 1) p.1 : ℝ) *
          (|repSampleMean (n (k + 1) p.1) p.2 - μ p.1 - δ| -
            |repSampleMean (n (k + 1) p.1) p.2 - μ p.1|) /
          repSampleStd (n (k + 1) p.1) p.2 ≤ ε}
    have hS : MeasurableSet S := by
      simpa only [S, singleTermIncrement_apply] using
        measurableSet_singleTermIncrement_le (measurable_replicationSchedule hn_lip (k + 1))
          hμ_cont.measurable δ ε
    have hpre : {ω : Fin (k + 1) → X × (ℕ → ℝ) |
        √(n (k + 1) (ω (i k)).1 : ℝ) *
          (|repSampleMean (n (k + 1) (ω (i k)).1) (ω (i k)).2 - μ (ω (i k)).1 - δ| -
            |repSampleMean (n (k + 1) (ω (i k)).1) (ω (i k)).2 - μ (ω (i k)).1|) /
          repSampleStd (n (k + 1) (ω (i k)).1) (ω (i k)).2 ≤ ε} =
        (fun ω : Fin (k + 1) → X × (ℕ → ℝ) ↦ ω (i k)) ⁻¹' S := rfl
    rw [hpre, measureReal_def, measureReal_def, ← hlaw.map_eq,
      Measure.map_apply (measurable_pi_apply (i k)) hS]
  rwa [heq]

end SingleTermIncrement

section Witness

/-- Concrete non-vacuity and finite-sample rate witness on `Unit`: for `π = Measure.dirac ()`,
`n k () = k + 4`, `μ () = 0`, `σ () = 1`, `δ = 1`, and `ε = 1`, the sublevel event probability
tends to `0` as `k → ∞` and is bounded by `16 / (k + 4) + 2 / (9 * (k + 3))` for all
`256 ≤ k`. -/
theorem unit_linearSchedule_singleTerm_increment_witness :
    let π : Measure Unit := Measure.dirac ()
    let n : ℕ → Unit → ℕ := fun k _ ↦ k + 4
    let μ : Unit → ℝ := fun _ ↦ 0
    let σ : Unit → ℝ := fun _ ↦ 1
    Tendsto (fun k ↦ (designRepLaw π μ σ).real
      {p : Unit × (ℕ → ℝ) |
        √(n k p.1 : ℝ) *
          (|repSampleMean (n k p.1) p.2 - μ p.1 - 1| - |repSampleMean (n k p.1) p.2 - μ p.1|) /
          repSampleStd (n k p.1) p.2 ≤ 1}) atTop (𝓝 0) ∧
    ∀ k : ℕ, 256 ≤ k →
      (designRepLaw π μ σ).real
        {p : Unit × (ℕ → ℝ) |
          √(n k p.1 : ℝ) *
            (|repSampleMean (n k p.1) p.2 - μ p.1 - 1| - |repSampleMean (n k p.1) p.2 - μ p.1|) /
            repSampleStd (n k p.1) p.2 ≤ 1} ≤
        16 / ((k : ℝ) + 4) + 2 / (9 * ((k : ℝ) + 3)) := by
  intro π n μ σ
  have hn_lip : ∃ L_n : ℝ, ∀ k (x x' : Unit), (n k x : ℝ) - (n k x' : ℝ) ≤ L_n * dist x x' :=
    ⟨0, fun k x x' ↦ by simp [n]⟩
  have hn_gt3 : ∀ k (x : Unit), 3 < n k x := fun k _ ↦ by dsimp [n]; omega
  have hx₀ : ∃ x₀ : Unit, Tendsto (fun k ↦ n k x₀) atTop atTop :=
    ⟨(), tendsto_add_atTop_nat 4⟩
  refine ⟨tendsto_prob_singleTerm_increment_le_zero (π := π) hn_lip hn_gt3 continuous_const
    continuous_const zero_lt_one (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) hx₀ one_ne_zero zero_lt_one, ?_⟩
  intro k hk
  have h16 : (16 : ℝ) < √((k + 4 : ℕ) : ℝ) := by
    refine Real.lt_sqrt_of_sq_lt ?_
    have hkR : (256 : ℝ) ≤ k := Nat.cast_le.mpr hk
    push_cast
    linarith
  have hε : (1 : ℝ) < |1| * √((k + 4 : ℕ) : ℝ) / (4 * 1) := by
    rw [abs_one]
    linarith
  have hbound := measureReal_designRepLaw_singleTermIncrement_le (π := π) (μ := μ) hn_lip
    continuous_const continuous_const zero_lt_one (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)
    (k := k) (m₀ := k + 4) (by omega) (fun _ ↦ le_rfl) one_ne_zero hε
  simp_rw [← singleTermIncrement_apply]
  exact hbound.trans_eq (by
    have hcast1 : ((k + 4 : ℕ) : ℝ) = (k : ℝ) + 4 := by push_cast; ring
    have hcast2 : ((k + 4 : ℕ) : ℝ) - 1 = (k : ℝ) + 3 := by push_cast; ring
    rw [abs_one, hcast2, hcast1]
    field_simp
    ring)

end Witness

end Papers.arxiv_2608_03081
