module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xianqiang Li and Zhuowei Liu, "Equivalence of Sofic p-Metric Mean Dimensions and a Tame-Metric
Variational Formula", arXiv:2607.21376v1 (2026-07-23), https://arxiv.org/abs/2607.21376v1.
Original paper copyright (c) 2026 Xianqiang Li and Zhuowei Liu, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Topology.MetricSpace.TameMetric.GrowthExponent
public import PaperLib.Topology.MetricSpace.TameMetric.HilbertCube
public import Papers.arxiv_2607_21376.Comparison
public import Papers.arxiv_2607_21376.Defs
public import Papers.arxiv_2607_21376.HayesContainment

/-!
# Tame-Metric and Hilbert-Cube Variational Formulas

This module establishes the main results of Li--Liu (`arXiv:2607.21376`):

1. **Tame-metric variational formula and answer to Hayes's question** (Theorem 1.1 and
   Corollary 4.1): for every countable discrete sofic group $\Gamma$ acting by homeomorphisms on a
   compact metrizable space $X$ and every sofic approximation sequence $\Sigma$, all sofic
   $p$-metric mean dimensions ($1 \le p \le \infty$) coincide with a common invariant
   $D_\Sigma(X, \Gamma) \in \{-\infty\} \cup [0, +\infty]$ computed simultaneously for every
   $1 \le q \le \infty$ as the infimum of $\underline{\mathrm{mdim}}_{\Sigma, q}(X, \rho)$ over
   compatible metrics $\rho$ with tame growth of covering numbers.
2. **Hilbert-cube variational formula and simultaneous near-minimizers** (Lemma 5.1, Theorem 5.2,
   and Corollary 5.3): the variational formula restricts further to the class $\mathcal{H}(X)$ of
   Hilbert-cube metrics
   $\rho_{\mathbf{f}}(x, y) = \sum_{n=0}^{\infty} 2^{-(n+1)} |f_n(x) - f_n(y)|$,
   admitting a single metric $\rho_\kappa \in \mathcal{H}(X)$ realizing $\kappa$-near-minimality
   (or $-\infty$) simultaneously for all $1 \le q \le \infty$.
3. **Full-shift example** (Example 5.4): on the full shift $[0, 1]^\Gamma$ with the left shift
   action and an enumeration $\Gamma = \{g_0, g_1, \dots\}$, the standard product Hilbert-cube
   metric belongs to $\mathcal{H}([0, 1]^\Gamma)$ and equates all fixed-metric exponents
   $1 \le p \le \infty$.

## Main declarations

- `Papers.arxiv_2607_21376.IsTameCompatibleMetric`: compatible metrics with tame growth of
  covering numbers.
- `Papers.arxiv_2607_21376.IsHilbertCubeMetric`: metrics induced by a point-separating
  sequence in $C(X, [0, 1])$.
- `Papers.arxiv_2607_21376.exists_isHilbertCubeMetric_le`,
  `Papers.arxiv_2607_21376.exists_isTameCompatibleMetric_le`: cofinality of Hilbert-cube and tame
  compatible metrics below any compatible metric.
- `Papers.arxiv_2607_21376.soficMetricMeanDim_eq_top`,
  `Papers.arxiv_2607_21376.answer_hayes_question`,
  `Papers.arxiv_2607_21376.tameMetric_variational_formula`: Theorem 1.1 and Corollary 4.1.
- `Papers.arxiv_2607_21376.hilbertCube_variational_formula`,
  `Papers.arxiv_2607_21376.exists_simultaneous_near_minimizer_hilbertCube`,
  `Papers.arxiv_2607_21376.exists_simultaneous_bot_hilbertCube`: Theorem 5.2 and Corollary 5.3.
- `Papers.arxiv_2607_21376.fullShiftHilbertCubeMetricSpace`,
  `Papers.arxiv_2607_21376.fullShift_soficMetricMeanDim_eq`: Example 5.4.
- `Papers.arxiv_2607_21376.empty_hilbertCube_not_hasTameCoveringGrowth`,
  `Papers.arxiv_2607_21376.empty_not_exists_isTameCompatibleMetric`,
  `Papers.arxiv_2607_21376.empty_soficMetricMeanDim_ne_tameMetric_iInf`: empty-space
  counterexamples witnessing why `[Nonempty X]` is genuinely required on
  `IsHilbertCubeMetric.hasTameCoveringGrowth`, `exists_isTameCompatibleMetric_le`, and
  `tameMetric_variational_formula`.

## Source correspondence

Corresponds to `main.tex`:
- Theorem 1.1 and Section 4, Corollary 4.1.
- Section 5: Lemma 5.1, Theorem 5.2, Corollary 5.3,
  and Example 5.4.

## Formalization Notes

- `[Nonempty X]` is made explicit on `IsHilbertCubeMetric.hasTameCoveringGrowth` (Lemma 5.1),
  `exists_isTameCompatibleMetric_le` (Lemma 3.3), and `tameMetric_variational_formula`
  (Theorem 1.1, eq. (1.2)), as the paper's proofs select a dense sequence in $X$ and its
  convention $\mathrm{S}_\varepsilon(\varnothing, \rho) = 0, \log 0 = -\infty$ makes
  $\mathcal{T}(\varnothing) = \varnothing$ (witnessed by the `empty_*` counterexamples).
  `hilbertCube_variational_formula` (Theorem 5.2) and
  `exists_simultaneous_near_minimizer_hilbertCube` (Corollary 5.3) require no `[Nonempty X]`.
-/

public section

open Filter Set Topology PaperLib
open scoped ENNReal NNReal

namespace Papers.arxiv_2607_21376

/-! ### Tame Compatible Metrics and Hilbert-Cube Metrics -/

section MetricClasses

/-- A metric `m` on `X` belongs to the tame compatible class $\mathcal{T}(X)$ if its metric
topology coincides with the topology on `X` and `(X, m)` has tame growth of covering numbers. -/
def IsTameCompatibleMetric {X : Type*} [tX : TopologicalSpace X] (m : MetricSpace X) : Prop :=
  m.toUniformSpace.toTopologicalSpace = tX ∧
    @Metric.HasTameCoveringGrowth X m.toPseudoMetricSpace

/-- Definitional unfolding of `IsTameCompatibleMetric`. -/
theorem isTameCompatibleMetric_def {X : Type*} [tX : TopologicalSpace X] (m : MetricSpace X) :
    IsTameCompatibleMetric m =
      (m.toUniformSpace.toTopologicalSpace = tX ∧
        @Metric.HasTameCoveringGrowth X m.toPseudoMetricSpace) := by
  rfl

/-- Logical characterization of `IsTameCompatibleMetric`. -/
@[simp, grind =]
theorem isTameCompatibleMetric_iff {X : Type*} [tX : TopologicalSpace X] (m : MetricSpace X) :
    IsTameCompatibleMetric m ↔
      m.toUniformSpace.toTopologicalSpace = tX ∧
        @Metric.HasTameCoveringGrowth X m.toPseudoMetricSpace := by
  rfl

/-- A metric `m` on `X` belongs to the Hilbert-cube metric class $\mathcal{H}(X)$ if there exists
a point-separating sequence $f : \mathbb{N} \to C(X, [0, 1])$ such that
$d_m(x, y) = \sum_{n=0}^{\infty} 2^{-(n+1)} |f_n(x) - f_n(y)|$ for all $x, y \in X$. -/
def IsHilbertCubeMetric {X : Type*} [TopologicalSpace X] (m : MetricSpace X) : Prop :=
  ∃ f : ℕ → C(X, Set.Icc (0 : ℝ) 1),
    (∀ ⦃x y : X⦄, x ≠ y → ∃ n, f n x ≠ f n y) ∧
      ∀ x y : X, @dist X m.toDist x y = Metric.hilbertCubeInducedDist f x y

/-- Definitional unfolding of `IsHilbertCubeMetric`. -/
theorem isHilbertCubeMetric_def {X : Type*} [TopologicalSpace X] (m : MetricSpace X) :
    IsHilbertCubeMetric m =
      ∃ f : ℕ → C(X, Set.Icc (0 : ℝ) 1),
        (∀ ⦃x y : X⦄, x ≠ y → ∃ n, f n x ≠ f n y) ∧
          ∀ x y : X, @dist X m.toDist x y = Metric.hilbertCubeInducedDist f x y := by
  rfl

/-- Logical characterization of `IsHilbertCubeMetric`. -/
@[simp, grind =]
theorem isHilbertCubeMetric_iff {X : Type*} [TopologicalSpace X] (m : MetricSpace X) :
    IsHilbertCubeMetric m ↔
      ∃ f : ℕ → C(X, Set.Icc (0 : ℝ) 1),
        (∀ ⦃x y : X⦄, x ≠ y → ∃ n, f n x ≠ f n y) ∧
          ∀ x y : X, @dist X m.toDist x y = Metric.hilbertCubeInducedDist f x y := by
  rfl

/-- Every Hilbert-cube metric on a compact space `X` is compatible with the topology of `X`. -/
theorem IsHilbertCubeMetric.topology_eq {X : Type*} [tX : TopologicalSpace X] [CompactSpace X]
    {m : MetricSpace X} (hm : IsHilbertCubeMetric m) :
    m.toUniformSpace.toTopologicalSpace = tX := by
  obtain ⟨f, hf_sep, hf_dist⟩ := hm
  let m₀ := Metric.hilbertCubeInducedMetricSpace f hf_sep
  have htop₀ : m₀.toUniformSpace.toTopologicalSpace = tX :=
    Metric.hilbertCubeInducedMetricSpace_topology_eq f hf_sep
  have heq_unif : m.toUniformSpace = m₀.toUniformSpace := by
    refine UniformSpace.ext ?_
    ext U
    rw [@Metric.mem_uniformity_dist X m.toPseudoMetricSpace,
      @Metric.mem_uniformity_dist X m₀.toPseudoMetricSpace]
    simp only [hf_dist, Metric.hilbertCubeInducedMetricSpace_dist]
  exact (congrArg (@UniformSpace.toTopologicalSpace X) heq_unif).trans htop₀

/-- **Lemma 5.1 (first part)**: every Hilbert-cube metric on a compact nonempty space `X` has
tame growth of covering numbers. -/
theorem IsHilbertCubeMetric.hasTameCoveringGrowth {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [Nonempty X] {m : MetricSpace X} (hm : IsHilbertCubeMetric m) :
    @Metric.HasTameCoveringGrowth X m.toPseudoMetricSpace := by
  obtain ⟨f, hf_sep, hf_dist⟩ := hm
  exact @Metric.HasTameCoveringGrowth.of_dist_le X m.toPseudoMetricSpace
    (Metric.hilbertCubeInducedMetricSpace f hf_sep).toPseudoMetricSpace
    (fun x y ↦ (hf_dist x y).le)
    (Metric.hilbertCubeInducedMetricSpace_hasTameCoveringGrowth f hf_sep)

/-- Every Hilbert-cube metric on a compact nonempty space belongs to the tame compatible
metric class $\mathcal{T}(X)$. -/
theorem IsHilbertCubeMetric.isTameCompatibleMetric {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [Nonempty X] {m : MetricSpace X} (hm : IsHilbertCubeMetric m) :
    IsTameCompatibleMetric m :=
  ⟨hm.topology_eq, hm.hasTameCoveringGrowth⟩

/-- **Lemma 5.1 (second part)**: on a compact metrizable space `X`, for every compatible metric
`ρ` on `X` there exists a Hilbert-cube metric `τ` on `X` such that `τ ≤ ρ` pointwise. -/
theorem exists_isHilbertCubeMetric_le {X : Type*} [tX : TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace.MetrizableSpace X] (ρ : MetricSpace X)
    (hρ : ρ.toUniformSpace.toTopologicalSpace = tX) :
    ∃ τ : MetricSpace X,
      IsHilbertCubeMetric τ ∧
      τ.toUniformSpace.toTopologicalSpace = tX ∧
      ∀ x y : X, @dist X τ.toDist x y ≤ @dist X ρ.toDist x y := by
  rcases isEmpty_or_nonempty X with hemp | hne
  · let f : ℕ → C(X, Set.Icc (0 : ℝ) 1) :=
      fun _ ↦ ⟨fun x ↦ hemp.elim x, continuous_of_discreteTopology⟩
    have hf_sep : ∀ ⦃x y : X⦄, x ≠ y → ∃ n, f n x ≠ f n y := fun x ↦ hemp.elim x
    let τ := Metric.hilbertCubeInducedMetricSpace f hf_sep
    have hτ_hc : IsHilbertCubeMetric τ := ⟨f, hf_sep, fun _ _ ↦ rfl⟩
    exact ⟨τ, hτ_hc, hτ_hc.topology_eq, fun x ↦ hemp.elim x⟩
  · obtain ⟨f, hf_sep, hf_le⟩ := Metric.exists_hilbertCubeInducedMetricSpace_le ρ hρ
    let τ := Metric.hilbertCubeInducedMetricSpace f hf_sep
    have hτ_hc : IsHilbertCubeMetric τ := ⟨f, hf_sep, fun _ _ ↦ rfl⟩
    exact ⟨τ, hτ_hc, hτ_hc.topology_eq, hf_le⟩

/-- **Lemma 3.3 (Tame metric minorant)**: on a compact nonempty metrizable space `X`, every
compatible metric `ρ` admits a dominated compatible metric `τ` with tame growth of covering
numbers. -/
theorem exists_isTameCompatibleMetric_le {X : Type*} [tX : TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace.MetrizableSpace X] [Nonempty X] (ρ : MetricSpace X)
    (hρ : ρ.toUniformSpace.toTopologicalSpace = tX) :
    ∃ τ : MetricSpace X,
      IsTameCompatibleMetric τ ∧
      ∀ x y : X, @dist X τ.toDist x y ≤ @dist X ρ.toDist x y := by
  obtain ⟨τ, hτ_hc, _, hle⟩ := exists_isHilbertCubeMetric_le ρ hρ
  exact ⟨τ, hτ_hc.isTameCompatibleMetric, hle⟩

end MetricClasses

/-! ### Theorem 1.1, Corollary 4.1, and Theorem 5.2 -/

section MainTheorems

private lemma hasEmptySoficModels_of_isEmpty
    {Γ : Type*} [Group Γ] {X : Type*} [IsEmpty X] [MulAction Γ X]
    (S : Group.SoficApproxSeq Γ) (ρ : PseudoMetricSpace X) :
    HasEmptySoficModels S ρ := by
  refine ⟨{1}, 1, Finset.singleton_nonempty 1, zero_lt_one, ?_⟩
  filter_upwards [S.eventually_deg_pos] with i hdeg
  ext φ
  simp only [mem_empty_iff_false, iff_false]
  exact False.elim (IsEmpty.false (φ ⟨0, hdeg⟩))

private lemma le_of_forall_add_pos_le {x y : EReal} (hx : (0 : EReal) ≤ x) (hx_top : x ≠ ⊤)
    (h : ∀ κ : ℝ, 0 < κ → y ≤ x + (κ : EReal)) : y ≤ x := by
  have hx_bot : x ≠ ⊥ := fun hb ↦ by rw [hb] at hx; exact not_le_of_gt (EReal.bot_lt_zero) hx
  lift x to ℝ using ⟨hx_top, hx_bot⟩
  by_contra hlt
  push Not at hlt
  rcases eq_or_ne y ⊤ with rfl | hy_top
  · have h1 := h 1 zero_lt_one
    rw [← EReal.coe_add, top_le_iff] at h1
    exact EReal.coe_ne_top _ h1
  · have hy_bot : y ≠ ⊥ := fun hb ↦ by
      rw [hb] at hlt
      exact not_lt_of_ge bot_le hlt
    lift y to ℝ using ⟨hy_top, hy_bot⟩
    rw [EReal.coe_lt_coe_iff] at hlt
    set κ : ℝ := (y - x) / 2
    have hκ : 0 < κ := half_pos (sub_pos.mpr hlt)
    have hle := h κ hκ
    rw [← EReal.coe_add, EReal.coe_le_coe_iff] at hle
    dsimp [κ] at hle
    linarith

/-- **Theorem 1.1 (equation (1.1))**: for every countable discrete sofic group $\Gamma$ acting by
homeomorphisms on a compact metrizable space $X$, every sofic approximation sequence $\Sigma$, and
every $1 \le p < \infty$, the sofic $p$-metric mean dimension equals the sofic metric mean
dimension $\mathrm{mdim}_{\Sigma, \mathrm{M}, \infty}(X, \Gamma)$. -/
theorem soficMetricMeanDim_eq_top
    {Γ : Type*} [Group Γ] {X : Type*} [tX : TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace.MetrizableSpace X] [MulAction Γ X] [ContinuousConstSMul Γ X]
    (S : Group.SoficApproxSeq Γ) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    soficMetricMeanDim X S p hp = soficMetricMeanDim X S ⊤ le_top := by
  let m₀ : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  have hm₀ : m₀.toUniformSpace.toTopologicalSpace = tX := rfl
  have hρ₀ : IsDynamicallyGenerating Γ m₀.toPseudoMetricSpace :=
    isDynamicallyGenerating_of_compatible_metric Γ m₀ hm₀
  by_cases hempty : HasEmptySoficModels S m₀.toPseudoMetricSpace
  · rw [soficMetricMeanDim_eq_bot_of_hasEmptySoficModels S hρ₀ p hp hempty,
      soficMetricMeanDim_eq_bot_of_hasEmptySoficModels S hρ₀ ⊤ le_top hempty]
  have hnonneg : (0 : EReal) ≤ soficMetricMeanDim X S p hp :=
    zero_le_soficMetricMeanDim_of_not_hasEmptySoficModels S hρ₀ p hp hempty
  have hle_top : soficMetricMeanDim X S p hp ≤ soficMetricMeanDim X S ⊤ le_top :=
    soficMetricMeanDim_le_of_le X S hp le_top
  refine le_antisymm hle_top ?_
  rcases eq_or_ne (soficMetricMeanDim X S p hp) ⊤ with htop | hne_top
  · rw [htop]; exact le_top
  have hne : Nonempty X := by
    by_contra hemp
    rw [not_nonempty_iff] at hemp
    exact hempty (hasEmptySoficModels_of_isEmpty S m₀.toPseudoMetricSpace)
  refine le_of_forall_add_pos_le hnonneg hne_top fun κ hκ ↦ ?_
  have hlt_inf :
      ⨅ (ρ : MetricSpace X) (_ : ρ.toUniformSpace.toTopologicalSpace = tX),
        lowerSoficMetricMeanDim S ρ.toPseudoMetricSpace p hp <
        soficMetricMeanDim X S p hp + (κ : EReal) := by
    rw [← soficMetricMeanDim_eq_iInf_compatible_metric X S p hp]
    have hbot : soficMetricMeanDim X S p hp ≠ ⊥ := fun hb ↦ by
      rw [hb] at hnonneg; exact not_le_of_gt EReal.bot_lt_zero hnonneg
    lift soficMetricMeanDim X S p hp to ℝ using ⟨hne_top, hbot⟩ with d
    rw [← EReal.coe_add, EReal.coe_lt_coe_iff]
    linarith
  rw [iInf_lt_iff] at hlt_inf
  obtain ⟨ρ, hlt_ρ⟩ := hlt_inf
  rw [iInf_lt_iff] at hlt_ρ
  obtain ⟨hρ_top, hρ_lt⟩ := hlt_ρ
  obtain ⟨ρ', ⟨hρ'_top, hρ'_tame⟩, hρ'_le⟩ := exists_isTameCompatibleMetric_le ρ hρ_top
  have hρ'_dg : IsDynamicallyGenerating Γ ρ'.toPseudoMetricSpace :=
    isDynamicallyGenerating_of_compatible_metric Γ ρ' hρ'_top
  have hρ_dg : IsDynamicallyGenerating Γ ρ.toPseudoMetricSpace :=
    isDynamicallyGenerating_of_compatible_metric Γ ρ hρ_top
  calc
    soficMetricMeanDim X S ⊤ le_top
        ≤ lowerSoficMetricMeanDim S ρ'.toPseudoMetricSpace ⊤ le_top :=
          soficMetricMeanDim_le S hρ'_dg ⊤ le_top
    _ = lowerSoficMetricMeanDim S ρ'.toPseudoMetricSpace p hp :=
          (lowerSoficMetricMeanDim_eq_of_hasTameCoveringGrowth S ρ' hρ'_top hρ'_tame hp).2.symm
    _ ≤ lowerSoficMetricMeanDim S ρ.toPseudoMetricSpace p hp :=
          lowerSoficMetricMeanDim_le_of_dist_le S hρ'_dg hρ_dg hρ'_le p hp
    _ ≤ soficMetricMeanDim X S p hp + (κ : EReal) := hρ_lt.le

/-- **Corollary 4.1 (Answer to Hayes's question)**: for every countable discrete sofic group
$\Gamma$ acting by homeomorphisms on a compact metrizable space $X$, every sofic approximation
sequence $\Sigma$, and every $1 \le p \le \infty$,
$\mathrm{mdim}_{\Sigma, \mathrm{M}, p}(X, \Gamma) =
\mathrm{mdim}_{\Sigma, \mathrm{M}, \infty}(X, \Gamma)$. -/
theorem answer_hayes_question
    {Γ : Type*} [Group Γ] {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace.MetrizableSpace X] [MulAction Γ X] [ContinuousConstSMul Γ X]
    (S : Group.SoficApproxSeq Γ) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    soficMetricMeanDim X S p hp = soficMetricMeanDim X S ⊤ le_top :=
  soficMetricMeanDim_eq_top S hp

/-- **Theorem 1.1 (equation (1.2), Tame-metric variational formula)**: for every countable
discrete sofic group $\Gamma$ acting by homeomorphisms on a compact nonempty metrizable space $X$,
every sofic approximation sequence $\Sigma$, and every $1 \le q \le \infty$,
$D_\Sigma(X, \Gamma) = \inf_{\rho \in \mathcal{T}(X)}
\underline{\mathrm{mdim}}_{\Sigma, q}(X, \rho)$. -/
theorem tameMetric_variational_formula
    {Γ : Type*} [Group Γ] {X : Type*} [tX : TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace.MetrizableSpace X] [Nonempty X] [MulAction Γ X] [ContinuousConstSMul Γ X]
    (S : Group.SoficApproxSeq Γ) {q : ℝ≥0∞} (hq : 1 ≤ q) :
    soficMetricMeanDim X S ⊤ le_top =
      ⨅ (ρ : MetricSpace X) (_ : IsTameCompatibleMetric ρ),
        lowerSoficMetricMeanDim S ρ.toPseudoMetricSpace q hq := by
  have htame_eq :
      (⨅ (ρ : MetricSpace X) (_ : IsTameCompatibleMetric ρ),
        lowerSoficMetricMeanDim S ρ.toPseudoMetricSpace q hq) =
      ⨅ (ρ : MetricSpace X) (_ : IsTameCompatibleMetric ρ),
        lowerSoficMetricMeanDim S ρ.toPseudoMetricSpace ⊤ le_top := by
    refine iInf_congr fun ρ ↦ iInf_congr fun hρ ↦ ?_
    exact (lowerSoficMetricMeanDim_eq_of_hasTameCoveringGrowth S ρ hρ.1 hρ.2 hq).2
  rw [htame_eq]
  refine le_antisymm ?_ ?_
  · refine le_iInf₂ fun ρ hρ ↦ ?_
    exact soficMetricMeanDim_le S
      (isDynamicallyGenerating_of_compatible_metric Γ ρ hρ.1) ⊤ le_top
  · rw [soficMetricMeanDim_eq_iInf_compatible_metric X S ⊤ le_top]
    refine le_iInf₂ fun ρ hρ ↦ ?_
    obtain ⟨ρ', hρ'_tame, hρ'_le⟩ := exists_isTameCompatibleMetric_le ρ hρ
    have hρ'_dg := isDynamicallyGenerating_of_compatible_metric Γ ρ' hρ'_tame.1
    have hρ_dg := isDynamicallyGenerating_of_compatible_metric Γ ρ hρ
    exact (iInf₂_le ρ' hρ'_tame).trans
      (lowerSoficMetricMeanDim_le_of_dist_le S hρ'_dg hρ_dg hρ'_le ⊤ le_top)

/-- **Theorem 5.2 (Hilbert-cube variational formula)**: for every countable discrete sofic group
$\Gamma$ acting by homeomorphisms on a compact metrizable space $X$, every sofic approximation
sequence $\Sigma$, and every $1 \le q \le \infty$,
$D_\Sigma(X, \Gamma) = \inf_{\rho \in \mathcal{H}(X)}
\underline{\mathrm{mdim}}_{\Sigma, q}(X, \rho)$. -/
theorem hilbertCube_variational_formula
    {Γ : Type*} [Group Γ] {X : Type*} [tX : TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace.MetrizableSpace X] [MulAction Γ X] [ContinuousConstSMul Γ X]
    (S : Group.SoficApproxSeq Γ) {q : ℝ≥0∞} (hq : 1 ≤ q) :
    soficMetricMeanDim X S ⊤ le_top =
      ⨅ (ρ : MetricSpace X) (_ : IsHilbertCubeMetric ρ),
        lowerSoficMetricMeanDim S ρ.toPseudoMetricSpace q hq := by
  rcases isEmpty_or_nonempty X with hemp | hne
  · let m₀ : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
    have hm₀ : m₀.toUniformSpace.toTopologicalSpace = tX := rfl
    have hρ₀ : IsDynamicallyGenerating Γ m₀.toPseudoMetricSpace :=
      isDynamicallyGenerating_of_compatible_metric Γ m₀ hm₀
    have hbot_lhs : soficMetricMeanDim X S ⊤ le_top = ⊥ :=
      soficMetricMeanDim_eq_bot_of_hasEmptySoficModels S hρ₀ ⊤ le_top
        (hasEmptySoficModels_of_isEmpty S m₀.toPseudoMetricSpace)
    obtain ⟨τ, hτ_hc, _, _⟩ := exists_isHilbertCubeMetric_le m₀ hm₀
    have hbot_rhs :
        (⨅ (ρ : MetricSpace X) (_ : IsHilbertCubeMetric ρ),
          lowerSoficMetricMeanDim S ρ.toPseudoMetricSpace q hq) = ⊥ :=
      le_antisymm ((iInf₂_le τ hτ_hc).trans_eq
        (lowerSoficMetricMeanDim_eq_bot_of_hasEmptySoficModels S τ.toPseudoMetricSpace q hq
          (hasEmptySoficModels_of_isEmpty S τ.toPseudoMetricSpace))) bot_le
    rw [hbot_lhs, hbot_rhs]
  · have hhc_eq :
        (⨅ (ρ : MetricSpace X) (_ : IsHilbertCubeMetric ρ),
          lowerSoficMetricMeanDim S ρ.toPseudoMetricSpace q hq) =
        ⨅ (ρ : MetricSpace X) (_ : IsHilbertCubeMetric ρ),
          lowerSoficMetricMeanDim S ρ.toPseudoMetricSpace ⊤ le_top := by
      refine iInf_congr fun ρ ↦ iInf_congr fun hρ ↦ ?_
      exact (lowerSoficMetricMeanDim_eq_of_hasTameCoveringGrowth S ρ
        hρ.topology_eq hρ.hasTameCoveringGrowth hq).2
    rw [hhc_eq]
    refine le_antisymm ?_ ?_
    · refine le_iInf₂ fun ρ hρ ↦ ?_
      exact soficMetricMeanDim_le S
        (isDynamicallyGenerating_of_compatible_metric Γ ρ hρ.topology_eq) ⊤ le_top
    · rw [soficMetricMeanDim_eq_iInf_compatible_metric X S ⊤ le_top]
      refine le_iInf₂ fun ρ hρ ↦ ?_
      obtain ⟨τ, hτ_hc, hτ_top, hτ_le⟩ := exists_isHilbertCubeMetric_le ρ hρ
      have hτ_dg := isDynamicallyGenerating_of_compatible_metric Γ τ hτ_top
      have hρ_dg := isDynamicallyGenerating_of_compatible_metric Γ ρ hρ
      exact (iInf₂_le τ hτ_hc).trans
        (lowerSoficMetricMeanDim_le_of_dist_le S hτ_dg hρ_dg hτ_le ⊤ le_top)

/-- **Corollary 5.3 (Part 1, Simultaneous near-minimizers in $\mathcal{H}(X)$)**: when
$D_\Sigma(X, \Gamma) \in [0, +\infty)$, for every $\kappa > 0$ there exists a single metric
$\rho_\kappa \in \mathcal{H}(X)$ such that simultaneously for every $1 \le q \le \infty$,
$D_\Sigma(X, \Gamma) \le \underline{\mathrm{mdim}}_{\Sigma, q}(X, \rho_\kappa) <
D_\Sigma(X, \Gamma) + \kappa$. -/
theorem exists_simultaneous_near_minimizer_hilbertCube
    {Γ : Type*} [Group Γ] {X : Type*} [tX : TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace.MetrizableSpace X] [MulAction Γ X] [ContinuousConstSMul Γ X]
    (S : Group.SoficApproxSeq Γ)
    (hbot : soficMetricMeanDim X S ⊤ le_top ≠ ⊥)
    (htop : soficMetricMeanDim X S ⊤ le_top ≠ ⊤)
    {κ : ℝ} (hκ : 0 < κ) :
    ∃ ρ : MetricSpace X, IsHilbertCubeMetric ρ ∧
      ∀ (q : ℝ≥0∞) (hq : 1 ≤ q),
        soficMetricMeanDim X S ⊤ le_top ≤ lowerSoficMetricMeanDim S ρ.toPseudoMetricSpace q hq ∧
        lowerSoficMetricMeanDim S ρ.toPseudoMetricSpace q hq <
          soficMetricMeanDim X S ⊤ le_top + (κ : EReal) := by
  have : Nonempty X := by
    by_contra hemp
    rw [not_nonempty_iff] at hemp
    let m₀ : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
    have hρ₀ : IsDynamicallyGenerating Γ m₀.toPseudoMetricSpace :=
      isDynamicallyGenerating_of_compatible_metric Γ m₀ rfl
    exact hbot (soficMetricMeanDim_eq_bot_of_hasEmptySoficModels S hρ₀ ⊤ le_top
      (hasEmptySoficModels_of_isEmpty S m₀.toPseudoMetricSpace))
  have hlt :
      ⨅ (ρ : MetricSpace X) (_ : IsHilbertCubeMetric ρ),
        lowerSoficMetricMeanDim S ρ.toPseudoMetricSpace ⊤ le_top <
        soficMetricMeanDim X S ⊤ le_top + (κ : EReal) := by
    rw [← hilbertCube_variational_formula S le_top]
    lift soficMetricMeanDim X S ⊤ le_top to ℝ using ⟨htop, hbot⟩ with d
    rw [← EReal.coe_add, EReal.coe_lt_coe_iff]
    linarith
  rw [iInf_lt_iff] at hlt
  obtain ⟨ρ, hlt_ρ⟩ := hlt
  rw [iInf_lt_iff] at hlt_ρ
  obtain ⟨hρ_hc, hρ_lt⟩ := hlt_ρ
  refine ⟨ρ, hρ_hc, fun q hq ↦ ?_⟩
  have hq_eq :
      lowerSoficMetricMeanDim S ρ.toPseudoMetricSpace q hq =
        lowerSoficMetricMeanDim S ρ.toPseudoMetricSpace ⊤ le_top :=
    (lowerSoficMetricMeanDim_eq_of_hasTameCoveringGrowth S ρ
      hρ_hc.topology_eq hρ_hc.hasTameCoveringGrowth hq).2
  rw [hq_eq]
  exact ⟨soficMetricMeanDim_le S
    (isDynamicallyGenerating_of_compatible_metric Γ ρ hρ_hc.topology_eq) ⊤ le_top, hρ_lt⟩

/-- **Corollary 5.3 (Part 2, Simultaneous $-\infty$ realization in $\mathcal{H}(X)$)**: when
$D_\Sigma(X, \Gamma) = -\infty$, there exists $\rho_* \in \mathcal{H}(X)$ such that
$\underline{\mathrm{mdim}}_{\Sigma, q}(X, \rho_*) = -\infty$ for every $1 \le q \le \infty$. -/
theorem exists_simultaneous_bot_hilbertCube
    {Γ : Type*} [Group Γ] {X : Type*} [tX : TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace.MetrizableSpace X] [MulAction Γ X] [ContinuousConstSMul Γ X]
    (S : Group.SoficApproxSeq Γ)
    (hbot : soficMetricMeanDim X S ⊤ le_top = ⊥) :
    ∃ ρ : MetricSpace X, IsHilbertCubeMetric ρ ∧
      ∀ (q : ℝ≥0∞) (hq : 1 ≤ q),
        lowerSoficMetricMeanDim S ρ.toPseudoMetricSpace q hq = ⊥ := by
  let m₀ : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  have hm₀ : m₀.toUniformSpace.toTopologicalSpace = tX := rfl
  obtain ⟨ρ, hρ_hc, hρ_top, _⟩ := exists_isHilbertCubeMetric_le m₀ hm₀
  have hρ_dg : IsDynamicallyGenerating Γ ρ.toPseudoMetricSpace :=
    isDynamicallyGenerating_of_compatible_metric Γ ρ hρ_top
  have hempty : HasEmptySoficModels S ρ.toPseudoMetricSpace := by
    by_contra hne
    have hnonneg := zero_le_soficMetricMeanDim_of_not_hasEmptySoficModels S hρ_dg ⊤ le_top hne
    rw [hbot] at hnonneg
    exact not_le_of_gt EReal.bot_lt_zero hnonneg
  exact ⟨ρ, hρ_hc, fun q hq ↦
    lowerSoficMetricMeanDim_eq_bot_of_hasEmptySoficModels S ρ.toPseudoMetricSpace q hq hempty⟩

/-- Empty-space counterexample to unguarded Lemma 5.1 (first part): `Empty` admits a compatible
Hilbert-cube metric `m` that does not satisfy `Metric.HasTameCoveringGrowth` (under the paper's
convention $\mathrm{S}_\varepsilon(\varnothing, \rho) = 0$ and $\log 0 = -\infty$). -/
theorem empty_hilbertCube_not_hasTameCoveringGrowth :
    ∃ m : MetricSpace Empty,
      IsHilbertCubeMetric m ∧
      m.toUniformSpace.toTopologicalSpace = (inferInstance : TopologicalSpace Empty) ∧
      ¬ @Metric.HasTameCoveringGrowth Empty m.toPseudoMetricSpace := by
  let m₀ : MetricSpace Empty := TopologicalSpace.metrizableSpaceMetric Empty
  obtain ⟨m, hm_hc, hm_top, _⟩ := exists_isHilbertCubeMetric_le m₀ rfl
  exact ⟨m, hm_hc, hm_top, fun h ↦ not_nonempty_empty h.nonempty⟩

/-- Empty-space counterexample to unguarded Lemma 3.3: `Empty` is compact metrizable yet admits no
tame compatible metric (`IsTameCompatibleMetric`), so $\mathcal{T}(\varnothing) = \varnothing$. -/
theorem empty_not_exists_isTameCompatibleMetric :
    ¬ ∃ m : MetricSpace Empty, IsTameCompatibleMetric m := by
  rintro ⟨m, -, htame⟩
  exact not_nonempty_empty htame.nonempty

/-- Empty-space counterexample to unguarded Theorem 1.1 (equation (1.2)): for `Empty` with
`Multiplicative ℤ` acting trivially and `Group.intSoficApproxSeq`, `soficMetricMeanDim` equals
`⊥`, whereas the infimum over $\mathcal{T}(\varnothing) = \varnothing$ equals `⊤`. -/
theorem empty_soficMetricMeanDim_ne_tameMetric_iInf
    {q : ℝ≥0∞} (hq : 1 ≤ q) :
    let _ : MulAction (Multiplicative ℤ) Empty :=
      { smul := fun _ x ↦ x, one_smul := fun _ ↦ rfl, mul_smul := fun _ _ _ ↦ rfl }
    let _ : ContinuousConstSMul (Multiplicative ℤ) Empty :=
      ⟨fun _ ↦ continuous_of_discreteTopology⟩
    soficMetricMeanDim Empty Group.intSoficApproxSeq ⊤ le_top ≠
      ⨅ (ρ : MetricSpace Empty) (_ : IsTameCompatibleMetric ρ),
        lowerSoficMetricMeanDim Group.intSoficApproxSeq ρ.toPseudoMetricSpace q hq := by
  dsimp only
  let _ : MulAction (Multiplicative ℤ) Empty :=
    { smul := fun _ x ↦ x, one_smul := fun _ ↦ rfl, mul_smul := fun _ _ _ ↦ rfl }
  let _ : ContinuousConstSMul (Multiplicative ℤ) Empty :=
    ⟨fun _ ↦ continuous_of_discreteTopology⟩
  let m₀ : MetricSpace Empty := TopologicalSpace.metrizableSpaceMetric Empty
  have hρ₀ : IsDynamicallyGenerating (Multiplicative ℤ) m₀.toPseudoMetricSpace :=
    isDynamicallyGenerating_of_compatible_metric (Multiplicative ℤ) m₀ rfl
  have hlhs : soficMetricMeanDim Empty Group.intSoficApproxSeq ⊤ le_top = ⊥ :=
    soficMetricMeanDim_eq_bot_of_hasEmptySoficModels Group.intSoficApproxSeq hρ₀ ⊤ le_top
      (hasEmptySoficModels_of_isEmpty Group.intSoficApproxSeq m₀.toPseudoMetricSpace)
  have hrhs :
      (⨅ (ρ : MetricSpace Empty) (_ : IsTameCompatibleMetric ρ),
        lowerSoficMetricMeanDim Group.intSoficApproxSeq ρ.toPseudoMetricSpace q hq) = ⊤ := by
    refine le_antisymm le_top (le_iInf₂ fun ρ hρ ↦ ?_)
    exact False.elim (empty_not_exists_isTameCompatibleMetric ⟨ρ, hρ⟩)
  exact ne_of_eq_of_ne hlhs (ne_of_ne_of_eq bot_ne_top hrhs.symm)

end MainTheorems

/-! ### Example 5.4: Concrete Hilbert-Cube Metric on a Full Shift -/

section FullShiftExample

/-- Left shift action of `Γ` on the full shift `Γ → Set.Icc (0 : ℝ) 1` given by
`(s • x) g = x (s⁻¹ * g)`. -/
@[instance_reducible]
def fullShiftMulAction (Γ : Type*) [Group Γ] : MulAction Γ (Γ → Set.Icc (0 : ℝ) 1) where
  smul s x g := x (s⁻¹ * g)
  one_smul x := by
    funext g
    change x (1⁻¹ * g) = x g
    rw [inv_one, one_mul]
  mul_smul s t x := by
    funext g
    change x ((s * t)⁻¹ * g) = x (t⁻¹ * (s⁻¹ * g))
    rw [mul_inv_rev, mul_assoc]

/-- Continuity of left shift by each group element on `Γ → Set.Icc (0 : ℝ) 1`. -/
lemma continuousConstSMul_fullShift (Γ : Type*) [Group Γ] :
    @ContinuousConstSMul Γ (Γ → Set.Icc (0 : ℝ) 1) _ (fullShiftMulAction Γ).toSMul := by
  let : MulAction Γ (Γ → Set.Icc (0 : ℝ) 1) := fullShiftMulAction Γ
  exact ⟨fun s ↦ continuous_pi fun g ↦ continuous_apply (s⁻¹ * g)⟩

/-- Coordinate projection `x ↦ x (e n)` on `Γ → Set.Icc (0 : ℝ) 1` as a continuous map. -/
def fullShiftCoordMap {Γ : Type*} (e : ℕ → Γ) (n : ℕ) :
    C(Γ → Set.Icc (0 : ℝ) 1, Set.Icc (0 : ℝ) 1) :=
  ⟨fun x ↦ x (e n), continuous_apply (e n)⟩

/-- Point separation of `fullShiftCoordMap e` when `e : ℕ → Γ` is surjective. -/
lemma fullShiftCoordMap_separates {Γ : Type*} {e : ℕ → Γ} (he : Function.Surjective e)
    ⦃x y : Γ → Set.Icc (0 : ℝ) 1⦄ (hxy : x ≠ y) :
    ∃ n : ℕ, fullShiftCoordMap e n x ≠ fullShiftCoordMap e n y := by
  obtain ⟨g, hg⟩ := Function.ne_iff.mp hxy
  obtain ⟨n, rfl⟩ := he g
  exact ⟨n, hg⟩

/-- **Example 5.4**: the explicit Hilbert-cube metric
$\rho_{\mathrm{sh}}(x, y) = \sum_{n=0}^{\infty} 2^{-(n+1)} |x(g_n) - y(g_n)|$ on the full shift
$X = [0, 1]^\Gamma$ associated with a surjective enumeration $e : \mathbb{N} \to \Gamma$. -/
@[instance_reducible]
noncomputable def fullShiftHilbertCubeMetricSpace {Γ : Type*} (e : ℕ → Γ)
    (he : Function.Surjective e) : MetricSpace (Γ → Set.Icc (0 : ℝ) 1) :=
  Metric.hilbertCubeInducedMetricSpace (fullShiftCoordMap e) (fullShiftCoordMap_separates he)

/-- `fullShiftHilbertCubeMetricSpace e he` belongs to $\mathcal{H}([0, 1]^\Gamma)$. -/
theorem fullShiftHilbertCubeMetricSpace_isHilbertCubeMetric {Γ : Type*} (e : ℕ → Γ)
    (he : Function.Surjective e) :
    IsHilbertCubeMetric (fullShiftHilbertCubeMetricSpace e he) :=
  ⟨fullShiftCoordMap e, fullShiftCoordMap_separates he, fun _ _ ↦ rfl⟩

/-- `fullShiftHilbertCubeMetricSpace e he` generates the product topology on $[0, 1]^\Gamma$. -/
theorem fullShiftHilbertCubeMetricSpace_topology_eq {Γ : Type*} (e : ℕ → Γ)
    (he : Function.Surjective e) :
    (fullShiftHilbertCubeMetricSpace e he).toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace (Γ → Set.Icc (0 : ℝ) 1)) :=
  (fullShiftHilbertCubeMetricSpace_isHilbertCubeMetric e he).topology_eq

/-- `fullShiftHilbertCubeMetricSpace e he` has tame growth of covering numbers on
$[0, 1]^\Gamma$. -/
theorem fullShiftHilbertCubeMetricSpace_hasTameCoveringGrowth {Γ : Type*} (e : ℕ → Γ)
    (he : Function.Surjective e) :
    @Metric.HasTameCoveringGrowth (Γ → Set.Icc (0 : ℝ) 1)
      (fullShiftHilbertCubeMetricSpace e he).toPseudoMetricSpace :=
  (fullShiftHilbertCubeMetricSpace_isHilbertCubeMetric e he).hasTameCoveringGrowth

/-- **Example 5.4 (Fixed-metric equivalence on the full shift)**: for any countable group $\Gamma$
with enumeration $e : \mathbb{N} \to \Gamma$, any sofic approximation sequence $\Sigma$, and every
$1 \le p \le \infty$, the lower and upper sofic $p$-metric mean dimensions of the left shift
action on $[0, 1]^\Gamma$ with respect to $\rho_{\mathrm{sh}}$ agree across all exponents. -/
theorem fullShift_soficMetricMeanDim_eq {Γ : Type*} [Group Γ] (e : ℕ → Γ)
    (he : Function.Surjective e) (S : Group.SoficApproxSeq Γ) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    let _ : MulAction Γ (Γ → Set.Icc (0 : ℝ) 1) := fullShiftMulAction Γ
    let m := fullShiftHilbertCubeMetricSpace e he
    (lowerSoficMetricMeanDim S m.toPseudoMetricSpace 1 le_rfl =
        lowerSoficMetricMeanDim S m.toPseudoMetricSpace p hp ∧
      lowerSoficMetricMeanDim S m.toPseudoMetricSpace p hp =
        lowerSoficMetricMeanDim S m.toPseudoMetricSpace ⊤ le_top) ∧
    (upperSoficMetricMeanDim S m.toPseudoMetricSpace 1 le_rfl =
        upperSoficMetricMeanDim S m.toPseudoMetricSpace p hp ∧
      upperSoficMetricMeanDim S m.toPseudoMetricSpace p hp =
        upperSoficMetricMeanDim S m.toPseudoMetricSpace ⊤ le_top) := by
  let _ : MulAction Γ (Γ → Set.Icc (0 : ℝ) 1) := fullShiftMulAction Γ
  let m := fullShiftHilbertCubeMetricSpace e he
  have hm_top := fullShiftHilbertCubeMetricSpace_topology_eq e he
  have hm_tame := fullShiftHilbertCubeMetricSpace_hasTameCoveringGrowth e he
  exact ⟨lowerSoficMetricMeanDim_eq_of_hasTameCoveringGrowth S m hm_top hm_tame hp,
    upperSoficMetricMeanDim_eq_of_hasTameCoveringGrowth S m hm_top hm_tame hp⟩

end FullShiftExample

end Papers.arxiv_2607_21376
