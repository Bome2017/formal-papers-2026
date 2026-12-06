module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xianqiang Li and Zhuowei Liu, "Equivalence of Sofic p-Metric Mean Dimensions and a Tame-Metric
Variational Formula", arXiv:2607.21376v1 (2026-07-23), https://arxiv.org/abs/2607.21376v1.
Original paper copyright (c) 2026 Xianqiang Li and Zhuowei Liu, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.GroupTheory.Sofic.ApproxSeq
public import PaperLib.Topology.Metrizable.Submetrizable
public import PaperLib.Topology.MetricSpace.TameMetric.ProductSpanning
public import PaperLib.Topology.MetricSpace.TameMetric.Spanning
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Algebra.ConstMulAction

/-!
# Core Definitions for Sofic $p$-Metric Mean Dimension

This module defines the extended logarithm of internal open spanning numbers
(`logOpenSpanNumber`), sofic microstate spaces (`soficMicrostateSet`), dynamically generating
continuous pseudometrics (`IsDynamicallyGenerating`), scale-dependent sofic $p$-entropy
(`soficScaleEntropy`), lower and upper fixed-metric sofic $p$-metric mean dimensions
(`lowerSoficMetricMeanDim`, `upperSoficMetricMeanDim`), and the invariant sofic $p$-metric
mean dimension (`soficMetricMeanDim`), together with their basic monotonicity and evaluation API.

## Main declarations

- `Papers.arxiv_2607_21376.logOpenSpanNumber`: extended logarithm of `Metric.openSpanNumber` in
  `EReal` (`⊥` at `0`, `⊤` at `⊤`, `Real.log n` at finite `n ≥ 1`).
- `Papers.arxiv_2607_21376.soficMicrostateSet`: finite-window $\ell^2$-approximate equivariant
  maps $\mathrm{Map}(\rho, F, \delta, \sigma) \subseteq X^d$.
- `Papers.arxiv_2607_21376.IsDynamicallyGenerating`: dynamically generating continuous
  pseudometric predicate on a topological space with a group action.
- `Papers.arxiv_2607_21376.soficScaleEntropy`: scale-dependent sofic $p$-entropy
  $h_{\Sigma, p}(\varepsilon, \rho) \in \mathrm{EReal}$.
- `Papers.arxiv_2607_21376.lowerSoficMetricMeanDim`,
  `Papers.arxiv_2607_21376.upperSoficMetricMeanDim`,
  `Papers.arxiv_2607_21376.soficMetricMeanDim`: lower, upper, and invariant sofic $p$-metric
  mean dimensions.

## Source correspondence

Corresponds to `main.tex` (Section 2, Definitions 2.1--2.5).

## Formalization Notes

None.
-/

public section

open Filter Set Topology PaperLib
open scoped ENNReal NNReal

namespace Papers.arxiv_2607_21376

/-! ### Extended Logarithm of Open Spanning Numbers -/

section LogSpan

variable {X : Type*} [PseudoMetricSpace X]

/-- Extended logarithm of the internal open `ε`-spanning number of `s`: returns `⊥` when
`Metric.openSpanNumber ε s = 0` (`s = ∅` for `ε > 0`), `⊤` when `Metric.openSpanNumber ε s = ⊤`,
and `(Real.log (Metric.openSpanNumber ε s).toNat : EReal)` otherwise. -/
noncomputable def logOpenSpanNumber (ε : ℝ) (s : Set X) : EReal :=
  let n := Metric.openSpanNumber ε s
  if n = 0 then ⊥
  else if n = ⊤ then ⊤
  else (Real.log (n.toNat : ℝ) : EReal)

/-- Definitional unfolding of `logOpenSpanNumber`. -/
theorem logOpenSpanNumber_def (ε : ℝ) (s : Set X) :
    logOpenSpanNumber ε s =
      let n := Metric.openSpanNumber ε s
      if n = 0 then ⊥
      else if n = ⊤ then ⊤
      else (Real.log (n.toNat : ℝ) : EReal) := by
  rfl

/-- `logOpenSpanNumber` of the empty set is `⊥` (`-∞`). -/
@[simp, grind =]
theorem logOpenSpanNumber_empty (ε : ℝ) : logOpenSpanNumber ε (∅ : Set X) = ⊥ := by
  simp [logOpenSpanNumber_def]

/-- When `0 < ε`, `logOpenSpanNumber ε s = ⊥` if and only if `s = ∅`. -/
theorem logOpenSpanNumber_eq_bot_iff {ε : ℝ} {s : Set X} (hε : 0 < ε) :
    logOpenSpanNumber ε s = ⊥ ↔ s = ∅ := by
  rw [logOpenSpanNumber_def]
  dsimp only
  by_cases h0 : Metric.openSpanNumber ε s = 0
  · rw [ite_eq_left h0]
    exact ⟨fun _ ↦ (Metric.openSpanNumber_eq_zero_iff hε).mp h0, fun _ ↦ rfl⟩
  · rw [ite_eq_right h0]
    have hs_ne : s ≠ ∅ := fun hs ↦ h0 (hs ▸ Metric.openSpanNumber_empty ε)
    by_cases htop : Metric.openSpanNumber ε s = ⊤
    · rw [ite_eq_left htop]
      exact ⟨fun h ↦ False.elim (top_ne_bot h), fun hs ↦ False.elim (hs_ne hs)⟩
    · rw [ite_eq_right htop]
      exact ⟨fun h ↦ False.elim (EReal.coe_ne_bot _ h), fun hs ↦ False.elim (hs_ne hs)⟩

/-- For `0 < ε` and nonempty `s`, `0 ≤ logOpenSpanNumber ε s`. -/
theorem zero_le_logOpenSpanNumber {ε : ℝ} {s : Set X} (hs : s.Nonempty) (hε : 0 < ε) :
    (0 : EReal) ≤ logOpenSpanNumber ε s := by
  have hge1 : (1 : ℕ∞) ≤ Metric.openSpanNumber ε s := Metric.one_le_openSpanNumber hs hε
  have hne0 : Metric.openSpanNumber ε s ≠ 0 := (zero_lt_one.trans_le hge1).ne'
  rw [logOpenSpanNumber_def]
  dsimp only
  rw [ite_eq_right hne0]
  by_cases htop : Metric.openSpanNumber ε s = ⊤
  · rw [ite_eq_left htop]
    exact le_top
  · rw [ite_eq_right htop, ← EReal.coe_zero, EReal.coe_le_coe_iff]
    have hpos : 1 ≤ (Metric.openSpanNumber ε s).toNat := by
      have := ENat.toNat_le_toNat hge1 htop
      simpa using this
    exact Real.log_nonneg (by exact_mod_cast hpos)

/-- When `Metric.openSpanNumber ε s` is finite and nonzero, `logOpenSpanNumber ε s` equals
`(Real.log (Metric.openSpanNumber ε s).toNat : EReal)`. -/
theorem logOpenSpanNumber_eq_coe_toNat {ε : ℝ} {s : Set X}
    (hne0 : Metric.openSpanNumber ε s ≠ 0) (hnetop : Metric.openSpanNumber ε s ≠ ⊤) :
    logOpenSpanNumber ε s = (Real.log ((Metric.openSpanNumber ε s).toNat : ℝ) : EReal) := by
  rw [logOpenSpanNumber_def]
  dsimp only
  rw [ite_eq_right hne0, ite_eq_right hnetop]

/-- Monotonicity of `logOpenSpanNumber` with respect to `Metric.openSpanNumber`. -/
theorem logOpenSpanNumber_le_of_openSpanNumber_le {Y : Type*} [PseudoMetricSpace Y]
    {ε₁ ε₂ : ℝ} {s₁ : Set X} {s₂ : Set Y}
    (hle : @Metric.openSpanNumber X _ ε₁ s₁ ≤ @Metric.openSpanNumber Y _ ε₂ s₂) :
    @logOpenSpanNumber X _ ε₁ s₁ ≤ @logOpenSpanNumber Y _ ε₂ s₂ := by
  rw [@logOpenSpanNumber_def X _ ε₁ s₁, @logOpenSpanNumber_def Y _ ε₂ s₂]
  dsimp only
  by_cases h1_0 : @Metric.openSpanNumber X _ ε₁ s₁ = 0
  · rw [ite_eq_left h1_0]
    exact bot_le
  · rw [ite_eq_right h1_0]
    have h2_0 : @Metric.openSpanNumber Y _ ε₂ s₂ ≠ 0 := by
      intro h2
      rw [h2, nonpos_iff_eq_zero] at hle
      exact h1_0 hle
    rw [ite_eq_right h2_0]
    by_cases h2_top : @Metric.openSpanNumber Y _ ε₂ s₂ = ⊤
    · rw [ite_eq_left h2_top]
      exact le_top
    · rw [ite_eq_right h2_top]
      have h1_top : @Metric.openSpanNumber X _ ε₁ s₁ ≠ ⊤ :=
        ne_top_of_le_ne_top h2_top hle
      rw [ite_eq_right h1_top, EReal.coe_le_coe_iff]
      have h1_pos : 0 < (@Metric.openSpanNumber X _ ε₁ s₁).toNat :=
        ENat.toNat_pos h1_0 h1_top
      have hnat_le : (@Metric.openSpanNumber X _ ε₁ s₁).toNat ≤
          (@Metric.openSpanNumber Y _ ε₂ s₂).toNat :=
        ENat.toNat_le_toNat hle h2_top
      exact Real.log_le_log (by exact_mod_cast h1_pos) (by exact_mod_cast hnat_le)

/-- Increasing the radius does not increase `logOpenSpanNumber`. -/
theorem logOpenSpanNumber_anti_radius {s : Set X} {ε₁ ε₂ : ℝ} (h : ε₁ ≤ ε₂) :
    logOpenSpanNumber ε₂ s ≤ logOpenSpanNumber ε₁ s :=
  logOpenSpanNumber_le_of_openSpanNumber_le (Metric.openSpanNumber_anti_radius h)

/-- Subset inclusion with radius doubling for `logOpenSpanNumber`. -/
theorem logOpenSpanNumber_subset_two_mul_le {A B : Set X} (hAB : A ⊆ B) (ε : ℝ) :
    logOpenSpanNumber (2 * ε) A ≤ logOpenSpanNumber ε B :=
  logOpenSpanNumber_le_of_openSpanNumber_le (Metric.openSpanNumber_subset_two_mul_le hAB ε)

/-- Pointwise pseudometric domination `d₀ ≤ d₁` implies `logOpenSpanNumber` monotonicity. -/
theorem logOpenSpanNumber_le_of_dist_le {Y : Type*} (d₀ d₁ : PseudoMetricSpace Y)
    (hd : ∀ x y : Y, @dist Y d₀.toDist x y ≤ @dist Y d₁.toDist x y)
    {ε : ℝ} {A : Set Y} :
    @logOpenSpanNumber Y d₀ ε A ≤ @logOpenSpanNumber Y d₁ ε A :=
  @logOpenSpanNumber_le_of_openSpanNumber_le Y d₀ Y d₁ ε ε A A
    (Metric.openSpanNumber_le_of_dist_le d₀ d₁ hd)

/-- Combined subset inclusion `A ⊆ B` and pseudometric domination `d₀ ≤ d₁` for
`logOpenSpanNumber`. -/
theorem logOpenSpanNumber_two_mul_le_of_subset_of_dist_le {Y : Type*}
    (d₀ d₁ : PseudoMetricSpace Y)
    (hd : ∀ x y : Y, @dist Y d₀.toDist x y ≤ @dist Y d₁.toDist x y)
    {A B : Set Y} (hAB : A ⊆ B) (ε : ℝ) :
    @logOpenSpanNumber Y d₀ (2 * ε) A ≤ @logOpenSpanNumber Y d₁ ε B :=
  @logOpenSpanNumber_le_of_openSpanNumber_le Y d₀ Y d₁ (2 * ε) ε A B
    (Metric.openSpanNumber_two_mul_le_of_subset_of_dist_le d₀ d₁ hd hAB ε)

end LogSpan

/-! ### Sofic Microstate Sets and Dynamically Generating Pseudometrics -/

section Microstates

/-- The set $\mathrm{Map}(\rho, F, \delta, \sigma)$ of maps $\varphi : \mathrm{Fin}\ d \to X$
satisfying $\rho_2(\varphi \circ \sigma(s), s \cdot \varphi) < \delta$ for every $s \in F$. -/
def soficMicrostateSet {Γ : Type*} [Monoid Γ] {X : Type*} [MulAction Γ X]
    (ρ : PseudoMetricSpace X) (F : Finset Γ) (δ : ℝ) {d : ℕ}
    (σ : Γ → Equiv.Perm (Fin d)) : Set (Fin d → X) :=
  {φ : Fin d → X | ∀ s ∈ F, @Metric.lpAvgDist X ρ d 2 (φ ∘ σ s) (fun v ↦ s • φ v) < δ}

/-- Definitional unfolding of `soficMicrostateSet`. -/
theorem soficMicrostateSet_def {Γ : Type*} [Monoid Γ] {X : Type*} [MulAction Γ X]
    (ρ : PseudoMetricSpace X) (F : Finset Γ) (δ : ℝ) {d : ℕ}
    (σ : Γ → Equiv.Perm (Fin d)) :
    soficMicrostateSet ρ F δ σ =
      {φ : Fin d → X | ∀ s ∈ F, @Metric.lpAvgDist X ρ d 2 (φ ∘ σ s) (fun v ↦ s • φ v) < δ} := by
  rfl

/-- Membership characterization for `soficMicrostateSet`. -/
@[simp, grind =]
theorem mem_soficMicrostateSet_iff {Γ : Type*} [Monoid Γ] {X : Type*} [MulAction Γ X]
    {ρ : PseudoMetricSpace X} {F : Finset Γ} {δ : ℝ} {d : ℕ}
    {σ : Γ → Equiv.Perm (Fin d)} {φ : Fin d → X} :
    φ ∈ soficMicrostateSet ρ F δ σ ↔
      ∀ s ∈ F, @Metric.lpAvgDist X ρ d 2 (φ ∘ σ s) (fun v ↦ s • φ v) < δ := by
  rfl

/-- Enlarging `F₁ ⊆ F₂` shrinks `soficMicrostateSet`. -/
theorem soficMicrostateSet_anti_finset {Γ : Type*} [Monoid Γ] {X : Type*} [MulAction Γ X]
    (ρ : PseudoMetricSpace X) {F₁ F₂ : Finset Γ} (hF : F₁ ⊆ F₂) (δ : ℝ) {d : ℕ}
    (σ : Γ → Equiv.Perm (Fin d)) :
    soficMicrostateSet ρ F₂ δ σ ⊆ soficMicrostateSet ρ F₁ δ σ :=
  fun _ hφ s hs ↦ hφ s (hF hs)

/-- Increasing `δ₁ ≤ δ₂` enlarges `soficMicrostateSet`. -/
theorem soficMicrostateSet_mono_delta {Γ : Type*} [Monoid Γ] {X : Type*} [MulAction Γ X]
    (ρ : PseudoMetricSpace X) (F : Finset Γ) {δ₁ δ₂ : ℝ} (hδ : δ₁ ≤ δ₂) {d : ℕ}
    (σ : Γ → Equiv.Perm (Fin d)) :
    soficMicrostateSet ρ F δ₁ σ ⊆ soficMicrostateSet ρ F δ₂ σ :=
  fun _ hφ s hs ↦ (hφ s hs).trans_le hδ

/-- Pointwise domination `ρ₀ ≤ ρ₁` enlarges `soficMicrostateSet`. -/
theorem soficMicrostateSet_anti_dist {Γ : Type*} [Monoid Γ] {X : Type*} [MulAction Γ X]
    (ρ₀ ρ₁ : PseudoMetricSpace X)
    (hd : ∀ x y : X, @dist X ρ₀.toDist x y ≤ @dist X ρ₁.toDist x y)
    (F : Finset Γ) (δ : ℝ) {d : ℕ} (σ : Γ → Equiv.Perm (Fin d)) :
    soficMicrostateSet ρ₁ F δ σ ⊆ soficMicrostateSet ρ₀ F δ σ := by
  intro φ hφ s hs
  exact (@Metric.lpAvgDist_le_of_dist_le X ρ₀ ρ₁ hd d 2 (φ ∘ σ s) (fun v ↦ s • φ v)).trans_lt
    (hφ s hs)

/-- A continuous pseudometric `ρ` on `X` is *dynamically generating* for an action of `Γ` if for
every distinct `x ≠ y` in `X` there exists `s : Γ` with `ρ(s • x, s • y) > 0`. -/
def IsDynamicallyGenerating (Γ : Type*) [Group Γ] {X : Type*} [TopologicalSpace X]
    [MulAction Γ X] (ρ : PseudoMetricSpace X) : Prop :=
  TopologicalSpace.IsContinuousPseudometric ρ ∧
    ∀ ⦃x y : X⦄, x ≠ y → ∃ s : Γ, 0 < @dist X ρ.toDist (s • x) (s • y)

/-- Definitional unfolding of `IsDynamicallyGenerating`. -/
theorem isDynamicallyGenerating_def (Γ : Type*) [Group Γ] {X : Type*} [TopologicalSpace X]
    [MulAction Γ X] (ρ : PseudoMetricSpace X) :
    IsDynamicallyGenerating Γ ρ =
      (TopologicalSpace.IsContinuousPseudometric ρ ∧
        ∀ ⦃x y : X⦄, x ≠ y → ∃ s : Γ, 0 < @dist X ρ.toDist (s • x) (s • y)) := by
  rfl

/-- Logical characterization of `IsDynamicallyGenerating`. -/
@[simp, grind =]
theorem isDynamicallyGenerating_iff (Γ : Type*) [Group Γ] {X : Type*} [TopologicalSpace X]
    [MulAction Γ X] (ρ : PseudoMetricSpace X) :
    IsDynamicallyGenerating Γ ρ ↔
      TopologicalSpace.IsContinuousPseudometric ρ ∧
        ∀ ⦃x y : X⦄, x ≠ y → ∃ s : Γ, 0 < @dist X ρ.toDist (s • x) (s • y) := by
  rfl

/-- A dynamically generating continuous pseudometric is continuous. -/
theorem IsDynamicallyGenerating.isContinuousPseudometric {Γ : Type*} [Group Γ] {X : Type*}
    [TopologicalSpace X] [MulAction Γ X] {ρ : PseudoMetricSpace X}
    (hρ : IsDynamicallyGenerating Γ ρ) :
    TopologicalSpace.IsContinuousPseudometric ρ :=
  hρ.1

/-- A dynamically generating continuous pseudometric separates distinct points along orbits. -/
theorem IsDynamicallyGenerating.exists_dist_smul_pos {Γ : Type*} [Group Γ] {X : Type*}
    [TopologicalSpace X] [MulAction Γ X] {ρ : PseudoMetricSpace X}
    (hρ : IsDynamicallyGenerating Γ ρ) {x y : X} (hxy : x ≠ y) :
    ∃ s : Γ, 0 < @dist X ρ.toDist (s • x) (s • y) :=
  hρ.2 hxy

/-- Every compatible metric on `X` is a dynamically generating continuous pseudometric. -/
theorem isDynamicallyGenerating_of_compatible_metric (Γ : Type*) [Group Γ] {X : Type*}
    [tX : TopologicalSpace X] [MulAction Γ X] (m : MetricSpace X)
    (hm : m.toUniformSpace.toTopologicalSpace = tX) :
    IsDynamicallyGenerating Γ m.toPseudoMetricSpace := by
  refine ⟨?_, fun x y hxy ↦ ⟨1, ?_⟩⟩
  · rw [TopologicalSpace.isContinuousPseudometric_iff]
    subst hm
    let : MetricSpace X := m
    exact continuous_dist
  · rw [one_smul, one_smul]
    exact (@dist_pos X m x y).mpr hxy

end Microstates

/-! ### Sofic $p$-Scale Entropy and Sofic $p$-Metric Mean Dimensions -/

section SoficMetricMeanDim

/-- Scale-dependent sofic $p$-entropy $h_{\Sigma, p}(\varepsilon, \rho) \in \mathrm{EReal}$ for
$1 \le p \le \infty$ and $\varepsilon > 0$. -/
noncomputable def soficScaleEntropy {Γ : Type*} [Group Γ] {X : Type*} [MulAction Γ X]
    (S : Group.SoficApproxSeq Γ) (ρ : PseudoMetricSpace X) (p : ℝ≥0∞) (hp : 1 ≤ p)
    (ε : ℝ) : EReal :=
  ⨅ (F : Finset Γ) (_ : F.Nonempty) (δ : ℝ) (_ : 0 < δ),
    Filter.limsup
      (fun i : ℕ ↦
        @logOpenSpanNumber (Fin (S.deg i) → X) (Metric.lpAvgPseudoMetricSpace (S.deg i) p hp)
          ε (soficMicrostateSet ρ F δ (S.map i)) / ((S.deg i : ℕ) : EReal))
      Filter.atTop

/-- Definitional unfolding of `soficScaleEntropy`. -/
theorem soficScaleEntropy_def {Γ : Type*} [Group Γ] {X : Type*} [MulAction Γ X]
    (S : Group.SoficApproxSeq Γ) (ρ : PseudoMetricSpace X) (p : ℝ≥0∞) (hp : 1 ≤ p)
    (ε : ℝ) :
    soficScaleEntropy S ρ p hp ε =
      ⨅ (F : Finset Γ) (_ : F.Nonempty) (δ : ℝ) (_ : 0 < δ),
        Filter.limsup
          (fun i : ℕ ↦
            @logOpenSpanNumber (Fin (S.deg i) → X) (Metric.lpAvgPseudoMetricSpace (S.deg i) p hp)
              ε (soficMicrostateSet ρ F δ (S.map i)) / ((S.deg i : ℕ) : EReal))
          Filter.atTop := by
  rfl

/-- Upper bound on `soficScaleEntropy` from a single pair `(F, δ)`. -/
theorem soficScaleEntropy_le_limsup {Γ : Type*} [Group Γ] {X : Type*} [MulAction Γ X]
    (S : Group.SoficApproxSeq Γ) (ρ : PseudoMetricSpace X) (p : ℝ≥0∞) (hp : 1 ≤ p)
    (ε : ℝ) {F : Finset Γ} (hF : F.Nonempty) {δ : ℝ} (hδ : 0 < δ) :
    soficScaleEntropy S ρ p hp ε ≤
      Filter.limsup
        (fun i : ℕ ↦
          @logOpenSpanNumber (Fin (S.deg i) → X) (Metric.lpAvgPseudoMetricSpace (S.deg i) p hp)
            ε (soficMicrostateSet ρ F δ (S.map i)) / ((S.deg i : ℕ) : EReal))
        Filter.atTop :=
  iInf₂_le_of_le F hF (iInf₂_le δ hδ)

/-- Monotonicity of `soficScaleEntropy` in the exponent `1 ≤ p ≤ q ≤ ∞`. -/
theorem soficScaleEntropy_le_of_le {Γ : Type*} [Group Γ] {X : Type*} [MulAction Γ X]
    (S : Group.SoficApproxSeq Γ) (ρ : PseudoMetricSpace X) {p q : ℝ≥0∞}
    (hp : 1 ≤ p) (hpq : p ≤ q) (ε : ℝ) :
    soficScaleEntropy S ρ p hp ε ≤ soficScaleEntropy S ρ q (hp.trans hpq) ε := by
  rw [soficScaleEntropy_def, soficScaleEntropy_def]
  refine le_iInf₂ fun F hF ↦ le_iInf₂ fun δ hδ ↦ ?_
  refine (soficScaleEntropy_le_limsup S ρ p hp ε hF hδ).trans (Filter.limsup_le_limsup ?_)
  filter_upwards [S.eventually_deg_pos] with i hi
  have hd_pos : (0 : EReal) < ((S.deg i : ℕ) : EReal) := by exact_mod_cast hi
  have hlog_le :
      @logOpenSpanNumber (Fin (S.deg i) → X) (Metric.lpAvgPseudoMetricSpace (S.deg i) p hp)
        ε (soficMicrostateSet ρ F δ (S.map i)) ≤
      @logOpenSpanNumber (Fin (S.deg i) → X)
        (Metric.lpAvgPseudoMetricSpace (S.deg i) q (hp.trans hpq))
        ε (soficMicrostateSet ρ F δ (S.map i)) := by
    refine @logOpenSpanNumber_le_of_dist_le (Fin (S.deg i) → X)
      (Metric.lpAvgPseudoMetricSpace (S.deg i) p hp)
      (Metric.lpAvgPseudoMetricSpace (S.deg i) q (hp.trans hpq))
      (fun φ ψ ↦ Metric.lpAvgDist_le_of_le hp hpq φ ψ) _ _
  exact EReal.div_le_div_right_of_nonneg hd_pos.le hlog_le

/-- Lower sofic $p$-metric mean dimension $\underline{\mathrm{mdim}}_{\Sigma, p}(X, \rho)$. -/
noncomputable def lowerSoficMetricMeanDim {Γ : Type*} [Group Γ] {X : Type*} [MulAction Γ X]
    (S : Group.SoficApproxSeq Γ) (ρ : PseudoMetricSpace X) (p : ℝ≥0∞) (hp : 1 ≤ p) : EReal :=
  Filter.liminf (fun ε : ℝ ↦ soficScaleEntropy S ρ p hp ε / (Real.log (1 / ε) : EReal)) (𝓝[>] 0)

/-- Upper sofic $p$-metric mean dimension $\overline{\mathrm{mdim}}_{\Sigma, p}(X, \rho)$. -/
noncomputable def upperSoficMetricMeanDim {Γ : Type*} [Group Γ] {X : Type*} [MulAction Γ X]
    (S : Group.SoficApproxSeq Γ) (ρ : PseudoMetricSpace X) (p : ℝ≥0∞) (hp : 1 ≤ p) : EReal :=
  Filter.limsup (fun ε : ℝ ↦ soficScaleEntropy S ρ p hp ε / (Real.log (1 / ε) : EReal)) (𝓝[>] 0)

/-- Sofic $p$-metric mean dimension $\mathrm{mdim}_{\Sigma, \mathrm{M}, p}(X, \Gamma)$. -/
noncomputable def soficMetricMeanDim {Γ : Type*} [Group Γ] (X : Type*) [TopologicalSpace X]
    [MulAction Γ X] (S : Group.SoficApproxSeq Γ) (p : ℝ≥0∞) (hp : 1 ≤ p) : EReal :=
  ⨅ (ρ : PseudoMetricSpace X) (_ : IsDynamicallyGenerating Γ ρ),
    lowerSoficMetricMeanDim S ρ p hp

/-- Definitional unfolding of `lowerSoficMetricMeanDim`. -/
theorem lowerSoficMetricMeanDim_def {Γ : Type*} [Group Γ] {X : Type*} [MulAction Γ X]
    (S : Group.SoficApproxSeq Γ) (ρ : PseudoMetricSpace X) (p : ℝ≥0∞) (hp : 1 ≤ p) :
    lowerSoficMetricMeanDim S ρ p hp =
      Filter.liminf
        (fun ε : ℝ ↦ soficScaleEntropy S ρ p hp ε / (Real.log (1 / ε) : EReal)) (𝓝[>] 0) := by
  rfl

/-- Definitional unfolding of `upperSoficMetricMeanDim`. -/
theorem upperSoficMetricMeanDim_def {Γ : Type*} [Group Γ] {X : Type*} [MulAction Γ X]
    (S : Group.SoficApproxSeq Γ) (ρ : PseudoMetricSpace X) (p : ℝ≥0∞) (hp : 1 ≤ p) :
    upperSoficMetricMeanDim S ρ p hp =
      Filter.limsup
        (fun ε : ℝ ↦ soficScaleEntropy S ρ p hp ε / (Real.log (1 / ε) : EReal)) (𝓝[>] 0) := by
  rfl

/-- Definitional unfolding of `soficMetricMeanDim`. -/
theorem soficMetricMeanDim_def {Γ : Type*} [Group Γ] (X : Type*) [TopologicalSpace X]
    [MulAction Γ X] (S : Group.SoficApproxSeq Γ) (p : ℝ≥0∞) (hp : 1 ≤ p) :
    soficMetricMeanDim X S p hp =
      ⨅ (ρ : PseudoMetricSpace X) (_ : IsDynamicallyGenerating Γ ρ),
        lowerSoficMetricMeanDim S ρ p hp := by
  rfl

/-- Upper bound on `soficMetricMeanDim` from any dynamically generating continuous pseudometric. -/
theorem soficMetricMeanDim_le {Γ : Type*} [Group Γ] {X : Type*} [TopologicalSpace X]
    [MulAction Γ X] (S : Group.SoficApproxSeq Γ) {ρ : PseudoMetricSpace X}
    (hρ : IsDynamicallyGenerating Γ ρ) (p : ℝ≥0∞) (hp : 1 ≤ p) :
    soficMetricMeanDim X S p hp ≤ lowerSoficMetricMeanDim S ρ p hp :=
  iInf₂_le ρ hρ

/-- Monotonicity of `lowerSoficMetricMeanDim` in the exponent `1 ≤ p ≤ q ≤ ∞`. -/
theorem lowerSoficMetricMeanDim_le_of_le {Γ : Type*} [Group Γ] {X : Type*} [MulAction Γ X]
    (S : Group.SoficApproxSeq Γ) (ρ : PseudoMetricSpace X) {p q : ℝ≥0∞}
    (hp : 1 ≤ p) (hpq : p ≤ q) :
    lowerSoficMetricMeanDim S ρ p hp ≤ lowerSoficMetricMeanDim S ρ q (hp.trans hpq) := by
  rw [lowerSoficMetricMeanDim_def, lowerSoficMetricMeanDim_def]
  refine Filter.liminf_le_liminf ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
  have hlog_pos : 0 < Real.log (1 / ε) := Real.log_pos ((one_lt_div hε.1).mpr hε.2)
  have hlog_ereal : (0 : EReal) < (Real.log (1 / ε) : EReal) := EReal.coe_pos.mpr hlog_pos
  exact EReal.div_le_div_right_of_nonneg hlog_ereal.le
    (soficScaleEntropy_le_of_le S ρ hp hpq ε)

/-- Monotonicity of `upperSoficMetricMeanDim` in the exponent `1 ≤ p ≤ q ≤ ∞`. -/
theorem upperSoficMetricMeanDim_le_of_le {Γ : Type*} [Group Γ] {X : Type*} [MulAction Γ X]
    (S : Group.SoficApproxSeq Γ) (ρ : PseudoMetricSpace X) {p q : ℝ≥0∞}
    (hp : 1 ≤ p) (hpq : p ≤ q) :
    upperSoficMetricMeanDim S ρ p hp ≤ upperSoficMetricMeanDim S ρ q (hp.trans hpq) := by
  rw [upperSoficMetricMeanDim_def, upperSoficMetricMeanDim_def]
  refine Filter.limsup_le_limsup ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
  have hlog_pos : 0 < Real.log (1 / ε) := Real.log_pos ((one_lt_div hε.1).mpr hε.2)
  have hlog_ereal : (0 : EReal) < (Real.log (1 / ε) : EReal) := EReal.coe_pos.mpr hlog_pos
  exact EReal.div_le_div_right_of_nonneg hlog_ereal.le
    (soficScaleEntropy_le_of_le S ρ hp hpq ε)

/-- Monotonicity of `soficMetricMeanDim` in the exponent `1 ≤ p ≤ q ≤ ∞`. -/
theorem soficMetricMeanDim_le_of_le {Γ : Type*} [Group Γ] (X : Type*) [TopologicalSpace X]
    [MulAction Γ X] (S : Group.SoficApproxSeq Γ) {p q : ℝ≥0∞} (hp : 1 ≤ p) (hpq : p ≤ q) :
    soficMetricMeanDim X S p hp ≤ soficMetricMeanDim X S q (hp.trans hpq) :=
  le_iInf₂ fun ρ hρ ↦ (soficMetricMeanDim_le S hρ p hp).trans
    (lowerSoficMetricMeanDim_le_of_le S ρ hp hpq)

end SoficMetricMeanDim

end Papers.arxiv_2607_21376
