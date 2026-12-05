module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gyeongwon Jeong, Seonghun Park, Hongseok
   Yang, "An Introduction to Razborov's Flag Algebra as a Proof System for Extremal Graph
   Theory", arXiv:2601.12741 (v1), https://arxiv.org/abs/2601.12741. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.FiniteMeasure
public import Papers.arxiv_2601_12741.LabelledVariant
public import Papers.arxiv_2601_12741.SyntaxSemantics

import PaperLib.Combinatorics.FlagAlgebra.Unlabel
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import Mathlib.MeasureTheory.Measure.Comap
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Metrizable.Uniformity
import TauCeti.MeasureTheory.Measure.Prokhorov

/-!
# Adjoint Pairs, Sound Transfer, and the Downward Operator

This module formalizes the general adjoint-pair framework connecting the $\tau$-labelled variant of
Razborov's flag algebra to the unlabelled flag algebra, together with its specialization to the
downward operator $\alpha_d^\dagger$:

* Measure-integrated subgraph densities $p(\mu, G)$ and $p_\tau(H^\tau, \nu)$ on finite discrete
  measures over $\mathcal{G}$ and $\mathcal{G}^\tau$, and the adjointness relation
  $p(\alpha(H^\tau), G) = p_\tau(H^\tau, \gamma(G))$.
* Atomic support $\mathrm{supp}(\mu)$, finite-support maps $\alpha$, linear
  (multiplication-free and $1^\tau$-free) $\tau$-labelled expressions, and the syntactic operator
  $\alpha^\dagger : \mathsf{Expr}^\tau \to \mathsf{Expr}$.
* Extendibility of $\gamma : \mathcal{G} \to \mathrm{FinMea}(\mathcal{G}^\tau)$ to limiting graphs
  via a measure-valued map $\gamma_\infty : \Phi \to \mathrm{FinMea}(\Phi^\tau)$, the semantic
  transfer identity $\llbracket \alpha^\dagger(E^\tau) \rrbracket \phi =
  \int_{\Phi^\tau} \llbracket E^\tau \rrbracket \phi^\tau \, d(\gamma_\infty(\phi))$, and the sound
  inequality transfer theorem from $\mathsf{Assn}^\tau$ to $\mathsf{Assn}$.
* The unlabelling probability $q_{G^\tau}$ (bridged to canonical `FlagAlgebra.unlabelProb` and
  evaluated on $(\tau, \mathrm{id}_{[k]})$ as $|\mathrm{Aut}(\tau)| / k!$), the downward pair
  $(\alpha_d, \gamma_d)$, its adjointness, the Prokhorov--Portmanteau proof that $\gamma_d$ is
  extendible to limiting graphs, and the downward operator transfer theorems.

## Main declarations

* `Papers.arxiv_2601_12741.measureDensity`,
  `Papers.arxiv_2601_12741.labelledMeasureDensity`,
  `Papers.arxiv_2601_12741.IsAdjointPair`: measure-integrated densities and adjoint pairs.
* `Papers.arxiv_2601_12741.measureAtomSupport`,
  `Papers.arxiv_2601_12741.HasFiniteSupport`,
  `Papers.arxiv_2601_12741.LabelledExpr.IsLinear`,
  `Papers.arxiv_2601_12741.alphaDag`: finite support, linear expressions, and $\alpha^\dagger$.
* `Papers.arxiv_2601_12741.IsExtendibleToLimitingGraphs`,
  `Papers.arxiv_2601_12741.eval_alphaDag_eq_integral`,
  `Papers.arxiv_2601_12741.valid_adjoint_transfer`: extendibility to $\Phi^\tau$ and sound
  inequality transfer across an adjoint pair.
* `Papers.arxiv_2601_12741.unlabelProbNat`,
  `Papers.arxiv_2601_12741.unlabelProbNat_idLabelledGraph`: unlabelling probability $q_{G^\tau}$
  and its automorphism formula $q_{(\tau, \mathrm{id}_{[k]})} = |\mathrm{Aut}(\tau)| / v(\tau)!$.
* `Papers.arxiv_2601_12741.alphaDownward`,
  `Papers.arxiv_2601_12741.labelledFibers`,
  `Papers.arxiv_2601_12741.gammaDownward`,
  `Papers.arxiv_2601_12741.isAdjointPair_downward`,
  `Papers.arxiv_2601_12741.isExtendibleToLimitingGraphs_gammaDownward`: the downward pair
  $(\alpha_d, \gamma_d)$, its adjointness, and extendibility of $\gamma_d$ to limiting graphs.
* `Papers.arxiv_2601_12741.downwardOp`,
  `Papers.arxiv_2601_12741.valid_downwardOp_ge_zero`,
  `Papers.arxiv_2601_12741.valid_downwardOp_ge_zero_of_eq`: downward operator validity transfer.

## Source correspondence

* `paper.tex`, lines 828–1072 (,
  , , ,
  , and ) in
  `arXiv:2601.12741v1`, under standard Lean axioms.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_12741

open Filter MeasureTheory Topology
open scoped BoundedContinuousFunction ENNReal NNReal

/-! ### 1. Measure-integrated densities and adjoint pairs -/

/-- Integrated unlabelled subgraph density
$p(\mu, G) \coloneqq \int_{\mathcal{G}} p(H, G) \, \mu(dH)$ against a finite measure
$\mu \in \mathrm{FinMea}(\mathcal{G})$. -/
noncomputable def measureDensity (μ : FiniteMeasure NatGraph) (G : NatGraph) : ℝ :=
  ∫ H : NatGraph, inducedDensity H G ∂(μ : Measure NatGraph)

lemma measureDensity_def (μ : FiniteMeasure NatGraph) (G : NatGraph) :
    measureDensity μ G = ∫ H : NatGraph, inducedDensity H G ∂(μ : Measure NatGraph) := by rfl

lemma measureDensity_nonneg (μ : FiniteMeasure NatGraph) (G : NatGraph) :
    0 ≤ measureDensity μ G :=
  integral_nonneg fun H ↦ inducedDensity_nonneg H G

@[simp] lemma measureDensity_zero (G : NatGraph) : measureDensity 0 G = 0 := by
  simp [measureDensity_def]

/-- Integrated $\tau$-labelled subgraph density
$p_\tau(H^\tau, \nu) \coloneqq \int_{\mathcal{G}^\tau} p_\tau(H^\tau, G^\tau) \, \nu(dG^\tau)$
against a finite measure $\nu \in \mathrm{FinMea}(\mathcal{G}^\tau)$. -/
noncomputable def labelledMeasureDensity {τ : GraphType} (H : LabelledGraph τ)
    (ν : FiniteMeasure (LabelledGraph τ)) : ℝ :=
  ∫ G : LabelledGraph τ, labelledDensity H G ∂(ν : Measure (LabelledGraph τ))

lemma labelledMeasureDensity_def {τ : GraphType} (H : LabelledGraph τ)
    (ν : FiniteMeasure (LabelledGraph τ)) :
    labelledMeasureDensity H ν =
      ∫ G : LabelledGraph τ, labelledDensity H G ∂(ν : Measure (LabelledGraph τ)) := by rfl

lemma labelledMeasureDensity_nonneg {τ : GraphType} (H : LabelledGraph τ)
    (ν : FiniteMeasure (LabelledGraph τ)) : 0 ≤ labelledMeasureDensity H ν :=
  integral_nonneg fun G ↦ labelledDensity_nonneg H G

@[simp] lemma labelledMeasureDensity_zero {τ : GraphType} (H : LabelledGraph τ) :
    labelledMeasureDensity H 0 = 0 := by
  simp [labelledMeasureDensity_def]

/-- A pair $(\alpha, \gamma)$ of measure-valued maps
$\alpha : \mathcal{G}^\tau \to \mathrm{FinMea}(\mathcal{G})$ and
$\gamma : \mathcal{G} \to \mathrm{FinMea}(\mathcal{G}^\tau)$ is an adjoint pair for $\tau$ if
$p(\alpha(H^\tau), G) = p_\tau(H^\tau, \gamma(G))$ for all $H^\tau \in \mathcal{G}^\tau$ and
$G \in \mathcal{G}$. -/
def IsAdjointPair {τ : GraphType}
    (α : LabelledGraph τ → FiniteMeasure NatGraph)
    (γ : NatGraph → FiniteMeasure (LabelledGraph τ)) : Prop :=
  ∀ (H : LabelledGraph τ) (G : NatGraph),
    measureDensity (α H) G = labelledMeasureDensity H (γ G)

lemma isAdjointPair_def {τ : GraphType}
    (α : LabelledGraph τ → FiniteMeasure NatGraph)
    (γ : NatGraph → FiniteMeasure (LabelledGraph τ)) :
    IsAdjointPair α γ ↔
      ∀ (H : LabelledGraph τ) (G : NatGraph),
        measureDensity (α H) G = labelledMeasureDensity H (γ G) := by rfl

@[simp] lemma isAdjointPair_iff {τ : GraphType}
    (α : LabelledGraph τ → FiniteMeasure NatGraph)
    (γ : NatGraph → FiniteMeasure (LabelledGraph τ)) :
    IsAdjointPair α γ ↔
      ∀ (H : LabelledGraph τ) (G : NatGraph),
        measureDensity (α H) G = labelledMeasureDensity H (γ G) := Iff.rfl

/-! ### 2. Atomic support, finite-support maps, linear expressions, and $\alpha^\dagger$ -/

/-- Atomic support $\mathrm{supp}(\mu) \coloneqq \{H \in \mathcal{G} : \mu(\{H\}) > 0\}$ of a
finite measure $\mu \in \mathrm{FinMea}(\mathcal{G})$. -/
def measureAtomSupport (μ : FiniteMeasure NatGraph) : Set NatGraph :=
  { H : NatGraph | 0 < (μ : Measure NatGraph) {H} }

lemma measureAtomSupport_def (μ : FiniteMeasure NatGraph) :
    measureAtomSupport μ = { H : NatGraph | 0 < (μ : Measure NatGraph) {H} } := by rfl

@[simp] lemma mem_measureAtomSupport_iff (μ : FiniteMeasure NatGraph) (H : NatGraph) :
    H ∈ measureAtomSupport μ ↔ 0 < (μ : Measure NatGraph) {H} := Iff.rfl

lemma mem_measureAtomSupport_iff_real_pos (μ : FiniteMeasure NatGraph) (H : NatGraph) :
    H ∈ measureAtomSupport μ ↔ 0 < (μ : Measure NatGraph).real {H} := by
  rw [mem_measureAtomSupport_iff, measureReal_def, ENNReal.toReal_pos_iff]
  exact ⟨fun h ↦ ⟨h, measure_lt_top (μ : Measure NatGraph) {H}⟩, fun h ↦ h.1⟩

/-- A map $\alpha : \mathcal{G}^\tau \to \mathrm{FinMea}(\mathcal{G})$ has finite support if
$\mathrm{supp}(\alpha(H^\tau))$ is finite for every $H^\tau \in \mathcal{G}^\tau$. -/
@[expose] def HasFiniteSupport {τ : GraphType}
    (α : LabelledGraph τ → FiniteMeasure NatGraph) : Prop :=
  ∀ H : LabelledGraph τ, (measureAtomSupport (α H)).Finite

lemma hasFiniteSupport_def {τ : GraphType} (α : LabelledGraph τ → FiniteMeasure NatGraph) :
    HasFiniteSupport α ↔ ∀ H : LabelledGraph τ, (measureAtomSupport (α H)).Finite := by rfl

@[simp] lemma hasFiniteSupport_iff {τ : GraphType}
    (α : LabelledGraph τ → FiniteMeasure NatGraph) :
    HasFiniteSupport α ↔ ∀ H : LabelledGraph τ, (measureAtomSupport (α H)).Finite := Iff.rfl

private lemma integrable_of_bounded_discrete {α : Type*} [MeasurableSpace α]
    [DiscreteMeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ] {f : α → ℝ} {C : ℝ}
    (hf : ∀ x, ‖f x‖ ≤ C) : Integrable f μ :=
  Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable C (Filter.Eventually.of_forall hf)

private lemma integral_eq_sum_of_compl_null {α : Type*} [Countable α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ] (s : Finset α)
    (hs : ∀ x : α, x ∉ s → μ {x} = 0) {f : α → ℝ} {C : ℝ} (hf : ∀ x, ‖f x‖ ≤ C) :
    ∫ x, f x ∂μ = ∑ x ∈ s, μ.real {x} * f x := by
  have hnull : μ (s : Set α)ᶜ = 0 := by
    rw [← Set.biUnion_of_singleton (s : Set α)ᶜ,
      MeasureTheory.measure_biUnion_null_iff (Set.to_countable (s : Set α)ᶜ)]
    exact fun x hx ↦ hs x hx
  have hrest : μ.restrict (s : Set α) = μ :=
    Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hnull)
  conv_lhs => rw [← hrest]
  rw [setIntegral_finset s (integrable_of_bounded_discrete μ hf).integrableOn]
  simp only [smul_eq_mul]

/-- When $\mathrm{supp}(\mu)$ is finite, $p(\mu, G)$ reduces to the finite sum
$\sum_{H \in \mathrm{supp}(\mu)} \mu(\{H\}) \cdot p(H, G)$. -/
theorem measureDensity_eq_sum (μ : FiniteMeasure NatGraph)
    (hμ : (measureAtomSupport μ).Finite) (G : NatGraph) :
    measureDensity μ G =
      ∑ H ∈ hμ.toFinset, (μ : Measure NatGraph).real {H} * inducedDensity H G := by
  rw [measureDensity_def]
  refine integral_eq_sum_of_compl_null (μ : Measure NatGraph) hμ.toFinset (fun H hH ↦ ?_)
    (C := 1) fun H ↦ ?_
  · rw [Set.Finite.mem_toFinset, mem_measureAtomSupport_iff, not_lt, nonpos_iff_eq_zero] at hH
    exact hH
  · rw [Real.norm_eq_abs, abs_of_nonneg (inducedDensity_nonneg H G)]
    exact inducedDensity_le_one H G

/-- Syntactic predicate identifying multiplication-free and $1^\tau$-free expressions in
$\mathsf{Expr}^\tau$. -/
def LabelledExpr.IsLinear {τ : GraphType} : LabelledExpr τ → Prop
  | .graph _ => True
  | .smul _ E => E.IsLinear
  | .zero => True
  | .add E₁ E₂ => E₁.IsLinear ∧ E₂.IsLinear
  | .one => False
  | .mul _ _ => False

@[simp] lemma LabelledExpr.isLinear_graph {τ : GraphType} (H : LabelledGraph τ) :
    (LabelledExpr.graph H).IsLinear := trivial

@[simp] lemma LabelledExpr.isLinear_smul {τ : GraphType} (r : ℝ) (E : LabelledExpr τ) :
    (LabelledExpr.smul r E).IsLinear ↔ E.IsLinear := Iff.rfl

@[simp] lemma LabelledExpr.isLinear_zero {τ : GraphType} :
    (LabelledExpr.zero : LabelledExpr τ).IsLinear := trivial

@[simp] lemma LabelledExpr.isLinear_add {τ : GraphType} (E₁ E₂ : LabelledExpr τ) :
    (E₁.add E₂).IsLinear ↔ E₁.IsLinear ∧ E₂.IsLinear := Iff.rfl

@[simp] lemma LabelledExpr.not_isLinear_one (τ : GraphType) :
    ¬ (LabelledExpr.one : LabelledExpr τ).IsLinear := id

@[simp] lemma LabelledExpr.not_isLinear_mul {τ : GraphType} (E₁ E₂ : LabelledExpr τ) :
    ¬ (E₁.mul E₂).IsLinear := id

@[simp] lemma LabelledExpr.isLinear_neg {τ : GraphType} (E : LabelledExpr τ) :
    E.neg.IsLinear ↔ E.IsLinear := by
  rw [LabelledExpr.neg_def, LabelledExpr.isLinear_smul]

@[simp] lemma LabelledExpr.isLinear_sub {τ : GraphType} (E₁ E₂ : LabelledExpr τ) :
    (E₁.sub E₂).IsLinear ↔ E₁.IsLinear ∧ E₂.IsLinear := by
  rw [LabelledExpr.sub_def, LabelledExpr.isLinear_add, LabelledExpr.isLinear_neg]

@[simp] lemma LabelledExpr.isLinear_foldr_add {τ : GraphType} (l : List (LabelledExpr τ)) :
    (l.foldr LabelledExpr.add LabelledExpr.zero).IsLinear ↔ ∀ E ∈ l, E.IsLinear := by
  induction l with
  | nil => simp
  | cons E tl ih => simp [ih]

/-- Induced syntactic extension $\alpha^\dagger : \mathsf{Expr}^\tau \to \mathsf{Expr}$ of a
finite-support map $\alpha : \mathcal{G}^\tau \to \mathrm{FinMea}(\mathcal{G})$, mapping linear
$\tau$-labelled expressions to unlabelled density expressions (and mapping unused `one` and `mul`
constructors to `Expr.zero`). -/
noncomputable def alphaDag {τ : GraphType}
    (α : LabelledGraph τ → FiniteMeasure NatGraph)
    (hSupp : HasFiniteSupport α) : LabelledExpr τ → Expr
  | .graph H =>
      Expr.finsetSum (hSupp H).toFinset fun G ↦
        Expr.smul ((α H : Measure NatGraph).real {G}) (Expr.graph G)
  | .smul r E => Expr.smul r (alphaDag α hSupp E)
  | .zero => Expr.zero
  | .add E₁ E₂ => Expr.add (alphaDag α hSupp E₁) (alphaDag α hSupp E₂)
  | .one => Expr.zero
  | .mul _ _ => Expr.zero

@[simp] lemma alphaDag_graph {τ : GraphType}
    (α : LabelledGraph τ → FiniteMeasure NatGraph) (hSupp : HasFiniteSupport α)
    (H : LabelledGraph τ) :
    alphaDag α hSupp (.graph H) =
      Expr.finsetSum (hSupp H).toFinset fun G ↦
        Expr.smul ((α H : Measure NatGraph).real {G}) (Expr.graph G) := by rfl

@[simp] lemma alphaDag_smul {τ : GraphType}
    (α : LabelledGraph τ → FiniteMeasure NatGraph) (hSupp : HasFiniteSupport α)
    (r : ℝ) (E : LabelledExpr τ) :
    alphaDag α hSupp (.smul r E) = .smul r (alphaDag α hSupp E) := by rfl

@[simp] lemma alphaDag_zero {τ : GraphType}
    (α : LabelledGraph τ → FiniteMeasure NatGraph) (hSupp : HasFiniteSupport α) :
    alphaDag α hSupp .zero = .zero := by rfl

@[simp] lemma alphaDag_add {τ : GraphType}
    (α : LabelledGraph τ → FiniteMeasure NatGraph) (hSupp : HasFiniteSupport α)
    (E₁ E₂ : LabelledExpr τ) :
    alphaDag α hSupp (E₁.add E₂) =
      (alphaDag α hSupp E₁).add (alphaDag α hSupp E₂) := by rfl

@[simp] lemma alphaDag_neg {τ : GraphType}
    (α : LabelledGraph τ → FiniteMeasure NatGraph) (hSupp : HasFiniteSupport α)
    (E : LabelledExpr τ) :
    alphaDag α hSupp E.neg = (alphaDag α hSupp E).neg := by
  rw [LabelledExpr.neg_def, alphaDag_smul, Expr.neg_def]

@[simp] lemma alphaDag_sub {τ : GraphType}
    (α : LabelledGraph τ → FiniteMeasure NatGraph) (hSupp : HasFiniteSupport α)
    (E₁ E₂ : LabelledExpr τ) :
    alphaDag α hSupp (E₁.sub E₂) =
      (alphaDag α hSupp E₁).sub (alphaDag α hSupp E₂) := by
  rw [LabelledExpr.sub_def, alphaDag_add, alphaDag_neg, Expr.sub_def]

@[simp] lemma alphaDag_foldr_add {τ : GraphType}
    (α : LabelledGraph τ → FiniteMeasure NatGraph) (hSupp : HasFiniteSupport α)
    (l : List (LabelledExpr τ)) :
    alphaDag α hSupp (l.foldr LabelledExpr.add LabelledExpr.zero) =
      (l.map (alphaDag α hSupp)).foldr Expr.add Expr.zero := by
  induction l with
  | nil => rfl
  | cons _ _ ih => simp [ih]

/-! ### 3. Extendibility to limiting graphs and sound adjoint transfer -/

/-- A map $\gamma : \mathcal{G} \to \mathrm{FinMea}(\mathcal{G}^\tau)$ is extendible to limiting
graphs if there exists $\gamma_\infty : \Phi \to \mathrm{FinMea}(\Phi^\tau)$ such that whenever a
convergent graph sequence $(G_n)_{n \in \mathbb{N}}$ converges pointwise to $\phi \in \Phi$,
$\lim_{n \to \infty} p_\tau(H^\tau, \gamma(G_n)) =
\int_{\Phi^\tau} \phi^\tau(H^\tau) \, d(\gamma_\infty(\phi))$ for every
$H^\tau \in \mathcal{G}^\tau$. -/
def IsExtendibleToLimitingGraphs {τ : GraphType}
    (γ : NatGraph → FiniteMeasure (LabelledGraph τ)) : Prop :=
  ∃ γ_inf : LimitingGraph → FiniteMeasure (LabelledLimitingGraph τ),
    ∀ (G : ℕ → NatGraph), IsConvergentGraphSeq G → ∀ (φ : LimitingGraph),
      (∀ H : NatGraph, Tendsto (fun n ↦ inducedDensity H (G n)) atTop (𝓝 (φ H))) →
      ∀ Hτ : LabelledGraph τ,
        Tendsto (fun n ↦ labelledMeasureDensity Hτ (γ (G n))) atTop
          (𝓝 (∫ φτ : LabelledLimitingGraph τ, φτ Hτ
            ∂(γ_inf φ : Measure (LabelledLimitingGraph τ))))

lemma isExtendibleToLimitingGraphs_def {τ : GraphType}
    (γ : NatGraph → FiniteMeasure (LabelledGraph τ)) :
    IsExtendibleToLimitingGraphs γ ↔
      ∃ γ_inf : LimitingGraph → FiniteMeasure (LabelledLimitingGraph τ),
        ∀ (G : ℕ → NatGraph), IsConvergentGraphSeq G → ∀ (φ : LimitingGraph),
          (∀ H : NatGraph, Tendsto (fun n ↦ inducedDensity H (G n)) atTop (𝓝 (φ H))) →
          ∀ Hτ : LabelledGraph τ,
            Tendsto (fun n ↦ labelledMeasureDensity Hτ (γ (G n))) atTop
              (𝓝 (∫ φτ : LabelledLimitingGraph τ, φτ Hτ
                ∂(γ_inf φ : Measure (LabelledLimitingGraph τ)))) := by rfl

/-- Evaluation of any $\tau$-labelled expression $E^\tau \in \mathsf{Expr}^\tau$ is integrable on
the compact Borel space $\Phi^\tau$ with respect to every finite measure. -/
theorem integrable_eval_labelledExpr {τ : GraphType} (E : LabelledExpr τ)
    (μ : Measure (LabelledLimitingGraph τ)) [IsFiniteMeasure μ] :
    Integrable (fun φτ : LabelledLimitingGraph τ ↦ E.eval φτ) μ :=
  (continuous_eval_labelledExpr E).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

private lemma tendsto_finset_sum_atTop {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {g : ι → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (g i))) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Semantic transfer identity: for any adjoint pair $(\alpha, \gamma)$ where $\alpha$ has finite
support and $\gamma_\infty : \Phi \to \mathrm{FinMea}(\Phi^\tau)$ witnesses extendibility of
$\gamma$, every linear expression $E^\tau \in \mathsf{Expr}^\tau$ and $\phi \in \Phi$ satisfy
$\llbracket \alpha^\dagger(E^\tau) \rrbracket \phi =
\int_{\Phi^\tau} \llbracket E^\tau \rrbracket \phi^\tau \, d(\gamma_\infty(\phi))$. -/
theorem eval_alphaDag_eq_integral {τ : GraphType}
    {α : LabelledGraph τ → FiniteMeasure NatGraph}
    {γ : NatGraph → FiniteMeasure (LabelledGraph τ)}
    {γ_inf : LimitingGraph → FiniteMeasure (LabelledLimitingGraph τ)}
    (hAdj : IsAdjointPair α γ) (hSupp : HasFiniteSupport α)
    (hγ_inf : ∀ (G : ℕ → NatGraph), IsConvergentGraphSeq G → ∀ (φ : LimitingGraph),
      (∀ H : NatGraph, Tendsto (fun n ↦ inducedDensity H (G n)) atTop (𝓝 (φ H))) →
      ∀ Hτ : LabelledGraph τ,
        Tendsto (fun n ↦ labelledMeasureDensity Hτ (γ (G n))) atTop
          (𝓝 (∫ φτ : LabelledLimitingGraph τ, φτ Hτ
            ∂(γ_inf φ : Measure (LabelledLimitingGraph τ)))))
    {E : LabelledExpr τ} (hLin : E.IsLinear) (φ : LimitingGraph) :
    (alphaDag α hSupp E).eval φ =
      ∫ φτ : LabelledLimitingGraph τ, E.eval φτ
        ∂(γ_inf φ : Measure (LabelledLimitingGraph τ)) := by
  induction E with
  | graph Hτ =>
    obtain ⟨G, hGconv, hGlim⟩ := φ.exists_convergent_seq
    simp only [alphaDag_graph, Expr.eval_finsetSum, Expr.eval_smul, Expr.eval_graph,
      LabelledExpr.eval_graph]
    have hlhs : Tendsto
        (fun n ↦ ∑ H ∈ (hSupp Hτ).toFinset,
          (α Hτ : Measure NatGraph).real {H} * inducedDensity H (G n))
        atTop
        (𝓝 (∑ H ∈ (hSupp Hτ).toFinset, (α Hτ : Measure NatGraph).real {H} * φ H)) :=
      tendsto_finset_sum_atTop _ fun H _ ↦
        (hGlim H).const_mul ((α Hτ : Measure NatGraph).real {H})
    have hcongr :
        (fun n ↦ ∑ H ∈ (hSupp Hτ).toFinset,
          (α Hτ : Measure NatGraph).real {H} * inducedDensity H (G n)) =
          fun n ↦ labelledMeasureDensity Hτ (γ (G n)) := by
      ext n
      rw [← measureDensity_eq_sum (α Hτ) (hSupp Hτ) (G n), hAdj Hτ (G n)]
    exact tendsto_nhds_unique hlhs (hcongr ▸ hγ_inf G hGconv φ hGlim Hτ)
  | smul r F ih =>
    simp only [alphaDag_smul, Expr.eval_smul, LabelledExpr.eval_smul]
    rw [ih hLin, integral_const_mul]
  | zero =>
    simp only [alphaDag_zero, Expr.eval_zero, LabelledExpr.eval_zero, integral_zero]
  | add E₁ E₂ ih₁ ih₂ =>
    rcases hLin with ⟨h₁, h₂⟩
    simp only [alphaDag_add, Expr.eval_add, LabelledExpr.eval_add]
    rw [ih₁ h₁, ih₂ h₂, ← integral_add (integrable_eval_labelledExpr E₁ _)
      (integrable_eval_labelledExpr E₂ _)]
  | one => exact False.elim hLin
  | mul _ _ => exact False.elim hLin

/-- **Sound transfer across an adjoint pair**: if $(\alpha, \gamma)$ is an adjoint pair for $\tau$,
$\alpha$ has finite support, and $\gamma$ is extendible to limiting graphs, then for every linear
expression $E^\tau \in \mathsf{Expr}^\tau$ such that $E^\tau \geq 0^\tau$ is valid in
$\mathsf{Assn}^\tau$, the inequality $\alpha^\dagger(E^\tau) \geq 0$ is valid in $\mathsf{Assn}$. -/
theorem valid_adjoint_transfer {τ : GraphType}
    {α : LabelledGraph τ → FiniteMeasure NatGraph}
    {γ : NatGraph → FiniteMeasure (LabelledGraph τ)}
    (hAdj : IsAdjointPair α γ) (hSupp : HasFiniteSupport α)
    (hExt : IsExtendibleToLimitingGraphs γ) {E : LabelledExpr τ} (hLin : E.IsLinear)
    (hValid : (LabelledAssn.ge E LabelledExpr.zero).Valid) :
    (Assn.ge (alphaDag α hSupp E) Expr.zero).Valid := by
  obtain ⟨γ_inf, hγ_inf⟩ := hExt
  rw [valid_ge_iff]
  intro φ
  rw [Expr.eval_zero, eval_alphaDag_eq_integral hAdj hSupp hγ_inf hLin φ]
  refine integral_nonneg fun φτ ↦ ?_
  have h := (LabelledAssn.valid_ge_iff E LabelledExpr.zero).mp hValid φτ
  rwa [LabelledExpr.eval_zero] at h

/-! ### 4. Unlabelling probability $q_{G^\tau}$ and automorphism identity -/

/-- Predicate asserting that an injection $\theta : [k] \hookrightarrow V(G)$ is an induced
embedding of the type $\tau$ into $G \in \mathcal{G}$. -/
@[expose] def IsTypeEmbedding (τ : GraphType) (G : NatGraph)
    (θ : ↥(natIcc τ.size) ↪ ↥G.verts) : Prop :=
  ∀ i j : ↥(natIcc τ.size), G.graph.Adj (θ i) (θ j) ↔ τ.graph.Adj i j

lemma isTypeEmbedding_def (τ : GraphType) (G : NatGraph)
    (θ : ↥(natIcc τ.size) ↪ ↥G.verts) :
    IsTypeEmbedding τ G θ ↔
      ∀ i j : ↥(natIcc τ.size), G.graph.Adj (θ i) (θ j) ↔ τ.graph.Adj i j := by rfl

@[simp] lemma isTypeEmbedding_iff (τ : GraphType) (G : NatGraph)
    (θ : ↥(natIcc τ.size) ↪ ↥G.verts) :
    IsTypeEmbedding τ G θ ↔
      ∀ i j : ↥(natIcc τ.size), G.graph.Adj (θ i) (θ j) ↔ τ.graph.Adj i j := Iff.rfl

/-- Number of injections $\theta : [k] \hookrightarrow V(G^\tau)$ that embed $\tau$ into $|G^\tau|$
with $(|G^\tau|, \theta) \simeq_\tau G^\tau$. -/
noncomputable def unlabelCountNat {τ : GraphType} (Gτ : LabelledGraph τ) : ℕ := by
  classical
  exact ((Finset.univ : Finset (↥(natIcc τ.size) ↪ ↥Gτ.base.verts)).filter fun θ ↦
    ∃ hθ : IsTypeEmbedding τ Gτ.base θ,
      (⟨Gτ.base, θ, hθ⟩ : LabelledGraph τ).IsIso Gτ).card

lemma unlabelCountNat_def {τ : GraphType} (Gτ : LabelledGraph τ) :
    unlabelCountNat Gτ = by
      classical
      exact ((Finset.univ : Finset (↥(natIcc τ.size) ↪ ↥Gτ.base.verts)).filter fun θ ↦
        ∃ hθ : IsTypeEmbedding τ Gτ.base θ,
          (⟨Gτ.base, θ, hθ⟩ : LabelledGraph τ).IsIso Gτ).card := by
  classical unfold unlabelCountNat; convert rfl

/-- Unlabelling probability $q_{G^\tau}$: the probability that a uniformly random injection
$\boldsymbol{\theta} : [k] \hookrightarrow V(G^\tau)$ is an induced embedding of $\tau$ into
$|G^\tau|$ satisfying $(|G^\tau|, \boldsymbol{\theta}) \simeq_\tau G^\tau$. -/
noncomputable def unlabelProbNat {τ : GraphType} (Gτ : LabelledGraph τ) : ℝ :=
  (unlabelCountNat Gτ : ℝ) / (Gτ.order.descFactorial τ.size : ℝ)

lemma unlabelProbNat_def {τ : GraphType} (Gτ : LabelledGraph τ) :
    unlabelProbNat Gτ =
      (unlabelCountNat Gτ : ℝ) / (Gτ.order.descFactorial τ.size : ℝ) := by rfl

/-- Uniform-probability presentation of $q_{G^\tau}$ over the finite type of all injections
$[k] \hookrightarrow V(G^\tau)$. -/
theorem unlabelProbNat_eq_card_div_card {τ : GraphType} (Gτ : LabelledGraph τ) :
    unlabelProbNat Gτ =
      (unlabelCountNat Gτ : ℝ) /
        (Fintype.card (↥(natIcc τ.size) ↪ ↥Gτ.base.verts) : ℝ) := by
  rw [unlabelProbNat_def, Fintype.card_embedding_eq, Fintype.card_coe, Fintype.card_coe,
    card_natIcc, ← NatGraph.order_def, ← LabelledGraph.order_def]

private def finFlagOfEquiv {τ : GraphType} {n : ℕ} (Gτ : LabelledGraph τ)
    (e : ↥Gτ.base.verts ≃ Fin (τ.size + n)) :
    FlagAlgebra.Flag τ.finGraph (Fin (τ.size + n)) where
  graph := Gτ.base.graph.comap e.symm
  embed := Gτ.toFlag.embed.trans e.toEmbedding
  map_adj_iff i j := by
    change Gτ.base.graph.Adj (e.symm (e (Gτ.theta (finEquivNatIcc τ.size i))))
      (e.symm (e (Gτ.theta (finEquivNatIcc τ.size j)))) ↔
      τ.graph.Adj (finEquivNatIcc τ.size i) (finEquivNatIcc τ.size j)
    simp only [Equiv.symm_apply_apply]
    exact Gτ.map_adj_iff _ _

private def toFlagIsoFinFlagOfEquiv {τ : GraphType} {n : ℕ} (Gτ : LabelledGraph τ)
    (e : ↥Gτ.base.verts ≃ Fin (τ.size + n)) :
    FlagAlgebra.Flag.Iso Gτ.toFlag (finFlagOfEquiv Gτ e) :=
  ⟨⟨e, fun {a b} ↦ by
    change (Gτ.base.graph.comap e.symm).Adj (e a) (e b) ↔ Gτ.base.graph.Adj a b
    simp⟩, fun _ ↦ rfl⟩

private lemma isTypeEmbedding_iff_isTypeEmbed {τ : GraphType} {V : Type*} (G : NatGraph)
    (e : ↥G.verts ≃ V) (θ : ↥(natIcc τ.size) ↪ ↥G.verts) :
    IsTypeEmbedding τ G θ ↔
      FlagAlgebra.Flag.IsTypeEmbed τ.finGraph (G.graph.comap e.symm)
        ((finEquivNatIcc τ.size).toEmbedding.trans (θ.trans e.toEmbedding)) := by
  constructor
  · intro h i j
    change (G.graph.comap e.symm).Adj (e (θ (finEquivNatIcc τ.size i)))
      (e (θ (finEquivNatIcc τ.size j))) ↔ τ.finGraph.Adj i j
    rw [SimpleGraph.comap_adj, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
      GraphType.finGraph_adj]
    exact h _ _
  · intro h i j
    have hij : (G.graph.comap e.symm).Adj
        (e (θ (finEquivNatIcc τ.size ((finEquivNatIcc τ.size).symm i))))
        (e (θ (finEquivNatIcc τ.size ((finEquivNatIcc τ.size).symm j)))) ↔
        τ.finGraph.Adj ((finEquivNatIcc τ.size).symm i) ((finEquivNatIcc τ.size).symm j) := h _ _
    simpa only [SimpleGraph.comap_adj, Equiv.symm_apply_apply, GraphType.finGraph_adj,
      Equiv.apply_symm_apply] using hij

private lemma unlabelCountNat_eq_unlabelCount {τ : GraphType} {n : ℕ} (Gτ : LabelledGraph τ)
    (e : ↥Gτ.base.verts ≃ Fin (τ.size + n)) :
    unlabelCountNat Gτ = FlagAlgebra.unlabelCount (finFlagOfEquiv Gτ e) := by
  classical
  rw [unlabelCountNat_def, FlagAlgebra.unlabelCount_def]
  let eqvEmb : (↥(natIcc τ.size) ↪ ↥Gτ.base.verts) ≃ (Fin τ.size ↪ Fin (τ.size + n)) :=
    { toFun := fun θ ↦ (finEquivNatIcc τ.size).toEmbedding.trans (θ.trans e.toEmbedding)
      invFun := fun ι ↦
        (finEquivNatIcc τ.size).symm.toEmbedding.trans (ι.trans e.symm.toEmbedding)
      left_inv := fun θ ↦ by ext x; simp
      right_inv := fun ι ↦ by ext i; simp }
  refine Finset.card_bij (fun θ _ ↦ eqvEmb θ) ?_ (fun _ _ _ _ h ↦ eqvEmb.injective h) ?_
  · intro θ hθmem
    rcases (Finset.mem_filter.mp hθmem).2 with ⟨hT, hiso⟩
    have hT' : FlagAlgebra.Flag.IsTypeEmbed τ.finGraph (finFlagOfEquiv Gτ e).graph (eqvEmb θ) :=
      (isTypeEmbedding_iff_isTypeEmbed Gτ.base e θ).mp hT
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT', ?_⟩
    have hiso1 : (⟨(finFlagOfEquiv Gτ e).graph, eqvEmb θ, hT'⟩ :
        FlagAlgebra.Flag τ.finGraph (Fin (τ.size + n))) = finFlagOfEquiv ⟨Gτ.base, θ, hT⟩ e := rfl
    rw [hiso1]
    exact FlagAlgebra.Flag.IsIso.trans
      ⟨(toFlagIsoFinFlagOfEquiv ⟨Gτ.base, θ, hT⟩ e).symm⟩
      (FlagAlgebra.Flag.IsIso.trans ((LabelledGraph.isIso_iff_toFlag_isIso _ _).mp hiso)
        ⟨toFlagIsoFinFlagOfEquiv Gτ e⟩)
  · intro ι hιmem
    rcases (Finset.mem_filter.mp hιmem).2 with ⟨hT', hiso'⟩
    let θ := eqvEmb.symm ι
    have hEq : eqvEmb θ = ι := eqvEmb.apply_symm_apply ι
    have hT'' : FlagAlgebra.Flag.IsTypeEmbed τ.finGraph (Gτ.base.graph.comap e.symm)
        ((finEquivNatIcc τ.size).toEmbedding.trans (θ.trans e.toEmbedding)) := by
      change FlagAlgebra.Flag.IsTypeEmbed τ.finGraph (finFlagOfEquiv Gτ e).graph (eqvEmb θ)
      rwa [hEq]
    have hT : IsTypeEmbedding τ Gτ.base θ :=
      (isTypeEmbedding_iff_isTypeEmbed Gτ.base e θ).mpr hT''
    refine ⟨θ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT, ?_⟩, hEq⟩
    rw [LabelledGraph.isIso_iff_toFlag_isIso]
    have hiso1 : finFlagOfEquiv ⟨Gτ.base, θ, hT⟩ e =
        (⟨(finFlagOfEquiv Gτ e).graph, ι, hT'⟩ :
          FlagAlgebra.Flag τ.finGraph (Fin (τ.size + n))) :=
      FlagAlgebra.Flag.ext rfl hEq
    refine FlagAlgebra.Flag.IsIso.trans ⟨toFlagIsoFinFlagOfEquiv ⟨Gτ.base, θ, hT⟩ e⟩ ?_
    rw [hiso1]
    exact FlagAlgebra.Flag.IsIso.trans hiso' ⟨(toFlagIsoFinFlagOfEquiv Gτ e).symm⟩

private lemma unlabelProbNat_eq_flagClass_unlabelProb {τ : GraphType} {n : ℕ}
    (Gτ : LabelledGraph τ) (hc : Fintype.card ↥Gτ.base.verts = τ.size + n) :
    unlabelProbNat Gτ = FlagAlgebra.FlagClass.unlabelProb (Gτ.toFlag.toFlagClass hc) := by
  obtain ⟨e⟩ : Nonempty (↥Gτ.base.verts ≃ Fin (τ.size + n)) := ⟨Fintype.equivFinOfCardEq hc⟩
  have hcls : Gτ.toFlag.toFlagClass hc = FlagAlgebra.FlagClass.mk (finFlagOfEquiv Gτ e) :=
    (Gτ.toFlag.toFlagClass_eq_mk_iff hc _).mpr ⟨toFlagIsoFinFlagOfEquiv Gτ e⟩
  have hord : Gτ.order = τ.size + n := by
    rw [LabelledGraph.order_def, NatGraph.order_def, ← Fintype.card_coe, hc]
  rw [hcls, FlagAlgebra.FlagClass.unlabelProb_mk, FlagAlgebra.unlabelProb_def,
    unlabelProbNat_def, unlabelCountNat_eq_unlabelCount Gτ e, hord]

private lemma card_verts_eq_add_sub {τ : GraphType} (Gτ : LabelledGraph τ) :
    Fintype.card ↥Gτ.base.verts = τ.size + (Gτ.order - τ.size) := by
  rw [Fintype.card_coe, ← NatGraph.order_def, ← LabelledGraph.order_def]
  have := Gτ.le_order
  omega

/-- Isomorphic $\tau$-labelled graphs have equal unlabelling probabilities. -/
theorem unlabelProbNat_congr {τ : GraphType} {G₁ G₂ : LabelledGraph τ} (h : G₁.IsIso G₂) :
    unlabelProbNat G₁ = unlabelProbNat G₂ := by
  have hc₁ := card_verts_eq_add_sub G₁
  have hc₂ : Fintype.card ↥G₂.base.verts = τ.size + (G₁.order - τ.size) := by
    rw [h.order_eq]; exact card_verts_eq_add_sub G₂
  rw [unlabelProbNat_eq_flagClass_unlabelProb G₁ hc₁,
    unlabelProbNat_eq_flagClass_unlabelProb G₂ hc₂]
  congr 1
  rw [FlagAlgebra.Flag.toFlagClass_def G₂.toFlag hc₂, FlagAlgebra.Flag.toFlagClass_eq_mk_iff]
  exact ((LabelledGraph.isIso_iff_toFlag_isIso _ _).mp h).trans (G₂.toFlag.isIso_mapEquiv _)

/-- The unlabelling probability $q_{G^\tau}$ is strictly positive for every
$G^\tau \in \mathcal{G}^\tau$. -/
theorem unlabelProbNat_pos {τ : GraphType} (Gτ : LabelledGraph τ) : 0 < unlabelProbNat Gτ := by
  rw [unlabelProbNat_eq_flagClass_unlabelProb Gτ (card_verts_eq_add_sub Gτ)]
  exact FlagAlgebra.FlagClass.unlabelProb_pos _

lemma unlabelProbNat_nonneg {τ : GraphType} (Gτ : LabelledGraph τ) : 0 ≤ unlabelProbNat Gτ :=
  (unlabelProbNat_pos Gτ).le

/-- The unlabelling probability $q_{G^\tau}$ is at most $1$ for every
$G^\tau \in \mathcal{G}^\tau$. -/
theorem unlabelProbNat_le_one {τ : GraphType} (Gτ : LabelledGraph τ) : unlabelProbNat Gτ ≤ 1 := by
  rw [unlabelProbNat_eq_flagClass_unlabelProb Gτ (card_verts_eq_add_sub Gτ)]
  exact FlagAlgebra.FlagClass.unlabelProb_le_one _

@[instance_reducible]
private noncomputable def fintypeGraphAut (τ : GraphType) : Fintype (τ.graph ≃g τ.graph) :=
  have : Finite (τ.graph ≃g τ.graph) :=
    Finite.of_injective (fun e : τ.graph ≃g τ.graph ↦ (e : ↥(natIcc τ.size) → ↥(natIcc τ.size)))
      DFunLike.coe_injective
  Fintype.ofFinite _

/-- Automorphism formula $q_{(\tau, \mathrm{id}_{[k]})} = |\mathrm{Aut}(\tau)| / v(\tau)!$ for the
canonical $\tau$-labelled graph $(\tau, \mathrm{id}_{[k]})$. -/
theorem unlabelProbNat_idLabelledGraph (τ : GraphType) :
    unlabelProbNat (idLabelledGraph τ) =
      (Nat.card (τ.graph ≃g τ.graph) : ℝ) / (τ.size.factorial : ℝ) := by
  classical
  let _ : Fintype (τ.graph ≃g τ.graph) := fintypeGraphAut τ
  rw [unlabelProbNat_def, idLabelledGraph_order, Nat.descFactorial_self]
  congr 1
  norm_cast
  rw [unlabelCountNat_def, Nat.card_eq_fintype_card, ← Finset.card_univ]
  refine Finset.card_bij
    (fun θ hθ ↦
      have hbij : Function.Bijective θ := Finite.injective_iff_bijective.mp θ.injective
      have hT := (Finset.mem_filter.mp hθ).2.choose
      (⟨Equiv.ofBijective θ hbij, fun {i j} ↦ hT i j⟩ : τ.graph ≃g τ.graph))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun θ₁ _ θ₂ _ hEq ↦ Function.Embedding.ext fun x ↦ DFunLike.congr_fun hEq x)
    fun e _ ↦ by
      let θ : ↥(natIcc τ.size) ↪ ↥(idLabelledGraph τ).base.verts := e.toEquiv.toEmbedding
      have hT : IsTypeEmbedding τ (idLabelledGraph τ).base θ := fun i j ↦ e.map_rel_iff
      have hiso : (⟨(idLabelledGraph τ).base, θ, hT⟩ : LabelledGraph τ).IsIso
          (idLabelledGraph τ) :=
        (LabelledGraph.isIso_def _ _).mpr ⟨⟨e.symm, fun i ↦ e.symm_apply_apply i⟩⟩
      refine ⟨θ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT, hiso⟩, ?_⟩
      ext x
      rfl

/-! ### 5. The downward measure pair $(\alpha_d, \gamma_d)$ -/

/-- The downward measure $\alpha_d(H^\tau) \in \mathrm{FinMea}(\mathcal{G})$, supported at the
underlying unlabelled graph $|H^\tau|$ with mass $q_{H^\tau}$. -/
noncomputable def alphaDownward (τ : GraphType) (Hτ : LabelledGraph τ) :
    FiniteMeasure NatGraph :=
  ⟨ENNReal.ofReal (unlabelProbNat Hτ) • Measure.dirac Hτ.base,
    ⟨by simp [ENNReal.ofReal_lt_top]⟩⟩

/-- Singleton evaluation formula for $\alpha_d(H^\tau)$: mass $q_{H^\tau}$ at $|H^\tau|$ and $0$
elsewhere. -/
theorem alphaDownward_singleton (τ : GraphType) (Hτ : LabelledGraph τ) (H : NatGraph)
    [Decidable (Hτ.base = H)] :
    (alphaDownward τ Hτ : Measure NatGraph).real {H} =
      if Hτ.base = H then unlabelProbNat Hτ else 0 := by
  change (ENNReal.ofReal (unlabelProbNat Hτ) • Measure.dirac Hτ.base).real {H} = _
  rw [measureReal_def, smul_apply, Measure.dirac_apply' Hτ.base trivial, smul_eq_mul]
  by_cases h : Hτ.base = H
  · subst h
    simp [ENNReal.toReal_ofReal (unlabelProbNat_nonneg Hτ)]
  · simp [Set.mem_singleton_iff, h]

/-- The atomic support of $\alpha_d(H^\tau)$ is the singleton $\{|H^\tau|\}$. -/
@[simp] theorem measureAtomSupport_alphaDownward (τ : GraphType) (Hτ : LabelledGraph τ) :
    measureAtomSupport (alphaDownward τ Hτ) = {Hτ.base} := by
  classical
  ext H
  rw [mem_measureAtomSupport_iff_real_pos, alphaDownward_singleton, Set.mem_singleton_iff]
  by_cases h : Hτ.base = H
  · subst h
    simp only [↓reduceIte, iff_true]
    exact unlabelProbNat_pos Hτ
  · have h' : H ≠ Hτ.base := Ne.symm h
    simp only [h, ↓reduceIte, lt_self_iff_false, h']

/-- The downward map $\alpha_d$ has finite support for every type $\tau$. -/
theorem hasFiniteSupport_alphaDownward (τ : GraphType) : HasFiniteSupport (alphaDownward τ) :=
  fun Hτ ↦ by rw [measureAtomSupport_alphaDownward]; exact Set.finite_singleton Hτ.base

/-- Integrated density $p(\alpha_d(H^\tau), G) = q_{H^\tau} \cdot p(|H^\tau|, G)$. -/
@[simp] theorem measureDensity_alphaDownward (τ : GraphType) (Hτ : LabelledGraph τ)
    (G : NatGraph) :
    measureDensity (alphaDownward τ Hτ) G = unlabelProbNat Hτ * inducedDensity Hτ.base G := by
  classical
  rw [measureDensity_eq_sum (alphaDownward τ Hτ) (hasFiniteSupport_alphaDownward τ Hτ) G]
  have hfin : (hasFiniteSupport_alphaDownward τ Hτ).toFinset = {Hτ.base} := by
    ext H
    simp [measureAtomSupport_alphaDownward]
  rw [hfin, Finset.sum_singleton, alphaDownward_singleton]
  simp only [↓reduceIte]

/-- Semantic evaluation of $\alpha_d^\dagger(H^\tau)$ on any limiting graph $\phi \in \Phi$. -/
theorem eval_alphaDag_alphaDownward_graph (τ : GraphType) (Hτ : LabelledGraph τ)
    (φ : LimitingGraph) :
    (alphaDag (alphaDownward τ) (hasFiniteSupport_alphaDownward τ) (.graph Hτ)).eval φ =
      unlabelProbNat Hτ * φ Hτ.base := by
  classical
  have hfin : (hasFiniteSupport_alphaDownward τ Hτ).toFinset = {Hτ.base} := by
    ext H
    simp [measureAtomSupport_alphaDownward]
  rw [alphaDag_graph, hfin, Expr.eval_finsetSum, Finset.sum_singleton, Expr.eval_smul,
    Expr.eval_graph, alphaDownward_singleton]
  simp only [↓reduceIte]

/-- Validity of the unlabelling equation $\alpha_d^\dagger(H^\tau) = q_{H^\tau} \cdot |H^\tau|$ in
$\mathsf{Assn}$. -/
theorem valid_alphaDag_alphaDownward_graph (τ : GraphType) (Hτ : LabelledGraph τ) :
    (Assn.eq (alphaDag (alphaDownward τ) (hasFiniteSupport_alphaDownward τ) (.graph Hτ))
      (.smul (unlabelProbNat Hτ) (.graph Hτ.base))).Valid := by
  rw [valid_eq_iff]
  intro φ
  rw [eval_alphaDag_alphaDownward_graph, Expr.eval_smul, Expr.eval_graph]

/-- Finite fiber $\{G^\tau \in \mathcal{G}^\tau : |G^\tau| = G\}$ of all $\tau$-labellings of an
unlabelled graph $G \in \mathcal{G}$. -/
noncomputable def labelledFibers (τ : GraphType) (G : NatGraph) : Finset (LabelledGraph τ) := by
  classical
  exact ((Finset.univ : Finset (↥(natIcc τ.size) ↪ ↥G.verts)).subtype
    (IsTypeEmbedding τ G)).map
    ⟨fun θ ↦ ⟨G, θ.1, θ.2⟩,
      fun _ _ h ↦ Subtype.ext (eq_of_heq (LabelledGraph.mk.inj h).2)⟩

/-- Membership in `labelledFibers τ G` characterizes $\tau$-labelled graphs with base $G$. -/
@[simp] theorem mem_labelledFibers_iff (τ : GraphType) (G : NatGraph) (Gτ : LabelledGraph τ) :
    Gτ ∈ labelledFibers τ G ↔ Gτ.base = G := by
  classical
  simp only [labelledFibers, Finset.mem_map, Finset.mem_subtype, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨_, rfl⟩
    rfl
  · intro h
    rcases Gτ with ⟨b, θ, hθ⟩
    dsimp only at h
    subst h
    exact ⟨⟨θ, hθ⟩, rfl⟩

private lemma card_labelledFibers_eq_card_filter (τ : GraphType) (G : NatGraph) :
    (labelledFibers τ G).card = by
      classical
      exact ((Finset.univ : Finset (↥(natIcc τ.size) ↪ ↥G.verts)).filter
        (IsTypeEmbedding τ G)).card := by
  classical
  rw [labelledFibers]
  convert (Finset.card_map _).trans (Finset.card_subtype (IsTypeEmbedding τ G) Finset.univ)

private lemma sum_labelledFibers {τ : GraphType} (G : NatGraph) (f : LabelledGraph τ → ℝ)
    [DecidablePred (IsTypeEmbedding τ G)] :
    ∑ Gτ ∈ labelledFibers τ G, f Gτ =
      ∑ θ : ↥(natIcc τ.size) ↪ ↥G.verts,
        if hθ : IsTypeEmbedding τ G θ then f ⟨G, θ, hθ⟩ else 0 := by
  symm
  rw [← Finset.sum_filter_of_ne (p := IsTypeEmbedding τ G)
    (fun θ _ hne ↦ by by_contra hθ; exact hne (by simp only [hθ, ↓reduceDIte]))]
  refine Finset.sum_bij (fun θ hθ ↦ ⟨G, θ, (Finset.mem_filter.mp hθ).2⟩)
    (fun _ _ ↦ (mem_labelledFibers_iff τ G _).mpr rfl)
    (fun _ _ _ _ h ↦ eq_of_heq (LabelledGraph.mk.inj h).2)
    (fun Gτ hGτ ↦ by
      have h := (mem_labelledFibers_iff τ G Gτ).mp hGτ
      rcases Gτ with ⟨b, θ, hθ⟩
      dsimp only at h
      subst h
      exact ⟨θ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hθ⟩, rfl⟩)
    fun θ hθ ↦ by
      have hT := (Finset.mem_filter.mp hθ).2
      simp only [hT, ↓reduceDIte]

/-- The downward measure $\gamma_d(G) \in \mathrm{FinMea}(\mathcal{G}^\tau)$, assigning mass
$(q_{(\tau, \mathrm{id}_{[k]})} \cdot p(\tau, G)) / |\{G^\tau_0 \in \mathcal{G}^\tau :
|G^\tau_0| = G\}|$ to each $\tau$-labelling $G^\tau$ with $|G^\tau| = G$ and $0$ elsewhere. -/
noncomputable def gammaDownward (τ : GraphType) (G : NatGraph) :
    FiniteMeasure (LabelledGraph τ) :=
  ⟨∑ Gτ ∈ labelledFibers τ G,
      ENNReal.ofReal
        ((unlabelProbNat (idLabelledGraph τ) * inducedDensity τ.toNatGraph G) /
          ((labelledFibers τ G).card : ℝ)) •
        Measure.dirac Gτ,
    ⟨by
      simp only [sum_apply]
      exact ENNReal.sum_lt_top.mpr fun _ _ ↦ by simp [ENNReal.ofReal_lt_top]⟩⟩

private lemma gammaDownwardWeight_nonneg (τ : GraphType) (G : NatGraph) :
    0 ≤ (unlabelProbNat (idLabelledGraph τ) * inducedDensity τ.toNatGraph G) /
        ((labelledFibers τ G).card : ℝ) :=
  div_nonneg (mul_nonneg (unlabelProbNat_nonneg _) (inducedDensity_nonneg _ _))
    (Nat.cast_nonneg _)

/-- Singleton evaluation formula for $\gamma_d(G)$, matching its piecewise definition on
$\{G^\tau \in \mathcal{G}^\tau : |G^\tau| = G\}$. -/
theorem gammaDownward_singleton (τ : GraphType) (G : NatGraph) (Gτ : LabelledGraph τ)
    [Decidable (Gτ.base = G)] :
    (gammaDownward τ G : Measure (LabelledGraph τ)).real {Gτ} =
      if Gτ.base = G then
        (unlabelProbNat (idLabelledGraph τ) * inducedDensity τ.toNatGraph G) /
          ((labelledFibers τ G).card : ℝ)
      else 0 := by
  classical
  let w := (unlabelProbNat (idLabelledGraph τ) * inducedDensity τ.toNatGraph G) /
    ((labelledFibers τ G).card : ℝ)
  have hw : 0 ≤ w := gammaDownwardWeight_nonneg τ G
  change (∑ G₀ ∈ labelledFibers τ G, ENNReal.ofReal w • Measure.dirac G₀).real {Gτ} =
    if Gτ.base = G then w else 0
  rw [measureReal_def]
  simp only [sum_apply]
  by_cases h : Gτ.base = G
  · have hmem : Gτ ∈ labelledFibers τ G := (mem_labelledFibers_iff τ G Gτ).mpr h
    simp only [h, ↓reduceIte]
    rw [Finset.sum_eq_single Gτ]
    · rw [smul_apply, Measure.dirac_apply' Gτ trivial,
        Set.indicator_of_mem (Set.mem_singleton Gτ) 1, Pi.one_apply, smul_eq_mul, mul_one,
        ENNReal.toReal_ofReal hw]
    · intro G₀ _ hne
      rw [smul_apply, Measure.dirac_apply' G₀ trivial,
        Set.indicator_of_notMem (by simpa [Set.mem_singleton_iff] using hne) 1, smul_zero]
    · intro habs
      exact absurd hmem habs
  · simp only [h, ↓reduceIte]
    rw [Finset.sum_eq_zero]
    · exact ENNReal.toReal_zero
    · intro G₀ hG₀
      have hne : G₀ ≠ Gτ := fun hEq ↦ h (hEq ▸ (mem_labelledFibers_iff τ G G₀).mp hG₀)
      rw [smul_apply, Measure.dirac_apply' G₀ trivial,
        Set.indicator_of_notMem (by simpa [Set.mem_singleton_iff] using hne) 1, smul_zero]

/-- Finite-sum formula for $p_\tau(H^\tau, \gamma_d(G))$ over `labelledFibers τ G`. -/
theorem labelledMeasureDensity_gammaDownward (τ : GraphType) (Hτ : LabelledGraph τ)
    (G : NatGraph) :
    labelledMeasureDensity Hτ (gammaDownward τ G) =
      ∑ Gτ ∈ labelledFibers τ G,
        ((unlabelProbNat (idLabelledGraph τ) * inducedDensity τ.toNatGraph G) /
          ((labelledFibers τ G).card : ℝ)) * labelledDensity Hτ Gτ := by
  classical
  rw [labelledMeasureDensity_def]
  refine (integral_eq_sum_of_compl_null (gammaDownward τ G : Measure (LabelledGraph τ))
    (labelledFibers τ G) (fun Gτ hGτ ↦ ?_) (C := 1) fun Gτ ↦ ?_).trans ?_
  · rw [mem_labelledFibers_iff] at hGτ
    change (∑ G₀ ∈ labelledFibers τ G, _ • Measure.dirac G₀) {Gτ} = 0
    simp only [sum_apply]
    refine Finset.sum_eq_zero fun G₀ hG₀ ↦ ?_
    have hne : G₀ ≠ Gτ := fun hEq ↦ hGτ (hEq ▸ (mem_labelledFibers_iff τ G G₀).mp hG₀)
    rw [smul_apply, Measure.dirac_apply' G₀ trivial,
      Set.indicator_of_notMem (by simpa [Set.mem_singleton_iff] using hne) 1, smul_zero]
  · rw [Real.norm_eq_abs, abs_of_nonneg (labelledDensity_nonneg Hτ Gτ)]
    exact labelledDensity_le_one Hτ Gτ
  · refine Finset.sum_congr rfl fun Gτ hGτ ↦ ?_
    have hbase : Gτ.base = G := (mem_labelledFibers_iff τ G Gτ).mp hGτ
    rw [gammaDownward_singleton]
    simp only [hbase, ↓reduceIte]

/-! ### 6. Fiber counting and adjointness of $(\alpha_d, \gamma_d)$ -/

/-- Exact counting formula for $Z_G = |\{G^\tau \in \mathcal{G}^\tau : |G^\tau| = G\}|$: each
induced copy of $\tau$ in $G$ admits $|\mathrm{Aut}(\tau)|$ distinct $\tau$-labellings. -/
theorem card_labelledFibers_eq (τ : GraphType) (G : NatGraph) :
    (labelledFibers τ G).card =
      SimpleGraph.inducedSubgraphCount τ.graph G.graph * Nat.card (τ.graph ≃g τ.graph) := by
  classical
  let _ : Fintype (τ.graph ≃g τ.graph) := fintypeGraphAut τ
  rw [card_labelledFibers_eq_card_filter, SimpleGraph.inducedSubgraphCount_def, Fintype.card_coe,
    card_natIcc, Nat.card_eq_fintype_card]
  let goodTheta := (Finset.univ : Finset (↥(natIcc τ.size) ↪ ↥G.verts)).filter (IsTypeEmbedding τ G)
  let goodS := ((Finset.univ : Finset ↥G.verts).powersetCard τ.size).filter
    fun S : Finset ↥G.verts ↦
      Nonempty (τ.graph ≃g SimpleGraph.induce (S : Set ↥G.verts) G.graph)
  have hmaps : ∀ θ ∈ goodTheta, Finset.univ.map θ ∈ goodS := by
    intro θ hθ
    have hT := (Finset.mem_filter.mp hθ).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, ?_⟩
    · rw [Finset.card_map, Finset.card_univ, Fintype.card_coe, card_natIcc]
    · let f : ↥(natIcc τ.size) → ↥(Finset.univ.map θ : Set ↥G.verts) := fun i ↦
        ⟨θ i, Finset.mem_coe.mpr (Finset.mem_map_of_mem θ (Finset.mem_univ i))⟩
      have hf_inj : Function.Injective f := fun i j hij ↦
        θ.injective (congrArg Subtype.val hij)
      have hf_surj : Function.Surjective f := fun ⟨y, hy⟩ ↦ by
        rcases Finset.mem_map.mp (Finset.mem_coe.mp hy) with ⟨i, _, rfl⟩
        exact ⟨i, rfl⟩
      exact ⟨⟨Equiv.ofBijective f ⟨hf_inj, hf_surj⟩, fun {i j} ↦ hT i j⟩⟩
  change goodTheta.card = goodS.card * Fintype.card (τ.graph ≃g τ.graph)
  rw [Finset.card_eq_sum_card_fiberwise hmaps, ← smul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  obtain ⟨eS⟩ := (Finset.mem_filter.mp hS).2
  rw [← Finset.card_univ]
  refine Finset.card_bij
    (fun θ hθ ↦
      have hθT := (Finset.mem_filter.mp (Finset.mem_filter.mp hθ).1).2
      have hθS : Finset.univ.map θ = S := (Finset.mem_filter.mp hθ).2
      let f : ↥(natIcc τ.size) → ↥(S : Set ↥G.verts) := fun i ↦
        ⟨θ i, Finset.mem_coe.mpr (hθS ▸ Finset.mem_map_of_mem θ (Finset.mem_univ i))⟩
      have hf_inj : Function.Injective f := fun i j hij ↦
        θ.injective (congrArg Subtype.val hij)
      have hf_surj : Function.Surjective f := fun ⟨y, hy⟩ ↦ by
        have hy' : y ∈ Finset.univ.map θ := hθS.symm ▸ Finset.mem_coe.mp hy
        rcases Finset.mem_map.mp hy' with ⟨i, _, rfl⟩
        exact ⟨i, rfl⟩
      have isoθ : τ.graph ≃g SimpleGraph.induce (S : Set ↥G.verts) G.graph :=
        ⟨Equiv.ofBijective f ⟨hf_inj, hf_surj⟩, fun {i j} ↦ hθT i j⟩
      isoθ.trans eS.symm)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun θ₁ _ θ₂ _ hEq ↦ Function.Embedding.ext fun i ↦ by
      have h12 := congrArg eS (DFunLike.congr_fun hEq i)
      simp only [RelIso.trans_apply, RelIso.apply_symm_apply] at h12
      exact congrArg (Subtype.val : ↥(S : Set ↥G.verts) → ↥G.verts) h12)
    fun α _ ↦ by
      let iso := α.trans eS
      let θ : ↥(natIcc τ.size) ↪ ↥G.verts :=
        iso.toEquiv.toEmbedding.trans (Function.Embedding.subtype _)
      have hT : IsTypeEmbedding τ G θ := fun i j ↦ iso.map_rel_iff
      have hmapS : Finset.univ.map θ = S := by
        ext v
        simp only [θ, Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.trans_apply,
          Function.Embedding.coe_subtype, Equiv.coe_toEmbedding, RelIso.coe_fn_toEquiv]
        exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ Finset.mem_coe.mp (iso i).2,
          fun hv ↦ ⟨iso.symm ⟨v, Finset.mem_coe.mpr hv⟩,
            congrArg Subtype.val (iso.apply_symm_apply ⟨v, Finset.mem_coe.mpr hv⟩)⟩⟩
      refine ⟨θ, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT⟩, hmapS⟩,
        RelIso.ext fun i ↦ eS.injective ?_⟩
      simp only [RelIso.trans_apply, RelIso.apply_symm_apply]
      rfl

private lemma idProb_mul_typeDensity_eq (τ : GraphType) {G : NatGraph} (hGk : τ.size ≤ G.order) :
    unlabelProbNat (idLabelledGraph τ) * inducedDensity τ.toNatGraph G =
      ((labelledFibers τ G).card : ℝ) / (G.order.descFactorial τ.size : ℝ) := by
  rw [unlabelProbNat_idLabelledGraph, inducedDensity_def]
  change (Nat.card (τ.graph ≃g τ.graph) : ℝ) / (τ.size.factorial : ℝ) *
    SimpleGraph.inducedSubgraphDensity τ.graph G.graph =
    ((labelledFibers τ G).card : ℝ) / (G.order.descFactorial τ.size : ℝ)
  rw [SimpleGraph.inducedSubgraphDensity_def, Fintype.card_coe, Fintype.card_coe, card_natIcc,
    ← NatGraph.order_def, card_labelledFibers_eq]
  have hfac : (τ.size.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos τ.size).ne'
  have hch : (G.order.choose τ.size : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos hGk).ne'
  rw [Nat.descFactorial_eq_factorial_mul_choose]
  push_cast
  field_simp [hfac, hch]

private lemma gammaDownwardWeight_eq_inv_descFactorial (τ : GraphType) {G : NatGraph}
    (hne : (labelledFibers τ G).Nonempty) :
    (unlabelProbNat (idLabelledGraph τ) * inducedDensity τ.toNatGraph G) /
        ((labelledFibers τ G).card : ℝ) =
      1 / (G.order.descFactorial τ.size : ℝ) := by
  obtain ⟨Gτ, hGτ⟩ := hne
  have hbase : Gτ.base = G := (mem_labelledFibers_iff τ G Gτ).mp hGτ
  have hGk : τ.size ≤ G.order := by
    rw [← hbase, ← LabelledGraph.order_def]; exact Gτ.le_order
  have hcard : ((labelledFibers τ G).card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.Nonempty.card_pos ⟨Gτ, hGτ⟩).ne'
  rw [idProb_mul_typeDensity_eq τ hGk, div_right_comm, div_self hcard]

private lemma unlabelGraph_finFlagOfEquiv_isIso {τ : GraphType} {n : ℕ} (Hτ : LabelledGraph τ)
    (eH : ↥Hτ.base.verts ≃ Fin (τ.size + n)) :
    (finFlagOfEquiv Hτ eH).unlabelGraph.IsIso (FlagAlgebra.Flag.ofGraph Hτ.base.graph) := by
  let eqv : Fin (0 + (τ.size + n)) ≃ ↥Hτ.base.verts :=
    (finCongr (Nat.zero_add (τ.size + n))).trans eH.symm
  exact ⟨⟨⟨eqv, fun {a b} ↦ by
    change Hτ.base.graph.Adj (eqv a) (eqv b) ↔
      ((finFlagOfEquiv Hτ eH).graph.comap (finCongr (Nat.zero_add (τ.size + n)))).Adj a b
    simp [finFlagOfEquiv, eqv]⟩, fun i ↦ Fin.elim0 i⟩⟩

/-- **Adjointness of the downward pair $(\alpha_d, \gamma_d)$**: for every type $\tau$,
$(\alpha_d, \gamma_d)$ is an adjoint pair. -/
theorem isAdjointPair_downward (τ : GraphType) :
    IsAdjointPair (alphaDownward τ) (gammaDownward τ) := by
  classical
  rw [isAdjointPair_iff]
  intro Hτ G
  rw [measureDensity_alphaDownward, labelledMeasureDensity_gammaDownward]
  by_cases hGk : τ.size ≤ G.order
  · let n := Hτ.order - τ.size
    let m := G.order - τ.size
    have hcH : Fintype.card ↥Hτ.base.verts = τ.size + n := card_verts_eq_add_sub Hτ
    have hcG : Fintype.card ↥G.verts = 0 + (τ.size + m) := by
      rw [Fintype.card_coe, ← NatGraph.order_def]; omega
    obtain ⟨eH⟩ : Nonempty (↥Hτ.base.verts ≃ Fin (τ.size + n)) := ⟨Fintype.equivFinOfCardEq hcH⟩
    obtain ⟨eG⟩ : Nonempty (↥G.verts ≃ Fin (0 + (τ.size + m))) := ⟨Fintype.equivFinOfCardEq hcG⟩
    let FH := finFlagOfEquiv Hτ eH
    let Fcls : FlagAlgebra.FlagClass τ.finGraph n := FlagAlgebra.FlagClass.mk FH
    let Gfin : FlagAlgebra.Flag FlagAlgebra.emptyType (Fin (0 + (τ.size + m))) :=
      FlagAlgebra.Flag.ofGraph (G.graph.comap eG.symm)
    have hprob : unlabelProbNat Hτ = FlagAlgebra.FlagClass.unlabelProb Fcls := by
      have hcls : Hτ.toFlag.toFlagClass hcH = Fcls :=
        (Hτ.toFlag.toFlagClass_eq_mk_iff hcH FH).mpr ⟨toFlagIsoFinFlagOfEquiv Hτ eH⟩
      rw [unlabelProbNat_eq_flagClass_unlabelProb Hτ hcH, hcls]
    have hGiso : (FlagAlgebra.Flag.ofGraph G.graph).IsIso Gfin :=
      ⟨⟨⟨eG, fun {_ _} ↦ by simp [Gfin]⟩, fun i ↦ Fin.elim0 i⟩⟩
    have hdens : inducedDensity Hτ.base G =
        FlagAlgebra.FlagClass.density (FlagAlgebra.FlagClass.unlabelClass Fcls)
          (FlagAlgebra.FlagClass.mk Gfin) := by
      rw [FlagAlgebra.FlagClass.unlabelClass_mk, FlagAlgebra.FlagClass.density_mk,
        FlagAlgebra.subflagDensity_congr (unlabelGraph_finFlagOfEquiv_isIso Hτ eH) hGiso.symm,
        subflagDensity_ofGraph]
    rw [hprob, hdens, FlagAlgebra.unlabelProb_mul_density_eq Fcls Gfin]
    have hordG : G.order = τ.size + m := by omega
    let eqvEmb : (↥(natIcc τ.size) ↪ ↥G.verts) ≃ (Fin τ.size ↪ Fin (0 + (τ.size + m))) :=
      { toFun := fun θ ↦ (finEquivNatIcc τ.size).toEmbedding.trans (θ.trans eG.toEmbedding)
        invFun := fun ι ↦
          (finEquivNatIcc τ.size).symm.toEmbedding.trans (ι.trans eG.symm.toEmbedding)
        left_inv := fun θ ↦ by ext x; simp
        right_inv := fun ι ↦ by ext i; simp }
    have hsum_emb :
        (∑ ι : Fin τ.size ↪ Fin (0 + (τ.size + m)),
          if hι : FlagAlgebra.Flag.IsTypeEmbed τ.finGraph Gfin.graph ι
          then FlagAlgebra.FlagClass.densityIn Fcls ⟨Gfin.graph, ι, hι⟩ else 0) =
          ∑ Gτ ∈ labelledFibers τ G, labelledDensity Hτ Gτ := by
      rw [← Equiv.sum_comp eqvEmb, sum_labelledFibers G (labelledDensity Hτ)]
      refine Finset.sum_congr rfl fun θ _ ↦ ?_
      have hiff := isTypeEmbedding_iff_isTypeEmbed G eG θ
      by_cases hθ : IsTypeEmbedding τ G θ
      · have hι : FlagAlgebra.Flag.IsTypeEmbed τ.finGraph Gfin.graph (eqvEmb θ) := hiff.mp hθ
        simp only [hι, hθ, ↓reduceDIte]
        rw [FlagAlgebra.FlagClass.densityIn_mk, labelledDensity_def]
        have hGτ_iso : (⟨Gfin.graph, eqvEmb θ, hι⟩ :
            FlagAlgebra.Flag τ.finGraph (Fin (0 + (τ.size + m)))).IsIso
            (⟨G, θ, hθ⟩ : LabelledGraph τ).toFlag :=
          ⟨{ toIso := ⟨eG.symm, fun {a b} ↦ by
               change G.graph.Adj (eG.symm a) (eG.symm b) ↔
                 (G.graph.comap eG.symm).Adj a b
               rfl⟩
             map_embed := fun i ↦ by
               change eG.symm (eqvEmb θ i) = θ (finEquivNatIcc τ.size i)
               simp [eqvEmb] }⟩
        exact FlagAlgebra.subflagDensity_congr ⟨(toFlagIsoFinFlagOfEquiv Hτ eH).symm⟩ hGτ_iso
      · have hι : ¬ FlagAlgebra.Flag.IsTypeEmbed τ.finGraph Gfin.graph (eqvEmb θ) :=
          fun h ↦ hθ (hiff.mpr h)
        simp only [hι, hθ, ↓reduceDIte]
    rw [hsum_emb]
    by_cases hne : (labelledFibers τ G).Nonempty
    · have hsum_w :
          (∑ Gτ ∈ labelledFibers τ G,
            ((unlabelProbNat (idLabelledGraph τ) * inducedDensity τ.toNatGraph G) /
              ((labelledFibers τ G).card : ℝ)) * labelledDensity Hτ Gτ) =
          ∑ Gτ ∈ labelledFibers τ G,
            (1 / (G.order.descFactorial τ.size : ℝ)) * labelledDensity Hτ Gτ := by
        refine Finset.sum_congr rfl fun Gτ _ ↦ ?_
        rw [gammaDownwardWeight_eq_inv_descFactorial τ hne]
      rw [hsum_w, ← Finset.mul_sum, one_div_mul_eq_div, hordG]
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      simp [hne]
  · push Not at hGk
    have hHord : G.order < Hτ.base.order :=
      lt_of_lt_of_le hGk (LabelledGraph.order_def Hτ ▸ Hτ.le_order)
    have hemp : labelledFibers τ G = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro Gτ hGτ
      have hbase := (mem_labelledFibers_iff τ G Gτ).mp hGτ
      have := Gτ.le_order
      rw [LabelledGraph.order_def, hbase] at this
      omega
    rw [inducedDensity_eq_zero_of_lt hHord, mul_zero, hemp, Finset.sum_empty]

/-! ### 7. Extendibility of $\gamma_d$ to limiting graphs and the downward operator -/

private lemma gammaDownward_real_univ_le_one (τ : GraphType) (G : NatGraph) :
    (gammaDownward τ G : Measure (LabelledGraph τ)).real Set.univ ≤ 1 := by
  classical
  change (∑ Gτ ∈ labelledFibers τ G, _ • Measure.dirac Gτ).real Set.univ ≤ 1
  rw [measureReal_def]
  simp only [sum_apply]
  by_cases hne : (labelledFibers τ G).Nonempty
  · have hsum :
        (∑ Gτ ∈ labelledFibers τ G,
          (ENNReal.ofReal
            ((unlabelProbNat (idLabelledGraph τ) * inducedDensity τ.toNatGraph G) /
              ((labelledFibers τ G).card : ℝ)) •
            Measure.dirac Gτ) Set.univ) =
        ENNReal.ofReal (unlabelProbNat (idLabelledGraph τ) * inducedDensity τ.toNatGraph G) := by
      simp only [smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul,
        mul_one, Finset.sum_const, nsmul_eq_mul]
      rw [← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
        mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Finset.Nonempty.card_pos hne).ne')]
    rw [hsum, ENNReal.toReal_ofReal
      (mul_nonneg (unlabelProbNat_nonneg _) (inducedDensity_nonneg _ _))]
    calc unlabelProbNat (idLabelledGraph τ) * inducedDensity τ.toNatGraph G
        ≤ unlabelProbNat (idLabelledGraph τ) * 1 :=
          mul_le_mul_of_nonneg_left (inducedDensity_le_one _ _) (unlabelProbNat_nonneg _)
      _ = unlabelProbNat (idLabelledGraph τ) := mul_one _
      _ ≤ 1 := unlabelProbNat_le_one _
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty, ENNReal.toReal_zero]
    norm_num

private lemma exists_limiting_measure_gammaDownward (τ : GraphType) (φ : LimitingGraph) :
    ∃ μ_lim : FiniteMeasure (LabelledLimitingGraph τ),
      ∀ Hτ : LabelledGraph τ,
        ∫ φτ : LabelledLimitingGraph τ, φτ Hτ
          ∂(μ_lim : Measure (LabelledLimitingGraph τ)) =
          unlabelProbNat Hτ * φ Hτ.base := by
  let K := LabelledGraph τ → Set.Icc (0 : ℝ) 1
  obtain ⟨G, hGconv, hGlim⟩ := φ.exists_convergent_seq
  have hGinc : IsIncreasingGraphSeq G := ((isConvergentGraphSeq_def G).mp hGconv).1
  let μ : ℕ → FiniteMeasure K :=
    fun n ↦ (gammaDownward τ (G n)).map labelledDensityProfile
  let U : Ultrafilter ℕ := Ultrafilter.of atTop
  have hU : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le atTop
  have hμ_mass : ∀ n : ℕ, (μ n : Measure K).real Set.univ ≤ 1 := by
    intro n
    rw [measureReal_def, FiniteMeasure.toMeasure_map,
      Measure.map_apply Measurable.of_discrete MeasurableSet.univ, Set.preimage_univ,
      ← measureReal_def]
    exact gammaDownward_real_univ_le_one τ (G n)
  obtain ⟨ν, -, hν⟩ :=
    TauCeti.exists_tendsto_finiteMeasure_of_eventually_measure_compl_eq_zero
      (U := U) (μs := μ) isCompact_univ (C := 1)
      (Filter.Eventually.of_forall fun n ↦ ⟨by simp, hμ_mass n⟩)
  have hν_closure : ∀ M : ℕ, (ν : Measure K) (closure (approxLabelledSet τ M))ᶜ = 0 := by
    intro M
    let CM : Set K := closure (approxLabelledSet τ M)
    have hCM_ev : ∀ᶠ n in (U : Filter ℕ),
        (μ n : Measure K) CMᶜ = 0 ∧ (μ n : Measure K).real Set.univ ≤ 1 := by
      refine hU (Filter.eventually_ge_atTop M |>.mono fun n hn ↦ ⟨?_, hμ_mass n⟩)
      rw [FiniteMeasure.toMeasure_map,
        Measure.map_apply Measurable.of_discrete isClosed_closure.isOpen_compl.measurableSet]
      change (∑ Gτ ∈ labelledFibers τ (G n), _ • Measure.dirac Gτ)
        (labelledDensityProfile ⁻¹' CMᶜ) = 0
      simp only [sum_apply]
      refine Finset.sum_eq_zero fun Gτ hGτ ↦ ?_
      have hbase : Gτ.base = G n := (mem_labelledFibers_iff τ (G n) Gτ).mp hGτ
      have hord : M ≤ Gτ.order := by
        rw [LabelledGraph.order_def, hbase]
        exact le_trans hn (hGinc.id_le_order n)
      have hmem : labelledDensityProfile Gτ ∈ CM :=
        subset_closure (mem_approxLabelledSet_iff.mpr ⟨Gτ, hord, rfl⟩)
      have hnot : Gτ ∉ labelledDensityProfile ⁻¹' CMᶜ := fun hc ↦ hc hmem
      rw [smul_apply, Measure.dirac_apply' Gτ trivial,
        Set.indicator_of_notMem hnot 1, smul_zero]
    obtain ⟨νM, hνM_null, hνM_lim⟩ :=
      TauCeti.exists_tendsto_finiteMeasure_of_eventually_measure_compl_eq_zero
        (U := U) (μs := μ) isClosed_closure.isCompact (C := 1) hCM_ev
    rwa [tendsto_nhds_unique hνM_lim hν] at hνM_null
  let S : Set K := { y : K | IsLabelledLimitingGraph y }
  have hS_closed : IsClosed S := isClosed_setOf_isLabelledLimitingGraph τ
  have hS_null : (ν : Measure K) Sᶜ = 0 := by
    have hEq : S = ⋂ M : ℕ, closure (approxLabelledSet τ M) :=
      Set.ext fun y ↦ isLabelledLimitingGraph_iff_mem_iInter_closure y
    rw [hEq, Set.compl_iInter]
    exact measure_iUnion_null hν_closure
  let μ_lim : FiniteMeasure (LabelledLimitingGraph τ) :=
    ν.comap (Subtype.val : LabelledLimitingGraph τ → K)
  have hemb : MeasurableEmbedding (Subtype.val : LabelledLimitingGraph τ → K) :=
    MeasurableEmbedding.subtype_coe hS_closed.measurableSet
  have hmap_eq : (μ_lim : Measure (LabelledLimitingGraph τ)).map Subtype.val = (ν : Measure K) := by
    rw [FiniteMeasure.toMeasure_comap, hemb.map_comap, Subtype.range_coe_subtype]
    exact Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hS_null)
  refine ⟨μ_lim, fun Hτ ↦ ?_⟩
  let coord : K →ᵇ ℝ :=
    BoundedContinuousFunction.mkOfCompact
      ⟨fun y : K ↦ (y Hτ : ℝ), continuous_subtype_val.comp (continuous_apply Hτ)⟩
  have hint_eq :
      ∫ φτ : LabelledLimitingGraph τ, φτ Hτ ∂(μ_lim : Measure (LabelledLimitingGraph τ)) =
        ∫ y : K, coord y ∂(ν : Measure K) := by
    rw [← hmap_eq, hemb.integral_map]
    congr 1
    ext ⟨y, hy⟩
    simp [coord]
  rw [hint_eq]
  have hweak : Tendsto (fun n ↦ ∫ y : K, coord y ∂(μ n : Measure K)) (U : Filter ℕ)
      (𝓝 (∫ y : K, coord y ∂(ν : Measure K))) :=
    (FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hν) coord
  have hn_eq : ∀ n : ℕ,
      ∫ y : K, coord y ∂(μ n : Measure K) =
        unlabelProbNat Hτ * inducedDensity Hτ.base (G n) := by
    intro n
    rw [FiniteMeasure.toMeasure_map,
      integral_map Measurable.of_discrete.aemeasurable coord.continuous.aestronglyMeasurable]
    have hcoord_prof : (fun Gτ : LabelledGraph τ ↦ coord (labelledDensityProfile Gτ)) =
        fun Gτ ↦ labelledDensity Hτ Gτ := by
      ext Gτ
      simp [coord]
    rw [hcoord_prof, ← labelledMeasureDensity_def, ← (isAdjointPair_downward τ) Hτ (G n),
      measureDensity_alphaDownward]
  have hlim_rhs : Tendsto (fun n ↦ ∫ y : K, coord y ∂(μ n : Measure K)) (U : Filter ℕ)
      (𝓝 (unlabelProbNat Hτ * φ Hτ.base)) := by
    simp_rw [hn_eq]
    exact ((hGlim Hτ.base).const_mul (unlabelProbNat Hτ)).mono_left hU
  exact tendsto_nhds_unique hweak hlim_rhs

/-- **Extendibility of $\gamma_d$ to limiting graphs**: for every type $\tau$, the downward measure
map $\gamma_d : \mathcal{G} \to \mathrm{FinMea}(\mathcal{G}^\tau)$ is extendible to limiting graphs.
-/
theorem isExtendibleToLimitingGraphs_gammaDownward (τ : GraphType) :
    IsExtendibleToLimitingGraphs (gammaDownward τ) := by
  choose γ_inf hγ_inf using exists_limiting_measure_gammaDownward τ
  refine ⟨γ_inf, fun G _ φ hGlim Hτ ↦ ?_⟩
  rw [hγ_inf φ Hτ]
  have hcongr : (fun n ↦ labelledMeasureDensity Hτ (gammaDownward τ (G n))) =
      fun n ↦ unlabelProbNat Hτ * inducedDensity Hτ.base (G n) := by
    ext n
    rw [← (isAdjointPair_downward τ) Hτ (G n), measureDensity_alphaDownward]
  rw [hcongr]
  exact (hGlim Hτ.base).const_mul (unlabelProbNat Hτ)

/-- The downward operator $\alpha_d^\dagger : \mathsf{Expr}^\tau \to \mathsf{Expr}$ for a type
$\tau$. -/
noncomputable def downwardOp (τ : GraphType) (E : LabelledExpr τ) : Expr :=
  alphaDag (alphaDownward τ) (hasFiniteSupport_alphaDownward τ) E

lemma downwardOp_def (τ : GraphType) (E : LabelledExpr τ) :
    downwardOp τ E = alphaDag (alphaDownward τ) (hasFiniteSupport_alphaDownward τ) E := by rfl

@[simp] lemma downwardOp_smul (τ : GraphType) (r : ℝ) (E : LabelledExpr τ) :
    downwardOp τ (.smul r E) = .smul r (downwardOp τ E) := by
  simp [downwardOp_def]

@[simp] lemma downwardOp_zero (τ : GraphType) : downwardOp τ .zero = .zero := by
  simp [downwardOp_def]

@[simp] lemma downwardOp_add (τ : GraphType) (E₁ E₂ : LabelledExpr τ) :
    downwardOp τ (E₁.add E₂) = (downwardOp τ E₁).add (downwardOp τ E₂) := by
  simp [downwardOp_def]

@[simp] lemma downwardOp_neg (τ : GraphType) (E : LabelledExpr τ) :
    downwardOp τ E.neg = (downwardOp τ E).neg := by
  simp [downwardOp_def]

@[simp] lemma downwardOp_sub (τ : GraphType) (E₁ E₂ : LabelledExpr τ) :
    downwardOp τ (E₁.sub E₂) = (downwardOp τ E₁).sub (downwardOp τ E₂) := by
  simp [downwardOp_def]

@[simp] lemma downwardOp_foldr_add (τ : GraphType) (l : List (LabelledExpr τ)) :
    downwardOp τ (l.foldr LabelledExpr.add LabelledExpr.zero) =
      (l.map (downwardOp τ)).foldr Expr.add Expr.zero := by
  have hfun : downwardOp τ = alphaDag (alphaDownward τ) (hasFiniteSupport_alphaDownward τ) :=
    funext fun E ↦ downwardOp_def τ E
  rw [downwardOp_def, alphaDag_foldr_add, hfun]

@[simp] theorem eval_downwardOp_graph (τ : GraphType) (Hτ : LabelledGraph τ)
    (φ : LimitingGraph) :
    (downwardOp τ (.graph Hτ)).eval φ = unlabelProbNat Hτ * φ Hτ.base := by
  rw [downwardOp_def, eval_alphaDag_alphaDownward_graph]

/-- Validity of $\alpha_d^\dagger(H^\tau) = q_{H^\tau} \cdot |H^\tau|$ in $\mathsf{Assn}$. -/
theorem valid_downwardOp_graph (τ : GraphType) (Hτ : LabelledGraph τ) :
    (Assn.eq (downwardOp τ (.graph Hτ))
      (.smul (unlabelProbNat Hτ) (.graph Hτ.base))).Valid :=
  valid_alphaDag_alphaDownward_graph τ Hτ

/-- **Soundness of the downward operator on linear inequalities**: if
$F^\tau \in \mathsf{Expr}^\tau$ is multiplication-free and $1^\tau$-free and $F^\tau \geq 0^\tau$
is valid in $\mathsf{Assn}^\tau$, then $\alpha_d^\dagger(F^\tau) \geq 0$ is valid in
$\mathsf{Assn}$. -/
theorem valid_downwardOp_ge_zero {τ : GraphType} {F : LabelledExpr τ} (hLin : F.IsLinear)
    (hValid : (LabelledAssn.ge F LabelledExpr.zero).Valid) :
    (Assn.ge (downwardOp τ F) Expr.zero).Valid := by
  rw [downwardOp_def]
  exact valid_adjoint_transfer (isAdjointPair_downward τ) (hasFiniteSupport_alphaDownward τ)
    (isExtendibleToLimitingGraphs_gammaDownward τ) hLin hValid

/-- **Full downward-operator transfer principle**: if $E^\tau \geq 0^\tau$ is valid in
$\mathsf{Assn}^\tau$ and $F^\tau$ is a multiplication-free, $1^\tau$-free expression such that
$E^\tau = F^\tau$ is valid in $\mathsf{Assn}^\tau$, then $\alpha_d^\dagger(F^\tau) \geq 0$ is valid
in $\mathsf{Assn}$. -/
theorem valid_downwardOp_ge_zero_of_eq {τ : GraphType} {E F : LabelledExpr τ}
    (hLin : F.IsLinear) (hEq : (LabelledAssn.eq E F).Valid)
    (hValid : (LabelledAssn.ge E LabelledExpr.zero).Valid) :
    (Assn.ge (downwardOp τ F) Expr.zero).Valid := by
  refine valid_downwardOp_ge_zero hLin ?_
  rw [LabelledAssn.valid_ge_iff]
  intro φτ
  rw [← (LabelledAssn.valid_eq_iff E F).mp hEq φτ]
  exact (LabelledAssn.valid_ge_iff E LabelledExpr.zero).mp hValid φτ

end Papers.arxiv_2601_12741
